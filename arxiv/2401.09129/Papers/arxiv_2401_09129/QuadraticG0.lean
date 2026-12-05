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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2401_09129.PolyBounds

/-!
# Optimal Quadratic $G^0$ Circular Arc Approximants

This module formalizes Section 3 and the quadratic $G^0$ entries of Table 1 of Ada Šadl
Praprotnik, Aleš Vavpetič, and Emil Žagar, *Optimal one-sided
approximants of circular arc* (`arXiv:2401.09129v1`):

1. **Quadratic $G^0$ Bézier control polygon and curve**: the three-point control polygon
   $\mathbf{b}_0 = (\cos\varphi, -\sin\varphi)$, $\mathbf{b}_1 = (\xi, 0)$,
   $\mathbf{b}_2 = (\cos\varphi, \sin\varphi)$ (`Papers.arxiv_2401_09129.quadraticG0Control`), the
   associated Bézier curve `Papers.arxiv_2401_09129.quadraticG0Curve`, explicit coordinate
   evaluation, smoothness, abscissa symmetry, $G^0$ endpoint interpolation, unique parameterization
   of all abscissa-symmetric planar polynomial $G^0$ curves of degree at most $2$, and coincidence
   of `Papers.arxiv_2401_09129.arcHausdorffDist` with `Papers.arxiv_2401_09129.maxRadialError`
   for all $\xi > 0$.
2. **Simplified radial error and strict monotonicity**: the quartic simplified radial error
   $$\psi(t, \xi) = \frac{1 - t^2}{8}\bigl(2(1 - t^2)\xi^2 + 4\cos\varphi\,(1 + t^2)\xi - 8 +
   2\cos^2\varphi\,(1 - t^2)\bigr),$$
   its center value at $t = 0$, its right-endpoint derivative
   $\psi'(1, \xi) = 2(1 - \cos\varphi\,\xi)$, and strict monotonicity of $\xi \mapsto \psi(t, \xi)$
   on $[0, \infty)$ and $(0, \infty)$ for all $t \in (-1, 1)$ and $0 < \varphi \le \pi / 2$.
3. **Optimal inner quadratic $G^0$ approximant ($\xi^\lor = 2 - \cos\varphi$)**: characterization
   of inner approximants, exact error profile
   $\psi(t, \xi^\lor) = -(1 - \cos\varphi)^2 t^2(1 - t^2)$, uniform simplified error
   $(1 - \cos\varphi)^2 / 4$, uniform radial and Hausdorff error
   $1 - \sqrt{1 - (1 - \cos\varphi)^2 / 4}$, and strict global optimality for
   $0 < \varphi \le \pi / 2$ both over parameters $\xi > 0$ and at the curve level in Hausdorff
   distance over all abscissa-symmetric degree-at-most-$2$ $G^0$ inner approximants.
4. **Optimal outer quadratic $G^0$ approximant ($\xi^\land = 1 / \cos\varphi$) and semicircle
   boundary**: for $0 < \varphi < \pi / 2$, characterization of outer approximants by
   $\xi \ge 1 / \cos\varphi$, automatic $G^1$ geometric continuity at $\xi^\land$, exact error
   profile $(1 - t^2)^2(1 - \cos^2\varphi)^2 / (4\cos^2\varphi)$, uniform simplified error
   $(1 - \cos^2\varphi)^2 / (4\cos^2\varphi)$, uniform radial and Hausdorff error
   $(1 - \cos\varphi)^2 / (2\cos\varphi)$, strict global optimality at both parameter and curve
   levels, and non-existence of any abscissa-symmetric quadratic $G^0$ outer approximant at the
   semicircle boundary $\varphi = \pi / 2$.

## Main declarations

- Quadratic $G^0$ Bézier family: `Papers.arxiv_2401_09129.quadraticG0Control`,
  `Papers.arxiv_2401_09129.quadraticG0Control_def`,
  `Papers.arxiv_2401_09129.quadraticG0Control_zero`,
  `Papers.arxiv_2401_09129.quadraticG0Control_one`,
  `Papers.arxiv_2401_09129.quadraticG0Control_two`, `Papers.arxiv_2401_09129.quadraticG0Curve`,
  `Papers.arxiv_2401_09129.quadraticG0Curve_def`,
  `Papers.arxiv_2401_09129.quadraticG0Curve_apply`,
  `Papers.arxiv_2401_09129.quadraticG0Curve_eq_planarPoint`,
  `Papers.arxiv_2401_09129.quadraticG0Curve_neg_one`,
  `Papers.arxiv_2401_09129.quadraticG0Curve_zero`,
  `Papers.arxiv_2401_09129.quadraticG0Curve_one`,
  `Papers.arxiv_2401_09129.contDiff_quadraticG0Curve`,
  `Papers.arxiv_2401_09129.differentiable_quadraticG0Curve`,
  `Papers.arxiv_2401_09129.continuous_quadraticG0Curve`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_quadraticG0Curve`,
  `Papers.arxiv_2401_09129.isAbscissaSymmetric_quadraticG0Curve`,
  `Papers.arxiv_2401_09129.isG0ArcApprox_quadraticG0Curve`,
  `Papers.arxiv_2401_09129.quadraticG0Curve_eq_iff`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_two_symm_g0_iff_quadraticG0Curve`,
  `Papers.arxiv_2401_09129.arcHausdorffDist_quadraticG0Curve_eq_maxRadialError`.
- Simplified radial error and monotonicity:
  `Papers.arxiv_2401_09129.simplifiedRadialError_quadraticG0Curve`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_quadraticG0Curve_zero`,
  `Papers.arxiv_2401_09129.deriv_simplifiedRadialError_quadraticG0Curve_one`,
  `Papers.arxiv_2401_09129.deriv_simplifiedRadialError_quadraticG0Curve_one_eq_zero_iff`,
  `Papers.arxiv_2401_09129.strictMonoOn_simplifiedRadialError_quadraticG0Curve_Ici`,
  `Papers.arxiv_2401_09129.strictMonoOn_simplifiedRadialError_quadraticG0Curve_Ioi`.
- Optimal inner quadratic $G^0$ approximant: `Papers.arxiv_2401_09129.quadraticG0InnerXi`,
  `Papers.arxiv_2401_09129.quadraticG0InnerXi_def`,
  `Papers.arxiv_2401_09129.one_lt_quadraticG0InnerXi`,
  `Papers.arxiv_2401_09129.quadraticG0InnerXi_pos`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_quadraticG0Curve_zero_eq_zero_iff`,
  `Papers.arxiv_2401_09129.isInnerApprox_quadraticG0Curve_iff_Icc`,
  `Papers.arxiv_2401_09129.isInnerApprox_quadraticG0Curve_iff`,
  `Papers.arxiv_2401_09129.isInnerApprox_quadraticG0Inner`,
  `Papers.arxiv_2401_09129.isGreatest_inner_quadraticG0InnerXi`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_quadraticG0Inner`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_quadraticG0Inner`,
  `Papers.arxiv_2401_09129.maxRadialError_quadraticG0Inner`,
  `Papers.arxiv_2401_09129.arcHausdorffDist_quadraticG0Inner`,
  `Papers.arxiv_2401_09129.quadraticG0Inner_strictly_optimal_simplified`,
  `Papers.arxiv_2401_09129.quadraticG0Inner_strictly_optimal_radial`,
  `Papers.arxiv_2401_09129.quadraticG0Inner_strictly_optimal_hausdorff`,
  `Papers.arxiv_2401_09129.quadraticG0Inner_unique_optimal_curve`.
- Optimal outer quadratic $G^0$ approximant and semicircle non-existence:
  `Papers.arxiv_2401_09129.quadraticG0OuterXi`,
  `Papers.arxiv_2401_09129.quadraticG0OuterXi_def`,
  `Papers.arxiv_2401_09129.one_lt_quadraticG0OuterXi`,
  `Papers.arxiv_2401_09129.quadraticG0OuterXi_pos`,
  `Papers.arxiv_2401_09129.isG1ArcApprox_quadraticG0Curve_iff`,
  `Papers.arxiv_2401_09129.isG1ArcApprox_quadraticG0Outer`,
  `Papers.arxiv_2401_09129.isOuterApprox_quadraticG0Curve_iff`,
  `Papers.arxiv_2401_09129.isOuterApprox_quadraticG0Outer`,
  `Papers.arxiv_2401_09129.isLeast_outer_quadraticG0OuterXi`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_quadraticG0Outer`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_quadraticG0Outer`,
  `Papers.arxiv_2401_09129.maxRadialError_quadraticG0Outer`,
  `Papers.arxiv_2401_09129.arcHausdorffDist_quadraticG0Outer`,
  `Papers.arxiv_2401_09129.quadraticG0Outer_strictly_optimal_simplified`,
  `Papers.arxiv_2401_09129.quadraticG0Outer_strictly_optimal_radial`,
  `Papers.arxiv_2401_09129.quadraticG0Outer_strictly_optimal_hausdorff`,
  `Papers.arxiv_2401_09129.quadraticG0Outer_unique_optimal_curve`,
  `Papers.arxiv_2401_09129.not_exists_isOuterApprox_quadraticG0Curve_pi_div_two`,
  `Papers.arxiv_2401_09129.not_exists_quadraticG0_outer_curve_pi_div_two`.

## Source correspondence

- `\label{sec:G20}` (Section 3, lines 196–226) and `\label{tab:G20}` (Section 8, Table 1,
  lines 990–1014):
  - Control polygon $\mathbf{b}_0 = (c, -s)^T$, $\mathbf{b}_1 = (\xi, 0)^T$,
    $\mathbf{b}_2 = (c, s)^T$ (lines 200–206): `Papers.arxiv_2401_09129.quadraticG0Control`,
    `Papers.arxiv_2401_09129.quadraticG0Curve`,
    `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_two_symm_g0_iff_quadraticG0Curve`.
  - Quartic simplified radial error $\psi(t, \xi)$ and monotonicity on $(0, \infty)$
    (lines 206–215): `Papers.arxiv_2401_09129.simplifiedRadialError_quadraticG0Curve`,
    `Papers.arxiv_2401_09129.strictMonoOn_simplifiedRadialError_quadraticG0Curve_Ici`,
    `Papers.arxiv_2401_09129.strictMonoOn_simplifiedRadialError_quadraticG0Curve_Ioi`.
  - Optimal inner parameter $\xi^\lor = 2 - c$ from $\psi(0, \xi^\lor) = 0$ (lines 216–222):
    `Papers.arxiv_2401_09129.quadraticG0InnerXi`,
    `Papers.arxiv_2401_09129.simplifiedRadialError_quadraticG0Curve_zero_eq_zero_iff`,
    `Papers.arxiv_2401_09129.isGreatest_inner_quadraticG0InnerXi`,
    `Papers.arxiv_2401_09129.quadraticG0Inner_strictly_optimal_simplified`,
    `Papers.arxiv_2401_09129.quadraticG0Inner_strictly_optimal_radial`,
    `Papers.arxiv_2401_09129.quadraticG0Inner_strictly_optimal_hausdorff`,
    `Papers.arxiv_2401_09129.quadraticG0Inner_unique_optimal_curve`.
  - Optimal outer parameter $\xi^\land = 1 / c$ from $\psi'(1, \xi) = 0$, $G^1$ continuity, and
    semicircle `"no approximant"` entry (lines 218–225 and line 996):
    `Papers.arxiv_2401_09129.quadraticG0OuterXi`,
    `Papers.arxiv_2401_09129.deriv_simplifiedRadialError_quadraticG0Curve_one_eq_zero_iff`,
    `Papers.arxiv_2401_09129.isG1ArcApprox_quadraticG0Outer`,
    `Papers.arxiv_2401_09129.isLeast_outer_quadraticG0OuterXi`,
    `Papers.arxiv_2401_09129.quadraticG0Outer_strictly_optimal_simplified`,
    `Papers.arxiv_2401_09129.quadraticG0Outer_strictly_optimal_radial`,
    `Papers.arxiv_2401_09129.quadraticG0Outer_strictly_optimal_hausdorff`,
    `Papers.arxiv_2401_09129.quadraticG0Outer_unique_optimal_curve`,
    `Papers.arxiv_2401_09129.not_exists_isOuterApprox_quadraticG0Curve_pi_div_two`,
    `Papers.arxiv_2401_09129.not_exists_quadraticG0_outer_curve_pi_div_two`.

## Formalization Notes

- In Section 3 (`\label{sec:G20}`, lines 214–225), the existence and formula $\xi^\land = 1 / c$
  for the optimal outer quadratic $G^0$ approximant are stated under the ambient range $0 \le c < 1$
  ($0 < \varphi \le \pi / 2$) without explicitly excluding $c = 0$ ($\varphi = \pi / 2$), whereas
  Table 1 (`\label{tab:G20}`, line 996) records `"no approximant"` at $\varphi = \pi / 2$. At
  $\varphi = \pi / 2$, $\psi'(1, \xi) = 2$ for every $\xi \in \mathbb{R}$ and no abscissa-symmetric
  quadratic $G^0$ outer approximant exists
  (`Papers.arxiv_2401_09129.not_exists_isOuterApprox_quadraticG0Curve_pi_div_two`,
  `Papers.arxiv_2401_09129.not_exists_quadraticG0_outer_curve_pi_div_two`); restricting to
  $0 < \varphi < \pi / 2$ yields existence, uniqueness, and strict global optimality of
  $\xi^\land = 1 / \cos\varphi$.
-/

public section

open Set
open scoped ContDiff

namespace Papers.arxiv_2401_09129

/-! ### 1. Quadratic $G^0$ Bézier control polygon and curve -/

section QuadraticG0Family

private lemma sin_pos_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])

private lemma cos_nonneg_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩

private lemma cos_lt_one_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    Real.cos φ < 1 := by
  have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨hφ₀.le, hφ₁.trans (by linarith [Real.pi_pos])⟩ hφ₀
  rwa [Real.cos_zero] at hlt

/-- The three Bézier control points $\mathbf{b}_0 = (\cos\varphi, -\sin\varphi)$,
$\mathbf{b}_1 = (\xi, 0)$, and $\mathbf{b}_2 = (\cos\varphi, \sin\varphi)$ of an abscissa-symmetric
quadratic $G^0$ circular arc approximant for half-angle $\varphi$ and parameter $\xi$. -/
noncomputable def quadraticG0Control (φ ξ : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![planarPoint (Real.cos φ) (-Real.sin φ),
    planarPoint ξ 0,
    planarPoint (Real.cos φ) (Real.sin φ)]

/-- Definitional unfolding of `Papers.arxiv_2401_09129.quadraticG0Control`. -/
lemma quadraticG0Control_def (φ ξ : ℝ) :
    quadraticG0Control φ ξ =
      ![planarPoint (Real.cos φ) (-Real.sin φ),
        planarPoint ξ 0,
        planarPoint (Real.cos φ) (Real.sin φ)] := by rfl

@[simp, grind =] lemma quadraticG0Control_zero (φ ξ : ℝ) :
    quadraticG0Control φ ξ 0 = planarPoint (Real.cos φ) (-Real.sin φ) := by rfl

@[simp, grind =] lemma quadraticG0Control_one (φ ξ : ℝ) :
    quadraticG0Control φ ξ 1 = planarPoint ξ 0 := by rfl

@[simp, grind =] lemma quadraticG0Control_two (φ ξ : ℝ) :
    quadraticG0Control φ ξ 2 = planarPoint (Real.cos φ) (Real.sin φ) := by rfl

/-- The abscissa-symmetric quadratic $G^0$ Bézier curve associated with half-angle $\varphi$ and
control parameter $\xi$. -/
noncomputable def quadraticG0Curve (φ ξ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  bezierCurve (quadraticG0Control φ ξ)

/-- Definitional unfolding of `Papers.arxiv_2401_09129.quadraticG0Curve` as a curve. -/
lemma quadraticG0Curve_def (φ ξ : ℝ) :
    quadraticG0Curve φ ξ = bezierCurve (quadraticG0Control φ ξ) := by rfl

/-- Pointwise definitional unfolding of `Papers.arxiv_2401_09129.quadraticG0Curve`. -/
lemma quadraticG0Curve_apply (φ ξ t : ℝ) :
    quadraticG0Curve φ ξ t = bezierCurve (quadraticG0Control φ ξ) t := by rfl

/-- Explicit coordinate formula
$\mathbf{p}(t) = \bigl(\frac{(1 + t^2)\cos\varphi + (1 - t^2)\xi}{2},\, t\sin\varphi\bigr)$
for `Papers.arxiv_2401_09129.quadraticG0Curve`. -/
theorem quadraticG0Curve_eq_planarPoint (φ ξ t : ℝ) :
    quadraticG0Curve φ ξ t =
      planarPoint (((1 + t ^ 2) * Real.cos φ + (1 - t ^ 2) * ξ) / 2) (t * Real.sin φ) := by
  rw [quadraticG0Curve_apply, bezierCurve_two_apply, quadraticG0Control_zero,
    quadraticG0Control_one, quadraticG0Control_two, planarPoint_smul, planarPoint_smul,
    planarPoint_smul, planarPoint_add, planarPoint_add, planarPoint_ext_iff]
  constructor <;> ring

/-- Left-endpoint value $\mathbf{p}(-1) = (\cos\varphi, -\sin\varphi)$ of `quadraticG0Curve`. -/
@[simp, grind =] theorem quadraticG0Curve_neg_one (φ ξ : ℝ) :
    quadraticG0Curve φ ξ (-1) = planarPoint (Real.cos φ) (-Real.sin φ) := by
  rw [quadraticG0Curve_def, bezierCurve_neg_one, quadraticG0Control_zero]

/-- Midpoint value $\mathbf{p}(0) = \bigl(\frac{\cos\varphi + \xi}{2}, 0\bigr)$ of
`quadraticG0Curve`. -/
@[simp, grind =] theorem quadraticG0Curve_zero (φ ξ : ℝ) :
    quadraticG0Curve φ ξ 0 = planarPoint ((Real.cos φ + ξ) / 2) 0 := by
  rw [quadraticG0Curve_eq_planarPoint, planarPoint_ext_iff]; exact ⟨by ring, by ring⟩

/-- Right-endpoint value $\mathbf{p}(1) = (\cos\varphi, \sin\varphi)$ of `quadraticG0Curve`. -/
@[simp, grind =] theorem quadraticG0Curve_one (φ ξ : ℝ) :
    quadraticG0Curve φ ξ 1 = planarPoint (Real.cos φ) (Real.sin φ) := by
  rw [quadraticG0Curve_def, bezierCurve_one]; rfl

/-- `quadraticG0Curve` is smooth ($C^k$ for all $k \in \mathbb{N}_\infty^\omega$). -/
@[fun_prop] theorem contDiff_quadraticG0Curve {k : WithTop ℕ∞} (φ ξ : ℝ) :
    ContDiff ℝ k (quadraticG0Curve φ ξ) := by
  rw [quadraticG0Curve_def]; exact contDiff_bezierCurve _

/-- `Papers.arxiv_2401_09129.quadraticG0Curve` is everywhere differentiable on $\mathbb{R}$. -/
@[fun_prop] theorem differentiable_quadraticG0Curve (φ ξ : ℝ) :
    Differentiable ℝ (quadraticG0Curve φ ξ) := by
  rw [quadraticG0Curve_def]; exact differentiable_bezierCurve _

/-- `Papers.arxiv_2401_09129.quadraticG0Curve` is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_quadraticG0Curve (φ ξ : ℝ) :
    Continuous (quadraticG0Curve φ ξ) := by
  rw [quadraticG0Curve_def]; exact continuous_bezierCurve _

/-- `Papers.arxiv_2401_09129.quadraticG0Curve` is a planar polynomial curve of degree at most $2$.
-/
theorem isPlanarPolyCurveDeg_quadraticG0Curve (φ ξ : ℝ) :
    IsPlanarPolyCurveDeg 2 (quadraticG0Curve φ ξ) := by
  rw [quadraticG0Curve_def]; exact isPlanarPolyCurveDeg_bezierCurve _

/-- `Papers.arxiv_2401_09129.quadraticG0Curve` is symmetric across the abscissa on $[-1, 1]$. -/
theorem isAbscissaSymmetric_quadraticG0Curve (φ ξ : ℝ) :
    IsAbscissaSymmetric (quadraticG0Curve φ ξ) := by
  rw [quadraticG0Curve_def, isAbscissaSymmetric_bezierCurve_iff]; intro i
  fin_cases i
  · change quadraticG0Control φ ξ 2 =
        planarPoint (quadraticG0Control φ ξ 0 0) (-(quadraticG0Control φ ξ 0 1))
    rw [quadraticG0Control_two, quadraticG0Control_zero, planarPoint_zero, planarPoint_one,
      planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩
  · change quadraticG0Control φ ξ 1 =
        planarPoint (quadraticG0Control φ ξ 1 0) (-(quadraticG0Control φ ξ 1 1))
    rw [quadraticG0Control_one, planarPoint_zero, planarPoint_one, planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩
  · change quadraticG0Control φ ξ 0 =
        planarPoint (quadraticG0Control φ ξ 2 0) (-(quadraticG0Control φ ξ 2 1))
    rw [quadraticG0Control_zero, quadraticG0Control_two, planarPoint_zero, planarPoint_one,
      planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩

/-- `Papers.arxiv_2401_09129.quadraticG0Curve` interpolates the circular arc endpoints at $t = \mp
1$. -/
theorem isG0ArcApprox_quadraticG0Curve (φ ξ : ℝ) :
    IsG0ArcApprox φ (quadraticG0Curve φ ξ) := by
  rw [quadraticG0Curve_def, isG0ArcApprox_bezierCurve_iff]; exact ⟨rfl, rfl⟩

@[simp, grind =] theorem quadraticG0Curve_eq_iff (φ ξ₁ ξ₂ : ℝ) :
    quadraticG0Curve φ ξ₁ = quadraticG0Curve φ ξ₂ ↔ ξ₁ = ξ₂ := by
  refine ⟨fun h ↦ ?_, fun hξ ↦ by rw [hξ]⟩
  rw [quadraticG0Curve_def, quadraticG0Curve_def] at h
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
    (congrFun (bezierCurve_injective h) 1)

/-- Every abscissa-symmetric planar polynomial $G^0$ circular arc approximant of degree at most $2$
is uniquely of the form `quadraticG0Curve φ ξ` for a real parameter $\xi$. -/
theorem isPlanarPolyCurveDeg_two_symm_g0_iff_quadraticG0Curve (φ : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsPlanarPolyCurveDeg 2 p ∧ IsAbscissaSymmetric p ∧ IsG0ArcApprox φ p) ↔
      ∃! ξ : ℝ, p = quadraticG0Curve φ ξ := by
  rw [isPlanarPolyCurveDeg_two_symm_g0_iff]; rfl

/-- For $0 < \varphi \le \pi / 2$ and $\xi > 0$, the Hausdorff distance between the canonical
circular arc of half-angle $\varphi$ and `quadraticG0Curve φ ξ` coincides with
`maxRadialError (quadraticG0Curve φ ξ)`. -/
theorem arcHausdorffDist_quadraticG0Curve_eq_maxRadialError {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ) :
    arcHausdorffDist φ (quadraticG0Curve φ ξ) = maxRadialError (quadraticG0Curve φ ξ) := by
  have hs := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  rw [quadraticG0Curve_def]
  refine arcHausdorffDist_bezierCurve_eq_maxRadialError_of_control_sector hφ₀ hφ₁
    (isG0ArcApprox_quadraticG0Curve φ ξ) (fun i ↦ ?_) ⟨1, by decide, by decide, ?_⟩
  · fin_cases i
    · change |(quadraticG0Control φ ξ 0) 1| * Real.cos φ ≤
          (quadraticG0Control φ ξ 0) 0 * Real.sin φ
      rw [quadraticG0Control_zero, planarPoint_zero, planarPoint_one, abs_neg, abs_of_pos hs,
        mul_comm]
    · change |(quadraticG0Control φ ξ 1) 1| * Real.cos φ ≤
          (quadraticG0Control φ ξ 1) 0 * Real.sin φ
      rw [quadraticG0Control_one, planarPoint_zero, planarPoint_one, abs_zero, zero_mul]
      positivity
    · change |(quadraticG0Control φ ξ 2) 1| * Real.cos φ ≤
          (quadraticG0Control φ ξ 2) 0 * Real.sin φ
      rw [quadraticG0Control_two, planarPoint_zero, planarPoint_one, abs_of_pos hs, mul_comm]
  · rw [quadraticG0Control_one, planarPoint_zero]; exact hξ

end QuadraticG0Family

/-! ### 2. Simplified radial error formula, endpoint derivative, and monotonicity -/

section SimplifiedRadialError

/-- Quartic polynomial expansion of the simplified radial error of `quadraticG0Curve φ ξ`:
$$\psi(t, \xi) = \frac{1 - t^2}{8}\bigl(2(1 - t^2)\xi^2 + 4\cos\varphi\,(1 + t^2)\xi - 8 +
2\cos^2\varphi\,(1 - t^2)\bigr).$$ -/
theorem simplifiedRadialError_quadraticG0Curve (φ ξ t : ℝ) :
    simplifiedRadialError (quadraticG0Curve φ ξ) t =
      (1 - t ^ 2) / 8 *
        (2 * (1 - t ^ 2) * ξ ^ 2 + 4 * Real.cos φ * (1 + t ^ 2) * ξ -
          8 + 2 * Real.cos φ ^ 2 * (1 - t ^ 2)) := by
  rw [simplifiedRadialError_apply, quadraticG0Curve_eq_planarPoint, norm_sq_planarPoint]
  linear_combination t ^ 2 * Real.sin_sq_add_cos_sq φ

private lemma simplifiedRadialError_quadraticG0Curve_eq_convex (φ ξ t : ℝ) :
    simplifiedRadialError (quadraticG0Curve φ ξ) t =
      (1 - t ^ 2) *
        (((1 - t ^ 2) * ((Real.cos φ + ξ) ^ 2 - 4) + 4 * t ^ 2 * (Real.cos φ * ξ - 1)) / 4) := by
  rw [simplifiedRadialError_quadraticG0Curve]
  ring

/-- Center value $\psi(0, \xi) = \frac{(\cos\varphi + \xi)^2 - 4}{4}$ of the simplified radial
error of `quadraticG0Curve φ ξ`. -/
theorem simplifiedRadialError_quadraticG0Curve_zero (φ ξ : ℝ) :
    simplifiedRadialError (quadraticG0Curve φ ξ) 0 = ((Real.cos φ + ξ) ^ 2 - 4) / 4 := by
  rw [simplifiedRadialError_quadraticG0Curve]
  ring

/-- Right-endpoint derivative $\psi'(1, \xi) = 2(1 - \cos\varphi\,\xi)$ of the simplified radial
error of `quadraticG0Curve φ ξ` with respect to $t$. -/
theorem deriv_simplifiedRadialError_quadraticG0Curve_one (φ ξ : ℝ) :
    deriv (simplifiedRadialError (quadraticG0Curve φ ξ)) 1 = 2 * (1 - Real.cos φ * ξ) := by
  have hfun : simplifiedRadialError (quadraticG0Curve φ ξ) = fun t ↦
      (1 - t ^ 2) *
        ((1 / 4 : ℝ) *
          ((1 - t ^ 2) * ((Real.cos φ + ξ) ^ 2 - 4) + 4 * t ^ 2 * (Real.cos φ * ξ - 1))) := by
    funext t
    rw [simplifiedRadialError_quadraticG0Curve_eq_convex]
    ring
  rw [hfun]
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * (1 : ℝ) ^ (2 - 1) * 1) 1 :=
    (hasDerivAt_id 1).pow 2
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2)
      (0 - ((2 : ℕ) * (1 : ℝ) ^ (2 - 1) * 1)) 1 :=
    (hasDerivAt_const 1 1).fun_sub hsq
  have hQ := ((h1.mul_const ((Real.cos φ + ξ) ^ 2 - 4)).fun_add
    ((hsq.const_mul 4).mul_const (Real.cos φ * ξ - 1))).const_mul (1 / 4 : ℝ)
  rw [(h1.fun_mul hQ).deriv]
  ring

/-- When $\cos\varphi \ne 0$, the right-endpoint derivative $\psi'(1, \xi)$ vanishes if and only if
$\xi = 1 / \cos\varphi$. -/
theorem deriv_simplifiedRadialError_quadraticG0Curve_one_eq_zero_iff {φ : ℝ}
    (hc : Real.cos φ ≠ 0) (ξ : ℝ) :
    deriv (simplifiedRadialError (quadraticG0Curve φ ξ)) 1 = 0 ↔ ξ = 1 / Real.cos φ := by
  rw [deriv_simplifiedRadialError_quadraticG0Curve_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · field_simp [hc]; linarith
  · rw [h, mul_one_div_cancel hc, sub_self, mul_zero]

/-- For $0 < \varphi \le \pi / 2$ and every interior parameter $t \in (-1, 1)$, the map
$\xi \mapsto \psi(t, \xi)$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_simplifiedRadialError_quadraticG0Curve_Ici {φ t : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    StrictMonoOn (fun ξ ↦ simplifiedRadialError (quadraticG0Curve φ ξ) t) (Ici 0) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  have hc := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have ht_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hsum_pos : 0 < ξ₁ + ξ₂ := by
    have h1 : 0 ≤ ξ₁ := hξ₁
    linarith
  have hdiff : simplifiedRadialError (quadraticG0Curve φ ξ₂) t -
      simplifiedRadialError (quadraticG0Curve φ ξ₁) t =
      (1 - t ^ 2) / 8 * (ξ₂ - ξ₁) *
        (2 * (1 - t ^ 2) * (ξ₁ + ξ₂) + 4 * Real.cos φ * (1 + t ^ 2)) := by
    rw [simplifiedRadialError_quadraticG0Curve, simplifiedRadialError_quadraticG0Curve]
    ring
  have hsub_pos : 0 < ξ₂ - ξ₁ := sub_pos.mpr hlt
  have hlin_pos : 0 < 2 * (1 - t ^ 2) * (ξ₁ + ξ₂) + 4 * Real.cos φ * (1 + t ^ 2) :=
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hprod_pos : 0 < (1 - t ^ 2) / 8 * (ξ₂ - ξ₁) *
      (2 * (1 - t ^ 2) * (ξ₁ + ξ₂) + 4 * Real.cos φ * (1 + t ^ 2)) := by positivity
  linarith

/-- For $0 < \varphi \le \pi / 2$ and every interior parameter $t \in (-1, 1)$, the map
$\xi \mapsto \psi(t, \xi)$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_simplifiedRadialError_quadraticG0Curve_Ioi {φ t : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    StrictMonoOn (fun ξ ↦ simplifiedRadialError (quadraticG0Curve φ ξ) t) (Ioi 0) :=
  (strictMonoOn_simplifiedRadialError_quadraticG0Curve_Ici hφ₀ hφ₁ ht).mono Ioi_subset_Ici_self

end SimplifiedRadialError

/-! ### 3. Optimal inner quadratic $G^0$ approximant ($\xi^\lor = 2 - \cos\varphi$) -/

section QuadraticG0Inner

/-- The optimal inner quadratic $G^0$ control parameter $\xi^\lor(\varphi) = 2 - \cos\varphi$. -/
noncomputable def quadraticG0InnerXi (φ : ℝ) : ℝ := 2 - Real.cos φ

/-- Definitional unfolding of `Papers.arxiv_2401_09129.quadraticG0InnerXi`. -/
lemma quadraticG0InnerXi_def (φ : ℝ) : quadraticG0InnerXi φ = 2 - Real.cos φ := by rfl

/-- For $0 < \varphi \le \pi / 2$, `quadraticG0InnerXi φ` is strictly greater than $1$. -/
theorem one_lt_quadraticG0InnerXi {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    1 < quadraticG0InnerXi φ := by
  rw [quadraticG0InnerXi_def]; linarith [cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁]

/-- For $0 < \varphi \le \pi / 2$, `quadraticG0InnerXi φ` is strictly positive. -/
theorem quadraticG0InnerXi_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < quadraticG0InnerXi φ := lt_trans zero_lt_one (one_lt_quadraticG0InnerXi hφ₀ hφ₁)

/-- For $0 < \varphi \le \pi / 2$ and $\xi > 0$, the center simplified radial error $\psi(0, \xi)$
vanishes if and only if $\xi = 2 - \cos\varphi$. -/
theorem simplifiedRadialError_quadraticG0Curve_zero_eq_zero_iff {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ) :
    simplifiedRadialError (quadraticG0Curve φ ξ) 0 = 0 ↔ ξ = quadraticG0InnerXi φ := by
  have hc := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  rw [simplifiedRadialError_quadraticG0Curve_zero, quadraticG0InnerXi_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
  have hsum_pos : 0 < Real.cos φ + ξ + 2 := by linarith
  have hprod : (Real.cos φ + ξ - 2) * (Real.cos φ + ξ + 2) = 0 := by linarith
  linarith [(mul_eq_zero.mp hprod).resolve_right hsum_pos.ne']

/-- Full real-line characterization of inner quadratic $G^0$ approximants for
$0 < \varphi \le \pi / 2$: `quadraticG0Curve φ ξ` is an inner approximant if and only if
$-2 - \cos\varphi \le \xi \le 2 - \cos\varphi$. -/
theorem isInnerApprox_quadraticG0Curve_iff_Icc {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (ξ : ℝ) :
    IsInnerApprox (quadraticG0Curve φ ξ) ↔
      -2 - Real.cos φ ≤ ξ ∧ ξ ≤ quadraticG0InnerXi φ := by
  have hc := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  rw [quadraticG0InnerXi_def]
  refine ⟨fun hin ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have h0 : simplifiedRadialError (quadraticG0Curve φ ξ) 0 ≤ 0 :=
      (isInnerApprox_def _).mp hin 0 ⟨by norm_num, by norm_num⟩
    rw [simplifiedRadialError_quadraticG0Curve_zero] at h0
    have hsq : (Real.cos φ + ξ) ^ 2 ≤ 2 ^ 2 := by linarith
    obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' hsq (by norm_num)
    exact ⟨by linarith, by linarith⟩
  · rw [isInnerApprox_def]
    intro t ht
    rw [simplifiedRadialError_quadraticG0Curve_eq_convex]
    have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hB : (Real.cos φ + ξ) ^ 2 - 4 ≤ 0 := by nlinarith
    have hEnd : Real.cos φ * ξ - 1 ≤ 0 := by
      have hcξ : Real.cos φ * ξ ≤ Real.cos φ * (2 - Real.cos φ) :=
        mul_le_mul_of_nonneg_left hhi hc
      nlinarith [sq_nonneg (1 - Real.cos φ)]
    have hnum : (1 - t ^ 2) * ((Real.cos φ + ξ) ^ 2 - 4) +
        4 * t ^ 2 * (Real.cos φ * ξ - 1) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht2 hB)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hEnd)
    exact mul_nonpos_of_nonneg_of_nonpos ht2 (div_nonpos_of_nonpos_of_nonneg hnum (by norm_num))

/-- For $0 < \varphi \le \pi / 2$ and $\xi > 0$, `quadraticG0Curve φ ξ` is an inner approximant if
and only if $\xi \le 2 - \cos\varphi$. -/
theorem isInnerApprox_quadraticG0Curve_iff {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ) :
    IsInnerApprox (quadraticG0Curve φ ξ) ↔ ξ ≤ quadraticG0InnerXi φ := by
  have hc := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  rw [isInnerApprox_quadraticG0Curve_iff_Icc hφ₀ hφ₁]
  exact ⟨And.right, fun hhi ↦ ⟨by linarith, hhi⟩⟩

/-- Exact simplified radial error profile
$\psi(t, \xi^\lor) = -(1 - \cos\varphi)^2 t^2 (1 - t^2)$ at $\xi^\lor = 2 - \cos\varphi$. -/
theorem simplifiedRadialError_quadraticG0Inner (φ t : ℝ) :
    simplifiedRadialError (quadraticG0Curve φ (quadraticG0InnerXi φ)) t =
      -(1 - Real.cos φ) ^ 2 * t ^ 2 * (1 - t ^ 2) := by
  rw [simplifiedRadialError_quadraticG0Curve, quadraticG0InnerXi_def]
  ring

/-- For every half-angle $\varphi \in \mathbb{R}$, `quadraticG0Curve φ (quadraticG0InnerXi φ)` is
an inner approximant on $[-1, 1]$. -/
theorem isInnerApprox_quadraticG0Inner (φ : ℝ) :
    IsInnerApprox (quadraticG0Curve φ (quadraticG0InnerXi φ)) := by
  rw [isInnerApprox_def]
  intro t ht
  rw [simplifiedRadialError_quadraticG0Inner]
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hprod : 0 ≤ (1 - Real.cos φ) ^ 2 * t ^ 2 * (1 - t ^ 2) := by positivity
  linarith

/-- For $0 < \varphi \le \pi / 2$, $\xi^\lor = 2 - \cos\varphi$ is the greatest positive parameter
$\xi > 0$ whose quadratic $G^0$ curve is an inner approximant. -/
theorem isGreatest_inner_quadraticG0InnerXi {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsGreatest {ξ : ℝ | 0 < ξ ∧ IsInnerApprox (quadraticG0Curve φ ξ)}
      (quadraticG0InnerXi φ) :=
  ⟨⟨quadraticG0InnerXi_pos hφ₀ hφ₁, isInnerApprox_quadraticG0Inner φ⟩,
    fun _ ⟨hξ, hin⟩ ↦ (isInnerApprox_quadraticG0Curve_iff hφ₀ hφ₁ hξ).mp hin⟩

private lemma one_div_sqrt_two_mem_Icc : (1 / √2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hgt1 : 1 < √2 := by nlinarith
  have hpos : 0 < 1 / √2 := by positivity
  have hlt1 : 1 / √2 < 1 := (div_lt_one (by positivity)).mpr hgt1
  exact ⟨by linarith, hlt1.le⟩

/-- Exact uniform simplified radial error
$\max_{t \in [-1, 1]} |\psi(t, \xi^\lor)| = \frac{(1 - \cos\varphi)^2}{4}$ of the inner quadratic
$G^0$ approximant, attained at $t = 1 / \sqrt{2}$. -/
theorem maxSimplifiedError_quadraticG0Inner (φ : ℝ) :
    maxSimplifiedError (quadraticG0Curve φ (quadraticG0InnerXi φ)) =
      (1 - Real.cos φ) ^ 2 / 4 := by
  have hsq2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  refine maxSimplifiedError_eq_of_bound_and_attained
    (continuous_quadraticG0Curve _ _).continuousOn (fun t ht ↦ ?_)
    one_div_sqrt_two_mem_Icc ?_
  · have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hle : simplifiedRadialError (quadraticG0Curve φ (quadraticG0InnerXi φ)) t ≤ 0 :=
      (isInnerApprox_def _).mp (isInnerApprox_quadraticG0Inner φ) t ht
    rw [abs_of_nonpos hle, simplifiedRadialError_quadraticG0Inner]
    have hgap : (1 - Real.cos φ) ^ 2 / 4 -
        (- (-(1 - Real.cos φ) ^ 2 * t ^ 2 * (1 - t ^ 2))) =
        (1 - Real.cos φ) ^ 2 * (t ^ 2 - 1 / 2) ^ 2 := by ring
    have hnn : 0 ≤ (1 - Real.cos φ) ^ 2 * (t ^ 2 - 1 / 2) ^ 2 := by positivity
    linarith
  · rw [simplifiedRadialError_quadraticG0Inner, hsq2]
    have hval : -(1 - Real.cos φ) ^ 2 * (1 / 2) * (1 - 1 / 2) =
        -((1 - Real.cos φ) ^ 2 / 4) := by ring
    rw [hval, abs_neg, abs_of_nonneg (by positivity)]

/-- Exact uniform radial error
$\max_{t \in [-1, 1]} |\psi_r(t, \xi^\lor)| = 1 - \sqrt{1 - \frac{(1 - \cos\varphi)^2}{4}}$ of the
inner quadratic $G^0$ approximant. -/
theorem maxRadialError_quadraticG0Inner (φ : ℝ) :
    maxRadialError (quadraticG0Curve φ (quadraticG0InnerXi φ)) =
      1 - √(1 - (1 - Real.cos φ) ^ 2 / 4) := by
  rw [maxRadialError_eq_of_isInnerApprox (continuous_quadraticG0Curve _ _).continuousOn
      (isInnerApprox_quadraticG0Inner φ),
    maxSimplifiedError_quadraticG0Inner]

/-- For $0 < \varphi \le \pi / 2$, the Hausdorff distance between the canonical circular arc of
half-angle $\varphi$ and `quadraticG0Curve φ (quadraticG0InnerXi φ)` equals
$1 - \sqrt{1 - \frac{(1 - \cos\varphi)^2}{4}}$. -/
theorem arcHausdorffDist_quadraticG0Inner {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    arcHausdorffDist φ (quadraticG0Curve φ (quadraticG0InnerXi φ)) =
      1 - √(1 - (1 - Real.cos φ) ^ 2 / 4) := by
  rw [arcHausdorffDist_quadraticG0Curve_eq_maxRadialError hφ₀ hφ₁
      (quadraticG0InnerXi_pos hφ₀ hφ₁),
    maxRadialError_quadraticG0Inner]

private lemma maxSimplifiedError_quadraticG0Inner_lt_of_gt_neg_two_sub_cos {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hin : IsInnerApprox (quadraticG0Curve φ ξ))
    (hgt : -2 - Real.cos φ < ξ) (hne : ξ ≠ quadraticG0InnerXi φ) :
    maxSimplifiedError (quadraticG0Curve φ (quadraticG0InnerXi φ)) <
      maxSimplifiedError (quadraticG0Curve φ ξ) := by
  have hc := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hhi := ((isInnerApprox_quadraticG0Curve_iff_Icc hφ₀ hφ₁ ξ).mp hin).2
  have hlt : ξ < quadraticG0InnerXi φ := lt_of_le_of_ne hhi hne
  have hsq2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hdiff : simplifiedRadialError (quadraticG0Curve φ ξ) (1 / √2) -
      simplifiedRadialError (quadraticG0Curve φ (quadraticG0InnerXi φ)) (1 / √2) =
      (ξ - quadraticG0InnerXi φ) * (ξ + 2 + 5 * Real.cos φ) / 16 := by
    rw [simplifiedRadialError_quadraticG0Curve, simplifiedRadialError_quadraticG0Inner,
      quadraticG0InnerXi_def, hsq2]
    ring
  have hfac1 : ξ - quadraticG0InnerXi φ < 0 := sub_neg.mpr hlt
  have hfac2 : 0 < ξ + 2 + 5 * Real.cos φ := by linarith
  have hneg_diff : simplifiedRadialError (quadraticG0Curve φ ξ) (1 / √2) <
      simplifiedRadialError (quadraticG0Curve φ (quadraticG0InnerXi φ)) (1 / √2) := by
    have hmul : (ξ - quadraticG0InnerXi φ) * (ξ + 2 + 5 * Real.cos φ) < 0 :=
      mul_neg_of_neg_of_pos hfac1 hfac2
    linarith
  have hval_inner : simplifiedRadialError (quadraticG0Curve φ (quadraticG0InnerXi φ)) (1 / √2) =
      -((1 - Real.cos φ) ^ 2 / 4) := by
    rw [simplifiedRadialError_quadraticG0Inner, hsq2]; ring
  have hle0 : simplifiedRadialError (quadraticG0Curve φ ξ) (1 / √2) ≤ 0 :=
    (isInnerApprox_def _).mp hin (1 / √2) one_div_sqrt_two_mem_Icc
  have habs_gt : (1 - Real.cos φ) ^ 2 / 4 <
      |simplifiedRadialError (quadraticG0Curve φ ξ) (1 / √2)| := by
    rw [abs_of_nonpos hle0]; linarith
  rw [maxSimplifiedError_quadraticG0Inner]
  exact habs_gt.trans_le (abs_simplifiedRadialError_le_maxSimplifiedError
    (continuous_quadraticG0Curve _ _).continuousOn one_div_sqrt_two_mem_Icc)

/-- Strict global optimality of `quadraticG0InnerXi φ` in `maxSimplifiedError` across all inner
quadratic $G^0$ parameters $\xi > 0$ for $0 < \varphi \le \pi / 2$. -/
theorem quadraticG0Inner_strictly_optimal_simplified {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hin : IsInnerApprox (quadraticG0Curve φ ξ))
    (hne : ξ ≠ quadraticG0InnerXi φ) :
    maxSimplifiedError (quadraticG0Curve φ (quadraticG0InnerXi φ)) <
      maxSimplifiedError (quadraticG0Curve φ ξ) := by
  have hc := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  exact maxSimplifiedError_quadraticG0Inner_lt_of_gt_neg_two_sub_cos hφ₀ hφ₁ hin (by linarith) hne

/-- Strict global optimality of `quadraticG0InnerXi φ` in `maxRadialError` across all inner
quadratic $G^0$ parameters $\xi > 0$ for $0 < \varphi \le \pi / 2$. -/
theorem quadraticG0Inner_strictly_optimal_radial {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hin : IsInnerApprox (quadraticG0Curve φ ξ))
    (hne : ξ ≠ quadraticG0InnerXi φ) :
    maxRadialError (quadraticG0Curve φ (quadraticG0InnerXi φ)) <
      maxRadialError (quadraticG0Curve φ ξ) := by
  rw [maxRadialError_lt_iff_maxSimplifiedError_lt_of_isInnerApprox
    (continuous_quadraticG0Curve _ _).continuousOn
    (continuous_quadraticG0Curve _ _).continuousOn
    (isInnerApprox_quadraticG0Inner φ) hin]
  exact quadraticG0Inner_strictly_optimal_simplified hφ₀ hφ₁ hξ hin hne

private lemma one_le_arcHausdorffDist_neg_two_sub_cos {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    1 ≤ arcHausdorffDist φ (quadraticG0Curve φ (-2 - Real.cos φ)) := by
  let p := quadraticG0Curve φ (-2 - Real.cos φ)
  let C : Set (EuclideanSpace ℝ (Fin 2)) := unitCircularArc '' Icc (-φ) φ
  let P : Set (EuclideanSpace ℝ (Fin 2)) := p '' Icc (-1 : ℝ) 1
  have hC_ne : C.Nonempty := (nonempty_Icc.mpr (by linarith)).image _
  have hP_ne : P.Nonempty := (nonempty_Icc.mpr (by norm_num)).image _
  have hfin : Metric.hausdorffEDist P C ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hP_ne hC_ne
      (isCompact_Icc.image (continuous_quadraticG0Curve _ _)).isBounded
      (isCompact_Icc.image continuous_unitCircularArc).isBounded
  have hp0 : p 0 = planarPoint (-1) 0 := by
    dsimp [p]
    rw [quadraticG0Curve_zero, planarPoint_ext_iff]
    exact ⟨by ring, rfl⟩
  have hinf : 1 ≤ Metric.infDist (p 0) C := by
    refine (Metric.le_infDist hC_ne).mpr fun a ha ↦ ?_
    rcases ha with ⟨α, hα, rfl⟩
    have hcα : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hsq : 1 ≤ dist (p 0) (unitCircularArc α) ^ 2 := by
      rw [dist_eq_norm, hp0, unitCircularArc_def, planarPoint_sub, norm_sq_planarPoint]
      nlinarith [Real.sin_sq_add_cos_sq α]
    nlinarith [dist_nonneg (x := p 0) (y := unitCircularArc α)]
  rw [arcHausdorffDist_def, Metric.hausdorffDist_comm]
  exact hinf.trans
    (Metric.infDist_le_hausdorffDist_of_mem ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩ hfin)

/-- Strict global optimality of `quadraticG0InnerXi φ` in `arcHausdorffDist` across all real
parameters $\xi \in \mathbb{R}$ inducing an inner quadratic $G^0$ approximant for
$0 < \varphi \le \pi / 2$. -/
theorem quadraticG0Inner_strictly_optimal_hausdorff {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hin : IsInnerApprox (quadraticG0Curve φ ξ))
    (hne : ξ ≠ quadraticG0InnerXi φ) :
    arcHausdorffDist φ (quadraticG0Curve φ (quadraticG0InnerXi φ)) <
      arcHausdorffDist φ (quadraticG0Curve φ ξ) := by
  obtain ⟨hlo, _⟩ := (isInnerApprox_quadraticG0Curve_iff_Icc hφ₀ hφ₁ ξ).mp hin
  rcases eq_or_lt_of_le hlo with rfl | hgt
  · have hc0 := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
    have hc1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
    have hrad_pos : 0 < 1 - (1 - Real.cos φ) ^ 2 / 4 := by nlinarith
    have hsqrt_pos : 0 < √(1 - (1 - Real.cos φ) ^ 2 / 4) := Real.sqrt_pos.mpr hrad_pos
    calc arcHausdorffDist φ (quadraticG0Curve φ (quadraticG0InnerXi φ))
        = 1 - √(1 - (1 - Real.cos φ) ^ 2 / 4) := arcHausdorffDist_quadraticG0Inner hφ₀ hφ₁
      _ < 1 := by linarith
      _ ≤ arcHausdorffDist φ (quadraticG0Curve φ (-2 - Real.cos φ)) :=
          one_le_arcHausdorffDist_neg_two_sub_cos hφ₀ hφ₁
  · have hlt_simp :=
      maxSimplifiedError_quadraticG0Inner_lt_of_gt_neg_two_sub_cos hφ₀ hφ₁ hin hgt hne
    have hlt_rad : maxRadialError (quadraticG0Curve φ (quadraticG0InnerXi φ)) <
        maxRadialError (quadraticG0Curve φ ξ) :=
      (maxRadialError_lt_iff_maxSimplifiedError_lt_of_isInnerApprox
        (continuous_quadraticG0Curve _ _).continuousOn
        (continuous_quadraticG0Curve _ _).continuousOn
        (isInnerApprox_quadraticG0Inner φ) hin).mpr hlt_simp
    rw [arcHausdorffDist_quadraticG0Curve_eq_maxRadialError hφ₀ hφ₁
      (quadraticG0InnerXi_pos hφ₀ hφ₁)]
    exact hlt_rad.trans_le
      (maxRadialError_le_arcHausdorffDist hφ₀.le (continuous_quadraticG0Curve _ _).continuousOn)

/-- Curve-level global unique optimality of `quadraticG0Curve φ (quadraticG0InnerXi φ)` in
`arcHausdorffDist` across all abscissa-symmetric planar polynomial $G^0$ inner circular arc
approximants of degree at most $2$ for $0 < \varphi \le \pi / 2$. -/
theorem quadraticG0Inner_unique_optimal_curve {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hdeg : IsPlanarPolyCurveDeg 2 p) (hsym : IsAbscissaSymmetric p)
    (hg0 : IsG0ArcApprox φ p) (hin : IsInnerApprox p)
    (hne : p ≠ quadraticG0Curve φ (quadraticG0InnerXi φ)) :
    arcHausdorffDist φ (quadraticG0Curve φ (quadraticG0InnerXi φ)) < arcHausdorffDist φ p := by
  obtain ⟨ξ, rfl, _⟩ :=
    (isPlanarPolyCurveDeg_two_symm_g0_iff_quadraticG0Curve φ p).mp ⟨hdeg, hsym, hg0⟩
  have hξ_ne : ξ ≠ quadraticG0InnerXi φ := fun h ↦ hne (by rw [h])
  exact quadraticG0Inner_strictly_optimal_hausdorff hφ₀ hφ₁ hin hξ_ne

end QuadraticG0Inner

/-! ### 4. Optimal outer quadratic $G^0$ approximant and semicircle boundary -/

section QuadraticG0Outer

private lemma cos_pos_of_Ioo_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩

/-- The optimal outer quadratic $G^0$ control parameter $\xi^\land(\varphi) = 1 / \cos\varphi$. -/
noncomputable def quadraticG0OuterXi (φ : ℝ) : ℝ := 1 / Real.cos φ

/-- Definitional unfolding of `Papers.arxiv_2401_09129.quadraticG0OuterXi`. -/
lemma quadraticG0OuterXi_def (φ : ℝ) : quadraticG0OuterXi φ = 1 / Real.cos φ := by rfl

/-- For $0 < \varphi < \pi / 2$, `quadraticG0OuterXi φ` is strictly greater than $1$. -/
theorem one_lt_quadraticG0OuterXi {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    1 < quadraticG0OuterXi φ := by
  rw [quadraticG0OuterXi_def]
  exact one_lt_one_div (cos_pos_of_Ioo_pi_div_two hφ₀ hφ₁)
    (cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁.le)

/-- For $0 < \varphi < \pi / 2$, `quadraticG0OuterXi φ` is strictly positive. -/
theorem quadraticG0OuterXi_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    0 < quadraticG0OuterXi φ := lt_trans zero_lt_one (one_lt_quadraticG0OuterXi hφ₀ hφ₁)

/-- For $0 < \varphi < \pi / 2$, `quadraticG0Curve φ ξ` is a $G^1$ circular arc approximant if and
only if $\xi = 1 / \cos\varphi$. -/
theorem isG1ArcApprox_quadraticG0Curve_iff {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (ξ : ℝ) :
    IsG1ArcApprox φ (quadraticG0Curve φ ξ) ↔ ξ = quadraticG0OuterXi φ := by
  have hs := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁.le
  have hc := cos_pos_of_Ioo_pi_div_two hφ₀ hφ₁
  have hc_ne : Real.cos φ ≠ 0 := hc.ne'
  rw [isG1ArcApprox_iff_exists_pos_smul, quadraticG0OuterXi_def]
  refine ⟨fun ⟨_, ⟨c₁, _, hd_neg⟩, _⟩ ↦ ?_, fun hξ ↦ ?_⟩
  · rw [quadraticG0Curve_def, deriv_bezierCurve_two_neg_one, quadraticG0Control_one,
      quadraticG0Control_zero, planarPoint_sub, planarPoint_smul, sub_neg_eq_add,
      planarPoint_ext_iff] at hd_neg
    obtain ⟨hx, hy⟩ := hd_neg
    have hrel : (ξ - Real.cos φ) * Real.cos φ = Real.sin φ ^ 2 := by
      calc (ξ - Real.cos φ) * Real.cos φ
          = (c₁ * Real.cos φ) * Real.sin φ := by rw [hx]; ring
        _ = Real.sin φ ^ 2 := by rw [← hy]; ring
    field_simp [hc_ne]
    linear_combination hrel + Real.sin_sq_add_cos_sq φ
  · rw [hξ]
    refine ⟨isG0ArcApprox_quadraticG0Curve φ (1 / Real.cos φ),
      ⟨Real.sin φ / Real.cos φ, by positivity, ?_⟩,
      ⟨Real.sin φ / Real.cos φ, by positivity, ?_⟩⟩
    · rw [quadraticG0Curve_def, deriv_bezierCurve_two_neg_one, quadraticG0Control_one,
        quadraticG0Control_zero, planarPoint_sub, planarPoint_smul, sub_neg_eq_add,
        planarPoint_ext_iff]
      refine ⟨?_, ?_⟩
      · field_simp [hc_ne]; linear_combination -Real.sin_sq_add_cos_sq φ
      · field_simp [hc_ne]; ring
    · rw [quadraticG0Curve_def, deriv_bezierCurve_two_one, quadraticG0Control_two,
        quadraticG0Control_one, planarPoint_sub, planarPoint_smul, sub_zero, planarPoint_ext_iff]
      refine ⟨?_, ?_⟩
      · field_simp [hc_ne]; linear_combination Real.sin_sq_add_cos_sq φ
      · field_simp [hc_ne]

/-- For $0 < \varphi < \pi / 2$, the optimal outer quadratic $G^0$ curve
`quadraticG0Curve φ (quadraticG0OuterXi φ)` is a $G^1$ circular arc approximant. -/
theorem isG1ArcApprox_quadraticG0Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsG1ArcApprox φ (quadraticG0Curve φ (quadraticG0OuterXi φ)) :=
  (isG1ArcApprox_quadraticG0Curve_iff hφ₀ hφ₁ _).mpr rfl

/-- For $0 < \varphi < \pi / 2$ and every real parameter $\xi \in \mathbb{R}$,
`quadraticG0Curve φ ξ` is an outer approximant if and only if $\xi \ge 1 / \cos\varphi$. -/
theorem isOuterApprox_quadraticG0Curve_iff {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (ξ : ℝ) :
    IsOuterApprox (quadraticG0Curve φ ξ) ↔ quadraticG0OuterXi φ ≤ ξ := by
  have hc := cos_pos_of_Ioo_pi_div_two hφ₀ hφ₁
  rw [quadraticG0OuterXi_def]
  refine ⟨fun hout ↦ ?_, fun hle ↦ ?_⟩
  · let P : ℝ → ℝ := fun t ↦
      ((1 - t ^ 2) * ((Real.cos φ + ξ) ^ 2 - 4) + 4 * t ^ 2 * (Real.cos φ * ξ - 1)) / 4
    have hcont : ContinuousAt P 1 := by fun_prop
    have hP1 : 0 ≤ P 1 := by
      refine nonneg_at_one_of_one_sub_sq_pow_mul_nonneg (m := 1) hcont fun t ht ↦ ?_
      rw [pow_one, ← simplifiedRadialError_quadraticG0Curve_eq_convex]
      exact (isOuterApprox_def _).mp hout t (Ioo_subset_Icc_self ht)
    have hcξ : 1 ≤ Real.cos φ * ξ := by dsimp [P] at hP1; linarith
    exact (div_le_iff₀ hc).mpr (by linarith)
  · rw [isOuterApprox_def]
    intro t ht
    rw [simplifiedRadialError_quadraticG0Curve_eq_convex]
    have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hcξ : 1 ≤ Real.cos φ * ξ := by
      have h1 := (div_le_iff₀ hc).mp hle
      linarith
    have hsum_ge : 2 ≤ Real.cos φ + ξ := by
      have hgap : Real.cos φ + 1 / Real.cos φ - 2 = (1 - Real.cos φ) ^ 2 / Real.cos φ := by
        field_simp [hc.ne']; ring
      have hnn : 0 ≤ (1 - Real.cos φ) ^ 2 / Real.cos φ := by positivity
      linarith
    have hB : 0 ≤ (Real.cos φ + ξ) ^ 2 - 4 := by nlinarith
    have hEnd : 0 ≤ Real.cos φ * ξ - 1 := by linarith
    have hnum : 0 ≤ (1 - t ^ 2) * ((Real.cos φ + ξ) ^ 2 - 4) +
        4 * t ^ 2 * (Real.cos φ * ξ - 1) :=
      add_nonneg (mul_nonneg ht2 hB) (mul_nonneg (by positivity) hEnd)
    positivity

/-- For $0 < \varphi < \pi / 2$, `quadraticG0Curve φ (quadraticG0OuterXi φ)` is an outer
approximant on $[-1, 1]$. -/
theorem isOuterApprox_quadraticG0Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsOuterApprox (quadraticG0Curve φ (quadraticG0OuterXi φ)) :=
  (isOuterApprox_quadraticG0Curve_iff hφ₀ hφ₁ _).mpr le_rfl

/-- For $0 < \varphi < \pi / 2$, $\xi^\land = 1 / \cos\varphi$ is the least real parameter whose
quadratic $G^0$ curve is an outer approximant. -/
theorem isLeast_outer_quadraticG0OuterXi {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsLeast {ξ : ℝ | IsOuterApprox (quadraticG0Curve φ ξ)} (quadraticG0OuterXi φ) :=
  ⟨isOuterApprox_quadraticG0Outer hφ₀ hφ₁,
    fun ξ hout ↦ (isOuterApprox_quadraticG0Curve_iff hφ₀ hφ₁ ξ).mp hout⟩

/-- Exact simplified radial error profile
$\psi(t, \xi^\land) = \frac{(1 - t^2)^2 (1 - \cos^2\varphi)^2}{4\cos^2\varphi}$ at
$\xi^\land = 1 / \cos\varphi$ when $\cos\varphi \ne 0$. -/
theorem simplifiedRadialError_quadraticG0Outer {φ : ℝ} (hc : Real.cos φ ≠ 0) (t : ℝ) :
    simplifiedRadialError (quadraticG0Curve φ (quadraticG0OuterXi φ)) t =
      (1 - t ^ 2) ^ 2 * (1 - Real.cos φ ^ 2) ^ 2 / (4 * Real.cos φ ^ 2) := by
  rw [simplifiedRadialError_quadraticG0Curve, quadraticG0OuterXi_def]
  field_simp [hc]
  ring

/-- Exact uniform simplified radial error
$\max_{t \in [-1, 1]} |\psi(t, \xi^\land)| = \frac{(1 - \cos^2\varphi)^2}{4\cos^2\varphi}$ of the
outer quadratic $G^0$ approximant for $0 < \varphi < \pi / 2$, attained at $t = 0$. -/
theorem maxSimplifiedError_quadraticG0Outer {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    maxSimplifiedError (quadraticG0Curve φ (quadraticG0OuterXi φ)) =
      (1 - Real.cos φ ^ 2) ^ 2 / (4 * Real.cos φ ^ 2) := by
  have hc := cos_pos_of_Ioo_pi_div_two hφ₀ hφ₁
  refine maxSimplifiedError_eq_of_bound_and_attained
    (continuous_quadraticG0Curve _ _).continuousOn (fun t ht ↦ ?_)
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1) ?_
  · rw [simplifiedRadialError_quadraticG0Outer hc.ne', abs_of_nonneg (by positivity)]
    have ht2_nn : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have ht2_le : (1 - t ^ 2) ^ 2 ≤ 1 := by
      have h1 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
      nlinarith
    have hcoeff : 0 ≤ (1 - Real.cos φ ^ 2) ^ 2 / (4 * Real.cos φ ^ 2) := by positivity
    calc (1 - t ^ 2) ^ 2 * (1 - Real.cos φ ^ 2) ^ 2 / (4 * Real.cos φ ^ 2)
        = (1 - t ^ 2) ^ 2 * ((1 - Real.cos φ ^ 2) ^ 2 / (4 * Real.cos φ ^ 2)) := by ring
      _ ≤ 1 * ((1 - Real.cos φ ^ 2) ^ 2 / (4 * Real.cos φ ^ 2)) :=
          mul_le_mul_of_nonneg_right ht2_le hcoeff
      _ = (1 - Real.cos φ ^ 2) ^ 2 / (4 * Real.cos φ ^ 2) := one_mul _
  · rw [simplifiedRadialError_quadraticG0Outer hc.ne']
    have h0 : (1 - (0 : ℝ) ^ 2) ^ 2 * (1 - Real.cos φ ^ 2) ^ 2 / (4 * Real.cos φ ^ 2) =
        (1 - Real.cos φ ^ 2) ^ 2 / (4 * Real.cos φ ^ 2) := by ring
    rw [h0, abs_of_nonneg (by positivity)]

/-- Exact uniform radial error
$\max_{t \in [-1, 1]} |\psi_r(t, \xi^\land)| = \frac{(1 - \cos\varphi)^2}{2\cos\varphi}$ of the
outer quadratic $G^0$ approximant for $0 < \varphi < \pi / 2$. -/
theorem maxRadialError_quadraticG0Outer {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    maxRadialError (quadraticG0Curve φ (quadraticG0OuterXi φ)) =
      (1 - Real.cos φ) ^ 2 / (2 * Real.cos φ) := by
  have hc := cos_pos_of_Ioo_pi_div_two hφ₀ hφ₁
  rw [maxRadialError_eq_of_isOuterApprox (continuous_quadraticG0Curve _ _).continuousOn
      (isOuterApprox_quadraticG0Outer hφ₀ hφ₁),
    maxSimplifiedError_quadraticG0Outer hφ₀ hφ₁]
  have hsq : 1 + (1 - Real.cos φ ^ 2) ^ 2 / (4 * Real.cos φ ^ 2) =
      ((1 + Real.cos φ ^ 2) / (2 * Real.cos φ)) ^ 2 := by
    field_simp [hc.ne']; ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  field_simp [hc.ne']; ring

/-- For $0 < \varphi < \pi / 2$, the Hausdorff distance between the canonical circular arc of
half-angle $\varphi$ and `quadraticG0Curve φ (quadraticG0OuterXi φ)` equals
$\frac{(1 - \cos\varphi)^2}{2\cos\varphi}$. -/
theorem arcHausdorffDist_quadraticG0Outer {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    arcHausdorffDist φ (quadraticG0Curve φ (quadraticG0OuterXi φ)) =
      (1 - Real.cos φ) ^ 2 / (2 * Real.cos φ) := by
  rw [arcHausdorffDist_quadraticG0Curve_eq_maxRadialError hφ₀ hφ₁.le
      (quadraticG0OuterXi_pos hφ₀ hφ₁),
    maxRadialError_quadraticG0Outer hφ₀ hφ₁]

/-- Strict global optimality of `quadraticG0OuterXi φ` in `maxSimplifiedError` across all real
parameters $\xi \in \mathbb{R}$ inducing an outer quadratic $G^0$ approximant for
$0 < \varphi < \pi / 2$. -/
theorem quadraticG0Outer_strictly_optimal_simplified {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hout : IsOuterApprox (quadraticG0Curve φ ξ))
    (hne : ξ ≠ quadraticG0OuterXi φ) :
    maxSimplifiedError (quadraticG0Curve φ (quadraticG0OuterXi φ)) <
      maxSimplifiedError (quadraticG0Curve φ ξ) := by
  have hc := cos_pos_of_Ioo_pi_div_two hφ₀ hφ₁
  have hle := (isOuterApprox_quadraticG0Curve_iff hφ₀ hφ₁ ξ).mp hout
  have hlt : quadraticG0OuterXi φ < ξ := lt_of_le_of_ne hle hne.symm
  have hξ_pos : 0 < ξ := lt_trans (quadraticG0OuterXi_pos hφ₀ hφ₁) hlt
  have hmono := strictMonoOn_simplifiedRadialError_quadraticG0Curve_Ici hφ₀ hφ₁.le
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)
    (quadraticG0OuterXi_pos hφ₀ hφ₁).le hξ_pos.le hlt
  have hval0 : simplifiedRadialError (quadraticG0Curve φ (quadraticG0OuterXi φ)) 0 =
      maxSimplifiedError (quadraticG0Curve φ (quadraticG0OuterXi φ)) := by
    rw [simplifiedRadialError_quadraticG0Outer hc.ne', maxSimplifiedError_quadraticG0Outer hφ₀ hφ₁]
    ring
  have hge0 : 0 ≤ simplifiedRadialError (quadraticG0Curve φ ξ) 0 :=
    (isOuterApprox_def _).mp hout 0 ⟨by norm_num, by norm_num⟩
  calc maxSimplifiedError (quadraticG0Curve φ (quadraticG0OuterXi φ))
      = simplifiedRadialError (quadraticG0Curve φ (quadraticG0OuterXi φ)) 0 := hval0.symm
    _ < simplifiedRadialError (quadraticG0Curve φ ξ) 0 := hmono
    _ ≤ |simplifiedRadialError (quadraticG0Curve φ ξ) 0| := le_abs_self _
    _ ≤ maxSimplifiedError (quadraticG0Curve φ ξ) :=
        abs_simplifiedRadialError_le_maxSimplifiedError
          (continuous_quadraticG0Curve _ _).continuousOn ⟨by norm_num, by norm_num⟩

/-- Strict global optimality of `quadraticG0OuterXi φ` in `maxRadialError` across all real
parameters $\xi \in \mathbb{R}$ inducing an outer quadratic $G^0$ approximant for
$0 < \varphi < \pi / 2$. -/
theorem quadraticG0Outer_strictly_optimal_radial {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hout : IsOuterApprox (quadraticG0Curve φ ξ))
    (hne : ξ ≠ quadraticG0OuterXi φ) :
    maxRadialError (quadraticG0Curve φ (quadraticG0OuterXi φ)) <
      maxRadialError (quadraticG0Curve φ ξ) := by
  rw [maxRadialError_lt_iff_maxSimplifiedError_lt_of_isOuterApprox
    (continuous_quadraticG0Curve _ _).continuousOn
    (continuous_quadraticG0Curve _ _).continuousOn
    (isOuterApprox_quadraticG0Outer hφ₀ hφ₁) hout]
  exact quadraticG0Outer_strictly_optimal_simplified hφ₀ hφ₁ hout hne

/-- Strict global optimality of `quadraticG0OuterXi φ` in `arcHausdorffDist` across all real
parameters $\xi \in \mathbb{R}$ inducing an outer quadratic $G^0$ approximant for
$0 < \varphi < \pi / 2$. -/
theorem quadraticG0Outer_strictly_optimal_hausdorff {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hout : IsOuterApprox (quadraticG0Curve φ ξ))
    (hne : ξ ≠ quadraticG0OuterXi φ) :
    arcHausdorffDist φ (quadraticG0Curve φ (quadraticG0OuterXi φ)) <
      arcHausdorffDist φ (quadraticG0Curve φ ξ) := by
  rw [arcHausdorffDist_quadraticG0Curve_eq_maxRadialError hφ₀ hφ₁.le
      (quadraticG0OuterXi_pos hφ₀ hφ₁)]
  exact (quadraticG0Outer_strictly_optimal_radial hφ₀ hφ₁ hout hne).trans_le
    (maxRadialError_le_arcHausdorffDist hφ₀.le (continuous_quadraticG0Curve _ _).continuousOn)

/-- Curve-level global unique optimality of `quadraticG0Curve φ (quadraticG0OuterXi φ)` in
`maxSimplifiedError`, `maxRadialError`, and `arcHausdorffDist` across all abscissa-symmetric planar
polynomial $G^0$ outer circular arc approximants of degree at most $2$ ($0 < \varphi < \pi / 2$). -/
theorem quadraticG0Outer_unique_optimal_curve {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hdeg : IsPlanarPolyCurveDeg 2 p) (hsym : IsAbscissaSymmetric p)
    (hg0 : IsG0ArcApprox φ p) (hout : IsOuterApprox p)
    (hne : p ≠ quadraticG0Curve φ (quadraticG0OuterXi φ)) :
    maxSimplifiedError (quadraticG0Curve φ (quadraticG0OuterXi φ)) < maxSimplifiedError p ∧
      maxRadialError (quadraticG0Curve φ (quadraticG0OuterXi φ)) < maxRadialError p ∧
      arcHausdorffDist φ (quadraticG0Curve φ (quadraticG0OuterXi φ)) < arcHausdorffDist φ p := by
  obtain ⟨ξ, rfl, _⟩ :=
    (isPlanarPolyCurveDeg_two_symm_g0_iff_quadraticG0Curve φ p).mp ⟨hdeg, hsym, hg0⟩
  have hξ_ne : ξ ≠ quadraticG0OuterXi φ := fun h ↦ hne (by rw [h])
  exact ⟨quadraticG0Outer_strictly_optimal_simplified hφ₀ hφ₁ hout hξ_ne,
    quadraticG0Outer_strictly_optimal_radial hφ₀ hφ₁ hout hξ_ne,
    quadraticG0Outer_strictly_optimal_hausdorff hφ₀ hφ₁ hout hξ_ne⟩

/-- At the semicircle boundary $\varphi = \pi / 2$, no real parameter $\xi \in \mathbb{R}$ makes
`quadraticG0Curve (Real.pi / 2) ξ` an outer approximant. -/
theorem not_exists_isOuterApprox_quadraticG0Curve_pi_div_two :
    ¬ ∃ ξ : ℝ, IsOuterApprox (quadraticG0Curve (Real.pi / 2) ξ) := by
  rintro ⟨ξ, hout⟩
  let P : ℝ → ℝ := fun t ↦
    ((1 - t ^ 2) * ((Real.cos (Real.pi / 2) + ξ) ^ 2 - 4) +
      4 * t ^ 2 * (Real.cos (Real.pi / 2) * ξ - 1)) / 4
  have hcont : ContinuousAt P 1 := by fun_prop
  have hP1 : 0 ≤ P 1 := by
    refine nonneg_at_one_of_one_sub_sq_pow_mul_nonneg (m := 1) hcont fun t ht ↦ ?_
    rw [pow_one, ← simplifiedRadialError_quadraticG0Curve_eq_convex]
    exact (isOuterApprox_def _).mp hout t (Ioo_subset_Icc_self ht)
  dsimp [P] at hP1
  rw [Real.cos_pi_div_two] at hP1
  norm_num at hP1

/-- At the semicircle boundary $\varphi = \pi / 2$, there is no abscissa-symmetric planar
polynomial $G^0$ outer circular arc approximant of degree at most $2$. -/
theorem not_exists_quadraticG0_outer_curve_pi_div_two :
    ¬ ∃ p : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPlanarPolyCurveDeg 2 p ∧ IsAbscissaSymmetric p ∧
        IsG0ArcApprox (Real.pi / 2) p ∧ IsOuterApprox p := by
  rintro ⟨p, hdeg, hsym, hg0, hout⟩
  obtain ⟨ξ, rfl, _⟩ :=
    (isPlanarPolyCurveDeg_two_symm_g0_iff_quadraticG0Curve (Real.pi / 2) p).mp ⟨hdeg, hsym, hg0⟩
  exact not_exists_isOuterApprox_quadraticG0Curve_pi_div_two ⟨ξ, hout⟩

end QuadraticG0Outer

end Papers.arxiv_2401_09129
