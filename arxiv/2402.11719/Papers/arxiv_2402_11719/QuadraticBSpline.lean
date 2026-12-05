module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhinanda Chandra, Ryota Hashimoto, Ken
   Kamrin, Kenichi Soga, "Mixed material point method formulation, stabilization, and validation
   for a unified analysis of free-surface and seepage flow", arXiv:2402.11719 (v1),
   https://arxiv.org/abs/2402.11719, DOI: https://doi.org/10.1016/j.jcp.2024.113457. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Zero-Centered Quadratic B-Spline Basis Functions and Spatial Interpolation

This module formalizes the univariate and multidimensional internal zero-centered quadratic B-spline
basis functions, analytical gradients, lattice partition-of-unity and affine reproduction laws,
boundary truncation defect, nodal volume integration, and equal-order finite element spatial
interpolation from Section 2.3, Section 2.5, and Appendix B of Bodhinanda Chandra, Ryota Hashimoto,
Ken Kamrin, and Kenichi Soga, *Mixed material point method formulation, stabilization, and
validation for a unified analysis of free-surface and seepage flow* (`arXiv:2402.11719v1`) under
standard Lean axioms.

## Main declarations

* `quadBSpline1D` (`quadBSpline1D_def`, `quadBSpline1D_neg`, `quadBSpline1D_nonneg`,
  `quadBSpline1D_le_three_quarters`, `quadBSpline1D_pos_iff`, `quadBSpline1D_eq_zero_iff`): the
  zero-centered univariate quadratic B-spline kernel $w(\xi)$ supported on $(-3 / 2, 3 / 2)$.
* `quadBSpline1DDeriv` (`quadBSpline1DDeriv_def`, `quadBSpline1DDeriv_neg`,
  `hasDerivAt_quadBSpline1D`, `deriv_quadBSpline1D`, `continuous_quadBSpline1DDeriv`,
  `contDiff_quadBSpline1D`, `not_differentiableAt_quadBSpline1DDeriv_half`,
  `not_contDiff_two_quadBSpline1D`): piecewise-linear analytical derivative $w'(\xi)$ establishing
  sharp global $C^1 \setminus C^2$ regularity across the knots $\{0, \pm 1 / 2, \pm 3 / 2\}$.
* `intervalIntegral_quadBSpline1D`, `integrable_quadBSpline1D`, and `integral_quadBSpline1D`:
  exact normalization $\int_{-3/2}^{3/2} w(\xi)\,\mathrm{d}\xi = \int_{\mathbb{R}} w(\xi)\,
  \mathrm{d}\xi = 1$.
* `quadBSpline1D_stencil_sum`, `quadBSpline1D_stencil_linear`, `quadBSpline1DDeriv_stencil_sum`,
  `quadBSpline1DDeriv_stencil_linear`, `tsum_quadBSpline1D_lattice`,
  `tsum_affine_mul_quadBSpline1D_lattice`, and `tsum_affine_mul_quadBSpline1DDeriv_lattice`:
  three-node stencil algebraic completeness on $[-1 / 2, 1 / 2]$ and infinite-lattice
  ($h\mathbb{Z}$) partition of unity, affine field reproduction, and exact derivative reproduction
  for $h > 0$.
* `tsum_quadBSpline1D_nat_of_mem_Ico`, `tsum_quadBSpline1D_nat_lt_one`, and
  `tsum_quadBSpline1D_nat_of_half_le`: half-line boundary truncation defect
  $\sum_{k=0}^\infty w((x - k h) / h) = 1 - \frac{1}{2}(x / h - 1 / 2)^2 < 1$ on $[0, h / 2)$ vs.
  exact unity on $[h / 2, \infty)$, explaining why weighted-least-squares kernel correction is
  invoked near domain boundaries.
* `quadBSplineBasis`, `quadBSplinePartial`, and `quadBSplineGrad` (`quadBSplineBasis_nonneg`,
  `quadBSplineBasis_le`, `quadBSplineBasis_pos_iff`, `contDiff_quadBSplineBasis`,
  `hasFDerivAt_quadBSplineBasis`, `fderiv_quadBSplineBasis_single`, `integrable_quadBSplineBasis`,
  `integral_quadBSplineBasis`): $d$-dimensional tensor-product quadratic B-spline basis function
  $S_I(\mathbf{x})$, directional partial derivatives $\partial S_I / \partial x_\alpha$, spatial
  gradient $\nabla S_I(\mathbf{x})$, support box of half-width $1.5|h|$, global $C^1$ regularity,
  and nodal volume $\int_{\mathbb{R}^d} S_I(\mathbf{x})\,\mathrm{d}\mathbf{x} = h^d$.
* `nodalScalarInterp` and `nodalVecInterp` (`nodalScalarInterp_const`, `nodalVecInterp_const`,
  `nodalVecInterp_affine`, `fderiv_nodalScalarInterp_quadBSplineBasis`): equal-order nodal scalar
  and vector finite element interpolation operators, linearity, constant/affine reproduction, convex
  bounds under nonnegative partitions of unity, and interpolated porosity gradient formula.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2402.11719v1`):
* Section 2.3 (`\label{subsec:spatial_disc}`, `\label{eq:fe_interpolation}`,
  `\label{eq:shape function_u}`, `\label{eq:shape function_p}`, lines 318–336):
  `nodalVecInterp`, `nodalScalarInterp`, `nodalVecInterp_const`, `nodalScalarInterp_const`.
* Section 2.5 (`\label{subsec:porosity_field}`, `\label{eq:nodal_porosity}`, lines 391–403):
  `integral_quadBSplineBasis`, `contDiff_quadBSplineBasis`,
  `not_differentiableAt_quadBSpline1DDeriv_half`, `quadBSplineBasis_pos_iff`,
  `fderiv_nodalScalarInterp_quadBSplineBasis`.
* Appendix B (`\label{app:basis_funct_it_kc}`, `\label{eq:bspline_func}`,
  `\label{eq:bspline_func_grad}`, `\label{al:iterative_kc}`, lines 1455–1478, 1516, 1528–1534):
  `quadBSpline1D`, `quadBSpline1DDeriv`, `quadBSplineBasis`, `quadBSplinePartial`,
  `fderiv_quadBSplineBasis_single`, `tsum_quadBSpline1D_lattice`,
  `tsum_affine_mul_quadBSpline1D_lattice`, `tsum_quadBSpline1D_nat_of_mem_Ico`,
  `tsum_quadBSpline1D_nat_lt_one`.

-/

public section

open Filter Finset MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2402_11719

/-! ### Univariate zero-centered quadratic B-spline and analytical derivative -/

/-- Univariate internal zero-centered quadratic B-spline kernel $w : \mathbb{R} \to \mathbb{R}$
defined piecewise by $-|\xi|^2 + 3 / 4$ on $|\xi| < 1 / 2$,
$\frac{1}{2}|\xi|^2 - \frac{3}{2}|\xi| + \frac{9}{8}$ on $1 / 2 \le |\xi| < 3 / 2$, and $0$ for
$|\xi| \ge 3 / 2$. -/
def quadBSpline1D (ξ : ℝ) : ℝ :=
  if |ξ| < 1 / 2 then -|ξ| ^ 2 + 3 / 4
  else if |ξ| < 3 / 2 then (1 / 2) * |ξ| ^ 2 - (3 / 2) * |ξ| + 9 / 8
  else 0

/-- Analytical first derivative $w' : \mathbb{R} \to \mathbb{R}$ of `quadBSpline1D`, equal to
$-2\xi$ on $|\xi| < 1 / 2$, $\mathrm{sgn}(\xi)(|\xi| - 3 / 2)$ on $1 / 2 \le |\xi| < 3 / 2$, and
$0$ for $|\xi| \ge 3 / 2$. -/
def quadBSpline1DDeriv (ξ : ℝ) : ℝ :=
  if |ξ| < 1 / 2 then -2 * ξ
  else if |ξ| < 3 / 2 then Real.sign ξ * (|ξ| - 3 / 2)
  else 0

theorem quadBSpline1D_def (ξ : ℝ) :
    quadBSpline1D ξ =
      if |ξ| < 1 / 2 then -|ξ| ^ 2 + 3 / 4
      else if |ξ| < 3 / 2 then (1 / 2) * |ξ| ^ 2 - (3 / 2) * |ξ| + 9 / 8
      else 0 := by rfl

theorem quadBSpline1DDeriv_def (ξ : ℝ) :
    quadBSpline1DDeriv ξ =
      if |ξ| < 1 / 2 then -2 * ξ
      else if |ξ| < 3 / 2 then Real.sign ξ * (|ξ| - 3 / 2)
      else 0 := by rfl

/-- `quadBSpline1D` is an even function on $\mathbb{R}$. -/
@[simp, grind =]
theorem quadBSpline1D_neg (ξ : ℝ) : quadBSpline1D (-ξ) = quadBSpline1D ξ := by
  simp [quadBSpline1D]

/-- `quadBSpline1DDeriv` is an odd function on $\mathbb{R}$. -/
@[simp, grind =]
theorem quadBSpline1DDeriv_neg (ξ : ℝ) : quadBSpline1DDeriv (-ξ) = -quadBSpline1DDeriv ξ := by
  simp only [quadBSpline1DDeriv, abs_neg, Real.sign_neg]
  split_ifs <;> ring

@[simp, grind =]
theorem quadBSpline1D_zero : quadBSpline1D 0 = 3 / 4 := by norm_num [quadBSpline1D]

/-- Evaluation of `quadBSpline1D` at the right inner knot $1 / 2$. -/
@[grind =]
theorem quadBSpline1D_half : quadBSpline1D (1 / 2) = 1 / 2 := by norm_num [quadBSpline1D]

@[simp, grind =]
theorem quadBSpline1D_inv_two : quadBSpline1D 2⁻¹ = 2⁻¹ := by norm_num [quadBSpline1D]

/-- Evaluation of `quadBSpline1D` at the left inner knot $-1 / 2$. -/
@[grind =]
theorem quadBSpline1D_neg_half : quadBSpline1D (-1 / 2) = 1 / 2 := by norm_num [quadBSpline1D]

@[simp, grind =]
theorem quadBSpline1D_three_halves : quadBSpline1D (3 / 2) = 0 := by norm_num [quadBSpline1D]

/-- Evaluation of `quadBSpline1D` at the left support boundary $-3 / 2$. -/
@[grind =]
theorem quadBSpline1D_neg_three_halves : quadBSpline1D (-3 / 2) = 0 := by norm_num [quadBSpline1D]

@[simp, grind =]
theorem quadBSpline1DDeriv_zero : quadBSpline1DDeriv 0 = 0 := by norm_num [quadBSpline1DDeriv]

/-- Evaluation of `quadBSpline1DDeriv` at the right inner knot $1 / 2$. -/
@[grind =]
theorem quadBSpline1DDeriv_half : quadBSpline1DDeriv (1 / 2) = -1 := by
  rw [quadBSpline1DDeriv, Real.sign_of_pos (by norm_num)]
  norm_num

@[simp, grind =]
theorem quadBSpline1DDeriv_inv_two : quadBSpline1DDeriv 2⁻¹ = -1 := by
  simpa using quadBSpline1DDeriv_half

/-- Evaluation of `quadBSpline1DDeriv` at the left inner knot $-1 / 2$. -/
@[grind =]
theorem quadBSpline1DDeriv_neg_half : quadBSpline1DDeriv (-1 / 2) = 1 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, quadBSpline1DDeriv_neg, quadBSpline1DDeriv_half]
  ring

@[simp, grind =]
theorem quadBSpline1DDeriv_three_halves : quadBSpline1DDeriv (3 / 2) = 0 := by
  norm_num [quadBSpline1DDeriv]

/-- Evaluation of `quadBSpline1DDeriv` at the left support boundary $-3 / 2$. -/
@[grind =]
theorem quadBSpline1DDeriv_neg_three_halves : quadBSpline1DDeriv (-3 / 2) = 0 := by
  norm_num [quadBSpline1DDeriv]

private lemma abs_le_half_of_mem_Icc {ξ : ℝ} (hξ : ξ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    |ξ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hξ.1], hξ.2⟩

/-- Closed-form polynomial representation of `quadBSpline1D` on $[-1 / 2, 1 / 2]$. -/
theorem quadBSpline1D_eq_central {ξ : ℝ} (hξ : |ξ| ≤ 1 / 2) :
    quadBSpline1D ξ = -ξ ^ 2 + 3 / 4 := by
  rcases lt_or_eq_of_le hξ with hlt | heq
  · rw [quadBSpline1D, ite_eq_left hlt, sq_abs]
  · have hnlt : ¬ |ξ| < 1 / 2 := by linarith
    have hlt2 : |ξ| < 3 / 2 := by linarith
    have hsq : ξ ^ 2 = (1 / 2) ^ 2 := by rw [← sq_abs, heq]
    rw [quadBSpline1D, ite_eq_right hnlt, ite_eq_left hlt2, heq, hsq]
    norm_num

/-- Factored quadratic representation of `quadBSpline1D` on $1 / 2 \le |\xi| \le 3 / 2$. -/
theorem quadBSpline1D_eq_outer {ξ : ℝ} (h₁ : 1 / 2 ≤ |ξ|) (h₂ : |ξ| ≤ 3 / 2) :
    quadBSpline1D ξ = (1 / 2) * (|ξ| - 3 / 2) ^ 2 := by
  have hnlt : ¬ |ξ| < 1 / 2 := not_lt.mpr h₁
  rcases lt_or_eq_of_le h₂ with hlt | heq
  · rw [quadBSpline1D, ite_eq_right hnlt, ite_eq_left hlt]
    ring
  · have hnlt2 : ¬ |ξ| < 3 / 2 := by linarith
    rw [quadBSpline1D, ite_eq_right hnlt, ite_eq_right hnlt2, heq]
    norm_num

/-- `quadBSpline1D` vanishes identically for $|\xi| \ge 3 / 2$. -/
theorem quadBSpline1D_of_three_halves_le {ξ : ℝ} (hξ : 3 / 2 ≤ |ξ|) :
    quadBSpline1D ξ = 0 := by
  rw [quadBSpline1D, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hξ)]

/-- Closed-form linear representation of `quadBSpline1DDeriv` on $[-1 / 2, 1 / 2]$. -/
theorem quadBSpline1DDeriv_eq_central {ξ : ℝ} (hξ : |ξ| ≤ 1 / 2) :
    quadBSpline1DDeriv ξ = -2 * ξ := by
  rcases lt_or_eq_of_le hξ with hlt | heq
  · rw [quadBSpline1DDeriv, ite_eq_left hlt]
  · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp heq with rfl | rfl
    · rw [quadBSpline1DDeriv_half]; ring
    · rw [quadBSpline1DDeriv_neg, quadBSpline1DDeriv_half]; ring

/-- Closed-form linear representation of `quadBSpline1DDeriv` on $[1 / 2, 3 / 2]$. -/
theorem quadBSpline1DDeriv_eq_right {ξ : ℝ} (h₁ : 1 / 2 ≤ ξ) (h₂ : ξ ≤ 3 / 2) :
    quadBSpline1DDeriv ξ = ξ - 3 / 2 := by
  have habs : |ξ| = ξ := abs_of_nonneg (by linarith)
  have hnlt : ¬ |ξ| < 1 / 2 := by linarith
  rcases lt_or_eq_of_le h₂ with hlt | rfl
  · have hlt' : |ξ| < 3 / 2 := by linarith
    rw [quadBSpline1DDeriv, ite_eq_right hnlt, ite_eq_left hlt', Real.sign_of_pos (by linarith),
      habs, one_mul]
  · simp

/-- Closed-form linear representation of `quadBSpline1DDeriv` on $[-3 / 2, -1 / 2]$. -/
theorem quadBSpline1DDeriv_eq_left {ξ : ℝ} (h₁ : -3 / 2 ≤ ξ) (h₂ : ξ ≤ -1 / 2) :
    quadBSpline1DDeriv ξ = ξ + 3 / 2 := by
  have h := quadBSpline1DDeriv_eq_right (ξ := -ξ) (by linarith) (by linarith)
  rw [quadBSpline1DDeriv_neg] at h
  linarith

/-- `quadBSpline1DDeriv` vanishes identically for $|\xi| \ge 3 / 2$. -/
theorem quadBSpline1DDeriv_of_three_halves_le {ξ : ℝ} (hξ : 3 / 2 ≤ |ξ|) :
    quadBSpline1DDeriv ξ = 0 := by
  rw [quadBSpline1DDeriv, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hξ)]

/-- The univariate quadratic B-spline kernel is everywhere nonnegative. -/
theorem quadBSpline1D_nonneg (ξ : ℝ) : 0 ≤ quadBSpline1D ξ := by
  by_cases h1 : |ξ| < 1 / 2
  · rw [quadBSpline1D_eq_central h1.le]
    have hsq : ξ ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg ξ]) h1.le
    linarith
  · by_cases h2 : |ξ| < 3 / 2
    · rw [quadBSpline1D_eq_outer (not_lt.mp h1) h2.le]; positivity
    · rw [quadBSpline1D_of_three_halves_le (not_lt.mp h2)]

/-- The univariate quadratic B-spline kernel is bounded above by its peak value $3 / 4$ at $0$. -/
theorem quadBSpline1D_le_three_quarters (ξ : ℝ) : quadBSpline1D ξ ≤ 3 / 4 := by
  by_cases h1 : |ξ| < 1 / 2
  · rw [quadBSpline1D_eq_central h1.le]; nlinarith [sq_nonneg ξ]
  · by_cases h2 : |ξ| < 3 / 2
    · rw [quadBSpline1D_eq_outer (not_lt.mp h1) h2.le]; nlinarith [not_lt.mp h1, h2.le]
    · rw [quadBSpline1D_of_three_halves_le (not_lt.mp h2)]; norm_num

/-- `quadBSpline1D ξ` is strictly positive if and only if $|\xi| < 3 / 2$. -/
@[simp, grind =]
theorem quadBSpline1D_pos_iff {ξ : ℝ} : 0 < quadBSpline1D ξ ↔ |ξ| < 3 / 2 := by
  refine ⟨fun hpos ↦ by_contra fun hge ↦ ?_, fun hlt ↦ ?_⟩
  · rw [quadBSpline1D_of_three_halves_le (not_lt.mp hge)] at hpos; exact lt_irrefl 0 hpos
  · by_cases h1 : |ξ| < 1 / 2
    · rw [quadBSpline1D_eq_central h1.le]
      have hsq : ξ ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ξ]) h1.le
      linarith
    · rw [quadBSpline1D_eq_outer (not_lt.mp h1) hlt.le]
      have hne : |ξ| - 3 / 2 ≠ 0 := by linarith
      positivity

/-- `quadBSpline1D ξ` vanishes if and only if $|\xi| \ge 3 / 2$. -/
@[simp, grind =]
theorem quadBSpline1D_eq_zero_iff {ξ : ℝ} : quadBSpline1D ξ = 0 ↔ 3 / 2 ≤ |ξ| := by
  rw [← not_lt, ← quadBSpline1D_pos_iff]
  exact ⟨fun h hp ↦ h.symm.not_lt hp, fun h ↦ le_antisymm (le_of_not_gt h) (quadBSpline1D_nonneg ξ)⟩

/-! ### Global $C^1 \setminus C^2$ regularity and exact normalization -/

private lemma hasDerivWithinAt_quadBSpline1D_central {ξ : ℝ} (hξ : ξ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivWithinAt quadBSpline1D (quadBSpline1DDeriv ξ) (Icc (-1 / 2 : ℝ) (1 / 2)) ξ := by
  have habs := abs_le_half_of_mem_Icc hξ
  have hp : HasDerivAt (fun t : ℝ ↦ -t ^ 2 + 3 / 4) (-2 * ξ) ξ :=
    (((hasDerivAt_pow 2 ξ).neg).add_const (3 / 4 : ℝ)).congr_deriv (by ring)
  rw [quadBSpline1DDeriv_eq_central habs]
  exact hp.hasDerivWithinAt.congr
    (fun t ht ↦ quadBSpline1D_eq_central (abs_le_half_of_mem_Icc ht))
    (quadBSpline1D_eq_central habs)

private lemma hasDerivWithinAt_quadBSpline1D_right {ξ : ℝ} (hξ : ξ ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    HasDerivWithinAt quadBSpline1D (quadBSpline1DDeriv ξ) (Icc (1 / 2 : ℝ) (3 / 2)) ξ := by
  have hp : HasDerivAt (fun t : ℝ ↦ (1 / 2) * (t - 3 / 2) ^ 2) (ξ - 3 / 2) ξ :=
    ((((hasDerivAt_id' ξ).sub_const (3 / 2 : ℝ)).fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)
  rw [quadBSpline1DDeriv_eq_right hξ.1 hξ.2]
  refine hp.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
  · rw [quadBSpline1D_eq_outer (le_trans ht.1 (le_abs_self t))
      (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.2), abs_of_nonneg (by linarith [ht.1])]
  · rw [quadBSpline1D_eq_outer (le_trans hξ.1 (le_abs_self ξ))
      (by rw [abs_of_nonneg (by linarith [hξ.1])]; exact hξ.2), abs_of_nonneg (by linarith [hξ.1])]

private lemma hasDerivWithinAt_quadBSpline1D_farRight {ξ : ℝ} (hξ : ξ ∈ Ici (3 / 2 : ℝ)) :
    HasDerivWithinAt quadBSpline1D (quadBSpline1DDeriv ξ) (Ici (3 / 2 : ℝ)) ξ := by
  have habs : 3 / 2 ≤ |ξ| := le_trans hξ (le_abs_self ξ)
  rw [quadBSpline1DDeriv_of_three_halves_le habs]
  exact (hasDerivWithinAt_const ξ (Ici (3 / 2 : ℝ)) (0 : ℝ)).congr
    (fun t ht ↦ quadBSpline1D_of_three_halves_le (le_trans ht (le_abs_self t)))
    (quadBSpline1D_of_three_halves_le habs)

private lemma hasDerivAt_quadBSpline1D_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) :
    HasDerivAt quadBSpline1D (quadBSpline1DDeriv ξ) ξ := by
  rcases lt_trichotomy ξ (1 / 2) with hlt1 | rfl | hgt1
  · exact (hasDerivWithinAt_quadBSpline1D_central ⟨by linarith, hlt1.le⟩).hasDerivAt
      (Icc_mem_nhds (by linarith) hlt1)
  · have hL := hasDerivWithinAt_quadBSpline1D_central (ξ := 1 / 2) ⟨by norm_num, le_rfl⟩
    have hR := hasDerivWithinAt_quadBSpline1D_right (ξ := 1 / 2) ⟨le_rfl, by norm_num⟩
    have hunion : Icc (-1 / 2 : ℝ) (3 / 2) ⊆ Icc (-1 / 2) (1 / 2) ∪ Icc (1 / 2) (3 / 2) :=
      fun t ht ↦ (le_total t (1 / 2)).imp (fun h ↦ ⟨ht.1, h⟩) (fun h ↦ ⟨h, ht.2⟩)
    exact ((hL.union hR).mono hunion).hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
  · rcases lt_trichotomy ξ (3 / 2) with hlt2 | rfl | hgt2
    · exact (hasDerivWithinAt_quadBSpline1D_right ⟨hgt1.le, hlt2.le⟩).hasDerivAt
        (Icc_mem_nhds hgt1 hlt2)
    · have hL := hasDerivWithinAt_quadBSpline1D_right (ξ := 3 / 2) ⟨by norm_num, le_rfl⟩
      have hR := hasDerivWithinAt_quadBSpline1D_farRight (ξ := 3 / 2) le_rfl
      have hunion : Ici (1 / 2 : ℝ) ⊆ Icc (1 / 2) (3 / 2) ∪ Ici (3 / 2) :=
        fun t ht ↦ (le_total t (3 / 2)).imp (fun h ↦ ⟨ht, h⟩) id
      exact ((hL.union hR).mono hunion).hasDerivAt (Ici_mem_nhds (by norm_num))
    · exact (hasDerivWithinAt_quadBSpline1D_farRight hgt2.le).hasDerivAt (Ici_mem_nhds hgt2)

/-- `quadBSpline1D` is everywhere differentiable on $\mathbb{R}$ with derivative
`quadBSpline1DDeriv`, including across the knots $0$, $\pm 1 / 2$, and $\pm 3 / 2$. -/
theorem hasDerivAt_quadBSpline1D (ξ : ℝ) :
    HasDerivAt quadBSpline1D (quadBSpline1DDeriv ξ) ξ := by
  rcases le_or_gt 0 ξ with hξ | hξ
  · exact hasDerivAt_quadBSpline1D_of_nonneg hξ
  · have hpos := hasDerivAt_quadBSpline1D_of_nonneg (ξ := -ξ) (by linarith)
    have hcomp : HasDerivAt (fun t : ℝ ↦ quadBSpline1D (-t)) (quadBSpline1DDeriv (-ξ) * (-1)) ξ :=
      hpos.comp ξ (hasDerivAt_id' ξ).neg
    simp only [quadBSpline1D_neg, quadBSpline1DDeriv_neg] at hcomp
    exact hcomp.congr_deriv (by ring)

/-- `quadBSpline1D` is globally differentiable on $\mathbb{R}$. -/
theorem differentiable_quadBSpline1D : Differentiable ℝ quadBSpline1D :=
  fun ξ ↦ (hasDerivAt_quadBSpline1D ξ).differentiableAt

@[simp, grind =]
theorem deriv_quadBSpline1D (ξ : ℝ) : deriv quadBSpline1D ξ = quadBSpline1DDeriv ξ :=
  (hasDerivAt_quadBSpline1D ξ).deriv

/-- `quadBSpline1D` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_quadBSpline1D : Continuous quadBSpline1D :=
  differentiable_quadBSpline1D.continuous

private lemma continuousAt_quadBSpline1DDeriv_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ContinuousAt quadBSpline1DDeriv ξ := by
  have hc_central : ContinuousOn quadBSpline1DDeriv (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((continuous_const.mul continuous_id).continuousOn).congr
      fun t ht ↦ quadBSpline1DDeriv_eq_central (abs_le_half_of_mem_Icc ht)
  have hc_right : ContinuousOn quadBSpline1DDeriv (Icc (1 / 2 : ℝ) (3 / 2)) :=
    ((continuous_id.sub continuous_const).continuousOn).congr
      fun t ht ↦ quadBSpline1DDeriv_eq_right ht.1 ht.2
  have hc_far : ContinuousOn quadBSpline1DDeriv (Ici (3 / 2 : ℝ)) :=
    continuousOn_const.congr
      fun t ht ↦ quadBSpline1DDeriv_of_three_halves_le (le_trans ht (le_abs_self t))
  rcases lt_trichotomy ξ (1 / 2) with hlt1 | rfl | hgt1
  · exact hc_central.continuousAt (Icc_mem_nhds (by linarith) hlt1)
  · have h12 := hc_central.union_of_isClosed hc_right isClosed_Icc isClosed_Icc
    have hunion : Icc (-1 / 2 : ℝ) (3 / 2) ⊆ Icc (-1 / 2) (1 / 2) ∪ Icc (1 / 2) (3 / 2) :=
      fun t ht ↦ (le_total t (1 / 2)).imp (fun h ↦ ⟨ht.1, h⟩) (fun h ↦ ⟨h, ht.2⟩)
    exact (h12.mono hunion).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  · rcases lt_trichotomy ξ (3 / 2) with hlt2 | rfl | hgt2
    · exact hc_right.continuousAt (Icc_mem_nhds hgt1 hlt2)
    · have h23 := hc_right.union_of_isClosed hc_far isClosed_Icc isClosed_Ici
      have hunion : Ici (1 / 2 : ℝ) ⊆ Icc (1 / 2) (3 / 2) ∪ Ici (3 / 2) :=
        fun t ht ↦ (le_total t (3 / 2)).imp (fun h ↦ ⟨ht, h⟩) id
      exact (h23.mono hunion).continuousAt (Ici_mem_nhds (by norm_num))
    · exact hc_far.continuousAt (Ici_mem_nhds hgt2)

/-- The analytical derivative `quadBSpline1DDeriv` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_quadBSpline1DDeriv : Continuous quadBSpline1DDeriv := by
  rw [continuous_iff_continuousAt]
  intro ξ
  rcases le_or_gt 0 ξ with hξ | hξ
  · exact continuousAt_quadBSpline1DDeriv_of_nonneg hξ
  · have hpos := continuousAt_quadBSpline1DDeriv_of_nonneg (ξ := -ξ) (by linarith)
    exact ((hpos.comp continuous_neg.continuousAt).neg).congr (Eventually.of_forall fun t ↦ by simp)

/-- `quadBSpline1D` is globally $C^1$-smooth on $\mathbb{R}$. -/
theorem contDiff_quadBSpline1D : ContDiff ℝ 1 quadBSpline1D := by
  rw [contDiff_one_iff_deriv]
  exact ⟨differentiable_quadBSpline1D,
    by simpa [funext deriv_quadBSpline1D] using continuous_quadBSpline1DDeriv⟩

/-- `quadBSpline1DDeriv` is not differentiable at the knot $1 / 2$ (left slope $-2$, right slope
$+1$), establishing that `quadBSpline1D` has sharp $C^1 \setminus C^2$ regularity. -/
theorem not_differentiableAt_quadBSpline1DDeriv_half :
    ¬ DifferentiableAt ℝ quadBSpline1DDeriv (1 / 2) := by
  intro hdiff
  have hL : HasDerivWithinAt quadBSpline1DDeriv (-2) (Icc (0 : ℝ) (1 / 2)) (1 / 2) :=
    (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul (-2 : ℝ)).congr_deriv (by ring)).hasDerivWithinAt.congr
      (fun t ht ↦ quadBSpline1DDeriv_eq_central (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
      (by rw [quadBSpline1DDeriv_half]; ring)
  have hR : HasDerivWithinAt quadBSpline1DDeriv 1 (Icc (1 / 2 : ℝ) (3 / 2)) (1 / 2) :=
    ((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (3 / 2 : ℝ)).hasDerivWithinAt.congr
      (fun t ht ↦ quadBSpline1DDeriv_eq_right ht.1 ht.2) (by rw [quadBSpline1DDeriv_half]; ring)
  have huL := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) _ ⟨by norm_num, le_rfl⟩
  have huR := uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 3 / 2) _ ⟨le_rfl, by norm_num⟩
  have heqL := UniqueDiffWithinAt.eq_deriv _ huL hdiff.hasDerivAt.hasDerivWithinAt hL
  have heqR := UniqueDiffWithinAt.eq_deriv _ huR hdiff.hasDerivAt.hasDerivWithinAt hR
  linarith

/-- `quadBSpline1D` is not $C^2$ on $\mathbb{R}$. -/
theorem not_contDiff_two_quadBSpline1D : ¬ ContDiff ℝ 2 quadBSpline1D := by
  intro h2
  have hdiff : Differentiable ℝ (deriv quadBSpline1D) := h2.differentiable_deriv_two
  rw [funext deriv_quadBSpline1D] at hdiff
  exact not_differentiableAt_quadBSpline1DDeriv_half (hdiff (1 / 2))

/-- Exact interval integral normalization $\int_{-3/2}^{3/2} w(\xi)\,\mathrm{d}\xi = 1$ over the
compact support $[-3 / 2, 3 / 2]$. -/
theorem intervalIntegral_quadBSpline1D :
    ∫ ξ in (-3 / 2 : ℝ)..(3 / 2 : ℝ), quadBSpline1D ξ = 1 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable quadBSpline1D volume a b :=
    fun a b ↦ continuous_quadBSpline1D.intervalIntegrable a b
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint (-3 / 2) (-1 / 2)) (hint (-1 / 2) (3 / 2))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint (-1 / 2) (1 / 2)) (hint (1 / 2) (3 / 2))
  have hI1 : ∫ ξ in (-3 / 2 : ℝ)..(-1 / 2 : ℝ), quadBSpline1D ξ = 1 / 6 := by
    have hcongr : EqOn quadBSpline1D (fun ξ : ℝ ↦ (1 / 2) * (ξ + 3 / 2) ^ 2)
        (uIcc (-3 / 2 : ℝ) (-1 / 2 : ℝ)) := by
      rw [Set.uIcc_of_le (by norm_num : (-3 / 2 : ℝ) ≤ -1 / 2)]
      intro ξ hξ
      have h1 : 1 / 2 ≤ |ξ| := by rw [abs_of_nonpos (by linarith [hξ.2])]; linarith [hξ.2]
      have h2 : |ξ| ≤ 3 / 2 := by rw [abs_of_nonpos (by linarith [hξ.2])]; linarith [hξ.1]
      rw [quadBSpline1D_eq_outer h1 h2, abs_of_nonpos (by linarith [hξ.2])]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ x ∈ uIcc (-3 / 2 : ℝ) (-1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ ↦ (1 / 6) * (t + 3 / 2) ^ 3) ((1 / 2) * (x + 3 / 2) ^ 2) x :=
      fun x _ ↦ ((((hasDerivAt_id' x).add_const (3 / 2 : ℝ)).fun_pow 3).const_mul
        (1 / 6 : ℝ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun ξ : ℝ ↦ (1 / 2) * (ξ + 3 / 2) ^ 2).intervalIntegrable _ _)]
    norm_num
  have hI2 : ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), quadBSpline1D ξ = 2 / 3 := by
    have hcongr : EqOn quadBSpline1D (fun ξ : ℝ ↦ -ξ ^ 2 + 3 / 4)
        (uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      exact fun ξ hξ ↦ quadBSpline1D_eq_central (abs_le_half_of_mem_Icc hξ)
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ x ∈ uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -(1 / 3) * t ^ 3 + (3 / 4) * t) (-x ^ 2 + 3 / 4) x :=
      fun x _ ↦ (((hasDerivAt_pow 3 x).const_mul (-(1 / 3 : ℝ))).add
        ((hasDerivAt_id' x).const_mul (3 / 4 : ℝ))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun ξ : ℝ ↦ -ξ ^ 2 + 3 / 4).intervalIntegrable _ _)]
    norm_num
  have hI3 : ∫ ξ in (1 / 2 : ℝ)..(3 / 2 : ℝ), quadBSpline1D ξ = 1 / 6 := by
    have hcongr : EqOn quadBSpline1D (fun ξ : ℝ ↦ (1 / 2) * (ξ - 3 / 2) ^ 2)
        (uIcc (1 / 2 : ℝ) (3 / 2 : ℝ)) := by
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)]
      intro ξ hξ
      rw [quadBSpline1D_eq_outer (le_trans hξ.1 (le_abs_self ξ))
        (by rw [abs_of_nonneg (by linarith [hξ.1])]; exact hξ.2),
        abs_of_nonneg (by linarith [hξ.1])]
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ x ∈ uIcc (1 / 2 : ℝ) (3 / 2 : ℝ),
        HasDerivAt (fun t : ℝ ↦ (1 / 6) * (t - 3 / 2) ^ 3) ((1 / 2) * (x - 3 / 2) ^ 2) x :=
      fun x _ ↦ ((((hasDerivAt_id' x).sub_const (3 / 2 : ℝ)).fun_pow 3).const_mul
        (1 / 6 : ℝ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun ξ : ℝ ↦ (1 / 2) * (ξ - 3 / 2) ^ 2).intervalIntegrable _ _)]
    norm_num
  linarith

/-- `quadBSpline1D` has compact topological support contained in $[-3 / 2, 3 / 2]$. -/
theorem hasCompactSupport_quadBSpline1D : HasCompactSupport quadBSpline1D := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-3 / 2 : ℝ)) (b := 3 / 2)) fun ξ hξ ↦ ?_
  rw [Function.mem_support, ne_eq, quadBSpline1D_eq_zero_iff, not_le] at hξ
  exact ⟨by linarith [(abs_lt.mp hξ).1], (abs_lt.mp hξ).2.le⟩

/-- `quadBSpline1D` is Bochner integrable over $\mathbb{R}$ with respect to Lebesgue measure. -/
theorem integrable_quadBSpline1D : Integrable quadBSpline1D :=
  continuous_quadBSpline1D.integrable_of_hasCompactSupport hasCompactSupport_quadBSpline1D

/-- Full-line Bochner integral normalization $\int_{\mathbb{R}} w(\xi)\,\mathrm{d}\xi = 1$. -/
@[simp, grind =]
theorem integral_quadBSpline1D : ∫ ξ : ℝ, quadBSpline1D ξ = 1 := by
  have hcompl : ∀ ξ : ℝ, ξ ∉ Ioc (-3 / 2 : ℝ) (3 / 2 : ℝ) → quadBSpline1D ξ = 0 := by
    intro ξ hξ
    apply quadBSpline1D_of_three_halves_le
    by_contra hlt
    have habs := abs_lt.mp (not_le.mp hlt)
    exact hξ ⟨by linarith [habs.1], habs.2.le⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le (by norm_num : (-3 / 2 : ℝ) ≤ 3 / 2),
    intervalIntegral_quadBSpline1D]

/-! ### Three-node stencil, lattice partition of unity, affine reproduction & boundary defect -/

private lemma quadBSpline1D_add_one_of_mem_Icc {ξ : ℝ} (hξ : ξ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    quadBSpline1D (ξ + 1) = (1 / 2) * (ξ - 1 / 2) ^ 2 := by
  have h1 : 1 / 2 ≤ |ξ + 1| := by rw [abs_of_nonneg (by linarith [hξ.1])]; linarith [hξ.1]
  have h2 : |ξ + 1| ≤ 3 / 2 := by rw [abs_of_nonneg (by linarith [hξ.1])]; linarith [hξ.2]
  rw [quadBSpline1D_eq_outer h1 h2, abs_of_nonneg (by linarith [hξ.1])]; ring

private lemma quadBSpline1D_sub_one_of_mem_Icc {ξ : ℝ} (hξ : ξ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    quadBSpline1D (ξ - 1) = (1 / 2) * (ξ + 1 / 2) ^ 2 := by
  have h1 : 1 / 2 ≤ |ξ - 1| := by rw [abs_of_nonpos (by linarith [hξ.2])]; linarith [hξ.2]
  have h2 : |ξ - 1| ≤ 3 / 2 := by rw [abs_of_nonpos (by linarith [hξ.2])]; linarith [hξ.1]
  rw [quadBSpline1D_eq_outer h1 h2, abs_of_nonpos (by linarith [hξ.2])]; ring

/-- Three-node partition-of-unity identity $w(\xi + 1) + w(\xi) + w(\xi - 1) = 1$ on the centered
unit cell $\xi \in [-1 / 2, 1 / 2]$. -/
theorem quadBSpline1D_stencil_sum {ξ : ℝ} (hξ : ξ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    quadBSpline1D (ξ + 1) + quadBSpline1D ξ + quadBSpline1D (ξ - 1) = 1 := by
  rw [quadBSpline1D_add_one_of_mem_Icc hξ, quadBSpline1D_eq_central (abs_le_half_of_mem_Icc hξ),
    quadBSpline1D_sub_one_of_mem_Icc hξ]
  ring

/-- Three-node first-moment identity $(-1) w(\xi + 1) + 0 \cdot w(\xi) + 1 \cdot w(\xi - 1) = \xi$
on $[-1 / 2, 1 / 2]$. -/
theorem quadBSpline1D_stencil_linear {ξ : ℝ} (hξ : ξ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (-1 : ℝ) * quadBSpline1D (ξ + 1) + 0 * quadBSpline1D ξ + 1 * quadBSpline1D (ξ - 1) = ξ := by
  rw [quadBSpline1D_add_one_of_mem_Icc hξ, quadBSpline1D_sub_one_of_mem_Icc hξ]; ring

/-- Three-node derivative partition-of-nullity identity
$w'(\xi + 1) + w'(\xi) + w'(\xi - 1) = 0$ on $[-1 / 2, 1 / 2]$. -/
theorem quadBSpline1DDeriv_stencil_sum {ξ : ℝ} (hξ : ξ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    quadBSpline1DDeriv (ξ + 1) + quadBSpline1DDeriv ξ + quadBSpline1DDeriv (ξ - 1) = 0 := by
  rw [quadBSpline1DDeriv_eq_right (by linarith [hξ.1]) (by linarith [hξ.2]),
    quadBSpline1DDeriv_eq_central (abs_le_half_of_mem_Icc hξ),
    quadBSpline1DDeriv_eq_left (by linarith [hξ.1]) (by linarith [hξ.2])]
  ring

/-- Three-node derivative linear-reproduction identity
$(-1) w'(\xi + 1) + w'(\xi - 1) = 1$ on $[-1 / 2, 1 / 2]$. -/
theorem quadBSpline1DDeriv_stencil_linear {ξ : ℝ} (hξ : ξ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (-1 : ℝ) * quadBSpline1DDeriv (ξ + 1) + quadBSpline1DDeriv (ξ - 1) = 1 := by
  rw [quadBSpline1DDeriv_eq_right (by linarith [hξ.1]) (by linarith [hξ.2]),
    quadBSpline1DDeriv_eq_left (by linarith [hξ.1]) (by linarith [hξ.2])]
  ring

private def nearestGridIndex (h x : ℝ) : ℤ := ⌊x / h + 1 / 2⌋

private lemma relCoord_mem_Icc {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (x - (nearestGridIndex h x : ℝ) * h) / h ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
  set m := nearestGridIndex h x
  have hle : (m : ℝ) ≤ x / h + 1 / 2 := Int.floor_le (x / h + 1 / 2)
  have hlt : x / h + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x / h + 1 / 2)
  rw [sub_div, mul_div_cancel_right₀ _ hh.ne']
  exact ⟨by linarith, by linarith⟩

private lemma three_halves_le_abs_outside_stencil {h : ℝ} (hh : 0 < h) (x : ℝ) {k : ℤ}
    (hk : k ∉ ({nearestGridIndex h x - 1, nearestGridIndex h x, nearestGridIndex h x + 1} :
      Finset ℤ)) :
    3 / 2 ≤ |(x - (k : ℝ) * h) / h| := by
  set m := nearestGridIndex h x
  have hξ := relCoord_mem_Icc hh x
  have hne1 : k ≠ m - 1 := fun h ↦ hk (by simp [h, m])
  have hne0 : k ≠ m := fun h ↦ hk (by simp [h, m])
  have hne2 : k ≠ m + 1 := fun h ↦ hk (by simp [h, m])
  have hdecomp : (x - (k : ℝ) * h) / h = (x - (m : ℝ) * h) / h + ((m : ℝ) - (k : ℝ)) := by
    field_simp [hh.ne']; ring
  rw [hdecomp]
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · have hle : (k : ℝ) ≤ (m : ℝ) - 2 := by exact_mod_cast (show k ≤ m - 2 by omega)
    exact le_trans (by linarith [hξ.1]) (le_abs_self _)
  · have hge : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show m + 2 ≤ k by omega)
    rw [abs_of_nonpos (by linarith [hξ.2])]; linarith [hξ.2]

private lemma tsum_mul_quadBSpline1D_eq_stencil {h : ℝ} (hh : 0 < h) (c : ℤ → ℝ) (x : ℝ) :
    ∑' k : ℤ, c k * quadBSpline1D ((x - (k : ℝ) * h) / h) =
      c (nearestGridIndex h x - 1) *
          quadBSpline1D ((x - (nearestGridIndex h x : ℝ) * h) / h + 1) +
        c (nearestGridIndex h x) *
          quadBSpline1D ((x - (nearestGridIndex h x : ℝ) * h) / h) +
        c (nearestGridIndex h x + 1) *
          quadBSpline1D ((x - (nearestGridIndex h x : ℝ) * h) / h - 1) := by
  set m := nearestGridIndex h x
  let s : Finset ℤ := {m - 1, m, m + 1}
  rw [tsum_eq_sum (s := s) fun k hk ↦ by
    rw [quadBSpline1D_of_three_halves_le (three_halves_le_abs_outside_stencil hh x hk), mul_zero]]
  have hm1 : m - 1 ∉ ({m, m + 1} : Finset ℤ) := by simp; omega
  have hm2 : m ∉ ({m + 1} : Finset ℤ) := by simp
  simp only [s, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton]
  have ha : (x - ((m - 1 : ℤ) : ℝ) * h) / h = (x - (m : ℝ) * h) / h + 1 := by
    push_cast; field_simp [hh.ne']; ring
  have hb : (x - ((m + 1 : ℤ) : ℝ) * h) / h = (x - (m : ℝ) * h) / h - 1 := by
    push_cast; field_simp [hh.ne']; ring
  rw [ha, hb, ← add_assoc]

private lemma tsum_mul_quadBSpline1DDeriv_eq_stencil {h : ℝ} (hh : 0 < h) (c : ℤ → ℝ) (x : ℝ) :
    ∑' k : ℤ, c k * (quadBSpline1DDeriv ((x - (k : ℝ) * h) / h) / h) =
      (c (nearestGridIndex h x - 1) *
          quadBSpline1DDeriv ((x - (nearestGridIndex h x : ℝ) * h) / h + 1) +
        c (nearestGridIndex h x) *
          quadBSpline1DDeriv ((x - (nearestGridIndex h x : ℝ) * h) / h) +
        c (nearestGridIndex h x + 1) *
          quadBSpline1DDeriv ((x - (nearestGridIndex h x : ℝ) * h) / h - 1)) / h := by
  set m := nearestGridIndex h x
  let s : Finset ℤ := {m - 1, m, m + 1}
  rw [tsum_eq_sum (s := s) fun k hk ↦ by
    rw [quadBSpline1DDeriv_of_three_halves_le (three_halves_le_abs_outside_stencil hh x hk),
      zero_div, mul_zero]]
  have hm1 : m - 1 ∉ ({m, m + 1} : Finset ℤ) := by simp; omega
  have hm2 : m ∉ ({m + 1} : Finset ℤ) := by simp
  simp only [s, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton]
  have ha : (x - ((m - 1 : ℤ) : ℝ) * h) / h = (x - (m : ℝ) * h) / h + 1 := by
    push_cast; field_simp [hh.ne']; ring
  have hb : (x - ((m + 1 : ℤ) : ℝ) * h) / h = (x - (m : ℝ) * h) / h - 1 := by
    push_cast; field_simp [hh.ne']; ring
  rw [ha, hb]; ring

/-- For any cell spacing $h > 0$ and evaluation point $x \in \mathbb{R}$, only finitely many nodes
$k \in \mathbb{Z}$ have nonzero quadratic B-spline value $w((x - k h) / h)$. -/
theorem finite_support_quadBSpline1D_lattice {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (Function.support fun k : ℤ ↦ quadBSpline1D ((x - (k : ℝ) * h) / h)).Finite := by
  refine ({nearestGridIndex h x - 1, nearestGridIndex h x,
    nearestGridIndex h x + 1} : Finset ℤ).finite_toSet.subset fun k hk ↦ ?_
  by_contra hnot
  exact hk (quadBSpline1D_of_three_halves_le (three_halves_le_abs_outside_stencil hh x hnot))

/-- For any $h > 0$, $x \in \mathbb{R}$, and nodal weights $c : \mathbb{Z} \to \mathbb{R}$, the
weighted lattice B-spline series $\sum_{k \in \mathbb{Z}} c_k w((x - k h) / h)$ is summable. -/
theorem summable_mul_quadBSpline1D_lattice {h : ℝ} (hh : 0 < h) (c : ℤ → ℝ) (x : ℝ) :
    Summable fun k : ℤ ↦ c k * quadBSpline1D ((x - (k : ℝ) * h) / h) := by
  refine summable_of_ne_finset_zero (s := {nearestGridIndex h x - 1, nearestGridIndex h x,
    nearestGridIndex h x + 1}) fun k hk ↦ ?_
  rw [quadBSpline1D_of_three_halves_le (three_halves_le_abs_outside_stencil hh x hk), mul_zero]

/-- For any $h > 0$ and $x \in \mathbb{R}$, the uniform lattice B-spline family
$k \mapsto w((x - k h) / h)$ is summable on $\mathbb{Z}$. -/
theorem summable_quadBSpline1D_lattice {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Summable fun k : ℤ ↦ quadBSpline1D ((x - (k : ℝ) * h) / h) := by
  simpa using summable_mul_quadBSpline1D_lattice hh (fun _ ↦ 1) x

/-- Infinite-lattice partition of unity $\sum_{k \in \mathbb{Z}} w((x - k h) / h) = 1$ for any
$h > 0$ and $x \in \mathbb{R}$. -/
theorem tsum_quadBSpline1D_lattice {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∑' k : ℤ, quadBSpline1D ((x - (k : ℝ) * h) / h) = 1 := by
  have h1 := tsum_mul_quadBSpline1D_eq_stencil hh (fun _ ↦ (1 : ℝ)) x
  simp only [one_mul] at h1
  rw [h1]
  exact quadBSpline1D_stencil_sum (relCoord_mem_Icc hh x)

/-- Summability of the affine lattice interpolation series on $h\mathbb{Z}$ for $h > 0$. -/
theorem summable_affine_mul_quadBSpline1D_lattice {h : ℝ} (hh : 0 < h) (a b x : ℝ) :
    Summable fun k : ℤ ↦ (a + b * ((k : ℝ) * h)) * quadBSpline1D ((x - (k : ℝ) * h) / h) :=
  summable_mul_quadBSpline1D_lattice hh (fun k ↦ a + b * ((k : ℝ) * h)) x

/-- Exact affine field reproduction $\sum_{k \in \mathbb{Z}} (a + b k h)\,w((x - k h) / h) =
a + b x$ on the uniform infinite grid $h\mathbb{Z}$ for $h > 0$. -/
theorem tsum_affine_mul_quadBSpline1D_lattice {h : ℝ} (hh : 0 < h) (a b x : ℝ) :
    ∑' k : ℤ, (a + b * ((k : ℝ) * h)) * quadBSpline1D ((x - (k : ℝ) * h) / h) = a + b * x := by
  rw [tsum_mul_quadBSpline1D_eq_stencil hh (fun k ↦ a + b * ((k : ℝ) * h)) x]
  set m := nearestGridIndex h x
  set ξ := (x - (m : ℝ) * h) / h
  have hξ := relCoord_mem_Icc hh x
  have hx : (m : ℝ) * h + ξ * h = x := by simp only [ξ]; rw [div_mul_cancel₀ _ hh.ne']; ring
  push_cast
  calc
    (a + b * (((m : ℝ) - 1) * h)) * quadBSpline1D (ξ + 1) +
        (a + b * ((m : ℝ) * h)) * quadBSpline1D ξ +
        (a + b * (((m : ℝ) + 1) * h)) * quadBSpline1D (ξ - 1) =
      (a + b * ((m : ℝ) * h)) * (quadBSpline1D (ξ + 1) + quadBSpline1D ξ + quadBSpline1D (ξ - 1)) +
        b * h * ((-1 : ℝ) * quadBSpline1D (ξ + 1) + 0 * quadBSpline1D ξ +
          1 * quadBSpline1D (ξ - 1)) := by ring
    _ = (a + b * ((m : ℝ) * h)) * 1 + b * h * ξ := by
      rw [quadBSpline1D_stencil_sum hξ, quadBSpline1D_stencil_linear hξ]
    _ = a + b * ((m : ℝ) * h + ξ * h) := by ring
    _ = a + b * x := by rw [hx]

/-- Summability of the affine lattice derivative series on $h\mathbb{Z}$ for $h > 0$. -/
theorem summable_affine_mul_quadBSpline1DDeriv_lattice {h : ℝ} (hh : 0 < h) (a b x : ℝ) :
    Summable fun k : ℤ ↦
      (a + b * ((k : ℝ) * h)) * (quadBSpline1DDeriv ((x - (k : ℝ) * h) / h) / h) := by
  refine summable_of_ne_finset_zero (s := {nearestGridIndex h x - 1, nearestGridIndex h x,
    nearestGridIndex h x + 1}) fun k hk ↦ ?_
  rw [quadBSpline1DDeriv_of_three_halves_le (three_halves_le_abs_outside_stencil hh x hk),
    zero_div, mul_zero]

/-- Exact derivative reproduction $\sum_{k \in \mathbb{Z}} (a + b k h)\,\frac{1}{h}
w'((x - k h) / h) = b$ on the uniform infinite grid $h\mathbb{Z}$ for $h > 0$. -/
theorem tsum_affine_mul_quadBSpline1DDeriv_lattice {h : ℝ} (hh : 0 < h) (a b x : ℝ) :
    ∑' k : ℤ, (a + b * ((k : ℝ) * h)) * (quadBSpline1DDeriv ((x - (k : ℝ) * h) / h) / h) = b := by
  rw [tsum_mul_quadBSpline1DDeriv_eq_stencil hh (fun k ↦ a + b * ((k : ℝ) * h)) x]
  set m := nearestGridIndex h x
  set ξ := (x - (m : ℝ) * h) / h
  have hξ := relCoord_mem_Icc hh x
  push_cast
  have hnum :
      (a + b * (((m : ℝ) - 1) * h)) * quadBSpline1DDeriv (ξ + 1) +
        (a + b * ((m : ℝ) * h)) * quadBSpline1DDeriv ξ +
        (a + b * (((m : ℝ) + 1) * h)) * quadBSpline1DDeriv (ξ - 1) = b * h := by
    calc
      (a + b * (((m : ℝ) - 1) * h)) * quadBSpline1DDeriv (ξ + 1) +
          (a + b * ((m : ℝ) * h)) * quadBSpline1DDeriv ξ +
          (a + b * (((m : ℝ) + 1) * h)) * quadBSpline1DDeriv (ξ - 1) =
        (a + b * ((m : ℝ) * h)) *
            (quadBSpline1DDeriv (ξ + 1) + quadBSpline1DDeriv ξ + quadBSpline1DDeriv (ξ - 1)) +
          b * h * ((-1 : ℝ) * quadBSpline1DDeriv (ξ + 1) + quadBSpline1DDeriv (ξ - 1)) := by ring
      _ = (a + b * ((m : ℝ) * h)) * 0 + b * h * 1 := by
        rw [quadBSpline1DDeriv_stencil_sum hξ, quadBSpline1DDeriv_stencil_linear hξ]
      _ = b * h := by ring
  rw [hnum, mul_div_cancel_right₀ _ hh.ne']

/-- Summability of the truncated half-line B-spline series $\sum_{k \in \mathbb{N}}
w((x - k h) / h)$ for $h > 0$. -/
theorem summable_quadBSpline1D_nat {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Summable fun k : ℕ ↦ quadBSpline1D ((x - (k : ℝ) * h) / h) :=
  (summable_quadBSpline1D_lattice hh x).comp_injective Nat.cast_injective

/-- Half-line boundary truncation defect: when background nodes are restricted to $\{k h : k \in
\mathbb{N}\}$ without ghost nodes in $(-\infty, 0)$, any particle at $x \in [0, h / 2)$ misses the
$k = -1$ stencil weight and satisfies
$\sum_{k=0}^\infty w((x - k h) / h) = 1 - \frac{1}{2}(x / h - 1 / 2)^2$. -/
theorem tsum_quadBSpline1D_nat_of_mem_Ico {h x : ℝ} (hh : 0 < h) (hx : x ∈ Ico 0 (h / 2)) :
    ∑' k : ℕ, quadBSpline1D ((x - (k : ℝ) * h) / h) =
      1 - (1 / 2) * (x / h - 1 / 2) ^ 2 := by
  have hξ0 : 0 ≤ x / h := div_nonneg hx.1 hh.le
  have hξ1 : x / h < 1 / 2 := by rw [div_lt_iff₀ hh]; linarith [hx.2]
  have hvanish : ∀ k : ℕ, k ∉ ({0, 1} : Finset ℕ) →
      quadBSpline1D ((x - (k : ℝ) * h) / h) = 0 := by
    intro k hk
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by simp at hk; omega)
    apply quadBSpline1D_of_three_halves_le
    rw [sub_div, mul_div_cancel_right₀ _ hh.ne', abs_of_nonpos (by linarith)]; linarith
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) hvanish, Finset.sum_pair (by decide)]
  have h0 : (x - ((0 : ℕ) : ℝ) * h) / h = x / h := by simp
  have h1 : (x - ((1 : ℕ) : ℝ) * h) / h = x / h - 1 := by
    push_cast; rw [one_mul, sub_div, div_self hh.ne']
  have hξ_mem : x / h ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith, hξ1.le⟩
  rw [h0, h1]
  linarith [quadBSpline1D_stencil_sum hξ_mem, quadBSpline1D_add_one_of_mem_Icc hξ_mem]

/-- Strict partition-of-unity failure $\sum_{k=0}^\infty w((x - k h) / h) < 1$ across the boundary
strip $x \in [0, h / 2)$ on the truncated half-line lattice $\{k h : k \in \mathbb{N}\}$. -/
theorem tsum_quadBSpline1D_nat_lt_one {h x : ℝ} (hh : 0 < h) (hx : x ∈ Ico 0 (h / 2)) :
    ∑' k : ℕ, quadBSpline1D ((x - (k : ℝ) * h) / h) < 1 := by
  rw [tsum_quadBSpline1D_nat_of_mem_Ico hh hx]
  have hlt : x / h < 1 / 2 := by rw [div_lt_iff₀ hh]; linarith [hx.2]
  have hsq : 0 < (x / h - 1 / 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
  linarith

/-- Beyond distance $h / 2$ from the half-line boundary ($x \ge h / 2$), all active stencil nodes
have nonnegative indices $k \ge 0$, so partition of unity holds without kernel correction. -/
theorem tsum_quadBSpline1D_nat_of_half_le {h x : ℝ} (hh : 0 < h) (hx : h / 2 ≤ x) :
    ∑' k : ℕ, quadBSpline1D ((x - (k : ℝ) * h) / h) = 1 := by
  set m := nearestGridIndex h x
  have hm_ge : 1 ≤ m := by
    refine Int.le_floor.mpr ?_
    have : 1 / 2 ≤ x / h := by rw [le_div_iff₀ hh]; linarith
    norm_num; linarith
  let n0 : ℕ := (m - 1).toNat
  let n1 : ℕ := m.toNat
  let n2 : ℕ := (m + 1).toNat
  have hn0 : (n0 : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
  have hn1 : (n1 : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hn2 : (n2 : ℤ) = m + 1 := Int.toNat_of_nonneg (by omega)
  let s : Finset ℕ := {n0, n1, n2}
  rw [tsum_eq_sum (s := s) fun k hk ↦ by
    have hkZ : (k : ℤ) ∉ ({m - 1, m, m + 1} : Finset ℤ) := by
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact hk (by simp [s, show k = n0 by omega])
      · exact hk (by simp [s, show k = n1 by omega])
      · exact hk (by simp [s, show k = n2 by omega])
    simpa using quadBSpline1D_of_three_halves_le (three_halves_le_abs_outside_stencil hh x hkZ)]
  have hd1 : n0 ∉ ({n1, n2} : Finset ℕ) := by simp; omega
  have hd2 : n1 ∉ ({n2} : Finset ℕ) := by simp; omega
  simp only [s, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_singleton]
  have hr0 : (n0 : ℝ) = (m : ℝ) - 1 := by exact_mod_cast hn0
  have hr1 : (n1 : ℝ) = (m : ℝ) := by exact_mod_cast hn1
  have hr2 : (n2 : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hn2
  have ha : (x - (n0 : ℝ) * h) / h = (x - (m : ℝ) * h) / h + 1 := by
    rw [hr0]; field_simp [hh.ne']; ring
  have hb : (x - (n2 : ℝ) * h) / h = (x - (m : ℝ) * h) / h - 1 := by
    rw [hr2]; field_simp [hh.ne']; ring
  rw [ha, hr1, hb, ← add_assoc]
  exact quadBSpline1D_stencil_sum (relCoord_mem_Icc hh x)

/-! ### Multidimensional tensor-product quadratic B-spline & analytical gradient -/

/-- Multidimensional internal zero-centered tensor-product quadratic B-spline basis function
$S_I(\mathbf{x}) = \prod_{j=1}^d w((x_j - x_{I,j}) / h)$ on `EuclideanSpace ℝ (Fin d)`. -/
def quadBSplineBasis {d : ℕ} (h : ℝ) (xI x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, quadBSpline1D ((x j - xI j) / h)

/-- Analytical directional partial derivative $\partial S_I(\mathbf{x}) / \partial x_\alpha =
\bigl(\prod_{j \ne \alpha} w((x_j - x_{I,j}) / h)\bigr)\, w'((x_\alpha - x_{I,\alpha}) / h) / h$ on
`EuclideanSpace ℝ (Fin d)`. -/
def quadBSplinePartial {d : ℕ} (h : ℝ) (xI x : EuclideanSpace ℝ (Fin d)) (α : Fin d) : ℝ :=
  (∏ j ∈ Finset.univ.erase α, quadBSpline1D ((x j - xI j) / h)) *
    (quadBSpline1DDeriv ((x α - xI α) / h) / h)

/-- Spatial gradient vector $\nabla S_I(\mathbf{x}) \in \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`
assembled coordinatewise from `quadBSplinePartial`. -/
def quadBSplineGrad {d : ℕ} (h : ℝ) (xI x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (quadBSplinePartial h xI x)

theorem quadBSplineBasis_def {d : ℕ} (h : ℝ) (xI x : EuclideanSpace ℝ (Fin d)) :
    quadBSplineBasis h xI x = ∏ j : Fin d, quadBSpline1D ((x j - xI j) / h) := by rfl

theorem quadBSplinePartial_def {d : ℕ} (h : ℝ) (xI x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    quadBSplinePartial h xI x α =
      (∏ j ∈ Finset.univ.erase α, quadBSpline1D ((x j - xI j) / h)) *
        (quadBSpline1DDeriv ((x α - xI α) / h) / h) := by rfl

theorem quadBSplineGrad_def {d : ℕ} (h : ℝ) (xI x : EuclideanSpace ℝ (Fin d)) :
    quadBSplineGrad h xI x = WithLp.toLp 2 (quadBSplinePartial h xI x) := by rfl

@[simp, grind =]
theorem quadBSplineGrad_apply {d : ℕ} (h : ℝ) (xI x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    quadBSplineGrad h xI x α = quadBSplinePartial h xI x α := by rfl

/-- Symmetry of the tensor-product B-spline kernel under nodal-particle swap:
$S_I(\mathbf{x}) = S_{\mathbf{x}}(\mathbf{x}_I)$. -/
theorem quadBSplineBasis_comm {d : ℕ} (h : ℝ) (xI x : EuclideanSpace ℝ (Fin d)) :
    quadBSplineBasis h xI x = quadBSplineBasis h x xI := by
  simp only [quadBSplineBasis]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show (x j - xI j) / h = -((xI j - x j) / h) by ring, quadBSpline1D_neg]

@[simp, grind =]
theorem quadBSplineBasis_self {d : ℕ} (h : ℝ) (xI : EuclideanSpace ℝ (Fin d)) :
    quadBSplineBasis h xI xI = (3 / 4) ^ d := by
  simp only [quadBSplineBasis, sub_self, zero_div, quadBSpline1D_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

@[simp, grind =]
theorem quadBSplinePartial_self {d : ℕ} (h : ℝ) (xI : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    quadBSplinePartial h xI xI α = 0 := by simp [quadBSplinePartial]

@[simp, grind =]
theorem quadBSplineGrad_self {d : ℕ} (h : ℝ) (xI : EuclideanSpace ℝ (Fin d)) :
    quadBSplineGrad h xI xI = 0 := by ext α; simp

/-- Uncorrected tensor-product quadratic B-spline basis values are everywhere nonnegative. -/
theorem quadBSplineBasis_nonneg {d : ℕ} (h : ℝ) (xI x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quadBSplineBasis h xI x :=
  Finset.prod_nonneg fun j _ ↦ quadBSpline1D_nonneg ((x j - xI j) / h)

/-- `quadBSplineBasis h xI x` is bounded above by its nodal peak $(3 / 4)^d$. -/
theorem quadBSplineBasis_le {d : ℕ} (h : ℝ) (xI x : EuclideanSpace ℝ (Fin d)) :
    quadBSplineBasis h xI x ≤ (3 / 4) ^ d := by
  calc
    quadBSplineBasis h xI x = ∏ j : Fin d, quadBSpline1D ((x j - xI j) / h) := rfl
    _ ≤ ∏ _j : Fin d, (3 / 4 : ℝ) :=
      Finset.prod_le_prod₀ (fun j _ ↦ quadBSpline1D_nonneg _)
        (fun j _ ↦ quadBSpline1D_le_three_quarters _)
    _ = (3 / 4) ^ d := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For $h \ne 0$, `quadBSplineBasis h xI x` is strictly positive if and only if $\mathbf{x}$ lies
in the open hypercube of blur half-width $1.5|h|$ centered at $\mathbf{x}_I$. -/
theorem quadBSplineBasis_pos_iff {d : ℕ} {h : ℝ} (hh : h ≠ 0)
    (xI x : EuclideanSpace ℝ (Fin d)) :
    0 < quadBSplineBasis h xI x ↔ ∀ j : Fin d, |x j - xI j| < (3 / 2) * |h| := by
  have habs : 0 < |h| := abs_pos.mpr hh
  refine ⟨fun hpos j ↦ ?_, fun hall ↦ Finset.prod_pos fun j _ ↦ ?_⟩
  · have hj : 0 < quadBSpline1D ((x j - xI j) / h) := by
      by_contra hj0
      have hzero := le_antisymm (not_lt.mp hj0) (quadBSpline1D_nonneg _)
      have hprod0 : quadBSplineBasis h xI x = 0 :=
        Finset.prod_eq_zero (f := fun k : Fin d ↦ quadBSpline1D ((x k - xI k) / h))
          (Finset.mem_univ j) hzero
      linarith
    rwa [quadBSpline1D_pos_iff, abs_div, div_lt_iff₀ habs] at hj
  · rw [quadBSpline1D_pos_iff, abs_div, div_lt_iff₀ habs]; exact hall j

/-- For $h \ne 0$, `quadBSplineBasis h xI x` vanishes if and only if at least one coordinate
separation $|x_j - x_{I,j}|$ reaches or exceeds $1.5|h|$. -/
theorem quadBSplineBasis_eq_zero_iff {d : ℕ} {h : ℝ} (hh : h ≠ 0)
    (xI x : EuclideanSpace ℝ (Fin d)) :
    quadBSplineBasis h xI x = 0 ↔ ∃ j : Fin d, (3 / 2) * |h| ≤ |x j - xI j| := by
  rw [← not_forall_not]
  simp_rw [not_le, ← quadBSplineBasis_pos_iff hh xI x]
  exact ⟨fun h0 hp ↦ h0.symm.not_lt hp,
    fun hnp ↦ le_antisymm (not_lt.mp hnp) (quadBSplineBasis_nonneg h xI x)⟩

private lemma hasFDerivAt_coordFactor {d : ℕ} {h : ℝ} (hh : h ≠ 0)
    (xI x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ quadBSpline1D ((y j - xI j) / h))
      ((quadBSpline1DDeriv ((x j - xI j) / h) / h) •
        PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) j) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - xI j) / h) (1 / h) (x j) :=
    (((hasDerivAt_id' (x j)).sub_const (xI j)).div_const h).congr_deriv (by ring)
  have hc : HasDerivAt (quadBSpline1D ∘ fun t : ℝ ↦ (t - xI j) / h)
      (quadBSpline1DDeriv ((x j - xI j) / h) * (1 / h)) (x j) :=
    (hasDerivAt_quadBSpline1D ((x j - xI j) / h)).comp (x j) hlin
  have h1d : HasDerivAt (fun t : ℝ ↦ quadBSpline1D ((t - xI j) / h))
      (quadBSpline1DDeriv ((x j - xI j) / h) / h) (x j) :=
    hc.congr_deriv (by field_simp [hh])
  exact h1d.comp_hasFDerivAt x (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) j).hasFDerivAt

/-- Explicit Fréchet derivative of the $d$-dimensional quadratic B-spline basis function
`quadBSplineBasis h xI` at any point $\mathbf{x} \in \mathbb{R}^d$ for $h \ne 0$. -/
theorem hasFDerivAt_quadBSplineBasis {d : ℕ} {h : ℝ} (hh : h ≠ 0)
    (xI x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (quadBSplineBasis h xI)
      (∑ α : Fin d, quadBSplinePartial h xI x α •
        PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) α) x := by
  have hprod := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin d)))
    (g := fun j (y : EuclideanSpace ℝ (Fin d)) ↦ quadBSpline1D ((y j - xI j) / h))
    (fun j _ ↦ hasFDerivAt_coordFactor hh xI x j)
  refine hprod.congr_fderiv ?_
  ext v
  simp [quadBSplinePartial, mul_assoc]

/-- `quadBSplineBasis h xI` is globally Fréchet differentiable on `EuclideanSpace ℝ (Fin d)` for
$h \ne 0$. -/
theorem differentiable_quadBSplineBasis {d : ℕ} {h : ℝ} (hh : h ≠ 0)
    (xI : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (quadBSplineBasis h xI) :=
  fun x ↦ (hasFDerivAt_quadBSplineBasis hh xI x).differentiableAt

/-- Evaluating the Fréchet derivative of `quadBSplineBasis h xI` along the $\alpha$-th standard
basis vector `EuclideanSpace.single α 1` recovers the closed-form partial derivative
`quadBSplinePartial h xI x α`. -/
@[simp, grind =]
theorem fderiv_quadBSplineBasis_single {d : ℕ} {h : ℝ} (hh : h ≠ 0)
    (xI x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    fderiv ℝ (quadBSplineBasis h xI) x (EuclideanSpace.single α 1) =
      quadBSplinePartial h xI x α := by
  rw [(hasFDerivAt_quadBSplineBasis hh xI x).fderiv]
  simp [PiLp.proj_apply, PiLp.single_apply]

/-- Inner-product representation of the Fréchet derivative:
$\mathrm{D}S_I(\mathbf{x})[\mathbf{v}] = \langle \nabla S_I(\mathbf{x}), \mathbf{v} \rangle$. -/
theorem fderiv_quadBSplineBasis_apply {d : ℕ} {h : ℝ} (hh : h ≠ 0)
    (xI x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (quadBSplineBasis h xI) x v = inner ℝ (quadBSplineGrad h xI x) v := by
  rw [(hasFDerivAt_quadBSplineBasis hh xI x).fderiv]
  simp [PiLp.inner_apply, mul_comm]

/-- `quadBSplineBasis h xI` is globally $C^1$-smooth on `EuclideanSpace ℝ (Fin d)` for $h \ne 0$. -/
theorem contDiff_quadBSplineBasis {d : ℕ} {h : ℝ} (hh : h ≠ 0)
    (xI : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1 (quadBSplineBasis h xI) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_quadBSplineBasis hh xI, ?_⟩
  have hf : fderiv ℝ (quadBSplineBasis h xI) = fun x ↦
      ∑ α : Fin d, quadBSplinePartial h xI x α •
        PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) α :=
    funext fun x ↦ (hasFDerivAt_quadBSplineBasis hh xI x).fderiv
  rw [hf]
  have hcoord : ∀ k : Fin d, Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ (y k - xI k) / h) :=
    fun k ↦ ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).sub continuous_const).div_const h
  refine continuous_finsetSum _ fun α _ ↦ ?_
  have hc : Continuous (fun x ↦ quadBSplinePartial h xI x α) := by
    unfold quadBSplinePartial
    refine Continuous.mul ?_ ((continuous_quadBSpline1DDeriv.comp (hcoord α)).div_const h)
    exact continuous_finsetProd _ fun j _ ↦ continuous_quadBSpline1D.comp (hcoord j)
  exact hc.smul continuous_const

/-- For $h > 0$, `quadBSplineBasis h xI` is Bochner integrable over `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_quadBSplineBasis {d : ℕ} {h : ℝ} (hh : 0 < h)
    (xI : EuclideanSpace ℝ (Fin d)) :
    Integrable (quadBSplineBasis h xI) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  change Integrable (fun x : Fin d → ℝ ↦ ∏ j : Fin d, quadBSpline1D ((x j - xI j) / h))
  exact Integrable.fintype_prod fun j ↦
    by simpa using (integrable_quadBSpline1D.comp_div hh.ne').comp_sub_right (xI j)

/-- Nodal domain volume identity $V_I = \int_{\mathbb{R}^d} S_I(\mathbf{x})\,\mathrm{d}\mathbf{x} =
h^d$ for any cell spacing $h > 0$ and node position $\mathbf{x}_I \in \mathbb{R}^d$. -/
theorem integral_quadBSplineBasis {d : ℕ} {h : ℝ} (hh : 0 < h)
    (xI : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), quadBSplineBasis h xI x = h ^ d := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  change (∫ x : Fin d → ℝ, ∏ j : Fin d, quadBSpline1D ((x j - xI j) / h)) = h ^ d
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun j (t : ℝ) ↦ quadBSpline1D ((t - xI j) / h))]
  have hcoord : ∀ j : Fin d, (∫ t : ℝ, quadBSpline1D ((t - xI j) / h)) = h := by
    intro j
    have hshift := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ ↦ quadBSpline1D (u / h)) (xI j)
    dsimp only at hshift
    rw [hshift, Measure.integral_comp_div quadBSpline1D h, abs_of_pos hh, integral_quadBSpline1D,
      smul_eq_mul, mul_one]
  simp [hcoord]

/-! ### Equal-order nodal scalar and vector FE spatial interpolation -/

/-- Equal-order nodal scalar interpolation $p(\mathbf{x}_p) = \sum_{I} S_I(\mathbf{x}_p)\, p_I$
over a finite node connectivity type `ι`. -/
def nodalScalarInterp {ι : Type*} [Fintype ι] (S : ι → ℝ) (pI : ι → ℝ) : ℝ :=
  ∑ I : ι, S I * pI I

/-- Equal-order nodal vector interpolation $\mathbf{u}(\mathbf{x}_p) =
\sum_{I} S_I(\mathbf{x}_p)\, \mathbf{u}_I$ in `EuclideanSpace ℝ (Fin d)` over a finite node
connectivity type `ι`. -/
def nodalVecInterp {ι : Type*} [Fintype ι] {d : ℕ} (S : ι → ℝ)
    (uI : ι → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ I : ι, S I • uI I

section NodalInterp

variable {ι : Type*} [Fintype ι] {d : ℕ}

theorem nodalScalarInterp_def (S pI : ι → ℝ) :
    nodalScalarInterp S pI = ∑ I : ι, S I * pI I := by rfl

theorem nodalVecInterp_def (S : ι → ℝ) (uI : ι → EuclideanSpace ℝ (Fin d)) :
    nodalVecInterp S uI = ∑ I : ι, S I • uI I := by rfl

@[simp, grind =]
theorem nodalVecInterp_apply (S : ι → ℝ) (uI : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    nodalVecInterp S uI j = nodalScalarInterp S (fun I ↦ uI I j) := by
  simp [nodalVecInterp, nodalScalarInterp]

@[simp, grind =]
theorem nodalScalarInterp_zero (S : ι → ℝ) : nodalScalarInterp S 0 = 0 := by
  simp [nodalScalarInterp]

@[simp, grind =]
theorem nodalScalarInterp_zero_left (pI : ι → ℝ) : nodalScalarInterp 0 pI = 0 := by
  simp [nodalScalarInterp]

@[simp, grind =]
theorem nodalScalarInterp_add (S pI qI : ι → ℝ) :
    nodalScalarInterp S (pI + qI) = nodalScalarInterp S pI + nodalScalarInterp S qI := by
  simp [nodalScalarInterp, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem nodalScalarInterp_smul (S : ι → ℝ) (c : ℝ) (pI : ι → ℝ) :
    nodalScalarInterp S (c • pI) = c * nodalScalarInterp S pI := by
  simp only [nodalScalarInterp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ ↦ by ring

@[simp, grind =]
theorem nodalScalarInterp_neg (S pI : ι → ℝ) :
    nodalScalarInterp S (-pI) = -nodalScalarInterp S pI := by
  simp [nodalScalarInterp, Finset.sum_neg_distrib]

theorem nodalScalarInterp_sub (S pI qI : ι → ℝ) :
    nodalScalarInterp S (pI - qI) = nodalScalarInterp S pI - nodalScalarInterp S qI := by
  rw [sub_eq_add_neg, nodalScalarInterp_add, nodalScalarInterp_neg, ← sub_eq_add_neg]

/-- Constant scalar field reproduction under the partition-of-unity condition $\sum_I S_I = 1$. -/
theorem nodalScalarInterp_const {S : ι → ℝ} (hS : ∑ I : ι, S I = 1) (c : ℝ) :
    nodalScalarInterp S (fun _ ↦ c) = c := by
  rw [nodalScalarInterp, ← Finset.sum_mul, hS, one_mul]

/-- Nonnegative basis weights preserve nonnegativity of nodal scalar fields (e.g., nodal mass and
nodal porosity). -/
theorem nodalScalarInterp_nonneg {S pI : ι → ℝ} (hS : ∀ I, 0 ≤ S I) (hp : ∀ I, 0 ≤ pI I) :
    0 ≤ nodalScalarInterp S pI :=
  Finset.sum_nonneg fun I _ ↦ mul_nonneg (hS I) (hp I)

/-- Convex lower and upper bounds for scalar FE interpolation under nonnegative basis weights
summing to $1$. -/
theorem nodalScalarInterp_mem_Icc {S pI : ι → ℝ} {a b : ℝ}
    (hS₀ : ∀ I, 0 ≤ S I) (hS₁ : ∑ I : ι, S I = 1) (hp : ∀ I, pI I ∈ Icc a b) :
    nodalScalarInterp S pI ∈ Icc a b := by
  refine ⟨?_, ?_⟩
  · calc
      a = ∑ I : ι, S I * a := by rw [← Finset.sum_mul, hS₁, one_mul]
      _ ≤ ∑ I : ι, S I * pI I :=
        Finset.sum_le_sum fun I _ ↦ mul_le_mul_of_nonneg_left (hp I).1 (hS₀ I)
  · calc
      ∑ I : ι, S I * pI I ≤ ∑ I : ι, S I * b :=
        Finset.sum_le_sum fun I _ ↦ mul_le_mul_of_nonneg_left (hp I).2 (hS₀ I)
      _ = b := by rw [← Finset.sum_mul, hS₁, one_mul]

@[simp, grind =]
theorem nodalVecInterp_zero (S : ι → ℝ) :
    nodalVecInterp S (0 : ι → EuclideanSpace ℝ (Fin d)) = 0 := by simp [nodalVecInterp]

@[simp, grind =]
theorem nodalVecInterp_zero_left (uI : ι → EuclideanSpace ℝ (Fin d)) :
    nodalVecInterp (0 : ι → ℝ) uI = 0 := by simp [nodalVecInterp]

@[simp, grind =]
theorem nodalVecInterp_add (S : ι → ℝ) (uI vI : ι → EuclideanSpace ℝ (Fin d)) :
    nodalVecInterp S (uI + vI) = nodalVecInterp S uI + nodalVecInterp S vI := by
  simp [nodalVecInterp, smul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem nodalVecInterp_smul (S : ι → ℝ) (c : ℝ) (uI : ι → EuclideanSpace ℝ (Fin d)) :
    nodalVecInterp S (c • uI) = c • nodalVecInterp S uI := by
  simp only [nodalVecInterp, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun I _ ↦ smul_comm _ _ _

@[simp, grind =]
theorem nodalVecInterp_neg (S : ι → ℝ) (uI : ι → EuclideanSpace ℝ (Fin d)) :
    nodalVecInterp S (-uI) = -nodalVecInterp S uI := by
  simp [nodalVecInterp, Finset.sum_neg_distrib]

theorem nodalVecInterp_sub (S : ι → ℝ) (uI vI : ι → EuclideanSpace ℝ (Fin d)) :
    nodalVecInterp S (uI - vI) = nodalVecInterp S uI - nodalVecInterp S vI := by
  rw [sub_eq_add_neg, nodalVecInterp_add, nodalVecInterp_neg, ← sub_eq_add_neg]

/-- Constant vector field reproduction under the partition-of-unity condition $\sum_I S_I = 1$. -/
theorem nodalVecInterp_const {S : ι → ℝ} (hS : ∑ I : ι, S I = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    nodalVecInterp S (fun _ ↦ v) = v := by
  rw [nodalVecInterp, ← Finset.sum_smul, hS, one_smul]

/-- Exact affine vector field reproduction under partition of unity $\sum_I S_I = 1$ and linear
coordinate completeness $\sum_I S_I \mathbf{x}_I = \mathbf{x}$. -/
theorem nodalVecInterp_affine {S : ι → ℝ} {xI : ι → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hS : ∑ I : ι, S I = 1)
    (hLin : nodalVecInterp S xI = x) (u₀ : EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    nodalVecInterp S (fun I ↦ u₀ + A (xI I)) = u₀ + A x := by
  have hsplit : (fun I ↦ u₀ + A (xI I)) = (fun _ ↦ u₀) + (fun I ↦ A (xI I)) := rfl
  rw [hsplit, nodalVecInterp_add, nodalVecInterp_const hS u₀]
  congr 1
  rw [← hLin, nodalVecInterp_def, nodalVecInterp_def, map_sum]
  exact Finset.sum_congr rfl fun I _ ↦ (A.map_smul (S I) (xI I)).symm

/-- Spatial Fréchet derivative of a B-spline-interpolated scalar field (such as the blurred
porosity field $\theta(\mathbf{x}) = \sum_I S_I(\mathbf{x})\,\theta_I$), yielding
$\nabla \theta(\mathbf{x}) = \sum_I \theta_I\,\nabla S_I(\mathbf{x})$ via inner product. -/
theorem fderiv_nodalScalarInterp_quadBSplineBasis {h : ℝ} (hh : h ≠ 0)
    (xI : ι → EuclideanSpace ℝ (Fin d)) (θI : ι → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ nodalScalarInterp (fun I ↦ quadBSplineBasis h (xI I) y) θI) x v =
      inner ℝ (nodalVecInterp θI (fun I ↦ quadBSplineGrad h (xI I) x)) v := by
  have hsum : HasFDerivAt
      (∑ I ∈ (Finset.univ : Finset ι), fun y ↦ quadBSplineBasis h (xI I) y * θI I)
      (∑ I : ι, θI I • ∑ α : Fin d, quadBSplinePartial h (xI I) x α •
        PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) α) x :=
    HasFDerivAt.sum fun I _ ↦ (hasFDerivAt_quadBSplineBasis hh (xI I) x).mul_const (θI I)
  have hfn : (fun y ↦ nodalScalarInterp (fun I ↦ quadBSplineBasis h (xI I) y) θI) =
      ∑ I ∈ (Finset.univ : Finset ι), fun y ↦ quadBSplineBasis h (xI I) y * θI I := by
    ext y; simp [nodalScalarInterp_def]
  rw [hfn, hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, PiLp.inner_apply, nodalVecInterp_apply,
    nodalScalarInterp_def, quadBSplineGrad_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ ↦ by ring

end NodalInterp

end Papers.arxiv_2402_11719

end
end
