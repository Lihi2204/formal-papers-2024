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

public import Papers.arxiv_2401_09129.BezierCurve

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Canonical Circular Arc, Geometric Continuity, Radial Errors, and Hausdorff Distance

This module formalizes the geometric approximation framework of Section 2 of Ada Šadl Praprotnik,
Aleš Vavpetič, and Emil Žagar, *Optimal one-sided approximants of circular arc*
(`arXiv:2401.09129v1`):

1. **Canonical unit circular arc and planar similarities**: the parameterization
   $\mathbf{c}(\alpha) = (\cos \alpha, \sin \alpha)$ (`Papers.arxiv_2401_09129.unitCircularArc`),
   its smoothness, derivatives, unit tangent, and constant unit signed curvature, together with
   planar similarity transformations (`Papers.arxiv_2401_09129.planarSimilarity`), inner/outer
   radius preservation, and homogeneous scaling of Hausdorff distance.
2. **Geometric continuity $G^0$, $G^1$, $G^2$ and symmetric Bézier control polygons**: endpoint
   position, tangent-direction, and signed-curvature interpolation predicates
   (`Papers.arxiv_2401_09129.IsG0ArcApprox`, `Papers.arxiv_2401_09129.IsG1ArcApprox`,
   `Papers.arxiv_2401_09129.IsG2ArcApprox`) and exact unique Bézier control-polygon
   characterizations for abscissa-symmetric polynomial curves of degrees $2$, $3$, and $4$
   (including the quarter-turn limit $\varphi = \pi / 2$ in the quartic $G^2$ case).
3. **Simplified radial error, radial error, one-sided predicates, and Hausdorff distance**: the
   simplified radial error $\psi(t) = \|\mathbf{p}(t)\|_2^2 - 1$
   (`Papers.arxiv_2401_09129.simplifiedRadialError`), radial error $\psi_r(t) = \sqrt{\psi(t) + 1}
   - 1$ (`Papers.arxiv_2401_09129.radialError`), inner and outer approximation predicates
   (`Papers.arxiv_2401_09129.IsInnerApprox`, `Papers.arxiv_2401_09129.IsOuterApprox`), uniform
   error norms (`Papers.arxiv_2401_09129.maxSimplifiedError`,
   `Papers.arxiv_2401_09129.maxRadialError`), order-equivalence between $\psi$ and $\psi_r$ for
   inner and outer approximants, and exact coincidence of
   `Papers.arxiv_2401_09129.arcHausdorffDist` with `Papers.arxiv_2401_09129.maxRadialError` for
   curves and Bézier control polygons contained in the angular sector $[-\varphi, \varphi]$.

## Main declarations

- `Papers.arxiv_2401_09129.unitCircularArc`, `Papers.arxiv_2401_09129.unitCircularArc_def`,
  `Papers.arxiv_2401_09129.unitCircularArc_zero_coord`,
  `Papers.arxiv_2401_09129.unitCircularArc_one_coord`,
  `Papers.arxiv_2401_09129.unitCircularArc_neg`, `Papers.arxiv_2401_09129.norm_unitCircularArc`,
  `Papers.arxiv_2401_09129.contDiff_unitCircularArc`,
  `Papers.arxiv_2401_09129.differentiable_unitCircularArc`,
  `Papers.arxiv_2401_09129.continuous_unitCircularArc`,
  `Papers.arxiv_2401_09129.deriv_unitCircularArc`,
  `Papers.arxiv_2401_09129.deriv_two_unitCircularArc`,
  `Papers.arxiv_2401_09129.curveTangent_unitCircularArc`,
  `Papers.arxiv_2401_09129.planarSignedCurvature_unitCircularArc`.
- `Papers.arxiv_2401_09129.planarSimilarity`, `Papers.arxiv_2401_09129.planarSimilarity_def`,
  `Papers.arxiv_2401_09129.planarSimilarity_apply`,
  `Papers.arxiv_2401_09129.dist_planarSimilarity`,
  `Papers.arxiv_2401_09129.norm_planarSimilarity_sub_le_iff`,
  `Papers.arxiv_2401_09129.le_norm_planarSimilarity_sub_iff`,
  `Papers.arxiv_2401_09129.hausdorffDist_image_planarSimilarity`.
- `Papers.arxiv_2401_09129.IsG0ArcApprox`, `Papers.arxiv_2401_09129.isG0ArcApprox_def`,
  `Papers.arxiv_2401_09129.isG0ArcApprox_iff`,
  `Papers.arxiv_2401_09129.isG0ArcApprox_bezierCurve_iff`,
  `Papers.arxiv_2401_09129.IsG1ArcApprox`, `Papers.arxiv_2401_09129.isG1ArcApprox_def`,
  `Papers.arxiv_2401_09129.IsG1ArcApprox.isG0ArcApprox`,
  `Papers.arxiv_2401_09129.isG1ArcApprox_iff_exists_pos_smul`,
  `Papers.arxiv_2401_09129.IsG2ArcApprox`, `Papers.arxiv_2401_09129.isG2ArcApprox_def`,
  `Papers.arxiv_2401_09129.IsG2ArcApprox.isG1ArcApprox`,
  `Papers.arxiv_2401_09129.isG2ArcApprox_iff`.
- `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_two_symm_g0_iff`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_three_symm_g0_iff`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_three_symm_g1_iff`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_four_symm_g1_iff`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_four_symm_g2_iff`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_four_symm_g2_pi_div_two_iff`.
- `Papers.arxiv_2401_09129.simplifiedRadialError`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_def`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_apply`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_ge_neg_one`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_endpoints_of_isG0ArcApprox`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_neg_of_isAbscissaSymmetric`,
  `Papers.arxiv_2401_09129.radialError`, `Papers.arxiv_2401_09129.radialError_def`,
  `Papers.arxiv_2401_09129.radialError_eq_norm_sub_one`,
  `Papers.arxiv_2401_09129.radialError_neg_of_isAbscissaSymmetric`,
  `Papers.arxiv_2401_09129.IsInnerApprox`, `Papers.arxiv_2401_09129.isInnerApprox_def`,
  `Papers.arxiv_2401_09129.isInnerApprox_iff_norm_le_one`,
  `Papers.arxiv_2401_09129.isInnerApprox_iff_of_isAbscissaSymmetric`,
  `Papers.arxiv_2401_09129.IsOuterApprox`, `Papers.arxiv_2401_09129.isOuterApprox_def`,
  `Papers.arxiv_2401_09129.isOuterApprox_iff_one_le_norm`,
  `Papers.arxiv_2401_09129.isOuterApprox_iff_of_isAbscissaSymmetric`.
- `Papers.arxiv_2401_09129.maxSimplifiedError`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_def`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_nonneg`,
  `Papers.arxiv_2401_09129.abs_simplifiedRadialError_le_maxSimplifiedError`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_le_iff`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_le_iff_of_isAbscissaSymmetric`,
  `Papers.arxiv_2401_09129.le_maxSimplifiedError_of_mem`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_eq_of_bound_and_attained`,
  `Papers.arxiv_2401_09129.exists_mem_Icc_abs_simplifiedRadialError_eq`,
  `Papers.arxiv_2401_09129.maxRadialError`, `Papers.arxiv_2401_09129.maxRadialError_def`,
  `Papers.arxiv_2401_09129.maxRadialError_nonneg`,
  `Papers.arxiv_2401_09129.abs_radialError_le_maxRadialError`,
  `Papers.arxiv_2401_09129.maxRadialError_le_iff`,
  `Papers.arxiv_2401_09129.le_maxRadialError_of_mem`,
  `Papers.arxiv_2401_09129.maxRadialError_eq_of_bound_and_attained`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_le_one_of_isInnerApprox`,
  `Papers.arxiv_2401_09129.maxRadialError_eq_of_isInnerApprox`,
  `Papers.arxiv_2401_09129.maxRadialError_eq_of_isOuterApprox`,
  `Papers.arxiv_2401_09129.maxRadialError_le_iff_maxSimplifiedError_le_of_isInnerApprox`,
  `Papers.arxiv_2401_09129.maxRadialError_lt_iff_maxSimplifiedError_lt_of_isInnerApprox`,
  `Papers.arxiv_2401_09129.maxRadialError_le_iff_maxSimplifiedError_le_of_isOuterApprox`,
  `Papers.arxiv_2401_09129.maxRadialError_lt_iff_maxSimplifiedError_lt_of_isOuterApprox`.
- `Papers.arxiv_2401_09129.arcHausdorffDist`, `Papers.arxiv_2401_09129.arcHausdorffDist_def`,
  `Papers.arxiv_2401_09129.maxRadialError_le_arcHausdorffDist`,
  `Papers.arxiv_2401_09129.arcHausdorffDist_eq_maxRadialError_of_in_sector`,
  `arcHausdorffDist_bezierCurve_eq_maxRadialError_of_control_sector`.

## Source correspondence

- `\label{sec:preliminaries}` (Section 2, lines 135–195):
  - Canonical unit circular arc $\mathbf{c}(\alpha) = (\cos \alpha, \sin \alpha)^T$ and invariance
    under translation, rotation, and scaling (lines 135–140):
    `Papers.arxiv_2401_09129.unitCircularArc`, `Papers.arxiv_2401_09129.planarSimilarity`,
    `Papers.arxiv_2401_09129.hausdorffDist_image_planarSimilarity`.
  - Geometric continuity conditions $G^0$, $G^1$, $G^2$ and parameter counting for
    abscissa-symmetric Bézier curves of degrees $2, 3, 4$ (lines 141, 167–190; together with the
    control polygons of `\label{sec:G20}`, and `\label{sec:G41}`):
    `Papers.arxiv_2401_09129.IsG0ArcApprox`, `Papers.arxiv_2401_09129.IsG1ArcApprox`,
    `Papers.arxiv_2401_09129.IsG2ArcApprox`,
    `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_two_symm_g0_iff`,
    `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_three_symm_g0_iff`,
    `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_three_symm_g1_iff`,
    `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_four_symm_g1_iff`,
    `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_four_symm_g2_iff`,
    `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_four_symm_g2_pi_div_two_iff`.
  - Simplified radial error $\psi$, radial error $\psi_r = \sqrt{\psi + 1} - 1$, inner and outer
    approximants, uniform error `\label{eq:m_p}`, and equivalence of optimality between $\psi$ and
    $\psi_r$ (lines 142–157, 179–182):
    `Papers.arxiv_2401_09129.simplifiedRadialError`, `Papers.arxiv_2401_09129.radialError`,
    `Papers.arxiv_2401_09129.IsInnerApprox`, `Papers.arxiv_2401_09129.IsOuterApprox`,
    `Papers.arxiv_2401_09129.maxSimplifiedError`, `Papers.arxiv_2401_09129.maxRadialError`,
    `Papers.arxiv_2401_09129.maxRadialError_eq_of_isInnerApprox`,
    `Papers.arxiv_2401_09129.maxRadialError_eq_of_isOuterApprox`,
    `Papers.arxiv_2401_09129.maxRadialError_le_iff_maxSimplifiedError_le_of_isInnerApprox`,
    `Papers.arxiv_2401_09129.maxRadialError_le_iff_maxSimplifiedError_le_of_isOuterApprox`.
- `\label{sec:examples}` (Section 8, lines 956–959, and Section 2, lines 150–152):
  - Coincidence of the uniform radial distance $|\psi_r|$ with the Hausdorff distance:
    `Papers.arxiv_2401_09129.arcHausdorffDist`,
    `Papers.arxiv_2401_09129.maxRadialError_le_arcHausdorffDist`,
    `Papers.arxiv_2401_09129.arcHausdorffDist_eq_maxRadialError_of_in_sector`,
    `arcHausdorffDist_bezierCurve_eq_maxRadialError_of_control_sector`.

## Formalization Notes

None.
-/

public section

open Set
open scoped ContDiff

namespace Papers.arxiv_2401_09129

/-! ### 1. Canonical unit circular arc and planar similarity invariance -/

section UnitCircularArc

/-- The canonical unit circular arc parameterization
$\mathbf{c}(\alpha) = (\cos \alpha, \sin \alpha)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitCircularArc (α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (Real.cos α) (Real.sin α)

/-- Definitional unfolding of `Papers.arxiv_2401_09129.unitCircularArc`. -/
lemma unitCircularArc_def (α : ℝ) :
    unitCircularArc α = planarPoint (Real.cos α) (Real.sin α) := by rfl

/-- First coordinate of `Papers.arxiv_2401_09129.unitCircularArc`. -/
@[simp, grind =]
lemma unitCircularArc_zero_coord (α : ℝ) : (unitCircularArc α) 0 = Real.cos α := by
  rw [unitCircularArc_def, planarPoint_zero]

/-- Second coordinate of `Papers.arxiv_2401_09129.unitCircularArc`. -/
@[simp, grind =]
lemma unitCircularArc_one_coord (α : ℝ) : (unitCircularArc α) 1 = Real.sin α := by
  rw [unitCircularArc_def, planarPoint_one]

/-- Reflection across the abscissa: $\mathbf{c}(-\alpha) = (\cos \alpha, -\sin \alpha)$. -/
lemma unitCircularArc_neg (α : ℝ) :
    unitCircularArc (-α) = planarPoint (Real.cos α) (-Real.sin α) := by
  rw [unitCircularArc_def, Real.cos_neg, Real.sin_neg]

/-- Every point on `Papers.arxiv_2401_09129.unitCircularArc` has Euclidean norm $1$. -/
@[simp]
theorem norm_unitCircularArc (α : ℝ) : ‖unitCircularArc α‖ = 1 := by
  rw [norm_eq_sqrt_coords, unitCircularArc_zero_coord, unitCircularArc_one_coord,
    Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- The canonical unit circular arc is smooth ($C^k$ for every $k \in \mathbb{N}_\infty^\omega$). -/
@[fun_prop]
theorem contDiff_unitCircularArc {k : WithTop ℕ∞} : ContDiff ℝ k unitCircularArc := by
  have heq : unitCircularArc =
      fun α : ℝ ↦ Real.cos α • planarPoint 1 0 + Real.sin α • planarPoint 0 1 := by
    funext α; rw [unitCircularArc_def, planarPoint_smul, planarPoint_smul, planarPoint_add]; simp
  rw [heq]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- `Papers.arxiv_2401_09129.unitCircularArc` is everywhere differentiable on $\mathbb{R}$. -/
@[fun_prop]
theorem differentiable_unitCircularArc : Differentiable ℝ unitCircularArc :=
  (contDiff_unitCircularArc (k := 1)).differentiable one_ne_zero

/-- `Papers.arxiv_2401_09129.unitCircularArc` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_unitCircularArc : Continuous unitCircularArc :=
  (contDiff_unitCircularArc (k := 0)).continuous

/-- First derivative of `Papers.arxiv_2401_09129.unitCircularArc`:
$\mathbf{c}'(\alpha) = (-\sin \alpha, \cos \alpha)$. -/
theorem deriv_unitCircularArc (α : ℝ) :
    deriv unitCircularArc α = planarPoint (-Real.sin α) (Real.cos α) := by
  rw [funext unitCircularArc_def,
    deriv_planarPoint Real.differentiableAt_cos Real.differentiableAt_sin,
    Real.deriv_cos, Real.deriv_sin]

/-- Second derivative of `Papers.arxiv_2401_09129.unitCircularArc`:
$\mathbf{c}''(\alpha) = (-\cos \alpha, -\sin \alpha)$. -/
theorem deriv_two_unitCircularArc (α : ℝ) :
    deriv (deriv unitCircularArc) α = planarPoint (-Real.cos α) (-Real.sin α) := by
  rw [funext deriv_unitCircularArc,
    deriv_planarPoint Real.differentiableAt_sin.fun_neg Real.differentiableAt_cos,
    deriv.fun_neg, Real.deriv_sin, Real.deriv_cos]

/-- Unit tangent vector of `Papers.arxiv_2401_09129.unitCircularArc`:
$T_{\mathbf{c}}(\alpha) = (-\sin \alpha, \cos \alpha)$. -/
theorem curveTangent_unitCircularArc (α : ℝ) :
    InnerProductGeometry.curveTangent unitCircularArc α =
      planarPoint (-Real.sin α) (Real.cos α) := by
  have hrot : planarPoint (-Real.sin α) (Real.cos α) = planarRot90 (unitCircularArc α) := by
    rw [unitCircularArc_def, planarRot90_planarPoint]
  rw [InnerProductGeometry.curveTangent_def, deriv_unitCircularArc, hrot, norm_planarRot90,
    norm_unitCircularArc, inv_one, one_smul]

/-- The planar signed curvature of `Papers.arxiv_2401_09129.unitCircularArc` is identically $1$.
-/
theorem planarSignedCurvature_unitCircularArc (α : ℝ) :
    planarSignedCurvature unitCircularArc α = 1 := by
  have hrot : planarPoint (-Real.sin α) (Real.cos α) = planarRot90 (unitCircularArc α) := by
    rw [unitCircularArc_def, planarRot90_planarPoint]
  rw [planarSignedCurvature_def, deriv_unitCircularArc, deriv_two_unitCircularArc,
    planarPoint_zero, planarPoint_one, planarPoint_zero, planarPoint_one, hrot, norm_planarRot90,
    norm_unitCircularArc]
  have hcs : (-Real.sin α) * (-Real.sin α) - Real.cos α * (-Real.cos α) = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq α]
  rw [hcs]; norm_num

/-- Planar similarity transformation $x \mapsto r \cdot O(x) + v_0$ combining an orthogonal
transformation $O$, scaling by $r \in \mathbb{R}$, and translation by $v_0$. -/
noncomputable def planarSimilarity (r : ℝ)
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v₀ x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  r • O x + v₀

/-- Definitional unfolding of `Papers.arxiv_2401_09129.planarSimilarity` as a map. -/
lemma planarSimilarity_def (r : ℝ)
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v₀ : EuclideanSpace ℝ (Fin 2)) :
    planarSimilarity r O v₀ = fun x ↦ r • O x + v₀ := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2401_09129.planarSimilarity`. -/
@[simp, grind =]
lemma planarSimilarity_apply (r : ℝ)
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v₀ x : EuclideanSpace ℝ (Fin 2)) :
    planarSimilarity r O v₀ x = r • O x + v₀ := by rfl

/-- A planar similarity with scale factor $r \ge 0$ scales all pairwise Euclidean distances by
$r$. -/
theorem dist_planarSimilarity {r : ℝ} (hr : 0 ≤ r)
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v₀ x y : EuclideanSpace ℝ (Fin 2)) :
    dist (planarSimilarity r O v₀ x) (planarSimilarity r O v₀ y) = r * dist x y := by
  rw [planarSimilarity_apply, planarSimilarity_apply, dist_add_right, dist_eq_norm,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, ← map_sub, O.norm_map,
    ← dist_eq_norm]

/-- A positive-scale planar similarity maps the closed unit disk to the closed disk of radius $r$
centered at $v_0$: preserving inner approximants. -/
theorem norm_planarSimilarity_sub_le_iff {r : ℝ} (hr : 0 < r)
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v₀ x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarSimilarity r O v₀ x - v₀‖ ≤ r ↔ ‖x‖ ≤ 1 := by
  rw [planarSimilarity_apply, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, O.norm_map, mul_le_iff_le_one_right hr]

/-- A positive-scale planar similarity maps the exterior of the open unit disk to the exterior of
the open disk of radius $r$ centered at $v_0$: preserving outer approximants. -/
theorem le_norm_planarSimilarity_sub_iff {r : ℝ} (hr : 0 < r)
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v₀ x : EuclideanSpace ℝ (Fin 2)) :
    r ≤ ‖planarSimilarity r O v₀ x - v₀‖ ↔ 1 ≤ ‖x‖ := by
  rw [planarSimilarity_apply, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, O.norm_map, le_mul_iff_one_le_right hr]

private lemma hausdorffDist_image_planarSimilarity_le {r : ℝ} (hr : 0 < r)
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v₀ : EuclideanSpace ℝ (Fin 2)) {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A.Nonempty) (hbA : Bornology.IsBounded A)
    (hB : B.Nonempty) (hbB : Bornology.IsBounded B) :
    Metric.hausdorffDist (planarSimilarity r O v₀ '' A) (planarSimilarity r O v₀ '' B) ≤
      r * Metric.hausdorffDist A B := by
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  refine Metric.hausdorffDist_le_of_infDist (mul_nonneg hr.le Metric.hausdorffDist_nonneg)
    (fun x' hx' ↦ ?_) (fun y' hy' ↦ ?_)
  · rcases hx' with ⟨x, hx, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx
      (lt_add_of_pos_right _ (div_pos hε hr)) hfin
    calc
      Metric.infDist (planarSimilarity r O v₀ x) (planarSimilarity r O v₀ '' B)
          ≤ dist (planarSimilarity r O v₀ x) (planarSimilarity r O v₀ y) :=
        Metric.infDist_le_dist_of_mem ⟨y, hy, rfl⟩
      _ = r * dist x y := dist_planarSimilarity hr.le O v₀ x y
      _ < r * (Metric.hausdorffDist A B + ε / r) := mul_lt_mul_of_pos_left hxy hr
      _ = r * Metric.hausdorffDist A B + ε := by rw [mul_add, mul_div_cancel₀ ε hr.ne']
  · rcases hy' with ⟨y, hy, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨x, hx, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hy
      (lt_add_of_pos_right _ (div_pos hε hr)) hfin
    calc
      Metric.infDist (planarSimilarity r O v₀ y) (planarSimilarity r O v₀ '' A)
          ≤ dist (planarSimilarity r O v₀ y) (planarSimilarity r O v₀ x) :=
        Metric.infDist_le_dist_of_mem ⟨x, hx, rfl⟩
      _ = r * dist y x := dist_planarSimilarity hr.le O v₀ y x
      _ < r * (Metric.hausdorffDist A B + ε / r) := by
        rw [dist_comm]; exact mul_lt_mul_of_pos_left hxy hr
      _ = r * Metric.hausdorffDist A B + ε := by rw [mul_add, mul_div_cancel₀ ε hr.ne']

/-- A planar similarity with scale factor $r > 0$ scales the Hausdorff distance between bounded
nonempty planar sets by $r$. -/
theorem hausdorffDist_image_planarSimilarity {r : ℝ} (hr : 0 < r)
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v₀ : EuclideanSpace ℝ (Fin 2)) {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A.Nonempty) (hbA : Bornology.IsBounded A)
    (hB : B.Nonempty) (hbB : Bornology.IsBounded B) :
    Metric.hausdorffDist (planarSimilarity r O v₀ '' A) (planarSimilarity r O v₀ '' B) =
      r * Metric.hausdorffDist A B := by
  refine le_antisymm (hausdorffDist_image_planarSimilarity_le hr O v₀ hA hbA hB hbB) ?_
  have hlip : LipschitzWith ⟨r, hr.le⟩ (planarSimilarity r O v₀) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ (dist_planarSimilarity hr.le O v₀ x y).le
  let v₁ : EuclideanSpace ℝ (Fin 2) := -(r⁻¹ • O.symm v₀)
  have hinv : ∀ x, planarSimilarity r⁻¹ O.symm v₁ (planarSimilarity r O v₀ x) = x := fun x ↦ by
    simp [v₁, map_add, map_smul, smul_smul, inv_mul_cancel₀ hr.ne']
  have hle := hausdorffDist_image_planarSimilarity_le (inv_pos.mpr hr) O.symm v₁
    (hA.image _) (hlip.isBounded_image hbA) (hB.image _) (hlip.isBounded_image hbB)
  have hcomp : planarSimilarity r⁻¹ O.symm v₁ ∘ planarSimilarity r O v₀ = id := funext hinv
  rw [← Set.image_comp, ← Set.image_comp, hcomp, Set.image_id, Set.image_id] at hle
  exact (le_inv_mul_iff₀ hr).mp hle

end UnitCircularArc

/-! ### 2. Geometric continuity $G^0$, $G^1$, $G^2$ and Bézier control-polygon characterizations -/

section GeometricContinuity

/-- Predicate asserting that a planar curve $p : \mathbb{R} \to \mathbb{R}^2$ on $[-1, 1]$ is a
$G^0$ approximant of the canonical circular arc of half-angle $\varphi$, interpolating both
boundary points: $p(-1) = \mathbf{c}(-\varphi)$ and $p(1) = \mathbf{c}(\varphi)$. -/
def IsG0ArcApprox (φ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  p (-1) = unitCircularArc (-φ) ∧ p 1 = unitCircularArc φ

/-- Definitional unfolding of `Papers.arxiv_2401_09129.IsG0ArcApprox`. -/
lemma isG0ArcApprox_def (φ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsG0ArcApprox φ p = (p (-1) = unitCircularArc (-φ) ∧ p 1 = unitCircularArc φ) := by rfl

/-- Explicit coordinate-point characterization of `Papers.arxiv_2401_09129.IsG0ArcApprox`. -/
@[grind =]
lemma isG0ArcApprox_iff (φ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsG0ArcApprox φ p ↔
      p (-1) = planarPoint (Real.cos φ) (-Real.sin φ) ∧
        p 1 = planarPoint (Real.cos φ) (Real.sin φ) := by
  rw [isG0ArcApprox_def, unitCircularArc_neg, unitCircularArc_def]

/-- Endpoint characterization of $G^0$ circular arc interpolation for a planar Bézier curve. -/
theorem isG0ArcApprox_bezierCurve_iff {n : ℕ} (φ : ℝ)
    (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    IsG0ArcApprox φ (bezierCurve b) ↔
      b 0 = planarPoint (Real.cos φ) (-Real.sin φ) ∧
        b (Fin.last n) = planarPoint (Real.cos φ) (Real.sin φ) := by
  rw [isG0ArcApprox_iff, bezierCurve_neg_one, bezierCurve_one]

/-- Predicate asserting that $p : \mathbb{R} \to \mathbb{R}^2$ is a $G^1$ approximant of the
canonical circular arc of half-angle $\varphi$: it is a $G^0$ approximant that is regular at
$t = \mp 1$ and matches the unit tangent vectors of $\mathbf{c}$ at both boundary points. -/
def IsG1ArcApprox (φ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsG0ArcApprox φ p ∧ deriv p (-1) ≠ 0 ∧ deriv p 1 ≠ 0 ∧
    InnerProductGeometry.curveTangent p (-1) =
      InnerProductGeometry.curveTangent unitCircularArc (-φ) ∧
    InnerProductGeometry.curveTangent p 1 =
      InnerProductGeometry.curveTangent unitCircularArc φ

/-- Definitional unfolding of `Papers.arxiv_2401_09129.IsG1ArcApprox`. -/
lemma isG1ArcApprox_def (φ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsG1ArcApprox φ p =
      (IsG0ArcApprox φ p ∧ deriv p (-1) ≠ 0 ∧ deriv p 1 ≠ 0 ∧
        InnerProductGeometry.curveTangent p (-1) =
          InnerProductGeometry.curveTangent unitCircularArc (-φ) ∧
        InnerProductGeometry.curveTangent p 1 =
          InnerProductGeometry.curveTangent unitCircularArc φ) := by rfl

/-- Every $G^1$ circular arc approximant is a $G^0$ circular arc approximant. -/
theorem IsG1ArcApprox.isG0ArcApprox {φ : ℝ} {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsG1ArcApprox φ p) : IsG0ArcApprox φ p :=
  h.1

private lemma deriv_ne_zero_and_curveTangent_eq_iff {p : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    (deriv p t ≠ 0 ∧ InnerProductGeometry.curveTangent p t = u) ↔
      ∃ c > (0 : ℝ), deriv p t = c • u := by
  refine ⟨fun ⟨hne, htan⟩ ↦ ?_, fun ⟨c, hc, hderiv⟩ ↦ ?_⟩
  · refine ⟨‖deriv p t‖, norm_pos_iff.mpr hne, ?_⟩
    rw [← htan, InnerProductGeometry.curveTangent_def, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]
  · have hnorm : ‖deriv p t‖ = c := by
      rw [hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hc, hu, mul_one]
    refine ⟨norm_ne_zero_iff.mp (hnorm.symm ▸ hc.ne'), ?_⟩
    rw [InnerProductGeometry.curveTangent_def, hnorm, hderiv, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]

/-- Characterization of $G^1$ circular arc interpolation by positive scalar multiples of the
endpoint tangent vectors $(\sin \varphi, \cos \varphi)$ and $(-\sin \varphi, \cos \varphi)$. -/
theorem isG1ArcApprox_iff_exists_pos_smul (φ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsG1ArcApprox φ p ↔
      IsG0ArcApprox φ p ∧
        (∃ c₁ > (0 : ℝ), deriv p (-1) = c₁ • planarPoint (Real.sin φ) (Real.cos φ)) ∧
        (∃ c₂ > (0 : ℝ), deriv p 1 = c₂ • planarPoint (-Real.sin φ) (Real.cos φ)) := by
  have htan_neg : InnerProductGeometry.curveTangent unitCircularArc (-φ) =
      planarPoint (Real.sin φ) (Real.cos φ) := by
    rw [curveTangent_unitCircularArc, Real.sin_neg, neg_neg, Real.cos_neg]
  have hu_neg : ‖planarPoint (Real.sin φ) (Real.cos φ)‖ = 1 := by
    rw [norm_eq_sqrt_coords, planarPoint_zero, planarPoint_one, Real.sin_sq_add_cos_sq,
      Real.sqrt_one]
  have hu_pos : ‖planarPoint (-Real.sin φ) (Real.cos φ)‖ = 1 := by
    rw [norm_eq_sqrt_coords, planarPoint_zero, planarPoint_one, neg_sq, Real.sin_sq_add_cos_sq,
      Real.sqrt_one]
  rw [isG1ArcApprox_def, htan_neg, curveTangent_unitCircularArc φ]
  refine ⟨fun ⟨hg0, hne_neg, hne_pos, ht_neg, ht_pos⟩ ↦
    ⟨hg0, (deriv_ne_zero_and_curveTangent_eq_iff hu_neg).mp ⟨hne_neg, ht_neg⟩,
      (deriv_ne_zero_and_curveTangent_eq_iff hu_pos).mp ⟨hne_pos, ht_pos⟩⟩,
    fun ⟨hg0, hex_neg, hex_pos⟩ ↦ ?_⟩
  obtain ⟨hne_neg, ht_neg⟩ := (deriv_ne_zero_and_curveTangent_eq_iff hu_neg).mpr hex_neg
  obtain ⟨hne_pos, ht_pos⟩ := (deriv_ne_zero_and_curveTangent_eq_iff hu_pos).mpr hex_pos
  exact ⟨hg0, hne_neg, hne_pos, ht_neg, ht_pos⟩

/-- Predicate asserting that $p : \mathbb{R} \to \mathbb{R}^2$ is a $G^2$ approximant of the
canonical circular arc of half-angle $\varphi$: it is a $G^1$ approximant whose planar signed
curvature equals that of $\mathbf{c}$ at $t = \mp 1$. -/
def IsG2ArcApprox (φ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsG1ArcApprox φ p ∧
    planarSignedCurvature p (-1) = planarSignedCurvature unitCircularArc (-φ) ∧
    planarSignedCurvature p 1 = planarSignedCurvature unitCircularArc φ

/-- Definitional unfolding of `Papers.arxiv_2401_09129.IsG2ArcApprox`. -/
lemma isG2ArcApprox_def (φ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsG2ArcApprox φ p =
      (IsG1ArcApprox φ p ∧
        planarSignedCurvature p (-1) = planarSignedCurvature unitCircularArc (-φ) ∧
        planarSignedCurvature p 1 = planarSignedCurvature unitCircularArc φ) := by rfl

/-- Every $G^2$ circular arc approximant is a $G^1$ circular arc approximant. -/
theorem IsG2ArcApprox.isG1ArcApprox {φ : ℝ} {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsG2ArcApprox φ p) : IsG1ArcApprox φ p :=
  h.1

/-- Characterization of `Papers.arxiv_2401_09129.IsG2ArcApprox` by unit signed curvature at
$t = \mp 1$. -/
theorem isG2ArcApprox_iff (φ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsG2ArcApprox φ p ↔
      IsG1ArcApprox φ p ∧ planarSignedCurvature p (-1) = 1 ∧ planarSignedCurvature p 1 = 1 := by
  rw [isG2ArcApprox_def, planarSignedCurvature_unitCircularArc,
    planarSignedCurvature_unitCircularArc]

private lemma eq_of_sin_cos_smul_eq {φ a b : ℝ}
    (hs : a * Real.sin φ = b * Real.sin φ) (hc : a * Real.cos φ = b * Real.cos φ) :
    a = b := by
  have hsub_s : (a - b) * Real.sin φ = 0 := by linarith
  have hsub_c : (a - b) * Real.cos φ = 0 := by linarith
  have hsum : (a - b) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) = 0 := by
    calc
      (a - b) * (Real.sin φ ^ 2 + Real.cos φ ^ 2)
          = ((a - b) * Real.sin φ) * Real.sin φ + ((a - b) * Real.cos φ) * Real.cos φ := by ring
      _ = 0 := by rw [hsub_s, hsub_c]; ring
  rw [Real.sin_sq_add_cos_sq, mul_one] at hsum
  exact sub_eq_zero.mp hsum

/-- Unique Bézier control-polygon characterization of abscissa-symmetric quadratic ($n = 2$) $G^0$
approximants of the circular arc of half-angle $\varphi$. -/
theorem isPlanarPolyCurveDeg_two_symm_g0_iff (φ : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsPlanarPolyCurveDeg 2 p ∧ IsAbscissaSymmetric p ∧ IsG0ArcApprox φ p) ↔
      ∃! ξ : ℝ, p = bezierCurve ![planarPoint (Real.cos φ) (-Real.sin φ),
        planarPoint ξ 0, planarPoint (Real.cos φ) (Real.sin φ)] := by
  refine ⟨fun ⟨hdeg, hsym, hg0⟩ ↦ ?_, fun ⟨ξ, hp, _⟩ ↦ ?_⟩
  · obtain ⟨b, rfl, _⟩ := (isPlanarPolyCurveDeg_iff_exists_unique_bezierCurve 2 p).mp hdeg
    obtain ⟨hb0, hb2⟩ := (isG0ArcApprox_bezierCurve_iff φ b).mp hg0
    have hrev := (isAbscissaSymmetric_bezierCurve_iff b).mp hsym 1
    have hrev1 : (Fin.rev (1 : Fin 3)) = 1 := by decide
    rw [hrev1] at hrev
    have hb1_one : (b 1) 1 = 0 := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hrev
      simp only [planarPoint_one] at h1; linarith
    have hb1 : b 1 = planarPoint ((b 1) 0) 0 := by
      conv_lhs => rw [← planarPoint_eta (b 1)]
      rw [hb1_one]
    refine ⟨(b 1) 0, ?_, fun ξ' hξ' ↦ ?_⟩
    · congr 1; ext i : 1; fin_cases i
      · exact hb0
      · exact hb1
      · exact hb2
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
        (congrFun (bezierCurve_injective hξ'.symm) 1)
      simpa using h1
  · rw [hp]
    refine ⟨isPlanarPolyCurveDeg_bezierCurve _, ?_, ?_⟩
    · rw [isAbscissaSymmetric_bezierCurve_iff]; intro i; fin_cases i <;> simp [Fin.rev]
    · rw [isG0ArcApprox_bezierCurve_iff]; exact ⟨rfl, rfl⟩

/-- Unique Bézier control-polygon characterization of abscissa-symmetric cubic ($n = 3$) $G^0$
approximants of the circular arc of half-angle $\varphi$. -/
theorem isPlanarPolyCurveDeg_three_symm_g0_iff (φ : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsPlanarPolyCurveDeg 3 p ∧ IsAbscissaSymmetric p ∧ IsG0ArcApprox φ p) ↔
      ∃! q : ℝ × ℝ, p = bezierCurve ![planarPoint (Real.cos φ) (-Real.sin φ),
        planarPoint q.1 (-q.2), planarPoint q.1 q.2,
        planarPoint (Real.cos φ) (Real.sin φ)] := by
  refine ⟨fun ⟨hdeg, hsym, hg0⟩ ↦ ?_, fun ⟨q, hp, _⟩ ↦ ?_⟩
  · obtain ⟨b, rfl, _⟩ := (isPlanarPolyCurveDeg_iff_exists_unique_bezierCurve 3 p).mp hdeg
    obtain ⟨hb0, hb3⟩ := (isG0ArcApprox_bezierCurve_iff φ b).mp hg0
    have hrev := (isAbscissaSymmetric_bezierCurve_iff b).mp hsym 2
    have hrev2 : (Fin.rev (2 : Fin 4)) = 1 := by decide
    rw [hrev2] at hrev
    refine ⟨((b 2) 0, (b 2) 1), ?_, fun q' hq' ↦ ?_⟩
    · congr 1; ext i : 1; fin_cases i
      · exact hb0
      · exact hrev
      · exact (planarPoint_eta (b 2)).symm
      · exact hb3
    · have h2 := congrFun (bezierCurve_injective hq'.symm) 2
      exact Prod.ext
        (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h2)
        (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h2)
  · rw [hp]
    refine ⟨isPlanarPolyCurveDeg_bezierCurve _, ?_, ?_⟩
    · rw [isAbscissaSymmetric_bezierCurve_iff]; intro i; fin_cases i <;> simp [Fin.rev]
    · rw [isG0ArcApprox_bezierCurve_iff]; exact ⟨rfl, rfl⟩

/-- Unique Bézier control-polygon characterization of abscissa-symmetric cubic ($n = 3$) $G^1$
approximants of the circular arc of half-angle $\varphi$. -/
theorem isPlanarPolyCurveDeg_three_symm_g1_iff (φ : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsPlanarPolyCurveDeg 3 p ∧ IsAbscissaSymmetric p ∧ IsG1ArcApprox φ p) ↔
      ∃! ξ : ℝ, 0 < ξ ∧ p = bezierCurve ![planarPoint (Real.cos φ) (-Real.sin φ),
        planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ),
        planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ),
        planarPoint (Real.cos φ) (Real.sin φ)] := by
  let poly3 : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2) := fun ξ ↦
    ![planarPoint (Real.cos φ) (-Real.sin φ),
      planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ),
      planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ),
      planarPoint (Real.cos φ) (Real.sin φ)]
  have huniq : ∀ {ξ₁ ξ₂ : ℝ}, bezierCurve (poly3 ξ₁) = bezierCurve (poly3 ξ₂) → ξ₁ = ξ₂ := by
    intro ξ₁ ξ₂ heq
    have h1 := congrFun (bezierCurve_injective heq) 1
    have h10 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
    have h11 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h1
    simp only [poly3, Matrix.cons_val_one, Matrix.cons_val_zero, planarPoint_zero,
      planarPoint_one] at h10 h11
    exact eq_of_sin_cos_smul_eq (by linarith) (by linarith)
  refine ⟨fun ⟨hdeg, hsym, hg1⟩ ↦ ?_, fun ⟨ξ, ⟨hξ, hp⟩, _⟩ ↦ ?_⟩
  · obtain ⟨q, hq, _⟩ :=
      (isPlanarPolyCurveDeg_three_symm_g0_iff φ p).mp ⟨hdeg, hsym, hg1.isG0ArcApprox⟩
    obtain ⟨-, ⟨c₁, hc₁, hd_neg⟩, -⟩ := (isG1ArcApprox_iff_exists_pos_smul φ p).mp hg1
    rw [hq, deriv_bezierCurve_three_neg_one] at hd_neg
    have hd0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hd_neg
    have hd1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hd_neg
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, planarPoint_sub, planarPoint_smul,
      planarPoint_zero, planarPoint_one] at hd0 hd1
    let ξ : ℝ := (2 / 3) * c₁
    have hξ_pos : 0 < ξ := by positivity
    have hq1 : q.1 = Real.cos φ + ξ * Real.sin φ := by dsimp [ξ]; linarith
    have hq2 : q.2 = Real.sin φ - ξ * Real.cos φ := by dsimp [ξ]; linarith
    have hp_eq : p = bezierCurve (poly3 ξ) := by
      rw [hq, hq1, hq2]
      have hneg : -(Real.sin φ - ξ * Real.cos φ) = -Real.sin φ + ξ * Real.cos φ := by ring
      rw [hneg]
    exact ⟨ξ, ⟨hξ_pos, hp_eq⟩, fun ξ' ⟨_, hξ'⟩ ↦ huniq (hξ'.symm.trans hp_eq)⟩
  · have hp' : p = bezierCurve (poly3 ξ) := hp
    rw [hp']
    have hsym' : IsAbscissaSymmetric (bezierCurve (poly3 ξ)) := by
      rw [isAbscissaSymmetric_bezierCurve_iff]; intro i
      fin_cases i <;>
        · dsimp [poly3, Fin.rev]
          rw [planarPoint_zero, planarPoint_one, planarPoint_ext_iff]
          exact ⟨rfl, by ring⟩
    have hg0' : IsG0ArcApprox φ (bezierCurve (poly3 ξ)) := by
      rw [isG0ArcApprox_bezierCurve_iff]; exact ⟨rfl, rfl⟩
    refine ⟨isPlanarPolyCurveDeg_bezierCurve _, hsym', ?_⟩
    rw [isG1ArcApprox_iff_exists_pos_smul]
    refine ⟨hg0', ⟨(3 / 2) * ξ, by positivity, ?_⟩, ⟨(3 / 2) * ξ, by positivity, ?_⟩⟩
    · rw [deriv_bezierCurve_three_neg_one]
      have hb1 : poly3 ξ 1 =
          planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ) := rfl
      have hb0 : poly3 ξ 0 = planarPoint (Real.cos φ) (-Real.sin φ) := rfl
      rw [hb1, hb0, planarPoint_sub, planarPoint_smul, planarPoint_smul, planarPoint_ext_iff]
      constructor <;> ring
    · rw [deriv_bezierCurve_three_one]
      have hb3 : poly3 ξ 3 = planarPoint (Real.cos φ) (Real.sin φ) := rfl
      have hb2 : poly3 ξ 2 =
          planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ) := rfl
      rw [hb3, hb2, planarPoint_sub, planarPoint_smul, planarPoint_smul, planarPoint_ext_iff]
      constructor <;> ring

/-- Unique Bézier control-polygon characterization of abscissa-symmetric quartic ($n = 4$) $G^1$
approximants of the circular arc of half-angle $\varphi$. -/
theorem isPlanarPolyCurveDeg_four_symm_g1_iff (φ : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsPlanarPolyCurveDeg 4 p ∧ IsAbscissaSymmetric p ∧ IsG1ArcApprox φ p) ↔
      ∃! q : ℝ × ℝ, 0 < q.1 ∧ p = bezierCurve ![planarPoint (Real.cos φ) (-Real.sin φ),
        planarPoint (Real.cos φ + q.1 * Real.sin φ) (-Real.sin φ + q.1 * Real.cos φ),
        planarPoint q.2 0,
        planarPoint (Real.cos φ + q.1 * Real.sin φ) (Real.sin φ - q.1 * Real.cos φ),
        planarPoint (Real.cos φ) (Real.sin φ)] := by
  let poly4 : ℝ × ℝ → Fin 5 → EuclideanSpace ℝ (Fin 2) := fun q ↦
    ![planarPoint (Real.cos φ) (-Real.sin φ),
      planarPoint (Real.cos φ + q.1 * Real.sin φ) (-Real.sin φ + q.1 * Real.cos φ),
      planarPoint q.2 0,
      planarPoint (Real.cos φ + q.1 * Real.sin φ) (Real.sin φ - q.1 * Real.cos φ),
      planarPoint (Real.cos φ) (Real.sin φ)]
  have huniq : ∀ {q₁ q₂ : ℝ × ℝ}, bezierCurve (poly4 q₁) = bezierCurve (poly4 q₂) → q₁ = q₂ := by
    intro q₁ q₂ heq
    have hinj := bezierCurve_injective heq
    have h1 := congrFun hinj 1
    have h10 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
    have h11 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h1
    simp only [poly4, Matrix.cons_val_one, Matrix.cons_val_zero, planarPoint_zero,
      planarPoint_one] at h10 h11
    exact Prod.ext (eq_of_sin_cos_smul_eq (by linarith) (by linarith))
      (by simpa [poly4] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun hinj 2))
  refine ⟨fun ⟨hdeg, hsym, hg1⟩ ↦ ?_, fun ⟨q, ⟨hq1, hp⟩, _⟩ ↦ ?_⟩
  · obtain ⟨b, rfl, _⟩ := (isPlanarPolyCurveDeg_iff_exists_unique_bezierCurve 4 p).mp hdeg
    obtain ⟨hb0, hb4⟩ := (isG0ArcApprox_bezierCurve_iff φ b).mp hg1.isG0ArcApprox
    have hsym_ctrl := (isAbscissaSymmetric_bezierCurve_iff b).mp hsym
    have hrev2 : (Fin.rev (2 : Fin 5)) = 2 := by decide
    have hb2_sym := hsym_ctrl 2; rw [hrev2] at hb2_sym
    have hb2_one : (b 2) 1 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hb2_sym
      simp only [planarPoint_one] at h; linarith
    have hb2 : b 2 = planarPoint ((b 2) 0) 0 := by
      conv_lhs => rw [← planarPoint_eta (b 2)]
      rw [hb2_one]
    have hrev1 : (Fin.rev (1 : Fin 5)) = 3 := by decide
    have hb3_sym := hsym_ctrl 1; rw [hrev1] at hb3_sym
    obtain ⟨-, ⟨c₁, hc₁, hd_neg⟩, -⟩ :=
      (isG1ArcApprox_iff_exists_pos_smul φ (bezierCurve b)).mp hg1
    rw [deriv_bezierCurve_four_neg_one, hb0] at hd_neg
    have hd0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hd_neg
    have hd1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hd_neg
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, planarPoint_smul,
      planarPoint_zero, planarPoint_one] at hd0 hd1
    let ξ : ℝ := c₁ / 2
    have hξ_pos : 0 < ξ := by positivity
    have hb1_0 : (b 1) 0 = Real.cos φ + ξ * Real.sin φ := by dsimp [ξ]; linarith
    have hb1_1 : (b 1) 1 = -Real.sin φ + ξ * Real.cos φ := by dsimp [ξ]; linarith
    have hb1 : b 1 = planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ) := by
      conv_lhs => rw [← planarPoint_eta (b 1)]
      rw [hb1_0, hb1_1]
    have hb3 : b 3 = planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ) := by
      rw [hb3_sym, hb1_0, hb1_1]; congr 1; ring
    have hb_eq : bezierCurve b = bezierCurve (poly4 (ξ, (b 2) 0)) := by
      congr 1; ext i : 1; fin_cases i
      · exact hb0
      · exact hb1
      · exact hb2
      · exact hb3
      · exact hb4
    exact ⟨(ξ, (b 2) 0), ⟨hξ_pos, hb_eq⟩, fun q' ⟨_, hq'⟩ ↦ huniq (hq'.symm.trans hb_eq)⟩
  · have hp' : p = bezierCurve (poly4 q) := hp
    rw [hp']
    have hsym' : IsAbscissaSymmetric (bezierCurve (poly4 q)) := by
      rw [isAbscissaSymmetric_bezierCurve_iff]; intro i
      fin_cases i <;>
        · dsimp [poly4, Fin.rev]
          rw [planarPoint_zero, planarPoint_one, planarPoint_ext_iff]
          exact ⟨rfl, by ring⟩
    have hg0' : IsG0ArcApprox φ (bezierCurve (poly4 q)) := by
      rw [isG0ArcApprox_bezierCurve_iff]; exact ⟨rfl, rfl⟩
    refine ⟨isPlanarPolyCurveDeg_bezierCurve _, hsym', ?_⟩
    rw [isG1ArcApprox_iff_exists_pos_smul]
    refine ⟨hg0', ⟨2 * q.1, by positivity, ?_⟩, ⟨2 * q.1, by positivity, ?_⟩⟩
    · rw [deriv_bezierCurve_four_neg_one]
      have hb1 : poly4 q 1 =
          planarPoint (Real.cos φ + q.1 * Real.sin φ) (-Real.sin φ + q.1 * Real.cos φ) := rfl
      have hb0 : poly4 q 0 = planarPoint (Real.cos φ) (-Real.sin φ) := rfl
      rw [hb1, hb0, planarPoint_sub, planarPoint_smul, planarPoint_smul, planarPoint_ext_iff]
      constructor <;> ring
    · rw [deriv_bezierCurve_four_one]
      have hb4 : poly4 q 4 = planarPoint (Real.cos φ) (Real.sin φ) := rfl
      have hb3 : poly4 q 3 =
          planarPoint (Real.cos φ + q.1 * Real.sin φ) (Real.sin φ - q.1 * Real.cos φ) := rfl
      rw [hb4, hb3, planarPoint_sub, planarPoint_smul, planarPoint_smul, planarPoint_ext_iff]
      constructor <;> ring

private lemma planarSignedCurvature_quartic_symm_g1 (φ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) :
    let b : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
      ![planarPoint (Real.cos φ) (-Real.sin φ),
        planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ),
        planarPoint η 0,
        planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ),
        planarPoint (Real.cos φ) (Real.sin φ)]
    planarSignedCurvature (bezierCurve b) (-1) = 3 * (1 - Real.cos φ * η) / (4 * ξ ^ 2) ∧
      planarSignedCurvature (bezierCurve b) 1 = 3 * (1 - Real.cos φ * η) / (4 * ξ ^ 2) := by
  intro b
  have hb0 : b 0 = planarPoint (Real.cos φ) (-Real.sin φ) := rfl
  have hb1 : b 1 = planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ) := rfl
  have hb2 : b 2 = planarPoint η 0 := rfl
  have hb3 : b 3 = planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ) := rfl
  have hb4 : b 4 = planarPoint (Real.cos φ) (Real.sin φ) := rfl
  have hd_neg : deriv (bezierCurve b) (-1) =
      planarPoint (2 * ξ * Real.sin φ) (2 * ξ * Real.cos φ) := by
    rw [deriv_bezierCurve_four_neg_one, hb1, hb0, planarPoint_sub, planarPoint_smul,
      planarPoint_ext_iff]
    constructor <;> ring
  have hd_pos : deriv (bezierCurve b) 1 =
      planarPoint (-(2 * ξ * Real.sin φ)) (2 * ξ * Real.cos φ) := by
    rw [deriv_bezierCurve_four_one, hb4, hb3, planarPoint_sub, planarPoint_smul,
      planarPoint_ext_iff]
    constructor <;> ring
  have hsq_two_ξ : (2 * ξ * Real.sin φ) ^ 2 + (2 * ξ * Real.cos φ) ^ 2 = (2 * ξ) ^ 2 := by
    calc
      (2 * ξ * Real.sin φ) ^ 2 + (2 * ξ * Real.cos φ) ^ 2
          = (2 * ξ) ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = (2 * ξ) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hnorm_neg : ‖deriv (bezierCurve b) (-1)‖ = 2 * ξ := by
    rw [hd_neg, norm_eq_sqrt_coords, planarPoint_zero, planarPoint_one, hsq_two_ξ,
      Real.sqrt_sq (by positivity)]
  have hnorm_pos : ‖deriv (bezierCurve b) 1‖ = 2 * ξ := by
    rw [hd_pos, norm_eq_sqrt_coords, planarPoint_zero, planarPoint_one, neg_sq, hsq_two_ξ,
      Real.sqrt_sq (by positivity)]
  have hd2_neg : deriv (deriv (bezierCurve b)) (-1) =
      planarPoint (3 * (η - Real.cos φ - 2 * ξ * Real.sin φ))
        (3 * (Real.sin φ - 2 * ξ * Real.cos φ)) := by
    rw [deriv_two_bezierCurve_four_neg_one, hb2, hb1, hb0, planarPoint_smul, planarPoint_sub,
      planarPoint_add, planarPoint_smul, planarPoint_ext_iff]
    constructor <;> ring
  have hd2_pos : deriv (deriv (bezierCurve b)) 1 =
      planarPoint (3 * (η - Real.cos φ - 2 * ξ * Real.sin φ))
        (3 * (-Real.sin φ + 2 * ξ * Real.cos φ)) := by
    rw [deriv_two_bezierCurve_four_one, hb4, hb3, hb2, planarPoint_smul, planarPoint_sub,
      planarPoint_add, planarPoint_smul, planarPoint_ext_iff]
    constructor <;> ring
  have hξ_ne : ξ ≠ 0 := hξ.ne'
  constructor
  · rw [planarSignedCurvature_def, hnorm_neg, hd_neg, hd2_neg, planarPoint_zero, planarPoint_one,
      planarPoint_zero, planarPoint_one]
    have hnum : 2 * ξ * Real.sin φ * (3 * (Real.sin φ - 2 * ξ * Real.cos φ)) -
        2 * ξ * Real.cos φ * (3 * (η - Real.cos φ - 2 * ξ * Real.sin φ)) =
        6 * ξ * (Real.sin φ ^ 2 + Real.cos φ ^ 2 - Real.cos φ * η) := by ring
    rw [hnum, Real.sin_sq_add_cos_sq]; field_simp [hξ_ne]; ring
  · rw [planarSignedCurvature_def, hnorm_pos, hd_pos, hd2_pos, planarPoint_zero, planarPoint_one,
      planarPoint_zero, planarPoint_one]
    have hnum : -(2 * ξ * Real.sin φ) * (3 * (-Real.sin φ + 2 * ξ * Real.cos φ)) -
        2 * ξ * Real.cos φ * (3 * (η - Real.cos φ - 2 * ξ * Real.sin φ)) =
        6 * ξ * (Real.sin φ ^ 2 + Real.cos φ ^ 2 - Real.cos φ * η) := by ring
    rw [hnum, Real.sin_sq_add_cos_sq]; field_simp [hξ_ne]; ring

/-- Unique Bézier control-polygon characterization of abscissa-symmetric quartic ($n = 4$) $G^2$
approximants of the circular arc of half-angle $\varphi$ when $\cos \varphi \neq 0$. -/
theorem isPlanarPolyCurveDeg_four_symm_g2_iff {φ : ℝ} (hc : Real.cos φ ≠ 0)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsPlanarPolyCurveDeg 4 p ∧ IsAbscissaSymmetric p ∧ IsG2ArcApprox φ p) ↔
      ∃! ξ : ℝ, 0 < ξ ∧ p = bezierCurve ![planarPoint (Real.cos φ) (-Real.sin φ),
        planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ),
        planarPoint ((3 - 4 * ξ ^ 2) / (3 * Real.cos φ)) 0,
        planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ),
        planarPoint (Real.cos φ) (Real.sin φ)] := by
  refine ⟨fun ⟨hdeg, hsym, hg2⟩ ↦ ?_, fun ⟨ξ, ⟨hξ, hp⟩, _⟩ ↦ ?_⟩
  · obtain ⟨hg1, hcurv_neg, _⟩ := (isG2ArcApprox_iff φ p).mp hg2
    obtain ⟨q, ⟨hq1, hp_eq⟩, hq_uniq⟩ :=
      (isPlanarPolyCurveDeg_four_symm_g1_iff φ p).mp ⟨hdeg, hsym, hg1⟩
    rw [hp_eq, (planarSignedCurvature_quartic_symm_g1 φ hq1 q.2).1] at hcurv_neg
    have hrel : 3 * (1 - Real.cos φ * q.2) = 4 * q.1 ^ 2 :=
      (div_eq_one_iff_eq (by positivity)).mp hcurv_neg
    have hq2 : q.2 = (3 - 4 * q.1 ^ 2) / (3 * Real.cos φ) := by
      field_simp [hc]; linear_combination -hrel
    have hp_final : p = bezierCurve ![planarPoint (Real.cos φ) (-Real.sin φ),
        planarPoint (Real.cos φ + q.1 * Real.sin φ) (-Real.sin φ + q.1 * Real.cos φ),
        planarPoint ((3 - 4 * q.1 ^ 2) / (3 * Real.cos φ)) 0,
        planarPoint (Real.cos φ + q.1 * Real.sin φ) (Real.sin φ - q.1 * Real.cos φ),
        planarPoint (Real.cos φ) (Real.sin φ)] := by rwa [← hq2]
    refine ⟨q.1, ⟨hq1, hp_final⟩, fun ξ' ⟨hξ', hp'⟩ ↦
      congrArg Prod.fst (hq_uniq (ξ', (3 - 4 * ξ' ^ 2) / (3 * Real.cos φ)) ⟨hξ', hp'⟩)⟩
  · have hg1_bundle : IsPlanarPolyCurveDeg 4 p ∧ IsAbscissaSymmetric p ∧ IsG1ArcApprox φ p := by
      rw [isPlanarPolyCurveDeg_four_symm_g1_iff]
      refine ⟨(ξ, (3 - 4 * ξ ^ 2) / (3 * Real.cos φ)), ⟨hξ, hp⟩, fun q' ⟨_, hq'⟩ ↦ ?_⟩
      have hinj := bezierCurve_injective (hq'.symm.trans hp)
      have h1 := congrFun hinj 1
      have h10 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
      have h11 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, planarPoint_zero, planarPoint_one]
        at h10 h11
      exact Prod.ext
        (eq_of_sin_cos_smul_eq (by linear_combination h10) (by linear_combination h11))
        (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun hinj 2))
    refine ⟨hg1_bundle.1, hg1_bundle.2.1, (isG2ArcApprox_iff φ p).mpr ⟨hg1_bundle.2.2, ?_⟩⟩
    have hcurv := planarSignedCurvature_quartic_symm_g1 φ hξ ((3 - 4 * ξ ^ 2) / (3 * Real.cos φ))
    have hrhs : 3 * (1 - Real.cos φ * ((3 - 4 * ξ ^ 2) / (3 * Real.cos φ))) / (4 * ξ ^ 2) = 1 := by
      have hξ_ne : ξ ≠ 0 := hξ.ne'
      field_simp [hc, hξ_ne]; ring
    rw [hp, hcurv.1, hcurv.2, hrhs]; exact ⟨rfl, rfl⟩

/-- Unique Bézier control-polygon characterization of abscissa-symmetric quartic ($n = 4$) $G^2$
approximants of the semicircle ($\varphi = \pi / 2$). -/
theorem isPlanarPolyCurveDeg_four_symm_g2_pi_div_two_iff
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsPlanarPolyCurveDeg 4 p ∧ IsAbscissaSymmetric p ∧ IsG2ArcApprox (Real.pi / 2) p) ↔
      ∃! η : ℝ, p = bezierCurve ![planarPoint 0 (-1), planarPoint (√3 / 2) (-1),
        planarPoint η 0, planarPoint (√3 / 2) 1, planarPoint 0 1] := by
  have hsqrt3_pos : (0 : ℝ) < √3 / 2 := by positivity
  have hpoly_simp : ∀ η : ℝ,
      (![planarPoint (Real.cos (Real.pi / 2)) (-Real.sin (Real.pi / 2)),
        planarPoint (Real.cos (Real.pi / 2) + (√3 / 2) * Real.sin (Real.pi / 2))
          (-Real.sin (Real.pi / 2) + (√3 / 2) * Real.cos (Real.pi / 2)),
        planarPoint η 0,
        planarPoint (Real.cos (Real.pi / 2) + (√3 / 2) * Real.sin (Real.pi / 2))
          (Real.sin (Real.pi / 2) - (√3 / 2) * Real.cos (Real.pi / 2)),
        planarPoint (Real.cos (Real.pi / 2)) (Real.sin (Real.pi / 2))] :
        Fin 5 → EuclideanSpace ℝ (Fin 2)) =
      ![planarPoint 0 (-1), planarPoint (√3 / 2) (-1), planarPoint η 0,
        planarPoint (√3 / 2) 1, planarPoint 0 1] := fun η ↦ by
    ext i : 1; fin_cases i <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine ⟨fun ⟨hdeg, hsym, hg2⟩ ↦ ?_, fun ⟨η, hp, _⟩ ↦ ?_⟩
  · obtain ⟨hg1, hcurv_neg, _⟩ := (isG2ArcApprox_iff (Real.pi / 2) p).mp hg2
    obtain ⟨q, ⟨hq1, hp_eq⟩, _⟩ :=
      (isPlanarPolyCurveDeg_four_symm_g1_iff (Real.pi / 2) p).mp ⟨hdeg, hsym, hg1⟩
    rw [hp_eq, (planarSignedCurvature_quartic_symm_g1 (Real.pi / 2) hq1 q.2).1,
      Real.cos_pi_div_two, zero_mul, sub_zero, mul_one] at hcurv_neg
    have hq1_sq : q.1 ^ 2 = (√3 / 2) ^ 2 := by
      have h3 : 3 = 4 * q.1 ^ 2 := (div_eq_one_iff_eq (by positivity)).mp hcurv_neg
      have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linear_combination -h3 / 4 - hsq3 / 4
    have hq1_eq : q.1 = √3 / 2 := (sq_eq_sq₀ hq1.le hsqrt3_pos.le).mp hq1_sq
    have hp_final : p = bezierCurve ![planarPoint 0 (-1), planarPoint (√3 / 2) (-1),
        planarPoint q.2 0, planarPoint (√3 / 2) 1, planarPoint 0 1] := by
      rw [hp_eq, hq1_eq, hpoly_simp q.2]
    refine ⟨q.2, hp_final, fun η' hη' ↦ ?_⟩
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (congrFun (bezierCurve_injective (hη'.symm.trans hp_final)) 2)
  · have hp' : p = bezierCurve
        ![planarPoint (Real.cos (Real.pi / 2)) (-Real.sin (Real.pi / 2)),
          planarPoint (Real.cos (Real.pi / 2) + (√3 / 2) * Real.sin (Real.pi / 2))
            (-Real.sin (Real.pi / 2) + (√3 / 2) * Real.cos (Real.pi / 2)),
          planarPoint η 0,
          planarPoint (Real.cos (Real.pi / 2) + (√3 / 2) * Real.sin (Real.pi / 2))
            (Real.sin (Real.pi / 2) - (√3 / 2) * Real.cos (Real.pi / 2)),
          planarPoint (Real.cos (Real.pi / 2)) (Real.sin (Real.pi / 2))] := by
      rwa [hpoly_simp η]
    have hg1_bundle : IsPlanarPolyCurveDeg 4 p ∧ IsAbscissaSymmetric p ∧
        IsG1ArcApprox (Real.pi / 2) p := by
      rw [isPlanarPolyCurveDeg_four_symm_g1_iff]
      refine ⟨(√3 / 2, η), ⟨hsqrt3_pos, hp'⟩, fun q' ⟨_, hq'⟩ ↦ ?_⟩
      have hinj := bezierCurve_injective (hq'.symm.trans hp')
      have h10 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun hinj 1)
      have h20 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun hinj 2)
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, planarPoint_zero,
        Real.cos_pi_div_two, Real.sin_pi_div_two, zero_add, mul_one] at h10
      exact Prod.ext h10 (by simpa using h20)
    refine ⟨hg1_bundle.1, hg1_bundle.2.1,
      (isG2ArcApprox_iff (Real.pi / 2) p).mpr ⟨hg1_bundle.2.2, ?_⟩⟩
    have hcurv := planarSignedCurvature_quartic_symm_g1 (Real.pi / 2) hsqrt3_pos η
    have hrhs : 3 * (1 - Real.cos (Real.pi / 2) * η) / (4 * (√3 / 2) ^ 2) = 1 := by
      rw [Real.cos_pi_div_two, zero_mul, sub_zero, mul_one]
      have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h4 : 4 * (√3 / 2) ^ 2 = 3 := by linear_combination hsq3
      rw [h4, div_self (by norm_num)]
    rw [hp', hcurv.1, hcurv.2, hrhs]; exact ⟨rfl, rfl⟩

end GeometricContinuity

/-! ### 3. Simplified radial error, radial error, one-sidedness, and Hausdorff distance -/

section RadialErrorAndHausdorff

/-- The simplified radial error $\psi(t) = \|p(t)\|_2^2 - 1$ of a planar curve
$p : \mathbb{R} \to \mathbb{R}^2$ at parameter $t \in \mathbb{R}$. -/
noncomputable def simplifiedRadialError (p : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ‖p t‖ ^ 2 - 1

/-- Definitional unfolding of `Papers.arxiv_2401_09129.simplifiedRadialError` as a function. -/
lemma simplifiedRadialError_def (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    simplifiedRadialError p = fun t ↦ ‖p t‖ ^ 2 - 1 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2401_09129.simplifiedRadialError`. -/
@[simp, grind =]
lemma simplifiedRadialError_apply (p : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    simplifiedRadialError p t = ‖p t‖ ^ 2 - 1 := by rfl

/-- The simplified radial error is bounded below by $-1$ everywhere. -/
theorem simplifiedRadialError_ge_neg_one (p : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    -1 ≤ simplifiedRadialError p t := by
  rw [simplifiedRadialError_apply]; linarith [sq_nonneg ‖p t‖]

/-- Every $G^0$ circular arc approximant has vanishing simplified radial error at $t = \mp 1$. -/
theorem simplifiedRadialError_endpoints_of_isG0ArcApprox {φ : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hg0 : IsG0ArcApprox φ p) :
    simplifiedRadialError p (-1) = 0 ∧ simplifiedRadialError p 1 = 0 := by
  obtain ⟨hneg, hpos⟩ := (isG0ArcApprox_def φ p).mp hg0
  simp [hneg, hpos]

/-- For an abscissa-symmetric curve $p$, `simplifiedRadialError p` is even on $[-1, 1]$. -/
theorem simplifiedRadialError_neg_of_isAbscissaSymmetric
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hsym : IsAbscissaSymmetric p)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    simplifiedRadialError p (-t) = simplifiedRadialError p t := by
  have hpt : p (-t) = planarPoint ((p t) 0) (-(p t) 1) :=
    ((isAbscissaSymmetric_def p).mp hsym) t ht
  rw [simplifiedRadialError_apply, simplifiedRadialError_apply, hpt,
    norm_sq_planarPoint, neg_sq, norm_sq_eq_coords]

private lemma forall_Icc_neg_one_one_iff_Icc_zero_one {P : ℝ → Prop}
    (heven : ∀ t ∈ Icc (-1 : ℝ) 1, P (-t) ↔ P t) :
    (∀ t ∈ Icc (-1 : ℝ) 1, P t) ↔ ∀ t ∈ Icc (0 : ℝ) 1, P t := by
  refine ⟨fun h t ht ↦ h t ⟨by linarith [ht.1], ht.2⟩, fun h t ht ↦ ?_⟩
  rcases le_total 0 t with ht0 | ht0
  · exact h t ⟨ht0, ht.2⟩
  · have hnt : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hp_nt : P (-t) := h (-t) ⟨by linarith, by linarith [ht.1]⟩
    have heq := heven (-t) hnt
    rw [neg_neg] at heq
    exact heq.mpr hp_nt

/-- The radial error $\psi_r(t) = \sqrt{\psi(t) + 1} - 1$ of a planar curve
$p : \mathbb{R} \to \mathbb{R}^2$ at parameter $t \in \mathbb{R}$. -/
noncomputable def radialError (p : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  √(simplifiedRadialError p t + 1) - 1

/-- Definitional unfolding of `Papers.arxiv_2401_09129.radialError`. -/
lemma radialError_def (p : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    radialError p t = √(simplifiedRadialError p t + 1) - 1 := by rfl

/-- Identity $\psi_r(t) = \|p(t)\|_2 - 1$ relating `Papers.arxiv_2401_09129.radialError` to the
Euclidean norm. -/
theorem radialError_eq_norm_sub_one (p : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    radialError p t = ‖p t‖ - 1 := by
  rw [radialError_def, simplifiedRadialError_apply, sub_add_cancel,
    Real.sqrt_sq (norm_nonneg (p t))]

/-- For an abscissa-symmetric curve $p$, `radialError p` is even on $[-1, 1]$. -/
theorem radialError_neg_of_isAbscissaSymmetric
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hsym : IsAbscissaSymmetric p)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    radialError p (-t) = radialError p t := by
  rw [radialError_def, radialError_def, simplifiedRadialError_neg_of_isAbscissaSymmetric hsym ht]

/-- Predicate asserting that $p$ is an inner approximant on $[-1, 1]$, lying inside or on the unit
circle ($\psi(t) \le 0$ for all $t \in [-1, 1]$). -/
def IsInnerApprox (p : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ Icc (-1 : ℝ) 1, simplifiedRadialError p t ≤ 0

/-- Definitional unfolding of `Papers.arxiv_2401_09129.IsInnerApprox`. -/
lemma isInnerApprox_def (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsInnerApprox p = (∀ t ∈ Icc (-1 : ℝ) 1, simplifiedRadialError p t ≤ 0) := by rfl

/-- Norm characterization of `Papers.arxiv_2401_09129.IsInnerApprox`: $\|p(t)\|_2 \le 1$ on $[-1,
1]$. -/
theorem isInnerApprox_iff_norm_le_one (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsInnerApprox p ↔ ∀ t ∈ Icc (-1 : ℝ) 1, ‖p t‖ ≤ 1 := by
  rw [isInnerApprox_def]
  refine forall₂_congr fun t _ ↦ ?_
  rw [simplifiedRadialError_apply, sub_nonpos, sq_le_one_iff₀ (norm_nonneg (p t))]

/-- For an abscissa-symmetric curve, `IsInnerApprox` reduces to $\psi(t) \le 0$ on $[0, 1]$. -/
theorem isInnerApprox_iff_of_isAbscissaSymmetric
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hsym : IsAbscissaSymmetric p) :
    IsInnerApprox p ↔ ∀ t ∈ Icc (0 : ℝ) 1, simplifiedRadialError p t ≤ 0 := by
  rw [isInnerApprox_def]
  exact forall_Icc_neg_one_one_iff_Icc_zero_one fun t ht ↦ by
    rw [simplifiedRadialError_neg_of_isAbscissaSymmetric hsym ht]

/-- Predicate asserting that $p$ is an outer approximant on $[-1, 1]$, lying outside or on the unit
circle ($\psi(t) \ge 0$ for all $t \in [-1, 1]$). -/
def IsOuterApprox (p : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ simplifiedRadialError p t

/-- Definitional unfolding of `Papers.arxiv_2401_09129.IsOuterApprox`. -/
lemma isOuterApprox_def (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsOuterApprox p = (∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ simplifiedRadialError p t) := by rfl

/-- Norm characterization of `Papers.arxiv_2401_09129.IsOuterApprox`: $1 \le \|p(t)\|_2$ on $[-1,
1]$. -/
theorem isOuterApprox_iff_one_le_norm (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsOuterApprox p ↔ ∀ t ∈ Icc (-1 : ℝ) 1, 1 ≤ ‖p t‖ := by
  rw [isOuterApprox_def]
  refine forall₂_congr fun t _ ↦ ?_
  rw [simplifiedRadialError_apply, sub_nonneg]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (p t)], fun h ↦ by nlinarith⟩

/-- For an abscissa-symmetric curve, `IsOuterApprox` reduces to $0 \le \psi(t)$ on $[0, 1]$. -/
theorem isOuterApprox_iff_of_isAbscissaSymmetric
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hsym : IsAbscissaSymmetric p) :
    IsOuterApprox p ↔ ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ simplifiedRadialError p t := by
  rw [isOuterApprox_def]
  exact forall_Icc_neg_one_one_iff_Icc_zero_one fun t ht ↦ by
    rw [simplifiedRadialError_neg_of_isAbscissaSymmetric hsym ht]

/-- The uniform simplified radial error $\max_{t \in [-1, 1]} |\psi(t)|$ of a planar curve $p$. -/
noncomputable def maxSimplifiedError (p : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun t ↦ |simplifiedRadialError p t|) '' Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `Papers.arxiv_2401_09129.maxSimplifiedError`. -/
lemma maxSimplifiedError_def (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    maxSimplifiedError p = sSup ((fun t ↦ |simplifiedRadialError p t|) '' Icc (-1 : ℝ) 1) := by
  rfl

/-- The uniform radial error $\max_{t \in [-1, 1]} |\psi_r(t)|$ of a planar curve $p$. -/
noncomputable def maxRadialError (p : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun t ↦ |radialError p t|) '' Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `Papers.arxiv_2401_09129.maxRadialError`. -/
lemma maxRadialError_def (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    maxRadialError p = sSup ((fun t ↦ |radialError p t|) '' Icc (-1 : ℝ) 1) := by rfl

private lemma continuousOn_abs_simplifiedRadialError {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : ContinuousOn p (Icc (-1 : ℝ) 1)) :
    ContinuousOn (fun t ↦ |simplifiedRadialError p t|) (Icc (-1 : ℝ) 1) :=
  ((hp.norm.pow 2).sub continuousOn_const).abs

private lemma continuousOn_abs_radialError {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : ContinuousOn p (Icc (-1 : ℝ) 1)) :
    ContinuousOn (fun t ↦ |radialError p t|) (Icc (-1 : ℝ) 1) := by
  have heq : (fun t ↦ |radialError p t|) = fun t ↦ |‖p t‖ - 1| :=
    funext fun t ↦ congrArg abs (radialError_eq_norm_sub_one p t)
  rw [heq]; exact (hp.norm.sub continuousOn_const).abs

private lemma bddAbove_abs_simplifiedRadialError {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : ContinuousOn p (Icc (-1 : ℝ) 1)) :
    BddAbove ((fun t ↦ |simplifiedRadialError p t|) '' Icc (-1 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_abs_simplifiedRadialError hp)).bddAbove

private lemma bddAbove_abs_radialError {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : ContinuousOn p (Icc (-1 : ℝ) 1)) :
    BddAbove ((fun t ↦ |radialError p t|) '' Icc (-1 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_abs_radialError hp)).bddAbove

/-- `Papers.arxiv_2401_09129.maxSimplifiedError` is always nonnegative. -/
theorem maxSimplifiedError_nonneg (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ maxSimplifiedError p := by
  rw [maxSimplifiedError_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨t, -, rfl⟩
  exact abs_nonneg _

/-- `Papers.arxiv_2401_09129.maxRadialError` is always nonnegative. -/
theorem maxRadialError_nonneg (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ maxRadialError p := by
  rw [maxRadialError_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨t, -, rfl⟩
  exact abs_nonneg _

/-- Pointwise bound $|\psi(t)| \le \max_{[-1, 1]} |\psi|$ for a curve continuous on $[-1, 1]$. -/
theorem abs_simplifiedRadialError_le_maxSimplifiedError
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |simplifiedRadialError p t| ≤ maxSimplifiedError p :=
  le_csSup (bddAbove_abs_simplifiedRadialError hp) ⟨t, ht, rfl⟩

/-- Upper-bound equivalence for `Papers.arxiv_2401_09129.maxSimplifiedError` on continuous curves.
-/
theorem maxSimplifiedError_le_iff
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1)) (M : ℝ) :
    maxSimplifiedError p ≤ M ↔
      ∀ t ∈ Icc (-1 : ℝ) 1, |simplifiedRadialError p t| ≤ M := by
  have hne : ((fun t ↦ |simplifiedRadialError p t|) '' Icc (-1 : ℝ) 1).Nonempty :=
    (nonempty_Icc.mpr (by norm_num)).image _
  rw [maxSimplifiedError_def, csSup_le_iff (bddAbove_abs_simplifiedRadialError hp) hne,
    Set.forall_mem_image]

/-- For an abscissa-symmetric continuous curve, bounding `maxSimplifiedError p` reduces to
bounding $|\psi(t)|$ on $[0, 1]$. -/
theorem maxSimplifiedError_le_iff_of_isAbscissaSymmetric
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1))
    (hsym : IsAbscissaSymmetric p) (M : ℝ) :
    maxSimplifiedError p ≤ M ↔
      ∀ t ∈ Icc (0 : ℝ) 1, |simplifiedRadialError p t| ≤ M := by
  rw [maxSimplifiedError_le_iff hp]
  exact forall_Icc_neg_one_one_iff_Icc_zero_one fun t ht ↦ by
    rw [simplifiedRadialError_neg_of_isAbscissaSymmetric hsym ht]

/-- Lower bound on `Papers.arxiv_2401_09129.maxSimplifiedError` from any evaluation point in
$[-1, 1]$. -/
theorem le_maxSimplifiedError_of_mem
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1))
    {t M : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hM : M ≤ |simplifiedRadialError p t|) :
    M ≤ maxSimplifiedError p :=
  hM.trans (abs_simplifiedRadialError_le_maxSimplifiedError hp ht)

/-- Exact evaluation of `Papers.arxiv_2401_09129.maxSimplifiedError` from a uniform upper bound on
$[-1, 1]$ and an attainment witness $t_0 \in [-1, 1]$. -/
theorem maxSimplifiedError_eq_of_bound_and_attained
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1))
    {M : ℝ} (hbound : ∀ t ∈ Icc (-1 : ℝ) 1, |simplifiedRadialError p t| ≤ M)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1) (hatt : |simplifiedRadialError p t₀| = M) :
    maxSimplifiedError p = M :=
  le_antisymm ((maxSimplifiedError_le_iff hp M).mpr hbound)
    (le_maxSimplifiedError_of_mem hp ht₀ hatt.ge)

/-- Compactness attainment: a curve continuous on $[-1, 1]$ attains `maxSimplifiedError p` at some
parameter $t_0 \in [-1, 1]$. -/
theorem exists_mem_Icc_abs_simplifiedRadialError_eq
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1)) :
    ∃ t₀ ∈ Icc (-1 : ℝ) 1, |simplifiedRadialError p t₀| = maxSimplifiedError p := by
  have hne : (Icc (-1 : ℝ) 1).Nonempty := nonempty_Icc.mpr (by norm_num)
  obtain ⟨t₀, ht₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuousOn_abs_simplifiedRadialError hp)
  refine ⟨t₀, ht₀, (maxSimplifiedError_eq_of_bound_and_attained hp ?_ ht₀ rfl).symm⟩
  exact fun t ht ↦ isMaxOn_iff.mp hmax t ht

/-- Pointwise bound $|\psi_r(t)| \le \max_{[-1, 1]} |\psi_r|$ for a curve continuous on
$[-1, 1]$. -/
theorem abs_radialError_le_maxRadialError
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |radialError p t| ≤ maxRadialError p :=
  le_csSup (bddAbove_abs_radialError hp) ⟨t, ht, rfl⟩

/-- Upper-bound equivalence for `Papers.arxiv_2401_09129.maxRadialError` on continuous curves. -/
theorem maxRadialError_le_iff
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1)) (M : ℝ) :
    maxRadialError p ≤ M ↔
      ∀ t ∈ Icc (-1 : ℝ) 1, |radialError p t| ≤ M := by
  have hne : ((fun t ↦ |radialError p t|) '' Icc (-1 : ℝ) 1).Nonempty :=
    (nonempty_Icc.mpr (by norm_num)).image _
  rw [maxRadialError_def, csSup_le_iff (bddAbove_abs_radialError hp) hne, Set.forall_mem_image]

/-- Lower bound on `Papers.arxiv_2401_09129.maxRadialError` from any evaluation point in $[-1,
1]$. -/
theorem le_maxRadialError_of_mem
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1))
    {t M : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hM : M ≤ |radialError p t|) :
    M ≤ maxRadialError p :=
  hM.trans (abs_radialError_le_maxRadialError hp ht)

/-- Exact evaluation of `Papers.arxiv_2401_09129.maxRadialError` from a uniform upper bound on
$[-1, 1]$ and an attainment witness $t_0 \in [-1, 1]$. -/
theorem maxRadialError_eq_of_bound_and_attained
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1))
    {M : ℝ} (hbound : ∀ t ∈ Icc (-1 : ℝ) 1, |radialError p t| ≤ M)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1) (hatt : |radialError p t₀| = M) :
    maxRadialError p = M :=
  le_antisymm ((maxRadialError_le_iff hp M).mpr hbound)
    (le_maxRadialError_of_mem hp ht₀ hatt.ge)

/-- For any continuous inner approximant $p$, `maxSimplifiedError p ≤ 1`. -/
theorem maxSimplifiedError_le_one_of_isInnerApprox
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1))
    (hin : IsInnerApprox p) :
    maxSimplifiedError p ≤ 1 := by
  rw [maxSimplifiedError_le_iff hp]; intro t ht
  rw [abs_of_nonpos (hin t ht)]
  linarith [simplifiedRadialError_ge_neg_one p t]

/-- Exact formula expressing `maxRadialError p` in terms of `maxSimplifiedError p` for a
continuous inner approximant: $\max |\psi_r| = 1 - \sqrt{1 - \max |\psi|}$. -/
theorem maxRadialError_eq_of_isInnerApprox
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1))
    (hin : IsInnerApprox p) :
    maxRadialError p = 1 - √(1 - maxSimplifiedError p) := by
  have hpt : ∀ t ∈ Icc (-1 : ℝ) 1,
      |radialError p t| = 1 - √(1 - |simplifiedRadialError p t|) := by
    intro t ht
    have hle0 : simplifiedRadialError p t ≤ 0 := hin t ht
    have hnorm_le : ‖p t‖ ≤ 1 := (isInnerApprox_iff_norm_le_one p).mp hin t ht
    have hrad_le : radialError p t ≤ 0 := by rw [radialError_eq_norm_sub_one]; linarith
    rw [abs_of_nonpos hrad_le, abs_of_nonpos hle0, sub_neg_eq_add, radialError_def, add_comm]
    ring
  obtain ⟨t₀, ht₀, hatt₀⟩ := exists_mem_Icc_abs_simplifiedRadialError_eq hp
  refine maxRadialError_eq_of_bound_and_attained hp (fun t ht ↦ ?_) ht₀ ?_
  · rw [hpt t ht]
    have hsub : 1 - maxSimplifiedError p ≤ 1 - |simplifiedRadialError p t| := by
      linarith [abs_simplifiedRadialError_le_maxSimplifiedError hp ht]
    linarith [Real.sqrt_le_sqrt hsub]
  · rw [hpt t₀ ht₀, hatt₀]

/-- Exact formula expressing `maxRadialError p` in terms of `maxSimplifiedError p` for a
continuous outer approximant: $\max |\psi_r| = \sqrt{1 + \max |\psi|} - 1$. -/
theorem maxRadialError_eq_of_isOuterApprox
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1))
    (hout : IsOuterApprox p) :
    maxRadialError p = √(1 + maxSimplifiedError p) - 1 := by
  have hpt : ∀ t ∈ Icc (-1 : ℝ) 1,
      |radialError p t| = √(1 + |simplifiedRadialError p t|) - 1 := by
    intro t ht
    have hge0 : 0 ≤ simplifiedRadialError p t := hout t ht
    have hnorm_ge : 1 ≤ ‖p t‖ := (isOuterApprox_iff_one_le_norm p).mp hout t ht
    have hrad_ge : 0 ≤ radialError p t := by rw [radialError_eq_norm_sub_one]; linarith
    rw [abs_of_nonneg hrad_ge, abs_of_nonneg hge0, radialError_def, add_comm]
  obtain ⟨t₀, ht₀, hatt₀⟩ := exists_mem_Icc_abs_simplifiedRadialError_eq hp
  refine maxRadialError_eq_of_bound_and_attained hp (fun t ht ↦ ?_) ht₀ ?_
  · rw [hpt t ht]
    have hadd : 1 + |simplifiedRadialError p t| ≤ 1 + maxSimplifiedError p := by
      linarith [abs_simplifiedRadialError_le_maxSimplifiedError hp ht]
    linarith [Real.sqrt_le_sqrt hadd]
  · rw [hpt t₀ ht₀, hatt₀]

/-- Order-equivalence (non-strict) of `maxRadialError` and `maxSimplifiedError` across continuous
inner approximants. -/
theorem maxRadialError_le_iff_maxSimplifiedError_le_of_isInnerApprox
    {p q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : ContinuousOn p (Icc (-1 : ℝ) 1)) (hq : ContinuousOn q (Icc (-1 : ℝ) 1))
    (hpin : IsInnerApprox p) (hqin : IsInnerApprox q) :
    maxRadialError p ≤ maxRadialError q ↔ maxSimplifiedError p ≤ maxSimplifiedError q := by
  rw [maxRadialError_eq_of_isInnerApprox hp hpin, maxRadialError_eq_of_isInnerApprox hq hqin]
  have hp1 : 0 ≤ 1 - maxSimplifiedError p :=
    sub_nonneg.mpr (maxSimplifiedError_le_one_of_isInnerApprox hp hpin)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq : √(1 - maxSimplifiedError q) ≤ √(1 - maxSimplifiedError p) := by linarith
    linarith [(Real.sqrt_le_sqrt_iff hp1).mp hsq]
  · have hsub : 1 - maxSimplifiedError q ≤ 1 - maxSimplifiedError p := by linarith
    linarith [Real.sqrt_le_sqrt hsub]

/-- Order-equivalence (strict) of `maxRadialError` and `maxSimplifiedError` across continuous
inner approximants. -/
theorem maxRadialError_lt_iff_maxSimplifiedError_lt_of_isInnerApprox
    {p q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : ContinuousOn p (Icc (-1 : ℝ) 1)) (hq : ContinuousOn q (Icc (-1 : ℝ) 1))
    (hpin : IsInnerApprox p) (hqin : IsInnerApprox q) :
    maxRadialError p < maxRadialError q ↔ maxSimplifiedError p < maxSimplifiedError q := by
  rw [← not_le, maxRadialError_le_iff_maxSimplifiedError_le_of_isInnerApprox hq hp hqin hpin,
    not_le]

/-- Order-equivalence (non-strict) of `maxRadialError` and `maxSimplifiedError` across continuous
outer approximants. -/
theorem maxRadialError_le_iff_maxSimplifiedError_le_of_isOuterApprox
    {p q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : ContinuousOn p (Icc (-1 : ℝ) 1)) (hq : ContinuousOn q (Icc (-1 : ℝ) 1))
    (hpout : IsOuterApprox p) (hqout : IsOuterApprox q) :
    maxRadialError p ≤ maxRadialError q ↔ maxSimplifiedError p ≤ maxSimplifiedError q := by
  rw [maxRadialError_eq_of_isOuterApprox hp hpout, maxRadialError_eq_of_isOuterApprox hq hqout]
  have hq0 : 0 ≤ 1 + maxSimplifiedError q := by linarith [maxSimplifiedError_nonneg q]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq : √(1 + maxSimplifiedError p) ≤ √(1 + maxSimplifiedError q) := by linarith
    linarith [(Real.sqrt_le_sqrt_iff hq0).mp hsq]
  · have hadd : 1 + maxSimplifiedError p ≤ 1 + maxSimplifiedError q := by linarith
    linarith [Real.sqrt_le_sqrt hadd]

/-- Order-equivalence (strict) of `maxRadialError` and `maxSimplifiedError` across continuous
outer approximants. -/
theorem maxRadialError_lt_iff_maxSimplifiedError_lt_of_isOuterApprox
    {p q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : ContinuousOn p (Icc (-1 : ℝ) 1)) (hq : ContinuousOn q (Icc (-1 : ℝ) 1))
    (hpout : IsOuterApprox p) (hqout : IsOuterApprox q) :
    maxRadialError p < maxRadialError q ↔ maxSimplifiedError p < maxSimplifiedError q := by
  rw [← not_le, maxRadialError_le_iff_maxSimplifiedError_le_of_isOuterApprox hq hp hqout hpout,
    not_le]

/-- The Hausdorff distance between the canonical circular arc $\mathbf{c}([-\varphi, \varphi])$ and
the image $p([-1, 1])$ of an approximating curve $p$. -/
noncomputable def arcHausdorffDist (φ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Metric.hausdorffDist (unitCircularArc '' Icc (-φ) φ) (p '' Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `Papers.arxiv_2401_09129.arcHausdorffDist`. -/
lemma arcHausdorffDist_def (φ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    arcHausdorffDist φ p =
      Metric.hausdorffDist (unitCircularArc '' Icc (-φ) φ) (p '' Icc (-1 : ℝ) 1) := by rfl

/-- For $\varphi \ge 0$ and any curve $p$ continuous on $[-1, 1]$, the uniform radial error is a
lower bound on the Hausdorff distance `arcHausdorffDist φ p`. -/
theorem maxRadialError_le_arcHausdorffDist {φ : ℝ} (hφ : 0 ≤ φ)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1)) :
    maxRadialError p ≤ arcHausdorffDist φ p := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := unitCircularArc '' Icc (-φ) φ
  let P : Set (EuclideanSpace ℝ (Fin 2)) := p '' Icc (-1 : ℝ) 1
  have hC_ne : C.Nonempty := (nonempty_Icc.mpr (by linarith)).image _
  have hP_ne : P.Nonempty := (nonempty_Icc.mpr (by norm_num)).image _
  have hfin : Metric.hausdorffEDist P C ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hP_ne hC_ne
      (isCompact_Icc.image_of_continuousOn hp).isBounded
      (isCompact_Icc.image continuous_unitCircularArc).isBounded
  rw [maxRadialError_le_iff hp]
  intro t ht
  have hle_inf : |radialError p t| ≤ Metric.infDist (p t) C := by
    refine (Metric.le_infDist hC_ne).mpr fun a ha ↦ ?_
    rcases ha with ⟨α, -, rfl⟩
    rw [radialError_eq_norm_sub_one, ← norm_unitCircularArc α, dist_eq_norm]
    exact abs_norm_sub_norm_le (p t) (unitCircularArc α)
  rw [arcHausdorffDist_def, Metric.hausdorffDist_comm]
  exact hle_inf.trans (Metric.infDist_le_hausdorffDist_of_mem ⟨t, ht, rfl⟩ hfin)

private lemma unitCircularArc_arcsin_eq_of_in_sector {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi / 2)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hsec : ‖v‖ * Real.cos φ ≤ v 0) :
    let α := Real.arcsin (v 1 / ‖v‖)
    α ∈ Icc (-φ) φ ∧ v = ‖v‖ • unitCircularArc α ∧
      dist v (unitCircularArc α) = |‖v‖ - 1| := by
  intro α
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm_ne : ‖v‖ ≠ 0 := hnorm_pos.ne'
  have hcos_nonneg : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hv0_nonneg : 0 ≤ v 0 := le_trans (mul_nonneg hnorm_pos.le hcos_nonneg) hsec
  let x : ℝ := v 0 / ‖v‖
  let y : ℝ := v 1 / ‖v‖
  have hx_nonneg : 0 ≤ x := div_nonneg hv0_nonneg hnorm_pos.le
  have hcos_le_x : Real.cos φ ≤ x := (le_div_iff₀ hnorm_pos).mpr (by linarith)
  have hxy_sq : x ^ 2 + y ^ 2 = 1 := by
    dsimp [x, y]
    rw [div_pow, div_pow, ← add_div, ← norm_sq_eq_coords, div_self (pow_ne_zero 2 hnorm_ne)]
  have hsin_α : Real.sin α = y :=
    Real.sin_arcsin (by nlinarith [sq_nonneg x]) (by nlinarith [sq_nonneg x])
  have hcos_α : Real.cos α = x := by
    have h1 : 1 - y ^ 2 = x ^ 2 := by linarith
    rw [Real.cos_arcsin, h1, Real.sqrt_sq hx_nonneg]
  have hα_Icc : α ∈ Icc (-φ) φ := by
    have habs_le_pi2 : |α| ≤ Real.pi / 2 := abs_le.mpr (Real.arcsin_mem_Icc y)
    have hcos_abs : Real.cos φ ≤ Real.cos |α| := by rwa [Real.cos_abs, hcos_α]
    have habs_le_φ : |α| ≤ φ :=
      (Real.strictAntiOn_cos.le_iff_ge
        ⟨hφ₀, le_trans hφ₁ (by linarith [Real.pi_pos])⟩
        ⟨abs_nonneg α, le_trans habs_le_pi2 (by linarith [Real.pi_pos])⟩).mp hcos_abs
    exact abs_le.mp habs_le_φ
  have hv_eq : v = ‖v‖ • unitCircularArc α := by
    conv_lhs => rw [← planarPoint_eta v]
    rw [unitCircularArc_def, hcos_α, hsin_α, planarPoint_smul, planarPoint_ext_iff]
    dsimp [x, y]
    exact ⟨(mul_div_cancel₀ (v 0) hnorm_ne).symm, (mul_div_cancel₀ (v 1) hnorm_ne).symm⟩
  have hv_sub : v - unitCircularArc α = (‖v‖ - 1) • unitCircularArc α := by
    rw [sub_smul, one_smul, ← hv_eq]
  refine ⟨hα_Icc, hv_eq, ?_⟩
  rw [dist_eq_norm, hv_sub, norm_smul, Real.norm_eq_abs, norm_unitCircularArc, mul_one]

/-- If a continuous $G^0$ approximant $p$ avoids the origin and remains inside the angular sector
$\{(x, y) : \|(x, y)\|_2 \cos \varphi \le x\}$ for $0 < \varphi \le \pi / 2$, then the Hausdorff
distance `arcHausdorffDist φ p` equals the uniform radial error `maxRadialError p`. -/
theorem arcHausdorffDist_eq_maxRadialError_of_in_sector {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc (-1 : ℝ) 1))
    (hg0 : IsG0ArcApprox φ p)
    (hne : ∀ t ∈ Icc (-1 : ℝ) 1, p t ≠ 0)
    (hsec : ∀ t ∈ Icc (-1 : ℝ) 1, ‖p t‖ * Real.cos φ ≤ (p t) 0) :
    arcHausdorffDist φ p = maxRadialError p := by
  refine le_antisymm ?_ (maxRadialError_le_arcHausdorffDist hφ₀.le hp)
  rw [arcHausdorffDist_def]
  let Θ : ℝ → ℝ := fun t ↦ Real.arcsin ((p t) 1 / ‖p t‖)
  have hΘ_cont : ContinuousOn Θ (Icc (-1 : ℝ) 1) :=
    Real.continuous_arcsin.comp_continuousOn
      (((EuclideanSpace.proj 1).continuous.comp_continuousOn hp).div hp.norm
        fun t ht ↦ norm_ne_zero_iff.mpr (hne t ht))
  obtain ⟨hp_neg, hp_pos⟩ := (isG0ArcApprox_def φ p).mp hg0
  have hΘ_neg : Θ (-1) = -φ := by
    dsimp [Θ]; rw [hp_neg, norm_unitCircularArc, unitCircularArc_one_coord, div_one]
    exact Real.arcsin_sin (by linarith) (by linarith)
  have hΘ_pos : Θ 1 = φ := by
    dsimp [Θ]; rw [hp_pos, norm_unitCircularArc, unitCircularArc_one_coord, div_one]
    exact Real.arcsin_sin (by linarith) hφ₁
  refine Metric.hausdorffDist_le_of_mem_dist (maxRadialError_nonneg p)
    (fun a ha ↦ ?_) (fun q hq ↦ ?_)
  · rcases ha with ⟨α, hα, rfl⟩
    have hα' : α ∈ Icc (Θ (-1)) (Θ 1) := by rwa [hΘ_neg, hΘ_pos]
    obtain ⟨t, ht, htα⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hΘ_cont hα'
    obtain ⟨-, -, hdist⟩ :=
      unitCircularArc_arcsin_eq_of_in_sector hφ₀.le hφ₁ (hne t ht) (hsec t ht)
    refine ⟨p t, ⟨t, ht, rfl⟩, ?_⟩
    rw [dist_comm, ← htα, hdist, ← radialError_eq_norm_sub_one]
    exact abs_radialError_le_maxRadialError hp ht
  · rcases hq with ⟨t, ht, rfl⟩
    obtain ⟨hα_mem, -, hdist⟩ :=
      unitCircularArc_arcsin_eq_of_in_sector hφ₀.le hφ₁ (hne t ht) (hsec t ht)
    refine ⟨unitCircularArc (Θ t), ⟨Θ t, hα_mem, rfl⟩, ?_⟩
    rw [hdist, ← radialError_eq_norm_sub_one]
    exact abs_radialError_le_maxRadialError hp ht

/-- For a planar Bézier $G^0$ approximant ($0 < \varphi \le \pi / 2$) whose control points lie in
the double-cone $|b_{i,y}| \cos \varphi \le b_{i,x} \sin \varphi$ with at least one interior
control point having $b_{i,x} > 0$, `arcHausdorffDist φ (bezierCurve b)` equals
`maxRadialError (bezierCurve b)`. -/
theorem arcHausdorffDist_bezierCurve_eq_maxRadialError_of_control_sector
    {n : ℕ} {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    {b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    (hg0 : IsG0ArcApprox φ (bezierCurve b))
    (hcone : ∀ i : Fin (n + 1), |(b i) 1| * Real.cos φ ≤ (b i) 0 * Real.sin φ)
    (hpos : ∃ i : Fin (n + 1), 0 < (i : ℕ) ∧ (i : ℕ) < n ∧ 0 < (b i) 0) :
    arcHausdorffDist φ (bezierCurve b) = maxRadialError (bezierCurve b) := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])
  have hcos_nonneg : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hb0_nonneg : ∀ i : Fin (n + 1), 0 ≤ (b i) 0 := fun i ↦
    nonneg_of_mul_nonneg_left (le_trans (mul_nonneg (abs_nonneg _) hcos_nonneg) (hcone i)) hsin_pos
  refine arcHausdorffDist_eq_maxRadialError_of_in_sector hφ₀ hφ₁
    (continuous_bezierCurve b).continuousOn hg0 (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · rw [(isG0ArcApprox_def φ (bezierCurve b)).mp hg0 |>.1]
      exact norm_ne_zero_iff.mp (by simp)
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · rw [(isG0ArcApprox_def φ (bezierCurve b)).mp hg0 |>.2]
        exact norm_ne_zero_iff.mp (by simp)
      · rcases hpos with ⟨i₀, -, -, hbi₀⟩
        have hw_pos : 0 < (symBernsteinPoly n i₀).eval t :=
          eval_symBernsteinPoly_pos i₀ ⟨ht_gt, ht_lt⟩
        have hsum_pos : 0 < (bezierCurve b t) 0 := by
          rw [bezierCurve_coord_apply]
          exact lt_of_lt_of_le (mul_pos hw_pos hbi₀)
            (Finset.single_le_sum (fun j _ ↦ mul_nonneg (eval_symBernsteinPoly_nonneg ht)
              (hb0_nonneg j)) (Finset.mem_univ i₀))
        intro hzero; rw [hzero] at hsum_pos; exact lt_irrefl (0 : ℝ) hsum_pos
  · have hcurve_cone : |(bezierCurve b t) 1| * Real.cos φ ≤
        (bezierCurve b t) 0 * Real.sin φ := by
      rw [bezierCurve_coord_apply, bezierCurve_coord_apply, Finset.sum_mul]
      have habs : |∑ i : Fin (n + 1), (symBernsteinPoly n i).eval t * (b i) 1| ≤
          ∑ i : Fin (n + 1), (symBernsteinPoly n i).eval t * |(b i) 1| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (eval_symBernsteinPoly_nonneg ht)])
      refine (mul_le_mul_of_nonneg_right habs hcos_nonneg).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcone i) (eval_symBernsteinPoly_nonneg ht)
    have hp0_nonneg : 0 ≤ (bezierCurve b t) 0 :=
      nonneg_of_mul_nonneg_left
        (le_trans (mul_nonneg (abs_nonneg _) hcos_nonneg) hcurve_cone) hsin_pos
    have hsq_cone : ((bezierCurve b t) 1 * Real.cos φ) ^ 2 ≤
        ((bezierCurve b t) 0 * Real.sin φ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hcos_nonneg) hcurve_cone 2
      rwa [mul_pow, sq_abs, ← mul_pow] at h1
    have hsq_norm : (‖bezierCurve b t‖ * Real.cos φ) ^ 2 ≤ (bezierCurve b t) 0 ^ 2 := by
      rw [mul_pow, norm_sq_eq_coords]
      nlinarith [Real.sin_sq_add_cos_sq φ]
    nlinarith [norm_nonneg (bezierCurve b t)]

end RadialErrorAndHausdorff

end Papers.arxiv_2401_09129
