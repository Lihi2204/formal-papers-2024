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

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Planar Bézier Curves on $[-1, 1]$, Signed Curvature, and Abscissa Symmetry

This module develops the geometric and polynomial foundation for Section 2 of Ada Šadl Praprotnik,
Aleš Vavpetič, and Emil Žagar, *Optimal one-sided approximants of circular arc*
(`arXiv:2401.09129v1`):

1. **Planar Euclidean coordinates and quarter-turn rotation**: the coordinate constructor
   `Papers.arxiv_2401_09129.planarPoint` on `EuclideanSpace ℝ (Fin 2)`, coordinate norms and inner
   products, first and second derivatives of planar coordinate curves, and the counterclockwise
   $90^\circ$ rotation `Papers.arxiv_2401_09129.planarRot90`.
2. **Planar signed curvature and Frenet bridge**: the planar signed curvature
   `Papers.arxiv_2401_09129.planarSignedCurvature` and the unconditional identity
   `|planarSignedCurvature γ t| = InnerProductGeometry.frenetCurvature γ t`
   (`Papers.arxiv_2401_09129.abs_planarSignedCurvature_eq_frenetCurvature`).
3. **Reparameterized Bernstein basis on $[-1, 1]$**: the polynomials
   $B_i^n(t) = \binom{n}{i}\bigl(\frac{1+t}{2}\bigr)^i\bigl(\frac{1-t}{2}\bigr)^{n-i}$
   (`Papers.arxiv_2401_09129.symBernsteinPoly`), partition of unity, nonnegativity on $[-1, 1]$
   and strict positivity on $(-1, 1)$, reflection symmetry $B_i^n(-t) = B_{n-i}^n(t)$, endpoint
   values, linear independence, and the basis `Papers.arxiv_2401_09129.symBernsteinBasis` of
   `Polynomial.degreeLE ℝ n`.
4. **Planar Bézier curves, endpoint derivatives, and abscissa symmetry**: the parametric Bézier
   curve $\mathbf{p}(t) = \sum_{i=0}^n B_i^n(t)\mathbf{b}_i$
   (`Papers.arxiv_2401_09129.bezierCurve`), coordinate polynomials
   (`Papers.arxiv_2401_09129.bezierCoordPoly`), explicit expansions for degrees $2, 3, 4$, unique
   Bernstein–Bézier representation of planar polynomial curves of degree at most $n$
   (`Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_iff_exists_unique_bezierCurve`), endpoint values
   and first/second derivatives at $t = \mp 1$, and characterization of symmetry across the abscissa
   (`Papers.arxiv_2401_09129.isAbscissaSymmetric_bezierCurve_iff`).

## Main declarations

- `Papers.arxiv_2401_09129.planarPoint`, `Papers.arxiv_2401_09129.planarPoint_def`,
  `Papers.arxiv_2401_09129.planarPoint_zero`, `Papers.arxiv_2401_09129.planarPoint_one`,
  `Papers.arxiv_2401_09129.planarPoint_eta`, `Papers.arxiv_2401_09129.planarPoint_ext_iff`,
  `Papers.arxiv_2401_09129.planarPoint_zero_zero`, `Papers.arxiv_2401_09129.planarPoint_add`,
  `Papers.arxiv_2401_09129.planarPoint_sub`, `Papers.arxiv_2401_09129.planarPoint_neg`,
  `Papers.arxiv_2401_09129.planarPoint_smul`, `Papers.arxiv_2401_09129.norm_sq_planarPoint`,
  `Papers.arxiv_2401_09129.norm_sq_eq_coords`, `Papers.arxiv_2401_09129.norm_eq_sqrt_coords`,
  `Papers.arxiv_2401_09129.inner_planarPoint`.
- `Papers.arxiv_2401_09129.deriv_coord_apply`, `Papers.arxiv_2401_09129.hasDerivAt_planarPoint`,
  `Papers.arxiv_2401_09129.deriv_planarPoint`, `Papers.arxiv_2401_09129.deriv_two_planarPoint`.
- `Papers.arxiv_2401_09129.planarRot90`, `Papers.arxiv_2401_09129.planarRot90_def`,
  `Papers.arxiv_2401_09129.planarRot90_planarPoint`,
  `Papers.arxiv_2401_09129.planarRot90_apply_zero`,
  `Papers.arxiv_2401_09129.planarRot90_apply_one`, `Papers.arxiv_2401_09129.norm_planarRot90`,
  `Papers.arxiv_2401_09129.inner_planarRot90_self`, `Papers.arxiv_2401_09129.planarRot90_smul`,
  `Papers.arxiv_2401_09129.planarRot90_add`.
- `Papers.arxiv_2401_09129.planarSignedCurvature`,
  `Papers.arxiv_2401_09129.planarSignedCurvature_def`,
  `Papers.arxiv_2401_09129.planarSignedCurvature_planarPoint`,
  `Papers.arxiv_2401_09129.abs_planarSignedCurvature_eq_frenetCurvature`.
- `Papers.arxiv_2401_09129.symBernsteinPoly`, `Papers.arxiv_2401_09129.symBernsteinPoly_def`,
  `Papers.arxiv_2401_09129.eval_symBernsteinPoly`,
  `Papers.arxiv_2401_09129.symBernsteinPoly_eq_zero_of_lt`,
  `Papers.arxiv_2401_09129.natDegree_symBernsteinPoly_le`,
  `Papers.arxiv_2401_09129.symBernsteinPoly_mem_degreeLE`,
  `Papers.arxiv_2401_09129.sum_symBernsteinPoly`,
  `Papers.arxiv_2401_09129.sum_eval_symBernsteinPoly`,
  `Papers.arxiv_2401_09129.eval_symBernsteinPoly_nonneg`,
  `Papers.arxiv_2401_09129.eval_symBernsteinPoly_pos`,
  `Papers.arxiv_2401_09129.eval_symBernsteinPoly_neg`,
  `Papers.arxiv_2401_09129.symBernsteinPoly_comp_neg_X`,
  `Papers.arxiv_2401_09129.eval_symBernsteinPoly_neg_one`,
  `Papers.arxiv_2401_09129.eval_symBernsteinPoly_one`,
  `Papers.arxiv_2401_09129.linearIndependent_symBernsteinPoly`,
  `Papers.arxiv_2401_09129.symBernsteinBasis`, `Papers.arxiv_2401_09129.symBernsteinBasis_def`,
  `Papers.arxiv_2401_09129.symBernsteinBasis_apply`,
  `Papers.arxiv_2401_09129.coe_symBernsteinBasis_apply`.
- `Papers.arxiv_2401_09129.bezierCurve`, `Papers.arxiv_2401_09129.bezierCurve_def`,
  `Papers.arxiv_2401_09129.bezierCoordPoly`, `Papers.arxiv_2401_09129.bezierCoordPoly_def`,
  `Papers.arxiv_2401_09129.eval_bezierCoordPoly`,
  `Papers.arxiv_2401_09129.natDegree_bezierCoordPoly_le`,
  `Papers.arxiv_2401_09129.bezierCurve_coord_apply`,
  `Papers.arxiv_2401_09129.bezierCurve_eq_planarPoint_eval`,
  `Papers.arxiv_2401_09129.contDiff_bezierCurve`,
  `Papers.arxiv_2401_09129.differentiable_bezierCurve`,
  `Papers.arxiv_2401_09129.continuous_bezierCurve`,
  `Papers.arxiv_2401_09129.bezierCurve_two_apply`,
  `Papers.arxiv_2401_09129.bezierCurve_three_apply`,
  `Papers.arxiv_2401_09129.bezierCurve_four_apply`.
- `Papers.arxiv_2401_09129.IsPlanarPolyCurveDeg`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_def`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_iff`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_bezierCurve`,
  `Papers.arxiv_2401_09129.bezierCurve_injective`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_iff_exists_unique_bezierCurve`.
- `Papers.arxiv_2401_09129.bezierCurve_neg_one`, `Papers.arxiv_2401_09129.bezierCurve_one`,
  `Papers.arxiv_2401_09129.hasDerivAt_bezierCurve_succ`,
  `Papers.arxiv_2401_09129.deriv_bezierCurve_succ`,
  `Papers.arxiv_2401_09129.deriv_bezierCurve_neg_one`,
  `Papers.arxiv_2401_09129.deriv_bezierCurve_one`,
  `Papers.arxiv_2401_09129.deriv_two_bezierCurve_neg_one`,
  `Papers.arxiv_2401_09129.deriv_two_bezierCurve_one`,
  `Papers.arxiv_2401_09129.deriv_bezierCurve_two_neg_one`,
  `Papers.arxiv_2401_09129.deriv_bezierCurve_two_one`,
  `Papers.arxiv_2401_09129.deriv_two_bezierCurve_two_neg_one`,
  `Papers.arxiv_2401_09129.deriv_two_bezierCurve_two_one`,
  `Papers.arxiv_2401_09129.deriv_bezierCurve_three_neg_one`,
  `Papers.arxiv_2401_09129.deriv_bezierCurve_three_one`,
  `Papers.arxiv_2401_09129.deriv_two_bezierCurve_three_neg_one`,
  `Papers.arxiv_2401_09129.deriv_two_bezierCurve_three_one`,
  `Papers.arxiv_2401_09129.deriv_bezierCurve_four_neg_one`,
  `Papers.arxiv_2401_09129.deriv_bezierCurve_four_one`,
  `Papers.arxiv_2401_09129.deriv_two_bezierCurve_four_neg_one`,
  `Papers.arxiv_2401_09129.deriv_two_bezierCurve_four_one`.
- `Papers.arxiv_2401_09129.bezierCurve_neg`, `Papers.arxiv_2401_09129.IsAbscissaSymmetric`,
  `Papers.arxiv_2401_09129.isAbscissaSymmetric_def`,
  `Papers.arxiv_2401_09129.isAbscissaSymmetric_iff`,
  `Papers.arxiv_2401_09129.isAbscissaSymmetric_bezierCurve_iff`.

## Source correspondence

- `\label{sec:preliminaries}` (Section 2, lines 135–195):
  - Planar coordinates, norms, derivatives, and signed curvature:
    `Papers.arxiv_2401_09129.planarPoint`, `Papers.arxiv_2401_09129.planarRot90`,
    `Papers.arxiv_2401_09129.planarSignedCurvature`,
    `Papers.arxiv_2401_09129.abs_planarSignedCurvature_eq_frenetCurvature`.
  - Reparameterized Bernstein basis $B_i^n$ over $[-1, 1]$ (line 165):
    `Papers.arxiv_2401_09129.symBernsteinPoly`, `Papers.arxiv_2401_09129.eval_symBernsteinPoly`,
    `Papers.arxiv_2401_09129.sum_symBernsteinPoly`, `Papers.arxiv_2401_09129.symBernsteinBasis`.
  - Bernstein–Bézier curve representation $\mathbf{p}(t) = \sum_{i=0}^n B_i^n(t)\mathbf{b}_i$
    (lines 158–171): `Papers.arxiv_2401_09129.bezierCurve`,
    `Papers.arxiv_2401_09129.IsPlanarPolyCurveDeg`,
    `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_iff_exists_unique_bezierCurve`,
    `Papers.arxiv_2401_09129.bezierCurve_neg_one`, `Papers.arxiv_2401_09129.bezierCurve_one`,
    `Papers.arxiv_2401_09129.deriv_bezierCurve_neg_one`,
    `Papers.arxiv_2401_09129.deriv_bezierCurve_one`,
    `Papers.arxiv_2401_09129.deriv_two_bezierCurve_neg_one`,
    `Papers.arxiv_2401_09129.deriv_two_bezierCurve_one`.
  - Abscissa symmetry of $\mathbf{p}$ and control-point reduction (lines 172–176):
    `Papers.arxiv_2401_09129.IsAbscissaSymmetric`,
    `Papers.arxiv_2401_09129.isAbscissaSymmetric_bezierCurve_iff`.

## Formalization Notes

None.
-/

public section

open Polynomial Set
open scoped ContDiff InnerProductSpace Polynomial

namespace Papers.arxiv_2401_09129

/-! ### 1. Planar Euclidean points, coordinate calculus, and $90^\circ$ rotation -/

section PlanarPoint

/-- Construct the planar point $(x, y) \in \mathbb{R}^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, y]

/-- Definitional unfolding of `Papers.arxiv_2401_09129.planarPoint`. -/
lemma planarPoint_def (x y : ℝ) : planarPoint x y = !₂[x, y] := by
  rfl

/-- First coordinate of `Papers.arxiv_2401_09129.planarPoint`. -/
@[simp, grind =]
lemma planarPoint_zero (x y : ℝ) : (planarPoint x y) 0 = x := by
  rfl

/-- Second coordinate of `Papers.arxiv_2401_09129.planarPoint`. -/
@[simp, grind =]
lemma planarPoint_one (x y : ℝ) : (planarPoint x y) 1 = y := by
  rfl

/-- Reconstruct any vector in `EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
lemma planarPoint_eta (v : EuclideanSpace ℝ (Fin 2)) : planarPoint (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise equality criterion for `Papers.arxiv_2401_09129.planarPoint`. -/
@[grind =]
lemma planarPoint_ext_iff {x₁ y₁ x₂ y₂ : ℝ} :
    planarPoint x₁ y₁ = planarPoint x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h

/-- The origin $(0, 0)$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
lemma planarPoint_zero_zero : planarPoint 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise addition of planar points. -/
@[simp]
lemma planarPoint_add (x₁ y₁ x₂ y₂ : ℝ) :
    planarPoint x₁ y₁ + planarPoint x₂ y₂ = planarPoint (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise subtraction of planar points. -/
@[simp]
lemma planarPoint_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planarPoint x₁ y₁ - planarPoint x₂ y₂ = planarPoint (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise negation of a planar point. -/
@[simp]
lemma planarPoint_neg (x y : ℝ) : -planarPoint x y = planarPoint (-x) (-y) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise scalar multiplication of a planar point. -/
@[simp]
lemma planarPoint_smul (c x y : ℝ) : c • planarPoint x y = planarPoint (c * x) (c * y) := by
  ext i
  fin_cases i <;> rfl

/-- Squared Euclidean norm of a vector in `EuclideanSpace ℝ (Fin 2)` in terms of its coordinates. -/
lemma norm_sq_eq_coords (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Squared Euclidean norm of `planarPoint x y`. -/
lemma norm_sq_planarPoint (x y : ℝ) : ‖planarPoint x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  simp [norm_sq_eq_coords]

/-- Euclidean norm of a vector in `EuclideanSpace ℝ (Fin 2)` in terms of its coordinates. -/
lemma norm_eq_sqrt_coords (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ = √(v 0 ^ 2 + v 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_eq_coords]

/-- Real inner product of two planar points in coordinates. -/
lemma inner_planarPoint (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪planarPoint x₁ y₁, planarPoint x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma planarPoint_eq_basis_sum (x y : ℝ) :
    planarPoint x y = x • planarPoint 1 0 + y • planarPoint 0 1 := by
  simp

/-- Coordinate projection of the derivative of a differentiable planar curve. -/
lemma deriv_coord_apply {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (i : Fin 2) :
    (deriv γ t) i = deriv (fun s ↦ (γ s) i) t :=
  (((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv).symm

/-- First derivative (`HasDerivAt`) of a planar curve given in coordinates. -/
lemma hasDerivAt_planarPoint {fx fy : ℝ → ℝ} {fx' fy' t : ℝ}
    (hx : HasDerivAt fx fx' t) (hy : HasDerivAt fy fy' t) :
    HasDerivAt (fun s ↦ planarPoint (fx s) (fy s)) (planarPoint fx' fy') t := by
  have heq : (fun s ↦ planarPoint (fx s) (fy s)) =
      fun s ↦ fx s • planarPoint 1 0 + fy s • planarPoint 0 1 :=
    funext fun s ↦ planarPoint_eq_basis_sum (fx s) (fy s)
  rw [heq, planarPoint_eq_basis_sum fx' fy']
  exact (hx.smul_const (planarPoint 1 0)).add (hy.smul_const (planarPoint 0 1))

/-- First derivative (`deriv`) of a planar curve given by differentiable coordinate functions. -/
lemma deriv_planarPoint {fx fy : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ fx t) (hy : DifferentiableAt ℝ fy t) :
    deriv (fun s ↦ planarPoint (fx s) (fy s)) t = planarPoint (deriv fx t) (deriv fy t) :=
  (hasDerivAt_planarPoint hx.hasDerivAt hy.hasDerivAt).deriv

/-- Second derivative of a planar curve whose coordinate functions are $C^2$ at $t$. -/
lemma deriv_two_planarPoint {fx fy : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 fx t) (hy : ContDiffAt ℝ 2 fy t) :
    deriv (deriv (fun s ↦ planarPoint (fx s) (fy s))) t =
      planarPoint (deriv (deriv fx) t) (deriv (deriv fy) t) := by
  have h_ev : deriv (fun s ↦ planarPoint (fx s) (fy s)) =ᶠ[nhds t]
      fun s ↦ planarPoint (deriv fx s) (deriv fy s) := by
    filter_upwards [hx.eventually (by simp), hy.eventually (by simp)] with s hsx hsy
    exact deriv_planarPoint (hsx.differentiableAt (by norm_num))
      (hsy.differentiableAt (by norm_num))
  have hx' : DifferentiableAt ℝ (deriv fx) t :=
    (hx.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hy' : DifferentiableAt ℝ (deriv fy) t :=
    (hy.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ((hasDerivAt_planarPoint hx'.hasDerivAt hy'.hasDerivAt).congr_of_eventuallyEq h_ev).deriv

/-- Counterclockwise $90^\circ$ rotation $(x, y) \mapsto (-y, x)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (-v 1) (v 0)

/-- Definitional unfolding of `Papers.arxiv_2401_09129.planarRot90`. -/
lemma planarRot90_def (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot90 v = planarPoint (-v 1) (v 0) := by
  rfl

/-- Action of `Papers.arxiv_2401_09129.planarRot90` on `planarPoint x y`. -/
@[simp, grind =]
lemma planarRot90_planarPoint (x y : ℝ) :
    planarRot90 (planarPoint x y) = planarPoint (-y) x := by
  simp [planarRot90_def]

/-- First coordinate of `planarRot90 v`. -/
@[simp, grind =]
lemma planarRot90_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : (planarRot90 v) 0 = -v 1 := by
  rfl

/-- Second coordinate of `planarRot90 v`. -/
@[simp, grind =]
lemma planarRot90_apply_one (v : EuclideanSpace ℝ (Fin 2)) : (planarRot90 v) 1 = v 0 := by
  rfl

/-- `Papers.arxiv_2401_09129.planarRot90` preserves the Euclidean norm. -/
@[simp]
lemma norm_planarRot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖planarRot90 v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_coords, norm_eq_sqrt_coords]
  simp [add_comm]

/-- Every planar vector is orthogonal to its quarter-turn `planarRot90 v`. -/
@[simp]
lemma inner_planarRot90_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪planarRot90 v, v⟫_ℝ = 0 := by
  rw [← planarPoint_eta v, planarRot90_planarPoint, inner_planarPoint]
  ring

/-- `Papers.arxiv_2401_09129.planarRot90` commutes with real scalar multiplication. -/
lemma planarRot90_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot90 (c • v) = c • planarRot90 v := by
  rw [planarRot90_def, planarRot90_def, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    planarPoint_smul, mul_neg]

/-- `Papers.arxiv_2401_09129.planarRot90` distributes over vector addition. -/
lemma planarRot90_add (u v : EuclideanSpace ℝ (Fin 2)) :
    planarRot90 (u + v) = planarRot90 u + planarRot90 v := by
  ext i
  fin_cases i <;> simp [planarRot90_def, add_comm]

end PlanarPoint

/-! ### 2. Planar signed curvature and Frenet curvature bridge -/

section SignedCurvature

/-- The planar signed curvature
$$\kappa_s(\gamma)(t) = \frac{x'(t) y''(t) - y'(t) x''(t)}{\|\gamma'(t)\|^3}$$
of a parametrized curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ at parameter $t \in \mathbb{R}$
(equal to $0$ when $\gamma'(t) = 0$). -/
noncomputable def planarSignedCurvature (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ((deriv γ t) 0 * (deriv (deriv γ) t) 1 - (deriv γ t) 1 * (deriv (deriv γ) t) 0) /
    ‖deriv γ t‖ ^ 3

/-- Definitional unfolding of `Papers.arxiv_2401_09129.planarSignedCurvature`. -/
lemma planarSignedCurvature_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarSignedCurvature γ t =
      ((deriv γ t) 0 * (deriv (deriv γ) t) 1 - (deriv γ t) 1 * (deriv (deriv γ) t) 0) /
        ‖deriv γ t‖ ^ 3 := by
  rfl

/-- Explicit coordinate formula for `Papers.arxiv_2401_09129.planarSignedCurvature` of a $C^2$
planar coordinate curve $s \mapsto (f_x(s), f_y(s))$. -/
theorem planarSignedCurvature_planarPoint {fx fy : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 fx t) (hy : ContDiffAt ℝ 2 fy t) :
    planarSignedCurvature (fun s ↦ planarPoint (fx s) (fy s)) t =
      (deriv fx t * deriv (deriv fy) t - deriv fy t * deriv (deriv fx) t) /
        √(deriv fx t ^ 2 + deriv fy t ^ 2) ^ 3 := by
  have hx1 : DifferentiableAt ℝ fx t := hx.differentiableAt (by norm_num)
  have hy1 : DifferentiableAt ℝ fy t := hy.differentiableAt (by norm_num)
  rw [planarSignedCurvature_def, deriv_planarPoint hx1 hy1, deriv_two_planarPoint hx hy,
    norm_eq_sqrt_coords]
  simp

private lemma curveNormalAccel_eq_smul_planarRot90 {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hreg : deriv γ t ≠ 0) :
    InnerProductGeometry.curveNormalAccel γ t =
      ((‖deriv γ t‖ ^ 2)⁻¹ *
        ((deriv γ t) 0 * (deriv (deriv γ) t) 1 - (deriv γ t) 1 * (deriv (deriv γ) t) 0)) •
        planarRot90 (deriv γ t) := by
  have hn0 : (deriv γ t) 0 ^ 2 + (deriv γ t) 1 ^ 2 ≠ 0 := by
    rw [← norm_sq_eq_coords]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg)
  have hinter : ⟪deriv (deriv γ) t, deriv γ t⟫_ℝ =
      (deriv (deriv γ) t) 0 * (deriv γ t) 0 + (deriv (deriv γ) t) 1 * (deriv γ t) 1 := by
    rw [← planarPoint_eta (deriv (deriv γ) t), ← planarPoint_eta (deriv γ t), inner_planarPoint]
    simp only [planarPoint_zero, planarPoint_one]
  refine ( planarPoint_eta _ ).symm.trans ?_
  rw [← planarPoint_eta (((‖deriv γ t‖ ^ 2)⁻¹ *
      ((deriv γ t) 0 * (deriv (deriv γ) t) 1 - (deriv γ t) 1 * (deriv (deriv γ) t) 0)) •
      planarRot90 (deriv γ t))]
  rw [planarPoint_ext_iff, InnerProductGeometry.curveNormalAccel_def, hinter, norm_sq_eq_coords]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, planarRot90_apply_zero,
    planarRot90_apply_one]
  constructor <;> · field_simp [hn0]; ring

/-- The absolute value of `Papers.arxiv_2401_09129.planarSignedCurvature` coincides
unconditionally with the extrinsic Frenet curvature `InnerProductGeometry.frenetCurvature`. -/
theorem abs_planarSignedCurvature_eq_frenetCurvature
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    |planarSignedCurvature γ t| = InnerProductGeometry.frenetCurvature γ t := by
  by_cases hreg : deriv γ t = 0
  · simp [planarSignedCurvature_def, InnerProductGeometry.frenetCurvature_def, hreg]
  · have hn_pos : 0 < ‖deriv γ t‖ := norm_pos_iff.mpr hreg
    have hn_ne : ‖deriv γ t‖ ≠ 0 := hn_pos.ne'
    rw [InnerProductGeometry.frenetCurvature_def, curveNormalAccel_eq_smul_planarRot90 hreg,
      norm_smul, norm_planarRot90, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hn_pos 2)), planarSignedCurvature_def, abs_div,
      abs_of_pos (pow_pos hn_pos 3)]
    field_simp [hn_ne]

end SignedCurvature

/-! ### 3. Reparameterized Bernstein basis polynomials on $[-1, 1]$ -/

section SymBernstein

/-- The $i$-th degree-$n$ Bernstein basis polynomial reparameterized to $[-1, 1]$:
$$B_i^n(t) = \binom{n}{i}\left(\frac{1+t}{2}\right)^i\left(\frac{1-t}{2}\right)^{n-i}.$$ -/
noncomputable def symBernsteinPoly (n i : ℕ) : ℝ[X] :=
  (bernsteinPolynomial ℝ n i).comp (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X))

/-- Definitional unfolding of `Papers.arxiv_2401_09129.symBernsteinPoly`. -/
lemma symBernsteinPoly_def (n i : ℕ) :
    symBernsteinPoly n i =
      (bernsteinPolynomial ℝ n i).comp (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)) := by
  rfl

/-- Evaluation of `Papers.arxiv_2401_09129.symBernsteinPoly` at $t \in \mathbb{R}$. -/
@[grind =]
lemma eval_symBernsteinPoly (n i : ℕ) (t : ℝ) :
    (symBernsteinPoly n i).eval t =
      (n.choose i : ℝ) * ((1 + t) / 2) ^ i * ((1 - t) / 2) ^ (n - i) := by
  rw [symBernsteinPoly_def, Polynomial.eval_comp, bernsteinPolynomial]
  simp only [eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X, eval_add, eval_C]
  congr 2 <;> ring

/-- For $i > n$, `symBernsteinPoly n i` is the zero polynomial. -/
lemma symBernsteinPoly_eq_zero_of_lt {n i : ℕ} (h : n < i) : symBernsteinPoly n i = 0 := by
  simp [symBernsteinPoly_def, bernsteinPolynomial.eq_zero_of_lt ℝ h]

private lemma natDegree_affineHalf_le :
    (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (1 + Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le 1 Polynomial.X).trans ?_
    simp
  simpa only [Polynomial.natDegree_C, zero_add] using h1

/-- Every reparameterized Bernstein polynomial `symBernsteinPoly n i` has `natDegree ≤ n`. -/
lemma natDegree_symBernsteinPoly_le (n i : ℕ) : (symBernsteinPoly n i).natDegree ≤ n := by
  by_cases hi : i ≤ n
  · rw [symBernsteinPoly_def]
    refine (Polynomial.natDegree_comp_le).trans ?_
    have hb : (bernsteinPolynomial ℝ n i).natDegree ≤ n := by
      rw [bernsteinPolynomial]
      have h1 : ((n.choose i : ℝ[X]) * Polynomial.X ^ i).natDegree ≤ i := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        simp [Polynomial.natDegree_natCast]
      have h2 : ((1 - Polynomial.X : ℝ[X]) ^ (n - i)).natDegree ≤ n - i := by
        refine (Polynomial.natDegree_pow_le).trans ?_
        have hsub : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_sub_le 1 Polynomial.X).trans ?_
          simp
        exact (Nat.mul_le_mul_left (n - i) hsub).trans (by omega)
      exact (Polynomial.natDegree_mul_le).trans ((Nat.add_le_add h1 h2).trans (by omega))
    exact (Nat.mul_le_mul hb natDegree_affineHalf_le).trans (by omega)
  · rw [symBernsteinPoly_eq_zero_of_lt (Nat.lt_of_not_ge hi)]
    simp

/-- `symBernsteinPoly n i` belongs to `Polynomial.degreeLE ℝ n`. -/
lemma symBernsteinPoly_mem_degreeLE (n i : ℕ) :
    symBernsteinPoly n i ∈ Polynomial.degreeLE ℝ n :=
  Polynomial.mem_degreeLE.mpr (Polynomial.natDegree_le_iff_degree_le.mp
    (natDegree_symBernsteinPoly_le n i))

/-- Partition of unity in $\mathbb{R}[X]$: $\sum_{i=0}^n B_i^n = 1$. -/
theorem sum_symBernsteinPoly (n : ℕ) :
    ∑ i : Fin (n + 1), symBernsteinPoly n i = 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  simp_rw [symBernsteinPoly_def]
  rw [← Polynomial.sum_comp, bernsteinPolynomial.sum ℝ n, Polynomial.one_comp]

/-- Pointwise partition of unity: $\sum_{i=0}^n B_i^n(t) = 1$ for every $t \in \mathbb{R}$. -/
@[simp]
theorem sum_eval_symBernsteinPoly (n : ℕ) (t : ℝ) :
    ∑ i : Fin (n + 1), (symBernsteinPoly n i).eval t = 1 := by
  have h := congrArg (Polynomial.evalRingHom t) (sum_symBernsteinPoly n)
  simp only [map_sum, map_one, Polynomial.coe_evalRingHom] at h
  exact h

/-- Each reparameterized Bernstein polynomial is nonnegative on $[-1, 1]$. -/
theorem eval_symBernsteinPoly_nonneg {n i : ℕ} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ (symBernsteinPoly n i).eval t := by
  rcases ht with ⟨ht1, ht2⟩
  rw [eval_symBernsteinPoly]
  have h1 : 0 ≤ (1 + t) / 2 := by linarith
  have h2 : 0 ≤ (1 - t) / 2 := by linarith
  positivity

/-- Each reparameterized Bernstein polynomial $B_i^n$ ($0 \le i \le n$) is strictly positive on
$(-1, 1)$. -/
theorem eval_symBernsteinPoly_pos {n : ℕ} (i : Fin (n + 1)) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    0 < (symBernsteinPoly n i).eval t := by
  rcases ht with ⟨ht1, ht2⟩
  rw [eval_symBernsteinPoly]
  have hc : (0 : ℝ) < (n.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Fin.is_le i))
  have h1 : 0 < (1 + t) / 2 := by linarith
  have h2 : 0 < (1 - t) / 2 := by linarith
  positivity

/-- Reflection symmetry $B_i^n(-t) = B_{n-i}^n(t)$ for $i \in \{0, \ldots, n\}$. -/
theorem eval_symBernsteinPoly_neg (n : ℕ) (i : Fin (n + 1)) (t : ℝ) :
    (symBernsteinPoly n i).eval (-t) = (symBernsteinPoly n (Fin.rev i)).eval t := by
  have hi : (i : ℕ) ≤ n := Fin.is_le i
  have hrev : ((Fin.rev i : Fin (n + 1)) : ℕ) = n - (i : ℕ) := by
    rw [Fin.val_rev]
    omega
  rw [eval_symBernsteinPoly, eval_symBernsteinPoly, hrev, Nat.choose_symm hi,
    Nat.sub_sub_self hi]
  have h1 : (1 + -t) / 2 = (1 - t) / 2 := by ring
  have h2 : (1 - -t) / 2 = (1 + t) / 2 := by ring
  rw [h1, h2]
  ring

/-- Polynomial reflection identity $B_i^n(-X) = B_{n-i}^n(X)$. -/
theorem symBernsteinPoly_comp_neg_X (n : ℕ) (i : Fin (n + 1)) :
    (symBernsteinPoly n i).comp (-Polynomial.X) = symBernsteinPoly n (Fin.rev i) :=
  Polynomial.funext fun t ↦ by
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, eval_symBernsteinPoly_neg]

/-- Evaluation of $B_i^n$ at the left endpoint $t = -1$. -/
@[simp]
theorem eval_symBernsteinPoly_neg_one (n : ℕ) (i : Fin (n + 1)) :
    (symBernsteinPoly n i).eval (-1) = if (i : ℕ) = 0 then 1 else 0 := by
  rw [symBernsteinPoly_def, Polynomial.eval_comp]
  have h0 : (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)).eval (-1 : ℝ) = 0 := by
    simp
  rw [h0, bernsteinPolynomial.eval_at_0]

/-- Evaluation of $B_i^n$ at the right endpoint $t = 1$. -/
@[simp]
theorem eval_symBernsteinPoly_one (n : ℕ) (i : Fin (n + 1)) :
    (symBernsteinPoly n i).eval 1 = if (i : ℕ) = n then 1 else 0 := by
  rw [symBernsteinPoly_def, Polynomial.eval_comp]
  have h1 : (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)).eval (1 : ℝ) = 1 := by
    simp
    norm_num
  rw [h1, bernsteinPolynomial.eval_at_1]

private lemma linearIndependent_bernsteinPolynomial_real (n : ℕ) :
    LinearIndependent ℝ (fun i : Fin (n + 1) ↦ bernsteinPolynomial ℝ n i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  suffices ∀ k : ℕ, (hk : k ≤ n) → c ⟨k, Nat.lt_succ_of_le hk⟩ = 0 from
    this i (Fin.is_le i)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have heval : (Polynomial.derivative^[k]
        (∑ j : Fin (n + 1), c j • bernsteinPolynomial ℝ n j)).eval 0 = 0 := by
      rw [hc, iterate_derivative_zero, Polynomial.eval_zero]
    have hsum : (Polynomial.derivative^[k]
        (∑ j : Fin (n + 1), c j • bernsteinPolynomial ℝ n j)).eval 0 =
        ∑ j : Fin (n + 1), c j *
          (Polynomial.derivative^[k] (bernsteinPolynomial ℝ n j)).eval 0 := by
      simp_rw [Polynomial.smul_eq_C_mul]
      rw [iterate_derivative_sum]
      have hm := map_sum (Polynomial.evalRingHom (0 : ℝ))
        (fun j : Fin (n + 1) ↦
          Polynomial.derivative^[k] (Polynomial.C (c j) * bernsteinPolynomial ℝ n j)) Finset.univ
      simp only [Polynomial.coe_evalRingHom] at hm
      rw [hm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hsum] at heval
    let ik : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hsingle : ∑ j : Fin (n + 1), c j *
        (Polynomial.derivative^[k] (bernsteinPolynomial ℝ n j)).eval 0 =
        c ik * (Polynomial.derivative^[k] (bernsteinPolynomial ℝ n k)).eval 0 := by
      refine Finset.sum_eq_single ik (fun j _ hj ↦ ?_) (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)
      rcases Nat.lt_trichotomy (j : ℕ) k with hlt | heq | hgt
      · have hcj : c j = 0 := ih j hlt (Fin.is_le j)
        rw [hcj, zero_mul]
      · exact (hj (Fin.ext heq)).elim
      · rw [bernsteinPolynomial.iterate_derivative_at_0_eq_zero_of_lt ℝ n hgt, mul_zero]
    rw [hsingle] at heval
    exact (mul_eq_zero.mp heval).resolve_right
      (bernsteinPolynomial.iterate_derivative_at_0_ne_zero ℝ n k hk)

/-- The reparameterized Bernstein polynomials $B_0^n, \ldots, B_n^n$ are linearly independent over
$\mathbb{R}$. -/
theorem linearIndependent_symBernsteinPoly (n : ℕ) :
    LinearIndependent ℝ (fun i : Fin (n + 1) ↦ symBernsteinPoly n i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcomp : (∑ i : Fin (n + 1), c i • symBernsteinPoly n i).comp
      (Polynomial.C 2 * Polynomial.X - 1) = 0 := by
    rw [hc, Polynomial.zero_comp]
  have hinv : (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)).comp
      (Polynomial.C 2 * Polynomial.X - 1) = Polynomial.X :=
    Polynomial.funext fun t ↦ by
      simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X]
      ring
  have hbern : ∑ i : Fin (n + 1), c i • bernsteinPolynomial ℝ n i = 0 := by
    rw [Polynomial.sum_comp] at hcomp
    refine Eq.trans ?_ hcomp
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
      Polynomial.C_comp, symBernsteinPoly_def, Polynomial.comp_assoc, hinv, Polynomial.comp_X]
  exact Fintype.linearIndependent_iff.mp (linearIndependent_bernsteinPolynomial_real n) c hbern

private noncomputable def degreeLEEquivFinFun (n : ℕ) :
    Polynomial.degreeLE ℝ n ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE.symm).trans
    (Polynomial.degreeLTEquiv ℝ (n + 1))

private instance instModuleFiniteDegreeLE (n : ℕ) :
    Module.Finite ℝ (Polynomial.degreeLE ℝ n) :=
  Module.Finite.equiv (degreeLEEquivFinFun n).symm

private lemma linearIndependent_symBernsteinPoly_degreeLE (n : ℕ) :
    LinearIndependent ℝ (fun i : Fin (n + 1) ↦
      (⟨symBernsteinPoly n i, symBernsteinPoly_mem_degreeLE n i⟩ : Polynomial.degreeLE ℝ n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : ∑ i : Fin (n + 1), c i • symBernsteinPoly n i = 0 := by
    simpa [Submodule.coe_sum] using congrArg Subtype.val hc
  exact Fintype.linearIndependent_iff.mp (linearIndependent_symBernsteinPoly n) c hc'

private lemma card_fin_eq_finrank_degreeLE (n : ℕ) :
    Fintype.card (Fin (n + 1)) = Module.finrank ℝ (Polynomial.degreeLE ℝ n) := by
  rw [(degreeLEEquivFinFun n).finrank_eq, Module.finrank_fin_fun, Fintype.card_fin]

/-- The reparameterized Bernstein basis $(B_0^n, \ldots, B_n^n)$ of `Polynomial.degreeLE ℝ n`. -/
noncomputable def symBernsteinBasis (n : ℕ) :
    Module.Basis (Fin (n + 1)) ℝ (Polynomial.degreeLE ℝ n) :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_symBernsteinPoly_degreeLE n)
    (card_fin_eq_finrank_degreeLE n)

/-- Characterization of the underlying family of `Papers.arxiv_2401_09129.symBernsteinBasis`. -/
lemma symBernsteinBasis_def (n : ℕ) :
    ⇑(symBernsteinBasis n) =
      fun i : Fin (n + 1) ↦ (⟨symBernsteinPoly n i, symBernsteinPoly_mem_degreeLE n i⟩ :
        Polynomial.degreeLE ℝ n) := by
  rw [symBernsteinBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Evaluation of `Papers.arxiv_2401_09129.symBernsteinBasis` at index $i$ as an element of
`Polynomial.degreeLE ℝ n`. -/
lemma symBernsteinBasis_apply (n : ℕ) (i : Fin (n + 1)) :
    symBernsteinBasis n i = ⟨symBernsteinPoly n i, symBernsteinPoly_mem_degreeLE n i⟩ := by
  rw [symBernsteinBasis_def]

/-- Coercion to `ℝ[X]` of the $i$-th basis element of `Papers.arxiv_2401_09129.symBernsteinBasis`.
-/
@[simp, grind =]
theorem coe_symBernsteinBasis_apply (n : ℕ) (i : Fin (n + 1)) :
    ((symBernsteinBasis n i : Polynomial.degreeLE ℝ n) : ℝ[X]) = symBernsteinPoly n i := by
  rw [symBernsteinBasis_apply]

end SymBernstein

/-! ### 4. Planar Bézier curves, polynomial equivalence, endpoint jets, and abscissa symmetry -/

section BezierCurve

/-- The planar Bézier curve $\mathbf{p}(t) = \sum_{i=0}^n B_i^n(t)\mathbf{b}_i$ over $[-1, 1]$
determined by control points $\mathbf{b}_0, \ldots, \mathbf{b}_n \in \mathbb{R}^2$. -/
noncomputable def bezierCurve {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin (n + 1), (symBernsteinPoly n i).eval t • b i

/-- Definitional unfolding of `Papers.arxiv_2401_09129.bezierCurve`. -/
lemma bezierCurve_def {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    bezierCurve b t = ∑ i : Fin (n + 1), (symBernsteinPoly n i).eval t • b i := by
  rfl

/-- The $j$-th coordinate polynomial $\sum_{i=0}^n b_{i,j} B_i^n \in \mathbb{R}[X]$ of a planar
Bézier curve. -/
noncomputable def bezierCoordPoly {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) : ℝ[X] :=
  ∑ i : Fin (n + 1), Polynomial.C ((b i) j) * symBernsteinPoly n i

/-- Definitional unfolding of `Papers.arxiv_2401_09129.bezierCoordPoly`. -/
lemma bezierCoordPoly_def {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    bezierCoordPoly b j = ∑ i : Fin (n + 1), Polynomial.C ((b i) j) * symBernsteinPoly n i := by
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2401_09129.bezierCurve`. -/
@[simp, grind =]
lemma bezierCurve_coord_apply {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (j : Fin 2) :
    (bezierCurve b t) j = ∑ i : Fin (n + 1), (symBernsteinPoly n i).eval t * (b i) j := by
  rw [bezierCurve_def]
  change (WithLp.ofLp (∑ i : Fin (n + 1), (symBernsteinPoly n i).eval t • b i)) j = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

/-- Evaluation of `Papers.arxiv_2401_09129.bezierCoordPoly` at $t \in \mathbb{R}$. -/
@[simp, grind =]
lemma eval_bezierCoordPoly {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) (t : ℝ) :
    (bezierCoordPoly b j).eval t = ∑ i : Fin (n + 1), (symBernsteinPoly n i).eval t * (b i) j := by
  rw [bezierCoordPoly_def]
  have hm := map_sum (Polynomial.evalRingHom t)
    (fun i : Fin (n + 1) ↦ Polynomial.C ((b i) j) * symBernsteinPoly n i) Finset.univ
  simp only [Polynomial.coe_evalRingHom] at hm
  rw [hm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

/-- Each coordinate polynomial `bezierCoordPoly b j` has degree at most $n$. -/
lemma natDegree_bezierCoordPoly_le {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) : (bezierCoordPoly b j).natDegree ≤ n := by
  have hmem : bezierCoordPoly b j ∈ Polynomial.degreeLE ℝ n := by
    rw [bezierCoordPoly_def]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (symBernsteinPoly_mem_degreeLE n i)
  exact Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp hmem)

/-- Representation of `bezierCurve b t` as the planar point of evaluations of its two coordinate
polynomials. -/
theorem bezierCurve_eq_planarPoint_eval {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) :
    bezierCurve b t =
      planarPoint ((bezierCoordPoly b 0).eval t) ((bezierCoordPoly b 1).eval t) := by
  ext j
  fin_cases j <;> simp

private lemma contDiff_pow_real (m : ℕ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun t : ℝ ↦ t ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using contDiff_const
  | succ m ihm =>
    have h := contDiff_id.inner ℝ ihm (n := k)
    have heq : (fun t : ℝ ↦ ⟪id t, t ^ m⟫_ℝ) = fun t : ℝ ↦ t ^ (m + 1) := by
      funext t
      simp [pow_succ', mul_comm]
    rwa [heq] at h

private lemma contDiff_eval_real (p : ℝ[X]) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun t : ℝ ↦ p.eval t) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simpa only [Polynomial.eval_add] using hf.add hg
  | monomial m a =>
    have h := (contDiff_pow_real m k).const_smul a
    simpa only [Polynomial.eval_monomial, smul_eq_mul] using h

/-- Every planar Bézier curve is smooth ($C^k$ for every $k \in \mathbb{N}_\infty^\omega$). -/
@[fun_prop]
theorem contDiff_bezierCurve {n : ℕ} {k : WithTop ℕ∞}
    (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ k (bezierCurve b) := by
  rw [funext (bezierCurve_def b)]
  exact ContDiff.sum fun i _ ↦ (contDiff_eval_real (symBernsteinPoly n i) k).smul contDiff_const

/-- Every planar Bézier curve is everywhere differentiable on $\mathbb{R}$. -/
@[fun_prop]
theorem differentiable_bezierCurve {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    Differentiable ℝ (bezierCurve b) :=
  (contDiff_bezierCurve (k := 1) b).differentiable one_ne_zero

/-- Every planar Bézier curve is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_bezierCurve {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    Continuous (bezierCurve b) :=
  (contDiff_bezierCurve (k := 0) b).continuous

/-- Explicit expansion of a quadratic planar Bézier curve ($n = 2$) on $[-1, 1]$. -/
theorem bezierCurve_two_apply (b : Fin 3 → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    bezierCurve b t =
      ((1 - t) / 2) ^ 2 • b 0 +
        (2 * ((1 + t) / 2) * ((1 - t) / 2)) • b 1 +
        ((1 + t) / 2) ^ 2 • b 2 := by
  rw [bezierCurve_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, eval_symBernsteinPoly]
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  norm_num

/-- Explicit expansion of a cubic planar Bézier curve ($n = 3$) on $[-1, 1]$. -/
theorem bezierCurve_three_apply (b : Fin 4 → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    bezierCurve b t =
      ((1 - t) / 2) ^ 3 • b 0 +
        (3 * ((1 + t) / 2) * ((1 - t) / 2) ^ 2) • b 1 +
        (3 * ((1 + t) / 2) ^ 2 * ((1 - t) / 2)) • b 2 +
        ((1 + t) / 2) ^ 3 • b 3 := by
  rw [bezierCurve_def, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, eval_symBernsteinPoly]
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [hv3]
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  norm_num

/-- Explicit expansion of a quartic planar Bézier curve ($n = 4$) on $[-1, 1]$. -/
theorem bezierCurve_four_apply (b : Fin 5 → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    bezierCurve b t =
      ((1 - t) / 2) ^ 4 • b 0 +
        (4 * ((1 + t) / 2) * ((1 - t) / 2) ^ 3) • b 1 +
        (6 * ((1 + t) / 2) ^ 2 * ((1 - t) / 2) ^ 2) • b 2 +
        (4 * ((1 + t) / 2) ^ 3 * ((1 - t) / 2)) • b 3 +
        ((1 + t) / 2) ^ 4 • b 4 := by
  rw [bezierCurve_def, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, eval_symBernsteinPoly]
  have hv3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have hv4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  have hc2 : Nat.choose 4 2 = 6 := by decide
  rw [hv3, hv4, hc2]
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  norm_num

/-- Predicate asserting that $p : \mathbb{R} \to \mathbb{R}^2$ is a parametric planar polynomial
curve of degree at most $n$. -/
def IsPlanarPolyCurveDeg (n : ℕ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ px py : ℝ[X], px.natDegree ≤ n ∧ py.natDegree ≤ n ∧
    ∀ t : ℝ, p t = planarPoint (px.eval t) (py.eval t)

/-- Definitional unfolding of `Papers.arxiv_2401_09129.IsPlanarPolyCurveDeg`. -/
lemma isPlanarPolyCurveDeg_def (n : ℕ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsPlanarPolyCurveDeg n p =
      (∃ px py : ℝ[X], px.natDegree ≤ n ∧ py.natDegree ≤ n ∧
        ∀ t : ℝ, p t = planarPoint (px.eval t) (py.eval t)) := by
  rfl

/-- Equivalence characterization of `Papers.arxiv_2401_09129.IsPlanarPolyCurveDeg`. -/
@[grind =]
lemma isPlanarPolyCurveDeg_iff (n : ℕ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsPlanarPolyCurveDeg n p ↔
      ∃ px py : ℝ[X], px.natDegree ≤ n ∧ py.natDegree ≤ n ∧
        ∀ t : ℝ, p t = planarPoint (px.eval t) (py.eval t) := by
  rfl

/-- Every degree-$n$ planar Bézier curve is a parametric planar polynomial curve of degree at most
$n$. -/
theorem isPlanarPolyCurveDeg_bezierCurve {n : ℕ}
    (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    IsPlanarPolyCurveDeg n (bezierCurve b) :=
  ⟨bezierCoordPoly b 0, bezierCoordPoly b 1,
    natDegree_bezierCoordPoly_le b 0, natDegree_bezierCoordPoly_le b 1,
    bezierCurve_eq_planarPoint_eval b⟩

/-- Control points uniquely determine a planar Bézier curve: `bezierCurve` is injective. -/
theorem bezierCurve_injective {n : ℕ} : Function.Injective (@bezierCurve n) := by
  intro b₁ b₂ h
  have hpoly : ∀ j : Fin 2, bezierCoordPoly b₁ j = bezierCoordPoly b₂ j := fun j ↦
    Polynomial.funext fun t ↦ by
      have ht := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) (congrFun h t)
      simpa using ht
  funext i
  ext j
  have hj : ∑ k : Fin (n + 1), ((b₁ k) j - (b₂ k) j) • symBernsteinPoly n k = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, Polynomial.smul_eq_C_mul, ← bezierCoordPoly_def,
      hpoly j, sub_self]
  exact sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp (linearIndependent_symBernsteinPoly n) _ hj i)

/-- A planar curve $p : \mathbb{R} \to \mathbb{R}^2$ is a polynomial curve of degree at most $n$
if and only if it admits a unique representation `p = bezierCurve b` with control points
`b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)`. -/
theorem isPlanarPolyCurveDeg_iff_exists_unique_bezierCurve (n : ℕ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsPlanarPolyCurveDeg n p ↔
      ∃! b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2), p = bezierCurve b := by
  refine ⟨?_, fun ⟨b, hb, _⟩ ↦ hb ▸ isPlanarPolyCurveDeg_bezierCurve b⟩
  rintro ⟨px, py, hpx, hpy, hp⟩
  let px' : Polynomial.degreeLE ℝ n :=
    ⟨px, Polynomial.mem_degreeLE.mpr (Polynomial.natDegree_le_iff_degree_le.mp hpx)⟩
  let py' : Polynomial.degreeLE ℝ n :=
    ⟨py, Polynomial.mem_degreeLE.mpr (Polynomial.natDegree_le_iff_degree_le.mp hpy)⟩
  let cx := (symBernsteinBasis n).repr px'
  let cy := (symBernsteinBasis n).repr py'
  let b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) := fun i ↦ planarPoint (cx i) (cy i)
  have hpx_eq : bezierCoordPoly b 0 = px := by
    have hrepr := congrArg Subtype.val ((symBernsteinBasis n).sum_repr px')
    rw [Submodule.coe_sum] at hrepr
    simpa [bezierCoordPoly_def, b, ← Polynomial.smul_eq_C_mul] using hrepr
  have hpy_eq : bezierCoordPoly b 1 = py := by
    have hrepr := congrArg Subtype.val ((symBernsteinBasis n).sum_repr py')
    rw [Submodule.coe_sum] at hrepr
    simpa [bezierCoordPoly_def, b, ← Polynomial.smul_eq_C_mul] using hrepr
  have hpb : p = bezierCurve b := funext fun t ↦ by
    rw [hp t, bezierCurve_eq_planarPoint_eval, hpx_eq, hpy_eq]
  exact ⟨b, hpb, fun b' hb' ↦ bezierCurve_injective (hb'.symm.trans hpb)⟩

/-- Value of a planar Bézier curve at $t = -1$: $\mathbf{p}(-1) = \mathbf{b}_0$. -/
@[simp]
theorem bezierCurve_neg_one {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    bezierCurve b (-1) = b 0 := by
  rw [bezierCurve_def]
  refine (Finset.sum_eq_single 0 (fun i _ hi ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
  · have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    rw [eval_symBernsteinPoly_neg_one]
    simp only [hi0, ↓reduceIte, zero_smul]
  · rw [eval_symBernsteinPoly_neg_one]
    simp only [Fin.val_zero, ↓reduceIte, one_smul]

/-- Value of a planar Bézier curve at $t = 1$: $\mathbf{p}(1) = \mathbf{b}_n$. -/
@[simp]
theorem bezierCurve_one {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    bezierCurve b 1 = b (Fin.last n) := by
  rw [bezierCurve_def]
  refine (Finset.sum_eq_single (Fin.last n) (fun i _ hi ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
  · have hin : (i : ℕ) ≠ n := fun hn ↦ hi (Fin.ext hn)
    rw [eval_symBernsteinPoly_one]
    simp only [hin, ↓reduceIte, zero_smul]
  · rw [eval_symBernsteinPoly_one]
    simp only [Fin.val_last, ↓reduceIte, one_smul]

private lemma derivative_symBernsteinPoly_zero (m : ℕ) :
    Polynomial.derivative (symBernsteinPoly (m + 1) 0) =
      -Polynomial.C (((m + 1 : ℕ) : ℝ) / 2) * symBernsteinPoly m 0 := by
  have hd : Polynomial.derivative (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)) =
      Polynomial.C (1 / 2 : ℝ) := by
    simp
  rw [symBernsteinPoly_def, Polynomial.derivative_comp, hd,
    bernsteinPolynomial.derivative_zero ℝ (m + 1), Nat.add_sub_cancel]
  refine Polynomial.funext fun t ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_natCast, symBernsteinPoly_def]
  push_cast
  ring

private lemma derivative_symBernsteinPoly_succ (m ν : ℕ) :
    Polynomial.derivative (symBernsteinPoly (m + 1) (ν + 1)) =
      Polynomial.C (((m + 1 : ℕ) : ℝ) / 2) *
        (symBernsteinPoly m ν - symBernsteinPoly m (ν + 1)) := by
  have hd : Polynomial.derivative (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)) =
      Polynomial.C (1 / 2 : ℝ) := by
    simp
  rw [symBernsteinPoly_def, Polynomial.derivative_comp, hd,
    bernsteinPolynomial.derivative_succ_aux ℝ m ν]
  refine Polynomial.funext fun t ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_natCast, Polynomial.eval_C, Polynomial.eval_comp, symBernsteinPoly_def]
  push_cast
  ring

private lemma finset_sum_coord_apply {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, (f i) k := by
  change (WithLp.ofLp (∑ i ∈ s, f i)) k = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

/-- Forward-difference derivative formula (`HasDerivAt`) for a planar Bézier curve of degree
$m + 1$ at arbitrary $t \in \mathbb{R}$. -/
theorem hasDerivAt_bezierCurve_succ {m : ℕ}
    (b : Fin (m + 2) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (bezierCurve b)
      ((((m + 1 : ℕ) : ℝ) / 2) •
        bezierCurve (fun j : Fin (m + 1) ↦ b j.succ - b j.castSucc) t) t := by
  have hsum : HasDerivAt (bezierCurve b)
      (∑ i : Fin (m + 2),
        (Polynomial.derivative (symBernsteinPoly (m + 1) i)).eval t • b i) t := by
    rw [funext (bezierCurve_def b)]
    exact HasDerivAt.fun_sum fun (i : Fin (m + 2)) _ ↦
      ((symBernsteinPoly (m + 1) i).hasDerivAt t).smul_const (b i)
  refine hsum.congr_deriv ?_
  let c : ℝ := ((m + 1 : ℕ) : ℝ) / 2
  rw [Fin.sum_univ_succ, Fin.val_zero, derivative_symBernsteinPoly_zero]
  simp only [Fin.val_succ, derivative_symBernsteinPoly_succ, Polynomial.eval_neg,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
  have htel : ∑ i : Fin (m + 2), (symBernsteinPoly m i).eval t • b i =
      ∑ j : Fin (m + 1), (symBernsteinPoly m j).eval t • b j.castSucc := by
    rw [Fin.sum_univ_castSucc, Fin.val_last,
      symBernsteinPoly_eq_zero_of_lt (Nat.lt_succ_self m), Polynomial.eval_zero, zero_smul,
      add_zero]
    simp only [Fin.val_castSucc]
  have htel' : (symBernsteinPoly m 0).eval t • b 0 +
      ∑ j : Fin (m + 1), (symBernsteinPoly m (j + 1)).eval t • b j.succ =
      ∑ j : Fin (m + 1), (symBernsteinPoly m j).eval t • b j.castSucc := by
    rw [← htel]
    exact (Fin.sum_univ_succ (fun i : Fin (m + 2) ↦ (symBernsteinPoly m i).eval t • b i)).symm
  rw [bezierCurve_def, Finset.smul_sum]
  ext k
  have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) htel'
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, finset_sum_coord_apply,
    smul_eq_mul] at hk ⊢
  have hsplit : ∑ x : Fin (m + 1),
      c * ((symBernsteinPoly m x).eval t - (symBernsteinPoly m (x + 1)).eval t) * (b x.succ) k =
      c * ∑ x : Fin (m + 1), (symBernsteinPoly m x).eval t * (b x.succ) k -
        c * ∑ x : Fin (m + 1), (symBernsteinPoly m (x + 1)).eval t * (b x.succ) k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hrhs : ∑ x : Fin (m + 1),
      c * ((symBernsteinPoly m x).eval t * ((b x.succ) k - (b x.castSucc) k)) =
      c * ∑ x : Fin (m + 1), (symBernsteinPoly m x).eval t * (b x.succ) k -
        c * ∑ x : Fin (m + 1), (symBernsteinPoly m x).eval t * (b x.castSucc) k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsplit, hrhs, ← hk]
  ring

/-- Forward-difference derivative formula (`deriv`) for a planar Bézier curve of degree $m + 1$. -/
theorem deriv_bezierCurve_succ {m : ℕ}
    (b : Fin (m + 2) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (bezierCurve b) t =
      (((m + 1 : ℕ) : ℝ) / 2) •
        bezierCurve (fun j : Fin (m + 1) ↦ b j.succ - b j.castSucc) t :=
  (hasDerivAt_bezierCurve_succ b t).deriv

/-- First derivative of a planar Bézier curve of degree $n \ge 1$ at $t = -1$:
$\mathbf{p}'(-1) = \frac{n}{2}(\mathbf{b}_1 - \mathbf{b}_0)$. -/
theorem deriv_bezierCurve_neg_one {n : ℕ} (hn : 1 ≤ n)
    (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    deriv (bezierCurve b) (-1) =
      ((n : ℝ) / 2) • (b ⟨1, Nat.lt_succ_of_le hn⟩ - b 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [deriv_bezierCurve_succ, bezierCurve_neg_one]
  rfl

/-- First derivative of a planar Bézier curve of degree $n \ge 1$ at $t = 1$:
$\mathbf{p}'(1) = \frac{n}{2}(\mathbf{b}_n - \mathbf{b}_{n-1})$. -/
theorem deriv_bezierCurve_one {n : ℕ} (hn : 1 ≤ n)
    (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    deriv (bezierCurve b) 1 =
      ((n : ℝ) / 2) • (b (Fin.last n) - b ⟨n - 1, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [deriv_bezierCurve_succ, bezierCurve_one]
  rfl

/-- Second derivative of a planar Bézier curve of degree $n \ge 2$ at $t = -1$:
$\mathbf{p}''(-1) = \frac{n(n-1)}{4}(\mathbf{b}_2 - 2\mathbf{b}_1 + \mathbf{b}_0)$. -/
theorem deriv_two_bezierCurve_neg_one {n : ℕ} (hn : 2 ≤ n)
    (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    deriv (deriv (bezierCurve b)) (-1) =
      ((n : ℝ) * ((n : ℝ) - 1) / 4) •
        (b ⟨2, Nat.lt_succ_of_le hn⟩ - (2 : ℝ) • b ⟨1, by omega⟩ + b 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hd1 : deriv (bezierCurve b) =
      (((m + 2 : ℕ) : ℝ) / 2) •
        bezierCurve (fun j : Fin (m + 2) ↦ b j.succ - b j.castSucc) :=
    funext (deriv_bezierCurve_succ b)
  have hd2 := ((hasDerivAt_bezierCurve_succ
      (fun j : Fin (m + 2) ↦ b j.succ - b j.castSucc) (-1)).const_smul
      (((m + 2 : ℕ) : ℝ) / 2)).deriv
  rw [hd1, hd2, bezierCurve_neg_one, smul_smul]
  have hsc : (((m + 2 : ℕ) : ℝ) / 2) * (((m + 1 : ℕ) : ℝ) / 2) =
      ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 4 := by
    push_cast
    ring
  rw [hsc]
  congr 1
  ext k
  change (b ⟨2, _⟩ - b ⟨1, _⟩ - (b ⟨1, _⟩ - b 0)) k = _
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Second derivative of a planar Bézier curve of degree $n \ge 2$ at $t = 1$:
$\mathbf{p}''(1) = \frac{n(n-1)}{4}(\mathbf{b}_n - 2\mathbf{b}_{n-1} + \mathbf{b}_{n-2})$. -/
theorem deriv_two_bezierCurve_one {n : ℕ} (hn : 2 ≤ n)
    (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    deriv (deriv (bezierCurve b)) 1 =
      ((n : ℝ) * ((n : ℝ) - 1) / 4) •
        (b (Fin.last n) - (2 : ℝ) • b ⟨n - 1, by omega⟩ + b ⟨n - 2, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hd1 : deriv (bezierCurve b) =
      (((m + 2 : ℕ) : ℝ) / 2) •
        bezierCurve (fun j : Fin (m + 2) ↦ b j.succ - b j.castSucc) :=
    funext (deriv_bezierCurve_succ b)
  have hd2 := ((hasDerivAt_bezierCurve_succ
      (fun j : Fin (m + 2) ↦ b j.succ - b j.castSucc) 1).const_smul
      (((m + 2 : ℕ) : ℝ) / 2)).deriv
  rw [hd1, hd2, bezierCurve_one, smul_smul]
  have hsc : (((m + 2 : ℕ) : ℝ) / 2) * (((m + 1 : ℕ) : ℝ) / 2) =
      ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 4 := by
    push_cast
    ring
  rw [hsc]
  congr 1
  have h1 : (Fin.last (m + 1)).succ = Fin.last (m + 2) := rfl
  have h2 : (Fin.last (m + 1)).castSucc = (⟨m + 2 - 1, by omega⟩ : Fin (m + 3)) := by
    ext; simp
  have h3 : (Fin.castSucc (Fin.last m)).succ = (⟨m + 2 - 1, by omega⟩ : Fin (m + 3)) := by
    ext; simp
  have h4 : (Fin.castSucc (Fin.last m)).castSucc = (⟨m + 2 - 2, by omega⟩ : Fin (m + 3)) := by
    ext; simp
  ext k
  change (b (Fin.last (m + 1)).succ - b (Fin.last (m + 1)).castSucc -
    (b (Fin.castSucc (Fin.last m)).succ - b (Fin.castSucc (Fin.last m)).castSucc)) k = _
  rw [h1, h2, h3, h4]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- First derivative of a quadratic planar Bézier curve ($n = 2$) at $t = -1$. -/
theorem deriv_bezierCurve_two_neg_one (b : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    deriv (bezierCurve b) (-1) = b 1 - b 0 := by
  rw [deriv_bezierCurve_neg_one (by decide)]
  norm_num

/-- First derivative of a quadratic planar Bézier curve ($n = 2$) at $t = 1$. -/
theorem deriv_bezierCurve_two_one (b : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    deriv (bezierCurve b) 1 = b 2 - b 1 := by
  rw [deriv_bezierCurve_one (by decide)]
  norm_num

/-- Second derivative of a quadratic planar Bézier curve ($n = 2$) at $t = -1$. -/
theorem deriv_two_bezierCurve_two_neg_one (b : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    deriv (deriv (bezierCurve b)) (-1) = ((1 : ℝ) / 2) • (b 2 - (2 : ℝ) • b 1 + b 0) := by
  rw [deriv_two_bezierCurve_neg_one (by decide)]
  norm_num

/-- Second derivative of a quadratic planar Bézier curve ($n = 2$) at $t = 1$. -/
theorem deriv_two_bezierCurve_two_one (b : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    deriv (deriv (bezierCurve b)) 1 = ((1 : ℝ) / 2) • (b 2 - (2 : ℝ) • b 1 + b 0) := by
  rw [deriv_two_bezierCurve_one (by decide)]
  norm_num

/-- First derivative of a cubic planar Bézier curve ($n = 3$) at $t = -1$. -/
theorem deriv_bezierCurve_three_neg_one (b : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    deriv (bezierCurve b) (-1) = ((3 : ℝ) / 2) • (b 1 - b 0) := by
  rw [deriv_bezierCurve_neg_one (by decide)]
  norm_num

/-- First derivative of a cubic planar Bézier curve ($n = 3$) at $t = 1$. -/
theorem deriv_bezierCurve_three_one (b : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    deriv (bezierCurve b) 1 = ((3 : ℝ) / 2) • (b 3 - b 2) := by
  rw [deriv_bezierCurve_one (by decide)]
  norm_num

/-- Second derivative of a cubic planar Bézier curve ($n = 3$) at $t = -1$. -/
theorem deriv_two_bezierCurve_three_neg_one (b : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    deriv (deriv (bezierCurve b)) (-1) = ((3 : ℝ) / 2) • (b 2 - (2 : ℝ) • b 1 + b 0) := by
  rw [deriv_two_bezierCurve_neg_one (by decide)]
  norm_num

/-- Second derivative of a cubic planar Bézier curve ($n = 3$) at $t = 1$. -/
theorem deriv_two_bezierCurve_three_one (b : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    deriv (deriv (bezierCurve b)) 1 = ((3 : ℝ) / 2) • (b 3 - (2 : ℝ) • b 2 + b 1) := by
  rw [deriv_two_bezierCurve_one (by decide)]
  norm_num

/-- First derivative of a quartic planar Bézier curve ($n = 4$) at $t = -1$. -/
theorem deriv_bezierCurve_four_neg_one (b : Fin 5 → EuclideanSpace ℝ (Fin 2)) :
    deriv (bezierCurve b) (-1) = (2 : ℝ) • (b 1 - b 0) := by
  rw [deriv_bezierCurve_neg_one (by decide)]
  norm_num

/-- First derivative of a quartic planar Bézier curve ($n = 4$) at $t = 1$. -/
theorem deriv_bezierCurve_four_one (b : Fin 5 → EuclideanSpace ℝ (Fin 2)) :
    deriv (bezierCurve b) 1 = (2 : ℝ) • (b 4 - b 3) := by
  rw [deriv_bezierCurve_one (by decide)]
  norm_num

/-- Second derivative of a quartic planar Bézier curve ($n = 4$) at $t = -1$. -/
theorem deriv_two_bezierCurve_four_neg_one (b : Fin 5 → EuclideanSpace ℝ (Fin 2)) :
    deriv (deriv (bezierCurve b)) (-1) = (3 : ℝ) • (b 2 - (2 : ℝ) • b 1 + b 0) := by
  rw [deriv_two_bezierCurve_neg_one (by decide)]
  norm_num

/-- Second derivative of a quartic planar Bézier curve ($n = 4$) at $t = 1$. -/
theorem deriv_two_bezierCurve_four_one (b : Fin 5 → EuclideanSpace ℝ (Fin 2)) :
    deriv (deriv (bezierCurve b)) 1 = (3 : ℝ) • (b 4 - (2 : ℝ) • b 3 + b 2) := by
  rw [deriv_two_bezierCurve_one (by decide)]
  norm_num

/-- Reversing parameter orientation $t \mapsto -t$ reverses the control-point sequence of a planar
Bézier curve. -/
theorem bezierCurve_neg {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    bezierCurve b (-t) = bezierCurve (fun i ↦ b (Fin.rev i)) t := by
  rw [bezierCurve_def, bezierCurve_def]
  simp_rw [eval_symBernsteinPoly_neg]
  exact (Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.revPerm_apply, Fin.rev_rev]).trans
    (Equiv.sum_comp Fin.revPerm
      (fun i : Fin (n + 1) ↦ (symBernsteinPoly n i).eval t • b (Fin.rev i)))

/-- Predicate asserting that a planar curve $p : \mathbb{R} \to \mathbb{R}^2$ is symmetric across
the abscissa ($x$-axis) on $[-1, 1]$: $p(-t) = (p_x(t), -p_y(t))$ for all $t \in [-1, 1]$. -/
def IsAbscissaSymmetric (p : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ Icc (-1 : ℝ) 1, p (-t) = planarPoint ((p t) 0) (-(p t) 1)

/-- Definitional unfolding of `Papers.arxiv_2401_09129.IsAbscissaSymmetric`. -/
lemma isAbscissaSymmetric_def (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsAbscissaSymmetric p =
      (∀ t ∈ Icc (-1 : ℝ) 1, p (-t) = planarPoint ((p t) 0) (-(p t) 1)) := by
  rfl

/-- Coordinatewise characterization of `Papers.arxiv_2401_09129.IsAbscissaSymmetric`. -/
@[grind =]
lemma isAbscissaSymmetric_iff (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsAbscissaSymmetric p ↔
      ∀ t ∈ Icc (-1 : ℝ) 1, (p (-t)) 0 = (p t) 0 ∧ (p (-t)) 1 = -(p t) 1 := by
  rw [isAbscissaSymmetric_def]
  refine forall₂_congr fun t _ ↦ ?_
  rw [← planarPoint_eta (p (-t)), planarPoint_ext_iff]
  simp

/-- A planar Bézier curve $\mathbf{p} = \sum_{i=0}^n B_i^n \mathbf{b}_i$ is symmetric across the
abscissa on $[-1, 1]$ if and only if its control points satisfy
$\mathbf{b}_{n-i} = (b_{i,x}, -b_{i,y})$ for every $i \in \{0, \ldots, n\}$. -/
theorem isAbscissaSymmetric_bezierCurve_iff {n : ℕ}
    (b : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    IsAbscissaSymmetric (bezierCurve b) ↔
      ∀ i : Fin (n + 1), b (Fin.rev i) = planarPoint ((b i) 0) (-(b i) 1) := by
  let bRefl : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ planarPoint ((b i) 0) (-(b i) 1)
  have hrefl_eval : ∀ t : ℝ,
      planarPoint ((bezierCurve b t) 0) (-(bezierCurve b t) 1) = bezierCurve bRefl t := by
    intro t
    ext j
    fin_cases j
    · simp [bRefl]
    · simp [bRefl, ← Finset.sum_neg_distrib]
  refine ⟨fun hsym ↦ ?_, fun hctrl t _ ↦ ?_⟩
  · have heq_on : ∀ t ∈ Icc (-1 : ℝ) 1,
        bezierCurve (fun i ↦ b (Fin.rev i)) t = bezierCurve bRefl t := by
      intro t ht
      rw [← bezierCurve_neg, hsym t ht, hrefl_eval]
    have hcurve_eq : bezierCurve (fun i ↦ b (Fin.rev i)) = bezierCurve bRefl := by
      funext t
      ext j
      have hpoly_eq : bezierCoordPoly (fun i ↦ b (Fin.rev i)) j = bezierCoordPoly bRefl j := by
        refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
        refine (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun s hs ↦ ?_
        have hsj := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) (heq_on s hs)
        simpa using hsj
      simpa using congrArg (fun q : ℝ[X] ↦ q.eval t) hpoly_eq
    exact congrFun (bezierCurve_injective hcurve_eq)
  · rw [bezierCurve_neg, hrefl_eval]
    congr 1
    exact funext hctrl

end BezierCurve

end Papers.arxiv_2401_09129
