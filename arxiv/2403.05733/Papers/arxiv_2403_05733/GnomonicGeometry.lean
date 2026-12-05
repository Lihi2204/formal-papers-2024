module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, "Numerical cubature and
   hyperinterpolation over Spherical Polygons", arXiv:2403.05733,
   https://arxiv.org/abs/2403.05733. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.Girard
public import TauCeti.Analysis.InnerProductSpace.Sphere.Stereographic

import PaperLib.Geometry.Sphere.Triangle

/-!
# Gnomonic Projection, Tangent Plane Chart, and Spherical Triangle Lifts

Formalization of the gnomonic projection and planar-to-spherical triangle lift foundations from
Section 2 of Alvise Sommariva's preprint *Numerical cubature and hyperinterpolation over Spherical
Polygons* (`arXiv:2403.05733`):

1. **Gnomonic projection and tangent plane equivalence**: for a unit pole `u : S²`, the tangent
   affine plane `tangentPlane u.1 = {y | ⟪y, u.1⟫ = 1}`, the gnomonic projection
   `gnomonicProj u : openHemisphere u.1 → tangentPlane u.1` (`x ↦ ⟪x, u⟫⁻¹ • x`) and its inverse
   `gnomonicInv u` (`y ↦ ‖y‖⁻¹ • y`), bundled homeomorphisms `gnomonicHomeomorph`,
   `gnomonicPlaneHomeomorph`, and `gnomonicComplexHomeomorph` (via an isometric identification
   `ℂ ≃ₗᵢ[ℝ] (ℝ ∙ u.1)ᗮ`), and the correspondence between great-circle sections and affine
   hyperplane sections.
2. **Planar-to-spherical triangle lift**: characterization of the inverse gnomonic lift of the
   planar convex hull `convexHull ℝ {gnomonicProj u a, gnomonicProj u b, gnomonicProj u c}` as the
   normalized nonnegative conical span of `{a, b, c}`, and identification of its interior (and
   strictly positive conical span) with `InnerProductGeometry.sphericalTriangle a b c`.

## Main declarations

* `Papers.arxiv_2403_05733.tangentPlane`, `Papers.arxiv_2403_05733.gnomonicProj`,
  `Papers.arxiv_2403_05733.gnomonicInv`, `Papers.arxiv_2403_05733.gnomonicHomeomorph`,
  `Papers.arxiv_2403_05733.tangentPlaneIsometryEquivOrth`,
  `Papers.arxiv_2403_05733.gnomonicPlaneHomeomorph`,
  `Papers.arxiv_2403_05733.gnomonicProj_image_greatCircle`,
  `Papers.arxiv_2403_05733.E3`, `Papers.arxiv_2403_05733.complexLinearIsometryOrth`,
  `Papers.arxiv_2403_05733.complexToTangentPlane`,
  `Papers.arxiv_2403_05733.gnomonicComplexHomeomorph`.
* `Papers.arxiv_2403_05733.gnomonicLiftSet`,
  `Papers.arxiv_2403_05733.gnomonicLiftSet_convexHull_three`,
  `Papers.arxiv_2403_05733.sphericalTriangle_eq_posCone`,
  `Papers.arxiv_2403_05733.sphericalTriangle_subset_gnomonicLiftSet_convexHull_three`,
  `Papers.arxiv_2403_05733.interior_gnomonicLiftSet_convexHull_three`.

## Source correspondence

* `sphpoly.tex` (`Section 2`, Numerical cubature on spherical
  polygons): great circles, gnomonic projection onto the tangent plane, and spherical triangle
  lifts.
* Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Papers.arxiv_2403_05733

/-! ### Section 1: Gnomonic Projection and Tangent Plane Equivalence -/

section GnomonicProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine tangent plane `{y | ⟪y, u⟫ = 1}` to the unit sphere at a vector `u`. -/
def tangentPlane (u : E) : Set E :=
  {y | ⟪y, u⟫ = 1}

/-- Definitional unfolding of `tangentPlane`. -/
theorem tangentPlane_def (u : E) : tangentPlane u = {y : E | ⟪y, u⟫ = 1} := rfl

/-- Membership criterion for `tangentPlane u`. -/
@[simp, grind =]
theorem mem_tangentPlane_iff {u y : E} : y ∈ tangentPlane u ↔ ⟪y, u⟫ = 1 := Iff.rfl

/-- Every tangent plane `tangentPlane u` is convex. -/
theorem convex_tangentPlane (u : E) : Convex ℝ (tangentPlane u) := by
  intro x hx y hy a b _ _ hab
  simp only [mem_tangentPlane_iff] at hx hy ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy, mul_one, mul_one, hab]

/-- Every tangent plane `tangentPlane u` is closed in `E`. -/
theorem isClosed_tangentPlane (u : E) : IsClosed (tangentPlane u) :=
  isClosed_eq (by fun_prop) continuous_const

/-- A unit vector `u` lies in its own tangent plane `tangentPlane u`. -/
theorem self_mem_tangentPlane (u : sphere (0 : E) 1) : (u : E) ∈ tangentPlane (u : E) := by
  simp only [mem_tangentPlane_iff, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]

/-- Every point `y` on the tangent plane at a unit vector `u` satisfies `1 ≤ ‖y‖`. -/
theorem one_le_norm_of_mem_tangentPlane {u : sphere (0 : E) 1} {y : E}
    (hy : y ∈ tangentPlane (u : E)) : 1 ≤ ‖y‖ := by
  have h1 : (1 : ℝ) = |⟪y, (u : E)⟫| := by
    rw [mem_tangentPlane_iff.mp hy, abs_one]
  have hcs := abs_real_inner_le_norm y (u : E)
  rw [norm_eq_of_mem_sphere u, mul_one] at hcs
  linarith

/-- Every point `y` on the tangent plane at a unit vector `u` has strictly positive norm. -/
theorem norm_pos_of_mem_tangentPlane {u : sphere (0 : E) 1} {y : E}
    (hy : y ∈ tangentPlane (u : E)) : 0 < ‖y‖ :=
  lt_of_lt_of_le zero_lt_one (one_le_norm_of_mem_tangentPlane hy)

/-- Every point `y` on the tangent plane at a unit vector `u` is nonzero. -/
theorem ne_zero_of_mem_tangentPlane {u : sphere (0 : E) 1} {y : E}
    (hy : y ∈ tangentPlane (u : E)) : y ≠ 0 :=
  norm_pos_iff.mp (norm_pos_of_mem_tangentPlane hy)

/-- The gnomonic projection `x ↦ ⟪x, u⟫⁻¹ • x` from the open hemisphere `Metric.openHemisphere u`
onto the tangent affine plane `tangentPlane u`. -/
def gnomonicProj (u : sphere (0 : E) 1) (x : openHemisphere (u : E)) :
    tangentPlane (u : E) :=
  ⟨(⟪(x.1 : E), (u : E)⟫)⁻¹ • (x.1 : E), by
    rw [mem_tangentPlane_iff, real_inner_smul_left,
      inv_mul_cancel₀ (mem_openHemisphere.mp x.2).ne']⟩

/-- Definitional unfolding of `gnomonicProj`. -/
theorem gnomonicProj_def (u : sphere (0 : E) 1) (x : openHemisphere (u : E)) :
    (gnomonicProj u x : E) = (⟪(x.1 : E), (u : E)⟫)⁻¹ • (x.1 : E) := rfl

/-- Ambient vector formula for `gnomonicProj`. -/
@[simp, grind =]
theorem coe_gnomonicProj_apply (u : sphere (0 : E) 1) (x : openHemisphere (u : E)) :
    ((gnomonicProj u x : tangentPlane (u : E)) : E) =
      (⟪(x.1 : E), (u : E)⟫)⁻¹ • (x.1 : E) := rfl

/-- Continuity of `gnomonicProj`. -/
@[fun_prop]
theorem continuous_gnomonicProj (u : sphere (0 : E) 1) : Continuous (gnomonicProj u) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.smul (Continuous.inv₀ ?_ fun x ↦ (mem_openHemisphere.mp x.2).ne') ?_
  · exact (continuous_subtype_val.comp continuous_subtype_val).inner continuous_const
  · exact continuous_subtype_val.comp continuous_subtype_val

/-- The inverse gnomonic projection `y ↦ ‖y‖⁻¹ • y` from `tangentPlane u` onto the open
hemisphere `Metric.openHemisphere u`. -/
def gnomonicInv (u : sphere (0 : E) 1) (y : tangentPlane (u : E)) :
    openHemisphere (u : E) :=
  ⟨⟨‖(y : E)‖⁻¹ • (y : E), by
    have hy_pos : 0 < ‖(y : E)‖ := norm_pos_of_mem_tangentPlane y.2
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
      inv_mul_cancel₀ hy_pos.ne']⟩, by
    have hy_pos : 0 < ‖(y : E)‖ := norm_pos_of_mem_tangentPlane y.2
    rw [mem_openHemisphere, real_inner_smul_left, mem_tangentPlane_iff.mp y.2, mul_one]
    exact inv_pos.mpr hy_pos⟩

/-- Definitional unfolding of `gnomonicInv`. -/
theorem gnomonicInv_def (u : sphere (0 : E) 1) (y : tangentPlane (u : E)) :
    ((gnomonicInv u y : sphere (0 : E) 1) : E) = ‖(y : E)‖⁻¹ • (y : E) := rfl

/-- Ambient vector formula for `gnomonicInv`. -/
@[simp, grind =]
theorem coe_coe_gnomonicInv_apply (u : sphere (0 : E) 1) (y : tangentPlane (u : E)) :
    ((gnomonicInv u y : sphere (0 : E) 1) : E) = ‖(y : E)‖⁻¹ • (y : E) := rfl

/-- Continuity of `gnomonicInv`. -/
@[fun_prop]
theorem continuous_gnomonicInv (u : sphere (0 : E) 1) : Continuous (gnomonicInv u) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine Continuous.smul (Continuous.inv₀ (continuous_norm.comp continuous_subtype_val)
    fun y ↦ (norm_pos_of_mem_tangentPlane y.2).ne') continuous_subtype_val

/-- `gnomonicInv u` is a left inverse to `gnomonicProj u`. -/
@[simp]
theorem gnomonicInv_gnomonicProj (u : sphere (0 : E) 1) (x : openHemisphere (u : E)) :
    gnomonicInv u (gnomonicProj u x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  have hx : 0 < ⟪(x.1 : E), (u : E)⟫ := mem_openHemisphere.mp x.2
  have hnorm : ‖((gnomonicProj u x : tangentPlane (u : E)) : E)‖ = (⟪(x.1 : E), (u : E)⟫)⁻¹ := by
    rw [coe_gnomonicProj_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le),
      norm_eq_of_mem_sphere x.1, mul_one]
  change ‖((gnomonicProj u x : tangentPlane (u : E)) : E)‖⁻¹ •
      ((gnomonicProj u x : tangentPlane (u : E)) : E) = (x.1 : E)
  rw [hnorm, coe_gnomonicProj_apply, inv_inv, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

/-- `gnomonicInv u` is a right inverse to `gnomonicProj u`. -/
@[simp]
theorem gnomonicProj_gnomonicInv (u : sphere (0 : E) 1) (y : tangentPlane (u : E)) :
    gnomonicProj u (gnomonicInv u y) = y := by
  apply Subtype.ext
  have hy_pos : 0 < ‖(y : E)‖ := norm_pos_of_mem_tangentPlane y.2
  have hinner : ⟪((gnomonicInv u y : sphere (0 : E) 1) : E), (u : E)⟫ = ‖(y : E)‖⁻¹ := by
    rw [coe_coe_gnomonicInv_apply, real_inner_smul_left, mem_tangentPlane_iff.mp y.2, mul_one]
  change (⟪((gnomonicInv u y : sphere (0 : E) 1) : E), (u : E)⟫)⁻¹ •
      ((gnomonicInv u y : sphere (0 : E) 1) : E) = (y : E)
  rw [hinner, coe_coe_gnomonicInv_apply, inv_inv, smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]

/-- The gnomonic projection homeomorphism `Metric.openHemisphere u ≃ₜ tangentPlane u`. -/
def gnomonicHomeomorph (u : sphere (0 : E) 1) :
    openHemisphere (u : E) ≃ₜ tangentPlane (u : E) where
  toFun := gnomonicProj u
  invFun := gnomonicInv u
  left_inv := gnomonicInv_gnomonicProj u
  right_inv := gnomonicProj_gnomonicInv u
  continuous_toFun := continuous_gnomonicProj u
  continuous_invFun := continuous_gnomonicInv u

/-- Definitional unfolding of `gnomonicHomeomorph`. -/
theorem gnomonicHomeomorph_def (u : sphere (0 : E) 1) :
    (gnomonicHomeomorph u : openHemisphere (u : E) → tangentPlane (u : E)) = gnomonicProj u := rfl

/-- Forward application of `gnomonicHomeomorph`. -/
@[simp, grind =]
theorem gnomonicHomeomorph_apply (u : sphere (0 : E) 1) (x : openHemisphere (u : E)) :
    gnomonicHomeomorph u x = gnomonicProj u x := rfl

/-- Inverse application of `gnomonicHomeomorph`. -/
@[simp, grind =]
theorem gnomonicHomeomorph_symm_apply (u : sphere (0 : E) 1) (y : tangentPlane (u : E)) :
    (gnomonicHomeomorph u).symm y = gnomonicInv u y := rfl

/-- Ambient vector formula for `gnomonicHomeomorph`. -/
@[simp, grind =]
theorem coe_gnomonicHomeomorph_apply (u : sphere (0 : E) 1) (x : openHemisphere (u : E)) :
    ((gnomonicHomeomorph u x : tangentPlane (u : E)) : E) =
      (⟪(x.1 : E), (u : E)⟫)⁻¹ • (x.1 : E) := rfl

/-- Ambient vector formula for `(gnomonicHomeomorph u).symm`. -/
@[simp, grind =]
theorem coe_gnomonicHomeomorph_symm_apply (u : sphere (0 : E) 1) (y : tangentPlane (u : E)) :
    (((gnomonicHomeomorph u).symm y : sphere (0 : E) 1) : E) = ‖(y : E)‖⁻¹ • (y : E) := rfl

/-- Translation isometric equivalence `tangentPlane u ≃ᵢ (ℝ ∙ u)ᗮ` sending `y ↦ y - u`. -/
def tangentPlaneIsometryEquivOrth (u : sphere (0 : E) 1) :
    tangentPlane (u : E) ≃ᵢ (ℝ ∙ (u : E))ᗮ where
  toEquiv :=
    { toFun := fun y ↦ ⟨(y : E) - (u : E), by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
          mem_tangentPlane_iff.mp y.2, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
          one_pow, sub_self]⟩
      invFun := fun w ↦ ⟨(w : E) + (u : E), by
        rw [mem_tangentPlane_iff, inner_add_left,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere u, one_pow, zero_add]⟩
      left_inv := fun y ↦ Subtype.ext (by simp)
      right_inv := fun w ↦ Subtype.ext (by simp) }
  isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    change dist ((y₁ : E) - (u : E)) ((y₂ : E) - (u : E)) = dist (y₁ : E) (y₂ : E)
    simp [dist_eq_norm]

/-- Definitional unfolding of `tangentPlaneIsometryEquivOrth`. -/
theorem tangentPlaneIsometryEquivOrth_def (u : sphere (0 : E) 1) (y : tangentPlane (u : E)) :
    ((tangentPlaneIsometryEquivOrth u y : (ℝ ∙ (u : E))ᗮ) : E) = (y : E) - (u : E) := rfl

/-- Ambient vector formula for `tangentPlaneIsometryEquivOrth`. -/
@[simp, grind =]
theorem coe_tangentPlaneIsometryEquivOrth_apply (u : sphere (0 : E) 1)
    (y : tangentPlane (u : E)) :
    ((tangentPlaneIsometryEquivOrth u y : (ℝ ∙ (u : E))ᗮ) : E) = (y : E) - (u : E) := rfl

/-- Ambient vector formula for `(tangentPlaneIsometryEquivOrth u).symm`. -/
@[simp, grind =]
theorem coe_tangentPlaneIsometryEquivOrth_symm_apply (u : sphere (0 : E) 1)
    (w : (ℝ ∙ (u : E))ᗮ) :
    (((tangentPlaneIsometryEquivOrth u).symm w : tangentPlane (u : E)) : E) =
      (w : E) + (u : E) := rfl

/-- The gnomonic projection homeomorphism `Metric.openHemisphere u ≃ₜ (ℝ ∙ u)ᗮ`. -/
def gnomonicPlaneHomeomorph (u : sphere (0 : E) 1) :
    openHemisphere (u : E) ≃ₜ (ℝ ∙ (u : E))ᗮ :=
  (gnomonicHomeomorph u).trans (tangentPlaneIsometryEquivOrth u).toHomeomorph

/-- Definitional unfolding of `gnomonicPlaneHomeomorph`. -/
theorem gnomonicPlaneHomeomorph_def (u : sphere (0 : E) 1) :
    gnomonicPlaneHomeomorph u =
      (gnomonicHomeomorph u).trans (tangentPlaneIsometryEquivOrth u).toHomeomorph := rfl

/-- Ambient vector formula for `gnomonicPlaneHomeomorph`. -/
@[simp, grind =]
theorem coe_gnomonicPlaneHomeomorph_apply (u : sphere (0 : E) 1) (x : openHemisphere (u : E)) :
    ((gnomonicPlaneHomeomorph u x : (ℝ ∙ (u : E))ᗮ) : E) =
      (⟪(x.1 : E), (u : E)⟫)⁻¹ • (x.1 : E) - (u : E) := rfl

/-- Ambient vector formula for `(gnomonicPlaneHomeomorph u).symm`. -/
@[simp, grind =]
theorem coe_gnomonicPlaneHomeomorph_symm_apply (u : sphere (0 : E) 1)
    (w : (ℝ ∙ (u : E))ᗮ) :
    (((gnomonicPlaneHomeomorph u).symm w : sphere (0 : E) 1) : E) =
      ‖(w : E) + (u : E)‖⁻¹ • ((w : E) + (u : E)) := rfl

/-- Gnomonic projection preserves orthogonality to any normal vector `n`. -/
theorem inner_gnomonicProj_eq_zero_iff (u : sphere (0 : E) 1) (n : E)
    (x : openHemisphere (u : E)) :
    ⟪((gnomonicProj u x : tangentPlane (u : E)) : E), n⟫ = 0 ↔ ⟪(x.1 : E), n⟫ = 0 := by
  rw [coe_gnomonicProj_apply, real_inner_smul_left, mul_eq_zero]
  exact or_iff_right (inv_ne_zero (mem_openHemisphere.mp x.2).ne')

/-- Inverse gnomonic projection preserves orthogonality to any normal vector `n`. -/
theorem inner_gnomonicInv_eq_zero_iff (u : sphere (0 : E) 1) (n : E) (y : tangentPlane (u : E)) :
    ⟪((gnomonicInv u y : sphere (0 : E) 1) : E), n⟫ = 0 ↔ ⟪(y : E), n⟫ = 0 := by
  rw [coe_coe_gnomonicInv_apply, real_inner_smul_left, mul_eq_zero]
  exact or_iff_right (inv_ne_zero (norm_pos_of_mem_tangentPlane y.2).ne')

/-- Gnomonic projection sends great-circle intersections in `openHemisphere u` onto affine
hyperplane intersections in `tangentPlane u`. -/
theorem gnomonicProj_image_greatCircle (u : sphere (0 : E) 1) (n : E) :
    gnomonicProj u '' {x : openHemisphere (u : E) | ⟪(x.1 : E), n⟫ = 0} =
      {y : tangentPlane (u : E) | ⟪(y : E), n⟫ = 0} := by
  ext y
  simp only [mem_image, mem_ofPred_eq]
  refine ⟨?_, fun hy ↦ ⟨gnomonicInv u y, ?_, gnomonicProj_gnomonicInv u y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (inner_gnomonicProj_eq_zero_iff u n x).mpr hx
  · exact (inner_gnomonicInv_eq_zero_iff u n y).mpr hy

/-- Inverse gnomonic projection sends affine hyperplane intersections in `tangentPlane u` onto
great-circle intersections in `openHemisphere u`. -/
theorem gnomonicInv_image_hyperplane (u : sphere (0 : E) 1) (n : E) :
    gnomonicInv u '' {y : tangentPlane (u : E) | ⟪(y : E), n⟫ = 0} =
      {x : openHemisphere (u : E) | ⟪(x.1 : E), n⟫ = 0} := by
  ext x
  simp only [mem_image, mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ⟨gnomonicProj u x, ?_, gnomonicInv_gnomonicProj u x⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact (inner_gnomonicInv_eq_zero_iff u n y).mpr hy
  · exact (inner_gnomonicProj_eq_zero_iff u n x).mpr hx

/-- In the ambient space `E`, `gnomonicProj u` maps the great-circle locus
`{x ∈ openHemisphere u | ⟪x, n⟫ = 0}` onto the affine intersection
`tangentPlane u ∩ {y | ⟪y, n⟫ = 0}`. -/
theorem coe_gnomonicProj_image_greatCircle (u : sphere (0 : E) 1) (n : E) :
    ((↑) : tangentPlane (u : E) → E) ''
        (gnomonicProj u '' {x : openHemisphere (u : E) | ⟪(x.1 : E), n⟫ = 0}) =
      tangentPlane (u : E) ∩ {y : E | ⟪y, n⟫ = 0} := by
  rw [gnomonicProj_image_greatCircle]
  ext y
  simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_inter_iff]
  exact ⟨fun ⟨z, hz, hzn, hzy⟩ ↦ hzy ▸ ⟨hz, hzn⟩, fun ⟨hy, hyn⟩ ↦ ⟨y, hy, hyn, rfl⟩⟩

end GnomonicProjection

section ComplexChart

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A canonical linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ` for any unit vector
`u : S² ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def complexLinearIsometryOrth (u : sphere (0 : E3) 1) : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ :=
  have : Fact (Module.finrank ℝ E3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  TauCeti.complexIsometryOrthogonalSpanSingleton (fun h ↦ by
    have hu := norm_eq_of_mem_sphere u
    simp [h] at hu)

/-- Definitional unfolding of `complexLinearIsometryOrth`. -/
theorem complexLinearIsometryOrth_def (u : sphere (0 : E3) 1) :
    complexLinearIsometryOrth u =
      (have : Fact (Module.finrank ℝ E3 = 3) := ⟨finrank_euclideanSpace_fin⟩
      TauCeti.complexIsometryOrthogonalSpanSingleton (fun h ↦ by
        have hu := norm_eq_of_mem_sphere u
        simp [h] at hu)) := rfl

/-- Given a linear isometry `e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ`, the affine isometric equivalence
`ℂ ≃ᵢ tangentPlane u` sending `z ↦ e z + u`. -/
def complexToTangentPlane (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) :
    ℂ ≃ᵢ tangentPlane (u : E3) :=
  e.toIsometryEquiv.trans (tangentPlaneIsometryEquivOrth u).symm

/-- Definitional unfolding of `complexToTangentPlane`. -/
theorem complexToTangentPlane_def (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) :
    complexToTangentPlane u e =
      e.toIsometryEquiv.trans (tangentPlaneIsometryEquivOrth u).symm := rfl

/-- Ambient vector formula for `complexToTangentPlane`. -/
@[simp, grind =]
theorem coe_complexToTangentPlane_apply (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (z : ℂ) :
    ((complexToTangentPlane u e z : tangentPlane (u : E3)) : E3) = (e z : E3) + (u : E3) := rfl

/-- Ambient inverse formula for `complexToTangentPlane`. -/
@[simp, grind =]
theorem complexToTangentPlane_symm_apply (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (y : tangentPlane (u : E3)) :
    (complexToTangentPlane u e).symm y = e.symm (tangentPlaneIsometryEquivOrth u y) := rfl

/-- The gnomonic chart homeomorphism `Metric.openHemisphere u ≃ₜ ℂ` induced by a linear isometry
`e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ`. -/
def gnomonicComplexHomeomorph (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) :
    openHemisphere (u : E3) ≃ₜ ℂ :=
  (gnomonicHomeomorph u).trans (complexToTangentPlane u e).symm.toHomeomorph

/-- Definitional unfolding of `gnomonicComplexHomeomorph`. -/
theorem gnomonicComplexHomeomorph_def (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) :
    gnomonicComplexHomeomorph u e =
      (gnomonicHomeomorph u).trans (complexToTangentPlane u e).symm.toHomeomorph := rfl

/-- Forward evaluation of `gnomonicComplexHomeomorph`. -/
@[simp, grind =]
theorem gnomonicComplexHomeomorph_apply (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (x : openHemisphere (u : E3)) :
    gnomonicComplexHomeomorph u e x =
      e.symm (tangentPlaneIsometryEquivOrth u (gnomonicProj u x)) := rfl

/-- Inverse evaluation of `gnomonicComplexHomeomorph`. -/
@[simp, grind =]
theorem gnomonicComplexHomeomorph_symm_apply (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (z : ℂ) :
    (gnomonicComplexHomeomorph u e).symm z =
      gnomonicInv u (complexToTangentPlane u e z) := rfl

/-- Ambient vector formula for `(gnomonicComplexHomeomorph u e).symm`. -/
@[simp, grind =]
theorem coe_coe_gnomonicComplexHomeomorph_symm_apply (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (z : ℂ) :
    (((gnomonicComplexHomeomorph u e).symm z : sphere (0 : E3) 1) : E3) =
      ‖(e z : E3) + (u : E3)‖⁻¹ • ((e z : E3) + (u : E3)) := rfl

end ComplexChart

/-! ### Section 2: Planar-to-Spherical Triangle Lift -/

section TriangleLift

section GeneralLift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lift of an ambient subset `S : Set E` to the unit sphere via inverse gnomonic projection from
`u`, keeping those points in `openHemisphere u` whose gnomonic projection lies in `S`. -/
def gnomonicLiftSet (u : sphere (0 : E) 1) (S : Set E) : Set (sphere (0 : E) 1) :=
  {x | ∃ hx : x ∈ openHemisphere (u : E), ((gnomonicProj u ⟨x, hx⟩ : tangentPlane (u : E)) : E) ∈ S}

/-- Definitional unfolding of `gnomonicLiftSet`. -/
theorem gnomonicLiftSet_def (u : sphere (0 : E) 1) (S : Set E) :
    gnomonicLiftSet u S =
      {x : sphere (0 : E) 1 |
        ∃ hx : x ∈ openHemisphere (u : E),
          ((gnomonicProj u ⟨x, hx⟩ : tangentPlane (u : E)) : E) ∈ S} := rfl

/-- Membership criterion for `gnomonicLiftSet`. -/
@[simp, grind =]
theorem mem_gnomonicLiftSet_iff {u : sphere (0 : E) 1} {S : Set E} {x : sphere (0 : E) 1} :
    x ∈ gnomonicLiftSet u S ↔
      ∃ hx : x ∈ openHemisphere (u : E),
        ((gnomonicProj u ⟨x, hx⟩ : tangentPlane (u : E)) : E) ∈ S := Iff.rfl

/-- Every point of `gnomonicLiftSet u S` lies in `Metric.openHemisphere u`. -/
theorem gnomonicLiftSet_subset_openHemisphere (u : sphere (0 : E) 1) (S : Set E) :
    gnomonicLiftSet u S ⊆ openHemisphere (u : E) := fun _ ⟨hx, _⟩ ↦ hx

/-- Equivalence between `gnomonicLiftSet u S` and the image under `gnomonicInv u`. -/
theorem gnomonicLiftSet_eq_image_gnomonicInv (u : sphere (0 : E) 1) (S : Set E) :
    gnomonicLiftSet u S =
      ((↑) : openHemisphere (u : E) → sphere (0 : E) 1) ''
        (gnomonicInv u '' {y : tangentPlane (u : E) | (y : E) ∈ S}) := by
  ext x
  simp only [mem_gnomonicLiftSet_iff, mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨hx, hxS⟩ ↦ ⟨⟨x, hx⟩, ⟨gnomonicProj u ⟨x, hx⟩, hxS, gnomonicInv_gnomonicProj u _⟩,
      rfl⟩, ?_⟩
  rintro ⟨_, ⟨y, hyS, rfl⟩, rfl⟩
  refine ⟨(gnomonicInv u y).2, ?_⟩
  rw [show (⟨(gnomonicInv u y : sphere (0 : E) 1), (gnomonicInv u y).2⟩ : openHemisphere (u : E)) =
    gnomonicInv u y from Subtype.ext rfl, gnomonicProj_gnomonicInv]
  exact hyS

/-- Monotonicity of `gnomonicLiftSet`. -/
theorem gnomonicLiftSet_mono {u : sphere (0 : E) 1} {S₁ S₂ : Set E} (h : S₁ ⊆ S₂) :
    gnomonicLiftSet u S₁ ⊆ gnomonicLiftSet u S₂ := fun _ ⟨hx, hxS⟩ ↦ ⟨hx, h hxS⟩

/-- `gnomonicLiftSet u` commutes with intersections. -/
theorem gnomonicLiftSet_inter (u : sphere (0 : E) 1) (S₁ S₂ : Set E) :
    gnomonicLiftSet u (S₁ ∩ S₂) = gnomonicLiftSet u S₁ ∩ gnomonicLiftSet u S₂ := by
  ext x
  simp only [mem_gnomonicLiftSet_iff, mem_inter_iff]
  exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨⟨hx, h1⟩, ⟨hx, h2⟩⟩, fun ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hx, h1, h2⟩⟩

/-- `gnomonicLiftSet u` commutes with finite indexed unions. -/
theorem gnomonicLiftSet_biUnion {ι : Type*} (u : sphere (0 : E) 1) (s : Finset ι)
    (S : ι → Set E) :
    gnomonicLiftSet u (⋃ i ∈ s, S i) = ⋃ i ∈ s, gnomonicLiftSet u (S i) := by
  ext x
  simp only [mem_gnomonicLiftSet_iff, mem_iUnion]
  exact ⟨fun ⟨hx, i, hi, hxS⟩ ↦ ⟨i, hi, hx, hxS⟩, fun ⟨i, hi, hx, hxS⟩ ↦ ⟨hx, i, hi, hxS⟩⟩

/-- If `K : Set E` is compact, its gnomonic lift `gnomonicLiftSet u K` is compact on the unit
sphere. -/
theorem isCompact_gnomonicLiftSet (u : sphere (0 : E) 1) {K : Set E} (hK : IsCompact K) :
    IsCompact (gnomonicLiftSet u K) := by
  rw [gnomonicLiftSet_eq_image_gnomonicInv]
  have hKT : IsCompact (K ∩ tangentPlane (u : E)) := hK.inter_right (isClosed_tangentPlane (u : E))
  have hsub : IsCompact {y : tangentPlane (u : E) | (y : E) ∈ K} := by
    have himg : ((↑) : tangentPlane (u : E) → E) ⁻¹' (K ∩ tangentPlane (u : E)) =
        {y : tangentPlane (u : E) | (y : E) ∈ K} := by
      ext y; simp
    rw [← himg]
    exact (isClosed_tangentPlane (u : E)).isClosedEmbedding_subtypeVal.isCompact_preimage hKT
  exact (hsub.image (continuous_gnomonicInv u)).image continuous_subtype_val

/-- If `K : Set E` is compact, its gnomonic lift `gnomonicLiftSet u K` is Borel measurable on the
unit sphere. -/
theorem measurableSet_gnomonicLiftSet [MeasurableSpace E] [BorelSpace E]
    (u : sphere (0 : E) 1) {K : Set E} (hK : IsCompact K) :
    MeasurableSet (gnomonicLiftSet u K) :=
  (isCompact_gnomonicLiftSet u hK).isClosed.measurableSet

private lemma mem_convexHull_three_iff {a b c y : E} :
    y ∈ convexHull ℝ ({a, b, c} : Set E) ↔
      ∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ 0 ≤ t₃ ∧ t₁ + t₂ + t₃ = 1 ∧
        y = t₁ • a + t₂ • b + t₃ • c := by
  let S : Set E :=
    {z | ∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ 0 ≤ t₃ ∧ t₁ + t₂ + t₃ = 1 ∧
      z = t₁ • a + t₂ • b + t₃ • c}
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hsub : convexHull ℝ ({a, b, c} : Set E) ⊆ S := by
      refine convexHull_min ?_ ?_
      · rintro z (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      · rintro x ⟨x₁, x₂, x₃, hx1, hx2, hx3, hxs, rfl⟩
          y ⟨y₁, y₂, y₃, hy1, hy2, hy3, hys, rfl⟩ u v hu hv huv
        refine ⟨u * x₁ + v * y₁, u * x₂ + v * y₂, u * x₃ + v * y₃, by positivity,
          by positivity, by positivity, by linear_combination u * hxs + v * hys + huv, ?_⟩
        simp only [smul_add, smul_smul]
        module
    exact hsub hy
  · rintro ⟨t₁, t₂, t₃, ht1, ht2, ht3, hsum, rfl⟩
    have hc := (convex_convexHull ℝ ({a, b, c} : Set E)).sum_mem (t := Finset.univ)
      (w := ![t₁, t₂, t₃]) (z := ![a, b, c])
      (fun i _ ↦ by fin_cases i <;> assumption)
      (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
      (fun i _ ↦ by fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
    simpa [Fin.sum_univ_three, add_assoc] using hc

/-- For any three points `a, b, c ∈ Metric.openHemisphere u`, the inverse gnomonic lift of the
convex hull of their gnomonic projections is the closed spherical cone intersection of `S²` with
all positive-sum nonnegative linear combinations of `a, b, c`. -/
theorem gnomonicLiftSet_convexHull_three (u : sphere (0 : E) 1)
    (a b c : openHemisphere (u : E)) :
    gnomonicLiftSet u
        (convexHull ℝ
          ({((gnomonicProj u a : tangentPlane (u : E)) : E),
            ((gnomonicProj u b : tangentPlane (u : E)) : E),
            ((gnomonicProj u c : tangentPlane (u : E)) : E)} : Set E)) =
      {x : sphere (0 : E) 1 |
        ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ 0 < c₁ + c₂ + c₃ ∧
          (x : E) = ‖c₁ • (a.1 : E) + c₂ • (b.1 : E) + c₃ • (c.1 : E)‖⁻¹ •
            (c₁ • (a.1 : E) + c₂ • (b.1 : E) + c₃ • (c.1 : E))} := by
  let αa : ℝ := ⟪(a.1 : E), (u : E)⟫
  let αb : ℝ := ⟪(b.1 : E), (u : E)⟫
  let αc : ℝ := ⟪(c.1 : E), (u : E)⟫
  have hαa : 0 < αa := mem_openHemisphere.mp a.2
  have hαb : 0 < αb := mem_openHemisphere.mp b.2
  have hαc : 0 < αc := mem_openHemisphere.mp c.2
  ext x
  simp only [mem_gnomonicLiftSet_iff, mem_convexHull_three_iff, coe_gnomonicProj_apply,
    mem_ofPred_eq]
  constructor
  · rintro ⟨hx, t₁, t₂, t₃, ht1, ht2, ht3, htsum, hproj⟩
    let c₁ : ℝ := t₁ * αa⁻¹
    let c₂ : ℝ := t₂ * αb⁻¹
    let c₃ : ℝ := t₃ * αc⁻¹
    have hc1 : 0 ≤ c₁ := mul_nonneg ht1 (inv_nonneg.mpr hαa.le)
    have hc2 : 0 ≤ c₂ := mul_nonneg ht2 (inv_nonneg.mpr hαb.le)
    have hc3 : 0 ≤ c₃ := mul_nonneg ht3 (inv_nonneg.mpr hαc.le)
    have hc_pos : 0 < c₁ + c₂ + c₃ := by
      have hmin : 0 < min αa⁻¹ (min αb⁻¹ αc⁻¹) :=
        lt_min (inv_pos.mpr hαa) (lt_min (inv_pos.mpr hαb) (inv_pos.mpr hαc))
      have h1 : t₁ * min αa⁻¹ (min αb⁻¹ αc⁻¹) ≤ c₁ :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) ht1
      have h2 : t₂ * min αa⁻¹ (min αb⁻¹ αc⁻¹) ≤ c₂ :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) ht2
      have h3 : t₃ * min αa⁻¹ (min αb⁻¹ αc⁻¹) ≤ c₃ :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) ht3
      nlinarith
    have hv : c₁ • (a.1 : E) + c₂ • (b.1 : E) + c₃ • (c.1 : E) =
        (⟪(x : E), (u : E)⟫)⁻¹ • (x : E) := by
      rw [hproj]
      simp only [c₁, c₂, c₃, αa, αb, αc, smul_smul]
    have hx_pos : 0 < ⟪(x : E), (u : E)⟫ := mem_openHemisphere.mp hx
    have hnorm : ‖(⟪(x : E), (u : E)⟫)⁻¹ • (x : E)‖ = (⟪(x : E), (u : E)⟫)⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), norm_eq_of_mem_sphere x,
        mul_one]
    refine ⟨c₁, c₂, c₃, hc1, hc2, hc3, hc_pos, ?_⟩
    rw [hv, hnorm, inv_inv, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  · rintro ⟨c₁, c₂, c₃, hc1, hc2, hc3, hc_pos, hx_eq⟩
    set v : E := c₁ • (a.1 : E) + c₂ • (b.1 : E) + c₃ • (c.1 : E)
    have hvu : ⟪v, (u : E)⟫ = c₁ * αa + c₂ * αb + c₃ * αc := by
      simp only [v, αa, αb, αc, inner_add_left, real_inner_smul_left]
    have hvu_pos : 0 < ⟪v, (u : E)⟫ := by
      have hmin : 0 < min αa (min αb αc) := lt_min hαa (lt_min hαb hαc)
      have h1 : c₁ * min αa (min αb αc) ≤ c₁ * αa :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hc1
      have h2 : c₂ * min αa (min αb αc) ≤ c₂ * αb :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hc2
      have h3 : c₃ * min αa (min αb αc) ≤ c₃ * αc :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hc3
      rw [hvu]; nlinarith
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hvu_pos
    have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hx_hem : x ∈ openHemisphere (u : E) := by
      rw [mem_openHemisphere, hx_eq, real_inner_smul_left]
      exact mul_pos (inv_pos.mpr hvn_pos) hvu_pos
    refine ⟨hx_hem, c₁ * αa / ⟪v, (u : E)⟫, c₂ * αb / ⟪v, (u : E)⟫, c₃ * αc / ⟪v, (u : E)⟫,
      by positivity, by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, ← add_div, ← hvu, div_self hvu_pos.ne']
    · have hxu : ⟪(x : E), (u : E)⟫ = ‖v‖⁻¹ * ⟪v, (u : E)⟫ := by
        rw [hx_eq, real_inner_smul_left]
      have hlhs : (⟪(x : E), (u : E)⟫)⁻¹ • (x : E) = (⟪v, (u : E)⟫)⁻¹ • v := by
        rw [hxu, hx_eq, smul_smul]
        congr 1
        field_simp [hvn_pos.ne', hvu_pos.ne']
      rw [hlhs]
      simp only [v, smul_add, smul_smul]
      congr 1
      · congr 1
        · congr 1; change (⟪v, (u : E)⟫)⁻¹ * c₁ = c₁ * αa / ⟪v, (u : E)⟫ * αa⁻¹
          field_simp [hαa.ne', hvu_pos.ne']
        · congr 1; change (⟪v, (u : E)⟫)⁻¹ * c₂ = c₂ * αb / ⟪v, (u : E)⟫ * αb⁻¹
          field_simp [hαb.ne', hvu_pos.ne']
      · congr 1; change (⟪v, (u : E)⟫)⁻¹ * c₃ = c₃ * αc / ⟪v, (u : E)⟫ * αc⁻¹
        field_simp [hαc.ne', hvu_pos.ne']

end GeneralLift

section SphericalTriangleCone

private lemma triple_prod_ne_zero_of_li {a b c : E3} (hli : LinearIndependent ℝ ![a, b, c]) :
    EuclideanSpace.tripleProd a b c ≠ 0 :=
  EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli

private lemma inner_cross_eq_triple' (a b c : E3) :
    EuclideanSpace.tripleProd a b c = EuclideanSpace.tripleProd b c a :=
  EuclideanSpace.tripleProd_cyclic a b c

private lemma inner_sphericalTriangleNormal_combo (a b c : E3) (c₁ c₂ c₃ : ℝ) :
    ⟪c₁ • a + c₂ • b + c₃ • c, InnerProductGeometry.sphericalTriangleNormal a b c⟫ =
      c₁ * EuclideanSpace.tripleProd a b c ^ 2 := by
  rw [InnerProductGeometry.sphericalTriangleNormal_def]
  change ⟪c₁ • a + c₂ • b + c₃ • c, EuclideanSpace.tripleProd a b c • b.cross c⟫ =
    c₁ * EuclideanSpace.tripleProd a b c ^ 2
  rw [real_inner_smul_right, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, EuclideanSpace.inner_self_cross,
    EuclideanSpace.inner_cross_self, ← EuclideanSpace.tripleProd_def]
  ring

/-- For three linearly independent unit vectors `a, b, c : S²`,
`InnerProductGeometry.sphericalTriangle a b c` equals the strictly positive normalized cone
generated by `a, b, c`. -/
theorem sphericalTriangle_eq_posCone {a b c : sphere (0 : E3) 1}
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1]) :
    InnerProductGeometry.sphericalTriangle a b c =
      {x : sphere (0 : E3) 1 |
        ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
          (x : E3) = ‖c₁ • a.1 + c₂ • b.1 + c₃ • c.1‖⁻¹ • (c₁ • a.1 + c₂ • b.1 + c₃ • c.1)} := by
  have hΔ : EuclideanSpace.tripleProd a.1 b.1 c.1 ≠ 0 := triple_prod_ne_zero_of_li hli
  have hΔ2 : 0 < EuclideanSpace.tripleProd a.1 b.1 c.1 ^ 2 := sq_pos_of_ne_zero hΔ
  have hΔb : 0 < EuclideanSpace.tripleProd b.1 c.1 a.1 ^ 2 := by
    rw [← inner_cross_eq_triple']; exact hΔ2
  have hΔc : 0 < EuclideanSpace.tripleProd c.1 a.1 b.1 ^ 2 := by
    rw [← inner_cross_eq_triple', ← inner_cross_eq_triple']; exact hΔ2
  ext x
  rw [InnerProductGeometry.mem_sphericalTriangle_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hxa, hxb, hxc⟩
    have hspan : Submodule.span ℝ (Set.range ![a.1, b.1, c.1]) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by simp)
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan ▸ Submodule.mem_top)
    have hx_eq : f 0 • a.1 + f 1 • b.1 + f 2 • c.1 = (x : E3) := by
      simpa [Fin.sum_univ_three, add_assoc] using hf
    have ha_pos : 0 < f 0 := by
      have := hxa
      rw [← hx_eq, inner_sphericalTriangleNormal_combo] at this
      exact pos_of_mul_pos_left this hΔ2.le
    have hb_pos : 0 < f 1 := by
      have := hxb
      rw [show (x : E3) = f 1 • b.1 + f 2 • c.1 + f 0 • a.1 by rw [← hx_eq]; abel,
        inner_sphericalTriangleNormal_combo] at this
      exact pos_of_mul_pos_left this hΔb.le
    have hc_pos : 0 < f 2 := by
      have := hxc
      rw [show (x : E3) = f 2 • c.1 + f 0 • a.1 + f 1 • b.1 by rw [← hx_eq]; abel,
        inner_sphericalTriangleNormal_combo] at this
      exact pos_of_mul_pos_left this hΔc.le
    refine ⟨f 0, f 1, f 2, ha_pos, hb_pos, hc_pos, ?_⟩
    rw [hx_eq, norm_eq_of_mem_sphere x, inv_one, one_smul]
  · rintro ⟨c₁, c₂, c₃, hc1, hc2, hc3, hx_eq⟩
    set v : E3 := c₁ • a.1 + c₂ • b.1 + c₃ • c.1
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hv0' : ∑ i : Fin 3, ![c₁, c₂, c₃] i • ![a.1, b.1, c.1] i = 0 := by
        dsimp [v] at hv0
        simpa [Fin.sum_univ_three, add_assoc] using hv0
      have hcoeff := Fintype.linearIndependent_iff.mp hli ![c₁, c₂, c₃] hv0' 0
      dsimp at hcoeff
      linarith
    have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv_inv_pos : 0 < ‖v‖⁻¹ := inv_pos.mpr hvn_pos
    have hvb : v = c₂ • b.1 + c₃ • c.1 + c₁ • a.1 := by dsimp [v]; abel
    have hvc : v = c₃ • c.1 + c₁ • a.1 + c₂ • b.1 := by dsimp [v]; abel
    have hvb_inv_pos : 0 < ‖c₂ • b.1 + c₃ • c.1 + c₁ • a.1‖⁻¹ := hvb ▸ hv_inv_pos
    have hvc_inv_pos : 0 < ‖c₃ • c.1 + c₁ • a.1 + c₂ • b.1‖⁻¹ := hvc ▸ hv_inv_pos
    refine ⟨?_, ?_, ?_⟩
    · rw [hx_eq, real_inner_smul_left, inner_sphericalTriangleNormal_combo]
      exact mul_pos hv_inv_pos (mul_pos hc1 hΔ2)
    · rw [hx_eq, hvb, real_inner_smul_left, inner_sphericalTriangleNormal_combo]
      exact mul_pos hvb_inv_pos (mul_pos hc2 hΔb)
    · rw [hx_eq, hvc, real_inner_smul_left, inner_sphericalTriangleNormal_combo]
      exact mul_pos hvc_inv_pos (mul_pos hc3 hΔc)

/-- Every nondegenerate open spherical triangle with vertices in `openHemisphere u` is contained in
the gnomonic lift of the corresponding planar triangle. -/
theorem sphericalTriangle_subset_gnomonicLiftSet_convexHull_three (u : sphere (0 : E3) 1)
    {a b c : openHemisphere (u : E3)} (hli : LinearIndependent ℝ ![a.1.1, b.1.1, c.1.1]) :
    InnerProductGeometry.sphericalTriangle a.1 b.1 c.1 ⊆
      gnomonicLiftSet u
        (convexHull ℝ
          ({((gnomonicProj u a : tangentPlane (u : E3)) : E3),
            ((gnomonicProj u b : tangentPlane (u : E3)) : E3),
            ((gnomonicProj u c : tangentPlane (u : E3)) : E3)} : Set E3)) := by
  rw [sphericalTriangle_eq_posCone hli, gnomonicLiftSet_convexHull_three]
  rintro x ⟨c₁, c₂, c₃, hc1, hc2, hc3, hx_eq⟩
  exact ⟨c₁, c₂, c₃, hc1.le, hc2.le, hc3.le, by linarith, hx_eq⟩

private lemma pos_inner_of_mem_interior_sphere {K : Set (sphere (0 : E3) 1)}
    {x : sphere (0 : E3) 1} (hx_int : x ∈ interior K) {n : E3} (hn_ne : n ≠ 0)
    (hnonneg : ∀ z ∈ K, 0 ≤ ⟪(z : E3), n⟫) :
    0 < ⟪(x : E3), n⟫ := by
  refine lt_of_le_of_ne (hnonneg x (interior_subset hx_int)) fun h0 ↦ ?_
  have hxn0 : ⟪(x : E3), n⟫ = 0 := h0.symm
  have hcont_ray : Continuous fun t : ℝ ↦ (x : E3) - t • n :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hnorm_ray : ∀ t : ℝ, (x : E3) - t • n ≠ 0 := fun t hzero ↦ by
    have hsub : (x : E3) = t • n := sub_eq_zero.mp hzero
    have h1 : ⟪(x : E3), t • n⟫ = 1 := by
      rw [← hsub, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
    rw [real_inner_smul_right, hxn0, mul_zero] at h1
    norm_num at h1
  let γ : ℝ → sphere (0 : E3) 1 := fun t ↦
    ⟨‖(x : E3) - t • n‖⁻¹ • ((x : E3) - t • n), by
      have hpos := norm_pos_iff.mpr (hnorm_ray t)
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk
    ((Continuous.inv₀ (continuous_norm.comp hcont_ray) fun t ↦
      norm_ne_zero_iff.mpr (hnorm_ray t)).smul hcont_ray) _
  have hγ0 : γ 0 = x := Subtype.ext (by simp [γ, norm_eq_of_mem_sphere x])
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx_int)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := (0 : ℝ))) ε hε_pos
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have hγt_dist : dist (γ t) x < ε := by
    rw [← hγ0]
    apply hδ_ball
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hδ_pos
  have hγ_ge : 0 ≤ ⟪(γ t : E3), n⟫ := hnonneg (γ t) (interior_subset (hε_ball hγt_dist))
  have hγ_lt : ⟪(γ t : E3), n⟫ < 0 := by
    have hn2 : 0 < ‖n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn_ne)
    have hinv_pos : 0 < ‖(x : E3) - t • n‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hnorm_ray t))
    change 0 > ⟪‖(x : E3) - t • n‖⁻¹ • ((x : E3) - t • n), n⟫
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hxn0,
      real_inner_self_eq_norm_sq, zero_sub, mul_neg]
    exact neg_lt_zero.mpr (mul_pos hinv_pos (mul_pos ht_pos hn2))
  linarith

private lemma sphericalTriangleNormal_nonneg_of_cone {a b c x : E3}
    {c₁ c₂ c₃ : ℝ} (hc1 : 0 ≤ c₁)
    (hx : x = ‖c₁ • a + c₂ • b + c₃ • c‖⁻¹ • (c₁ • a + c₂ • b + c₃ • c)) :
    0 ≤ ⟪x, InnerProductGeometry.sphericalTriangleNormal a b c⟫ := by
  have hnorm : 0 ≤ ‖c₁ • a + c₂ • b + c₃ • c‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  rw [hx, real_inner_smul_left, inner_sphericalTriangleNormal_combo]
  positivity

private lemma sphericalTriangleNormal_ne_zero_of_li {p q r : E3}
    (hpqr : LinearIndependent ℝ ![p, q, r]) :
    InnerProductGeometry.sphericalTriangleNormal p q r ≠ 0 := by
  rw [InnerProductGeometry.sphericalTriangleNormal_def]
  refine smul_ne_zero (triple_prod_ne_zero_of_li hpqr) ?_
  refine (EuclideanSpace.cross_ne_zero_iff_linearIndependent (u := q) (v := r)).mpr ?_
  have hsub := hpqr.comp ![1, 2] fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  have heq : (![p, q, r] ∘ ![1, 2] : Fin 2 → E3) = ![q, r] := by
    ext i; fin_cases i <;> rfl
  rwa [heq] at hsub

/-- The topological interior on `S²` of the gnomonic lift of the planar convex hull of three
linearly independent points in `openHemisphere u` equals `InnerProductGeometry.sphericalTriangle`.
-/
theorem interior_gnomonicLiftSet_convexHull_three (u : sphere (0 : E3) 1)
    {a b c : openHemisphere (u : E3)} (hli : LinearIndependent ℝ ![a.1.1, b.1.1, c.1.1]) :
    interior
        (gnomonicLiftSet u
          (convexHull ℝ
            ({((gnomonicProj u a : tangentPlane (u : E3)) : E3),
              ((gnomonicProj u b : tangentPlane (u : E3)) : E3),
              ((gnomonicProj u c : tangentPlane (u : E3)) : E3)} : Set E3))) =
      InnerProductGeometry.sphericalTriangle a.1 b.1 c.1 := by
  let K : Set (sphere (0 : E3) 1) :=
    gnomonicLiftSet u
      (convexHull ℝ
        ({((gnomonicProj u a : tangentPlane (u : E3)) : E3),
          ((gnomonicProj u b : tangentPlane (u : E3)) : E3),
          ((gnomonicProj u c : tangentPlane (u : E3)) : E3)} : Set E3))
  change interior K = InnerProductGeometry.sphericalTriangle a.1 b.1 c.1
  refine Subset.antisymm ?_ (interior_maximal
    (sphericalTriangle_subset_gnomonicLiftSet_convexHull_three u hli)
    (InnerProductGeometry.isOpen_sphericalTriangle a.1 b.1 c.1))
  intro x hx_int
  have hK_cone : ∀ z ∈ K, ∃ d₁ d₂ d₃ : ℝ, 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ 0 ≤ d₃ ∧
      (z : E3) = ‖d₁ • a.1.1 + d₂ • b.1.1 + d₃ • c.1.1‖⁻¹ •
        (d₁ • a.1.1 + d₂ • b.1.1 + d₃ • c.1.1) := by
    intro z hz
    dsimp only [K] at hz
    rw [gnomonicLiftSet_convexHull_three] at hz
    rcases hz with ⟨d₁, d₂, d₃, hd1, hd2, hd3, _, hz_eq⟩
    exact ⟨d₁, d₂, d₃, hd1, hd2, hd3, hz_eq⟩
  have hli_b : LinearIndependent ℝ ![b.1.1, c.1.1, a.1.1] := by
    have hsub := hli.comp ![1, 2, 0] fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
    rwa [show (![a.1.1, b.1.1, c.1.1] ∘ ![1, 2, 0] : Fin 3 → E3) = ![b.1.1, c.1.1, a.1.1] by
      ext i; fin_cases i <;> rfl] at hsub
  have hli_c : LinearIndependent ℝ ![c.1.1, a.1.1, b.1.1] := by
    have hsub := hli.comp ![2, 0, 1] fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
    rwa [show (![a.1.1, b.1.1, c.1.1] ∘ ![2, 0, 1] : Fin 3 → E3) = ![c.1.1, a.1.1, b.1.1] by
      ext i; fin_cases i <;> rfl] at hsub
  rw [InnerProductGeometry.mem_sphericalTriangle_iff]
  refine ⟨pos_inner_of_mem_interior_sphere hx_int (sphericalTriangleNormal_ne_zero_of_li hli)
      fun z hz ↦ ?_,
    pos_inner_of_mem_interior_sphere hx_int (sphericalTriangleNormal_ne_zero_of_li hli_b)
      fun z hz ↦ ?_,
    pos_inner_of_mem_interior_sphere hx_int (sphericalTriangleNormal_ne_zero_of_li hli_c)
      fun z hz ↦ ?_⟩
  · obtain ⟨d₁, _, _, hd1, _, _, hz_eq⟩ := hK_cone z hz
    exact sphericalTriangleNormal_nonneg_of_cone hd1 hz_eq
  · obtain ⟨d₁, d₂, d₃, _, hd2, _, hz_eq⟩ := hK_cone z hz
    have hcomm : d₁ • a.1.1 + d₂ • b.1.1 + d₃ • c.1.1 = d₂ • b.1.1 + d₃ • c.1.1 + d₁ • a.1.1 := by
      abel
    rw [hcomm] at hz_eq
    exact sphericalTriangleNormal_nonneg_of_cone hd2 hz_eq
  · obtain ⟨d₁, d₂, d₃, _, _, hd3, hz_eq⟩ := hK_cone z hz
    have hcomm : d₁ • a.1.1 + d₂ • b.1.1 + d₃ • c.1.1 = d₃ • c.1.1 + d₁ • a.1.1 + d₂ • b.1.1 := by
      abel
    rw [hcomm] at hz_eq
    exact sphericalTriangleNormal_nonneg_of_cone hd3 hz_eq

end SphericalTriangleCone

end TriangleLift

end Papers.arxiv_2403_05733

end
