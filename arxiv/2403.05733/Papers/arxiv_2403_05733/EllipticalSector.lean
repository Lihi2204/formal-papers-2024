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

public import Papers.arxiv_2403_05733.HemisphereCubature
public import Papers.arxiv_2403_05733.SphericalPolygon

import PaperLib.Geometry.Sphere.Triangle
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Elliptical Sector Decomposition and Circular Sector Transport

Formalization of the elliptical sector decomposition of spherical triangles and affine transport
from planar circular unit-disc sectors in Section 2 of Alvise Sommariva, "Numerical cubature and
hyperinterpolation over Spherical Polygons" (`arXiv:2403.05733`,
`sphpoly.tex`):

1. **Closed spherical triangles and elliptical sectors**: identification of
   `closedSphericalTriangle a b c` with the gnomonic lift of the planar triangle, compactness and
   measurability on `S²`, and identification of the `xy`-projection of `△(a, b, N)` with
   `ellipticalSector a.1 b.1`.
2. **Affine circular-sector transport**: polar characterization of `circularSector θ`, isometric
   plane parametrization `sectorPlaneMap a b`, invertible linear transport
   `linearSectorMap a b : E2 →ₗ[ℝ] E2` mapping `circularSector (angle a b)` onto
   `ellipticalSector a b`, nonzero determinant, Jacobian integral scaling, and pushforward of
   positive degree-`d` exact bivariate polynomial cubature rules.
3. **Triangle-to-sector integral splitting**: decomposition of any northern-hemisphere spherical
   triangle `△(a, b, c)` containing `northPole` in its open positive cone into three
   measure-zero-overlap sector triangles `△(a, b, N)`, `△(b, c, N)`, `△(c, a, N)` and exact
   splitting of surface integrals over `closedSphericalTriangle a b c` into three elliptical-sector
   planar integrals.

## Main declarations

* `Papers.arxiv_2403_05733.closedSphericalTriangle`,
  `Papers.arxiv_2403_05733.closedSphericalTriangle_eq_gnomonicLiftSet`,
  `Papers.arxiv_2403_05733.ellipticalSector`,
  `Papers.arxiv_2403_05733.projXY_closedSphericalTriangle_eq_ellipticalSector`,
  `Papers.arxiv_2403_05733.circularSector`,
  `Papers.arxiv_2403_05733.mem_circularSector_iff_polar`.
* `Papers.arxiv_2403_05733.sectorOrthoVec`, `Papers.arxiv_2403_05733.sectorPlaneMap`,
  `Papers.arxiv_2403_05733.norm_sectorPlaneMap`, `Papers.arxiv_2403_05733.linearSectorMap`,
  `Papers.arxiv_2403_05733.linearSectorMap_image_circularSector`,
  `Papers.arxiv_2403_05733.det_linearSectorMap_ne_zero`,
  `Papers.arxiv_2403_05733.setIntegral_ellipticalSector_eq_abs_det_mul_circularSector`,
  `Papers.arxiv_2403_05733.ellipticalSector_cubature_of_circularSector`.
* `Papers.arxiv_2403_05733.closedSphericalTriangle_eq_union_northPole`,
  `Papers.arxiv_2403_05733.projXY_closedSphericalTriangle_eq_union_ellipticalSectors`,
  `Papers.arxiv_2403_05733.setIntegral_sphericalTriangle_eq_sum_ellipticalSectors`.

## Source correspondence

* `sphpoly.tex` (Section 2, lines 175–177, 226):
  - Elliptical sector decomposition of `T^⊥` and split of the triangle surface integral:
    `closedSphericalTriangle_eq_union_northPole`,
    `projXY_closedSphericalTriangle_eq_union_ellipticalSectors`,
    `setIntegral_sphericalTriangle_eq_sum_ellipticalSectors`.
  - Affine transformation from circular sectors and weight scaling by `|det|`:
    `linearSectorMap_image_circularSector`,
    `setIntegral_ellipticalSector_eq_abs_det_mul_circularSector`,
    `ellipticalSector_cubature_of_circularSector`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped ENNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2403_05733

section EllipticalSectorDecomposition

private lemma norm_sq_e2 (w : E2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma eq_of_sq_eq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

/-- Closed spherical triangle spanned on `S²` by three vertices `a, b, c : S²` as the normalized
nonnegative cone of `{a, b, c}`. -/
def closedSphericalTriangle (a b c : Metric.sphere (0 : E3) 1) :
    Set (Metric.sphere (0 : E3) 1) :=
  {x : Metric.sphere (0 : E3) 1 |
    ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ 0 < c₁ + c₂ + c₃ ∧
      (x : E3) = ‖c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (c : E3)‖⁻¹ •
        (c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (c : E3))}

/-- Definitional unfolding of `closedSphericalTriangle`. -/
theorem closedSphericalTriangle_def (a b c : Metric.sphere (0 : E3) 1) :
    closedSphericalTriangle a b c =
      {x : Metric.sphere (0 : E3) 1 |
        ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ 0 < c₁ + c₂ + c₃ ∧
          (x : E3) = ‖c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (c : E3)‖⁻¹ •
            (c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (c : E3))} := rfl

/-- Membership characterization for `closedSphericalTriangle`. -/
@[simp, grind =]
theorem mem_closedSphericalTriangle {a b c x : Metric.sphere (0 : E3) 1} :
    x ∈ closedSphericalTriangle a b c ↔
      ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ 0 < c₁ + c₂ + c₃ ∧
        (x : E3) = ‖c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (c : E3)‖⁻¹ •
          (c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (c : E3)) := Iff.rfl

/-- Identification of `closedSphericalTriangle` with the gnomonic lift of the planar triangle
when all three vertices lie in `openHemisphere u`. -/
theorem closedSphericalTriangle_eq_gnomonicLiftSet (u : Metric.sphere (0 : E3) 1)
    {a b c : Metric.sphere (0 : E3) 1} (ha : a ∈ openHemisphere (u : E3))
    (hb : b ∈ openHemisphere (u : E3)) (hc : c ∈ openHemisphere (u : E3)) :
    closedSphericalTriangle a b c =
      gnomonicLiftSet u
        (convexHull ℝ
          ({((gnomonicProj u ⟨a, ha⟩ : tangentPlane (u : E3)) : E3),
            ((gnomonicProj u ⟨b, hb⟩ : tangentPlane (u : E3)) : E3),
            ((gnomonicProj u ⟨c, hc⟩ : tangentPlane (u : E3)) : E3)} : Set E3)) :=
  (gnomonicLiftSet_convexHull_three u ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).symm

/-- When all three vertices lie in `openHemisphere u`, `closedSphericalTriangle a b c` is contained
in `openHemisphere u`. -/
theorem closedSphericalTriangle_subset_openHemisphere {u a b c : Metric.sphere (0 : E3) 1}
    (ha : a ∈ openHemisphere (u : E3)) (hb : b ∈ openHemisphere (u : E3))
    (hc : c ∈ openHemisphere (u : E3)) :
    closedSphericalTriangle a b c ⊆ openHemisphere (u : E3) := by
  rw [closedSphericalTriangle_eq_gnomonicLiftSet u ha hb hc]
  exact gnomonicLiftSet_subset_openHemisphere u _

/-- When all three vertices lie in `openHemisphere u`, `closedSphericalTriangle a b c` is
compact. -/
theorem isCompact_closedSphericalTriangle {u a b c : Metric.sphere (0 : E3) 1}
    (ha : a ∈ openHemisphere (u : E3)) (hb : b ∈ openHemisphere (u : E3))
    (hc : c ∈ openHemisphere (u : E3)) :
    IsCompact (closedSphericalTriangle a b c) := by
  rw [closedSphericalTriangle_eq_gnomonicLiftSet u ha hb hc]
  exact isCompact_gnomonicLiftSet u
    ((((Set.finite_singleton _).insert _).insert _).isCompact_convexHull ℝ)

/-- When all three vertices lie in `openHemisphere u`, `closedSphericalTriangle a b c` is Borel
measurable. -/
theorem measurableSet_closedSphericalTriangle {u a b c : Metric.sphere (0 : E3) 1}
    (ha : a ∈ openHemisphere (u : E3)) (hb : b ∈ openHemisphere (u : E3))
    (hc : c ∈ openHemisphere (u : E3)) :
    MeasurableSet (closedSphericalTriangle a b c) :=
  (isCompact_closedSphericalTriangle ha hb hc).isClosed.measurableSet

/-- Cyclic permutation invariance of `closedSphericalTriangle`. -/
theorem closedSphericalTriangle_cyclic (a b c : Metric.sphere (0 : E3) 1) :
    closedSphericalTriangle a b c = closedSphericalTriangle b c a := by
  ext x
  simp only [mem_closedSphericalTriangle]
  constructor
  · rintro ⟨c₁, c₂, c₃, h1, h2, h3, hsum, hx⟩
    exact ⟨c₂, c₃, c₁, h2, h3, h1, by linarith, by
      simpa only [add_assoc, add_comm (c₁ • (a : E3))] using hx⟩
  · rintro ⟨c₂, c₃, c₁, h2, h3, h1, hsum, hx⟩
    exact ⟨c₁, c₂, c₃, h1, h2, h3, by linarith, by
      simpa only [add_assoc, add_comm (c₁ • (a : E3))] using hx⟩

/-- When `a, b, c` are linearly independent, `InnerProductGeometry.sphericalTriangle a b c` is
contained in `closedSphericalTriangle a b c`. -/
theorem sphericalTriangle_subset_closedSphericalTriangle {a b c : Metric.sphere (0 : E3) 1}
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1]) :
    InnerProductGeometry.sphericalTriangle a b c ⊆ closedSphericalTriangle a b c := by
  rw [sphericalTriangle_eq_posCone hli]
  rintro x ⟨c₁, c₂, c₃, hc1, hc2, hc3, hx⟩
  exact ⟨c₁, c₂, c₃, hc1.le, hc2.le, hc3.le, by linarith, hx⟩

/-- Planar elliptical sector `S(a, b) = {projXY (c₁ • a + c₂ • b) | c₁, c₂ ≥ 0, ‖c₁ a + c₂ b‖ ≤ 1}`
obtained as the `xy`-projection of the spherical triangle `△(a, b, N)`. -/
def ellipticalSector (a b : E3) : Set E2 :=
  {w : E2 | ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ‖c₁ • a + c₂ • b‖ ≤ 1 ∧
    w = projXY (c₁ • a + c₂ • b)}

/-- Definitional unfolding of `ellipticalSector`. -/
theorem ellipticalSector_def (a b : E3) :
    ellipticalSector a b =
      {w : E2 | ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ‖c₁ • a + c₂ • b‖ ≤ 1 ∧
        w = projXY (c₁ • a + c₂ • b)} := rfl

/-- Membership characterization for `ellipticalSector`. -/
@[simp, grind =]
theorem mem_ellipticalSector {a b : E3} {w : E2} :
    w ∈ ellipticalSector a b ↔
      ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ‖c₁ • a + c₂ • b‖ ≤ 1 ∧
        w = projXY (c₁ • a + c₂ • b) := Iff.rfl

/-- For any `a, b` in `openHemisphere northPole`, the `xy`-projection of
`closedSphericalTriangle a b northPole` is `ellipticalSector a.1 b.1`. -/
theorem projXY_closedSphericalTriangle_eq_ellipticalSector {a b : Metric.sphere (0 : E3) 1}
    (ha : 0 < a.1 2) (hb : 0 < b.1 2) :
    projXY '' ((↑) '' closedSphericalTriangle a b northPole) = ellipticalSector a.1 b.1 := by
  ext w
  simp only [Set.mem_image, mem_closedSphericalTriangle, mem_ellipticalSector]
  constructor
  · rintro ⟨_, ⟨x, ⟨c₁, c₂, c₃, hc1, hc2, hc3, _, hx⟩, rfl⟩, rfl⟩
    set v : E3 := c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (northPole : E3)
    have hvn_pos : 0 < ‖v‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have h1 : ‖(x : E3)‖ = 1 := norm_eq_of_mem_sphere x
      rw [hx, h0, norm_zero, inv_zero, zero_smul, norm_zero] at h1
      norm_num at h1
    let d₁ : ℝ := ‖v‖⁻¹ * c₁
    let d₂ : ℝ := ‖v‖⁻¹ * c₂
    let d₃ : ℝ := ‖v‖⁻¹ * c₃
    have hx_eq : (x : E3) = d₁ • (a : E3) + d₂ • (b : E3) + d₃ • (northPole : E3) := by
      rw [hx]
      simp only [v, d₁, d₂, d₃, smul_add, smul_smul]
    let u : E3 := d₁ • (a : E3) + d₂ • (b : E3)
    have hd1 : 0 ≤ d₁ := mul_nonneg (inv_nonneg.mpr hvn_pos.le) hc1
    have hd2 : 0 ≤ d₂ := mul_nonneg (inv_nonneg.mpr hvn_pos.le) hc2
    have hd3 : 0 ≤ d₃ := mul_nonneg (inv_nonneg.mpr hvn_pos.le) hc3
    have hproj : projXY (x : E3) = projXY u := by
      rw [hx_eq]
      ext i
      fin_cases i <;> simp [u, northPole_def]
    have hx2 : (x : E3) 2 = u 2 + d₃ := by
      rw [hx_eq]
      simp [u, northPole_def]
    have hu2_nonneg : 0 ≤ u 2 := by
      dsimp [u]
      positivity
    have hu2_le : u 2 ^ 2 ≤ (x : E3) 2 ^ 2 := by
      have : u 2 ≤ (x : E3) 2 := by linarith
      nlinarith
    have hnorm_u : ‖u‖ ^ 2 ≤ 1 := by
      calc ‖u‖ ^ 2 = ‖projXY u‖ ^ 2 + u 2 ^ 2 := (norm_sq_projXY_add_sq_apply_two u).symm
        _ ≤ ‖projXY (x : E3)‖ ^ 2 + (x : E3) 2 ^ 2 := by rw [← hproj]; linarith
        _ = ‖(x : E3)‖ ^ 2 := norm_sq_projXY_add_sq_apply_two (x : E3)
        _ = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
    exact ⟨d₁, d₂, hd1, hd2, by nlinarith [norm_nonneg u], hproj⟩
  · rintro ⟨c₁, c₂, hc1, hc2, hnorm_u, rfl⟩
    let u : E3 := c₁ • (a : E3) + c₂ • (b : E3)
    have hball : projXY u ∈ Metric.ball (0 : E2) 1 := by
      rw [mem_ball_zero_iff]
      rcases eq_or_lt_of_le (add_nonneg hc1 hc2) with h0 | hpos
      · have hc1' : c₁ = 0 := by linarith
        have hc2' : c₂ = 0 := by linarith
        have hu0 : u = 0 := by simp [u, hc1', hc2']
        have hproj0 : projXY u = 0 := by ext i; fin_cases i <;> simp [hu0]
        rw [hproj0, norm_zero]
        norm_num
      · have hu2_pos : 0 < u 2 := by
          dsimp [u]
          have : 0 < c₁ * a.1 2 + c₂ * b.1 2 := by
            rcases lt_or_eq_of_le hc1 with h1 | h1
            · exact add_pos_of_pos_of_nonneg (mul_pos h1 ha) (mul_nonneg hc2 hb.le)
            · have h2 : 0 < c₂ := by linarith
              exact add_pos_of_nonneg_of_pos (mul_nonneg hc1 ha.le) (mul_pos h2 hb)
          simpa using this
        have hsq : ‖projXY u‖ ^ 2 + u 2 ^ 2 = ‖u‖ ^ 2 := norm_sq_projXY_add_sq_apply_two u
        have hu_sq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
        have hproj_sq : ‖projXY u‖ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hu2_pos]
        nlinarith [norm_nonneg (projXY u)]
    have hu2_nonneg : 0 ≤ u 2 := by
      dsimp [u]
      positivity
    have hu2_sq : u 2 ^ 2 ≤ 1 - ‖projXY u‖ ^ 2 := by
      have hsq : ‖projXY u‖ ^ 2 + u 2 ^ 2 = ‖u‖ ^ 2 := norm_sq_projXY_add_sq_apply_two u
      have hu_sq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      linarith
    have hu2_le_hemi : u 2 ≤ hemiHeight (projXY u) := by
      rw [hemiHeight_apply]
      calc u 2 = Real.sqrt (u 2 ^ 2) := (Real.sqrt_sq hu2_nonneg).symm
        _ ≤ Real.sqrt (1 - ‖projXY u‖ ^ 2) := Real.sqrt_le_sqrt hu2_sq
    let c₃ : ℝ := hemiHeight (projXY u) - u 2
    have hc3 : 0 ≤ c₃ := sub_nonneg.mpr hu2_le_hemi
    have hc_sum : 0 < c₁ + c₂ + c₃ := by
      rcases eq_or_lt_of_le (add_nonneg hc1 hc2) with h0 | hpos
      · have hc1' : c₁ = 0 := by linarith
        have hc2' : c₂ = 0 := by linarith
        have hu0 : u = 0 := by simp [u, hc1', hc2']
        have hproj0 : projXY u = 0 := by ext i; fin_cases i <;> simp [hu0]
        have hc3_one : c₃ = 1 := by dsimp [c₃]; rw [hproj0, hu0]; simp
        linarith
      · linarith
    let x : Metric.sphere (0 : E3) 1 := upperHemiSphereMap (projXY u)
    have hball' : projXY u ∈ Metric.closedBall (0 : E2) 1 := ball_subset_closedBall hball
    have hv_eq : c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (northPole : E3) = (x : E3) := by
      change c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (northPole : E3) =
        (upperHemiSphereMap (projXY u) : E3)
      rw [coe_upperHemiSphereMap_of_mem_closedBall hball']
      ext i
      fin_cases i
      · dsimp [u]; simp [northPole_def]
      · dsimp [u]; simp [northPole_def]
      · dsimp [c₃, u]; simp [northPole_def]
    have hx_norm : ‖c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (northPole : E3)‖ = 1 := by
      rw [hv_eq, norm_eq_of_mem_sphere x]
    refine ⟨(x : E3), ⟨x, ⟨c₁, c₂, c₃, hc1, hc2, hc3, hc_sum, ?_⟩, rfl⟩, ?_⟩
    · rw [hx_norm, inv_one, one_smul, hv_eq]
    · dsimp [x]
      rw [coe_upperHemiSphereMap_of_mem_closedBall hball', projXY_upperHemiMap]

/-- Circular unit-disc sector of opening angle `θ` (`0 ≤ φ ≤ θ`, `0 ≤ r ≤ 1`). -/
def circularSector (θ : ℝ) : Set E2 :=
  {q : E2 | ‖q‖ ≤ 1 ∧ 0 ≤ q 1 ∧ 0 ≤ Real.sin θ * q 0 - Real.cos θ * q 1}

/-- Definitional unfolding of `circularSector`. -/
theorem circularSector_def (θ : ℝ) :
    circularSector θ =
      {q : E2 | ‖q‖ ≤ 1 ∧ 0 ≤ q 1 ∧ 0 ≤ Real.sin θ * q 0 - Real.cos θ * q 1} := rfl

/-- Membership characterization for `circularSector`. -/
@[simp, grind =]
theorem mem_circularSector {θ : ℝ} {q : E2} :
    q ∈ circularSector θ ↔
      ‖q‖ ≤ 1 ∧ 0 ≤ q 1 ∧ 0 ≤ Real.sin θ * q 0 - Real.cos θ * q 1 := Iff.rfl

/-- Every `circularSector θ` is closed in `E2`. -/
theorem isClosed_circularSector (θ : ℝ) : IsClosed (circularSector θ) := by
  have h1 : IsClosed {q : E2 | ‖q‖ ≤ 1} := isClosed_le continuous_norm continuous_const
  have h2 : IsClosed {q : E2 | 0 ≤ q 1} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)
  have h3 : IsClosed {q : E2 | 0 ≤ Real.sin θ * q 0 - Real.cos θ * q 1} :=
    isClosed_le continuous_const ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).sub
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))
  exact h1.inter (h2.inter h3)

/-- Every `circularSector θ` is compact in `E2`. -/
theorem isCompact_circularSector (θ : ℝ) : IsCompact (circularSector θ) :=
  (isCompact_closedBall (0 : E2) 1).of_isClosed_subset (isClosed_circularSector θ)
    fun _ hq ↦ mem_closedBall_zero_iff.mpr hq.1

/-- Every `circularSector θ` is Borel measurable in `E2`. -/
theorem measurableSet_circularSector (θ : ℝ) : MeasurableSet (circularSector θ) :=
  (isClosed_circularSector θ).measurableSet

/-- Polar-coordinate characterization of `circularSector θ` for `0 < θ < π`. -/
theorem mem_circularSector_iff_polar {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) {q : E2} :
    q ∈ circularSector θ ↔
      ∃ r φ : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ φ ∧ φ ≤ θ ∧
        q = WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ] := by
  constructor
  · rintro ⟨hq_norm, hq1, hq_ang⟩
    by_cases hq0 : ‖q‖ = 0
    · have hq_zero : q = 0 := norm_eq_zero.mp hq0
      refine ⟨0, 0, le_rfl, zero_le_one, le_rfl, hθ0.le, ?_⟩
      ext i; fin_cases i <;> simp [hq_zero]
    · have hr_pos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)
      let r : ℝ := ‖q‖
      have hdiv_sq : (q 0 / r) ^ 2 + (q 1 / r) ^ 2 = 1 := by
        have hsq := norm_sq_e2 q
        have hr_ne : r ≠ 0 := hr_pos.ne'
        change (q 0 / r) ^ 2 + (q 1 / r) ^ 2 = 1
        field_simp
        nlinarith
      have hq0_bd : -1 ≤ q 0 / r ∧ q 0 / r ≤ 1 := by
        have hle : (q 0 / r) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q 1 / r)]
        exact abs_le.mp (by nlinarith [abs_nonneg (q 0 / r), sq_abs (q 0 / r)])
      let φ : ℝ := Real.arccos (q 0 / r)
      have hφ0 : 0 ≤ φ := Real.arccos_nonneg _
      have hφπ : φ ≤ Real.pi := Real.arccos_le_pi _
      have hcos : Real.cos φ = q 0 / r := Real.cos_arccos hq0_bd.1 hq0_bd.2
      have hsin : Real.sin φ = q 1 / r := by
        rw [Real.sin_arccos]
        have h1 : 1 - (q 0 / r) ^ 2 = (q 1 / r) ^ 2 := by linarith
        rw [h1, Real.sqrt_sq (div_nonneg hq1 hr_pos.le)]
      have hsin_diff : 0 ≤ Real.sin (θ - φ) := by
        rw [Real.sin_sub, hsin, hcos]
        calc Real.sin θ * (q 0 / r) - Real.cos θ * (q 1 / r)
            = (Real.sin θ * q 0 - Real.cos θ * q 1) / r := by ring
          _ ≥ 0 := div_nonneg hq_ang hr_pos.le
      have hφθ : φ ≤ θ := by
        by_contra hgt
        push Not at hgt
        have hneg : -(Real.pi) < θ - φ := by linarith
        have hlt0 : θ - φ < 0 := by linarith
        have hsin_neg : Real.sin (θ - φ) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hlt0 hneg
        linarith
      refine ⟨r, φ, hr_pos.le, hq_norm, hφ0, hφθ, ?_⟩
      ext i
      fin_cases i
      · change q 0 = r * Real.cos φ
        rw [hcos, mul_div_cancel₀ _ hr_pos.ne']
      · change q 1 = r * Real.sin φ
        rw [hsin, mul_div_cancel₀ _ hr_pos.ne']
  · rintro ⟨r, φ, hr0, hr1, hφ0, hφθ, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have hnorm_sq : ‖(WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ] : E2)‖ ^ 2 = r ^ 2 := by
        rw [norm_sq_e2]
        change (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2
        calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
            = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
          _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = r ^ 2 := mul_one _
      nlinarith [norm_nonneg (WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ] : E2), hr0, hr1]
    · change 0 ≤ r * Real.sin φ
      exact mul_nonneg hr0 (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (hφθ.trans hθπ.le))
    · change 0 ≤ Real.sin θ * (r * Real.cos φ) - Real.cos θ * (r * Real.sin φ)
      have hid : Real.sin θ * (r * Real.cos φ) - Real.cos θ * (r * Real.sin φ) =
          r * Real.sin (θ - φ) := by
        rw [Real.sin_sub]
        ring
      rw [hid]
      exact mul_nonneg hr0 (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hφθ) (by linarith))

/-- Unit vector orthogonal to `a` in `span ℝ {a, b}`, obtained by Gram–Schmidt normalization of
`b - ⟪a, b⟫ • a`. -/
def sectorOrthoVec (a b : E3) : E3 :=
  let v : E3 := b - ⟪a, b⟫ • a
  ‖v‖⁻¹ • v

/-- Definitional unfolding of `sectorOrthoVec`. -/
theorem sectorOrthoVec_def (a b : E3) :
    sectorOrthoVec a b = ‖b - ⟪a, b⟫ • a‖⁻¹ • (b - ⟪a, b⟫ • a) := rfl

private lemma sectorOrthoVec_props {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hli : LinearIndependent ℝ ![a, b]) :
    ⟪a, sectorOrthoVec a b⟫ = 0 ∧ ‖sectorOrthoVec a b‖ = 1 ∧
      let θ₀ := InnerProductGeometry.angle a b
      0 < θ₀ ∧ θ₀ < Real.pi ∧
        0 < Real.sin θ₀ ∧
        Real.cos θ₀ = ⟪a, b⟫ ∧
        Real.sin θ₀ = ‖b - ⟪a, b⟫ • a‖ ∧
        sectorOrthoVec a b = (Real.sin θ₀)⁻¹ • (b - Real.cos θ₀ • a) := by
  let v : E3 := b - ⟪a, b⟫ • a
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcomb : ∑ i : Fin 2, ![-⟪a, b⟫, (1 : ℝ)] i • ![a, b] i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
      rw [show -⟪a, b⟫ • a + b = v by dsimp [v]; module]
      exact h0
    have hc1 := Fintype.linearIndependent_iff.mp hli ![-⟪a, b⟫, 1] hcomb 1
    simp at hc1
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have ha2 : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hb2 : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have horth : ⟪a, sectorOrthoVec a b⟫ = 0 := by
    change ⟪a, ‖v‖⁻¹ • v⟫ = 0
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, ha2, mul_one, sub_self,
      mul_zero]
  have hnorm_ortho : ‖sectorOrthoVec a b‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  let θ₀ := InnerProductGeometry.angle a b
  have hcos : Real.cos θ₀ = ⟪a, b⟫ := by
    rw [InnerProductGeometry.cos_angle, ha, hb, mul_one, div_one]
  have hv_sq : ‖v‖ ^ 2 = 1 - ⟪a, b⟫ ^ 2 := by
    dsimp [v]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hb2, ha2, real_inner_comm b a]
    ring
  have hsin_nonneg : 0 ≤ Real.sin θ₀ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg a b)
      (InnerProductGeometry.angle_le_pi a b)
  have hsin_sq : Real.sin θ₀ ^ 2 = ‖v‖ ^ 2 := by
    have hcs := Real.sin_sq_add_cos_sq θ₀
    rw [hcos] at hcs
    linarith
  have hsin_eq : Real.sin θ₀ = ‖v‖ := eq_of_sq_eq_nonneg hsin_nonneg hv_pos.le hsin_sq
  have hsin_pos : 0 < Real.sin θ₀ := hsin_eq ▸ hv_pos
  have hθ0 : 0 < θ₀ := by
    by_contra hle
    have h0 : θ₀ = 0 := le_antisymm (not_lt.mp hle) (InnerProductGeometry.angle_nonneg a b)
    rw [h0, Real.sin_zero] at hsin_pos
    exact lt_irrefl 0 hsin_pos
  have hθπ : θ₀ < Real.pi := by
    by_contra hle
    have hpi : θ₀ = Real.pi := le_antisymm (InnerProductGeometry.angle_le_pi a b) (not_lt.mp hle)
    rw [hpi, Real.sin_pi] at hsin_pos
    exact lt_irrefl 0 hsin_pos
  refine ⟨horth, hnorm_ortho, hθ0, hθπ, hsin_pos, hcos, hsin_eq, ?_⟩
  rw [hsin_eq, hcos]
  rfl

/-- Isometric linear parametrization `E2 →ₗ[ℝ] E3` of `span ℝ {a, b}` sending `(q 0, q 1)` to
`q 0 • a + q 1 • sectorOrthoVec a b`. -/
def sectorPlaneMap (a b : E3) : E2 →ₗ[ℝ] E3 where
  toFun q := q 0 • a + q 1 • sectorOrthoVec a b
  map_add' q r := by
    simp only [WithLp.ofLp_add, Pi.add_apply, add_smul]
    abel
  map_smul' c q := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]

/-- Definitional unfolding of `sectorPlaneMap`. -/
theorem sectorPlaneMap_def (a b : E3) (q : E2) :
    sectorPlaneMap a b q = q 0 • a + q 1 • sectorOrthoVec a b := rfl

/-- Evaluation formula for `sectorPlaneMap`. -/
@[simp, grind =]
theorem sectorPlaneMap_apply (a b : E3) (q : E2) :
    sectorPlaneMap a b q = q 0 • a + q 1 • sectorOrthoVec a b := rfl

/-- `sectorPlaneMap a b` preserves Euclidean norms whenever `‖a‖ = 1`, `‖b‖ = 1`, and
`LinearIndependent ℝ ![a, b]`. -/
theorem norm_sectorPlaneMap {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hli : LinearIndependent ℝ ![a, b]) (q : E2) :
    ‖sectorPlaneMap a b q‖ = ‖q‖ := by
  have ⟨horth, hnorm_o, _⟩ := sectorOrthoVec_props ha hb hli
  have ha2 : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have ho2 : ⟪sectorOrthoVec a b, sectorOrthoVec a b⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm_o, one_pow]
  have horth' : ⟪sectorOrthoVec a b, a⟫ = 0 := by rw [real_inner_comm]; exact horth
  refine eq_of_sq_eq_nonneg (norm_nonneg _) (norm_nonneg _) ?_
  rw [← real_inner_self_eq_norm_sq, sectorPlaneMap_apply, inner_add_left, inner_add_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, ha2, horth, horth', ho2, norm_sq_e2]
  ring

/-- Planar linear transformation `E2 →ₗ[ℝ] E2` mapping `circularSector (angle a b)` onto
`ellipticalSector a b`. -/
def linearSectorMap (a b : E3) : E2 →ₗ[ℝ] E2 :=
  projXYLinear.comp (sectorPlaneMap a b)

/-- Definitional unfolding of `linearSectorMap`. -/
theorem linearSectorMap_def (a b : E3) :
    linearSectorMap a b = projXYLinear.comp (sectorPlaneMap a b) := rfl

/-- Evaluation formula for `linearSectorMap`. -/
@[simp, grind =]
theorem linearSectorMap_apply (a b : E3) (q : E2) :
    linearSectorMap a b q = projXY (sectorPlaneMap a b q) := rfl

/-- `linearSectorMap a b` maps `circularSector (InnerProductGeometry.angle a b)` bijectively onto
`ellipticalSector a b`. -/
theorem linearSectorMap_image_circularSector {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hli : LinearIndependent ℝ ![a, b]) :
    linearSectorMap a b '' circularSector (InnerProductGeometry.angle a b) =
      ellipticalSector a b := by
  have ⟨_, _, _, _, hsin_pos, hcos, _, hortho_eq⟩ := sectorOrthoVec_props ha hb hli
  set θ₀ := InnerProductGeometry.angle a b
  ext w
  simp only [Set.mem_image, mem_circularSector, mem_ellipticalSector]
  constructor
  · rintro ⟨q, ⟨hq_norm, hq1, hq_ang⟩, rfl⟩
    let c₁ : ℝ := (Real.sin θ₀)⁻¹ * (Real.sin θ₀ * q 0 - Real.cos θ₀ * q 1)
    let c₂ : ℝ := (Real.sin θ₀)⁻¹ * q 1
    have hc1 : 0 ≤ c₁ := mul_nonneg (inv_nonneg.mpr hsin_pos.le) hq_ang
    have hc2 : 0 ≤ c₂ := mul_nonneg (inv_nonneg.mpr hsin_pos.le) hq1
    have hvec : sectorPlaneMap a b q = c₁ • a + c₂ • b := by
      rw [sectorPlaneMap_apply, hortho_eq, smul_smul, smul_sub, smul_smul]
      have hne : Real.sin θ₀ ≠ 0 := hsin_pos.ne'
      have hcoef : q 0 - q 1 * (Real.sin θ₀)⁻¹ * Real.cos θ₀ = c₁ := by
        dsimp [c₁]; field_simp
      rw [show q 0 • a + ((q 1 * (Real.sin θ₀)⁻¹) • b - (q 1 * (Real.sin θ₀)⁻¹ * Real.cos θ₀) • a) =
          (q 0 - q 1 * (Real.sin θ₀)⁻¹ * Real.cos θ₀) • a + (q 1 * (Real.sin θ₀)⁻¹) • b by module,
        hcoef, show q 1 * (Real.sin θ₀)⁻¹ = c₂ by dsimp [c₂]; ring]
    have hnorm_vec : ‖c₁ • a + c₂ • b‖ ≤ 1 := by
      rw [← hvec, norm_sectorPlaneMap ha hb hli]
      exact hq_norm
    exact ⟨c₁, c₂, hc1, hc2, hnorm_vec, by rw [linearSectorMap_apply, hvec]⟩
  · rintro ⟨c₁, c₂, hc1, hc2, hnorm_vec, rfl⟩
    let q : E2 := WithLp.toLp 2 ![c₁ + Real.cos θ₀ * c₂, Real.sin θ₀ * c₂]
    have hvec : sectorPlaneMap a b q = c₁ • a + c₂ • b := by
      rw [sectorPlaneMap_apply, hortho_eq]
      have hq0 : q 0 = c₁ + Real.cos θ₀ * c₂ := rfl
      have hq1 : q 1 = Real.sin θ₀ * c₂ := rfl
      rw [hq0, hq1, smul_smul, smul_sub, smul_smul]
      have hne : Real.sin θ₀ ≠ 0 := hsin_pos.ne'
      have hs1 : Real.sin θ₀ * c₂ * (Real.sin θ₀)⁻¹ = c₂ := by
        rw [mul_comm (Real.sin θ₀) c₂, mul_inv_cancel_right₀ hne]
      rw [hs1]
      module
    have hq_norm : ‖q‖ ≤ 1 := by
      rw [← norm_sectorPlaneMap ha hb hli q, hvec]
      exact hnorm_vec
    have hq1 : 0 ≤ q 1 := by
      change 0 ≤ Real.sin θ₀ * c₂
      exact mul_nonneg hsin_pos.le hc2
    have hq_ang : 0 ≤ Real.sin θ₀ * q 0 - Real.cos θ₀ * q 1 := by
      change 0 ≤ Real.sin θ₀ * (c₁ + Real.cos θ₀ * c₂) - Real.cos θ₀ * (Real.sin θ₀ * c₂)
      calc Real.sin θ₀ * (c₁ + Real.cos θ₀ * c₂) - Real.cos θ₀ * (Real.sin θ₀ * c₂)
          = Real.sin θ₀ * c₁ := by ring
        _ ≥ 0 := mul_nonneg hsin_pos.le hc1
    exact ⟨q, ⟨hq_norm, hq1, hq_ang⟩, by rw [linearSectorMap_apply, hvec]⟩

/-- When `LinearIndependent ℝ ![a, b, northPole.1]` and `‖a‖ = 1`, `‖b‖ = 1`, the planar
transformation `linearSectorMap a b` has nonzero determinant. -/
theorem det_linearSectorMap_ne_zero {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hli : LinearIndependent ℝ ![a, b, (northPole : E3)]) :
    LinearMap.det (linearSectorMap a b) ≠ 0 := by
  have hli2 : LinearIndependent ℝ ![a, b] := by
    have h := hli.comp Fin.castSucc (Fin.castSucc_injective 2)
    rwa [show (![a, b, (northPole : E3)] ∘ Fin.castSucc : Fin 2 → E3) = ![a, b] by
      ext i; fin_cases i <;> rfl] at h
  have ⟨_, _, _, _, hsin_pos, hcos, _, hortho_eq⟩ := sectorOrthoVec_props ha hb hli2
  have hker : LinearMap.ker (linearSectorMap a b) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro q hq
    have hproj : projXY (sectorPlaneMap a b q) = 0 := hq
    let u : E3 := sectorPlaneMap a b q
    have hu0 : u 0 = 0 := congrArg (fun v : E2 ↦ v 0) hproj
    have hu1 : u 1 = 0 := congrArg (fun v : E2 ↦ v 1) hproj
    have hu_eq : u = u 2 • (northPole : E3) := by
      ext i
      fin_cases i
      · change u 0 = (u 2 • (northPole : E3)) 0; rw [hu0]; simp [northPole_def]
      · change u 1 = (u 2 • (northPole : E3)) 1; rw [hu1]; simp [northPole_def]
      · change u 2 = (u 2 • (northPole : E3)) 2; simp [northPole_def]
    let d₁ : ℝ := q 0 - q 1 * (Real.sin (InnerProductGeometry.angle a b))⁻¹ * Real.cos
      (InnerProductGeometry.angle a b)
    let d₂ : ℝ := q 1 * (Real.sin (InnerProductGeometry.angle a b))⁻¹
    have hu_ab : u = d₁ • a + d₂ • b := by
      dsimp only [u, d₁, d₂]
      rw [sectorPlaneMap_apply, hortho_eq, smul_smul, smul_sub, smul_smul]
      module
    have hcomb : ∑ i : Fin 3, ![d₁, d₂, -u 2] i • ![a, b, (northPole : E3)] i = 0 := by
      rw [Fin.sum_univ_three]
      change d₁ • a + d₂ • b + (-u 2) • (northPole : E3) = 0
      have hN2 : (northPole : E3) 2 = 1 := rfl
      rw [← hu_ab, hu_eq]
      change u 2 • (northPole : E3) + -(u 2 * (northPole : E3) 2) • (northPole : E3) = 0
      rw [hN2, mul_one, neg_smul, add_neg_cancel]
    have hc := Fintype.linearIndependent_iff.mp hli ![d₁, d₂, -u 2] hcomb
    have hc0 : d₁ = 0 := hc 0
    have hc1 : d₂ = 0 := hc 1
    have hq1 : q 1 = 0 := by
      dsimp [d₂] at hc1
      exact (mul_eq_zero.mp hc1).resolve_right (inv_ne_zero hsin_pos.ne')
    have hq0 : q 0 = 0 := by
      dsimp [d₁] at hc0
      rw [hq1, zero_mul, zero_mul, sub_zero] at hc0
      exact hc0
    ext i
    fin_cases i <;> simp [hq0, hq1]
  have hunit : IsUnit (linearSectorMap a b) := (LinearMap.isUnit_iff_ker_eq_bot _).mpr hker
  exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- Under `‖a‖ = 1`, `‖b‖ = 1`, and `LinearIndependent ℝ ![a, b]`, `ellipticalSector a b` is
compact in `E2`. -/
theorem isCompact_ellipticalSector {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hli : LinearIndependent ℝ ![a, b]) : IsCompact (ellipticalSector a b) := by
  rw [← linearSectorMap_image_circularSector ha hb hli]
  exact (isCompact_circularSector _).image
    (linearSectorMap a b).continuous_of_finiteDimensional

/-- Under `‖a‖ = 1`, `‖b‖ = 1`, and `LinearIndependent ℝ ![a, b]`, `ellipticalSector a b` is Borel
measurable in `E2`. -/
theorem measurableSet_ellipticalSector {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hli : LinearIndependent ℝ ![a, b]) : MeasurableSet (ellipticalSector a b) :=
  (isCompact_ellipticalSector ha hb hli).isClosed.measurableSet

/-- **Jacobian scaling of integrals over an elliptical sector**:
`∫ w in ellipticalSector a b, f w = |det (linearSectorMap a b)| * ∫ q in circularSector θ, f (L q)`.
-/
theorem setIntegral_ellipticalSector_eq_abs_det_mul_circularSector {a b : E3}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hli : LinearIndependent ℝ ![a, b, (northPole : E3)])
    (f : E2 → ℝ) :
    ∫ w in ellipticalSector a b, f w ∂volume =
      |LinearMap.det (linearSectorMap a b)| *
        ∫ q in circularSector (InnerProductGeometry.angle a b),
          f (linearSectorMap a b q) ∂volume := by
  have hli2 : LinearIndependent ℝ ![a, b] := by
    have h := hli.comp Fin.castSucc (Fin.castSucc_injective 2)
    rwa [show (![a, b, (northPole : E3)] ∘ Fin.castSucc : Fin 2 → E3) = ![a, b] by
      ext i; fin_cases i <;> rfl] at h
  have hdet : LinearMap.det (linearSectorMap a b) ≠ 0 := det_linearSectorMap_ne_zero ha hb hli
  have hunit : IsUnit (linearSectorMap a b) := (LinearMap.isUnit_iff_isUnit_det _).mpr hdet.isUnit
  have hbij : Function.Bijective (linearSectorMap a b) := (Module.End.isUnit_iff _).mp hunit
  let e : E2 ≃L[ℝ] E2 :=
    (LinearEquiv.ofBijective (linearSectorMap a b) hbij).toContinuousLinearEquiv
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmap : Measure.map e (volume : Measure E2) =
      ENNReal.ofReal |(LinearMap.det (linearSectorMap a b))⁻¹| • (volume : Measure E2) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hpre : e ⁻¹' ellipticalSector a b = circularSector (InnerProductGeometry.angle a b) := by
    rw [← linearSectorMap_image_circularSector ha hb hli2]
    exact e.injective.preimage_image _
  have hint_map :
      ∫ w in ellipticalSector a b, f w ∂Measure.map e volume =
        ∫ q in circularSector (InnerProductGeometry.angle a b),
          f (linearSectorMap a b q) ∂volume := by
    rw [hemb.setIntegral_map, hpre]
    rfl
  rw [hmap, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv] at hint_map
  have hdet_pos : 0 < |LinearMap.det (linearSectorMap a b)| := abs_pos.mpr hdet
  calc ∫ w in ellipticalSector a b, f w ∂volume
      = |LinearMap.det (linearSectorMap a b)| *
          (|LinearMap.det (linearSectorMap a b)|⁻¹ *
            ∫ w in ellipticalSector a b, f w ∂volume) := by
          rw [← mul_assoc, mul_inv_cancel₀ hdet_pos.ne', one_mul]
    _ = |LinearMap.det (linearSectorMap a b)| *
          ∫ q in circularSector (InnerProductGeometry.angle a b),
            f (linearSectorMap a b q) ∂volume := by
          rw [hint_map]

private lemma totalDegree_sum_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) {d : ℕ}
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_prod_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ)
    {d : ι → ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ d i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (hf a (Finset.mem_insert_self _ _))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_eval₂_C_le {σ τ : Type*} (g : σ → MvPolynomial τ ℝ) {k : ℕ}
    (hg : ∀ i : σ, (g i).totalDegree ≤ k) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.eval₂ MvPolynomial.C g p).totalDegree ≤ k * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [MvPolynomial.eval₂_sum]
  refine totalDegree_sum_le p.support _ fun m hm ↦ ?_
  rw [MvPolynomial.eval₂_monomial]
  let c : MvPolynomial τ ℝ := MvPolynomial.C (p.coeff m)
  have hC : c.totalDegree = 0 := MvPolynomial.totalDegree_C _
  have hpow (i : σ) (_ : i ∈ m.support) : (g i ^ m i).totalDegree ≤ k * m i :=
    ((MvPolynomial.totalDegree_pow (g i) (m i)).trans
      (Nat.mul_le_mul_left (m i) (hg i))).trans_eq (mul_comm _ _)
  calc (c * m.prod fun i e ↦ g i ^ e).totalDegree
      ≤ c.totalDegree + (∏ i ∈ m.support, g i ^ m i).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ m.support, k * m i :=
        Nat.add_le_add hC.le (totalDegree_prod_le m.support _ hpow)
    _ = k * m.sum fun _ c ↦ c := by
        rw [zero_add, Finsupp.sum, Finset.mul_sum]
    _ ≤ k * p.totalDegree :=
        Nat.mul_le_mul_left k (MvPolynomial.le_totalDegree hm)

/-- **Affine pushforward of circular-sector polynomial cubature to elliptical sectors**: mapping
nodes by `linearSectorMap a b` and scaling weights by `|det (linearSectorMap a b)|` turns a
positive degree-`d` exact bivariate polynomial cubature rule on `circularSector (angle a b)` into
a positive degree-`d` exact bivariate polynomial cubature rule on `ellipticalSector a b`. -/
theorem ellipticalSector_cubature_of_circularSector {κ : Type*} [Fintype κ] {a b : E3}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hli : LinearIndependent ℝ ![a, b, (northPole : E3)])
    (d : ℕ) (nodes : κ → E2) (weights : κ → ℝ)
    (hpos : ∀ k : κ, 0 < weights k)
    (hnodes : ∀ k : κ, nodes k ∈ circularSector (InnerProductGeometry.angle a b))
    (hexact : ∀ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ d →
      ∑ k : κ, weights k * MvPolynomial.eval (nodes k) q =
        ∫ y in circularSector (InnerProductGeometry.angle a b), MvPolynomial.eval y q ∂volume) :
    let L := linearSectorMap a b
    let nodes' : κ → E2 := fun k ↦ L (nodes k)
    let weights' : κ → ℝ := fun k ↦ |LinearMap.det L| * weights k
    (∀ k : κ, 0 < weights' k) ∧
      (∀ k : κ, nodes' k ∈ ellipticalSector a b) ∧
      (∀ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ d →
        ∑ k : κ, weights' k * MvPolynomial.eval (nodes' k) p =
          ∫ w in ellipticalSector a b, MvPolynomial.eval w p ∂volume) := by
  have hli2 : LinearIndependent ℝ ![a, b] := by
    have h := hli.comp Fin.castSucc (Fin.castSucc_injective 2)
    rwa [show (![a, b, (northPole : E3)] ∘ Fin.castSucc : Fin 2 → E3) = ![a, b] by
      ext i; fin_cases i <;> rfl] at h
  intro L nodes' weights'
  have hdet_pos : 0 < |LinearMap.det L| := abs_pos.mpr (det_linearSectorMap_ne_zero ha hb hli)
  refine ⟨fun k ↦ mul_pos hdet_pos (hpos k), fun k ↦ ?_, fun p hp ↦ ?_⟩
  · dsimp [nodes', L]
    rw [← linearSectorMap_image_circularSector ha hb hli2]
    exact ⟨nodes k, hnodes k, rfl⟩
  · let e₀ : E2 := EuclideanSpace.single (0 : Fin 2) 1
    let e₁ : E2 := EuclideanSpace.single (1 : Fin 2) 1
    let g : Fin 2 → MvPolynomial (Fin 2) ℝ := fun j ↦
      MvPolynomial.C (L e₀ j) * MvPolynomial.X 0 + MvPolynomial.C (L e₁ j) * MvPolynomial.X 1
    have hg_deg (j : Fin 2) : (g j).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have hL_eval (y : E2) (j : Fin 2) : MvPolynomial.eval y (g j) = L y j := by
      have hy : y = y 0 • e₀ + y 1 • e₁ := by
        ext i
        fin_cases i <;> simp [e₀, e₁]
      conv_rhs => rw [hy, map_add, map_smul, map_smul]
      simp [g, mul_comm]
    let q : MvPolynomial (Fin 2) ℝ := MvPolynomial.eval₂ MvPolynomial.C g p
    have hq_deg : q.totalDegree ≤ d :=
      (totalDegree_eval₂_C_le g hg_deg p).trans (by simpa using hp)
    have hq_eval (y : E2) : MvPolynomial.eval y q = MvPolynomial.eval (L y) p := by
      rw [MvPolynomial.eval_eval₂]
      conv_rhs => rw [← MvPolynomial.eval₂_id p]
      congr 1
      · ext x; simp
      · ext j; exact hL_eval y j
    rw [setIntegral_ellipticalSector_eq_abs_det_mul_circularSector ha hb hli]
    have hint_eq :
        ∫ y in circularSector (InnerProductGeometry.angle a b), MvPolynomial.eval (L y) p ∂volume =
          ∫ y in circularSector (InnerProductGeometry.angle a b), MvPolynomial.eval y q ∂volume :=
      setIntegral_congr_fun (measurableSet_circularSector _) fun y _ ↦ (hq_eval y).symm
    rw [hint_eq, ← hexact q hq_deg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [weights', nodes']
    rw [hq_eval]
    ring

private lemma northPole_eq_posCone_lincomb {a b c : Metric.sphere (0 : E3) 1}
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1])
    (hN : northPole ∈ InnerProductGeometry.sphericalTriangle a b c) :
    ∃ β₁ β₂ β₃ : ℝ, 0 < β₁ ∧ 0 < β₂ ∧ 0 < β₃ ∧
      (northPole : E3) = β₁ • a.1 + β₂ • b.1 + β₃ • c.1 := by
  rw [sphericalTriangle_eq_posCone hli, mem_ofPred_eq] at hN
  rcases hN with ⟨α₁, α₂, α₃, hα1, hα2, hα3, hN_eq⟩
  let vN : E3 := α₁ • a.1 + α₂ • b.1 + α₃ • c.1
  have hvN_eq : vN = α₁ • a.1 + α₂ • b.1 + α₃ • c.1 := rfl
  have hvN_ne : vN ≠ 0 := fun h0 ↦ by
    have h1 : ‖(northPole : E3)‖ = 1 := norm_eq_of_mem_sphere northPole
    rw [← hvN_eq] at hN_eq
    rw [hN_eq, h0, norm_zero, inv_zero, zero_smul, norm_zero] at h1
    norm_num at h1
  have hvn_pos : 0 < ‖vN‖ := norm_pos_iff.mpr hvN_ne
  refine ⟨‖vN‖⁻¹ * α₁, ‖vN‖⁻¹ * α₂, ‖vN‖⁻¹ * α₃,
    mul_pos (inv_pos.mpr hvn_pos) hα1, mul_pos (inv_pos.mpr hvn_pos) hα2,
    mul_pos (inv_pos.mpr hvn_pos) hα3, ?_⟩
  rw [hN_eq]
  simp only [vN, smul_add, smul_smul]

private lemma linearIndependent_pair_northPole_of_posCone {a b c : Metric.sphere (0 : E3) 1}
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1])
    (hN : northPole ∈ InnerProductGeometry.sphericalTriangle a b c) :
    LinearIndependent ℝ ![a.1, b.1, (northPole : E3)] := by
  rcases northPole_eq_posCone_lincomb hli hN with ⟨β₁, β₂, β₃, _, _, hβ3_pos, hN_lin⟩
  have hβ3 : β₃ ≠ 0 := hβ3_pos.ne'
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcomb : (g 0 + g 2 * β₁) • a.1 + (g 1 + g 2 * β₂) • b.1 + (g 2 * β₃) • c.1 = 0 := by
    calc (g 0 + g 2 * β₁) • a.1 + (g 1 + g 2 * β₂) • b.1 + (g 2 * β₃) • c.1
        = g 0 • a.1 + g 1 • b.1 + g 2 • (β₁ • a.1 + β₂ • b.1 + β₃ • c.1) := by module
      _ = g 0 • a.1 + g 1 • b.1 + g 2 • (northPole : E3) := by rw [← hN_lin]
      _ = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hg
  have hcomb' :
      ∑ i : Fin 3, ![g 0 + g 2 * β₁, g 1 + g 2 * β₂, g 2 * β₃] i • ![a.1, b.1, c.1] i = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hcomb
  have hcoeff := Fintype.linearIndependent_iff.mp hli _ hcomb'
  have hc2 : g 2 * β₃ = 0 := hcoeff 2
  have hg2 : g 2 = 0 := (mul_eq_zero.mp hc2).resolve_right hβ3
  have hc0 : g 0 + g 2 * β₁ = 0 := hcoeff 0
  have hc1 : g 1 + g 2 * β₂ = 0 := hcoeff 1
  have hg0 : g 0 = 0 := by rw [hg2, zero_mul, add_zero] at hc0; exact hc0
  have hg1 : g 1 = 0 := by rw [hg2, zero_mul, add_zero] at hc1; exact hc1
  intro i
  fin_cases i <;> simp [hg0, hg1, hg2]

private lemma closedSphericalTriangle_subset_of_northPole {a b c : Metric.sphere (0 : E3) 1}
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1])
    (hN : northPole ∈ InnerProductGeometry.sphericalTriangle a b c) :
    closedSphericalTriangle a b northPole ⊆ closedSphericalTriangle a b c := by
  rcases northPole_eq_posCone_lincomb hli hN with ⟨β₁, β₂, β₃, hβ1, hβ2, hβ3, hN_lin⟩
  rintro x ⟨c₁, c₂, c₃, hc1, hc2, hc3, hcsum, hx⟩
  refine ⟨c₁ + c₃ * β₁, c₂ + c₃ * β₂, c₃ * β₃, by positivity, by positivity, by positivity, ?_, ?_⟩
  · rcases eq_or_lt_of_le hc3 with rfl | hc3_pos
    · linarith
    · positivity
  · rw [hx]
    have hv_eq : c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (northPole : E3) =
        (c₁ + c₃ * β₁) • (a : E3) + (c₂ + c₃ * β₂) • (b : E3) + (c₃ * β₃) • (c : E3) := by
      rw [hN_lin]
      module
    rw [hv_eq]

private lemma closedSphericalTriangle_inter_pair_measure_zero {a b c : Metric.sphere (0 : E3) 1}
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1])
    (hN : northPole ∈ InnerProductGeometry.sphericalTriangle a b c) :
    (volume : Measure E3).toSphere
        (closedSphericalTriangle a b northPole ∩ closedSphericalTriangle b c northPole) = 0 := by
  rcases northPole_eq_posCone_lincomb hli hN with ⟨β₁, β₂, β₃, hβ1, _, hβ3, hN_lin⟩
  have hli_abN := linearIndependent_pair_northPole_of_posCone hli hN
  have hli_bN : LinearIndependent ℝ ![b.1, (northPole : E3)] := by
    have h := hli_abN.comp ![1, 2] fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rwa [show (![a.1, b.1, (northPole : E3)] ∘ ![1, 2] : Fin 2 → E3) =
      ![b.1, (northPole : E3)] by ext i; fin_cases i <;> rfl] at h
  let n : E3 := b.1.cross (northPole : E3)
  have hn_ne : n ≠ 0 := EuclideanSpace.cross_ne_zero_iff_linearIndependent.mpr hli_bN
  have hsub : closedSphericalTriangle a b northPole ∩ closedSphericalTriangle b c northPole ⊆
      {x : Metric.sphere (0 : E3) 1 | ⟪(x : E3), n⟫ = 0} := by
    rintro x ⟨⟨c₁, c₂, c₃, hc1, hc2, hc3, _, hx1⟩, ⟨e₁, e₂, e₃, he1, he2, he3, _, hx2⟩⟩
    set v₁ : E3 := c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (northPole : E3)
    set v₂ : E3 := e₁ • (b : E3) + e₂ • (c : E3) + e₃ • (northPole : E3)
    have hv1_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr fun h0 ↦ by
      have h1 := norm_eq_of_mem_sphere x
      rw [hx1, h0, norm_zero, inv_zero, zero_smul, norm_zero] at h1
      norm_num at h1
    have hv2_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr fun h0 ↦ by
      have h1 := norm_eq_of_mem_sphere x
      rw [hx2, h0, norm_zero, inv_zero, zero_smul, norm_zero] at h1
      norm_num at h1
    let d₁ := ‖v₁‖⁻¹ * c₁
    let d₂ := ‖v₁‖⁻¹ * c₂
    let d₃ := ‖v₁‖⁻¹ * c₃
    let f₁ := ‖v₂‖⁻¹ * e₁
    let f₂ := ‖v₂‖⁻¹ * e₂
    let f₃ := ‖v₂‖⁻¹ * e₃
    have hx_d : (x : E3) = (d₁ + d₃ * β₁) • a.1 + (d₂ + d₃ * β₂) • b.1 + (d₃ * β₃) • c.1 := by
      rw [hx1]
      dsimp [v₁, d₁, d₂, d₃]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, hN_lin]
      module
    have hx_f : (x : E3) = (f₃ * β₁) • a.1 + (f₁ + f₃ * β₂) • b.1 + (f₂ + f₃ * β₃) • c.1 := by
      rw [hx2]
      dsimp [v₂, f₁, f₂, f₃]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, hN_lin]
      module
    have hdiff : ∑ i : Fin 3,
        ![(d₁ + d₃ * β₁) - f₃ * β₁, (d₂ + d₃ * β₂) - (f₁ + f₃ * β₂),
          d₃ * β₃ - (f₂ + f₃ * β₃)] i • ![a.1, b.1, c.1] i = 0 := by
      calc ∑ i : Fin 3,
            ![(d₁ + d₃ * β₁) - f₃ * β₁, (d₂ + d₃ * β₂) - (f₁ + f₃ * β₂),
              d₃ * β₃ - (f₂ + f₃ * β₃)] i • ![a.1, b.1, c.1] i
          = ((d₁ + d₃ * β₁) • a.1 + (d₂ + d₃ * β₂) • b.1 + (d₃ * β₃) • c.1) -
              ((f₃ * β₁) • a.1 + (f₁ + f₃ * β₂) • b.1 + (f₂ + f₃ * β₃) • c.1) := by
            rw [Fin.sum_univ_three]
            change ((d₁ + d₃ * β₁) - f₃ * β₁) • a.1 +
              ((d₂ + d₃ * β₂) - (f₁ + f₃ * β₂)) • b.1 + (d₃ * β₃ - (f₂ + f₃ * β₃)) • c.1 = _
            module
        _ = (x : E3) - (x : E3) := by rw [← hx_d, ← hx_f]
        _ = 0 := sub_self _
    have hzero := Fintype.linearIndependent_iff.mp hli _ hdiff
    have h0 : d₁ + d₃ * β₁ = f₃ * β₁ := sub_eq_zero.mp (hzero 0)
    have h2 : d₃ * β₃ = f₂ + f₃ * β₃ := sub_eq_zero.mp (hzero 2)
    have hd1_nonneg : 0 ≤ d₁ := mul_nonneg (inv_nonneg.mpr hv1_pos.le) hc1
    have hf2_nonneg : 0 ≤ f₂ := mul_nonneg (inv_nonneg.mpr hv2_pos.le) he2
    have hle1 : d₃ ≤ f₃ := by nlinarith
    have hle2 : f₃ ≤ d₃ := by nlinarith
    have hd3_eq : d₃ = f₃ := le_antisymm hle1 hle2
    have hd1_zero : d₁ = 0 := by rw [hd3_eq] at h0; linarith
    have hx_bN : (x : E3) = d₂ • b.1 + d₃ • (northPole : E3) := by
      rw [hx1]
      dsimp [v₁, d₁, d₂, d₃]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      change d₁ • a.1 + d₂ • b.1 + d₃ • (northPole : E3) = d₂ • b.1 + d₃ • (northPole : E3)
      rw [hd1_zero, zero_smul, zero_add]
    rw [mem_ofPred_eq, hx_bN, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp [n]
  exact measure_mono_null hsub (InnerProductGeometry.toSphere_volume_greatCircle_eq_zero hn_ne)

/-- Decomposition of a closed spherical triangle containing `northPole` into the union of the three
sector triangles `△(a, b, N)`, `△(b, c, N)`, and `△(c, a, N)`. -/
theorem closedSphericalTriangle_eq_union_northPole {a b c : Metric.sphere (0 : E3) 1}
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1])
    (hN : northPole ∈ InnerProductGeometry.sphericalTriangle a b c) :
    closedSphericalTriangle a b c =
      closedSphericalTriangle a b northPole ∪
        closedSphericalTriangle b c northPole ∪
        closedSphericalTriangle c a northPole := by
  have hli_bca : LinearIndependent ℝ ![b.1, c.1, a.1] := by
    have h := hli.comp ![1, 2, 0] fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rwa [show (![a.1, b.1, c.1] ∘ ![1, 2, 0] : Fin 3 → E3) = ![b.1, c.1, a.1] by
      ext i; fin_cases i <;> rfl] at h
  have hli_cab : LinearIndependent ℝ ![c.1, a.1, b.1] := by
    have h := hli.comp ![2, 0, 1] fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rwa [show (![a.1, b.1, c.1] ∘ ![2, 0, 1] : Fin 3 → E3) = ![c.1, a.1, b.1] by
      ext i; fin_cases i <;> rfl] at h
  have hN_bca : northPole ∈ InnerProductGeometry.sphericalTriangle b c a := by
    rw [← InnerProductGeometry.sphericalTriangle_cycle]; exact hN
  have hN_cab : northPole ∈ InnerProductGeometry.sphericalTriangle c a b := by
    rw [← InnerProductGeometry.sphericalTriangle_cycle]; exact hN_bca
  refine Subset.antisymm ?_ ?_
  · rcases northPole_eq_posCone_lincomb hli hN with ⟨β₁, β₂, β₃, hβ1, hβ2, hβ3, hN_lin⟩
    rintro x ⟨c₁, c₂, c₃, hc1, hc2, hc3, hcsum, hx⟩
    let m : ℝ := min (c₁ / β₁) (min (c₂ / β₂) (c₃ / β₃))
    have hm_nonneg : 0 ≤ m := le_min (div_nonneg hc1 hβ1.le)
      (le_min (div_nonneg hc2 hβ2.le) (div_nonneg hc3 hβ3.le))
    let r₁ := c₁ - m * β₁
    let r₂ := c₂ - m * β₂
    let r₃ := c₃ - m * β₃
    have hr1 : 0 ≤ r₁ := sub_nonneg.mpr ((le_div_iff₀ hβ1).mp (min_le_left _ _))
    have hr2 : 0 ≤ r₂ :=
      sub_nonneg.mpr ((le_div_iff₀ hβ2).mp ((min_le_right _ _).trans (min_le_left _ _)))
    have hr3 : 0 ≤ r₃ :=
      sub_nonneg.mpr ((le_div_iff₀ hβ3).mp ((min_le_right _ _).trans (min_le_right _ _)))
    have hvec_eq : c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (c : E3) =
        r₁ • a.1 + r₂ • b.1 + r₃ • c.1 + m • (northPole : E3) := by
      rw [hN_lin]
      dsimp [r₁, r₂, r₃]
      module
    have hmin_cases : m = c₁ / β₁ ∨ m = c₂ / β₂ ∨ m = c₃ / β₃ := by
      rcases min_cases (c₁ / β₁) (min (c₂ / β₂) (c₃ / β₃)) with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · rcases min_cases (c₂ / β₂) (c₃ / β₃) with ⟨h', _⟩ | ⟨h', _⟩
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    rcases hmin_cases with hm1 | hm2 | hm3
    · have hr1_zero : r₁ = 0 := by dsimp [r₁]; rw [hm1, div_mul_cancel₀ _ hβ1.ne', sub_self]
      have hx' : (x : E3) = ‖r₂ • b.1 + r₃ • c.1 + m • (northPole : E3)‖⁻¹ •
          (r₂ • b.1 + r₃ • c.1 + m • (northPole : E3)) := by
        rw [hx, hvec_eq, hr1_zero, zero_smul, zero_add]
      have hsum_pos : 0 < r₂ + r₃ + m := by
        by_contra hle
        have hr2_0 : r₂ = 0 := by linarith
        have hr3_0 : r₃ = 0 := by linarith
        have hm_0 : m = 0 := by linarith
        have hc1_0 : c₁ = 0 := by
          dsimp [r₁] at hr1_zero; rw [hm_0, zero_mul, sub_zero] at hr1_zero; exact hr1_zero
        have hc2_0 : c₂ = 0 := by
          dsimp [r₂] at hr2_0; rw [hm_0, zero_mul, sub_zero] at hr2_0; exact hr2_0
        have hc3_0 : c₃ = 0 := by
          dsimp [r₃] at hr3_0; rw [hm_0, zero_mul, sub_zero] at hr3_0; exact hr3_0
        linarith
      exact Or.inl (Or.inr ⟨r₂, r₃, m, hr2, hr3, hm_nonneg, hsum_pos, hx'⟩)
    · have hr2_zero : r₂ = 0 := by dsimp [r₂]; rw [hm2, div_mul_cancel₀ _ hβ2.ne', sub_self]
      have hx' : (x : E3) = ‖r₃ • c.1 + r₁ • a.1 + m • (northPole : E3)‖⁻¹ •
          (r₃ • c.1 + r₁ • a.1 + m • (northPole : E3)) := by
        rw [hx, hvec_eq, hr2_zero, zero_smul, add_zero,
          show r₁ • a.1 + r₃ • c.1 + m • (northPole : E3) =
            r₃ • c.1 + r₁ • a.1 + m • (northPole : E3) by module]
      have hsum_pos : 0 < r₃ + r₁ + m := by
        by_contra hle
        have hr1_0 : r₁ = 0 := by linarith
        have hr3_0 : r₃ = 0 := by linarith
        have hm_0 : m = 0 := by linarith
        have hc1_0 : c₁ = 0 := by
          dsimp [r₁] at hr1_0; rw [hm_0, zero_mul, sub_zero] at hr1_0; exact hr1_0
        have hc2_0 : c₂ = 0 := by
          dsimp [r₂] at hr2_zero; rw [hm_0, zero_mul, sub_zero] at hr2_zero; exact hr2_zero
        have hc3_0 : c₃ = 0 := by
          dsimp [r₃] at hr3_0; rw [hm_0, zero_mul, sub_zero] at hr3_0; exact hr3_0
        linarith
      exact Or.inr ⟨r₃, r₁, m, hr3, hr1, hm_nonneg, hsum_pos, hx'⟩
    · have hr3_zero : r₃ = 0 := by dsimp [r₃]; rw [hm3, div_mul_cancel₀ _ hβ3.ne', sub_self]
      have hx' : (x : E3) = ‖r₁ • a.1 + r₂ • b.1 + m • (northPole : E3)‖⁻¹ •
          (r₁ • a.1 + r₂ • b.1 + m • (northPole : E3)) := by
        rw [hx, hvec_eq, hr3_zero, zero_smul, add_zero]
      have hsum_pos : 0 < r₁ + r₂ + m := by
        by_contra hle
        have hr1_0 : r₁ = 0 := by linarith
        have hr2_0 : r₂ = 0 := by linarith
        have hm_0 : m = 0 := by linarith
        have hc1_0 : c₁ = 0 := by
          dsimp [r₁] at hr1_0; rw [hm_0, zero_mul, sub_zero] at hr1_0; exact hr1_0
        have hc2_0 : c₂ = 0 := by
          dsimp [r₂] at hr2_0; rw [hm_0, zero_mul, sub_zero] at hr2_0; exact hr2_0
        have hc3_0 : c₃ = 0 := by
          dsimp [r₃] at hr3_zero; rw [hm_0, zero_mul, sub_zero] at hr3_zero; exact hr3_zero
        linarith
      exact Or.inl (Or.inl ⟨r₁, r₂, m, hr1, hr2, hm_nonneg, hsum_pos, hx'⟩)
  · refine union_subset (union_subset ?_ ?_) ?_
    · exact closedSphericalTriangle_subset_of_northPole hli hN
    · rw [closedSphericalTriangle_cyclic a b c]
      exact closedSphericalTriangle_subset_of_northPole hli_bca hN_bca
    · rw [closedSphericalTriangle_cyclic a b c, closedSphericalTriangle_cyclic b c a]
      exact closedSphericalTriangle_subset_of_northPole hli_cab hN_cab

/-- Planar projection of a closed northern-hemisphere spherical triangle containing `northPole`
splits as the union of three elliptical sectors `ellipticalSector a.1 b.1`,
`ellipticalSector b.1 c.1`, and `ellipticalSector c.1 a.1`. -/
theorem projXY_closedSphericalTriangle_eq_union_ellipticalSectors
    {a b c : Metric.sphere (0 : E3) 1} (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2)
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1])
    (hN : northPole ∈ InnerProductGeometry.sphericalTriangle a b c) :
    projXY '' ((↑) '' closedSphericalTriangle a b c) =
      ellipticalSector a.1 b.1 ∪ ellipticalSector b.1 c.1 ∪ ellipticalSector c.1 a.1 := by
  rw [closedSphericalTriangle_eq_union_northPole hli hN, Set.image_union, Set.image_union,
    Set.image_union, Set.image_union,
    projXY_closedSphericalTriangle_eq_ellipticalSector ha hb,
    projXY_closedSphericalTriangle_eq_ellipticalSector hb hc,
    projXY_closedSphericalTriangle_eq_ellipticalSector hc ha]

private lemma inner_northPole_eq (x : E3) : ⟪x, (northPole : E3)⟫ = x 2 := by
  rw [northPole_def, PiLp.inner_apply, Fin.sum_univ_three]
  simp

/-- **Spherical triangle surface integral splits into three elliptical sector planar integrals**:
for any northern-hemisphere triangle `△(a, b, c)` containing `northPole` in its open positive cone,
`∫ u in closedSphericalTriangle a b c, f u ∂volume.toSphere` equals the sum of the planar Lebesgue
integrals of `(hemiHeight w)⁻¹ * f (upperHemiSphereMap w)` over `ellipticalSector a.1 b.1`,
`ellipticalSector b.1 c.1`, and `ellipticalSector c.1 a.1`. -/
theorem setIntegral_sphericalTriangle_eq_sum_ellipticalSectors {a b c : Metric.sphere (0 : E3) 1}
    (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2)
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1])
    (hN : northPole ∈ InnerProductGeometry.sphericalTriangle a b c)
    {f : Metric.sphere (0 : E3) 1 → ℝ}
    (hf : IntegrableOn f (closedSphericalTriangle a b c) (volume : Measure E3).toSphere) :
    ∫ u in closedSphericalTriangle a b c, f u ∂(volume : Measure E3).toSphere =
      (∫ w in ellipticalSector a.1 b.1,
        (hemiHeight w)⁻¹ * f (upperHemiSphereMap w) ∂volume) +
      (∫ w in ellipticalSector b.1 c.1,
        (hemiHeight w)⁻¹ * f (upperHemiSphereMap w) ∂volume) +
      (∫ w in ellipticalSector c.1 a.1,
        (hemiHeight w)⁻¹ * f (upperHemiSphereMap w) ∂volume) := by
  have ha_open : a ∈ openHemisphere (northPole : E3) := by
    simpa [Metric.mem_openHemisphere, inner_northPole_eq] using ha
  have hb_open : b ∈ openHemisphere (northPole : E3) := by
    simpa [Metric.mem_openHemisphere, inner_northPole_eq] using hb
  have hc_open : c ∈ openHemisphere (northPole : E3) := by
    simpa [Metric.mem_openHemisphere, inner_northPole_eq] using hc
  have hN_open : northPole ∈ openHemisphere (northPole : E3) := by
    rw [Metric.mem_openHemisphere, inner_northPole_eq, northPole_def]
    simp
  let T : Fin 3 → Set (Metric.sphere (0 : E3) 1) :=
    ![closedSphericalTriangle a b northPole,
      closedSphericalTriangle b c northPole,
      closedSphericalTriangle c a northPole]
  have hcov : (⋃ i ∈ (Finset.univ : Finset (Fin 3)), T i) = closedSphericalTriangle a b c := by
    rw [closedSphericalTriangle_eq_union_northPole hli hN]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin 3)), MeasurableSet (T i) := by
    intro i _
    fin_cases i
    · exact measurableSet_closedSphericalTriangle ha_open hb_open hN_open
    · exact measurableSet_closedSphericalTriangle hb_open hc_open hN_open
    · exact measurableSet_closedSphericalTriangle hc_open ha_open hN_open
  have hli_bca : LinearIndependent ℝ ![b.1, c.1, a.1] := by
    have h := hli.comp ![1, 2, 0] fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rwa [show (![a.1, b.1, c.1] ∘ ![1, 2, 0] : Fin 3 → E3) = ![b.1, c.1, a.1] by
      ext i; fin_cases i <;> rfl] at h
  have hli_cab : LinearIndependent ℝ ![c.1, a.1, b.1] := by
    have h := hli.comp ![2, 0, 1] fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rwa [show (![a.1, b.1, c.1] ∘ ![2, 0, 1] : Fin 3 → E3) = ![c.1, a.1, b.1] by
      ext i; fin_cases i <;> rfl] at h
  have hN_bca : northPole ∈ InnerProductGeometry.sphericalTriangle b c a := by
    rw [← InnerProductGeometry.sphericalTriangle_cycle]; exact hN
  have hN_cab : northPole ∈ InnerProductGeometry.sphericalTriangle c a b := by
    rw [← InnerProductGeometry.sphericalTriangle_cycle]; exact hN_bca
  have hnull : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      i ≠ j → (volume : Measure E3).toSphere (T i ∩ T j) = 0 := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact closedSphericalTriangle_inter_pair_measure_zero hli hN
    · rw [Set.inter_comm]
      exact closedSphericalTriangle_inter_pair_measure_zero hli_cab hN_cab
    · rw [Set.inter_comm]
      exact closedSphericalTriangle_inter_pair_measure_zero hli hN
    · exact absurd rfl hij
    · exact closedSphericalTriangle_inter_pair_measure_zero hli_bca hN_bca
    · exact closedSphericalTriangle_inter_pair_measure_zero hli_cab hN_cab
    · rw [Set.inter_comm]
      exact closedSphericalTriangle_inter_pair_measure_zero hli_bca hN_bca
    · exact absurd rfl hij
  have hsplit :=
    setIntegral_biUnion_finset_toSphere_of_overlap_zero Finset.univ T hcov hmeas hnull hf
  rw [hsplit, Fin.sum_univ_three]
  dsimp [T]
  have hsub_ab : closedSphericalTriangle a b northPole ⊆ {u | 0 < u.1 2} := by
    intro u hu
    have hu' := closedSphericalTriangle_subset_openHemisphere ha_open hb_open hN_open hu
    simpa [Metric.mem_openHemisphere, inner_northPole_eq] using hu'
  have hsub_bc : closedSphericalTriangle b c northPole ⊆ {u | 0 < u.1 2} := by
    intro u hu
    have hu' := closedSphericalTriangle_subset_openHemisphere hb_open hc_open hN_open hu
    simpa [Metric.mem_openHemisphere, inner_northPole_eq] using hu'
  have hsub_ca : closedSphericalTriangle c a northPole ⊆ {u | 0 < u.1 2} := by
    intro u hu
    have hu' := closedSphericalTriangle_subset_openHemisphere hc_open ha_open hN_open hu
    simpa [Metric.mem_openHemisphere, inner_northPole_eq] using hu'
  rw [setIntegral_toSphere_eq_setIntegral_projXY
      (measurableSet_closedSphericalTriangle ha_open hb_open hN_open) hsub_ab,
    setIntegral_toSphere_eq_setIntegral_projXY
      (measurableSet_closedSphericalTriangle hb_open hc_open hN_open) hsub_bc,
    setIntegral_toSphere_eq_setIntegral_projXY
      (measurableSet_closedSphericalTriangle hc_open ha_open hN_open) hsub_ca,
    projXY_closedSphericalTriangle_eq_ellipticalSector ha hb,
    projXY_closedSphericalTriangle_eq_ellipticalSector hb hc,
    projXY_closedSphericalTriangle_eq_ellipticalSector hc ha]
  simp_rw [hemiHeight_apply]

end EllipticalSectorDecomposition

end Papers.arxiv_2403_05733

end
