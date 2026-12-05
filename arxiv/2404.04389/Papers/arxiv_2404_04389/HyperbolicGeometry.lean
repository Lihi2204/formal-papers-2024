module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MurphyKate Montee,
   "Finding Fibonacci in the Hyperbolic Plane", arXiv:2404.04389 (v1),
   https://arxiv.org/abs/2404.04389v1. Original paper copyright (c) 2024 MurphyKate Montee,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied.
   See README.md. -/

public import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Group

import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.Geometry.Euclidean.Volume.Triangle
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.HorodiscChart

/-!
# Hyperbolic Triangles, the `(3, 7)` Plane Tiling, and Linear Isoperimetry

This module formalizes the geometric foundations from Section 3 of MurphyKate Montee,
*"Finding Fibonacci in the Hyperbolic Plane"* (`arXiv:2404.04389v1`), on the hyperbolic plane
(`UpperHalfPlane` `ℍ` and the Poincaré open unit disk `Complex.UnitDisc`) and the Euclidean plane
(`EuclideanSpace ℝ (Fin 2)`):

1. **Poincaré disk model and hyperbolic balls**: the Cayley homeomorphism
   `UpperHalfPlane.poincareDiskHomeomorph : ℍ ≃ₜ Complex.UnitDisc` centered at `UpperHalfPlane.I`
   and the exact correspondence between hyperbolic open balls about `UpperHalfPlane.I` of radius
   `r` and Euclidean open balls about `0` of radius `Real.tanh (r / 2)` inside the unit disk.
2. **Gauss–Bonnet area defect, ideal triangles, and angle-angle congruence**: strict inequality
   `α + β + γ < π` for the angle sum of every convex hyperbolic triangle, the Gauss–Bonnet area
   formula `π - (α + β + γ)`, construction of the explicit ideal triangle
   `UpperHalfPlane.idealHyperbolicTriangle` with vertices `-1`, `1`, `∞` on `∂ℍ` attaining the
   sharp maximum area `π` uniquely among triangles with all three interior angles equal to `0`, the
   second hyperbolic law of cosines for compact triangles, and `PSL(2, ℝ)` congruence (hence equal
   side lengths) of any two compact convex hyperbolic triangles with the same interior angles.
3. **Equilateral hyperbolic triangles of angle `2π / n` (`n > 6`) and the `(3, 7)` tiling**:
   equivalence of equilateral and equiangular compact hyperbolic triangles, strict monotonicity of
   side length as interior angle decreases, existence of compact equilateral hyperbolic triangles
   with interior angles `2π / n` and area `π - 6π / n` for every `n > 6`, explicit specialization
   `UpperHalfPlane.equilateralHyperbolicTriangleSeven` of area `π / 7`, and the cofinite Fuchsian
   `(2, 3, n)` / `(2, 3, 7)` triangle-group tessellations covering both `ℍ` and `Complex.UnitDisc`.
4. **Euclidean unit equilateral triangle area, scaling failure of linear isoperimetry, and
   combinatorial-geometric equivalence**: the unit equilateral triangle in
   `EuclideanSpace ℝ (Fin 2)` of area `√3 / 4`, quadratic area scaling `k² |R|` versus linear
   perimeter scaling `k L` refuting any positive linear isoperimetric constant on scaled Euclidean
   regions, and equivalence between combinatorial and geometric linear isoperimetric inequalities.

## Main declarations

- **Poincaré disk model**:
  `Papers.arxiv_2404_04389.Hyperbolic.poincareDiskHomeomorph`,
  `Papers.arxiv_2404_04389.Hyperbolic.poincareDiskHomeomorph_def`,
  `Papers.arxiv_2404_04389.Hyperbolic.coe_poincareDiskHomeomorph_apply`,
  `Papers.arxiv_2404_04389.Hyperbolic.coe_poincareDiskHomeomorph_symm_apply`,
  `Papers.arxiv_2404_04389.Hyperbolic.poincareDiskHomeomorph_I`,
  `Papers.arxiv_2404_04389.Hyperbolic.poincareDiskHomeomorph_symm_zero`,
  `Papers.arxiv_2404_04389.Hyperbolic.norm_poincareDiskHomeomorph_apply`,
  `Papers.arxiv_2404_04389.Hyperbolic.image_poincareDisk_ball`.
- **Hyperbolic triangles, ideal triangles, and angle-angle / side-side-side congruence**:
  `Papers.arxiv_2404_04389.Hyperbolic.interiorAngle_sum_lt_pi`,
  `Papers.arxiv_2404_04389.Hyperbolic.volume_convexTriangle_carrier`,
  `Papers.arxiv_2404_04389.Hyperbolic.compactTriangle_interiorAngle_sum_lt_pi`,
  `Papers.arxiv_2404_04389.Hyperbolic.volume_compactTriangle_carrier`,
  `Papers.arxiv_2404_04389.Hyperbolic.idealHyperbolicTriangle`,
  `Papers.arxiv_2404_04389.Hyperbolic.idealHyperbolicTriangle_def`,
  `Papers.arxiv_2404_04389.Hyperbolic.vertex_idealHyperbolicTriangle`,
  `Papers.arxiv_2404_04389.Hyperbolic.interiorAngle_idealHyperbolicTriangle`,
  `Papers.arxiv_2404_04389.Hyperbolic.volume_idealHyperbolicTriangle`,
  `Papers.arxiv_2404_04389.Hyperbolic.volume_convexTriangle_le_pi`,
  `Papers.arxiv_2404_04389.Hyperbolic.volume_convexTriangle_eq_pi_iff`,
  `Papers.arxiv_2404_04389.Hyperbolic.volume_compactTriangle_lt_pi`,
  `Papers.arxiv_2404_04389.Hyperbolic.cosh_dist_vertex_compactTriangle`,
  `Papers.arxiv_2404_04389.Hyperbolic.exists_smul_eq_of_interiorAngle_eq`,
  `Papers.arxiv_2404_04389.Hyperbolic.dist_vertex_eq_of_interiorAngle_eq`,
  `Papers.arxiv_2404_04389.Hyperbolic.congruent_of_similar_compactTriangle`,
  `Papers.arxiv_2404_04389.Hyperbolic.exists_smul_eq_of_dist_vertex_eq`,
  `Papers.arxiv_2404_04389.Hyperbolic.equilateral_iff_equiangular_compactTriangle`,
  `Papers.arxiv_2404_04389.Hyperbolic.equilateral_angle_lt_iff_side_gt`.
- **Equilateral `2π / n` triangles and `(2, 3, n)` / `(2, 3, 7)` hyperbolic tilings**:
  `Papers.arxiv_2404_04389.Hyperbolic.exists_equilateral_compactTriangle_two_pi_div`,
  `Papers.arxiv_2404_04389.Hyperbolic.equilateralHyperbolicTriangleSeven`,
  `Papers.arxiv_2404_04389.Hyperbolic.equilateralHyperbolicSideSeven`,
  `Papers.arxiv_2404_04389.Hyperbolic.equilateralHyperbolicSideSeven_def`,
  `Papers.arxiv_2404_04389.Hyperbolic.interiorAngle_equilateralHyperbolicTriangleSeven`,
  `Papers.arxiv_2404_04389.Hyperbolic.dist_vertex_equilateralHyperbolicTriangleSeven`,
  `Papers.arxiv_2404_04389.Hyperbolic.equilateralHyperbolicSideSeven_pos`,
  `Papers.arxiv_2404_04389.Hyperbolic.volume_equilateralHyperbolicTriangleSeven`,
  `Papers.arxiv_2404_04389.Hyperbolic.exists_hyperbolic_two_three_tiling`,
  `Papers.arxiv_2404_04389.Hyperbolic.exists_hyperbolic_two_three_seven_tiling`.
- **Euclidean comparison and combinatorial-geometric linear isoperimetry**:
  `Papers.arxiv_2404_04389.Euclidean.eucTriV0`,
  `Papers.arxiv_2404_04389.Euclidean.eucTriV1`,
  `Papers.arxiv_2404_04389.Euclidean.eucTriV2`,
  `Papers.arxiv_2404_04389.Euclidean.dist_eucTriV0_eucTriV1`,
  `Papers.arxiv_2404_04389.Euclidean.dist_eucTriV1_eucTriV2`,
  `Papers.arxiv_2404_04389.Euclidean.dist_eucTriV2_eucTriV0`,
  `Papers.arxiv_2404_04389.Euclidean.volume_convexHull_eucTri`,
  `Papers.arxiv_2404_04389.Euclidean.volume_natCast_smul_plane`,
  `Papers.arxiv_2404_04389.Euclidean.volume_natCast_smul_plane_pos`,
  `Papers.arxiv_2404_04389.Euclidean.tendsto_scaled_perimeter_div_volume_atTop`,
  `Papers.arxiv_2404_04389.Euclidean.not_exists_linear_isoperimetric_constant_plane_scaling`,
  `Papers.arxiv_2404_04389.Euclidean.combinatorial_linear_isoperimetric_iff_geometric`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04389v1`), Section 3
(*Hyperbolicity, Exponential Growth, and Isoperimetry*, lines 167–194):

- Poincaré disk model and hyperbolic balls (`main.tex` lines 170–171, 186):
  `Hyperbolic.poincareDiskHomeomorph`, `Hyperbolic.image_poincareDisk_ball`.
- Angle sum `< π`, Gauss–Bonnet area `π - (α + β + γ)`, ideal triangle of maximal area `π`, and
  congruence of similar hyperbolic triangles (`main.tex` line 172):
  `Hyperbolic.interiorAngle_sum_lt_pi`, `Hyperbolic.volume_convexTriangle_carrier`,
  `Hyperbolic.idealHyperbolicTriangle`, `Hyperbolic.volume_idealHyperbolicTriangle`,
  `Hyperbolic.volume_convexTriangle_le_pi`, `Hyperbolic.volume_convexTriangle_eq_pi_iff`,
  `Hyperbolic.congruent_of_similar_compactTriangle`.
- Equilateral hyperbolic triangles of angle `2π / n` (`n > 6`), `n = 7` area `π / 7`, and tiling of
  the hyperbolic plane (`main.tex` lines 174–181):
  `Hyperbolic.equilateral_iff_equiangular_compactTriangle`,
  `Hyperbolic.equilateral_angle_lt_iff_side_gt`,
  `Hyperbolic.exists_equilateral_compactTriangle_two_pi_div`,
  `Hyperbolic.equilateralHyperbolicTriangleSeven`,
  `Hyperbolic.volume_equilateralHyperbolicTriangleSeven`,
  `Hyperbolic.exists_hyperbolic_two_three_tiling`,
  `Hyperbolic.exists_hyperbolic_two_three_seven_tiling`.
- Euclidean scaling failure of linear isoperimetry, unit Euclidean equilateral triangle area
  `√3 / 4`, and combinatorial-geometric isoperimetric equivalence (`main.tex` lines 188–191):
  `Euclidean.volume_convexHull_eucTri`,
  `Euclidean.volume_natCast_smul_plane`,
  `Euclidean.tendsto_scaled_perimeter_div_volume_atTop`,
  `Euclidean.not_exists_linear_isoperimetric_constant_plane_scaling`,
  `Euclidean.combinatorial_linear_isoperimetric_iff_geometric`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_04389

open MeasureTheory Set
open scoped ComplexConjugate Complex.UnitDisc MatrixGroups OnePoint Pointwise Real

namespace Hyperbolic

open UpperHalfPlane TauCeti.UpperHalfPlane

/-! ### 1. Poincaré Disk Model and Hyperbolic Disks -/

/-- The Poincaré open unit disk model of the hyperbolic plane, given by the Cayley homeomorphism
`τ ↦ (τ - i) / (τ + i)` centered at `UpperHalfPlane.I` from `ℍ` onto `Complex.UnitDisc`. -/
def poincareDiskHomeomorph : ℍ ≃ₜ 𝔻 :=
  discCoordinateHomeomorph UpperHalfPlane.I

/-- Unfolded definition of `poincareDiskHomeomorph` as `discCoordinateHomeomorph` at `I`. -/
theorem poincareDiskHomeomorph_def :
    poincareDiskHomeomorph = discCoordinateHomeomorph UpperHalfPlane.I := by
  rfl

@[simp, grind =]
theorem coe_poincareDiskHomeomorph_apply (τ : ℍ) :
    (poincareDiskHomeomorph τ : ℂ) = discCoordinate UpperHalfPlane.I τ := by
  rw [poincareDiskHomeomorph_def, coe_discCoordinateHomeomorph_apply]

@[simp, grind =]
theorem coe_poincareDiskHomeomorph_symm_apply (w : 𝔻) :
    (poincareDiskHomeomorph.symm w : ℂ) =
      ((UpperHalfPlane.I : ℂ) - conj (UpperHalfPlane.I : ℂ) * w) / (1 - w) := by
  rw [poincareDiskHomeomorph_def, coe_discCoordinateHomeomorph_symm_apply]

@[simp, grind =]
theorem poincareDiskHomeomorph_I : poincareDiskHomeomorph UpperHalfPlane.I = 0 := by
  ext
  rw [coe_poincareDiskHomeomorph_apply, discCoordinate_self, Complex.UnitDisc.coe_zero]

@[simp, grind =]
theorem poincareDiskHomeomorph_symm_zero :
    poincareDiskHomeomorph.symm 0 = UpperHalfPlane.I := by
  rw [← poincareDiskHomeomorph_I, Homeomorph.symm_apply_apply]

/-- The Euclidean modulus in the Poincaré disk of `poincareDiskHomeomorph τ` equals
`tanh (dist τ I / 2)`, relating hyperbolic distance from `I` to Euclidean radius. -/
theorem norm_poincareDiskHomeomorph_apply (τ : ℍ) :
    ‖(poincareDiskHomeomorph τ : ℂ)‖ = Real.tanh (dist τ UpperHalfPlane.I / 2) := by
  rw [coe_poincareDiskHomeomorph_apply, norm_discCoordinate]

/-- Under `poincareDiskHomeomorph`, the hyperbolic open disk of radius `r` centered at `I` maps
onto the Euclidean open disk `Metric.ball 0 (tanh (r / 2))` inside the open unit disk. -/
theorem image_poincareDisk_ball (r : ℝ) :
    ((↑) : 𝔻 → ℂ) '' (poincareDiskHomeomorph '' Metric.ball UpperHalfPlane.I r) =
      Metric.ball (0 : ℂ) (Real.tanh (r / 2)) := by
  rw [Set.image_image]
  simp_rw [coe_poincareDiskHomeomorph_apply]
  exact image_discCoordinate_ball UpperHalfPlane.I r

/-! ### 2. Gauss–Bonnet Area Formula and Ideal Hyperbolic Triangles -/

/-- The sum of the three interior angles of any convex hyperbolic triangle (with finite or ideal
vertices in `ℍ ∪ ∂ℍ`) is strictly less than `π`. -/
theorem interiorAngle_sum_lt_pi (P : ConvexPolygon 3) :
    P.interiorAngle 0 + P.interiorAngle 1 + P.interiorAngle 2 < π := by
  have h := P.sum_interiorAngle_lt
  rw [Fin.sum_univ_three] at h
  norm_num at h
  exact h

/-- **Gauss–Bonnet area formula for hyperbolic triangles**: the hyperbolic area of a convex
triangle `P` in `ℍ ∪ ∂ℍ` equals `π` minus the sum of its three interior angles. -/
theorem volume_convexTriangle_carrier (P : ConvexPolygon 3) :
    (volume P.carrier).toReal =
      π - (P.interiorAngle 0 + P.interiorAngle 1 + P.interiorAngle 2) := by
  rw [P.toReal_volume_carrier, Fin.sum_univ_three]
  ring

/-- The sum of the three interior angles of any compact convex hyperbolic triangle is strictly
less than `π`. -/
theorem compactTriangle_interiorAngle_sum_lt_pi (P : CompactConvexPolygon 3) :
    P.interiorAngle 0 + P.interiorAngle 1 + P.interiorAngle 2 < π := by
  simpa using interiorAngle_sum_lt_pi P.toConvexPolygon

/-- **Gauss–Bonnet area formula for compact hyperbolic triangles**: the hyperbolic area of a
compact convex triangle `P` in `ℍ` equals `π` minus the sum of its three interior angles. -/
theorem volume_compactTriangle_carrier (P : CompactConvexPolygon 3) :
    (volume P.carrier).toReal =
      π - (P.interiorAngle 0 + P.interiorAngle 1 + P.interiorAngle 2) := by
  simpa using volume_convexTriangle_carrier P.toConvexPolygon

/-- The explicit ideal hyperbolic triangle with ideal vertices `-1`, `1`, and `∞` on `∂ℍ`. -/
def idealHyperbolicTriangle : ConvexPolygon 3 :=
  ConvexPolygon.triangleInfty
    (fun h ↦ OnePoint.coe_ne_infty (-1 : ℝ) (Sum.inr_injective h))
    (fun h ↦ OnePoint.coe_ne_infty (1 : ℝ) (Sum.inr_injective h))
    (by rw [toComplex_inr_coe, toComplex_inr_coe]; norm_num)

/-- Unfolded definition of `idealHyperbolicTriangle` via `ConvexPolygon.triangleInfty`. -/
theorem idealHyperbolicTriangle_def :
    idealHyperbolicTriangle =
      ConvexPolygon.triangleInfty
        (fun h ↦ OnePoint.coe_ne_infty (-1 : ℝ) (Sum.inr_injective h))
        (fun h ↦ OnePoint.coe_ne_infty (1 : ℝ) (Sum.inr_injective h))
        (by rw [toComplex_inr_coe, toComplex_inr_coe]; norm_num) := by
  rfl

@[simp, grind =]
theorem vertex_idealHyperbolicTriangle :
    idealHyperbolicTriangle.vertex =
      ![.inr ((-1 : ℝ) : OnePoint ℝ), .inr ((1 : ℝ) : OnePoint ℝ), .inr ∞] := by
  rw [idealHyperbolicTriangle_def, ConvexPolygon.vertex_triangleInfty]

@[simp, grind =]
theorem interiorAngle_idealHyperbolicTriangle (i : Fin 3) :
    idealHyperbolicTriangle.interiorAngle i = 0 := by
  rw [idealHyperbolicTriangle.interiorAngle_eq_zero_iff, vertex_idealHyperbolicTriangle]
  fin_cases i <;> simp

/-- The explicit ideal hyperbolic triangle has hyperbolic area equal to `π`. -/
theorem volume_idealHyperbolicTriangle :
    (volume idealHyperbolicTriangle.carrier).toReal = π := by
  rw [volume_convexTriangle_carrier]
  simp

/-- Every convex hyperbolic triangle has hyperbolic area at most `π`. -/
theorem volume_convexTriangle_le_pi (P : ConvexPolygon 3) :
    (volume P.carrier).toReal ≤ π := by
  rw [volume_convexTriangle_carrier]
  linarith [P.interiorAngle_nonneg 0, P.interiorAngle_nonneg 1, P.interiorAngle_nonneg 2]

/-- A convex hyperbolic triangle attains the maximum possible area `π` if and only if all three
of its interior angles equal `0` (that is, all three vertices are ideal). -/
theorem volume_convexTriangle_eq_pi_iff (P : ConvexPolygon 3) :
    (volume P.carrier).toReal = π ↔ ∀ i : Fin 3, P.interiorAngle i = 0 := by
  rw [volume_convexTriangle_carrier]
  have h0 := P.interiorAngle_nonneg 0
  have h1 := P.interiorAngle_nonneg 1
  have h2 := P.interiorAngle_nonneg 2
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  · rw [h 0, h 1, h 2]
    ring

/-- Every compact convex hyperbolic triangle (all vertices in `ℍ`) has area strictly less than
`π`. -/
theorem volume_compactTriangle_lt_pi (P : CompactConvexPolygon 3) :
    (volume P.carrier).toReal < π := by
  rw [volume_compactTriangle_carrier]
  linarith [P.interiorAngle_pos 0, P.interiorAngle_pos 1, P.interiorAngle_pos 2]

/-! ### 3. Second Hyperbolic Law of Cosines and Congruence of Similar Triangles -/

/-- Cyclic relabelling of a compact convex hyperbolic triangle, shifting vertex indices by `k`. -/
private def rotateCompactTriangle (P : CompactConvexPolygon 3) (k : Fin 3) :
    CompactConvexPolygon 3 where
  vertex i := P.vertex (i + k)
  three_le := le_rfl
  vertex_mem_leftHalfPlane i j hji hji' := by
    have h := P.vertex_mem_leftHalfPlane (i + k) (j + k) (fun h ↦ hji (add_right_cancel h))
      (fun h ↦ hji' (add_right_cancel (h.trans (add_right_comm i k 1))))
    rwa [add_right_comm i k 1] at h

@[simp]
private theorem vertex_rotateCompactTriangle (P : CompactConvexPolygon 3) (k i : Fin 3) :
    (rotateCompactTriangle P k).vertex i = P.vertex (i + k) :=
  rfl

@[simp]
private theorem interiorAngle_rotateCompactTriangle (P : CompactConvexPolygon 3) (k i : Fin 3) :
    (rotateCompactTriangle P k).interiorAngle i = P.interiorAngle (i + k) := by
  rw [CompactConvexPolygon.interiorAngle_def, CompactConvexPolygon.interiorAngle_def,
    vertex_rotateCompactTriangle, vertex_rotateCompactTriangle, vertex_rotateCompactTriangle,
    sub_add_eq_add_sub, add_right_comm i 1 k]

/-- Moving side `(2, 0)` of a compact convex hyperbolic triangle onto the upward imaginary axis
puts `vertex 0` at `I`, `vertex 2` at `geodesicLine 1 (dist (vertex 0) (vertex 2))`, and
`vertex 1` strictly in the right half-plane `{z | 0 < z.re}`. -/
private theorem normal_form_of_compactTriangle (P : CompactConvexPolygon 3) :
    (geodesicBetween (P.vertex 0) (P.vertex 2))⁻¹ • P.vertex 0 = UpperHalfPlane.I ∧
      (geodesicBetween (P.vertex 0) (P.vertex 2))⁻¹ • P.vertex 2 =
        geodesicLine 1 (dist (P.vertex 0) (P.vertex 2)) ∧
      0 < ((geodesicBetween (P.vertex 0) (P.vertex 2))⁻¹ • P.vertex 1).re := by
  have h02 : P.vertex 0 ≠ P.vertex 2 := P.vertex_injective.ne (by decide)
  have hleft : P.vertex 1 ∈ leftHalfPlane (geodesicBetween (P.vertex 2) (P.vertex 0)) :=
    P.vertex_mem_leftHalfPlane 2 1 (by decide) (by decide)
  have hright : P.vertex 1 ∈ rightHalfPlane (geodesicBetween (P.vertex 0) (P.vertex 2)) := by
    rwa [rightHalfPlane_geodesicBetween_swap h02.symm]
  exact ⟨inv_geodesicBetween_smul_left _ _, inv_geodesicBetween_smul_right _ _,
    (mem_rightHalfPlane_iff _ _).1 hright⟩

/-- Circle and angle identities in the normal form `vertex 0 = I`, `vertex 1 = C`, `vertex 2 = B`
with `B = geodesicLine 1 d`, `0 < d`, and `0 < C.re`. -/
private theorem normal_form_circle_relations {d : ℝ} (hd : 0 < d) {C : ℍ} (hC : 0 < C.re) :
    let B : ℍ := geodesicLine 1 d
    let c₁ : ℝ := circleCenter UpperHalfPlane.I C
    let c₂ : ℝ := circleCenter B C
    let α₀ : ℝ := interiorAngle UpperHalfPlane.I B C
    let α₁ : ℝ := interiorAngle C UpperHalfPlane.I B
    let α₂ : ℝ := interiorAngle B C UpperHalfPlane.I
    0 < α₀ ∧ α₀ < π ∧ 0 < α₂ ∧ α₂ < π ∧
      c₁ * Real.sin α₀ = Real.cos α₀ ∧
      c₂ * Real.sin α₂ = -Real.exp d * Real.cos α₂ ∧
      (C.re - c₁) ^ 2 + C.im ^ 2 = c₁ ^ 2 + 1 ∧
      (C.re - c₂) ^ 2 + C.im ^ 2 = c₂ ^ 2 + Real.exp d ^ 2 ∧
      Real.cosh d * (Real.sin α₀ * Real.sin α₂) =
        Real.cos α₀ * Real.cos α₂ + Real.cos α₁ := by
  intro B c₁ c₂ α₀ α₁ α₂
  have hBre : B.re = 0 := by dsimp only [B]; rw [geodesicLine_one_apply]; rfl
  have hBim : B.im = Real.exp d := by dsimp only [B]; rw [geodesicLine_one_apply]; rfl
  have ht : 0 < Real.exp d := Real.exp_pos d
  have hIC : UpperHalfPlane.I.re ≠ C.re := UpperHalfPlane.I_re.trans_ne hC.ne
  have hBC : B.re ≠ C.re := hBre.trans_ne hC.ne
  have hnI : Complex.normSq ((UpperHalfPlane.I : ℂ) - c₁) = c₁ ^ 2 + 1 := by
    rw [UpperHalfPlane.coe_I, Complex.normSq_apply]
    simp
    ring
  have hnB : Complex.normSq ((B : ℂ) - c₂) = c₂ ^ 2 + Real.exp d ^ 2 := by
    rw [Complex.normSq_apply]
    simp [hBre, hBim]
    ring
  have hnC₁ : (C.re - c₁) ^ 2 + C.im ^ 2 = c₁ ^ 2 + 1 := by
    have h := (normSq_sub_circleCenter hIC).trans hnI
    rw [Complex.normSq_apply] at h
    simpa [sq] using h
  have hnC₂ : (C.re - c₂) ^ 2 + C.im ^ 2 = c₂ ^ 2 + Real.exp d ^ 2 := by
    have h := (normSq_sub_circleCenter hBC).trans hnB
    rw [Complex.normSq_apply] at h
    simpa [sq] using h
  set r₁ := Real.sqrt (Complex.normSq ((UpperHalfPlane.I : ℂ) - c₁))
  set r₂ := Real.sqrt (Complex.normSq ((B : ℂ) - c₂))
  have hr₁_sq : r₁ ^ 2 = c₁ ^ 2 + 1 := by
    rw [Real.sq_sqrt (Complex.normSq_nonneg _), hnI]
  have hr₂_sq : r₂ ^ 2 = c₂ ^ 2 + Real.exp d ^ 2 := by
    rw [Real.sq_sqrt (Complex.normSq_nonneg _), hnB]
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.2 (by rw [hnI]; positivity)
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.2 (by rw [hnB]; positivity)
  have hc₁_le : |c₁ / r₁| < 1 := by
    rw [abs_div, abs_of_pos hr₁_pos, div_lt_one hr₁_pos, ← sq_lt_sq₀ (abs_nonneg _) hr₁_pos.le,
      sq_abs, hr₁_sq]
    linarith
  have hc₂_le : |c₂ / r₂| < 1 := by
    rw [abs_div, abs_of_pos hr₂_pos, div_lt_one hr₂_pos, ← sq_lt_sq₀ (abs_nonneg _) hr₂_pos.le,
      sq_abs, hr₂_sq]
    nlinarith [sq_pos_of_pos ht]
  have hα₀_eq : α₀ = Real.arccos (c₁ / r₁) := interiorAngle_I_geodesicLine_one hd hC
  have hα₂_eq : α₂ = π - Real.arccos (c₂ / r₂) := interiorAngle_geodesicLine_one_I hd hC
  have hα₁_eq : α₁ = Real.arccos ((C.re - c₁) / r₁) - Real.arccos ((C.re - c₂) / r₂) :=
    interiorAngle_of_normal_form hd hC
  have hcos₀ : Real.cos α₀ = c₁ / r₁ := by
    rw [hα₀_eq, Real.cos_arccos (abs_lt.1 hc₁_le).1.le (abs_lt.1 hc₁_le).2.le]
  have hsin₀ : Real.sin α₀ = 1 / r₁ := by
    rw [hα₀_eq, Real.sin_arccos]
    have hsq : 1 - (c₁ / r₁) ^ 2 = (1 / r₁) ^ 2 := by
      field_simp
      linarith [hr₁_sq]
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hcos₂ : Real.cos α₂ = -(c₂ / r₂) := by
    rw [hα₂_eq, Real.cos_pi_sub, Real.cos_arccos (abs_lt.1 hc₂_le).1.le (abs_lt.1 hc₂_le).2.le]
  have hsin₂ : Real.sin α₂ = Real.exp d / r₂ := by
    rw [hα₂_eq, Real.sin_pi_sub, Real.sin_arccos]
    have hsq : 1 - (c₂ / r₂) ^ 2 = (Real.exp d / r₂) ^ 2 := by
      field_simp
      linarith [hr₂_sq]
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hα₀_pos : 0 < α₀ := by
    rw [hα₀_eq, Real.arccos_pos]
    exact (abs_lt.1 hc₁_le).2
  have hα₀_lt : α₀ < π := by
    rw [hα₀_eq, Real.arccos_lt_pi]
    exact (abs_lt.1 hc₁_le).1
  have hα₂_pos : 0 < α₂ := by
    have hlt : Real.arccos (c₂ / r₂) < π := Real.arccos_lt_pi.2 (abs_lt.1 hc₂_le).1
    linarith [hα₂_eq]
  have hα₂_lt : α₂ < π := by
    have hpos : 0 < Real.arccos (c₂ / r₂) := Real.arccos_pos.2 (abs_lt.1 hc₂_le).2
    linarith [hα₂_eq]
  have hx₁_le : |(C.re - c₁) / r₁| ≤ 1 := by
    rw [abs_div, abs_of_pos hr₁_pos, div_le_one hr₁_pos, ← sq_le_sq₀ (abs_nonneg _) hr₁_pos.le,
      sq_abs, hr₁_sq]
    nlinarith [C.im_pos]
  have hx₂_le : |(C.re - c₂) / r₂| ≤ 1 := by
    rw [abs_div, abs_of_pos hr₂_pos, div_le_one hr₂_pos, ← sq_le_sq₀ (abs_nonneg _) hr₂_pos.le,
      sq_abs, hr₂_sq]
    nlinarith [C.im_pos]
  have hcos₁ : Real.cos α₁ = ((C.re - c₁) * (C.re - c₂) + C.im ^ 2) / (r₁ * r₂) := by
    rw [hα₁_eq, Real.cos_sub,
      Real.cos_arccos (abs_le.1 hx₁_le).1 (abs_le.1 hx₁_le).2,
      Real.cos_arccos (abs_le.1 hx₂_le).1 (abs_le.1 hx₂_le).2,
      Real.sin_arccos, Real.sin_arccos]
    have hs₁ : 1 - ((C.re - c₁) / r₁) ^ 2 = (C.im / r₁) ^ 2 := by
      field_simp
      linarith [hnC₁, hr₁_sq]
    have hs₂ : 1 - ((C.re - c₂) / r₂) ^ 2 = (C.im / r₂) ^ 2 := by
      field_simp
      linarith [hnC₂, hr₂_sq]
    rw [hs₁, hs₂, Real.sqrt_sq (div_nonneg C.im_pos.le hr₁_pos.le),
      Real.sqrt_sq (div_nonneg C.im_pos.le hr₂_pos.le)]
    field_simp
  refine ⟨hα₀_pos, hα₀_lt, hα₂_pos, hα₂_lt, ?_, ?_, hnC₁, hnC₂, ?_⟩
  · rw [hsin₀, hcos₀]
    field_simp
  · rw [hsin₂, hcos₂]
    field_simp
  · rw [Real.cosh_eq, Real.exp_neg, hsin₀, hsin₂, hcos₀, hcos₂, hcos₁]
    field_simp
    linear_combination -hnC₁ - hnC₂

/-- Helper: side `(0, 2)` in terms of the three interior angles of `P`. -/
private theorem cosh_dist_zero_two_compactTriangle (P : CompactConvexPolygon 3) :
    Real.cosh (dist (P.vertex 0) (P.vertex 2)) =
      (Real.cos (P.interiorAngle 0) * Real.cos (P.interiorAngle 2) +
        Real.cos (P.interiorAngle 1)) /
        (Real.sin (P.interiorAngle 0) * Real.sin (P.interiorAngle 2)) := by
  obtain ⟨hv₀, hv₂, hCre⟩ := normal_form_of_compactTriangle P
  set g : PSL(2, ℝ) := (geodesicBetween (P.vertex 0) (P.vertex 2))⁻¹
  set d := dist (P.vertex 0) (P.vertex 2)
  have hd : 0 < d := dist_pos.2 (P.vertex_injective.ne (by decide))
  obtain ⟨hα₀_pos, hα₀_lt, hα₂_pos, hα₂_lt, -, -, -, -, hlaw⟩ :=
    normal_form_circle_relations hd hCre
  have ha0 : P.interiorAngle 0 =
      interiorAngle UpperHalfPlane.I (geodesicLine 1 d) (g • P.vertex 1) := by
    rw [← P.interiorAngle_smul g 0, CompactConvexPolygon.interiorAngle_def]
    have hsub : (0 : Fin 3) - 1 = 2 := by decide
    simp only [CompactConvexPolygon.vertex_smul, hsub, zero_add, hv₀, hv₂]
  have ha1 : P.interiorAngle 1 =
      interiorAngle (g • P.vertex 1) UpperHalfPlane.I (geodesicLine 1 d) := by
    rw [← P.interiorAngle_smul g 1, CompactConvexPolygon.interiorAngle_def]
    have hadd : (1 : Fin 3) + 1 = 2 := by decide
    simp only [CompactConvexPolygon.vertex_smul, sub_self, hadd, hv₀, hv₂]
  have ha2 : P.interiorAngle 2 =
      interiorAngle (geodesicLine 1 d) (g • P.vertex 1) UpperHalfPlane.I := by
    rw [← P.interiorAngle_smul g 2, CompactConvexPolygon.interiorAngle_def]
    have hsub : (2 : Fin 3) - 1 = 1 := by decide
    have hadd : (2 : Fin 3) + 1 = 0 := by decide
    simp only [CompactConvexPolygon.vertex_smul, hsub, hadd, hv₂, hv₀]
  have hsin_ne : Real.sin (P.interiorAngle 0) * Real.sin (P.interiorAngle 2) ≠ 0 :=
    mul_ne_zero (ha0 ▸ (Real.sin_pos_of_pos_of_lt_pi hα₀_pos hα₀_lt).ne')
      (ha2 ▸ (Real.sin_pos_of_pos_of_lt_pi hα₂_pos hα₂_lt).ne')
  rw [eq_div_iff hsin_ne, ha0, ha1, ha2]
  exact hlaw

/-- **Second hyperbolic law of cosines**: in any compact convex hyperbolic triangle `P`, the
hyperbolic cosine of the length of side `i` (between `vertex i` and `vertex (i + 1)`) is determined
by the three interior angles via `(cos αᵢ cos αᵢ₊₁ + cos αᵢ₊₂) / (sin αᵢ sin αᵢ₊₁)`. -/
theorem cosh_dist_vertex_compactTriangle (P : CompactConvexPolygon 3) (i : Fin 3) :
    Real.cosh (dist (P.vertex i) (P.vertex (i + 1))) =
      (Real.cos (P.interiorAngle i) * Real.cos (P.interiorAngle (i + 1)) +
        Real.cos (P.interiorAngle (i + 2))) /
        (Real.sin (P.interiorAngle i) * Real.sin (P.interiorAngle (i + 1))) := by
  have hi1_all : ∀ j : Fin 3, (1 : Fin 3) + (j + 1) = j + 2 := by decide
  have hi2_all : ∀ j : Fin 3, (2 : Fin 3) + (j + 1) = j := by decide
  let Q := rotateCompactTriangle P (i + 1)
  have h := cosh_dist_zero_two_compactTriangle Q
  simp only [Q, vertex_rotateCompactTriangle, interiorAngle_rotateCompactTriangle,
    zero_add, hi1_all i, hi2_all i] at h
  rw [dist_comm] at h
  rw [h]
  ring

/-- **Angle-angle congruence of hyperbolic triangles**: if two compact convex hyperbolic triangles
have the same interior angles, there exists an orientation-preserving hyperbolic isometry
`g : PSL(2, ℝ)` sending `P` to `Q`. -/
theorem exists_smul_eq_of_interiorAngle_eq {P Q : CompactConvexPolygon 3}
    (h : ∀ i : Fin 3, P.interiorAngle i = Q.interiorAngle i) :
    ∃ g : PSL(2, ℝ), g • P = Q := by
  obtain ⟨hP0, hP2, hP1re⟩ := normal_form_of_compactTriangle P
  obtain ⟨hQ0, hQ2, hQ1re⟩ := normal_form_of_compactTriangle Q
  set gP : PSL(2, ℝ) := (geodesicBetween (P.vertex 0) (P.vertex 2))⁻¹
  set gQ : PSL(2, ℝ) := (geodesicBetween (Q.vertex 0) (Q.vertex 2))⁻¹
  set CP : ℍ := gP • P.vertex 1
  set CQ : ℍ := gQ • Q.vertex 1
  set d := dist (P.vertex 0) (P.vertex 2)
  have hd : 0 < d := dist_pos.2 (P.vertex_injective.ne (by decide))
  have hdQ : 0 < dist (Q.vertex 0) (Q.vertex 2) := dist_pos.2 (Q.vertex_injective.ne (by decide))
  have hcosh : Real.cosh d = Real.cosh (dist (Q.vertex 0) (Q.vertex 2)) := by
    rw [cosh_dist_zero_two_compactTriangle P, cosh_dist_zero_two_compactTriangle Q, h 0, h 1, h 2]
  have hd_eq : d = dist (Q.vertex 0) (Q.vertex 2) := by
    have hle1 := Real.cosh_le_cosh.1 hcosh.le
    have hle2 := Real.cosh_le_cosh.1 hcosh.ge
    rw [abs_of_pos hd, abs_of_pos hdQ] at hle1 hle2
    linarith
  have hQ2' : gQ • Q.vertex 2 = geodesicLine 1 d := by rw [hd_eq]; exact hQ2
  obtain ⟨hαP₀, hαP₀', hαP₂, hαP₂', hcP₁, hcP₂, hnP₁, hnP₂, -⟩ :=
    normal_form_circle_relations hd hP1re
  obtain ⟨-, -, -, -, hcQ₁, hcQ₂, hnQ₁, hnQ₂, -⟩ :=
    normal_form_circle_relations hd hQ1re
  have ha0 : interiorAngle UpperHalfPlane.I (geodesicLine 1 d) CP =
      interiorAngle UpperHalfPlane.I (geodesicLine 1 d) CQ := by
    have h₁ : P.interiorAngle 0 = interiorAngle UpperHalfPlane.I (geodesicLine 1 d) CP := by
      rw [← P.interiorAngle_smul gP 0, CompactConvexPolygon.interiorAngle_def]
      have hs : (0 : Fin 3) - 1 = 2 := by decide
      simp only [CompactConvexPolygon.vertex_smul, hs, zero_add, hP0, hP2, CP]
    have h₂ : Q.interiorAngle 0 = interiorAngle UpperHalfPlane.I (geodesicLine 1 d) CQ := by
      rw [← Q.interiorAngle_smul gQ 0, CompactConvexPolygon.interiorAngle_def]
      have hs : (0 : Fin 3) - 1 = 2 := by decide
      simp only [CompactConvexPolygon.vertex_smul, hs, zero_add, hQ0, hQ2', CQ]
    rw [← h₁, ← h₂, h 0]
  have ha2 : interiorAngle (geodesicLine 1 d) CP UpperHalfPlane.I =
      interiorAngle (geodesicLine 1 d) CQ UpperHalfPlane.I := by
    have h₁ : P.interiorAngle 2 = interiorAngle (geodesicLine 1 d) CP UpperHalfPlane.I := by
      rw [← P.interiorAngle_smul gP 2, CompactConvexPolygon.interiorAngle_def]
      have hs : (2 : Fin 3) - 1 = 1 := by decide
      have ha : (2 : Fin 3) + 1 = 0 := by decide
      simp only [CompactConvexPolygon.vertex_smul, hs, ha, hP2, hP0, CP]
    have h₂ : Q.interiorAngle 2 = interiorAngle (geodesicLine 1 d) CQ UpperHalfPlane.I := by
      rw [← Q.interiorAngle_smul gQ 2, CompactConvexPolygon.interiorAngle_def]
      have hs : (2 : Fin 3) - 1 = 1 := by decide
      have ha : (2 : Fin 3) + 1 = 0 := by decide
      simp only [CompactConvexPolygon.vertex_smul, hs, ha, hQ2', hQ0, CQ]
    rw [← h₁, ← h₂, h 2]
  have hsin0_ne : Real.sin (interiorAngle UpperHalfPlane.I (geodesicLine 1 d) CP) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hαP₀ hαP₀').ne'
  have hsin2_ne : Real.sin (interiorAngle (geodesicLine 1 d) CP UpperHalfPlane.I) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hαP₂ hαP₂').ne'
  have hc₁_eq : circleCenter UpperHalfPlane.I CP = circleCenter UpperHalfPlane.I CQ := by
    apply mul_right_cancel₀ hsin0_ne
    rw [hcP₁, ha0, ← hcQ₁]
  have hc₂_eq : circleCenter (geodesicLine 1 d) CP = circleCenter (geodesicLine 1 d) CQ := by
    apply mul_right_cancel₀ hsin2_ne
    rw [hcP₂, ha2, ← hcQ₂]
  have hcc_lt : circleCenter (geodesicLine 1 d) CP < circleCenter UpperHalfPlane.I CP :=
    circleCenter_lt_of_normal_form hd hP1re
  rw [← hc₁_eq] at hnQ₁
  rw [← hc₂_eq] at hnQ₂
  have hre_eq : CP.re = CQ.re := by
    have hlin : 2 * (circleCenter UpperHalfPlane.I CP - circleCenter (geodesicLine 1 d) CP) *
        (CP.re - CQ.re) = 0 := by
      linear_combination -hnP₁ + hnP₂ + hnQ₁ - hnQ₂
    have hpos : circleCenter UpperHalfPlane.I CP - circleCenter (geodesicLine 1 d) CP ≠ 0 :=
      sub_ne_zero.2 hcc_lt.ne'
    exact sub_eq_zero.1 ((mul_eq_zero.1 hlin).resolve_left (mul_ne_zero two_ne_zero hpos))
  have him_sq : CP.im ^ 2 = CQ.im ^ 2 := by
    rw [hre_eq] at hnP₁
    linarith
  have him_eq : CP.im = CQ.im := by
    nlinarith [CP.im_pos, CQ.im_pos]
  have hv1 : CP = CQ := UpperHalfPlane.ext_re_im hre_eq him_eq
  have hPQ : gP • P = gQ • Q := CompactConvexPolygon.ext (funext fun i ↦ by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      CompactConvexPolygon.vertex_smul]
    · exact hP0.trans hQ0.symm
    · exact hv1
    · exact hP2.trans hQ2'.symm)
  exact ⟨gQ⁻¹ * gP, by rw [mul_smul, hPQ, inv_smul_smul]⟩

/-- Two compact convex hyperbolic triangles with the same interior angles have equal hyperbolic
side lengths on all three sides. -/
theorem dist_vertex_eq_of_interiorAngle_eq {P Q : CompactConvexPolygon 3}
    (h : ∀ i : Fin 3, P.interiorAngle i = Q.interiorAngle i) (i : Fin 3) :
    dist (P.vertex i) (P.vertex (i + 1)) = dist (Q.vertex i) (Q.vertex (i + 1)) := by
  obtain ⟨g, rfl⟩ := exists_smul_eq_of_interiorAngle_eq h
  simp only [CompactConvexPolygon.vertex_smul, (isometry_smul ℍ g).dist_eq]

/-- **Similar hyperbolic triangles are congruent**: if two compact convex hyperbolic triangles
have the same three interior angles, then all three corresponding hyperbolic side lengths coincide
and some orientation-preserving hyperbolic isometry `g : PSL(2, ℝ)` carries the vertices and
carrier of `P` onto those of `Q`. -/
theorem congruent_of_similar_compactTriangle {P Q : CompactConvexPolygon 3}
    (h : ∀ i : Fin 3, P.interiorAngle i = Q.interiorAngle i) :
    (∀ i : Fin 3, dist (P.vertex i) (P.vertex (i + 1)) = dist (Q.vertex i) (Q.vertex (i + 1))) ∧
      ∃ g : PSL(2, ℝ), (∀ i : Fin 3, g • P.vertex i = Q.vertex i) ∧ g • P.carrier = Q.carrier := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_interiorAngle_eq h
  refine ⟨dist_vertex_eq_of_interiorAngle_eq h, g, fun i ↦ ?_, ?_⟩
  · rw [← hg, CompactConvexPolygon.vertex_smul]
  · rw [← hg, CompactConvexPolygon.carrier_smul]

/-- **Side-side-side congruence of hyperbolic triangles**: if two compact convex hyperbolic
triangles have the same three hyperbolic side lengths, some `g : PSL(2, ℝ)` carries `P` onto `Q`. -/
theorem exists_smul_eq_of_dist_vertex_eq {P Q : CompactConvexPolygon 3}
    (h : ∀ i : Fin 3, dist (P.vertex i) (P.vertex (i + 1)) = dist (Q.vertex i) (Q.vertex (i + 1))) :
    ∃ g : PSL(2, ℝ), g • P = Q := by
  obtain ⟨hP0, hP2, hP1re⟩ := normal_form_of_compactTriangle P
  obtain ⟨hQ0, hQ2, hQ1re⟩ := normal_form_of_compactTriangle Q
  set gP : PSL(2, ℝ) := (geodesicBetween (P.vertex 0) (P.vertex 2))⁻¹
  set gQ : PSL(2, ℝ) := (geodesicBetween (Q.vertex 0) (Q.vertex 2))⁻¹
  have hd_eq : dist (P.vertex 0) (P.vertex 2) = dist (Q.vertex 0) (Q.vertex 2) := by
    simpa [dist_comm] using h 2
  set d := dist (Q.vertex 0) (Q.vertex 2)
  have hd : 0 < d := dist_pos.2 (Q.vertex_injective.ne (by decide))
  have hP2' : gP • P.vertex 2 = geodesicLine 1 d := by rw [← hd_eq]; exact hP2
  set t := Real.exp d
  have ht1 : 1 < t := Real.one_lt_exp_iff.2 hd
  set CP : ℍ := gP • P.vertex 1
  set CQ : ℍ := gQ • Q.vertex 1
  set a := dist (Q.vertex 0) (Q.vertex 1)
  set b := dist (Q.vertex 1) (Q.vertex 2)
  have haP : dist UpperHalfPlane.I CP = a := by
    rw [← hP0, (isometry_smul ℍ gP).dist_eq]
    simpa using h 0
  have haQ : dist UpperHalfPlane.I CQ = a := by
    rw [← hQ0, (isometry_smul ℍ gQ).dist_eq]
  have hbP : dist CP (geodesicLine 1 d) = b := by
    rw [← hP2', (isometry_smul ℍ gP).dist_eq]
    simpa using h 1
  have hbQ : dist CQ (geodesicLine 1 d) = b := by
    rw [← hQ2, (isometry_smul ℍ gQ).dist_eq]
  have eqI (C : ℍ) (hIC : dist UpperHalfPlane.I C = a) :
      C.re ^ 2 + C.im ^ 2 + 1 = 2 * C.im * Real.cosh a := by
    have hc := UpperHalfPlane.cosh_dist' UpperHalfPlane.I C
    rw [hIC, UpperHalfPlane.I_re, UpperHalfPlane.I_im] at hc
    have him : C.im ≠ 0 := C.im_pos.ne'
    field_simp at hc
    linarith
  have eqB (C : ℍ) (hBC : dist C (geodesicLine 1 d) = b) :
      C.re ^ 2 + C.im ^ 2 + t ^ 2 = 2 * t * C.im * Real.cosh b := by
    have hc := UpperHalfPlane.cosh_dist' C (geodesicLine 1 d)
    have hBre : (geodesicLine 1 d).re = 0 := by rw [geodesicLine_one_apply]; rfl
    have hBim : (geodesicLine 1 d).im = t := by rw [geodesicLine_one_apply]; rfl
    rw [hBC, hBre, hBim] at hc
    have him : C.im ≠ 0 := C.im_pos.ne'
    have ht0 : t ≠ 0 := (Real.exp_pos d).ne'
    field_simp at hc
    linarith
  have hPI := eqI CP haP
  have hPB := eqB CP hbP
  have hQI := eqI CQ haQ
  have hQB := eqB CQ hbQ
  have hdiffP : 2 * CP.im * (t * Real.cosh b - Real.cosh a) = t ^ 2 - 1 := by linarith
  have hdiffQ : 2 * CQ.im * (t * Real.cosh b - Real.cosh a) = t ^ 2 - 1 := by linarith
  have hfac_ne : t * Real.cosh b - Real.cosh a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdiffP
    nlinarith [ht1]
  have him_eq : CP.im = CQ.im := by
    apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hfac_ne)
    linarith
  have hre_sq : CP.re ^ 2 = CQ.re ^ 2 := by
    rw [him_eq] at hPI
    linarith
  have hre_eq : CP.re = CQ.re := by
    nlinarith [hP1re, hQ1re]
  have hv1 : CP = CQ := UpperHalfPlane.ext_re_im hre_eq him_eq
  have hPQ : gP • P = gQ • Q := CompactConvexPolygon.ext (funext fun i ↦ by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      CompactConvexPolygon.vertex_smul]
    · exact hP0.trans hQ0.symm
    · exact hv1
    · exact hP2'.trans hQ2.symm)
  exact ⟨gQ⁻¹ * gP, by rw [mul_smul, hPQ, inv_smul_smul]⟩

/-- **Equilateral iff equiangular**: a compact convex hyperbolic triangle has all three sides of
equal hyperbolic length if and only if all three of its interior angles are equal. -/
theorem equilateral_iff_equiangular_compactTriangle (P : CompactConvexPolygon 3) :
    (dist (P.vertex 0) (P.vertex 1) = dist (P.vertex 1) (P.vertex 2) ∧
      dist (P.vertex 1) (P.vertex 2) = dist (P.vertex 2) (P.vertex 0)) ↔
      (P.interiorAngle 0 = P.interiorAngle 1 ∧ P.interiorAngle 1 = P.interiorAngle 2) := by
  let Q := rotateCompactTriangle P 1
  refine ⟨fun ⟨h01, h12⟩ ↦ ?_, fun ⟨ha01, ha12⟩ ↦ ?_⟩
  · have hdist (i : Fin 3) :
        dist (P.vertex i) (P.vertex (i + 1)) = dist (Q.vertex i) (Q.vertex (i + 1)) := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        vertex_rotateCompactTriangle, Fin.reduceAdd, zero_add, Q]
      · exact h01
      · exact h12
      · exact (h01.trans h12).symm
    obtain ⟨g, hg⟩ := exists_smul_eq_of_dist_vertex_eq hdist
    have hang (i : Fin 3) : P.interiorAngle i = P.interiorAngle (i + 1) := by
      calc P.interiorAngle i = (g • P).interiorAngle i := (P.interiorAngle_smul g i).symm
        _ = Q.interiorAngle i := by rw [hg]
        _ = P.interiorAngle (i + 1) := by simp [Q]
    exact ⟨hang 0, hang 1⟩
  · have hang (i : Fin 3) : P.interiorAngle i = Q.interiorAngle i := by
      fin_cases i <;> simp [Q, ha01, ha12]
    exact ⟨by simpa [Q] using dist_vertex_eq_of_interiorAngle_eq hang 0,
      by simpa [Q] using dist_vertex_eq_of_interiorAngle_eq hang 1⟩

/-- In an equiangular hyperbolic triangle `P` with common angle `α`, the hyperbolic cosine of its
side length equals `cos α / (1 - cos α)`. -/
private theorem cosh_side_of_equiangular_compactTriangle {P : CompactConvexPolygon 3}
    (hP : P.interiorAngle 0 = P.interiorAngle 1 ∧ P.interiorAngle 1 = P.interiorAngle 2) :
    Real.cosh (dist (P.vertex 0) (P.vertex 1)) =
      Real.cos (P.interiorAngle 0) / (1 - Real.cos (P.interiorAngle 0)) := by
  have h0 : 0 < P.interiorAngle 0 := P.interiorAngle_pos 0
  have hpi : P.interiorAngle 0 < π := P.interiorAngle_lt_pi 0
  have hcos_lt : Real.cos (P.interiorAngle 0) < 1 := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi.le h0
    rwa [Real.cos_zero] at hlt
  have hcos_gt : -1 < Real.cos (P.interiorAngle 0) := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hpi
    rwa [Real.cos_pi] at hlt
  have hlaw := cosh_dist_vertex_compactTriangle P 0
  have h2 : (0 : Fin 3) + 2 = 2 := by decide
  rw [zero_add, h2, ← hP.1, ← hP.2, ← hP.1, ← sq (Real.sin _), Real.sin_sq] at hlaw
  rw [hlaw]
  have h1 : 1 - Real.cos (P.interiorAngle 0) ≠ 0 := by linarith
  have h1' : 1 + Real.cos (P.interiorAngle 0) ≠ 0 := by linarith
  have hfac : 1 - Real.cos (P.interiorAngle 0) ^ 2 =
      (1 - Real.cos (P.interiorAngle 0)) * (1 + Real.cos (P.interiorAngle 0)) := by ring
  rw [hfac]
  field_simp
  ring

/-- **Scaling of equilateral hyperbolic triangles**: between any two equiangular (equilateral)
compact hyperbolic triangles, larger side length is strictly equivalent to smaller interior
angle. -/
theorem equilateral_angle_lt_iff_side_gt {P Q : CompactConvexPolygon 3}
    (hP : P.interiorAngle 0 = P.interiorAngle 1 ∧ P.interiorAngle 1 = P.interiorAngle 2)
    (hQ : Q.interiorAngle 0 = Q.interiorAngle 1 ∧ Q.interiorAngle 1 = Q.interiorAngle 2) :
    Q.interiorAngle 0 < P.interiorAngle 0 ↔
      dist (P.vertex 0) (P.vertex 1) < dist (Q.vertex 0) (Q.vertex 1) := by
  have hP0 : 0 < P.interiorAngle 0 := P.interiorAngle_pos 0
  have hPpi : P.interiorAngle 0 < π := P.interiorAngle_lt_pi 0
  have hQ0 : 0 < Q.interiorAngle 0 := Q.interiorAngle_pos 0
  have hQpi : Q.interiorAngle 0 < π := Q.interiorAngle_lt_pi 0
  have hcosP_lt : Real.cos (P.interiorAngle 0) < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hPpi.le hP0
  have hcosQ_lt : Real.cos (Q.interiorAngle 0) < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hQpi.le hQ0
  have hcosh_iff : dist (P.vertex 0) (P.vertex 1) < dist (Q.vertex 0) (Q.vertex 1) ↔
      Real.cosh (dist (P.vertex 0) (P.vertex 1)) <
        Real.cosh (dist (Q.vertex 0) (Q.vertex 1)) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
  rw [hcosh_iff, cosh_side_of_equiangular_compactTriangle hP,
    cosh_side_of_equiangular_compactTriangle hQ,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  have hcos_iff : Q.interiorAngle 0 < P.interiorAngle 0 ↔
      Real.cos (P.interiorAngle 0) < Real.cos (Q.interiorAngle 0) := by
    refine ⟨fun h ↦ Real.cos_lt_cos_of_nonneg_of_le_pi hQ0.le hPpi.le h, fun h ↦ ?_⟩
    by_contra! hle
    exact (Real.cos_le_cos_of_nonneg_of_le_pi hP0.le hQpi.le hle).not_gt h
  rw [hcos_iff]
  constructor <;> intro h <;> linarith

/-! ### 4. Equilateral Triangles of Angle `2π / n` (`n > 6`) and the `(3, 7)` Plane Tiling -/

/-- For every natural number `n > 6`, there exists a compact convex equilateral hyperbolic triangle
whose three interior angles equal `2π / n`, with positive equal side lengths and hyperbolic area
`π - 6π / n`. -/
theorem exists_equilateral_compactTriangle_two_pi_div {n : ℕ} (hn : 6 < n) :
    ∃ T : CompactConvexPolygon 3,
      (∀ i : Fin 3, T.interiorAngle i = 2 * π / n) ∧
        (dist (T.vertex 0) (T.vertex 1) = dist (T.vertex 1) (T.vertex 2) ∧
          dist (T.vertex 1) (T.vertex 2) = dist (T.vertex 2) (T.vertex 0)) ∧
        0 < dist (T.vertex 0) (T.vertex 1) ∧
        (volume T.carrier).toReal = π - 6 * π / n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_six : (6 : ℝ) < n := by exact_mod_cast hn
  have hθ_pos : 0 < 2 * π / n := div_pos (by positivity) hn_pos
  have hsum : 2 * π / n + 2 * π / n + 2 * π / n < π := by
    rw [show 2 * π / n + 2 * π / n + 2 * π / n = 6 * π / n by ring, div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  obtain ⟨P, h0, h1, h2⟩ := ConvexPolygon.exists_interiorAngle_eq_iff.2
    ⟨hθ_pos.le, hθ_pos.le, hθ_pos.le, hsum⟩
  have hfin : ∀ i : Fin 3, ∃ z : ℍ, P.vertex i = .inl z := fun i ↦ by
    have hne : P.interiorAngle i ≠ 0 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    rw [ne_eq, P.interiorAngle_eq_zero_iff, Sum.not_isRight, Sum.isLeft_iff] at hne
    exact hne
  obtain ⟨T, hTP⟩ := P.exists_eq_toConvexPolygon hfin
  have hang (i : Fin 3) : T.interiorAngle i = 2 * π / n := by
    rw [← T.interiorAngle_toConvexPolygon i, hTP]
    fin_cases i <;> assumption
  have heq : dist (T.vertex 0) (T.vertex 1) = dist (T.vertex 1) (T.vertex 2) ∧
      dist (T.vertex 1) (T.vertex 2) = dist (T.vertex 2) (T.vertex 0) :=
    (equilateral_iff_equiangular_compactTriangle T).2
      ⟨by rw [hang 0, hang 1], by rw [hang 1, hang 2]⟩
  refine ⟨T, hang, heq, dist_pos.2 (T.vertex_ne_vertex_add_one 0), ?_⟩
  rw [volume_compactTriangle_carrier, hang 0, hang 1, hang 2]
  ring

/-- A compact convex equilateral hyperbolic triangle whose three interior angles are `2π / 7`
(sized so that `7` equilateral triangles meet around each vertex). -/
def equilateralHyperbolicTriangleSeven : CompactConvexPolygon 3 :=
  (exists_equilateral_compactTriangle_two_pi_div (by decide : 6 < 7)).choose

/-- The common hyperbolic side length of `equilateralHyperbolicTriangleSeven`. -/
def equilateralHyperbolicSideSeven : ℝ :=
  dist (equilateralHyperbolicTriangleSeven.vertex 0)
    (equilateralHyperbolicTriangleSeven.vertex 1)

/-- Unfolded definition of `equilateralHyperbolicSideSeven`. -/
theorem equilateralHyperbolicSideSeven_def :
    equilateralHyperbolicSideSeven =
      dist (equilateralHyperbolicTriangleSeven.vertex 0)
        (equilateralHyperbolicTriangleSeven.vertex 1) := by
  rfl

@[simp, grind =]
theorem interiorAngle_equilateralHyperbolicTriangleSeven (i : Fin 3) :
    equilateralHyperbolicTriangleSeven.interiorAngle i = 2 * π / 7 := by
  exact (exists_equilateral_compactTriangle_two_pi_div (by decide : 6 < 7)).choose_spec.1 i

/-- All three hyperbolic side lengths of `equilateralHyperbolicTriangleSeven` equal
`equilateralHyperbolicSideSeven`. -/
theorem dist_vertex_equilateralHyperbolicTriangleSeven (i : Fin 3) :
    dist (equilateralHyperbolicTriangleSeven.vertex i)
      (equilateralHyperbolicTriangleSeven.vertex (i + 1)) =
      equilateralHyperbolicSideSeven := by
  obtain ⟨-, ⟨h01, h12⟩, -, -⟩ :=
    (exists_equilateral_compactTriangle_two_pi_div (by decide : 6 < 7)).choose_spec
  rw [equilateralHyperbolicSideSeven_def]
  fin_cases i
  · rfl
  · exact h01.symm
  · exact (h01.trans h12).symm

/-- The hyperbolic side length of `equilateralHyperbolicTriangleSeven` is strictly positive. -/
theorem equilateralHyperbolicSideSeven_pos : 0 < equilateralHyperbolicSideSeven := by
  rw [equilateralHyperbolicSideSeven_def]
  exact (exists_equilateral_compactTriangle_two_pi_div (by decide : 6 < 7)).choose_spec.2.2.1

/-- An equilateral hyperbolic triangle with interior angles `2π / 7` has hyperbolic area `π / 7`. -/
theorem volume_equilateralHyperbolicTriangleSeven :
    (volume equilateralHyperbolicTriangleSeven.carrier).toReal = π / 7 := by
  rw [volume_compactTriangle_carrier]
  simp only [interiorAngle_equilateralHyperbolicTriangleSeven]
  ring

/-- **The `(2, 3, n)` hyperbolic triangle group and tessellation (`n > 6`)**: for every `n > 6`,
there exists a `(2, 3, n)` fundamental triangle `P` (with interior angles `π / 2`, `π / 3`,
`π / n` and area `(π - 6π / n) / 6`, i.e., one-sixth of the `(2π / n)` equilateral triangle) whose
orientation-preserving triangle group `P.triangleGroup ≤ PSL(2, ℝ)` is a cofinite Fuchsian group
isomorphic to `TauCeti.TriangleGroup 2 3 n`, and whose doubled quadrilateral `D` is a measurable
fundamental domain whose translates have pairwise disjoint interiors and cover both `ℍ` and, via
`poincareDiskHomeomorph`, the entire Poincaré unit disk `Complex.UnitDisc`. -/
theorem exists_hyperbolic_two_three_tiling {n : ℕ} (hn : 6 < n) :
    ∃ (P : ConvexPolygon 3) (D : ConvexPolygon 4),
      P.interiorAngle 0 = π / 2 ∧
        P.interiorAngle 1 = π / 3 ∧
        P.interiorAngle 2 = π / n ∧
        (volume P.carrier).toReal = (π - 6 * π / n) / 6 ∧
        P.triangleGroup.IsCofinite ∧
        Nonempty (TauCeti.TriangleGroup 2 3 n ≃* P.triangleGroup) ∧
        IsFundamentalDomain P.triangleGroup D.carrier ∧
        (∀ γ : P.triangleGroup, γ ≠ 1 →
          Disjoint ((γ : PSL(2, ℝ)) • interior D.carrier) (interior D.carrier)) ∧
        ((⋃ γ : P.triangleGroup, (γ : PSL(2, ℝ)) • D.carrier) = Set.univ) ∧
        ((⋃ γ : P.triangleGroup,
          poincareDiskHomeomorph '' ((γ : PSL(2, ℝ)) • D.carrier)) = Set.univ) := by
  let p : TauCeti.TriangleOrder := .elliptic 2 (by decide)
  let q : TauCeti.TriangleOrder := .elliptic 3 (by decide)
  let r : TauCeti.TriangleOrder := .elliptic n (by omega)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_six : (6 : ℝ) < n := by exact_mod_cast hn
  have hhyp : TauCeti.TriangleOrder.IsHyperbolic p q r := by
    rw [TauCeti.TriangleOrder.isHyperbolic_iff]
    simp only [p, q, r, TauCeti.TriangleOrder.reciprocal_elliptic]
    have hinv : (n : ℝ)⁻¹ < (6 : ℝ)⁻¹ := inv_strictAnti₀ (by positivity) hn_six
    linarith
  obtain ⟨P, hp, hq, hr, hcof, hequiv⟩ := hhyp.exists_isCofinite_triangleGroup
  simp only [p, q, r, TauCeti.TriangleOrder.angle_elliptic] at hp hq hr
  dsimp only [p, q, r] at hequiv
  rw [TauCeti.TriangleOrder.order_elliptic, TauCeti.TriangleOrder.order_elliptic,
    TauCeti.TriangleOrder.order_elliptic] at hequiv
  have h0_acute : (P.rotate 1).interiorAngle 0 < π / 2 := by
    rw [P.interiorAngle_rotate, zero_add, hq]
    linarith [Real.pi_pos]
  have h1_acute : (P.rotate 1).interiorAngle 1 < π / 2 := by
    have h12 : (1 : Fin 3) + 1 = 2 := by decide
    rw [P.interiorAngle_rotate, h12, hr]
    exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  let D : ConvexPolygon 4 := (P.rotate 1).doubleTriangle h0_acute h1_acute
  let σ := (P.rotate 1).doubleTriangleSidePairing h0_acute h1_acute
  have hP_div : ∀ i : Fin 3, ∃ m : ℕ, (P.rotate 1).interiorAngle i = π / m := fun i ↦ by
    rw [P.interiorAngle_rotate]
    generalize i + 1 = j
    fin_cases j
    · exact ⟨2, by simpa using hp⟩
    · exact ⟨3, by simpa using hq⟩
    · exact ⟨n, hr⟩
  have hcyc := ConvexPolygon.orderOf_doubleTriangleSidePairing_cycleMap_mul_cycleAngleSum
    (h₀ := h0_acute) (h₁ := h1_acute) hP_div
  have hpar := ConvexPolygon.isParabolic_doubleTriangleSidePairing_cycleMap
    (h₀ := h0_acute) (h₁ := h1_acute)
  have hlf' := σ.locallyFinite_smul_carrier_of_isParabolic hcyc hpar
  have hdisj' := σ.disjoint_smul_interior_carrier_of_isParabolic hcyc hpar
  have hgrp : Subgroup.closure (Set.range σ.map) = P.triangleGroup := by
    rw [← ConvexPolygon.triangleGroup_eq_closure_range_doubleTriangleSidePairing_map
      h0_acute h1_acute, P.triangleGroup_rotate 1]
  have hlf : LocallyFinite fun γ : P.triangleGroup ↦ (γ : PSL(2, ℝ)) • D.carrier :=
    hgrp ▸ hlf'
  have hdisj : ∀ γ : P.triangleGroup, γ ≠ 1 →
      Disjoint ((γ : PSL(2, ℝ)) • interior D.carrier) (interior D.carrier) :=
    hgrp ▸ hdisj'
  have hmap : ∀ i, σ.map i ∈ P.triangleGroup := by
    rw [← P.triangleGroup_rotate 1]
    exact ConvexPolygon.doubleTriangleSidePairing_map_mem_triangleGroup
  have hfund : IsFundamentalDomain P.triangleGroup D.carrier :=
    σ.isFundamentalDomain_carrier hmap hlf hdisj
  have hcover : ⋃ γ : P.triangleGroup, (γ : PSL(2, ℝ)) • D.carrier = Set.univ :=
    σ.iUnion_smul_carrier_eq_univ hmap hlf
  have hcover_disk :
      ⋃ γ : P.triangleGroup, poincareDiskHomeomorph '' ((γ : PSL(2, ℝ)) • D.carrier) =
        Set.univ := by
    rw [← Set.image_iUnion, hcover, Set.image_univ,
      Set.range_eq_univ.2 poincareDiskHomeomorph.surjective]
  have hvol : (volume P.carrier).toReal = (π - 6 * π / n) / 6 := by
    rw [volume_convexTriangle_carrier, hp, hq, hr]
    ring
  exact ⟨P, D, hp, hq, hr, hvol, hcof, hequiv, hfund, hdisj, hcover, hcover_disk⟩

/-- **The `(2, 3, 7)` Hurwitz / `(3, 7)` hyperbolic plane tiling**: there exists a `(2, 3, 7)`
fundamental triangle `P` of area `π / 42` (`1 / 6` of `equilateralHyperbolicTriangleSeven`'s area
`π / 7`) whose `π / 7` vertex is finite in `ℍ` with rotational stabilizer of order `7` in
`P.triangleGroup`, such that `P.triangleGroup` is a cofinite Fuchsian group isomorphic to
`TauCeti.TriangleGroup 2 3 7` whose fundamental-domain translates tile both `ℍ` and the Poincaré
disk `Complex.UnitDisc`. -/
theorem exists_hyperbolic_two_three_seven_tiling :
    ∃ (P : ConvexPolygon 3) (D : ConvexPolygon 4),
      P.interiorAngle 0 = π / 2 ∧
        P.interiorAngle 1 = π / 3 ∧
        P.interiorAngle 2 = π / 7 ∧
        (volume P.carrier).toReal = π / 42 ∧
        (volume equilateralHyperbolicTriangleSeven.carrier).toReal =
          6 * (volume P.carrier).toReal ∧
        (∃ v : ℍ, P.vertex 2 = .inl v ∧
          Nat.card (MulAction.stabilizer P.triangleGroup v) = 7) ∧
        P.triangleGroup.IsCofinite ∧
        Nonempty (TauCeti.TriangleGroup 2 3 7 ≃* P.triangleGroup) ∧
        IsFundamentalDomain P.triangleGroup D.carrier ∧
        (∀ γ : P.triangleGroup, γ ≠ 1 →
          Disjoint ((γ : PSL(2, ℝ)) • interior D.carrier) (interior D.carrier)) ∧
        ((⋃ γ : P.triangleGroup, (γ : PSL(2, ℝ)) • D.carrier) = Set.univ) ∧
        ((⋃ γ : P.triangleGroup,
          poincareDiskHomeomorph '' ((γ : PSL(2, ℝ)) • D.carrier)) = Set.univ) := by
  obtain ⟨P, D, hp, hq, hr, hvol, hcof, hequiv, hfund, hdisj, hcover, hcover_disk⟩ :=
    exists_hyperbolic_two_three_tiling (n := 7) (by decide)
  have hvol42 : (volume P.carrier).toReal = π / 42 := by
    rw [hvol]
    norm_num
    ring
  have hsix : (volume equilateralHyperbolicTriangleSeven.carrier).toReal =
      6 * (volume P.carrier).toReal := by
    rw [volume_equilateralHyperbolicTriangleSeven, hvol42]
    ring
  have hv2_left : (P.vertex 2).isLeft := by
    rw [← Sum.not_isRight, ← P.interiorAngle_eq_zero_iff, hr]
    positivity
  obtain ⟨v, hv⟩ := Sum.isLeft_iff.1 hv2_left
  let p : TauCeti.TriangleOrder := .elliptic 2 (by decide)
  let q : TauCeti.TriangleOrder := .elliptic 3 (by decide)
  let r : TauCeti.TriangleOrder := .elliptic 7 (by decide)
  have hstab : Nat.card (MulAction.stabilizer P.triangleGroup v) = 7 := by
    have hp' : P.interiorAngle 0 = p.angle := by simpa [p] using hp
    have hq' : P.interiorAngle 1 = q.angle := by simpa [q] using hq
    have hr' : P.interiorAngle 2 = r.angle := by simpa [r] using hr
    simpa [r] using P.natCard_stabilizer_triangleGroup hp' hq' hr' hv
  exact ⟨P, D, hp, hq, hr, hvol42, hsix, ⟨v, hv, hstab⟩, hcof, hequiv, hfund, hdisj,
    hcover, hcover_disk⟩

end Hyperbolic

namespace Euclidean

open EuclideanGeometry

/-! ### 5. Euclidean Unit Equilateral Triangle, Scaling Failure, and Combinatorial Isoperimetry -/

/-- First vertex `(0, 0)` of the standard unit equilateral triangle in `EuclideanSpace ℝ (Fin 2)`.
-/
def eucTriV0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(0 : ℝ), 0]

/-- Second vertex `(1, 0)` of the standard unit equilateral triangle in `EuclideanSpace ℝ (Fin 2)`.
-/
def eucTriV1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ), 0]

/-- Third vertex `(1 / 2, √3 / 2)` of the standard unit equilateral triangle in
`EuclideanSpace ℝ (Fin 2)`. -/
def eucTriV2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ) / 2, Real.sqrt 3 / 2]

/-- Unfolded definition of `eucTriV0`. -/
theorem eucTriV0_def : eucTriV0 = WithLp.toLp 2 ![(0 : ℝ), 0] := by
  rfl

/-- Unfolded definition of `eucTriV1`. -/
theorem eucTriV1_def : eucTriV1 = WithLp.toLp 2 ![(1 : ℝ), 0] := by
  rfl

/-- Unfolded definition of `eucTriV2`. -/
theorem eucTriV2_def : eucTriV2 = WithLp.toLp 2 ![(1 : ℝ) / 2, Real.sqrt 3 / 2] := by
  rfl

@[simp, grind =]
theorem eucTriV0_apply_zero : eucTriV0 0 = 0 := by
  rfl

@[simp, grind =]
theorem eucTriV0_apply_one : eucTriV0 1 = 0 := by
  rfl

@[simp, grind =]
theorem eucTriV1_apply_zero : eucTriV1 0 = 1 := by
  rfl

@[simp, grind =]
theorem eucTriV1_apply_one : eucTriV1 1 = 0 := by
  rfl

@[simp, grind =]
theorem eucTriV2_apply_zero : eucTriV2 0 = 1 / 2 := by
  rfl

@[simp, grind =]
theorem eucTriV2_apply_one : eucTriV2 1 = Real.sqrt 3 / 2 := by
  rfl

/-- The Euclidean distance between `eucTriV0` and `eucTriV1` equals `1`. -/
theorem dist_eucTriV0_eucTriV1 : dist eucTriV0 eucTriV1 = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- The Euclidean distance between `eucTriV1` and `eucTriV2` equals `1`. -/
theorem dist_eucTriV1_eucTriV2 : dist eucTriV1 eucTriV2 = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [eucTriV1_apply_zero, eucTriV2_apply_zero, eucTriV1_apply_one, eucTriV2_apply_one,
    Real.dist_eq, zero_sub, sq_abs]
  have hsq : (1 - (1 : ℝ) / 2) ^ 2 + (-Real.sqrt 3 / 2) ^ 2 = 1 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    linarith
  rw [show -(Real.sqrt 3 / 2) = -Real.sqrt 3 / 2 by ring, hsq, Real.sqrt_one]

/-- The Euclidean distance between `eucTriV2` and `eucTriV0` equals `1`. -/
theorem dist_eucTriV2_eucTriV0 : dist eucTriV2 eucTriV0 = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [eucTriV2_apply_zero, eucTriV0_apply_zero, eucTriV2_apply_one, eucTriV0_apply_one,
    Real.dist_eq, sub_zero, sq_abs]
  have hsq : ((1 : ℝ) / 2) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    linarith
  rw [hsq, Real.sqrt_one]

private theorem affineIndependent_eucTri :
    AffineIndependent ℝ ![eucTriV0, eucTriV1, eucTriV2] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨j, hj⟩ := i
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
  have hsum : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [hsum, Finset.sum_pair (by decide)] at h0 h1
  simp only [vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, eucTriV0_apply_zero, eucTriV0_apply_one, eucTriV1_apply_zero,
    eucTriV1_apply_one, eucTriV2_apply_zero, eucTriV2_apply_one, smul_eq_mul] at h0 h1
  have hsqrt : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ⟨2, by decide⟩ = 0 := by nlinarith
  have hc1 : c ⟨1, by decide⟩ = 0 := by linarith
  fin_cases j
  · exact absurd rfl hj
  · exact hc1
  · exact hc2

/-- The 2D Lebesgue area of the unit Euclidean equilateral triangle with vertices `eucTriV0`,
`eucTriV1`, `eucTriV2` equals `√3 / 4`. -/
theorem volume_convexHull_eucTri :
    (volume (convexHull ℝ
      ({eucTriV0, eucTriV1, eucTriV2} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
      Real.sqrt 3 / 4 := by
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![eucTriV0, eucTriV1, eucTriV2], affineIndependent_eucTri⟩
  have hrange : Set.range t.points = {eucTriV0, eucTriV1, eucTriV2} := by
    ext x
    simp only [t, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    simp [finrank_euclideanSpace]
  have hvol_eq := Affine.Simplex.volume_eq_volume_real_closedInterior hfinrank t
  rw [← Affine.Simplex.convexHull_eq_closedInterior, hrange, Measure.real_def] at hvol_eq
  rw [← hvol_eq, t.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2)
    (by decide) (by decide) (by decide)]
  simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  have hd10 : dist eucTriV1 eucTriV0 = 1 := by rw [dist_comm, dist_eucTriV0_eucTriV1]
  have hd02 : dist eucTriV0 eucTriV2 = 1 := by rw [dist_comm, dist_eucTriV2_eucTriV0]
  have hcos : Real.cos (∠ eucTriV1 eucTriV0 eucTriV2) = 1 / 2 := by
    rw [angle, InnerProductGeometry.cos_angle]
    have hn1 : ‖eucTriV1 -ᵥ eucTriV0‖ = 1 := by rwa [← dist_eq_norm_vsub]
    have hn2 : ‖eucTriV2 -ᵥ eucTriV0‖ = 1 := by
      rw [← dist_eq_norm_vsub, dist_eucTriV2_eucTriV0]
    rw [hn1, hn2, mul_one, div_one, vsub_eq_sub, vsub_eq_sub, PiLp.inner_apply, Fin.sum_univ_two]
    simp
  have hsin : Real.sin (∠ eucTriV1 eucTriV0 eucTriV2) = Real.sqrt 3 / 2 := by
    have hsin_nonneg : 0 ≤ Real.sin (∠ eucTriV1 eucTriV0 eucTriV2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _)
    rw [← Real.sqrt_sq hsin_nonneg, Real.sin_sq, hcos]
    have hsq : 1 - ((1 : ℝ) / 2) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
      linarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hd10, hd02, hsin]
  ring

/-- Scaling a subset `R` of `EuclideanSpace ℝ (Fin 2)` by a natural number `k` multiplies its 2D
Lebesgue area by `k²`. -/
theorem volume_natCast_smul_plane (R : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    (volume ((k : ℝ) • R)).toReal = (k : ℝ) ^ 2 * (volume R).toReal := by
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    simp [finrank_euclideanSpace]
  rw [Measure.addHaar_smul, hfinrank, abs_of_nonneg (sq_nonneg (k : ℝ)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg (k : ℝ))]

/-- For any region `R` of positive finite 2D Lebesgue area and `k ≥ 1`, the scaled region
`(k : ℝ) • R` has strictly positive finite area. -/
theorem volume_natCast_smul_plane_pos {R : Set (EuclideanSpace ℝ (Fin 2))}
    (hR : 0 < (volume R).toReal) {k : ℕ} (hk : 1 ≤ k) :
    0 < (volume ((k : ℝ) • R)).toReal := by
  rw [volume_natCast_smul_plane]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  exact mul_pos (sq_pos_of_pos hk_pos) hR

/-- **Euclidean perimeter-to-area ratio vanishes under scaling**: for any planar region `R` of
positive finite area and any base perimeter `L`, the ratio `(k * L) / |(k : ℝ) • R|` tends to `0`
as `k → ∞`. -/
theorem tendsto_scaled_perimeter_div_volume_atTop {R : Set (EuclideanSpace ℝ (Fin 2))}
    (hR : 0 < (volume R).toReal) (L : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) * L) / (volume ((k : ℝ) • R)).toReal)
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (L / (volume R).toReal) * (k : ℝ)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_const_nhds (x := L / (volume R).toReal)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hk)
  have hR0 : (volume R).toReal ≠ 0 := hR.ne'
  rw [volume_natCast_smul_plane]
  field_simp

/-- **Failure of linear isoperimetry in the Euclidean plane**: for any planar region `R` of
positive finite area and any base perimeter `L`, there is no positive constant `c > 0` such that
`c * |(k : ℝ) • R| ≤ k * L` holds for all `k ≥ 1`. -/
theorem not_exists_linear_isoperimetric_constant_plane_scaling
    {R : Set (EuclideanSpace ℝ (Fin 2))} (hR : 0 < (volume R).toReal) (L : ℝ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → c * (volume ((k : ℝ) • R)).toReal ≤ (k : ℝ) * L := by
  rintro ⟨c, hc, hbound⟩
  have hcR : 0 < c * (volume R).toReal := mul_pos hc hR
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (L / (c * (volume R).toReal)))
  have hk1_real : (1 : ℝ) < k := (le_max_left _ _).trans_lt hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk1_real.le
  have hkL : L / (c * (volume R).toReal) < k := (le_max_right _ _).trans_lt hk
  have hlt : L < (k : ℝ) * (c * (volume R).toReal) := (div_lt_iff₀ hcR).1 hkL
  have hle := hbound k hk1
  rw [volume_natCast_smul_plane] at hle
  have hk_pos : (0 : ℝ) < k := by linarith
  nlinarith

/-- **Equivalence of combinatorial and geometric linear isoperimetric inequalities**: for any
combinatorial perimeter sequence `P : ℕ → ℕ`, combinatorial area sequence `A : ℕ → ℕ`, positive
unit edge length `s > 0`, and positive unit triangle area `a > 0`, `P` and `A` satisfy a linear
isoperimetric inequality `c * A r ≤ P r` (`c > 0`) if and only if the geometric perimeter `s * P r`
and geometric area `a * A r` satisfy `c' * (a * A r) ≤ s * P r` for some `c' > 0`. -/
theorem combinatorial_linear_isoperimetric_iff_geometric (P A : ℕ → ℕ) {s a : ℝ}
    (hs : 0 < s) (ha : 0 < a) :
    (∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, c * (A r : ℝ) ≤ (P r : ℝ)) ↔
      (∃ c' : ℝ, 0 < c' ∧ ∀ r : ℕ, c' * (a * (A r : ℝ)) ≤ s * (P r : ℝ)) := by
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c * s / a, div_pos (mul_pos hc hs) ha, fun r ↦ ?_⟩,
    fun ⟨c', hc', h⟩ ↦ ⟨c' * a / s, div_pos (mul_pos hc' ha) hs, fun r ↦ ?_⟩⟩
  · have hmul : c * s / a * (a * (A r : ℝ)) = s * (c * (A r : ℝ)) := by
      field_simp
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (h r) hs.le
  · have hmul : c' * a / s * (A r : ℝ) = s⁻¹ * (c' * (a * (A r : ℝ))) := by
      field_simp
    rw [hmul]
    calc s⁻¹ * (c' * (a * (A r : ℝ))) ≤ s⁻¹ * (s * (P r : ℝ)) :=
          mul_le_mul_of_nonneg_left (h r) (inv_nonneg.2 hs.le)
      _ = (P r : ℝ) := inv_mul_cancel_left₀ hs.ne' _

end Euclidean

end Papers.arxiv_2404_04389

end
