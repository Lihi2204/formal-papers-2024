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

public import PaperLib.Geometry.Polygon.Triangulation
public import PaperLib.NumericalAnalysis.Approximation.SphericalQuadrature.Lebedev
public import Papers.arxiv_2403_05733.GnomonicGeometry

import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Spherical Polygons, Gnomonic Triangulation, and Composite Cubature Additivity

Formalization of the spherical-polygon, gnomonic-triangulation, and composite cubature additivity
results from Section 2 of Alvise Sommariva's preprint *Numerical cubature and hyperinterpolation
over Spherical Polygons* (`arXiv:2403.05733`):

1. **Complex chart lifts and great-circle face intersections**: `complexAffineLift`,
   `gnomonicLiftPoint`, and `liftComplexSet`, preserving open/compact/measurable sets, commuting
   with finite unions and intersections, mapping proper faces of triangles and distinct cells of
   planar polyhedral subdivisions into great circles of `volume.toSphere`-measure `0`, and
   preserving linear independence of non-collinear triples.
2. **Spherical triangulation of gnomonically simple spherical polygons**: lifting the compact Jordan
   region `poly.closedRegion` of a simple planar polygon `poly : Polygon ℂ m` into an open
   hemisphere (and a closed spherical cap strictly inside it), proving nonempty interior on `S²`,
   and lifting the finite planar triangulation from
   `Polygon.IsSimple.exists_polyhedralSubdivision_closedRegion` to a finite collection of spherical
   triangles covering the spherical polygon with measure-zero pairwise overlaps.
3. **Composite integration and cubature additivity**: finite-piece measure-zero-overlap integral
   additivity on `S²` (`setIntegral_biUnion_finset_toSphere_of_overlap_zero`) and construction of a
   composite positive cubature rule exact of degree `n` on a spherical polygon from positive
   degree-`n` exact rules on the triangles of a triangulation.
4. **Concrete non-degenerate intended-domain witness**: the rational spherical triangle with
   vertices `(3/13, 4/13, 12/13)`, `(-4/13, 3/13, 12/13)`, `(0, -5/13, 12/13)` in the open
   northern hemisphere (inside the cap `12/13 ≤ ⟪x, northPole⟫`), linearly independent and strictly
   containing the north pole `(0, 0, 1)`, together with its simple planar preimage in `ℂ`.

## Main declarations

* `Papers.arxiv_2403_05733.complexAffineLift`,
  `Papers.arxiv_2403_05733.complexAffineLiftMap`,
  `Papers.arxiv_2403_05733.gnomonicLiftPoint`, `Papers.arxiv_2403_05733.liftComplexSet`,
  `Papers.arxiv_2403_05733.liftComplexSet_properFace_inter_measure_zero`,
  `Papers.arxiv_2403_05733.liftComplexSet_polyhedralSubdivision_inter_measure_zero`.
* `Papers.arxiv_2403_05733.liftedPolygonRegion`,
  `Papers.arxiv_2403_05733.nonempty_interior_liftedPolygonRegion`,
  `Papers.arxiv_2403_05733.exists_sphericalTriangulation_liftedPolygonRegion`.
* `Papers.arxiv_2403_05733.setIntegral_biUnion_finset_toSphere_of_overlap_zero`,
  `Papers.arxiv_2403_05733.HasNodesIn`, `Papers.arxiv_2403_05733.IsExactOfDegreeOn`,
  `Papers.arxiv_2403_05733.compositeSphericalQuadratureRule`,
  `Papers.arxiv_2403_05733.compositeSphericalQuadratureRule_isExactOfDegreeOn`,
  `Papers.arxiv_2403_05733.exists_compositeSphericalQuadratureRule_of_triangulation`,
  `Papers.arxiv_2403_05733.exists_compositeSphericalQuadratureRule_of_isSimple`.
* `Papers.arxiv_2403_05733.northPole`, `Papers.arxiv_2403_05733.witnessA`,
  `Papers.arxiv_2403_05733.witnessB`, `Papers.arxiv_2403_05733.witnessC`,
  `Papers.arxiv_2403_05733.northPole_mem_sphericalTriangle_witnessABC`,
  `Papers.arxiv_2403_05733.witnessPlanarTriangle`,
  `Papers.arxiv_2403_05733.witnessPlanarTriangle_isSimple`.

## Source correspondence

* `sphpoly.tex` (`Section 2`, Numerical cubature on spherical
  polygons): spherical triangulation lifted from planar polygon triangulation and composite cubature
  additivity over triangulated polygons.
* Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Papers.arxiv_2403_05733

/-! ### Section 1: Complex Chart Lifts and Great-Circle Face Intersections -/

section ComplexProperFaceOverlap

/-- Affine isometric embedding `ℂ → E3` onto `tangentPlane u` induced by a linear isometry
`e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ`. -/
def complexAffineLift (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (z : ℂ) : E3 :=
  (e z : E3) + (u : E3)

/-- Definitional unfolding of `complexAffineLift`. -/
theorem complexAffineLift_def (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (z : ℂ) :
    complexAffineLift u e z = (e z : E3) + (u : E3) := rfl

/-- `complexAffineLift u e z` agrees with the coercion of `complexToTangentPlane u e z`. -/
@[simp, grind =]
theorem complexAffineLift_eq_coe_complexToTangentPlane (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (z : ℂ) :
    complexAffineLift u e z = ((complexToTangentPlane u e z : tangentPlane (u : E3)) : E3) := rfl

/-- `complexAffineLift u e` is injective. -/
theorem injective_complexAffineLift (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) :
    Function.Injective (complexAffineLift u e) := by
  intro z₁ z₂ h
  have h' : (e z₁ : E3) = (e z₂ : E3) := add_right_cancel h
  exact e.injective (Subtype.ext h')

/-- `complexAffineLift u e` is an affine map `ℂ →ᵃ[ℝ] E3`. -/
def complexAffineLiftMap (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) :
    ℂ →ᵃ[ℝ] E3 where
  toFun := complexAffineLift u e
  linear := (Submodule.subtypeₗᵢ (ℝ ∙ (u : E3))ᗮ).toLinearMap.comp e.toLinearMap
  map_vadd' z w := by
    change (e (w + z) : E3) + (u : E3) = (e w : E3) + ((e z : E3) + (u : E3))
    rw [map_add, Submodule.coe_add]
    abel

/-- `complexAffineLiftMap` evaluates to `complexAffineLift`. -/
@[simp, grind =]
theorem complexAffineLiftMap_apply (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ)
    (z : ℂ) :
    complexAffineLiftMap u e z = complexAffineLift u e z := rfl

/-- Lifting a single point `z : ℂ` onto `openHemisphere u` via `complexToTangentPlane u e` and
`gnomonicInv u`. -/
def gnomonicLiftPoint (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (z : ℂ) :
    openHemisphere (u : E3) :=
  gnomonicInv u (complexToTangentPlane u e z)

/-- Definitional unfolding of `gnomonicLiftPoint`. -/
theorem gnomonicLiftPoint_def (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (z : ℂ) :
    gnomonicLiftPoint u e z = gnomonicInv u (complexToTangentPlane u e z) := rfl

/-- Ambient vector formula for `gnomonicLiftPoint`. -/
@[simp, grind =]
theorem coe_coe_gnomonicLiftPoint_apply (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (z : ℂ) :
    ((gnomonicLiftPoint u e z : sphere (0 : E3) 1) : E3) =
      ‖(e z : E3) + (u : E3)‖⁻¹ • ((e z : E3) + (u : E3)) := rfl

/-- `gnomonicProj u (gnomonicLiftPoint u e z)` recovers `complexToTangentPlane u e z`. -/
@[simp, grind =]
theorem gnomonicProj_gnomonicLiftPoint (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (z : ℂ) :
    gnomonicProj u (gnomonicLiftPoint u e z) = complexToTangentPlane u e z :=
  gnomonicProj_gnomonicInv u _

/-- Lifting a planar subset `S : Set ℂ` onto `S² ⊆ E3` via `complexAffineLift u e` and inverse
gnomonic projection. -/
def liftComplexSet (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (S : Set ℂ) :
    Set (sphere (0 : E3) 1) :=
  gnomonicLiftSet u (complexAffineLift u e '' S)

/-- Definitional unfolding of `liftComplexSet`. -/
theorem liftComplexSet_def (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (S : Set ℂ) :
    liftComplexSet u e S = gnomonicLiftSet u (complexAffineLift u e '' S) := rfl

/-- Membership characterization for `liftComplexSet`. -/
@[simp, grind =]
theorem mem_liftComplexSet_iff {u : sphere (0 : E3) 1} {e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ}
    {S : Set ℂ} {x : sphere (0 : E3) 1} :
    x ∈ liftComplexSet u e S ↔ ∃ z ∈ S, (gnomonicLiftPoint u e z : sphere (0 : E3) 1) = x := by
  rw [liftComplexSet_def, mem_gnomonicLiftSet_iff]
  constructor
  · rintro ⟨hx, z, hzS, hz_eq⟩
    refine ⟨z, hzS, ?_⟩
    have hproj : gnomonicProj u ⟨x, hx⟩ = complexToTangentPlane u e z :=
      Subtype.ext hz_eq.symm
    have := congrArg (fun y ↦ (gnomonicInv u y).1) hproj
    simpa [gnomonicLiftPoint_def] using this.symm
  · rintro ⟨z, hzS, rfl⟩
    refine ⟨(gnomonicLiftPoint u e z).2, z, hzS, ?_⟩
    rw [show (⟨(gnomonicLiftPoint u e z : sphere (0 : E3) 1),
      (gnomonicLiftPoint u e z).2⟩ : openHemisphere (u : E3)) = gnomonicLiftPoint u e z from
      Subtype.ext rfl, gnomonicProj_gnomonicLiftPoint]
    rfl

/-- `liftComplexSet u e` is injective on `Set ℂ`. -/
theorem injective_liftComplexSet (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) :
    Function.Injective (liftComplexSet u e) := by
  have hinv_inj : Function.Injective (gnomonicInv u) := (gnomonicHomeomorph u).symm.injective
  intro S₁ S₂ h
  ext z
  have h1 : (gnomonicLiftPoint u e z : sphere (0 : E3) 1) ∈ liftComplexSet u e S₁ ↔ z ∈ S₁ := by
    simp only [mem_liftComplexSet_iff]
    refine ⟨fun ⟨w, hw, hweq⟩ ↦ ?_, fun hz ↦ ⟨z, hz, rfl⟩⟩
    have hinj : w = z := (complexToTangentPlane u e).injective (hinv_inj (Subtype.ext hweq))
    exact hinj ▸ hw
  have h2 : (gnomonicLiftPoint u e z : sphere (0 : E3) 1) ∈ liftComplexSet u e S₂ ↔ z ∈ S₂ := by
    simp only [mem_liftComplexSet_iff]
    refine ⟨fun ⟨w, hw, hweq⟩ ↦ ?_, fun hz ↦ ⟨z, hz, rfl⟩⟩
    have hinj : w = z := (complexToTangentPlane u e).injective (hinv_inj (Subtype.ext hweq))
    exact hinj ▸ hw
  rw [← h1, ← h2, h]

/-- `liftComplexSet u e` is monotone. -/
theorem liftComplexSet_mono {u : sphere (0 : E3) 1} {e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ}
    {S₁ S₂ : Set ℂ} (h : S₁ ⊆ S₂) :
    liftComplexSet u e S₁ ⊆ liftComplexSet u e S₂ :=
  gnomonicLiftSet_mono (Set.image_mono h)

/-- `liftComplexSet u e` lies in `openHemisphere u`. -/
theorem liftComplexSet_subset_openHemisphere (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (S : Set ℂ) :
    liftComplexSet u e S ⊆ openHemisphere (u : E3) :=
  gnomonicLiftSet_subset_openHemisphere u _

/-- `liftComplexSet u e` commutes with intersections. -/
theorem liftComplexSet_inter (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ)
    (S₁ S₂ : Set ℂ) :
    liftComplexSet u e (S₁ ∩ S₂) = liftComplexSet u e S₁ ∩ liftComplexSet u e S₂ := by
  rw [liftComplexSet_def, Set.image_inter (injective_complexAffineLift u e), gnomonicLiftSet_inter]
  rfl

/-- `liftComplexSet u e` commutes with finite indexed unions. -/
theorem liftComplexSet_biUnion {ι : Type*} (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (s : Finset ι) (S : ι → Set ℂ) :
    liftComplexSet u e (⋃ i ∈ s, S i) = ⋃ i ∈ s, liftComplexSet u e (S i) := by
  simp only [liftComplexSet_def, Set.image_iUnion, gnomonicLiftSet_biUnion]

/-- If `U : Set ℂ` is open, then `liftComplexSet u e U` is open in `S²`. -/
theorem isOpen_liftComplexSet_of_isOpen (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) {U : Set ℂ} (hU : IsOpen U) :
    IsOpen (liftComplexSet u e U) := by
  have heq : liftComplexSet u e U =
      ((↑) : openHemisphere (u : E3) → sphere (0 : E3) 1) ''
        (gnomonicComplexHomeomorph u e ⁻¹' U) := by
    ext x
    simp only [mem_liftComplexSet_iff, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨gnomonicLiftPoint u e z, ?_, rfl⟩
      rw [gnomonicLiftPoint_def, ← gnomonicComplexHomeomorph_symm_apply,
        Homeomorph.apply_symm_apply]
      exact hz
    · rintro ⟨y, hy, rfl⟩
      refine ⟨gnomonicComplexHomeomorph u e y, hy, ?_⟩
      rw [gnomonicLiftPoint_def, ← gnomonicComplexHomeomorph_symm_apply,
        Homeomorph.symm_apply_apply]
  rw [heq]
  exact (Metric.isOpen_openHemisphere (u : E3)).isOpenEmbedding_subtypeVal.isOpenMap _
    (hU.preimage (gnomonicComplexHomeomorph u e).continuous)

/-- If `K : Set ℂ` is compact, then `liftComplexSet u e K` is compact in `S²`. -/
theorem isCompact_liftComplexSet (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ)
    {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (liftComplexSet u e K) :=
  isCompact_gnomonicLiftSet u (hK.image (complexAffineLiftMap u e).continuous_of_finiteDimensional)

/-- If `K : Set ℂ` is compact, then `liftComplexSet u e K` is Borel measurable in `S²`. -/
theorem measurableSet_liftComplexSet (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ)
    {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet (liftComplexSet u e K) :=
  (isCompact_liftComplexSet u e hK).isClosed.measurableSet

/-- The lift of a planar convex hull `convexHull ℝ {a, b, c}` equals `gnomonicLiftSet u` of the
convex hull of the lifted tangent-plane vertices. -/
theorem liftComplexSet_convexHull_three (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (a b c : ℂ) :
    liftComplexSet u e (convexHull ℝ ({a, b, c} : Set ℂ)) =
      gnomonicLiftSet u
        (convexHull ℝ
          ({((gnomonicProj u (gnomonicLiftPoint u e a) : tangentPlane (u : E3)) : E3),
            ((gnomonicProj u (gnomonicLiftPoint u e b) : tangentPlane (u : E3)) : E3),
            ((gnomonicProj u (gnomonicLiftPoint u e c) : tangentPlane (u : E3)) :
              E3)} : Set E3)) := by
  rw [liftComplexSet_def,
    show complexAffineLift u e '' convexHull ℝ ({a, b, c} : Set ℂ) =
      complexAffineLiftMap u e '' convexHull ℝ ({a, b, c} : Set ℂ) from rfl,
    AffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  simp

/-- If `S ⊆ {z : ℂ | ℓ z = c}` for a nonzero real linear functional `ℓ : StrongDual ℝ ℂ`, then the
spherical lift `liftComplexSet u e S` lies in a great circle `{x : S² | ⟪x, n⟫ = 0}` with
`n ≠ 0`. -/
theorem liftComplexSet_affineLine_subset_greatCircle (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) {ℓ : StrongDual ℝ ℂ} (hℓ : ℓ ≠ 0) (c : ℝ) {S : Set ℂ}
    (hS : ∀ z ∈ S, ℓ z = c) :
    ∃ n : E3, n ≠ 0 ∧ liftComplexSet u e S ⊆ {x : sphere (0 : E3) 1 | ⟪(x : E3), n⟫ = 0} := by
  let w₀ : ℂ := (InnerProductSpace.toDual ℝ ℂ).symm ℓ
  have hw₀ : w₀ ≠ 0 := by
    intro h0
    apply hℓ
    have h2 := congrArg (InnerProductSpace.toDual ℝ ℂ) h0
    simp only [w₀, LinearIsometryEquiv.apply_symm_apply, map_zero] at h2
    exact h2
  let v₀ : (ℝ ∙ (u : E3))ᗮ := e w₀
  have hv₀_ne : (v₀ : E3) ≠ 0 := fun h0 ↦
    hw₀ ((map_eq_zero_iff e e.injective).mp (Subtype.ext h0))
  have hv₀u : ⟪(v₀ : E3), (u : E3)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp v₀.2
  have huv₀ : ⟪(u : E3), (v₀ : E3)⟫ = 0 := by rw [real_inner_comm, hv₀u]
  let n : E3 := (v₀ : E3) - c • (u : E3)
  have hn_ne : n ≠ 0 := fun h0 ↦ by
    have hnv : ⟪n, (v₀ : E3)⟫ = 0 := by rw [h0, inner_zero_left]
    rw [show n = (v₀ : E3) - c • (u : E3) from rfl, inner_sub_left, real_inner_smul_left,
      huv₀, mul_zero, sub_zero, real_inner_self_eq_norm_sq] at hnv
    exact hv₀_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnv))
  refine ⟨n, hn_ne, fun x hx ↦ ?_⟩
  obtain ⟨z, hzS, rfl⟩ := mem_liftComplexSet_iff.mp hx
  rw [mem_ofPred_eq, coe_coe_gnomonicLiftPoint_apply, real_inner_smul_left]
  have horth_z : ⟪(e z : E3), (u : E3)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (e z).2
  have hinner_zv : ⟪(e z : E3), (v₀ : E3)⟫ = ℓ z := by
    change ⟪e z, e w₀⟫ = ℓ z
    rw [e.inner_map_map, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hu1 : ⟪(u : E3), (u : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]
  have hinner : ⟪(e z : E3) + (u : E3), n⟫ = 0 := by
    simp only [n, inner_add_left, inner_sub_right, real_inner_smul_right, hinner_zv, horth_z,
      huv₀, hu1, hS z hzS]
    ring
  rw [hinner, mul_zero]

private lemma exists_strongDual_eq_on_convexHull_two (v w : ℂ) :
    ∃ (ℓ : StrongDual ℝ ℂ) (c : ℝ), ℓ ≠ 0 ∧
      ∀ z ∈ convexHull ℝ ({v, w} : Set ℂ), ℓ z = c := by
  by_cases hvw : w - v = 0
  · refine ⟨Complex.reCLM, v.re, ?_, fun z hz ↦ ?_⟩
    · intro h0
      have h1 := DFunLike.congr_fun h0 1
      simp at h1
    · rw [convexHull_pair] at hz
      obtain ⟨s, t, _, _, hst, rfl⟩ := hz
      have hvw' : w = v := sub_eq_zero.mp hvw
      rw [hvw']
      simp only [Complex.reCLM_apply, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linear_combination v.re * hst
  · let w₀ : ℂ := ⟨-(w - v).im, (w - v).re⟩
    have hw₀ : w₀ ≠ 0 := fun h0 ↦ hvw (Complex.ext
      (by have him := congrArg Complex.im h0; simp only [w₀, Complex.zero_im] at him; exact him)
      (by have hre := congrArg Complex.re h0; simp only [w₀, Complex.zero_re] at hre
          exact neg_eq_zero.mp hre))
    let ℓ : StrongDual ℝ ℂ := InnerProductSpace.toDual ℝ ℂ w₀
    have hℓ : ℓ ≠ 0 := fun h0 ↦
      hw₀ ((InnerProductSpace.toDual ℝ ℂ).injective (by simpa [ℓ] using h0))
    have hvw_orth : ⟪w₀, w - v⟫ = 0 := by
      rw [Complex.inner, Complex.mul_re]
      simp [w₀]
      ring
    have hvw_eq : ℓ w = ℓ v := by
      have hsub : ℓ (w - v) = 0 := by
        simpa [ℓ, InnerProductSpace.toDual_apply_apply] using hvw_orth
      rw [map_sub] at hsub
      linarith
    refine ⟨ℓ, ℓ v, hℓ, fun z hz ↦ ?_⟩
    rw [convexHull_pair] at hz
    obtain ⟨s, t, _, _, hst, rfl⟩ := hz
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hvw_eq]
    linear_combination ℓ v * hst

/-- A proper face `Q` of a planar triangle `convexHull ℝ {a, b, c}` is contained in the convex hull
of at most two of its vertices (or is empty). -/
theorem isFace_triangle_subset_convexHull_two {a b c : ℂ} {Q : Set ℂ}
    (hQ : Convex.IsFace (convexHull ℝ ({a, b, c} : Set ℂ)) Q)
    (hne : Q ≠ convexHull ℝ ({a, b, c} : Set ℂ)) :
    Q = ∅ ∨ ∃ v w : ℂ, Q ⊆ convexHull ℝ ({v, w} : Set ℂ) := by
  rcases Q.eq_empty_or_nonempty with rfl | _
  · exact Or.inl rfl
  refine Or.inr ?_
  have hpoly : Convex.IsPolytope (convexHull ℝ ({a, b, c} : Set ℂ)) := ⟨{a, b, c}, by simp⟩
  have hQ_eq := hQ.eq_convexHull_extremePoints hpoly
  have hext : (convexHull ℝ ({a, b, c} : Set ℂ)).extremePoints ℝ ⊆ ({a, b, c} : Set ℂ) :=
    extremePoints_convexHull_subset
  have hnot_all : ¬ (a ∈ Q ∧ b ∈ Q ∧ c ∈ Q) := by
    rintro ⟨ha, hb, hc⟩
    apply hne
    refine Subset.antisymm hQ.subset (convexHull_min ?_ (hQ.convex (convex_convexHull ℝ _)))
    rintro z (rfl | rfl | rfl) <;> assumption
  have hsub_two : ∀ (v w : ℂ), (convexHull ℝ ({a, b, c} : Set ℂ)).extremePoints ℝ ∩ Q ⊆
      ({v, w} : Set ℂ) → Q ⊆ convexHull ℝ ({v, w} : Set ℂ) := fun v w hvw ↦ by
    rw [hQ_eq]
    exact convexHull_mono hvw
  by_cases ha : a ∈ Q
  · by_cases hb : b ∈ Q
    · have hc : c ∉ Q := fun hc ↦ hnot_all ⟨ha, hb, hc⟩
      refine ⟨a, b, hsub_two a b fun z ⟨hze, hzQ⟩ ↦ ?_⟩
      rcases hext hze with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hzQ hc
    · refine ⟨a, c, hsub_two a c fun z ⟨hze, hzQ⟩ ↦ ?_⟩
      rcases hext hze with rfl | rfl | rfl
      · simp
      · exact absurd hzQ hb
      · simp
  · refine ⟨b, c, hsub_two b c fun z ⟨hze, hzQ⟩ ↦ ?_⟩
    rcases hext hze with rfl | rfl | rfl
    · exact absurd hzQ ha
    · simp
    · simp

/-- If a planar subset `F : Set ℂ` lies inside `convexHull ℝ {v, w}`, then its gnomonic spherical
lift lies inside a great circle `{x : S² | ⟪x, n⟫ = 0}` with `n ≠ 0` and has `volume.toSphere`
measure `0`. -/
theorem liftComplexSet_convexHull_two_subset_greatCircle (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) {v w : ℂ} {F : Set ℂ}
    (hF : F ⊆ convexHull ℝ ({v, w} : Set ℂ)) :
    (∃ n : E3, n ≠ 0 ∧ liftComplexSet u e F ⊆ {x : sphere (0 : E3) 1 | ⟪(x : E3), n⟫ = 0}) ∧
      (volume : Measure E3).toSphere (liftComplexSet u e F) = 0 := by
  obtain ⟨ℓ, c, hℓ, hc⟩ := exists_strongDual_eq_on_convexHull_two v w
  obtain ⟨n, hn_ne, hn_sub⟩ := liftComplexSet_affineLine_subset_greatCircle u e hℓ c
    fun z hz ↦ hc z (hF hz)
  exact ⟨⟨n, hn_ne, hn_sub⟩,
    measure_mono_null hn_sub (InnerProductGeometry.toSphere_volume_greatCircle_eq_zero hn_ne)⟩

/-- If two planar sets `T₁, T₂ : Set ℂ` intersect inside a proper face (`T₁ ∩ T₂ = ∅` or
`T₁ ∩ T₂ ⊆ convexHull ℝ {v, w}`), then the intersection of their spherical lifts lies inside a great
circle `{x : S² | ⟪x, n⟫ = 0}` (`n ≠ 0`) and has `(volume : Measure E3).toSphere`-measure `0`. -/
theorem liftComplexSet_properFace_inter_measure_zero (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (T₁ T₂ : Set ℂ)
    (hinter : T₁ ∩ T₂ = ∅ ∨ ∃ v w : ℂ, T₁ ∩ T₂ ⊆ convexHull ℝ ({v, w} : Set ℂ)) :
    (∃ n : E3, n ≠ 0 ∧
      liftComplexSet u e T₁ ∩ liftComplexSet u e T₂ ⊆
        {x : sphere (0 : E3) 1 | ⟪(x : E3), n⟫ = 0}) ∧
      (volume : Measure E3).toSphere (liftComplexSet u e T₁ ∩ liftComplexSet u e T₂) = 0 := by
  rw [← liftComplexSet_inter]
  rcases hinter with hempty | ⟨v, w, hvw⟩
  · have hsub : liftComplexSet u e (T₁ ∩ T₂) = ∅ := by
      rw [hempty]
      ext x; simp
    have hu_ne : (u : E3) ≠ 0 := fun h0 ↦ by
      have hu := norm_eq_of_mem_sphere u
      simp [h0] at hu
    exact ⟨⟨(u : E3), hu_ne, by rw [hsub]; exact empty_subset _⟩, by rw [hsub, measure_empty]⟩
  · exact liftComplexSet_convexHull_two_subset_greatCircle u e hvw

/-- Two distinct cells `C₁ ≠ C₂` of any polyhedral subdivision in `ℂ` lift to spherical cells whose
intersection lies inside a great circle (`n ≠ 0`) and has `volume.toSphere`-measure `0`. -/
theorem liftComplexSet_polyhedralSubdivision_inter_measure_zero (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) {P : Set ℂ} {cells : Finset (Set ℂ)}
    (hsub : Convex.IsPolyhedralSubdivision P cells) {C₁ C₂ : Set ℂ}
    (hC₁ : C₁ ∈ cells) (hC₂ : C₂ ∈ cells) (hne : C₁ ≠ C₂) :
    (∃ n : E3, n ≠ 0 ∧
      liftComplexSet u e C₁ ∩ liftComplexSet u e C₂ ⊆
        {x : sphere (0 : E3) 1 | ⟪(x : E3), n⟫ = 0}) ∧
      (volume : Measure E3).toSphere (liftComplexSet u e C₁ ∩ liftComplexSet u e C₂) = 0 := by
  rw [← liftComplexSet_inter]
  rcases (C₁ ∩ C₂).eq_empty_or_nonempty with hempty | hQne
  · have hsub_empty : liftComplexSet u e (C₁ ∩ C₂) = ∅ := by
      rw [hempty]; ext x; simp
    have hu_ne : (u : E3) ≠ 0 := fun h0 ↦ by
      have hu := norm_eq_of_mem_sphere u
      simp [h0] at hu
    exact ⟨⟨(u : E3), hu_ne, by rw [hsub_empty]; exact empty_subset _⟩,
      by rw [hsub_empty, measure_empty]⟩
  have hfaces := hsub.2.2 C₁ hC₁ C₂ hC₂ hne
  have step : ∀ {A : Set ℂ}, A ∈ cells → Convex.IsFace A (C₁ ∩ C₂) → C₁ ∩ C₂ ≠ A →
      ∃ n : E3, n ≠ 0 ∧
        liftComplexSet u e (C₁ ∩ C₂) ⊆ {x : sphere (0 : E3) 1 | ⟪(x : E3), n⟫ = 0} := by
    intro A hA hFA hneA
    have hAcp : Convex.IsCompactPolyhedron A :=
      Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
        ⟨hQne.mono hFA.subset, hsub.1 A hA⟩
    have htfae := (hAcp.isFace_tfae hQne).out 1 3
    rcases htfae.mp hFA with heq | ⟨ℓ, c, hℓ, _, hQ_eq⟩
    · exact (hneA heq).elim
    · refine liftComplexSet_affineLine_subset_greatCircle u e hℓ c fun z hz ↦ ?_
      rw [hQ_eq, ContinuousLinearMap.frontier_supportingHalfspace hℓ c] at hz
      exact hz.2
  have hgc : ∃ n : E3, n ≠ 0 ∧
      liftComplexSet u e (C₁ ∩ C₂) ⊆ {x : sphere (0 : E3) 1 | ⟪(x : E3), n⟫ = 0} := by
    by_cases h1 : C₁ ∩ C₂ = C₁
    · exact step hC₂ hfaces.2 fun h2 ↦ hne (h1.symm.trans h2)
    · exact step hC₁ hfaces.1 h1
  obtain ⟨n, hn_ne, hn_sub⟩ := hgc
  exact ⟨⟨n, hn_ne, hn_sub⟩,
    measure_mono_null hn_sub (InnerProductGeometry.toSphere_volume_greatCircle_eq_zero hn_ne)⟩

/-- Three non-collinear points `a, b, c : ℂ` lift under `gnomonicLiftPoint u e` to linearly
independent vectors in `E3`. -/
theorem linearIndependent_gnomonicLiftPoint_of_triDet_ne_zero (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) {a b c : ℂ}
    (hdet : (b - a).re * (c - a).im - (b - a).im * (c - a).re ≠ 0) :
    LinearIndependent ℝ
      ![((gnomonicLiftPoint u e a : sphere (0 : E3) 1) : E3),
        ((gnomonicLiftPoint u e b : sphere (0 : E3) 1) : E3),
        ((gnomonicLiftPoint u e c : sphere (0 : E3) 1) : E3)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let pa : E3 := (e a : E3) + (u : E3)
  let pb : E3 := (e b : E3) + (u : E3)
  let pc : E3 := (e c : E3) + (u : E3)
  let d₀ : ℝ := g 0 * ‖pa‖⁻¹
  let d₁ : ℝ := g 1 * ‖pb‖⁻¹
  let d₂ : ℝ := g 2 * ‖pc‖⁻¹
  have hsum : d₀ • pa + d₁ • pb + d₂ • pc = 0 := by
    simpa [d₀, d₁, d₂, pa, pb, pc, Fin.sum_univ_three, smul_smul, add_assoc] using hg
  have hin : ∀ z : ℂ, ⟪(e z : E3) + (u : E3), (u : E3)⟫ = 1 := fun z ↦ by
    rw [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (e z).2,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, zero_add]
  have hdsum : d₀ + d₁ + d₂ = 0 := by
    have h0 := congrArg (fun v : E3 ↦ ⟪v, (u : E3)⟫) hsum
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, inner_zero_left, hin a, hin b, hin c] at h0
    linarith
  have hcomb : d₁ • (pb - pa) + d₂ • (pc - pa) = 0 := by
    have hd0 : d₀ = -d₁ - d₂ := by linarith
    rw [hd0] at hsum
    rw [← hsum]
    module
  have hdiff : ∀ z w : ℂ, ((e z : E3) + (u : E3)) - ((e w : E3) + (u : E3)) =
      (e (z - w) : E3) := fun z w ↦ by
    rw [map_sub, Submodule.coe_sub]
    abel
  rw [hdiff b a, hdiff c a] at hcomb
  have hcomb_sub : (e (d₁ • (b - a) + d₂ • (c - a)) : E3) = 0 := by
    rwa [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower]
  have hC : d₁ • (b - a) + d₂ • (c - a) = 0 :=
    e.injective (Subtype.ext (by simpa using hcomb_sub))
  have hre : d₁ * (b - a).re + d₂ * (c - a).re = 0 := by
    simpa [Complex.add_re, Complex.real_smul] using congrArg Complex.re hC
  have him : d₁ * (b - a).im + d₂ * (c - a).im = 0 := by
    simpa [Complex.add_im, Complex.real_smul] using congrArg Complex.im hC
  have hd1 : d₁ = 0 := mul_right_cancel₀ hdet (by
    linear_combination (c - a).im * hre - (c - a).re * him)
  have hd2 : d₂ = 0 := mul_right_cancel₀ hdet (by
    linear_combination (b - a).re * him - (b - a).im * hre)
  have hd0 : d₀ = 0 := by linarith
  have hpa : ‖pa‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_pos_of_mem_tangentPlane (complexToTangentPlane u e a).2).ne'
  have hpb : ‖pb‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_pos_of_mem_tangentPlane (complexToTangentPlane u e b).2).ne'
  have hpc : ‖pc‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_pos_of_mem_tangentPlane (complexToTangentPlane u e c).2).ne'
  intro i
  fin_cases i
  · exact mul_eq_zero.mp hd0 |>.resolve_right hpa
  · exact mul_eq_zero.mp hd1 |>.resolve_right hpb
  · exact mul_eq_zero.mp hd2 |>.resolve_right hpc

end ComplexProperFaceOverlap

/-! ### Section 2: Spherical Triangulation of a Gnomonically Simple Spherical Polygon -/

section SphericalTriangulation

/-- The spherical polygon on `S²` obtained by lifting the planar closed Jordan region
`poly.closedRegion` of a planar polygon `poly : Polygon ℂ m` into `openHemisphere u` via
`e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ`. -/
def liftedPolygonRegion {m : ℕ} (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ)
    (poly : Polygon ℂ m) : Set (sphere (0 : E3) 1) :=
  liftComplexSet u e poly.closedRegion

/-- Definitional unfolding of `liftedPolygonRegion`. -/
theorem liftedPolygonRegion_def {m : ℕ} (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (poly : Polygon ℂ m) :
    liftedPolygonRegion u e poly = liftComplexSet u e poly.closedRegion := rfl

/-- Membership characterization for `liftedPolygonRegion`. -/
@[simp, grind =]
theorem mem_liftedPolygonRegion_iff {m : ℕ} {u : sphere (0 : E3) 1}
    {e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ} {poly : Polygon ℂ m} {x : sphere (0 : E3) 1} :
    x ∈ liftedPolygonRegion u e poly ↔
      ∃ z ∈ poly.closedRegion, (gnomonicLiftPoint u e z : sphere (0 : E3) 1) = x :=
  mem_liftComplexSet_iff

/-- Every `liftedPolygonRegion` is compact in `S²`. -/
theorem isCompact_liftedPolygonRegion {m : ℕ} (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (poly : Polygon ℂ m) :
    IsCompact (liftedPolygonRegion u e poly) :=
  isCompact_liftComplexSet u e poly.isCompact_closedRegion

/-- Every `liftedPolygonRegion` is Borel measurable in `S²`. -/
theorem measurableSet_liftedPolygonRegion {m : ℕ} (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (poly : Polygon ℂ m) :
    MeasurableSet (liftedPolygonRegion u e poly) :=
  measurableSet_liftComplexSet u e poly.isCompact_closedRegion

/-- Every `liftedPolygonRegion` is contained in `Metric.openHemisphere u`. -/
theorem liftedPolygonRegion_subset_openHemisphere {m : ℕ} (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (poly : Polygon ℂ m) :
    liftedPolygonRegion u e poly ⊆ openHemisphere (u : E3) :=
  liftComplexSet_subset_openHemisphere u e poly.closedRegion

/-- Every `liftedPolygonRegion` is contained in a closed spherical cap `closedSphericalCap u r`
with `0 < r` (polar angle strictly less than `π / 2`). -/
theorem liftedPolygonRegion_subset_closedSphericalCap {m : ℕ} (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) (poly : Polygon ℂ m) :
    ∃ r : ℝ, 0 < r ∧ liftedPolygonRegion u e poly ⊆ closedSphericalCap (u : E3) r := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : ℂ)).mp
    poly.isCompact_closedRegion.isBounded
  let R₀ : ℝ := max R 0
  let r : ℝ := (√(R₀ ^ 2 + 1))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := mem_liftedPolygonRegion_iff.mp hx
  have hzR : ‖z‖ ≤ R₀ := by
    have hbd := mem_closedBall_zero_iff.mp (hR hz)
    exact hbd.trans (le_max_left _ _)
  have horth : ⟪(e z : E3), (u : E3)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (e z).2
  have horth' : ⟪(u : E3), (e z : E3)⟫ = 0 := by rw [real_inner_comm]; exact horth
  have hu1 : ⟪(u : E3), (u : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]
  have hnorm_sq : ‖(e z : E3) + (u : E3)‖ ^ 2 = ‖z‖ ^ 2 + 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, horth,
      horth', hu1, real_inner_self_eq_norm_sq, show ‖(e z : E3)‖ = ‖e z‖ from rfl, e.norm_map]
    ring
  have hnorm_le : ‖(e z : E3) + (u : E3)‖ ≤ √(R₀ ^ 2 + 1) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg z])
  have hnorm_pos : 0 < ‖(e z : E3) + (u : E3)‖ :=
    norm_pos_of_mem_tangentPlane (complexToTangentPlane u e z).2
  rw [mem_closedSphericalCap, coe_coe_gnomonicLiftPoint_apply, real_inner_smul_left,
    inner_add_left, horth, hu1, zero_add, mul_one]
  exact inv_anti₀ hnorm_pos hnorm_le

/-- The lifted region `liftedPolygonRegion u e poly` of any simple planar polygon has nonempty
topological interior on `S²`. -/
theorem nonempty_interior_liftedPolygonRegion {m : ℕ} [NeZero m] (u : sphere (0 : E3) 1)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ) {poly : Polygon ℂ m} (hpoly : poly.IsSimple ℝ) :
    (interior (liftedPolygonRegion u e poly)).Nonempty := by
  have hJ := hpoly.isJordanCurve_boundary
  obtain ⟨z₀, hz₀⟩ := hJ.nonempty_filledHull_sdiff
  have hz₀_int : z₀ ∈ interior poly.closedRegion := by
    rw [Polygon.closedRegion_def, hJ.interior_filledHull]
    exact hz₀
  have hsub : liftComplexSet u e (interior poly.closedRegion) ⊆ liftedPolygonRegion u e poly :=
    liftComplexSet_mono interior_subset
  refine ⟨(gnomonicLiftPoint u e z₀ : sphere (0 : E3) 1),
    interior_maximal hsub (isOpen_liftComplexSet_of_isOpen u e isOpen_interior) ?_⟩
  exact mem_liftComplexSet_iff.mpr ⟨z₀, hz₀_int, rfl⟩

/-- **Spherical triangulation of a gnomonically simple spherical polygon**: lifting the planar
triangulation from `Polygon.IsSimple.exists_polyhedralSubdivision_closedRegion` yields a finite
collection `triCells` of compact, measurable spherical triangles covering
`liftedPolygonRegion u e poly`, all lying inside `openHemisphere u`, whose distinct pairwise
intersections lie in great circles and have `(volume : Measure E3).toSphere`-measure `0`. -/
theorem exists_sphericalTriangulation_liftedPolygonRegion {m : ℕ} [NeZero m]
    (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ)
    {poly : Polygon ℂ m} (hpoly : poly.IsSimple ℝ) :
    ∃ triCells : Finset (Set (sphere (0 : E3) 1)),
      (∀ T ∈ triCells, IsCompact T ∧ MeasurableSet T ∧ T ⊆ openHemisphere (u : E3)) ∧
      (∀ T ∈ triCells,
        ∃ a b c : openHemisphere (u : E3),
          a.1 ∈ (fun z ↦ (gnomonicLiftPoint u e z : sphere (0 : E3) 1)) '' Set.range poly ∧
          b.1 ∈ (fun z ↦ (gnomonicLiftPoint u e z : sphere (0 : E3) 1)) '' Set.range poly ∧
          c.1 ∈ (fun z ↦ (gnomonicLiftPoint u e z : sphere (0 : E3) 1)) '' Set.range poly ∧
          T = gnomonicLiftSet u
            (convexHull ℝ
              ({((gnomonicProj u a : tangentPlane (u : E3)) : E3),
                ((gnomonicProj u b : tangentPlane (u : E3)) : E3),
                ((gnomonicProj u c : tangentPlane (u : E3)) : E3)} : Set E3)) ∧
          T.Nonempty) ∧
      (⋃ T ∈ triCells, T) = liftedPolygonRegion u e poly ∧
      (∀ T₁ ∈ triCells, ∀ T₂ ∈ triCells, T₁ ≠ T₂ →
        (∃ n : E3, n ≠ 0 ∧ T₁ ∩ T₂ ⊆ {x : sphere (0 : E3) 1 | ⟪(x : E3), n⟫ = 0}) ∧
        (volume : Measure E3).toSphere (T₁ ∩ T₂) = 0) := by
  classical
  obtain ⟨cells, hsub, htri⟩ := hpoly.exists_polyhedralSubdivision_closedRegion
  let triCells : Finset (Set (sphere (0 : E3) 1)) := cells.image (liftComplexSet u e)
  refine ⟨triCells, ?_, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hT
    have hCcomp : IsCompact C := (hsub.1 C hC).isCompact
    exact ⟨isCompact_liftComplexSet u e hCcomp, measurableSet_liftComplexSet u e hCcomp,
      liftComplexSet_subset_openHemisphere u e C⟩
  · intro T hT
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨a, b, c, ha, hb, hc, rfl, ⟨z₀, hz₀⟩⟩ := htri C hC
    refine ⟨gnomonicLiftPoint u e a, gnomonicLiftPoint u e b, gnomonicLiftPoint u e c,
      ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩,
      liftComplexSet_convexHull_three u e a b c,
      ⟨(gnomonicLiftPoint u e z₀ : sphere (0 : E3) 1),
        mem_liftComplexSet_iff.mpr ⟨z₀, hz₀, rfl⟩⟩⟩
  · rw [liftedPolygonRegion_def, ← hsub.2.1, liftComplexSet_biUnion]
    ext x
    simp only [mem_iUnion, triCells, Finset.mem_image, exists_prop]
    exact ⟨fun ⟨_, ⟨C, hC, rfl⟩, hx⟩ ↦ ⟨C, hC, hx⟩,
      fun ⟨C, hC, hx⟩ ↦ ⟨liftComplexSet u e C, ⟨C, hC, rfl⟩, hx⟩⟩
  · intro T₁ hT₁ T₂ hT₂ hne
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hT₁
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hT₂
    have hCne : C₁ ≠ C₂ := fun heq ↦ hne (congrArg (liftComplexSet u e) heq)
    exact liftComplexSet_polyhedralSubdivision_inter_measure_zero u e hsub hC₁ hC₂ hCne

end SphericalTriangulation

/-! ### Section 3: Composite Integration and Cubature Additivity on `S²` -/

section CompositeCubature

/-- **Finite-piece measure-zero-overlap integral additivity**: if `P` is a finite union of
measurable sets `T i` (`i ∈ s`) whose distinct pairwise intersections have measure `0`, then the set
integral over `P` splits as the finite sum of set integrals over `T i`. -/
theorem setIntegral_biUnion_finset_of_ae_disjoint {α ι F : Type*} [MeasurableSpace α]
    (μ : Measure α) [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι)
    (T : ι → Set α) {P : Set α} (hcov : (⋃ i ∈ s, T i) = P)
    (hmeas : ∀ i ∈ s, MeasurableSet (T i))
    (hnull : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (T i ∩ T j) = 0)
    {f : α → F} (hf : IntegrableOn f P μ) :
    ∫ x in P, f x ∂μ = ∑ i ∈ s, ∫ x in T i, f x ∂μ := by
  classical
  have hsub : ∀ i ∈ s, T i ⊆ P := fun i hi ↦ hcov ▸ subset_biUnion_of_mem (u := T) hi
  have hint : ∀ i ∈ s, IntegrableOn f (T i) μ := fun i hi ↦ hf.mono_set (hsub i hi)
  rw [← hcov]
  clear hcov hsub hf
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simp only [Finset.set_biUnion_insert, Finset.sum_insert hat]
    have ht_meas : ∀ i ∈ t, MeasurableSet (T i) := fun i hi ↦
      hmeas i (Finset.mem_insert_of_mem hi)
    have ht_null : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → μ (T i ∩ T j) = 0 := fun i hi j hj hij ↦
      hnull i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have ht_int : ∀ i ∈ t, IntegrableOn f (T i) μ := fun i hi ↦
      hint i (Finset.mem_insert_of_mem hi)
    have ha_int : IntegrableOn f (T a) μ := hint a (Finset.mem_insert_self a t)
    have hU_int : IntegrableOn f (⋃ i ∈ t, T i) μ := integrableOn_finset_iUnion.mpr ht_int
    have hdisj : AEDisjoint μ (T a) (⋃ i ∈ t, T i) := by
      change μ (T a ∩ ⋃ i ∈ t, T i) = 0
      rw [Set.inter_iUnion₂]
      refine (measure_biUnion_null_iff t.countable_toSet).mpr fun i hi ↦ ?_
      have hai : a ≠ i := fun heq ↦ hat (heq ▸ hi)
      exact hnull a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi) hai
    rw [setIntegral_union₀ hdisj (Finset.measurableSet_biUnion t ht_meas).nullMeasurableSet
      ha_int hU_int, ih ht_meas ht_null ht_int]

/-- **Measure-zero-overlap integral additivity on `S²`**: finite union of Borel measurable pieces
with `volume.toSphere`-measure-zero pairwise overlaps splits the `volume.toSphere` set integral
additively. -/
theorem setIntegral_biUnion_finset_toSphere_of_overlap_zero {ι : Type*} (s : Finset ι)
    (T : ι → Set (sphere (0 : E3) 1)) {P : Set (sphere (0 : E3) 1)}
    (hcov : (⋃ i ∈ s, T i) = P) (hmeas : ∀ i ∈ s, MeasurableSet (T i))
    (hnull : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (volume : Measure E3).toSphere (T i ∩ T j) = 0)
    {f : sphere (0 : E3) 1 → ℝ}
    (hf : IntegrableOn f P (volume : Measure E3).toSphere) :
    ∫ x in P, f x ∂(volume : Measure E3).toSphere =
      ∑ i ∈ s, ∫ x in T i, f x ∂(volume : Measure E3).toSphere :=
  setIntegral_biUnion_finset_of_ae_disjoint (volume : Measure E3).toSphere s T hcov hmeas hnull hf

/-- Predicate asserting that all quadrature nodes of `Q` lie in the spherical domain `Ω`. -/
def HasNodesIn {κ : Type*} (Q : Quadrature.SphericalQuadratureRule κ)
    (Ω : Set (sphere (0 : E3) 1)) : Prop :=
  ∀ k : κ, Q.nodes k ∈ Ω

/-- Definitional unfolding of `HasNodesIn`. -/
theorem hasNodesIn_def {κ : Type*} (Q : Quadrature.SphericalQuadratureRule κ)
    (Ω : Set (sphere (0 : E3) 1)) :
    HasNodesIn Q Ω = ∀ k : κ, Q.nodes k ∈ Ω := rfl

/-- Characterization of `HasNodesIn`. -/
@[simp, grind =]
theorem hasNodesIn_iff {κ : Type*} {Q : Quadrature.SphericalQuadratureRule κ}
    {Ω : Set (sphere (0 : E3) 1)} :
    HasNodesIn Q Ω ↔ ∀ k : κ, Q.nodes k ∈ Ω := Iff.rfl

/-- Algebraic exactness of degree `L` for a spherical quadrature rule `Q` over a measurable region
`Ω ⊆ S²` with respect to `volume.toSphere`. -/
def IsExactOfDegreeOn {κ : Type*} [Fintype κ] (Q : Quadrature.SphericalQuadratureRule κ)
    (Ω : Set (sphere (0 : E3) 1)) (L : ℕ) : Prop :=
  ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ L →
    ∑ k : κ, Q.weights k * MvPolynomial.eval (Q.nodes k).1 p =
      ∫ u in Ω, MvPolynomial.eval u.1 p ∂(volume : Measure E3).toSphere

/-- Definitional unfolding of `IsExactOfDegreeOn`. -/
theorem isExactOfDegreeOn_def {κ : Type*} [Fintype κ] (Q : Quadrature.SphericalQuadratureRule κ)
    (Ω : Set (sphere (0 : E3) 1)) (L : ℕ) :
    IsExactOfDegreeOn Q Ω L =
      (∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ L →
        ∑ k : κ, Q.weights k * MvPolynomial.eval (Q.nodes k).1 p =
          ∫ u in Ω, MvPolynomial.eval u.1 p ∂(volume : Measure E3).toSphere) := rfl

/-- Characterization of `IsExactOfDegreeOn`. -/
@[simp, grind =]
theorem isExactOfDegreeOn_iff {κ : Type*} [Fintype κ]
    {Q : Quadrature.SphericalQuadratureRule κ} {Ω : Set (sphere (0 : E3) 1)} {L : ℕ} :
    IsExactOfDegreeOn Q Ω L ↔
      ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ L →
        ∑ k : κ, Q.weights k * MvPolynomial.eval (Q.nodes k).1 p =
          ∫ u in Ω, MvPolynomial.eval u.1 p ∂(volume : Measure E3).toSphere := Iff.rfl

/-- Exactness of degree `L₂` on `Ω` implies exactness of every lower degree `L₁ ≤ L₂`. -/
theorem IsExactOfDegreeOn.mono {κ : Type*} [Fintype κ]
    {Q : Quadrature.SphericalQuadratureRule κ} {Ω : Set (sphere (0 : E3) 1)} {L₁ L₂ : ℕ}
    (hQ : IsExactOfDegreeOn Q Ω L₂) (hle : L₁ ≤ L₂) : IsExactOfDegreeOn Q Ω L₁ :=
  fun p hp ↦ hQ p (hp.trans hle)

/-- Exactness on `Set.univ` coincides with `Quadrature.SphericalQuadratureRule.IsExactOfDegree`. -/
theorem isExactOfDegreeOn_univ_iff {κ : Type*} [Fintype κ]
    {Q : Quadrature.SphericalQuadratureRule κ} {L : ℕ} :
    IsExactOfDegreeOn Q Set.univ L ↔ Q.IsExactOfDegree L := by
  simp only [isExactOfDegreeOn_iff, Quadrature.SphericalQuadratureRule.isExactOfDegree_iff,
    Measure.restrict_univ]

/-- Composite spherical quadrature rule formed by taking the disjoint union of component rules
`Q i` indexed over `i ∈ s`. -/
def compositeSphericalQuadratureRule {ι : Type*} (s : Finset ι) {κ : ι → Type*}
    (Q : ∀ i : ι, Quadrature.SphericalQuadratureRule (κ i)) :
    Quadrature.SphericalQuadratureRule ((i : s) × κ i.1) where
  nodes := fun p ↦ (Q p.1.1).nodes p.2
  weights := fun p ↦ (Q p.1.1).weights p.2

/-- Definitional unfolding of `compositeSphericalQuadratureRule`. -/
theorem compositeSphericalQuadratureRule_def {ι : Type*} (s : Finset ι) {κ : ι → Type*}
    (Q : ∀ i : ι, Quadrature.SphericalQuadratureRule (κ i)) :
    compositeSphericalQuadratureRule s Q =
      ⟨fun p ↦ (Q p.1.1).nodes p.2, fun p ↦ (Q p.1.1).weights p.2⟩ := rfl

/-- Nodes of `compositeSphericalQuadratureRule`. -/
@[simp, grind =]
theorem compositeSphericalQuadratureRule_nodes {ι : Type*} (s : Finset ι) {κ : ι → Type*}
    (Q : ∀ i : ι, Quadrature.SphericalQuadratureRule (κ i)) (p : (i : s) × κ i.1) :
    (compositeSphericalQuadratureRule s Q).nodes p = (Q p.1.1).nodes p.2 := rfl

/-- Weights of `compositeSphericalQuadratureRule`. -/
@[simp, grind =]
theorem compositeSphericalQuadratureRule_weights {ι : Type*} (s : Finset ι) {κ : ι → Type*}
    (Q : ∀ i : ι, Quadrature.SphericalQuadratureRule (κ i)) (p : (i : s) × κ i.1) :
    (compositeSphericalQuadratureRule s Q).weights p = (Q p.1.1).weights p.2 := rfl

/-- Positivity of a composite spherical quadrature rule when every piece rule is positive. -/
theorem compositeSphericalQuadratureRule_isPositive {ι : Type*} (s : Finset ι) {κ : ι → Type*}
    (Q : ∀ i : ι, Quadrature.SphericalQuadratureRule (κ i))
    (hpos : ∀ i ∈ s, (Q i).IsPositive) :
    (compositeSphericalQuadratureRule s Q).IsPositive := by
  intro ⟨i, k⟩
  exact hpos i.1 i.2 k

/-- Internal nodes of component rules on pieces `T i` yield internal nodes of the composite rule
on `P = ⋃ i ∈ s, T i`. -/
theorem compositeSphericalQuadratureRule_hasNodesIn {ι : Type*} (s : Finset ι)
    {κ : ι → Type*} (Q : ∀ i : ι, Quadrature.SphericalQuadratureRule (κ i))
    (T : ι → Set (sphere (0 : E3) 1)) {P : Set (sphere (0 : E3) 1)}
    (hcov : (⋃ i ∈ s, T i) = P) (hnodes : ∀ i ∈ s, HasNodesIn (Q i) (T i)) :
    HasNodesIn (compositeSphericalQuadratureRule s Q) P := by
  intro ⟨i, k⟩
  rw [← hcov]
  exact subset_biUnion_of_mem (u := T) i.2 (hnodes i.1 i.2 k)

/-- **Composite cubature exactness**: combining cubature rules `Q i` exact of degree `n` on pieces
`T i` (`i ∈ s`) that cover `P` with measurable pieces and `volume.toSphere`-measure-zero pairwise
overlaps yields a composite cubature rule exact of degree `n` on `P`. -/
theorem compositeSphericalQuadratureRule_isExactOfDegreeOn {ι : Type*} (s : Finset ι)
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (Q : ∀ i : ι, Quadrature.SphericalQuadratureRule (κ i))
    (T : ι → Set (sphere (0 : E3) 1)) {P : Set (sphere (0 : E3) 1)}
    (hcov : (⋃ i ∈ s, T i) = P) (hmeas : ∀ i ∈ s, MeasurableSet (T i))
    (hnull : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (volume : Measure E3).toSphere (T i ∩ T j) = 0)
    {n : ℕ} (hexact : ∀ i ∈ s, IsExactOfDegreeOn (Q i) (T i) n) :
    IsExactOfDegreeOn (compositeSphericalQuadratureRule s Q) P n := by
  classical
  intro p hp
  have hcont : Continuous (fun u : sphere (0 : E3) 1 ↦ MvPolynomial.eval u.1 p) := by
    have hfun : (fun u : sphere (0 : E3) 1 ↦ MvPolynomial.eval u.1 p) =
        fun u ↦ (MvPolynomial.sphereEval p : C(sphere (0 : E3) 1, ℝ)) u := by
      ext u; rw [MvPolynomial.sphereEval_apply]
    rw [hfun]
    exact (MvPolynomial.sphereEval p).continuous
  have hint_univ : Integrable (fun u : sphere (0 : E3) 1 ↦ MvPolynomial.eval u.1 p)
      (volume : Measure E3).toSphere :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hadd := setIntegral_biUnion_finset_toSphere_of_overlap_zero s T hcov hmeas hnull
    hint_univ.integrableOn
  rw [hadd]
  calc ∑ q : (i : s) × κ i.1,
        (compositeSphericalQuadratureRule s Q).weights q *
          MvPolynomial.eval ((compositeSphericalQuadratureRule s Q).nodes q).1 p
      = ∑ i : s, ∑ k : κ i.1, (Q i.1).weights k * MvPolynomial.eval ((Q i.1).nodes k).1 p := by
        rw [Fintype.sum_sigma]
        rfl
    _ = ∑ i : s, ∫ u in T i.1, MvPolynomial.eval u.1 p ∂(volume : Measure E3).toSphere := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact hexact i.1 i.2 p hp
    _ = ∑ i ∈ s, ∫ u in T i, MvPolynomial.eval u.1 p ∂(volume : Measure E3).toSphere :=
        Finset.sum_coe_sort s fun i ↦
          ∫ u in T i, MvPolynomial.eval u.1 p ∂(volume : Measure E3).toSphere

/-- Given a gnomonically lifted simple spherical polygon `P = liftedPolygonRegion u e poly`, any
family of positive degree-`n` exact cubature rules on the spherical triangles of a triangulation
combines into a composite positive degree-`n` exact cubature rule on `P` with internal nodes in
`P`. -/
theorem exists_compositeSphericalQuadratureRule_of_triangulation {m : ℕ}
    (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ)
    (poly : Polygon ℂ m) (n : ℕ)
    (triCells : Finset (Set (sphere (0 : E3) 1)))
    (hmeas : ∀ T ∈ triCells, MeasurableSet T)
    (hcov : (⋃ T ∈ triCells, T) = liftedPolygonRegion u e poly)
    (hnull : ∀ T₁ ∈ triCells, ∀ T₂ ∈ triCells, T₁ ≠ T₂ →
      (volume : Measure E3).toSphere (T₁ ∩ T₂) = 0)
    {κ : Set (sphere (0 : E3) 1) → Type*} [∀ T, Fintype (κ T)]
    (Q : ∀ T, Quadrature.SphericalQuadratureRule (κ T))
    (hpos : ∀ T ∈ triCells, (Q T).IsPositive)
    (hnodes : ∀ T ∈ triCells, HasNodesIn (Q T) T)
    (hexact : ∀ T ∈ triCells, IsExactOfDegreeOn (Q T) T n) :
    (compositeSphericalQuadratureRule triCells Q).IsPositive ∧
      HasNodesIn (compositeSphericalQuadratureRule triCells Q)
        (liftedPolygonRegion u e poly) ∧
      IsExactOfDegreeOn (compositeSphericalQuadratureRule triCells Q)
        (liftedPolygonRegion u e poly) n :=
  ⟨compositeSphericalQuadratureRule_isPositive triCells Q hpos,
    compositeSphericalQuadratureRule_hasNodesIn triCells Q id hcov hnodes,
    compositeSphericalQuadratureRule_isExactOfDegreeOn triCells Q id hcov hmeas hnull hexact⟩

/-- **Composite cubature existence on a simple spherical polygon**: if every spherical triangle in
`openHemisphere u` spanned by three vertices in the polygon vertex image admits a positive
degree-`n` exact cubature rule with internal nodes, then `liftedPolygonRegion u e poly` admits a
positive degree-`n` exact cubature rule with internal nodes. -/
theorem exists_compositeSphericalQuadratureRule_of_isSimple {m : ℕ} [NeZero m]
    (u : sphere (0 : E3) 1) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (u : E3))ᗮ)
    {poly : Polygon ℂ m} (hpoly : poly.IsSimple ℝ) (n : ℕ)
    (htriRule : ∀ a b c : openHemisphere (u : E3),
      let T := gnomonicLiftSet u
        (convexHull ℝ
          ({((gnomonicProj u a : tangentPlane (u : E3)) : E3),
            ((gnomonicProj u b : tangentPlane (u : E3)) : E3),
            ((gnomonicProj u c : tangentPlane (u : E3)) : E3)} : Set E3))
      T.Nonempty →
      ∃ (κ : Type) (_ : Fintype κ) (Q : Quadrature.SphericalQuadratureRule κ),
        Q.IsPositive ∧ HasNodesIn Q T ∧ IsExactOfDegreeOn Q T n) :
    ∃ (κ : Type) (_ : Fintype κ) (Q : Quadrature.SphericalQuadratureRule κ),
      Q.IsPositive ∧ HasNodesIn Q (liftedPolygonRegion u e poly) ∧
        IsExactOfDegreeOn Q (liftedPolygonRegion u e poly) n := by
  classical
  obtain ⟨triCells, hprops, hverts, hcov, hnull⟩ :=
    exists_sphericalTriangulation_liftedPolygonRegion u e hpoly
  have hcell : ∀ T : Set (sphere (0 : E3) 1),
      ∃ (κ : Type) (_ : Fintype κ) (Q : Quadrature.SphericalQuadratureRule κ),
        T ∈ triCells → Q.IsPositive ∧ HasNodesIn Q T ∧ IsExactOfDegreeOn Q T n := by
    intro T
    by_cases hT : T ∈ triCells
    · obtain ⟨a, b, c, _, _, _, hTeq, hTne⟩ := hverts T hT
      subst hTeq
      obtain ⟨κ, hfin, Q, hpos, hnodes, hexact⟩ := htriRule a b c hTne
      exact ⟨κ, hfin, Q, fun _ ↦ ⟨hpos, hnodes, hexact⟩⟩
    · exact ⟨Empty, inferInstance, ⟨Empty.elim, Empty.elim⟩, fun h ↦ absurd h hT⟩
  choose κ hfin Q hspec using hcell
  refine ⟨(T : triCells) × κ T.1, inferInstance,
    compositeSphericalQuadratureRule triCells Q, ?_⟩
  exact exists_compositeSphericalQuadratureRule_of_triangulation u e poly n triCells
    (fun T hT ↦ (hprops T hT).2.1) hcov (fun T₁ hT₁ T₂ hT₂ hne ↦ (hnull T₁ hT₁ T₂ hT₂ hne).2) Q
    (fun T hT ↦ (hspec T hT).1) (fun T hT ↦ (hspec T hT).2.1) (fun T hT ↦ (hspec T hT).2.2)

end CompositeCubature

/-! ### Section 4: Concrete Non-Degenerate Intended-Domain Witness -/

section Witness

private lemma inner_toLp_three (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₁, a₂, a₃] : E3), (WithLp.toLp 2 ![b₁, b₂, b₃] : E3)⟫ =
      a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm, add_assoc]

/-- The north pole `(0, 0, 1)` on `S² ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def northPole : sphere (0 : E3) 1 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![0, 0, 1] : E3)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, 1] : E3)]⟩

/-- Definitional coordinate formula for `northPole`. -/
theorem northPole_def :
    (northPole : E3) = WithLp.toLp 2 ![0, 0, 1] := rfl

/-- First witness vertex `(3/13, 4/13, 12/13)` on `S²`. -/
def witnessA : sphere (0 : E3) 1 :=
  ⟨WithLp.toLp 2 ![3 / 13, 4 / 13, 12 / 13], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![3 / 13, 4 / 13, 12 / 13] : E3)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![3 / 13, 4 / 13, 12 / 13] : E3)]⟩

/-- Second witness vertex `(-4/13, 3/13, 12/13)` on `S²`. -/
def witnessB : sphere (0 : E3) 1 :=
  ⟨WithLp.toLp 2 ![-4 / 13, 3 / 13, 12 / 13], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![-4 / 13, 3 / 13, 12 / 13] : E3)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-4 / 13, 3 / 13, 12 / 13] : E3)]⟩

/-- Third witness vertex `(0, -5/13, 12/13)` on `S²`. -/
def witnessC : sphere (0 : E3) 1 :=
  ⟨WithLp.toLp 2 ![0, -5 / 13, 12 / 13], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![0, -5 / 13, 12 / 13] : E3)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, -5 / 13, 12 / 13] : E3)]⟩

/-- Definitional coordinate formula for `witnessA`. -/
theorem witnessA_def : (witnessA : E3) = WithLp.toLp 2 ![3 / 13, 4 / 13, 12 / 13] := rfl

/-- Definitional coordinate formula for `witnessB`. -/
theorem witnessB_def : (witnessB : E3) = WithLp.toLp 2 ![-4 / 13, 3 / 13, 12 / 13] := rfl

/-- Definitional coordinate formula for `witnessC`. -/
theorem witnessC_def : (witnessC : E3) = WithLp.toLp 2 ![0, -5 / 13, 12 / 13] := rfl

/-- `witnessA` lies in the closed spherical cap of height `12 / 13` around `northPole` and hence
in the open northern hemisphere. -/
theorem witnessA_mem_closedSphericalCap :
    witnessA ∈ closedSphericalCap (northPole : E3) (12 / 13) := by
  rw [mem_closedSphericalCap, witnessA_def, northPole_def, inner_toLp_three]
  norm_num

/-- `witnessB` lies in the closed spherical cap of height `12 / 13` around `northPole`. -/
theorem witnessB_mem_closedSphericalCap :
    witnessB ∈ closedSphericalCap (northPole : E3) (12 / 13) := by
  rw [mem_closedSphericalCap, witnessB_def, northPole_def, inner_toLp_three]
  norm_num

/-- `witnessC` lies in the closed spherical cap of height `12 / 13` around `northPole`. -/
theorem witnessC_mem_closedSphericalCap :
    witnessC ∈ closedSphericalCap (northPole : E3) (12 / 13) := by
  rw [mem_closedSphericalCap, witnessC_def, northPole_def, inner_toLp_three]
  norm_num

/-- `witnessA` lies in `openHemisphere northPole`. -/
theorem witnessA_mem_openHemisphere : witnessA ∈ openHemisphere (northPole : E3) := by
  rw [Metric.openHemisphere_def]
  exact closedSphericalCap_subset_openSphericalCap_of_lt (northPole : E3) (by norm_num)
    witnessA_mem_closedSphericalCap

/-- `witnessB` lies in `openHemisphere northPole`. -/
theorem witnessB_mem_openHemisphere : witnessB ∈ openHemisphere (northPole : E3) := by
  rw [Metric.openHemisphere_def]
  exact closedSphericalCap_subset_openSphericalCap_of_lt (northPole : E3) (by norm_num)
    witnessB_mem_closedSphericalCap

/-- `witnessC` lies in `openHemisphere northPole`. -/
theorem witnessC_mem_openHemisphere : witnessC ∈ openHemisphere (northPole : E3) := by
  rw [Metric.openHemisphere_def]
  exact closedSphericalCap_subset_openSphericalCap_of_lt (northPole : E3) (by norm_num)
    witnessC_mem_closedSphericalCap

/-- The three witness vertices `witnessA`, `witnessB`, `witnessC` are linearly independent in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem linearIndependent_witnessABC :
    LinearIndependent ℝ ![(witnessA : E3), (witnessB : E3), (witnessC : E3)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 * (3 / 13 : ℝ) + g 1 * (-4 / 13 : ℝ) = 0 := by
    simpa [witnessA_def, witnessB_def, witnessC_def, Fin.sum_univ_three] using
      congrArg (fun v : E3 ↦ v 0) hg
  have h1 : g 0 * (4 / 13 : ℝ) + g 1 * (3 / 13 : ℝ) + g 2 * (-5 / 13 : ℝ) = 0 := by
    simpa [witnessA_def, witnessB_def, witnessC_def, Fin.sum_univ_three] using
      congrArg (fun v : E3 ↦ v 1) hg
  have h2 : g 0 * (12 / 13 : ℝ) + g 1 * (12 / 13 : ℝ) + g 2 * (12 / 13 : ℝ) = 0 := by
    simpa [witnessA_def, witnessB_def, witnessC_def, Fin.sum_univ_three] using
      congrArg (fun v : E3 ↦ v 2) hg
  intro i
  fin_cases i <;> dsimp <;> linarith

/-- Explicit positive linear combination `4 • witnessA + 3 • witnessB + 5 • witnessC` proportional
to `northPole`. -/
theorem four_smul_witnessA_add_three_smul_witnessB_add_five_smul_witnessC :
    (4 : ℝ) • (witnessA : E3) + (3 : ℝ) • (witnessB : E3) + (5 : ℝ) • (witnessC : E3) =
      (144 / 13 : ℝ) • (northPole : E3) := by
  ext i
  fin_cases i <;> simp [witnessA_def, witnessB_def, witnessC_def, northPole_def] <;> norm_num

/-- **Strict interior witness**: `northPole = (0, 0, 1)` lies strictly inside
`InnerProductGeometry.sphericalTriangle witnessA witnessB witnessC`. -/
theorem northPole_mem_sphericalTriangle_witnessABC :
    northPole ∈ InnerProductGeometry.sphericalTriangle witnessA witnessB witnessC := by
  rw [sphericalTriangle_eq_posCone linearIndependent_witnessABC, mem_ofPred_eq]
  refine ⟨4, 3, 5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [four_smul_witnessA_add_three_smul_witnessB_add_five_smul_witnessC, norm_smul,
    Real.norm_of_nonneg (by norm_num), norm_eq_of_mem_sphere northPole, mul_one, smul_smul,
    inv_mul_cancel₀ (by norm_num), one_smul]

/-- Every point in the closed spherical triangle `gnomonicLiftSet northPole (convexHull ℝ ...)`
spanned by `witnessA`, `witnessB`, `witnessC` lies in `closedSphericalCap northPole (12 / 13)`
(and hence in `openHemisphere northPole`). -/
theorem closedSphericalTriangle_witnessABC_subset_closedSphericalCap :
    gnomonicLiftSet northPole
        (convexHull ℝ
          ({((gnomonicProj northPole ⟨witnessA, witnessA_mem_openHemisphere⟩ :
              tangentPlane (northPole : E3)) : E3),
            ((gnomonicProj northPole ⟨witnessB, witnessB_mem_openHemisphere⟩ :
              tangentPlane (northPole : E3)) : E3),
            ((gnomonicProj northPole ⟨witnessC, witnessC_mem_openHemisphere⟩ :
              tangentPlane (northPole : E3)) : E3)} : Set E3)) ⊆
      closedSphericalCap (northPole : E3) (12 / 13) := by
  rw [gnomonicLiftSet_convexHull_three]
  rintro x ⟨c₁, c₂, c₃, hc1, hc2, hc3, hcsum, hx_eq⟩
  set v : E3 := c₁ • (witnessA : E3) + c₂ • (witnessB : E3) + c₃ • (witnessC : E3)
  have hvn_pos : 0 < ‖v‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hv0' : ∑ i : Fin 3, ![c₁, c₂, c₃] i • ![(witnessA : E3), (witnessB : E3),
        (witnessC : E3)] i = 0 := by
      dsimp [v] at h0
      simpa [Fin.sum_univ_three, add_assoc] using h0
    have hcoeff := Fintype.linearIndependent_iff.mp linearIndependent_witnessABC ![c₁, c₂, c₃] hv0'
    have h0' := hcoeff 0
    have h1' := hcoeff 1
    have h2' := hcoeff 2
    dsimp at h0' h1' h2'
    linarith
  have hvu : ⟪v, (northPole : E3)⟫ = (12 / 13 : ℝ) * (c₁ + c₂ + c₃) := by
    have ha : ⟪(witnessA : E3), (northPole : E3)⟫ = 12 / 13 := by
      rw [witnessA_def, northPole_def, inner_toLp_three]; norm_num
    have hb : ⟪(witnessB : E3), (northPole : E3)⟫ = 12 / 13 := by
      rw [witnessB_def, northPole_def, inner_toLp_three]; norm_num
    have hc : ⟪(witnessC : E3), (northPole : E3)⟫ = 12 / 13 := by
      rw [witnessC_def, northPole_def, inner_toLp_three]; norm_num
    simp only [v, inner_add_left, real_inner_smul_left, ha, hb, hc]
    ring
  have hnorm12 :
      ‖c₁ • (witnessA : E3) + c₂ • (witnessB : E3)‖ ≤
        ‖c₁ • (witnessA : E3)‖ + ‖c₂ • (witnessB : E3)‖ :=
    norm_add_le _ _
  have hv_le : ‖v‖ ≤ c₁ + c₂ + c₃ := by
    calc ‖v‖ ≤ ‖c₁ • (witnessA : E3) + c₂ • (witnessB : E3)‖ + ‖c₃ • (witnessC : E3)‖ :=
          norm_add_le _ _
      _ ≤ ‖c₁ • (witnessA : E3)‖ + ‖c₂ • (witnessB : E3)‖ + ‖c₃ • (witnessC : E3)‖ :=
          add_le_add hnorm12 le_rfl
      _ = c₁ + c₂ + c₃ := by
          simp only [norm_smul, Real.norm_of_nonneg hc1, Real.norm_of_nonneg hc2,
            Real.norm_of_nonneg hc3, norm_eq_of_mem_sphere witnessA,
            norm_eq_of_mem_sphere witnessB, norm_eq_of_mem_sphere witnessC, mul_one]
  rw [mem_closedSphericalCap, hx_eq, real_inner_smul_left, hvu]
  rw [← div_eq_inv_mul, le_div_iff₀ hvn_pos]
  nlinarith

/-- Concrete planar preimage triangle in `ℂ` corresponding to `witnessA`, `witnessB`, `witnessC`
on the tangent plane at `northPole`. -/
def witnessPlanarTriangle : Polygon ℂ 3 :=
  ⟨![⟨3 / 12, 4 / 12⟩, ⟨-4 / 12, 3 / 12⟩, ⟨0, -5 / 12⟩]⟩

/-- Definitional unfolding of `witnessPlanarTriangle`. -/
theorem witnessPlanarTriangle_def :
    witnessPlanarTriangle = ⟨![⟨3 / 12, 4 / 12⟩, ⟨-4 / 12, 3 / 12⟩, ⟨0, -5 / 12⟩]⟩ := rfl

/-- `witnessPlanarTriangle` is a simple planar polygon. -/
theorem witnessPlanarTriangle_isSimple : witnessPlanarTriangle.IsSimple ℝ := by
  let t : Affine.Triangle ℝ ℂ :=
    ⟨![⟨3 / 12, 4 / 12⟩, ⟨-4 / 12, 3 / 12⟩, ⟨0, -5 / 12⟩], by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
      rw [Fintype.linearIndependent_iff]
      rintro g hg ⟨i, hi⟩
      have huniv : (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨k, hk⟩
        fin_cases k
        · exact absurd rfl hk
        · simp
        · simp
      have hg' := hg
      rw [huniv, Finset.sum_pair (by decide)] at hg'
      have hre := congrArg Complex.re hg'
      have him := congrArg Complex.im hg'
      simp only [vsub_eq_sub, Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
        Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hre him
      fin_cases i
      · exact absurd rfl hi
      · dsimp; linarith
      · dsimp; linarith⟩
  change t.toPolygon.IsSimple ℝ
  exact t.toPolygon_isSimple

end Witness

end Papers.arxiv_2403_05733

end
