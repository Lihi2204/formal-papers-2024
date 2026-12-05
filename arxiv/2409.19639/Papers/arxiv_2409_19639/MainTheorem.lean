module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Lis, "Zeros of Planar Ising Models
   via Flat SU(2) Connections", arXiv:2409.19639, https://arxiv.org/abs/2409.19639, DOI:
   https://doi.org/10.1007/s00220-025-05516-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.HemispherePolygonHolonomy
public import Papers.arxiv_2409_19639.EulerFlatness
public import Papers.arxiv_2409_19639.OctahedronExample
public import Papers.arxiv_2409_19639.PlanarDecompositionExistence

/-!
# Main Theorem 1.1 (`thm:main`) and Concrete Instantiations

This module assembles the proof of Theorem 1.1 of Lis (`arXiv:2409.19639`):

1. `livine_bonzom_zeros_of_forall_fanHolonomy_eq_neg_one`: sharp spinor-holonomy form proving
   `Z_{G^*}(y) = 0` for any oriented immersion of a finite oriented planar triangulation with
   simple dual whose vertex fans all have `SU(2)` spinor holonomy `-1`.
2. `livine_bonzom_zeros_of_isOrientedPlanarTriangulation`: convenience form deriving `IsSimpleDual`
   automatically from `4 ≤ Nat.card V`.
3. `livine_bonzom_zeros_of_isHemisphereLinkEmbedding`: geometric embedding form for every
   `IsHemisphereLinkEmbedding` (where each vertex link is a simple spherical polygon in an open
   hemisphere, implying spinor holonomy `-1`).
4. `evenSubgraphPartition_tetrahedron_eq_zero_via_main` and
   `evenSubgraphPartition_octahedron_eq_zero_via_main`: end-to-end instantiations on the regular
   tetrahedron (`K₄`) and regular octahedron (dual cube `Q₃`).
-/

namespace Papers.arxiv_2409_19639

open Matrix SimpleGraph

universe u w

public section

/-- **Main Theorem 1.1 (Sharp Spinor-Holonomy Form, `3d.tex` `thm:main`)**:
For any oriented immersion of a finite oriented planar triangulation with simple dual such that
every vertex fan has `SU(2)` spinor holonomy `-1`, the dual Ising partition function with
Livine–Bonzom weights vanishes identically: `Z_{G^*}(y) = 0`. -/
theorem livine_bonzom_zeros_of_forall_fanHolonomy_eq_neg_one
    {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual)
    {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
    (hori : IsOrientedImmersion Φ htri ho x n)
    (hhol : ∀ v : V, EuclideanGeometry.fanHolonomy (vertexFan Φ ho x v) =
      TauCeti.SU2.torusHom (-1)) :
    Φ.dualGraph.evenSubgraphPartition
      (livineBonzomWeight Φ htri ho hsd x n) = 0 := by
  obtain ⟨decomp⟩ := exists_subdividedPlanarDecomposition_k3 Φ htri ho hχ hsd hori
  have hflat := isFlatConnection_upsilonEdge_of_forall_fanHolonomy_eq_neg_one decomp hχ hori hhol
  obtain ⟨u₀⟩ := Φ.dualGraph_connected.nonempty
  set eEquiv := kerOneSubLambdaEquivSpinorOfFlat decomp hori Φ.dualGraph_connected hflat u₀
  set φ₀ := eEquiv.symm ![1, 0]
  have hφ_ne : φ₀.1 ≠ 0 := by
    intro hzero
    have h0 : φ₀ = 0 := Subtype.ext hzero
    have h1 : (![1, 0] : Fin 2 → ℂ) = 0 := by
      rw [← eEquiv.apply_symm_apply ![1, 0], show eEquiv.symm ![1, 0] = φ₀ from rfl, h0, map_zero]
    exact one_ne_zero (congrFun h1 0)
  have hfix' : subdividedLambda decomp *ᵥ φ₀.1 = φ₀.1 := by
    have hmem : (1 - subdividedLambda decomp) *ᵥ φ₀.1 = 0 := φ₀.2
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hmem
    exact hmem.symm
  have hfix : (dualSubGraph Φ 3).kacWardMatrix decomp.vertexPos
      (dualSubGraphDirWeight Φ htri ho hsd x n 3) *ᵥ φ₀.1 = φ₀.1 := by
    simpa only [subdividedLambda_def] using hfix'
  exact (evenSubgraphPartition_eq_zero_iff_exists_dualSubGraph_fixed Φ hsd hori 3
    decomp.isStraightLinePlanar_vertexPos).mpr ⟨φ₀.1, hφ_ne, hfix⟩

/-- **Main Theorem 1.1 (`IsOrientedPlanarTriangulation` with `4 ≤ Nat.card V`)**:
Convenience form deriving `IsSimpleDual` automatically from `4 ≤ Nat.card V`. -/
theorem livine_bonzom_zeros_of_isOrientedPlanarTriangulation
    {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hopt : Φ.IsOrientedPlanarTriangulation) (hcard : 4 ≤ Nat.card V)
    {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
    (hori : IsOrientedImmersion Φ (Φ.isOrientedPlanarTriangulation_iff.mp hopt).1
      (Φ.isOrientedPlanarTriangulation_iff.mp hopt).2.1 x n)
    (hhol : ∀ v : V, EuclideanGeometry.fanHolonomy
        (vertexFan Φ (Φ.isOrientedPlanarTriangulation_iff.mp hopt).2.1 x v) =
      TauCeti.SU2.torusHom (-1)) :
    Φ.dualGraph.evenSubgraphPartition
      (livineBonzomWeight Φ (Φ.isOrientedPlanarTriangulation_iff.mp hopt).1
        (Φ.isOrientedPlanarTriangulation_iff.mp hopt).2.1
        (Φ.isSimpleDual_of_four_le_card
          (Φ.isOrientedPlanarTriangulation_iff.mp hopt).1 hcard)
        x n) = 0 := by
  obtain ⟨htri, ho, hχ⟩ := Φ.isOrientedPlanarTriangulation_iff.mp hopt
  exact livine_bonzom_zeros_of_forall_fanHolonomy_eq_neg_one Φ htri ho hχ
    (Φ.isSimpleDual_of_four_le_card htri hcard) hori hhol

private theorem fanHolonomy_eq_neg_one_of_isHemisphereLinkEmbedding
    {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
    {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation} (hsd : Φ.IsSimpleDual)
    {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
    (hhem : IsHemisphereLinkEmbedding Φ htri ho x n) (v : V) :
    EuclideanGeometry.fanHolonomy (vertexFan Φ ho x v) = TauCeti.SU2.torusHom (-1) := by
  have hori : IsOrientedImmersion Φ htri ho x n :=
    (isNonFoldingImmersion_iff.mp hhem.isNonFoldingImmersion).1
  obtain ⟨_, hlink⟩ := isHemisphereLinkEmbedding_iff.mp hhem
  obtain ⟨F, hpos, hsimp⟩ := hlink v
  have hsimp' : Polygon.IsSimple ℝ (EuclideanGeometry.gnomonicPolygonZ
      fun m ↦ (F : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ vertexFan Φ ho x v m) := by
    rw [EuclideanGeometry.gnomonicPolygonZ_def]
    simp only [EuclideanGeometry.gnomonicProjZ_def]
    exact hsimp
  have hsimple : EuclideanGeometry.IsSimpleHemisphereFan (vertexFan Φ ho x v) :=
    EuclideanGeometry.isSimpleHemisphereFan_iff.mpr
      ⟨Φ.three_le_linkLen (Φ.isTriangulation_iff.mp htri).1 ho hsd v,
        hori.vertexFan_dot_self v, F, hpos, hsimp'⟩
  exact EuclideanGeometry.fanHolonomy_eq_neg_one_of_isSimpleHemisphereFan hsimple

/-- **Main Theorem 1.1 (Hemispherical Simple-Link Embedding Form, `3d.tex` `thm:main`)**:
Every oriented planar triangulation embedded in `ℝ³` with hemispherical simple vertex links
(`IsHemisphereLinkEmbedding`) yields a zero of the dual planar Ising model with Livine–Bonzom
complex weights. -/
theorem livine_bonzom_zeros_of_isHemisphereLinkEmbedding
    {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual)
    {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
    (hhem : IsHemisphereLinkEmbedding Φ htri ho x n) :
    Φ.dualGraph.evenSubgraphPartition
      (livineBonzomWeight Φ htri ho hsd x n) = 0 :=
  livine_bonzom_zeros_of_forall_fanHolonomy_eq_neg_one Φ htri ho hχ hsd
    (isNonFoldingImmersion_iff.mp hhem.isNonFoldingImmersion).1
    (fanHolonomy_eq_neg_one_of_isHemisphereLinkEmbedding hsd hhem)

/-- End-to-end instantiation of Main Theorem 1.1 (`IsOrientedPlanarTriangulation` form) on the
regular tetrahedron (`K₄`). -/
theorem evenSubgraphPartition_tetrahedron_eq_zero_via_orientedPlanarTriangulation :
    let Φ := tetrahedronSurfaceEmbedding
    have hopt : Φ.IsOrientedPlanarTriangulation := Φ.isOrientedPlanarTriangulation_iff.mpr
      ⟨isTriangulation_tetrahedronSurfaceEmbedding,
        isConsistentOrientation_tetrahedronSurfaceEmbedding,
        eulerChar_tetrahedronSurfaceEmbedding⟩
    Φ.dualGraph.evenSubgraphPartition
      (livineBonzomWeight Φ (Φ.isOrientedPlanarTriangulation_iff.mp hopt).1
        (Φ.isOrientedPlanarTriangulation_iff.mp hopt).2.1
        (Φ.isSimpleDual_of_four_le_card
          (Φ.isOrientedPlanarTriangulation_iff.mp hopt).1 (by simp))
        tetrahedronVertices tetrahedronNormals) = 0 := by
  intro Φ hopt
  exact livine_bonzom_zeros_of_isOrientedPlanarTriangulation Φ hopt (by simp)
    (isNonFoldingImmersion_iff.mp isHemisphereLinkEmbedding_tetrahedron.isNonFoldingImmersion).1
    (fanHolonomy_eq_neg_one_of_isHemisphereLinkEmbedding
      isSimpleDual_tetrahedronSurfaceEmbedding isHemisphereLinkEmbedding_tetrahedron)

/-- End-to-end instantiation of Main Theorem 1.1 on the regular tetrahedron (`K₄`). -/
theorem evenSubgraphPartition_tetrahedron_eq_zero_via_main :
    tetrahedronSurfaceEmbedding.dualGraph.evenSubgraphPartition
      (livineBonzomWeight tetrahedronSurfaceEmbedding
        isTriangulation_tetrahedronSurfaceEmbedding
        isConsistentOrientation_tetrahedronSurfaceEmbedding
        isSimpleDual_tetrahedronSurfaceEmbedding
        tetrahedronVertices tetrahedronNormals) = 0 :=
  livine_bonzom_zeros_of_isHemisphereLinkEmbedding tetrahedronSurfaceEmbedding
    isTriangulation_tetrahedronSurfaceEmbedding
    isConsistentOrientation_tetrahedronSurfaceEmbedding
    eulerChar_tetrahedronSurfaceEmbedding
    isSimpleDual_tetrahedronSurfaceEmbedding
    isHemisphereLinkEmbedding_tetrahedron

/-- End-to-end instantiation of Main Theorem 1.1 on the regular octahedron (dual cube `Q₃`). -/
theorem evenSubgraphPartition_octahedron_eq_zero_via_main :
    octahedronSurfaceEmbedding.dualGraph.evenSubgraphPartition
      (livineBonzomWeight octahedronSurfaceEmbedding
        isTriangulation_octahedron
        isConsistentOrientation_octahedron
        isSimpleDual_octahedron
        octahedronVertices octahedronNormals) = 0 :=
  livine_bonzom_zeros_of_isHemisphereLinkEmbedding octahedronSurfaceEmbedding
    isTriangulation_octahedron
    isConsistentOrientation_octahedron
    eulerChar_octahedron
    isSimpleDual_octahedron
    isHemisphereLinkEmbedding_octahedron

end

end Papers.arxiv_2409_19639
