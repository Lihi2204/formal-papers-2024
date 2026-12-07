module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nasonov, Gaiane Panina, Dirk Siersma,
   "Concurrent normals problem for convex polytopes and Euclidean distance degree",
   arXiv:2406.01773, https://arxiv.org/abs/2406.01773. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.LocallyConstant.Basic
public import Papers.arxiv_2406_01773.NormalsAndActiveRegions

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Active Region Topology and Three-Dimensional Polytope Geometry

Topological, genericity, measure-theoretic, and three-dimensional geometric properties of active
regions and concurrent-normal counts from Sections 1–2 (`\label{SecDefPrelim}` and
`\label{SectionMorseTheor}`) of Nasonov–Panina–Siersma, *Concurrent normals problem for convex
polytopes and Euclidean distance degree* (`arXiv:2406.01773v2`), formalized under standard Lean
axioms:

- **Orthogonal-product topology of active regions and genericity**: `activeRegionHull P F`,
  closedness and convexity, `interior_activeRegionHull`, `interior_activeRegion_eq`,
  `frontier_activeRegion_inter_interior`, exact equivalence between `IsGenericInteriorPoint P y`
  and `y ∉ bifurcationSet P` (`isGenericInteriorPoint_iff_notMem_bifurcationSet`), local
  constancy of `normalCount` and `criticalCountOfIndex` off `bifurcationSet P`, and Lebesgue
  nullity `measure_bifurcationSet_eq_zero`, together with a concrete counterexample
  (`lemmaAR_inter_self_counterexample`) to the `∩ P` vs. `∩ interior P` typo in Lemma
  `\label{LemmaAR}`.
- **Three-dimensional active region geometry**: prism, wedge, and vertex-cone descriptions of
  facet, edge, and vertex active regions in $\mathbb{R}^3$ (`activeRegion_of_isFacet`,
  `exists_two_facets_of_isEdge`, `innerNormalCone_of_isEdge`, `mem_activeRegion_of_isEdge_iff`,
  `activeRegion_of_mem_extremePoints`).

## Main declarations

- `Papers.arxiv_2406_01773.activeRegionHull`,
  `Papers.arxiv_2406_01773.isClosed_activeRegionHull`,
  `Papers.arxiv_2406_01773.convex_activeRegionHull`,
  `Papers.arxiv_2406_01773.interior_activeRegionHull`,
  `Papers.arxiv_2406_01773.interior_activeRegion_eq`,
  `Papers.arxiv_2406_01773.frontier_activeRegion_inter_interior`,
  `Papers.arxiv_2406_01773.lemmaAR_inter_self_counterexample`
- `Papers.arxiv_2406_01773.isGenericInteriorPoint_iff_notMem_bifurcationSet`,
  `Papers.arxiv_2406_01773.isGenericInteriorPoint_iff_notMem_intrinsicBifurcationSet`,
  `Papers.arxiv_2406_01773.isLocallyConstant_normalCount_generic`,
  `Papers.arxiv_2406_01773.isLocallyConstant_criticalCountOfIndex_generic`,
  `Papers.arxiv_2406_01773.measure_bifurcationSet_eq_zero`
- `Papers.arxiv_2406_01773.activeRegion_of_isFacet`,
  `Papers.arxiv_2406_01773.exists_two_facets_of_isEdge`,
  `Papers.arxiv_2406_01773.innerNormalCone_of_isEdge`,
  `Papers.arxiv_2406_01773.mem_activeRegion_of_isEdge_iff`,
  `Papers.arxiv_2406_01773.activeRegion_of_mem_extremePoints`

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v2`):
- Lines 184–196: `activeRegionHull`, `interior_activeRegionHull`,
  `frontier_activeRegion_inter_interior`, `lemmaAR_inter_self_counterexample`.
- Lines 210–218: `activeRegion_of_isFacet`, `exists_two_facets_of_isEdge`,
  `mem_activeRegion_of_isEdge_iff`, `activeRegion_of_mem_extremePoints`.
- Lines 269–277 & 894–895: `isGenericInteriorPoint_iff_notMem_bifurcationSet`,
  `isLocallyConstant_normalCount_generic`, `measure_bifurcationSet_eq_zero`.

## Formalization Notes

- Lemma `\label{LemmaAR}` (`arXiv:2406.01773v2`, line 185) writes
  $\mathcal{AR}(F) = (\mathrm{Cone}(F) + F) \cap P$ instead of $\cap \mathrm{Int}\, P$;
  `lemmaAR_inter_self_counterexample` exhibits $P = [0, 1] \subset \mathbb{R}$, $F = \{0\}$, where
  $0 \in (\mathrm{Cone}(F) + F) \cap P$ while $0 \notin \mathcal{AR}(F)$.
-/

public section

open Set Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_01773

section ActiveRegionTopology

section AmbientInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **ambient active-region hull** of `F` relative to `P`: the Minkowski sum
`innerNormalCone P F + F` prior to intersecting with `interior P`. -/
def activeRegionHull (P F : Set E) : Set E := innerNormalCone P F + F

/-- Definitional unfolding of `activeRegionHull`. -/
theorem activeRegionHull_def (P F : Set E) :
    activeRegionHull P F = innerNormalCone P F + F := by rfl

@[simp, grind =]
theorem mem_activeRegionHull_iff {P F : Set E} {y : E} :
    y ∈ activeRegionHull P F ↔ ∃ u ∈ innerNormalCone P F, ∃ z ∈ F, u + z = y := by
  rw [activeRegionHull_def]; exact Set.mem_add

/-- `activeRegion P F` is the intersection of `activeRegionHull P F` with `interior P`. -/
theorem activeRegion_eq_activeRegionHull_inter_interior (P F : Set E) :
    activeRegion P F = activeRegionHull P F ∩ interior P := by
  rw [activeRegion_eq_innerNormalCone_add_inter, activeRegionHull_def]

/-- If `F` is convex, then `activeRegionHull P F` is convex. -/
theorem convex_activeRegionHull {P F : Set E} (hF : Convex ℝ F) :
    Convex ℝ (activeRegionHull P F) := by
  rw [activeRegionHull_def]
  exact (convex_innerNormalCone P F).add hF

/-- If `F` is compact, then `activeRegionHull P F` is closed. -/
theorem isClosed_activeRegionHull (P : Set E) {F : Set E} (hF : IsCompact F) :
    IsClosed (activeRegionHull P F) := by
  rw [activeRegionHull_def]
  exact (isClosed_innerNormalCone P F).add_right_of_isCompact hF

/-- For any convex polytope `P`, `bifurcationSet P` is closed. -/
theorem isClosed_bifurcationSet {P : Set E} (hP : Convex.IsPolytope P) :
    IsClosed (bifurcationSet P) := by
  rw [bifurcationSet_def]
  exact (finite_properFaces hP).isClosed_biUnion fun _ _ ↦ isClosed_frontier

/-- For any convex polytope `P`, the generic interior locus `interior P \ bifurcationSet P` is
open. -/
theorem isOpen_interior_sdiff_bifurcationSet {P : Set E} (hP : Convex.IsPolytope P) :
    IsOpen (interior P \ bifurcationSet P) :=
  isOpen_interior.sdiff (isClosed_bifurcationSet hP)

/-- Counterexample on `P = [0, 1] ⊂ ℝ` and `F = {0}` showing that intersecting with `P` rather
than `interior P` strictly enlarges `activeRegion P F` by boundary points. -/
theorem lemmaAR_inter_self_counterexample :
    let P : Set ℝ := Set.Icc 0 1
    let F : Set ℝ := {0}
    Convex.IsPolytope P ∧ (interior P).Nonempty ∧ Convex.IsFacet P F ∧
      (0 : ℝ) ∈ intrinsicInterior ℝ F ∧
      (0 : ℝ) ∈ ({x : ℝ | ∀ p ∈ P, 0 ≤ ⟪p, x⟫} + F) ∩ P ∧
      (0 : ℝ) ∉ activeRegion P F := by
  refine ⟨⟨{0, 1}, ?_⟩, ⟨1 / 2, by rw [interior_Icc]; norm_num⟩, Convex.isFacet_Icc_zero_one_zero,
    by simp, ?_, ?_⟩
  · simp
  · refine ⟨⟨0, fun p _ ↦ by simp, 0, rfl, zero_add 0⟩, ⟨le_rfl, zero_le_one⟩⟩
  · rw [mem_activeRegion_iff, interior_Icc]
    intro h
    exact lt_irrefl (0 : ℝ) h.1.1

end AmbientInnerProduct

section FiniteDimTopology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma face_eq_inter_affineSpan {P F : Set E} (hP : Convex ℝ P) (hF : Convex.IsFace P F)
    (hFne : F.Nonempty) : F = P ∩ affineSpan ℝ F := by
  refine Subset.antisymm (fun x hx ↦ ⟨hF.subset hx, subset_affineSpan ℝ F hx⟩) ?_
  rintro x ⟨hxP, hxA⟩
  obtain ⟨q₀, hq₀⟩ := hFne.intrinsicInterior (hF.convex hP)
  have hq₀F : q₀ ∈ F := intrinsicInterior_subset hq₀
  have hv : q₀ - x ∈ (affineSpan ℝ F).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ F hq₀F) hxA
  obtain ⟨ε, hε_mem, hε_pos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hq₀ hv).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
  exact hF.isExtreme.right_mem_of_mem_openSegment (hF.subset hε_mem) hxP hq₀F
    ⟨(1 + ε)⁻¹, ε * (1 + ε)⁻¹, by positivity, by positivity, by field_simp, by
      simp only [smul_add, smul_sub, smul_smul]
      rw [← add_sub_assoc, ← add_smul, show (1 + ε)⁻¹ + (1 + ε)⁻¹ * ε = 1 by field_simp,
        one_smul, mul_comm (1 + ε)⁻¹ ε, sub_add_cancel]⟩

private lemma finrank_vectorSpan_lt_of_face_ne {P F : Set E} (hP : Convex ℝ P)
    (hF : Convex.IsFace P F) (hFne : F.Nonempty) (hFneP : F ≠ P) :
    Module.finrank ℝ (vectorSpan ℝ F) < Module.finrank ℝ (vectorSpan ℝ P) := by
  refine lt_of_le_of_ne (Submodule.finrank_mono (vectorSpan_mono ℝ hF.subset)) fun heq ↦ hFneP ?_
  have hvspan : vectorSpan ℝ F = vectorSpan ℝ P :=
    Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hF.subset) heq
  have ⟨z₀, hz₀⟩ := hFne
  have haff : affineSpan ℝ F = affineSpan ℝ P :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
      (by rw [direction_affineSpan, direction_affineSpan, hvspan])
      ⟨z₀, subset_affineSpan ℝ F hz₀⟩ (affineSpan_mono ℝ hF.subset)
  rw [face_eq_inter_affineSpan hP hF hFne, haff]
  exact inter_eq_left.mpr (subset_affineSpan ℝ P)

private lemma continuous_faceOrthProj {F : Set E} (hF : F.Nonempty) :
    Continuous (faceOrthProj F) := by
  have ⟨z₀, hz₀⟩ := hF
  have heq : faceOrthProj F =
      fun y ↦ z₀ + (vectorSpan ℝ F).starProjection (y - z₀) :=
    funext (faceOrthProj_eq_add_starProjection hF (subset_affineSpan ℝ F hz₀))
  rw [heq]
  exact continuous_const.add
    ((vectorSpan ℝ F).starProjection.continuous.comp (continuous_id.sub continuous_const))

omit [FiniteDimensional ℝ E] in
private lemma intrinsicInterior_neg (S : Set E) :
    intrinsicInterior ℝ (-S) = -intrinsicInterior ℝ S := by
  let φ : E ≃ᴬ[ℝ] E := (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv.toContinuousAffineEquiv
  have himg (T : Set E) : φ '' T = -T := by
    ext x; simp [φ]
  rw [← himg S, ContinuousAffineEquiv.intrinsicInterior_image, himg]

private lemma mem_affineSpan_innerNormalCone_iff {P F : Set E} (hP : Convex.IsPolytope P)
    (hF : Convex.IsFace P F) (hFne : F.Nonempty) (u : E) :
    u ∈ affineSpan ℝ (innerNormalCone P F) ↔ u ∈ (vectorSpan ℝ F)ᗮ := by
  have h0 : (0 : E) ∈ innerNormalCone P F := by
    rw [innerNormalCone_def, Set.mem_neg, neg_zero]
    exact Convex.zero_mem_normalCone hF.subset
  have hvspan : vectorSpan ℝ (innerNormalCone P F) = (vectorSpan ℝ F)ᗮ := by
    have hneg : vectorSpan ℝ (innerNormalCone P F) = vectorSpan ℝ (Convex.normalCone P F) := by
      rw [innerNormalCone_def]
      refine le_antisymm ?_ ?_
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩; dsimp only
        rw [vsub_eq_sub, show a - b = -((-a) - (-b)) by abel]
        exact Submodule.neg_mem _ (vsub_mem_vectorSpan ℝ ha hb)
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩; dsimp only
        rw [vsub_eq_sub, show a - b = -((-a) - (-b)) by abel]
        exact Submodule.neg_mem _ (vsub_mem_vectorSpan ℝ (Set.neg_mem_neg.mpr ha)
          (Set.neg_mem_neg.mpr hb))
    rw [hneg, hP.vectorSpan_normalCone_eq_orthogonal_vectorSpan hF hFne]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · have := AffineSubspace.vsub_mem_direction hu (subset_affineSpan ℝ _ h0)
    rwa [direction_affineSpan, hvspan, vsub_eq_sub, sub_zero] at this
  · have hu' : u - 0 ∈ (affineSpan ℝ (innerNormalCone P F)).direction := by
      rw [direction_affineSpan, hvspan, sub_zero]; exact hu
    simpa using AffineSubspace.vadd_mem_of_mem_direction hu' (subset_affineSpan ℝ _ h0)

/-- Projection characterization of `activeRegionHull P F`. -/
theorem mem_activeRegionHull_iff_faceOrthProj {P F : Set E} {y : E} :
    y ∈ activeRegionHull P F ↔ projectsTo F y ∧ y - faceOrthProj F y ∈ innerNormalCone P F := by
  rw [mem_activeRegionHull_iff, projectsTo_def]
  refine ⟨fun ⟨u, hu, z, hzF, huz⟩ ↦ ?_,
    fun ⟨hproj, hcone⟩ ↦ ⟨y - faceOrthProj F y, hcone, faceOrthProj F y, hproj,
      sub_add_cancel y _⟩⟩
  have hyz : y - z = u := by rw [← huz, add_sub_cancel_right]
  have hz_eq := eq_faceOrthProj_of_mem_innerNormalCone hzF (hyz ▸ hu)
  exact ⟨hz_eq ▸ hzF, hz_eq ▸ hyz ▸ hu⟩

/-- **Orthogonal-product interior of `activeRegionHull`**: for any proper face `F` of a convex
polytope `P`, `interior (activeRegionHull P F)` equals the Minkowski sum
`intrinsicInterior ℝ (innerNormalCone P F) + intrinsicInterior ℝ F`. -/
theorem interior_activeRegionHull {P F : Set E} (hP : Convex.IsPolytope P)
    (hF : F ∈ properFaces P) :
    interior (activeRegionHull P F) =
      intrinsicInterior ℝ (innerNormalCone P F) + intrinsicInterior ℝ F := by
  obtain ⟨hFace, hFne, -⟩ := mem_properFaces_iff.mp hF
  have haffN := mem_affineSpan_innerNormalCone_iff hP hFace hFne
  have hcontP := continuous_faceOrthProj hFne
  have hcontN : Continuous (fun y : E ↦ y - faceOrthProj F y) := continuous_id.sub hcontP
  ext y
  rw [mem_interior_iff_mem_nhds, Set.mem_add]
  constructor
  · intro hy
    have hy_mem : y ∈ activeRegionHull P F := mem_of_mem_nhds hy
    obtain ⟨hproj, hcone⟩ := mem_activeRegionHull_iff_faceOrthProj.mp hy_mem
    rw [projectsTo_def] at hproj
    let z := faceOrthProj F y
    let u := y - z
    refine ⟨u, ?_, z, ?_, sub_add_cancel y z⟩
    · rw [TauCeti.mem_intrinsicInterior_iff_eventually]
      refine ⟨(haffN u).mpr (sub_faceOrthProj_mem_orthogonal_vectorSpan hFne y), ?_⟩
      have hadd : Continuous (fun u' : E ↦ u' + z) := continuous_id.add continuous_const
      have hev := hadd.continuousAt.eventually (show activeRegionHull P F ∈ 𝓝 (u + z) by
        simpa [u, z] using hy)
      filter_upwards [hev] with u' hu' hu'A
      have horth : (u' + z) - z ∈ (vectorSpan ℝ F)ᗮ := by
        rw [add_sub_cancel_right]; exact (haffN u').mp hu'A
      have hproj_eq := faceOrthProj_eq_of_mem_affineSpan_of_orthogonal hFne
        (subset_affineSpan ℝ F hproj) horth
      have hmem := (mem_activeRegionHull_iff_faceOrthProj.mp hu').2
      rwa [hproj_eq, add_sub_cancel_right] at hmem
    · rw [TauCeti.mem_intrinsicInterior_iff_eventually]
      refine ⟨subset_affineSpan ℝ F hproj, ?_⟩
      have hadd : Continuous (fun z' : E ↦ u + z') := continuous_const.add continuous_id
      have hev := hadd.continuousAt.eventually (show activeRegionHull P F ∈ 𝓝 (u + z) by
        simpa [u, z] using hy)
      filter_upwards [hev] with z' hz' hz'A
      have horth : (u + z') - z' ∈ (vectorSpan ℝ F)ᗮ := by
        rw [add_sub_cancel_right]; exact innerNormalCone_subset_orthogonal_vectorSpan P F hcone
      have hproj_eq := faceOrthProj_eq_of_mem_affineSpan_of_orthogonal hFne hz'A horth
      have hmem := (mem_activeRegionHull_iff_faceOrthProj.mp hz').1
      rwa [projectsTo_def, hproj_eq] at hmem
  · rintro ⟨u, hu, z, hz, rfl⟩
    have hzF : z ∈ F := intrinsicInterior_subset hz
    have huC : u ∈ innerNormalCone P F := intrinsicInterior_subset hu
    have hz_eq : faceOrthProj F (u + z) = z :=
      faceOrthProj_eq_of_mem_affineSpan_of_orthogonal hFne (subset_affineSpan ℝ F hzF)
        (by rw [add_sub_cancel_right]; exact innerNormalCone_subset_orthogonal_vectorSpan P F huC)
    have hu_eq : (u + z) - faceOrthProj F (u + z) = u := by rw [hz_eq, add_sub_cancel_right]
    have hu_ev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hu).2
    have hz_ev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hz).2
    have hev1 : ∀ᶠ y' in 𝓝 (u + z),
        (y' - faceOrthProj F y' ∈ affineSpan ℝ (innerNormalCone P F) →
          y' - faceOrthProj F y' ∈ innerNormalCone P F) :=
      hcontN.continuousAt.eventually (hu_eq.symm ▸ hu_ev)
    have hev2 : ∀ᶠ y' in 𝓝 (u + z),
        (faceOrthProj F y' ∈ affineSpan ℝ F → faceOrthProj F y' ∈ F) :=
      hcontP.continuousAt.eventually (hz_eq.symm ▸ hz_ev)
    filter_upwards [hev1, hev2] with y' hy'1 hy'2
    rw [mem_activeRegionHull_iff_faceOrthProj, projectsTo_def]
    exact ⟨hy'2 (faceOrthProj_mem_affineSpan hFne y'),
      hy'1 ((haffN _).mpr (sub_faceOrthProj_mem_orthogonal_vectorSpan hFne y'))⟩

/-- **Interior of active regions**: for any proper face `F` of a convex polytope `P`, both
`interior (activeRegion P F)` and `interior (activeRegionIntrinsic P F)` equal
`(intrinsicInterior ℝ (innerNormalCone P F) + intrinsicInterior ℝ F) ∩ interior P`. -/
theorem interior_activeRegion_eq {P F : Set E} (hP : Convex.IsPolytope P)
    (hF : F ∈ properFaces P) :
    interior (activeRegion P F) =
      (intrinsicInterior ℝ (innerNormalCone P F) + intrinsicInterior ℝ F) ∩ interior P ∧
    interior (activeRegionIntrinsic P F) = interior (activeRegion P F) := by
  obtain ⟨hFace, -, hFneP⟩ := mem_properFaces_iff.mp hF
  have hint : interior (activeRegion P F) =
      (intrinsicInterior ℝ (innerNormalCone P F) + intrinsicInterior ℝ F) ∩ interior P := by
    rw [activeRegion_eq_activeRegionHull_inter_interior, interior_inter, interior_interior,
      interior_activeRegionHull hP hF]
  refine ⟨hint, Subset.antisymm (interior_mono (activeRegionIntrinsic_subset_activeRegion
    hFace hFneP)) ?_⟩
  refine interior_maximal ?_ isOpen_interior
  rw [hint, activeRegionIntrinsic_eq_innerNormalCone_add_inter hFace hFneP]
  exact inter_subset_inter_left _ (add_subset_add intrinsicInterior_subset Subset.rfl)

/-- **Coincidence of active-region frontiers inside `interior P`**: for any proper face `F` of a
convex polytope `P` and `y ∈ interior P`, the frontiers of `activeRegion P F`,
`activeRegionIntrinsic P F`, and `activeRegionHull P F` coincide at `y`. -/
theorem frontier_activeRegion_inter_interior {P F : Set E} (hP : Convex.IsPolytope P)
    (hF : F ∈ properFaces P) {y : E} (hy : y ∈ interior P) :
    (y ∈ frontier (activeRegion P F) ↔ y ∈ frontier (activeRegionIntrinsic P F)) ∧
      (y ∈ frontier (activeRegion P F) ↔ y ∈ frontier (activeRegionHull P F)) := by
  obtain ⟨hFace, hFne, hFneP⟩ := mem_properFaces_iff.mp hF
  have hcl_hull : IsClosed (activeRegionHull P F) :=
    isClosed_activeRegionHull P (hFace.isCompact hP.isCompact)
  have hint_eq := interior_activeRegion_eq hP hF
  have hy_int_hull : y ∈ interior (activeRegion P F) ↔ y ∈ interior (activeRegionHull P F) := by
    rw [activeRegion_eq_activeRegionHull_inter_interior, interior_inter, interior_interior]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩
  have hy_cl_ar : y ∈ closure (activeRegion P F) ↔ y ∈ activeRegionHull P F := by
    refine ⟨fun h ↦ hcl_hull.closure_eq ▸ closure_mono ?_ h, fun h ↦ subset_closure ?_⟩
    · rw [activeRegion_eq_activeRegionHull_inter_interior]; exact inter_subset_left
    · rw [activeRegion_eq_activeRegionHull_inter_interior]; exact ⟨h, hy⟩
  have hy_cl_intr : y ∈ closure (activeRegionIntrinsic P F) ↔ y ∈ activeRegionHull P F := by
    refine ⟨fun h ↦ hy_cl_ar.mp (closure_mono
      (activeRegionIntrinsic_subset_activeRegion hFace hFneP) h), fun h ↦ ?_⟩
    obtain ⟨u, hu, z, hzF, rfl⟩ := mem_activeRegionHull_iff.mp h
    obtain ⟨z₀, hz₀⟩ := hFne.intrinsicInterior (hFace.convex hP.convex)
    rw [mem_closure_iff_nhds]
    intro V hV
    have hcont : Continuous (fun t : ℝ ↦ u + ((1 - t) • z + t • z₀)) :=
      continuous_const.add (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hevV : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), u + ((1 - t) • z + t • z₀) ∈ V ∩ interior P :=
      hcont.continuousAt.eventually (by
        simpa using Filter.inter_mem hV (isOpen_interior.mem_nhds hy))
    obtain ⟨t, ⟨ht0, ht1⟩, htmem⟩ :=
      (((Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))).and
        (hevV.filter_mono nhdsWithin_le_nhds))).exists
    refine ⟨u + ((1 - t) • z + t • z₀), htmem.1, ?_⟩
    rw [activeRegionIntrinsic_eq_innerNormalCone_add_inter hFace hFneP]
    refine ⟨⟨u, hu, (1 - t) • z + t • z₀, ?_, rfl⟩, htmem.2⟩
    have hseg : (1 - t) • z + t • z₀ ∈ openSegment ℝ z₀ z :=
      ⟨t, 1 - t, ht0, sub_pos.mpr ht1, add_sub_cancel t 1, add_comm _ _⟩
    have hconvF := hFace.convex hP.convex
    exact hconvF.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hz₀ (subset_intrinsicClosure hzF) hseg
  constructor
  · simp only [frontier, Set.mem_sdiff, hint_eq.2, hy_cl_ar, hy_cl_intr]
  · simp only [frontier, Set.mem_sdiff, hy_int_hull, hy_cl_ar, hcl_hull.closure_eq]

/-- Inside `interior P`, `bifurcationSet P` and `intrinsicBifurcationSet P` agree. -/
theorem mem_bifurcationSet_iff_intrinsicBifurcationSet {P : Set E} (hP : Convex.IsPolytope P)
    {y : E} (hy : y ∈ interior P) :
    y ∈ bifurcationSet P ↔ y ∈ intrinsicBifurcationSet P := by
  simp only [mem_bifurcationSet_iff, mem_intrinsicBifurcationSet_iff]
  exact exists_congr fun F ↦ and_congr_right fun hF ↦
    (frontier_activeRegion_inter_interior hP hF hy).1

end FiniteDimTopology

section EuclideanGenericityAndMeasure

variable {n : ℕ}

private lemma isNormalBase_of_mem_properFace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P F : Set E} (hF : F ∈ properFaces P) {y z : E}
    (hy : y ∈ interior P) (hzF : z ∈ F) (hcone : y - z ∈ innerNormalCone P F) :
    IsNormalBase P y z := by
  obtain ⟨hFace, -, hFneP⟩ := mem_properFaces_iff.mp hF
  have hzf : z ∈ frontier P :=
    ⟨subset_closure (hFace.subset hzF), fun hzint ↦
      hFneP (face_eq_of_mem_intrinsicInterior hFace hzF (interior_subset_intrinsicInterior hzint))⟩
  exact (isNormalBase_def P y z).mpr
    ⟨hzf, fun h ↦ hzf.2 (h ▸ hy), innerNormalCone_antitone P (singleton_subset_iff.mpr hzF) hcone⟩

/-- **Exact genericity equivalence**: for a convex polytope `P` in `EuclideanSpace ℝ (Fin n)` and
`y ∈ interior P`, `y` is a generic (nondegenerate) interior point if and only if
`y ∉ bifurcationSet P`. -/
theorem isGenericInteriorPoint_iff_notMem_bifurcationSet
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P) :
    IsGenericInteriorPoint P y ↔ y ∉ bifurcationSet P := by
  rw [isGenericInteriorPoint_def, mem_bifurcationSet_iff]
  push Not
  refine ⟨fun ⟨_, hgen⟩ F hF hyfr ↦ ?_, fun hnot ↦ ⟨hy, fun z hz ↦ ?_⟩⟩
  · have hyfr_hull := (frontier_activeRegion_inter_interior hP hF hy).2.mp hyfr
    obtain ⟨hFace, hFne, -⟩ := mem_properFaces_iff.mp hF
    have hcl_hull := isClosed_activeRegionHull P (hFace.isCompact hP.isCompact)
    have hy_hull : y ∈ activeRegionHull P F := hcl_hull.closure_eq ▸ hyfr_hull.1
    obtain ⟨hproj, hcone⟩ := mem_activeRegionHull_iff_faceOrthProj.mp hy_hull
    rw [projectsTo_def] at hproj
    let z := faceOrthProj F y
    have hzb : z ∈ normalBases P y :=
      mem_normalBases_iff.mpr (isNormalBase_of_mem_properFace hF hy hproj hcone)
    obtain ⟨hz_ri, hM_eq⟩ := hgen z hzb
    have hMF : Convex.minimalFace P z ⊆ F := Convex.minimalFace_subset hFace hproj
    have hFM : F ⊆ Convex.minimalFace P z := by
      rw [hM_eq, ← Convex.mem_normalCone_iff]
      have hneg : -(y - z) ∈ Convex.normalCone P F := by
        rw [innerNormalCone_def, Set.mem_neg] at hcone
        exact hcone
      simpa only [neg_sub] using hneg
    have hFeq : F = Convex.minimalFace P z := Subset.antisymm hFM hMF
    have hz_riF : z ∈ intrinsicInterior ℝ F := hFeq ▸ hz_ri
    have hu_ri : z - y ∈ intrinsicInterior ℝ (Convex.normalCone P F) :=
      (hP.mem_intrinsicInterior_normalCone_iff hFace hFne).mpr (hFeq.trans hM_eq)
    have hyz_ri : y - z ∈ intrinsicInterior ℝ (innerNormalCone P F) := by
      rw [innerNormalCone_def, intrinsicInterior_neg, Set.mem_neg, neg_sub]
      exact hu_ri
    apply hyfr_hull.2
    rw [interior_activeRegionHull hP hF]
    exact ⟨y - z, hyz_ri, z, hz_riF, sub_add_cancel y z⟩
  · have hz_nb : IsNormalBase P y z := mem_normalBases_iff.mp hz
    have hzP : z ∈ P := hP.isCompact.isClosed.closure_eq ▸ ((isNormalBase_def P y z).mp hz_nb).1.1
    let M := Convex.minimalFace P z
    have hri : z ∈ intrinsicInterior ℝ M := Convex.mem_intrinsicInterior_minimalFace hP hzP
    have hM : M ∈ properFaces P := mapsTo_minimalFace_normalBases hP hy hz
    obtain ⟨hMface, hMne, hMneP⟩ := mem_properFaces_iff.mp hM
    refine ⟨hri, ?_⟩
    have hcone : y - z ∈ innerNormalCone P M :=
      (isNormalBase_iff_mem_innerNormalCone_of_mem_intrinsicInterior
        hMface hMneP hy hri).mp hz_nb
    have hy_hull : y ∈ activeRegionHull P M :=
      ⟨y - z, hcone, z, intrinsicInterior_subset hri, sub_add_cancel y z⟩
    have hnot_hull : y ∉ frontier (activeRegionHull P M) :=
      fun hfr ↦ hnot M hM ((frontier_activeRegion_inter_interior hP hM hy).2.mpr hfr)
    have hy_int : y ∈ interior (activeRegionHull P M) := by
      by_contra hni
      exact hnot_hull ⟨subset_closure hy_hull, hni⟩
    rw [interior_activeRegionHull hP hM] at hy_int
    obtain ⟨u', hu', z', hz', huz'⟩ := hy_int
    have hyz' : y - z' = u' := by rw [← huz', add_sub_cancel_right]
    have hz_eq := eq_faceOrthProj_of_mem_innerNormalCone (intrinsicInterior_subset hri) hcone
    have hz'_eq := eq_faceOrthProj_of_mem_innerNormalCone (intrinsicInterior_subset hz')
      (hyz' ▸ intrinsicInterior_subset hu')
    have hzz' : z = z' := hz_eq.trans hz'_eq.symm
    have hyz_ri : y - z ∈ intrinsicInterior ℝ (innerNormalCone P M) := by rwa [hzz', hyz']
    rw [innerNormalCone_def, intrinsicInterior_neg, Set.mem_neg, neg_sub] at hyz_ri
    exact (hP.mem_intrinsicInterior_normalCone_iff hMface hMne).mp hyz_ri

/-- Inside `interior P`, `IsGenericInteriorPoint P y` is also equivalent to
`y ∉ intrinsicBifurcationSet P`. -/
theorem isGenericInteriorPoint_iff_notMem_intrinsicBifurcationSet
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P) :
    IsGenericInteriorPoint P y ↔ y ∉ intrinsicBifurcationSet P := by
  rw [isGenericInteriorPoint_iff_notMem_bifurcationSet hP hy,
    mem_bifurcationSet_iff_intrinsicBifurcationSet hP hy]

private lemma bijOn_minimalFace_of_notMem_bifurcationSet
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P) (hnot : y ∉ bifurcationSet P) :
    Set.BijOn (Convex.minimalFace P) (normalBases P y)
      {F ∈ properFaces P | y ∈ activeRegion P F} := by
  refine ⟨fun z hz ↦ ?_, injOn_minimalFace_normalBases hP, ?_⟩
  · have hz_nb : IsNormalBase P y z := mem_normalBases_iff.mp hz
    have hzP : z ∈ P := hP.isCompact.isClosed.closure_eq ▸ ((isNormalBase_def P y z).mp hz_nb).1.1
    have hri := Convex.mem_intrinsicInterior_minimalFace hP hzP
    have hM := mapsTo_minimalFace_normalBases hP hy hz
    obtain ⟨hMface, -, hMneP⟩ := mem_properFaces_iff.mp hM
    refine ⟨hM, mem_activeRegion_iff.mpr ⟨hy, z, intrinsicInterior_subset hri, ?_⟩⟩
    exact (isNormalBase_iff_mem_innerNormalCone_of_mem_intrinsicInterior
      hMface hMneP hy hri).mp hz_nb
  · rintro F ⟨hF, hyF⟩
    have hnotF : y ∉ frontier (activeRegion P F) :=
      fun hfr ↦ hnot (mem_bifurcationSet_iff.mpr ⟨F, hF, hfr⟩)
    have hy_int : y ∈ interior (activeRegion P F) := by
      by_contra hni
      exact hnotF ⟨subset_closure hyF, hni⟩
    rw [← (interior_activeRegion_eq hP hF).2] at hy_int
    obtain ⟨_, z, hz_ri, hb⟩ := mem_activeRegionIntrinsic_iff.mp (interior_subset hy_int)
    obtain ⟨hFace, -, -⟩ := mem_properFaces_iff.mp hF
    have hzP : z ∈ P := hFace.subset (intrinsicInterior_subset hz_ri)
    exact ⟨z, mem_normalBases_iff.mpr hb,
      ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hFace hzP).mpr hz_ri).symm⟩

/-- For a generic interior point `y ∈ interior P \ bifurcationSet P`, `normalCount P y` equals the
number of proper faces `F` whose active region contains `y`. -/
theorem normalCount_eq_ncard_active_properFaces
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P \ bifurcationSet P) :
    normalCount P y = {F ∈ properFaces P | y ∈ activeRegion P F}.ncard := by
  rw [normalCount_def]
  exact (bijOn_minimalFace_of_notMem_bifurcationSet hP hy.1 hy.2).ncard_eq

/-- For a generic interior point `y ∈ interior P \ bifurcationSet P`, `criticalCountOfIndex P y i`
equals the number of proper faces `F` of Morse index `i` whose active region contains `y`. -/
theorem criticalCountOfIndex_eq_ncard_active_properFaces
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P \ bifurcationSet P) (i : ℕ) :
    criticalCountOfIndex P y i =
      {F ∈ properFaces P | y ∈ activeRegion P F ∧ morseIndexOfFace n F = i}.ncard := by
  rw [criticalCountOfIndex_def]
  have hbij := bijOn_minimalFace_of_notMem_bifurcationSet hP hy.1 hy.2
  refine Set.BijOn.ncard_eq ⟨fun z hz ↦ ?_, hbij.injOn.mono fun _ h ↦
    (mem_criticalBasesOfIndex_iff.mp h).1, ?_⟩
  · obtain ⟨hzb, hidx⟩ := mem_criticalBasesOfIndex_iff.mp hz
    obtain ⟨hM, hyM⟩ := hbij.mapsTo hzb
    exact ⟨hM, hyM, hidx⟩
  · rintro F ⟨hF, hyF, hidx⟩
    obtain ⟨z, hzb, hzeq⟩ := hbij.surjOn ⟨hF, hyF⟩
    exact ⟨z, mem_criticalBasesOfIndex_iff.mpr ⟨hzb, hzeq.symm ▸ hidx⟩, hzeq⟩

private lemma eventually_mem_activeRegion_iff_of_notMem_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P F : Set E} {y : E}
    (hnot : y ∉ frontier (activeRegion P F)) :
    ∀ᶠ y' in 𝓝 y, (y' ∈ activeRegion P F ↔ y ∈ activeRegion P F) := by
  by_cases hy : y ∈ activeRegion P F
  · have hy_int : y ∈ interior (activeRegion P F) := by
      by_contra hni; exact hnot ⟨subset_closure hy, hni⟩
    filter_upwards [isOpen_interior.mem_nhds hy_int] with y' hy'
    exact iff_of_true (interior_subset hy') hy
  · have hy_ncl : y ∈ (closure (activeRegion P F))ᶜ := fun hcl ↦
      hnot ⟨hcl, fun hint ↦ hy (interior_subset hint)⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy_ncl] with y' hy'
    exact iff_of_false (fun h ↦ hy' (subset_closure h)) hy

/-- `normalCount P` is locally constant on the open generic region
`interior P \ bifurcationSet P`. -/
theorem isLocallyConstant_normalCount_generic
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) :
    IsLocallyConstant (fun y : ↑(interior P \ bifurcationSet P) ↦ normalCount P y.1) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  have hev_all : ∀ᶠ y' : EuclideanSpace ℝ (Fin n) in 𝓝 y.1,
      ∀ F ∈ properFaces P, (y' ∈ activeRegion P F ↔ y.1 ∈ activeRegion P F) :=
    (Filter.eventually_all_finite (finite_properFaces hP)).mpr fun F hF ↦
      eventually_mem_activeRegion_iff_of_notMem_frontier fun hfr ↦
        y.2.2 (mem_bifurcationSet_iff.mpr ⟨F, hF, hfr⟩)
  filter_upwards [continuous_subtype_val.continuousAt.eventually hev_all] with y' hy'
  rw [normalCount_eq_ncard_active_properFaces hP y'.2,
    normalCount_eq_ncard_active_properFaces hP y.2]
  congr 1; ext F
  exact and_congr_right (hy' F)

/-- For every Morse index `i`, `criticalCountOfIndex P · i` is locally constant on the open
generic region `interior P \ bifurcationSet P`. -/
theorem isLocallyConstant_criticalCountOfIndex_generic
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) (i : ℕ) :
    IsLocallyConstant
      (fun y : ↑(interior P \ bifurcationSet P) ↦ criticalCountOfIndex P y.1 i) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  have hev_all : ∀ᶠ y' : EuclideanSpace ℝ (Fin n) in 𝓝 y.1,
      ∀ F ∈ properFaces P, (y' ∈ activeRegion P F ↔ y.1 ∈ activeRegion P F) :=
    (Filter.eventually_all_finite (finite_properFaces hP)).mpr fun F hF ↦
      eventually_mem_activeRegion_iff_of_notMem_frontier fun hfr ↦
        y.2.2 (mem_bifurcationSet_iff.mpr ⟨F, hF, hfr⟩)
  filter_upwards [continuous_subtype_val.continuousAt.eventually hev_all] with y' hy'
  rw [criticalCountOfIndex_eq_ncard_active_properFaces hP y'.2 i,
    criticalCountOfIndex_eq_ncard_active_properFaces hP y.2 i]
  congr 1; ext F
  exact and_congr_right fun hF ↦ and_congr_left fun _ ↦ hy' F hF

/-- **Lebesgue nullity of the bifurcation set**: for any convex polytope `P` in
`EuclideanSpace ℝ (Fin n)`, `volume (bifurcationSet P) = 0`. -/
theorem measure_bifurcationSet_eq_zero
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) :
    volume (bifurcationSet P) = 0 := by
  rw [bifurcationSet_def, (measure_biUnion_null_iff (finite_properFaces hP).countable)]
  intro F hF
  obtain ⟨hFace, -, -⟩ := mem_properFaces_iff.mp hF
  have hconv : Convex ℝ (activeRegion P F) := by
    rw [activeRegion_eq_activeRegionHull_inter_interior]
    exact (convex_activeRegionHull (hFace.convex hP.convex)).inter hP.convex.interior
  exact hconv.addHaar_frontier volume

end EuclideanGenericityAndMeasure

end ActiveRegionTopology

section ActiveRegionGeometry3D

/-- **(a) Facet active region as a right-angled prism**: for a facet `F` of a convex polytope `P`
with nonempty interior and outward unit normal `u`, `activeRegion P F` is the intersection of
`{t • (-u) | t ≥ 0} + F` with `interior P`. -/
theorem activeRegion_of_isFacet {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {P F : Set V} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : Convex.IsFacet P F) {u : V} (hu_norm : ‖u‖ = 1)
    (hu_mem : u ∈ Convex.normalCone P F) :
    activeRegion P F = ({w : V | ∃ t : ℝ, 0 ≤ t ∧ w = t • (-u)} + F) ∩ interior P := by
  have hray := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hu_norm hu_mem).2
  have hcone : innerNormalCone P F = {w : V | ∃ t : ℝ, 0 ≤ t ∧ w = t • (-u)} := by
    ext w
    rw [innerNormalCone_def, Set.mem_neg, hray, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    refine ⟨fun ⟨t, ht, htw⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, htw⟩ ↦ ⟨t, ht, ?_⟩⟩
    · rw [smul_neg, ← htw, neg_neg]
    · rw [htw, smul_neg, neg_neg]
  rw [activeRegion_eq_innerNormalCone_add_inter, hcone]

/-- **Facet projection characterization**: for a facet `F` of a convex polytope `P` with nonempty
interior, `y ∈ activeRegion P F` if and only if `y ∈ interior P` and `projectsTo F y`. -/
theorem mem_activeRegion_of_isFacet_iff_projectsTo {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P F : Set V} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : Convex.IsFacet P F) {y : V} :
    y ∈ activeRegion P F ↔ y ∈ interior P ∧ projectsTo F y := by
  rw [mem_activeRegion_iff_faceOrthProj]
  refine ⟨fun ⟨hy, hproj, _⟩ ↦ ⟨hy, hproj⟩, fun ⟨hy, hproj⟩ ↦ ⟨hy, hproj, ?_⟩⟩
  rw [projectsTo_def] at hproj
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF
  obtain ⟨hsupp, hray⟩ :=
    hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hu_norm hu_mem
  have hspan_orth : ((vectorSpan ℝ F)ᗮ : Set V) = Submodule.span ℝ {u} := by
    rw [← hP.span_normalCone_eq_orthogonal_vectorSpan hF.isFace hF.nonempty, hray]
    congr 1
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨r, _, rfl⟩
      exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton u))
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact Submodule.subset_span ⟨1, zero_le_one, (one_smul ℝ u).symm⟩
  have horth_mem : y - faceOrthProj F y ∈ ((vectorSpan ℝ F)ᗮ : Set V) :=
    sub_faceOrthProj_mem_orthogonal_vectorSpan hF.nonempty y
  rw [hspan_orth, SetLike.mem_coe, Submodule.mem_span_singleton] at horth_mem
  obtain ⟨c, hc⟩ := horth_mem
  have hy_lt : ⟪y, u⟫ < ⟪faceOrthProj F y, u⟫ := by
    refine lt_of_le_of_ne ((hu_mem hproj).2 y (interior_subset hy)) fun heq ↦ hF.ne ?_
    have hyF : y ∈ F := by
      rw [hsupp]
      exact ⟨interior_subset hy, fun w hwP ↦ heq.symm ▸ (hu_mem hproj).2 w hwP⟩
    exact face_eq_of_mem_intrinsicInterior hF.isFace hyF (interior_subset_intrinsicInterior hy)
  have hc_neg : c < 0 := by
    have hinner : ⟪y - faceOrthProj F y, u⟫ = c := by
      rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    rw [inner_sub_left] at hinner
    linarith
  rw [innerNormalCone_def, Set.mem_neg, hray, Set.mem_ofPred_eq]
  refine ⟨-c, by linarith, ?_⟩
  rw [← hc]; module

private lemma dim_vectorSpan_three_of_nonempty_interior
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hPint : (interior P).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ P) = 3 := by
  obtain ⟨p, hp⟩ := hPint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have htop : vectorSpan ℝ P = ⊤ := by
    rw [eq_top_iff]; intro v _
    let t : ℝ := r / (2 * (‖v‖ + 1))
    have ht : 0 < t := div_pos hr (by positivity)
    have hmem : p + t • v ∈ P := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
      nlinarith [norm_nonneg v]
    have hsub : t • v ∈ vectorSpan ℝ P := by
      simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
    simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ P).smul_mem t⁻¹ hsub
  rw [htop, finrank_top, finrank_euclideanSpace_fin]

/-- Every edge `E` of a 3D convex polytope `P` with nonempty interior is the intersection of two
distinct facets `F₁, F₂` of `P`. -/
theorem exists_two_facets_of_isEdge {P E : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E) :
    ∃ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3)),
      Convex.IsFacet P F₁ ∧ Convex.IsFacet P F₂ ∧ F₁ ≠ F₂ ∧ E = F₁ ∩ F₂ := by
  classical
  have hdimP := dim_vectorSpan_three_of_nonempty_interior hPint
  obtain ⟨hEface, hEne, hEdim⟩ := Convex.isKFace_iff.mp (Convex.isEdge_iff.mp hE)
  have hEneP : E ≠ P := by
    rintro rfl
    rw [Convex.affineDim_def, hdimP] at hEdim; omega
  obtain ⟨F₁, hF₁, hEF₁⟩ := Convex.exists_isFacet_superset hP hEface hEne hEneP
  have hdimF₁ : Module.finrank ℝ (vectorSpan ℝ F₁) = 2 := by
    have := hF₁.finrank_vectorSpan; omega
  have hEF₁_ne : E ≠ F₁ := by
    intro h; rw [h, Convex.affineDim_def, hdimF₁] at hEdim; omega
  obtain ⟨u, c, hu_spec, hP_inter⟩ := hP.eq_iInter_facet_halfspace hPint
  obtain ⟨z₀, hz₀⟩ := hEne.intrinsicInterior (hEface.convex hP.convex)
  have hz₀E : z₀ ∈ E := intrinsicInterior_subset hz₀
  have hex_F₂ : ∃ F₂ : {F : Set (EuclideanSpace ℝ (Fin 3)) // Convex.IsFacet P F},
      F₂.1 ≠ F₁ ∧ ⟪z₀, u F₂⟫ = c F₂ := by
    by_contra hnone; push Not at hnone
    have hev : ∀ᶠ x in 𝓝 z₀,
        ∀ F ∈ {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F},
          F ≠ F₁ → ∀ (hF : Convex.IsFacet P F), ⟪x, u ⟨F, hF⟩⟫ < c ⟨F, hF⟩ :=
      (Filter.eventually_all_finite hP.finite_facets).mpr fun F hF ↦ by
        by_cases hne : F = F₁
        · exact Filter.Eventually.of_forall fun _ hne' ↦ False.elim (hne' hne)
        · have hle : ⟪z₀, u ⟨F, hF⟩⟫ ≤ c ⟨F, hF⟩ := by
            have hz₀P : z₀ ∈ P := hEface.subset hz₀E
            rw [hP_inter, mem_iInter] at hz₀P; exact hz₀P ⟨F, hF⟩
          have hlt : ⟪z₀, u ⟨F, hF⟩⟫ < c ⟨F, hF⟩ := lt_of_le_of_ne hle (hnone ⟨F, hF⟩ hne)
          filter_upwards [(continuous_id.inner continuous_const).continuousAt.eventually_lt
            continuousAt_const hlt] with x hx _ _
          exact hx
    have hz₀_riF₁ : z₀ ∈ intrinsicInterior ℝ F₁ := by
      rw [TauCeti.mem_intrinsicInterior_iff_eventually]
      refine ⟨subset_affineSpan ℝ F₁ (hEF₁ hz₀E), ?_⟩
      filter_upwards [hev] with x hx hxA
      have hconst_F₁ : ∀ w ∈ F₁, ⟪w, u ⟨F₁, hF₁⟩⟫ = c ⟨F₁, hF₁⟩ := (hu_spec ⟨F₁, hF₁⟩).2.2.2
      have haff_eq : ⟪x, u ⟨F₁, hF₁⟩⟫ = c ⟨F₁, hF₁⟩ := by
        let f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ := (innerSL ℝ (u ⟨F₁, hF₁⟩)).toAffineMap
        have hfx (w : EuclideanSpace ℝ (Fin 3)) : f w = ⟪w, u ⟨F₁, hF₁⟩⟫ := by
          change ⟪u ⟨F₁, hF₁⟩, w⟫ = ⟪w, u ⟨F₁, hF₁⟩⟫; exact real_inner_comm _ _
        rw [← hfx x]
        exact AffineMap.eqOn_affineSpan (f := f)
          (g := AffineMap.const ℝ _ (c ⟨F₁, hF₁⟩)) (fun w hw ↦ (hfx w).trans (hconst_F₁ w hw)) hxA
      have hxP : x ∈ P := by
        rw [hP_inter, mem_iInter]; intro ⟨F, hF⟩
        by_cases hFF₁ : F = F₁
        · subst hFF₁; exact haff_eq.le
        · exact (hx F hF hFF₁ hF).le
      have hsupp₁ : F₁ = Convex.supportFaceSet P (u ⟨F₁, hF₁⟩) := (hu_spec ⟨F₁, hF₁⟩).2.2.1
      rw [hsupp₁]
      refine ⟨hxP, fun y hyP ↦ ?_⟩
      rw [haff_eq]; rw [hP_inter, mem_iInter] at hyP; exact hyP ⟨F₁, hF₁⟩
    exact hEF₁_ne ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hF₁.isFace
      (hEface.subset hz₀E)).mpr hz₀_riF₁ |>.trans
      ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hEface
        (hEface.subset hz₀E)).mpr hz₀).symm).symm
  obtain ⟨⟨F₂, hF₂⟩, hne₂₁, hz₀_eq⟩ := hex_F₂
  have hz₀F₂ : z₀ ∈ F₂ := by
    have hsupp₂ : F₂ = Convex.supportFaceSet P (u ⟨F₂, hF₂⟩) := (hu_spec ⟨F₂, hF₂⟩).2.2.1
    rw [hsupp₂]
    refine ⟨hEface.subset hz₀E, fun y hyP ↦ ?_⟩
    rw [hz₀_eq]; rw [hP_inter, mem_iInter] at hyP; exact hyP ⟨F₂, hF₂⟩
  have hEF₂ : E ⊆ F₂ := by
    have hmin := (Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hEface
      (hEface.subset hz₀E)).mpr hz₀
    rw [hmin]; exact Convex.minimalFace_subset hF₂.isFace hz₀F₂
  refine ⟨F₁, F₂, hF₁, hF₂, Ne.symm hne₂₁, Subset.antisymm (subset_inter hEF₁ hEF₂) ?_⟩
  have hinter_face : Convex.IsFace F₁ (F₁ ∩ F₂) :=
    (hF₁.isFace.inter hF₂.isFace).mono hF₁.isFace.subset inter_subset_left
  have hinter_ne_F₁ : F₁ ∩ F₂ ≠ F₁ := fun heq ↦ hne₂₁ <| by
    have hsub : F₁ ⊆ F₂ := inter_eq_left.mp heq
    have hdimF₂ : Module.finrank ℝ (vectorSpan ℝ F₂) = 2 := by
      have := hF₂.finrank_vectorSpan; omega
    have hnot : ¬ Module.finrank ℝ (vectorSpan ℝ F₁) < Module.finrank ℝ (vectorSpan ℝ F₂) := by
      omega
    by_contra hne'
    exact hnot (finrank_vectorSpan_lt_of_face_ne (hF₂.isFace.convex hP.convex)
      (hF₁.isFace.mono hF₂.isFace.subset hsub) hF₁.nonempty (Ne.symm hne'))
  have hdim_lt := finrank_vectorSpan_lt_of_face_ne (hF₁.isFace.convex hP.convex)
    hinter_face (hEne.mono (subset_inter hEF₁ hEF₂)) hinter_ne_F₁
  have hE_face_inter : Convex.IsFace (F₁ ∩ F₂) E :=
    hEface.mono (inter_subset_left.trans hF₁.isFace.subset) (subset_inter hEF₁ hEF₂)
  by_contra hnsub
  have hEne_inter : E ≠ F₁ ∩ F₂ := fun h ↦ hnsub h.symm.subset
  have hdim_lt2 := finrank_vectorSpan_lt_of_face_ne
    ((hF₁.isFace.inter hF₂.isFace).convex hP.convex) hE_face_inter hEne hEne_inter
  rw [Convex.affineDim_def] at hEdim
  omega

/-- For an edge `E` of a 3D convex polytope `P` with nonempty interior shared by distinct facets
`F₁, F₂` with outward unit normals `u₁, u₂`, `innerNormalCone P E` is the pointed cone generated
by `-u₁` and `-u₂`. -/
theorem innerNormalCone_of_isEdge {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (hFne : F₁ ≠ F₂)
    (hEF₁ : E ⊆ F₁) (hEF₂ : E ⊆ F₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1) (hu₁_mem : u₁ ∈ Convex.normalCone P F₁)
    (hu₂_norm : ‖u₂‖ = 1) (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) :
    innerNormalCone P E = (PointedCone.hull ℝ {-u₁, -u₂} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hdimP := dim_vectorSpan_three_of_nonempty_interior hPint
  obtain ⟨hEface, hEne, hEdim⟩ := Convex.isKFace_iff.mp (Convex.isEdge_iff.mp hE)
  have ⟨z₀, hz₀E⟩ := hEne
  have hsupp₁ :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF₁ hu₁_norm hu₁_mem).1
  have hsupp₂ :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF₂ hu₂_norm hu₂_mem).1
  have hE_eq_inter : E = F₁ ∩ F₂ := by
    refine Subset.antisymm (subset_inter hEF₁ hEF₂) ?_
    have hinter_ne_F₁ : F₁ ∩ F₂ ≠ F₁ := fun heq ↦ hFne <| by
      have hsub : F₁ ⊆ F₂ := inter_eq_left.mp heq
      have h1 := hF₁.finrank_vectorSpan; have h2 := hF₂.finrank_vectorSpan
      by_contra hne'
      have hlt := finrank_vectorSpan_lt_of_face_ne (hF₂.isFace.convex hP.convex)
        (hF₁.isFace.mono hF₂.isFace.subset hsub) hF₁.nonempty hne'
      omega
    have hlt₁ := finrank_vectorSpan_lt_of_face_ne (hF₁.isFace.convex hP.convex)
      ((hF₁.isFace.inter hF₂.isFace).mono hF₁.isFace.subset inter_subset_left)
      (hEne.mono (subset_inter hEF₁ hEF₂)) hinter_ne_F₁
    by_contra hnsub
    have hlt₂ := finrank_vectorSpan_lt_of_face_ne
      ((hF₁.isFace.inter hF₂.isFace).convex hP.convex)
      (hEface.mono (inter_subset_left.trans hF₁.isFace.subset) (subset_inter hEF₁ hEF₂))
      hEne (fun h ↦ hnsub h.symm.subset)
    have h1 := hF₁.finrank_vectorSpan; rw [Convex.affineDim_def] at hEdim; omega
  have hex₁ : ∃ x₁ ∈ F₁, x₁ ∉ E := by
    by_contra hall; push Not at hall
    have hF₁E : F₁ = E := Subset.antisymm hall hEF₁
    have h1 := hF₁.finrank_vectorSpan
    rw [hF₁E, ← Convex.affineDim_def, hEdim, hdimP] at h1; omega
  have hex₂ : ∃ x₂ ∈ F₂, x₂ ∉ E := by
    by_contra hall; push Not at hall
    have hF₂E : F₂ = E := Subset.antisymm hall hEF₂
    have h2 := hF₂.finrank_vectorSpan
    rw [hF₂E, ← Convex.affineDim_def, hEdim, hdimP] at h2; omega
  obtain ⟨x₁, hx₁F₁, hx₁nE⟩ := hex₁
  obtain ⟨x₂, hx₂F₂, hx₂nE⟩ := hex₂
  have h11 : ⟪x₁ - z₀, u₁⟫ = 0 :=
    (Submodule.mem_orthogonal (vectorSpan ℝ F₁) u₁).mp
      (Convex.normalCone_subset_orthogonal_vectorSpan P F₁ hu₁_mem) _
      (vsub_mem_vectorSpan ℝ hx₁F₁ (hEF₁ hz₀E))
  have h22 : ⟪x₂ - z₀, u₂⟫ = 0 :=
    (Submodule.mem_orthogonal (vectorSpan ℝ F₂) u₂).mp
      (Convex.normalCone_subset_orthogonal_vectorSpan P F₂ hu₂_mem) _
      (vsub_mem_vectorSpan ℝ hx₂F₂ (hEF₂ hz₀E))
  have h12_lt : ⟪x₁ - z₀, u₂⟫ < 0 := by
    rw [inner_sub_left, sub_neg]
    refine lt_of_le_of_ne ((hu₂_mem (hEF₂ hz₀E)).2 x₁ (hF₁.isFace.subset hx₁F₁)) fun heq ↦
      hx₁nE ?_
    have hx₁F₂ : x₁ ∈ F₂ := by
      rw [hsupp₂]
      exact ⟨hF₁.isFace.subset hx₁F₁, fun y hyP ↦ heq.symm ▸ (hu₂_mem (hEF₂ hz₀E)).2 y hyP⟩
    rw [hE_eq_inter]; exact ⟨hx₁F₁, hx₁F₂⟩
  have h21_lt : ⟪x₂ - z₀, u₁⟫ < 0 := by
    rw [inner_sub_left, sub_neg]
    refine lt_of_le_of_ne ((hu₁_mem (hEF₁ hz₀E)).2 x₂ (hF₂.isFace.subset hx₂F₂)) fun heq ↦
      hx₂nE ?_
    have hx₂F₁ : x₂ ∈ F₁ := by
      rw [hsupp₁]
      exact ⟨hF₂.isFace.subset hx₂F₂, fun y hyP ↦ heq.symm ▸ (hu₁_mem (hEF₁ hz₀E)).2 y hyP⟩
    rw [hE_eq_inter]; exact ⟨hx₂F₁, hx₂F₂⟩
  have hu₁E : u₁ ∈ Convex.normalCone P E := Convex.normalCone_antitone P hEF₁ hu₁_mem
  have hu₂E : u₂ ∈ Convex.normalCone P E := Convex.normalCone_antitone P hEF₂ hu₂_mem
  have hW_dim : Module.finrank ℝ (vectorSpan ℝ E)ᗮ = 2 := by
    have hcomp := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ E)
    rw [finrank_euclideanSpace_fin, ← Convex.affineDim_def, hEdim] at hcomp; omega
  have hspan_W : Submodule.span ℝ {u₁, u₂} = (vectorSpan ℝ E)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro w (rfl | rfl)
      · exact Convex.normalCone_subset_orthogonal_vectorSpan P E hu₁E
      · exact Convex.normalCone_subset_orthogonal_vectorSpan P E hu₂E
    · rw [hW_dim]
      have hli : LinearIndependent ℝ ![u₁, u₂] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hsum : g 0 • u₁ + g 1 • u₂ = 0 := by
          simpa [Fin.sum_univ_two] using hg
        have ht1 := congrArg (fun v ↦ ⟪x₁ - z₀, v⟫) hsum
        simp only [inner_add_right, real_inner_smul_right, h11, mul_zero, zero_add,
          inner_zero_right] at ht1
        have hg1 : g 1 = 0 := (mul_eq_zero.mp ht1).resolve_right h12_lt.ne
        have ht2 := congrArg (fun v ↦ ⟪x₂ - z₀, v⟫) hsum
        simp only [inner_add_right, real_inner_smul_right, h22, mul_zero, add_zero,
          inner_zero_right] at ht2
        have hg0 : g 0 = 0 := (mul_eq_zero.mp ht2).resolve_right h21_lt.ne
        fin_cases i <;> assumption
      have hrange : Set.range ![u₁, u₂] = {u₁, u₂} := by
        ext w; simp [or_comm, eq_comm]
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  ext w
  rw [innerNormalCone_def, Set.mem_neg, SetLike.mem_coe, Submodule.mem_span_pair]
  constructor
  · intro hnw
    have hwW : -w ∈ (vectorSpan ℝ E)ᗮ := Convex.normalCone_subset_orthogonal_vectorSpan P E hnw
    rw [← hspan_W, Submodule.mem_span_pair] at hwW
    obtain ⟨a, b, hab⟩ := hwW
    have htest1 : ⟪x₁ - z₀, -w⟫ ≤ 0 := by
      have := (Convex.mem_normalCone_iff_forall hEface.subset).mp hnw z₀ hz₀E x₁
        (hF₁.isFace.subset hx₁F₁)
      rw [inner_sub_left]; linarith
    have htest2 : ⟪x₂ - z₀, -w⟫ ≤ 0 := by
      have := (Convex.mem_normalCone_iff_forall hEface.subset).mp hnw z₀ hz₀E x₂
        (hF₂.isFace.subset hx₂F₂)
      rw [inner_sub_left]; linarith
    rw [← hab, inner_add_right, real_inner_smul_right, real_inner_smul_right, h11, mul_zero,
      zero_add] at htest1
    rw [← hab, inner_add_right, real_inner_smul_right, real_inner_smul_right, h22, mul_zero,
      add_zero] at htest2
    have hb_nn : 0 ≤ b := nonneg_of_mul_nonpos_left htest1 h12_lt
    have ha_nn : 0 ≤ a := nonneg_of_mul_nonpos_left htest2 h21_lt
    refine ⟨⟨a, ha_nn⟩, ⟨b, hb_nn⟩, ?_⟩
    change a • (-u₁) + b • (-u₂) = w
    have hneg_eq : w = -(-w) := (neg_neg w).symm
    rw [hneg_eq, ← hab]
    module
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hw⟩
    change a • (-u₁) + b • (-u₂) = w at hw
    have hnw : -w = a • u₁ + b • u₂ := by rw [← hw]; module
    rw [hnw]
    exact Convex.add_mem_normalCone (Convex.smul_mem_normalCone ha hu₁E)
      (Convex.smul_mem_normalCone hb hu₂E)

/-- **(b) Edge active region as a wedge in $\mathbb{R}^3$**: for an edge `E` of a 3D convex
polytope `P` with nonempty interior shared by distinct facets `F₁, F₂` with outward unit normals
`u₁, u₂`, `y ∈ activeRegion P E` iff `y ∈ interior P`, `projectsTo E y`, and
`y - faceOrthProj E y ∈ PointedCone.hull ℝ {-u₁, -u₂}` (equivalently, a nonnegative linear
combination of `-u₁` and `-u₂`). -/
theorem mem_activeRegion_of_isEdge_iff {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (hFne : F₁ ≠ F₂)
    (hEF₁ : E ⊆ F₁) (hEF₂ : E ⊆ F₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1) (hu₁_mem : u₁ ∈ Convex.normalCone P F₁)
    (hu₂_norm : ‖u₂‖ = 1) (hu₂_mem : u₂ ∈ Convex.normalCone P F₂)
    {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ activeRegion P E ↔
      y ∈ interior P ∧ projectsTo E y ∧
        y - faceOrthProj E y ∈ PointedCone.hull ℝ {-u₁, -u₂} := by
  rw [mem_activeRegion_iff_faceOrthProj,
    innerNormalCone_of_isEdge hP hPint hE hF₁ hF₂ hFne hEF₁ hEF₂ hu₁_norm hu₁_mem hu₂_norm hu₂_mem,
    SetLike.mem_coe]

/-- Explicit nonnegative-combination form of `mem_activeRegion_of_isEdge_iff`. -/
theorem mem_activeRegion_of_isEdge_iff_nonneg_comb {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (hFne : F₁ ≠ F₂)
    (hEF₁ : E ⊆ F₁) (hEF₂ : E ⊆ F₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1) (hu₁_mem : u₁ ∈ Convex.normalCone P F₁)
    (hu₂_norm : ‖u₂‖ = 1) (hu₂_mem : u₂ ∈ Convex.normalCone P F₂)
    {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ activeRegion P E ↔
      y ∈ interior P ∧ projectsTo E y ∧
        ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), y - faceOrthProj E y = a • (-u₁) + b • (-u₂) := by
  rw [mem_activeRegion_of_isEdge_iff hP hPint hE hF₁ hF₂ hFne hEF₁ hEF₂ hu₁_norm hu₁_mem
    hu₂_norm hu₂_mem, Submodule.mem_span_pair]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a.1, a.2, b.1, b.2, h.symm⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩, h.symm⟩⟩

/-- **(c) Vertex active region**: for any vertex `v ∈ P.extremePoints ℝ` of a convex polytope `P`
with nonempty interior in a nontrivial inner product space, `{v}` is a proper face of `P` and
`activeRegion P {v} = activeRegionIntrinsic P {v} = (innerNormalCone P {v} + {v}) ∩ interior P`. -/
theorem activeRegion_of_mem_extremePoints {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {P : Set V} (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    {v : V} (hv : v ∈ P.extremePoints ℝ) :
    {v} ∈ properFaces P ∧
      activeRegion P {v} = (innerNormalCone P {v} + {v}) ∩ interior P ∧
      activeRegionIntrinsic P {v} = activeRegion P {v} := by
  have hvP : v ∈ P := extremePoints_subset hv
  have hmin : Convex.minimalFace P v = {v} := (Convex.minimalFace_eq_singleton_iff hP hvP).mpr hv
  have hFace : Convex.IsFace P {v} := hmin ▸ Convex.isFace_minimalFace hP hvP
  have hneP : ({v} : Set V) ≠ P := by
    intro heq
    obtain ⟨y, hy⟩ := hPint
    obtain ⟨w, hw⟩ := exists_ne y
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    let t : ℝ := r / (2 * (‖w - y‖ + 1))
    have ht : 0 < t := div_pos hr (by positivity)
    have hmem : y + t • (w - y) ∈ P := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖w - y‖ + 1))]
      nlinarith [norm_nonneg (w - y)]
    have hyv : y = v := mem_singleton_iff.mp (heq ▸ interior_subset hy)
    have hmv : y + t • (w - y) = v := mem_singleton_iff.mp (heq ▸ hmem)
    have hsub : t • (w - y) = 0 := by rw [← hyv] at hmv; exact add_eq_left.mp hmv
    exact hw (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left ht.ne'))
  refine ⟨mem_properFaces_iff.mpr ⟨hFace, singleton_nonempty v, hneP⟩,
    activeRegion_eq_innerNormalCone_add_inter P {v}, ?_⟩
  rw [activeRegionIntrinsic_eq_innerNormalCone_add_inter hFace hneP, intrinsicInterior_singleton,
    activeRegion_eq_innerNormalCone_add_inter]

end ActiveRegionGeometry3D

end Papers.arxiv_2406_01773
