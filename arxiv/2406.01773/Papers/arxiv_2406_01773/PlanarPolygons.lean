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

public import PaperLib.Geometry.Convex.Epigraph.Inradius
public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.SignedArea
public import Papers.arxiv_2406_01773.MorseInequalities

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2406_01773.ActiveRegionsAndBifurcations
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Planar Convex Polygons, Inscribed-Ball Tangency, and Triangles

Formalization of Subsection 3.1 (`ConcNormals.tex`, lines 358–392) and the inscribed-sphere
extreme-point tangency mechanism from Nasonov–Panina–Siersma, *Concurrent normals problem for
convex polytopes and Euclidean distance degree* (`arXiv:2406.01773v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_01773.planar_properFace_isFacet_or_singleton`,
  `Papers.arxiv_2406_01773.planar_criticalCountOfIndex_zero_eq`,
  `Papers.arxiv_2406_01773.planar_criticalCountOfIndex_one_eq`,
  `Papers.arxiv_2406_01773.planar_criticalCountOfIndex_zero_eq_one`,
  `Papers.arxiv_2406_01773.planar_normalCount_eq_two_mul`
- `Papers.arxiv_2406_01773.exists_inradius_extremePoint_tangent_facets`
- `Papers.arxiv_2406_01773.maxNormalCount_polygon_ge_six`,
  `Papers.arxiv_2406_01773.isPolytope_polygon_hull`,
  `Papers.arxiv_2406_01773.maxNormalCount_convexPolygon_ge_six`,
  `Papers.arxiv_2406_01773.ncard_properFaces_of_isSimplex_two`,
  `Papers.arxiv_2406_01773.maxNormalCount_triangle_eq_six`
- `Papers.arxiv_2406_01773.obtuseTriangle_six_and_four_witness`

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v1`),
Subsection 3.1:
- Lines 360–365: `planar_properFace_isFacet_or_singleton`, `planar_criticalCountOfIndex_zero_eq`,
  `planar_criticalCountOfIndex_one_eq`, `planar_criticalCountOfIndex_zero_eq_one`,
  `planar_normalCount_eq_two_mul`.
- Lines 371–381: `maxNormalCount_polygon_ge_six`, `maxNormalCount_convexPolygon_ge_six`,
  `ncard_properFaces_of_isSimplex_two`, `maxNormalCount_triangle_eq_six` (via
  `exists_inradius_extremePoint_tangent_facets`).
- Lines 384–391: `obtuseTriangle_six_and_four_witness`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology MeasureTheory PaperLib
open scoped Pointwise RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2406_01773

section PlanarCriticalPoints

private lemma dim_vectorSpan_eq_of_nonempty_interior {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hPint : (interior P).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ P) = n := by
  obtain ⟨p, hp⟩ := hPint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have htop : vectorSpan ℝ P = ⊤ := by
    rw [eq_top_iff]; intro v _
    let t : ℝ := r / (2 * (‖v‖ + 1))
    have ht : 0 < t := div_pos hr (by positivity)
    have hmem : p + t • v ∈ P := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
      nlinarith [norm_nonneg v]
    have hsub : t • v ∈ vectorSpan ℝ P := by
      simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
    simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ P).smul_mem t⁻¹ hsub
  rw [htop, finrank_top, finrank_euclideanSpace_fin]

private lemma finrank_vectorSpan_lt_of_properFace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P F : Set E} (hP : Convex.IsPolytope P)
    (hF : F ∈ properFaces P) :
    Module.finrank ℝ (vectorSpan ℝ F) < Module.finrank ℝ (vectorSpan ℝ P) := by
  obtain ⟨hFace, hFne, hFneP⟩ := mem_properFaces_iff.mp hF
  refine TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
    (hFace.convex hP.convex) hFne hFace.subset ?_
  rw [Set.disjoint_left]; intro z hzF hzP
  exact hFneP (face_eq_of_mem_intrinsicInterior hFace (intrinsicInterior_subset hzF) hzP)

private lemma mem_interior_activeRegion_of_isFacet_of_projectsToInterior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : Convex.IsFacet P F) {y : E} (hy : y ∈ interior P)
    (hproj : projectsToInterior F y) :
    y ∈ interior (activeRegion P F) := by
  have hF_prop : F ∈ properFaces P := mem_properFaces_iff.mpr ⟨hF.isFace, hF.nonempty, hF.ne⟩
  have hproj' : faceOrthProj F y ∈ intrinsicInterior ℝ F := (projectsToInterior_def F y).mp hproj
  rw [(interior_activeRegion_eq hP hF_prop).1]
  refine ⟨⟨y - faceOrthProj F y, ?_, faceOrthProj F y, hproj', sub_add_cancel y _⟩, hy⟩
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF
  obtain ⟨hsupp, hray⟩ :=
    hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hu_norm hu_mem
  have hnb := (facet_isNormalBase_faceOrthProj_iff hP hPint hF hy).mpr hproj
  have hcone := (isNormalBase_iff_mem_innerNormalCone_of_mem_intrinsicInterior
    hF.isFace hF.ne hy hproj').mp hnb.2
  have hnc_neg : faceOrthProj F y - y ∈ Convex.normalCone P F := by
    rw [innerNormalCone_def, Set.mem_neg, neg_sub] at hcone; exact hcone
  obtain ⟨r, hr, hreq⟩ : ∃ r : ℝ, 0 ≤ r ∧ faceOrthProj F y - y = r • u := by rwa [hray] at hnc_neg
  have hr_pos : 0 < r := lt_of_le_of_ne hr fun hr0 ↦
    ((isNormalBase_def P y (faceOrthProj F y)).mp hnb.2).2.1
      (sub_eq_zero.mp (by rw [hreq, ← hr0, zero_smul]))
  let φ : E ≃ᴬ[ℝ] E := (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv.toContinuousAffineEquiv
  have himg (T : Set E) : φ '' T = -T := by ext x; simp [φ]
  have hneg_ri : intrinsicInterior ℝ (innerNormalCone P F) =
      -intrinsicInterior ℝ (Convex.normalCone P F) := by
    rw [innerNormalCone_def, ← himg, ContinuousAffineEquiv.intrinsicInterior_image, himg]
  rw [hneg_ri, Set.mem_neg, neg_sub, hP.mem_intrinsicInterior_normalCone_iff hF.isFace hF.nonempty,
    hreq, Convex.supportFaceSet_smul_dir_of_pos P u hr_pos, hsupp]

/-- **Planar proper face dichotomy** (`ConcNormals.tex`, lines 360–361):
for a planar convex polytope `P ⊂ ℝ²` with nonempty interior, every proper face `F ∈ properFaces P`
is either a facet (1D edge, Morse index `0`) or a vertex singleton (0D vertex, Morse index `1`). -/
theorem planar_properFace_isFacet_or_singleton
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : F ∈ properFaces P) :
    (Convex.IsFacet P F ∧ morseIndexOfFace 2 F = 0) ∨
      (∃ v ∈ P.extremePoints ℝ, F = {v} ∧ morseIndexOfFace 2 F = 1) := by
  have hdimP := dim_vectorSpan_eq_of_nonempty_interior hPint
  have hdim_lt := finrank_vectorSpan_lt_of_properFace hP hF
  obtain ⟨hFace, hFne, _⟩ := mem_properFaces_iff.mp hF
  rcases eq_or_lt_of_le (by omega : Module.finrank ℝ (vectorSpan ℝ F) ≤ 1) with hdim1 | hdim0
  · exact Or.inl ⟨Convex.isFacet_iff_finrank_vectorSpan.mpr ⟨hFace, hFne, by omega⟩,
      by rw [morseIndexOfFace_def, hdim1]⟩
  · have hdim_zero : Module.finrank ℝ (vectorSpan ℝ F) = 0 := by omega
    have hsub : F.Subsingleton :=
      Convex.affineDim_eq_zero_iff_subsingleton.mp (by rw [Convex.affineDim_def, hdim_zero])
    obtain ⟨v, hvF⟩ := hFne
    have hFv : F = {v} := hsub.eq_singleton_of_mem hvF
    exact Or.inr ⟨v, exposedPoints_subset_extremePoints
      (mem_exposedPoints_iff_exposed_singleton.mpr (hFv ▸ hFace)),
      hFv, by rw [morseIndexOfFace_def, hdim_zero]⟩

private lemma isFacet_of_mem_properFaces_morseIndex_zero
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) {F : Set (EuclideanSpace ℝ (Fin 2))} :
    (F ∈ properFaces P ∧ morseIndexOfFace 2 F = 0) ↔ Convex.IsFacet P F := by
  have hdimP := dim_vectorSpan_eq_of_nonempty_interior hPint
  refine ⟨fun ⟨hF, hidx⟩ ↦ ?_, fun hF ↦ ?_⟩
  · rcases planar_properFace_isFacet_or_singleton hP hPint hF with ⟨hfac, _⟩ | ⟨_, _, _, h1⟩
    · exact hfac
    · omega
  · have := hF.finrank_vectorSpan
    exact ⟨mem_properFaces_iff.mpr ⟨hF.isFace, hF.nonempty, hF.ne⟩,
      by rw [morseIndexOfFace_def]; omega⟩

private lemma exists_extremePoint_of_mem_properFaces_morseIndex_one
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) {F : Set (EuclideanSpace ℝ (Fin 2))} :
    (F ∈ properFaces P ∧ morseIndexOfFace 2 F = 1) ↔
      ∃ v ∈ P.extremePoints ℝ, F = {v} := by
  refine ⟨fun ⟨hF, hidx⟩ ↦ ?_, ?_⟩
  · rcases planar_properFace_isFacet_or_singleton hP hPint hF with ⟨_, h0⟩ | ⟨v, hv, hFv, _⟩
    · omega
    · exact ⟨v, hv, hFv⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(activeRegion_of_mem_extremePoints hP hPint hv).1,
      by rw [morseIndexOfFace_def, vectorSpan_singleton, finrank_bot]⟩

/-- **Planar local-minimum edge characterization** (`ConcNormals.tex`, lines 361–364):
for a planar convex polytope `P ⊂ ℝ²` and a generic interior point
`y ∈ interior P \ bifurcationSet P`, the number `m₀` of local minima equals the number of edges
(facets) of `P` to which `y` projects orthogonally. -/
theorem planar_criticalCountOfIndex_zero_eq
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ interior P \ bifurcationSet P) :
    criticalCountOfIndex P y 0 =
      {F : Set (EuclideanSpace ℝ (Fin 2)) | Convex.IsFacet P F ∧ projectsTo F y}.ncard := by
  have hPint : (interior P).Nonempty := ⟨y, hy.1⟩
  rw [criticalCountOfIndex_eq_ncard_active_properFaces hP hy 0]
  congr 1; ext F; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨hF_prop, hyF, hidx⟩
    have hfac := (isFacet_of_mem_properFaces_morseIndex_zero hP hPint).mp ⟨hF_prop, hidx⟩
    exact ⟨hfac, ((mem_activeRegion_of_isFacet_iff_projectsTo hP hPint hfac).mp hyF).2⟩
  · rintro ⟨hfac, hproj⟩
    obtain ⟨hF_prop, hidx⟩ := (isFacet_of_mem_properFaces_morseIndex_zero hP hPint).mpr hfac
    exact ⟨hF_prop, (mem_activeRegion_of_isFacet_iff_projectsTo hP hPint hfac).mpr ⟨hy.1, hproj⟩,
      hidx⟩

/-- **Planar local-maximum vertex characterization** (`ConcNormals.tex`, lines 361–362):
for a planar convex polytope `P ⊂ ℝ²` and a generic interior point
`y ∈ interior P \ bifurcationSet P`, the number `m₁` of local maxima equals the number of
vertices `v ∈ P.extremePoints ℝ` whose active region contains `y`. -/
theorem planar_criticalCountOfIndex_one_eq
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ interior P \ bifurcationSet P) :
    criticalCountOfIndex P y 1 =
      {v ∈ P.extremePoints ℝ | y ∈ activeRegion P {v}}.ncard := by
  have hPint : (interior P).Nonempty := ⟨y, hy.1⟩
  rw [criticalCountOfIndex_eq_ncard_active_properFaces hP hy 1]
  have himg :
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ ({v} : Set (EuclideanSpace ℝ (Fin 2)))) ''
          {v ∈ P.extremePoints ℝ | y ∈ activeRegion P {v}} =
        {F ∈ properFaces P | y ∈ activeRegion P F ∧ morseIndexOfFace 2 F = 1} := by
    ext F; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨v, ⟨hv, hyv⟩, rfl⟩
      obtain ⟨hF_prop, hidx⟩ :=
        (exists_extremePoint_of_mem_properFaces_morseIndex_one hP hPint).mpr ⟨v, hv, rfl⟩
      exact ⟨hF_prop, hyv, hidx⟩
    · rintro ⟨hF_prop, hyF, hidx⟩
      obtain ⟨v, hv, rfl⟩ :=
        (exists_extremePoint_of_mem_properFaces_morseIndex_one hP hPint).mp ⟨hF_prop, hidx⟩
      exact ⟨v, ⟨hv, hyF⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Set.singleton_injective]

/-- **Planar minimum-maximum equality**: for any planar convex polytope `P ⊂ ℝ²` and generic
interior point `y ∈ interior P \ bifurcationSet P`, `criticalCountOfIndex P y 0 =
criticalCountOfIndex P y 1` (`m₀ = m₁`). -/
theorem planar_criticalCountOfIndex_zero_eq_one
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ interior P \ bifurcationSet P) :
    criticalCountOfIndex P y 0 = criticalCountOfIndex P y 1 := by
  have heuler := sum_neg_one_pow_mul_criticalCountOfIndex (by decide : 1 ≤ 2) hP hy
  rw [Finset.sum_range_succ, Finset.sum_range_one] at heuler
  simp only [pow_zero, pow_one, one_mul, neg_one_mul] at heuler; omega

/-- **Planar even normal count**: for any planar convex polytope `P ⊂ ℝ²` and generic interior
point `y ∈ interior P \ bifurcationSet P`, `normalCount P y = 2 * criticalCountOfIndex P y 0`. -/
theorem planar_normalCount_eq_two_mul
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ interior P \ bifurcationSet P) :
    normalCount P y = 2 * criticalCountOfIndex P y 0 := by
  have hsum := normalCount_eq_sum_criticalCountOfIndex (by decide : 1 ≤ 2) hP hy.1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have heq := planar_criticalCountOfIndex_zero_eq_one hP hy; omega

end PlanarCriticalPoints

section InradiusTangentFacets

/-- **Inscribed-ball extreme point tangency** (`ConcNormals.tex`, lines 378 and 445–448):
for every dimension `n ≥ 1` and convex polytope `P ⊂ ℝ^n` with nonempty interior, letting
`r := Convex.inradius (interior P)`, there exist `y₀ ∈ interior P` and a finset `J` of at least
`n + 1` distinct facets of `P` such that `Metric.closedBall y₀ r ⊆ P` and
`y₀ ∈ interior (activeRegion P F)` for every `F ∈ J`. -/
theorem exists_inradius_extremePoint_tangent_facets {n : ℕ} (hn : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) :
    ∃ (y₀ : EuclideanSpace ℝ (Fin n)) (J : Finset (Set (EuclideanSpace ℝ (Fin n)))),
      y₀ ∈ interior P ∧
        Metric.closedBall y₀ (Convex.inradius (interior P)) ⊆ P ∧
        n + 1 ≤ J.card ∧
        ∀ F ∈ J, Convex.IsFacet P F ∧ y₀ ∈ interior (activeRegion P F) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hNontriv : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let r : ℝ := Convex.inradius (interior P)
  have hbdd_int : Bornology.IsBounded (interior P) := hP.isCompact.isBounded.subset interior_subset
  have hr_pos : 0 < r := Convex.inradius_pos_of_isOpen isOpen_interior hPint hbdd_int
  obtain ⟨u, c, hu_spec, hP_inter⟩ := hP.eq_iInter_facet_halfspace hPint
  let Facet := {F : Set E // Convex.IsFacet P F}
  have hFacet_fin : Finite Facet := hP.finite_facets.to_subtype
  let _ : Fintype Facet := Fintype.ofFinite Facet
  let C_in : Set E := ⋂ F : Facet, {x : E | ⟪x, u F⟫ ≤ c F - r}
  have hC_in_iff (x : E) : x ∈ C_in ↔ Metric.closedBall x r ⊆ P := by
    refine ⟨fun hx z hz ↦ ?_, fun hball ↦ ?_⟩
    · rw [hP_inter, mem_iInter]; intro F
      have hxF : ⟪x, u F⟫ ≤ c F - r := mem_iInter.mp hx F
      have hzx : ⟪z - x, u F⟫ ≤ r := (real_inner_le_norm _ _).trans <| by
        simpa [(hu_spec F).1] using mul_le_mul_of_nonneg_right
          (mem_closedBall_iff_norm.mp hz) (norm_nonneg (u F))
      have hsplit : ⟪z, u F⟫ = ⟪x, u F⟫ + ⟪z - x, u F⟫ := by rw [← inner_add_left, add_sub_cancel]
      change ⟪z, u F⟫ ≤ c F; linarith
    · rw [mem_iInter]; intro F
      have hzP : x + r • u F ∈ P := hball <| by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr_pos.le, (hu_spec F).1, mul_one]
      have hle : ⟪x + r • u F, u F⟫ ≤ c F := by rw [hP_inter, mem_iInter] at hzP; exact hzP F
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, (hu_spec F).1,
        one_pow, mul_one] at hle
      change ⟪x, u F⟫ ≤ c F - r; linarith
  have hC_in_ne : C_in.Nonempty := by
    obtain ⟨x₁, _, hx₁_ball⟩ := Convex.exists_ball_subset_inradius isOpen_interior hPint hbdd_int
    refine ⟨x₁, (hC_in_iff x₁).mpr ?_⟩
    rw [← closure_ball x₁ hr_pos.ne']
    exact (closure_mono (hx₁_ball.trans interior_subset)).trans hP.isCompact.isClosed.closure_eq.le
  have hC_in_sub : C_in ⊆ P := fun x hx ↦ (hC_in_iff x).mp hx (Metric.mem_closedBall_self hr_pos.le)
  have hC_in_cpt : IsCompact C_in := hP.isCompact.of_isClosed_subset
    (isClosed_iInter fun _ ↦ isClosed_le (continuous_id.inner continuous_const) continuous_const)
    hC_in_sub
  obtain ⟨y₀, hy₀_ext⟩ := hC_in_cpt.extremePoints_nonempty hC_in_ne
  have hy₀_in : y₀ ∈ C_in := extremePoints_subset hy₀_ext
  have hy₀_ball : Metric.closedBall y₀ r ⊆ P := (hC_in_iff y₀).mp hy₀_in
  have hy₀_int : y₀ ∈ interior P := mem_interior.mpr
    ⟨Metric.ball y₀ r, Metric.ball_subset_closedBall.trans hy₀_ball,
      Metric.isOpen_ball, Metric.mem_ball_self hr_pos⟩
  let J : Finset Facet := Finset.univ.filter (fun F : Facet ↦ ⟪y₀, u F⟫ = c F - r)
  have hspan_top : Submodule.span ℝ (u '' (J : Set Facet)) = ⊤ := by
    by_contra hntop
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt Submodule.orthogonal_eq_bot_iff.mp hntop)
    have hv_orth : ∀ F ∈ J, ⟪v, u F⟫ = 0 := fun F hF ↦ by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ v).mp hv_mem (u F)
        (Submodule.subset_span ⟨F, Finset.mem_coe.mpr hF, rfl⟩)
    have hev_sign (s : ℝ) : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ),
        ∀ F ∈ Finset.univ \ J, ⟪y₀ + (s * δ) • v, u F⟫ < c F - r := by
      refine (Filter.eventually_all_finset _).mpr fun F hF ↦ ?_
      have hy₀_lt : ⟪y₀, u F⟫ < c F - r := lt_of_le_of_ne (mem_iInter.mp hy₀_in F) fun heq ↦
        (Finset.mem_sdiff.mp hF).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ F, heq⟩)
      have hcont : Continuous fun δ : ℝ ↦ ⟪y₀ + (s * δ) • v, u F⟫ :=
        (continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)).inner
          continuous_const
      exact (hcont.continuousAt (x := (0 : ℝ))).eventually_lt continuousAt_const
        (by simpa using hy₀_lt)
    obtain ⟨δ, hδ_pos, hδ_p, hδ_m⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (((hev_sign 1).and (hev_sign (-1))).filter_mono nhdsWithin_le_nhds)).exists
    replace hδ_pos : 0 < δ := mem_Ioi.mp hδ_pos
    have hpert (s : ℝ) (hnonJ : ∀ F ∈ Finset.univ \ J, ⟪y₀ + (s * δ) • v, u F⟫ < c F - r) :
        y₀ + (s * δ) • v ∈ C_in := by
      rw [mem_iInter]; intro F
      by_cases hFJ : F ∈ J
      · have hJeq : ⟪y₀, u F⟫ = c F - r := (Finset.mem_filter.mp hFJ).2
        change ⟪y₀ + (s * δ) • v, u F⟫ ≤ c F - r
        rw [inner_add_left, real_inner_smul_left, mul_assoc, hv_orth F hFJ, mul_zero, mul_zero,
          add_zero, hJeq]
      · exact (hnonJ F (Finset.mem_sdiff.mpr ⟨Finset.mem_univ F, hFJ⟩)).le
    have hmid : y₀ ∈ openSegment ℝ (y₀ + (1 * δ) • v) (y₀ + ((-1) * δ) • v) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have heq := hy₀_ext.2 (hpert 1 hδ_p) (hpert (-1) hδ_m) hmid
    exact hv_ne ((smul_eq_zero.mp (by simpa using sub_eq_zero.mpr heq)).resolve_left hδ_pos.ne')
  have hJ_ne : J.Nonempty := by
    by_contra hJ_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hJ_emp
    exact (bot_ne_top : (⊥ : Submodule ℝ E) ≠ ⊤) (by simpa [hJ_emp] using hspan_top.symm)
  have h0_hull : (0 : E) ∈ convexHull ℝ (u '' (J : Set Facet)) := by
    by_contra h0_not
    have hK_closed : IsClosed (convexHull ℝ (u '' (J : Set Facet))) := by
      rw [← Finset.coe_image]; exact ((J.image u).finite_toSet.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, _, hf_lt, hf_zero⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hK_closed h0_not
    let v : E := (InnerProductSpace.toDual ℝ E).symm f
    have hv_neg : ∀ F ∈ J, ⟪v, u F⟫ < 0 := fun F hF ↦ by
      have huK : u F ∈ convexHull ℝ (u '' (J : Set Facet)) :=
        subset_convexHull ℝ _ ⟨F, Finset.mem_coe.mpr hF, rfl⟩
      simpa [v, InnerProductSpace.toDual_symm_apply] using
        (hf_lt _ huK).trans (by simpa using hf_zero)
    have hev_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ F : Facet, ⟪y₀ + t • v, u F⟫ < c F - r := by
      refine Filter.eventually_all.mpr fun F ↦ ?_
      by_cases hFJ : F ∈ J
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
        have hJeq : ⟪y₀, u F⟫ = c F - r := (Finset.mem_filter.mp hFJ).2
        rw [inner_add_left, real_inner_smul_left, hJeq]
        linarith [mul_neg_of_pos_of_neg (mem_Ioi.mp ht) (hv_neg F hFJ)]
      · have hy₀_lt : ⟪y₀, u F⟫ < c F - r := lt_of_le_of_ne (mem_iInter.mp hy₀_in F) fun heq ↦
          hFJ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, heq⟩)
        have hcont : Continuous fun t : ℝ ↦ ⟪y₀ + t • v, u F⟫ :=
          (continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const
        exact ((hcont.continuousAt (x := (0 : ℝ))).eventually_lt continuousAt_const
          (by simpa using hy₀_lt)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht_lt⟩ := hev_t.exists
    let y' : E := y₀ + t • v
    have hev_δ : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∀ F : Facet, ⟪y', u F⟫ ≤ c F - (r + δ) :=
      Filter.eventually_all.mpr fun F ↦
        (((continuousAt_const.eventually_lt
          (continuous_const.sub (continuous_const.add continuous_id)).continuousAt
          (by simpa using ht_lt F)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mono
          fun _ h ↦ h.le)
    obtain ⟨δ, hδ_pos, hδ⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      hev_δ).exists
    replace hδ_pos : 0 < δ := mem_Ioi.mp hδ_pos
    have hball'_closed : Metric.closedBall y' (r + δ) ⊆ P := fun z hz ↦ by
      rw [hP_inter, mem_iInter]; intro F
      have hzx : ⟪z - y', u F⟫ ≤ r + δ := (real_inner_le_norm _ _).trans <| by
        simpa [(hu_spec F).1] using mul_le_mul_of_nonneg_right
          (mem_closedBall_iff_norm.mp hz) (norm_nonneg (u F))
      have hsplit : ⟪z, u F⟫ = ⟪y', u F⟫ + ⟪z - y', u F⟫ := by rw [← inner_add_left, add_sub_cancel]
      change ⟪z, u F⟫ ≤ c F; linarith [hδ F]
    have hball'_open : Metric.ball y' (r + δ) ⊆ interior P :=
      interior_maximal (Metric.ball_subset_closedBall.trans hball'_closed) Metric.isOpen_ball
    have hbddA : BddAbove {s : ℝ | 0 < s ∧ ∃ x ∈ interior P, Metric.ball x s ⊆ interior P} :=
      ⟨Metric.diam (interior P) / 2, fun s ⟨_, _, _, hssub⟩ ↦ by
        linarith [Convex.two_mul_le_diam_of_ball_subset hbdd_int hssub]⟩
    have hr_ge : r + δ ≤ r := le_csSup hbddA
      ⟨by positivity, y', hball'_open (Metric.mem_ball_self (by positivity)), hball'_open⟩
    linarith
  have hJ_card : n + 1 ≤ J.card := by
    let S : Finset E := J.image u
    rw [← Finset.coe_image] at hspan_top h0_hull
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp h0_hull
    have hex_v₀ : ∃ v₀ ∈ S, 0 < w v₀ := by
      by_contra hnone; push Not at hnone
      have hzero : ∑ v ∈ S, w v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ le_antisymm (hnone v hv) (hw_nn v hv)
      linarith
    obtain ⟨v₀, hv₀S, hwv₀_pos⟩ := hex_v₀
    have hv₀_span : v₀ ∈ Submodule.span ℝ ((S.erase v₀ : Finset E) : Set E) := by
      have h1 : (w v₀)⁻¹ • (w v₀ • v₀ + ∑ v ∈ S.erase v₀, w v • v) = 0 := by
        rw [Finset.add_sum_erase S (fun v ↦ w v • v) hv₀S, hw_eq, smul_zero]
      rw [smul_add, smul_smul, inv_mul_cancel₀ hwv₀_pos.ne', one_smul, Finset.smul_sum] at h1
      have h2 := eq_neg_of_add_eq_zero_left h1
      rw [← Finset.sum_neg_distrib] at h2
      suffices hmem : ∑ v ∈ S.erase v₀, -((w v₀)⁻¹ • (w v • v)) ∈
          Submodule.span ℝ ((S.erase v₀ : Finset E) : Set E) by
        rwa [← h2] at hmem
      exact Submodule.sum_mem _ fun v hv ↦ Submodule.neg_mem _
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span (Finset.mem_coe.mpr hv))))
    have hspan_le : Submodule.span ℝ (S : Set E) ≤
        Submodule.span ℝ ((S.erase v₀ : Finset E) : Set E) :=
      Submodule.span_le.mpr fun v hv ↦ if hvv₀ : v = v₀ then hvv₀ ▸ hv₀_span else
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvv₀, hv⟩))
    have hn_le : n ≤ (S.erase v₀).card := by
      calc n = Module.finrank ℝ (⊤ : Submodule ℝ E) := by
            rw [finrank_top, finrank_euclideanSpace_fin]
        _ = Module.finrank ℝ (Submodule.span ℝ (S : Set E)) := by rw [hspan_top]
        _ ≤ Module.finrank ℝ (Submodule.span ℝ ((S.erase v₀ : Finset E) : Set E)) :=
            Submodule.finrank_mono hspan_le
        _ ≤ (S.erase v₀).card := (finrank_span_le_card ((S.erase v₀ : Finset E) : Set E)).trans_eq
            (congrArg Finset.card (Finset.toFinset_coe (S.erase v₀)))
    have hScard : n + 1 ≤ S.card := by rw [Finset.card_erase_of_mem hv₀S] at hn_le; omega
    exact hScard.trans Finset.card_image_le
  have hmem_J : ∀ F ∈ J, y₀ ∈ interior (activeRegion P F.1) := by
    intro F hFJ
    let z : E := y₀ + r • u F
    have hJeq : ⟪y₀, u F⟫ = c F - r := (Finset.mem_filter.mp hFJ).2
    have hzP : z ∈ P := hy₀_ball <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr_pos.le, (hu_spec F).1, mul_one]
    have hz_inner_F : ⟪z, u F⟫ = c F := by
      dsimp [z]
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, (hu_spec F).1,
        one_pow, mul_one, hJeq]; ring
    have hzF : z ∈ F.1 := by
      rw [(hu_spec F).2.2.1, Convex.mem_supportFaceSet_iff]
      exact ⟨hzP, fun p hp ↦ by rw [hz_inner_F]; rw [hP_inter, mem_iInter] at hp; exact hp F⟩
    have hlt_other : ∀ G : Facet, G ≠ F → ⟪z, u G⟫ < c G := fun G hGF ↦ by
      have hu_ne : u F ≠ u G := fun heq ↦
        hGF (Subtype.ext (by rw [(hu_spec F).2.2.1, (hu_spec G).2.2.1, heq]))
      have hnorm_pos : 0 < ‖u F - u G‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne))
      have hinner_lt : ⟪u F, u G⟫ < 1 := by
        have hsq := norm_sub_sq_real (u F) (u G)
        rw [(hu_spec F).1, (hu_spec G).1] at hsq; linarith
      have hy₀G : ⟪y₀, u G⟫ ≤ c G - r := mem_iInter.mp hy₀_in G
      dsimp [z]; rw [inner_add_left, real_inner_smul_left]
      nlinarith [mul_lt_mul_of_pos_left hinner_lt hr_pos]
    have hz_ri : z ∈ intrinsicInterior ℝ F.1 := by
      rw [TauCeti.mem_intrinsicInterior_iff_eventually]
      refine ⟨subset_affineSpan ℝ F.1 hzF, ?_⟩
      have hev : ∀ᶠ x in 𝓝 z, ∀ G : Facet, G ≠ F → ⟪x, u G⟫ < c G :=
        Filter.eventually_all.mpr fun G ↦ if hGF : G = F then
          Filter.Eventually.of_forall fun _ hne ↦ absurd hGF hne
        else ((continuous_id.inner continuous_const).continuousAt.eventually_lt
          continuousAt_const (hlt_other G hGF)).mono fun _ hx _ ↦ hx
      filter_upwards [hev] with x hx hxA
      have haff_eq : ⟪x, u F⟫ = c F := by
        let φ : E →ᵃ[ℝ] ℝ := (innerSL ℝ (u F)).toAffineMap
        have hφx (w : E) : φ w = ⟪w, u F⟫ := by
          change ⟪u F, w⟫ = ⟪w, u F⟫; exact real_inner_comm _ _
        rw [← hφx x]
        exact AffineMap.eqOn_affineSpan (f := φ) (g := AffineMap.const ℝ E (c F))
          (fun w hw ↦ (hφx w).trans ((hu_spec F).2.2.2 w hw)) hxA
      have hxP : x ∈ P := by
        rw [hP_inter, mem_iInter]; intro G
        by_cases hGF : G = F
        · subst hGF; exact haff_eq.le
        · exact (hx G hGF).le
      rw [(hu_spec F).2.2.1, Convex.mem_supportFaceSet_iff]
      exact ⟨hxP, fun p hp ↦ by rw [haff_eq]; rw [hP_inter, mem_iInter] at hp; exact hp F⟩
    have hproj_eq : faceOrthProj F.1 y₀ = z := by
      refine faceOrthProj_eq_of_mem_affineSpan_of_orthogonal F.2.nonempty
        (subset_affineSpan ℝ F.1 hzF) ?_
      rw [show y₀ - z = (-r) • u F by dsimp [z]; module]
      exact (vectorSpan ℝ F.1)ᗮ.smul_mem (-r)
        (Convex.normalCone_subset_orthogonal_vectorSpan P F.1 (hu_spec F).2.1)
    exact mem_interior_activeRegion_of_isFacet_of_projectsToInterior hP hPint F.2 hy₀_int
      (by rw [projectsToInterior_def, hproj_eq]; exact hz_ri)
  refine ⟨y₀, J.image Subtype.val, hy₀_int, hy₀_ball, ?_, fun F hFJ ↦ ?_⟩
  · rwa [Finset.card_image_of_injective J Subtype.coe_injective]
  · obtain ⟨F', hF'J, rfl⟩ := Finset.mem_image.mp hFJ
    exact ⟨F'.2, hmem_J F' hF'J⟩

end InradiusTangentFacets

section PolygonsAndTriangles

/-- **Lower bound for planar convex polytopes** (`ConcNormals.tex`, Proposition lines 371–376 (1)):
every planar convex polytope `P ⊂ ℝ²` with nonempty interior satisfies `6 ≤ maxNormalCount P`. -/
theorem maxNormalCount_polygon_ge_six
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) :
    6 ≤ maxNormalCount P := by
  obtain ⟨y₀, J, _, _, hJ_card, hJ⟩ :=
    exists_inradius_extremePoint_tangent_facets (by decide : 1 ≤ 2) hP hPint
  let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋂ F ∈ J, interior (activeRegion P F)
  have hU_open : IsOpen U := isOpen_biInter_finset fun _ _ ↦ isOpen_interior
  have hU_ne : U.Nonempty := ⟨y₀, Set.mem_iInter₂.mpr fun F hF ↦ (hJ F hF).2⟩
  have hy'_ex : (U \ bifurcationSet P).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact (lt_of_lt_of_le (hU_open.measure_pos volume hU_ne)
      ((measure_mono hemp).trans (measure_bifurcationSet_eq_zero hP).le)).false
  obtain ⟨y', hy'U, hy'not⟩ := hy'_ex
  obtain ⟨F₀, hF₀J⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  have hy'_int : y' ∈ interior P :=
    (mem_activeRegion_iff.mp (interior_subset (Set.mem_iInter₂.mp hy'U F₀ hF₀J))).1
  have hy' : y' ∈ interior P \ bifurcationSet P := ⟨hy'_int, hy'not⟩
  have hsub : (J : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆
      {F : Set (EuclideanSpace ℝ (Fin 2)) | Convex.IsFacet P F ∧ projectsTo F y'} :=
    fun F hFJ ↦ ⟨(hJ F hFJ).1,
      ((mem_activeRegion_of_isFacet_iff_projectsTo hP hPint (hJ F hFJ).1).mp
        (interior_subset (Set.mem_iInter₂.mp hy'U F hFJ))).2⟩
  have hm0 : 3 ≤ criticalCountOfIndex P y' 0 := by
    rw [planar_criticalCountOfIndex_zero_eq hP hy']
    have hle := Set.ncard_le_ncard hsub (hP.finite_facets.subset fun _ h ↦ h.1)
    rw [Set.ncard_coe_finset] at hle; omega
  have hn6 : 6 ≤ normalCount P y' := by rw [planar_normalCount_eq_two_mul hP hy']; omega
  exact hn6.trans (le_maxNormalCount hP hy'_int)

/-- The convex hull `poly.hull ℝ` of any polygon `poly : Polygon E m` is a convex polytope
(`Convex.IsPolytope`). -/
theorem isPolytope_polygon_hull {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (poly : Polygon E m) :
    Convex.IsPolytope (poly.hull ℝ) := by
  classical
  rw [Polygon.hull_def, Polygon.vertexSet_def, ← Set.image_univ, ← Finset.coe_univ,
    ← Finset.coe_image]
  exact Convex.isPolytope_convexHull_finset (Finset.univ.image poly)

/-- **Polygon bridge for Proposition L371–376 (1)**: for any strictly positively convex polygon
`poly : Polygon (EuclideanSpace ℝ (Fin 2)) m`, `6 ≤ maxNormalCount (poly.hull ℝ)`. -/
theorem maxNormalCount_convexPolygon_ge_six {m : ℕ}
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m)
    (hpoly : poly.IsStrictlyPosConvex o) :
    6 ≤ maxNormalCount (poly.hull ℝ) :=
  maxNormalCount_polygon_ge_six (isPolytope_polygon_hull poly)
    ⟨_, hpoly.centroid_mem_interior_hull⟩

/-- Every planar simplex `P ⊂ ℝ²` (`Convex.IsSimplex P`) has exactly `6` nonempty proper faces
(`3` vertices and `3` edges). -/
theorem ncard_properFaces_of_isSimplex_two
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex.IsSimplex P) :
    (properFaces P).ncard = 6 := by
  classical
  obtain ⟨_, s, rfl⟩ := hP
  let d := Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))
  have hd : d = 2 := finrank_euclideanSpace_fin
  let faceOf : Finset (Fin (d + 1)) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun I ↦ convexHull ℝ (s.points '' (I : Set (Fin (d + 1))))
  have hmem_faceOf (I : Finset (Fin (d + 1))) (i : Fin (d + 1)) :
      s.points i ∈ faceOf I ↔ i ∈ I := by
    refine ⟨fun hiF ↦ ?_, fun hiI ↦ subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hiI, rfl⟩⟩
    have hF_face : Convex.IsFace s.closedSimplex (faceOf I) :=
      (Convex.isFace_closedSimplex_iff s).mpr ⟨(I : Set (Fin (d + 1))), rfl⟩
    have hi_ext_F : s.points i ∈ (faceOf I).extremePoints ℝ := by
      rw [hF_face.extremePoints_eq, Convex.extremePoints_closedSimplex s]
      exact ⟨Set.mem_range_self i, hiF⟩
    obtain ⟨j, hjI, hij⟩ := extremePoints_convexHull_subset hi_ext_F
    exact (s.independent.injective hij) ▸ Finset.mem_coe.mp hjI
  have hfaceOf_inj : Function.Injective faceOf := fun I₁ I₂ heq ↦ by
    ext i; rw [← hmem_faceOf I₁ i, ← hmem_faceOf I₂ i, heq]
  have hfaceOf_univ : faceOf Finset.univ = s.closedSimplex := by
    dsimp [faceOf]; rw [Finset.coe_univ, Set.image_univ, Affine.Simplex.closedSimplex_def]
  let idxSet : Finset (Finset (Fin (d + 1))) :=
    Finset.univ.filter (fun I : Finset (Fin (d + 1)) ↦ I.Nonempty ∧ I ≠ Finset.univ)
  have himg : faceOf '' (idxSet : Set (Finset (Fin (d + 1)))) = properFaces s.closedSimplex := by
    ext F
    simp only [Set.mem_image, Finset.mem_coe, idxSet, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_properFaces_iff]
    constructor
    · rintro ⟨I, ⟨⟨i, hiI⟩, hIuniv⟩, rfl⟩
      exact ⟨(Convex.isFace_closedSimplex_iff s).mpr ⟨_, rfl⟩,
        ⟨s.points i, (hmem_faceOf I i).mpr hiI⟩,
        fun heq ↦ hIuniv (hfaceOf_inj (heq.trans hfaceOf_univ.symm))⟩
    · rintro ⟨hF_face, ⟨x, hx⟩, hF_neP⟩
      obtain ⟨Iset, rfl⟩ := (Convex.isFace_closedSimplex_iff s).mp hF_face
      let I : Finset (Fin (d + 1)) := Finset.univ.filter (· ∈ Iset)
      have hIcoe : (I : Set (Fin (d + 1))) = Iset := by ext i; simp [I]
      refine ⟨I, ⟨?_, fun hIu ↦ hF_neP ?_⟩, by dsimp [faceOf]; rw [hIcoe]⟩
      · by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hIemp : Iset = ∅ := by rw [← hIcoe, hemp]; simp
        rw [hIemp, Set.image_empty, convexHull_empty] at hx; exact hx
      · rw [← hfaceOf_univ, ← hIu]; dsimp [faceOf]; rw [hIcoe]
  rw [← himg, Set.ncard_image_of_injective _ hfaceOf_inj, Set.ncard_coe_finset]
  have huniv_card : (Finset.univ : Finset (Finset (Fin (d + 1)))).card = 8 := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, hd]; norm_num
  have hne_eu : (∅ : Finset (Fin (d + 1))) ≠ Finset.univ := fun heq ↦
    Finset.notMem_empty (0 : Fin (d + 1)) (heq ▸ Finset.mem_univ _)
  have hfilt : idxSet = Finset.univ \ {∅, Finset.univ} := by
    ext I; simp [idxSet, Finset.nonempty_iff_ne_empty]
  rw [hfilt, Finset.card_sdiff, Finset.inter_univ, huniv_card, Finset.card_pair hne_eu]

/-- **Exact maximum normal count for triangles** (`ConcNormals.tex`, Proposition lines 371–376 (2)):
every triangle (2D simplex `P ⊂ ℝ²`) satisfies `maxNormalCount P = 6`. -/
theorem maxNormalCount_triangle_eq_six
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex.IsSimplex P) :
    maxNormalCount P = 6 := by
  have hge := maxNormalCount_polygon_ge_six (Convex.IsSimplex.isPolytope hP) hP.nonempty_interior
  have hle := (maxNormalCount_le_numProperFaces (Convex.IsSimplex.isPolytope hP)
    hP.nonempty_interior).trans_eq (ncard_properFaces_of_isSimplex_two hP)
  omega

end PolygonsAndTriangles

section ObtuseTriangleWitness

private noncomputable def obtuseV : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[4, 0], !₂[2, 1]]

private noncomputable def obtuseTri : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {!₂[0, 0], !₂[4, 0], !₂[2, 1]}

private lemma finrank_r2_succ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 = 3 := by
  rw [finrank_euclideanSpace_fin]

private lemma obtuseV_range : Set.range obtuseV = {!₂[0, 0], !₂[4, 0], !₂[2, 1]} := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, obtuseV]
  exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp,
    fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩

private lemma obtuseV_affInd : AffineIndependent ℝ obtuseV := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ obtuseV 0, Fintype.linearIndependent_iff]
  intro g hg ⟨k, hk⟩
  have hpair : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have h0 : g ⟨1, by decide⟩ • (obtuseV 1 - obtuseV 0) +
      g ⟨2, by decide⟩ • (obtuseV 2 - obtuseV 0) = 0 := by
    rw [hpair, Finset.sum_pair (by decide)] at hg; simpa [vsub_eq_sub] using hg
  have hx0 := congrArg (· (0 : Fin 2)) h0
  have hx1 := congrArg (· (1 : Fin 2)) h0
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
    obtuseV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx0 hx1
  have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
  have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
  fin_cases k
  · exact absurd rfl hk
  · exact hg1
  · exact hg2

private noncomputable def obtuseSimplex :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
  ⟨obtuseV ∘ Fin.cast finrank_r2_succ,
    obtuseV_affInd.comp_embedding (finCongr finrank_r2_succ).toEmbedding⟩

private lemma obtuseTri_eq_closedSimplex : obtuseTri = obtuseSimplex.closedSimplex := by
  rw [Affine.Simplex.closedSimplex_def, obtuseTri, ← obtuseV_range]
  congr 1; ext x; simp only [Set.mem_range, Function.comp_apply, obtuseSimplex]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast finrank_r2_succ.symm i, by simpa using hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨Fin.cast finrank_r2_succ i, hi⟩⟩

private lemma obtuseTri_isSimplex : Convex.IsSimplex obtuseTri :=
  ⟨inferInstance, obtuseSimplex, obtuseTri_eq_closedSimplex⟩

private noncomputable def obtuseW (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![(4 - x 0 - 2 * x 1) / 4, (x 0 - 2 * x 1) / 4, x 1]

private lemma obtuseW_sum (x : EuclideanSpace ℝ (Fin 2)) : ∑ i : Fin 3, obtuseW x i = 1 := by
  rw [Fin.sum_univ_three]; dsimp [obtuseW]; ring

private lemma sum_obtuseW_smul (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, obtuseW x i • obtuseV i = x := by
  rw [Fin.sum_univ_three]; ext k; fin_cases k <;> simp [obtuseW, obtuseV]; ring

private lemma mem_obtuseTri_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ obtuseTri ↔ 0 ≤ x 1 ∧ 0 ≤ x 0 - 2 * x 1 ∧ x 0 + 2 * x 1 ≤ 4 := by
  constructor
  · intro hx
    have hsub : obtuseTri ⊆ {z : EuclideanSpace ℝ (Fin 2) |
        0 ≤ z 1 ∧ 0 ≤ z 0 - 2 * z 1 ∧ z 0 + 2 * z 1 ≤ 4} := by
      refine convexHull_min ?_ ?_
      · rintro z (rfl | rfl | rfl) <;>
          simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
      · intro a ha b hb u v hu hv _
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    exact hsub hx
  · rintro ⟨h1, h2, h3⟩
    rw [obtuseTri, ← obtuseV_range, ← sum_obtuseW_smul x]
    exact (convex_convexHull ℝ (Set.range obtuseV)).sum_mem
      (fun i _ ↦ by fin_cases i <;> dsimp [obtuseW] <;> linarith) (obtuseW_sum x)
      fun i _ ↦ subset_convexHull ℝ _ (Set.mem_range_self i)

private lemma mem_obtuseTri_exists_weights {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ obtuseTri) :
    ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ x = ∑ i, w i • obtuseV i := by
  obtain ⟨h1, h2, h3⟩ := (mem_obtuseTri_iff x).mp hx
  exact ⟨obtuseW x, fun i ↦ by fin_cases i <;> dsimp [obtuseW] <;> linarith,
    obtuseW_sum x, (sum_obtuseW_smul x).symm⟩

private lemma mem_interior_obtuseTri_of_lt {x : EuclideanSpace ℝ (Fin 2)}
    (h1 : 0 < x 1) (h2 : 0 < x 0 - 2 * x 1) (h3 : x 0 + 2 * x 1 < 4) :
    x ∈ interior obtuseTri := by
  have hc0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  refine interior_maximal ?_
    ((isOpen_lt continuous_const hc1).inter
      ((isOpen_lt continuous_const (hc0.sub (continuous_const.mul hc1))).inter
        (isOpen_lt (hc0.add (continuous_const.mul hc1)) continuous_const)))
    ⟨h1, h2, h3⟩
  exact fun z ⟨hz1, hz2, hz3⟩ ↦ (mem_obtuseTri_iff z).mpr ⟨hz1.le, hz2.le, hz3.le⟩

private lemma mem_intrinsicInterior_segment_of_Ioo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : E} (hab : a ≠ b) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - t) • a + t • b ∈ intrinsicInterior ℝ (convexHull ℝ {a, b}) := by
  let p : E := (1 - t) • a + t • b
  have hp_eq : p = a + t • (b - a) := by dsimp [p]; module
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ _ ?_, ?_⟩
  · rw [convexHull_pair]
    exact ⟨1 - t, t, (sub_pos.mpr ht.2).le, ht.1.le, sub_add_cancel 1 t, rfl⟩
  have hnorm_pos : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
  let s : E → ℝ := fun x ↦ ⟪x - a, b - a⟫ / ‖b - a‖ ^ 2
  have hs_cont : Continuous s :=
    ((continuous_id.sub continuous_const).inner continuous_const).div_const _
  have hsp : s p = t := by
    dsimp [s]
    rw [hp_eq, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ hnorm_pos.ne']
  filter_upwards [hs_cont.continuousAt.eventually (isOpen_Ioo.mem_nhds (hsp ▸ ht))] with x hx hxA
  have hx_vspan : x - a ∈ vectorSpan ℝ ({a, b} : Set E) := by
    rw [affineSpan_convexHull] at hxA; rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hxA (subset_affineSpan ℝ _ (by simp))
  rw [vectorSpan_pair_rev, Submodule.mem_span_singleton] at hx_vspan
  obtain ⟨r, hr⟩ := hx_vspan
  have hreq : r = s x := by
    have hi : ⟪x - a, b - a⟫ = r * ‖b - a‖ ^ 2 := by
      rw [← hr, vsub_eq_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp [s]; rw [hi, mul_div_cancel_right₀ _ hnorm_pos.ne']
  have hx_seg : x = (1 - s x) • a + s x • b := by
    have hsub : x - a = s x • (b - a) := by rw [← hreq, ← hr, vsub_eq_sub]
    calc x = a + (x - a) := by abel
      _ = a + s x • (b - a) := by rw [hsub]
      _ = (1 - s x) • a + s x • b := by module
  rw [convexHull_pair, hx_seg]
  exact ⟨1 - s x, s x, (sub_pos.mpr hx.2).le, hx.1.le, sub_add_cancel 1 (s x), rfl⟩

private lemma inner2 (a b : EuclideanSpace ℝ (Fin 2)) :
    ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]; ring

private lemma seg_ne_of_not_on_line {a b c : EuclideanSpace ℝ (Fin 2)} (c₀ c₁ d : ℝ)
    (ha : c₀ * a 0 + c₁ * a 1 = d) (hb : c₀ * b 0 + c₁ * b 1 = d)
    (hc : c₀ * c 0 + c₁ * c 1 ≠ d) (u : EuclideanSpace ℝ (Fin 2)) :
    convexHull ℝ {a, b} ≠ convexHull ℝ {u, c} := fun heq ↦ by
  have hsub : convexHull ℝ {a, b} ⊆
      {z : EuclideanSpace ℝ (Fin 2) | c₀ * z 0 + c₁ * z 1 = d} := by
    refine convexHull_min (by rintro z (rfl | rfl) <;> assumption) fun x hx y hy s t _ _ hst ↦ ?_
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    linear_combination s * hx + t * hy + d * hst
  exact hc (hsub (heq ▸ subset_convexHull ℝ _ (by simp)))

private lemma finset_fin3_cases (I : Finset (Fin 3)) (h1 : I.Nonempty) (h2 : I ≠ Finset.univ) :
    I = {0, 1} ∨ I = {0, 2} ∨ I = {1, 2} ∨ I = {0} ∨ I = {1} ∨ I = {2} := by
  revert I h1 h2; decide

private lemma obtuse_isFace_pair (i j : Fin 3) :
    Convex.IsFace obtuseTri (convexHull ℝ {obtuseV i, obtuseV j}) := by
  rw [obtuseTri_eq_closedSimplex, Convex.isFace_closedSimplex_iff]
  refine ⟨{Fin.cast finrank_r2_succ.symm i, Fin.cast finrank_r2_succ.symm j}, ?_⟩
  congr 1; ext x; simp [obtuseSimplex]

private lemma obtuse_isFacet_of_pair {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hface : Convex.IsFace obtuseTri (convexHull ℝ {a, b})) :
    Convex.IsFacet obtuseTri (convexHull ℝ {a, b}) := by
  have hdimT := dim_vectorSpan_eq_of_nonempty_interior obtuseTri_isSimplex.nonempty_interior
  rw [Convex.isFacet_iff_finrank_vectorSpan, hdimT]
  have hspan : vectorSpan ℝ (convexHull ℝ {a, b}) = Submodule.span ℝ {b - a} := by
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair_rev]
    rfl
  exact ⟨hface, ⟨a, subset_convexHull ℝ _ (by simp)⟩,
    by rw [hspan, finrank_span_singleton (sub_ne_zero.mpr hab.symm)]⟩

private lemma obtuse_supportFaceSet_eq_singleton (i : Fin 3) {d : EuclideanSpace ℝ (Fin 2)}
    (hlt : ∀ j : Fin 3, j ≠ i → ⟪obtuseV j, d⟫ < ⟪obtuseV i, d⟫) :
    Convex.supportFaceSet obtuseTri d = {obtuseV i} := by
  have hv_mem : ∀ j : Fin 3, obtuseV j ∈ obtuseTri := fun j ↦
    subset_convexHull ℝ _ (obtuseV_range ▸ Set.mem_range_self j)
  ext x; rw [Convex.mem_supportFaceSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxT, hm⟩ ↦ ?_, ?_⟩
  · obtain ⟨w, hw_nn, hw_sum, hx_eq⟩ := mem_obtuseTri_exists_weights hxT
    have hge : ⟪obtuseV i, d⟫ ≤ ⟪x, d⟫ := hm (obtuseV i) (hv_mem i)
    have hinner : ⟪x, d⟫ = ∑ j : Fin 3, w j * ⟪obtuseV j, d⟫ := by
      rw [hx_eq, sum_inner]; exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _
    have hsum_nn : ∀ j : Fin 3, 0 ≤ w j * (⟪obtuseV i, d⟫ - ⟪obtuseV j, d⟫) := fun j ↦
      if hji : j = i then by subst hji; simp else mul_nonneg (hw_nn j) (sub_pos.mpr (hlt j hji)).le
    have hcalc : ∑ j : Fin 3, w j * (⟪obtuseV i, d⟫ - ⟪obtuseV j, d⟫) =
        ⟪obtuseV i, d⟫ - ⟪x, d⟫ := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, hinner]
    have hsum_zero : ∑ j : Fin 3, w j * (⟪obtuseV i, d⟫ - ⟪obtuseV j, d⟫) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun j _ ↦ hsum_nn j)
    have hw_zero : ∀ j : Fin 3, j ≠ i → w j = 0 := fun j hji ↦
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hsum_nn k)).mp hsum_zero
        j (Finset.mem_univ j))).resolve_right (sub_ne_zero.mpr (hlt j hji).ne')
    have hwi : w i = 1 := by
      rw [← hw_sum]; symm
      exact Finset.sum_eq_single i (fun j _ hji ↦ hw_zero j hji)
        fun hi ↦ absurd (Finset.mem_univ i) hi
    rw [hx_eq]
    exact (Finset.sum_eq_single i (fun j _ hji ↦ by rw [hw_zero j hji, zero_smul])
      fun hi ↦ absurd (Finset.mem_univ i) hi).trans (by rw [hwi, one_smul])
  · rintro rfl
    refine ⟨hv_mem i, fun p hp ↦ ?_⟩
    obtain ⟨w, hw_nn, hw_sum, hp_eq⟩ := mem_obtuseTri_exists_weights hp
    have hle : ∀ j : Fin 3, ⟪obtuseV j, d⟫ ≤ ⟪obtuseV i, d⟫ := fun j ↦
      if hji : j = i then hji ▸ le_rfl else (hlt j hji).le
    calc ⟪p, d⟫ = ∑ j : Fin 3, w j * ⟪obtuseV j, d⟫ := by
          rw [hp_eq, sum_inner]; exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _
      _ ≤ ∑ j : Fin 3, w j * ⟪obtuseV i, d⟫ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hw_nn j)
      _ = ⟪obtuseV i, d⟫ := by rw [← Finset.sum_mul, hw_sum, one_mul]

private lemma obtuse_mem_interior_activeRegion_vertex (i : Fin 3) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ interior obtuseTri)
    (hlt : ∀ j : Fin 3, j ≠ i → ⟪obtuseV j, obtuseV i - y⟫ < ⟪obtuseV i, obtuseV i - y⟫) :
    y ∈ interior (activeRegion obtuseTri {obtuseV i}) := by
  have hpoly := Convex.IsSimplex.isPolytope obtuseTri_isSimplex
  have hPint := obtuseTri_isSimplex.nonempty_interior
  have hv : obtuseV i ∈ obtuseTri.extremePoints ℝ := by
    rw [obtuseTri_eq_closedSimplex, Convex.extremePoints_closedSimplex]
    exact ⟨Fin.cast finrank_r2_succ.symm i, by simp [obtuseSimplex]⟩
  have hF_prop : ({obtuseV i} : Set (EuclideanSpace ℝ (Fin 2))) ∈ properFaces obtuseTri :=
    (activeRegion_of_mem_extremePoints hpoly hPint hv).1
  have hFace : Convex.IsFace obtuseTri ({obtuseV i} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (mem_properFaces_iff.mp hF_prop).1
  rw [(interior_activeRegion_eq hpoly hF_prop).1]
  refine ⟨⟨y - obtuseV i, ?_, obtuseV i, by simp, sub_add_cancel y _⟩, hy⟩
  let φ : EuclideanSpace ℝ (Fin 2) ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv.toContinuousAffineEquiv
  have himg (T : Set (EuclideanSpace ℝ (Fin 2))) : φ '' T = -T := by ext x; simp [φ]
  rw [innerNormalCone_def, ← himg, ContinuousAffineEquiv.intrinsicInterior_image, himg,
    Set.mem_neg, neg_sub, hpoly.mem_intrinsicInterior_normalCone_iff hFace (singleton_nonempty _)]
  exact (obtuse_supportFaceSet_eq_singleton i hlt).symm

private lemma obtuse_mem_interior_activeRegion_edge {a b y p : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hface : Convex.IsFace obtuseTri (convexHull ℝ {a, b}))
    (hy : y ∈ interior obtuseTri) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p = (1 - t) • a + t • b) (horth : ⟪y - p, b - a⟫ = 0) :
    y ∈ interior (activeRegion obtuseTri (convexHull ℝ {a, b})) := by
  let E := convexHull ℝ {a, b}
  have hfac := obtuse_isFacet_of_pair hab hface
  have hspan : vectorSpan ℝ E = Submodule.span ℝ {b - a} := by
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair_rev]
    rfl
  have hp_mem : p ∈ E := by
    dsimp [E]; rw [hp, convexHull_pair]
    exact ⟨1 - t, t, (sub_pos.mpr ht.2).le, ht.1.le, sub_add_cancel 1 t, rfl⟩
  have hproj : faceOrthProj E y = p := by
    refine faceOrthProj_eq_of_mem_affineSpan_of_orthogonal ⟨p, hp_mem⟩
      (subset_affineSpan ℝ E hp_mem) ?_
    rw [hspan, Submodule.mem_orthogonal_singleton_iff_inner_left]; exact horth
  exact mem_interior_activeRegion_of_isFacet_of_projectsToInterior
    (Convex.IsSimplex.isPolytope obtuseTri_isSimplex) obtuseTri_isSimplex.nonempty_interior hfac hy
    (by rw [projectsToInterior_def, hproj, hp]; exact mem_intrinsicInterior_segment_of_Ioo hab ht)

private lemma obtuse_properFaces_mem {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : F ∈ properFaces obtuseTri) :
    F = convexHull ℝ {obtuseV 0, obtuseV 1} ∨ F = convexHull ℝ {obtuseV 0, obtuseV 2} ∨
      F = convexHull ℝ {obtuseV 1, obtuseV 2} ∨
      F = {obtuseV 0} ∨ F = {obtuseV 1} ∨ F = {obtuseV 2} := by
  classical
  obtain ⟨hFace, ⟨x, hx⟩, hFneT⟩ := mem_properFaces_iff.mp hF
  rw [obtuseTri_eq_closedSimplex, Convex.isFace_closedSimplex_iff] at hFace
  obtain ⟨Iset, rfl⟩ := hFace
  let I : Finset (Fin 3) := Finset.univ.filter fun j ↦ Fin.cast finrank_r2_succ.symm j ∈ Iset
  have himg : obtuseSimplex.points '' Iset = obtuseV '' (I : Set (Fin 3)) := by
    ext z; refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.cast finrank_r2_succ i, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using hi⟩), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Fin.cast finrank_r2_succ.symm j, (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2,
        by simp [obtuseSimplex]⟩
  rw [himg] at hx hFneT ⊢
  have hIne : I.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, Set.image_empty, convexHull_empty] at hx; exact hx
  have hIuniv : I ≠ Finset.univ := fun hu ↦ hFneT <| by
    rw [hu, Finset.coe_univ, Set.image_univ, obtuseV_range, obtuseTri]
  rcases finset_fin3_cases I hIne hIuniv with hI | hI | hI | hI | hI | hI
  · left; rw [hI]; simp [Set.image_insert_eq, Set.image_singleton]
  · right; left; rw [hI]; simp [Set.image_insert_eq, Set.image_singleton]
  · right; right; left; rw [hI]; simp [Set.image_insert_eq, Set.image_singleton]
  · right; right; right; left; rw [hI]; simp
  · right; right; right; right; left; rw [hI]; simp
  · right; right; right; right; right; rw [hI]; simp

/-- **Obtuse triangle witness (`fig:Normals-obtuse`, `ConcNormals.tex`, lines 384–391)**:
for the explicit obtuse triangle `T = conv {(0, 0), (4, 0), (2, 1)}` in `ℝ²`,
- `y₁ = (2, 1/4)` lies in `interior T \ bifurcationSet T` (`m₀ = 3`, `m₁ = 3`, `n = 6`);
- `y₂ = (1, 1/4)` lies in `interior T \ bifurcationSet T` (`m₀ = 2`, `m₁ = 2`, `n = 4`). -/
theorem obtuseTriangle_six_and_four_witness :
    let T : Set (EuclideanSpace ℝ (Fin 2)) :=
      convexHull ℝ {!₂[0, 0], !₂[4, 0], !₂[2, 1]}
    let y₁ : EuclideanSpace ℝ (Fin 2) := !₂[2, 1 / 4]
    let y₂ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1 / 4]
    Convex.IsPolytope T ∧ Convex.IsSimplex T ∧
      y₁ ∈ interior T \ bifurcationSet T ∧
        criticalCountOfIndex T y₁ 0 = 3 ∧
        criticalCountOfIndex T y₁ 1 = 3 ∧
        normalCount T y₁ = 6 ∧
      y₂ ∈ interior T \ bifurcationSet T ∧
        criticalCountOfIndex T y₂ 0 = 2 ∧
        criticalCountOfIndex T y₂ 1 = 2 ∧
        normalCount T y₂ = 4 := by
  classical
  change Convex.IsPolytope obtuseTri ∧ Convex.IsSimplex obtuseTri ∧ _
  let v₀ : EuclideanSpace ℝ (Fin 2) := obtuseV 0
  let v₁ : EuclideanSpace ℝ (Fin 2) := obtuseV 1
  let v₂ : EuclideanSpace ℝ (Fin 2) := obtuseV 2
  let E₀ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {v₀, v₁}
  let E₁ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {v₀, v₂}
  let E₂ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {v₁, v₂}
  let y₁ : EuclideanSpace ℝ (Fin 2) := !₂[2, 1 / 4]
  let y₂ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1 / 4]
  have hpoly := Convex.IsSimplex.isPolytope obtuseTri_isSimplex
  have hPint := obtuseTri_isSimplex.nonempty_interior
  have hv1_mem : v₁ ∈ obtuseTri := subset_convexHull ℝ _ (by simp [v₁, obtuseV])
  have hv2_mem : v₂ ∈ obtuseTri := subset_convexHull ℝ _ (by simp [v₂, obtuseV])
  have h01 : v₀ ≠ v₁ := fun h ↦ by
    have := congrArg (· (0 : Fin 2)) h; simp [v₀, v₁, obtuseV] at this
  have h02 : v₀ ≠ v₂ := fun h ↦ by
    have := congrArg (· (1 : Fin 2)) h; simp [v₀, v₂, obtuseV] at this
  have h12 : v₁ ≠ v₂ := fun h ↦ by
    have := congrArg (· (1 : Fin 2)) h; simp [v₁, v₂, obtuseV] at this
  have hE0_face : Convex.IsFace obtuseTri E₀ := obtuse_isFace_pair 0 1
  have hE1_face : Convex.IsFace obtuseTri E₁ := obtuse_isFace_pair 0 2
  have hE2_face : Convex.IsFace obtuseTri E₂ := obtuse_isFace_pair 1 2
  have hE0_fac := obtuse_isFacet_of_pair h01 hE0_face
  have hE1_fac := obtuse_isFacet_of_pair h02 hE1_face
  have hE2_fac := obtuse_isFacet_of_pair h12 hE2_face
  have hE0_ne_E1 : E₀ ≠ E₁ := seg_ne_of_not_on_line 0 1 0
    (by simp [v₀, obtuseV]) (by simp [v₁, obtuseV]) (by simp [v₂, obtuseV]) v₀
  have hE0_ne_E2 : E₀ ≠ E₂ := seg_ne_of_not_on_line 0 1 0
    (by simp [v₀, obtuseV]) (by simp [v₁, obtuseV]) (by simp [v₂, obtuseV]) v₁
  have hE1_ne_E2 : E₁ ≠ E₂ := by
    dsimp [E₁, E₂]; rw [Set.pair_comm v₁ v₂]
    exact seg_ne_of_not_on_line 1 (-2) 0 (by simp [v₀, obtuseV]) (by simp [v₂, obtuseV])
      (by dsimp [v₁, obtuseV]; norm_num) v₂
  have hidx_v (v : EuclideanSpace ℝ (Fin 2)) : morseIndexOfFace 2 {v} = 1 := by
    rw [morseIndexOfFace_def, vectorSpan_singleton, finrank_bot]
  have hmem0 (E : Set (EuclideanSpace ℝ (Fin 2))) (hE : Convex.IsFacet obtuseTri E) :
      E ∈ properFaces obtuseTri ∧ morseIndexOfFace 2 E = 0 :=
    (isFacet_of_mem_properFaces_morseIndex_zero hpoly hPint).mpr hE
  have hy1_int : y₁ ∈ interior obtuseTri := mem_interior_obtuseTri_of_lt
    (by simp [y₁]) (by simp [y₁]; norm_num) (by simp [y₁]; norm_num)
  have hy2_int : y₂ ∈ interior obtuseTri := mem_interior_obtuseTri_of_lt
    (by simp [y₂]) (by simp [y₂]; norm_num) (by simp [y₂]; norm_num)
  have hy1_E0 : y₁ ∈ interior (activeRegion obtuseTri E₀) :=
    obtuse_mem_interior_activeRegion_edge h01 hE0_face hy1_int (p := !₂[2, 0]) (t := 1 / 2)
      (by norm_num) (by ext k; fin_cases k <;> simp [v₀, v₁, obtuseV]; norm_num)
      (by rw [inner2]; simp [y₁, v₀, v₁, obtuseV])
  have hy1_E1 : y₁ ∈ interior (activeRegion obtuseTri E₁) :=
    obtuse_mem_interior_activeRegion_edge h02 hE1_face hy1_int (p := !₂[17 / 10, 17 / 20])
      (t := 17 / 20) (by norm_num) (by ext k; fin_cases k <;> simp [v₀, v₂, obtuseV]; norm_num)
      (by rw [inner2]; simp [y₁, v₀, v₂, obtuseV]; norm_num)
  have hy1_E2 : y₁ ∈ interior (activeRegion obtuseTri E₂) :=
    obtuse_mem_interior_activeRegion_edge h12 hE2_face hy1_int (p := !₂[23 / 10, 17 / 20])
      (t := 17 / 20) (by norm_num) (by ext k; fin_cases k <;> simp [v₁, v₂, obtuseV]; norm_num)
      (by rw [inner2]; simp [y₁, v₁, v₂, obtuseV]; norm_num)
  have hy1_v0 : y₁ ∈ interior (activeRegion obtuseTri {v₀}) :=
    obtuse_mem_interior_activeRegion_vertex 0 hy1_int fun j hj ↦ by
      fin_cases j <;> simp_all [obtuseV, y₁, inner2]; norm_num
  have hy1_v1 : y₁ ∈ interior (activeRegion obtuseTri {v₁}) :=
    obtuse_mem_interior_activeRegion_vertex 1 hy1_int fun j hj ↦ by
      fin_cases j <;> simp_all [obtuseV, y₁, inner2] <;> norm_num
  have hy1_v2 : y₁ ∈ interior (activeRegion obtuseTri {v₂}) :=
    obtuse_mem_interior_activeRegion_vertex 2 hy1_int fun j hj ↦ by
      fin_cases j <;> simp_all [obtuseV, y₁, inner2] <;> norm_num
  have hy1_not_bif : y₁ ∉ bifurcationSet obtuseTri := by
    rw [mem_bifurcationSet_iff]; rintro ⟨F, hF, hfr⟩
    rcases obtuse_properFaces_mem hF with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hfr.2 hy1_E0
    · exact hfr.2 hy1_E1
    · exact hfr.2 hy1_E2
    · exact hfr.2 hy1_v0
    · exact hfr.2 hy1_v1
    · exact hfr.2 hy1_v2
  have hy1_m0 : criticalCountOfIndex obtuseTri y₁ 0 = 3 := by
    rw [criticalCountOfIndex_eq_ncard_active_properFaces hpoly ⟨hy1_int, hy1_not_bif⟩ 0]
    have hset : {F ∈ properFaces obtuseTri |
        y₁ ∈ activeRegion obtuseTri F ∧ morseIndexOfFace 2 F = 0} = {E₀, E₁, E₂} := by
      ext F; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hF, _, hidx⟩
        rcases obtuse_properFaces_mem hF with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · simp [hidx_v] at hidx
        · simp [hidx_v] at hidx
        · simp [hidx_v] at hidx
      · rintro (rfl | rfl | rfl)
        · exact ⟨(hmem0 E₀ hE0_fac).1, interior_subset hy1_E0, (hmem0 E₀ hE0_fac).2⟩
        · exact ⟨(hmem0 E₁ hE1_fac).1, interior_subset hy1_E1, (hmem0 E₁ hE1_fac).2⟩
        · exact ⟨(hmem0 E₂ hE2_fac).1, interior_subset hy1_E2, (hmem0 E₂ hE2_fac).2⟩
    rw [hset, Set.ncard_insert_of_notMem (by simp [hE0_ne_E1, hE0_ne_E2])
      (Set.finite_singleton E₂ |>.insert E₁), Set.ncard_pair hE1_ne_E2]
  have hy2_E0 : y₂ ∈ interior (activeRegion obtuseTri E₀) :=
    obtuse_mem_interior_activeRegion_edge h01 hE0_face hy2_int (p := !₂[1, 0]) (t := 1 / 4)
      (by norm_num) (by ext k; fin_cases k <;> simp [v₀, v₁, obtuseV])
      (by rw [inner2]; simp [y₂, v₀, v₁, obtuseV])
  have hy2_E1 : y₂ ∈ interior (activeRegion obtuseTri E₁) :=
    obtuse_mem_interior_activeRegion_edge h02 hE1_face hy2_int (p := !₂[9 / 10, 9 / 20])
      (t := 9 / 20) (by norm_num) (by ext k; fin_cases k <;> simp [v₀, v₂, obtuseV]; norm_num)
      (by rw [inner2]; simp [y₂, v₀, v₂, obtuseV]; norm_num)
  have hy2_v0 : y₂ ∈ interior (activeRegion obtuseTri {v₀}) :=
    obtuse_mem_interior_activeRegion_vertex 0 hy2_int fun j hj ↦ by
      fin_cases j <;> simp_all [obtuseV, y₂, inner2]; norm_num
  have hy2_v1 : y₂ ∈ interior (activeRegion obtuseTri {v₁}) :=
    obtuse_mem_interior_activeRegion_vertex 1 hy2_int fun j hj ↦ by
      fin_cases j <;> simp_all [obtuseV, y₂, inner2]; norm_num
  let U2 : Set (EuclideanSpace ℝ (Fin 2)) := {y | ⟪v₁ - v₂, y - v₂⟫ < 0}
  have hU2_open : IsOpen U2 :=
    isOpen_lt (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
  have hy2_U2 : y₂ ∈ U2 := by
    simp only [U2, Set.mem_ofPred_eq, inner2]; simp [v₁, v₂, y₂, obtuseV]; norm_num
  have hy2_not_cl_E2 : y₂ ∉ closure (activeRegion obtuseTri E₂) := fun hcl ↦ by
    obtain ⟨y, hyU, hyAR⟩ := mem_closure_iff.mp hcl U2 hU2_open hy2_U2
    obtain ⟨_, hproj, _⟩ := mem_activeRegion_iff_faceOrthProj.mp hyAR
    have hproj' : faceOrthProj E₂ y ∈ convexHull ℝ {v₁, v₂} := (projectsTo_def E₂ y).mp hproj
    rw [convexHull_pair] at hproj'
    obtain ⟨a, b, ha, _, hab, heq⟩ := hproj'
    have hv1_E2 : v₁ ∈ E₂ := subset_convexHull ℝ {v₁, v₂} (Set.mem_insert v₁ {v₂})
    have hv2_E2 : v₂ ∈ E₂ := subset_convexHull ℝ {v₁, v₂} (Set.mem_insert_of_mem v₁ rfl)
    have hperp : ⟪v₁ - v₂, y - faceOrthProj E₂ y⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).mp
        (sub_faceOrthProj_mem_orthogonal_vectorSpan ⟨v₁, hv1_E2⟩ y) _
        (vsub_mem_vectorSpan ℝ hv1_E2 hv2_E2)
    have hproj_diff : faceOrthProj E₂ y - v₂ = a • (v₁ - v₂) := by
      have hv2 : v₂ = (a + b) • v₂ := by rw [hab, one_smul]
      calc faceOrthProj E₂ y - v₂ = (a • v₁ + b • v₂) - (a + b) • v₂ := by rw [← heq, ← hv2]
        _ = a • (v₁ - v₂) := by module
    have hnn : 0 ≤ ⟪v₁ - v₂, faceOrthProj E₂ y - v₂⟫ := by
      rw [hproj_diff, real_inner_smul_right]; exact mul_nonneg ha real_inner_self_nonneg
    have hsplit : ⟪v₁ - v₂, y - v₂⟫ =
        ⟪v₁ - v₂, y - faceOrthProj E₂ y⟫ + ⟪v₁ - v₂, faceOrthProj E₂ y - v₂⟫ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    have hlt : ⟪v₁ - v₂, y - v₂⟫ < 0 := hyU
    linarith
  have hy2_not_cl_v2 : y₂ ∉ closure (activeRegion obtuseTri {v₂}) := fun hcl ↦ by
    obtain ⟨y, hyU, hyAR⟩ := mem_closure_iff.mp hcl U2 hU2_open hy2_U2
    obtain ⟨_, z, hz, hcone⟩ := mem_activeRegion_iff.mp hyAR
    rw [Set.mem_singleton_iff] at hz; subst hz
    have h0 : 0 ≤ ⟪v₁ - v₂, y - v₂⟫ :=
      (mem_innerNormalCone_iff (Set.singleton_subset_iff.mpr hv2_mem)).mp hcone v₂ rfl v₁ hv1_mem
    have hlt : ⟪v₁ - v₂, y - v₂⟫ < 0 := hyU
    linarith
  have hy2_not_bif : y₂ ∉ bifurcationSet obtuseTri := by
    rw [mem_bifurcationSet_iff]; rintro ⟨F, hF, hfr⟩
    rcases obtuse_properFaces_mem hF with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hfr.2 hy2_E0
    · exact hfr.2 hy2_E1
    · exact hy2_not_cl_E2 hfr.1
    · exact hfr.2 hy2_v0
    · exact hfr.2 hy2_v1
    · exact hy2_not_cl_v2 hfr.1
  have hy2_m0 : criticalCountOfIndex obtuseTri y₂ 0 = 2 := by
    rw [criticalCountOfIndex_eq_ncard_active_properFaces hpoly ⟨hy2_int, hy2_not_bif⟩ 0]
    have hset : {F ∈ properFaces obtuseTri |
        y₂ ∈ activeRegion obtuseTri F ∧ morseIndexOfFace 2 F = 0} = {E₀, E₁} := by
      ext F; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hF, hy2F, hidx⟩
        rcases obtuse_properFaces_mem hF with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd (subset_closure hy2F) hy2_not_cl_E2
        · simp [hidx_v] at hidx
        · simp [hidx_v] at hidx
        · simp [hidx_v] at hidx
      · rintro (rfl | rfl)
        · exact ⟨(hmem0 E₀ hE0_fac).1, interior_subset hy2_E0, (hmem0 E₀ hE0_fac).2⟩
        · exact ⟨(hmem0 E₁ hE1_fac).1, interior_subset hy2_E1, (hmem0 E₁ hE1_fac).2⟩
    rw [hset, Set.ncard_pair hE0_ne_E1]
  have hy1_m1 : criticalCountOfIndex obtuseTri y₁ 1 = 3 := by
    rw [← planar_criticalCountOfIndex_zero_eq_one hpoly ⟨hy1_int, hy1_not_bif⟩, hy1_m0]
  have hy1_n : normalCount obtuseTri y₁ = 6 := by
    rw [planar_normalCount_eq_two_mul hpoly ⟨hy1_int, hy1_not_bif⟩, hy1_m0]
  have hy2_m1 : criticalCountOfIndex obtuseTri y₂ 1 = 2 := by
    rw [← planar_criticalCountOfIndex_zero_eq_one hpoly ⟨hy2_int, hy2_not_bif⟩, hy2_m0]
  have hy2_n : normalCount obtuseTri y₂ = 4 := by
    rw [planar_normalCount_eq_two_mul hpoly ⟨hy2_int, hy2_not_bif⟩, hy2_m0]
  exact ⟨hpoly, obtuseTri_isSimplex, ⟨hy1_int, hy1_not_bif⟩, hy1_m0, hy1_m1, hy1_n,
    ⟨hy2_int, hy2_not_bif⟩, hy2_m0, hy2_m1, hy2_n⟩

end ObtuseTriangleWitness

end Papers.arxiv_2406_01773
