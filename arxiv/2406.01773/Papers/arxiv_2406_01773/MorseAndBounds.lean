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

public import Papers.arxiv_2406_01773.PlanarPolygons
public import Papers.arxiv_2406_01773.MoreauBallAverage
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Analysis.Convex.Exposed
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Morse-Theoretic Bounds, Three-Dimensional Classification, and the $2n + 2$ Theorem

Formalization of the global parity of $\mathcal{N}(P)$, three-dimensional critical point
classification, Lemma `\label{LemmaSad}`, Lemma `\label{LemmaSaddles}`, and Theorem
`\label{Thm2nplus2}` from Sections 2 and 3.2 (`ConcNormals.tex`, lines 325 and 404–452) of
Nasonov–Panina–Siersma, *Concurrent normals problem for convex polytopes and Euclidean distance
degree* (`arXiv:2406.01773v2`), under standard Lean axioms:

- **Parity of `maxNormalCount P`**: `even_maxNormalCount` (`Even (maxNormalCount P)` for all
  `n ≥ 1` via generic attainment `exists_generic_normalCount_eq_maxNormalCount` and
  `even_normalCount_of_isGeneric`).
- **3D critical point classification** (`ConcNormals.tex`, lines 404–406):
  `three_properFace_classification`, `three_criticalCountOfIndex_zero_eq`,
  `three_criticalCountOfIndex_one_eq`, and `three_criticalCountOfIndex_two_eq`.
- **Acute-edge saddle projection (`\label{LemmaSad}`, lines 408–412)**:
  `mem_activeRegion_of_isEdge_iff_projectsTo_of_acute` and `edge_saddle_iff_projectsTo_of_acute`
  (plus `InnerProductGeometry.angle` variants).
- **3D saddle-count identity (`\label{LemmaSaddles}`, lines 417–422)**:
  `normalCount_three_eq_two_add_two_mul_saddles` ($n(P, y) = 2 + 2 m_1$).
- **Theorem `\label{Thm2nplus2}` (lines 429–452)**:
  `exists_point_two_mul_add_two_le_normalCount`, `maxNormalCount_ge_two_mul_add_two`
  ($\mathcal{N}(P) \ge 2n + 2$ for $n \ge 2$, complementing `maxNormalCount_le_numProperFaces`),
  and the dimension-one sharpness witness `thm2nplus2_dim_one_counterexample`.

## Main declarations

- `Papers.arxiv_2406_01773.even_maxNormalCount`
- `Papers.arxiv_2406_01773.three_properFace_classification`,
  `Papers.arxiv_2406_01773.three_criticalCountOfIndex_zero_eq`,
  `Papers.arxiv_2406_01773.three_criticalCountOfIndex_one_eq`,
  `Papers.arxiv_2406_01773.three_criticalCountOfIndex_two_eq`
- `Papers.arxiv_2406_01773.mem_activeRegion_of_isEdge_iff_projectsTo_of_acute`,
  `Papers.arxiv_2406_01773.edge_saddle_iff_projectsTo_of_acute`
- `Papers.arxiv_2406_01773.normalCount_three_eq_two_add_two_mul_saddles`
- `Papers.arxiv_2406_01773.exists_point_two_mul_add_two_le_normalCount`,
  `Papers.arxiv_2406_01773.maxNormalCount_ge_two_mul_add_two`,
  `Papers.arxiv_2406_01773.thm2nplus2_dim_one_counterexample`

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v2`):
- Line 325: `even_maxNormalCount`.
- Lines 404–406: `three_properFace_classification`, `three_criticalCountOfIndex_zero_eq`,
  `three_criticalCountOfIndex_one_eq`, `three_criticalCountOfIndex_two_eq`.
- Lines 408–412: `mem_activeRegion_of_isEdge_iff_projectsTo_of_acute`,
  `edge_saddle_iff_projectsTo_of_acute`.
- Lines 417–422: `normalCount_three_eq_two_add_two_mul_saddles`.
- Lines 429–452: `exists_point_two_mul_add_two_le_normalCount`,
  `maxNormalCount_ge_two_mul_add_two`, `thm2nplus2_dim_one_counterexample` (part (2) is
  `maxNormalCount_le_numProperFaces` in `NormalsAndActiveRegions`).

## Formalization Notes

None. Note that Theorem `\label{Thm2nplus2}`(1) ($\mathcal{N}(P) \ge 2n + 2$) requires $n \ge 2$
(and nonempty interior): for $n = 1$, $P = [0, 1] \subset \mathbb{R}^1$ has $\mathcal{N}(P) = 2 < 4$
(`thm2nplus2_dim_one_counterexample`).
-/

public section

open Set Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_01773

section EvenMaxNormalCount

/-- **Global parity of `maxNormalCount P`** (`ConcNormals.tex`, line 325): for every dimension
`n ≥ 1` and convex polytope `P ⊂ ℝ^n` with nonempty interior, `maxNormalCount P` is even. -/
theorem even_maxNormalCount {n : ℕ} (hn : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) :
    Even (maxNormalCount P) := by
  obtain ⟨y, hy, hy_eq⟩ := exists_generic_normalCount_eq_maxNormalCount hP hPint
  rw [← hy_eq]
  exact even_normalCount_of_isGeneric hn hP hy

end EvenMaxNormalCount

section ThreeDimCriticalClassification

private lemma dim_vectorSpan_eq_of_nonempty_interior {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hPint : (interior P).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ P) = n := by
  have htop : affineSpan ℝ P = ⊤ :=
    top_le_iff.mp ((isOpen_interior.affineSpan_eq_top hPint) ▸ affineSpan_mono ℝ interior_subset)
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin]

private lemma finrank_vectorSpan_lt_of_properFace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P F : Set E} (hP : Convex.IsPolytope P)
    (hF : F ∈ properFaces P) :
    Module.finrank ℝ (vectorSpan ℝ F) < Module.finrank ℝ (vectorSpan ℝ P) := by
  obtain ⟨hFace, hFne, hFneP⟩ := mem_properFaces_iff.mp hF
  simpa only [Convex.affineDim_def] using
    Convex.affineDim_lt_of_isFace_ne hP.convex hFace hFne hFneP

/-- **3D proper face classification** (`ConcNormals.tex`, lines 404–406): for a 3D convex
polytope `P ⊂ ℝ³` with nonempty interior, every proper face `F ∈ properFaces P` is either a
facet (2D face, Morse index `0`), an edge (1D face, Morse index `1`), or a vertex singleton
(0D extreme point, Morse index `2`). -/
theorem three_properFace_classification
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : F ∈ properFaces P) :
    (Convex.IsFacet P F ∧ morseIndexOfFace 3 F = 0) ∨
      (Convex.IsEdge P F ∧ morseIndexOfFace 3 F = 1) ∨
      (∃ v ∈ P.extremePoints ℝ, F = {v} ∧ morseIndexOfFace 3 F = 2) := by
  have hdimP := dim_vectorSpan_eq_of_nonempty_interior hPint
  have hdim_lt := finrank_vectorSpan_lt_of_properFace hP hF
  obtain ⟨hFace, hFne, _⟩ := mem_properFaces_iff.mp hF
  rcases eq_or_lt_of_le (by omega : Module.finrank ℝ (vectorSpan ℝ F) ≤ 2) with hdim2 | hlt2
  · exact Or.inl ⟨Convex.isFacet_iff_finrank_vectorSpan.mpr ⟨hFace, hFne, by omega⟩,
      by rw [morseIndexOfFace_def, hdim2]⟩
  · rcases eq_or_lt_of_le (by omega : Module.finrank ℝ (vectorSpan ℝ F) ≤ 1) with hdim1 | hlt1
    · refine Or.inr (Or.inl ⟨Convex.isEdge_iff.mpr (Convex.isKFace_iff.mpr
        ⟨hFace, hFne, by rw [Convex.affineDim_def, hdim1]⟩), ?_⟩)
      rw [morseIndexOfFace_def, hdim1]
    · have hdim0 : Module.finrank ℝ (vectorSpan ℝ F) = 0 := by omega
      have hsub : F.Subsingleton :=
        Convex.affineDim_eq_zero_iff_subsingleton.mp (by rw [Convex.affineDim_def, hdim0])
      obtain ⟨v, hvF⟩ := hFne
      have hFv : F = {v} := hsub.eq_singleton_of_mem hvF
      exact Or.inr (Or.inr ⟨v, exposedPoints_subset_extremePoints
        (mem_exposedPoints_iff_exposed_singleton.mpr (hFv ▸ hFace)),
        hFv, by rw [morseIndexOfFace_def, hdim0]⟩)

private lemma isFacet_of_mem_properFaces_three_zero
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) {F : Set (EuclideanSpace ℝ (Fin 3))} :
    (F ∈ properFaces P ∧ morseIndexOfFace 3 F = 0) ↔ Convex.IsFacet P F := by
  have hdimP := dim_vectorSpan_eq_of_nonempty_interior hPint
  refine ⟨fun ⟨hF, hidx⟩ ↦ ?_, fun hF ↦ ?_⟩
  · rcases three_properFace_classification hP hPint hF with
      ⟨hfac, _⟩ | ⟨_, h1⟩ | ⟨_, _, _, h2⟩ <;> [exact hfac; omega; omega]
  · have := hF.finrank_vectorSpan
    exact ⟨mem_properFaces_iff.mpr ⟨hF.isFace, hF.nonempty, hF.ne⟩,
      by rw [morseIndexOfFace_def]; omega⟩

private lemma isEdge_of_mem_properFaces_three_one
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) {F : Set (EuclideanSpace ℝ (Fin 3))} :
    (F ∈ properFaces P ∧ morseIndexOfFace 3 F = 1) ↔ Convex.IsEdge P F := by
  have hdimP := dim_vectorSpan_eq_of_nonempty_interior hPint
  refine ⟨fun ⟨hF, hidx⟩ ↦ ?_, fun hE ↦ ?_⟩
  · rcases three_properFace_classification hP hPint hF with
      ⟨_, h0⟩ | ⟨hedge, _⟩ | ⟨_, _, _, h2⟩ <;> [omega; exact hedge; omega]
  · obtain ⟨hFace, hEne, hEdim⟩ := Convex.isKFace_iff.mp (Convex.isEdge_iff.mp hE)
    have hdim1 : Module.finrank ℝ (vectorSpan ℝ F) = 1 := by rwa [Convex.affineDim_def] at hEdim
    have hEneP : F ≠ P := fun h ↦ by rw [h, hdimP] at hdim1; omega
    exact ⟨mem_properFaces_iff.mpr ⟨hFace, hEne, hEneP⟩, by rw [morseIndexOfFace_def, hdim1]⟩

private lemma exists_extremePoint_of_mem_properFaces_three_two
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) {F : Set (EuclideanSpace ℝ (Fin 3))} :
    (F ∈ properFaces P ∧ morseIndexOfFace 3 F = 2) ↔
      ∃ v ∈ P.extremePoints ℝ, F = {v} := by
  refine ⟨fun ⟨hF, hidx⟩ ↦ ?_, ?_⟩
  · rcases three_properFace_classification hP hPint hF with
      ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨v, hv, hFv, _⟩ <;> [omega; omega; exact ⟨v, hv, hFv⟩]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(activeRegion_of_mem_extremePoints hP hPint hv).1,
      by rw [morseIndexOfFace_def, vectorSpan_singleton, finrank_bot]⟩

/-- Every Morse index-0 normal base of a 3D polytope lies on a facet. -/
theorem three_isFacet_of_mem_criticalBasesOfIndex_zero
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    {y z : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P)
    (hz : z ∈ criticalBasesOfIndex P y 0) :
    Convex.IsFacet P (Convex.minimalFace P z) := by
  obtain ⟨hzb, hidx⟩ := mem_criticalBasesOfIndex_iff.mp hz
  exact (isFacet_of_mem_properFaces_three_zero hP ⟨y, hy⟩).mp
    ⟨mapsTo_minimalFace_normalBases hP hy hzb, hidx⟩

/-- Every Morse index-1 normal base (saddle) of a 3D polytope lies on an edge. -/
theorem three_isEdge_of_mem_criticalBasesOfIndex_one
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    {y z : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P)
    (hz : z ∈ criticalBasesOfIndex P y 1) :
    Convex.IsEdge P (Convex.minimalFace P z) := by
  obtain ⟨hzb, hidx⟩ := mem_criticalBasesOfIndex_iff.mp hz
  exact (isEdge_of_mem_properFaces_three_one hP ⟨y, hy⟩).mp
    ⟨mapsTo_minimalFace_normalBases hP hy hzb, hidx⟩

/-- Every Morse index-2 normal base (local maximum) of a 3D polytope is a vertex. -/
theorem three_mem_extremePoints_of_mem_criticalBasesOfIndex_two
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    {y z : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P)
    (hz : z ∈ criticalBasesOfIndex P y 2) :
    z ∈ P.extremePoints ℝ ∧ Convex.minimalFace P z = {z} := by
  obtain ⟨hzb, hidx⟩ := mem_criticalBasesOfIndex_iff.mp hz
  obtain ⟨v, hv, hmin⟩ := (exists_extremePoint_of_mem_properFaces_three_two hP ⟨y, hy⟩).mp
    ⟨mapsTo_minimalFace_normalBases hP hy hzb, hidx⟩
  have hzv : z = v := Set.mem_singleton_iff.mp (hmin ▸ Convex.mem_minimalFace P z)
  subst hzv
  exact ⟨hv, hmin⟩

/-- **3D local-minimum facet characterization** (`ConcNormals.tex`, line 404):
for `P ⊂ ℝ³` and `y ∈ interior P \ bifurcationSet P`, `criticalCountOfIndex P y 0` equals the
number of facets `F` of `P` to which `y` projects orthogonally. -/
theorem three_criticalCountOfIndex_zero_eq
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P \ bifurcationSet P) :
    criticalCountOfIndex P y 0 =
      {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F ∧ projectsTo F y}.ncard := by
  have hPint : (interior P).Nonempty := ⟨y, hy.1⟩
  rw [criticalCountOfIndex_eq_ncard_active_properFaces hP hy 0]
  congr 1; ext F; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨hF_prop, hyF, hidx⟩
    have hfac := (isFacet_of_mem_properFaces_three_zero hP hPint).mp ⟨hF_prop, hidx⟩
    exact ⟨hfac, ((mem_activeRegion_of_isFacet_iff_projectsTo hP hPint hfac).mp hyF).2⟩
  · rintro ⟨hfac, hproj⟩
    obtain ⟨hF_prop, hidx⟩ := (isFacet_of_mem_properFaces_three_zero hP hPint).mpr hfac
    exact ⟨hF_prop, (mem_activeRegion_of_isFacet_iff_projectsTo hP hPint hfac).mpr ⟨hy.1, hproj⟩,
      hidx⟩

/-- **3D saddle edge characterization** (`ConcNormals.tex`, line 405):
for `P ⊂ ℝ³` and `y ∈ interior P \ bifurcationSet P`, `criticalCountOfIndex P y 1` equals the
number of edges `E` of `P` whose active region contains `y`. -/
theorem three_criticalCountOfIndex_one_eq
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P \ bifurcationSet P) :
    criticalCountOfIndex P y 1 =
      {E : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsEdge P E ∧ y ∈ activeRegion P E}.ncard := by
  have hPint : (interior P).Nonempty := ⟨y, hy.1⟩
  rw [criticalCountOfIndex_eq_ncard_active_properFaces hP hy 1]
  congr 1; ext E; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨hE_prop, hyE, hidx⟩
    exact ⟨(isEdge_of_mem_properFaces_three_one hP hPint).mp ⟨hE_prop, hidx⟩, hyE⟩
  · rintro ⟨hE, hyE⟩
    obtain ⟨hE_prop, hidx⟩ := (isEdge_of_mem_properFaces_three_one hP hPint).mpr hE
    exact ⟨hE_prop, hyE, hidx⟩

/-- **3D local-maximum vertex characterization** (`ConcNormals.tex`, line 406):
for `P ⊂ ℝ³` and `y ∈ interior P \ bifurcationSet P`, `criticalCountOfIndex P y 2` equals the
number of vertices `v ∈ P.extremePoints ℝ` whose active region contains `y`. -/
theorem three_criticalCountOfIndex_two_eq
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P \ bifurcationSet P) :
    criticalCountOfIndex P y 2 =
      {v ∈ P.extremePoints ℝ | y ∈ activeRegion P {v}}.ncard := by
  have hPint : (interior P).Nonempty := ⟨y, hy.1⟩
  rw [criticalCountOfIndex_eq_ncard_active_properFaces hP hy 2]
  have himg :
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ ({v} : Set (EuclideanSpace ℝ (Fin 3)))) ''
          {v ∈ P.extremePoints ℝ | y ∈ activeRegion P {v}} =
        {F ∈ properFaces P | y ∈ activeRegion P F ∧ morseIndexOfFace 3 F = 2} := by
    ext F; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨v, ⟨hv, hyv⟩, rfl⟩
      obtain ⟨hF_prop, hidx⟩ :=
        (exists_extremePoint_of_mem_properFaces_three_two hP hPint).mpr ⟨v, hv, rfl⟩
      exact ⟨hF_prop, hyv, hidx⟩
    · rintro ⟨hF_prop, hyF, hidx⟩
      obtain ⟨v, hv, rfl⟩ :=
        (exists_extremePoint_of_mem_properFaces_three_two hP hPint).mp ⟨hF_prop, hidx⟩
      exact ⟨v, ⟨hv, hyF⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Set.singleton_injective]

end ThreeDimCriticalClassification

section LemmaSad

/-- Acute interior dihedral angle `InnerProductGeometry.angle (-u₁) u₂ < π / 2` between outward
normals `u₁, u₂` is equivalent to `⟪u₁, u₂⟫ < 0`. -/
theorem angle_neg_lt_pi_div_two_iff_inner_neg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (u₁ u₂ : V) :
    InnerProductGeometry.angle (-u₁) u₂ < Real.pi / 2 ↔ ⟪u₁, u₂⟫ < 0 := by
  rw [InnerProductGeometry.angle_neg_left, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add',
    show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
    ← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle]

private lemma inner_sub_neg_unit_normal_pos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P F : Set V}
    (hP : Convex.IsPolytope P) (hF : Convex.IsFacet P F) {u : V}
    (hu_norm : ‖u‖ = 1) (hu_mem : u ∈ Convex.normalCone P F)
    {y z : V} (hy : y ∈ interior P) (hzF : z ∈ F) :
    0 < ⟪y - z, -u⟫ := by
  have hsupp := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet ⟨y, hy⟩ hF hu_norm hu_mem).1
  have hy_lt : ⟪y, u⟫ < ⟪z, u⟫ := by
    refine lt_of_le_of_ne ((hu_mem hzF).2 y (interior_subset hy)) fun heq ↦ hF.ne ?_
    have hyF : y ∈ F := by
      rw [hsupp]
      exact ⟨interior_subset hy, fun w hwP ↦ heq.symm ▸ (hu_mem hzF).2 w hwP⟩
    exact face_eq_of_mem_intrinsicInterior hF.isFace hyF (interior_subset_intrinsicInterior hy)
  rw [inner_sub_left, inner_neg_right, inner_neg_right]
  linarith

/-- **Active-region projection equivalence at an acute 3D edge** (Lemma `\label{LemmaSad}`,
`ConcNormals.tex`, line 408): if an edge `E` of `P ⊂ ℝ³` is shared by distinct facets `F₁, F₂`
with outward unit normals `u₁, u₂` satisfying `⟪u₁, u₂⟫ < 0` (acute interior dihedral angle),
then for every `y ∈ interior P`, `y ∈ activeRegion P E ↔ projectsTo E y`. -/
theorem mem_activeRegion_of_isEdge_iff_projectsTo_of_acute
    {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hE : Convex.IsEdge P E) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁) (hEF₂ : E ⊆ F₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) (hacute : ⟪u₁, u₂⟫ < 0)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P) :
    y ∈ activeRegion P E ↔ projectsTo E y := by
  have hPint : (interior P).Nonempty := ⟨y, hy⟩
  rw [mem_activeRegion_of_isEdge_iff_nonneg_comb hP hPint hE hF₁ hF₂ hFne hEF₁ hEF₂
    hu₁_norm hu₁_mem hu₂_norm hu₂_mem]
  refine ⟨fun h ↦ h.2.1, fun hproj ↦ ⟨hy, hproj, ?_⟩⟩
  let z := faceOrthProj E y
  have hzE : z ∈ E := (projectsTo_def E y).mp hproj
  have horth : y - z ∈ (vectorSpan ℝ E)ᗮ :=
    sub_faceOrthProj_mem_orthogonal_vectorSpan hE.2.1 y
  have hcone_eq := innerNormalCone_of_isEdge hP hPint hE hF₁ hF₂ hFne hEF₁ hEF₂
    hu₁_norm hu₁_mem hu₂_norm hu₂_mem
  have hspan_le : (vectorSpan ℝ E)ᗮ ≤ Submodule.span ℝ {u₁, u₂} := by
    rw [← hP.span_normalCone_eq_orthogonal_vectorSpan hE.1 hE.2.1, Submodule.span_le]
    intro w hw
    have hnw : -w ∈ innerNormalCone P E := by
      rw [innerNormalCone_def, Set.mem_neg, neg_neg]; exact hw
    rw [hcone_eq, SetLike.mem_coe, Submodule.mem_span_pair] at hnw
    obtain ⟨r₁, r₂, hr⟩ := hnw
    have hweq : w = (r₁ : ℝ) • u₁ + (r₂ : ℝ) • u₂ := by
      have h1 : (r₁ : ℝ) • (-u₁) + (r₂ : ℝ) • (-u₂) = -w := hr
      have h2 : w = -(-w) := (neg_neg w).symm
      rw [h2, ← h1]; module
    rw [hweq, SetLike.mem_coe, Submodule.mem_span_pair]
    exact ⟨r₁, r₂, rfl⟩
  obtain ⟨a', b', hab'⟩ := Submodule.mem_span_pair.mp (hspan_le horth)
  let a : ℝ := -a'
  let b : ℝ := -b'
  have hab : y - z = a • (-u₁) + b • (-u₂) := by
    rw [← hab']; dsimp [a, b]; module
  have hp_pos : 0 < ⟪y - z, -u₁⟫ :=
    inner_sub_neg_unit_normal_pos hP hF₁ hu₁_norm hu₁_mem hy (hEF₁ hzE)
  have hq_pos : 0 < ⟪y - z, -u₂⟫ :=
    inner_sub_neg_unit_normal_pos hP hF₂ hu₂_norm hu₂_mem hy (hEF₂ hzE)
  let c : ℝ := ⟪u₁, u₂⟫
  have hp_eq : ⟪y - z, -u₁⟫ = a + c * b := by
    rw [hab, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_neg, hu₁_norm, one_pow, mul_one,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
    dsimp [c]; ring
  have hq_eq : ⟪y - z, -u₂⟫ = c * a + b := by
    rw [hab, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_neg, hu₂_norm, one_pow, mul_one,
      inner_neg_left, inner_neg_right, neg_neg]
    dsimp [c]; ring
  have hc_abs : |c| ≤ 1 := by
    simpa [c, hu₁_norm, hu₂_norm] using abs_real_inner_le_norm u₁ u₂
  have hc_sq : c ^ 2 ≤ 1 := by nlinarith [abs_le.mp hc_abs]
  have hp : 0 < a + c * b := hp_eq ▸ hp_pos
  have hq : 0 < c * a + b := hq_eq ▸ hq_pos
  have hca_pos : 0 < (1 - c ^ 2) * a := by
    have hmul : 0 < (-c) * (c * a + b) := mul_pos (neg_pos.mpr hacute) hq
    linarith [show (1 - c ^ 2) * a = (a + c * b) + (-c) * (c * a + b) by ring]
  have hcb_pos : 0 < (1 - c ^ 2) * b := by
    have hmul : 0 < (-c) * (a + c * b) := mul_pos (neg_pos.mpr hacute) hp
    linarith [show (1 - c ^ 2) * b = (c * a + b) + (-c) * (a + c * b) by ring]
  have ha_pos : 0 < a := by by_contra hle; nlinarith
  have hb_pos : 0 < b := by by_contra hle; nlinarith
  exact ⟨a, ha_pos.le, b, hb_pos.le, hab⟩

/-- **Angle form of `mem_activeRegion_of_isEdge_iff_projectsTo_of_acute`**. -/
theorem mem_activeRegion_of_isEdge_iff_projectsTo_of_angle
    {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hE : Convex.IsEdge P E) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁) (hEF₂ : E ⊆ F₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂)
    (hacute : InnerProductGeometry.angle (-u₁) u₂ < Real.pi / 2)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P) :
    y ∈ activeRegion P E ↔ projectsTo E y :=
  mem_activeRegion_of_isEdge_iff_projectsTo_of_acute hP hE hF₁ hF₂ hFne hEF₁ hEF₂
    hu₁_norm hu₁_mem hu₂_norm hu₂_mem
    ((angle_neg_lt_pi_div_two_iff_inner_neg u₁ u₂).mp hacute) hy

/-- **Lemma `\label{LemmaSad}`** (`ConcNormals.tex`, line 408): for a 3D convex polytope `P ⊂ ℝ³`,
an edge `E` with acute dihedral angle (`⟪u₁, u₂⟫ < 0`), and a generic interior point
`y ∈ interior P \ bifurcationSet P`, `SQD_y` has a saddle (index-1 critical point) with base
on `E` if and only if `y` projects orthogonally to `E`. -/
theorem edge_saddle_iff_projectsTo_of_acute
    {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hE : Convex.IsEdge P E) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁) (hEF₂ : E ⊆ F₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) (hacute : ⟪u₁, u₂⟫ < 0)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P \ bifurcationSet P) :
    (∃ z ∈ criticalBasesOfIndex P y 1, Convex.minimalFace P z = E) ↔ projectsTo E y := by
  have hPint : (interior P).Nonempty := ⟨y, hy.1⟩
  obtain ⟨hE_prop, -⟩ := (isEdge_of_mem_properFaces_three_one hP hPint).mpr hE
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hzb, -⟩ := mem_criticalBasesOfIndex_iff.mp hz
    have hgen := (isGenericInteriorPoint_def P y).mp
      ((isGenericInteriorPoint_iff_notMem_bifurcationSet hP hy.1).mpr hy.2)
    obtain ⟨hz_ri, -⟩ := hgen.2 z hzb
    have hM_prop := mapsTo_minimalFace_normalBases hP hy.1 hzb
    obtain ⟨hMface, -, hMneP⟩ := mem_properFaces_iff.mp hM_prop
    have hcone : y - z ∈ innerNormalCone P (Convex.minimalFace P z) :=
      (isNormalBase_iff_mem_innerNormalCone_of_mem_intrinsicInterior
        hMface hMneP hy.1 hz_ri).mp (mem_normalBases_iff.mp hzb)
    have hzeq := eq_faceOrthProj_of_mem_innerNormalCone (intrinsicInterior_subset hz_ri) hcone
    rw [projectsTo_def, ← hzeq]
    exact intrinsicInterior_subset hz_ri
  · intro hproj
    have hyE : y ∈ activeRegion P E :=
      (mem_activeRegion_of_isEdge_iff_projectsTo_of_acute hP hE hF₁ hF₂ hFne hEF₁ hEF₂
        hu₁_norm hu₁_mem hu₂_norm hu₂_mem hacute hy.1).mpr hproj
    have hnotfr : y ∉ frontier (activeRegion P E) :=
      fun hfr ↦ hy.2 (mem_bifurcationSet_iff.mpr ⟨E, hE_prop, hfr⟩)
    have hy_int : y ∈ interior (activeRegion P E) := by
      by_contra hni
      exact hnotfr ⟨subset_closure hyE, hni⟩
    rw [← (interior_activeRegion_eq hP hE_prop).2] at hy_int
    obtain ⟨_, z, hz_ri, hnb⟩ := mem_activeRegionIntrinsic_iff.mp (interior_subset hy_int)
    have hzP : z ∈ P := hE.1.subset (intrinsicInterior_subset hz_ri)
    have hmin : Convex.minimalFace P z = E :=
      ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hE.1 hzP).mpr hz_ri).symm
    have hidx : morseIndexOfFace 3 (Convex.minimalFace P z) = 1 := by
      rw [hmin]
      exact ((isEdge_of_mem_properFaces_three_one hP hPint).mpr hE).2
    exact ⟨z, mem_criticalBasesOfIndex_iff.mpr ⟨mem_normalBases_iff.mpr hnb, hidx⟩, hmin⟩

/-- **Angle form of `edge_saddle_iff_projectsTo_of_acute`**. -/
theorem edge_saddle_iff_projectsTo_of_angle
    {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hE : Convex.IsEdge P E) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁) (hEF₂ : E ⊆ F₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂)
    (hacute : InnerProductGeometry.angle (-u₁) u₂ < Real.pi / 2)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P \ bifurcationSet P) :
    (∃ z ∈ criticalBasesOfIndex P y 1, Convex.minimalFace P z = E) ↔ projectsTo E y :=
  edge_saddle_iff_projectsTo_of_acute hP hE hF₁ hF₂ hFne hEF₁ hEF₂
    hu₁_norm hu₁_mem hu₂_norm hu₂_mem
    ((angle_neg_lt_pi_div_two_iff_inner_neg u₁ u₂).mp hacute) hy

end LemmaSad

section LemmaSaddles

/-- **3D Morse Euler-characteristic relation** (`m₀ - m₁ + m₂ = 2`): for every 3D convex
polytope `P ⊂ ℝ³` and generic interior point `y ∈ interior P \ bifurcationSet P`,
`m₀ - m₁ + m₂ = 2`. -/
theorem three_euler_criticalCountOfIndex
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P \ bifurcationSet P) :
    (criticalCountOfIndex P y 0 : ℤ) - (criticalCountOfIndex P y 1 : ℤ) +
      (criticalCountOfIndex P y 2 : ℤ) = 2 := by
  have heuler := sum_neg_one_pow_mul_criticalCountOfIndex (by decide : 1 ≤ 3) hP hy
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at heuler
  norm_num at heuler
  linarith

/-- **Lemma `\label{LemmaSaddles}`** (`ConcNormals.tex`, line 418): for any 3D convex polytope
`P ⊂ ℝ³` and generic interior point `y ∈ interior P \ bifurcationSet P`,
`normalCount P y = 2 + 2 * criticalCountOfIndex P y 1`. -/
theorem normalCount_three_eq_two_add_two_mul_saddles
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P \ bifurcationSet P) :
    normalCount P y = 2 + 2 * criticalCountOfIndex P y 1 := by
  have heuler := three_euler_criticalCountOfIndex hP hy
  have hsum := normalCount_eq_sum_criticalCountOfIndex (by decide : 1 ≤ 3) hP hy.1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  omega

end LemmaSaddles

section Theorem2nPlus2

/-- **Theorem `\label{Thm2nplus2}` (generic point lower bound, `ConcNormals.tex`,
lines 429–452)**: for every dimension `n ≥ 2` and convex polytope `P ⊂ ℝ^n` with nonempty
interior, there exists a generic interior point `y ∈ interior P \ bifurcationSet P` with
`2 * n + 2 ≤ normalCount P y`. -/
theorem exists_point_two_mul_add_two_le_normalCount {n : ℕ} (hn : 2 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) :
    ∃ y ∈ interior P \ bifurcationSet P, 2 * n + 2 ≤ normalCount P y := by
  obtain ⟨y₀, J, -, -, hJ_card, hJ⟩ :=
    exists_inradius_extremePoint_tangent_facets (by omega : 1 ≤ n) hP hPint
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋂ F ∈ J, interior (activeRegion P F)
  have hU_open : IsOpen U := isOpen_biInter_finset fun _ _ ↦ isOpen_interior
  have hU_ne : U.Nonempty := ⟨y₀, Set.mem_iInter₂.mpr fun F hF ↦ (hJ F hF).2⟩
  have hy_ex : (U \ bifurcationSet P).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact (lt_of_lt_of_le (hU_open.measure_pos volume hU_ne)
      ((measure_mono hemp).trans (measure_bifurcationSet_eq_zero hP).le)).false
  obtain ⟨y, hyU, hy_nbif⟩ := hy_ex
  obtain ⟨F₀, hF₀J⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  have hy_int : y ∈ interior P :=
    (mem_activeRegion_iff.mp (interior_subset (Set.mem_iInter₂.mp hyU F₀ hF₀J))).1
  have hy : y ∈ interior P \ bifurcationSet P := ⟨hy_int, hy_nbif⟩
  have hdimP := dim_vectorSpan_eq_of_nonempty_interior hPint
  have hsub : (J : Set (Set (EuclideanSpace ℝ (Fin n)))) ⊆
      {F ∈ properFaces P | y ∈ activeRegion P F ∧ morseIndexOfFace n F = 0} := by
    intro F hFJ
    have hFac : Convex.IsFacet P F := (hJ F hFJ).1
    have hdimF := hFac.finrank_vectorSpan
    refine ⟨mem_properFaces_iff.mpr ⟨hFac.isFace, hFac.nonempty, hFac.ne⟩,
      interior_subset (Set.mem_iInter₂.mp hyU F hFJ), ?_⟩
    rw [morseIndexOfFace_def]
    omega
  have hm0 : n + 1 ≤ criticalCountOfIndex P y 0 := by
    rw [criticalCountOfIndex_eq_ncard_active_properFaces hP hy 0]
    have hle := Set.ncard_le_ncard hsub ((finite_properFaces hP).subset fun _ h ↦ h.1)
    rw [Set.ncard_coe_finset] at hle
    omega
  refine ⟨y, hy, ?_⟩
  by_cases hn2 : n = 2
  · subst hn2
    rw [planar_normalCount_eq_two_mul hP hy]
    omega
  · have hm1 := criticalCountOfIndex_one_ge_zero_sub_one hn hP hy
    have hmax := one_le_criticalCountOfIndex_sub_one (by omega : 1 ≤ n) hP hy
    have hsum := normalCount_eq_sum_criticalCountOfIndex (by omega : 1 ≤ n) hP hy_int
    have hsub_idx : ({0, 1, n - 1} : Finset ℕ) ⊆ Finset.range n := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]
      omega
    have hle := Finset.sum_le_sum_of_subset (f := criticalCountOfIndex P y) hsub_idx
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton] at hle
    omega

/-- **Theorem `\label{Thm2nplus2}` (1) (`ConcNormals.tex`, lines 429–435)**:
for every dimension `n ≥ 2` and convex polytope `P ⊂ ℝ^n` with nonempty interior,
`2 * n + 2 ≤ maxNormalCount P`. -/
theorem maxNormalCount_ge_two_mul_add_two {n : ℕ} (hn : 2 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) :
    2 * n + 2 ≤ maxNormalCount P := by
  obtain ⟨y, hy, hle⟩ := exists_point_two_mul_add_two_le_normalCount hn hP hPint
  exact hle.trans (le_maxNormalCount hP hy.1)

/-- **Dimension-one sharpness witness for Theorem `\label{Thm2nplus2}`(1)**:
for `n = 1` and `P = [0, 1] ⊂ ℝ¹`, `P` is a convex polytope with nonempty interior and
`maxNormalCount P = 2 < 2 * 1 + 2`. -/
theorem thm2nplus2_dim_one_counterexample :
    let P : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    Convex.IsPolytope P ∧ (interior P).Nonempty ∧
      maxNormalCount P = 2 ∧ maxNormalCount P < 2 * 1 + 2 := by
  let P : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  let v₀ : EuclideanSpace ℝ (Fin 1) := 0
  let v₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  obtain ⟨hP_poly, hy, hm0, -, -⟩ := morse_inequality_dim_one_counterexample
  have hPint : (interior P).Nonempty := ⟨y, hy.1⟩
  have hge : 2 ≤ maxNormalCount P := by
    have hsum := normalCount_eq_sum_criticalCountOfIndex (by decide : 1 ≤ 1) hP_poly hy.1
    rw [Finset.sum_range_one] at hsum
    exact (hsum.trans hm0).symm.le.trans (le_maxNormalCount hP_poly hy.1)
  have hle : maxNormalCount P ≤ 2 := by
    rw [maxNormalCount_def]
    refine csSup_le (hPint.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hfront_sub : frontier P ⊆ {v₀, v₁} := by
      intro x hx
      have hxP : x ∈ P := by
        dsimp only [P]
        rw [← hP_poly.isCompact.isClosed.closure_eq]
        exact hx.1
      have hc0 : Continuous fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 :=
        PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
      have hnot : ¬ (0 < x 0 ∧ x 0 < 1) := fun hlt ↦
        hx.2 (mem_interior.mpr ⟨{z | 0 < z 0 ∧ z 0 < 1}, fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩,
          (isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const), hlt⟩)
      have hx0 : x 0 = 0 ∨ x 0 = 1 := by
        rcases hxP with ⟨h0, h1⟩
        by_contra hne
        push Not at hne
        exact hnot ⟨lt_of_le_of_ne h0 (Ne.symm hne.1), lt_of_le_of_ne h1 hne.2⟩
      rcases hx0 with hx0 | hx1
      · left; ext i; fin_cases i; simp [v₀, hx0]
      · right; ext i; fin_cases i; simp [v₁, hx1]
    have hnb_sub : normalBases P w ⊆ {v₀, v₁} :=
      fun z hz ↦ hfront_sub ((isNormalBase_def P w z).mp (mem_normalBases_iff.mp hz)).1
    have hpair_le : ({v₀, v₁} : Set (EuclideanSpace ℝ (Fin 1))).ncard ≤ 2 :=
      (Set.ncard_insert_le v₀ {v₁}).trans (by simp)
    rw [normalCount_def]
    exact (Set.ncard_le_ncard hnb_sub ((Set.finite_singleton v₁).insert v₀)).trans hpair_le
  have hmax : maxNormalCount P = 2 := le_antisymm hle hge
  exact ⟨hP_poly, hPint, hmax, by rw [hmax]; decide⟩

end Theorem2nPlus2

end Papers.arxiv_2406_01773
