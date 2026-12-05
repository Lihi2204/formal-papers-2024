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

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Papers.arxiv_2406_01773.AverageNormalsPlanar
public import Papers.arxiv_2406_01773.TetrahedraLowerBound

import PaperLib.Geometry.Convex.Homothetic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Average Number of Concurrent Normals for 3-Dimensional Tetrahedra

Formalization of the tetrahedral average-normals bounds and maximal-average characterization in
Section 6 (`\label{SecAverage}`, lines 923–936) of Nasonov–Panina–Siersma, *Concurrent normals
problem for convex polytopes and Euclidean distance degree* (`arXiv:2406.01773v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_01773.edgeDihedralAngle_le_pi_div_two_iff` and
  `Papers.arxiv_2406_01773.edgeDihedralAngle_eq_pi_div_two_iff`: non-obtuse and right dihedral
  angle characterizations.
- `Papers.arxiv_2406_01773.averageNormalCount_tetrahedron_mem_Ioc`:
  `4 < averageNormalCount P ∧ averageNormalCount P ≤ 14` for every 3D simplex `P`.
- `Papers.arxiv_2406_01773.averageNormalCount_tetrahedron_eq_fourteen_iff` (and
  `averageNormalCount_simplex_eq_fourteen_iff`, `averageNormalCount_isSimplex_eq_fourteen_iff`):
  `averageNormalCount P = 14` iff all planar face angles and edge dihedral angles are `≤ π / 2`.
- `Papers.arxiv_2406_01773.averageNormalCount_orthogonalSimplex_eq_fourteen`: orthogonal
  simplex `conv{0, e₀, e₁, e₂}` achieving `averageNormalCount P = 14` with right angles `π / 2`.

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v1`):
- Section 6 (`\label{SecAverage}`, lines 923–936): `averageNormalCount_tetrahedron_mem_Ioc`,
  `averageNormalCount_tetrahedron_eq_fourteen_iff`.

## Formalization Notes

- **Line 927**: `ConcNormals.tex` states that $\mathcal{EN}(P) = 14$ for a tetrahedron if and
  only if all planar angles of the faces and all dihedral angles are *acute* ($< \pi/2$). In
  fact non-obtuse ($\le \pi/2$) planar and dihedral angles are necessary and sufficient: the
  orthogonal simplex $\mathrm{conv}\{0, e_0, e_1, e_2\}$ has right planar and dihedral angles
  equal to $\pi/2$ yet satisfies $\mathcal{EN}(P) = 14$
  (`averageNormalCount_orthogonalSimplex_eq_fourteen`).
-/

public section

open Set Filter Topology Real InnerProductGeometry MeasureTheory PaperLib
open scoped Pointwise RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2406_01773

section DihedralHelpers

/-- An edge dihedral angle is non-obtuse (`≤ π / 2`) iff the outward unit facet normals have
non-positive inner product (`⟪u₁, u₂⟫ ≤ 0`). -/
theorem edgeDihedralAngle_le_pi_div_two_iff {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁)
    (hEF₂ : E ⊆ F₂) {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) :
    edgeDihedralAngle P E ≤ π / 2 ↔ ⟪u₁, u₂⟫ ≤ 0 := by
  rw [← not_lt, pi_div_two_lt_edgeDihedralAngle_iff hP hPint hE hF₁ hF₂ hFne hEF₁ hEF₂
    hu₁_norm hu₁_mem hu₂_norm hu₂_mem, not_lt]

/-- An edge dihedral angle equals `π / 2` iff the outward unit facet normals are orthogonal. -/
theorem edgeDihedralAngle_eq_pi_div_two_iff {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁)
    (hEF₂ : E ⊆ F₂) {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) :
    edgeDihedralAngle P E = π / 2 ↔ ⟪u₁, u₂⟫ = 0 := by
  rw [le_antisymm_iff (a := edgeDihedralAngle P E), le_antisymm_iff (a := ⟪u₁, u₂⟫)]
  refine and_congr
    (edgeDihedralAngle_le_pi_div_two_iff hP hPint hE hF₁ hF₂ hFne hEF₁ hEF₂
      hu₁_norm hu₁_mem hu₂_norm hu₂_mem) ?_
  rw [← not_lt, edgeDihedralAngle_lt_pi_div_two_iff hP hPint hE hF₁ hF₂ hFne hEF₁ hEF₂
    hu₁_norm hu₁_mem hu₂_norm hu₂_mem, not_lt]

end DihedralHelpers

section TetrahedraBounds

private lemma polytope_volume_pos {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) :
    0 < (volume P).toReal :=
  ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hPint).trans_le (measure_mono interior_subset)).ne'
    hP.isCompact.measure_lt_top.ne

private lemma simplex_properFaces_ncard_of_isSimplex {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplex P) : (properFaces P).ncard = 14 := by
  obtain ⟨_, s, rfl⟩ := hP
  let e : Fin 4 ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) :=
    finCongr (by rw [finrank_euclideanSpace_fin])
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) := s.points ∘ e
  have hv : AffineIndependent ℝ v := s.independent.comp_embedding e.toEmbedding
  have hPeq : convexHull ℝ (Set.range v) = s.closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def, Set.range_comp, e.range_eq_univ, Set.image_univ]
  rw [← hPeq]
  exact simplex_properFaces_ncard hv

/-- **Tetrahedron average-normals bounds**:
for every 3-dimensional simplex `P ⊂ ℝ³`, `4 < averageNormalCount P ∧ averageNormalCount P ≤ 14`.
-/
theorem averageNormalCount_tetrahedron_mem_Ioc
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplex P) :
    4 < averageNormalCount P ∧ averageNormalCount P ≤ 14 := by
  classical
  have hPoly : Convex.IsPolytope P := Convex.IsSimplex.isPolytope hP
  have hPint : (interior P).Nonempty := hP.nonempty_interior
  refine ⟨?_, ?_⟩
  · have hmax : 8 ≤ maxNormalCount P :=
      maxNormalCount_ge_two_mul_add_two (by decide : 2 ≤ 3) hPoly hPint
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := exists_generic_normalCount_eq_maxNormalCount hPoly hPint
    have h8 : 8 ≤ normalCount P y₀ := hy₀_eq ▸ hmax
    let U := interior P \ bifurcationSet P
    have hU_open : IsOpen U := isOpen_interior_sdiff_bifurcationSet hPoly
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀
    have hev : ∀ᶠ y : ↑U in 𝓝 (⟨y₀, hy₀⟩ : ↑U), normalCount P y.1 = normalCount P y₀ := by
      have hloc := isLocallyConstant_normalCount_generic hPoly
      rw [IsLocallyConstant.iff_eventually_eq] at hloc
      exact hloc ⟨y₀, hy₀⟩
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hev
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball y₀ r
    have hB_sub_U : B ⊆ U := fun y hy ↦
      hball₁ (Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _)))
    have hB_sub_P : B ⊆ P := hB_sub_U.trans (Set.sdiff_subset.trans interior_subset)
    have hB_eq : ∀ y ∈ B, 8 ≤ normalCount P y := fun y hy ↦ by
      have hyU : y ∈ U := hB_sub_U hy
      have hdist : dist (⟨y, hyU⟩ : ↑U) ⟨y₀, hy₀⟩ < r₂ :=
        (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
      have heq : normalCount P y = normalCount P y₀ := hball₂ hdist
      omega
    have hae_le : ∀ᵐ y ∂(volume.restrict P),
        (4 : ℝ) + B.indicator (fun _ ↦ (4 : ℝ)) y ≤ (normalCount P y : ℝ) := by
      filter_upwards [ae_mem_interior_sdiff_bifurcationSet_restrict hPoly] with y hy
      have h4 : 4 ≤ normalCount P y := four_le_normalCount_of_tetrahedron hP hy.1
      rw [Set.indicator_apply]
      by_cases hyB : y ∈ B
      · have h8y := hB_eq y hyB
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hyB h]
        exact_mod_cast (by omega : 4 + 4 ≤ normalCount P y)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyB, add_zero]
        exact_mod_cast h4
    have hP_lt_top : volume P ≠ ⊤ := hPoly.isCompact.measure_lt_top.ne
    have hint_lhs : IntegrableOn (fun y ↦ (4 : ℝ) + B.indicator (fun _ ↦ (4 : ℝ)) y)
        P volume :=
      (integrableOn_const (C := (4 : ℝ)) hP_lt_top (by simp)).add
        ((integrableOn_const (C := (4 : ℝ)) hP_lt_top (by simp)).indicator
          Metric.isOpen_ball.measurableSet)
    have hint_le := setIntegral_mono_ae_restrict hint_lhs (integrableOn_normalCount hPoly) hae_le
    rw [integral_add (integrableOn_const (C := (4 : ℝ)) hP_lt_top (by simp))
        ((integrableOn_const (C := (4 : ℝ)) hP_lt_top (by simp)).indicator
          Metric.isOpen_ball.measurableSet),
      setIntegral_const, smul_eq_mul, Measure.real_def,
      setIntegral_indicator Metric.isOpen_ball.measurableSet, inter_eq_right.mpr hB_sub_P,
      setIntegral_const, smul_eq_mul, Measure.real_def] at hint_le
    have hB_pos : 0 < (volume B).toReal := ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨y₀, Metric.mem_ball_self hr⟩).ne'
      ((measure_mono hB_sub_P).trans_lt hPoly.isCompact.measure_lt_top).ne
    have hP_pos : 0 < (volume P).toReal := polytope_volume_pos hPoly hPint
    have hlt_int : (volume P).toReal * 4 < ∫ y in P, (normalCount P y : ℝ) := by linarith
    rw [averageNormalCount_def]
    calc (4 : ℝ) = (volume P).toReal⁻¹ * ((volume P).toReal * 4) := by
          field_simp [hP_pos.ne']
      _ < (volume P).toReal⁻¹ * ∫ y in P, (normalCount P y : ℝ) :=
          mul_lt_mul_of_pos_left hlt_int (inv_pos.mpr hP_pos)
  · calc averageNormalCount P ≤ ((properFaces P).ncard : ℝ) :=
          averageNormalCount_le_numProperFaces hPoly
      _ = 14 := by rw [simplex_properFaces_ncard_of_isSimplex hP]; norm_num

end TetrahedraBounds

section TetrahedraMaximalAverage

private lemma angle_le_pi_div_two_iff_inner_nonneg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x y : V) :
    InnerProductGeometry.angle x y ≤ π / 2 ↔ 0 ≤ ⟪x, y⟫ := by
  rw [← not_lt, ← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle, not_lt]

private lemma simplex_facet_ne {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) {i j : Fin 4} (hij : i ≠ j) :
    convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4))) ≠ convexHull ℝ (v '' ({j}ᶜ : Set (Fin 4))) := by
  intro hEq
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨v, hv⟩
  have hiFi : v i ∈ convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4))) :=
    hEq ▸ subset_convexHull ℝ (v '' ({j}ᶜ : Set (Fin 4))) ⟨i, hij, rfl⟩
  have h := (s.point_mem_faceSet_iff (K := ({i} : Finset (Fin 4))ᶜ) (i := i)).mp
    (by simpa [Affine.Simplex.faceSet_def] using hiFi)
  simp at h

private lemma exists_compl_pair_fin4 {i j : Fin 4} (hij : i ≠ j) :
    ∃ k l : Fin 4, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private lemma finset_sum_eq_card_mul_of_le {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (c : ℝ) (hle : ∀ i ∈ s, f i ≤ c) (heq : ∑ i ∈ s, f i = (s.card : ℝ) * c) :
    ∀ i ∈ s, f i = c := by
  classical
  intro i hi
  by_contra hne
  have hlt : f i < c := lt_of_le_of_ne (hle i hi) hne
  have hsum_lt : ∑ j ∈ s, f j < (s.card : ℝ) * c := by
    rw [← Finset.add_sum_erase s f hi]
    have hrest : ∑ j ∈ s.erase i, f j ≤ ∑ _j ∈ s.erase i, c :=
      Finset.sum_le_sum fun j hj ↦ hle j (Finset.mem_of_mem_erase hj)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
      Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), Nat.cast_one] at hrest
    linarith
  exact hlt.not_ge (by linarith)

private lemma activeRegion_vol_eq_implies_subset_hull {P F : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hF : F ∈ properFaces P)
    (hvol : (volume (activeRegion P F)).toReal = (volume P).toReal) :
    P ⊆ activeRegionHull P F := by
  intro p hp
  by_contra hnp
  obtain ⟨hFace, -, -⟩ := mem_properFaces_iff.mp hF
  have hcl_hull : IsClosed (activeRegionHull P F) :=
    isClosed_activeRegionHull P (hFace.isCompact hP.isCompact)
  have hp_cl : p ∈ closure (interior P) := by
    rw [hP.convex.closure_interior_eq_closure_of_nonempty_interior hPint,
      hP.isCompact.isClosed.closure_eq]
    exact hp
  have hU_ne : (interior P \ activeRegionHull P F).Nonempty := by
    obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_nhds.mp hp_cl (activeRegionHull P F)ᶜ
      (hcl_hull.isOpen_compl.mem_nhds hnp)
    exact ⟨x, hx2, hx1⟩
  let U := interior P \ activeRegionHull P F
  have hU_open : IsOpen U := isOpen_interior.sdiff hcl_hull
  have hdisj : Disjoint (activeRegion P F) U := by
    rw [Set.disjoint_left]
    intro x hxA hxU
    rw [activeRegion_eq_activeRegionHull_inter_interior] at hxA
    exact hxU.2 hxA.1
  have hsub : activeRegion P F ∪ U ⊆ P :=
    Set.union_subset (fun _ h ↦ interior_subset (mem_activeRegion_iff.mp h).1)
      (Set.sdiff_subset.trans interior_subset)
  have hP_lt_top : volume P < ⊤ := hP.isCompact.measure_lt_top
  have hA_lt_top : volume (activeRegion P F) < ⊤ :=
    (measure_mono (fun _ h ↦ interior_subset (mem_activeRegion_iff.mp h).1)).trans_lt hP_lt_top
  have hU_lt_top : volume U < ⊤ :=
    (measure_mono (Set.sdiff_subset.trans interior_subset)).trans_lt hP_lt_top
  have hsum_le : volume (activeRegion P F) + volume U ≤ volume P := by
    rw [← measure_union hdisj hU_open.measurableSet]
    exact measure_mono hsub
  have hreal_le : (volume (activeRegion P F)).toReal + (volume U).toReal ≤ (volume P).toReal := by
    rw [← ENNReal.toReal_add hA_lt_top.ne hU_lt_top.ne]
    exact ENNReal.toReal_mono hP_lt_top.ne hsum_le
  have hU_pos : 0 < (volume U).toReal :=
    ENNReal.toReal_pos (hU_open.measure_pos volume hU_ne).ne' hU_lt_top.ne
  linarith

private lemma segment_subset_simplex_facet {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) {i j k : Fin 4} (hik : i ≠ k) (hjk : j ≠ k) :
    segment ℝ (v i) (v j) ⊆ convexHull ℝ (v '' ({k}ᶜ : Set (Fin 4))) :=
  (((isFacet_simplex_iff hv).mpr ⟨k, rfl⟩).isFace.convex
    (isSimplex_of_affineIndependent_fin4 hv).convex).segment_subset
    (subset_convexHull ℝ _ ⟨i, hik, rfl⟩) (subset_convexHull ℝ _ ⟨j, hjk, rfl⟩)

private lemma dihedral_nonobtuse_of_edge_subset_hull
    {v u : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : AffineIndependent ℝ v)
    (hu_norm : ∀ i, ‖u i‖ = 1)
    (hu_mem : ∀ i, u i ∈ Convex.normalCone (convexHull ℝ (Set.range v))
      (convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))))
    {E : Set (EuclideanSpace ℝ (Fin 3))} (hE : Convex.IsEdge (convexHull ℝ (Set.range v)) E)
    (hsub : convexHull ℝ (Set.range v) ⊆ activeRegionHull (convexHull ℝ (Set.range v)) E) :
    edgeDihedralAngle (convexHull ℝ (Set.range v)) E ≤ π / 2 := by
  let P := convexHull ℝ (Set.range v)
  let F : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun m ↦ convexHull ℝ (v '' ({m}ᶜ : Set (Fin 4)))
  have hSimp := isSimplex_of_affineIndependent_fin4 hv
  have hP := Convex.IsSimplex.isPolytope hSimp
  have hPint := hSimp.nonempty_interior
  obtain ⟨i, j, hij, hE_eq⟩ := (isEdge_simplex_iff hv).mp hE
  obtain ⟨k, l, hki, hkj, hli, hlj, hkl⟩ := exists_compl_pair_fin4 hij
  have hF_fac : ∀ m, Convex.IsFacet P (F m) := fun m ↦ (isFacet_simplex_iff hv).mpr ⟨m, rfl⟩
  have hEFk : E ⊆ F k := hE_eq ▸ segment_subset_simplex_facet hv hki.symm hkj.symm
  have hEFl : E ⊆ F l := hE_eq ▸ segment_subset_simplex_facet hv hli.symm hlj.symm
  have hvk_hull : v k ∈ activeRegionHull P E := hsub (subset_convexHull ℝ (Set.range v) ⟨k, rfl⟩)
  obtain ⟨w, hw_cone, z, hzE, hwz⟩ := mem_activeRegionHull_iff.mp hvk_hull
  have hcone_eq := innerNormalCone_of_isEdge hP hPint hE (hF_fac k) (hF_fac l)
    (simplex_facet_ne hv hkl) hEFk hEFl (hu_norm k) (hu_mem k) (hu_norm l) (hu_mem l)
  rw [hcone_eq, SetLike.mem_coe, Submodule.mem_span_pair] at hw_cone
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hw_cone
  have hvz_eq : v k - z = a • (-u k) + b • (-u l) := by
    change a • (-u k) + b • (-u l) = w at hab
    rw [hab, ← hwz, add_sub_cancel_right]
  have hzP : z ∈ P := (Convex.isKFace_iff.mp (Convex.isEdge_iff.mp hE)).1.subset hzE
  have hvkP : v k ∈ P := subset_convexHull ℝ (Set.range v) ⟨k, rfl⟩
  have hvk_Fl : v k ∈ F l := subset_convexHull ℝ _ ⟨k, hkl, rfl⟩
  have hz_Fl : z ∈ F l := hEFl hzE
  have hinner_ul : ⟪v k - z, u l⟫ = 0 := by
    have h1 := (hu_mem l hz_Fl).2 (v k) hvkP
    have h2 := (hu_mem l hvk_Fl).2 z hzP
    rw [inner_sub_left]
    linarith
  have hz_Fk : z ∈ F k := hEFk hzE
  have hvi_Fk : v i ∈ F k := subset_convexHull ℝ _ ⟨i, hki.symm, rfl⟩
  have hz_vi : ⟪z - v i, u k⟫ = 0 := by
    have h1 := (hu_mem k hvi_Fk).2 z hzP
    have h2 := (hu_mem k hz_Fk).2 (v i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
    rw [inner_sub_left]
    linarith
  obtain ⟨-, hneg, -⟩ := simplex_biorthogonal_facts hv hu_norm hu_mem
  have hinner_uk : ⟪v k - z, u k⟫ < 0 := by
    rw [show v k - z = (v k - v i) - (z - v i) by abel, inner_sub_left, hz_vi, sub_zero]
    exact hneg k i hki.symm
  let c : ℝ := ⟪u k, u l⟫
  have huk2 : ⟪u k, u k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm k, one_pow]
  have hul2 : ⟪u l, u l⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm l, one_pow]
  have heq_l : -a * c - b = 0 := by
    rw [← hinner_ul, hvz_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_neg_left, inner_neg_left, hul2]
    dsimp [c]
    ring
  have heq_k : ⟪v k - z, u k⟫ = -a - b * c := by
    rw [hvz_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left,
      inner_neg_left, huk2, show ⟪u l, u k⟫ = c from real_inner_comm _ _]
    ring
  have hlt_k : -a - b * c < 0 := heq_k ▸ hinner_uk
  have hb_eq : b = -a * c := by linarith
  have hmul_pos : 0 < a * (1 - c ^ 2) := by
    rw [hb_eq] at hlt_k
    linarith
  have hc_abs : |c| ≤ 1 := by
    simpa [c, hu_norm k, hu_norm l] using abs_real_inner_le_norm (u k) (u l)
  have hc_sq : c ^ 2 ≤ 1 := by nlinarith [abs_le.mp hc_abs]
  have ha_pos : 0 < a := by
    refine lt_of_le_of_ne ha fun ha0 ↦ ?_
    rw [← ha0, zero_mul] at hmul_pos
    exact lt_irrefl 0 hmul_pos
  have hnonobtuse : c ≤ 0 := by nlinarith [show 0 ≤ b from hb]
  exact (edgeDihedralAngle_le_pi_div_two_iff hP hPint hE (hF_fac k) (hF_fac l)
    (simplex_facet_ne hv hkl) hEFk hEFl (hu_norm k) (hu_mem k) (hu_norm l)
    (hu_mem l)).mpr hnonobtuse

private lemma averageNormalCount_tetrahedron_eq_fourteen_mp
    {v u : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : AffineIndependent ℝ v)
    (hu_norm : ∀ i, ‖u i‖ = 1)
    (hu_mem : ∀ i, u i ∈ Convex.normalCone (convexHull ℝ (Set.range v))
      (convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))))
    (havg : averageNormalCount (convexHull ℝ (Set.range v)) = 14) :
    (∀ i j k : Fin 4, j ≠ i → k ≠ i → j ≠ k → ∠ (v j) (v i) (v k) ≤ π / 2) ∧
    (∀ E : Set (EuclideanSpace ℝ (Fin 3)),
      Convex.IsEdge (convexHull ℝ (Set.range v)) E →
        edgeDihedralAngle (convexHull ℝ (Set.range v)) E ≤ π / 2) := by
  classical
  let P := convexHull ℝ (Set.range v)
  have hSimp := isSimplex_of_affineIndependent_fin4 hv
  have hP := Convex.IsSimplex.isPolytope hSimp
  have hPint := hSimp.nonempty_interior
  have hP_pos := polytope_volume_pos hP hPint
  have hsum_eq : ∑ G ∈ (finite_properFaces hP).toFinset, (volume (activeRegion P G)).toReal =
      ((finite_properFaces hP).toFinset.card : ℝ) * (volume P).toReal := by
    have h1 := averageNormalCount_eq_sum_volume_activeRegion_div hP
    change averageNormalCount P = 14 at havg
    rw [havg] at h1
    have hcard : (finite_properFaces hP).toFinset.card = 14 := by
      rw [← Set.ncard_eq_toFinset_card _ (finite_properFaces hP)]
      exact simplex_properFaces_ncard hv
    rw [hcard]
    have hmul := congrArg (fun x ↦ (volume P).toReal * x) h1.symm
    rwa [← mul_assoc, mul_inv_cancel₀ hP_pos.ne', one_mul, mul_comm] at hmul
  have hvol_eq : ∀ G ∈ properFaces P,
      (volume (activeRegion P G)).toReal = (volume P).toReal := fun G hG ↦
    finset_sum_eq_card_mul_of_le (finite_properFaces hP).toFinset
      (fun G ↦ (volume (activeRegion P G)).toReal) (volume P).toReal
      (fun G _ ↦ ENNReal.toReal_mono hP.isCompact.measure_lt_top.ne (measure_mono fun _ h ↦
        interior_subset (mem_activeRegion_iff.mp h).1))
      hsum_eq G ((finite_properFaces hP).mem_toFinset.mpr hG)
  have hsub_hull : ∀ G ∈ properFaces P, P ⊆ activeRegionHull P G := fun G hG ↦
    activeRegion_vol_eq_implies_subset_hull hP hPint hG (hvol_eq G hG)
  refine ⟨fun i j k hji hki hjk ↦ ?_, fun E hE ↦ ?_⟩
  · have hprop_i : ({v i} : Set (EuclideanSpace ℝ (Fin 3))) ∈ properFaces P :=
      (properFaces_simplex_iff hv).mpr ⟨{i}, ⟨i, by simp⟩, fun h ↦ by
        have := congrArg Finset.card h; simp at this, by simp⟩
    have hvj_hull : v j ∈ activeRegionHull P {v i} :=
      hsub_hull {v i} hprop_i (subset_convexHull ℝ (Set.range v) ⟨j, rfl⟩)
    obtain ⟨w, hw_cone, z, hz, hwz⟩ := mem_activeRegionHull_iff.mp hvj_hull
    rw [Set.mem_singleton_iff] at hz; subst hz
    have hsub_cone : v j - v i ∈ innerNormalCone P {v i} := by rwa [← hwz, add_sub_cancel_right]
    have hinn : 0 ≤ ⟪v k - v i, v j - v i⟫ :=
      (mem_innerNormalCone_iff (Set.singleton_subset_iff.mpr
        (subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩))).mp hsub_cone (v i) rfl (v k)
        (subset_convexHull ℝ (Set.range v) ⟨k, rfl⟩)
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, angle_le_pi_div_two_iff_inner_nonneg]
    rwa [real_inner_comm]
  · have hE_prop : E ∈ properFaces P := by
      obtain ⟨i, j, hij, rfl⟩ := (isEdge_simplex_iff hv).mp hE
      refine (properFaces_simplex_iff hv).mpr ⟨{i, j}, ⟨i, by simp⟩, fun h ↦ ?_, by
        simp [Set.image_insert_eq, convexHull_pair]⟩
      have hc := congrArg Finset.card h
      have hle := Finset.card_le_two (a := i) (b := j)
      rw [Finset.card_fin] at hc; omega
    exact dihedral_nonobtuse_of_edge_subset_hull hv hu_norm hu_mem hE (hsub_hull E hE_prop)

private lemma averageNormalCount_tetrahedron_eq_fourteen_mpr
    {v u : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : AffineIndependent ℝ v)
    (hu_norm : ∀ i, ‖u i‖ = 1)
    (hu_mem : ∀ i, u i ∈ Convex.normalCone (convexHull ℝ (Set.range v))
      (convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))))
    (hang : ∀ i j k : Fin 4, j ≠ i → k ≠ i → j ≠ k → ∠ (v j) (v i) (v k) ≤ π / 2)
    (hdihed : ∀ E : Set (EuclideanSpace ℝ (Fin 3)),
      Convex.IsEdge (convexHull ℝ (Set.range v)) E →
        edgeDihedralAngle (convexHull ℝ (Set.range v)) E ≤ π / 2) :
    averageNormalCount (convexHull ℝ (Set.range v)) = 14 := by
  classical
  let P := convexHull ℝ (Set.range v)
  let F : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun m ↦ convexHull ℝ (v '' ({m}ᶜ : Set (Fin 4)))
  have hSimp := isSimplex_of_affineIndependent_fin4 hv
  have hP := Convex.IsSimplex.isPolytope hSimp
  have hPint := hSimp.nonempty_interior
  have hF_fac : ∀ m, Convex.IsFacet P (F m) := fun m ↦ (isFacet_simplex_iff hv).mpr ⟨m, rfl⟩
  have hdihed_inner : ∀ k l : Fin 4, k ≠ l → ⟪u k, u l⟫ ≤ 0 := fun k l hkl ↦ by
    obtain ⟨i, j, hik, hil, hjk, hjl, hij⟩ := exists_compl_pair_fin4 hkl
    let E := segment ℝ (v i) (v j)
    have hE : Convex.IsEdge P E := (isEdge_simplex_iff hv).mpr ⟨i, j, hij, rfl⟩
    exact (edgeDihedralAngle_le_pi_div_two_iff hP hPint hE (hF_fac k) (hF_fac l)
      (simplex_facet_ne hv hkl) (segment_subset_simplex_facet hv hik hjk)
      (segment_subset_simplex_facet hv hil hjl) (hu_norm k) (hu_mem k) (hu_norm l)
      (hu_mem l)).mp (hdihed E hE)
  have hpair_nn : ∀ i j m : Fin 4, 0 ≤ ⟪v j - v i, v m - v i⟫ := fun i j m ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · by_cases hmi : m = i
      · subst hmi; simp
      · by_cases hjm : j = m
        · subst hjm; exact real_inner_self_nonneg
        · exact (angle_le_pi_div_two_iff_inner_nonneg (v j - v i) (v m - v i)).mp <| by
            simpa [EuclideanGeometry.angle, vsub_eq_sub] using hang i j m hji hmi hjm
  let b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ⟨v, hv, (⟨v, hv⟩ : Affine.Simplex ℝ _ 3).affineSpan_eq_top (by simp)⟩
  have hb_eq (y : EuclideanSpace ℝ (Fin 3)) : y = ∑ m, b.coord m y • v m := by
    have h1 := b.affineCombination_coord_eq_self y
    rw [Finset.affineCombination_eq_linear_combination Finset.univ b _
      (b.sum_coord_apply_eq_one y)] at h1
    exact h1.symm
  have hy_sub (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 4) :
      y - v i = ∑ m, b.coord m y • (v m - v i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      b.sum_coord_apply_eq_one y, one_smul, ← hb_eq y]
  have hae : ∀ᵐ y ∂(volume.restrict P), (normalCount P y : ℝ) = 14 := by
    filter_upwards [ae_mem_interior_sdiff_bifurcationSet_restrict hP] with y hy
    have hwpos : ∀ m : Fin 4, 0 < b.coord m y := by
      have hyb : y ∈ interior (convexHull ℝ (Set.range b)) := hy.1
      rwa [AffineBasis.interior_convexHull b, Set.mem_ofPred_eq] at hyb
    have hact : ∀ G ∈ properFaces P, y ∈ activeRegion P G := fun G hG ↦ by
      obtain ⟨I, hIne, hInu, rfl⟩ := (properFaces_simplex_iff hv).mp hG
      rcases simplex_properFace_finset_cases hIne hInu with
        ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
      · have hV : convexHull ℝ (v '' (({i} : Finset (Fin 4)) : Set (Fin 4))) = {v i} := by simp
        rw [hV]
        refine interior_subset <|
          (vertex_activeRegion_criteria (v := v) i).1 y hy.1 fun j hji ↦ ?_
        rw [hy_sub y i, inner_sum]
        have hpos_j : 0 < ⟪v j - v i, b.coord j y • (v j - v i)⟫ := by
          rw [real_inner_smul_right]
          exact mul_pos (hwpos j) (real_inner_self_pos.mpr (sub_ne_zero.mpr
            (hv.injective.ne hji)))
        exact Finset.sum_pos' (fun m _ ↦ by
          rw [real_inner_smul_right]
          exact mul_nonneg (hwpos m).le (hpair_nn i j m)) ⟨j, Finset.mem_univ j, hpos_j⟩
      · have hseg : convexHull ℝ (v '' (({i, j} : Finset (Fin 4)) : Set (Fin 4))) =
            segment ℝ (v i) (v j) := by simp [Set.image_insert_eq, convexHull_pair]
        rw [hseg]
        obtain ⟨k, l, hki, hkj, hli, hlj, hkl⟩ := exists_compl_pair_fin4 hij.ne
        have hE : Convex.IsEdge P (segment ℝ (v i) (v j)) :=
          (isEdge_simplex_iff hv).mpr ⟨i, j, hij.ne, rfl⟩
        rw [mem_activeRegion_of_isEdge_iff_projectsTo_of_nonobtuse hP hE (hF_fac k) (hF_fac l)
          (simplex_facet_ne hv hkl) (segment_subset_simplex_facet hv hki.symm hkj.symm)
          (segment_subset_simplex_facet hv hli.symm hlj.symm) (hu_norm k) (hu_mem k) (hu_norm l)
          (hu_mem l) (hdihed_inner k l hkl) hy.1, projectsTo_segment_iff (hv.injective.ne hij.ne)]
        refine ⟨?_, ?_⟩
        · rw [hy_sub y i, sum_inner]
          exact Finset.sum_nonneg fun m _ ↦ by
            rw [real_inner_smul_left, real_inner_comm]
            exact mul_nonneg (hwpos m).le (hpair_nn i j m)
        · rw [hy_sub y j, sum_inner]
          exact Finset.sum_nonneg fun m _ ↦ by
            rw [real_inner_smul_left, real_inner_comm]
            exact mul_nonneg (hwpos m).le (hpair_nn j i m)
      · have hF_eq : convexHull ℝ (v '' ((({i} : Finset (Fin 4))ᶜ : Finset (Fin 4)) :
            Set (Fin 4))) = F i := by simp [F]
        rw [hF_eq]
        exact (mem_activeRegion_of_isFacet_iff_projectsTo hP hPint (hF_fac i)).mpr
          ⟨hy.1, all_mem_projectsTo_facet_of_dihedral_nonobtuse hv hu_norm hu_mem i
            (fun j hji ↦ hdihed_inner j i hji) (interior_subset hy.1)⟩
    have hset : {G ∈ properFaces P | y ∈ activeRegion P G} = properFaces P := by
      ext G; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hact G h⟩⟩
    rw [normalCount_eq_ncard_active_properFaces hP hy, hset, simplex_properFaces_ncard hv]
    norm_num
  have hP_pos := polytope_volume_pos hP hPint
  rw [averageNormalCount_def, integral_congr_ae hae, setIntegral_const, smul_eq_mul,
    Measure.real_def, ← mul_assoc, inv_mul_cancel₀ hP_pos.ne', one_mul]

/-- **Repaired tetrahedral maximal-average characterization**:
for a 3-dimensional simplex `P = convexHull ℝ (Set.range v)`, `averageNormalCount P = 14` if and
only if all 12 planar angles of the triangular faces and all 6 edge dihedral angles are non-obtuse
(`≤ π / 2`). -/
theorem averageNormalCount_tetrahedron_eq_fourteen_iff
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : AffineIndependent ℝ v) :
    averageNormalCount (convexHull ℝ (Set.range v)) = 14 ↔
      (∀ i j k : Fin 4, j ≠ i → k ≠ i → j ≠ k → ∠ (v j) (v i) (v k) ≤ π / 2) ∧
      (∀ E : Set (EuclideanSpace ℝ (Fin 3)),
        Convex.IsEdge (convexHull ℝ (Set.range v)) E →
          edgeDihedralAngle (convexHull ℝ (Set.range v)) E ≤ π / 2) := by
  have hSimp := isSimplex_of_affineIndependent_fin4 hv
  have hu_ex : ∀ m : Fin 4, ∃ u : EuclideanSpace ℝ (Fin 3),
      ‖u‖ = 1 ∧ u ∈ Convex.normalCone (convexHull ℝ (Set.range v))
        (convexHull ℝ (v '' ({m}ᶜ : Set (Fin 4)))) := fun m ↦ by
    obtain ⟨u, hu, -⟩ := (Convex.IsSimplex.isPolytope hSimp).existsUnique_unit_normal_of_isFacet
      hSimp.nonempty_interior ((isFacet_simplex_iff hv).mpr ⟨m, rfl⟩)
    exact ⟨u, hu⟩
  choose u hu_norm hu_mem using hu_ex
  exact ⟨averageNormalCount_tetrahedron_eq_fourteen_mp hv hu_norm hu_mem, fun ⟨hang, hdihed⟩ ↦
    averageNormalCount_tetrahedron_eq_fourteen_mpr hv hu_norm hu_mem hang hdihed⟩

/-- `Affine.Simplex` version of `averageNormalCount_tetrahedron_eq_fourteen_iff`. -/
theorem averageNormalCount_simplex_eq_fourteen_iff
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    averageNormalCount s.closedSimplex = 14 ↔
      (∀ i j k : Fin 4, j ≠ i → k ≠ i → j ≠ k →
        ∠ (s.points j) (s.points i) (s.points k) ≤ π / 2) ∧
      (∀ E : Set (EuclideanSpace ℝ (Fin 3)),
        Convex.IsEdge s.closedSimplex E → edgeDihedralAngle s.closedSimplex E ≤ π / 2) := by
  simpa only [Affine.Simplex.closedSimplex_def] using
    averageNormalCount_tetrahedron_eq_fourteen_iff s.independent

/-- Coordinate-free `Convex.IsSimplex` version of
`averageNormalCount_tetrahedron_eq_fourteen_iff`. -/
theorem averageNormalCount_isSimplex_eq_fourteen_iff
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplex P) :
    averageNormalCount P = 14 ↔
      (∀ a ∈ P.extremePoints ℝ, ∀ b ∈ P.extremePoints ℝ, ∀ c ∈ P.extremePoints ℝ,
        b ≠ a → c ≠ a → b ≠ c → ∠ b a c ≤ π / 2) ∧
      (∀ E : Set (EuclideanSpace ℝ (Fin 3)),
        Convex.IsEdge P E → edgeDihedralAngle P E ≤ π / 2) := by
  obtain ⟨_, s, rfl⟩ := hP
  let e : Fin 4 ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) :=
    finCongr (by rw [finrank_euclideanSpace_fin])
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) := s.points ∘ e
  have hv : AffineIndependent ℝ v := s.independent.comp_embedding e.toEmbedding
  have hPeq : convexHull ℝ (Set.range v) = s.closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def, Set.range_comp, e.range_eq_univ, Set.image_univ]
  have hext : s.closedSimplex.extremePoints ℝ = Set.range v := by
    rw [Convex.extremePoints_closedSimplex s, Set.range_comp, e.range_eq_univ, Set.image_univ]
  rw [← hPeq, averageNormalCount_tetrahedron_eq_fourteen_iff hv, hPeq, hext]
  refine and_congr_left' ⟨fun h a ha b hb c hc hba hca hbc ↦ ?_,
      fun h i j k hji hki hjk ↦ h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
        (hv.injective.ne hji) (hv.injective.ne hki) (hv.injective.ne hjk)⟩
  obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; obtain ⟨k, rfl⟩ := hc
  exact h i j k (fun heq ↦ hba (congrArg v heq)) (fun heq ↦ hca (congrArg v heq))
    (fun heq ↦ hbc (congrArg v heq))

end TetrahedraMaximalAverage

section OrthogonalSimplexCounterexample

/-- **Orthogonal simplex counterexample**:
for the orthogonal tetrahedron `P = conv{0, e₀, e₁, e₂} ⊂ ℝ³`, `averageNormalCount P = 14`, yet
`P` has right planar angles and right edge dihedral angles equal to `π / 2`, refuting the
strict acuteness condition (`< π / 2`). -/
theorem averageNormalCount_orthogonalSimplex_eq_fourteen :
    let v : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![vec3 0 0 0, vec3 1 0 0, vec3 0 1 0, vec3 0 0 1]
    let P : Set (EuclideanSpace ℝ (Fin 3)) :=
      convexHull ℝ {vec3 0 0 0, vec3 1 0 0, vec3 0 1 0, vec3 0 0 1}
    Convex.IsSimplex P ∧ averageNormalCount P = 14 ∧
      ∠ (vec3 1 0 0) (vec3 0 0 0) (vec3 0 1 0) = π / 2 ∧
      (∃ i j k : Fin 4, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ ∠ (v j) (v i) (v k) = π / 2) ∧
      (∃ E : Set (EuclideanSpace ℝ (Fin 3)),
        Convex.IsEdge P E ∧ edgeDihedralAngle P E = π / 2) ∧
      ¬ ((∀ i j k : Fin 4, j ≠ i → k ≠ i → j ≠ k → ∠ (v j) (v i) (v k) < π / 2) ∧
        (∀ E : Set (EuclideanSpace ℝ (Fin 3)),
          Convex.IsEdge P E → edgeDihedralAngle P E < π / 2)) := by
  dsimp only
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![vec3 0 0 0, vec3 1 0 0, vec3 0 1 0, vec3 0 0 1]
  have hP_eq : convexHull ℝ (Set.range v) =
      convexHull ℝ {vec3 0 0 0, vec3 1 0 0, vec3 0 1 0, vec3 0 0 1} := by
    congr 1; ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, v]
    refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp, fun hx ↦ ?_⟩
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  let n : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![vec3 1 1 1, vec3 (-1) 0 0, vec3 0 (-1) 0, vec3 0 0 (-1)]
  let base : Fin 4 → Fin 4 := ![1, 0, 0, 0]
  have horth : ∀ i j, j ≠ i → ⟪v j - v (base i), n i⟫ = 0 := fun i j hji ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hji |
        simp [v, n, base, inner_fin3, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  have hneg : ∀ i, ⟪v i - v (base i), n i⟫ < 0 := fun i ↦ by
    fin_cases i <;>
      simp [v, n, base, inner_fin3, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  have hv : AffineIndependent ℝ v := affineIndependent_fin4_of_halfspace_signs horth hneg
  have hSimp : Convex.IsSimplex (convexHull ℝ (Set.range v)) :=
    isSimplex_of_affineIndependent_fin4 hv
  have hPoly := Convex.IsSimplex.isPolytope hSimp
  have hPint := hSimp.nonempty_interior
  let P := convexHull ℝ (Set.range v)
  let F : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun m ↦ convexHull ℝ (v '' ({m}ᶜ : Set (Fin 4)))
  have hF_fac : ∀ m, Convex.IsFacet P (F m) := fun m ↦ (isFacet_simplex_iff hv).mpr ⟨m, rfl⟩
  let u : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![(1 / √3) • vec3 1 1 1, vec3 (-1) 0 0, vec3 0 (-1) 0, vec3 0 0 (-1)]
  have hu_norm : ∀ m, ‖u m‖ = 1 := by
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : (√3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h0 : ‖u 0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_fin3]
      simp only [u, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul,
        vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      field_simp [hs3]; linarith
    have hsq : ∀ m, ‖u m‖ ^ 2 = 1 := fun m ↦ by
      fin_cases m
      · exact h0
      all_goals
        rw [← real_inner_self_eq_norm_sq, inner_fin3]
        simp [u, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    exact fun m ↦ by nlinarith [hsq m, norm_nonneg (u m)]
  have hu_mem : ∀ m, u m ∈ Convex.normalCone P (F m) := fun m ↦ by
    have hFP : F m ⊆ P := (hF_fac m).isFace.subset
    rw [Convex.mem_normalCone_iff_forall hFP]
    intro x hx y hy
    have hx_eq : ⟪x - v (base m), n m⟫ = 0 := convexHull_min (by
      rintro _ ⟨j, hj, rfl⟩
      exact horth m j hj) (convex_inner_sub_eq_zero _ _) hx
    have hy_le : ⟪y - v (base m), n m⟫ ≤ 0 := by
      rw [← neg_nonneg, ← inner_neg_right]
      exact convexHull_min (by
        rintro _ ⟨j, rfl⟩
        change 0 ≤ ⟪v j - v (base m), -n m⟫
        rw [inner_neg_right, neg_nonneg]
        by_cases hjm : j = m
        · subst hjm; exact (hneg j).le
        · exact (horth m j hjm).le) (convex_inner_sub_nonneg _ _) hy
    have hle_n : ⟪y, n m⟫ ≤ ⟪x, n m⟫ := by
      rw [inner_sub_left] at hx_eq hy_le; linarith
    have hscale : ∃ c : ℝ, 0 ≤ c ∧ u m = c • n m := by
      fin_cases m
      · exact ⟨1 / √3, by positivity, by simp [u, n]⟩
      · exact ⟨1, zero_le_one, by simp [u, n]⟩
      · exact ⟨1, zero_le_one, by simp [u, n]⟩
      · exact ⟨1, zero_le_one, by simp [u, n]⟩
    obtain ⟨c, hc0, hcm⟩ := hscale
    rw [hcm, real_inner_smul_right, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left hle_n hc0
  have hang : ∀ i j k : Fin 4, j ≠ i → k ≠ i → j ≠ k → ∠ (v j) (v i) (v k) ≤ π / 2 := by
    intro i j k hji hki hjk
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, angle_le_pi_div_two_iff_inner_nonneg]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl hji | exact absurd rfl hki | exact absurd rfl hjk |
        simp [v, inner_fin3, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  have hdihed_inner : ∀ k l : Fin 4, k ≠ l → ⟪u k, u l⟫ ≤ 0 := fun k l hkl ↦ by
    fin_cases k <;> fin_cases l <;>
      first | exact absurd rfl hkl |
        simp [u, inner_fin3, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  have hdihed : ∀ E : Set (EuclideanSpace ℝ (Fin 3)),
      Convex.IsEdge P E → edgeDihedralAngle P E ≤ π / 2 := fun E hE ↦ by
    obtain ⟨i, j, hij, rfl⟩ := (isEdge_simplex_iff hv).mp hE
    obtain ⟨k, l, hki, hkj, hli, hlj, hkl⟩ := exists_compl_pair_fin4 hij
    exact (edgeDihedralAngle_le_pi_div_two_iff hPoly hPint hE (hF_fac k) (hF_fac l)
      (simplex_facet_ne hv hkl) (segment_subset_simplex_facet hv hki.symm hkj.symm)
      (segment_subset_simplex_facet hv hli.symm hlj.symm) (hu_norm k) (hu_mem k) (hu_norm l)
      (hu_mem l)).mpr (hdihed_inner k l hkl)
  have havg : averageNormalCount P = 14 :=
    (averageNormalCount_tetrahedron_eq_fourteen_iff hv).mpr ⟨hang, hdihed⟩
  have hright_ang : ∠ (vec3 1 0 0) (vec3 0 0 0) (vec3 0 1 0) = π / 2 := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [inner_fin3, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  have hright_dihed : Convex.IsEdge P (segment ℝ (v 0) (v 1)) ∧
      edgeDihedralAngle P (segment ℝ (v 0) (v 1)) = π / 2 := by
    have hE01 : Convex.IsEdge P (segment ℝ (v 0) (v 1)) :=
      (isEdge_simplex_iff hv).mpr ⟨0, 1, by decide, rfl⟩
    refine ⟨hE01, (edgeDihedralAngle_eq_pi_div_two_iff hPoly hPint hE01 (hF_fac 2) (hF_fac 3)
      (simplex_facet_ne hv (by decide)) (segment_subset_simplex_facet hv (by decide) (by decide))
      (segment_subset_simplex_facet hv (by decide) (by decide)) (hu_norm 2) (hu_mem 2)
      (hu_norm 3) (hu_mem 3)).mpr ?_⟩
    simp [u, inner_fin3, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  rw [← hP_eq]
  refine ⟨hSimp, havg, hright_ang,
    ⟨0, 1, 2, by decide, by decide, by decide, by simpa [v] using hright_ang⟩,
    ⟨segment ℝ (v 0) (v 1), hright_dihed⟩, ?_⟩
  rintro ⟨hstrict_ang, -⟩
  have hlt := hstrict_ang 0 1 2 (by decide) (by decide) (by decide)
  have heq : ∠ (v 1) (v 0) (v 2) = π / 2 := by simpa [v] using hright_ang
  linarith

end OrthogonalSimplexCounterexample

end Papers.arxiv_2406_01773
