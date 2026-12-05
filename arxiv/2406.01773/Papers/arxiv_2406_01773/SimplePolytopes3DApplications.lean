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

public import Papers.arxiv_2406_01773.NiceVertexCases

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Section 5 Applications: Nice Vertices, Concentric Spheres, and the Outer Normal Fan

Formalization of Section 5 (`ConcNormals.tex`, lines 765–852) of Nasonov–Panina–Siersma,
*Concurrent normals problem for convex polytopes and Euclidean distance degree*
(`arXiv:2406.01773v1`), under standard Lean axioms and without the redundant Section 5 genericity
assumption:

- **Theorem `\label{Thm10nicevertex}` (`maxNormalCount_ge_ten_of_isNiceVertex`)**: every simple
  3D convex polytope with nonempty interior and at least one nice vertex satisfies
  `10 ≤ maxNormalCount P`.
- **Skew-vertex criterion (`all_vertices_isSkewVertex_of_maxNormalCount_lt_ten`)** and **Corollary
  `\label{Cor10normalsCriter}` (`cor_10normals_dihedral_planar_angles`)**: when
  `maxNormalCount P < 10`, every vertex is skew, has exactly two incident acute dihedral angles,
  and has an incident edge ordering in which the unique acute planar angle is not between the two
  acute dihedral edges.
- **Concentric spheres corollary (`maxNormalCount_ge_ten_of_concentricSpheres`,
  `maxNormalCount_ge_ten_of_frontier_annulus`)**: if `∂P` lies between two concentric spheres of
  radii `r` and `√2 * r`, then `10 ≤ maxNormalCount P`.
- **Corollary `\label{Cor10normalsCriter2}` (`cor_10normals_outerNormalFan_skew`)**: when
  `maxNormalCount P < 10`, the outer normal cones tile `S²` into skew spherical triangles.

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v1`), Section 5:
- Lines 777–818: `maxNormalCount_ge_ten_of_isNiceVertex`.
- Lines 825–832:
  `all_vertices_isSkewVertex_of_maxNormalCount_lt_ten`, `cor_10normals_dihedral_planar_angles`.
- Lines 837–843: `maxNormalCount_ge_ten_of_concentricSpheres`,
  `maxNormalCount_ge_ten_of_frontier_annulus`.
- Lines 845–852: `cor_10normals_outerNormalFan_skew`.

## Formalization Notes

None. Note that Theorem `\label{Thm10nicevertex}` and its corollaries hold unconditionally for
all simple 3D convex polytopes with nonempty interior without the Section 5 genericity hypothesis.
-/

public section

open Set Filter Topology Real InnerProductGeometry MeasureTheory
open scoped Pointwise RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2406_01773

section NiceVertexTenNormals

private lemma measure_hyperplane_eq_zero {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) (b : ℝ) :
    volume {y : EuclideanSpace ℝ (Fin 3) | ⟪a, y⟫ = b} = 0 := by
  let p : EuclideanSpace ℝ (Fin 3) := (b / ‖a‖ ^ 2) • a
  let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    AffineSubspace.mk' p (Submodule.span ℝ {a})ᗮ
  have ha_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hap : ⟪a, p⟫ = b := by
    dsimp [p]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ ha_sq]
  have hsub : {y : EuclideanSpace ℝ (Fin 3) | ⟪a, y⟫ = b} ⊆
      (S : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro y hy
    have hy' : ⟪a, y⟫ = b := hy
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_comm a y, real_inner_comm a p, hy', hap, sub_self]
  have hne_top : S ≠ ⊤ := fun htop ↦ ha <| by
    have hdir : S.direction = (Submodule.span ℝ {a})ᗮ := AffineSubspace.direction_mk' _ _
    rw [htop, AffineSubspace.direction_top] at hdir
    have ha_orth : a ∈ (Submodule.span ℝ {a})ᗮ := hdir ▸ Submodule.mem_top
    have haa := Submodule.mem_orthogonal_singleton_iff_inner_left.mp ha_orth
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at haa
    exact haa
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume S hne_top)

private lemma case_B2_V'_edge_zero
    {P e₀ e₁ e₂ G₀ G₁ G₂ d₀ d₁ d₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v y₀ V' x₀ : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    (hM_eq : ∀ p ∈ P, dist p v ≤ dist V' v) (hV'_ext : V' ∈ P.extremePoints ℝ) (hVv : V' ≠ v)
    (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀) (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁)
    (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂) (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    (hd₀ : Convex.IsEdge P d₀ ∧ V' ∈ d₀) (hd₁ : Convex.IsEdge P d₁ ∧ V' ∈ d₁)
    (hd₂ : Convex.IsEdge P d₂ ∧ V' ∈ d₂) (hd01 : d₀ ≠ d₁) (hd12 : d₁ ≠ d₂) (hd20 : d₂ ≠ d₀)
    (hG₀ : Convex.IsFacet P G₀) (hG₁ : Convex.IsFacet P G₁) (hG₂ : Convex.IsFacet P G₂)
    (hg01 : G₀ ≠ G₁) (hg12 : G₁ ≠ G₂) (hg20 : G₂ ≠ G₀)
    (hV'0 : V' ∈ G₀) (hV'1 : V' ∈ G₁) (hV'2 : V' ∈ G₂)
    (hd0eq : d₀ = G₁ ∩ G₂) (hd1eq : d₁ = G₂ ∩ G₀) (hd2eq : d₂ = G₀ ∩ G₁)
    (hx₀ : x₀ ≠ V') (hseg₀ : d₀ = segment ℝ V' x₀)
    {ν₀ ν₁ ν₂ : EuclideanSpace ℝ (Fin 3)} (hν₀n : ‖ν₀‖ = 1) (hν₀m : ν₀ ∈ Convex.normalCone P G₀)
    (hν₁n : ‖ν₁‖ = 1) (hν₁m : ν₁ ∈ Convex.normalCone P G₁)
    (hν₂n : ‖ν₂‖ = 1) (hν₂m : ν₂ ∈ Convex.normalCone P G₂)
    (hy₀_V' : y₀ ∈ interior (activeRegion P {V'}))
    {t_star : ℝ} (ht1 : 1 < t_star)
    (hgen : ∀ t ∈ Ico 1 t_star, v + t • (y₀ - v) ∈ interior P \ bifurcationSet P)
    (hact_Ico : ∀ t ∈ Ico 1 t_star,
      v + t • (y₀ - v) ∈ activeRegion P e₀ ∧ v + t • (y₀ - v) ∈ activeRegion P e₁ ∧
      v + t • (y₀ - v) ∈ activeRegion P e₂)
    (ht_int : v + t_star • (y₀ - v) ∈ interior P)
    (hA0 : ⟪(vertexSphericalTriangle hP hPint hV'_ext hd₀ hd₁ hd₂ hd01 hd12 hd20).A.1,
      (v + t_star • (y₀ - v)) - V'⟫ = 0)
    (hB_pos : 0 < ⟪(vertexSphericalTriangle hP hPint hV'_ext hd₀ hd₁ hd₂ hd01 hd12 hd20).B.1,
      (v + t_star • (y₀ - v)) - V'⟫)
    (hC_pos : 0 < ⟪(vertexSphericalTriangle hP hPint hV'_ext hd₀ hd₁ hd₂ hd01 hd12 hd20).C.1,
      (v + t_star • (y₀ - v)) - V'⟫) :
    10 ≤ maxNormalCount P := by
  let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ v + t • (y₀ - v)
  let y_star := y t_star
  let T' := vertexSphericalTriangle hP hPint hV'_ext hd₀ hd₁ hd₂ hd01 hd12 hd20
  have hT'A_eq : T'.A.1 = ‖x₀ - V'‖⁻¹ • (x₀ - V') := by
    rw [vertexSphericalTriangle_A, edgeUnitDir_eq hP.isPolytope hd₀.1 hV'_ext hd₀.2 hx₀ hseg₀,
      normalizeS2_val]
  have hx₀_v : x₀ ≠ v := fun heq ↦ by
    have horth : ⟪v - V', y_star - V'⟫ = 0 := by
      have h0 := hA0
      change ⟪T'.A.1, y_star - V'⟫ = 0 at h0
      rw [hT'A_eq, heq, real_inner_smul_left] at h0
      exact (mul_eq_zero.mp h0).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hVv.symm)))
    have hys_ne : y_star - V' ≠ 0 :=
      sub_ne_zero_of_mem_interior_of_mem_extremePoints hV'_ext ht_int
    have hpyth : ‖y_star - V'‖ ^ 2 + ‖V' - v‖ ^ 2 = ‖y_star - v‖ ^ 2 := by
      have hns := norm_sub_sq_real (y_star - V') (v - V')
      rw [show y_star - v = (y_star - V') - (v - V') by abel, hns,
        real_inner_comm (v - V') (y_star - V'), horth, norm_sub_rev V' v]; ring
    have hle := hM_eq y_star (interior_subset ht_int)
    rw [dist_eq_norm, dist_eq_norm] at hle
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2,
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hys_ne)]
  have hv_nd0 : v ∉ d₀ := fun hvd ↦ by
    have hv_ext_d : v ∈ d₀.extremePoints ℝ := hd₀.1.1.extremePoints_eq ▸ ⟨hv, hvd⟩
    have hext_sub : d₀.extremePoints ℝ ⊆ {V', x₀} :=
      hseg₀ ▸ convexHull_pair (𝕜 := ℝ) V' x₀ ▸ extremePoints_convexHull_subset
    rcases hext_sub hv_ext_d with h1 | h2
    · exact hVv h1.symm
    · exact hx₀_v h2.symm
  have hd_ne_e : d₀ ≠ e₀ ∧ d₀ ≠ e₁ ∧ d₀ ≠ e₂ :=
    ⟨fun h ↦ hv_nd0 (h ▸ he₀.2), fun h ↦ hv_nd0 (h ▸ he₁.2), fun h ↦ hv_nd0 (h ▸ he₂.2)⟩
  have hy₀_A_pos : 0 < ⟪T'.A.1, y₀ - V'⟫ := by
    have hV'_prop := (activeRegion_of_mem_extremePoints hP.isPolytope hPint hV'_ext).1
    have hy₀_mem := (mem_interior_activeRegion_iff_faceOrthProj hP.isPolytope hV'_prop).mp hy₀_V'
    have hproj_V' : faceOrthProj ({V'} : Set (EuclideanSpace ℝ (Fin 3))) y₀ = V' :=
      faceOrthProj_eq_of_mem_affineSpan_of_orthogonal ⟨V', rfl⟩
        (subset_affineSpan ℝ ({V'} : Set (EuclideanSpace ℝ (Fin 3))) rfl) (by simp)
    have hcone_V' := hy₀_mem.2.2
    rw [hproj_V'] at hcone_V'
    obtain ⟨_, hri⟩ := innerNormalCone_singleton_simpleVertex hP hPint hV'_ext hd₀ hd₁ hd₂
      hd01 hd12 hd20 hG₀ hG₁ hG₂ hg01 hg12 hg20 hV'0 hV'1 hV'2 hd0eq hd1eq hd2eq
      hν₀n hν₀m hν₁n hν₁m hν₂n hν₂m
    exact (hri ▸ hcone_V').1
  obtain ⟨hB1, hC2, hcoeff⟩ := orth_edge_coeff_of_simpleVertex hP hPint hV'_ext hd₀ hd₁ hd₂
    hd01 hd12 hd20 hG₀ hG₁ hG₂ hg01 hg12 hg20 hV'0 hV'1 hV'2 hd0eq hd1eq hd2eq
    hν₀n hν₀m hν₁n hν₁m hν₂n hν₂m
  have hproj_eq (z : EuclideanSpace ℝ (Fin 3)) :
      faceOrthProj d₀ z = V' + ⟪z - V', T'.A.1⟫ • T'.A.1 := by
    rw [faceOrthProj_edge_eq' hx₀ hseg₀ z, hT'A_eq]
  have hproj_star : faceOrthProj d₀ y_star = V' := by
    rw [hproj_eq y_star, real_inner_comm, hA0, zero_smul, add_zero]
  have hy_cont : Continuous y := continuous_const.add (continuous_id.smul continuous_const)
  have hdiff_cont : Continuous fun t : ℝ ↦ y t - faceOrthProj d₀ (y t) :=
    hy_cont.sub ((continuous_faceOrthProj' hd₀.1.2.1).comp hy_cont)
  have hev_lt : ∀ᶠ t : ℝ in 𝓝 t_star, ⟪y t - V', T'.A.1⟫ < ‖x₀ - V'‖ := by
    have hcont : Continuous fun t : ℝ ↦ ⟪y t - V', T'.A.1⟫ :=
      (hy_cont.sub continuous_const).inner continuous_const
    have hval : ⟪y t_star - V', T'.A.1⟫ = 0 := by
      change ⟪y_star - V', T'.A.1⟫ = 0; rw [real_inner_comm]; exact hA0
    have hlt : (fun t ↦ ⟪y t - V', T'.A.1⟫) t_star < ‖x₀ - V'‖ := by
      dsimp; rw [hval]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hx₀)
    exact (hcont.continuousAt (x := t_star)).eventually (Iio_mem_nhds hlt)
  have hev_B : ∀ᶠ t : ℝ in 𝓝 t_star, 0 < ⟪T'.B.1, y t - faceOrthProj d₀ (y t)⟫ := by
    have hcont : Continuous fun t : ℝ ↦ ⟪T'.B.1, y t - faceOrthProj d₀ (y t)⟫ :=
      continuous_const.inner hdiff_cont
    have hval : ⟪T'.B.1, y t_star - faceOrthProj d₀ (y t_star)⟫ = ⟪T'.B.1, y_star - V'⟫ := by
      change ⟪T'.B.1, y_star - faceOrthProj d₀ y_star⟫ = _; rw [hproj_star]
    have hgt : 0 < (fun t ↦ ⟪T'.B.1, y t - faceOrthProj d₀ (y t)⟫) t_star := by
      dsimp; rw [hval]; exact hB_pos
    exact (hcont.continuousAt (x := t_star)).eventually (Ioi_mem_nhds hgt)
  have hev_C : ∀ᶠ t : ℝ in 𝓝 t_star, 0 < ⟪T'.C.1, y t - faceOrthProj d₀ (y t)⟫ := by
    have hcont : Continuous fun t : ℝ ↦ ⟪T'.C.1, y t - faceOrthProj d₀ (y t)⟫ :=
      continuous_const.inner hdiff_cont
    have hval : ⟪T'.C.1, y t_star - faceOrthProj d₀ (y t_star)⟫ = ⟪T'.C.1, y_star - V'⟫ := by
      change ⟪T'.C.1, y_star - faceOrthProj d₀ y_star⟫ = _; rw [hproj_star]
    have hgt : 0 < (fun t ↦ ⟪T'.C.1, y t - faceOrthProj d₀ (y t)⟫) t_star := by
      dsimp; rw [hval]; exact hC_pos
    exact (hcont.continuousAt (x := t_star)).eventually (Ioi_mem_nhds hgt)
  obtain ⟨t, ⟨ht_lt, ht_B, ht_C⟩, ht_Iio, ht_Ioi⟩ :=
    (((hev_lt.and (hev_B.and hev_C)).filter_mono nhdsWithin_le_nhds).and
      (Filter.Eventually.and (self_mem_nhdsWithin (s := Iio t_star))
        (nhdsWithin_le_nhds (Ioi_mem_nhds ht1)))).exists
  have ht_Ico : t ∈ Ico 1 t_star := ⟨(mem_Ioi.mp ht_Ioi).le, mem_Iio.mp ht_Iio⟩
  have hy_gen := hgen t ht_Ico
  obtain ⟨hy_e0, hy_e1, hy_e2⟩ := hact_Ico t ht_Ico
  have hpos_coord : 0 < ⟪y t - V', T'.A.1⟫ := by
    have hcomb : (t_star - 1) • (y t - V') =
        (t_star - t) • (y₀ - V') + (t - 1) • (y_star - V') := by
      dsimp [y_star, y]; module
    have hid := congrArg (fun z ↦ ⟪T'.A.1, z⟫) hcomb
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      show ⟪T'.A.1, y_star - V'⟫ = 0 from hA0, mul_zero, add_zero] at hid
    have hnum : 0 < (t_star - t) * ⟪T'.A.1, y₀ - V'⟫ :=
      mul_pos (sub_pos.mpr (mem_Iio.mp ht_Iio)) hy₀_A_pos
    rw [real_inner_comm]
    exact pos_of_mul_pos_right (hid.symm ▸ hnum) (sub_pos.mpr ht1).le
  have hy_d0 : y t ∈ activeRegion P d₀ := by
    rw [mem_activeRegion_iff_faceOrthProj]
    refine ⟨hy_gen.1, ?_, ?_⟩
    · rw [projectsTo_def, hproj_eq (y t), hseg₀, hT'A_eq]
      exact (mem_segment_coord_iff hx₀ _).mpr ⟨(hT'A_eq ▸ hpos_coord).le, (hT'A_eq ▸ ht_lt).le⟩
    · obtain ⟨a, b, _, hBeq, hCeq, hmem⟩ := hcoeff (y t - faceOrthProj d₀ (y t))
        (sub_faceOrthProj_mem_orthogonal_vectorSpan hd₀.1.2.1 _)
      exact hmem.mpr ⟨by nlinarith, by nlinarith⟩
  exact ten_le_maxNormalCount_of_four_edges hP.isPolytope hPint hy_gen he₀.1 he₁.1 he₂.1
    hd₀.1 h01 h12 h20 hd_ne_e.1 hd_ne_e.2.1 hd_ne_e.2.2 hy_e0 hy_e1 hy_e2 hy_d0

private lemma finrank_span_pair_edge_dirs {V' xₐ x_b : EuclideanSpace ℝ (Fin 3)}
    {uₐ u_b : EuclideanSpace ℝ (Fin 3)} (hli : LinearIndependent ℝ ![uₐ, u_b])
    (ha : uₐ = ‖xₐ - V'‖⁻¹ • (xₐ - V')) (hb : u_b = ‖x_b - V'‖⁻¹ • (x_b - V'))
    (hxa : xₐ ≠ V') (hxb : x_b ≠ V') :
    Module.finrank ℝ (Submodule.span ℝ {xₐ - V', x_b - V'}) = 2 := by
  have hna : ‖xₐ - V'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hnb : ‖x_b - V'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxb)
  have hspan : Submodule.span ℝ {xₐ - V', x_b - V'} = Submodule.span ℝ {uₐ, u_b} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro z (rfl | rfl)
      · rw [show xₐ - V' = ‖xₐ - V'‖ • uₐ by rw [ha, smul_smul, mul_inv_cancel₀ hna, one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
      · rw [show x_b - V' = ‖x_b - V'‖ • u_b by rw [hb, smul_smul, mul_inv_cancel₀ hnb, one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    · rintro z (rfl | rfl)
      · rw [ha]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
      · rw [hb]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  have hrange : Set.range ![uₐ, u_b] = {uₐ, u_b} := by ext z; simp [or_comm, eq_comm]
  rw [hspan, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma case_B2_V'_frontier
    {P e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v y₀ V' : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    (hM_eq : ∀ p ∈ P, dist p v ≤ dist V' v) (hV'_ext : V' ∈ P.extremePoints ℝ) (hVv : V' ≠ v)
    (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀) (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁)
    (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂) (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    (hy₀_V' : y₀ ∈ interior (activeRegion P {V'}))
    {t_star : ℝ} (ht1 : 1 < t_star)
    (hgen : ∀ t ∈ Ico 1 t_star, v + t • (y₀ - v) ∈ interior P \ bifurcationSet P)
    (hact_Ico : ∀ t ∈ Ico 1 t_star,
      v + t • (y₀ - v) ∈ activeRegion P e₀ ∧ v + t • (y₀ - v) ∈ activeRegion P e₁ ∧
      v + t • (y₀ - v) ∈ activeRegion P e₂)
    (ht_int : v + t_star • (y₀ - v) ∈ interior P)
    (hfr : v + t_star • (y₀ - v) ∈ frontier (activeRegion P {V'}))
    (havoid_pair : ∀ q ∈ P.extremePoints ℝ, ∀ x₁ ∈ P.extremePoints ℝ,
      ∀ x₂ ∈ P.extremePoints ℝ, Module.finrank ℝ (Submodule.span ℝ {x₁ - q, x₂ - q}) = 2 →
      y₀ ∉ affineSpan ℝ (insert v {y : EuclideanSpace ℝ (Fin 3) |
        ⟪x₁ - q, y - q⟫ = 0 ∧ ⟪x₂ - q, y - q⟫ = 0})) :
    10 ≤ maxNormalCount P := by
  obtain ⟨G₀, G₁, G₂, d₀, d₁, d₂, x₀, x₁, x₂, ν₀, ν₁, ν₂,
    hG₀, hG₁, hG₂, hg01, hg12, hg20, hV'0, hV'1, hV'2, hd₀, hd₁, hd₂, hd01, hd12, hd20,
    hd0eq, hd1eq, hd2eq, _, ⟨hx₀, hseg₀, hx₀_ext⟩, ⟨hx₁, hseg₁, hx₁_ext⟩,
    ⟨hx₂, hseg₂, hx₂_ext⟩, ⟨hν₀n, hν₀m⟩, ⟨hν₁n, hν₁m⟩, ⟨hν₂n, hν₂m⟩⟩ :=
    simpleVertex_local_setup hP hPint hV'_ext
  let T' := vertexSphericalTriangle hP hPint hV'_ext hd₀ hd₁ hd₂ hd01 hd12 hd20
  obtain ⟨hcone_V', hri_V'⟩ := innerNormalCone_singleton_simpleVertex hP hPint hV'_ext
    hd₀ hd₁ hd₂ hd01 hd12 hd20 hG₀ hG₁ hG₂ hg01 hg12 hg20 hV'0 hV'1 hV'2
    hd0eq hd1eq hd2eq hν₀n hν₀m hν₁n hν₁m hν₂n hν₂m
  have hV'_prop := (activeRegion_of_mem_extremePoints hP.isPolytope hPint hV'_ext).1
  have hfr_hull := (frontier_activeRegion_inter_interior hP.isPolytope hV'_prop ht_int).2.mp hfr
  have hy_hull : v + t_star • (y₀ - v) ∈ activeRegionHull P {V'} :=
    (isClosed_activeRegionHull P isCompact_singleton).closure_eq ▸ hfr_hull.1
  have hproj_V' : faceOrthProj ({V'} : Set (EuclideanSpace ℝ (Fin 3)))
      (v + t_star • (y₀ - v)) = V' :=
    faceOrthProj_eq_of_mem_affineSpan_of_orthogonal ⟨V', rfl⟩
      (subset_affineSpan ℝ ({V'} : Set (EuclideanSpace ℝ (Fin 3))) rfl) (by simp)
  have hcone_mem := (mem_activeRegionHull_iff_faceOrthProj.mp hy_hull).2
  rw [hproj_V', hcone_V'] at hcone_mem
  have hnot_ri : ¬ 0 < ⟪T'.A.1, (v + t_star • (y₀ - v)) - V'⟫ ∨
      ¬ 0 < ⟪T'.B.1, (v + t_star • (y₀ - v)) - V'⟫ ∨
      ¬ 0 < ⟪T'.C.1, (v + t_star • (y₀ - v)) - V'⟫ := by
    by_contra hpos; push Not at hpos
    exact hfr_hull.2 <| by
      rw [interior_activeRegionHull hP.isPolytope hV'_prop, intrinsicInterior_singleton]
      exact ⟨_, hri_V'.symm ▸ hpos, V', rfl, sub_add_cancel _ _⟩
  have hT'A : T'.A.1 = ‖x₀ - V'‖⁻¹ • (x₀ - V') := by
    rw [vertexSphericalTriangle_A, edgeUnitDir_eq hP.isPolytope hd₀.1 hV'_ext hd₀.2 hx₀ hseg₀,
      normalizeS2_val]
  have hT'B : T'.B.1 = ‖x₁ - V'‖⁻¹ • (x₁ - V') := by
    rw [vertexSphericalTriangle_B, edgeUnitDir_eq hP.isPolytope hd₁.1 hV'_ext hd₁.2 hx₁ hseg₁,
      normalizeS2_val]
  have hT'C : T'.C.1 = ‖x₂ - V'‖⁻¹ • (x₂ - V') := by
    rw [vertexSphericalTriangle_C, edgeUnitDir_eq hP.isPolytope hd₂.1 hV'_ext hd₂.2 hx₂ hseg₂,
      normalizeS2_val]
  have hnot_both : ∀ {xa xb ua ub : EuclideanSpace ℝ (Fin 3)},
      xa ∈ P.extremePoints ℝ → xb ∈ P.extremePoints ℝ → xa ≠ V' → xb ≠ V' →
      ua = ‖xa - V'‖⁻¹ • (xa - V') → ub = ‖xb - V'‖⁻¹ • (xb - V') →
      LinearIndependent ℝ ![ua, ub] →
      ⟪ua, (v + t_star • (y₀ - v)) - V'⟫ = 0 → ⟪ub, (v + t_star • (y₀ - v)) - V'⟫ = 0 →
      False := fun {xa xb ua ub} hxa_ext hxb_ext hxa hxb hua hub hli h0a h0b ↦ by
    have ha' : ⟪xa - V', (v + t_star • (y₀ - v)) - V'⟫ = 0 := by
      rw [hua, real_inner_smul_left] at h0a
      exact (mul_eq_zero.mp h0a).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)))
    have hb' : ⟪xb - V', (v + t_star • (y₀ - v)) - V'⟫ = 0 := by
      rw [hub, real_inner_smul_left] at h0b
      exact (mul_eq_zero.mp h0b).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxb)))
    have hys_aff : v + t_star • (y₀ - v) ∈ affineSpan ℝ (insert v
        {y : EuclideanSpace ℝ (Fin 3) | ⟪xa - V', y - V'⟫ = 0 ∧ ⟪xb - V', y - V'⟫ = 0}) :=
      subset_affineSpan ℝ _ (Set.mem_insert_of_mem v ⟨ha', hb'⟩)
    exact havoid_pair V' hV'_ext xa hxa_ext xb hxb_ext
      (finrank_span_pair_edge_dirs hli hua hub hxa hxb)
      (ray_mem_affineSpan_insert (by linarith) rfl
        (subset_affineSpan ℝ _ (Set.mem_insert v _)) hys_aff)
  have hliAB : LinearIndependent ℝ ![T'.A.1, T'.B.1] :=
    (show ![T'.A.1, T'.B.1, T'.C.1] ∘ (![0, 1] : Fin 2 → Fin 3) = ![T'.A.1, T'.B.1] by
      ext i; fin_cases i <;> rfl) ▸
      T'.linearIndependent.comp (![0, 1] : Fin 2 → Fin 3) (by decide)
  have hliBC : LinearIndependent ℝ ![T'.B.1, T'.C.1] :=
    (show ![T'.A.1, T'.B.1, T'.C.1] ∘ (![1, 2] : Fin 2 → Fin 3) = ![T'.B.1, T'.C.1] by
      ext i; fin_cases i <;> rfl) ▸
      T'.linearIndependent.comp (![1, 2] : Fin 2 → Fin 3) (by decide)
  have hliCA : LinearIndependent ℝ ![T'.C.1, T'.A.1] :=
    (show ![T'.A.1, T'.B.1, T'.C.1] ∘ (![2, 0] : Fin 2 → Fin 3) = ![T'.C.1, T'.A.1] by
      ext i; fin_cases i <;> rfl) ▸
      T'.linearIndependent.comp (![2, 0] : Fin 2 → Fin 3) (by decide)
  have hA_eq0 : ⟪T'.A.1, (v + t_star • (y₀ - v)) - V'⟫ = 0 → 10 ≤ maxNormalCount P := fun hA0 ↦ by
    have hB_pos : 0 < ⟪T'.B.1, (v + t_star • (y₀ - v)) - V'⟫ :=
      lt_of_le_of_ne hcone_mem.2.1 fun h ↦
        hnot_both hx₀_ext hx₁_ext hx₀ hx₁ hT'A hT'B hliAB hA0 h.symm
    have hC_pos : 0 < ⟪T'.C.1, (v + t_star • (y₀ - v)) - V'⟫ :=
      lt_of_le_of_ne hcone_mem.2.2 fun h ↦
        hnot_both hx₂_ext hx₀_ext hx₂ hx₀ hT'C hT'A hliCA h.symm hA0
    exact case_B2_V'_edge_zero hP hPint hv hM_eq hV'_ext hVv he₀ he₁ he₂ h01 h12 h20
      hd₀ hd₁ hd₂ hd01 hd12 hd20 hG₀ hG₁ hG₂ hg01 hg12 hg20 hV'0 hV'1 hV'2
      hd0eq hd1eq hd2eq hx₀ hseg₀ hν₀n hν₀m hν₁n hν₁m hν₂n hν₂m hy₀_V' ht1 hgen hact_Ico
      ht_int hA0 hB_pos hC_pos
  have hB_eq0 : ⟪T'.B.1, (v + t_star • (y₀ - v)) - V'⟫ = 0 → 10 ≤ maxNormalCount P := fun hB0 ↦ by
    have hC_pos : 0 < ⟪T'.C.1, (v + t_star • (y₀ - v)) - V'⟫ :=
      lt_of_le_of_ne hcone_mem.2.2 fun h ↦
        hnot_both hx₁_ext hx₂_ext hx₁ hx₂ hT'B hT'C hliBC hB0 h.symm
    have hA_pos : 0 < ⟪T'.A.1, (v + t_star • (y₀ - v)) - V'⟫ :=
      lt_of_le_of_ne hcone_mem.1 fun h ↦
        hnot_both hx₀_ext hx₁_ext hx₀ hx₁ hT'A hT'B hliAB h.symm hB0
    exact case_B2_V'_edge_zero hP hPint hv hM_eq hV'_ext hVv he₀ he₁ he₂ h01 h12 h20
      hd₁ hd₂ hd₀ hd12 hd20 hd01 hG₁ hG₂ hG₀ hg12 hg20 hg01 hV'1 hV'2 hV'0
      hd1eq hd2eq hd0eq hx₁ hseg₁ hν₁n hν₁m hν₂n hν₂m hν₀n hν₀m hy₀_V' ht1 hgen hact_Ico
      ht_int (by simpa [T'] using hB0) (by simpa [T'] using hC_pos) (by simpa [T'] using hA_pos)
  have hC_eq0 : ⟪T'.C.1, (v + t_star • (y₀ - v)) - V'⟫ = 0 → 10 ≤ maxNormalCount P := fun hC0 ↦ by
    have hA_pos : 0 < ⟪T'.A.1, (v + t_star • (y₀ - v)) - V'⟫ :=
      lt_of_le_of_ne hcone_mem.1 fun h ↦
        hnot_both hx₂_ext hx₀_ext hx₂ hx₀ hT'C hT'A hliCA hC0 h.symm
    have hB_pos : 0 < ⟪T'.B.1, (v + t_star • (y₀ - v)) - V'⟫ :=
      lt_of_le_of_ne hcone_mem.2.1 fun h ↦
        hnot_both hx₁_ext hx₂_ext hx₁ hx₂ hT'B hT'C hliBC h.symm hC0
    exact case_B2_V'_edge_zero hP hPint hv hM_eq hV'_ext hVv he₀ he₁ he₂ h01 h12 h20
      hd₂ hd₀ hd₁ hd20 hd01 hd12 hG₂ hG₀ hG₁ hg20 hg01 hg12 hV'2 hV'0 hV'1
      hd2eq hd0eq hd1eq hx₂ hseg₂ hν₂n hν₂m hν₀n hν₀m hν₁n hν₁m hy₀_V' ht1 hgen hact_Ico
      ht_int (by simpa [T'] using hC0) (by simpa [T'] using hA_pos) (by simpa [T'] using hB_pos)
  rcases hnot_ri with hA | hB | hC
  · exact hA_eq0 (le_antisymm (not_lt.mp hA) hcone_mem.1)
  · exact hB_eq0 (le_antisymm (not_lt.mp hB) hcone_mem.2.1)
  · exact hC_eq0 (le_antisymm (not_lt.mp hC) hcone_mem.2.2)

/-- **Theorem `\label{Thm10nicevertex}`**: every simple 3D convex polytope `P` with nonempty
interior and at least one nice vertex satisfies `10 ≤ maxNormalCount P` (unconditionally, without
the Section 5 genericity assumption). -/
theorem maxNormalCount_ge_ten_of_isNiceVertex
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ P.extremePoints ℝ) (hv_nice : IsNiceVertex P v) :
    10 ≤ maxNormalCount P := by
  classical
  obtain ⟨F₀, F₁, F₂, e₀, e₁, e₂, w₀, w₁, w₂, u₀, u₁, u₂,
    hF₀, hF₁, hF₂, h01f, h12f, h20f, hv0, hv1, hv2, he₀, he₁, he₂, h01, h12, h20,
    he0eq, he1eq, he2eq, htri, ⟨hw₀, hseg₀, hw₀_ext⟩, ⟨hw₁, hseg₁, hw₁_ext⟩,
    ⟨hw₂, hseg₂, hw₂_ext⟩, ⟨hu₀n, hu₀m⟩, ⟨hu₁n, hu₁m⟩, ⟨hu₂n, hu₂m⟩⟩ :=
    simpleVertex_local_setup hP hPint hv
  let S_ext : Finset (EuclideanSpace ℝ (Fin 3)) := hP.isPolytope.extremePoints_finite.toFinset
  have hS_ext_mem {x : EuclideanSpace ℝ (Fin 3)} : x ∈ S_ext ↔ x ∈ P.extremePoints ℝ :=
    hP.isPolytope.extremePoints_finite.mem_toFinset
  have hvS : v ∈ S_ext := hS_ext_mem.mpr hv
  have hw₀S : w₀ ∈ S_ext := hS_ext_mem.mpr hw₀_ext
  let M : ℝ := S_ext.sup' ⟨v, hvS⟩ (fun x ↦ dist x v)
  have hM_ge (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ S_ext) : dist x v ≤ M :=
    Finset.le_sup' (fun z ↦ dist z v) hx
  have hM_pos : 0 < M := lt_of_lt_of_le (dist_pos.mpr hw₀) (hM_ge w₀ hw₀S)
  let S_max : Finset (EuclideanSpace ℝ (Fin 3)) := S_ext.filter (fun x ↦ dist x v = M)
  have hS_max_ne : S_max.Nonempty := by
    obtain ⟨V₀, hV₀S, hV₀eq⟩ := Finset.exists_mem_eq_sup' ⟨v, hvS⟩ (fun x ↦ dist x v)
    exact ⟨V₀, Finset.mem_filter.mpr ⟨hV₀S, hV₀eq.symm⟩⟩
  let S_rest : Finset (EuclideanSpace ℝ (Fin 3)) := S_ext \ S_max
  have hv_rest : v ∈ S_rest := Finset.mem_sdiff.mpr ⟨hvS, fun hm ↦ by
    have hdv := (Finset.mem_filter.mp hm).2
    rw [dist_self] at hdv; linarith⟩
  let M₂ : ℝ := S_rest.sup' ⟨v, hv_rest⟩ (fun x ↦ dist x v)
  have hM₂_lt : M₂ < M :=
    (Finset.sup'_lt_iff ⟨v, hv_rest⟩ (f := fun x ↦ dist x v)).mpr fun x hx ↦ by
      rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hx
      exact lt_of_le_of_ne (hM_ge x hx.1) (hx.2 hx.1)
  let r₀ : ℝ := (M - M₂) / 3
  have hr₀ : 0 < r₀ := div_pos (sub_pos.mpr hM₂_lt) (by norm_num)
  obtain ⟨U, hU_open, hU_ne, hU_sub⟩ := exists_niceVertex_open_eight_region hP hPint hv hv_nice
    he₀ he₁ he₂ h01 h12 h20 hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq htri
    hw₀ hseg₀ hw₁ hseg₁ hw₂ hseg₂ hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m hr₀
  let S_fac : Finset (Set (EuclideanSpace ℝ (Fin 3))) := hP.isPolytope.finite_facets.toFinset
  let Z₁ : Set (EuclideanSpace ℝ (Fin 3)) := bifurcationSet P
  let Z₂ : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ p ∈ S_ext, ⋃ q ∈ S_ext,
      if p = q then ∅ else {y : EuclideanSpace ℝ (Fin 3) | ⟪p - q, y⟫ = (‖p‖ ^ 2 - ‖q‖ ^ 2) / 2}
  let Z₃ : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ G₁ ∈ S_fac, ⋃ G₂ ∈ S_fac,
      if G₁ ≠ G₂ ∧ (G₁ ∩ G₂).Nonempty then
        (affineSpan ℝ (insert v (G₁ ∩ G₂)) : Set (EuclideanSpace ℝ (Fin 3)))
      else ∅
  let Z₄ : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ w ∈ S_ext, ⋃ u ∈ ({u₀, u₁, u₂} : Finset (EuclideanSpace ℝ (Fin 3))),
      (affineSpan ℝ (insert v ({w, w + u} : Set (EuclideanSpace ℝ (Fin 3)))) :
        Set (EuclideanSpace ℝ (Fin 3)))
  let Z₅ : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ q ∈ S_ext, ⋃ x₁ ∈ S_ext, ⋃ x₂ ∈ S_ext,
      if Module.finrank ℝ (Submodule.span ℝ {x₁ - q, x₂ - q}) = 2 then
        (affineSpan ℝ (insert v {y : EuclideanSpace ℝ (Fin 3) |
          ⟪x₁ - q, y - q⟫ = 0 ∧ ⟪x₂ - q, y - q⟫ = 0}) : Set (EuclideanSpace ℝ (Fin 3)))
      else ∅
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := Z₁ ∪ Z₂ ∪ Z₃ ∪ Z₄ ∪ Z₅
  have hZ₁_null : volume Z₁ = 0 := measure_bifurcationSet_eq_zero hP.isPolytope
  have hZ₂_null : volume Z₂ = 0 := by
    refine (measure_biUnion_null_iff S_ext.countable_toSet).mpr fun p _ ↦
      (measure_biUnion_null_iff S_ext.countable_toSet).mpr fun q _ ↦ ?_
    split_ifs with hpq
    · exact measure_empty
    · exact measure_hyperplane_eq_zero (sub_ne_zero.mpr hpq) _
  have hZ₃_null : volume Z₃ = 0 := by
    refine (measure_biUnion_null_iff S_fac.countable_toSet).mpr fun G₁ hG₁ ↦
      (measure_biUnion_null_iff S_fac.countable_toSet).mpr fun G₂ hG₂ ↦ ?_
    split_ifs with h
    · exact measure_affineSpan_insert_eq_zero_of_finrank_le_one h.2
        (finrank_vectorSpan_facet_inter_le_one hP.isPolytope
          (hP.isPolytope.finite_facets.mem_toFinset.mp hG₁)
          (hP.isPolytope.finite_facets.mem_toFinset.mp hG₂) h.1)
    · exact measure_empty
  have hZ₄_null : volume Z₄ = 0 :=
    (measure_biUnion_null_iff S_ext.countable_toSet).mpr fun w _ ↦
      (measure_biUnion_null_iff
        (Finset.countable_toSet ({u₀, u₁, u₂} : Finset (EuclideanSpace ℝ (Fin 3))))).mpr
        fun u _ ↦ measure_affineSpan_triple_line_eq_zero v w u
  have hZ₅_null : volume Z₅ = 0 := by
    refine (measure_biUnion_null_iff S_ext.countable_toSet).mpr fun q _ ↦
      (measure_biUnion_null_iff S_ext.countable_toSet).mpr fun x₁ _ ↦
        (measure_biUnion_null_iff S_ext.countable_toSet).mpr fun x₂ _ ↦ ?_
    split_ifs with hdim
    · exact measure_edge_pair_orth_insert_eq_zero v q x₁ x₂ hdim
    · exact measure_empty
  have hZ_null : volume Z = 0 := by
    simp only [Z, measure_union_null_iff]
    exact ⟨⟨⟨⟨hZ₁_null, hZ₂_null⟩, hZ₃_null⟩, hZ₄_null⟩, hZ₅_null⟩
  have hy₀_ex : (U \ Z).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact (lt_of_lt_of_le (hU_open.measure_pos volume hU_ne)
      ((measure_mono hemp).trans hZ_null.le)).false
  obtain ⟨y₀, hy₀_U, hy₀_nZ⟩ := hy₀_ex
  have hy₀_nZ1 : y₀ ∉ Z₁ := fun h ↦ hy₀_nZ (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hy₀_nZ2 : y₀ ∉ Z₂ := fun h ↦ hy₀_nZ (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hy₀_nZ3 : y₀ ∉ Z₃ := fun h ↦ hy₀_nZ (Or.inl (Or.inl (Or.inr h)))
  have hy₀_nZ4 : y₀ ∉ Z₄ := fun h ↦ hy₀_nZ (Or.inl (Or.inr h))
  have hy₀_nZ5 : y₀ ∉ Z₅ := fun h ↦ hy₀_nZ (Or.inr h)
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hy₀_ball, hy₀_int⟩, hy₀_v⟩, hy₀_e0⟩, hy₀_e1⟩, hy₀_e2⟩, hy₀_F0⟩, hy₀_F1⟩,
    hy₀_F2⟩ := hU_sub hy₀_U
  have hy₀_r0 : y₀ ∈ Metric.ball v r₀ := Metric.ball_subset_ball (min_le_left _ _) hy₀_ball
  obtain ⟨V', hV'_ext, _, hmax_y₀⟩ := exists_extremePoint_max_dist_active hP.isPolytope hy₀_int
  have hV'S : V' ∈ S_ext := hS_ext_mem.mpr hV'_ext
  have hV'_max : V' ∈ S_max := by
    by_contra hnot
    have hV'_rest : V' ∈ S_rest := Finset.mem_sdiff.mpr ⟨hV'S, hnot⟩
    have hle1 : dist V' v ≤ M₂ := Finset.le_sup' (fun z ↦ dist z v) hV'_rest
    obtain ⟨V₀, hV₀⟩ := hS_max_ne
    have hV₀_ext : V₀ ∈ P.extremePoints ℝ := hS_ext_mem.mp (Finset.mem_filter.mp hV₀).1
    have hV₀_eq : dist V₀ v = M := (Finset.mem_filter.mp hV₀).2
    have hd1 : dist V' y₀ < M₂ + r₀ := by
      have htri1 : dist V' y₀ ≤ dist V' v + dist v y₀ := dist_triangle V' v y₀
      have hvy₀ : dist v y₀ < r₀ := Metric.mem_ball.mp hy₀_r0 |> (dist_comm y₀ v ▸ ·)
      linarith
    have hd2 : M - r₀ < dist V₀ y₀ := by
      have htri2 : dist V₀ v ≤ dist V₀ y₀ + dist y₀ v := dist_triangle V₀ y₀ v
      have hy₀v : dist y₀ v < r₀ := Metric.mem_ball.mp hy₀_r0
      linarith
    have hle_max := hmax_y₀ V₀ (extremePoints_subset hV₀_ext)
    rw [← dist_eq_norm, ← dist_eq_norm] at hle_max
    dsimp [r₀] at hd1 hd2; linarith
  have hV'_dist : dist V' v = M := (Finset.mem_filter.mp hV'_max).2
  have hVv : V' ≠ v := fun heq ↦ by rw [heq, dist_self] at hV'_dist; linarith
  have hM_eq : ∀ p ∈ P, dist p v ≤ dist V' v := fun p hpP ↦ by
    have hsub : convexHull ℝ (P.extremePoints ℝ) ⊆ Metric.closedBall v (dist V' v) :=
      convexHull_min (fun q hq ↦ Metric.mem_closedBall.mpr
        (hV'_dist.symm ▸ hM_ge q (hS_ext_mem.mpr hq))) (convex_closedBall v (dist V' v))
    exact Metric.mem_closedBall.mp (hsub (hP.isPolytope.convexHull_extremePoints ▸ hpP))
  have hy₀_V'_pos : ∀ q ∈ S_ext, q ≠ V' → 0 < ⟪q - V', y₀ - V'⟫ := fun q hqS hqV' ↦ by
    have hne_bis : ⟪q - V', y₀⟫ ≠ (‖q‖ ^ 2 - ‖V'‖ ^ 2) / 2 := fun heq ↦
      hy₀_nZ2 (Set.mem_biUnion hqS (Set.mem_biUnion hV'S (by simp [hqV', heq])))
    have hsq_ne : ‖q - y₀‖ ^ 2 ≠ ‖V' - y₀‖ ^ 2 := fun hsq ↦ hne_bis <| by
      rw [norm_sub_sq_real, norm_sub_sq_real] at hsq
      rw [inner_sub_left]; linarith
    have hle : ‖q - y₀‖ ≤ ‖V' - y₀‖ := hmax_y₀ q (extremePoints_subset (hS_ext_mem.mp hqS))
    have hlt_sq : ‖q - y₀‖ ^ 2 < ‖V' - y₀‖ ^ 2 :=
      lt_of_le_of_ne (pow_le_pow_left₀ (norm_nonneg _) hle 2) hsq_ne
    have hid : ‖q - y₀‖ ^ 2 = ‖q - V'‖ ^ 2 - 2 * ⟪q - V', y₀ - V'⟫ + ‖V' - y₀‖ ^ 2 := by
      rw [show q - y₀ = (q - V') - (y₀ - V') by abel, norm_sub_sq_real, norm_sub_rev V' y₀]
    nlinarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hqV'))]
  have hy₀_V' : y₀ ∈ interior (activeRegion P {V'}) := by
    let W_V' : Set (EuclideanSpace ℝ (Fin 3)) :=
      interior P ∩ ⋂ q ∈ S_ext, if q = V' then Set.univ else {y | 0 < ⟪q - V', y - V'⟫}
    have hW_open : IsOpen W_V' := isOpen_interior.inter <|
      isOpen_biInter_finset fun q _ ↦ by
        split_ifs
        · exact isOpen_univ
        · exact isOpen_lt continuous_const
            (continuous_const.inner (continuous_id.sub continuous_const))
    have hW_sub : W_V' ⊆ activeRegion P {V'} := fun y ⟨hy_int, hy_i⟩ ↦ by
      rw [mem_activeRegion_iff]
      refine ⟨hy_int, V', rfl, ?_⟩
      rw [mem_innerNormalCone_iff (Set.singleton_subset_iff.mpr (extremePoints_subset hV'_ext))]
      intro z hz p hpP
      rw [Set.mem_singleton_iff.mp hz]
      refine convexHull_min (fun q hq ↦ ?_) (convex_inner_sub_nonneg' V' (y - V'))
        (hP.isPolytope.convexHull_extremePoints ▸ hpP)
      change 0 ≤ ⟪q - V', y - V'⟫
      by_cases hqV' : q = V'
      · simp [hqV']
      · have hq := Set.mem_iInter₂.mp hy_i q (hS_ext_mem.mpr hq)
        split_ifs at hq
        exact hq.le
    refine interior_maximal hW_sub hW_open ⟨hy₀_int, Set.mem_iInter₂.mpr fun q hqS ↦ ?_⟩
    split_ifs with hqV'
    · trivial
    · exact hy₀_V'_pos q hqS hqV'
  let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ v + t • (y₀ - v)
  let S_bad : Set ℝ := {t : ℝ | 1 ≤ t ∧ y t ∉ interior P \ bifurcationSet P}
  have hy_cont : Continuous y := continuous_const.add (continuous_id.smul continuous_const)
  have hy₀_ne_v : y₀ - v ≠ 0 := sub_ne_zero_of_mem_interior_of_mem_extremePoints hv hy₀_int
  have hS_bad_ne : S_bad.Nonempty := by
    obtain ⟨R, hR⟩ := hP.isPolytope.isCompact.isBounded.subset_closedBall v
    let t := max 1 ((|R| + 1) / ‖y₀ - v‖)
    refine ⟨t, le_max_left _ _, fun ht_gen ↦ ?_⟩
    have ht_ge : (|R| + 1) / ‖y₀ - v‖ ≤ t := le_max_right _ _
    have hy_norm : |R| + 1 ≤ dist (y t) v := by
      rw [dist_eq_norm]
      dsimp [y]
      have ht_nn : 0 ≤ t := by linarith [le_max_left (1 : ℝ) ((|R| + 1) / ‖y₀ - v‖)]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nn]
      have hmul := mul_le_mul_of_nonneg_right ht_ge (norm_nonneg (y₀ - v))
      rwa [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy₀_ne_v)] at hmul
    have hleR := Metric.mem_closedBall.mp (hR (interior_subset ht_gen.1))
    linarith [le_abs_self R]
  have hS_bad_closed : IsClosed S_bad := isClosed_Ici.inter
    ((isOpen_interior_sdiff_bifurcationSet hP.isPolytope).isClosed_compl.preimage hy_cont)
  let t_star : ℝ := sInf S_bad
  have ht_star_mem : t_star ∈ S_bad := hS_bad_closed.csInf_mem hS_bad_ne ⟨1, fun _ h ↦ h.1⟩
  have hy1_gen : y 1 ∈ interior P \ bifurcationSet P := by
    have : y 1 = y₀ := by dsimp [y]; simp
    exact this ▸ ⟨hy₀_int, hy₀_nZ1⟩
  have ht1 : 1 < t_star := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp
      ((hy_cont.continuousAt (x := (1 : ℝ))).eventually
        ((isOpen_interior_sdiff_bifurcationSet hP.isPolytope).mem_nhds hy1_gen))
    have hle : 1 + δ ≤ t_star := le_csInf hS_bad_ne fun t ht ↦ by
      by_contra hlt; push Not at hlt
      exact ht.2 (hδ_sub (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith))
    linarith
  have hgen : ∀ t ∈ Ico 1 t_star, y t ∈ interior P \ bifurcationSet P := fun t ht ↦ by
    by_contra hnot
    exact not_le_of_gt ht.2 (csInf_le ⟨1, fun _ h ↦ h.1⟩ ⟨ht.1, hnot⟩)
  have hv_prop := (activeRegion_of_mem_extremePoints hP.isPolytope hPint hv).1
  have hV'_prop := (activeRegion_of_mem_extremePoints hP.isPolytope hPint hV'_ext).1
  have he₀_prop := (isEdge_properFace_morse hPint he₀.1).1
  have he₁_prop := (isEdge_properFace_morse hPint he₁.1).1
  have he₂_prop := (isEdge_properFace_morse hPint he₂.1).1
  have hF₀_prop := isFacet_properFace hF₀
  have hF₁_prop := isFacet_properFace hF₁
  have hF₂_prop := isFacet_properFace hF₂
  have hact_v := activeRegion_ray_connected hv_prop ht1 (interior_subset hy₀_v) hgen
  have hact_V' := activeRegion_ray_connected hV'_prop ht1 (interior_subset hy₀_V') hgen
  have hact_e0 := activeRegion_ray_connected he₀_prop ht1 (interior_subset hy₀_e0) hgen
  have hact_e1 := activeRegion_ray_connected he₁_prop ht1 (interior_subset hy₀_e1) hgen
  have hact_e2 := activeRegion_ray_connected he₂_prop ht1 (interior_subset hy₀_e2) hgen
  have hact_F0 := activeRegion_ray_connected hF₀_prop ht1 (interior_subset hy₀_F0) hgen
  have hact_F1 := activeRegion_ray_connected hF₁_prop ht1 (interior_subset hy₀_F1) hgen
  have hact_F2 := activeRegion_ray_connected hF₂_prop ht1 (interior_subset hy₀_F2) hgen
  have hy₀_w₀ : ‖y₀ - v‖ < dist v w₀ := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hy₀_ball).trans_le
      ((min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self dist_nonneg)))
  have hy₀_w₁ : ‖y₀ - v‖ < dist v w₁ := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hy₀_ball).trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self dist_nonneg))))
  have hy₀_w₂ : ‖y₀ - v‖ < dist v w₂ := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hy₀_ball).trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (half_le_self dist_nonneg))))
  by_cases hy_star_int : y t_star ∈ interior P
  · have hy_star_bif : y t_star ∈ bifurcationSet P := by
      by_contra hnb
      exact ht_star_mem.2 ⟨hy_star_int, hnb⟩
    let A8 : Finset (Set (EuclideanSpace ℝ (Fin 3))) :=
      {{v}, {V'}, e₀, e₁, e₂, F₀, F₁, F₂}
    have hcl_mem : ∀ A : Set (EuclideanSpace ℝ (Fin 3)),
        (∀ t ∈ Ico 1 t_star, y t ∈ activeRegion P A) → y t_star ∈ closure (activeRegion P A) :=
      fun A hA ↦ by
        have ht_cl : t_star ∈ closure (Ico (1 : ℝ) t_star) :=
          (closure_Ico ht1.ne).symm ▸ Set.mem_Icc.mpr ⟨ht1.le, le_rfl⟩
        have hsub_img : y '' Ico (1 : ℝ) t_star ⊆ activeRegion P A := by
          rintro _ ⟨t, ht, rfl⟩; exact hA t ht
        exact closure_mono hsub_img
          (image_closure_subset_closure_image hy_cont ⟨t_star, ht_cl, rfl⟩)
    by_cases hno_fr : ∀ A ∈ A8, y t_star ∉ frontier (activeRegion P A)
    · refine case_B1_other_frontier hP hPint hv hV'_ext hVv he₀.1 he₁.1 he₂.1 h01 h12 h20
        hF₀ hF₁ hF₂ h01f h12f h20f hy_star_int hy_star_bif fun A hA ↦ ⟨?_, hno_fr A hA⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcl_mem _ hact_v
      · exact hcl_mem _ hact_V'
      · exact hcl_mem _ hact_e0
      · exact hcl_mem _ hact_e1
      · exact hcl_mem _ hact_e2
      · exact hcl_mem _ hact_F0
      · exact hcl_mem _ hact_F1
      · exact hcl_mem _ hact_F2
    · push Not at hno_fr
      obtain ⟨A, hA, hAfr⟩ := hno_fr
      dsimp only [A8] at hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (case_B2_vertex_v_absurd hP hPint hv he₀ he₁ he₂ h01 h12 h20
          hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq
          hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m hy₀_v ht1 hy_star_int hAfr)
      · exact case_B2_V'_frontier hP hPint hv hM_eq hV'_ext hVv he₀ he₁ he₂ h01 h12 h20
          hy₀_V' ht1 hgen (fun t ht ↦ ⟨hact_e0 t ht, hact_e1 t ht, hact_e2 t ht⟩)
          hy_star_int hAfr fun q hq x₁ hx₁ x₂ hx₂ hdim2 hev ↦
          hy₀_nZ5 (Set.mem_biUnion (hS_ext_mem.mpr hq)
            (Set.mem_biUnion (hS_ext_mem.mpr hx₁)
              (Set.mem_biUnion (hS_ext_mem.mpr hx₂) (by simp [hdim2, hev]))))
      · exact case_edge_frontier hP hPint hv hM_eq hV'_ext he₀ he₁ he₂ h01 h12 h20
          hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq hw₀ hseg₀ hw₀_ext
          hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m hy₀_e0 hy₀_w₀ ht1 hgen
          (fun t ht ↦ ⟨hact_v t ht, hact_V' t ht, hact_F0 t ht, hact_F1 t ht, hact_F2 t ht⟩)
          hy_star_int hAfr
      · exact case_edge_frontier hP hPint hv hM_eq hV'_ext he₁ he₂ he₀ h12 h20 h01
          hF₁ hF₂ hF₀ h12f h20f h01f hv1 hv2 hv0 he1eq he2eq he0eq hw₁ hseg₁ hw₁_ext
          hu₁n hu₁m hu₂n hu₂m hu₀n hu₀m hy₀_e1 hy₀_w₁ ht1 hgen
          (fun t ht ↦ ⟨hact_v t ht, hact_V' t ht, hact_F1 t ht, hact_F2 t ht, hact_F0 t ht⟩)
          hy_star_int hAfr
      · exact case_edge_frontier hP hPint hv hM_eq hV'_ext he₂ he₀ he₁ h20 h01 h12
          hF₂ hF₀ hF₁ h20f h01f h12f hv2 hv0 hv1 he2eq he0eq he1eq hw₂ hseg₂ hw₂_ext
          hu₂n hu₂m hu₀n hu₀m hu₁n hu₁m hy₀_e2 hy₀_w₂ ht1 hgen
          (fun t ht ↦ ⟨hact_v t ht, hact_V' t ht, hact_F2 t ht, hact_F0 t ht, hact_F1 t ht⟩)
          hy_star_int hAfr
      · exact case_B2_facet_frontier hP hPint he₀ he₁ he₂ h01 h12 h20
          hF₀ hF₁ hF₂ h01f h20f hv0 hv1 hv2 he0eq he1eq he2eq
          hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m hy₀_int hy₀_F0 ht1 hgen
          (fun t ht ↦ ⟨hact_e0 t ht, hact_e1 t ht, hact_e2 t ht, hact_F0 t ht⟩)
          hy_star_int hAfr fun w hw hev ↦
          hy₀_nZ4 (Set.mem_biUnion (hS_ext_mem.mpr hw)
            (Set.mem_biUnion (by simp : u₀ ∈ ({u₀, u₁, u₂} : Finset _)) hev))
      · exact case_B2_facet_frontier hP hPint he₁ he₂ he₀ h12 h20 h01
          hF₁ hF₂ hF₀ h12f h01f hv1 hv2 hv0 he1eq he2eq he0eq
          hu₁n hu₁m hu₂n hu₂m hu₀n hu₀m hy₀_int hy₀_F1 ht1 hgen
          (fun t ht ↦ ⟨hact_e1 t ht, hact_e2 t ht, hact_e0 t ht, hact_F1 t ht⟩)
          hy_star_int hAfr fun w hw hev ↦
          hy₀_nZ4 (Set.mem_biUnion (hS_ext_mem.mpr hw)
            (Set.mem_biUnion (by simp : u₁ ∈ ({u₀, u₁, u₂} : Finset _)) hev))
      · exact case_B2_facet_frontier hP hPint he₂ he₀ he₁ h20 h01 h12
          hF₂ hF₀ hF₁ h20f h12f hv2 hv0 hv1 he2eq he0eq he1eq
          hu₂n hu₂m hu₀n hu₀m hu₁n hu₁m hy₀_int hy₀_F2 ht1 hgen
          (fun t ht ↦ ⟨hact_e2 t ht, hact_e0 t ht, hact_e1 t ht, hact_F2 t ht⟩)
          hy_star_int hAfr fun w hw hev ↦
          hy₀_nZ4 (Set.mem_biUnion (hS_ext_mem.mpr hw)
            (Set.mem_biUnion (by simp : u₂ ∈ ({u₀, u₁, u₂} : Finset _)) hev))
  · exact case_A_not_interior hP hPint hv hV'_ext hVv hF₀ hF₁ hF₂ h01f h12f h20f
      hv0 hv1 hv2 hy₀_int ht1 hgen
      (fun t ht ↦ ⟨hact_v t ht, hact_V' t ht, hact_F0 t ht, hact_F1 t ht, hact_F2 t ht⟩)
      hy_star_int fun G₁ G₂ hG₁ hG₂ hne hinter hev ↦
      hy₀_nZ3 (Set.mem_biUnion (hP.isPolytope.finite_facets.mem_toFinset.mpr hG₁)
        (Set.mem_biUnion (hP.isPolytope.finite_facets.mem_toFinset.mpr hG₂)
          (by simp [hne, hinter, hev])))

end NiceVertexTenNormals

section Corollaries

/-- Contrapositive of Theorem `\label{Thm10nicevertex}`: if `maxNormalCount P < 10`, then every
vertex of the simple 3D polytope `P` is skew. -/
theorem all_vertices_isSkewVertex_of_maxNormalCount_lt_ten
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) (hlt : maxNormalCount P < 10)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ) :
    IsSkewVertex P v :=
  (isSkewVertex_iff_not_isNiceVertex hP hPint hv).mpr fun hnice ↦
    not_lt_of_ge (maxNormalCount_ge_ten_of_isNiceVertex hP hPint hv hnice) hlt

private lemma sphericalAngle_symm (A B C : S2) : sphericalAngle A B C = sphericalAngle C B A := by
  rw [sphericalAngle_def, sphericalAngle_def, InnerProductGeometry.sphericalAngle_def,
    InnerProductGeometry.sphericalAngle_def, InnerProductGeometry.angle_comm]

/-- **Corollary `\label{Cor10normalsCriter}`**: if `P` is a simple 3D convex polytope with
nonempty interior and `maxNormalCount P < 10`, then every vertex `v` of `P` has:
1. exactly two incident acute dihedral angles;
2. an ordering `(e₀, e₁, e₂)` of its three incident edges (with opposite endpoints `w₀, w₁, w₂`)
   such that the dihedral angles at `e₀` and `e₂` are acute, the dihedral angle at `e₁` is obtuse,
   the planar angle `∠ w₁ v w₂` is acute, and the planar angles `∠ w₀ v w₁` and `∠ w₂ v w₀`
   (including the angle between the two acute dihedral edges `e₀` and `e₂`) are obtuse. -/
theorem cor_10normals_dihedral_planar_angles
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) (hlt : maxNormalCount P < 10)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ) :
    {E : Set (EuclideanSpace ℝ (Fin 3)) |
      Convex.IsEdge P E ∧ v ∈ E ∧ edgeDihedralAngle P E < π / 2}.ncard = 2 ∧
    ∃ (e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))) (w₀ w₁ w₂ : EuclideanSpace ℝ (Fin 3)),
      (Convex.IsEdge P e₀ ∧ v ∈ e₀) ∧ (Convex.IsEdge P e₁ ∧ v ∈ e₁) ∧
      (Convex.IsEdge P e₂ ∧ v ∈ e₂) ∧ e₀ ≠ e₁ ∧ e₁ ≠ e₂ ∧ e₂ ≠ e₀ ∧
      {E : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsEdge P E ∧ v ∈ E} = {e₀, e₁, e₂} ∧
      (w₀ ≠ v ∧ e₀ = segment ℝ v w₀) ∧ (w₁ ≠ v ∧ e₁ = segment ℝ v w₁) ∧
      (w₂ ≠ v ∧ e₂ = segment ℝ v w₂) ∧
      (edgeDihedralAngle P e₀ < π / 2 ∧ edgeDihedralAngle P e₂ < π / 2 ∧
        π / 2 < edgeDihedralAngle P e₁) ∧
      (∠ w₁ v w₂ < π / 2 ∧ π / 2 < ∠ w₀ v w₁ ∧ π / 2 < ∠ w₂ v w₀) := by
  have hsk : IsSkewVertex P v :=
    all_vertices_isSkewVertex_of_maxNormalCount_lt_ten hP hPint hlt hv
  obtain ⟨-, F₀, F₁, F₂, h01f, h12f, h20f, hfacets⟩ :=
    exists_three_facets_of_isSimplePolytope hP hPint hv
  obtain ⟨he₀, he₁, he₂, h01, h12, h20, hedges_eq, _⟩ :=
    exists_three_edges_of_isSimplePolytope hP hPint hv h01f h12f h20f hfacets
  let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
  have hT_sk : T.IsSkew := (isSkewVertex_iff_isSkew hP hPint hv he₀ he₁ he₂ h01 h12 h20).mp hsk
  have hcond := (T.satisfiesSkewConditions_def).mp (T.isSkew_iff_seven_conditions.mp hT_sk)
  have hperm : ∀ {ea eb ec : Set (EuclideanSpace ℝ (Fin 3))}
      (hea : Convex.IsEdge P ea ∧ v ∈ ea) (heb : Convex.IsEdge P eb ∧ v ∈ eb)
      (hec : Convex.IsEdge P ec ∧ v ∈ ec) (hab : ea ≠ eb) (hbc : eb ≠ ec) (hca : ec ≠ ea),
      SphericalTriangle.IsSkewOrdered (edgeUnitDir P ea v) (edgeUnitDir P eb v)
        (edgeUnitDir P ec v) →
      {E : Set (EuclideanSpace ℝ (Fin 3)) |
        Convex.IsEdge P E ∧ v ∈ E ∧ edgeDihedralAngle P E < π / 2}.ncard = 2 ∧
      ∃ (e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))) (w₀ w₁ w₂ : EuclideanSpace ℝ (Fin 3)),
        (Convex.IsEdge P e₀ ∧ v ∈ e₀) ∧ (Convex.IsEdge P e₁ ∧ v ∈ e₁) ∧
        (Convex.IsEdge P e₂ ∧ v ∈ e₂) ∧ e₀ ≠ e₁ ∧ e₁ ≠ e₂ ∧ e₂ ≠ e₀ ∧
        {E : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsEdge P E ∧ v ∈ E} = {e₀, e₁, e₂} ∧
        (w₀ ≠ v ∧ e₀ = segment ℝ v w₀) ∧ (w₁ ≠ v ∧ e₁ = segment ℝ v w₁) ∧
        (w₂ ≠ v ∧ e₂ = segment ℝ v w₂) ∧
        (edgeDihedralAngle P e₀ < π / 2 ∧ edgeDihedralAngle P e₂ < π / 2 ∧
          π / 2 < edgeDihedralAngle P e₁) ∧
        (∠ w₁ v w₂ < π / 2 ∧ π / 2 < ∠ w₀ v w₁ ∧ π / 2 < ∠ w₂ v w₀) := by
    intro ea eb ec hea heb hec hab hbc hca hord
    obtain ⟨wa, hwa, hsega, -⟩ :=
      (existsUnique_otherEndpoint_of_isEdge hP.isPolytope hea.1 hv hea.2).exists
    obtain ⟨wb, hwb, hsegb, -⟩ :=
      (existsUnique_otherEndpoint_of_isEdge hP.isPolytope heb.1 hv heb.2).exists
    obtain ⟨wc, hwc, hsegc, -⟩ :=
      (existsUnique_otherEndpoint_of_isEdge hP.isPolytope hec.1 hv hec.2).exists
    let T' := vertexSphericalTriangle hP hPint hv hea heb hec hab hbc hca
    obtain ⟨hdab, hdbc, hdca⟩ := sphericalDist_vertexSphericalTriangle_eq_angle hP hPint hv
      hea heb hec hab hbc hca hwa hsega hwb hsegb hwc hsegc
    obtain ⟨haa, hab', hac⟩ := sphericalAngle_vertexSphericalTriangle_eq_edgeDihedralAngle
      hP hPint hv hea heb hec hab hbc hca
    have hTA : T'.A = edgeUnitDir P ea v :=
      vertexSphericalTriangle_A hP hPint hv hea heb hec hab hbc hca
    have hTB : T'.B = edgeUnitDir P eb v :=
      vertexSphericalTriangle_B hP hPint hv hea heb hec hab hbc hca
    have hTC : T'.C = edgeUnitDir P ec v :=
      vertexSphericalTriangle_C hP hPint hv hea heb hec hab hbc hca
    rw [← hTA, ← hTB, ← hTC] at hord
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := (SphericalTriangle.isSkewOrdered_def _ _ _).mp hord
    rw [sphericalAngle_symm T'.A T'.B T'.C] at h3
    rw [sphericalAngle_symm T'.B T'.C T'.A] at h5
    rw [sphericalDist_comm T'.B T'.A] at h6
    have hd_a : edgeDihedralAngle P ea < π / 2 := haa ▸ h4
    have hd_b : π / 2 < edgeDihedralAngle P eb := hab' ▸ h3
    have hd_c : edgeDihedralAngle P ec < π / 2 := hac ▸ h5
    have hp_bc : ∠ wb v wc < π / 2 := hdbc ▸ h2
    have hp_ab : π / 2 < ∠ wa v wb := hdab ▸ h6
    have hp_ca : π / 2 < ∠ wc v wa := hdca ▸ h1
    have hset_all : {E : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsEdge P E ∧ v ∈ E} =
        {ea, eb, ec} := by
      have hsub_all : ∀ E, E ∈ ({ea, eb, ec} : Set (Set (EuclideanSpace ℝ (Fin 3)))) ↔
          E ∈ ({F₁ ∩ F₂, F₂ ∩ F₀, F₀ ∩ F₁} : Set (Set (EuclideanSpace ℝ (Fin 3)))) := by
        have hm : ∀ E, Convex.IsEdge P E ∧ v ∈ E →
            E ∈ ({F₁ ∩ F₂, F₂ ∩ F₀, F₀ ∩ F₁} : Set _) := fun E hE ↦ hedges_eq ▸ hE
        refine fun E ↦ ⟨fun h ↦ by
          rcases h with rfl | rfl | rfl; exacts [hm _ hea, hm _ heb, hm _ hec], fun h ↦ ?_⟩
        have hfin : ({F₁ ∩ F₂, F₂ ∩ F₀, F₀ ∩ F₁} : Set (Set (EuclideanSpace ℝ (Fin 3)))).Finite :=
          by simp
        have hsub : ({ea, eb, ec} : Set (Set (EuclideanSpace ℝ (Fin 3)))) ⊆
            {F₁ ∩ F₂, F₂ ∩ F₀, F₀ ∩ F₁} := by
          rintro E' (rfl | rfl | rfl); exacts [hm _ hea, hm _ heb, hm _ hec]
        have hcard : ({F₁ ∩ F₂, F₂ ∩ F₀, F₀ ∩ F₁} : Set (Set (EuclideanSpace ℝ (Fin 3)))).ncard ≤
            ({ea, eb, ec} : Set (Set (EuclideanSpace ℝ (Fin 3)))).ncard := by
          rw [Set.ncard_insert_of_notMem (by simp [h01, h20.symm]), Set.ncard_pair h12,
            Set.ncard_insert_of_notMem (by simp [hab, hca.symm]), Set.ncard_pair hbc]
        exact (Set.eq_of_subset_of_ncard_le hsub hcard hfin) ▸ h
      rw [hedges_eq]; ext E; exact (hsub_all E).symm
    have hacute_set : {E : Set (EuclideanSpace ℝ (Fin 3)) |
        Convex.IsEdge P E ∧ v ∈ E ∧ edgeDihedralAngle P E < π / 2} = {ea, ec} := by
      ext E
      have hE_iff : Convex.IsEdge P E ∧ v ∈ E ↔ E = ea ∨ E = eb ∨ E = ec := by
        change E ∈ {E | Convex.IsEdge P E ∧ v ∈ E} ↔ _; rw [hset_all]; simp
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hEe, hvE, hltE⟩
        rcases (hE_iff.mp ⟨hEe, hvE⟩) with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hltE (not_lt_of_gt hd_b)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hea.1, hea.2, hd_a⟩
        · exact ⟨hec.1, hec.2, hd_c⟩
    refine ⟨by rw [hacute_set, Set.ncard_pair hca.symm],
      ea, eb, ec, wa, wb, wc, hea, heb, hec, hab, hbc, hca, hset_all,
      ⟨hwa, hsega⟩, ⟨hwb, hsegb⟩, ⟨hwc, hsegc⟩, ⟨hd_a, hd_c, hd_b⟩, ⟨hp_bc, hp_ab, hp_ca⟩⟩
  simp only [T, vertexSphericalTriangle_A, vertexSphericalTriangle_B,
    vertexSphericalTriangle_C] at hcond
  rcases hcond with h | h | h | h | h | h
  · exact hperm he₀ he₁ he₂ h01 h12 h20 h
  · exact hperm he₀ he₂ he₁ h20.symm h12.symm h01.symm h
  · exact hperm he₁ he₀ he₂ h01.symm h20.symm h12.symm h
  · exact hperm he₁ he₂ he₀ h12 h20 h01 h
  · exact hperm he₂ he₀ he₁ h20 h01 h12 h
  · exact hperm he₂ he₁ he₀ h12.symm h01.symm h20.symm h

/-- **Concentric spheres corollary**: if a simple 3D convex polytope `P` satisfies
`closedBall c r ⊆ P ⊆ closedBall c (√2 * r)`, then `10 ≤ maxNormalCount P`. -/
theorem maxNormalCount_ge_ten_of_concentricSpheres
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (h_in : Metric.closedBall c r ⊆ P) (h_out : P ⊆ Metric.closedBall c (√2 * r)) :
    10 ≤ maxNormalCount P := by
  have hr_pos : 0 < r := by
    by_contra hr_le; push Not at hr_le
    obtain ⟨p, hp⟩ := hPint
    have hp_le : dist p c ≤ √2 * r := Metric.mem_closedBall.mp (h_out (interior_subset hp))
    rcases lt_or_eq_of_le hr_le with hr_neg | rfl
    · have : dist p c < 0 := lt_of_le_of_lt hp_le (mul_neg_of_pos_of_neg (by positivity) hr_neg)
      linarith [dist_nonneg (x := p) (y := c)]
    · rw [mul_zero] at hp_le
      have hPc : P ⊆ {c} := fun x hx ↦ by
        have hx0 := Metric.mem_closedBall.mp (h_out hx)
        rw [mul_zero] at hx0
        exact Set.mem_singleton_iff.mpr (dist_eq_zero.mp (le_antisymm hx0 dist_nonneg))
      obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
      let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have hmem1 : p + (r' / 2) • e0 ∈ P := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hr').le, he0, mul_one]; linarith
      have h1 := Set.mem_singleton_iff.mp (hPc (interior_subset hp))
      have h2 := Set.mem_singleton_iff.mp (hPc hmem1)
      have heq0 : (r' / 2) • e0 = 0 := by rw [← h1] at h2; exact add_eq_left.mp h2
      have := congrArg norm heq0
      rw [norm_smul, Real.norm_of_nonneg (half_pos hr').le, he0, mul_one, norm_zero] at this
      linarith
  by_contra hlt; push Not at hlt
  obtain ⟨v, hv⟩ := hP.isPolytope.isCompact.extremePoints_nonempty (hPint.mono interior_subset)
  obtain ⟨e₀, _, _, _, _, _, he₀, _, _, _, _, _, _, _, _, _, ⟨hd0, _⟩, _⟩ :=
    (cor_10normals_dihedral_planar_angles hP hPint hlt hv).2
  obtain ⟨F₁, F₂, hF₁, hF₂, hFne, he0eq, -⟩ :=
    existsUnique_facets_of_isEdge hP.isPolytope hPint he₀.1
  obtain ⟨u₁, ⟨hu₁n, hu₁m⟩, -⟩ := hP.isPolytope.existsUnique_unit_normal_of_isFacet hPint hF₁
  obtain ⟨u₂, ⟨hu₂n, hu₂m⟩, -⟩ := hP.isPolytope.existsUnique_unit_normal_of_isFacet hPint hF₂
  have hinner_neg : ⟪u₁, u₂⟫ < 0 :=
    (edgeDihedralAngle_lt_pi_div_two_iff hP.isPolytope hPint he₀.1 hF₁ hF₂ hFne
      (he0eq ▸ Set.inter_subset_left) (he0eq ▸ Set.inter_subset_right)
      hu₁n hu₁m hu₂n hu₂m).mp hd0
  have hv1 : v ∈ F₁ := (he0eq ▸ Set.inter_subset_left) he₀.2
  have hv2 : v ∈ F₂ := (he0eq ▸ Set.inter_subset_right) he₀.2
  have hcu1 : c + r • u₁ ∈ P := h_in <| Metric.mem_closedBall.mpr <| by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le,
      hu₁n, mul_one]
  have hcu2 : c + r • u₂ ∈ P := h_in <| Metric.mem_closedBall.mpr <| by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le,
      hu₂n, mul_one]
  have hr1 : r ≤ ⟪v - c, u₁⟫ := by
    have h := (hu₁m hv1).2 (c + r • u₁) hcu1
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₁n, one_pow,
      mul_one] at h
    rw [inner_sub_left]; linarith
  have hr2 : r ≤ ⟪v - c, u₂⟫ := by
    have h := (hu₂m hv2).2 (c + r • u₂) hcu2
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₂n, one_pow,
      mul_one] at h
    rw [inner_sub_left]; linarith
  have hsum_ge : 2 * r ≤ ⟪v - c, u₁ + u₂⟫ := by rw [inner_add_right]; linarith
  have hvc_sq : ‖v - c‖ ^ 2 ≤ 2 * r ^ 2 := by
    have hvc : ‖v - c‖ ≤ √2 * r := by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp (h_out (extremePoints_subset hv))
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hvc 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at h1
  have hu_sq : ‖u₁ + u₂‖ ^ 2 < 2 := by
    rw [norm_add_sq_real, hu₁n, hu₂n]; linarith
  have hcs := le_trans hsum_ge (real_inner_le_norm (v - c) (u₁ + u₂))
  have hsq_le : (2 * r) ^ 2 ≤ (‖v - c‖ * ‖u₁ + u₂‖) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hcs 2
  rw [mul_pow] at hsq_le
  have hprod_lt : ‖v - c‖ ^ 2 * ‖u₁ + u₂‖ ^ 2 < 2 * r ^ 2 * 2 := by
    rcases eq_or_lt_of_le (sq_nonneg ‖v - c‖) with h0 | hpos
    · rw [← h0, zero_mul]; positivity
    · calc ‖v - c‖ ^ 2 * ‖u₁ + u₂‖ ^ 2 < ‖v - c‖ ^ 2 * 2 := mul_lt_mul_of_pos_left hu_sq hpos
        _ ≤ (2 * r ^ 2) * 2 := by nlinarith
  linarith

/-- **Boundary-annulus concentric spheres corollary**: if `c ∈ P` and every point of `frontier P`
lies between concentric spheres around `c` of radii `r` and `√2 * r`, then
`10 ≤ maxNormalCount P`. -/
theorem maxNormalCount_ge_ten_of_frontier_annulus
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hcP : c ∈ P)
    (hfr : ∀ x ∈ frontier P, r ≤ dist x c ∧ dist x c ≤ √2 * r) :
    10 ≤ maxNormalCount P := by
  have hcl : closure P = P := hP.isPolytope.isCompact.isClosed.closure_eq
  have hext_fr : ∀ w ∈ P.extremePoints ℝ, w ∈ frontier P := fun w hw ↦
    ⟨hcl.symm ▸ subset_closure (extremePoints_subset hw), extremePoint_notMem_interior' hw⟩
  have hr_pos : 0 < r := by
    obtain ⟨v, hv⟩ := hP.isPolytope.isCompact.extremePoints_nonempty (hPint.mono interior_subset)
    obtain ⟨_, _, _, _, _, _, w₀, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, ⟨hw₀, _, hw₀_ext⟩, -⟩ := simpleVertex_local_setup hP hPint hv
    have hsqrt2 : (0 : ℝ) < √2 := by positivity
    by_cases hvc : v = c
    · have hle := (hfr w₀ (hext_fr w₀ hw₀_ext)).2
      have hpos : 0 < dist w₀ c := dist_pos.mpr (hvc ▸ hw₀)
      nlinarith
    · have hle := (hfr v (hext_fr v hv)).2
      have hpos : 0 < dist v c := dist_pos.mpr hvc
      nlinarith
  have h_in : Metric.closedBall c r ⊆ P := by
    rw [← closure_ball c hr_pos.ne']
    refine closure_minimal (fun y hy ↦ ?_) hP.isPolytope.isCompact.isClosed
    by_contra hy_nP
    let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (1 - t) • c + t • y
    have hf_cont : Continuous f :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let S : Set ℝ := Icc (0 : ℝ) 1 ∩ f ⁻¹' P
    have hS_cpt : IsCompact S :=
      isCompact_Icc.inter_right (hP.isPolytope.isCompact.isClosed.preimage hf_cont)
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa [f] using hcP⟩
    let t₀ := sSup S
    have ht₀ : t₀ ∈ S := hS_cpt.isClosed.csSup_mem ⟨0, h0S⟩ hS_cpt.bddAbove
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀.1.2 fun h1 ↦ by
      have : f 1 ∈ P := h1 ▸ ht₀.2
      dsimp [f] at this
      rw [sub_self, zero_smul, zero_add, one_smul] at this
      exact hy_nP this
    have ht₀_nint : f t₀ ∉ interior P := fun ht₀_int ↦ by
      obtain ⟨t, ht_gt, ht_lt1, ht_mem⟩ :=
        (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi t₀))
          (Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds ht₀_lt1))
            ((hf_cont.continuousAt (x := t₀)).tendsto.mono_left nhdsWithin_le_nhds |>.eventually
              (isOpen_interior.mem_nhds ht₀_int)))).exists
      have htS : t ∈ S :=
        ⟨⟨(ht₀.1.1.trans (mem_Ioi.mp ht_gt).le), (mem_Iio.mp ht_lt1).le⟩,
          interior_subset (s := P) ht_mem⟩
      exact not_lt_of_ge (le_csSup hS_cpt.bddAbove htS) (mem_Ioi.mp ht_gt)
    have ht₀_fr : f t₀ ∈ frontier P :=
      ⟨hcl.symm ▸ subset_closure (show f t₀ ∈ P from ht₀.2), ht₀_nint⟩
    have hle_r := (hfr (f t₀) ht₀_fr).1
    have hdist_f : dist (f t₀) c = t₀ * dist y c := by
      rw [dist_eq_norm, dist_eq_norm]
      have hdiff : f t₀ - c = t₀ • (y - c) := by dsimp [f]; module
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht₀.1.1]
    have hy_lt : dist y c < r := Metric.mem_ball.mp hy
    have hmul : t₀ * dist y c ≤ 1 * dist y c := mul_le_mul_of_nonneg_right ht₀.1.2 dist_nonneg
    linarith
  have h_out : P ⊆ Metric.closedBall c (√2 * r) := by
    rw [hP.isPolytope.convexHull_extremePoints]
    exact convexHull_min (fun w hw ↦ Metric.mem_closedBall.mpr (hfr w (hext_fr w hw)).2)
      (convex_closedBall c (√2 * r))
  exact maxNormalCount_ge_ten_of_concentricSpheres hP hPint h_in h_out

/-- **Corollary `\label{Cor10normalsCriter2}`**: if `P` is a simple 3D convex polytope with
nonempty interior and `maxNormalCount P < 10`, then the outer normal fan of `P` yields a tiling
of the sphere `S²` into skew spherical triangles:
1. the outer normal cones of the vertices cover `S²`;
2. distinct vertices have disjoint spherical interiors of their outer normal cones on `S²`;
3. at every vertex `v`, `Convex.normalCone P {v}` is the pointed conical hull of the three
   outward unit facet normals `(u₀, u₁, u₂)` at `v`, and `outerNormalTriangle` is skew. -/
theorem cor_10normals_outerNormalFan_skew
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) (hlt : maxNormalCount P < 10) :
    (∀ x : S2, ∃ v ∈ P.extremePoints ℝ, x.1 ∈ Convex.normalCone P {v}) ∧
    (∀ v₁ ∈ P.extremePoints ℝ, ∀ v₂ ∈ P.extremePoints ℝ, v₁ ≠ v₂ →
      Disjoint (interior {x : S2 | x.1 ∈ Convex.normalCone P {v₁}})
        (interior {x : S2 | x.1 ∈ Convex.normalCone P {v₂}})) ∧
    (∀ v (hv : v ∈ P.extremePoints ℝ),
      ∃ (F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3)))
        (hF₀ : Convex.IsFacet P F₀) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
        (h01 : F₀ ≠ F₁) (h12 : F₁ ≠ F₂) (h20 : F₂ ≠ F₀)
        (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
        (u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3))
        (hu₀n : ‖u₀‖ = 1) (hu₀m : u₀ ∈ Convex.normalCone P F₀)
        (hu₁n : ‖u₁‖ = 1) (hu₁m : u₁ ∈ Convex.normalCone P F₁)
        (hu₂n : ‖u₂‖ = 1) (hu₂m : u₂ ∈ Convex.normalCone P F₂),
        Convex.normalCone P {v} =
          (PointedCone.hull ℝ {u₀, u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        (outerNormalTriangle hP hPint hv hF₀ hF₁ hF₂ h01 h12 h20 hv0 hv1 hv2
          hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m).IsSkew) := by
  refine ⟨fun x ↦ ?_, fun v₁ hv₁ v₂ hv₂ hne ↦ ?_, fun v hv ↦ ?_⟩
  · have hPne : P.Nonempty := hPint.mono interior_subset
    have hFne : (Convex.supportFaceSet P x.1).Nonempty :=
      Convex.supportFaceSet_nonempty hP.isPolytope.isCompact hPne x.1
    have hFcpt : IsCompact (Convex.supportFaceSet P x.1) :=
      Convex.isCompact_supportFaceSet hP.isPolytope.isCompact x.1
    obtain ⟨v, hv⟩ := hFcpt.extremePoints_nonempty hFne
    have hv_eq : v ∈ P.extremePoints ℝ ∩ Convex.supportFaceSet P x.1 :=
      (Convex.isFace_supportFaceSet P x.1).extremePoints_eq ▸ hv
    exact ⟨v, hv_eq.1, Convex.mem_normalCone_iff.mpr (Set.singleton_subset_iff.mpr hv_eq.2)⟩
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hm₁ : x.1 ∈ Convex.normalCone P {v₁} :=
      interior_subset (s := {y : S2 | y.1 ∈ Convex.normalCone P {v₁}}) hx₁
    have hm₂ : x.1 ∈ Convex.normalCone P {v₂} :=
      interior_subset (s := {y : S2 | y.1 ∈ Convex.normalCone P {v₂}}) hx₂
    have h12 : ⟪v₂, x.1⟫ ≤ ⟪v₁, x.1⟫ := (hm₁ rfl).2 v₂ (extremePoints_subset hv₂)
    have h21 : ⟪v₁, x.1⟫ ≤ ⟪v₂, x.1⟫ := (hm₂ rfl).2 v₁ (extremePoints_subset hv₁)
    have horth : ⟪v₂ - v₁, x.1⟫ = 0 := by rw [inner_sub_left]; linarith
    have hd_ne : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    let dir (t : ℝ) : EuclideanSpace ℝ (Fin 3) := x.1 + t • (v₂ - v₁)
    have hdir_ne (t : ℝ) : dir t ≠ 0 := fun h0 ↦ by
      have hsq : ‖dir t‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
      have hcalc : ‖dir t‖ ^ 2 = 1 + t ^ 2 * ‖v₂ - v₁‖ ^ 2 := by
        dsimp [dir]
        rw [norm_add_sq_real, norm_s2 x, real_inner_smul_right,
          real_inner_comm (v₂ - v₁) x.1, horth, mul_zero, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        ring
      nlinarith [sq_nonneg t, sq_nonneg ‖v₂ - v₁‖]
    let path (t : ℝ) : S2 := normalizeS2 (dir t) (hdir_ne t)
    have hpath_cont : Continuous path := by
      refine Continuous.subtype_mk ?_ _
      have hdir_cont : Continuous dir :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hcoe : (fun t ↦ (path t).1) = fun t ↦ ‖dir t‖⁻¹ • dir t :=
        funext fun t ↦ normalizeS2_val _ _
      rw [hcoe]
      exact (hdir_cont.norm.inv₀ fun t ↦ norm_ne_zero_iff.mpr (hdir_ne t)).smul hdir_cont
    have hpath0 : path 0 = x := by
      apply Subtype.ext
      have h0 : dir 0 = x.1 := by simp [dir]
      dsimp [path]
      rw [normalizeS2_val, h0, norm_s2 x, inv_one, one_smul]
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), path t ∈ {y : S2 | y.1 ∈ Convex.normalCone P {v₁}} :=
      (hpath_cont.continuousAt (x := (0 : ℝ))).eventually
        (hpath0.symm ▸ mem_interior_iff_mem_nhds.mp hx₁)
    obtain ⟨t, ht_mem, ht_pos⟩ :=
      (Filter.Eventually.and (hev.filter_mono nhdsWithin_le_nhds)
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    replace ht_pos : 0 < t := mem_Ioi.mp ht_pos
    have hle_t : ⟪v₂ - v₁, (path t).1⟫ ≤ 0 := by
      rw [inner_sub_left, sub_nonpos]
      exact (ht_mem rfl).2 v₂ (extremePoints_subset hv₂)
    have hgt_t : 0 < ⟪v₂ - v₁, (path t).1⟫ := by
      change 0 < ⟪v₂ - v₁, (normalizeS2 (dir t) (hdir_ne t)).1⟫
      rw [inner_normalizeS2_right]
      refine div_pos ?_ (norm_pos_iff.mpr (hdir_ne t))
      dsimp [dir]
      rw [inner_add_right, real_inner_smul_right, horth, zero_add, real_inner_self_eq_norm_sq]
      exact mul_pos ht_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd_ne))
    linarith
  · obtain ⟨F₀, F₁, F₂, e₀, e₁, e₂, w₀, w₁, w₂, u₀, u₁, u₂,
      hF₀, hF₁, hF₂, h01f, h12f, h20f, hv0, hv1, hv2, he₀, he₁, he₂, h01, h12, h20,
      he0eq, he1eq, he2eq, _, _, _, _, ⟨hu₀n, hu₀m⟩, ⟨hu₁n, hu₁m⟩, ⟨hu₂n, hu₂m⟩⟩ :=
      simpleVertex_local_setup hP hPint hv
    let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    let OT := outerNormalTriangle hP hPint hv hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2
      hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
    obtain ⟨hcone, _⟩ := innerNormalCone_singleton_simpleVertex hP hPint hv he₀ he₁ he₂
      h01 h12 h20 hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq
      hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
    obtain ⟨⟨hA0, hA1, hA2⟩, ⟨hB0, hB1, hB2⟩, ⟨hC0, hC1, hC2⟩⟩ :=
      simpleVertex_dual_pairing hP hPint hv he₀ he₁ he₂ h01 h12 h20 hF₀ hF₁ hF₂
        h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
    have hpd_eq := polarDual_vertexSphericalTriangle_eq_neg_outerNormalTriangle hP hPint hv
      he₀ he₁ he₂ h01 h12 h20 hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq
      hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
    obtain ⟨hpdA, hpdB, hpdC⟩ := polarDual_vertexSphericalTriangle hP hPint hv he₀ he₁ he₂
      h01 h12 h20 hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq
      hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
    have hOTA : OT.A.1 = u₀ := by
      have h := congrArg (fun S ↦ S.A.1) hpd_eq
      change T.polarDual.A.1 = (negSphericalTriangle OT).A.1 at h
      rw [hpdA, negSphericalTriangle_A] at h
      exact neg_inj.mp h.symm
    have hOTB : OT.B.1 = u₁ := by
      have h := congrArg (fun S ↦ S.B.1) hpd_eq
      change T.polarDual.B.1 = (negSphericalTriangle OT).B.1 at h
      rw [hpdB, negSphericalTriangle_B] at h
      exact neg_inj.mp h.symm
    have hOTC : OT.C.1 = u₂ := by
      have h := congrArg (fun S ↦ S.C.1) hpd_eq
      change T.polarDual.C.1 = (negSphericalTriangle OT).C.1 at h
      rw [hpdC, negSphericalTriangle_C] at h
      exact neg_inj.mp h.symm
    have hli : LinearIndependent ℝ ![u₀, u₁, u₂] :=
      (show ![OT.A.1, OT.B.1, OT.C.1] = ![u₀, u₁, u₂] by rw [hOTA, hOTB, hOTC]) ▸
        OT.linearIndependent
    let bas := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hcone_eq : Convex.normalCone P {v} =
        (PointedCone.hull ℝ {u₀, u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) := by
      refine Subset.antisymm ?_ ?_
      · intro w hw
        have hnw : -w ∈ innerNormalCone P {v} := by
          rw [innerNormalCone_def, Set.mem_neg, neg_neg]; exact hw
        rw [hcone] at hnw
        obtain ⟨hnA, hnB, hnC⟩ := hnw
        have hrep := (bas.sum_repr w).symm
        rw [Fin.sum_univ_three, show bas 0 = u₀ by simp [bas],
          show bas 1 = u₁ by simp [bas], show bas 2 = u₂ by simp [bas]] at hrep
        set c₀ := bas.repr w 0; set c₁ := bas.repr w 1; set c₂ := bas.repr w 2
        have hneg_rep : -w = c₀ • (-u₀) + c₁ • (-u₁) + c₂ • (-u₂) := by
          calc -w = -(c₀ • u₀ + c₁ • u₁ + c₂ • u₂) := by rw [← hrep]
            _ = c₀ • (-u₀) + c₁ • (-u₁) + c₂ • (-u₂) := by module
        have hc₀ : 0 ≤ c₀ := by
          have hid : ⟪T.A.1, -w⟫ = c₀ * ⟪T.A.1, -u₀⟫ := by
            rw [hneg_rep, inner_add_right, inner_add_right, real_inner_smul_right,
              real_inner_smul_right, real_inner_smul_right, hA1, hA2, mul_zero, mul_zero,
              add_zero, add_zero]
          exact nonneg_of_mul_nonneg_left (hid ▸ hnA) hA0
        have hc₁ : 0 ≤ c₁ := by
          have hid : ⟪T.B.1, -w⟫ = c₁ * ⟪T.B.1, -u₁⟫ := by
            rw [hneg_rep, inner_add_right, inner_add_right, real_inner_smul_right,
              real_inner_smul_right, real_inner_smul_right, hB0, hB2, mul_zero, mul_zero,
              zero_add, add_zero]
          exact nonneg_of_mul_nonneg_left (hid ▸ hnB) hB1
        have hc₂ : 0 ≤ c₂ := by
          have hid : ⟪T.C.1, -w⟫ = c₂ * ⟪T.C.1, -u₂⟫ := by
            rw [hneg_rep, inner_add_right, inner_add_right, real_inner_smul_right,
              real_inner_smul_right, real_inner_smul_right, hC0, hC1, mul_zero, mul_zero,
              zero_add, zero_add]
          exact nonneg_of_mul_nonneg_left (hid ▸ hnC) hC2
        have hm0 : u₀ ∈ PointedCone.hull ℝ ({u₀, u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) :=
          Submodule.subset_span (Set.mem_insert _ _)
        have hm1 : u₁ ∈ PointedCone.hull ℝ ({u₀, u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) :=
          Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        have hm2 : u₂ ∈ PointedCone.hull ℝ ({u₀, u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) :=
          Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
        have hmem := (PointedCone.hull ℝ ({u₀, u₁, u₂} : Set _)).add_mem
          ((PointedCone.hull ℝ ({u₀, u₁, u₂} : Set _)).add_mem
            (Submodule.smul_mem _ (⟨c₀, hc₀⟩ : Nonneg ℝ) hm0)
            (Submodule.smul_mem _ (⟨c₁, hc₁⟩ : Nonneg ℝ) hm1))
          (Submodule.smul_mem _ (⟨c₂, hc₂⟩ : Nonneg ℝ) hm2)
        simpa [← hrep] using hmem
      · let C : PointedCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
          { carrier := Convex.normalCone P {v}
            zero_mem' :=
              Convex.zero_mem_normalCone (Set.singleton_subset_iff.mpr (extremePoints_subset hv))
            add_mem' := fun hx hy ↦ Convex.add_mem_normalCone hx hy
            smul_mem' := fun r _ hx ↦ Convex.smul_mem_normalCone r.2 hx }
        exact (Submodule.span_le (p := C)).mpr fun z hz ↦ by
          rcases hz with rfl | rfl | rfl
          · exact Convex.normalCone_antitone P (Set.singleton_subset_iff.mpr hv0) hu₀m
          · exact Convex.normalCone_antitone P (Set.singleton_subset_iff.mpr hv1) hu₁m
          · exact Convex.normalCone_antitone P (Set.singleton_subset_iff.mpr hv2) hu₂m
    have hsk_OT : OT.IsSkew :=
      (isSkew_outerNormalTriangle_iff_isSkewVertex hP hPint hv hF₀ hF₁ hF₂ h01f h12f h20f
        hv0 hv1 hv2 hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m).mpr
        (all_vertices_isSkewVertex_of_maxNormalCount_lt_ten hP hPint hlt hv)
    exact ⟨F₀, F₁, F₂, hF₀, hF₁, hF₂, h01f, h12f, h20f, hv0, hv1, hv2,
      u₀, u₁, u₂, hu₀n, hu₀m, hu₁n, hu₁m, hu₂n, hu₂m, hcone_eq, hsk_OT⟩

end Corollaries

end Papers.arxiv_2406_01773
