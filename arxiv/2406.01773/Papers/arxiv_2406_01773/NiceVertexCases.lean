module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nasonov, Gaiane Panina, Dirk Siersma,
   "Concurrent normals problem for convex polytopes and Euclidean distance degree",
   arXiv:2406.01773, https://arxiv.org/licenses/by/4.0/, provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
   Source: https://arxiv.org/abs/2406.01773.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01773.SimplePolytopes3D

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Section 5 Ray-Tracing Case Analysis for Nice Vertices

Auxiliary geometric lemmas, measure-zero avoidance lemmas, ray-continuity lemmas, and the
ray-termination case lemmas (`case_A_not_interior`, `case_B1_other_frontier`,
`case_B2_vertex_v_absurd`, `case_edge_frontier`, `case_B2_facet_frontier`) supporting the proof
of Theorem `\label{Thm10nicevertex}` (`maxNormalCount_ge_ten_of_isNiceVertex`) in
`SimplePolytopes3DApplications.lean`, under standard Lean axioms.

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v1`), Section 5:
- Lines 777–818: ray-termination cases (1), (2), (3a), (3b).
-/

public section

open Set Filter Topology Real InnerProductGeometry MeasureTheory
open scoped Pointwise RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2406_01773

section NiceVertexCases

/-- Halfspace monotonicity for affine linear functionals centered at `v₀`. -/
theorem convex_inner_sub_nonneg' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v₀ w : E) : Convex ℝ {p : E | 0 ≤ ⟪p - v₀, w⟫} := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
  change 0 ≤ ⟪(a • p₁ + b • p₂) - v₀, w⟫
  have hdiff : (a • p₁ + b • p₂) - v₀ = a • (p₁ - v₀) + b • (p₂ - v₀) := calc
    (a • p₁ + b • p₂) - v₀ = (a • p₁ + b • p₂) - (a + b) • v₀ := by rw [hab, one_smul]
    _ = a • (p₁ - v₀) + b • (p₂ - v₀) := by module
  rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂)

private lemma vectorSpan_insert_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v x₀ : E) (L : Set E) (hx₀ : x₀ ∈ L) :
    vectorSpan ℝ (insert v L) ≤ Submodule.span ℝ {v - x₀} ⊔ vectorSpan ℝ L := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  dsimp only; rw [vsub_eq_sub]
  have hmem : ∀ z ∈ insert v L, z - x₀ ∈ Submodule.span ℝ {v - x₀} ⊔ vectorSpan ℝ L := by
    rintro z (rfl | hzL)
    · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_right (vsub_mem_vectorSpan ℝ hzL hx₀)
  rw [show a - b = (a - x₀) - (b - x₀) by abel]
  exact Submodule.sub_mem _ (hmem a ha) (hmem b hb)

private lemma finrank_span_singleton_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : Module.finrank ℝ (Submodule.span ℝ {x}) ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
  · rw [finrank_span_singleton hx]

/-- Inserting a point `v` into a nonempty set `L` with `finrank (vectorSpan ℝ L) ≤ 1` yields a
measure-zero affine span in `ℝ³`. -/
theorem measure_affineSpan_insert_eq_zero_of_finrank_le_one
    {v : EuclideanSpace ℝ (Fin 3)} {L : Set (EuclideanSpace ℝ (Fin 3))}
    (hL : L.Nonempty) (hdim : Module.finrank ℝ (vectorSpan ℝ L) ≤ 1) :
    volume (affineSpan ℝ (insert v L) : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
  obtain ⟨x₀, hx₀⟩ := hL
  have hle := vectorSpan_insert_le v x₀ L hx₀
  have hfin : Module.finrank ℝ (vectorSpan ℝ (insert v L)) ≤ 2 := by
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_le_finrank_add_finrank
      (Submodule.span ℝ {v - x₀}) (vectorSpan ℝ L)
    have h3 := finrank_span_singleton_le_one (v - x₀)
    omega
  have hne_top : affineSpan ℝ (insert v L) ≠ ⊤ := fun htop ↦ by
    have h4 : Module.finrank ℝ (vectorSpan ℝ (insert v L)) = 3 := by
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
        finrank_euclideanSpace_fin]
    omega
  exact Measure.addHaar_affineSubspace volume (affineSpan ℝ (insert v L)) hne_top

private lemma eq_of_isFacet_subset' {P F G : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hF : Convex.IsFacet P F) (hG : Convex.IsFacet P G)
    (hsub : F ⊆ G) : F = G := by
  by_contra hne
  have hlt := TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
    (hF.isFace.convex hP.convex) hF.nonempty hsub (Set.disjoint_left.mpr fun _ hxF hxG ↦
      hne ((hF.isFace.mono hG.isFace.subset hsub).eq_of_mem_intrinsicInterior
        (intrinsicInterior_subset hxF) hxG))
  have h1 := hF.finrank_vectorSpan; have h2 := hG.finrank_vectorSpan; omega

/-- The intersection of two distinct facets of a 3D polytope has vector span of dimension at
most `1`. -/
theorem finrank_vectorSpan_facet_inter_le_one {P G₁ G₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hG₁ : Convex.IsFacet P G₁) (hG₂ : Convex.IsFacet P G₂)
    (hne : G₁ ≠ G₂) :
    Module.finrank ℝ (vectorSpan ℝ (G₁ ∩ G₂)) ≤ 1 := by
  by_cases hne_inter : (G₁ ∩ G₂).Nonempty
  · have hface : Convex.IsFace G₁ (G₁ ∩ G₂) :=
      (hG₁.isFace.inter hG₂.isFace).mono hG₁.isFace.subset Set.inter_subset_left
    have hneG : G₁ ∩ G₂ ≠ G₁ := fun heq ↦
      hne (eq_of_isFacet_subset' hP hG₁ hG₂ (Set.inter_eq_left.mp heq))
    have hlt := Convex.affineDim_lt_of_isFace_ne (hG₁.isFace.convex hP.convex) hface hne_inter hneG
    rw [Convex.affineDim_def, Convex.affineDim_def] at hlt
    have hdimG₁ := hG₁.finrank_vectorSpan
    have h3 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
    have hle : Module.finrank ℝ (vectorSpan ℝ P) ≤ 3 := by
      simpa [h3] using Submodule.finrank_le (vectorSpan ℝ P)
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne_inter, vectorSpan_empty, finrank_bot]
    exact zero_le_one

/-- Continuity of orthogonal projection onto the affine span of a nonempty set `F`. -/
theorem continuous_faceOrthProj' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Set E} (hF : F.Nonempty) :
    Continuous (faceOrthProj F) := by
  have ⟨z₀, hz₀⟩ := hF
  have heq : faceOrthProj F = fun y ↦ z₀ + (vectorSpan ℝ F).starProjection (y - z₀) :=
    funext (faceOrthProj_eq_add_starProjection hF (subset_affineSpan ℝ F hz₀))
  rw [heq]
  exact continuous_const.add
    ((vectorSpan ℝ F).starProjection.continuous.comp (continuous_id.sub continuous_const))

/-- A 3D polytope with nonempty interior has full-dimensional vector span (`finrank = 3`). -/
theorem dim_vectorSpan_three' {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hPint : (interior P).Nonempty) : Module.finrank ℝ (vectorSpan ℝ P) = 3 := by
  have htop : affineSpan ℝ P = ⊤ :=
    top_le_iff.mp ((isOpen_interior.affineSpan_eq_top hPint) ▸ affineSpan_mono ℝ interior_subset)
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin]

/-- Every edge `E` of a 3D polytope with nonempty interior is a proper face of Morse index `1`. -/
theorem isEdge_properFace_morse {P E : Set (EuclideanSpace ℝ (Fin 3))}
    (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E) :
    E ∈ properFaces P ∧ morseIndexOfFace 3 E = 1 := by
  obtain ⟨hFace, hEne, hEdim⟩ := Convex.isKFace_iff.mp (Convex.isEdge_iff.mp hE)
  have hdim1 : Module.finrank ℝ (vectorSpan ℝ E) = 1 := by rwa [Convex.affineDim_def] at hEdim
  have hdimP := dim_vectorSpan_three' hPint
  exact ⟨mem_properFaces_iff.mpr ⟨hFace, hEne, fun h ↦ by rw [h, hdimP] at hdim1; omega⟩,
    by rw [morseIndexOfFace_def, hdim1]⟩

/-- Every facet `F` of `P` lies in `properFaces P`. -/
theorem isFacet_properFace {P F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : Convex.IsFacet P F) : F ∈ properFaces P :=
  mem_properFaces_iff.mpr ⟨hF.isFace, hF.nonempty, hF.ne⟩

/-- An extreme point of `P` cannot belong to `interior P`. -/
theorem extremePoint_notMem_interior' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {P : Set E} {v : E} (hv : v ∈ P.extremePoints ℝ) : v ∉ interior P := by
  intro hv_int
  obtain ⟨w, hwne⟩ := exists_ne (0 : E)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v hv_int
  let ε : ℝ := r / (2 * ‖w‖)
  have hε : 0 < ε := div_pos hr (mul_pos zero_lt_two (norm_pos_iff.mpr hwne))
  have hmem : ∀ s : ℝ, |s| = ε → v + s • w ∈ P := fun s hs ↦ interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs]
    have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hwne
    calc r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp
      _ < r := by linarith
  have heq := hv.2 (hmem ε (abs_of_pos hε)) (hmem (-ε) (by rw [abs_neg, abs_of_pos hε]))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  exact hwne ((smul_eq_zero.mp (by simpa using sub_eq_zero.mpr heq)).resolve_left hε.ne')

private lemma intrinsicInterior_neg' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) : intrinsicInterior ℝ (-S) = -intrinsicInterior ℝ S := by
  let φ : E ≃ᴬ[ℝ] E :=
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv.toContinuousAffineEquiv
  have himg (T : Set E) : φ '' T = -T := by ext x; simp [φ]
  rw [← himg S, ContinuousAffineEquiv.intrinsicInterior_image, himg]

private lemma mem_intrinsicInterior_ray_neg_unit {P F : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hF : Convex.IsFacet P F)
    {u : EuclideanSpace ℝ (Fin 3)} (hun : ‖u‖ = 1) (hum : u ∈ Convex.normalCone P F)
    {s : ℝ} (hs : 0 < s) : s • (-u) ∈ intrinsicInterior ℝ (innerNormalCone P F) := by
  rw [innerNormalCone_def, intrinsicInterior_neg', Set.mem_neg, smul_neg, neg_neg,
    hP.mem_intrinsicInterior_normalCone_iff hF.isFace hF.nonempty,
    Convex.supportFaceSet_smul_dir_of_pos P u hs]
  exact (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hun hum).1

/-- Pulling back membership in `affineSpan ℝ S` along a ray from `v`. -/
theorem ray_mem_affineSpan_insert {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v y₀ y_star : E} {t_star : ℝ} (ht0 : t_star ≠ 0) (hy : y_star = v + t_star • (y₀ - v))
    {S : Set E} (hv : v ∈ affineSpan ℝ S) (hys : y_star ∈ affineSpan ℝ S) :
    y₀ ∈ affineSpan ℝ S := by
  have h1 : y₀ = (t_star⁻¹ • (y_star - v)) +ᵥ v := by
    rw [hy, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0, one_smul, vadd_eq_add]
    abel
  rw [h1]
  exact AffineSubspace.vadd_mem_of_mem_direction
    ((affineSpan ℝ S).direction.smul_mem _ (AffineSubspace.vsub_mem_direction hys hv)) hv

private lemma vectorSpan_segment' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : vectorSpan ℝ (segment ℝ a b) = Submodule.span ℝ {b - a} := by
  rw [← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem a (Set.mem_singleton b))
      (Set.mem_insert a {b}))))
  rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩; dsimp only
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp
  · rw [vsub_eq_sub, show x - y = -(y - x) by abel]
    exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))
  · exact Submodule.subset_span (Set.mem_singleton _)
  · simp

/-- Explicit formula for `faceOrthProj e y` when `e = segment ℝ v w`. -/
theorem faceOrthProj_edge_eq' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {e : Set E} {v w : E} (hw : w ≠ v) (hseg : e = segment ℝ v w)
    (y : E) :
    let d : E := ‖w - v‖⁻¹ • (w - v)
    faceOrthProj e y = v + ⟪y - v, d⟫ • d := by
  dsimp only; set d : E := ‖w - v‖⁻¹ • (w - v)
  have hne : w - v ≠ 0 := sub_ne_zero.mpr hw
  have hd_norm : ‖d‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hv_mem : v ∈ e := hseg ▸ left_mem_segment ℝ v w
  have hd_mem : d ∈ vectorSpan ℝ e :=
    (vectorSpan ℝ e).smul_mem _ (vsub_mem_vectorSpan ℝ (hseg ▸ right_mem_segment ℝ v w) hv_mem)
  have hspan_eq : vectorSpan ℝ e = Submodule.span ℝ {d} := by
    rw [hseg, vectorSpan_segment']
    refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.mem_span_singleton.mpr ⟨‖w - v‖, by
          dsimp [d]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]⟩)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))))
  refine faceOrthProj_eq_of_mem_affineSpan_of_orthogonal ⟨v, hv_mem⟩
    (by rw [show v + ⟪y - v, d⟫ • d = ⟪y - v, d⟫ • d +ᵥ v by rw [vadd_eq_add, add_comm]]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (direction_affineSpan ℝ e ▸ (vectorSpan ℝ e).smul_mem _ hd_mem)
          (subset_affineSpan ℝ e hv_mem)) ?_
  rw [hspan_eq, Submodule.mem_orthogonal_singleton_iff_inner_left,
    show y - (v + ⟪y - v, d⟫ • d) = (y - v) - ⟪y - v, d⟫ • d by abel,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd_norm, one_pow,
    mul_one, sub_self]

/-- Coordinate membership criterion for `segment ℝ v w` along its unit tangent vector. -/
theorem mem_segment_coord_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v w : E} (hw : w ≠ v) (t : ℝ) :
    let d : E := ‖w - v‖⁻¹ • (w - v)
    v + t • d ∈ segment ℝ v w ↔ 0 ≤ t ∧ t ≤ ‖w - v‖ := by
  dsimp only; set d : E := ‖w - v‖⁻¹ • (w - v)
  have hL : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hd_norm : ‖d‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne']
  constructor
  · rintro ⟨a, b, ha, hb, hab, hc⟩
    have h1 : v + t • d = v + (b * ‖w - v‖) • d := by
      rw [← hc, show a = 1 - b by linarith, show (1 - b) • v + b • w = v + b • (w - v) by module]
      congr 1; dsimp [d]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]
    have ht_eq : t = b * ‖w - v‖ := by
      have := congrArg (fun p ↦ ⟪p - v, d⟫) h1
      simpa [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd_norm]
        using this
    rw [ht_eq]; exact ⟨mul_nonneg hb hL.le, mul_le_of_le_one_left hL.le (by linarith)⟩
  · rintro ⟨ht0, htL⟩
    refine ⟨1 - t / ‖w - v‖, t / ‖w - v‖, sub_nonneg.mpr ((div_le_one hL).mpr htL),
      div_nonneg ht0 hL.le, sub_add_cancel 1 _, ?_⟩
    calc (1 - t / ‖w - v‖) • v + (t / ‖w - v‖) • w = v + (t / ‖w - v‖) • (w - v) := by module
      _ = v + t • d := by dsimp [d]; rw [smul_smul, div_eq_mul_inv]

private lemma mem_intrinsicInterior_segment_of_pos_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v w : E} (hw : w ≠ v) {t : ℝ} (ht0 : 0 < t)
    (htL : t < ‖w - v‖) :
    let d : E := ‖w - v‖⁻¹ • (w - v)
    v + t • d ∈ intrinsicInterior ℝ (segment ℝ v w) := by
  dsimp only; set d : E := ‖w - v‖⁻¹ • (w - v)
  have hL : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hd_norm : ‖d‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne']
  have hv_aff : v ∈ affineSpan ℝ (segment ℝ v w) := subset_affineSpan ℝ _ (left_mem_segment ℝ v w)
  have hspan_d : vectorSpan ℝ (segment ℝ v w) = Submodule.span ℝ {d} := by
    rw [vectorSpan_segment']
    refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.mem_span_singleton.mpr ⟨‖w - v‖, by
          dsimp [d]; rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]⟩)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))))
  have hline : v + t • d ∈ affineSpan ℝ (segment ℝ v w) := by
    rw [show v + t • d = t • d +ᵥ v by rw [vadd_eq_add, add_comm]]
    exact AffineSubspace.vadd_mem_of_mem_direction ((affineSpan ℝ _).direction.smul_mem t
      (by rw [direction_affineSpan, hspan_d]; exact Submodule.subset_span (Set.mem_singleton _)))
      hv_aff
  have hcoord (y : E) (hy : y ∈ affineSpan ℝ (segment ℝ v w)) : y = v + ⟪y - v, d⟫ • d := by
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp
      (by rw [← hspan_d, ← direction_affineSpan]; exact AffineSubspace.vsub_mem_direction hy hv_aff)
    have hys : y = v + s • d := by rw [vsub_eq_sub] at hs; calc
      y = v + (y - v) := by abel
      _ = v + s • d := by rw [hs]
    have hinner : ⟪y - v, d⟫ = s := by
      rw [hys, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd_norm,
        one_pow, mul_one]
    rw [hinner, ← hys]
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨hline, ?_⟩
  have hcont : Continuous fun y : E ↦ ⟪y - v, d⟫ :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hval : ⟪v + t • d - v, d⟫ = t := by
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd_norm, one_pow,
      mul_one]
  filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt (hval.symm ▸ ht0),
    hcont.continuousAt.eventually_lt continuousAt_const (hval.symm ▸ htL)] with y hy1 hy2 hyA
  rw [hcoord y hyA]; exact (mem_segment_coord_iff hw _).mpr ⟨hy1.le, hy2.le⟩

/-- Along an open generic ray segment `Ico 1 t_star`, membership in `activeRegion P A` persists
by connectedness. -/
theorem activeRegion_ray_connected {P A : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : A ∈ properFaces P) {v y₀ : EuclideanSpace ℝ (Fin 3)} {t_star : ℝ}
    (ht1 : 1 < t_star) (hy₀_A : y₀ ∈ activeRegion P A)
    (hgen : ∀ t ∈ Ico 1 t_star, v + t • (y₀ - v) ∈ interior P \ bifurcationSet P) :
    ∀ t ∈ Ico 1 t_star, v + t • (y₀ - v) ∈ activeRegion P A := by
  let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ v + t • (y₀ - v)
  have hf_cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  let U₁ : Set ℝ := f ⁻¹' interior (activeRegion P A)
  let U₂ : Set ℝ := f ⁻¹' (closure (activeRegion P A))ᶜ
  have hsub : Ico 1 t_star ⊆ U₁ ∪ U₂ := fun t ht ↦ by
    have hnbif : f t ∉ frontier (activeRegion P A) :=
      fun hfr ↦ (hgen t ht).2 (mem_bifurcationSet_iff.mpr ⟨A, hA, hfr⟩)
    by_cases hcl : f t ∈ closure (activeRegion P A)
    · left; by_contra hni; exact hnbif ⟨hcl, hni⟩
    · right; exact hcl
  have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun t ht1' ht2' ↦
    ht2' (subset_closure (interior_subset ht1'))
  have h1_U₁ : (1 : ℝ) ∈ U₁ := by
    have hf1 : f 1 = y₀ := by dsimp [f]; simp
    change f 1 ∈ interior (activeRegion P A); rw [hf1]
    by_contra hni
    have hfr1 : v + (1 : ℝ) • (y₀ - v) ∈ frontier (activeRegion P A) := by
      rw [show v + (1 : ℝ) • (y₀ - v) = y₀ from hf1]
      exact ⟨subset_closure hy₀_A, hni⟩
    exact (hgen 1 ⟨le_rfl, ht1⟩).2 (mem_bifurcationSet_iff.mpr ⟨A, hA, hfr1⟩)
  have hsub_left := isPreconnected_Ico.subset_left_of_subset_union
    (isOpen_interior.preimage hf_cont) (isClosed_closure.isOpen_compl.preimage hf_cont) hdisj hsub
    ⟨1, ⟨le_rfl, ht1⟩, h1_U₁⟩
  exact fun t ht ↦ interior_subset (hsub_left ht)

/-- Euler-characteristic bound: `6 ≤ m₀ + m₂` implies `10 ≤ maxNormalCount P`. -/
theorem ten_le_maxNormalCount_of_m0_m2
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P \ bifurcationSet P)
    (hge : 6 ≤ criticalCountOfIndex P y 0 + criticalCountOfIndex P y 2) :
    10 ≤ maxNormalCount P := by
  have heul := three_euler_criticalCountOfIndex hP hy
  have hsad := normalCount_three_eq_two_add_two_mul_saddles hP hy
  have hm1 : 4 ≤ criticalCountOfIndex P y 1 := by omega
  have h10 : 10 ≤ normalCount P y := by omega
  exact h10.trans (le_maxNormalCount hP hy.1)

/-- Four distinct active edges at a generic interior point imply `10 ≤ maxNormalCount P`. -/
theorem ten_le_maxNormalCount_of_four_edges
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ interior P \ bifurcationSet P)
    {e₀ e₁ e₂ e₃ : Set (EuclideanSpace ℝ (Fin 3))}
    (he₀ : Convex.IsEdge P e₀) (he₁ : Convex.IsEdge P e₁) (he₂ : Convex.IsEdge P e₂)
    (he₃ : Convex.IsEdge P e₃) (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    (h30 : e₃ ≠ e₀) (h31 : e₃ ≠ e₁) (h32 : e₃ ≠ e₂)
    (hy0 : y ∈ activeRegion P e₀) (hy1 : y ∈ activeRegion P e₁)
    (hy2 : y ∈ activeRegion P e₂) (hy3 : y ∈ activeRegion P e₃) :
    10 ≤ maxNormalCount P := by
  have hm1 : 4 ≤ criticalCountOfIndex P y 1 := by
    rw [three_criticalCountOfIndex_one_eq hP hy]
    have hsub : ({e₀, e₁, e₂, e₃} : Set (Set (EuclideanSpace ℝ (Fin 3)))) ⊆
        {E | Convex.IsEdge P E ∧ y ∈ activeRegion P E} := by
      rintro E (rfl | rfl | rfl | rfl) <;> [exact ⟨he₀, hy0⟩; exact ⟨he₁, hy1⟩;
        exact ⟨he₂, hy2⟩; exact ⟨he₃, hy3⟩]
    have hfin : {E | Convex.IsEdge P E ∧ y ∈ activeRegion P E}.Finite :=
      (finite_properFaces hP).subset fun E h ↦ (isEdge_properFace_morse hPint h.1).1
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_insert_of_notMem (by simp [h01, h20.symm, h30.symm]),
      Set.ncard_insert_of_notMem (by simp [h12, h31.symm]), Set.ncard_pair h32.symm] at hle
    exact hle
  have hsad := normalCount_three_eq_two_add_two_mul_saddles hP hy
  have h10 : 10 ≤ normalCount P y := by omega
  exact h10.trans (le_maxNormalCount hP hy.1)

/-- Dual-basis coordinate characterization of `innerNormalCone P e₀` inside `(vectorSpan ℝ e₀)ᗮ`. -/
theorem orth_edge_coeff_of_simpleVertex
    {P F₀ F₁ F₂ e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀) (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁)
    (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂) (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    (hF₀ : Convex.IsFacet P F₀) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂) (h20f : F₂ ≠ F₀)
    (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
    (he0eq : e₀ = F₁ ∩ F₂) (he1eq : e₁ = F₂ ∩ F₀) (he2eq : e₂ = F₀ ∩ F₁)
    {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₀n : ‖u₀‖ = 1) (hu₀m : u₀ ∈ Convex.normalCone P F₀)
    (hu₁n : ‖u₁‖ = 1) (hu₁m : u₁ ∈ Convex.normalCone P F₁)
    (hu₂n : ‖u₂‖ = 1) (hu₂m : u₂ ∈ Convex.normalCone P F₂) :
    let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    0 < ⟪T.B.1, -u₁⟫ ∧ 0 < ⟪T.C.1, -u₂⟫ ∧
    ∀ z ∈ (vectorSpan ℝ e₀)ᗮ,
      ∃ a b : ℝ, z = a • (-u₁) + b • (-u₂) ∧ ⟪T.B.1, z⟫ = a * ⟪T.B.1, -u₁⟫ ∧
        ⟪T.C.1, z⟫ = b * ⟪T.C.1, -u₂⟫ ∧ (z ∈ innerNormalCone P e₀ ↔ 0 ≤ a ∧ 0 ≤ b) := by
  dsimp only; set T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
  have hcone_eq := innerNormalCone_of_isEdge hP.isPolytope hPint he₀.1 hF₁ hF₂ h12f
    (he0eq ▸ Set.inter_subset_left) (he0eq ▸ Set.inter_subset_right) hu₁n hu₁m hu₂n hu₂m
  obtain ⟨⟨_, _, _⟩, ⟨_, hB1, hB2⟩, ⟨_, hC1, hC2⟩⟩ :=
    simpleVertex_dual_pairing hP hPint hv he₀ he₁ he₂ h01 h12 h20
      hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
  have hspan_orth : (vectorSpan ℝ e₀)ᗮ ≤ Submodule.span ℝ {-u₁, -u₂} := by
    rw [← hP.isPolytope.span_normalCone_eq_orthogonal_vectorSpan he₀.1.1 he₀.1.2.1,
      Submodule.span_le]
    intro z hz
    have hnz : -z ∈ innerNormalCone P e₀ := by
      rw [innerNormalCone_def, Set.mem_neg, neg_neg]; exact hz
    rw [hcone_eq, SetLike.mem_coe, Submodule.mem_span_pair] at hnz
    obtain ⟨r₁, r₂, hr⟩ := hnz
    refine SetLike.mem_coe.mpr <| Submodule.mem_span_pair.mpr ⟨-(r₁ : ℝ), -(r₂ : ℝ), ?_⟩
    have hr' : (r₁ : ℝ) • (-u₁) + (r₂ : ℝ) • (-u₂) = -z := hr
    rw [show z = -(-z) by abel, ← hr']; module
  refine ⟨hB1, hC2, fun z hz ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hspan_orth hz)
  have hBeq : ⟪T.B.1, z⟫ = a * ⟪T.B.1, -u₁⟫ := by
    rw [← hab, inner_add_right, real_inner_smul_right, real_inner_smul_right, hB2, mul_zero,
      add_zero]
  have hCeq : ⟪T.C.1, z⟫ = b * ⟪T.C.1, -u₂⟫ := by
    rw [← hab, inner_add_right, real_inner_smul_right, real_inner_smul_right, hC1, mul_zero,
      zero_add]
  refine ⟨a, b, hab.symm, hBeq, hCeq, ?_⟩
  rw [hcone_eq, SetLike.mem_coe, Submodule.mem_span_pair]
  refine ⟨fun ⟨a', b', hab'⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩⟩
  have hab'' : (a' : ℝ) • (-u₁) + (b' : ℝ) • (-u₂) = z := hab'
  have hB' : ⟪T.B.1, z⟫ = (a' : ℝ) * ⟪T.B.1, -u₁⟫ := by
    rw [← hab'', inner_add_right, real_inner_smul_right, real_inner_smul_right, hB2, mul_zero,
      add_zero]
  have hC' : ⟪T.C.1, z⟫ = (b' : ℝ) * ⟪T.C.1, -u₂⟫ := by
    rw [← hab'', inner_add_right, real_inner_smul_right, real_inner_smul_right, hC1, mul_zero,
      zero_add]
  exact ⟨by nlinarith [a'.2], by nlinarith [b'.2]⟩

/-- Case (3a) of Theorem `\label{Thm10nicevertex}`: hitting `frontier (activeRegion P e₀)` gives
a third local maximum `w₀ ≠ v, V'`, hence `m₂ ≥ 3`, `m₀ ≥ 3`, and `10 ≤ maxNormalCount P`. -/
theorem case_edge_frontier
    {P F₀ F₁ F₂ e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v y₀ V' w₀ : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    (hM_eq : ∀ p ∈ P, dist p v ≤ dist V' v) (hV'_ext : V' ∈ P.extremePoints ℝ)
    (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀) (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁)
    (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂) (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    (hF₀ : Convex.IsFacet P F₀) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂) (h20f : F₂ ≠ F₀)
    (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
    (he0eq : e₀ = F₁ ∩ F₂) (he1eq : e₁ = F₂ ∩ F₀) (he2eq : e₂ = F₀ ∩ F₁)
    (hw₀ : w₀ ≠ v) (hseg₀ : e₀ = segment ℝ v w₀) (hw₀_ext : w₀ ∈ P.extremePoints ℝ)
    {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₀n : ‖u₀‖ = 1) (hu₀m : u₀ ∈ Convex.normalCone P F₀)
    (hu₁n : ‖u₁‖ = 1) (hu₁m : u₁ ∈ Convex.normalCone P F₁)
    (hu₂n : ‖u₂‖ = 1) (hu₂m : u₂ ∈ Convex.normalCone P F₂)
    (hy₀_e0 : y₀ ∈ interior (activeRegion P e₀)) (hy₀_ball : ‖y₀ - v‖ < dist v w₀)
    {t_star : ℝ} (ht1 : 1 < t_star)
    (hgen : ∀ t ∈ Ico 1 t_star, v + t • (y₀ - v) ∈ interior P \ bifurcationSet P)
    (hact_Ico : ∀ t ∈ Ico 1 t_star,
      v + t • (y₀ - v) ∈ activeRegion P {v} ∧ v + t • (y₀ - v) ∈ activeRegion P {V'} ∧
      v + t • (y₀ - v) ∈ activeRegion P F₀ ∧ v + t • (y₀ - v) ∈ activeRegion P F₁ ∧
      v + t • (y₀ - v) ∈ activeRegion P F₂)
    (ht_int : v + t_star • (y₀ - v) ∈ interior P)
    (hfr : v + t_star • (y₀ - v) ∈ frontier (activeRegion P e₀)) :
    10 ≤ maxNormalCount P := by
  let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ v + t • (y₀ - v)
  let y_star := y t_star
  let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
  have he₀_prop := (isEdge_properFace_morse hPint he₀.1).1
  have hy₀_mem := (mem_interior_activeRegion_iff_faceOrthProj hP.isPolytope he₀_prop).mp hy₀_e0
  have hTA_eq : T.A.1 = ‖w₀ - v‖⁻¹ • (w₀ - v) := by
    rw [vertexSphericalTriangle_A, edgeUnitDir_eq hP.isPolytope he₀.1 hv he₀.2 hw₀ hseg₀,
      normalizeS2_val]
  have hproj_eq (z : EuclideanSpace ℝ (Fin 3)) :
      faceOrthProj e₀ z = v + ⟪z - v, T.A.1⟫ • T.A.1 := by
    rw [faceOrthProj_edge_eq' hw₀ hseg₀ z, hTA_eq]
  have hc₀_pos : 0 < ⟪y₀ - v, T.A.1⟫ := by
    have hcs := abs_real_inner_le_norm (y₀ - v) T.A.1
    rw [norm_s2 T.A, mul_one] at hcs
    have hlt_L : ⟪y₀ - v, T.A.1⟫ < ‖w₀ - v‖ :=
      (le_abs_self _).trans_lt (hcs.trans_lt (by rwa [dist_eq_norm, norm_sub_rev v w₀] at hy₀_ball))
    have hri := hy₀_mem.2.1; rw [hproj_eq y₀, hseg₀] at hri
    have hcont : Continuous fun s : ℝ ↦ v + s • T.A.1 :=
      continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp
      ((hcont.continuousAt (x := ⟪y₀ - v, T.A.1⟫)).eventually
        (TauCeti.mem_intrinsicInterior_iff_eventually.mp hri).2)
    have hlt_aff : v + (⟪y₀ - v, T.A.1⟫ - δ / 2) • T.A.1 ∈ affineSpan ℝ (segment ℝ v w₀) := by
      have hd_dir : T.A.1 ∈ (affineSpan ℝ (segment ℝ v w₀)).direction := by
        rw [direction_affineSpan, hTA_eq]
        exact (vectorSpan ℝ _).smul_mem _ (vsub_mem_vectorSpan ℝ
          (right_mem_segment ℝ v w₀) (left_mem_segment ℝ v w₀))
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction ((affineSpan ℝ _).direction.smul_mem _ hd_dir)
        (subset_affineSpan ℝ (segment ℝ v w₀) (left_mem_segment ℝ v w₀))
    have hmem_seg := hδ_sub (show dist (⟪y₀ - v, T.A.1⟫ - δ / 2) ⟪y₀ - v, T.A.1⟫ < δ by
      rw [Real.dist_eq, show ⟪y₀ - v, T.A.1⟫ - δ / 2 - ⟪y₀ - v, T.A.1⟫ = -(δ / 2) by ring,
        abs_neg, abs_of_pos (half_pos hδ_pos)]; linarith) hlt_aff
    rw [hTA_eq] at hmem_seg
    have hmem_nn := ((mem_segment_coord_iff hw₀ _).mp hmem_seg).1
    rw [← hTA_eq] at hmem_nn; linarith
  obtain ⟨hB1, hC2, hcoeff⟩ := orth_edge_coeff_of_simpleVertex hP hPint hv he₀ he₁ he₂ h01 h12 h20
    hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
  have hcone_eq := innerNormalCone_of_isEdge hP.isPolytope hPint he₀.1 hF₁ hF₂ h12f
    (he0eq ▸ Set.inter_subset_left) (he0eq ▸ Set.inter_subset_right) hu₁n hu₁m hu₂n hu₂m
  have hy₀_pos : 0 < ⟪T.B.1, y₀ - faceOrthProj e₀ y₀⟫ ∧ 0 < ⟪T.C.1, y₀ - faceOrthProj e₀ y₀⟫ := by
    have hev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hy₀_mem.2.2).2
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ innerNormalCone P e₀ := by
      rw [hcone_eq, SetLike.mem_coe, Submodule.mem_span_pair]; exact ⟨0, 0, by simp⟩
    have hu1_mem : -u₁ ∈ innerNormalCone P e₀ := by
      rw [hcone_eq, SetLike.mem_coe, Submodule.mem_span_pair]; exact ⟨1, 0, by simp⟩
    have hu2_mem : -u₂ ∈ innerNormalCone P e₀ := by
      rw [hcone_eq, SetLike.mem_coe, Submodule.mem_span_pair]; exact ⟨0, 1, by simp⟩
    have hu1_dir : -u₁ ∈ (affineSpan ℝ (innerNormalCone P e₀)).direction := by
      rw [direction_affineSpan]; simpa using vsub_mem_vectorSpan ℝ hu1_mem h0_mem
    have hu2_dir : -u₂ ∈ (affineSpan ℝ (innerNormalCone P e₀)).direction := by
      rw [direction_affineSpan]; simpa using vsub_mem_vectorSpan ℝ hu2_mem h0_mem
    have hB_pos : 0 < ⟪T.B.1, y₀ - faceOrthProj e₀ y₀⟫ := by
      have hcont : Continuous fun s : ℝ ↦ (y₀ - faceOrthProj e₀ y₀) - s • (-u₁) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      obtain ⟨s, hs_mem, hs_pos⟩ := ((hcont.continuousAt (x := (0 : ℝ))).eventually
        (by simpa using hev) |>.filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have hm := hs_mem (by
        rw [show (y₀ - faceOrthProj e₀ y₀) - s • (-u₁) = (-s) • (-u₁) +ᵥ (y₀ - faceOrthProj e₀ y₀)
          by rw [vadd_eq_add]; module]
        exact AffineSubspace.vadd_mem_of_mem_direction
          ((affineSpan ℝ _).direction.smul_mem _ hu1_dir)
          (subset_affineSpan ℝ _ (intrinsicInterior_subset hy₀_mem.2.2)))
      obtain ⟨a', _, _, hBeq', _, hmem'⟩ := hcoeff _
        (innerNormalCone_subset_orthogonal_vectorSpan P e₀ hm)
      have hnn := (hmem'.mp hm).1
      rw [inner_sub_right, real_inner_smul_right] at hBeq'
      nlinarith [mul_nonneg hnn hB1.le, mul_pos (mem_Ioi.mp hs_pos) hB1]
    have hC_pos : 0 < ⟪T.C.1, y₀ - faceOrthProj e₀ y₀⟫ := by
      have hcont : Continuous fun s : ℝ ↦ (y₀ - faceOrthProj e₀ y₀) - s • (-u₂) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      obtain ⟨s, hs_mem, hs_pos⟩ := ((hcont.continuousAt (x := (0 : ℝ))).eventually
        (by simpa using hev) |>.filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have hm := hs_mem (by
        rw [show (y₀ - faceOrthProj e₀ y₀) - s • (-u₂) = (-s) • (-u₂) +ᵥ (y₀ - faceOrthProj e₀ y₀)
          by rw [vadd_eq_add]; module]
        exact AffineSubspace.vadd_mem_of_mem_direction
          ((affineSpan ℝ _).direction.smul_mem _ hu2_dir)
          (subset_affineSpan ℝ _ (intrinsicInterior_subset hy₀_mem.2.2)))
      obtain ⟨_, b', _, _, hCeq', hmem'⟩ := hcoeff _
        (innerNormalCone_subset_orthogonal_vectorSpan P e₀ hm)
      have hnn := (hmem'.mp hm).2
      rw [inner_sub_right, real_inner_smul_right] at hCeq'
      nlinarith [mul_nonneg hnn hC2.le, mul_pos (mem_Ioi.mp hs_pos) hC2]
    exact ⟨hB_pos, hC_pos⟩
  have hdiff_star : y_star - faceOrthProj e₀ y_star = t_star • (y₀ - faceOrthProj e₀ y₀) := by
    dsimp [y_star, y]
    rw [hproj_eq (v + t_star • (y₀ - v)), hproj_eq y₀, add_sub_cancel_left, real_inner_smul_left]
    module
  have hfr_hull := (frontier_activeRegion_inter_interior hP.isPolytope he₀_prop ht_int).2.mp hfr
  have hy_hull : y_star ∈ activeRegionHull P e₀ :=
    (isClosed_activeRegionHull P (he₀.1.1.isCompact hP.isPolytope.isCompact)).closure_eq ▸
      hfr_hull.1
  obtain ⟨hproj_star, hcone_star⟩ := mem_activeRegionHull_iff_faceOrthProj.mp hy_hull
  rw [projectsTo_def, hproj_eq y_star, hseg₀] at hproj_star
  have hcoord_star : ⟪y_star - v, T.A.1⟫ = ‖w₀ - v‖ := by
    have hbounds := (mem_segment_coord_iff hw₀ _).mp (hTA_eq ▸ hproj_star)
    by_contra hne
    have hlt_L : ⟪y_star - v, T.A.1⟫ < ‖w₀ - v‖ := lt_of_le_of_ne (hTA_eq ▸ hbounds.2) hne
    have hc_star_pos : 0 < ⟪y_star - v, T.A.1⟫ := by
      dsimp [y_star, y]; rw [add_sub_cancel_left, real_inner_smul_left]
      exact mul_pos (by linarith) hc₀_pos
    have hz_ri : faceOrthProj e₀ y_star ∈ intrinsicInterior ℝ e₀ := by
      rw [hproj_eq y_star, hseg₀, hTA_eq]
      exact mem_intrinsicInterior_segment_of_pos_lt hw₀ (hTA_eq ▸ hc_star_pos) (hTA_eq ▸ hlt_L)
    obtain ⟨a, b, _, hBeq, hCeq, hmem⟩ := hcoeff (y_star - faceOrthProj e₀ y_star)
      (sub_faceOrthProj_mem_orthogonal_vectorSpan he₀.1.2.1 y_star)
    have ha_pos : 0 < a := by
      have : 0 < ⟪T.B.1, y_star - faceOrthProj e₀ y_star⟫ := by
        rw [hdiff_star, real_inner_smul_right]; exact mul_pos (by linarith) hy₀_pos.1
      nlinarith
    have hb_pos : 0 < b := by
      have : 0 < ⟪T.C.1, y_star - faceOrthProj e₀ y_star⟫ := by
        rw [hdiff_star, real_inner_smul_right]; exact mul_pos (by linarith) hy₀_pos.2
      nlinarith
    have haff_le : affineSpan ℝ (innerNormalCone P e₀) ≤ ((vectorSpan ℝ e₀)ᗮ).toAffineSubspace :=
      affineSpan_le.mpr (innerNormalCone_subset_orthogonal_vectorSpan P e₀)
    have hcone_ri :
        y_star - faceOrthProj e₀ y_star ∈ intrinsicInterior ℝ (innerNormalCone P e₀) := by
      rw [TauCeti.mem_intrinsicInterior_iff_eventually]
      refine ⟨subset_affineSpan ℝ _ hcone_star, ?_⟩
      have hevB : ∀ᶠ x in 𝓝 (y_star - faceOrthProj e₀ y_star), 0 < ⟪T.B.1, x⟫ :=
        (continuous_const.inner continuous_id).continuousAt.eventually
          (Ioi_mem_nhds (by dsimp; rw [hBeq]; exact mul_pos ha_pos hB1))
      have hevC : ∀ᶠ x in 𝓝 (y_star - faceOrthProj e₀ y_star), 0 < ⟪T.C.1, x⟫ :=
        (continuous_const.inner continuous_id).continuousAt.eventually
          (Ioi_mem_nhds (by dsimp; rw [hCeq]; exact mul_pos hb_pos hC2))
      filter_upwards [hevB, hevC] with x hxB hxC hxA
      obtain ⟨a', b', _, hB', hC', hmem'⟩ := hcoeff x (haff_le hxA)
      exact hmem'.mpr ⟨by nlinarith, by nlinarith⟩
    exact hfr_hull.2 (by
      rw [interior_activeRegionHull hP.isPolytope he₀_prop]
      exact ⟨_, hcone_ri, _, hz_ri, sub_add_cancel _ _⟩)
  have hproj_w₀ : faceOrthProj e₀ y_star = w₀ := by
    rw [hproj_eq y_star, hcoord_star, hTA_eq, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw₀)), one_smul, add_sub_cancel]
  have hy_star_ne_w₀ : y_star - w₀ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ extremePoint_notMem_interior' hw₀_ext (h ▸ ht_int)
  have hpyth : ‖y_star - v‖ ^ 2 = ‖y_star - w₀‖ ^ 2 + ‖w₀ - v‖ ^ 2 := by
    have horth : ⟪y_star - w₀, w₀ - v⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal (vectorSpan ℝ e₀) _).mp
        (hproj_w₀ ▸ sub_faceOrthProj_mem_orthogonal_vectorSpan he₀.1.2.1 y_star) _
        (vsub_mem_vectorSpan ℝ (hseg₀ ▸ right_mem_segment ℝ v w₀) he₀.2)
    rw [show y_star - v = (y_star - w₀) + (w₀ - v) by abel, norm_add_sq_real, horth]; ring
  have hw₀_V' : w₀ ≠ V' := fun heq ↦ by
    have hle := hM_eq y_star (interior_subset ht_int)
    rw [dist_eq_norm, dist_eq_norm, ← heq] at hle
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2,
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy_star_ne_w₀)]
  obtain ⟨a_s, b_s, hab_s, hB_s, hC_s, _⟩ := hcoeff (y_star - w₀)
    (hproj_w₀ ▸ sub_faceOrthProj_mem_orthogonal_vectorSpan he₀.1.2.1 y_star)
  have ha_s_pos : 0 < a_s := by
    have : 0 < ⟪T.B.1, y_star - w₀⟫ := by
      rw [← hproj_w₀, hdiff_star, real_inner_smul_right]; exact mul_pos (by linarith) hy₀_pos.1
    nlinarith
  have hb_s_pos : 0 < b_s := by
    have : 0 < ⟪T.C.1, y_star - w₀⟫ := by
      rw [← hproj_w₀, hdiff_star, real_inner_smul_right]; exact mul_pos (by linarith) hy₀_pos.2
    nlinarith
  let S_ext := hP.isPolytope.extremePoints_finite.toFinset
  have hp_pos : ∀ p ∈ S_ext, p ≠ v → p ≠ w₀ → 0 < ⟪p - w₀, y_star - w₀⟫ := fun p hpS hpv hpw ↦ by
    have hp_ext : p ∈ P.extremePoints ℝ := hP.isPolytope.extremePoints_finite.mem_toFinset.mp hpS
    have hp_ne₀ : p ∉ e₀ := fun hpe ↦ by
      have hpe_ext : p ∈ e₀.extremePoints ℝ := he₀.1.1.extremePoints_eq ▸ ⟨hp_ext, hpe⟩
      have hext_sub : e₀.extremePoints ℝ ⊆ {v, w₀} :=
        hseg₀ ▸ convexHull_pair (𝕜 := ℝ) v w₀ ▸ extremePoints_convexHull_subset
      rcases hext_sub hpe_ext with rfl | rfl <;> contradiction
    have hw₀_F₁ : w₀ ∈ F₁ := (he0eq ▸ Set.inter_subset_left) (hseg₀ ▸ right_mem_segment ℝ v w₀)
    have hw₀_F₂ : w₀ ∈ F₂ := (he0eq ▸ Set.inter_subset_right) (hseg₀ ▸ right_mem_segment ℝ v w₀)
    have hnn1 : 0 ≤ ⟪p - w₀, -u₁⟫ := by
      rw [inner_neg_right, inner_sub_left, neg_sub, sub_nonneg]
      exact (hu₁m hw₀_F₁).2 p (extremePoints_subset hp_ext)
    have hnn2 : 0 ≤ ⟪p - w₀, -u₂⟫ := by
      rw [inner_neg_right, inner_sub_left, neg_sub, sub_nonneg]
      exact (hu₂m hw₀_F₂).2 p (extremePoints_subset hp_ext)
    have hsupp₁ := (hP.isPolytope.normalCone_eq_ray_and_supportFaceSet_of_isFacet
      hPint hF₁ hu₁n hu₁m).1
    have hsupp₂ := (hP.isPolytope.normalCone_eq_ray_and_supportFaceSet_of_isFacet
      hPint hF₂ hu₂n hu₂m).1
    have hor : 0 < ⟪p - w₀, -u₁⟫ ∨ 0 < ⟪p - w₀, -u₂⟫ := by
      by_contra hnot; push Not at hnot
      have hpF₁ : p ∈ F₁ := by
        rw [hsupp₁, Convex.mem_supportFaceSet_iff]
        refine ⟨extremePoints_subset hp_ext, fun q hqP ↦ ?_⟩
        have hle : ⟪p, u₁⟫ = ⟪w₀, u₁⟫ := by
          have : ⟪p - w₀, -u₁⟫ = 0 := le_antisymm hnot.1 hnn1
          rw [inner_sub_left, inner_neg_right, inner_neg_right] at this; linarith
        rw [hle]; exact (hu₁m hw₀_F₁).2 q hqP
      have hpF₂ : p ∈ F₂ := by
        rw [hsupp₂, Convex.mem_supportFaceSet_iff]
        refine ⟨extremePoints_subset hp_ext, fun q hqP ↦ ?_⟩
        have hle : ⟪p, u₂⟫ = ⟪w₀, u₂⟫ := by
          have : ⟪p - w₀, -u₂⟫ = 0 := le_antisymm hnot.2 hnn2
          rw [inner_sub_left, inner_neg_right, inner_neg_right] at this; linarith
        rw [hle]; exact (hu₂m hw₀_F₂).2 q hqP
      exact hp_ne₀ (he0eq ▸ ⟨hpF₁, hpF₂⟩)
    rw [hab_s, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases hor with h1 | h2
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_s_pos h1) (mul_nonneg hb_s_pos.le hnn2)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha_s_pos.le hnn1) (mul_pos hb_s_pos h2)
  have hev_t : ∀ᶠ t : ℝ in 𝓝 t_star,
      ∀ p ∈ S_ext, p ≠ v → p ≠ w₀ → 0 < ⟪p - w₀, y t - w₀⟫ :=
    (Filter.eventually_all_finset S_ext).mpr fun p hpS ↦ by
      by_cases hpv : p = v
      · exact Filter.Eventually.of_forall fun _ h _ ↦ absurd hpv h
      · by_cases hpw : p = w₀
        · exact Filter.Eventually.of_forall fun _ _ h ↦ absurd hpw h
        · have hcont : Continuous fun t : ℝ ↦ ⟪p - w₀, y t - w₀⟫ :=
            continuous_const.inner ((continuous_const.add
              (continuous_id.smul continuous_const)).sub continuous_const)
          exact ((hcont.continuousAt (x := t_star)).eventually
            (Ioi_mem_nhds (hp_pos p hpS hpv hpw))).mono fun _ h _ _ ↦ h
  obtain ⟨t, ht_ev, ht_lt, ht_gt1⟩ :=
    ((hev_t.filter_mono nhdsWithin_le_nhds).and
      (Filter.Eventually.and (self_mem_nhdsWithin (s := Iio t_star))
        (nhdsWithin_le_nhds (Ioi_mem_nhds ht1)))).exists
  have ht_Ico : t ∈ Ico 1 t_star := ⟨(mem_Ioi.mp ht_gt1).le, mem_Iio.mp ht_lt⟩
  have hy_gen := hgen t ht_Ico
  obtain ⟨hy_v, hy_V', hy_F0, hy_F1, hy_F2⟩ := hact_Ico t ht_Ico
  have hy_w₀ : y t ∈ activeRegion P {w₀} := by
    rw [mem_activeRegion_iff]
    refine ⟨hy_gen.1, w₀, rfl, ?_⟩
    rw [mem_innerNormalCone_iff (Set.singleton_subset_iff.mpr (extremePoints_subset hw₀_ext))]
    intro z hz p hp; rw [Set.mem_singleton_iff.mp hz]
    refine convexHull_min (fun q hq ↦ ?_) (convex_inner_sub_nonneg' w₀ _)
      (hP.isPolytope.convexHull_extremePoints ▸ hp)
    change 0 ≤ ⟪q - w₀, y t - w₀⟫
    by_cases hqw : q = w₀
    · rw [hqw]; simp
    · by_cases hqv : q = v
      · rw [hqv]
        have horth : ⟪v - w₀, y t - faceOrthProj e₀ (y t)⟫ = 0 := by
          simpa only [vsub_eq_sub] using (Submodule.mem_orthogonal (vectorSpan ℝ e₀) _).mp
            (sub_faceOrthProj_mem_orthogonal_vectorSpan he₀.1.2.1 (y t)) _
            (vsub_mem_vectorSpan ℝ he₀.2 (hseg₀ ▸ right_mem_segment ℝ v w₀))
        have hvw₀ : v - w₀ = -‖w₀ - v‖ • T.A.1 := by
          rw [hTA_eq, smul_smul, neg_mul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw₀)), neg_one_smul]; abel
        have hzw₀ : faceOrthProj e₀ (y t) - w₀ =
            ((t - t_star) * ⟪y₀ - v, T.A.1⟫) • T.A.1 := by
          rw [hproj_eq (y t), ← hproj_w₀, hproj_eq y_star]
          dsimp [y_star, y]
          simp only [add_sub_cancel_left, real_inner_smul_left]
          rw [show v + (t * ⟪y₀ - v, T.A.1⟫) • T.A.1 -
              (v + (t_star * ⟪y₀ - v, T.A.1⟫) • T.A.1) =
            ((t - t_star) * ⟪y₀ - v, T.A.1⟫) • T.A.1 by module]
        have hid : ⟪v - w₀, y t - w₀⟫ =
            ⟪v - w₀, y t - faceOrthProj e₀ (y t)⟫ + ⟪v - w₀, faceOrthProj e₀ (y t) - w₀⟫ := by
          rw [show y t - w₀ = (y t - faceOrthProj e₀ (y t)) + (faceOrthProj e₀ (y t) - w₀) by
            abel, inner_add_right]
        rw [hid, horth, zero_add, hvw₀, hzw₀, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, norm_s2 T.A, one_pow, mul_one]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (norm_nonneg _))
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (mem_Iio.mp ht_lt).le) hc₀_pos.le)
      · exact (ht_ev q (hP.isPolytope.extremePoints_finite.mem_toFinset.mpr hq) hqv hqw).le
  have hVv : V' ≠ v := fun heq ↦ by
    have hle := hM_eq w₀ (extremePoints_subset hw₀_ext)
    rw [heq, dist_self] at hle
    exact hw₀ (sub_eq_zero.mp (norm_le_zero_iff.mp (dist_eq_norm w₀ v ▸ hle)))
  have hm2 : 3 ≤ criticalCountOfIndex P (y t) 2 := by
    rw [three_criticalCountOfIndex_two_eq hP.isPolytope hy_gen]
    have hsub : ({v, w₀, V'} : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        {u ∈ P.extremePoints ℝ | y t ∈ activeRegion P {u}} := by
      rintro u (rfl | rfl | rfl)
      exacts [⟨hv, hy_v⟩, ⟨hw₀_ext, hy_w₀⟩, ⟨hV'_ext, hy_V'⟩]
    have hle := Set.ncard_le_ncard hsub
      (hP.isPolytope.extremePoints_finite.subset fun _ h ↦ h.1)
    rwa [Set.ncard_insert_of_notMem (by simp [hw₀.symm, hVv.symm]),
      Set.ncard_pair hw₀_V'] at hle
  have hm0 : 3 ≤ criticalCountOfIndex P (y t) 0 := by
    rw [three_criticalCountOfIndex_zero_eq hP.isPolytope hy_gen]
    have hsub : ({F₀, F₁, F₂} : Set (Set (EuclideanSpace ℝ (Fin 3)))) ⊆
        {F | Convex.IsFacet P F ∧ projectsTo F (y t)} := by
      rintro F (rfl | rfl | rfl)
      · exact ⟨hF₀, ((mem_activeRegion_of_isFacet_iff_projectsTo hP.isPolytope hPint hF₀).mp
          hy_F0).2⟩
      · exact ⟨hF₁, ((mem_activeRegion_of_isFacet_iff_projectsTo hP.isPolytope hPint hF₁).mp
          hy_F1).2⟩
      · exact ⟨hF₂, ((mem_activeRegion_of_isFacet_iff_projectsTo hP.isPolytope hPint hF₂).mp
          hy_F2).2⟩
    have hle := Set.ncard_le_ncard hsub (hP.isPolytope.finite_facets.subset fun _ h ↦ h.1)
    rwa [Set.ncard_insert_of_notMem (by simp [h01f, h20f.symm]), Set.ncard_pair h12f] at hle
  dsimp [y] at hm0 hm2
  exact ten_le_maxNormalCount_of_m0_m2 hP.isPolytope hy_gen (by omega)

/-- Measure-zero avoidance set for facet normals `{v, w, w + u}` in `ℝ³`. -/
theorem measure_affineSpan_triple_line_eq_zero
    (v w u : EuclideanSpace ℝ (Fin 3)) :
    volume (affineSpan ℝ (insert v ({w, w + u} : Set (EuclideanSpace ℝ (Fin 3)))) :
      Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
  have hsub : vectorSpan ℝ ({w, w + u} : Set (EuclideanSpace ℝ (Fin 3))) ≤
      Submodule.span ℝ {u} := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩; dsimp only; rw [vsub_eq_sub]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · simp
    · rw [show w - (w + u) = -u by abel]
      exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [show w + u - w = u by abel]
      exact Submodule.subset_span (Set.mem_singleton _)
    · simp
  have hdim : Module.finrank ℝ
      (vectorSpan ℝ ({w, w + u} : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 1 :=
    (Submodule.finrank_mono hsub).trans (finrank_span_singleton_le_one u)
  exact measure_affineSpan_insert_eq_zero_of_finrank_le_one ⟨w, Set.mem_insert _ _⟩ hdim

/-- Measure-zero avoidance set for pairs of linearly independent incident edges at a vertex `q`. -/
theorem measure_edge_pair_orth_insert_eq_zero
    (v q x₁ x₂ : EuclideanSpace ℝ (Fin 3))
    (hdim2 : Module.finrank ℝ (Submodule.span ℝ {x₁ - q, x₂ - q}) = 2) :
    volume (affineSpan ℝ (insert v {y : EuclideanSpace ℝ (Fin 3) |
      ⟪x₁ - q, y - q⟫ = 0 ∧ ⟪x₂ - q, y - q⟫ = 0}) :
      Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
  let L : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y | ⟪x₁ - q, y - q⟫ = 0 ∧ ⟪x₂ - q, y - q⟫ = 0}
  have hqL : q ∈ L := by simp [L]
  have hle : vectorSpan ℝ L ≤ (Submodule.span ℝ {x₁ - q, x₂ - q})ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    dsimp only; rw [vsub_eq_sub, SetLike.mem_coe, Submodule.mem_orthogonal]
    intro w hw
    rw [Submodule.mem_span_pair] at hw
    obtain ⟨c₁, c₂, rfl⟩ := hw
    have ha1 : ⟪x₁ - q, a - q⟫ = 0 := ha.1
    have ha2 : ⟪x₂ - q, a - q⟫ = 0 := ha.2
    have hb1 : ⟪x₁ - q, b - q⟫ = 0 := hb.1
    have hb2 : ⟪x₂ - q, b - q⟫ = 0 := hb.2
    have hd1 : ⟪x₁ - q, a - b⟫ = 0 := by
      rw [show a - b = (a - q) - (b - q) by abel, inner_sub_right, ha1, hb1, sub_self]
    have hd2 : ⟪x₂ - q, a - b⟫ = 0 := by
      rw [show a - b = (a - q) - (b - q) by abel, inner_sub_right, ha2, hb2, sub_self]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hd1, hd2]
    ring
  have hfin : Module.finrank ℝ (vectorSpan ℝ L) ≤ 1 := by
    have hcomp := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {x₁ - q, x₂ - q})
    rw [finrank_euclideanSpace_fin, hdim2] at hcomp
    have h1 := Submodule.finrank_mono hle
    omega
  exact measure_affineSpan_insert_eq_zero_of_finrank_le_one ⟨q, hqL⟩ hfin

/-- Case (1) of Theorem `\label{Thm10nicevertex}`: hitting `frontier P` in the interior of a
fourth facet `G` yields `m₀ ≥ 4`, `m₂ ≥ 2`, and `10 ≤ maxNormalCount P`. -/
theorem case_A_not_interior
    {P F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v y₀ V' : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    (hV'_ext : V' ∈ P.extremePoints ℝ) (hVv : V' ≠ v)
    (hF₀ : Convex.IsFacet P F₀) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂) (h20f : F₂ ≠ F₀)
    (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
    (hy₀_int : y₀ ∈ interior P) {t_star : ℝ} (ht1 : 1 < t_star)
    (hgen : ∀ t ∈ Ico 1 t_star, v + t • (y₀ - v) ∈ interior P \ bifurcationSet P)
    (hact_Ico : ∀ t ∈ Ico 1 t_star,
      v + t • (y₀ - v) ∈ activeRegion P {v} ∧ v + t • (y₀ - v) ∈ activeRegion P {V'} ∧
      v + t • (y₀ - v) ∈ activeRegion P F₀ ∧ v + t • (y₀ - v) ∈ activeRegion P F₁ ∧
      v + t • (y₀ - v) ∈ activeRegion P F₂)
    (hnot_int : v + t_star • (y₀ - v) ∉ interior P)
    (havoid_edge : ∀ G₁ G₂ : Set (EuclideanSpace ℝ (Fin 3)),
      Convex.IsFacet P G₁ → Convex.IsFacet P G₂ → G₁ ≠ G₂ → (G₁ ∩ G₂).Nonempty →
      y₀ ∉ affineSpan ℝ (insert v (G₁ ∩ G₂))) :
    10 ≤ maxNormalCount P := by
  let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ v + t • (y₀ - v)
  let y_star := y t_star
  have hy_cont : Continuous y := continuous_const.add (continuous_id.smul continuous_const)
  have hy_star_P : y_star ∈ P := by
    have hsub_P : Ico (1 : ℝ) t_star ⊆ y ⁻¹' P := fun t ht ↦ interior_subset (s := P) (hgen t ht).1
    have hcl_sub : closure (Ico (1 : ℝ) t_star) ⊆ y ⁻¹' P :=
      (hP.isPolytope.isCompact.isClosed.preimage hy_cont).closure_subset_iff.mpr hsub_P
    exact hcl_sub ((closure_Ico ht1.ne).symm ▸ Set.mem_Icc.mpr ⟨ht1.le, le_rfl⟩)
  obtain ⟨u, c, huc, hP_eq⟩ := hP.isPolytope.eq_iInter_facet_halfspace hPint
  have hex : ∃ G : {G : Set (EuclideanSpace ℝ (Fin 3)) // Convex.IsFacet P G},
      ¬ ⟪y_star, u G⟫ < c G := by
    by_contra hall; push Not at hall
    exact hnot_int ((mem_interior_polytope_iff_lt_facets hP.isPolytope u c huc hP_eq).mpr hall)
  obtain ⟨G, hGnot⟩ := hex
  have hyG_le : ⟪y_star, u G⟫ ≤ c G := by
    have hp := hy_star_P; rw [hP_eq, Set.mem_iInter] at hp; exact hp G
  have hyG_eq : ⟪y_star, u G⟫ = c G := le_antisymm hyG_le (not_lt.mp hGnot)
  have hy_G : y_star ∈ G.1 := by
    rw [(huc G).2.2.1, Convex.mem_supportFaceSet_iff]
    refine ⟨hy_star_P, fun p hpP ↦ ?_⟩
    rw [hyG_eq]; rw [hP_eq, Set.mem_iInter] at hpP; exact hpP G
  have hv_nG : v ∉ G.1 := fun hvG ↦ by
    have hv_eq : ⟪v, u G⟫ = c G := (huc G).2.2.2 v hvG
    have hy0_lt : ⟪y₀, u G⟫ < c G :=
      (mem_interior_polytope_iff_lt_facets hP.isPolytope u c huc hP_eq).mp hy₀_int G
    have hy_eq : ⟪y_star, u G⟫ = ⟪v, u G⟫ + t_star * (⟪y₀, u G⟫ - ⟪v, u G⟫) := by
      dsimp [y_star, y]; rw [inner_add_left, real_inner_smul_left, inner_sub_left]
    nlinarith
  have hG_not_other : ∀ G' : {G' : Set (EuclideanSpace ℝ (Fin 3)) // Convex.IsFacet P G'},
      G' ≠ G → y_star ∉ G'.1 := fun G' hne hyG' ↦ by
    have hys_aff : y_star ∈ affineSpan ℝ (insert v (G.1 ∩ G'.1)) :=
      subset_affineSpan ℝ _ (Set.mem_insert_of_mem v ⟨hy_G, hyG'⟩)
    exact havoid_edge G.1 G'.1 G.2 G'.2 (mt Subtype.ext hne.symm) ⟨y_star, hy_G, hyG'⟩
      (ray_mem_affineSpan_insert (by linarith) rfl
        (subset_affineSpan ℝ _ (Set.mem_insert v _)) hys_aff)
  have hy_ri : y_star ∈ intrinsicInterior ℝ G.1 := by
    let M := Convex.minimalFace P y_star
    have hMG : M ⊆ G.1 := Convex.minimalFace_subset G.2.isFace hy_G
    have hM_prop : M ∈ properFaces P := mem_properFaces_iff.mpr
      ⟨Convex.isFace_minimalFace hP.isPolytope hy_star_P, Convex.minimalFace_nonempty P y_star,
        fun hMP ↦ G.2.ne (Subset.antisymm G.2.isFace.subset (by rw [hMP] at hMG; exact hMG))⟩
    have hM_eq : M = G.1 := by
      rcases three_properFace_classification hP.isPolytope hPint hM_prop with
        ⟨hMfac, _⟩ | ⟨hMedge, _⟩ | ⟨w, hw_ext, hMw, _⟩
      · exact eq_of_isFacet_subset' hP.isPolytope hMfac G.2 hMG
      · exfalso
        obtain ⟨G₁, G₂, hG₁, hG₂, hG12, hMeq, -⟩ :=
          existsUnique_facets_of_isEdge hP.isPolytope hPint hMedge
        have hyM : y_star ∈ M := Convex.mem_minimalFace P y_star
        by_cases h1 : G₁ = G.1
        · exact hG_not_other ⟨G₂, hG₂⟩ (mt (congrArg Subtype.val) (h1 ▸ hG12.symm))
            (hMeq ▸ hyM).2
        · exact hG_not_other ⟨G₁, hG₁⟩ (mt (congrArg Subtype.val) h1) (hMeq ▸ hyM).1
      · exfalso
        obtain ⟨-, H₀, H₁, _, hH01, _, _, hHset⟩ :=
          exists_three_facets_of_isSimplePolytope hP hPint hw_ext
        have hysw : y_star = w := Set.mem_singleton_iff.mp (hMw ▸ Convex.mem_minimalFace P y_star)
        have hmH : ∀ H ∈ ({H₀, H₁} : Set (Set (EuclideanSpace ℝ (Fin 3)))),
            Convex.IsFacet P H ∧ y_star ∈ H := fun H hH ↦ by
          have hmem : H ∈ ({H | Convex.IsFacet P H ∧ w ∈ H} : Set _) := by
            rw [hHset]; rcases hH with rfl | rfl <;> simp
          exact ⟨hmem.1, hysw ▸ hmem.2⟩
        obtain ⟨hH₀, hyH₀⟩ := hmH H₀ (by simp)
        obtain ⟨hH₁, hyH₁⟩ := hmH H₁ (by simp)
        by_cases h0 : H₀ = G.1
        · exact hG_not_other ⟨H₁, hH₁⟩ (mt (congrArg Subtype.val) (h0 ▸ hH01.symm)) hyH₁
        · exact hG_not_other ⟨H₀, hH₀⟩ (mt (congrArg Subtype.val) h0) hyH₀
    exact hM_eq ▸ Convex.mem_intrinsicInterior_minimalFace hP.isPolytope hy_star_P
  have hproj_star : faceOrthProj G.1 y_star = y_star :=
    faceOrthProj_eq_of_mem_affineSpan_of_orthogonal G.2.nonempty
      (subset_affineSpan ℝ G.1 hy_G) (by simp)
  have hev_proj : ∀ᶠ t : ℝ in 𝓝 t_star, faceOrthProj G.1 (y t) ∈ G.1 := by
    have hev := ((continuous_faceOrthProj' G.2.nonempty).comp hy_cont).continuousAt.eventually
      (hproj_star.symm ▸ (TauCeti.mem_intrinsicInterior_iff_eventually.mp hy_ri).2)
    filter_upwards [hev] with t ht
    exact ht (faceOrthProj_mem_affineSpan G.2.nonempty (y t))
  obtain ⟨t, ht_proj, ht_lt, ht_gt1⟩ :=
    ((hev_proj.filter_mono nhdsWithin_le_nhds).and
      (Filter.Eventually.and (self_mem_nhdsWithin (s := Iio t_star))
        (nhdsWithin_le_nhds (Ioi_mem_nhds ht1)))).exists
  have ht_Ico : t ∈ Ico 1 t_star := ⟨(mem_Ioi.mp ht_gt1).le, mem_Iio.mp ht_lt⟩
  have hy_gen := hgen t ht_Ico
  obtain ⟨hy_v, hy_V', hy_F0, hy_F1, hy_F2⟩ := hact_Ico t ht_Ico
  have hG_nF0 : G.1 ≠ F₀ := fun heq ↦ hv_nG (heq ▸ hv0)
  have hG_nF1 : G.1 ≠ F₁ := fun heq ↦ hv_nG (heq ▸ hv1)
  have hG_nF2 : G.1 ≠ F₂ := fun heq ↦ hv_nG (heq ▸ hv2)
  have hm0 : 4 ≤ criticalCountOfIndex P (y t) 0 := by
    rw [three_criticalCountOfIndex_zero_eq hP.isPolytope hy_gen]
    have hsub : ({G.1, F₀, F₁, F₂} : Set (Set (EuclideanSpace ℝ (Fin 3)))) ⊆
        {F | Convex.IsFacet P F ∧ projectsTo F (y t)} := by
      rintro F (rfl | rfl | rfl | rfl)
      · exact ⟨G.2, (projectsTo_def G.1 (y t)).mpr ht_proj⟩
      · exact ⟨hF₀, ((mem_activeRegion_of_isFacet_iff_projectsTo hP.isPolytope hPint hF₀).mp
          hy_F0).2⟩
      · exact ⟨hF₁, ((mem_activeRegion_of_isFacet_iff_projectsTo hP.isPolytope hPint hF₁).mp
          hy_F1).2⟩
      · exact ⟨hF₂, ((mem_activeRegion_of_isFacet_iff_projectsTo hP.isPolytope hPint hF₂).mp
          hy_F2).2⟩
    have hle := Set.ncard_le_ncard hsub (hP.isPolytope.finite_facets.subset fun _ h ↦ h.1)
    rw [Set.ncard_insert_of_notMem (by simp [hG_nF0, hG_nF1, hG_nF2]),
      Set.ncard_insert_of_notMem (by simp [h01f, h20f.symm]), Set.ncard_pair h12f] at hle
    exact hle
  have hm2 : 2 ≤ criticalCountOfIndex P (y t) 2 := by
    rw [three_criticalCountOfIndex_two_eq hP.isPolytope hy_gen]
    have hsub : ({v, V'} : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        {u ∈ P.extremePoints ℝ | y t ∈ activeRegion P {u}} := by
      rintro u (rfl | rfl); exacts [⟨hv, hy_v⟩, ⟨hV'_ext, hy_V'⟩]
    have hle := Set.ncard_le_ncard hsub
      (hP.isPolytope.extremePoints_finite.subset fun _ h ↦ h.1)
    rwa [Set.ncard_pair hVv.symm] at hle
  dsimp [y] at hm0 hm2
  exact ten_le_maxNormalCount_of_m0_m2 hP.isPolytope hy_gen (by omega)

/-- Case (2) of Theorem `\label{Thm10nicevertex}`: hitting a bifurcation sheet outside the 8
tracked active regions gives a generic interior point with 9 active proper faces, hence at least
`10` normals by parity. -/
theorem case_B1_other_frontier
    {P F₀ F₁ F₂ e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v V' y_star : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    (hV'_ext : V' ∈ P.extremePoints ℝ) (hVv : V' ≠ v)
    (he₀ : Convex.IsEdge P e₀) (he₁ : Convex.IsEdge P e₁) (he₂ : Convex.IsEdge P e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    (hF₀ : Convex.IsFacet P F₀) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂) (h20f : F₂ ≠ F₀)
    (ht_int : y_star ∈ interior P) (ht_bif : y_star ∈ bifurcationSet P)
    (hcl8 : ∀ A ∈ ({({v} : Set (EuclideanSpace ℝ (Fin 3))), {V'}, e₀, e₁, e₂, F₀, F₁, F₂} :
        Finset (Set (EuclideanSpace ℝ (Fin 3)))),
      y_star ∈ closure (activeRegion P A) ∧ y_star ∉ frontier (activeRegion P A)) :
    10 ≤ maxNormalCount P := by
  classical
  let A8 : Finset (Set (EuclideanSpace ℝ (Fin 3))) :=
    {{v}, {V'}, e₀, e₁, e₂, F₀, F₁, F₂}
  obtain ⟨K, hK, hKfr⟩ := mem_bifurcationSet_iff.mp ht_bif
  have hKA8 : K ∉ A8 := fun hm ↦ (hcl8 K hm).2 hKfr
  have hy_int8 : ∀ A ∈ A8, y_star ∈ interior (activeRegion P A) := fun A hA ↦ by
    by_contra hni
    exact (hcl8 A hA).2 ⟨(hcl8 A hA).1, hni⟩
  let W : Set (EuclideanSpace ℝ (Fin 3)) :=
    interior P ∩ ⋂ A ∈ A8, interior (activeRegion P A)
  have hW_open : IsOpen W := isOpen_interior.inter (isOpen_biInter_finset fun _ _ ↦ isOpen_interior)
  have hW_mem : y_star ∈ W := ⟨ht_int, Set.mem_iInter₂.mpr hy_int8⟩
  have hy_hull_K : y_star ∈ activeRegionHull P K := by
    have hfr := (frontier_activeRegion_inter_interior hP.isPolytope hK ht_int).2.mp hKfr
    obtain ⟨hKface, -, -⟩ := mem_properFaces_iff.mp hK
    exact (isClosed_activeRegionHull P (hKface.isCompact hP.isPolytope.isCompact)).closure_eq ▸
      hfr.1
  obtain ⟨hKface, hKne, -⟩ := mem_properFaces_iff.mp hK
  have hint_ne : (interior (activeRegionHull P K)).Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hKne.intrinsicInterior (hKface.convex hP.isPolytope.convex)
    obtain ⟨w₀, hw₀⟩ := (Convex.normalCone_nonempty hKface.subset).intrinsicInterior
      (Convex.convex_normalCone P K)
    refine ⟨-w₀ + z₀, ?_⟩
    rw [interior_activeRegionHull hP.isPolytope hK]
    refine ⟨-w₀, ?_, z₀, hz₀, rfl⟩
    rw [innerNormalCone_def, intrinsicInterior_neg', Set.mem_neg, neg_neg]; exact hw₀
  have hcl_int_eq : closure (interior (activeRegionHull P K)) = activeRegionHull P K := by
    rw [Convex.closure_interior_eq_closure_of_nonempty_interior
      (convex_activeRegionHull (hKface.convex hP.isPolytope.convex)) hint_ne]
    exact (isClosed_activeRegionHull P (hKface.isCompact hP.isPolytope.isCompact)).closure_eq
  have hWK_ne : (W ∩ interior (activeRegionHull P K)).Nonempty := by
    have hcl : y_star ∈ closure (interior (activeRegionHull P K)) := by
      rw [hcl_int_eq]; exact hy_hull_K
    exact mem_closure_iff_nhds.mp hcl W (hW_open.mem_nhds hW_mem)
  have hWK_open : IsOpen (W ∩ interior (activeRegionHull P K)) := hW_open.inter isOpen_interior
  have hz_ex : ((W ∩ interior (activeRegionHull P K)) \ bifurcationSet P).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact (lt_of_lt_of_le (hWK_open.measure_pos volume hWK_ne)
      ((measure_mono hemp).trans (measure_bifurcationSet_eq_zero hP.isPolytope).le)).false
  obtain ⟨z', ⟨hz'W, hz'K⟩, hz'nbif⟩ := hz_ex
  have hz'_gen : z' ∈ interior P \ bifurcationSet P := ⟨hz'W.1, hz'nbif⟩
  have hd_e : ∀ {E : Set (EuclideanSpace ℝ (Fin 3))}, Convex.IsEdge P E →
      Module.finrank ℝ (vectorSpan ℝ E) = 1 := fun hE ↦ by
    obtain ⟨-, -, hEdim⟩ := Convex.isKFace_iff.mp (Convex.isEdge_iff.mp hE)
    rwa [Convex.affineDim_def] at hEdim
  have hd_F : ∀ {F : Set (EuclideanSpace ℝ (Fin 3))}, Convex.IsFacet P F →
      Module.finrank ℝ (vectorSpan ℝ F) = 2 := fun hF ↦ by
    have h1 := hF.finrank_vectorSpan; have h3 := dim_vectorSpan_three' hPint; omega
  have hvE : ∀ {u : EuclideanSpace ℝ (Fin 3)} {E : Set (EuclideanSpace ℝ (Fin 3))},
      Convex.IsEdge P E → ({u} : Set (EuclideanSpace ℝ (Fin 3))) ≠ E := fun {u E} hE h ↦ by
    have h1 := hd_e hE; rw [← h, vectorSpan_singleton, finrank_bot] at h1; omega
  have hvF : ∀ {u : EuclideanSpace ℝ (Fin 3)} {F : Set (EuclideanSpace ℝ (Fin 3))},
      Convex.IsFacet P F → ({u} : Set (EuclideanSpace ℝ (Fin 3))) ≠ F := fun {u F} hF h ↦ by
    have h1 := hd_F hF; rw [← h, vectorSpan_singleton, finrank_bot] at h1; omega
  have heF : ∀ {E F : Set (EuclideanSpace ℝ (Fin 3))},
      Convex.IsEdge P E → Convex.IsFacet P F → E ≠ F := fun hE hF h ↦ by
    have h1 := hd_e hE; have h2 := hd_F hF; rw [h] at h1; omega
  have hv_ne_V' : ({v} : Set (EuclideanSpace ℝ (Fin 3))) ≠ {V'} :=
    fun h ↦ hVv.symm (Set.singleton_eq_singleton_iff.mp h)
  have hA8_card : A8.card = 8 := by
    rw [Finset.card_insert_of_notMem
        (by simp [hv_ne_V', hvE he₀, hvE he₁, hvE he₂, hvF hF₀, hvF hF₁, hvF hF₂]),
      Finset.card_insert_of_notMem
        (by simp [hvE he₀, hvE he₁, hvE he₂, hvF hF₀, hvF hF₁, hvF hF₂]),
      Finset.card_insert_of_notMem
        (by simp [h01, h20.symm, heF he₀ hF₀, heF he₀ hF₁, heF he₀ hF₂]),
      Finset.card_insert_of_notMem
        (by simp [h12, heF he₁ hF₀, heF he₁ hF₁, heF he₁ hF₂]),
      Finset.card_insert_of_notMem (by simp [heF he₂ hF₀, heF he₂ hF₁, heF he₂ hF₂]),
      Finset.card_insert_of_notMem (by simp [h01f, h20f.symm]),
      Finset.card_insert_of_notMem (by simp [h12f]), Finset.card_singleton]
  have hsub9 : ((insert K A8 : Finset _) : Set _) ⊆
      {F ∈ properFaces P | z' ∈ activeRegion P F} := by
    intro F hF
    rw [Finset.mem_coe, Finset.mem_insert] at hF
    rcases hF with rfl | hFA8
    · refine ⟨hK, ?_⟩
      rw [activeRegion_eq_activeRegionHull_inter_interior]
      exact ⟨interior_subset hz'K, hz'_gen.1⟩
    · have hz'A : z' ∈ activeRegion P F := interior_subset (Set.mem_iInter₂.mp hz'W.2 F hFA8)
      refine ⟨?_, hz'A⟩
      simp only [A8, Finset.mem_insert, Finset.mem_singleton] at hFA8
      rcases hFA8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (activeRegion_of_mem_extremePoints hP.isPolytope hPint hv).1
      · exact (activeRegion_of_mem_extremePoints hP.isPolytope hPint hV'_ext).1
      · exact (isEdge_properFace_morse hPint he₀).1
      · exact (isEdge_properFace_morse hPint he₁).1
      · exact (isEdge_properFace_morse hPint he₂).1
      · exact isFacet_properFace hF₀
      · exact isFacet_properFace hF₁
      · exact isFacet_properFace hF₂
  have hncard9 : 9 ≤ normalCount P z' := by
    rw [normalCount_eq_ncard_active_properFaces hP.isPolytope hz'_gen]
    have hle := Set.ncard_le_ncard hsub9 ((finite_properFaces hP.isPolytope).subset fun _ h ↦ h.1)
    rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hKA8, hA8_card] at hle
    exact hle
  have hsad := normalCount_three_eq_two_add_two_mul_saddles hP.isPolytope hz'_gen
  have h10 : 10 ≤ normalCount P z' := by omega
  exact h10.trans (le_maxNormalCount hP.isPolytope hz'_gen.1)

/-- The ray starting at `v` through `y₀ ∈ interior (activeRegion P {v})` cannot hit
`frontier (activeRegion P {v})` inside `interior P`. -/
theorem case_B2_vertex_v_absurd
    {P F₀ F₁ F₂ e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v y₀ : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀) (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁)
    (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂) (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    (hF₀ : Convex.IsFacet P F₀) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂) (h20f : F₂ ≠ F₀)
    (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
    (he0eq : e₀ = F₁ ∩ F₂) (he1eq : e₁ = F₂ ∩ F₀) (he2eq : e₂ = F₀ ∩ F₁)
    {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₀n : ‖u₀‖ = 1) (hu₀m : u₀ ∈ Convex.normalCone P F₀)
    (hu₁n : ‖u₁‖ = 1) (hu₁m : u₁ ∈ Convex.normalCone P F₁)
    (hu₂n : ‖u₂‖ = 1) (hu₂m : u₂ ∈ Convex.normalCone P F₂)
    (hy₀_v : y₀ ∈ interior (activeRegion P {v}))
    {t_star : ℝ} (ht1 : 1 < t_star)
    (ht_int : v + t_star • (y₀ - v) ∈ interior P)
    (hfr : v + t_star • (y₀ - v) ∈ frontier (activeRegion P {v})) : False := by
  have hv_prop := (activeRegion_of_mem_extremePoints hP.isPolytope hPint hv).1
  have hy₀_mem := (mem_interior_activeRegion_iff_faceOrthProj hP.isPolytope hv_prop).mp hy₀_v
  have hproj_v : faceOrthProj ({v} : Set (EuclideanSpace ℝ (Fin 3))) y₀ = v :=
    faceOrthProj_eq_of_mem_affineSpan_of_orthogonal ⟨v, rfl⟩
      (subset_affineSpan ℝ ({v} : Set (EuclideanSpace ℝ (Fin 3))) rfl) (by simp)
  have hy₀_cone := hy₀_mem.2.2
  rw [hproj_v] at hy₀_cone
  obtain ⟨_, hri⟩ := innerNormalCone_singleton_simpleVertex hP hPint hv he₀ he₁ he₂ h01 h12 h20
    hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
  rw [hri] at hy₀_cone
  have ht0 : 0 < t_star := by linarith
  have hys_cone : (v + t_star • (y₀ - v)) - v ∈ intrinsicInterior ℝ (innerNormalCone P {v}) := by
    rw [hri, add_sub_cancel_left]
    exact ⟨by rw [real_inner_smul_right]; exact mul_pos ht0 hy₀_cone.1,
      by rw [real_inner_smul_right]; exact mul_pos ht0 hy₀_cone.2.1,
      by rw [real_inner_smul_right]; exact mul_pos ht0 hy₀_cone.2.2⟩
  have hfr_hull := (frontier_activeRegion_inter_interior hP.isPolytope hv_prop ht_int).2.mp hfr
  exact hfr_hull.2 (by
    rw [interior_activeRegionHull hP.isPolytope hv_prop, intrinsicInterior_singleton]
    exact ⟨_, hys_cone, v, rfl, sub_add_cancel _ _⟩)

/-- Case (3b) of Theorem `\label{Thm10nicevertex}`: hitting `frontier (activeRegion P F₀)` gives
a fourth active edge `K ∉ {e₀, e₁, e₂}` just before `t_star`, hence `m₁ ≥ 4` and
`10 ≤ maxNormalCount P`. -/
theorem case_B2_facet_frontier
    {P F₀ F₁ F₂ e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v y₀ : EuclideanSpace ℝ (Fin 3)}
    (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀) (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁)
    (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂) (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    (hF₀ : Convex.IsFacet P F₀) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (h01f : F₀ ≠ F₁) (h20f : F₂ ≠ F₀)
    (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
    (he0eq : e₀ = F₁ ∩ F₂) (he1eq : e₁ = F₂ ∩ F₀) (he2eq : e₂ = F₀ ∩ F₁)
    {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₀n : ‖u₀‖ = 1) (hu₀m : u₀ ∈ Convex.normalCone P F₀)
    (hu₁n : ‖u₁‖ = 1) (hu₁m : u₁ ∈ Convex.normalCone P F₁)
    (hu₂n : ‖u₂‖ = 1) (hu₂m : u₂ ∈ Convex.normalCone P F₂)
    (hy₀_int : y₀ ∈ interior P) (hy₀_F0 : y₀ ∈ interior (activeRegion P F₀))
    {t_star : ℝ} (ht1 : 1 < t_star)
    (hgen : ∀ t ∈ Ico 1 t_star, v + t • (y₀ - v) ∈ interior P \ bifurcationSet P)
    (hact_Ico : ∀ t ∈ Ico 1 t_star,
      v + t • (y₀ - v) ∈ activeRegion P e₀ ∧ v + t • (y₀ - v) ∈ activeRegion P e₁ ∧
      v + t • (y₀ - v) ∈ activeRegion P e₂ ∧ v + t • (y₀ - v) ∈ activeRegion P F₀)
    (ht_int : v + t_star • (y₀ - v) ∈ interior P)
    (hfr : v + t_star • (y₀ - v) ∈ frontier (activeRegion P F₀))
    (havoid_en : ∀ w ∈ P.extremePoints ℝ,
      y₀ ∉ affineSpan ℝ (insert v ({w, w + u₀} : Set (EuclideanSpace ℝ (Fin 3))))) :
    10 ≤ maxNormalCount P := by
  let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ v + t • (y₀ - v)
  let y_star := y t_star
  let z₀ := faceOrthProj F₀ y₀
  let z_star := faceOrthProj F₀ y_star
  have hF₀_prop := isFacet_properFace hF₀
  have hcone_ray :=
    (hP.isPolytope.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF₀ hu₀n hu₀m).2
  have hinner_ray : innerNormalCone P F₀ =
      {w : EuclideanSpace ℝ (Fin 3) | ∃ r : ℝ, 0 ≤ r ∧ w = r • (-u₀)} := by
    ext w
    rw [innerNormalCone_def, Set.mem_neg, hcone_ray, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    exact ⟨fun ⟨r, hr, hrw⟩ ↦ ⟨r, hr, by rw [smul_neg, ← hrw, neg_neg]⟩,
      fun ⟨r, hr, hrw⟩ ↦ ⟨r, hr, by rw [hrw, smul_neg, neg_neg]⟩⟩
  have hy₀_mem := (mem_interior_activeRegion_iff_faceOrthProj hP.isPolytope hF₀_prop).mp hy₀_F0
  have hz₀_ri : z₀ ∈ intrinsicInterior ℝ F₀ := hy₀_mem.2.1
  obtain ⟨s₀, hs₀_nn, hs₀_eq⟩ := hinner_ray ▸ hy₀_mem.2.2 |> intrinsicInterior_subset
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_nn fun h0 ↦ by
    have hy₀_eq : y₀ = z₀ := by
      have : y₀ - z₀ = 0 := by rw [hs₀_eq, ← h0, zero_smul]
      exact sub_eq_zero.mp this
    exact hF₀.ne (face_eq_of_mem_intrinsicInterior hF₀.isFace
      (hy₀_eq ▸ intrinsicInterior_subset hz₀_ri) (interior_subset_intrinsicInterior hy₀_int))
  have hproj_t (t : ℝ) : faceOrthProj F₀ (y t) = v + t • (z₀ - v) := by
    have h1 := faceOrthProj_eq_add_starProjection hF₀.nonempty (subset_affineSpan ℝ F₀ hv0) (y t)
    have h2 := faceOrthProj_eq_add_starProjection hF₀.nonempty (subset_affineSpan ℝ F₀ hv0) y₀
    dsimp [z₀, y] at h1 h2 ⊢
    rw [h1, h2, add_sub_cancel_left, map_smul, add_sub_cancel_left]
  have hdiff_t (t : ℝ) : y t - faceOrthProj F₀ (y t) = (t * s₀) • (-u₀) := by
    rw [hproj_t t]
    have hyz : v + t • (y₀ - v) - (v + t • (z₀ - v)) = t • (y₀ - z₀) := by module
    rw [hyz, hs₀_eq, smul_smul]
  have hfr_hull := (frontier_activeRegion_inter_interior hP.isPolytope hF₀_prop ht_int).2.mp hfr
  have hy_hull : y_star ∈ activeRegionHull P F₀ :=
    (isClosed_activeRegionHull P (hF₀.isFace.isCompact hP.isPolytope.isCompact)).closure_eq ▸
      hfr_hull.1
  obtain ⟨hz_star_F₀, -⟩ := mem_activeRegionHull_iff_faceOrthProj.mp hy_hull
  rw [projectsTo_def] at hz_star_F₀
  have hz_star_nri : z_star ∉ intrinsicInterior ℝ F₀ := fun hri ↦ hfr_hull.2 <| by
    rw [interior_activeRegionHull hP.isPolytope hF₀_prop]
    refine ⟨y_star - z_star, ?_, z_star, hri, sub_add_cancel _ _⟩
    rw [hdiff_t t_star]
    exact mem_intrinsicInterior_ray_neg_unit hP.isPolytope hPint hF₀ hu₀n hu₀m
      (mul_pos (by linarith) hs₀_pos)
  have hz_star_next : z_star ∉ P.extremePoints ℝ := fun hz_ext ↦ by
    have hy_aff : y_star ∈
        affineSpan ℝ (insert v ({z_star, z_star + u₀} : Set (EuclideanSpace ℝ (Fin 3)))) := by
      have hm1 : z_star ∈ insert v ({z_star, z_star + u₀} : Set (EuclideanSpace ℝ (Fin 3))) :=
        Set.mem_insert_of_mem v (Set.mem_insert _ _)
      have hm2 : z_star + u₀ ∈
          insert v ({z_star, z_star + u₀} : Set (EuclideanSpace ℝ (Fin 3))) :=
        Set.mem_insert_of_mem v (Set.mem_insert_of_mem z_star (Set.mem_singleton _))
      have hdir : u₀ ∈ (affineSpan ℝ (insert v ({z_star, z_star + u₀} :
          Set (EuclideanSpace ℝ (Fin 3))))).direction := by
        rw [direction_affineSpan]
        simpa [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hm2 hm1
      have hys_eq : y_star = (-(t_star * s₀)) • u₀ +ᵥ z_star := by
        have hd := hdiff_t t_star
        change y_star - z_star = (t_star * s₀) • (-u₀) at hd
        rw [vadd_eq_add, neg_smul, ← smul_neg, ← hd]; abel
      rw [hys_eq]
      exact AffineSubspace.vadd_mem_of_mem_direction
        ((affineSpan ℝ _).direction.smul_mem _ hdir) (subset_affineSpan ℝ _ hm1)
    exact havoid_en z_star hz_ext (ray_mem_affineSpan_insert (by linarith) rfl
      (subset_affineSpan ℝ _ (Set.mem_insert v _)) hy_aff)
  let K := Convex.minimalFace P z_star
  have hz_star_P : z_star ∈ P := hF₀.isFace.subset hz_star_F₀
  have hK_sub : K ⊆ F₀ := Convex.minimalFace_subset hF₀.isFace hz_star_F₀
  have hK_prop : K ∈ properFaces P := mem_properFaces_iff.mpr
    ⟨Convex.isFace_minimalFace hP.isPolytope hz_star_P, Convex.minimalFace_nonempty P z_star,
      fun hKP ↦ hF₀.ne (Subset.antisymm hF₀.isFace.subset (hKP ▸ hK_sub))⟩
  have hK_edge : Convex.IsEdge P K := by
    rcases three_properFace_classification hP.isPolytope hPint hK_prop with
      ⟨hKfac, _⟩ | ⟨hKe, _⟩ | ⟨w, hw_ext, hKw, _⟩
    · exfalso
      have heq : K = F₀ := eq_of_isFacet_subset' hP.isPolytope hKfac hF₀ hK_sub
      exact hz_star_nri (heq ▸ Convex.mem_intrinsicInterior_minimalFace hP.isPolytope hz_star_P)
    · exact hKe
    · exfalso
      have hzw : z_star = w := Set.mem_singleton_iff.mp (hKw ▸ Convex.mem_minimalFace P z_star)
      exact hz_star_next (hzw ▸ hw_ext)
  have hz_lt_other : ∀ {G : Set (EuclideanSpace ℝ (Fin 3))} {uG : EuclideanSpace ℝ (Fin 3)},
      Convex.IsFacet P G → F₀ ≠ G → v ∈ G → ‖uG‖ = 1 → uG ∈ Convex.normalCone P G →
      z_star ∉ G := fun {G uG} hG hF₀G hvG huGn huGm hzG ↦ by
    have hlt0 : ⟪z₀, uG⟫ < ⟪v, uG⟫ := by
      have hle : ⟪z₀, uG⟫ ≤ ⟪v, uG⟫ :=
        (huGm hvG).2 z₀ (hF₀.isFace.subset (intrinsicInterior_subset hz₀_ri))
      refine lt_of_le_of_ne hle fun heq ↦ hF₀G ?_
      have hz₀G : z₀ ∈ G := by
        rw [(hP.isPolytope.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hG huGn huGm).1,
          Convex.mem_supportFaceSet_iff]
        exact ⟨hF₀.isFace.subset (intrinsicInterior_subset hz₀_ri),
          fun p hpP ↦ heq.symm ▸ (huGm hvG).2 p hpP⟩
      have hface_inter : Convex.IsFace F₀ (F₀ ∩ G) :=
        (hF₀.isFace.inter hG.isFace).mono hF₀.isFace.subset Set.inter_subset_left
      have hinter_eq : F₀ ∩ G = F₀ :=
        face_eq_of_mem_intrinsicInterior hface_inter ⟨intrinsicInterior_subset hz₀_ri, hz₀G⟩
          hz₀_ri
      exact eq_of_isFacet_subset' hP.isPolytope hF₀ hG (Set.inter_eq_left.mp hinter_eq)
    have hproj_star' : z_star - v = t_star • (z₀ - v) := by
      have h := hproj_t t_star
      change z_star = v + t_star • (z₀ - v) at h
      rw [h, add_sub_cancel_left]
    have h1 : ⟪z_star - v, uG⟫ < 0 := by
      rw [hproj_star', real_inner_smul_left, inner_sub_left]
      exact mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hlt0)
    have h2 : ⟪z_star, uG⟫ = ⟪v, uG⟫ :=
      le_antisymm ((huGm hvG).2 z_star hz_star_P) ((huGm hzG).2 v (hG.isFace.subset hvG))
    rw [inner_sub_left, h2, sub_self] at h1
    exact lt_irrefl 0 h1
  have hz_nF1 : z_star ∉ F₁ := hz_lt_other hF₁ h01f hv1 hu₁n hu₁m
  have hz_nF2 : z_star ∉ F₂ := hz_lt_other hF₂ h20f.symm hv2 hu₂n hu₂m
  have hz_K : z_star ∈ K := Convex.mem_minimalFace P z_star
  have hKne0 : K ≠ e₀ := fun heq ↦ hz_nF1 ((he0eq ▸ Set.inter_subset_left) (heq ▸ hz_K))
  have hKne1 : K ≠ e₁ := fun heq ↦ hz_nF2 ((he1eq ▸ Set.inter_subset_left) (heq ▸ hz_K))
  have hKne2 : K ≠ e₂ := fun heq ↦ hz_nF1 ((he2eq ▸ Set.inter_subset_right) (heq ▸ hz_K))
  obtain ⟨G₁, G₂, hG₁, hG₂, hG12, hK_inter, hKuniq⟩ :=
    existsUnique_facets_of_isEdge hP.isPolytope hPint hK_edge
  obtain ⟨G', hG', hF₀G', hK_eq_FG⟩ :
      ∃ G', Convex.IsFacet P G' ∧ F₀ ≠ G' ∧ K = F₀ ∩ G' := by
    rcases hKuniq F₀ hF₀ hK_sub with rfl | rfl
    · exact ⟨G₂, hG₂, hG12, hK_inter⟩
    · exact ⟨G₁, hG₁, hG12.symm, hK_inter.trans (Set.inter_comm _ _)⟩
  obtain ⟨u', ⟨hu'n, hu'm⟩, -⟩ := hP.isPolytope.existsUnique_unit_normal_of_isFacet hPint hG'
  have hKF₀ : K ⊆ F₀ := hK_eq_FG ▸ Set.inter_subset_left
  have hKG' : K ⊆ G' := hK_eq_FG ▸ Set.inter_subset_right
  have hc_sq : ⟪u₀, u'⟫ ^ 2 < 1 := by
    have hcs : |⟪u₀, u'⟫| ≤ 1 := by simpa [hu₀n, hu'n] using abs_real_inner_le_norm u₀ u'
    have hle1 : ⟪u₀, u'⟫ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hcs]
    refine lt_of_le_of_ne hle1 fun heq1 ↦ ?_
    have hpm : ⟪u₀, u'⟫ = 1 ∨ ⟪u₀, u'⟫ = -1 := by
      have : (⟪u₀, u'⟫ - 1) * (⟪u₀, u'⟫ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hpm with h1 | hm1
    · have hnorm0 : ‖u₀ - u'‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hu₀n, hu'n, h1]; ring
      have hu_eq : u₀ = u' := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
      have s1 := (hP.isPolytope.normalCone_eq_ray_and_supportFaceSet_of_isFacet
        hPint hF₀ hu₀n hu₀m).1
      have s2 := (hP.isPolytope.normalCone_eq_ray_and_supportFaceSet_of_isFacet
        hPint hG' hu'n hu'm).1
      exact hF₀G' (s1.trans (hu_eq ▸ s2.symm))
    · have hnorm0 : ‖u₀ + u'‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hu₀n, hu'n, hm1]; ring
      have hu_eq : u' = -u₀ := by
        rw [← sub_eq_zero, show u' - (-u₀) = u₀ + u' by abel]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      have h0m : u₀ ∈ ({0} : Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [← Convex.normalCone_inter_neg_eq_singleton_zero hPint hK_edge.1.subset hK_edge.2.1]
        exact ⟨Convex.normalCone_antitone P hKF₀ hu₀m,
          by rw [Set.mem_neg, ← hu_eq]; exact Convex.normalCone_antitone P hKG' hu'm⟩
      simp [Set.mem_singleton_iff.mp h0m] at hu₀n
  have h1c_pos : 0 < 1 - ⟪u₀, u'⟫ ^ 2 := by linarith
  have hcone_K := innerNormalCone_of_isEdge hP.isPolytope hPint hK_edge hF₀ hG' hF₀G' hKF₀ hKG'
    hu₀n hu₀m hu'n hu'm
  have hspan_orth : (vectorSpan ℝ K)ᗮ ≤ Submodule.span ℝ {-u₀, -u'} := by
    rw [← hP.isPolytope.span_normalCone_eq_orthogonal_vectorSpan hK_edge.1 hK_edge.2.1,
      Submodule.span_le]
    intro w hw
    have hnw : -w ∈ innerNormalCone P K := by
      rw [innerNormalCone_def, Set.mem_neg, neg_neg]; exact hw
    rw [hcone_K, SetLike.mem_coe, Submodule.mem_span_pair] at hnw
    obtain ⟨r₁, r₂, hr⟩ := hnw
    refine SetLike.mem_coe.mpr <| Submodule.mem_span_pair.mpr ⟨-(r₁ : ℝ), -(r₂ : ℝ), ?_⟩
    have hr' : (r₁ : ℝ) • (-u₀) + (r₂ : ℝ) • (-u') = -w := hr
    rw [show w = -(-w) by abel, ← hr']; module
  have hu0_orth_K : -u₀ ∈ (vectorSpan ℝ K)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [inner_neg_right, (Submodule.mem_orthogonal (vectorSpan ℝ F₀) u₀).mp
      (Convex.normalCone_subset_orthogonal_vectorSpan P F₀ hu₀m) w
      (vectorSpan_mono ℝ hKF₀ hw), neg_zero]
  have hy_cont : Continuous y := continuous_const.add (continuous_id.smul continuous_const)
  have hproj_K_star : faceOrthProj K y_star = z_star := by
    refine faceOrthProj_eq_of_mem_affineSpan_of_orthogonal hK_edge.2.1
      (subset_affineSpan ℝ K hz_K) ?_
    have hd : y_star - z_star = (t_star * s₀) • (-u₀) := hdiff_t t_star
    rw [hd]
    exact (vectorSpan ℝ K)ᗮ.smul_mem _ hu0_orth_K
  have hz_K_ri : z_star ∈ intrinsicInterior ℝ K :=
    Convex.mem_intrinsicInterior_minimalFace hP.isPolytope hz_star_P
  have hev_proj_K : ∀ᶠ t : ℝ in 𝓝 t_star, faceOrthProj K (y t) ∈ K := by
    have hev := ((continuous_faceOrthProj' hK_edge.2.1).comp hy_cont).continuousAt.eventually
      (hproj_K_star.symm ▸ (TauCeti.mem_intrinsicInterior_iff_eventually.mp hz_K_ri).2)
    filter_upwards [hev] with t ht
    exact ht (faceOrthProj_mem_affineSpan hK_edge.2.1 (y t))
  have hβ_tendsto : Tendsto (fun t : ℝ ↦
      ⟪faceOrthProj F₀ (y t) - faceOrthProj K (y t), -u'⟫ / (1 - ⟪u₀, u'⟫ ^ 2))
      (𝓝 t_star) (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦
        ⟪faceOrthProj F₀ (y t) - faceOrthProj K (y t), -u'⟫ / (1 - ⟪u₀, u'⟫ ^ 2) :=
      (((continuous_faceOrthProj' hF₀.nonempty).comp hy_cont).sub
        ((continuous_faceOrthProj' hK_edge.2.1).comp hy_cont)).inner continuous_const
        |>.div_const _
    have hval : ⟪faceOrthProj F₀ (y t_star) - faceOrthProj K (y t_star), -u'⟫ /
        (1 - ⟪u₀, u'⟫ ^ 2) = 0 := by
      change ⟪z_star - faceOrthProj K y_star, -u'⟫ / (1 - ⟪u₀, u'⟫ ^ 2) = 0
      rw [hproj_K_star, sub_self, inner_zero_left, zero_div]
    exact hval ▸ hc.continuousAt
  have hα_tendsto : Tendsto (fun t : ℝ ↦
      t * s₀ - ⟪u₀, u'⟫ *
        (⟪faceOrthProj F₀ (y t) - faceOrthProj K (y t), -u'⟫ / (1 - ⟪u₀, u'⟫ ^ 2)))
      (𝓝 t_star) (𝓝 (t_star * s₀)) := by
    simpa using ((continuous_id.mul continuous_const).continuousAt.tendsto).sub
      (tendsto_const_nhds.mul hβ_tendsto)
  have hev_α : ∀ᶠ t : ℝ in 𝓝 t_star, 0 ≤ t * s₀ - ⟪u₀, u'⟫ *
      (⟪faceOrthProj F₀ (y t) - faceOrthProj K (y t), -u'⟫ / (1 - ⟪u₀, u'⟫ ^ 2)) := by
    filter_upwards [hα_tendsto.eventually (Ioi_mem_nhds (mul_pos (by linarith) hs₀_pos))] with
      t ht using ht.le
  obtain ⟨t, ⟨ht_projK, ht_α⟩, ht_lt, ht_gt1⟩ :=
    (((hev_proj_K.and hev_α).filter_mono nhdsWithin_le_nhds).and
      (Filter.Eventually.and (self_mem_nhdsWithin (s := Iio t_star))
        (nhdsWithin_le_nhds (Ioi_mem_nhds ht1)))).exists
  have ht_Ico : t ∈ Ico 1 t_star := ⟨(mem_Ioi.mp ht_gt1).le, mem_Iio.mp ht_lt⟩
  have hy_gen := hgen t ht_Ico
  obtain ⟨hy_e0, hy_e1, hy_e2, hy_F0⟩ := hact_Ico t ht_Ico
  have hy_K : y t ∈ activeRegion P K := by
    rw [mem_activeRegion_of_isEdge_iff_nonneg_comb hP.isPolytope hPint hK_edge hF₀ hG' hF₀G'
      hKF₀ hKG' hu₀n hu₀m hu'n hu'm]
    refine ⟨hy_gen.1, (projectsTo_def K (y t)).mpr ht_projK, ?_⟩
    let z_t := faceOrthProj F₀ (y t)
    let w_t := faceOrthProj K (y t)
    have hz_t_F₀ : z_t ∈ F₀ := (projectsTo_def F₀ (y t)).mp
      ((mem_activeRegion_of_isFacet_iff_projectsTo hP.isPolytope hPint hF₀).mp hy_F0).2
    have horth_zw : z_t - w_t ∈ (vectorSpan ℝ K)ᗮ := by
      have h1 : y t - w_t ∈ (vectorSpan ℝ K)ᗮ :=
        sub_faceOrthProj_mem_orthogonal_vectorSpan hK_edge.2.1 (y t)
      have h2 : y t - z_t ∈ (vectorSpan ℝ K)ᗮ := by
        rw [hdiff_t t]
        exact (vectorSpan ℝ K)ᗮ.smul_mem _ hu0_orth_K
      rw [show z_t - w_t = (y t - w_t) - (y t - z_t) by abel]
      exact (vectorSpan ℝ K)ᗮ.sub_mem h1 h2
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp (hspan_orth horth_zw)
    have hzw_eq : z_t - w_t = α • (-u₀) + β • (-u') := hαβ.symm
    have hinner_u0 : ⟪z_t - w_t, -u₀⟫ = 0 := by
      have hzw_span : z_t - w_t ∈ vectorSpan ℝ F₀ := by
        rw [← direction_affineSpan]
        exact AffineSubspace.vsub_mem_direction (faceOrthProj_mem_affineSpan hF₀.nonempty (y t))
          (affineSpan_mono ℝ hKF₀ (faceOrthProj_mem_affineSpan hK_edge.2.1 (y t)))
      have horth_u0 := (Submodule.mem_orthogonal (vectorSpan ℝ F₀) u₀).mp
        (Convex.normalCone_subset_orthogonal_vectorSpan P F₀ hu₀m) _ hzw_span
      rw [inner_neg_right, horth_u0, neg_zero]
    have hα_eq : α = -⟪u₀, u'⟫ * β := by
      have h1 := hinner_u0
      rw [hzw_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, hu₀n, one_pow,
        mul_one, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm] at h1
      linarith
    have hβ_eq : β = ⟪z_t - w_t, -u'⟫ / (1 - ⟪u₀, u'⟫ ^ 2) := by
      have h1 : ⟪z_t - w_t, -u'⟫ = (1 - ⟪u₀, u'⟫ ^ 2) * β := by
        rw [hzw_eq, hα_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_neg_left, inner_neg_right, neg_neg, inner_neg_left, inner_neg_right, neg_neg,
          real_inner_self_eq_norm_sq, hu'n, one_pow, mul_one]
        ring
      rw [h1, mul_div_cancel_left₀ _ h1c_pos.ne']
    have hβ_nn : 0 ≤ β := by
      rw [hβ_eq]
      refine div_nonneg ?_ h1c_pos.le
      rw [inner_neg_right, inner_sub_left, neg_sub, sub_nonneg]
      exact (hu'm (hKG' ht_projK)).2 z_t (hF₀.isFace.subset hz_t_F₀)
    have hcomb : y t - w_t = (t * s₀ + α) • (-u₀) + β • (-u') := by
      have hid : y t - w_t = (y t - z_t) + (z_t - w_t) := by abel
      rw [hid, hdiff_t t, hzw_eq]; module
    refine ⟨t * s₀ + α, ?_, β, hβ_nn, hcomb⟩
    rw [hα_eq, hβ_eq]; simpa [neg_mul, sub_eq_add_neg] using ht_α
  exact ten_le_maxNormalCount_of_four_edges hP.isPolytope hPint hy_gen he₀.1 he₁.1 he₂.1
    hK_edge h01 h12 h20 hKne0 hKne1 hKne2 hy_e0 hy_e1 hy_e2 hy_K

end NiceVertexCases

end Papers.arxiv_2406_01773
