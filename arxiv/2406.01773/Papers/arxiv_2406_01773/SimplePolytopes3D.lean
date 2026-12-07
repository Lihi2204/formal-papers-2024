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

public import Papers.arxiv_2406_01773.MorseAndBounds
public import Papers.arxiv_2406_01773.VertexLink3D

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Geometry.Convex.Polytope.SimplexCriteria
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Three-Dimensional Simple Polytopes and the 10-Normals Lower Bounds

Formalization of Sections 4–5 (`ConcNormals.tex`, lines 742–872) of Nasonov–Panina–Siersma,
*Concurrent normals problem for convex polytopes and Euclidean distance degree*
(`arXiv:2406.01773v2`), under standard Lean axioms:

- Lines 742–755: `vertex_activeRegion_near_vertex_iff`,
  `edge_activeRegion_near_vertex_iff`, `facet_activeRegion_near_vertex_iff`,
  `exists_eight_normals_near_niceVertex`.

## Formalization Notes

None (Section 5 results appear in `SimplePolytopes3DApplications.lean`).
-/

public section

open Set Filter Topology Real InnerProductGeometry MeasureTheory
open scoped Pointwise RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2406_01773

/-! ### 1. Polytope-level vertex, edge, and facet criteria -/

section LocalActiveRegionCriteria

private lemma extremePoint_notMem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

/-- If `v` is a vertex (extreme point) of `P` and `y ∈ interior P`, then `y - v ≠ 0`. -/
theorem sub_ne_zero_of_mem_interior_of_mem_extremePoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {P : Set E} {v y : E}
    (hv : v ∈ P.extremePoints ℝ) (hy : y ∈ interior P) : y - v ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ extremePoint_notMem_interior hv (h ▸ hy)

/-- Characterization of `interior (activeRegion P F)` via `faceOrthProj F y` and
`intrinsicInterior ℝ (innerNormalCone P F)`. -/
theorem mem_interior_activeRegion_iff_faceOrthProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P F : Set E} (hP : Convex.IsPolytope P)
    (hF : F ∈ properFaces P) {y : E} :
    y ∈ interior (activeRegion P F) ↔
      y ∈ interior P ∧ faceOrthProj F y ∈ intrinsicInterior ℝ F ∧
        y - faceOrthProj F y ∈ intrinsicInterior ℝ (innerNormalCone P F) := by
  rw [(interior_activeRegion_eq hP hF).1, Set.mem_inter_iff, Set.mem_add]
  refine ⟨fun ⟨⟨u, hu, z, hz, huz⟩, hy⟩ ↦ ?_, fun ⟨hy, hz, hu⟩ ↦
    ⟨⟨y - faceOrthProj F y, hu, faceOrthProj F y, hz, sub_add_cancel y _⟩, hy⟩⟩
  have hyz : y - z = u := by rw [← huz, add_sub_cancel_right]
  have hz_eq := eq_faceOrthProj_of_mem_innerNormalCone (intrinsicInterior_subset hz)
    (hyz ▸ intrinsicInterior_subset hu)
  exact ⟨hy, hz_eq ▸ hz, by rwa [← hz_eq, hyz]⟩

private lemma eq_of_isFacet_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P F G : Set E}
    (hP : Convex.IsPolytope P) (hF : Convex.IsFacet P F) (hG : Convex.IsFacet P G)
    (hsub : F ⊆ G) : F = G := by
  by_contra hne
  have hlt := TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
    (hF.isFace.convex hP.convex) hF.nonempty hsub (Set.disjoint_left.mpr fun _ hxF hxG ↦
      hne ((hF.isFace.mono hG.isFace.subset hsub).eq_of_mem_intrinsicInterior
        (intrinsicInterior_subset hxF) hxG))
  have h1 := hF.finrank_vectorSpan; have h2 := hG.finrank_vectorSpan; omega

private lemma mem_intrinsicInterior_facet_iff_lt_other_facets {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P)
    (u : {G : Set E // Convex.IsFacet P G} → E) (c : {G : Set E // Convex.IsFacet P G} → ℝ)
    (huc : ∀ G, ‖u G‖ = 1 ∧ u G ∈ Convex.normalCone P G.1 ∧
      G.1 = Convex.supportFaceSet P (u G) ∧ ∀ x ∈ G.1, ⟪x, u G⟫ = c G)
    (hP_eq : P = ⋂ G : {G : Set E // Convex.IsFacet P G}, {x : E | ⟪x, u G⟫ ≤ c G})
    (F : {G : Set E // Convex.IsFacet P G}) {z : E} (hz : z ∈ affineSpan ℝ F.1) :
    z ∈ intrinsicInterior ℝ F.1 ↔
      ∀ G : {G : Set E // Convex.IsFacet P G}, G ≠ F → ⟪z, u G⟫ < c G := by
  have hfin : Finite {G : Set E // Convex.IsFacet P G} := hP.finite_facets.to_subtype
  have haff_eq : ∀ x ∈ affineSpan ℝ F.1, ⟪x, u F⟫ = c F := fun x hx ↦ by
    let φ : E →ᵃ[ℝ] ℝ := (innerSL ℝ (u F)).toAffineMap
    have hφ (w : E) : φ w = ⟪w, u F⟫ := by change ⟪u F, w⟫ = ⟪w, u F⟫; exact real_inner_comm _ _
    rw [← hφ x]
    exact AffineMap.eqOn_affineSpan (f := φ) (g := AffineMap.const ℝ E (c F))
      (fun w hw ↦ (hφ w).trans ((huc F).2.2.2 w hw)) hx
  constructor
  · intro hz_ri G hGF
    have hzP : z ∈ P := F.2.isFace.subset (intrinsicInterior_subset hz_ri)
    have hle : ⟪z, u G⟫ ≤ c G := by rw [hP_eq, Set.mem_iInter] at hzP; exact hzP G
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hzG : z ∈ G.1 := by
      rw [(huc G).2.2.1, Convex.mem_supportFaceSet_iff]
      exact ⟨hzP, fun y hyP ↦ by rw [heq]; rw [hP_eq, Set.mem_iInter] at hyP; exact hyP G⟩
    have hFG : F.1 ⊆ G.1 := by
      rw [(Convex.eq_minimalFace_iff_mem_intrinsicInterior hP F.2.isFace hzP).mpr hz_ri]
      exact Convex.minimalFace_subset G.2.isFace hzG
    exact hGF (Subtype.ext (eq_of_isFacet_subset hP F.2 G.2 hFG).symm)
  · intro hlt
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨hz, ?_⟩
    have hev : ∀ᶠ x in 𝓝 z, ∀ G : {G : Set E // Convex.IsFacet P G}, G ≠ F → ⟪x, u G⟫ < c G :=
      Filter.eventually_all.mpr fun G ↦ by
        by_cases hGF : G = F
        · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hGF hne
        · filter_upwards [(continuous_id.inner continuous_const).continuousAt.eventually_lt
            continuousAt_const (hlt G hGF)] with x hx _ using hx
    filter_upwards [hev] with x hx hxA
    have hxF : ⟪x, u F⟫ = c F := haff_eq x hxA
    have hxP : x ∈ P := by
      rw [hP_eq, Set.mem_iInter]; intro G
      by_cases hGF : G = F
      · subst hGF; exact hxF.le
      · exact (hx G hGF).le
    rw [(huc F).2.2.1, Convex.mem_supportFaceSet_iff]
    exact ⟨hxP, fun y hyP ↦ by rw [hxF]; rw [hP_eq, Set.mem_iInter] at hyP; exact hyP F⟩

/-- An interior point of a polytope is characterized by strict facet halfspace inequalities. -/
theorem mem_interior_polytope_iff_lt_facets {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P)
    (u : {G : Set E // Convex.IsFacet P G} → E) (c : {G : Set E // Convex.IsFacet P G} → ℝ)
    (huc : ∀ G, ‖u G‖ = 1 ∧ u G ∈ Convex.normalCone P G.1 ∧
      G.1 = Convex.supportFaceSet P (u G) ∧ ∀ x ∈ G.1, ⟪x, u G⟫ = c G)
    (hP_eq : P = ⋂ G : {G : Set E // Convex.IsFacet P G}, {x : E | ⟪x, u G⟫ ≤ c G})
    {y : E} :
    y ∈ interior P ↔ ∀ G : {G : Set E // Convex.IsFacet P G}, ⟪y, u G⟫ < c G := by
  have hfin : Finite {G : Set E // Convex.IsFacet P G} := hP.finite_facets.to_subtype
  constructor
  · intro hy G
    have hle : ⟪y, u G⟫ ≤ c G := by
      have hp := interior_subset hy; rw [hP_eq, Set.mem_iInter] at hp; exact hp G
    refine lt_of_le_of_ne hle fun heq ↦ G.2.ne <|
      face_eq_of_mem_intrinsicInterior G.2.isFace ?_ (interior_subset_intrinsicInterior hy)
    rw [(huc G).2.2.1, Convex.mem_supportFaceSet_iff]
    exact ⟨interior_subset hy, fun w hwP ↦ by
      rw [heq]; rw [hP_eq, Set.mem_iInter] at hwP; exact hwP G⟩
  · intro hlt
    refine mem_interior.mpr ⟨⋂ G : {G : Set E // Convex.IsFacet P G}, {x : E | ⟪x, u G⟫ < c G},
      fun x hx ↦ ?_, isOpen_iInter_of_finite fun G ↦ isOpen_lt
        (continuous_id.inner continuous_const) continuous_const, Set.mem_iInter.mpr hlt⟩
    rw [hP_eq, Set.mem_iInter]; intro G
    exact le_of_lt (show ⟪x, u G⟫ < c G from Set.mem_iInter.mp hx G)

private lemma eventually_lt_nonincident_facets {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} (hP : Convex.IsPolytope P)
    (u : {G : Set E // Convex.IsFacet P G} → E) (c : {G : Set E // Convex.IsFacet P G} → ℝ)
    (huc : ∀ G, ‖u G‖ = 1 ∧ u G ∈ Convex.normalCone P G.1 ∧
      G.1 = Convex.supportFaceSet P (u G) ∧ ∀ x ∈ G.1, ⟪x, u G⟫ = c G)
    (hP_eq : P = ⋂ G : {G : Set E // Convex.IsFacet P G}, {x : E | ⟪x, u G⟫ ≤ c G})
    {v : E} (hvP : v ∈ P) :
    ∀ᶠ z in 𝓝 v, ∀ G : {G : Set E // Convex.IsFacet P G}, v ∉ G.1 → ⟪z, u G⟫ < c G := by
  have hfin : Finite {G : Set E // Convex.IsFacet P G} := hP.finite_facets.to_subtype
  refine Filter.eventually_all.mpr fun G ↦ ?_
  by_cases hvG : v ∈ G.1
  · exact Filter.Eventually.of_forall fun _ hnv ↦ absurd hvG hnv
  · have hle : ⟪v, u G⟫ ≤ c G := by rw [hP_eq, Set.mem_iInter] at hvP; exact hvP G
    have hlt : ⟪v, u G⟫ < c G := lt_of_le_of_ne hle fun heq ↦ hvG <| by
      rw [(huc G).2.2.1, Convex.mem_supportFaceSet_iff]
      exact ⟨hvP, fun y hyP ↦ by rw [heq]; rw [hP_eq, Set.mem_iInter] at hyP; exact hyP G⟩
    exact ((continuous_id.inner continuous_const).continuousAt.eventually_lt
      continuousAt_const hlt).mono fun _ hx _ ↦ hx

private lemma pos_of_mem_intrinsicInterior_inner_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} {a y x : E} (hx : x ∈ intrinsicInterior ℝ S)
    (hy_dir : y ∈ vectorSpan ℝ S) (hS : ∀ z ∈ S, 0 ≤ ⟪a, z⟫) (hay : 0 < ⟪a, y⟫) :
    0 < ⟪a, x⟫ := by
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hx
  have hcont : Continuous fun t : ℝ ↦ x - t • y :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x - t • y ∈ S := by
    filter_upwards [(hcont.continuousAt (x := (0 : ℝ))).eventually (by simpa using hx.2)]
      with t ht
    apply ht
    rw [show x - t • y = (-t) • y +ᵥ x by rw [vadd_eq_add, sub_eq_add_neg, neg_smul, add_comm]]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (direction_affineSpan ℝ S ▸ (vectorSpan ℝ S).smul_mem (-t) hy_dir) hx.1
  obtain ⟨t, ht_mem, ht_pos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) from self_mem_nhdsWithin)).exists
  have hnn := hS _ ht_mem
  rw [inner_sub_right, real_inner_smul_right] at hnn
  nlinarith [mul_pos (mem_Ioi.mp ht_pos) hay]

private lemma vectorSpan_segment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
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

private lemma faceOrthProj_edge_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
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
    rw [hseg, vectorSpan_segment]
    refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.mem_span_singleton.mpr ⟨‖w - v‖, by
          dsimp [d]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]⟩)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))))
  have hdir : ⟪y - v, d⟫ • d ∈ (affineSpan ℝ e).direction := by
    rw [direction_affineSpan]; exact (vectorSpan ℝ e).smul_mem _ hd_mem
  refine faceOrthProj_eq_of_mem_affineSpan_of_orthogonal ⟨v, hv_mem⟩
    (by rw [show v + ⟪y - v, d⟫ • d = ⟪y - v, d⟫ • d +ᵥ v by rw [vadd_eq_add, add_comm]]
        exact AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ e hv_mem)) ?_
  rw [hspan_eq, Submodule.mem_orthogonal_singleton_iff_inner_left,
    show y - (v + ⟪y - v, d⟫ • d) = (y - v) - ⟪y - v, d⟫ • d by abel,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd_norm, one_pow,
    mul_one, sub_self]

private lemma mem_intrinsicInterior_segment_of_proj_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v w z : E} (hw : w ≠ v)
    (hlt : ⟪z - v, ‖w - v‖⁻¹ • (w - v)⟫ < ‖w - v‖) :
    let d : E := ‖w - v‖⁻¹ • (w - v)
    v + ⟪z - v, d⟫ • d ∈ intrinsicInterior ℝ (segment ℝ v w) ↔ 0 < ⟪z - v, d⟫ := by
  dsimp only; set d : E := ‖w - v‖⁻¹ • (w - v)
  have hL : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hd_norm : ‖d‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne']
  have hv_aff : v ∈ affineSpan ℝ (segment ℝ v w) := subset_affineSpan ℝ _ (left_mem_segment ℝ v w)
  have hspan_d : vectorSpan ℝ (segment ℝ v w) = Submodule.span ℝ {d} := by
    rw [vectorSpan_segment]
    refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.mem_span_singleton.mpr ⟨‖w - v‖, by
          dsimp [d]; rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]⟩)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))))
  have hline (t : ℝ) : v + t • d ∈ affineSpan ℝ (segment ℝ v w) := by
    rw [show v + t • d = t • d +ᵥ v by rw [vadd_eq_add, add_comm]]
    exact AffineSubspace.vadd_mem_of_mem_direction ((affineSpan ℝ _).direction.smul_mem t
      (by rw [direction_affineSpan, hspan_d]; exact Submodule.subset_span (Set.mem_singleton _)))
      hv_aff
  have hcoord (y : E) (hy : y ∈ affineSpan ℝ (segment ℝ v w)) : y = v + ⟪y - v, d⟫ • d := by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (by rw [← hspan_d, ← direction_affineSpan]; exact AffineSubspace.vsub_mem_direction hy hv_aff)
    have hyt : y = v + t • d := by rw [vsub_eq_sub] at ht; calc
      y = v + (y - v) := by abel
      _ = v + t • d := by rw [ht]
    have hinner : ⟪y - v, d⟫ = t := by
      rw [hyt, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd_norm,
        one_pow, mul_one]
    rw [hinner, ← hyt]
  have hseg_iff (t : ℝ) : v + t • d ∈ segment ℝ v w ↔ 0 ≤ t ∧ t ≤ ‖w - v‖ := by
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
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  constructor
  · rintro ⟨_, hev⟩
    have hcont : Continuous fun t : ℝ ↦ v + t • d :=
      continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.eventually_nhds_iff.mp ((hcont.continuousAt (x := ⟪z - v, d⟫)).eventually hev)
    have hmem_neg := hδ_sub (show dist (⟪z - v, d⟫ - δ / 2) ⟪z - v, d⟫ < δ by
      rw [Real.dist_eq, show ⟪z - v, d⟫ - δ / 2 - ⟪z - v, d⟫ = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ_pos)]; linarith) (hline _)
    linarith [(hseg_iff _).mp hmem_neg |>.1]
  · intro hpos
    refine ⟨hline _, ?_⟩
    have hcont : Continuous fun y : E ↦ ⟪y - v, d⟫ :=
      (continuous_id.sub continuous_const).inner continuous_const
    have hval : ⟪v + ⟪z - v, d⟫ • d - v, d⟫ = ⟪z - v, d⟫ := by
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd_norm, one_pow,
        mul_one]
    filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt (hval.symm ▸ hpos),
      hcont.continuousAt.eventually_lt continuousAt_const (hval.symm ▸ hlt)] with y hy1 hy2 hyA
    rw [hcoord y hyA]; exact (hseg_iff _).mpr ⟨hy1.le, hy2.le⟩

/-- Biorthogonal pairing between the incident edge rays `T.A, T.B, T.C` and inward unit facet
normals `-u₀, -u₁, -u₂` at a simple 3D vertex `v`. -/
theorem simpleVertex_dual_pairing {P F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    (hF₀ : Convex.IsFacet P F₀) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂) (h20f : F₂ ≠ F₀)
    (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
    (he0eq : e₀ = F₁ ∩ F₂) (he1eq : e₁ = F₂ ∩ F₀) (he2eq : e₂ = F₀ ∩ F₁)
    {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₀n : ‖u₀‖ = 1) (hu₀m : u₀ ∈ Convex.normalCone P F₀)
    (hu₁n : ‖u₁‖ = 1) (hu₁m : u₁ ∈ Convex.normalCone P F₁)
    (hu₂n : ‖u₂‖ = 1) (hu₂m : u₂ ∈ Convex.normalCone P F₂) :
    let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    (0 < ⟪T.A.1, -u₀⟫ ∧ ⟪T.A.1, -u₁⟫ = 0 ∧ ⟪T.A.1, -u₂⟫ = 0) ∧
    (⟪T.B.1, -u₀⟫ = 0 ∧ 0 < ⟪T.B.1, -u₁⟫ ∧ ⟪T.B.1, -u₂⟫ = 0) ∧
    (⟪T.C.1, -u₀⟫ = 0 ∧ ⟪T.C.1, -u₁⟫ = 0 ∧ 0 < ⟪T.C.1, -u₂⟫) := by
  dsimp only; set T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
  obtain ⟨hA, hB, hC⟩ := polarDual_vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq
    hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
  have hp0 : 0 < ⟪T.A.1, -u₀⟫ := by
    rw [← hA, real_inner_comm]
    simpa [SphericalTriangle.polarDual_cycle, SphericalTriangle.cycle_C] using
      T.cycle.inner_polarDual_C_self_pos
  have hp1 : 0 < ⟪T.B.1, -u₁⟫ := by
    rw [← hB, real_inner_comm]
    simpa [SphericalTriangle.polarDual_cycle, SphericalTriangle.cycle_C] using
      T.cycle.cycle.inner_polarDual_C_self_pos
  have hp2 : 0 < ⟪T.C.1, -u₂⟫ := by
    rw [← hC, real_inner_comm]; exact T.inner_polarDual_C_self_pos
  refine ⟨⟨hp0, ?_, ?_⟩, ⟨?_, hp1, ?_⟩, ⟨?_, ?_, hp2⟩⟩
  · rw [← hB, real_inner_comm]; exact T.inner_polarDual_B_A
  · rw [← hC, real_inner_comm]; exact T.inner_polarDual_C_A
  · rw [← hA, real_inner_comm]; exact T.inner_polarDual_A_B
  · rw [← hC, real_inner_comm]; exact T.inner_polarDual_C_B
  · rw [← hA, real_inner_comm]; exact T.inner_polarDual_A_C
  · rw [← hB, real_inner_comm]; exact T.inner_polarDual_B_C

private lemma simpleVertex_interior_sub_pos {P F : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hF : Convex.IsFacet P F)
    {v u y : EuclideanSpace ℝ (Fin 3)} (hvF : v ∈ F) (hun : ‖u‖ = 1)
    (hum : u ∈ Convex.normalCone P F) (hy : y ∈ interior P) : 0 < ⟪y - v, -u⟫ := by
  have hsupp := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hun hum).1
  have hlt : ⟪y, u⟫ < ⟪v, u⟫ := lt_of_le_of_ne ((hum hvF).2 y (interior_subset hy)) fun heq ↦
    hF.ne <| face_eq_of_mem_intrinsicInterior hF.isFace
      (hsupp ▸ ⟨interior_subset hy, fun p hp ↦ heq.symm ▸ (hum hvF).2 p hp⟩)
      (interior_subset_intrinsicInterior hy)
  rw [inner_sub_left, inner_neg_right, inner_neg_right]; linarith

private lemma simpleVertex_facets_normals {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) :
    ∃ F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3)), ∃ u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3),
      (Convex.IsFacet P F₀ ∧ Convex.IsFacet P F₁ ∧ Convex.IsFacet P F₂) ∧
      (F₀ ≠ F₁ ∧ F₁ ≠ F₂ ∧ F₂ ≠ F₀) ∧ (v ∈ F₀ ∧ v ∈ F₁ ∧ v ∈ F₂) ∧
      (e₀ = F₁ ∩ F₂ ∧ e₁ = F₂ ∩ F₀ ∧ e₂ = F₀ ∩ F₁) ∧
      {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F ∧ v ∈ F} = {F₀, F₁, F₂} ∧
      (‖u₀‖ = 1 ∧ u₀ ∈ Convex.normalCone P F₀) ∧ (‖u₁‖ = 1 ∧ u₁ ∈ Convex.normalCone P F₁) ∧
      (‖u₂‖ = 1 ∧ u₂ ∈ Convex.normalCone P F₂) := by
  obtain ⟨⟨F₀, F₁, F₂⟩, ⟨hF₀, hF₁, hF₂, h01f, h12f, h20f, hv0, hv1, hv2, he0eq, he1eq, he2eq,
    hfacets⟩, -⟩ :=
    exists_facets_of_three_edges_of_isSimplePolytope hP hPint hv he₀ he₁ he₂ h01 h12 h20
  obtain ⟨u₀, hu₀, -⟩ := hP.isPolytope.existsUnique_unit_normal_of_isFacet hPint hF₀
  obtain ⟨u₁, hu₁, -⟩ := hP.isPolytope.existsUnique_unit_normal_of_isFacet hPint hF₁
  obtain ⟨u₂, hu₂, -⟩ := hP.isPolytope.existsUnique_unit_normal_of_isFacet hPint hF₂
  exact ⟨F₀, F₁, F₂, u₀, u₁, u₂, ⟨hF₀, hF₁, hF₂⟩, ⟨h01f, h12f, h20f⟩, ⟨hv0, hv1, hv2⟩,
    ⟨he0eq, he1eq, he2eq⟩, hfacets, hu₀, hu₁, hu₂⟩

/-- Characterization of `innerNormalCone P {v}` and its intrinsic interior in terms of the
incident edge directions at a simple 3D vertex `v`. -/
theorem innerNormalCone_singleton_simpleVertex
    {P F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    (hF₀ : Convex.IsFacet P F₀) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂) (h20f : F₂ ≠ F₀)
    (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
    (he0eq : e₀ = F₁ ∩ F₂) (he1eq : e₁ = F₂ ∩ F₀) (he2eq : e₂ = F₀ ∩ F₁)
    {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₀n : ‖u₀‖ = 1) (hu₀m : u₀ ∈ Convex.normalCone P F₀)
    (hu₁n : ‖u₁‖ = 1) (hu₁m : u₁ ∈ Convex.normalCone P F₁)
    (hu₂n : ‖u₂‖ = 1) (hu₂m : u₂ ∈ Convex.normalCone P F₂) :
    let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    innerNormalCone P {v} =
      {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ ⟪T.A.1, x⟫ ∧ 0 ≤ ⟪T.B.1, x⟫ ∧ 0 ≤ ⟪T.C.1, x⟫} ∧
    intrinsicInterior ℝ (innerNormalCone P {v}) =
      {x : EuclideanSpace ℝ (Fin 3) | 0 < ⟪T.A.1, x⟫ ∧ 0 < ⟪T.B.1, x⟫ ∧ 0 < ⟪T.C.1, x⟫} := by
  dsimp only; set T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
  obtain ⟨w₀, hw₀, hseg₀, -⟩ :=
    (existsUnique_otherEndpoint_of_isEdge hP.isPolytope he₀.1 hv he₀.2).exists
  obtain ⟨w₁, hw₁, hseg₁, -⟩ :=
    (existsUnique_otherEndpoint_of_isEdge hP.isPolytope he₁.1 hv he₁.2).exists
  obtain ⟨w₂, hw₂, hseg₂, -⟩ :=
    (existsUnique_otherEndpoint_of_isEdge hP.isPolytope he₂.1 hv he₂.2).exists
  obtain ⟨⟨hA0, hA1, hA2⟩, ⟨hB0, hB1, hB2⟩, ⟨hC0, hC1, hC2⟩⟩ :=
    simpleVertex_dual_pairing hP hPint hv he₀ he₁ he₂ h01 h12 h20
      hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq
      hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
  let bas := basisOfLinearIndependentOfCardEqFinrank T.linearIndependent (by simp)
  have hcone_eq : innerNormalCone P {v} =
      {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ ⟪T.A.1, x⟫ ∧ 0 ≤ ⟪T.B.1, x⟫ ∧ 0 ≤ ⟪T.C.1, x⟫} := by
    ext x
    rw [mem_innerNormalCone_iff (Set.singleton_subset_iff.mpr (extremePoints_subset hv)),
      Set.mem_ofPred_eq]
    constructor
    · intro hx
      have hdir : ∀ (E : Set (EuclideanSpace ℝ (Fin 3))) (hE : Convex.IsEdge P E ∧ v ∈ E)
          (w : EuclideanSpace ℝ (Fin 3)) (hwne : w ≠ v) (hseg : E = segment ℝ v w),
          0 ≤ ⟪(edgeUnitDir P E v).1, x⟫ := fun E hE w hwne hseg ↦ by
        rw [edgeUnitDir_eq hP.isPolytope hE.1 hv hE.2 hwne hseg, inner_normalizeS2_left]
        exact div_nonneg (hx v rfl _ (hE.1.1.subset (hseg ▸ right_mem_segment ℝ v w)))
          (norm_nonneg _)
      exact ⟨by rw [vertexSphericalTriangle_A]; exact hdir e₀ he₀ w₀ hw₀ hseg₀,
        by rw [vertexSphericalTriangle_B]; exact hdir e₁ he₁ w₁ hw₁ hseg₁,
        by rw [vertexSphericalTriangle_C]; exact hdir e₂ he₂ w₂ hw₂ hseg₂⟩
    · rintro ⟨hxA, hxB, hxC⟩ z hz p hp
      rw [Set.mem_singleton_iff.mp hz]
      have hrep := (bas.sum_repr (p - v)).symm
      rw [Fin.sum_univ_three, show bas 0 = T.A.1 by simp [bas],
        show bas 1 = T.B.1 by simp [bas], show bas 2 = T.C.1 by simp [bas]] at hrep
      have hpu (F : Set (EuclideanSpace ℝ (Fin 3))) (hvF : v ∈ F)
          {u : EuclideanSpace ℝ (Fin 3)} (hum : u ∈ Convex.normalCone P F) :
          0 ≤ ⟪p - v, -u⟫ := by
        rw [inner_sub_left, inner_neg_right, inner_neg_right, sub_nonneg, neg_le_neg_iff]
        exact (hum hvF).2 p hp
      have hp0 := congrArg (fun q ↦ ⟪q, -u₀⟫) hrep
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hB0, hC0, mul_zero, mul_zero, add_zero, add_zero] at hp0
      have hp1 := congrArg (fun q ↦ ⟪q, -u₁⟫) hrep
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hA1, hC1, mul_zero, mul_zero, zero_add, add_zero] at hp1
      have hp2 := congrArg (fun q ↦ ⟪q, -u₂⟫) hrep
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hA2, hB2, mul_zero, mul_zero, zero_add, zero_add] at hp2
      have hc0 := nonneg_of_mul_nonneg_left (hp0 ▸ hpu F₀ hv0 hu₀m) hA0
      have hc1 := nonneg_of_mul_nonneg_left (hp1 ▸ hpu F₁ hv1 hu₁m) hB1
      have hc2 := nonneg_of_mul_nonneg_left (hp2 ▸ hpu F₂ hv2 hu₂m) hC2
      rw [hrep, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left]
      exact add_nonneg (add_nonneg (mul_nonneg hc0 hxA) (mul_nonneg hc1 hxB)) (mul_nonneg hc2 hxC)
  let K_int : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | 0 < ⟪T.A.1, x⟫ ∧ 0 < ⟪T.B.1, x⟫ ∧ 0 < ⟪T.C.1, x⟫}
  have hK_open : IsOpen K_int := by
    have hc (a : EuclideanSpace ℝ (Fin 3)) :
        IsOpen {x : EuclideanSpace ℝ (Fin 3) | 0 < ⟪a, x⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_id)
    exact (hc T.A.1).inter ((hc T.B.1).inter (hc T.C.1))
  obtain ⟨w, hwA, hwB, hwC⟩ := T.exists_openHemisphere
  have hK_sub : K_int ⊆ interior (innerNormalCone P {v}) :=
    interior_maximal (fun x hx ↦ hcone_eq ▸ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩) hK_open
  have hvspan_top : vectorSpan ℝ (innerNormalCone P {v}) = ⊤ := by
    have haff : affineSpan ℝ (innerNormalCone P {v}) = ⊤ :=
      top_le_iff.mp ((hK_open.affineSpan_eq_top ⟨w, hwA, hwB, hwC⟩) ▸
        affineSpan_mono ℝ (hK_sub.trans interior_subset))
    rw [← direction_affineSpan, haff, AffineSubspace.direction_top]
  refine ⟨hcone_eq,
    Subset.antisymm (fun x hx ↦ ?_) (hK_sub.trans interior_subset_intrinsicInterior)⟩
  have hS : ∀ z ∈ innerNormalCone P {v},
      0 ≤ ⟪T.A.1, z⟫ ∧ 0 ≤ ⟪T.B.1, z⟫ ∧ 0 ≤ ⟪T.C.1, z⟫ := fun z hz ↦ by
    have hz' : z ∈ {x : EuclideanSpace ℝ (Fin 3) |
        0 ≤ ⟪T.A.1, x⟫ ∧ 0 ≤ ⟪T.B.1, x⟫ ∧ 0 ≤ ⟪T.C.1, x⟫} := hcone_eq ▸ hz
    exact hz'
  exact ⟨pos_of_mem_intrinsicInterior_inner_nonneg hx (hvspan_top ▸ Submodule.mem_top)
      (fun z hz ↦ (hS z hz).1) hA0,
    pos_of_mem_intrinsicInterior_inner_nonneg hx (hvspan_top ▸ Submodule.mem_top)
      (fun z hz ↦ (hS z hz).2.1) hB1,
    pos_of_mem_intrinsicInterior_inner_nonneg hx (hvspan_top ▸ Submodule.mem_top)
      (fun z hz ↦ (hS z hz).2.2) hC2⟩

private lemma sphericalDist_le_pi_div_two_iff {X Y : S2} :
    sphericalDist X Y ≤ π / 2 ↔ 0 ≤ ⟪X.1, Y.1⟫ := by
  rw [← not_lt, pi_div_two_lt_sphericalDist_iff, not_lt]

private lemma zero_le_div_iff_of_pos {a b : ℝ} (hb : 0 < b) : 0 ≤ a / b ↔ 0 ≤ a :=
  ⟨fun h ↦ by nlinarith [div_mul_cancel₀ a hb.ne'], fun h ↦ div_nonneg h hb.le⟩

/-- **Polytope-level Lemma `\label{LemmaCriterionMaxMin Sadd}` (1): vertex active region**. -/
theorem vertex_activeRegion_near_vertex_iff
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P) :
    let hne : y - v ≠ 0 := sub_ne_zero_of_mem_interior_of_mem_extremePoints hv hy
    let Y := normalizeS2 (y - v) hne
    let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    (y ∈ activeRegion P {v} ↔
      sphericalDist Y T.A ≤ π / 2 ∧ sphericalDist Y T.B ≤ π / 2 ∧
        sphericalDist Y T.C ≤ π / 2) ∧
    (y ∈ interior (activeRegion P {v}) ↔
      sphericalDist Y T.A < π / 2 ∧ sphericalDist Y T.B < π / 2 ∧
        sphericalDist Y T.C < π / 2) := by
  dsimp only
  set hne := sub_ne_zero_of_mem_interior_of_mem_extremePoints hv hy
  set Y := normalizeS2 (y - v) hne
  obtain ⟨F₀, F₁, F₂, u₀, u₁, u₂, ⟨hF₀, hF₁, hF₂⟩, ⟨h01f, h12f, h20f⟩, ⟨hv0, hv1, hv2⟩,
    ⟨he0eq, he1eq, he2eq⟩, _, ⟨hu₀n, hu₀m⟩, ⟨hu₁n, hu₁m⟩, ⟨hu₂n, hu₂m⟩⟩ :=
    simpleVertex_facets_normals hP hPint hv he₀ he₁ he₂ h01 h12 h20
  obtain ⟨hcone, hri⟩ := innerNormalCone_singleton_simpleVertex hP hPint hv he₀ he₁ he₂ h01 h12
    h20 hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq
    hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
  have hnorm_pos : 0 < ‖y - v‖ := norm_pos_iff.mpr hne
  have hprop : ({v} : Set (EuclideanSpace ℝ (Fin 3))) ∈ properFaces P :=
    (activeRegion_of_mem_extremePoints hP.isPolytope hPint hv).1
  have hproj : faceOrthProj ({v} : Set (EuclideanSpace ℝ (Fin 3))) y = v :=
    faceOrthProj_eq_of_mem_affineSpan_of_orthogonal ⟨v, rfl⟩
      (subset_affineSpan ℝ ({v} : Set (EuclideanSpace ℝ (Fin 3))) rfl) (by simp)
  constructor
  · rw [mem_activeRegion_iff, hcone]
    simp only [Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq, hy, true_and,
      sphericalDist_le_pi_div_two_iff, Y, inner_normalizeS2_left,
      real_inner_comm (y - v), zero_le_div_iff_of_pos hnorm_pos]
  · rw [mem_interior_activeRegion_iff_faceOrthProj hP.isPolytope hprop, hproj,
      intrinsicInterior_singleton, hri,
      ← (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12
        h20).vertex_cone_mem_interior_iff_sphericalDist Y]
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, hy, true_and,
      Y, inner_normalizeS2_left, real_inner_comm (y - v), div_pos_iff_of_pos_right hnorm_pos]

private lemma simpleVertex_edge_cone_interior_iff
    {P F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    {F₀ : Set (EuclideanSpace ℝ (Fin 3))} (hF₀ : Convex.IsFacet P F₀)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂) (h20f : F₂ ≠ F₀)
    (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
    (he0eq : e₀ = F₁ ∩ F₂) (he1eq : e₁ = F₂ ∩ F₀) (he2eq : e₂ = F₀ ∩ F₁)
    {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₀n : ‖u₀‖ = 1) (hu₀m : u₀ ∈ Convex.normalCone P F₀)
    (hu₁n : ‖u₁‖ = 1) (hu₁m : u₁ ∈ Convex.normalCone P F₁)
    (hu₂n : ‖u₂‖ = 1) (hu₂m : u₂ ∈ Convex.normalCone P F₂)
    {x : EuclideanSpace ℝ (Fin 3)} (hx_orth : x ∈ (vectorSpan ℝ e₀)ᗮ) :
    let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    x ∈ intrinsicInterior ℝ (innerNormalCone P e₀) ↔
      0 < ⟪T.B.1 - ⟪T.B.1, T.A.1⟫ • T.A.1, x⟫ ∧
      0 < ⟪T.C.1 - ⟪T.C.1, T.A.1⟫ • T.A.1, x⟫ := by
  dsimp only; set T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
  obtain ⟨⟨_, _, _⟩, ⟨_, hB1, hB2⟩, ⟨_, hC1, hC2⟩⟩ :=
    simpleVertex_dual_pairing hP hPint hv he₀ he₁ he₂ h01 h12 h20
      hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq
      hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
  have hcone_eq := innerNormalCone_of_isEdge hP.isPolytope hPint he₀.1 hF₁ hF₂ h12f
    (he0eq ▸ Set.inter_subset_left) (he0eq ▸ Set.inter_subset_right) hu₁n hu₁m hu₂n hu₂m
  have horth_TA : ∀ z ∈ (vectorSpan ℝ e₀)ᗮ, ⟪T.A.1, z⟫ = 0 := fun z hz ↦ by
    obtain ⟨w₀, hw₀, hseg₀, -⟩ :=
      (existsUnique_otherEndpoint_of_isEdge hP.isPolytope he₀.1 hv he₀.2).exists
    have hmem_v : w₀ - v ∈ vectorSpan ℝ e₀ := by
      simpa only [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (hseg₀ ▸ right_mem_segment ℝ v w₀) he₀.2
    rw [vertexSphericalTriangle_A, edgeUnitDir_eq hP.isPolytope he₀.1 hv he₀.2 hw₀ hseg₀,
      inner_normalizeS2_left, (Submodule.mem_orthogonal _ z).mp hz _ hmem_v, zero_div]
  have hxA := horth_TA x hx_orth
  rw [show ⟪T.B.1 - ⟪T.B.1, T.A.1⟫ • T.A.1, x⟫ = ⟪T.B.1, x⟫ by
      rw [inner_sub_left, real_inner_smul_left, hxA, mul_zero, sub_zero],
    show ⟪T.C.1 - ⟪T.C.1, T.A.1⟫ • T.A.1, x⟫ = ⟪T.C.1, x⟫ by
      rw [inner_sub_left, real_inner_smul_left, hxA, mul_zero, sub_zero]]
  have hspan_orth : (vectorSpan ℝ e₀)ᗮ ≤ Submodule.span ℝ {-u₁, -u₂} := by
    rw [← hP.isPolytope.span_normalCone_eq_orthogonal_vectorSpan he₀.1.1 he₀.1.2.1,
      Submodule.span_le]
    intro w hw
    have hnw : -w ∈ innerNormalCone P e₀ := by
      rw [innerNormalCone_def, Set.mem_neg, neg_neg]; exact hw
    rw [hcone_eq, SetLike.mem_coe, Submodule.mem_span_pair] at hnw
    obtain ⟨r₁, r₂, hr⟩ := hnw
    refine SetLike.mem_coe.mpr <| Submodule.mem_span_pair.mpr ⟨-(r₁ : ℝ), -(r₂ : ℝ), ?_⟩
    have hr' : (r₁ : ℝ) • (-u₁) + (r₂ : ℝ) • (-u₂) = -w := hr
    rw [show w = -(-w) by abel, ← hr']; module
  have hpair (a b : ℝ) : ⟪T.B.1, a • (-u₁) + b • (-u₂)⟫ = a * ⟪T.B.1, -u₁⟫ ∧
      ⟪T.C.1, a • (-u₁) + b • (-u₂)⟫ = b * ⟪T.C.1, -u₂⟫ :=
    ⟨by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hB2, mul_zero, add_zero],
     by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hC1, mul_zero, zero_add]⟩
  have hmem_cone_iff : ∀ z ∈ (vectorSpan ℝ e₀)ᗮ,
      z ∈ innerNormalCone P e₀ ↔ 0 ≤ ⟪T.B.1, z⟫ ∧ 0 ≤ ⟪T.C.1, z⟫ := fun z hz ↦ by
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hspan_orth hz)
    obtain ⟨hBz, hCz⟩ := hab ▸ hpair a b
    rw [hBz, hCz, hcone_eq, SetLike.mem_coe, Submodule.mem_span_pair]
    refine ⟨?_, fun ⟨ha, hb⟩ ↦ ⟨⟨a, nonneg_of_mul_nonneg_left ha hB1⟩,
      ⟨b, nonneg_of_mul_nonneg_left hb hC2⟩, hab⟩⟩
    rintro ⟨a', b', hab'⟩
    obtain ⟨hBz', hCz'⟩ := hab' ▸ hpair a' b'
    exact ⟨hBz.symm ▸ hBz' ▸ mul_nonneg a'.2 hB1.le, hCz.symm ▸ hCz' ▸ mul_nonneg b'.2 hC2.le⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ innerNormalCone P e₀ :=
    (hmem_cone_iff 0 (Submodule.zero_mem _)).mpr (by simp)
  have hu1_mem : -u₁ ∈ innerNormalCone P e₀ := by
    rw [hcone_eq, SetLike.mem_coe, Submodule.mem_span_pair]; exact ⟨1, 0, by simp⟩
  have hu2_mem : -u₂ ∈ innerNormalCone P e₀ := by
    rw [hcone_eq, SetLike.mem_coe, Submodule.mem_span_pair]; exact ⟨0, 1, by simp⟩
  have haff_le : affineSpan ℝ (innerNormalCone P e₀) ≤ ((vectorSpan ℝ e₀)ᗮ).toAffineSubspace :=
    affineSpan_le.mpr (innerNormalCone_subset_orthogonal_vectorSpan P e₀)
  have hS : ∀ z ∈ innerNormalCone P e₀, 0 ≤ ⟪T.B.1, z⟫ ∧ 0 ≤ ⟪T.C.1, z⟫ := fun z hz ↦
    (hmem_cone_iff z (innerNormalCone_subset_orthogonal_vectorSpan P e₀ hz)).mp hz
  constructor
  · intro hx
    exact ⟨pos_of_mem_intrinsicInterior_inner_nonneg hx
        (by simpa using vsub_mem_vectorSpan ℝ hu1_mem h0_mem) (fun z hz ↦ (hS z hz).1) hB1,
      pos_of_mem_intrinsicInterior_inner_nonneg hx
        (by simpa using vsub_mem_vectorSpan ℝ hu2_mem h0_mem) (fun z hz ↦ (hS z hz).2) hC2⟩
  · rintro ⟨hB, hC⟩
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨?_, ?_⟩
    · obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hspan_orth hx_orth)
      have hx' : x = (a • (-u₁ -ᵥ (0 : EuclideanSpace ℝ (Fin 3))) +
          b • (-u₂ -ᵥ (0 : EuclideanSpace ℝ (Fin 3)))) +ᵥ (0 : EuclideanSpace ℝ (Fin 3)) := by
        simpa [vsub_eq_sub] using hab.symm
      have hd1 : -u₁ -ᵥ (0 : EuclideanSpace ℝ (Fin 3)) ∈
          (affineSpan ℝ (innerNormalCone P e₀)).direction := by
        rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hu1_mem h0_mem
      have hd2 : -u₂ -ᵥ (0 : EuclideanSpace ℝ (Fin 3)) ∈
          (affineSpan ℝ (innerNormalCone P e₀)).direction := by
        rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hu2_mem h0_mem
      rw [hx']
      exact AffineSubspace.vadd_mem_of_mem_direction
        ((affineSpan ℝ (innerNormalCone P e₀)).direction.add_mem
          ((affineSpan ℝ (innerNormalCone P e₀)).direction.smul_mem a hd1)
          ((affineSpan ℝ (innerNormalCone P e₀)).direction.smul_mem b hd2))
        (subset_affineSpan ℝ (innerNormalCone P e₀) h0_mem)
    · filter_upwards [(continuous_const.inner continuous_id).continuousAt.eventually
          (Ioi_mem_nhds hB),
        (continuous_const.inner continuous_id).continuousAt.eventually (Ioi_mem_nhds hC)] with
        z hzB hzC hzA
      exact (hmem_cone_iff z (haff_le hzA)).mpr ⟨hzB.le, hzC.le⟩

private lemma dim_vectorSpan_three {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hPint : (interior P).Nonempty) : Module.finrank ℝ (vectorSpan ℝ P) = 3 := by
  have htop : affineSpan ℝ P = ⊤ :=
    top_le_iff.mp ((isOpen_interior.affineSpan_eq_top hPint) ▸ affineSpan_mono ℝ interior_subset)
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin]

private lemma isEdge_of_mem_properFaces_three_one {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    {F : Set (EuclideanSpace ℝ (Fin 3))} :
    (F ∈ properFaces P ∧ morseIndexOfFace 3 F = 1) ↔ Convex.IsEdge P F := by
  have hdimP := dim_vectorSpan_three hPint
  refine ⟨fun ⟨hF, hidx⟩ ↦ ?_, fun hE ↦ ?_⟩
  · rcases three_properFace_classification hP hPint hF with
      ⟨_, h0⟩ | ⟨hedge, _⟩ | ⟨_, _, _, h2⟩ <;> [omega; exact hedge; omega]
  · obtain ⟨hFace, hEne, hEdim⟩ := Convex.isKFace_iff.mp (Convex.isEdge_iff.mp hE)
    have hdim1 : Module.finrank ℝ (vectorSpan ℝ F) = 1 := by rwa [Convex.affineDim_def] at hEdim
    exact ⟨mem_properFaces_iff.mpr ⟨hFace, hEne, fun h ↦ by rw [h, hdimP] at hdim1; omega⟩,
      by rw [morseIndexOfFace_def, hdim1]⟩

private lemma edge_activeRegion_near_vertex_proj_lt
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    {w₀ : EuclideanSpace ℝ (Fin 3)} (hw₀ : w₀ ≠ v) (he₀_seg : e₀ = segment ℝ v w₀)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P)
    (hy_proj : ⟪y - v, ‖w₀ - v‖⁻¹ • (w₀ - v)⟫ < ‖w₀ - v‖) :
    let hne : y - v ≠ 0 := sub_ne_zero_of_mem_interior_of_mem_extremePoints hv hy
    let Y := normalizeS2 (y - v) hne
    let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    y ∈ interior (activeRegion P e₀) ↔
      sphericalDist Y T.A < π / 2 ∧
      0 < ⟪Y.1, T.B.1⟫ - ⟪Y.1, T.A.1⟫ * ⟪T.A.1, T.B.1⟫ ∧
      0 < ⟪Y.1, T.C.1⟫ - ⟪Y.1, T.A.1⟫ * ⟪T.A.1, T.C.1⟫ := by
  dsimp only
  set hne := sub_ne_zero_of_mem_interior_of_mem_extremePoints hv hy
  set Y := normalizeS2 (y - v) hne
  set T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
  obtain ⟨F₀, F₁, F₂, u₀, u₁, u₂, ⟨hF₀, hF₁, hF₂⟩, ⟨h01f, h12f, h20f⟩, ⟨hv0, hv1, hv2⟩,
    ⟨he0eq, he1eq, he2eq⟩, _, ⟨hu₀n, hu₀m⟩, ⟨hu₁n, hu₁m⟩, ⟨hu₂n, hu₂m⟩⟩ :=
    simpleVertex_facets_normals hP hPint hv he₀ he₁ he₂ h01 h12 h20
  have he₀_prop : e₀ ∈ properFaces P :=
    ((isEdge_of_mem_properFaces_three_one hP.isPolytope hPint).mpr he₀.1).1
  have hTA_eq : T.A.1 = ‖w₀ - v‖⁻¹ • (w₀ - v) := by
    rw [vertexSphericalTriangle_A, edgeUnitDir_eq hP.isPolytope he₀.1 hv he₀.2 hw₀ he₀_seg,
      normalizeS2_val]
  have hproj_eq : faceOrthProj e₀ y = v + ⟪y - v, T.A.1⟫ • T.A.1 := by
    rw [faceOrthProj_edge_eq hw₀ he₀_seg y, hTA_eq]
  have hri_edge : faceOrthProj e₀ y ∈ intrinsicInterior ℝ e₀ ↔ 0 < ⟪y - v, T.A.1⟫ := by
    rw [hproj_eq, he₀_seg, hTA_eq]; exact mem_intrinsicInterior_segment_of_proj_lt hw₀ hy_proj
  have hcone_edge := simpleVertex_edge_cone_interior_iff hP hPint hv he₀ he₁ he₂ h01 h12 h20
    hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq
    hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m (sub_faceOrthProj_mem_orthogonal_vectorSpan he₀.1.2.1 y)
  dsimp only at hcone_edge
  have hAA : ⟪T.A.1, T.A.1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_s2 T.A, one_pow]
  have hsub_orth : ∀ W : S2,
      ⟪W.1 - ⟪W.1, T.A.1⟫ • T.A.1, y - faceOrthProj e₀ y⟫ =
        ⟪W.1 - ⟪W.1, T.A.1⟫ • T.A.1, y - v⟫ := fun W ↦ by
    rw [hproj_eq, show y - (v + ⟪y - v, T.A.1⟫ • T.A.1) = (y - v) - ⟪y - v, T.A.1⟫ • T.A.1 by abel]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hAA,
      mul_one, sub_self, sub_zero]
  have hnorm_pos : 0 < ‖y - v‖ := norm_pos_iff.mpr hne
  rw [mem_interior_activeRegion_iff_faceOrthProj hP.isPolytope he₀_prop, hri_edge, hcone_edge,
    hsub_orth T.B, hsub_orth T.C]
  dsimp only [T]
  rw [← (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12
    h20).edge_cone_mem_interior_iff_spherical Y]
  simp only [hy, true_and, Y, inner_normalizeS2_left, inner_normalizeS2_right,
    div_pos_iff_of_pos_right hnorm_pos, real_inner_comm (y - v)]

/-- **Polytope-level Lemma `\label{LemmaCriterionMaxMin Sadd}` (2): edge active region**. -/
theorem edge_activeRegion_near_vertex_iff
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    {w₀ : EuclideanSpace ℝ (Fin 3)} (hw₀ : w₀ ≠ v) (he₀_seg : e₀ = segment ℝ v w₀)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P) (hy_ball : ‖y - v‖ < dist v w₀) :
    let hne : y - v ≠ 0 := sub_ne_zero_of_mem_interior_of_mem_extremePoints hv hy
    let Y := normalizeS2 (y - v) hne
    let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    y ∈ interior (activeRegion P e₀) ↔
      sphericalDist Y T.A < π / 2 ∧
      0 < ⟪Y.1, T.B.1⟫ - ⟪Y.1, T.A.1⟫ * ⟪T.A.1, T.B.1⟫ ∧
      0 < ⟪Y.1, T.C.1⟫ - ⟪Y.1, T.A.1⟫ * ⟪T.A.1, T.C.1⟫ := by
  have hL : 0 < ‖w₀ - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₀)
  have hd_norm : ‖‖w₀ - v‖⁻¹ • (w₀ - v)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne']
  have hlt : ⟪y - v, ‖w₀ - v‖⁻¹ • (w₀ - v)⟫ < ‖w₀ - v‖ := by
    have hcs := abs_real_inner_le_norm (y - v) (‖w₀ - v‖⁻¹ • (w₀ - v))
    rw [hd_norm, mul_one] at hcs
    exact (le_abs_self _).trans_lt (hcs.trans_lt (by
      rwa [dist_eq_norm, norm_sub_rev v w₀] at hy_ball))
  exact edge_activeRegion_near_vertex_proj_lt hP hPint hv he₀ he₁ he₂ h01 h12 h20 hw₀ he₀_seg hy hlt

/-- For a facet `F` and `y ∈ interior P`, `y ∈ interior (activeRegion P F)` iff
`projectsToInterior F y`. -/
theorem mem_interior_activeRegion_of_isFacet_iff_projectsToInterior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : Convex.IsFacet P F) {y : E} (hy : y ∈ interior P) :
    y ∈ interior (activeRegion P F) ↔ projectsToInterior F y := by
  have hF_prop : F ∈ properFaces P := mem_properFaces_iff.mpr ⟨hF.isFace, hF.nonempty, hF.ne⟩
  rw [mem_interior_activeRegion_iff_faceOrthProj hP hF_prop, projectsToInterior_def]
  refine ⟨fun h ↦ h.2.1, fun hproj ↦ ⟨hy, hproj, ?_⟩⟩
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF
  obtain ⟨hsupp, hray⟩ := hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hu_norm hu_mem
  have hspan_orth : ((vectorSpan ℝ F)ᗮ : Set E) = Submodule.span ℝ {u} := by
    rw [← hP.span_normalCone_eq_orthogonal_vectorSpan hF.isFace hF.nonempty, hray]
    congr 1; refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨r, _, rfl⟩
      exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton u))
    · intro x hx; rw [Set.mem_singleton_iff.mp hx]
      exact Submodule.subset_span ⟨1, zero_le_one, (one_smul ℝ u).symm⟩
  have horth_mem : y - faceOrthProj F y ∈ ((vectorSpan ℝ F)ᗮ : Set E) :=
    sub_faceOrthProj_mem_orthogonal_vectorSpan hF.nonempty y
  rw [hspan_orth, SetLike.mem_coe, Submodule.mem_span_singleton] at horth_mem
  obtain ⟨c, hc⟩ := horth_mem
  have hzF : faceOrthProj F y ∈ F := intrinsicInterior_subset hproj
  have hy_lt : ⟪y, u⟫ < ⟪faceOrthProj F y, u⟫ := by
    refine lt_of_le_of_ne ((hu_mem hzF).2 y (interior_subset hy)) fun heq ↦ hF.ne ?_
    have hyF : y ∈ F := by
      rw [hsupp]; exact ⟨interior_subset hy, fun w hwP ↦ heq.symm ▸ (hu_mem hzF).2 w hwP⟩
    exact face_eq_of_mem_intrinsicInterior hF.isFace hyF (interior_subset_intrinsicInterior hy)
  have hc_neg : c < 0 := by
    have hinner : ⟪y - faceOrthProj F y, u⟫ = c := by
      rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    rw [inner_sub_left] at hinner; linarith
  let φ : E ≃ᴬ[ℝ] E := (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv.toContinuousAffineEquiv
  have himg (T : Set E) : φ '' T = -T := by ext x; simp [φ]
  have hneg_ri : intrinsicInterior ℝ (innerNormalCone P F) =
      -intrinsicInterior ℝ (Convex.normalCone P F) := by
    rw [innerNormalCone_def, ← himg, ContinuousAffineEquiv.intrinsicInterior_image, himg]
  rw [hneg_ri, Set.mem_neg, hP.mem_intrinsicInterior_normalCone_iff hF.isFace hF.nonempty,
    show -(y - faceOrthProj F y) = (-c) • u by rw [← hc]; module,
    Convex.supportFaceSet_smul_dir_of_pos P u (neg_pos.mpr hc_neg), hsupp]

private lemma facet_activeRegion_near_vertex_F2 {P F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    (hF₀ : Convex.IsFacet P F₀) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂) (h20f : F₂ ≠ F₀)
    (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
    (he0eq : e₀ = F₁ ∩ F₂) (he1eq : e₁ = F₂ ∩ F₀) (he2eq : e₂ = F₀ ∩ F₁) :
    ∃ r > 0, ∀ y (hy : y ∈ interior P ∩ Metric.ball v r),
      let hne : y - v ≠ 0 := sub_ne_zero_of_mem_interior_of_mem_extremePoints hv hy.1
      y ∈ interior (activeRegion P F₂) ↔
        SphericalProjectsTo (normalizeS2 (y - v) hne)
          (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20).A
          (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20).B := by
  obtain ⟨u, c, huc, hP_eq⟩ := hP.isPolytope.eq_iInter_facet_halfspace hPint
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_lt_nonincident_facets hP.isPolytope u c huc hP_eq (extremePoints_subset hv))
  let F₀sub : {G : Set (EuclideanSpace ℝ (Fin 3)) // Convex.IsFacet P G} := ⟨F₀, hF₀⟩
  let F₁sub : {G : Set (EuclideanSpace ℝ (Fin 3)) // Convex.IsFacet P G} := ⟨F₁, hF₁⟩
  let F₂sub : {G : Set (EuclideanSpace ℝ (Fin 3)) // Convex.IsFacet P G} := ⟨F₂, hF₂⟩
  let u₀ := u F₀sub; let u₁ := u F₁sub
  obtain ⟨⟨hA0, hA1, _⟩, ⟨hB0, hB1, _⟩, _⟩ := simpleVertex_dual_pairing hP hPint hv he₀ he₁ he₂
    h01 h12 h20 hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq
    (huc F₀sub).1 (huc F₀sub).2.1 (huc F₁sub).1 (huc F₁sub).2.1 (huc F₂sub).1 (huc F₂sub).2.1
  have htriple : {G : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P G ∧ v ∈ G} =
      {F₀, F₁, F₂} := by
    have hcard := (exists_three_facets_of_isSimplePolytope hP hPint hv).1
    have hfin : {G : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P G ∧ v ∈ G}.Finite :=
      hP.isPolytope.finite_facets.subset fun _ h ↦ h.1
    refine (Set.eq_of_subset_of_ncard_le (by rintro G (rfl | rfl | rfl) <;>
      [exact ⟨hF₀, hv0⟩; exact ⟨hF₁, hv1⟩; exact ⟨hF₂, hv2⟩])
      (by rw [hcard, Set.ncard_insert_of_notMem (by simp [h01f, h20f.symm]),
        Set.ncard_pair h12f]) hfin).symm
  set T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
  have hspan_F2 : Submodule.span ℝ {T.A.1, T.B.1} = vectorSpan ℝ F₂ := by
    have hTA_mem : T.A.1 ∈ vectorSpan ℝ F₂ := by
      obtain ⟨w₀, hw₀, hseg₀, -⟩ :=
        (existsUnique_otherEndpoint_of_isEdge hP.isPolytope he₀.1 hv he₀.2).exists
      have hw₀F₂ : w₀ ∈ F₂ := (he0eq ▸ Set.inter_subset_right) (hseg₀ ▸ right_mem_segment ℝ v w₀)
      rw [vertexSphericalTriangle_A, edgeUnitDir_eq hP.isPolytope he₀.1 hv he₀.2 hw₀ hseg₀,
        normalizeS2_val]
      exact (vectorSpan ℝ F₂).smul_mem _ (vsub_mem_vectorSpan ℝ hw₀F₂ hv2)
    have hTB_mem : T.B.1 ∈ vectorSpan ℝ F₂ := by
      obtain ⟨w₁, hw₁, hseg₁, -⟩ :=
        (existsUnique_otherEndpoint_of_isEdge hP.isPolytope he₁.1 hv he₁.2).exists
      have hw₁F₂ : w₁ ∈ F₂ := (he1eq ▸ Set.inter_subset_left) (hseg₁ ▸ right_mem_segment ℝ v w₁)
      rw [vertexSphericalTriangle_B, edgeUnitDir_eq hP.isPolytope he₁.1 hv he₁.2 hw₁ hseg₁,
        normalizeS2_val]
      exact (vectorSpan ℝ F₂).smul_mem _ (vsub_mem_vectorSpan ℝ hw₁F₂ hv2)
    have hcomp : ![T.A.1, T.B.1, T.C.1] ∘ (![0, 1] : Fin 2 → Fin 3) = ![T.A.1, T.B.1] := by
      ext i; fin_cases i <;> rfl
    have hli2 : LinearIndependent ℝ ![T.A.1, T.B.1] :=
      hcomp ▸ T.linearIndependent.comp (![0, 1] : Fin 2 → Fin 3) (by decide)
    have hrange : Set.range ![T.A.1, T.B.1] = {T.A.1, T.B.1} := by ext x; simp [or_comm]
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro x (rfl | rfl); exacts [hTA_mem, hTB_mem]
    · have h2 := hF₂.finrank_vectorSpan; have h3 := dim_vectorSpan_three hPint
      rw [← hrange, finrank_span_eq_card hli2, Fintype.card_fin]; omega
  refine ⟨r, hr, fun y hy ↦ ?_⟩; dsimp only
  set hne := sub_ne_zero_of_mem_interior_of_mem_extremePoints hv hy.1
  let z := faceOrthProj F₂ y
  have hz_ball : z ∈ Metric.ball v r := by
    have hz_eq : z = v + (vectorSpan ℝ F₂).starProjection (y - v) :=
      faceOrthProj_eq_add_starProjection hF₂.nonempty (subset_affineSpan ℝ F₂ hv2) y
    have hdist : dist z v ≤ dist y v := by
      rw [dist_eq_norm, hz_eq, add_sub_cancel_left, dist_eq_norm]
      exact (vectorSpan ℝ F₂).norm_starProjection_apply_le (y - v)
    exact lt_of_le_of_lt hdist hy.2
  have hz_ri : z ∈ intrinsicInterior ℝ F₂ ↔ 0 < ⟪z - v, -u₀⟫ ∧ 0 < ⟪z - v, -u₁⟫ := by
    rw [mem_intrinsicInterior_facet_iff_lt_other_facets hP.isPolytope u c huc hP_eq F₂sub
      (faceOrthProj_mem_affineSpan hF₂.nonempty y)]
    have hc0 : c F₀sub = ⟪v, u₀⟫ := ((huc F₀sub).2.2.2 v hv0).symm
    have hc1 : c F₁sub = ⟪v, u₁⟫ := ((huc F₁sub).2.2.2 v hv1).symm
    have hlt_sub : ∀ {uG : EuclideanSpace ℝ (Fin 3)} {cG : ℝ}, cG = ⟪v, uG⟫ →
        (⟪z, uG⟫ < cG ↔ 0 < ⟪z - v, -uG⟫) := fun hcG ↦ by
      rw [hcG, inner_sub_left, inner_neg_right, inner_neg_right]; constructor <;> intro <;> linarith
    refine ⟨fun h ↦ ⟨(hlt_sub hc0).mp (h F₀sub (mt (congrArg Subtype.val) h20f.symm)),
        (hlt_sub hc1).mp (h F₁sub (mt (congrArg Subtype.val) h12f))⟩, fun ⟨h0, h1⟩ G hGF ↦ ?_⟩
    by_cases hvG : v ∈ G.1
    · have hGm : G.1 ∈ ({F₀, F₁, F₂} : Set (Set (EuclideanSpace ℝ (Fin 3)))) := htriple ▸ ⟨G.2, hvG⟩
      rcases hGm with hG0 | hG1 | hG2
      · rw [show G = F₀sub from Subtype.ext hG0]; exact (hlt_sub hc0).mpr h0
      · rw [show G = F₁sub from Subtype.ext hG1]; exact (hlt_sub hc1).mpr h1
      · exact False.elim (hGF (Subtype.ext hG2))
    · exact hr_ball (mem_ball_iff_norm.mp hz_ball) G hvG
  have hzv_mem : z - v ∈ Submodule.span ℝ {T.A.1, T.B.1} := by
    rw [hspan_F2, ← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (faceOrthProj_mem_affineSpan hF₂.nonempty y)
      (subset_affineSpan ℝ F₂ hv2)
  obtain ⟨a', b', hab'⟩ := Submodule.mem_span_pair.mp hzv_mem
  have hzv_eq : z - v = a' • T.A.1 + b' • T.B.1 := hab'.symm
  have horth_sub : y - z ∈ (vectorSpan ℝ F₂)ᗮ := sub_faceOrthProj_mem_orthogonal_vectorSpan
    hF₂.nonempty y
  have hyzA : ⟪y - v, T.A.1⟫ = ⟪z - v, T.A.1⟫ := by
    have h0 := (Submodule.mem_orthogonal _ _).mp horth_sub T.A.1
      (hspan_F2 ▸ Submodule.subset_span (Set.mem_insert _ _))
    rw [real_inner_comm] at h0
    rw [show y - v = (y - z) + (z - v) by abel, inner_add_left, h0, zero_add]
  have hyzB : ⟪y - v, T.B.1⟫ = ⟪z - v, T.B.1⟫ := by
    have h0 := (Submodule.mem_orthogonal _ _).mp horth_sub T.B.1
      (hspan_F2 ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [real_inner_comm] at h0
    rw [show y - v = (y - z) + (z - v) by abel, inner_add_left, h0, zero_add]
  have hAA : ⟪T.A.1, T.A.1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_s2 T.A, one_pow]
  have hBB : ⟪T.B.1, T.B.1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_s2 T.B, one_pow]
  have hyA : ⟪y - v, T.A.1⟫ = a' + b' * ⟪T.A.1, T.B.1⟫ := by
    rw [hyzA, hzv_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hAA,
      real_inner_comm T.B.1 T.A.1]; ring
  have hyB : ⟪y - v, T.B.1⟫ = a' * ⟪T.A.1, T.B.1⟫ + b' := by
    rw [hyzB, hzv_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hBB]; ring
  have h1r : 0 < 1 - ⟪T.A.1, T.B.1⟫ ^ 2 := by linarith [T.inner_sq_lt_one.2.2]
  have hnorm_pos : 0 < ‖y - v‖ := norm_pos_iff.mpr hne
  rw [mem_interior_activeRegion_of_isFacet_iff_projectsToInterior hP.isPolytope hPint hF₂ hy.1,
    projectsToInterior_def]
  change z ∈ intrinsicInterior ℝ F₂ ↔ SphericalProjectsTo (normalizeS2 (y - v) hne) T.A T.B
  rw [hz_ri, hzv_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hB0, mul_zero,
    add_zero, inner_add_left, real_inner_smul_left, real_inner_smul_left, hA1, mul_zero,
    zero_add, mul_pos_iff_of_pos_right hA0, mul_pos_iff_of_pos_right hB1,
    sphericalProjectsTo_def]
  simp only [inner_normalizeS2_left, hyA, hyB]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, ← sub_div,
    div_pos_iff_of_pos_right hnorm_pos, div_pos_iff_of_pos_right hnorm_pos]
  exact ⟨fun ⟨ha', hb'⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- **Polytope-level Lemma `\label{LemmaCriterionMaxMin Sadd}` (3): facet active region**. -/
theorem facet_activeRegion_near_vertex_iff
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    {F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hF₀ : Convex.IsFacet P F₀)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂) (h20f : F₂ ≠ F₀)
    (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
    (he0eq : e₀ = F₁ ∩ F₂) (he1eq : e₁ = F₂ ∩ F₀) (he2eq : e₂ = F₀ ∩ F₁) :
    ∃ r > 0, ∀ y (hy : y ∈ interior P ∩ Metric.ball v r),
      let hne : y - v ≠ 0 := sub_ne_zero_of_mem_interior_of_mem_extremePoints hv hy.1
      let Y := normalizeS2 (y - v) hne
      let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
      (y ∈ interior (activeRegion P F₂) ↔ SphericalProjectsTo Y T.A T.B) ∧
      (y ∈ interior (activeRegion P F₀) ↔ SphericalProjectsTo Y T.B T.C) ∧
      (y ∈ interior (activeRegion P F₁) ↔ SphericalProjectsTo Y T.C T.A) := by
  obtain ⟨r₂, hr₂, h₂⟩ := facet_activeRegion_near_vertex_F2 hP hPint hv he₀ he₁ he₂ h01 h12 h20
    hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq
  obtain ⟨r₀, hr₀, h₀⟩ := facet_activeRegion_near_vertex_F2 hP hPint hv he₁ he₂ he₀ h12 h20 h01
    hF₁ hF₂ hF₀ h12f h20f h01f hv1 hv2 hv0 he1eq he2eq he0eq
  obtain ⟨r₁, hr₁, h₁⟩ := facet_activeRegion_near_vertex_F2 hP hPint hv he₂ he₀ he₁ h20 h01 h12
    hF₂ hF₀ hF₁ h20f h01f h12f hv2 hv0 hv1 he2eq he0eq he1eq
  refine ⟨min r₂ (min r₀ r₁), lt_min hr₂ (lt_min hr₀ hr₁), fun y hy ↦ ?_⟩
  exact ⟨h₂ y ⟨hy.1, Metric.ball_subset_ball (min_le_left _ _) hy.2⟩,
    by simpa using h₀ y ⟨hy.1, Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
      hy.2⟩,
    by simpa using h₁ y ⟨hy.1, Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
      hy.2⟩⟩

/-- For any `y ∈ interior P`, an extreme point `V'` maximizing `‖x - y‖` satisfies
`y ∈ activeRegion P {V'}` and `∀ x ∈ P, ‖x - y‖ ≤ ‖V' - y‖`. -/
theorem exists_extremePoint_max_dist_active {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} (hP : Convex.IsPolytope P)
    {y : E} (hy : y ∈ interior P) :
    ∃ V' ∈ P.extremePoints ℝ, y ∈ activeRegion P {V'} ∧ ∀ x ∈ P, ‖x - y‖ ≤ ‖V' - y‖ := by
  have hV_fin : (P.extremePoints ℝ).Finite := hP.extremePoints_finite
  have hV_ne : (P.extremePoints ℝ).Nonempty :=
    hP.isCompact.extremePoints_nonempty ⟨y, interior_subset hy⟩
  obtain ⟨V', hV'ext, hV'max⟩ := Set.exists_max_image (P.extremePoints ℝ) (fun x ↦ ‖x - y‖)
    hV_fin hV_ne
  have hmaxP : ∀ x ∈ P, ‖x - y‖ ≤ ‖V' - y‖ := fun x hxP ↦ by
    have hsub : convexHull ℝ (P.extremePoints ℝ) ⊆ Metric.closedBall y ‖V' - y‖ :=
      convexHull_min (fun z hz ↦ Metric.mem_closedBall.mpr (by
        rw [dist_eq_norm]; exact hV'max z hz)) (convex_closedBall y ‖V' - y‖)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hsub (hP.convexHull_extremePoints ▸ hxP)
  have hcone : y - V' ∈ innerNormalCone P {V'} := by
    rw [mem_innerNormalCone_iff (Set.singleton_subset_iff.mpr (extremePoints_subset hV'ext))]
    intro z hz p hp; rw [Set.mem_singleton_iff.mp hz]
    by_contra hneg; push Not at hneg
    have hlt_pos : 0 < ⟪V' - y, p - V'⟫ := by
      rw [real_inner_comm, show V' - y = -(y - V') by abel, inner_neg_right]; linarith
    obtain ⟨t, ht0, ht1, ht_ineq⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
        t * ‖p - V'‖ ^ 2 < 2 * ⟪V' - y, p - V'⟫ := by
      rcases eq_or_lt_of_le (norm_nonneg (p - V')) with h0 | hpos
      · exact ⟨1, zero_lt_one, le_rfl, by rw [← h0]; norm_num; linarith⟩
      · refine ⟨min 1 (⟪V' - y, p - V'⟫ / ‖p - V'‖ ^ 2),
          lt_min zero_lt_one (div_pos hlt_pos (sq_pos_of_pos hpos)), min_le_left _ _, ?_⟩
        have hle1 : min 1 (⟪V' - y, p - V'⟫ / ‖p - V'‖ ^ 2) * ‖p - V'‖ ^ 2 ≤
            (⟪V' - y, p - V'⟫ / ‖p - V'‖ ^ 2) * ‖p - V'‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        rw [div_mul_cancel₀ _ (sq_pos_of_pos hpos).ne'] at hle1; linarith
    have hqP : (1 - t) • V' + t • p ∈ P :=
      hP.convex (extremePoints_subset hV'ext) hp (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hq_sq : ‖((1 - t) • V' + t • p) - y‖ ^ 2 =
        ‖V' - y‖ ^ 2 + t * (2 * ⟪V' - y, p - V'⟫ + t * ‖p - V'‖ ^ 2) := by
      rw [show (1 - t) • V' + t • p - y = (V' - y) + t • (p - V') by module,
        norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le]; ring
    have hle_sq := pow_le_pow_left₀ (norm_nonneg _) (hmaxP _ hqP) 2
    nlinarith [mul_pos ht0 (by linarith [mul_nonneg ht0.le (sq_nonneg ‖p - V'‖)] :
      0 < 2 * ⟪V' - y, p - V'⟫ + t * ‖p - V'‖ ^ 2)]
  exact ⟨V', hV'ext, mem_activeRegion_iff.mpr ⟨hy, V', rfl, hcone⟩, hmaxP⟩

/-- Local setup of facets, edges, opposite endpoints, and outward unit normals at a vertex `v`
of a simple 3D polytope `P`. -/
theorem simpleVertex_local_setup {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ) :
    ∃ (F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3)))
      (e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3)))
      (w₀ w₁ w₂ u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)),
      Convex.IsFacet P F₀ ∧ Convex.IsFacet P F₁ ∧ Convex.IsFacet P F₂ ∧
      F₀ ≠ F₁ ∧ F₁ ≠ F₂ ∧ F₂ ≠ F₀ ∧ v ∈ F₀ ∧ v ∈ F₁ ∧ v ∈ F₂ ∧
      (Convex.IsEdge P e₀ ∧ v ∈ e₀) ∧ (Convex.IsEdge P e₁ ∧ v ∈ e₁) ∧
      (Convex.IsEdge P e₂ ∧ v ∈ e₂) ∧ e₀ ≠ e₁ ∧ e₁ ≠ e₂ ∧ e₂ ≠ e₀ ∧
      e₀ = F₁ ∩ F₂ ∧ e₁ = F₂ ∩ F₀ ∧ e₂ = F₀ ∩ F₁ ∧
      {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F ∧ v ∈ F} = {F₀, F₁, F₂} ∧
      (w₀ ≠ v ∧ e₀ = segment ℝ v w₀ ∧ w₀ ∈ P.extremePoints ℝ) ∧
      (w₁ ≠ v ∧ e₁ = segment ℝ v w₁ ∧ w₁ ∈ P.extremePoints ℝ) ∧
      (w₂ ≠ v ∧ e₂ = segment ℝ v w₂ ∧ w₂ ∈ P.extremePoints ℝ) ∧
      (‖u₀‖ = 1 ∧ u₀ ∈ Convex.normalCone P F₀) ∧
      (‖u₁‖ = 1 ∧ u₁ ∈ Convex.normalCone P F₁) ∧
      (‖u₂‖ = 1 ∧ u₂ ∈ Convex.normalCone P F₂) := by
  obtain ⟨-, F₀, F₁, F₂, h01f, h12f, h20f, hfacets⟩ :=
    exists_three_facets_of_isSimplePolytope hP hPint hv
  obtain ⟨he₀, he₁, he₂, h01, h12, h20, -⟩ :=
    exists_three_edges_of_isSimplePolytope hP hPint hv h01f h12f h20f hfacets
  have hmf : ∀ F ∈ ({F₀, F₁, F₂} : Set (Set (EuclideanSpace ℝ (Fin 3)))),
      Convex.IsFacet P F ∧ v ∈ F := fun F hF ↦ by rw [← hfacets] at hF; exact hF
  obtain ⟨hF₀, hv0⟩ := hmf F₀ (by simp); obtain ⟨hF₁, hv1⟩ := hmf F₁ (by simp)
  obtain ⟨hF₂, hv2⟩ := hmf F₂ (by simp)
  obtain ⟨w₀, hw₀⟩ := (existsUnique_otherEndpoint_of_isEdge hP.isPolytope he₀.1 hv he₀.2).exists
  obtain ⟨w₁, hw₁⟩ := (existsUnique_otherEndpoint_of_isEdge hP.isPolytope he₁.1 hv he₁.2).exists
  obtain ⟨w₂, hw₂⟩ := (existsUnique_otherEndpoint_of_isEdge hP.isPolytope he₂.1 hv he₂.2).exists
  obtain ⟨u₀, hu₀, -⟩ := hP.isPolytope.existsUnique_unit_normal_of_isFacet hPint hF₀
  obtain ⟨u₁, hu₁, -⟩ := hP.isPolytope.existsUnique_unit_normal_of_isFacet hPint hF₁
  obtain ⟨u₂, hu₂, -⟩ := hP.isPolytope.existsUnique_unit_normal_of_isFacet hPint hF₂
  exact ⟨F₀, F₁, F₂, F₁ ∩ F₂, F₂ ∩ F₀, F₀ ∩ F₁, w₀, w₁, w₂, u₀, u₁, u₂,
    hF₀, hF₁, hF₂, h01f, h12f, h20f, hv0, hv1, hv2, he₀, he₁, he₂, h01, h12, h20,
    rfl, rfl, rfl, hfacets, hw₀, hw₁, hw₂, hu₀, hu₁, hu₂⟩

/-- Open 8-active-region neighborhood inside `Metric.ball v r` near a nice vertex `v` of a
simple 3D polytope `P`. -/
theorem exists_niceVertex_open_eight_region
    {P F₀ F₁ F₂ e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ) (hv_nice : IsNiceVertex P v)
    (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀) (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁)
    (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂) (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀)
    (hF₀ : Convex.IsFacet P F₀) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂) (h20f : F₂ ≠ F₀)
    (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
    (he0eq : e₀ = F₁ ∩ F₂) (he1eq : e₁ = F₂ ∩ F₀) (he2eq : e₂ = F₀ ∩ F₁)
    (htri : {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F ∧ v ∈ F} = {F₀, F₁, F₂})
    {w₀ w₁ w₂ u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    (hw₀ : w₀ ≠ v) (hseg₀ : e₀ = segment ℝ v w₀)
    (hw₁ : w₁ ≠ v) (hseg₁ : e₁ = segment ℝ v w₁)
    (hw₂ : w₂ ≠ v) (hseg₂ : e₂ = segment ℝ v w₂)
    (hu₀n : ‖u₀‖ = 1) (hu₀m : u₀ ∈ Convex.normalCone P F₀)
    (hu₁n : ‖u₁‖ = 1) (hu₁m : u₁ ∈ Convex.normalCone P F₁)
    (hu₂n : ‖u₂‖ = 1) (hu₂m : u₂ ∈ Convex.normalCone P F₂)
    {r : ℝ} (hr : 0 < r) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ U.Nonempty ∧
      U ⊆ Metric.ball v (min r (min (dist v w₀ / 2)
        (min (dist v w₁ / 2) (dist v w₂ / 2)))) ∩
        interior P ∩ interior (activeRegion P {v}) ∩
        interior (activeRegion P e₀) ∩ interior (activeRegion P e₁) ∩
        interior (activeRegion P e₂) ∩
        interior (activeRegion P F₀) ∩ interior (activeRegion P F₁) ∩
        interior (activeRegion P F₂) := by
  set T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
  have hT_nice : T.IsNice :=
    (isNiceVertex_iff_isNice hP hPint hv he₀ he₁ he₂ h01 h12 h20).mp hv_nice
  obtain ⟨r_fac, hr_fac, hfac_iff⟩ := facet_activeRegion_near_vertex_iff hP hPint hv
    he₀ he₁ he₂ h01 h12 h20 hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq
  let r_lim : ℝ := min r (min (dist v w₀ / 2) (min (dist v w₁ / 2) (dist v w₂ / 2)))
  let r₀ : ℝ := min r_lim r_fac
  have hr_lim : 0 < r_lim := lt_min hr (lt_min (half_pos (dist_pos.mpr hw₀.symm))
    (lt_min (half_pos (dist_pos.mpr hw₁.symm)) (half_pos (dist_pos.mpr hw₂.symm))))
  have hr₀ : 0 < r₀ := lt_min hr_lim hr_fac
  obtain ⟨X, hX_in, hp1, hp2, hp3, hA, hB, hC⟩ := (SphericalTriangle.isNice_def T).mp hT_nice
  obtain ⟨a, b, c, ha, hb, hc, hX⟩ := (T.inSphericalInterior_def X).mp hX_in
  obtain ⟨⟨hA0, hA1, hA2⟩, ⟨hB0, hB1, hB2⟩, ⟨hC0, hC1, hC2⟩⟩ :=
    simpleVertex_dual_pairing hP hPint hv he₀ he₁ he₂ h01 h12 h20
      hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq
      hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
  have hXu : ⟪X.1, u₀⟫ < 0 ∧ ⟪X.1, u₁⟫ < 0 ∧ ⟪X.1, u₂⟫ < 0 := by
    have step : ∀ u : EuclideanSpace ℝ (Fin 3), 0 < ⟪X.1, -u⟫ → ⟪X.1, u⟫ < 0 := fun u h ↦ by
      rw [inner_neg_right] at h; linarith
    refine ⟨step u₀ ?_, step u₁ ?_, step u₂ ?_⟩ <;>
    · rw [hX, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left]; nlinarith
  obtain ⟨u, c_h, huc, hP_eq⟩ := hP.isPolytope.eq_iInter_facet_halfspace hPint
  have hfin : Finite {G : Set (EuclideanSpace ℝ (Fin 3)) // Convex.IsFacet P G} :=
    hP.isPolytope.finite_facets.to_subtype
  have hev_noninc := eventually_lt_nonincident_facets hP.isPolytope u c_h huc hP_eq
    (extremePoints_subset hv)
  have hev_ray : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), v + t • X.1 ∈ interior P ∩ Metric.ball v r₀ := by
    have htri' : ∀ G : {G : Set (EuclideanSpace ℝ (Fin 3)) // Convex.IsFacet P G},
        ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ⟪v + t • X.1, u G⟫ < c_h G := fun G ↦ by
      by_cases hvG : v ∈ G.1
      · have hGm : G.1 ∈ ({F₀, F₁, F₂} : Set (Set (EuclideanSpace ℝ (Fin 3)))) :=
          htri ▸ ⟨G.2, hvG⟩
        have hXuG : ⟪X.1, u G⟫ < 0 := by
          rcases hGm with hG0 | hG1 | hG2
          · exact (hP.isPolytope.existsUnique_unit_normal_of_isFacet hPint hF₀).unique
              ⟨(huc G).1, hG0 ▸ (huc G).2.1⟩ ⟨hu₀n, hu₀m⟩ ▸ hXu.1
          · exact (hP.isPolytope.existsUnique_unit_normal_of_isFacet hPint hF₁).unique
              ⟨(huc G).1, hG1 ▸ (huc G).2.1⟩ ⟨hu₁n, hu₁m⟩ ▸ hXu.2.1
          · exact (hP.isPolytope.existsUnique_unit_normal_of_isFacet hPint hF₂).unique
              ⟨(huc G).1, hG2 ▸ (huc G).2.1⟩ ⟨hu₂n, hu₂m⟩ ▸ hXu.2.2
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
        rw [inner_add_left, real_inner_smul_left, (huc G).2.2.2 v hvG]; nlinarith [mem_Ioi.mp ht]
      · have hcont : Continuous fun t : ℝ ↦ v + t • X.1 :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hca : Tendsto (fun t : ℝ ↦ v + t • X.1) (𝓝 (0 : ℝ)) (𝓝 v) := by
          simpa only [ContinuousAt, zero_smul, add_zero] using hcont.continuousAt (x := (0 : ℝ))
        filter_upwards [(hca.eventually hev_noninc).filter_mono nhdsWithin_le_nhds] with t ht
        exact ht G hvG
    have hball_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), v + t • X.1 ∈ Metric.ball v r₀ := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
        nhdsWithin_le_nhds (Iio_mem_nhds hr₀)] with t ht0 htr
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (mem_Ioi.mp ht0).le, norm_s2 X, mul_one]; exact htr
    filter_upwards [Filter.eventually_all.mpr htri', hball_ev] with t ht_fac ht_ball
    exact ⟨(mem_interior_polytope_iff_lt_facets hP.isPolytope u c_h huc hP_eq).mpr ht_fac, ht_ball⟩
  obtain ⟨t, ht_pos, hy_t_int, hy_t_ball⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) from self_mem_nhdsWithin).and hev_ray).exists
  replace ht_pos : 0 < t := mem_Ioi.mp ht_pos
  let y₀ := v + t • X.1
  have hy₀_ne : y₀ - v ≠ 0 := by
    rw [show y₀ - v = t • X.1 by dsimp [y₀]; abel]
    exact smul_ne_zero ht_pos.ne' (fun h ↦ by have := norm_s2 X; simp [h] at this)
  have hY₀_eq : normalizeS2 (y₀ - v) hy₀_ne = X :=
    normalizeS2_eq_of_smul hy₀_ne ht_pos (by dsimp [y₀]; abel)
  have hr₀_dist : ∀ δ : ℝ, r_lim ≤ δ → ‖y₀ - v‖ < δ := fun δ hδ ↦
    (dist_eq_norm y₀ v).symm.trans_lt
      ((Metric.mem_ball.mp hy_t_ball).trans_le ((min_le_left _ _).trans hδ))
  have hY₀_eq' : normalizeS2 (y₀ - v)
      (sub_ne_zero_of_mem_interior_of_mem_extremePoints hv hy_t_int) = X := hY₀_eq
  have hy₀_v : y₀ ∈ interior (activeRegion P {v}) := by
    have hv_iff := (vertex_activeRegion_near_vertex_iff hP hPint hv he₀ he₁ he₂ h01 h12 h20
      hy_t_int).2
    rw [hY₀_eq'] at hv_iff
    exact hv_iff.mpr ⟨hA, hB, hC⟩
  have hy₀_e0 : y₀ ∈ interior (activeRegion P e₀) := by
    have he0_iff := edge_activeRegion_near_vertex_iff hP hPint hv he₀ he₁ he₂ h01 h12 h20
      hw₀ hseg₀ hy_t_int
      ((hr₀_dist _ ((min_le_right _ _).trans (min_le_left _ _))).trans_le
        (half_le_self dist_nonneg))
    dsimp only at he0_iff
    rw [hY₀_eq'] at he0_iff
    exact he0_iff.mpr ⟨hA, ((sphericalProjectsTo_def X T.A T.B).mp hp1).2, by
      have h := ((sphericalProjectsTo_def X T.C T.A).mp hp3).1
      have h2 : ⟪T.C.1, T.A.1⟫ = ⟪T.A.1, T.C.1⟫ := real_inner_comm _ _
      rw [h2] at h; exact h⟩
  have hT1A : (vertexSphericalTriangle hP hPint hv he₁ he₂ he₀ h12 h20 h01).A = T.B := by
    rw [vertexSphericalTriangle_A, vertexSphericalTriangle_B]
  have hT1B : (vertexSphericalTriangle hP hPint hv he₁ he₂ he₀ h12 h20 h01).B = T.C := by
    rw [vertexSphericalTriangle_B, vertexSphericalTriangle_C]
  have hT1C : (vertexSphericalTriangle hP hPint hv he₁ he₂ he₀ h12 h20 h01).C = T.A := by
    rw [vertexSphericalTriangle_C, vertexSphericalTriangle_A]
  have hy₀_e1 : y₀ ∈ interior (activeRegion P e₁) := by
    have he1_iff := edge_activeRegion_near_vertex_iff hP hPint hv he₁ he₂ he₀ h12 h20 h01
      hw₁ hseg₁ hy_t_int
      ((hr₀_dist _ ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))).trans_le (half_le_self dist_nonneg))
    dsimp only at he1_iff
    rw [hY₀_eq', hT1A, hT1B, hT1C] at he1_iff
    exact he1_iff.mpr ⟨hB, ((sphericalProjectsTo_def X T.B T.C).mp hp2).2, by
      have h := ((sphericalProjectsTo_def X T.A T.B).mp hp1).1
      have h2 : ⟪T.A.1, T.B.1⟫ = ⟪T.B.1, T.A.1⟫ := real_inner_comm _ _
      rw [h2] at h; exact h⟩
  have hT2A : (vertexSphericalTriangle hP hPint hv he₂ he₀ he₁ h20 h01 h12).A = T.C := by
    rw [vertexSphericalTriangle_A, vertexSphericalTriangle_C]
  have hT2B : (vertexSphericalTriangle hP hPint hv he₂ he₀ he₁ h20 h01 h12).B = T.A := by
    rw [vertexSphericalTriangle_B, vertexSphericalTriangle_A]
  have hT2C : (vertexSphericalTriangle hP hPint hv he₂ he₀ he₁ h20 h01 h12).C = T.B := by
    rw [vertexSphericalTriangle_C, vertexSphericalTriangle_B]
  have hy₀_e2 : y₀ ∈ interior (activeRegion P e₂) := by
    have he2_iff := edge_activeRegion_near_vertex_iff hP hPint hv he₂ he₀ he₁ h20 h01 h12
      hw₂ hseg₂ hy_t_int
      ((hr₀_dist _ ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))).trans_le (half_le_self dist_nonneg))
    dsimp only at he2_iff
    rw [hY₀_eq', hT2A, hT2B, hT2C] at he2_iff
    exact he2_iff.mpr ⟨hC, ((sphericalProjectsTo_def X T.C T.A).mp hp3).2, by
      have h := ((sphericalProjectsTo_def X T.B T.C).mp hp2).1
      have h2 : ⟪T.B.1, T.C.1⟫ = ⟪T.C.1, T.B.1⟫ := real_inner_comm _ _
      rw [h2] at h; exact h⟩
  have hfac_y₀ := hfac_iff y₀ ⟨hy_t_int, Metric.ball_subset_ball (min_le_right _ _) hy_t_ball⟩
  dsimp only at hfac_y₀
  rw [hY₀_eq'] at hfac_y₀
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    Metric.ball v r_lim ∩ interior P ∩ interior (activeRegion P {v}) ∩
      interior (activeRegion P e₀) ∩ interior (activeRegion P e₁) ∩
      interior (activeRegion P e₂) ∩
      interior (activeRegion P F₀) ∩ interior (activeRegion P F₁) ∩
      interior (activeRegion P F₂)
  have hU_open : IsOpen U :=
    ((((((((Metric.isOpen_ball.inter isOpen_interior).inter isOpen_interior).inter
      isOpen_interior).inter isOpen_interior).inter isOpen_interior).inter
      isOpen_interior).inter isOpen_interior).inter isOpen_interior)
  exact ⟨U, hU_open, ⟨y₀, ⟨⟨⟨⟨⟨⟨⟨⟨Metric.ball_subset_ball (min_le_left _ _) hy_t_ball,
    hy_t_int⟩, hy₀_v⟩, hy₀_e0⟩, hy₀_e1⟩, hy₀_e2⟩,
    hfac_y₀.2.1.mpr hp2⟩, hfac_y₀.2.2.mpr hp3⟩, hfac_y₀.1.mpr hp1⟩⟩, Subset.rfl⟩

/-- **Nice-vertex 8-normals neighborhood (`\label{LemmaCriterionMaxMin Sadd}` consequence)**:
every neighborhood of a nice vertex contains a generic interior point with `m₀ ≥ 3`, `m₁ ≥ 3`,
`m₂ ≥ 2`, and `8 ≤ normalCount P y`. -/
theorem exists_eight_normals_near_niceVertex
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    (hv_nice : IsNiceVertex P v) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Metric.ball v r ∩ (interior P \ bifurcationSet P),
      3 ≤ criticalCountOfIndex P y 0 ∧
      3 ≤ criticalCountOfIndex P y 1 ∧
      2 ≤ criticalCountOfIndex P y 2 ∧
      8 ≤ normalCount P y := by
  obtain ⟨F₀, F₁, F₂, e₀, e₁, e₂, w₀, w₁, w₂, u₀, u₁, u₂,
    hF₀, hF₁, hF₂, h01f, h12f, h20f, hv0, hv1, hv2, he₀, he₁, he₂, h01, h12, h20,
    he0eq, he1eq, he2eq, htri, ⟨hw₀, hseg₀, hw₀_ext⟩, ⟨hw₁, hseg₁, hw₁_ext⟩,
    ⟨hw₂, hseg₂, hw₂_ext⟩, ⟨hu₀n, hu₀m⟩, ⟨hu₁n, hu₁m⟩, ⟨hu₂n, hu₂m⟩⟩ :=
    simpleVertex_local_setup hP hPint hv
  obtain ⟨U, hU_open, hU_ne, hU_sub⟩ := exists_niceVertex_open_eight_region hP hPint hv hv_nice
    he₀ he₁ he₂ h01 h12 h20 hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq htri
    hw₀ hseg₀ hw₁ hseg₁ hw₂ hseg₂ hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m hr
  have hy_ex : (U \ bifurcationSet P).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact (lt_of_lt_of_le (hU_open.measure_pos volume hU_ne)
      ((measure_mono hemp).trans (measure_bifurcationSet_eq_zero hP.isPolytope).le)).false
  obtain ⟨y, hyU, hy_nbif⟩ := hy_ex
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hy_ball, hy_int⟩, hy_v⟩, hy_e0⟩, hy_e1⟩, hy_e2⟩, hy_F0⟩, hy_F1⟩, hy_F2⟩ :=
    hU_sub hyU
  have hy_gen : y ∈ interior P \ bifurcationSet P := ⟨hy_int, hy_nbif⟩
  have hm0 : 3 ≤ criticalCountOfIndex P y 0 := by
    rw [three_criticalCountOfIndex_zero_eq hP.isPolytope hy_gen]
    have hsub : ({F₀, F₁, F₂} : Set (Set (EuclideanSpace ℝ (Fin 3)))) ⊆
        {F | Convex.IsFacet P F ∧ projectsTo F y} := by
      rintro F (rfl | rfl | rfl) <;>
        [exact ⟨hF₀, ((mem_activeRegion_of_isFacet_iff_projectsTo hP.isPolytope hPint hF₀).mp
          (interior_subset hy_F0)).2⟩;
         exact ⟨hF₁, ((mem_activeRegion_of_isFacet_iff_projectsTo hP.isPolytope hPint hF₁).mp
          (interior_subset hy_F1)).2⟩;
         exact ⟨hF₂, ((mem_activeRegion_of_isFacet_iff_projectsTo hP.isPolytope hPint hF₂).mp
          (interior_subset hy_F2)).2⟩]
    have hle := Set.ncard_le_ncard hsub (hP.isPolytope.finite_facets.subset fun _ h ↦ h.1)
    rwa [Set.ncard_insert_of_notMem (by simp [h01f, h20f.symm]), Set.ncard_pair h12f] at hle
  have hm1 : 3 ≤ criticalCountOfIndex P y 1 := by
    rw [three_criticalCountOfIndex_one_eq hP.isPolytope hy_gen]
    have hsub : ({e₀, e₁, e₂} : Set (Set (EuclideanSpace ℝ (Fin 3)))) ⊆
        {E | Convex.IsEdge P E ∧ y ∈ activeRegion P E} := by
      rintro E (rfl | rfl | rfl) <;>
        [exact ⟨he₀.1, interior_subset hy_e0⟩; exact ⟨he₁.1, interior_subset hy_e1⟩;
         exact ⟨he₂.1, interior_subset hy_e2⟩]
    have hfin : {E | Convex.IsEdge P E ∧ y ∈ activeRegion P E}.Finite :=
      (finite_properFaces hP.isPolytope).subset fun E (h : Convex.IsEdge P E ∧ _) ↦
        ((isEdge_of_mem_properFaces_three_one hP.isPolytope hPint).mpr h.1).1
    have hle := Set.ncard_le_ncard hsub hfin
    rwa [Set.ncard_insert_of_notMem (by simp [h01, h20.symm]), Set.ncard_pair h12] at hle
  obtain ⟨V', hV'ext, hy_V', hmaxP⟩ := exists_extremePoint_max_dist_active hP.isPolytope hy_int
  have hVv : V' ≠ v := fun heq ↦ by
    have hy_dist : ‖y - v‖ < dist v w₀ / 2 :=
      (dist_eq_norm y v ▸ Metric.mem_ball.mp hy_ball).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
    have htri' : dist v w₀ ≤ ‖w₀ - y‖ + ‖y - v‖ := by
      calc dist v w₀ = ‖(v - y) + (y - w₀)‖ := by rw [dist_eq_norm]; congr 1; abel
        _ ≤ ‖v - y‖ + ‖y - w₀‖ := norm_add_le _ _
        _ = ‖w₀ - y‖ + ‖y - v‖ := by rw [norm_sub_rev y w₀, norm_sub_rev v y, add_comm]
    have hle_max := hmaxP w₀ (extremePoints_subset hw₀_ext)
    rw [heq, norm_sub_rev v y] at hle_max; linarith [norm_sub_rev v y]
  have hm2 : 2 ≤ criticalCountOfIndex P y 2 := by
    rw [three_criticalCountOfIndex_two_eq hP.isPolytope hy_gen]
    have hsub : ({v, V'} : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        {u ∈ P.extremePoints ℝ | y ∈ activeRegion P {u}} := by
      rintro u (rfl | rfl); exacts [⟨hv, interior_subset hy_v⟩, ⟨hV'ext, hy_V'⟩]
    have hle := Set.ncard_le_ncard hsub (hP.isPolytope.extremePoints_finite.subset fun _ h ↦ h.1)
    rwa [Set.ncard_pair hVv.symm] at hle
  have hn8 : 8 ≤ normalCount P y := by
    have hsum := normalCount_eq_sum_criticalCountOfIndex (by decide : 1 ≤ 3) hP.isPolytope hy_int
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum; omega
  exact ⟨y, ⟨Metric.ball_subset_ball (min_le_left _ _) hy_ball, hy_gen⟩, hm0, hm1, hm2, hn8⟩

end LocalActiveRegionCriteria

end Papers.arxiv_2406_01773
