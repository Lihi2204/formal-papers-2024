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

public import Papers.arxiv_2406_01773.VertexLink3D
public import Papers.arxiv_2406_01773.MorseAndBounds

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Non-Obtuse Edge Saddles and 3D Simplex Active-Region Toolkit

Formalization of the non-obtuse extension of Lemma `\label{LemmaSad}` (`ConcNormals.tex`, lines
408–412) together with the 3D simplex active-region, segment-projection, and halfspace toolkit
for Nasonov–Panina–Siersma, *Concurrent normals problem for convex polytopes and Euclidean distance
degree* (`arXiv:2406.01773v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_01773.angle_neg_le_pi_div_two_iff_inner_nonpos`
- `Papers.arxiv_2406_01773.mem_activeRegion_of_isEdge_iff_projectsTo_of_nonobtuse`
- `Papers.arxiv_2406_01773.mem_activeRegion_of_isEdge_iff_projectsTo_of_angle_le`
- `Papers.arxiv_2406_01773.edge_saddle_iff_projectsTo_of_nonobtuse`
- `Papers.arxiv_2406_01773.edge_saddle_iff_projectsTo_of_angle_le`
- `Papers.arxiv_2406_01773.simplex_halfspace_criteria`
- `Papers.arxiv_2406_01773.simplex_generic_and_normalCount`

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v1`):
- Lines 408–412: `edge_saddle_iff_projectsTo_of_nonobtuse`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology Real InnerProductGeometry MeasureTheory PaperLib
open scoped Pointwise RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2406_01773

/-! ### 1. Non-obtuse extension of Lemma `\label{LemmaSad}` -/

section NonobtuseLemmaSad

/-- Non-obtuse interior dihedral angle `InnerProductGeometry.angle (-u₁) u₂ ≤ π / 2` between
outward normals `u₁, u₂` is equivalent to `⟪u₁, u₂⟫ ≤ 0`. -/
theorem angle_neg_le_pi_div_two_iff_inner_nonpos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (u₁ u₂ : V) :
    InnerProductGeometry.angle (-u₁) u₂ ≤ Real.pi / 2 ↔ ⟪u₁, u₂⟫ ≤ 0 := by
  rw [InnerProductGeometry.angle_neg_left, sub_le_iff_le_add, ← sub_le_iff_le_add',
    show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
    ← InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]

private lemma inner_sub_neg_unit_normal_pos' {V : Type*} [NormedAddCommGroup V]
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

/-- **Active-region projection equivalence at a non-obtuse 3D edge**: if an edge `E` of
`P ⊂ ℝ³` is shared by distinct facets `F₁, F₂` with outward unit normals `u₁, u₂` satisfying
`⟪u₁, u₂⟫ ≤ 0` (dihedral angle `≤ π / 2`), then for every `y ∈ interior P`,
`y ∈ activeRegion P E ↔ projectsTo E y`. -/
theorem mem_activeRegion_of_isEdge_iff_projectsTo_of_nonobtuse
    {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hE : Convex.IsEdge P E) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁) (hEF₂ : E ⊆ F₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) (hnonobtuse : ⟪u₁, u₂⟫ ≤ 0)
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
    inner_sub_neg_unit_normal_pos' hP hF₁ hu₁_norm hu₁_mem hy (hEF₁ hzE)
  have hq_pos : 0 < ⟪y - z, -u₂⟫ :=
    inner_sub_neg_unit_normal_pos' hP hF₂ hu₂_norm hu₂_mem hy (hEF₂ hzE)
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
  have hc_lt : c ^ 2 < 1 := by
    refine lt_of_le_of_ne hc_sq fun heq ↦ ?_
    have hc_eq : c = -1 := by nlinarith [show c ≤ 0 from hnonobtuse]
    rw [hc_eq] at hp hq
    linarith
  have hca_pos : 0 < (1 - c ^ 2) * a := by
    have hmul : 0 ≤ (-c) * (c * a + b) :=
      mul_nonneg (neg_nonneg.mpr hnonobtuse) hq.le
    linarith [show (1 - c ^ 2) * a = (a + c * b) + (-c) * (c * a + b) by ring]
  have hcb_pos : 0 < (1 - c ^ 2) * b := by
    have hmul : 0 ≤ (-c) * (a + c * b) :=
      mul_nonneg (neg_nonneg.mpr hnonobtuse) hp.le
    linarith [show (1 - c ^ 2) * b = (c * a + b) + (-c) * (a + c * b) by ring]
  have ha_pos : 0 < a := by nlinarith
  have hb_pos : 0 < b := by nlinarith
  exact ⟨a, ha_pos.le, b, hb_pos.le, hab⟩

/-- **Angle form of `mem_activeRegion_of_isEdge_iff_projectsTo_of_nonobtuse`**. -/
theorem mem_activeRegion_of_isEdge_iff_projectsTo_of_angle_le
    {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hE : Convex.IsEdge P E) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁) (hEF₂ : E ⊆ F₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂)
    (hnonobtuse : InnerProductGeometry.angle (-u₁) u₂ ≤ Real.pi / 2)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P) :
    y ∈ activeRegion P E ↔ projectsTo E y :=
  mem_activeRegion_of_isEdge_iff_projectsTo_of_nonobtuse hP hE hF₁ hF₂ hFne hEF₁ hEF₂
    hu₁_norm hu₁_mem hu₂_norm hu₂_mem
    ((angle_neg_le_pi_div_two_iff_inner_nonpos u₁ u₂).mp hnonobtuse) hy

/-- **Non-obtuse extension of Lemma `\label{LemmaSad}`**: for a 3D convex polytope `P ⊂ ℝ³`,
an edge `E` with non-obtuse dihedral angle (`⟪u₁, u₂⟫ ≤ 0`, i.e. dihedral angle `≤ π / 2`),
and a generic interior point `y ∈ interior P \ bifurcationSet P`, `SQD_y` has a saddle
(index-1 critical point) with base on `E` if and only if `y` projects orthogonally to `E`. -/
theorem edge_saddle_iff_projectsTo_of_nonobtuse
    {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hE : Convex.IsEdge P E) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁) (hEF₂ : E ⊆ F₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) (hnonobtuse : ⟪u₁, u₂⟫ ≤ 0)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P \ bifurcationSet P) :
    (∃ z ∈ criticalBasesOfIndex P y 1, Convex.minimalFace P z = E) ↔ projectsTo E y := by
  have hPint : (interior P).Nonempty := ⟨y, hy.1⟩
  have hE_prop : E ∈ properFaces P := by
    obtain ⟨hFace, hEne, hEdim⟩ := Convex.isKFace_iff.mp (Convex.isEdge_iff.mp hE)
    have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = 3 := by
      have htop : affineSpan ℝ P = ⊤ := top_le_iff.mp <| by
        rw [← isOpen_interior.affineSpan_eq_top hPint]
        exact affineSpan_mono ℝ interior_subset
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
        finrank_euclideanSpace_fin]
    have hEneP : E ≠ P := fun h ↦ by
      rw [h, Convex.affineDim_def, hdimP] at hEdim; omega
    exact mem_properFaces_iff.mpr ⟨hFace, hEne, hEneP⟩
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
      (mem_activeRegion_of_isEdge_iff_projectsTo_of_nonobtuse hP hE hF₁ hF₂ hFne hEF₁ hEF₂
        hu₁_norm hu₁_mem hu₂_norm hu₂_mem hnonobtuse hy.1).mpr hproj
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
      rw [hmin, morseIndexOfFace_def]
      have hEdim := (Convex.isKFace_iff.mp (Convex.isEdge_iff.mp hE)).2.2
      rw [Convex.affineDim_def] at hEdim
      omega
    exact ⟨z, mem_criticalBasesOfIndex_iff.mpr ⟨mem_normalBases_iff.mpr hnb, hidx⟩, hmin⟩

/-- **Angle form of `edge_saddle_iff_projectsTo_of_nonobtuse`**. -/
theorem edge_saddle_iff_projectsTo_of_angle_le
    {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hE : Convex.IsEdge P E) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁) (hEF₂ : E ⊆ F₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂)
    (hnonobtuse : InnerProductGeometry.angle (-u₁) u₂ ≤ Real.pi / 2)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P \ bifurcationSet P) :
    (∃ z ∈ criticalBasesOfIndex P y 1, Convex.minimalFace P z = E) ↔ projectsTo E y :=
  edge_saddle_iff_projectsTo_of_nonobtuse hP hE hF₁ hF₂ hFne hEF₁ hEF₂
    hu₁_norm hu₁_mem hu₂_norm hu₂_mem
    ((angle_neg_le_pi_div_two_iff_inner_nonpos u₁ u₂).mp hnonobtuse) hy

end NonobtuseLemmaSad

/-! ### 2. Simplex active-region, segment-projection, and coordinate helpers -/

section SimplexToolkit

/-- Construct a vector in `ℝ³` (`EuclideanSpace ℝ (Fin 3)`) from three real coordinates. -/
@[expose] def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]

/-- Coordinate 0 of `vec3 x y z`. -/
@[simp] theorem vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl

/-- Coordinate 1 of `vec3 x y z`. -/
@[simp] theorem vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := rfl

/-- Coordinate 2 of `vec3 x y z`. -/
@[simp] theorem vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

/-- Coordinate expansion of the standard inner product in `ℝ³`. -/
theorem inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  ring

/-- The direction space of a closed line segment `segment ℝ a b` is spanned by `b - a`. -/
theorem vectorSpan_segment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : vectorSpan ℝ (segment ℝ a b) = Submodule.span ℝ {b - a} := by
  rw [← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  refine le_antisymm ?_
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem a (Set.mem_singleton b))
        (Set.mem_insert a _))))
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩; dsimp only
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp
  · rw [vsub_eq_sub, show x - y = -(y - x) by abel]
    exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [vsub_eq_sub]
    exact Submodule.subset_span (Set.mem_singleton _)
  · simp

/-- Explicit orthogonal projection formula onto a nondegenerate line segment `segment ℝ a b`. -/
theorem faceOrthProj_segment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {a b : E} (hab : a ≠ b) (y : E) :
    faceOrthProj (segment ℝ a b) y = a + (⟪y - a, b - a⟫ / ⟪b - a, b - a⟫) • (b - a) := by
  have hd : b - a ∈ (affineSpan ℝ (segment ℝ a b)).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (right_mem_segment ℝ a b) (left_mem_segment ℝ a b)
  refine faceOrthProj_eq_of_mem_affineSpan_of_orthogonal ⟨a, left_mem_segment ℝ a b⟩ ?_ ?_
  · rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction ((affineSpan ℝ _).direction.smul_mem _ hd)
      (subset_affineSpan ℝ _ (left_mem_segment ℝ a b))
  · rw [vectorSpan_segment, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hn : ⟪b - a, b - a⟫ ≠ 0 := inner_self_ne_zero.mpr (sub_ne_zero.mpr hab.symm)
    rw [show y - (a + (⟪y - a, b - a⟫ / ⟪b - a, b - a⟫) • (b - a)) =
      (y - a) - (⟪y - a, b - a⟫ / ⟪b - a, b - a⟫) • (b - a) by abel,
      inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hn, sub_self]

/-- `y` orthogonally projects to `segment ℝ a b` iff `0 ≤ ⟪y - a, b - a⟫` and
`0 ≤ ⟪y - b, a - b⟫`. -/
theorem projectsTo_segment_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {a b : E} (hab : a ≠ b) (y : E) :
    projectsTo (segment ℝ a b) y ↔ 0 ≤ ⟪y - a, b - a⟫ ∧ 0 ≤ ⟪y - b, a - b⟫ := by
  rw [projectsTo_def, faceOrthProj_segment hab y, segment_eq_image']
  have hnsq : 0 < ⟪b - a, b - a⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hab.symm)
  have hident : ⟪y - b, a - b⟫ = ⟪b - a, b - a⟫ - ⟪y - a, b - a⟫ := by
    simp only [inner_sub_left, inner_sub_right]; linarith [real_inner_comm y a, real_inner_comm a b]
  let t : ℝ := ⟪y - a, b - a⟫ / ⟪b - a, b - a⟫
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨t, ⟨div_nonneg h1 hnsq.le, (div_le_one hnsq).mpr (by linarith)⟩, rfl⟩⟩
  rintro ⟨s, ⟨hs0, hs1⟩, hseq⟩
  obtain rfl := smul_left_injective ℝ (sub_ne_zero.mpr hab.symm) (add_left_cancel hseq)
  have h1 : 0 ≤ ⟪y - a, b - a⟫ := by
    have := mul_nonneg hs0 hnsq.le; rwa [div_mul_cancel₀ _ hnsq.ne'] at this
  have h2 : ⟪y - a, b - a⟫ ≤ ⟪b - a, b - a⟫ := by
    have := mul_le_mul_of_nonneg_right hs1 hnsq.le
    rwa [div_mul_cancel₀ _ hnsq.ne', one_mul] at this
  exact ⟨h1, by linarith⟩

/-- Four vertices `v : Fin 4 → ℝ³` with strict opposite-side hyperplane signs are affinely
independent. -/
theorem affineIndependent_fin4_of_halfspace_signs
    {v n : Fin 4 → EuclideanSpace ℝ (Fin 3)} {base : Fin 4 → Fin 4}
    (horth : ∀ i j, j ≠ i → ⟪v j - v (base i), n i⟫ = 0)
    (hneg : ∀ i, ⟪v i - v (base i), n i⟫ < 0) : AffineIndependent ℝ v := by
  rw [affineIndependent_iff]
  intro s w hw_sum hw_vsub i hi
  have h0 : ∑ j ∈ s, w j • (v j - v (base i)) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, zero_smul, sub_zero]
    simpa using hw_vsub
  have hp := congrArg (fun x ↦ ⟪x, n i⟫) h0
  rw [sum_inner, inner_zero_left, Finset.sum_eq_single i] at hp
  · rw [real_inner_smul_left] at hp
    exact (mul_eq_zero.mp hp).resolve_right (hneg i).ne
  · intro j _ hji; rw [real_inner_smul_left, horth i j hji, mul_zero]
  · intro hni; exact False.elim (hni hi)

/-- The convex hull of four affinely independent vertices in `ℝ³` is a `Convex.IsSimplex`. -/
theorem isSimplex_of_affineIndependent_fin4 {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) : Convex.IsSimplex (convexHull ℝ (Set.range v)) := by
  let e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) ≃ Fin 4 :=
    finCongr (by rw [finrank_euclideanSpace_fin])
  exact ⟨inferInstance, ⟨v ∘ e, hv.comp_embedding e.toEmbedding⟩, by
    rw [Affine.Simplex.closedSimplex_def, Set.range_comp, e.range_eq_univ, Set.image_univ]⟩

/-- Affine dimension (`vectorSpan` rank) of a face of a 3-simplex spanned by `I : Finset (Fin 4)`.
-/
theorem simplex_face_finrank {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) {I : Finset (Fin 4)} (hIne : I.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (v '' (I : Set (Fin 4))))) = I.card - 1 := by
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨v, hv⟩
  have hk : I.card = I.card - 1 + 1 := (Nat.sub_add_cancel hIne.card_pos).symm
  rw [← Affine.Simplex.faceSet_def s I, ← Affine.Simplex.face_closedSimplex s hk,
    Affine.Simplex.closedSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan]
  exact (s.face hk).independent.finrank_vectorSpan (Fintype.card_fin _)

/-- Characterization of proper faces of a 3-simplex as nonempty proper vertex subsets
`I : Finset (Fin 4)`. -/
theorem properFaces_simplex_iff {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) {F : Set (EuclideanSpace ℝ (Fin 3))} :
    F ∈ properFaces (convexHull ℝ (Set.range v)) ↔
      ∃ I : Finset (Fin 4), I.Nonempty ∧ I ≠ Finset.univ ∧
        F = convexHull ℝ (v '' (I : Set (Fin 4))) := by
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨v, hv⟩
  rw [mem_properFaces_iff, ← Affine.Simplex.closedSimplex_def s, Convex.isFace_closedSimplex_iff s]
  constructor
  · rintro ⟨⟨I, rfl⟩, hne, hneP⟩
    let Ifin : Finset (Fin 4) := I.toFinite.toFinset
    have hIcoe : (Ifin : Set (Fin 4)) = I := Set.Finite.coe_toFinset _
    refine ⟨Ifin, Finset.nonempty_iff_ne_empty.mpr fun he ↦ ?_, fun hu ↦ hneP ?_, by rw [hIcoe]⟩
    · simp [show I = ∅ by rw [← hIcoe, he, Finset.coe_empty]] at hne
    · rw [← hIcoe, hu, Finset.coe_univ, Set.image_univ, Affine.Simplex.closedSimplex_def]
  · rintro ⟨I, hIne, hInu, rfl⟩
    refine ⟨⟨I, rfl⟩, ⟨v hIne.choose, subset_convexHull ℝ _ ⟨hIne.choose, hIne.choose_spec, rfl⟩⟩,
      fun hEq ↦ hInu <| Finset.eq_univ_iff_forall.mpr fun i ↦ (s.point_mem_faceSet_iff).mp ?_⟩
    change v i ∈ convexHull ℝ (v '' (I : Set (Fin 4)))
    rw [hEq]; exact s.point_mem_closedSimplex i

/-- Case split on proper nonempty subsets of `Fin 4` into vertices, edges, and facets. -/
theorem simplex_properFace_finset_cases {I : Finset (Fin 4)}
    (h1 : I.Nonempty) (h2 : I ≠ Finset.univ) :
    (∃ i, I = {i}) ∨ (∃ i j, i < j ∧ I = {i, j}) ∨ (∃ i, I = ({i} : Finset (Fin 4))ᶜ) := by
  have hlt : I.card < 4 := by
    simpa only [Finset.card_fin] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h2)
  have hpos := h1.card_pos
  interval_cases hc : I.card
  · exact Or.inl (Finset.card_eq_one.mp hc)
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inr (Or.inl ⟨i, j, h, rfl⟩)
    · exact Or.inr (Or.inl ⟨j, i, h, Finset.pair_comm i j⟩)
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show (Finset.univ \ I).card = 1 by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_fin, hc])
    refine Or.inr (Or.inr ⟨i, Finset.ext fun j ↦ ?_⟩)
    have hj : j ∈ Finset.univ \ I ↔ j = i := by rw [hi, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_singleton] at hj ⊢
    tauto

/-- A 3-simplex in `ℝ³` has `14` proper faces (`4` vertices + `6` edges + `4` facets). -/
theorem simplex_properFaces_ncard {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) :
    (properFaces (convexHull ℝ (Set.range v))).ncard = 14 := by
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨v, hv⟩
  let S : Finset (Finset (Fin 4)) := Finset.univ.filter fun I ↦ I.Nonempty ∧ I ≠ Finset.univ
  have himg : (fun I : Finset (Fin 4) ↦ convexHull ℝ (v '' (I : Set (Fin 4)))) '' (S : Set _) =
      properFaces (convexHull ℝ (Set.range v)) := by
    ext F; simp [Set.mem_image, S, properFaces_simplex_iff hv]; tauto
  have hinj : Set.InjOn (fun I : Finset (Fin 4) ↦ convexHull ℝ (v '' (I : Set (Fin 4)))) S :=
    fun I₁ _ I₂ _ hEq ↦ Finset.ext fun k ↦ by
      have h1 := s.point_mem_faceSet_iff (K := I₁) (i := k)
      have h2 := s.point_mem_faceSet_iff (K := I₂) (i := k)
      change v k ∈ convexHull ℝ (v '' (I₁ : Set (Fin 4))) ↔ k ∈ I₁ at h1
      change v k ∈ convexHull ℝ (v '' (I₂ : Set (Fin 4))) ↔ k ∈ I₂ at h2
      dsimp only at hEq; rw [← h1, hEq, h2]
  rw [← himg, hinj.ncard_image, Set.ncard_coe_finset]; decide

/-- Characterization of facets of a 3-simplex as `convexHull ℝ (v '' {i}ᶜ)`. -/
theorem isFacet_simplex_iff {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) {F : Set (EuclideanSpace ℝ (Fin 3))} :
    Convex.IsFacet (convexHull ℝ (Set.range v)) F ↔
      ∃ i : Fin 4, F = convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4))) := by
  have hP_dim : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (Set.range v))) = 3 := by
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    exact hv.finrank_vectorSpan (Fintype.card_fin 4)
  constructor
  · intro hF
    obtain ⟨I, hIne, hInu, rfl⟩ := (properFaces_simplex_iff hv).mp
      (mem_properFaces_iff.mpr ⟨hF.isFace, hF.nonempty, hF.ne⟩)
    have hdim := hF.finrank_vectorSpan
    rw [hP_dim, simplex_face_finrank hv hIne] at hdim
    rcases simplex_properFace_finset_cases hIne hInu with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
    · simp at hdim
    · rw [Finset.card_pair hij.ne] at hdim; simp at hdim
    · exact ⟨i, by simp⟩
  · rintro ⟨i, rfl⟩
    let Ifin : Finset (Fin 4) := ({i} : Finset (Fin 4))ᶜ
    have hIne : Ifin.Nonempty := ⟨if i = 0 then 1 else 0, by fin_cases i <;> decide⟩
    have hprop :=
      (properFaces_simplex_iff hv (F := convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4))))).mpr
        ⟨Ifin, hIne, fun h ↦ by have hm := h ▸ Finset.mem_univ i; simp [Ifin] at hm,
          by simp [Ifin]⟩
    have hfr := simplex_face_finrank hv hIne
    have hcard : Ifin.card = 3 := by rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    rw [Finset.coe_compl, Finset.coe_singleton, hcard] at hfr
    exact Convex.isFacet_iff_finrank_vectorSpan.mpr
      ⟨(mem_properFaces_iff.mp hprop).1, (mem_properFaces_iff.mp hprop).2.1, by omega⟩

/-- Characterization of edges of a 3-simplex as `segment ℝ (v i) (v j)` for `i ≠ j`. -/
theorem isEdge_simplex_iff {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) {E : Set (EuclideanSpace ℝ (Fin 3))} :
    Convex.IsEdge (convexHull ℝ (Set.range v)) E ↔
      ∃ i j : Fin 4, i ≠ j ∧ E = segment ℝ (v i) (v j) := by
  have hP_dim : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (Set.range v))) = 3 := by
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    exact hv.finrank_vectorSpan (Fintype.card_fin 4)
  constructor
  · intro hE
    obtain ⟨hEface, hEne, hEdim⟩ := Convex.isKFace_iff.mp (Convex.isEdge_iff.mp hE)
    obtain ⟨I, hIne, hInu, rfl⟩ := (properFaces_simplex_iff hv).mp (mem_properFaces_iff.mpr
      ⟨hEface, hEne, fun h ↦ by rw [h, Convex.affineDim_def, hP_dim] at hEdim; omega⟩)
    rw [Convex.affineDim_def, simplex_face_finrank hv hIne] at hEdim
    rcases simplex_properFace_finset_cases hIne hInu with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
    · simp at hEdim
    · exact ⟨i, j, hij.ne, by simp [Set.image_insert_eq, convexHull_pair]⟩
    · have hcard : (({i} : Finset (Fin 4))ᶜ).card = 3 := by
        rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
      omega
  · rintro ⟨i, j, hij, rfl⟩
    have hInu : ({i, j} : Finset (Fin 4)) ≠ Finset.univ := fun h ↦ by
      have := congrArg Finset.card h; have := Finset.card_le_two (a := i) (b := j)
      rw [Finset.card_fin] at *; omega
    have hprop := (properFaces_simplex_iff hv).mpr ⟨{i, j}, ⟨i, by simp⟩, hInu, by
      rw [Finset.coe_pair, Set.image_insert_eq, Set.image_singleton, convexHull_pair]⟩
    refine Convex.isEdge_iff.mpr (Convex.isKFace_iff.mpr
      ⟨(mem_properFaces_iff.mp hprop).1, (mem_properFaces_iff.mp hprop).2.1, ?_⟩)
    rw [Convex.affineDim_def, vectorSpan_segment,
      finrank_span_singleton (sub_ne_zero.mpr (hv.injective.ne hij).symm)]

/-- Strictly positive barycentric combination of 4 affinely independent vertices lies in the
interior of the 3-simplex. -/
theorem mem_interior_simplex_of_barycentric {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) {w : Fin 4 → ℝ} (hwpos : ∀ i, 0 < w i) (hwsum : ∑ i, w i = 1) :
    ∑ i, w i • v i ∈ interior (convexHull ℝ (Set.range v)) := by
  let b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ⟨v, hv, (⟨v, hv⟩ : Affine.Simplex ℝ _ 3).affineSpan_eq_top (by simp)⟩
  change ∑ i, w i • b i ∈ interior (convexHull ℝ (Set.range b))
  rw [AffineBasis.interior_convexHull b, Set.mem_ofPred_eq]
  intro i
  rw [← Finset.affineCombination_eq_linear_combination Finset.univ b w hwsum,
    b.coord_apply_combination_of_mem (Finset.mem_univ i) hwsum]
  exact hwpos i

/-- Closed halfspace `{p | 0 ≤ ⟪p - v₀, w⟫}` is convex. -/
theorem convex_inner_sub_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v₀ w : E) : Convex ℝ {p : E | 0 ≤ ⟪p - v₀, w⟫} := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
  change 0 ≤ ⟪(a • p₁ + b • p₂) - v₀, w⟫
  have hdiff : (a • p₁ + b • p₂) - v₀ = a • (p₁ - v₀) + b • (p₂ - v₀) := calc
    (a • p₁ + b • p₂) - v₀ = (a • p₁ + b • p₂) - (a + b) • v₀ := by rw [hab, one_smul]
    _ = a • (p₁ - v₀) + b • (p₂ - v₀) := by module
  rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂)

/-- Affine hyperplane `{p | ⟪p - v₀, w⟫ = 0}` is convex. -/
theorem convex_inner_sub_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v₀ w : E) : Convex ℝ {p : E | ⟪p - v₀, w⟫ = 0} := fun p₁ hp₁ p₂ hp₂ a b _ _ hab ↦ by
  change ⟪(a • p₁ + b • p₂) - v₀, w⟫ = 0
  have hdiff : (a • p₁ + b • p₂) - v₀ = a • (p₁ - v₀) + b • (p₂ - v₀) := calc
    (a • p₁ + b • p₂) - v₀ = (a • p₁ + b • p₂) - (a + b) • v₀ := by rw [hab, one_smul]
    _ = a • (p₁ - v₀) + b • (p₂ - v₀) := by module
  rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left, hp₁, hp₂,
    mul_zero, mul_zero, add_zero]

/-- Halfspace characterization, interior characterization, and facet orthogonal projections of a
3-simplex defined by vertices `v` and outward facet normals `n`. -/
theorem simplex_halfspace_criteria {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) (n : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (base : Fin 4 → Fin 4) (hbase_ne : ∀ i, base i ≠ i)
    (horth : ∀ i j, j ≠ i → ⟪v j - v (base i), n i⟫ = 0)
    (hneg : ∀ i, ⟪v i - v (base i), n i⟫ < 0) :
    let P := convexHull ℝ (Set.range v)
    (∀ y, y ∈ P ↔ ∀ i, ⟪y - v (base i), n i⟫ ≤ 0) ∧
    (∀ y, y ∈ interior P ↔ ∀ i, ⟪y - v (base i), n i⟫ < 0) ∧
    (∀ i, n i ≠ 0) ∧
    (∀ i y, faceOrthProj (convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))) y =
      y - (⟪y - v (base i), n i⟫ / ⟪n i, n i⟫) • n i) ∧
    (∀ i z, ⟪z - v (base i), n i⟫ = 0 →
      (z ∈ convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4))) ↔ z ∈ P)) := by
  dsimp only
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨v, hv⟩
  let b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ⟨v, hv, s.affineSpan_eq_top (by simp)⟩
  have hb_eq (y : EuclideanSpace ℝ (Fin 3)) : y = ∑ j, b.coord j y • v j := by
    have h1 := b.affineCombination_coord_eq_self y
    rw [Finset.affineCombination_eq_linear_combination Finset.univ b _
      (b.sum_coord_apply_eq_one y)] at h1
    exact h1.symm
  have hcoord (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 4) :
      ⟪y - v (base i), n i⟫ = b.coord i y * ⟪v i - v (base i), n i⟫ := by
    have hdiff : y - v (base i) = ∑ j, b.coord j y • (v j - v (base i)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, b.sum_coord_apply_eq_one y,
        one_smul, ← hb_eq y]
    rw [hdiff, sum_inner, Finset.sum_eq_single i]
    · rw [real_inner_smul_left]
    · intro j _ hji; rw [real_inner_smul_left, horth i j hji, mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hn_ne : ∀ i, n i ≠ 0 := fun i h0 ↦ by
    have := hneg i; rw [h0, inner_zero_right] at this; exact lt_irrefl 0 this
  have hmem_P (y : EuclideanSpace ℝ (Fin 3)) :
      y ∈ convexHull ℝ (Set.range v) ↔ ∀ i, ⟪y - v (base i), n i⟫ ≤ 0 := by
    have hle_iff (i : Fin 4) : ⟪y - v (base i), n i⟫ ≤ 0 ↔ 0 ≤ b.coord i y := by
      rw [hcoord y i]; exact ⟨fun h ↦ by nlinarith [hneg i],
        fun h ↦ mul_nonpos_of_nonneg_of_nonpos h (hneg i).le⟩
    simp only [hle_iff]; rw [← Affine.Simplex.closedSimplex_def s, s.mem_closedSimplex_iff]
    refine ⟨fun ⟨α, hα0, hα1, hαy⟩ i ↦ ?_, fun hnn ↦ ⟨fun i ↦ b.coord i y, hnn,
      b.sum_coord_apply_eq_one y, (hb_eq y).symm⟩⟩
    have hαb : Finset.affineCombination ℝ Finset.univ b α = y := by
      rwa [Finset.affineCombination_eq_linear_combination Finset.univ b α hα1]
    rw [← hαb, b.coord_apply_combination_of_mem (Finset.mem_univ i) hα1]; exact hα0 i
  have hmem_int (y : EuclideanSpace ℝ (Fin 3)) :
      y ∈ interior (convexHull ℝ (Set.range v)) ↔ ∀ i, ⟪y - v (base i), n i⟫ < 0 := by
    change y ∈ interior (convexHull ℝ (Set.range b)) ↔ _
    rw [AffineBasis.interior_convexHull b, Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    rw [hcoord y i]; exact ⟨fun h ↦ mul_neg_of_pos_of_neg h (hneg i), fun h ↦ by nlinarith [hneg i]⟩
  have hproj (i : Fin 4) (y : EuclideanSpace ℝ (Fin 3)) :
      faceOrthProj (convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))) y =
        y - (⟪y - v (base i), n i⟫ / ⟪n i, n i⟫) • n i := by
    let F : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))
    have horth_F : n i ∈ (vectorSpan ℝ F)ᗮ := by
      rw [Submodule.mem_orthogonal, vectorSpan_def]; intro w hw
      refine Submodule.span_induction (p := fun w _ ↦ ⟪w, n i⟫ = 0) ?_ (inner_zero_left _)
        (fun a b' _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hw
      rintro _ ⟨a, ha, b', hb', rfl⟩
      have hc (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ F) : ⟪x - v (base i), n i⟫ = 0 :=
        convexHull_min (by
          rintro _ ⟨j, hj, hje⟩
          change ⟪_ - v (base i), n i⟫ = 0; rw [← hje]; exact horth i j hj)
          (convex_inner_sub_eq_zero (v (base i)) (n i)) hx
      have ha0 := hc a ha; have hb0 := hc b' hb'
      dsimp only
      rw [inner_sub_left] at ha0 hb0; rw [vsub_eq_sub, inner_sub_left]; linarith
    have hdim_orth : Module.finrank ℝ (vectorSpan ℝ F)ᗮ = 1 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ F)
      have h2 := ((isFacet_simplex_iff hv).mpr ⟨i, rfl⟩).finrank_vectorSpan
      have h3 : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (Set.range v))) = 3 := by
        rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
        exact hv.finrank_vectorSpan (Fintype.card_fin 4)
      change Module.finrank ℝ (vectorSpan ℝ F) + 1 =
        Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (Set.range v))) at h2
      rw [h3] at h2; rw [finrank_euclideanSpace_fin] at h1; omega
    have hspan_orth : Submodule.span ℝ {n i} = (vectorSpan ℝ F)ᗮ :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr horth_F))
        (by rw [finrank_span_singleton (hn_ne i), hdim_orth])
    let t : ℝ := ⟪y - v (base i), n i⟫ / ⟪n i, n i⟫
    have hbase_mem : v (base i) ∈ F :=
      subset_convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4))) ⟨base i, hbase_ne i, rfl⟩
    refine faceOrthProj_eq_of_mem_affineSpan_of_orthogonal ⟨v (base i), hbase_mem⟩ ?_ ?_
    · have hz0 : ⟪(y - t • n i) - v (base i), n i⟫ = 0 := by
        rw [show (y - t • n i) - v (base i) = (y - v (base i)) - t • n i by abel,
          inner_sub_left, real_inner_smul_left]
        dsimp [t]; rw [div_mul_cancel₀ _ (inner_self_ne_zero.mpr (hn_ne i)), sub_self]
      have hdiff : (y - t • n i) - v (base i) ∈ ((vectorSpan ℝ F)ᗮ)ᗮ := by
        rw [← hspan_orth, Submodule.mem_orthogonal_singleton_iff_inner_left]; exact hz0
      rw [Submodule.orthogonal_orthogonal] at hdiff
      rw [show y - t • n i = ((y - t • n i) - v (base i)) +ᵥ v (base i) by simp [vadd_eq_add]]
      exact AffineSubspace.vadd_mem_of_mem_direction (direction_affineSpan ℝ F ▸ hdiff)
        (subset_affineSpan ℝ F hbase_mem)
    · rw [show y - (y - t • n i) = t • n i by abel]
      exact (vectorSpan ℝ F)ᗮ.smul_mem t horth_F
  refine ⟨hmem_P, hmem_int, hn_ne, hproj, fun i z hz0 ↦
    ⟨fun hz ↦ convexHull_mono (Set.image_subset_range _ _) hz, fun hzP ↦ ?_⟩⟩
  have hi0 : b.coord i z = 0 :=
    (mul_eq_zero.mp (by rw [← hcoord z i, hz0])).resolve_right (hneg i).ne
  have hnn (m : Fin 4) : 0 ≤ b.coord m z := by
    have := (hmem_P z).mp hzP m; rw [hcoord z m] at this; nlinarith [hneg m]
  have hz_eq : z = ∑ j ∈ ({i} : Finset (Fin 4))ᶜ, b.coord j z • v j := by
    conv_lhs => rw [hb_eq z]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ b.coord j z • v j) (Finset.mem_univ i),
      hi0, zero_smul, zero_add, ← Finset.compl_singleton]
  have hsum_c : ∑ j ∈ ({i} : Finset (Fin 4))ᶜ, b.coord j z = 1 := by
    have := b.sum_coord_apply_eq_one z
    rwa [← Finset.add_sum_erase Finset.univ (fun j ↦ b.coord j z) (Finset.mem_univ i),
      hi0, zero_add, ← Finset.compl_singleton] at this
  rw [hz_eq]
  exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hnn j) hsum_c fun j hj ↦
    subset_convexHull ℝ _ ⟨j, by simpa using hj, rfl⟩

/-- A point outside `activeRegionHull P F` does not lie on `frontier (activeRegion P F)`. -/
theorem notMem_frontier_activeRegion_of_notMem_hull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P F : Set E} (hP : Convex.IsPolytope P)
    (hF : F ∈ properFaces P) {y : E} (hy : y ∉ activeRegionHull P F) :
    y ∉ frontier (activeRegion P F) := by
  have hcl := isClosed_activeRegionHull P ((mem_properFaces_iff.mp hF).1.isCompact hP.isCompact)
  have hsub : closure (activeRegion P F) ⊆ activeRegionHull P F := by
    rw [activeRegion_eq_activeRegionHull_inter_interior]
    exact (closure_mono Set.inter_subset_left).trans hcl.closure_eq.le
  exact fun hfr ↦ hy (hsub hfr.1)

/-- Combine open interior active-region membership and exterior hull exclusion into non-frontier
and boolean active-region membership. -/
theorem status_of_int_or_not_hull {P F : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hF : F ∈ properFaces P) {y : EuclideanSpace ℝ (Fin 3)}
    {b : Bool} (hb : if b then y ∈ interior (activeRegion P F) else y ∉ activeRegionHull P F) :
    y ∉ frontier (activeRegion P F) ∧ (y ∈ activeRegion P F ↔ b = true) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
  · refine ⟨notMem_frontier_activeRegion_of_notMem_hull hP hF hb, by
      simp only [iff_false]; intro ha
      rw [activeRegion_eq_activeRegionHull_inter_interior] at ha; exact hb ha.1⟩
  · exact ⟨fun hfr ↦ hfr.2 hb, by simp [interior_subset hb]⟩

/-- Explicit four-inequality criterion for an edge active region
`activeRegion P (segment (v i) (v j))` of a 3-simplex. -/
theorem edge_activeRegion_criteria {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) {i j k l : Fin 4} (hij : i ≠ j)
    (hcov : ∀ m : Fin 4, m = i ∨ m = j ∨ m = k ∨ m = l) :
    let P := convexHull ℝ (Set.range v); let E := segment ℝ (v i) (v j); let d := v j - v i
    let lhs₁ := fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y - v i, d⟫
    let lhs₂ := fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y - v j, -d⟫
    let lhs₃ := fun y : EuclideanSpace ℝ (Fin 3) ↦
      ⟪d, d⟫ * ⟪v k - v i, y - v i⟫ - ⟪y - v i, d⟫ * ⟪v k - v i, d⟫
    let lhs₄ := fun y : EuclideanSpace ℝ (Fin 3) ↦
      ⟪d, d⟫ * ⟪v l - v i, y - v i⟫ - ⟪y - v i, d⟫ * ⟪v l - v i, d⟫
    (∀ y, y ∈ activeRegion P E →
      y ∈ interior P ∧ 0 ≤ lhs₁ y ∧ 0 ≤ lhs₂ y ∧ 0 ≤ lhs₃ y ∧ 0 ≤ lhs₄ y) ∧
    (∀ y, y ∈ interior P → 0 < lhs₁ y → 0 < lhs₂ y → 0 < lhs₃ y → 0 < lhs₄ y →
      y ∈ interior (activeRegion P E)) ∧
    (∀ y, lhs₁ y < 0 ∨ lhs₂ y < 0 ∨ lhs₃ y < 0 ∨ lhs₄ y < 0 → y ∉ activeRegionHull P E) := by
  dsimp only
  let P := convexHull ℝ (Set.range v); let E := segment ℝ (v i) (v j); let d := v j - v i
  have hvi_ne : v i ≠ v j := hv.injective.ne hij
  have hd_pos : 0 < ⟪d, d⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hvi_ne.symm)
  have hclear (w y : EuclideanSpace ℝ (Fin 3)) :
      ⟪d, d⟫ * ⟪w - v i, y - faceOrthProj E y⟫ =
        ⟪d, d⟫ * ⟪w - v i, y - v i⟫ - ⟪y - v i, d⟫ * ⟪w - v i, d⟫ := by
    have hdiff : y - faceOrthProj E y = (y - v i) - (⟪y - v i, d⟫ / ⟪d, d⟫) • d := by
      dsimp only [E, d]; rw [faceOrthProj_segment hvi_ne y]; abel
    rw [hdiff, inner_sub_right (w - v i) (y - v i) ((⟪y - v i, d⟫ / ⟪d, d⟫) • d),
      real_inner_smul_right, mul_sub]
    field_simp [hd_pos.ne']
  have hcone_iff (y : EuclideanSpace ℝ (Fin 3)) :
      y - faceOrthProj E y ∈ innerNormalCone P E ↔
        0 ≤ ⟪d, d⟫ * ⟪v k - v i, y - v i⟫ - ⟪y - v i, d⟫ * ⟪v k - v i, d⟫ ∧
        0 ≤ ⟪d, d⟫ * ⟪v l - v i, y - v i⟫ - ⟪y - v i, d⟫ * ⟪v l - v i, d⟫ := by
    rw [← hclear (v k) y, ← hclear (v l) y, mul_nonneg_iff_of_pos_left hd_pos,
      mul_nonneg_iff_of_pos_left hd_pos,
      mem_innerNormalCone_iff ((convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Set.mem_range_self i))
        (subset_convexHull ℝ _ (Set.mem_range_self j)))]
    have hzw (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ E) : ⟪z - v i, y - faceOrthProj E y⟫ = 0 :=
      (Submodule.mem_orthogonal (vectorSpan ℝ E) _).mp
        (sub_faceOrthProj_mem_orthogonal_vectorSpan ⟨v i, left_mem_segment ℝ (v i) (v j)⟩ y) _
        (vsub_mem_vectorSpan ℝ hz (left_mem_segment ℝ (v i) (v j)))
    refine ⟨fun h ↦ ⟨h (v i) (left_mem_segment ℝ _ _) (v k) (subset_convexHull ℝ _ ⟨k, rfl⟩),
      h (v i) (left_mem_segment ℝ _ _) (v l) (subset_convexHull ℝ _ ⟨l, rfl⟩)⟩,
      fun ⟨hk, hl⟩ z hz p hp ↦ ?_⟩
    have hp_ge : 0 ≤ ⟪p - v i, y - faceOrthProj E y⟫ :=
      convexHull_min (by
        rintro _ ⟨m, hm⟩
        change 0 ≤ ⟪_ - v i, y - faceOrthProj E y⟫; rw [← hm]
        rcases hcov m with h | h | h | h <;> rw [h]
        · simp [inner_zero_left]
        · exact (hzw (v j) (right_mem_segment ℝ (v i) (v j))).ge
        · exact hk
        · exact hl) (convex_inner_sub_nonneg (v i) _) hp
    rw [show p - z = (p - v i) - (z - v i) by abel, inner_sub_left, hzw z hz, sub_zero]; exact hp_ge
  have har_iff (y : EuclideanSpace ℝ (Fin 3)) :
      y ∈ activeRegion P E ↔
        y ∈ interior P ∧ 0 ≤ ⟪y - v i, d⟫ ∧ 0 ≤ ⟪y - v j, -d⟫ ∧
        0 ≤ ⟪d, d⟫ * ⟪v k - v i, y - v i⟫ - ⟪y - v i, d⟫ * ⟪v k - v i, d⟫ ∧
        0 ≤ ⟪d, d⟫ * ⟪v l - v i, y - v i⟫ - ⟪y - v i, d⟫ * ⟪v l - v i, d⟫ := by
    have hnd : -d = v i - v j := by dsimp [d]; abel
    rw [mem_activeRegion_iff_faceOrthProj, projectsTo_segment_iff hvi_ne, hcone_iff, hnd]; tauto
  refine ⟨fun y hy ↦ (har_iff y).mp hy, fun y hy h1 h2 h3 h4 ↦ ?_, fun y hneg hy ↦ ?_⟩
  · let U := interior P ∩ {x | 0 < ⟪x - v i, d⟫} ∩ {x | 0 < ⟪x - v j, -d⟫} ∩
      {x | 0 < ⟪d, d⟫ * ⟪v k - v i, x - v i⟫ - ⟪x - v i, d⟫ * ⟪v k - v i, d⟫} ∩
      {x | 0 < ⟪d, d⟫ * ⟪v l - v i, x - v i⟫ - ⟪x - v i, d⟫ * ⟪v l - v i, d⟫}
    have hUopen : IsOpen U :=
      (((isOpen_interior.inter (isOpen_lt continuous_const (by fun_prop))).inter
        (isOpen_lt continuous_const (by fun_prop))).inter
        (isOpen_lt continuous_const (by fun_prop))).inter
        (isOpen_lt continuous_const (by fun_prop))
    exact mem_interior.mpr ⟨U, fun x hx ↦ (har_iff x).mpr
      ⟨hx.1.1.1.1, hx.1.1.1.2.le, hx.1.1.2.le, hx.1.2.le, hx.2.le⟩, hUopen,
      ⟨⟨⟨⟨hy, h1⟩, h2⟩, h3⟩, h4⟩⟩
  · rw [mem_activeRegionHull_iff_faceOrthProj, projectsTo_segment_iff hvi_ne, hcone_iff] at hy
    have hnd : -d = v i - v j := by dsimp [d]; abel
    rcases hneg with h | h | h | h
    · exact absurd hy.1.1 (not_le.mpr h)
    · rw [hnd] at h; exact absurd hy.1.2 (not_le.mpr h)
    · exact absurd hy.2.1 (not_le.mpr h)
    · exact absurd hy.2.2 (not_le.mpr h)

/-- Criterion for `interior (activeRegion P {v i})` and `∉ activeRegionHull P {v i}` at a
vertex of a 3-simplex. -/
theorem vertex_activeRegion_criteria {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (i : Fin 4) :
    let P := convexHull ℝ (Set.range v)
    (∀ y, y ∈ interior P → (∀ j, j ≠ i → 0 < ⟪v j - v i, y - v i⟫) →
      y ∈ interior (activeRegion P {v i})) ∧
    (∀ y, (∃ j, j ≠ i ∧ ⟪v j - v i, y - v i⟫ < 0) → y ∉ activeRegionHull P {v i}) := by
  dsimp only; let P := convexHull ℝ (Set.range v)
  have hcone_iff (y : EuclideanSpace ℝ (Fin 3)) :
      y - v i ∈ innerNormalCone P {v i} ↔ ∀ j, j ≠ i → 0 ≤ ⟪v j - v i, y - v i⟫ := by
    rw [mem_innerNormalCone_iff
      (Set.singleton_subset_iff.mpr (subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩))]
    refine ⟨fun h j _ ↦ h (v i) rfl (v j) (subset_convexHull ℝ _ ⟨j, rfl⟩), fun h z hz p hp ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hz; subst hz
    refine convexHull_min (by
      rintro _ ⟨j, hj⟩
      change 0 ≤ ⟪_ - v i, y - v i⟫; rw [← hj]
      by_cases hji : j = i
      · subst hji; simp
      · exact h j hji) (convex_inner_sub_nonneg (v i) _) hp
  refine ⟨fun y hy hpos ↦ ?_, fun y ⟨j, hji, hneg⟩ hy ↦ ?_⟩
  · let U := interior P ∩ ⋂ j ∈ ({i}ᶜ : Finset (Fin 4)),
      {x : EuclideanSpace ℝ (Fin 3) | 0 < ⟪v j - v i, x - v i⟫}
    have hUopen : IsOpen U := isOpen_interior.inter <| isOpen_biInter_finset fun j _ ↦
      isOpen_lt continuous_const (continuous_const.inner (continuous_id.sub continuous_const))
    refine mem_interior.mpr ⟨U, fun x hx ↦ ?_, hUopen,
      ⟨hy, Set.mem_iInter₂.mpr fun j hj ↦ hpos j (by simpa using hj)⟩⟩
    rw [mem_activeRegion_iff]; exact ⟨hx.1, v i, rfl, (hcone_iff x).mpr fun j hji ↦
      (Set.mem_iInter₂.mp hx.2 j (by simpa using hji)).le⟩
  · obtain ⟨u, hu, z, hz, rfl⟩ := (mem_activeRegionHull_iff).mp hy
    rw [Set.mem_singleton_iff] at hz; subst hz; rw [add_sub_cancel_right] at hneg
    have hcu := (hcone_iff (u + v i)).mp (by simpa using hu) j hji
    rw [add_sub_cancel_right] at hcu; exact absurd hcu (not_le.mpr hneg)

/-- Criterion for `interior (activeRegion P F)` and `∉ activeRegionHull P F` on a facet `F` of a
3-simplex. -/
theorem facet_activeRegion_criteria {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) (n : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (base : Fin 4 → Fin 4) (hbase_ne : ∀ i, base i ≠ i)
    (horth : ∀ i j, j ≠ i → ⟪v j - v (base i), n i⟫ = 0)
    (hneg : ∀ i, ⟪v i - v (base i), n i⟫ < 0) (i : Fin 4) :
    let P := convexHull ℝ (Set.range v); let F := convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))
    let proj := fun y : EuclideanSpace ℝ (Fin 3) ↦
      y - (⟪y - v (base i), n i⟫ / ⟪n i, n i⟫) • n i
    (∀ y, y ∈ interior P → (∀ j, j ≠ i → ⟪proj y - v (base j), n j⟫ < 0) →
      y ∈ interior (activeRegion P F)) ∧
    (∀ y, (∃ j, j ≠ i ∧ 0 < ⟪proj y - v (base j), n j⟫) → y ∉ activeRegionHull P F) := by
  dsimp only
  let P := convexHull ℝ (Set.range v); let F := convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))
  let proj := fun y : EuclideanSpace ℝ (Fin 3) ↦
    y - (⟪y - v (base i), n i⟫ / ⟪n i, n i⟫) • n i
  have hP : Convex.IsPolytope P :=
    Convex.IsSimplex.isPolytope (isSimplex_of_affineIndependent_fin4 hv)
  obtain ⟨hP_half, -, hn_ne, hproj_eq, hFP_eq⟩ :=
    simplex_halfspace_criteria hv n base hbase_ne horth hneg
  have hF_fac : Convex.IsFacet P F := (isFacet_simplex_iff hv).mpr ⟨i, rfl⟩
  have hproj_orth (y : EuclideanSpace ℝ (Fin 3)) : ⟪proj y - v (base i), n i⟫ = 0 := by
    rw [show proj y - v (base i) = (y - v (base i)) - (⟪y - v (base i), n i⟫ / ⟪n i, n i⟫) • n i
      by dsimp [proj]; abel, inner_sub_left, real_inner_smul_left,
      div_mul_cancel₀ _ (inner_self_ne_zero.mpr (hn_ne i)), sub_self]
  have hproj_cont : Continuous proj := by fun_prop
  refine ⟨fun y hy hpos ↦ ?_, fun y ⟨j, _, hpos⟩ hy ↦ ?_⟩
  · let U := interior P ∩ ⋂ j ∈ ({i}ᶜ : Finset (Fin 4)),
      {x : EuclideanSpace ℝ (Fin 3) | ⟪proj x - v (base j), n j⟫ < 0}
    have hUopen : IsOpen U := isOpen_interior.inter <| isOpen_biInter_finset fun j _ ↦
      isOpen_lt ((hproj_cont.sub continuous_const).inner continuous_const) continuous_const
    refine mem_interior.mpr ⟨U, fun x hx ↦ ?_, hUopen,
      ⟨hy, Set.mem_iInter₂.mpr fun j hj ↦ hpos j (by simpa using hj)⟩⟩
    rw [mem_activeRegion_of_isFacet_iff_projectsTo hP ⟨y, hy⟩ hF_fac]
    refine ⟨hx.1, ?_⟩
    rw [projectsTo_def, hproj_eq i x, hFP_eq i _ (hproj_orth x), hP_half]
    intro j; by_cases hji : j = i
    · subst hji; exact (hproj_orth x).le
    · exact (Set.mem_iInter₂.mp hx.2 j (by simpa using hji)).le
  · rw [mem_activeRegionHull_iff_faceOrthProj, projectsTo_def, hproj_eq i y] at hy
    exact absurd ((hP_half _).mp (hF_fac.isFace.subset hy.1) j) (not_le.mpr hpos)

/-- Canonical complement pair in `Fin 4` of an ordered pair `i < j`. -/
def otherTwo (i j : Fin 4) : Fin 4 × Fin 4 :=
  match i, j with
  | 0, 1 => (2, 3) | 0, 2 => (1, 3) | 0, 3 => (1, 2)
  | 1, 2 => (0, 3) | 1, 3 => (0, 2) | 2, 3 => (0, 1) | _, _ => (0, 1)

/-- Exhaustive covering of `Fin 4` by `{i, j}` and `otherTwo i j` when `i < j`. -/
theorem otherTwo_cov (i j : Fin 4) (hij : i < j) (m : Fin 4) :
    m = i ∨ m = j ∨ m = (otherTwo i j).1 ∨ m = (otherTwo i j).2 := by
  fin_cases i <;> fin_cases j <;> fin_cases m <;> simp_all [otherTwo]

/-- Decidability-free exact evaluation of genericity (`y ∉ bifurcationSet P`) and `normalCount P y`
on a 3-simplex from boolean activity tables `actV, actF, actE`. -/
theorem simplex_generic_and_normalCount
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : AffineIndependent ℝ v)
    (n : Fin 4 → EuclideanSpace ℝ (Fin 3)) (base : Fin 4 → Fin 4) (hbase_ne : ∀ i, base i ≠ i)
    (horth : ∀ i j, j ≠ i → ⟪v j - v (base i), n i⟫ = 0)
    (hneg : ∀ i, ⟪v i - v (base i), n i⟫ < 0)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior (convexHull ℝ (Set.range v)))
    (actV actF : Fin 4 → Bool) (actE : Fin 4 → Fin 4 → Bool)
    (hV : ∀ i, if actV i then ∀ j, j ≠ i → 0 < ⟪v j - v i, y - v i⟫
      else ∃ j, j ≠ i ∧ ⟪v j - v i, y - v i⟫ < 0)
    (hF : ∀ i, if actF i then ∀ j, j ≠ i →
        ⟪(y - (⟪y - v (base i), n i⟫ / ⟪n i, n i⟫) • n i) - v (base j), n j⟫ < 0
      else ∃ j, j ≠ i ∧
        0 < ⟪(y - (⟪y - v (base i), n i⟫ / ⟪n i, n i⟫) • n i) - v (base j), n j⟫)
    (hE : ∀ i j : Fin 4, i < j →
      let k := (otherTwo i j).1; let l := (otherTwo i j).2; let d := v j - v i
      if actE i j then 0 < ⟪y - v i, d⟫ ∧ 0 < ⟪y - v j, -d⟫ ∧
        0 < ⟪d, d⟫ * ⟪v k - v i, y - v i⟫ - ⟪y - v i, d⟫ * ⟪v k - v i, d⟫ ∧
        0 < ⟪d, d⟫ * ⟪v l - v i, y - v i⟫ - ⟪y - v i, d⟫ * ⟪v l - v i, d⟫
      else ⟪y - v i, d⟫ < 0 ∨ ⟪y - v j, -d⟫ < 0 ∨
        ⟪d, d⟫ * ⟪v k - v i, y - v i⟫ - ⟪y - v i, d⟫ * ⟪v k - v i, d⟫ < 0 ∨
        ⟪d, d⟫ * ⟪v l - v i, y - v i⟫ - ⟪y - v i, d⟫ * ⟪v l - v i, d⟫ < 0) :
    let P := convexHull ℝ (Set.range v)
    let isAct : Finset (Fin 4) → Bool := fun I ↦
      if I.card = 1 then decide (∃ i, I = {i} ∧ actV i = true)
      else if I.card = 2 then decide (∃ i j, i < j ∧ I = {i, j} ∧ actE i j = true)
      else decide (∃ i, I = ({i} : Finset (Fin 4))ᶜ ∧ actF i = true)
    y ∈ interior P \ bifurcationSet P ∧
    normalCount P y = (Finset.univ.filter fun I ↦ I.Nonempty ∧ I ≠ Finset.univ ∧ isAct I).card := by
  dsimp only
  let P := convexHull ℝ (Set.range v)
  have hP : Convex.IsPolytope P :=
    Convex.IsSimplex.isPolytope (isSimplex_of_affineIndependent_fin4 hv)
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨v, hv⟩
  let toFace : Finset (Fin 4) → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun I ↦ convexHull ℝ (v '' (I : Set (Fin 4)))
  let isAct : Finset (Fin 4) → Bool := fun I ↦
    if I.card = 1 then decide (∃ i, I = {i} ∧ actV i = true)
    else if I.card = 2 then decide (∃ i j, i < j ∧ I = {i, j} ∧ actE i j = true)
    else decide (∃ i, I = ({i} : Finset (Fin 4))ᶜ ∧ actF i = true)
  have hface_status (I : Finset (Fin 4)) (h1 : I.Nonempty) (h2 : I ≠ Finset.univ) :
      y ∉ frontier (activeRegion P (toFace I)) ∧
        (y ∈ activeRegion P (toFace I) ↔ isAct I = true) := by
    have hprop := (properFaces_simplex_iff hv).mpr ⟨I, h1, h2, rfl⟩
    rcases simplex_properFace_finset_cases h1 h2 with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
    · have hF_eq : toFace {i} = {v i} := by simp [toFace]
      have hcrit := vertex_activeRegion_criteria (v := v) i
      have hact : isAct {i} = actV i := by
        simp only [isAct, Finset.card_singleton, ↓reduceIte]
        cases hbi : actV i <;> simp [Finset.singleton_inj, hbi]
      rw [hF_eq, hact]
      refine status_of_int_or_not_hull hP (by rw [← hF_eq]; exact hprop) ?_
      have hVi := hV i
      cases hbi : actV i
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hVi ⊢; exact hcrit.2 y hVi
      · simp only [hbi, ↓reduceIte] at hVi ⊢; exact hcrit.1 y hy hVi
    · have hF_eq : toFace {i, j} = segment ℝ (v i) (v j) := by
        simp [toFace, Set.image_insert_eq, convexHull_pair]
      have hcrit := edge_activeRegion_criteria hv hij.ne (otherTwo_cov i j hij)
      have hact : isAct {i, j} = actE i j := by
        have hc : ({i, j} : Finset (Fin 4)).card = 2 := Finset.card_pair hij.ne
        simp only [isAct, hc]
        change decide (∃ a b, a < b ∧ ({i, j} : Finset (Fin 4)) = {a, b} ∧ actE a b = true) =
          actE i j
        cases hbij : actE i j
        · simp only [decide_eq_false_iff_not, not_exists, not_and]
          rintro a b hab hpeq hba
          have hmem_i : i ∈ ({a, b} : Finset (Fin 4)) := hpeq ▸ Finset.mem_insert_self i _
          have hmem_j : j ∈ ({a, b} : Finset (Fin 4)) :=
            hpeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_i hmem_j
          rcases hmem_i with rfl | rfl <;> rcases hmem_j with rfl | rfl <;>
            first | omega | (rw [hbij] at hba; contradiction)
        · simp only [decide_eq_true_iff]; exact ⟨i, j, hij, rfl, hbij⟩
      rw [hF_eq, hact]
      refine status_of_int_or_not_hull hP (by rw [← hF_eq]; exact hprop) ?_
      have hEij := hE i j hij; dsimp only at hEij
      cases hbij : actE i j
      · simp only [hbij, Bool.false_eq_true, ↓reduceIte] at hEij ⊢; exact hcrit.2.2 y hEij
      · simp only [hbij, ↓reduceIte] at hEij ⊢
        exact hcrit.2.1 y hy hEij.1 hEij.2.1 hEij.2.2.1 hEij.2.2.2
    · have hF_eq : toFace ({i} : Finset (Fin 4))ᶜ = convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4))) := by
        simp [toFace]
      have hcrit := facet_activeRegion_criteria hv n base hbase_ne horth hneg i
      have hact : isAct ({i} : Finset (Fin 4))ᶜ = actF i := by
        have hc : (({i} : Finset (Fin 4))ᶜ).card = 3 := by
          rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
        simp only [isAct, hc]
        change decide (∃ a, ({i} : Finset (Fin 4))ᶜ = {a}ᶜ ∧ actF a = true) = actF i
        cases hbi : actF i
        · simp only [decide_eq_false_iff_not]; rintro ⟨a, ha, hba⟩
          have hia : i = a := by
            by_contra hne
            have hmem : a ∈ ({i} : Finset (Fin 4))ᶜ :=
              Finset.mem_compl.mpr (by simpa [eq_comm] using hne)
            rw [ha] at hmem; simp at hmem
          subst hia; rw [hbi] at hba; contradiction
        · simp only [decide_eq_true_iff]; exact ⟨i, rfl, hbi⟩
      rw [hF_eq, hact]
      refine status_of_int_or_not_hull hP (by rw [← hF_eq]; exact hprop) ?_
      have hFi := hF i
      cases hbi : actF i
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hFi ⊢; exact hcrit.2 y hFi
      · simp only [hbi, ↓reduceIte] at hFi ⊢; exact hcrit.1 y hy hFi
  have hnbif : y ∉ bifurcationSet P := by
    rw [mem_bifurcationSet_iff]; rintro ⟨F, hF_prop, hfr⟩
    obtain ⟨I, h1, h2, rfl⟩ := (properFaces_simplex_iff hv).mp hF_prop
    exact (hface_status I h1 h2).1 hfr
  refine ⟨⟨hy, hnbif⟩, ?_⟩
  rw [normalCount_eq_ncard_active_properFaces hP ⟨hy, hnbif⟩]
  let S := Finset.univ.filter fun I : Finset (Fin 4) ↦ I.Nonempty ∧ I ≠ Finset.univ ∧ isAct I
  have himg : toFace '' (S : Set (Finset (Fin 4))) =
      {F ∈ properFaces P | y ∈ activeRegion P F} := by
    ext F; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      S, Set.mem_sep_iff]
    rw [properFaces_simplex_iff hv]
    refine ⟨?_, ?_⟩
    · rintro ⟨I, ⟨h1, h2, hact⟩, rfl⟩
      exact ⟨⟨I, h1, h2, rfl⟩, (hface_status I h1 h2).2.mpr hact⟩
    · rintro ⟨⟨I, h1, h2, hEq⟩, hyF⟩
      subst hEq
      exact ⟨I, ⟨h1, h2, (hface_status I h1 h2).2.mp hyF⟩, rfl⟩
  have hinj : Set.InjOn toFace S := fun I₁ _ I₂ _ hEq ↦ Finset.ext fun k ↦ by
    have h1 := s.point_mem_faceSet_iff (K := I₁) (i := k)
    have h2 := s.point_mem_faceSet_iff (K := I₂) (i := k)
    change v k ∈ toFace I₁ ↔ k ∈ I₁ at h1; change v k ∈ toFace I₂ ↔ k ∈ I₂ at h2
    rw [← h1, hEq, h2]
  rw [← himg, hinj.ncard_image, Set.ncard_coe_finset]

end SimplexToolkit

end Papers.arxiv_2406_01773
