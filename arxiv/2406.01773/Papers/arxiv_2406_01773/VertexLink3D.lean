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

public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Papers.arxiv_2406_01773.ActiveRegionsAndBifurcations
public import Papers.arxiv_2406_01773.SphericalDuality

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Three-Dimensional Edges, Dihedral Angles, and Vertex Spherical Triangles

Three-dimensional edge dihedral angles, the vertex spherical link $Tr(V)$ for simple convex
polytopes in $\mathbb{R}^3$, and outer normal triangle duality from Sections 3.2, 4, and 5 of
Nasonov–Panina–Siersma, *Concurrent normals problem for convex polytopes and Euclidean distance
degree* (`arXiv:2406.01773v2`), formalized under standard Lean axioms.

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v2`):
- Sections 3.2 & 5 (dihedral angles): `existsUnique_facets_of_isEdge`, `edgeDihedralAngle`,
  `edgeDihedralAngle_lt_pi_div_two_iff`, `pi_div_two_lt_edgeDihedralAngle_iff`.
- Lines 728–738 & 845–852 (vertex link & outer normal duality):
  `exists_three_facets_of_isSimplePolytope`, `exists_three_edges_of_isSimplePolytope`,
  `vertexSphericalTriangle`, `IsNiceVertex`, `IsSkewVertex`,
  `sphericalDist_vertexSphericalTriangle_eq_angle`,
  `sphericalAngle_vertexSphericalTriangle_eq_edgeDihedralAngle`,
  `outerNormalTriangle`, `polarDual_vertexSphericalTriangle_eq_neg_outerNormalTriangle`,
  `isSkew_outerNormalTriangle_iff_isSkewVertex`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology Real InnerProductGeometry MeasureTheory
open scoped Pointwise RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2406_01773

/-! ### 1. Three-dimensional edges, extreme points, and dihedral angles -/

section EdgesAndDihedralAngles

private lemma dim_vectorSpan_three_of_nonempty_interior'
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hPint : (interior P).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ P) = 3 := by
  have htop : affineSpan ℝ P = ⊤ :=
    top_le_iff.mp ((isOpen_interior.affineSpan_eq_top hPint) ▸ affineSpan_mono ℝ interior_subset)
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin]

private lemma left_mem_extremePoints_segment {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v₁ v₂ : V} (hne : v₁ ≠ v₂) : v₁ ∈ (segment ℝ v₁ v₂).extremePoints ℝ := by
  refine ⟨left_mem_segment ℝ v₁ v₂, fun a ⟨r, s, hr0, hs0, hrs, ha⟩ b ⟨t, u, ht0, hu0, htu, hb⟩
      ⟨p, q, hp0, hq0, hpq, hpqe⟩ ↦ ?_⟩
  have hsum : (p * r + q * t) • v₁ + (p * s + q * u) • v₂ = v₁ := by
    rw [← ha, ← hb] at hpqe; convert hpqe using 1; module
  have hsub : (p * s + q * u) • (v₂ - v₁) = 0 := by
    rw [← sub_eq_zero.mpr hsum, show p * r + q * t = 1 - (p * s + q * u) by nlinarith]; module
  have hc := (smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hne.symm)
  have hs : s = 0 := (mul_eq_zero.mp (by nlinarith)).resolve_left hp0.ne'
  simp [← ha, show r = 1 by linarith, hs]

private lemma extremePoints_segment_of_ne {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v₁ v₂ : V} (hne : v₁ ≠ v₂) : (segment ℝ v₁ v₂).extremePoints ℝ = {v₁, v₂} :=
  Subset.antisymm (by rw [← convexHull_pair (𝕜 := ℝ)]; exact extremePoints_convexHull_subset)
    (Set.insert_subset_iff.mpr ⟨left_mem_extremePoints_segment hne, Set.singleton_subset_iff.mpr
      (segment_symm ℝ v₁ v₂ ▸ left_mem_extremePoints_segment hne.symm)⟩)

/-- Every edge `E` of a convex polytope `P` has exactly two extreme points `v₁ ≠ v₂`, and
`E = segment ℝ v₁ v₂`. -/
theorem isEdge_extremePoints_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {P E : Set V} (hP : Convex.IsPolytope P) (hE : Convex.IsEdge P E) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ E.extremePoints ℝ = {v₁, v₂} ∧
      (E.extremePoints ℝ).ncard = 2 ∧ E = segment ℝ v₁ v₂ := by
  obtain ⟨hEface, ⟨x₀, hx₀E⟩, hEdim⟩ := Convex.isKFace_iff.mp (Convex.isEdge_iff.mp hE)
  have hdim1 : Module.finrank ℝ (vectorSpan ℝ E) = 1 := by rwa [Convex.affineDim_def] at hEdim
  obtain ⟨d₀, hd₀_mem, hd₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show vectorSpan ℝ E ≠ ⊥ from fun h ↦ by rw [h, finrank_bot] at hdim1; omega)
  let d : V := ‖d₀‖⁻¹ • d₀
  have hd_norm : ‖d‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg d₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd₀_ne)]
  have hspan : Submodule.span ℝ {d} = vectorSpan ℝ E := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (singleton_subset_iff.mpr ((vectorSpan ℝ E).smul_mem _ hd₀_mem)))
    (by rw [finrank_span_singleton (fun h ↦ by simp [h] at hd_norm), hdim1])
  have hcoord (x : V) (hx : x ∈ E) : x = x₀ + ⟪x - x₀, d⟫ • d := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ vsub_mem_vectorSpan ℝ hx hx₀E)
    rw [vsub_eq_sub] at hc
    have hce : c = ⟪x - x₀, d⟫ := by
      rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hd_norm, one_pow, mul_one]
    rw [← hce, hc, add_sub_cancel]
  have hcont : ContinuousOn (fun x : V ↦ ⟪x, d⟫) E :=
    (continuous_id.inner continuous_const).continuousOn
  obtain ⟨v₁, hv₁E, hv₁min⟩ := (hEface.isCompact hP.isCompact).exists_isMinOn ⟨x₀, hx₀E⟩ hcont
  obtain ⟨v₂, hv₂E, hv₂max⟩ := (hEface.isCompact hP.isCompact).exists_isMaxOn ⟨x₀, hx₀E⟩ hcont
  have hne12 : v₁ ≠ v₂ := by
    rintro rfl
    have hsub : E ⊆ {v₁} := fun x hx ↦ mem_singleton_iff.mpr <| by
      have h1 : ⟪v₁, d⟫ ≤ ⟪x, d⟫ := hv₁min hx; have h2 : ⟪x, d⟫ ≤ ⟪v₁, d⟫ := hv₂max hx
      rw [hcoord x hx, show ⟪x - x₀, d⟫ = ⟪v₁ - x₀, d⟫ by simp only [inner_sub_left]; linarith,
        ← hcoord v₁ hv₁E]
    have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
    rw [vectorSpan_singleton, finrank_bot] at hle; omega
  have hE_seg : E = segment ℝ v₁ v₂ := by
    refine Subset.antisymm (fun x hxE ↦ ?_) ((hEface.convex hP.convex).segment_subset hv₁E hv₂E)
    have hlt : ⟪v₁, d⟫ < ⟪v₂, d⟫ := lt_of_le_of_ne (hv₁min hv₂E) fun heq ↦ hne12 <| by
      rw [hcoord v₁ hv₁E, show ⟪v₁ - x₀, d⟫ = ⟪v₂ - x₀, d⟫ by simp only [inner_sub_left, heq],
        ← hcoord v₂ hv₂E]
    let t : ℝ := (⟪x, d⟫ - ⟪v₁, d⟫) / (⟪v₂, d⟫ - ⟪v₁, d⟫)
    refine ⟨1 - t, t, sub_nonneg.mpr ((div_le_one (sub_pos.mpr hlt)).mpr
      (sub_le_sub_right (hv₂max hxE) _)),
      div_nonneg (sub_nonneg.mpr (hv₁min hxE)) (sub_pos.mpr hlt).le, sub_add_cancel 1 t, ?_⟩
    have h1 : (1 - t) • v₁ + t • v₂ = x₀ + ((1 - t) * ⟪v₁ - x₀, d⟫ + t * ⟪v₂ - x₀, d⟫) • d := by
      nth_rw 1 [hcoord v₁ hv₁E, hcoord v₂ hv₂E]; module
    have h2 : (1 - t) * ⟪v₁ - x₀, d⟫ + t * ⟪v₂ - x₀, d⟫ = ⟪x - x₀, d⟫ := by
      simp only [inner_sub_left]; dsimp [t]
      have hden : ⟪v₂, d⟫ - ⟪v₁, d⟫ ≠ 0 := (sub_pos.mpr hlt).ne'; field_simp; ring
    rw [h1, h2, ← hcoord x hxE]
  have hext : E.extremePoints ℝ = {v₁, v₂} := hE_seg ▸ extremePoints_segment_of_ne hne12
  exact ⟨v₁, v₂, hne12, hext, by rw [hext, Set.ncard_pair hne12], hE_seg⟩

/-- Every vertex `v` of an edge `E` of a polytope `P` has a unique opposite endpoint `w ≠ v`
with `E = segment ℝ v w` and `w ∈ P.extremePoints ℝ`. -/
theorem existsUnique_otherEndpoint_of_isEdge {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P E : Set V}
    (hP : Convex.IsPolytope P) (hE : Convex.IsEdge P E) {v : V} (hv : v ∈ P.extremePoints ℝ)
    (hvE : v ∈ E) : ∃! w : V, w ≠ v ∧ E = segment ℝ v w ∧ w ∈ P.extremePoints ℝ := by
  obtain ⟨v₁, v₂, hne, hext, -, hseg⟩ := isEdge_extremePoints_two hP hE
  have hv_extE : v ∈ E.extremePoints ℝ := hE.1.extremePoints_eq ▸ ⟨hv, hvE⟩
  rw [hext, Set.mem_insert_iff, Set.mem_singleton_iff] at hv_extE
  have hstep : ∀ w : V, w ≠ v → E = segment ℝ v w →
      ∃! u : V, u ≠ v ∧ E = segment ℝ v u ∧ u ∈ P.extremePoints ℝ := fun w hw hEw ↦ by
    have hwP : w ∈ P.extremePoints ℝ := ((hE.1.extremePoints_eq ▸ (by
      rw [hEw, extremePoints_segment_of_ne hw.symm]; simp : w ∈ E.extremePoints ℝ) :
        w ∈ P.extremePoints ℝ ∩ E)).1
    refine ⟨w, ⟨hw, hEw, hwP⟩, fun w' ⟨hw', hEw', _⟩ ↦ ?_⟩
    have hm : w' ∈ ({v, w} : Set V) := by
      rw [← extremePoints_segment_of_ne hw.symm, ← hEw, hEw',
        extremePoints_segment_of_ne hw'.symm]; simp
    exact (Set.mem_insert_iff.mp hm).resolve_left hw'
  rcases hv_extE with rfl | rfl
  · exact hstep v₂ hne.symm hseg
  · exact hstep v₁ hne (hseg.trans (segment_symm ℝ v₁ v))

/-- **Unique facet pair of a 3D edge**: every edge `E` of a 3D convex polytope `P` with nonempty
interior lies in exactly two distinct facets `F₁, F₂`, with `E = F₁ ∩ F₂`. -/
theorem existsUnique_facets_of_isEdge {P E : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E) :
    ∃ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3)), Convex.IsFacet P F₁ ∧ Convex.IsFacet P F₂ ∧
      F₁ ≠ F₂ ∧ E = F₁ ∩ F₂ ∧
      ∀ F : Set (EuclideanSpace ℝ (Fin 3)), Convex.IsFacet P F → E ⊆ F → F = F₁ ∨ F = F₂ := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hne, hE_eq⟩ := exists_two_facets_of_isEdge hP hPint hE
  obtain ⟨u₁, ⟨hu₁_norm, hu₁_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF₁
  obtain ⟨u₂, ⟨hu₂_norm, hu₂_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF₂
  have hEF₁ : E ⊆ F₁ := hE_eq ▸ Set.inter_subset_left
  have hEF₂ : E ⊆ F₂ := hE_eq ▸ Set.inter_subset_right
  have hsupp₁ := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF₁ hu₁_norm hu₁_mem).1
  have hsupp₂ := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF₂ hu₂_norm hu₂_mem).1
  have hcone := innerNormalCone_of_isEdge hP hPint hE hF₁ hF₂ hne hEF₁ hEF₂
    hu₁_norm hu₁_mem hu₂_norm hu₂_mem
  refine ⟨F₁, F₂, hF₁, hF₂, hne, hE_eq, fun F hF hEF ↦ ?_⟩
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF
  have hsupp := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hu_norm hu_mem).1
  have hnu : -u ∈ innerNormalCone P E := by
    rw [innerNormalCone_def, Set.mem_neg, neg_neg]; exact Convex.normalCone_antitone P hEF hu_mem
  rw [hcone, SetLike.mem_coe, Submodule.mem_span_pair] at hnu
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hnu
  have hu_eq : u = a • u₁ + b • u₂ := by
    change a • (-u₁) + b • (-u₂) = -u at hab; rw [← neg_neg u, ← hab]; module
  rcases eq_or_lt_of_le ha with rfl | ha_pos <;> rcases eq_or_lt_of_le hb with rfl | hb_pos
  · exfalso; simp [zero_smul] at hu_eq; simp [hu_eq] at hu_norm
  · exact Or.inr (by rw [hsupp, hsupp₂, show u = b • u₂ by simpa using hu_eq,
      Convex.supportFaceSet_smul_dir_of_pos P u₂ hb_pos])
  · exact Or.inl (by rw [hsupp, hsupp₁, show u = a • u₁ by simpa using hu_eq,
      Convex.supportFaceSet_smul_dir_of_pos P u₁ ha_pos])
  · exfalso; obtain ⟨z₀, hz₀E⟩ := hE.2.1
    have hFE : F = E := by
      rw [hsupp, hE_eq, hsupp₁, hsupp₂]; ext p
      simp only [Convex.mem_supportFaceSet_iff, Set.mem_inter_iff]
      refine ⟨fun ⟨hpP, hpmax⟩ ↦ ?_, fun ⟨⟨hpP, hp1⟩, ⟨_, hp2⟩⟩ ↦ ⟨hpP, fun y hyP ↦ ?_⟩⟩
      · have hz₀_max := le_antisymm (hpmax z₀ (hE.1.subset hz₀E)) ((hu_mem (hEF hz₀E)).2 p hpP)
        have h1 := (hu₁_mem (hEF₁ hz₀E)).2 p hpP; have h2 := (hu₂_mem (hEF₂ hz₀E)).2 p hpP
        have hsum : a * ⟪p, u₁⟫ + b * ⟪p, u₂⟫ = a * ⟪z₀, u₁⟫ + b * ⟪z₀, u₂⟫ := by
          simpa [hu_eq, inner_add_right, real_inner_smul_right] using hz₀_max.symm
        exact ⟨⟨hpP, fun y hyP ↦ (by nlinarith : ⟪p, u₁⟫ = ⟪z₀, u₁⟫) ▸
            (hu₁_mem (hEF₁ hz₀E)).2 y hyP⟩,
          ⟨hpP, fun y hyP ↦ (by nlinarith : ⟪p, u₂⟫ = ⟪z₀, u₂⟫) ▸
            (hu₂_mem (hEF₂ hz₀E)).2 y hyP⟩⟩
      · rw [hu_eq, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
        exact add_le_add (mul_le_mul_of_nonneg_left (hp1 y hyP) ha_pos.le)
          (mul_le_mul_of_nonneg_left (hp2 y hyP) hb_pos.le)
    have hdimP := dim_vectorSpan_three_of_nonempty_interior' hPint
    have hFdim := hF.finrank_vectorSpan; have hEdim := hE.2.2
    rw [hFE, ← Convex.affineDim_def, hEdim, hdimP] at hFdim; omega

/-- The **interior dihedral angle** $\theta(P, E) \in (0, \pi)$ at an edge $E$ of a 3D convex
polytope $P$ with nonempty interior, equal to `InnerProductGeometry.angle (-u₁) u₂` where
`u₁, u₂` are the outward unit normals of the two facets sharing $E$. -/
noncomputable def edgeDihedralAngle (P E : Set (EuclideanSpace ℝ (Fin 3))) : ℝ := by
  classical
  exact if h : Convex.IsPolytope P ∧ (interior P).Nonempty ∧ Convex.IsEdge P E then
    let hF := existsUnique_facets_of_isEdge h.1 h.2.1 h.2.2
    let u₁ := (h.1.existsUnique_unit_normal_of_isFacet h.2.1
      hF.choose_spec.choose_spec.1).exists.choose
    let u₂ := (h.1.existsUnique_unit_normal_of_isFacet h.2.1
      hF.choose_spec.choose_spec.2.1).exists.choose
    InnerProductGeometry.angle (-u₁) u₂
  else 0

private lemma angle_neg_swap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : V) : InnerProductGeometry.angle (-x) y = InnerProductGeometry.angle (-y) x := by
  rw [InnerProductGeometry.angle_comm (-x) y, ← InnerProductGeometry.angle_neg_neg y (-x), neg_neg]

/-- Specification of `edgeDihedralAngle P E` in terms of any pair of distinct facets `F₁ ≠ F₂`
containing `E` and their outward unit normals `u₁, u₂`. -/
theorem edgeDihedralAngle_def {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁)
    (hEF₂ : E ⊆ F₂) {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) :
    edgeDihedralAngle P E = InnerProductGeometry.angle (-u₁) u₂ := by
  classical
  have hcond : Convex.IsPolytope P ∧ (interior P).Nonempty ∧ Convex.IsEdge P E := ⟨hP, hPint, hE⟩
  dsimp [edgeDihedralAngle]; split_ifs
  let hF := existsUnique_facets_of_isEdge hP hPint hE
  have hGspec := hF.choose_spec.choose_spec
  let ex₁ := hP.existsUnique_unit_normal_of_isFacet hPint hGspec.1
  let ex₂ := hP.existsUnique_unit_normal_of_isFacet hPint hGspec.2.1
  rcases hGspec.2.2.2.2 F₁ hF₁ hEF₁ with h1 | h1 <;>
    rcases hGspec.2.2.2.2 F₂ hF₂ hEF₂ with h2 | h2
  · exact False.elim (hFne (h1.trans h2.symm))
  · rw [ex₁.unique ex₁.exists.choose_spec ⟨hu₁_norm, h1 ▸ hu₁_mem⟩,
      ex₂.unique ex₂.exists.choose_spec ⟨hu₂_norm, h2 ▸ hu₂_mem⟩]
  · rw [ex₁.unique ex₁.exists.choose_spec ⟨hu₂_norm, h2 ▸ hu₂_mem⟩,
      ex₂.unique ex₂.exists.choose_spec ⟨hu₁_norm, h1 ▸ hu₁_mem⟩, angle_neg_swap]
  · exact False.elim (hFne (h1.trans h2.symm))

private lemma edgeDihedralAngle_mem_Ioo {P E : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E) :
    0 < edgeDihedralAngle P E ∧ edgeDihedralAngle P E < π := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hFne, hE_eq, -⟩ := existsUnique_facets_of_isEdge hP hPint hE
  obtain ⟨u₁, ⟨hu₁_norm, hu₁_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF₁
  obtain ⟨u₂, ⟨hu₂_norm, hu₂_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF₂
  have hEF₁ : E ⊆ F₁ := hE_eq ▸ Set.inter_subset_left
  have hEF₂ : E ⊆ F₂ := hE_eq ▸ Set.inter_subset_right
  rw [edgeDihedralAngle_def hP hPint hE hF₁ hF₂ hFne hEF₁ hEF₂ hu₁_norm hu₁_mem hu₂_norm hu₂_mem]
  have hcos : cos (InnerProductGeometry.angle (-u₁) u₂) = ⟪-u₁, u₂⟫ := by
    rw [InnerProductGeometry.cos_angle, norm_neg, hu₁_norm, hu₂_norm, mul_one, div_one]
  refine ⟨lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun h0 ↦ ?_,
    lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) fun hπ ↦ ?_⟩
  · have h1 : ⟪-u₁, u₂⟫ = 1 := by simpa [hcos] using congrArg cos h0.symm
    have hn : ‖-u₁ - u₂‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_neg, hu₁_norm, hu₂_norm, h1]; ring
    have heq' : u₂ = -u₁ := (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))).symm
    have h0m : u₁ ∈ ({0} : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [← Convex.normalCone_inter_neg_eq_singleton_zero hPint hE.1.subset hE.2.1]
      exact ⟨Convex.normalCone_antitone P hEF₁ hu₁_mem,
        by rw [Set.mem_neg, ← heq']; exact Convex.normalCone_antitone P hEF₂ hu₂_mem⟩
    simp [Set.mem_singleton_iff.mp h0m] at hu₁_norm
  · have h1 : ⟪-u₁, u₂⟫ = -1 := by simpa [hcos] using congrArg cos hπ
    have hn : ‖-u₁ + u₂‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, norm_neg, hu₁_norm, hu₂_norm, h1]; ring
    have heq' : u₁ = u₂ := by
      rw [← sub_eq_zero, show u₁ - u₂ = -(-u₁ + u₂) by abel,
        norm_eq_zero.mp (sq_eq_zero_iff.mp hn), neg_zero]
    have s1 := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF₁ hu₁_norm hu₁_mem).1
    have s2 := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF₂ hu₂_norm hu₂_mem).1
    exact hFne (s1.trans (heq' ▸ s2.symm))

/-- The interior dihedral angle of a 3D polytope edge is strictly positive. -/
theorem edgeDihedralAngle_pos {P E : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E) :
    0 < edgeDihedralAngle P E := (edgeDihedralAngle_mem_Ioo hP hPint hE).1

/-- The interior dihedral angle of a 3D polytope edge is strictly less than $\pi$. -/
theorem edgeDihedralAngle_lt_pi {P E : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E) :
    edgeDihedralAngle P E < π := (edgeDihedralAngle_mem_Ioo hP hPint hE).2

private lemma edgeDihedralAngle_right_iff_aux {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁)
    (hEF₂ : E ⊆ F₂) {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁n : ‖u₁‖ = 1)
    (hu₁m : u₁ ∈ Convex.normalCone P F₁) (hu₂n : ‖u₂‖ = 1)
    (hu₂m : u₂ ∈ Convex.normalCone P F₂) :
    (edgeDihedralAngle P E < π / 2 ↔ ⟪u₁, u₂⟫ < 0) ∧
      (π / 2 < edgeDihedralAngle P E ↔ 0 < ⟪u₁, u₂⟫) := by
  rw [edgeDihedralAngle_def hP hPint hE hF₁ hF₂ hFne hEF₁ hEF₂ hu₁n hu₁m hu₂n hu₂m]
  let X₁ : S2 := ⟨-u₁, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, hu₁n])⟩
  let X₂ : S2 := ⟨u₂, mem_sphere_zero_iff_norm.mpr hu₂n⟩
  exact ⟨by simpa [X₁, X₂, sphericalDist_def, inner_neg_left] using
      sphericalDist_lt_pi_div_two_iff (X := X₁) (Y := X₂),
    by simpa [X₁, X₂, sphericalDist_def, inner_neg_left] using
      pi_div_two_lt_sphericalDist_iff (X := X₁) (Y := X₂)⟩

/-- An edge dihedral angle is acute iff the outward unit facet normals have negative inner
product. -/
theorem edgeDihedralAngle_lt_pi_div_two_iff {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁)
    (hEF₂ : E ⊆ F₂) {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) :
    edgeDihedralAngle P E < π / 2 ↔ ⟪u₁, u₂⟫ < 0 :=
  (edgeDihedralAngle_right_iff_aux hP hPint hE hF₁ hF₂ hFne hEF₁ hEF₂
    hu₁_norm hu₁_mem hu₂_norm hu₂_mem).1

/-- An edge dihedral angle is obtuse iff the outward unit facet normals have positive inner
product. -/
theorem pi_div_two_lt_edgeDihedralAngle_iff {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁)
    (hEF₂ : E ⊆ F₂) {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) :
    π / 2 < edgeDihedralAngle P E ↔ 0 < ⟪u₁, u₂⟫ :=
  (edgeDihedralAngle_right_iff_aux hP hPint hE hF₁ hF₂ hFne hEF₁ hEF₂
    hu₁_norm hu₁_mem hu₂_norm hu₂_mem).2

end EdgesAndDihedralAngles

/-! ### 2. Simple polytope vertex structure, spherical link `Tr(V)`, and angle duality -/

section SimplePolytopeVertexLink

/-- Every vertex `v` of a simple 3D convex polytope `P` with nonempty interior lies in exactly
three distinct facets `F₀, F₁, F₂` of `P`. -/
theorem exists_three_facets_of_isSimplePolytope
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ) :
    {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F ∧ v ∈ F}.ncard = 3 ∧
      ∃ F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3)), F₀ ≠ F₁ ∧ F₁ ≠ F₂ ∧ F₂ ≠ F₀ ∧
        {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F ∧ v ∈ F} = {F₀, F₁, F₂} := by
  have hcard : {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F ∧ v ∈ F}.ncard = 3 :=
    ((Convex.isSimplePolytope_iff.mp hP).2 v hv).trans
      (dim_vectorSpan_three_of_nonempty_interior' hPint)
  have hfin : {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F ∧ v ∈ F}.Finite :=
    hP.isPolytope.finite_facets.subset fun _ h ↦ h.1
  have hfc := hcard
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset, Finset.card_eq_three] at hfc
  obtain ⟨F₀, F₁, F₂, h01, h02, h12, hEq⟩ := hfc
  exact ⟨hcard, F₀, F₁, F₂, h01, h12, h02.symm, by rw [← hfin.coe_toFinset, hEq]; ext F; simp⟩

/-- Every vertex `v` on a facet `F` of a 3D convex polytope `P` with nonempty interior lies on at
least two distinct edges of `P` contained in `F`. -/
theorem exists_two_edges_in_facet_of_mem_extremePoints
    {P F : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : Convex.IsFacet P F)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ) (hvF : v ∈ F) :
    ∃ E₁ E₂ : Set (EuclideanSpace ℝ (Fin 3)), Convex.IsEdge P E₁ ∧ Convex.IsEdge P E₂ ∧
      E₁ ≠ E₂ ∧ E₁ ⊆ F ∧ E₂ ⊆ F ∧ v ∈ E₁ ∧ v ∈ E₂ := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := vectorSpan ℝ F
  have hdimW : Module.finrank ℝ W = 2 := by
    have h1 := hF.finrank_vectorSpan; rw [dim_vectorSpan_three_of_nonempty_interior' hPint] at h1
    change Module.finrank ℝ W + 1 = 3 at h1; omega
  let φ : W →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun w ↦ v + w.1, linear := W.subtype,
      map_vadd' := fun p w ↦ by simp [vadd_eq_add]; abel }
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ Subtype.ext (add_left_cancel hxy)
  let Q : Set W := φ ⁻¹' F
  have hφQ : φ '' Q = F := by
    ext x; refine ⟨fun ⟨_, hw, hwx⟩ ↦ hwx ▸ hw, fun hxF ↦
      ⟨⟨x - v, vsub_mem_vectorSpan ℝ hxF hvF⟩, by simpa [Q, φ] using hxF, by simp [φ]⟩⟩
  have hFpoly : Convex.IsPolytope F := hP.of_isFace hF.isFace
  have hQpoly : Convex.IsPolytope Q := by
    refine ⟨(hFpoly.extremePoints_finite.preimage hφ_inj.injOn).toFinset, hφ_inj.image_injective ?_⟩
    rw [hφQ, φ.image_convexHull, Set.Finite.coe_toFinset, Set.image_preimage_eq_iff.mpr
      (extremePoints_subset.trans (hφQ ▸ Set.image_subset_range _ _)),
      ← hFpoly.convexHull_extremePoints]
  have hmap_vspan (S : Set W) : vectorSpan ℝ (φ '' S) = (vectorSpan ℝ S).map W.subtype := by
    rw [← direction_affineSpan, ← direction_affineSpan, ← AffineSubspace.map_span,
      AffineSubspace.map_direction]
  have hvspan_Q : vectorSpan ℝ Q = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [← Submodule.finrank_map_subtype_eq W (vectorSpan ℝ Q), ← hmap_vspan Q, hφQ]
  have h0Q : (0 : W) ∈ Q := by simpa [Q, φ] using hvF
  have hQaff : affineSpan ℝ Q = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, subset_affineSpan ℝ Q h0Q⟩).mp
      (by rw [direction_affineSpan, hvspan_Q])
  have hQint : (interior Q).Nonempty := by
    obtain ⟨q₀, hq₀⟩ := Set.Nonempty.intrinsicInterior hQpoly.convex ⟨0, h0Q⟩
    rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hq₀
    exact ⟨q₀, mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset hq₀.2 fun y hy ↦ hy (hQaff ▸ AffineSubspace.mem_top ℝ W y))⟩
  have h0_ext : (0 : W) ∈ Q.extremePoints ℝ := ⟨h0Q, fun x hx y hy ⟨a, b, ha, hb, hab, hc⟩ ↦ by
    have hv_extF : v ∈ F.extremePoints ℝ := hF.isFace.extremePoints_eq ▸ ⟨hv, hvF⟩
    have hv0 : a • x.1 + b • y.1 = 0 := congrArg Subtype.val hc
    have hcF : a • φ x + b • φ y = v := by
      calc a • (v + x.1) + b • (v + y.1) = (a + b) • v + (a • x.1 + b • y.1) := by module
        _ = v := by rw [hab, one_smul, hv0, add_zero]
    exact hφ_inj ((hv_extF.2 hx hy ⟨a, b, ha, hb, hab, hcF⟩).trans (by simp [φ]))⟩
  obtain ⟨u, c, hu_spec, hQ_inter⟩ := hQpoly.eq_iInter_facet_halfspace hQint
  have hex_next (S : Set {G : Set W // Convex.IsFacet Q G}) (hS : ∀ G ∈ S, (0 : W) ∈ G.1)
      {w : W} (hw0 : w ≠ 0) (hw_orth : ∀ G ∈ S, ⟪w, u G⟫ = 0) : ∃ G ∉ S, (0 : W) ∈ G.1 := by
    by_contra hnone; push Not at hnone
    have hlt (G : {G : Set W // Convex.IsFacet Q G}) (hGS : G ∉ S) : 0 < c G := by
      have h0le : ⟪(0 : W), u G⟫ ≤ c G := by
        have h0' := h0Q; rw [hQ_inter, Set.mem_iInter] at h0'; exact h0' G
      rw [inner_zero_left] at h0le
      refine lt_of_le_of_ne h0le fun heq ↦ hnone G hGS ?_
      rw [(hu_spec G).2.2.1, Convex.mem_supportFaceSet_iff]
      exact ⟨h0Q, fun y hy ↦ by
        rw [inner_zero_left, heq]; exact (hQ_inter ▸ hy |> Set.mem_iInter.mp) G⟩
    have hfin : ((Subtype.val : {G : Set W // Convex.IsFacet Q G} → Set W) ⁻¹'
        {F | Convex.IsFacet Q F}).Finite :=
      hQpoly.finite_facets.preimage Subtype.coe_injective.injOn
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ G ∈ (Subtype.val : {G : Set W // Convex.IsFacet Q G} →
        Set W) ⁻¹' {F | Convex.IsFacet Q F}, |t| * ‖w‖ ≤ c G ∨ G ∈ S := by
      refine (Filter.eventually_all_finite hfin).mpr fun G _ ↦ ?_
      by_cases hGS : G ∈ S
      · exact Filter.Eventually.of_forall fun _ ↦ Or.inr hGS
      · filter_upwards [(continuous_abs.mul continuous_const).continuousAt.eventually_lt
          continuousAt_const (by simpa using hlt G hGS)] with t ht using Or.inl ht.le
    obtain ⟨t, ht_pos, ht_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (hev.filter_mono nhdsWithin_le_nhds)).exists
    have ht0 : 0 < t := mem_Ioi.mp ht_pos
    have hmem : ∀ r : ℝ, |r| = t → r • w ∈ Q := fun r hr ↦ by
      rw [hQ_inter, Set.mem_iInter]; intro G
      rcases ht_mem G G.2 with hle | hGS
      · calc ⟪r • w, u G⟫ ≤ ‖r • w‖ * ‖u G‖ := real_inner_le_norm _ _
          _ = |r| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, (hu_spec G).1, mul_one]
          _ ≤ c G := hr ▸ (abs_of_pos ht0 ▸ hle)
      · have hcG : c G = 0 := by
          simpa [inner_zero_left] using ((hu_spec G).2.2.2 0 (hS G hGS)).symm
        have hsm : ⟪r • w, u G⟫ = r * ⟪w, u G⟫ := real_inner_smul_left w (u G) r
        change ⟪r • w, u G⟫ ≤ c G; rw [hsm, hw_orth G hGS, mul_zero, hcG]
    have h1 := hmem t (abs_of_pos ht0); have h2 := hmem (-t) (by rw [abs_neg, abs_of_pos ht0])
    have heq0 := h0_ext.2 h1 h2 ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    exact hw0 ((smul_eq_zero.mp heq0).resolve_left ht0.ne')
  obtain ⟨w₀, -, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show (⊤ : Submodule ℝ W) ≠ ⊥
    from fun hbot ↦ by
      have := congrArg (fun M : Submodule ℝ W ↦ Module.finrank ℝ M) hbot
      rw [finrank_top, hdimW, finrank_bot] at this; omega)
  obtain ⟨G₁, -, h0G₁⟩ := hex_next ∅ (by simp) hw₀_ne (by simp)
  have hbot_ne : (Submodule.span ℝ {u G₁})ᗮ ≠ ⊥ := fun h ↦ by
    have hcomp := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u G₁})
    have hu1_ne : u G₁ ≠ 0 := fun h0 ↦ by have := (hu_spec G₁).1; simp [h0] at this
    rw [finrank_span_singleton hu1_ne, hdimW, h, finrank_bot] at hcomp; omega
  obtain ⟨w₁, hw₁_orth, hw₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot_ne
  obtain ⟨G₂, hG₂ne, h0G₂⟩ := hex_next {G₁} (by simp [h0G₁]) hw₁_ne fun G hG ↦ by
    rw [Set.mem_singleton_iff.mp hG, real_inner_comm]
    exact (Submodule.mem_orthogonal _ w₁).mp hw₁_orth _
      (Submodule.subset_span (Set.mem_singleton _))
  have mk_edge : ∀ G : {G : Set W // Convex.IsFacet Q G}, (0 : W) ∈ G.1 →
      Convex.IsEdge P (φ '' G.1) ∧ (φ '' G.1) ⊆ F ∧ v ∈ φ '' G.1 := fun G h0G ↦ by
    have hGextr := (hQpoly.isFace_iff_convex_and_isExtreme.mp G.2.isFace).2
    have hEextr : IsExtreme ℝ F (φ '' G.1) := ⟨hφQ ▸ Set.image_mono hGextr.subset,
      fun x hxF y hyF z hzG ⟨a, b, ha, hb, hab, hc⟩ ↦ by
        rw [← hφQ] at hxF hyF
        obtain ⟨x₀, hxQ, rfl⟩ := hxF; obtain ⟨y₀, hyQ, rfl⟩ := hyF
        obtain ⟨z₀, hzG₀, rfl⟩ := hzG
        have hcv : a • x₀.1 + b • y₀.1 = z₀.1 := add_left_cancel <| by
          calc v + (a • x₀.1 + b • y₀.1) = (a + b) • v + (a • x₀.1 + b • y₀.1) := by
                rw [hab, one_smul]
            _ = a • (v + x₀.1) + b • (v + y₀.1) := by module
            _ = v + z₀.1 := hc
        exact ⟨x₀, hGextr.left_mem_of_mem_openSegment hxQ hyQ hzG₀
          ⟨a, b, ha, hb, hab, Subtype.ext hcv⟩, rfl⟩⟩
    have hEP := Convex.IsFace.trans hP hF.isFace (hFpoly.isFace_iff_convex_and_isExtreme.mpr
      ⟨(G.2.isFace.convex hQpoly.convex).affine_image φ, hEextr⟩)
    have hdimG : Module.finrank ℝ (vectorSpan ℝ G.1) = 1 := by
      have h1 := G.2.finrank_vectorSpan
      have h2 : Module.finrank ℝ (vectorSpan ℝ Q) = 2 := by rw [hvspan_Q, finrank_top, hdimW]
      omega
    have hv_mem : v ∈ φ '' G.1 := ⟨0, h0G, by simp [φ]⟩
    refine ⟨Convex.isEdge_iff.mpr (Convex.isKFace_iff.mpr ⟨hEP, ⟨v, hv_mem⟩, by
      rw [Convex.affineDim_def, hmap_vspan, Submodule.finrank_map_subtype_eq, hdimG]⟩),
      hφQ ▸ Set.image_mono G.2.isFace.subset, hv_mem⟩
  obtain ⟨hE₁, hE₁F, hvE₁⟩ := mk_edge G₁ h0G₁; obtain ⟨hE₂, hE₂F, hvE₂⟩ := mk_edge G₂ h0G₂
  exact ⟨φ '' G₁.1, φ '' G₂.1, hE₁, hE₂,
    fun h ↦ hG₂ne (Subtype.ext (hφ_inj.image_injective h).symm), hE₁F, hE₂F, hvE₁, hvE₂⟩

/-- **Three-edge structure at a simple 3D vertex**: given the three distinct facets `F₀, F₁, F₂`
containing a vertex `v` of a simple 3D polytope `P`, the edges of `P` incident to `v` are
precisely the three pairwise intersections `F₁ ∩ F₂`, `F₂ ∩ F₀`, and `F₀ ∩ F₁`. -/
theorem exists_three_edges_of_isSimplePolytope
    {P F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ P.extremePoints ℝ) (h01 : F₀ ≠ F₁) (h12 : F₁ ≠ F₂) (h20 : F₂ ≠ F₀)
    (hfacets : {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F ∧ v ∈ F} =
      {F₀, F₁, F₂}) :
    let e₀ := F₁ ∩ F₂; let e₁ := F₂ ∩ F₀; let e₂ := F₀ ∩ F₁
    (Convex.IsEdge P e₀ ∧ v ∈ e₀) ∧ (Convex.IsEdge P e₁ ∧ v ∈ e₁) ∧
      (Convex.IsEdge P e₂ ∧ v ∈ e₂) ∧ e₀ ≠ e₁ ∧ e₁ ≠ e₂ ∧ e₂ ≠ e₀ ∧
      {E : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsEdge P E ∧ v ∈ E} = {e₀, e₁, e₂} ∧
      {E : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsEdge P E ∧ v ∈ E}.ncard = 3 := by
  have hmf : ∀ F, F ∈ ({F₀, F₁, F₂} : Set (Set (EuclideanSpace ℝ (Fin 3)))) ↔
      Convex.IsFacet P F ∧ v ∈ F := fun F ↦ by rw [← hfacets]; rfl
  obtain ⟨hF₀, hvF₀⟩ := (hmf F₀).mp (by simp); obtain ⟨hF₁, hvF₁⟩ := (hmf F₁).mp (by simp)
  obtain ⟨hF₂, hvF₂⟩ := (hmf F₂).mp (by simp)
  have hep : ∀ {E F : Set (EuclideanSpace ℝ (Fin 3))}, Convex.IsEdge P E → v ∈ E →
      Convex.IsFacet P F → E ⊆ F → ∃ G ∈ ({F₀, F₁, F₂} : Set _), G ≠ F ∧ E = F ∩ G := by
    intro E F hE hvE hF hEF
    obtain ⟨G₁, G₂, hG₁, hG₂, hGne, hE_eq, huniq⟩ :=
      existsUnique_facets_of_isEdge hP.isPolytope hPint hE
    rcases huniq F hF hEF with rfl | rfl
    · exact ⟨G₂, (hmf G₂).mpr ⟨hG₂, (hE_eq.subset hvE).2⟩, hGne.symm, hE_eq⟩
    · exact ⟨G₁, (hmf G₁).mpr ⟨hG₁, (hE_eq.subset hvE).1⟩, hGne, hE_eq.trans (Set.inter_comm _ _)⟩
  have hpf : ∀ {A B C : Set (EuclideanSpace ℝ (Fin 3))}, Convex.IsFacet P A → v ∈ A → A ≠ B →
      B ≠ C → C ≠ A → ({F₀, F₁, F₂} : Set _) = {A, B, C} →
      (Convex.IsEdge P (A ∩ B) ∧ v ∈ A ∩ B) ∧ (Convex.IsEdge P (A ∩ C) ∧ v ∈ A ∩ C) := by
    intro A B C hA hvA hAB hBC hCA hset
    obtain ⟨E₁, E₂, hE₁, hE₂, hEne, hE₁F, hE₂F, hvE₁, hvE₂⟩ :=
      exists_two_edges_in_facet_of_mem_extremePoints hP.isPolytope hPint hA hv hvA
    obtain ⟨G₁, hG₁m, hG₁ne, hE₁eq⟩ := hep hE₁ hvE₁ hA hE₁F
    obtain ⟨G₂, hG₂m, hG₂ne, hE₂eq⟩ := hep hE₂ hvE₂ hA hE₂F
    rw [hset] at hG₁m hG₂m
    rcases hG₁m with rfl | rfl | rfl <;> rcases hG₂m with rfl | rfl | rfl <;>
      first | exact False.elim (hG₁ne rfl) | exact False.elim (hG₂ne rfl) |
        exact False.elim (hEne (hE₁eq.trans hE₂eq.symm)) |
        exact ⟨⟨hE₁eq ▸ hE₁, hE₁eq ▸ hvE₁⟩, ⟨hE₂eq ▸ hE₂, hE₂eq ▸ hvE₂⟩⟩ |
        exact ⟨⟨hE₂eq ▸ hE₂, hE₂eq ▸ hvE₂⟩, ⟨hE₁eq ▸ hE₁, hE₁eq ▸ hvE₁⟩⟩
  have hp₀ := hpf hF₀ hvF₀ h01 h12 h20 rfl
  have hp₁ := hpf hF₁ hvF₁ h12 h20 h01 (by ext; simp; tauto)
  have he₂ := hp₀.1; have he₀ := hp₁.1
  have he₁ : Convex.IsEdge P (F₂ ∩ F₀) ∧ v ∈ F₂ ∩ F₀ := by simpa only [Set.inter_comm] using hp₀.2
  have hne_i : ∀ {A B C : Set (EuclideanSpace ℝ (Fin 3))}, Convex.IsFacet P A → Convex.IsFacet P B →
      Convex.IsFacet P C → A ≠ B → B ≠ C → C ≠ A → Convex.IsEdge P (B ∩ C) → B ∩ C ≠ C ∩ A := by
    intro A B C hA hB hC hAB hBC hCA hE heq
    obtain ⟨_, _, _, _, _, -, huniq⟩ := existsUnique_facets_of_isEdge hP.isPolytope hPint hE
    rcases huniq B hB Set.inter_subset_left with h1 | h1 <;>
      rcases huniq C hC Set.inter_subset_right with h2 | h2 <;>
      rcases huniq A hA (heq ▸ Set.inter_subset_right) with h0 | h0 <;>
      first | exact hAB (h0.trans h1.symm) | exact hBC (h1.trans h2.symm) |
        exact hCA (h2.trans h0.symm)
  have hne01 := hne_i hF₀ hF₁ hF₂ h01 h12 h20 he₀.1
  have hne12 := hne_i hF₁ hF₂ hF₀ h12 h20 h01 he₁.1
  have hne20 := hne_i hF₂ hF₀ hF₁ h20 h01 h12 he₂.1
  have hset_eq : {E : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsEdge P E ∧ v ∈ E} =
      {F₁ ∩ F₂, F₂ ∩ F₀, F₀ ∩ F₁} := by
    ext E; refine ⟨fun ⟨hE, hvE⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨G₁, G₂, hG₁, hG₂, hGne, hE_eq, -⟩ :=
        existsUnique_facets_of_isEdge hP.isPolytope hPint hE
      have hG₁m := (hmf G₁).mpr ⟨hG₁, (hE_eq.subset hvE).1⟩
      have hG₂m := (hmf G₂).mpr ⟨hG₂, (hE_eq.subset hvE).2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hG₁m hG₂m
      rcases hG₁m with rfl | rfl | rfl <;> rcases hG₂m with rfl | rfl | rfl <;>
        first | exact False.elim (hGne rfl) | exact Or.inl hE_eq |
          exact Or.inl (hE_eq.trans (Set.inter_comm _ _)) | exact Or.inr (Or.inl hE_eq) |
          exact Or.inr (Or.inl (hE_eq.trans (Set.inter_comm _ _))) | exact Or.inr (Or.inr hE_eq) |
          exact Or.inr (Or.inr (hE_eq.trans (Set.inter_comm _ _)))
    · rcases h with rfl | rfl | rfl <;> first | exact he₀ | exact he₁ | exact he₂
  exact ⟨he₀, he₁, he₂, hne01, hne12, hne20, hset_eq, by
    rw [hset_eq, Set.ncard_insert_of_notMem (by simp [hne01, hne20.symm]), Set.ncard_pair hne12]⟩

private lemma facet_mem_pair_of_edge_eq_inter
    {P A B F : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P (A ∩ B))
    (hA : Convex.IsFacet P A) (hB : Convex.IsFacet P B) (hAB : A ≠ B)
    (hF : Convex.IsFacet P F) (hsub : A ∩ B ⊆ F) : F = A ∨ F = B := by
  obtain ⟨G₁, G₂, -, -, -, -, huniq⟩ := existsUnique_facets_of_isEdge hP hPint hE
  rcases huniq A hA Set.inter_subset_left with rfl | rfl <;>
    rcases huniq B hB Set.inter_subset_right with rfl | rfl
  · exact False.elim (hAB rfl)
  · exact huniq F hF hsub
  · exact (huniq F hF hsub).symm
  · exact False.elim (hAB rfl)

/-- Matching facet triple for any ordered triple of distinct edges `(e₀, e₁, e₂)` incident to a
vertex `v` of a simple 3D polytope `P`: there exist unique distinct facets `(F₀, F₁, F₂)` at `v`
with `e₀ = F₁ ∩ F₂`, `e₁ = F₂ ∩ F₀`, and `e₂ = F₀ ∩ F₁`. -/
theorem exists_facets_of_three_edges_of_isSimplePolytope
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ P.extremePoints ℝ) {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀) (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁)
    (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂) (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) :
    ∃! t : Set (EuclideanSpace ℝ (Fin 3)) × Set (EuclideanSpace ℝ (Fin 3)) ×
        Set (EuclideanSpace ℝ (Fin 3)),
      let (F₀, F₁, F₂) := t
      Convex.IsFacet P F₀ ∧ Convex.IsFacet P F₁ ∧ Convex.IsFacet P F₂ ∧
      F₀ ≠ F₁ ∧ F₁ ≠ F₂ ∧ F₂ ≠ F₀ ∧ v ∈ F₀ ∧ v ∈ F₁ ∧ v ∈ F₂ ∧
      e₀ = F₁ ∩ F₂ ∧ e₁ = F₂ ∩ F₀ ∧ e₂ = F₀ ∩ F₁ ∧
      {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F ∧ v ∈ F} = {F₀, F₁, F₂} := by
  obtain ⟨-, G₀, G₁, G₂, g01, g12, g20, hfacets⟩ :=
    exists_three_facets_of_isSimplePolytope hP hPint hv
  obtain ⟨-, -, -, -, -, -, hedges, -⟩ :=
    exists_three_edges_of_isSimplePolytope hP hPint hv g01 g12 g20 hfacets
  have hmf : ∀ F, F ∈ ({G₀, G₁, G₂} : Set _) ↔ Convex.IsFacet P F ∧ v ∈ F := fun F ↦ by
    rw [← hfacets]; rfl
  obtain ⟨hG₀, hvG₀⟩ := (hmf G₀).mp (by simp); obtain ⟨hG₁, hvG₁⟩ := (hmf G₁).mp (by simp)
  obtain ⟨hG₂, hvG₂⟩ := (hmf G₂).mp (by simp)
  have hme : ∀ E, Convex.IsEdge P E ∧ v ∈ E → E = G₁ ∩ G₂ ∨ E = G₂ ∩ G₀ ∨ E = G₀ ∩ G₁ :=
    fun E hE ↦ by have h : E ∈ ({G₁ ∩ G₂, G₂ ∩ G₀, G₀ ∩ G₁} : Set _) := hedges ▸ hE; simpa using h
  have hfeq : ∀ {A B C F' E₁ E₂ : Set (EuclideanSpace ℝ (Fin 3))}, Convex.IsFacet P A →
      Convex.IsFacet P B → Convex.IsFacet P C → A ≠ B → B ≠ C → C ≠ A → Convex.IsFacet P F' →
      Convex.IsEdge P E₁ → Convex.IsEdge P E₂ → E₁ = C ∩ A → E₂ = A ∩ B → E₁ ⊆ F' → E₂ ⊆ F' →
      F' = A := by
    intro A B C F' E₁ E₂ hA hB hC hAB hBC hCA hF' hE₁ hE₂ h1 h2 hs1 hs2
    rw [h1] at hE₁ hs1; rw [h2] at hE₂ hs2
    rcases facet_mem_pair_of_edge_eq_inter hP.isPolytope hPint hE₁ hC hA hCA hF' hs1 with h | h <;>
      rcases facet_mem_pair_of_edge_eq_inter hP.isPolytope hPint hE₂ hA hB hAB hF' hs2 with
        k | k <;>
      first | exact h | exact k | exact False.elim (hBC (k.symm.trans h))
  let Good (A B C : Set (EuclideanSpace ℝ (Fin 3))) : Prop := Convex.IsFacet P A ∧
    Convex.IsFacet P B ∧ Convex.IsFacet P C ∧ A ≠ B ∧ B ≠ C ∧ C ≠ A ∧ v ∈ A ∧ v ∈ B ∧ v ∈ C ∧
    e₀ = B ∩ C ∧ e₁ = C ∩ A ∧ e₂ = A ∩ B ∧
    {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F ∧ v ∈ F} = {A, B, C}
  have hmk : ∀ {A B C}, Convex.IsFacet P A → Convex.IsFacet P B → Convex.IsFacet P C → A ≠ B →
      B ≠ C → C ≠ A → v ∈ A → v ∈ B → v ∈ C → e₀ = B ∩ C → e₁ = C ∩ A → e₂ = A ∩ B →
      ({A, B, C} : Set _) ⊆ {F | Convex.IsFacet P F ∧ v ∈ F} → ∃ F₀ F₁ F₂, Good F₀ F₁ F₂ := by
    intro A B C hA hB hC hAB hBC hCA hvA hvB hvC he0 he1 he2 hsub
    refine ⟨A, B, C, hA, hB, hC, hAB, hBC, hCA, hvA, hvB, hvC, he0, he1, he2,
      (Set.eq_of_subset_of_ncard_le hsub ?_ (show {F : Set (EuclideanSpace ℝ (Fin 3)) |
        Convex.IsFacet P F ∧ v ∈ F}.Finite from
        hP.isPolytope.finite_facets.subset fun _ h ↦ h.1)).symm⟩
    rw [((Convex.isSimplePolytope_iff.mp hP).2 v hv).trans
      (dim_vectorSpan_three_of_nonempty_interior' hPint),
      Set.ncard_insert_of_notMem (by simp [hAB, hCA.symm]), Set.ncard_pair hBC]
  have hsolve : ∀ {A B C}, Convex.IsFacet P A → Convex.IsFacet P B → Convex.IsFacet P C → A ≠ B →
      B ≠ C → C ≠ A → v ∈ A → v ∈ B → v ∈ C →
      ({A, B, C} : Set _) ⊆ {F | Convex.IsFacet P F ∧ v ∈ F} → e₀ = B ∩ C →
      (e₁ = C ∩ A ∧ e₂ = A ∩ B) ∨ (e₁ = A ∩ B ∧ e₂ = C ∩ A) → ∃ F₀ F₁ F₂, Good F₀ F₁ F₂ := by
    rintro A B C hA hB hC hAB hBC hCA hvA hvB hvC hsub h0 (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hmk hA hB hC hAB hBC hCA hvA hvB hvC h0 h1 h2 hsub
    · exact hmk hA hC hB hCA.symm hBC.symm hAB.symm hvA hvC hvB (h0.trans (Set.inter_comm _ _))
        (h1.trans (Set.inter_comm _ _)) (h2.trans (Set.inter_comm _ _))
        fun F hF ↦ hsub <| by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF ⊢; tauto
  have hpo : ∀ {X Y Z : Set (EuclideanSpace ℝ (Fin 3))}, e₀ = X → (e₁ = X ∨ e₁ = Y ∨ e₁ = Z) →
      (e₂ = X ∨ e₂ = Y ∨ e₂ = Z) → (e₁ = Y ∧ e₂ = Z) ∨ (e₁ = Z ∧ e₂ = Y) := by
    rintro X Y Z h0 (h1 | h1 | h1) (h2 | h2 | h2)
    all_goals first | exact False.elim (h01 (h0.trans h1.symm)) |
      exact False.elim (h20 (h2.trans h0.symm)) | exact False.elim (h12 (h1.trans h2.symm)) |
      exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
  have hGsub : ({G₀, G₁, G₂} : Set _) ⊆ {F | Convex.IsFacet P F ∧ v ∈ F} := by
    rintro F (rfl | rfl | rfl) <;> [exact ⟨hG₀, hvG₀⟩; exact ⟨hG₁, hvG₁⟩; exact ⟨hG₂, hvG₂⟩]
  have hex : ∃ F₀ F₁ F₂, Good F₀ F₁ F₂ := by
    rcases hme e₀ he₀ with h0 | h0 | h0
    · exact hsolve hG₀ hG₁ hG₂ g01 g12 g20 hvG₀ hvG₁ hvG₂ hGsub
        h0 (hpo h0 (hme e₁ he₁) (hme e₂ he₂))
    · exact hsolve hG₁ hG₂ hG₀ g12 g20 g01 hvG₁ hvG₂ hvG₀
        (fun F hF ↦ hGsub (by rcases hF with rfl | rfl | rfl <;> simp))
        h0 (hpo h0 (by rcases hme e₁ he₁ with h | h | h <;> tauto)
          (by rcases hme e₂ he₂ with h | h | h <;> tauto))
    · exact hsolve hG₂ hG₀ hG₁ g20 g01 g12 hvG₂ hvG₀ hvG₁
        (fun F hF ↦ hGsub (by rcases hF with rfl | rfl | rfl <;> simp))
        h0 (hpo h0 (by rcases hme e₁ he₁ with h | h | h <;> tauto)
          (by rcases hme e₂ he₂ with h | h | h <;> tauto))
  obtain ⟨F₀, F₁, F₂, hF₀, hF₁, hF₂, hf01, hf12, hf20, hv0, hv1, hv2, he0, he1, he2, hfs⟩ := hex
  refine ⟨(F₀, F₁, F₂), ⟨hF₀, hF₁, hF₂, hf01, hf12, hf20, hv0, hv1, hv2, he0, he1, he2, hfs⟩, ?_⟩
  rintro ⟨F₀', F₁', F₂'⟩ ⟨hF₀', hF₁', hF₂', -, -, -, -, -, -, he0', he1', he2', -⟩
  ext1
  · exact hfeq hF₀ hF₁ hF₂ hf01 hf12 hf20 hF₀' he₁.1 he₂.1 he1 he2
      (he1' ▸ Set.inter_subset_right) (he2' ▸ Set.inter_subset_left)
  · ext1
    · exact hfeq hF₁ hF₂ hF₀ hf12 hf20 hf01 hF₁' he₂.1 he₀.1 he2 he0
        (he2' ▸ Set.inter_subset_right) (he0' ▸ Set.inter_subset_left)
    · exact hfeq hF₂ hF₀ hF₁ hf20 hf01 hf12 hF₂' he₀.1 he₁.1 he0 he1
        (he0' ▸ Set.inter_subset_right) (he1' ▸ Set.inter_subset_left)

/-- The canonical unit ray vector in $S^2$ emanating from vertex `v` along an edge `E` of `P`. -/
noncomputable def edgeUnitDir (P E : Set (EuclideanSpace ℝ (Fin 3)))
    (v : EuclideanSpace ℝ (Fin 3)) : S2 := by
  classical
  exact if h : Convex.IsPolytope P ∧ Convex.IsEdge P E ∧ v ∈ P.extremePoints ℝ ∧ v ∈ E then
    let hu := existsUnique_otherEndpoint_of_isEdge h.1 h.2.1 h.2.2.1 h.2.2.2
    normalizeS2 (hu.choose - v) (sub_ne_zero.mpr hu.choose_spec.1.1)
  else ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

/-- Formula for `edgeUnitDir P E v` in terms of the opposite endpoint `w ≠ v` of `E`. -/
theorem edgeUnitDir_eq {P E : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hE : Convex.IsEdge P E) {v w : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    (hvE : v ∈ E) (hwne : w ≠ v) (hseg : E = segment ℝ v w) :
    edgeUnitDir P E v = normalizeS2 (w - v) (sub_ne_zero.mpr hwne) := by
  classical
  have hcond : Convex.IsPolytope P ∧ Convex.IsEdge P E ∧ v ∈ P.extremePoints ℝ ∧ v ∈ E :=
    ⟨hP, hE, hv, hvE⟩
  dsimp [edgeUnitDir]; split_ifs
  have hu := existsUnique_otherEndpoint_of_isEdge hP hE hv hvE
  have hwP : w ∈ P.extremePoints ℝ :=
    ((hE.1.extremePoints_eq ▸ (by rw [hseg, extremePoints_segment_of_ne hwne.symm]; simp :
      w ∈ E.extremePoints ℝ) : w ∈ P.extremePoints ℝ ∩ E)).1
  exact Subtype.ext (by simp only [normalizeS2_val, hu.unique hu.choose_spec.1 ⟨hwne, hseg, hwP⟩])

private lemma edgeUnitDir_inner_facet_normal {P E F : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ) (hvE : v ∈ E)
    (hF : Convex.IsFacet P F) (hvF : v ∈ F) {u : EuclideanSpace ℝ (Fin 3)} (hu_norm : ‖u‖ = 1)
    (hu_mem : u ∈ Convex.normalCone P F) :
    (E ⊆ F → ⟪(edgeUnitDir P E v).1, u⟫ = 0) ∧
      (¬ E ⊆ F → ⟪(edgeUnitDir P E v).1, u⟫ < 0) := by
  obtain ⟨w, hwne, hseg, -⟩ := (existsUnique_otherEndpoint_of_isEdge hP hE hv hvE).exists
  have hwE : w ∈ E := hseg ▸ right_mem_segment ℝ v w
  have hwP : w ∈ P := hE.1.subset hwE
  rw [edgeUnitDir_eq hP hE hv hvE hwne hseg, inner_normalizeS2_left, inner_sub_left]
  refine ⟨fun hEF ↦ ?_, fun hnEF ↦ ?_⟩
  · rw [sub_eq_zero.mpr (le_antisymm ((hu_mem hvF).2 w hwP)
      ((hu_mem (hEF hwE)).2 v (hF.isFace.subset hvF))), zero_div]
  · have hw_nF : w ∉ F := fun hwF ↦
      hnEF <| hseg ▸ (hF.isFace.convex hP.convex).segment_subset hvF hwF
    have hsupp := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hu_norm hu_mem).1
    have hlt : ⟪w, u⟫ < ⟪v, u⟫ := lt_of_le_of_ne ((hu_mem hvF).2 w hwP) fun heq ↦ hw_nF <| by
      rw [hsupp]; exact ⟨hwP, fun y hyP ↦ heq.symm ▸ (hu_mem hvF).2 y hyP⟩
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (norm_pos_iff.mpr (sub_ne_zero.mpr hwne))

private lemma li3_of_biorthogonal {x₀ x₁ x₂ y₀ y₁ y₂ : EuclideanSpace ℝ (Fin 3)}
    (h00 : ⟪x₀, y₀⟫ ≠ 0) (h01 : ⟪x₀, y₁⟫ = 0) (h02 : ⟪x₀, y₂⟫ = 0) (h10 : ⟪x₁, y₀⟫ = 0)
    (h11 : ⟪x₁, y₁⟫ ≠ 0) (h12 : ⟪x₁, y₂⟫ = 0) (h20 : ⟪x₂, y₀⟫ = 0) (h21 : ⟪x₂, y₁⟫ = 0)
    (h22 : ⟪x₂, y₂⟫ ≠ 0) : LinearIndependent ℝ ![x₀, x₁, x₂] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hs : g 0 • x₀ + g 1 • x₁ + g 2 • x₂ = 0 := by simpa [Fin.sum_univ_three] using hg
  have hp (y : EuclideanSpace ℝ (Fin 3)) : g 0 * ⟪x₀, y⟫ + g 1 * ⟪x₁, y⟫ + g 2 * ⟪x₂, y⟫ = 0 := by
    simpa [inner_add_left, real_inner_smul_left] using congrArg (fun z ↦ ⟪z, y⟫) hs
  have c0 : g 0 = 0 := (mul_eq_zero.mp (by simpa [h10, h20] using hp y₀)).resolve_right h00
  have c1 : g 1 = 0 := (mul_eq_zero.mp (by simpa [h01, h21] using hp y₁)).resolve_right h11
  have c2 : g 2 = 0 := (mul_eq_zero.mp (by simpa [h02, h12] using hp y₂)).resolve_right h22
  intro i; fin_cases i <;> assumption

private lemma facets_eq_triple_of_mem {P F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ) (hF₀ : Convex.IsFacet P F₀)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (h01 : F₀ ≠ F₁) (h12 : F₁ ≠ F₂)
    (h20 : F₂ ≠ F₀) (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂) :
    {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F ∧ v ∈ F} = {F₀, F₁, F₂} := by
  have hcard : {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F ∧ v ∈ F}.ncard = 3 :=
    ((Convex.isSimplePolytope_iff.mp hP).2 v hv).trans
      (dim_vectorSpan_three_of_nonempty_interior' hPint)
  refine (Set.eq_of_subset_of_ncard_le (by rintro F (rfl | rfl | rfl) <;>
      [exact ⟨hF₀, hv0⟩; exact ⟨hF₁, hv1⟩; exact ⟨hF₂, hv2⟩])
    (by rw [hcard, Set.ncard_insert_of_notMem (by simp [h01, h20.symm]), Set.ncard_pair h12])
    (show {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsFacet P F ∧ v ∈ F}.Finite from
      hP.isPolytope.finite_facets.subset fun _ h ↦ h.1)).symm

private lemma simpleVertex_biorthogonal {P F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ) (hF₀ : Convex.IsFacet P F₀)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂)
    (h20f : F₂ ≠ F₀) (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
    (he₀ : Convex.IsEdge P (F₁ ∩ F₂) ∧ v ∈ F₁ ∩ F₂)
    (he₁ : Convex.IsEdge P (F₂ ∩ F₀) ∧ v ∈ F₂ ∩ F₀)
    (he₂ : Convex.IsEdge P (F₀ ∩ F₁) ∧ v ∈ F₀ ∩ F₁) {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    (hu₀_norm : ‖u₀‖ = 1) (hu₀_mem : u₀ ∈ Convex.normalCone P F₀) (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) :
    let a₀ := edgeUnitDir P (F₁ ∩ F₂) v; let a₁ := edgeUnitDir P (F₂ ∩ F₀) v
    let a₂ := edgeUnitDir P (F₀ ∩ F₁) v
    (⟪a₀.1, u₀⟫ < 0 ∧ ⟪a₀.1, u₁⟫ = 0 ∧ ⟪a₀.1, u₂⟫ = 0) ∧
    (⟪a₁.1, u₀⟫ = 0 ∧ ⟪a₁.1, u₁⟫ < 0 ∧ ⟪a₁.1, u₂⟫ = 0) ∧
    (⟪a₂.1, u₀⟫ = 0 ∧ ⟪a₂.1, u₁⟫ = 0 ∧ ⟪a₂.1, u₂⟫ < 0) ∧
    LinearIndependent ℝ ![a₀.1, a₁.1, a₂.1] ∧ LinearIndependent ℝ ![u₀, u₁, u₂] ∧
    (0 < ⟪a₀.1, -(u₀ + u₁ + u₂)⟫ ∧ 0 < ⟪a₁.1, -(u₀ + u₁ + u₂)⟫ ∧
      0 < ⟪a₂.1, -(u₀ + u₁ + u₂)⟫) ∧
    (∀ y₀ ∈ interior P, 0 < ⟪y₀ - v, -u₀⟫ ∧ 0 < ⟪y₀ - v, -u₁⟫ ∧ 0 < ⟪y₀ - v, -u₂⟫) := by
  dsimp only
  have hni : ∀ {A B C : Set (EuclideanSpace ℝ (Fin 3))}, Convex.IsFacet P A → Convex.IsFacet P B →
      Convex.IsFacet P C → A ≠ B → B ≠ C → C ≠ A → Convex.IsEdge P (B ∩ C) → ¬ (B ∩ C ⊆ A) :=
    fun hA hB hC hAB hBC hCA hE hs ↦ by
      rcases facet_mem_pair_of_edge_eq_inter hP.isPolytope hPint hE hB hC hBC hA hs with h | h
      · exact hAB h
      · exact hCA h.symm
  have f := fun {E F : Set (EuclideanSpace ℝ (Fin 3))} (hE : Convex.IsEdge P E ∧ v ∈ E)
      (hF : Convex.IsFacet P F) (hvF : v ∈ F) {u : EuclideanSpace ℝ (Fin 3)}
      (hun : ‖u‖ = 1) (hum : u ∈ Convex.normalCone P F) ↦
    edgeUnitDir_inner_facet_normal hP.isPolytope hPint hE.1 hv hE.2 hF hvF hun hum
  have h00 := (f he₀ hF₀ hv0 hu₀_norm hu₀_mem).2 (hni hF₀ hF₁ hF₂ h01f h12f h20f he₀.1)
  have h01 := (f he₀ hF₁ hv1 hu₁_norm hu₁_mem).1 Set.inter_subset_left
  have h02 := (f he₀ hF₂ hv2 hu₂_norm hu₂_mem).1 Set.inter_subset_right
  have h10 := (f he₁ hF₀ hv0 hu₀_norm hu₀_mem).1 Set.inter_subset_right
  have h11 := (f he₁ hF₁ hv1 hu₁_norm hu₁_mem).2 (hni hF₁ hF₂ hF₀ h12f h20f h01f he₁.1)
  have h12 := (f he₁ hF₂ hv2 hu₂_norm hu₂_mem).1 Set.inter_subset_left
  have h20 := (f he₂ hF₀ hv0 hu₀_norm hu₀_mem).1 Set.inter_subset_left
  have h21 := (f he₂ hF₁ hv1 hu₁_norm hu₁_mem).1 Set.inter_subset_right
  have h22 := (f he₂ hF₂ hv2 hu₂_norm hu₂_mem).2 (hni hF₂ hF₀ hF₁ h20f h01f h12f he₂.1)
  have hc : ∀ x y : EuclideanSpace ℝ (Fin 3), ⟪x, y⟫ = ⟪y, x⟫ := fun x y ↦ real_inner_comm y x
  refine ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩,
    li3_of_biorthogonal h00.ne h01 h02 h10 h11.ne h12 h20 h21 h22.ne,
    li3_of_biorthogonal (hc _ _ ▸ h00.ne) (hc _ _ ▸ h10) (hc _ _ ▸ h20) (hc _ _ ▸ h01)
      (hc _ _ ▸ h11.ne) (hc _ _ ▸ h21) (hc _ _ ▸ h02) (hc _ _ ▸ h12) (hc _ _ ▸ h22.ne),
    ?_, fun y₀ hy₀ ↦ ?_⟩
  · simp only [inner_neg_right, inner_add_right, h01, h02, h10, h12, h20, h21, add_zero, zero_add]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hs : ∀ {F u}, Convex.IsFacet P F → v ∈ F → ‖u‖ = 1 → u ∈ Convex.normalCone P F →
        0 < ⟪y₀ - v, -u⟫ := fun {F u} hF hvF hun hum ↦ by
      have hsupp :=
        (hP.isPolytope.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hun hum).1
      have hlt : ⟪y₀, u⟫ < ⟪v, u⟫ := lt_of_le_of_ne ((hum hvF).2 y₀ (interior_subset hy₀))
        fun heq ↦ hF.ne <| face_eq_of_mem_intrinsicInterior hF.isFace
          (hsupp ▸ ⟨interior_subset hy₀, fun p hp ↦ heq.symm ▸ (hum hvF).2 p hp⟩)
          (interior_subset_intrinsicInterior hy₀)
      rw [inner_neg_right, inner_sub_left, neg_sub]; linarith
    exact ⟨hs hF₀ hv0 hu₀_norm hu₀_mem, hs hF₁ hv1 hu₁_norm hu₁_mem, hs hF₂ hv2 hu₂_norm hu₂_mem⟩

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

private lemma simpleVertex_edge_facts {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) :
    LinearIndependent ℝ ![(edgeUnitDir P e₀ v).1, (edgeUnitDir P e₁ v).1,
      (edgeUnitDir P e₂ v).1] ∧ ∃ u : EuclideanSpace ℝ (Fin 3), 0 < ⟪(edgeUnitDir P e₀ v).1, u⟫ ∧
      0 < ⟪(edgeUnitDir P e₁ v).1, u⟫ ∧ 0 < ⟪(edgeUnitDir P e₂ v).1, u⟫ := by
  obtain ⟨F₀, F₁, F₂, u₀, u₁, u₂, ⟨hF₀, hF₁, hF₂⟩, ⟨h01f, h12f, h20f⟩, ⟨hv0, hv1, hv2⟩,
    ⟨he0, he1, he2⟩, _, ⟨hu0n, hu0m⟩, ⟨hu1n, hu1m⟩, ⟨hu2n, hu2m⟩⟩ :=
    simpleVertex_facets_normals hP hPint hv he₀ he₁ he₂ h01 h12 h20
  have hb := simpleVertex_biorthogonal hP hPint hv hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2
    (he0 ▸ he₀) (he1 ▸ he₁) (he2 ▸ he₂) hu0n hu0m hu1n hu1m hu2n hu2m
  rw [← he0, ← he1, ← he2] at hb; exact ⟨hb.2.2.2.1, -(u₀ + u₁ + u₂), hb.2.2.2.2.2.1⟩

/-- **Vertex spherical link $Tr(V)$**: for a vertex `v` of a simple 3D convex polytope `P` and an
ordered triple `(e₀, e₁, e₂)` of the three edges incident to `v`, the spherical triangle on $S^2$
spanned by the three unit edge directions emanating from `v`. -/
noncomputable def vertexSphericalTriangle {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) : SphericalTriangle where
  A := edgeUnitDir P e₀ v; B := edgeUnitDir P e₁ v; C := edgeUnitDir P e₂ v
  linearIndependent := (simpleVertex_edge_facts hP hPint hv he₀ he₁ he₂ h01 h12 h20).1
  exists_openHemisphere := (simpleVertex_edge_facts hP hPint hv he₀ he₁ he₂ h01 h12 h20).2

@[simp, grind =] theorem vertexSphericalTriangle_A {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) :
    (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20).A = edgeUnitDir P e₀ v := by rfl

@[simp, grind =] theorem vertexSphericalTriangle_B {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) :
    (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20).B = edgeUnitDir P e₁ v := by rfl

@[simp, grind =] theorem vertexSphericalTriangle_C {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) :
    (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20).C = edgeUnitDir P e₂ v := by rfl

/-- Swapping the first two edges swaps `A` and `B` of `vertexSphericalTriangle`. -/
theorem vertexSphericalTriangle_swapAB {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) :
    (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20).swapAB =
      vertexSphericalTriangle hP hPint hv he₁ he₀ he₂ h01.symm h20.symm h12.symm := by
  ext1 <;> simp

/-- Cyclic rotation of the three incident edges cyclically rotates `vertexSphericalTriangle`. -/
theorem vertexSphericalTriangle_cycle {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) :
    (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20).cycle =
      vertexSphericalTriangle hP hPint hv he₁ he₂ he₀ h12 h20 h01 := by
  ext1 <;> simp

/-- The three incident unit edge rays at a simple 3D vertex `v` are linearly independent, lie in
an open hemisphere, and express every interior direction `y₀ - v` (`y₀ ∈ interior P`) as a
strictly positive linear combination. -/
theorem simpleVertex_edgeRays_linearIndependent_and_openHemisphere
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) :
    let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    LinearIndependent ℝ ![T.A.1, T.B.1, T.C.1] ∧
    (∃ u : EuclideanSpace ℝ (Fin 3), 0 < ⟪T.A.1, u⟫ ∧ 0 < ⟪T.B.1, u⟫ ∧ 0 < ⟪T.C.1, u⟫) ∧
    (∀ y₀ ∈ interior P, ∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      y₀ - v = c₀ • T.A.1 + c₁ • T.B.1 + c₂ • T.C.1) := by
  dsimp only; set T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
  refine ⟨T.linearIndependent, T.exists_openHemisphere, fun y₀ hy₀ ↦ ?_⟩
  obtain ⟨F₀, F₁, F₂, u₀, u₁, u₂, ⟨hF₀, hF₁, hF₂⟩, ⟨h01f, h12f, h20f⟩, ⟨hv0, hv1, hv2⟩,
    ⟨he0, he1, he2⟩, _, ⟨hu0n, hu0m⟩, ⟨hu1n, hu1m⟩, ⟨hu2n, hu2m⟩⟩ :=
    simpleVertex_facets_normals hP hPint hv he₀ he₁ he₂ h01 h12 h20
  obtain ⟨⟨h00, h01', h02⟩, ⟨h10, h11, h12'⟩, ⟨h20', h21, h22⟩, -, -, -, hy_pos⟩ := by
    have hb := simpleVertex_biorthogonal hP hPint hv hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2
      (he0 ▸ he₀) (he1 ▸ he₁) (he2 ▸ he₂) hu0n hu0m hu1n hu1m hu2n hu2m
    rwa [← he0, ← he1, ← he2] at hb
  let bas := basisOfLinearIndependentOfCardEqFinrank T.linearIndependent (by simp)
  have hrep := (bas.sum_repr (y₀ - v)).symm
  rw [Fin.sum_univ_three, show bas 0 = T.A.1 by simp [bas], show bas 1 = T.B.1 by simp [bas],
    show bas 2 = T.C.1 by simp [bas]] at hrep
  obtain ⟨hy0, hy1, hy2⟩ := hy_pos y₀ hy₀
  refine ⟨bas.repr (y₀ - v) 0, bas.repr (y₀ - v) 1, bas.repr (y₀ - v) 2, ?_, ?_, ?_, hrep⟩
  · have hp := congrArg (fun x ↦ ⟪x, -u₀⟫) hrep
    simp only [inner_add_left, real_inner_smul_left, inner_neg_right, T, vertexSphericalTriangle_A,
      vertexSphericalTriangle_B, vertexSphericalTriangle_C, h10, h20', mul_zero, add_zero] at hp
    rw [inner_neg_right] at hy0; exact pos_of_mul_pos_left (by linarith) (neg_pos.mpr h00).le
  · have hp := congrArg (fun x ↦ ⟪x, -u₁⟫) hrep
    simp only [inner_add_left, real_inner_smul_left, inner_neg_right, T, vertexSphericalTriangle_A,
      vertexSphericalTriangle_B, vertexSphericalTriangle_C, h01', h21, mul_zero, zero_add,
      add_zero] at hp
    rw [inner_neg_right] at hy1; exact pos_of_mul_pos_left (by linarith) (neg_pos.mpr h11).le
  · have hp := congrArg (fun x ↦ ⟪x, -u₂⟫) hrep
    simp only [inner_add_left, real_inner_smul_left, inner_neg_right, T, vertexSphericalTriangle_A,
      vertexSphericalTriangle_B, vertexSphericalTriangle_C, h02, h12', mul_zero, zero_add] at hp
    rw [inner_neg_right] at hy2; exact pos_of_mul_pos_left (by linarith) (neg_pos.mpr h22).le

/-- Swapping `A` and `B` preserves niceness of a spherical triangle. -/
theorem SphericalTriangle.isNice_swapAB_iff (T : SphericalTriangle) :
    T.swapAB.IsNice ↔ T.IsNice := by
  simp_rw [SphericalTriangle.isNice_def, SphericalTriangle.inSphericalInterior_def,
    SphericalTriangle.swapAB_A, SphericalTriangle.swapAB_B, SphericalTriangle.swapAB_C]
  constructor <;> rintro ⟨X, ⟨a, b, c, ha, hb, hc, hX⟩, h1, h2, h3, hA, hB, hC⟩
  · exact ⟨X, ⟨b, a, c, hb, ha, hc, by rw [hX]; module⟩,
      (sphericalProjectsTo_comm X T.A T.B).mpr h1, (sphericalProjectsTo_comm X T.B T.C).mpr h3,
      (sphericalProjectsTo_comm X T.C T.A).mpr h2, hB, hA, hC⟩
  · exact ⟨X, ⟨b, a, c, hb, ha, hc, by rw [hX]; module⟩,
      (sphericalProjectsTo_comm X T.A T.B).mp h1, (sphericalProjectsTo_comm X T.C T.A).mp h3,
      (sphericalProjectsTo_comm X T.B T.C).mp h2, hB, hA, hC⟩

/-- Cyclic rotation preserves niceness of a spherical triangle. -/
theorem SphericalTriangle.isNice_cycle_iff (T : SphericalTriangle) :
    T.cycle.IsNice ↔ T.IsNice := by
  simp_rw [SphericalTriangle.isNice_def, SphericalTriangle.inSphericalInterior_def,
    SphericalTriangle.cycle_A, SphericalTriangle.cycle_B, SphericalTriangle.cycle_C]
  constructor <;> rintro ⟨X, ⟨a, b, c, ha, hb, hc, hX⟩, h1, h2, h3, hA, hB, hC⟩
  · exact ⟨X, ⟨c, a, b, hc, ha, hb, by rw [hX]; module⟩, h3, h1, h2, hC, hA, hB⟩
  · exact ⟨X, ⟨b, c, a, hb, hc, ha, by rw [hX]; module⟩, h2, h3, h1, hB, hC, hA⟩

/-- Swapping `A` and `B` preserves skewness of a spherical triangle. -/
theorem SphericalTriangle.isSkew_swapAB_iff (T : SphericalTriangle) :
    T.swapAB.IsSkew ↔ T.IsSkew := by
  rw [SphericalTriangle.isSkew_def, SphericalTriangle.isSkew_def, T.isNice_swapAB_iff]

/-- Cyclic rotation preserves skewness of a spherical triangle. -/
theorem SphericalTriangle.isSkew_cycle_iff (T : SphericalTriangle) :
    T.cycle.IsSkew ↔ T.IsSkew := by
  rw [SphericalTriangle.isSkew_def, SphericalTriangle.isSkew_def, T.isNice_cycle_iff]

/-- A vertex `v` of a simple 3D polytope `P` (with nonempty interior) is **nice** if its
spherical link `Tr(v)` is a nice spherical triangle. -/
def IsNiceVertex (P : Set (EuclideanSpace ℝ (Fin 3))) (v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    (hv : v ∈ P.extremePoints ℝ) (e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3)))
    (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀) (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁)
    (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂) (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀),
    (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20).IsNice

/-- A vertex `v` of a simple 3D polytope `P` (with nonempty interior) is **skew** if its
spherical link `Tr(v)` is a skew spherical triangle. -/
def IsSkewVertex (P : Set (EuclideanSpace ℝ (Fin 3))) (v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    (hv : v ∈ P.extremePoints ℝ) (e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3)))
    (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀) (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁)
    (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂) (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀),
    (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20).IsSkew

private lemma SphericalTriangle.isNice_of_eq_triple {S T : SphericalTriangle}
    (h : (S.A = T.A ∧ S.B = T.B ∧ S.C = T.C) ∨ (S.A = T.B ∧ S.B = T.A ∧ S.C = T.C) ∨
      (S.A = T.B ∧ S.B = T.C ∧ S.C = T.A) ∨ (S.A = T.C ∧ S.B = T.A ∧ S.C = T.B) ∨
      (S.A = T.A ∧ S.B = T.C ∧ S.C = T.B) ∨ (S.A = T.C ∧ S.B = T.B ∧ S.C = T.A)) :
    S.IsNice ↔ T.IsNice := by
  rcases h with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ |
    ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
  · rw [SphericalTriangle.ext hA hB hC]
  · rw [show S = T.swapAB from SphericalTriangle.ext (by simp [hA]) (by simp [hB]) (by simp [hC]),
      T.isNice_swapAB_iff]
  · rw [show S = T.cycle from SphericalTriangle.ext (by simp [hA]) (by simp [hB]) (by simp [hC]),
      T.isNice_cycle_iff]
  · rw [show S = T.cycle.cycle from SphericalTriangle.ext (by simp [hA]) (by simp [hB])
      (by simp [hC]), T.cycle.isNice_cycle_iff, T.isNice_cycle_iff]
  · rw [show S = T.swapAB.cycle from SphericalTriangle.ext (by simp [hA]) (by simp [hB])
      (by simp [hC]), T.swapAB.isNice_cycle_iff, T.isNice_swapAB_iff]
  · rw [show S = T.cycle.swapAB from SphericalTriangle.ext (by simp [hA]) (by simp [hB])
      (by simp [hC]), T.cycle.isNice_swapAB_iff, T.isNice_cycle_iff]

private lemma vertexSphericalTriangle_isNice_perm {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ e₀' e₁' e₂' : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) (he₀' : Convex.IsEdge P e₀' ∧ v ∈ e₀')
    (he₁' : Convex.IsEdge P e₁' ∧ v ∈ e₁') (he₂' : Convex.IsEdge P e₂' ∧ v ∈ e₂')
    (h01' : e₀' ≠ e₁') (h12' : e₁' ≠ e₂') (h20' : e₂' ≠ e₀') :
    (vertexSphericalTriangle hP hPint hv he₀' he₁' he₂' h01' h12' h20').IsNice ↔
      (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20).IsNice := by
  obtain ⟨⟨_, _, _⟩, ⟨_, _, _, h01f, h12f, h20f, _, _, _, he0eq, he1eq, he2eq, hfacets⟩, -⟩ :=
    exists_facets_of_three_edges_of_isSimplePolytope hP hPint hv he₀ he₁ he₂ h01 h12 h20
  obtain ⟨-, -, -, -, -, -, hedges, -⟩ :=
    exists_three_edges_of_isSimplePolytope hP hPint hv h01f h12f h20f hfacets
  rw [← he0eq, ← he1eq, ← he2eq] at hedges
  have hmem : ∀ E, Convex.IsEdge P E ∧ v ∈ E → E ∈ ({e₀, e₁, e₂} : Set _) :=
    fun E hE ↦ hedges ▸ hE
  refine SphericalTriangle.isNice_of_eq_triple ?_
  rcases hmem e₀' he₀' with rfl | rfl | rfl <;> rcases hmem e₁' he₁' with rfl | rfl | rfl <;>
    rcases hmem e₂' he₂' with rfl | rfl | rfl <;>
    simp only [vertexSphericalTriangle_A, vertexSphericalTriangle_B,
      vertexSphericalTriangle_C] <;>
    first | exact False.elim (h01' rfl) | exact False.elim (h12' rfl) |
      exact False.elim (h20' rfl) | simp

/-- Equivalence of `IsNiceVertex P v` with niceness of `vertexSphericalTriangle` for any
enumeration of the three edges at `v`. -/
theorem isNiceVertex_iff_isNice {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) :
    IsNiceVertex P v ↔ (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20).IsNice :=
  ⟨fun ⟨hP', hPint', hv', _, _, _, he₀', he₁', he₂', h01', h12', h20', hn⟩ ↦
      (vertexSphericalTriangle_isNice_perm hP' hPint' hv' he₀ he₁ he₂ h01 h12 h20
        he₀' he₁' he₂' h01' h12' h20').mp hn,
   fun hn ↦ ⟨hP, hPint, hv, e₀, e₁, e₂, he₀, he₁, he₂, h01, h12, h20, hn⟩⟩

/-- Equivalence of `IsSkewVertex P v` with skewness of `vertexSphericalTriangle` for any
enumeration of the three edges at `v`. -/
theorem isSkewVertex_iff_isSkew {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) :
    IsSkewVertex P v ↔ (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20).IsSkew := by
  rw [SphericalTriangle.isSkew_def]
  refine ⟨fun ⟨hP', hPint', hv', _, _, _, he₀', he₁', he₂', h01', h12', h20', hsk⟩ hn ↦ ?_,
    fun hsk ↦ ⟨hP, hPint, hv, e₀, e₁, e₂, he₀, he₁, he₂, h01, h12, h20,
      (SphericalTriangle.isSkew_def _).mpr hsk⟩⟩
  rw [SphericalTriangle.isSkew_def] at hsk
  exact hsk ((vertexSphericalTriangle_isNice_perm hP' hPint' hv' he₀ he₁ he₂ h01 h12 h20
    he₀' he₁' he₂' h01' h12' h20').mpr hn)

/-- At any vertex `v` of a simple 3D polytope `P`, `IsSkewVertex P v ↔ ¬ IsNiceVertex P v`. -/
theorem isSkewVertex_iff_not_isNiceVertex {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ) :
    IsSkewVertex P v ↔ ¬ IsNiceVertex P v := by
  obtain ⟨-, F₀, F₁, F₂, h01f, h12f, h20f, hfacets⟩ :=
    exists_three_facets_of_isSimplePolytope hP hPint hv
  obtain ⟨he₀, he₁, he₂, h01, h12, h20, -⟩ :=
    exists_three_edges_of_isSimplePolytope hP hPint hv h01f h12f h20f hfacets
  rw [isSkewVertex_iff_isSkew hP hPint hv he₀ he₁ he₂ h01 h12 h20,
    isNiceVertex_iff_isNice hP hPint hv he₀ he₁ he₂ h01 h12 h20, SphericalTriangle.isSkew_def]

/-- **Planar facet-angle correspondence**: the spherical edge lengths of `Tr(v)` equal the planar
angles at `v` of the three incident facets. -/
theorem sphericalDist_vertexSphericalTriangle_eq_angle
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) {w₀ w₁ w₂ : EuclideanSpace ℝ (Fin 3)}
    (hw₀ : w₀ ≠ v) (he₀_seg : e₀ = segment ℝ v w₀) (hw₁ : w₁ ≠ v) (he₁_seg : e₁ = segment ℝ v w₁)
    (hw₂ : w₂ ≠ v) (he₂_seg : e₂ = segment ℝ v w₂) :
    let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    sphericalDist T.A T.B = ∠ w₀ v w₁ ∧ sphericalDist T.B T.C = ∠ w₁ v w₂ ∧
    sphericalDist T.C T.A = ∠ w₂ v w₀ := by
  have hstep : ∀ {E₁ E₂ : Set (EuclideanSpace ℝ (Fin 3))}
      (hE₁ : Convex.IsEdge P E₁ ∧ v ∈ E₁) (hE₂ : Convex.IsEdge P E₂ ∧ v ∈ E₂)
      {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ v) (hEx : E₁ = segment ℝ v x)
      (hy : y ≠ v) (hEy : E₂ = segment ℝ v y),
      sphericalDist (edgeUnitDir P E₁ v) (edgeUnitDir P E₂ v) = ∠ x v y := by
    intro E₁ E₂ hE₁ hE₂ x y hx hEx hy hEy
    rw [edgeUnitDir_eq hP.isPolytope hE₁.1 hv hE₁.2 hx hEx,
      edgeUnitDir_eq hP.isPolytope hE₂.1 hv hE₂.2 hy hEy]
    refine Real.strictAntiOn_cos.injOn ⟨sphericalDist_nonneg _ _, sphericalDist_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ ?_
    rw [cos_sphericalDist, EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub,
      vsub_eq_sub, inner_normalizeS2_left, inner_normalizeS2_right, div_div, mul_comm]
  exact ⟨hstep he₀ he₁ hw₀ he₀_seg hw₁ he₁_seg, hstep he₁ he₂ hw₁ he₁_seg hw₂ he₂_seg,
    hstep he₂ he₀ hw₂ he₂_seg hw₀ he₀_seg⟩

private lemma eq_of_orth_two_pos_third {A B C x y : EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ ![A, B, C]) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxB : ⟪x, B⟫ = 0) (hxC : ⟪x, C⟫ = 0) (hyB : ⟪y, B⟫ = 0) (hyC : ⟪y, C⟫ = 0)
    (hxA : 0 < ⟪x, A⟫) (hyA : 0 < ⟪y, A⟫) : x = y := by
  let w := ⟪y, A⟫ • x - ⟪x, A⟫ • y
  have hwA : ⟪w, A⟫ = 0 := by simp [w, inner_sub_left, real_inner_smul_left]; ring
  have hwB : ⟪w, B⟫ = 0 := by simp [w, inner_sub_left, real_inner_smul_left, hxB, hyB]
  have hwC : ⟪w, C⟫ = 0 := by simp [w, inner_sub_left, real_inner_smul_left, hxC, hyC]
  let bas := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hww : ⟪w, w⟫ = 0 := by
    have hs := (bas.sum_repr w).symm; rw [Fin.sum_univ_three] at hs
    conv_lhs => rhs; rw [hs]
    simp [bas, inner_add_right, real_inner_smul_right, hwA, hwB, hwC]
  have hxy : ⟪y, A⟫ • x = ⟪x, A⟫ • y := sub_eq_zero.mp (inner_self_eq_zero.mp hww)
  have hnorm : ⟪y, A⟫ = ⟪x, A⟫ := by
    have h1 := congrArg norm hxy
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg hyA.le, Real.norm_of_nonneg hxA.le,
      hx, hy, mul_one, mul_one] at h1
  exact smul_right_injective _ hxA.ne' (hnorm ▸ hxy)

private lemma polarDual_A_eq {T : SphericalTriangle} {u : EuclideanSpace ℝ (Fin 3)}
    (hun : ‖u‖ = 1) (hBu : ⟪T.B.1, u⟫ = 0) (hCu : ⟪T.C.1, u⟫ = 0) (hAu : ⟪T.A.1, u⟫ < 0) :
    T.polarDual.A.1 = -u := by
  refine eq_of_orth_two_pos_third T.linearIndependent (norm_s2 _) (by rw [norm_neg, hun])
    T.inner_polarDual_A_B T.inner_polarDual_A_C
    (by rw [inner_neg_left, real_inner_comm, hBu, neg_zero])
    (by rw [inner_neg_left, real_inner_comm, hCu, neg_zero]) ?_
    (by rw [inner_neg_left, real_inner_comm]; exact neg_pos.mpr hAu)
  simpa only [SphericalTriangle.polarDual_cycle, SphericalTriangle.cycle_C] using
    T.cycle.inner_polarDual_C_self_pos

/-- **Polar dual of `Tr(v)`**: the vertices of `(vertexSphericalTriangle ...).polarDual` are
precisely the inward unit normals `-u₀, -u₁, -u₂` of the matching facets `F₀, F₁, F₂`. -/
theorem polarDual_vertexSphericalTriangle {P F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) (hF₀ : Convex.IsFacet P F₀)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂)
    (h20f : F₂ ≠ F₀) (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂) (he0eq : e₀ = F₁ ∩ F₂)
    (he1eq : e₁ = F₂ ∩ F₀) (he2eq : e₂ = F₀ ∩ F₁) {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    (hu₀_norm : ‖u₀‖ = 1) (hu₀_mem : u₀ ∈ Convex.normalCone P F₀) (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) :
    let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    T.polarDual.A.1 = -u₀ ∧ T.polarDual.B.1 = -u₁ ∧ T.polarDual.C.1 = -u₂ := by
  dsimp only; set T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
  have hb := simpleVertex_biorthogonal hP hPint hv hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2
    (he0eq ▸ he₀) (he1eq ▸ he₁) (he2eq ▸ he₂) hu₀_norm hu₀_mem hu₁_norm hu₁_mem hu₂_norm hu₂_mem
  have hTA : T.A = edgeUnitDir P (F₁ ∩ F₂) v := by rw [vertexSphericalTriangle_A, he0eq]
  have hTB : T.B = edgeUnitDir P (F₂ ∩ F₀) v := by rw [vertexSphericalTriangle_B, he1eq]
  have hTC : T.C = edgeUnitDir P (F₀ ∩ F₁) v := by rw [vertexSphericalTriangle_C, he2eq]
  refine ⟨polarDual_A_eq hu₀_norm (hTB ▸ hb.2.1.1) (hTC ▸ hb.2.2.1.1) (hTA ▸ hb.1.1), ?_, ?_⟩
  · have h := polarDual_A_eq (T := T.cycle) hu₁_norm
      (by simpa [SphericalTriangle.cycle_B] using hTC ▸ hb.2.2.1.2.1)
      (by simpa [SphericalTriangle.cycle_C] using hTA ▸ hb.1.2.1)
      (by simpa [SphericalTriangle.cycle_A] using hTB ▸ hb.2.1.2.1)
    simpa only [SphericalTriangle.polarDual_cycle, SphericalTriangle.cycle_A] using h
  · have h := polarDual_A_eq (T := T.cycle.cycle) hu₂_norm
      (by simpa [SphericalTriangle.cycle_B, SphericalTriangle.cycle_C] using hTA ▸ hb.1.2.2)
      (by simpa [SphericalTriangle.cycle_C, SphericalTriangle.cycle_A] using hTB ▸ hb.2.1.2.2)
      (by simpa [SphericalTriangle.cycle_A, SphericalTriangle.cycle_B] using hTC ▸ hb.2.2.1.2.2)
    simpa only [SphericalTriangle.polarDual_cycle, SphericalTriangle.cycle_A,
      SphericalTriangle.cycle_B] using h

private lemma sphericalAngle_eq_dihedral_step
    {P E F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hE : Convex.IsEdge P E) (hF₁ : Convex.IsFacet P F₁)
    (hF₂ : Convex.IsFacet P F₂) (hFne : F₁ ≠ F₂) (hEF₁ : E ⊆ F₁) (hEF₂ : E ⊆ F₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₁n : ‖u₁‖ = 1) (hu₁m : u₁ ∈ Convex.normalCone P F₁)
    (hu₂n : ‖u₂‖ = 1) (hu₂m : u₂ ∈ Convex.normalCone P F₂) {X Y Z d₁ d₂ : S2}
    (hd₁ : d₁.1 = -u₁) (hd₂ : d₂.1 = -u₂)
    (hcos : cos (sphericalDist d₁ d₂) = -cos (sphericalAngle X Y Z)) :
    sphericalAngle X Y Z = edgeDihedralAngle P E := by
  refine Real.strictAntiOn_cos.injOn ?_
    ⟨(edgeDihedralAngle_pos hP hPint hE).le, (edgeDihedralAngle_lt_pi hP hPint hE).le⟩ ?_
  · rw [sphericalAngle_def, InnerProductGeometry.sphericalAngle_def]
    exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  · rw [edgeDihedralAngle_def hP hPint hE hF₁ hF₂ hFne hEF₁ hEF₂ hu₁n hu₁m hu₂n hu₂m,
      InnerProductGeometry.cos_angle, norm_neg, hu₁n, hu₂n, mul_one, div_one, inner_neg_left,
      show cos (sphericalAngle X Y Z) = -cos (sphericalDist d₁ d₂) by linarith,
      cos_sphericalDist, hd₁, hd₂, inner_neg_left, inner_neg_right, neg_neg]

/-- **Dihedral-angle correspondence**: the spherical angles of `Tr(v)` equal the interior
dihedral angles of the three edges incident to `v`. -/
theorem sphericalAngle_vertexSphericalTriangle_eq_edgeDihedralAngle
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂)
    (h01 : e₀ ≠ e₁) (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) :
    let T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    sphericalAngle T.B T.A T.C = edgeDihedralAngle P e₀ ∧
    sphericalAngle T.C T.B T.A = edgeDihedralAngle P e₁ ∧
    sphericalAngle T.A T.C T.B = edgeDihedralAngle P e₂ := by
  dsimp only; set T := vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
  obtain ⟨F₀, F₁, F₂, u₀, u₁, u₂, ⟨hF₀, hF₁, hF₂⟩, ⟨h01f, h12f, h20f⟩, ⟨hv0, hv1, hv2⟩,
    ⟨he0eq, he1eq, he2eq⟩, _, ⟨hu₀n, hu₀m⟩, ⟨hu₁n, hu₁m⟩, ⟨hu₂n, hu₂m⟩⟩ :=
    simpleVertex_facets_normals hP hPint hv he₀ he₁ he₂ h01 h12 h20
  obtain ⟨hdA, hdB, hdC⟩ := polarDual_vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
  obtain ⟨hc0, hc1, hc2⟩ := T.cos_sphericalDist_polarDual
  exact ⟨sphericalAngle_eq_dihedral_step hP.isPolytope hPint he₀.1 hF₁ hF₂ h12f
      (he0eq ▸ Set.inter_subset_left) (he0eq ▸ Set.inter_subset_right)
      hu₁n hu₁m hu₂n hu₂m hdB hdC hc0,
    sphericalAngle_eq_dihedral_step hP.isPolytope hPint he₁.1 hF₂ hF₀ h20f
      (he1eq ▸ Set.inter_subset_left) (he1eq ▸ Set.inter_subset_right)
      hu₂n hu₂m hu₀n hu₀m hdC hdA hc1,
    sphericalAngle_eq_dihedral_step hP.isPolytope hPint he₂.1 hF₀ hF₁ h01f
      (he2eq ▸ Set.inter_subset_left) (he2eq ▸ Set.inter_subset_right)
      hu₀n hu₀m hu₁n hu₁m hdA hdB hc2⟩

/-- Antipodal image of a spherical triangle on $S^2$. -/
def negSphericalTriangle (T : SphericalTriangle) : SphericalTriangle where
  A := ⟨-T.A.1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, norm_s2])⟩
  B := ⟨-T.B.1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, norm_s2])⟩
  C := ⟨-T.C.1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, norm_s2])⟩
  linearIndependent := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    refine Fintype.linearIndependent_iff.mp T.linearIndependent g (neg_eq_zero.mp ?_) i
    calc -(∑ j, g j • ![T.A.1, T.B.1, T.C.1] j)
        = ∑ j, g j • ![-T.A.1, -T.B.1, -T.C.1] j := by simp [Fin.sum_univ_three, smul_neg]; abel
      _ = 0 := hg
  exists_openHemisphere :=
    let ⟨w, hA, hB, hC⟩ := T.exists_openHemisphere
    ⟨-w, by simpa [inner_neg_left, inner_neg_right] using hA,
      by simpa [inner_neg_left, inner_neg_right] using hB,
      by simpa [inner_neg_left, inner_neg_right] using hC⟩

@[simp, grind =] theorem negSphericalTriangle_A (T : SphericalTriangle) :
    (negSphericalTriangle T).A.1 = -T.A.1 := by rfl
@[simp, grind =] theorem negSphericalTriangle_B (T : SphericalTriangle) :
    (negSphericalTriangle T).B.1 = -T.B.1 := by rfl
@[simp, grind =] theorem negSphericalTriangle_C (T : SphericalTriangle) :
    (negSphericalTriangle T).C.1 = -T.C.1 := by rfl

private lemma negSphericalTriangle_isNice_iff (T : SphericalTriangle) :
    (negSphericalTriangle T).IsNice ↔ T.IsNice := by
  have hstep : ∀ S : SphericalTriangle, S.IsNice → (negSphericalTriangle S).IsNice := by
    intro S hS; rw [SphericalTriangle.isNice_def] at hS ⊢
    simp_rw [SphericalTriangle.inSphericalInterior_def] at hS ⊢
    rcases hS with ⟨X, ⟨a, b, c, ha, hb, hc, hX⟩, h1, h2, h3, hA, hB, hC⟩
    let X' : S2 := ⟨-X.1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, norm_s2])⟩
    refine ⟨X', ⟨a, b, c, ha, hb, hc, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [X', negSphericalTriangle_A, negSphericalTriangle_B, negSphericalTriangle_C]
      rw [hX]; module
    all_goals
      simp only [X', sphericalProjectsTo_def, sphericalDist_lt_pi_div_two_iff,
        negSphericalTriangle_A, negSphericalTriangle_B, negSphericalTriangle_C,
        inner_neg_left, inner_neg_right, neg_neg] at h1 h2 h3 hA hB hC ⊢
      first | exact h1 | exact h2 | exact h3 | exact hA | exact hB | exact hC
  refine ⟨fun h ↦ ?_, hstep T⟩
  have h2 := hstep (negSphericalTriangle T) h
  rwa [show negSphericalTriangle (negSphericalTriangle T) = T by
    ext1 <;> apply Subtype.ext <;> simp] at h2

private lemma outerNormalTriangle_facts {P F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ) (hF₀ : Convex.IsFacet P F₀)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (h01 : F₀ ≠ F₁) (h12 : F₁ ≠ F₂)
    (h20 : F₂ ≠ F₀) (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
    {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₀n : ‖u₀‖ = 1) (hu₀m : u₀ ∈ Convex.normalCone P F₀)
    (hu₁n : ‖u₁‖ = 1) (hu₁m : u₁ ∈ Convex.normalCone P F₁) (hu₂n : ‖u₂‖ = 1)
    (hu₂m : u₂ ∈ Convex.normalCone P F₂) : LinearIndependent ℝ ![u₀, u₁, u₂] ∧
      ∃ w : EuclideanSpace ℝ (Fin 3), 0 < ⟪u₀, w⟫ ∧ 0 < ⟪u₁, w⟫ ∧ 0 < ⟪u₂, w⟫ := by
  obtain ⟨he₀, he₁, he₂, -⟩ := exists_three_edges_of_isSimplePolytope hP hPint hv h01 h12 h20
    (facets_eq_triple_of_mem hP hPint hv hF₀ hF₁ hF₂ h01 h12 h20 hv0 hv1 hv2)
  have hb := simpleVertex_biorthogonal hP hPint hv hF₀ hF₁ hF₂ h01 h12 h20 hv0 hv1 hv2
    he₀ he₁ he₂ hu₀n hu₀m hu₁n hu₁m hu₂n hu₂m
  obtain ⟨y₀, hy₀⟩ := id hPint; obtain ⟨h0, h1, h2⟩ := hb.2.2.2.2.2.2 y₀ hy₀
  refine ⟨hb.2.2.2.2.1, v - y₀, ?_, ?_, ?_⟩
  · rw [real_inner_comm]; simpa [inner_neg_right, inner_sub_left, neg_sub] using h0
  · rw [real_inner_comm]; simpa [inner_neg_right, inner_sub_left, neg_sub] using h1
  · rw [real_inner_comm]; simpa [inner_neg_right, inner_sub_left, neg_sub] using h2

/-- The **outer normal spherical triangle** formed by the outward unit normals `(u₀, u₁, u₂)` of
the three facets `(F₀, F₁, F₂)` meeting at a simple 3D vertex `v`. -/
noncomputable def outerNormalTriangle {P F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsSimplePolytope P) (hPint : (interior P).Nonempty)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ) (hF₀ : Convex.IsFacet P F₀)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (h01 : F₀ ≠ F₁) (h12 : F₁ ≠ F₂)
    (h20 : F₂ ≠ F₀) (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂)
    {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₀_norm : ‖u₀‖ = 1)
    (hu₀_mem : u₀ ∈ Convex.normalCone P F₀) (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) : SphericalTriangle where
  A := ⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀_norm⟩
  B := ⟨u₁, mem_sphere_zero_iff_norm.mpr hu₁_norm⟩
  C := ⟨u₂, mem_sphere_zero_iff_norm.mpr hu₂_norm⟩
  linearIndependent := (outerNormalTriangle_facts hP hPint hv hF₀ hF₁ hF₂ h01 h12 h20
    hv0 hv1 hv2 hu₀_norm hu₀_mem hu₁_norm hu₁_mem hu₂_norm hu₂_mem).1
  exists_openHemisphere := (outerNormalTriangle_facts hP hPint hv hF₀ hF₁ hF₂ h01 h12 h20
    hv0 hv1 hv2 hu₀_norm hu₀_mem hu₁_norm hu₁_mem hu₂_norm hu₂_mem).2

/-- The polar dual of `Tr(v)` is the antipode of the outer normal triangle `(u₀, u₁, u₂)`. -/
theorem polarDual_vertexSphericalTriangle_eq_neg_outerNormalTriangle
    {P F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    {e₀ e₁ e₂ : Set (EuclideanSpace ℝ (Fin 3))} (he₀ : Convex.IsEdge P e₀ ∧ v ∈ e₀)
    (he₁ : Convex.IsEdge P e₁ ∧ v ∈ e₁) (he₂ : Convex.IsEdge P e₂ ∧ v ∈ e₂) (h01 : e₀ ≠ e₁)
    (h12 : e₁ ≠ e₂) (h20 : e₂ ≠ e₀) (hF₀ : Convex.IsFacet P F₀) (hF₁ : Convex.IsFacet P F₁)
    (hF₂ : Convex.IsFacet P F₂) (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂) (h20f : F₂ ≠ F₀)
    (hv0 : v ∈ F₀) (hv1 : v ∈ F₁) (hv2 : v ∈ F₂) (he0eq : e₀ = F₁ ∩ F₂)
    (he1eq : e₁ = F₂ ∩ F₀) (he2eq : e₂ = F₀ ∩ F₁) {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    (hu₀_norm : ‖u₀‖ = 1) (hu₀_mem : u₀ ∈ Convex.normalCone P F₀) (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) :
    (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20).polarDual =
      negSphericalTriangle (outerNormalTriangle hP hPint hv hF₀ hF₁ hF₂ h01f h12f h20f
        hv0 hv1 hv2 hu₀_norm hu₀_mem hu₁_norm hu₁_mem hu₂_norm hu₂_mem) := by
  obtain ⟨hA, hB, hC⟩ := polarDual_vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20
    hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 he0eq he1eq he2eq hu₀_norm hu₀_mem hu₁_norm hu₁_mem
    hu₂_norm hu₂_mem
  ext1 <;> apply Subtype.ext <;> first | exact hA | exact hB | exact hC

/-- **Outer normal triangle duality**: the outer normal triangle at `v` is skew iff `v` is a
skew vertex of `P`. -/
theorem isSkew_outerNormalTriangle_iff_isSkewVertex
    {P F₀ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ P.extremePoints ℝ)
    (hF₀ : Convex.IsFacet P F₀) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (h01f : F₀ ≠ F₁) (h12f : F₁ ≠ F₂) (h20f : F₂ ≠ F₀) (hv0 : v ∈ F₀) (hv1 : v ∈ F₁)
    (hv2 : v ∈ F₂) {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (hu₀_norm : ‖u₀‖ = 1)
    (hu₀_mem : u₀ ∈ Convex.normalCone P F₀) (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_mem : u₁ ∈ Convex.normalCone P F₁) (hu₂_norm : ‖u₂‖ = 1)
    (hu₂_mem : u₂ ∈ Convex.normalCone P F₂) :
    (outerNormalTriangle hP hPint hv hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2
      hu₀_norm hu₀_mem hu₁_norm hu₁_mem hu₂_norm hu₂_mem).IsSkew ↔ IsSkewVertex P v := by
  obtain ⟨he₀, he₁, he₂, h01, h12, h20, -⟩ := exists_three_edges_of_isSimplePolytope hP hPint hv
    h01f h12f h20f (facets_eq_triple_of_mem hP hPint hv hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2)
  rw [isSkewVertex_iff_isSkew hP hPint hv he₀ he₁ he₂ h01 h12 h20,
    ← (vertexSphericalTriangle hP hPint hv he₀ he₁ he₂ h01 h12 h20).isSkew_polarDual_iff,
    polarDual_vertexSphericalTriangle_eq_neg_outerNormalTriangle hP hPint hv he₀ he₁ he₂
      h01 h12 h20 hF₀ hF₁ hF₂ h01f h12f h20f hv0 hv1 hv2 rfl rfl rfl
      hu₀_norm hu₀_mem hu₁_norm hu₁_mem hu₂_norm hu₂_mem,
    SphericalTriangle.isSkew_def, SphericalTriangle.isSkew_def, negSphericalTriangle_isNice_iff]

end SimplePolytopeVertexLink

end Papers.arxiv_2406_01773
