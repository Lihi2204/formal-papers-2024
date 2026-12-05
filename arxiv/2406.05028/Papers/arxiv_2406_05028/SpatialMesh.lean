module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bespalov, Dirk Praetorius, Thomas
   Round, Andrey Savinov, "Goal-Oriented Error Estimation and Adaptivity for Stochastic
   Collocation FEM", arXiv:2406.05028, https://arxiv.org/abs/2406.05028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05028.ProblemFormulation
public import Papers.arxiv_2406_05028.SpatialMeshNVB

import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Conforming 2D Simplicial Meshes and Newest Vertex Bisection Transport (Section 3.1)

This module formalizes conforming 2D simplicial triangulations `SimplicialMesh2D` (and their
`Geometry.SimplicialComplex` bridge) together with transported 5-mode edge-trace, facet dichotomy,
facet cover, and vertex inclusion theorems for valid newest vertex bisection (NVB) refinements of
arbitrary triangles, preparing `SpatialMeshRefine.lean`.

## Main declarations

* `Papers.arxiv_2406_05028.SimplicialMesh2D`: conforming 2D simplicial triangulation of an open
  planar domain `D`, with `vertices`, `interiorVertices`, `edges`, and `toSimplicialComplex`.
* `Papers.arxiv_2406_05028.SimplicialMesh2D`: vertex-matching specialization
  `mem_triVertices_of_mem_vertices_of_mem_closedInterior`.
* `Papers.arxiv_2406_05028.nvbLeaves_trace_segment`, `nvbLeaves_facet_dichotomy`,
  `nvbLeaves_facet_cover`, and `nvbLeaves_triVertices_subset`: transported NVB geometric invariants
  on any affine triangle `T`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_05028

open Bornology Filter MeasureTheory Metric PaperLib Set TopologicalSpace

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Conforming 2D Simplicial Triangulations and Simplicial Complex Bridge -/

section ConformingMesh2D

/-- Conforming 2D simplicial triangulation of an open planar domain `D ⊆ ℝ²`. By convention,
`T.points 2` is the newest vertex and `{T.points 0, T.points 1}` is the reference edge of `T`. -/
structure SimplicialMesh2D (D : Opens Euc2) where
  /-- Finite set of nondegenerate affine triangles forming the mesh. -/
  mesh : Finset (Affine.Triangle ℝ Euc2)
  /-- Shape-regularity constant `σ`. -/
  σ : ℝ
  /-- Quasi-uniformity constant `Q`. -/
  Q : ℝ
  /-- Underlying `IsConformingMesh` property on `D`. -/
  conforming : FiniteElement.IsConformingMesh (D : Set Euc2) mesh σ Q
  /-- Vertex-to-vertex conformity: two cells intersect in the convex hull of shared vertices. -/
  vertexMatching : ∀ {T₁}, T₁ ∈ mesh → ∀ {T₂}, T₂ ∈ mesh →
    T₁.closedInterior ∩ T₂.closedInterior ⊆
      convexHull ℝ ((by classical exact
        ((Finset.univ.image T₁.points ∩ Finset.univ.image T₂.points : Finset Euc2) : Set Euc2)))

theorem vertexMatching_triVertices {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {T₁ T₂ : Affine.Triangle ℝ Euc2} (h₁ : T₁ ∈ T_b.mesh) (h₂ : T₂ ∈ T_b.mesh) :
    T₁.closedInterior ∩ T₂.closedInterior ⊆
      convexHull ℝ ((triVertices T₁ ∩ triVertices T₂ : Finset Euc2) : Set Euc2) := by
  classical
  refine (T_b.vertexMatching h₁ h₂).trans (le_of_eq (congrArg (convexHull ℝ) ?_))
  ext z
  simp [triVertices_def]

namespace SimplicialMesh2D

variable {D : Opens Euc2} (T_b : SimplicialMesh2D D)

/-- Set `𝒩_•` of all vertices of the triangulation `T_b`. -/
def vertices : Finset Euc2 :=
  @Finset.biUnion _ _ (Classical.decEq _) T_b.mesh triVertices

theorem vertices_def :
    T_b.vertices = @Finset.biUnion _ _ (Classical.decEq _) T_b.mesh triVertices := rfl

@[simp, grind =]
theorem mem_vertices_iff {ξ : Euc2} :
    ξ ∈ T_b.vertices ↔ ∃ T ∈ T_b.mesh, ξ ∈ triVertices T := by
  classical simp [vertices_def]

/-- Set `𝒩_• \ ∂D` of interior vertices of the triangulation `T_b`. -/
def interiorVertices : Finset Euc2 :=
  @Finset.filter _ (· ∉ frontier (D : Set Euc2)) (Classical.decPred _) T_b.vertices

theorem interiorVertices_def :
    T_b.interiorVertices =
      @Finset.filter _ (· ∉ frontier (D : Set Euc2)) (Classical.decPred _) T_b.vertices := rfl

@[simp, grind =]
theorem mem_interiorVertices_iff {ξ : Euc2} :
    ξ ∈ T_b.interiorVertices ↔ ξ ∈ T_b.vertices ∧ ξ ∉ frontier (D : Set Euc2) := by
  classical simp [interiorVertices_def]

/-- Every interior vertex of `T_b` lies in the open domain `D`. -/
theorem interiorVertices_subset_domain :
    ∀ ξ ∈ T_b.interiorVertices, ξ ∈ (D : Set Euc2) := by
  intro ξ hξ
  rw [mem_interiorVertices_iff, mem_vertices_iff] at hξ
  obtain ⟨⟨T, hT, hξT⟩, hnotfr⟩ := hξ
  have hcl : ξ ∈ closure (D : Set Euc2) := by
    refine T_b.conforming.closedInterior_subset_closure hT ?_
    rw [← convexHull_triVertices]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hξT)
  by_contra hnotD
  exact hnotfr ⟨hcl, by rwa [D.isOpen.interior_eq]⟩

/-- Set of 2-element edges `{u, w}` of triangles in `T_b.mesh`. -/
def edges : Finset (Finset Euc2) :=
  @Finset.biUnion _ _ (Classical.decEq _) T_b.mesh fun T ↦ (triVertices T).powersetCard 2

theorem edges_def :
    T_b.edges =
      @Finset.biUnion _ _ (Classical.decEq _) T_b.mesh
        fun T ↦ (triVertices T).powersetCard 2 := rfl

@[simp, grind =]
theorem mem_edges_iff {e : Finset Euc2} :
    e ∈ T_b.edges ↔ ∃ T ∈ T_b.mesh, e ⊆ triVertices T ∧ e.card = 2 := by
  classical simp [edges_def, Finset.mem_powersetCard]

/-- Canonical `Geometry.SimplicialComplex` generated by the facets `T_b.mesh.image triVertices`. -/
def toSimplicialComplex : Geometry.SimplicialComplex ℝ Euc2 where
  faces := {s : Finset Euc2 | s.Nonempty ∧ ∃ T ∈ T_b.mesh, s ⊆ triVertices T}
  isRelLowerSet_faces := by
    rintro s ⟨hsne, T, hT, hsT⟩
    exact ⟨hsne, fun t hts htne ↦ ⟨htne, T, hT, hts.trans hsT⟩⟩
  indep := by
    rintro s ⟨_, T, _, hsT⟩
    have hrange : (triVertices T : Set Euc2) = Set.range T.points := coe_triVertices T
    exact (T.independent.range).mono ((Finset.coe_subset.mpr hsT).trans hrange.le)
  inter_subset_convexHull := by
    classical
    rintro s₁ s₂ ⟨_, T₁, hT₁, hs₁⟩ ⟨_, T₂, hT₂, hs₂⟩ x ⟨hx₁, hx₂⟩
    have hrange₁ : AffineIndepOn ℝ id (triVertices T₁ : Set Euc2) :=
      (T₁.independent.range).mono (coe_triVertices T₁).le
    have hrange₂ : AffineIndepOn ℝ id (triVertices T₂ : Set Euc2) :=
      (T₂.independent.range).mono (coe_triVertices T₂).le
    have hxT₁ : x ∈ T₁.closedInterior := by
      rw [← convexHull_triVertices]
      exact convexHull_mono (Finset.coe_subset.mpr hs₁) hx₁
    have hxT₂ : x ∈ T₂.closedInterior := by
      rw [← convexHull_triVertices]
      exact convexHull_mono (Finset.coe_subset.mpr hs₂) hx₂
    have hxT : x ∈ convexHull ℝ ((triVertices T₁ ∩ triVertices T₂ : Finset Euc2) : Set Euc2) :=
      vertexMatching_triVertices T_b hT₁ hT₂ ⟨hxT₁, hxT₂⟩
    have hsub₁ : triVertices T₁ ∩ triVertices T₂ ⊆ triVertices T₁ := Finset.inter_subset_left
    have hsub₂ : triVertices T₁ ∩ triVertices T₂ ⊆ triVertices T₂ := Finset.inter_subset_right
    have hind_int : AffineIndepOn ℝ id ((triVertices T₁ ∩ triVertices T₂ : Finset Euc2) :
        Set Euc2) :=
      hrange₁.mono (Finset.coe_subset.mpr hsub₁)
    have hgl := hind_int.convexHull_inter (s := triVertices T₁ ∩ triVertices T₂)
      (t₁ := s₁ ∩ (triVertices T₁ ∩ triVertices T₂))
      (t₂ := s₂ ∩ (triVertices T₁ ∩ triVertices T₂))
      Finset.inter_subset_right Finset.inter_subset_right
    have hx_s1 : x ∈ convexHull ℝ ((s₁ ∩ (triVertices T₁ ∩ triVertices T₂) : Finset Euc2) :
        Set Euc2) := by
      have h1 : convexHull ℝ (s₁ : Set Euc2) ∩
          convexHull ℝ ((triVertices T₁ ∩ triVertices T₂ : Finset Euc2) : Set Euc2) =
          convexHull ℝ ((s₁ ∩ (triVertices T₁ ∩ triVertices T₂) : Finset Euc2) : Set Euc2) := by
        rw [Finset.coe_inter (s₁ := s₁)]
        exact (hrange₁.convexHull_inter hs₁ hsub₁).symm
      rw [← h1]
      exact ⟨hx₁, hxT⟩
    have hx_s2 : x ∈ convexHull ℝ ((s₂ ∩ (triVertices T₁ ∩ triVertices T₂) : Finset Euc2) :
        Set Euc2) := by
      have h2 : convexHull ℝ (s₂ : Set Euc2) ∩
          convexHull ℝ ((triVertices T₁ ∩ triVertices T₂ : Finset Euc2) : Set Euc2) =
          convexHull ℝ ((s₂ ∩ (triVertices T₁ ∩ triVertices T₂) : Finset Euc2) : Set Euc2) := by
        rw [Finset.coe_inter (s₁ := s₂)]
        exact (hrange₂.convexHull_inter hs₂ hsub₂).symm
      rw [← h2]
      exact ⟨hx₂, hxT⟩
    have hxeq : x ∈ convexHull ℝ (((s₁ ∩ (triVertices T₁ ∩ triVertices T₂)) ∩
        (s₂ ∩ (triVertices T₁ ∩ triVertices T₂)) : Finset Euc2) : Set Euc2) := by
      rw [Finset.coe_inter (s₁ := s₁ ∩ (triVertices T₁ ∩ triVertices T₂)), hgl]
      exact ⟨hx_s1, hx_s2⟩
    refine convexHull_mono ?_ hxeq
    rw [← Finset.coe_inter]
    exact Finset.coe_subset.mpr fun z hz ↦ by
      simp only [Finset.mem_inter] at hz ⊢
      exact ⟨hz.1.1, hz.2.1⟩

@[simp, grind =]
theorem mem_toSimplicialComplex_faces_iff {s : Finset Euc2} :
    s ∈ T_b.toSimplicialComplex.faces ↔ s.Nonempty ∧ ∃ T ∈ T_b.mesh, s ⊆ triVertices T :=
  Iff.rfl

@[simp]
theorem toSimplicialComplex_vertices :
    T_b.toSimplicialComplex.vertices = (T_b.vertices : Set Euc2) := by
  ext v
  simp [Geometry.SimplicialComplex.mem_vertices, mem_toSimplicialComplex_faces_iff,
    mem_vertices_iff]

@[simp]
theorem toSimplicialComplex_space :
    T_b.toSimplicialComplex.space = closure (D : Set Euc2) := by
  rw [← T_b.conforming.iUnion_closedInterior]
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff, mem_toSimplicialComplex_faces_iff,
    Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨_, T, hT, hsT⟩, hxs⟩
    refine ⟨T, hT, ?_⟩
    rw [← convexHull_triVertices]
    exact convexHull_mono (Finset.coe_subset.mpr hsT) hxs
  · rintro ⟨T, hT, hxT⟩
    refine ⟨triVertices T, ⟨triVertices_nonempty T, T, hT, Finset.Subset.rfl⟩, ?_⟩
    rwa [convexHull_triVertices]

/-- In any conforming mesh `T_b`, a mesh vertex lying in `T.closedInterior` (`T ∈ T_b.mesh`)
must be a vertex of `T`. -/
theorem mem_triVertices_of_mem_vertices_of_mem_closedInterior
    {ξ : Euc2} {T : Affine.Triangle ℝ Euc2} (hξ : ξ ∈ T_b.vertices) (hT : T ∈ T_b.mesh)
    (hx : ξ ∈ T.closedInterior) : ξ ∈ triVertices T := by
  classical
  obtain ⟨T', hT', hξT'⟩ := T_b.mem_vertices_iff.mp hξ
  have hx' : ξ ∈ T'.closedInterior := by
    rw [← convexHull_triVertices]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hξT')
  have hmatch : ξ ∈ convexHull ℝ ((triVertices T ∩ triVertices T' : Finset Euc2) : Set Euc2) :=
    vertexMatching_triVertices T_b hT hT' ⟨hx, hx'⟩
  have hinter_ne : (triVertices T ∩ triVertices T').Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨ξ, hmatch⟩
  have hinter_face : (triVertices T ∩ triVertices T') ∈ T_b.toSimplicialComplex.faces :=
    (T_b.mem_toSimplicialComplex_faces_iff).mpr ⟨hinter_ne, T, hT, Finset.inter_subset_left⟩
  have hsing_face : ({ξ} : Finset Euc2) ∈ T_b.toSimplicialComplex.faces :=
    (T_b.mem_toSimplicialComplex_faces_iff).mpr
      ⟨Finset.singleton_nonempty ξ, T', hT', Finset.singleton_subset_iff.mpr hξT'⟩
  obtain ⟨t, ht_face, htsub, hξ_int⟩ :=
    T_b.toSimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hinter_face hmatch
  have hξ_sing : ξ ∈ intrinsicInterior ℝ (convexHull ℝ (({ξ} : Finset Euc2) : Set Euc2)) := by
    simp [intrinsicInterior_singleton]
  have heq : ({ξ} : Finset Euc2) = t :=
    T_b.toSimplicialComplex.eq_of_mem_intrinsicInterior hsing_face ht_face hξ_sing hξ_int
  have hmem : ξ ∈ t := by rw [← heq]; simp
  exact Finset.inter_subset_left (htsub hmem)

end SimplicialMesh2D

end ConformingMesh2D

/-! ### 2. Transported 5-Mode NVB Geometry (`EdgeTrace`, Facet Dichotomy, and Facet Cover) -/

section NVBTransport

private lemma nv_seg_j0 {x : Euc2}
    (hx : x ∈ segment ℝ (FiniteElement.TaylorHood.vec2 0 2)
      (FiniteElement.TaylorHood.vec2 0 0)) :
    x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 := by
  rw [segment_eq_image] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one]
  exact ⟨by ring, by linarith, by linarith⟩

private lemma nv_seg_j1 {x : Euc2}
    (hx : x ∈ segment ℝ (FiniteElement.TaylorHood.vec2 2 0)
      (FiniteElement.TaylorHood.vec2 0 0)) :
    0 ≤ x 0 ∧ x 0 ≤ 2 ∧ x 1 = 0 := by
  rw [segment_eq_image] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one]
  exact ⟨by linarith, by linarith, by ring⟩

private lemma nv_seg_j2 {x : Euc2}
    (hx : x ∈ segment ℝ (FiniteElement.TaylorHood.vec2 2 0)
      (FiniteElement.TaylorHood.vec2 0 2)) :
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 2 := by
  rw [segment_eq_image] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one]
  exact ⟨by linarith, by linarith, by ring⟩

private lemma mem_seg_vec2 {a0 a1 b0 b1 x0 x1 t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {x : Euc2} (hx0 : x 0 = x0) (hx1 : x 1 = x1)
    (e0 : (1 - t) * a0 + t * b0 = x0) (e1 : (1 - t) * a1 + t * b1 = x1) :
    x ∈ segment ℝ (FiniteElement.TaylorHood.vec2 a0 a1)
      (FiniteElement.TaylorHood.vec2 b0 b1) := by
  rw [segment_eq_image]
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  ext c; fin_cases c <;> simp [hx0, hx1, e0, e1]

private lemma pt_vec2_eq {x : Euc2} {a b : ℝ} (h0 : x 0 = a) (h1 : x 1 = b) :
    x = FiniteElement.TaylorHood.vec2 a b := by
  ext c; fin_cases c <;> simp [h0, h1]

/-- Trace invariant for a subtriangle `U` along a coarse edge `segment ℝ p₀ p₁`: the intersection
`U.closedInterior ∩ segment ℝ p₀ p₁` is contained in the convex hull of a vertex subset
`s ⊆ triVertices U` drawn from `{∅, {p₀}, {m}, {p₁}, {p₀, m}, {m, p₁}}` (`split = true`)
or `s ⊆ {p₀, p₁}` (`split = false`). -/
def EdgeTrace (U : Affine.Triangle ℝ Euc2) (p₀ p₁ : Euc2) (split : Bool) : Prop :=
  by classical exact
    (∃ s : Finset Euc2, s ⊆ triVertices U ∧
      U.closedInterior ∩ segment ℝ p₀ p₁ ⊆ convexHull ℝ (s : Set Euc2) ∧
      if split then
        s = ∅ ∨ s = {p₀} ∨ s = {midpoint ℝ p₀ p₁} ∨ s = {p₁} ∨
          s = {p₀, midpoint ℝ p₀ p₁} ∨ s = {midpoint ℝ p₀ p₁, p₁}
      else
        s ⊆ ({p₀, p₁} : Finset Euc2))

private lemma segParam_inj {p₀ p₁ : Euc2} (hne : p₀ ≠ p₁) :
    Function.Injective (fun t : ℝ ↦ (1 - t) • p₀ + t • p₁) := by
  intro t₁ t₂ h
  have hdiff : (t₁ - t₂) • (p₁ - p₀) = 0 := by
    rw [sub_smul, smul_sub, smul_sub]
    have h' : (1 - t₁) • p₀ + t₁ • p₁ - ((1 - t₂) • p₀ + t₂ • p₁) = 0 := sub_eq_zero.mpr h
    rw [← h']
    module
  rcases smul_eq_zero.mp hdiff with h0 | h1
  · exact sub_eq_zero.mp h0
  · exact absurd (sub_eq_zero.mp h1).symm hne

private lemma mem_segment_left_mid {p₀ p₁ x : Euc2}
    (hx : x ∈ segment ℝ p₀ (midpoint ℝ p₀ p₁)) :
    ∃ t ∈ Icc (0 : ℝ) (1 / 2), x = (1 - t) • p₀ + t • p₁ := by
  rw [segment_eq_image] at hx
  rcases hx with ⟨u, ⟨hu0, hu1⟩, rfl⟩
  refine ⟨u / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div, smul_add]
  module

private lemma mem_segment_mid_right {p₀ p₁ x : Euc2}
    (hx : x ∈ segment ℝ (midpoint ℝ p₀ p₁) p₁) :
    ∃ t ∈ Icc (1 / 2 : ℝ) 1, x = (1 - t) • p₀ + t • p₁ := by
  rw [segment_eq_image] at hx
  rcases hx with ⟨u, ⟨hu0, hu1⟩, rfl⟩
  refine ⟨(1 + u) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div, smul_add]
  module

private lemma segParam_zero (p₀ p₁ : Euc2) :
    (1 - (0 : ℝ)) • p₀ + (0 : ℝ) • p₁ = p₀ := by simp

private lemma segParam_half (p₀ p₁ : Euc2) :
    (1 - (1 / 2 : ℝ)) • p₀ + (1 / 2 : ℝ) • p₁ = midpoint ℝ p₀ p₁ := by
  rw [midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div, smul_add]
  module

private lemma segParam_one (p₀ p₁ : Euc2) :
    (1 - (1 : ℝ)) • p₀ + (1 : ℝ) • p₁ = p₁ := by simp

private lemma mem_convexHull_finset_pair {a b : Euc2} :
    convexHull ℝ (({a, b} : Finset Euc2) : Set Euc2) = segment ℝ a b := by
  classical
  simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]

private lemma mem_convexHull_finset_singleton {a : Euc2} :
    convexHull ℝ (({a} : Finset Euc2) : Set Euc2) = {a} := by
  simp only [Finset.coe_singleton, convexHull_singleton]

/-- Two triangles satisfying compatible `EdgeTrace` modes along a nondegenerate edge
`segment ℝ p₀ p₁` intersect along that segment within the convex hull of their shared vertices. -/
theorem inter_segment_of_edgeTrace {p₀ p₁ : Euc2} (hne : p₀ ≠ p₁) {split : Bool}
    {U₁ U₂ : Affine.Triangle ℝ Euc2}
    (h₁ : EdgeTrace U₁ p₀ p₁ split) (h₂ : EdgeTrace U₂ p₀ p₁ split) :
    U₁.closedInterior ∩ U₂.closedInterior ∩ segment ℝ p₀ p₁ ⊆
      convexHull ℝ ((triVertices U₁ ∩ triVertices U₂ : Finset Euc2) : Set Euc2) := by
  classical
  rcases h₁ with ⟨s₁, hs₁V, hs₁C, hs₁T⟩
  rcases h₂ with ⟨s₂, hs₂V, hs₂C, hs₂T⟩
  intro x ⟨⟨hx₁, hx₂⟩, hxs⟩
  have hxc₁ : x ∈ convexHull ℝ (s₁ : Set Euc2) := hs₁C ⟨hx₁, hxs⟩
  have hxc₂ : x ∈ convexHull ℝ (s₂ : Set Euc2) := hs₂C ⟨hx₂, hxs⟩
  have hmem_s : ∀ {s : Finset Euc2}, s ⊆ triVertices U₁ → s ⊆ triVertices U₂ →
      x ∈ convexHull ℝ (s : Set Euc2) →
      x ∈ convexHull ℝ ((triVertices U₁ ∩ triVertices U₂ : Finset Euc2) : Set Euc2) :=
    fun ha hb hx ↦ convexHull_mono (by
      intro z hz; exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨ha hz, hb hz⟩)) hx
  have hmem_pt : ∀ {q : Euc2}, q ∈ s₁ → q ∈ s₂ → x = q →
      x ∈ convexHull ℝ ((triVertices U₁ ∩ triVertices U₂ : Finset Euc2) : Set Euc2) :=
    fun hq₁ hq₂ hxq ↦ hxq ▸ subset_convexHull ℝ _
      (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hs₁V hq₁, hs₂V hq₂⟩))
  have hinj := segParam_inj hne
  have hs_sub : ∀ {s : Finset Euc2}, s ⊆ ({p₀, p₁} : Finset Euc2) →
      s = ∅ ∨ s = {p₀} ∨ s = {p₁} ∨ s = {p₀, p₁} := fun {s} hs ↦ by
    by_cases hp0 : p₀ ∈ s <;> by_cases hp1 : p₁ ∈ s
    · right; right; right; exact Finset.Subset.antisymm hs fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
    · right; left; exact Finset.Subset.antisymm (fun z hz ↦ by
        have := hs hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact (hp1 hz).elim)
        (Finset.singleton_subset_iff.mpr hp0)
    · right; right; left; exact Finset.Subset.antisymm (fun z hz ↦ by
        have := hs hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact (hp0 hz).elim
        · exact Finset.mem_singleton_self _)
        (Finset.singleton_subset_iff.mpr hp1)
    · left; exact Finset.eq_empty_of_forall_notMem fun z hz ↦ by
        have := hs hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
  cases split
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs₁T hs₂T
    rcases hs_sub hs₁T with rfl | rfl | rfl | rfl
    · simp at hxc₁
    · rw [mem_convexHull_finset_singleton, Set.mem_singleton_iff] at hxc₁; subst hxc₁
      rcases hs_sub hs₂T with rfl | rfl | rfl | rfl
      · simp at hxc₂
      · exact hmem_pt (Finset.mem_singleton_self _) (Finset.mem_singleton_self _) rfl
      · rw [mem_convexHull_finset_singleton, Set.mem_singleton_iff] at hxc₂; exact (hne hxc₂).elim
      · exact hmem_pt (Finset.mem_singleton_self _) (Finset.mem_insert_self _ _) rfl
    · rw [mem_convexHull_finset_singleton, Set.mem_singleton_iff] at hxc₁; subst hxc₁
      rcases hs_sub hs₂T with rfl | rfl | rfl | rfl
      · simp at hxc₂
      · rw [mem_convexHull_finset_singleton, Set.mem_singleton_iff] at hxc₂
        exact (hne hxc₂.symm).elim
      · exact hmem_pt (Finset.mem_singleton_self _) (Finset.mem_singleton_self _) rfl
      · exact hmem_pt (Finset.mem_singleton_self _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) rfl
    · rcases hs_sub hs₂T with rfl | rfl | rfl | rfl
      · simp at hxc₂
      · rw [mem_convexHull_finset_singleton, Set.mem_singleton_iff] at hxc₂
        exact hmem_pt (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _) hxc₂
      · rw [mem_convexHull_finset_singleton, Set.mem_singleton_iff] at hxc₂
        exact hmem_pt (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_singleton_self _) hxc₂
      · exact hmem_s hs₁V hs₂V hxc₁
  · simp only [↓reduceIte] at hs₁T hs₂T
    set m := midpoint ℝ p₀ p₁
    have h0ne_half : p₀ ≠ m := fun h ↦ by
      have := hinj ((segParam_zero p₀ p₁).trans (h.trans (segParam_half p₀ p₁).symm))
      norm_num at this
    have h1ne_half : p₁ ≠ m := fun h ↦ by
      have := hinj ((segParam_one p₀ p₁).trans (h.trans (segParam_half p₀ p₁).symm))
      norm_num at this
    have hpt_not_right : p₀ ∉ segment ℝ m p₁ := fun h ↦ by
      obtain ⟨t, ht, hxt⟩ := mem_segment_mid_right h
      have := hinj ((segParam_zero p₀ p₁).trans hxt); linarith [ht.1]
    have hpt_not_left : p₁ ∉ segment ℝ p₀ m := fun h ↦ by
      obtain ⟨t, ht, hxt⟩ := mem_segment_left_mid h
      have := hinj ((segParam_one p₀ p₁).trans hxt); linarith [ht.2]
    rcases hs₁T with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hs₂T with rfl | rfl | rfl | rfl | rfl | rfl <;>
      try { simp at hxc₁ } <;> try { simp at hxc₂ }
    all_goals
      try rw [mem_convexHull_finset_singleton, Set.mem_singleton_iff] at hxc₁
      try rw [mem_convexHull_finset_singleton, Set.mem_singleton_iff] at hxc₂
      try rw [mem_convexHull_finset_pair] at hxc₁
      try rw [mem_convexHull_finset_pair] at hxc₂
    · exact hmem_pt (by simp) (by simp) hxc₁
    · subst hxc₁; exact (h0ne_half hxc₂).elim
    · subst hxc₁; exact (hne hxc₂).elim
    · subst hxc₁; exact hmem_pt (by simp) (by simp) rfl
    · subst hxc₁; exact (hpt_not_right hxc₂).elim
    · subst hxc₁; exact (h0ne_half.symm hxc₂).elim
    · exact hmem_pt (by simp) (by simp) hxc₁
    · subst hxc₁; exact (h1ne_half hxc₂.symm).elim
    · subst hxc₁; exact hmem_pt (by simp) (by simp) rfl
    · subst hxc₁; exact hmem_pt (by simp) (by simp) rfl
    · subst hxc₁; exact (hne.symm hxc₂).elim
    · subst hxc₁; exact (h1ne_half.symm hxc₂.symm).elim
    · exact hmem_pt (by simp) (by simp) hxc₁
    · subst hxc₁; exact (hpt_not_left hxc₂).elim
    · subst hxc₁; exact hmem_pt (by simp) (by simp) rfl
    · subst hxc₂; exact hmem_pt (by simp) (by simp) rfl
    · subst hxc₂; exact hmem_pt (by simp) (by simp) rfl
    · subst hxc₂; exact (hpt_not_left hxc₁).elim
    · exact hmem_s hs₁V hs₂V (by rw [mem_convexHull_finset_pair]; exact hxc₁)
    · obtain ⟨t₁, ht₁, hx₁'⟩ := mem_segment_left_mid hxc₁
      obtain ⟨t₂, ht₂, hx₂'⟩ := mem_segment_mid_right hxc₂
      have ht : t₁ = t₂ := hinj (hx₁'.symm.trans hx₂')
      have hth : t₁ = 1 / 2 := by linarith [ht₁.2, ht₂.1]
      have hxm : x = m := by rw [hx₁', hth, segParam_half]
      exact hmem_pt (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (Finset.mem_insert_self _ _) hxm
    · subst hxc₂; exact (hpt_not_right hxc₁).elim
    · subst hxc₂; exact hmem_pt (by simp) (by simp) rfl
    · subst hxc₂; exact hmem_pt (by simp) (by simp) rfl
    · obtain ⟨t₁, ht₁, hx₁'⟩ := mem_segment_mid_right hxc₁
      obtain ⟨t₂, ht₂, hx₂'⟩ := mem_segment_left_mid hxc₂
      have ht : t₁ = t₂ := hinj (hx₁'.symm.trans hx₂')
      have hth : t₁ = 1 / 2 := by linarith [ht₁.1, ht₂.2]
      have hxm : x = m := by rw [hx₁', hth, segParam_half]
      exact hmem_pt (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hxm
    · exact hmem_s hs₁V hs₂V (by rw [mem_convexHull_finset_pair]; exact hxc₁)

/-- `EdgeTrace` is preserved under affine equivalences of `ℝ²`. -/
theorem edgeTrace_map {U : Affine.Triangle ℝ Euc2} {p₀ p₁ : Euc2} {split : Bool}
    (Φ : Euc2 ≃ᵃ[ℝ] Euc2) (h : EdgeTrace U p₀ p₁ split) :
    EdgeTrace (U.map Φ.toAffineMap Φ.injective) (Φ p₀) (Φ p₁) split := by
  classical
  rcases h with ⟨s, hsV, hsC, hsT⟩
  refine ⟨s.image Φ, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have : Φ x ∈ Φ '' (triVertices U : Set Euc2) := Set.mem_image_of_mem _ (hsV hx)
    rw [← triVertices_map_set] at this
    exact Finset.mem_coe.mp this
  · rw [U.closedInterior_map (f := Φ.toAffineMap) Φ.injective,
      segment_eq_image (𝕜 := ℝ) (x := Φ p₀) (y := Φ p₁), image_affine_param_eq Φ p₀ p₁ (Icc 0 1)]
    simp only [AffineEquiv.coe_toAffineMap, ← segment_eq_image, ← Set.image_inter Φ.injective]
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hsC hx
    have himg := AffineMap.image_convexHull Φ.toAffineMap (s : Set Euc2)
    rw [AffineEquiv.coe_toAffineMap] at himg
    have hcoe : ((s.image Φ : Finset Euc2) : Set Euc2) = Φ '' (s : Set Euc2) := by
      ext y; simp
    rw [hcoe, ← himg]
    exact Set.mem_image_of_mem _ hx'
  · have hmid : Φ (midpoint ℝ p₀ p₁) = midpoint ℝ (Φ p₀) (Φ p₁) :=
      Φ.toAffineMap.map_midpoint p₀ p₁
    cases split
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsT ⊢
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have := hsT hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    · simp only [↓reduceIte] at hsT ⊢
      rcases hsT with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (Or.inl (by simp [hmid])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [hmid])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [hmid])))))

private lemma mkET_empty {U : Affine.Triangle ℝ Euc2} {p₀ p₁ : Euc2} {split : Bool}
    (hem : ∀ x ∈ U.closedInterior, x ∈ segment ℝ p₀ p₁ → False) :
    EdgeTrace U p₀ p₁ split := by
  classical
  refine ⟨∅, Finset.empty_subset _, fun x ⟨hx1, hx2⟩ ↦ (hem x hx1 hx2).elim, ?_⟩
  cases split <;> simp

private lemma mkET_pt {U : Affine.Triangle ℝ Euc2} {p₀ p₁ q : Euc2} {split : Bool}
    (hq : q ∈ triVertices U) (h0 : split = false → q = p₀ ∨ q = p₁)
    (h1 : split = true → q = p₀ ∨ q = midpoint ℝ p₀ p₁ ∨ q = p₁)
    (hsub : ∀ x ∈ U.closedInterior, x ∈ segment ℝ p₀ p₁ → x = q) :
    EdgeTrace U p₀ p₁ split := by
  classical
  refine ⟨{q}, Finset.singleton_subset_iff.mpr hq, fun x ⟨hx1, hx2⟩ ↦ ?_, ?_⟩
  · rw [hsub x hx1 hx2, Finset.coe_singleton, convexHull_singleton]
    exact Set.mem_singleton q
  · cases split
    · simpa [Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] using h0 rfl
    · simp only [↓reduceIte]
      rcases h1 rfl with rfl | rfl | rfl <;> simp

private lemma mkET_unsplit {U : Affine.Triangle ℝ Euc2} {p₀ p₁ : Euc2}
    (h0 : p₀ ∈ triVertices U) (h1 : p₁ ∈ triVertices U)
    (hsub : ∀ x ∈ U.closedInterior, x ∈ segment ℝ p₀ p₁ → x ∈ segment ℝ p₀ p₁) :
    EdgeTrace U p₀ p₁ false := by
  classical
  refine ⟨{p₀, p₁}, fun z hz ↦ ?_, fun x ⟨hx1, hx2⟩ ↦ ?_, by simp⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
    exact hsub x hx1 hx2

private lemma mkET_split {U : Affine.Triangle ℝ Euc2} {p₀ p₁ a b : Euc2}
    (ha : a ∈ triVertices U) (hb : b ∈ triVertices U)
    (h1 : ({a, b} : Finset Euc2) = {p₀, midpoint ℝ p₀ p₁} ∨
      ({a, b} : Finset Euc2) = {midpoint ℝ p₀ p₁, p₁})
    (hsub : ∀ x ∈ U.closedInterior, x ∈ segment ℝ p₀ p₁ → x ∈ segment ℝ a b) :
    EdgeTrace U p₀ p₁ true := by
  classical
  refine ⟨{a, b}, fun z hz ↦ ?_, fun x ⟨hx1, hx2⟩ ↦ ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
    exact hsub x hx1 hx2
  · simp only [↓reduceIte]
    rcases h1 with hL | hR
    · right; right; right; right; left; exact hL
    · right; right; right; right; right; exact hR

private lemma nv_tri_v (T : Affine.Triangle ℝ Euc2) (i : Fin 3) (a b : ℝ)
    (h : T.points i = FiniteElement.TaylorHood.vec2 a b) :
    FiniteElement.TaylorHood.vec2 a b ∈ triVertices T :=
  mem_triVertices_iff.mpr ⟨i, h⟩

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private lemma nv_mid_02_00 :
    midpoint ℝ (FiniteElement.TaylorHood.vec2 0 2) (FiniteElement.TaylorHood.vec2 0 0) =
      FiniteElement.TaylorHood.vec2 0 1 := by
  ext c; fin_cases c <;> simp [midpoint_eq_smul_add]

private lemma nv_mid_20_00 :
    midpoint ℝ (FiniteElement.TaylorHood.vec2 2 0) (FiniteElement.TaylorHood.vec2 0 0) =
      FiniteElement.TaylorHood.vec2 1 0 := by
  ext c; fin_cases c <;> simp [midpoint_eq_smul_add]

private lemma nv_mid_20_02 :
    midpoint ℝ (FiniteElement.TaylorHood.vec2 2 0) (FiniteElement.TaylorHood.vec2 0 2) =
      FiniteElement.TaylorHood.vec2 1 1 := by
  ext c; fin_cases c <;> simp [midpoint_eq_smul_add]

private lemma nvRefTri_fv0 : facetVerts nvRefTri 0 =
    (FiniteElement.TaylorHood.vec2 0 2, FiniteElement.TaylorHood.vec2 0 0) := by simp
private lemma nvRefTri_fv1 : facetVerts nvRefTri 1 =
    (FiniteElement.TaylorHood.vec2 2 0, FiniteElement.TaylorHood.vec2 0 0) := by simp
private lemma nvRefTri_fv2 : facetVerts nvRefTri 2 =
    (FiniteElement.TaylorHood.vec2 2 0, FiniteElement.TaylorHood.vec2 0 2) := by simp

private lemma nvRefTri_trace_segment {bRef bLeft bRight : Bool}
    (hv : NVBValidBools bRef bLeft bRight) {U : Affine.Triangle ℝ Euc2}
    (hU : U ∈ nvbLeaves nvRefTri (nvbTreeOfBools bRef bLeft bRight)) (j : Fin 3) :
    EdgeTrace U (facetVerts nvRefTri j).1 (facetVerts nvRefTri j).2
      (match j with | 0 => bRight | 1 => bLeft | 2 => bRef) := by
  have v20_ref := nv_tri_v nvRefTri 0 2 0 (by simp)
  have v02_ref := nv_tri_v nvRefTri 1 0 2 (by simp)
  have v00_ref := nv_tri_v nvRefTri 2 0 0 (by simp)
  have v00_L1 := nv_tri_v nvL1 0 0 0 (by simp [nvL1_points])
  have v20_L1 := nv_tri_v nvL1 1 2 0 (by simp [nvL1_points])
  have v11_L1 := nv_tri_v nvL1 2 1 1 (by simp [nvL1_points])
  have v02_R1 := nv_tri_v nvR1 0 0 2 (by simp [nvR1_points])
  have v00_R1 := nv_tri_v nvR1 1 0 0 (by simp [nvR1_points])
  have v11_R1 := nv_tri_v nvR1 2 1 1 (by simp [nvR1_points])
  have v11_LL := nv_tri_v nvLL 0 1 1 (by simp [nvLL_points])
  have v00_LL := nv_tri_v nvLL 1 0 0 (by simp [nvLL_points])
  have v10_LL := nv_tri_v nvLL 2 1 0 (by simp [nvLL_points])
  have v20_LR := nv_tri_v nvLR 0 2 0 (by simp [nvLR_points])
  have v11_LR := nv_tri_v nvLR 1 1 1 (by simp [nvLR_points])
  have v10_LR := nv_tri_v nvLR 2 1 0 (by simp [nvLR_points])
  have v11_RL := nv_tri_v nvRL 0 1 1 (by simp [nvRL_points])
  have v02_RL := nv_tri_v nvRL 1 0 2 (by simp [nvRL_points])
  have v01_RL := nv_tri_v nvRL 2 0 1 (by simp [nvRL_points])
  have v00_RR := nv_tri_v nvRR 0 0 0 (by simp [nvRR_points])
  have v11_RR := nv_tri_v nvRR 1 1 1 (by simp [nvRR_points])
  have v01_RR := nv_tri_v nvRR 2 0 1 (by simp [nvRR_points])
  have t0_ref := mkET_unsplit v02_ref v00_ref fun _ _ hx ↦ hx
  have t1_ref := mkET_unsplit v20_ref v00_ref fun _ _ hx ↦ hx
  have t2_ref := mkET_unsplit v20_ref v02_ref fun _ _ hx ↦ hx
  have t0_L : ∀ {U : Affine.Triangle ℝ Euc2} {split : Bool},
      (∀ x ∈ U.closedInterior, 0 ≤ x 1 ∧ x 1 ≤ x 0) →
      FiniteElement.TaylorHood.vec2 0 0 ∈ triVertices U →
      EdgeTrace U (FiniteElement.TaylorHood.vec2 0 2)
        (FiniteElement.TaylorHood.vec2 0 0) split := fun hU0 hpt ↦
    mkET_pt hpt (fun _ ↦ Or.inr rfl) (fun _ ↦ Or.inr (Or.inr rfl)) fun x hxU hxs ↦
      let ⟨_, _⟩ := hU0 x hxU; let ⟨c, _, _⟩ := nv_seg_j0 hxs; pt_vec2_eq c (by linarith)
  have t0_LR : ∀ {split : Bool},
      EdgeTrace nvLR (FiniteElement.TaylorHood.vec2 0 2)
        (FiniteElement.TaylorHood.vec2 0 0) split :=
    mkET_empty fun x hxU hxs ↦ by
      have ⟨_, _⟩ := (mem_nvLR_closedInterior_iff x).mp hxU
      have ⟨_, _, _⟩ := nv_seg_j0 hxs; linarith
  have t1_R : ∀ {U : Affine.Triangle ℝ Euc2} {split : Bool},
      (∀ x ∈ U.closedInterior, 0 ≤ x 0 ∧ x 0 ≤ x 1) →
      FiniteElement.TaylorHood.vec2 0 0 ∈ triVertices U →
      EdgeTrace U (FiniteElement.TaylorHood.vec2 2 0)
        (FiniteElement.TaylorHood.vec2 0 0) split := fun hU0 hpt ↦
    mkET_pt hpt (fun _ ↦ Or.inr rfl) (fun _ ↦ Or.inr (Or.inr rfl)) fun x hxU hxs ↦
      let ⟨_, _⟩ := hU0 x hxU; let ⟨_, _, c⟩ := nv_seg_j1 hxs; pt_vec2_eq (by linarith) c
  have t1_RL : ∀ {split : Bool},
      EdgeTrace nvRL (FiniteElement.TaylorHood.vec2 2 0)
        (FiniteElement.TaylorHood.vec2 0 0) split :=
    mkET_empty fun x hxU hxs ↦ by
      have ⟨_, _, _⟩ := (mem_nvRL_closedInterior_iff x).mp hxU
      have ⟨_, _, _⟩ := nv_seg_j1 hxs; linarith
  have t2_L1 : EdgeTrace nvL1 (FiniteElement.TaylorHood.vec2 2 0)
      (FiniteElement.TaylorHood.vec2 0 2) true :=
    mkET_split v20_L1 v11_L1 (Or.inl (by simp [nv_mid_20_02])) fun x hxU hxs ↦ by
      have ⟨_, h1, _⟩ := (mem_nvL1_closedInterior_iff x).mp hxU
      have ⟨_, _, hsum⟩ := nv_seg_j2 hxs
      exact mem_seg_vec2 (t := 2 - x 0) (by linarith) (by linarith) rfl rfl (by ring) (by linarith)
  have t2_R1 : EdgeTrace nvR1 (FiniteElement.TaylorHood.vec2 2 0)
      (FiniteElement.TaylorHood.vec2 0 2) true :=
    mkET_split v11_R1 v02_R1 (Or.inr (by simp [nv_mid_20_02])) fun x hxU hxs ↦ by
      have ⟨_, h1, _⟩ := (mem_nvR1_closedInterior_iff x).mp hxU
      have ⟨_, _, hsum⟩ := nv_seg_j2 hxs
      exact mem_seg_vec2 (t := 1 - x 0) (by linarith) (by linarith) rfl rfl (by ring) (by linarith)
  have t2_LL : EdgeTrace nvLL (FiniteElement.TaylorHood.vec2 2 0)
      (FiniteElement.TaylorHood.vec2 0 2) true :=
    mkET_pt v11_LL (fun h ↦ absurd h (by decide)) (fun _ ↦ Or.inr (Or.inl nv_mid_20_02.symm))
      fun x hxU hxs ↦ by
        have ⟨_, _, _⟩ := (mem_nvLL_closedInterior_iff x).mp hxU
        have ⟨_, _, _⟩ := nv_seg_j2 hxs; exact pt_vec2_eq (by linarith) (by linarith)
  have t2_LR : EdgeTrace nvLR (FiniteElement.TaylorHood.vec2 2 0)
      (FiniteElement.TaylorHood.vec2 0 2) true :=
    mkET_split v20_LR v11_LR (Or.inl (by simp [nv_mid_20_02])) fun x hxU hxs ↦ by
      have ⟨_, _, _⟩ := (mem_nvLR_closedInterior_iff x).mp hxU
      have ⟨_, _, _⟩ := nv_seg_j2 hxs
      exact mem_seg_vec2 (t := 2 - x 0) (by linarith) (by linarith) rfl rfl (by ring) (by linarith)
  have t2_RL : EdgeTrace nvRL (FiniteElement.TaylorHood.vec2 2 0)
      (FiniteElement.TaylorHood.vec2 0 2) true :=
    mkET_split v11_RL v02_RL (Or.inr (by simp [nv_mid_20_02])) fun x hxU hxs ↦ by
      have ⟨_, _, _⟩ := (mem_nvRL_closedInterior_iff x).mp hxU
      have ⟨_, _, _⟩ := nv_seg_j2 hxs
      exact mem_seg_vec2 (t := 1 - x 0) (by linarith) (by linarith) rfl rfl (by ring) (by linarith)
  have t2_RR : EdgeTrace nvRR (FiniteElement.TaylorHood.vec2 2 0)
      (FiniteElement.TaylorHood.vec2 0 2) true :=
    mkET_pt v11_RR (fun h ↦ absurd h (by decide)) (fun _ ↦ Or.inr (Or.inl nv_mid_20_02.symm))
      fun x hxU hxs ↦ by
        have ⟨_, _, _⟩ := (mem_nvRR_closedInterior_iff x).mp hxU
        have ⟨_, _, _⟩ := nv_seg_j2 hxs; exact pt_vec2_eq (by linarith) (by linarith)
  have t0_R1 := mkET_unsplit v02_R1 v00_R1 fun _ _ hx ↦ hx
  have t0_RL : EdgeTrace nvRL (FiniteElement.TaylorHood.vec2 0 2)
      (FiniteElement.TaylorHood.vec2 0 0) true :=
    mkET_split v02_RL v01_RL (Or.inl (by rw [nv_mid_02_00])) fun x hxU hxs ↦ by
      have ⟨_, _, _⟩ := (mem_nvRL_closedInterior_iff x).mp hxU
      have ⟨hx0, _, _⟩ := nv_seg_j0 hxs
      exact mem_seg_vec2 (t := 2 - x 1) (by linarith) (by linarith) hx0 rfl (by ring) (by ring)
  have t0_RR : EdgeTrace nvRR (FiniteElement.TaylorHood.vec2 0 2)
      (FiniteElement.TaylorHood.vec2 0 0) true :=
    mkET_split v01_RR v00_RR (Or.inr (by rw [nv_mid_02_00])) fun x hxU hxs ↦ by
      have ⟨_, _, _⟩ := (mem_nvRR_closedInterior_iff x).mp hxU
      have ⟨hx0, _, _⟩ := nv_seg_j0 hxs
      exact mem_seg_vec2 (t := 1 - x 1) (by linarith) (by linarith) hx0 rfl (by ring) (by ring)
  have t1_L1 := mkET_unsplit v20_L1 v00_L1 fun _ _ hx ↦ hx
  have t1_LR : EdgeTrace nvLR (FiniteElement.TaylorHood.vec2 2 0)
      (FiniteElement.TaylorHood.vec2 0 0) true :=
    mkET_split v20_LR v10_LR (Or.inl (by rw [nv_mid_20_00])) fun x hxU hxs ↦ by
      have ⟨_, _, _⟩ := (mem_nvLR_closedInterior_iff x).mp hxU
      have ⟨_, _, hx1⟩ := nv_seg_j1 hxs
      exact mem_seg_vec2 (t := 2 - x 0) (by linarith) (by linarith) rfl hx1 (by ring) (by ring)
  have t1_LL : EdgeTrace nvLL (FiniteElement.TaylorHood.vec2 2 0)
      (FiniteElement.TaylorHood.vec2 0 0) true :=
    mkET_split v10_LL v00_LL (Or.inr (by rw [nv_mid_20_00])) fun x hxU hxs ↦ by
      have ⟨_, _, _⟩ := (mem_nvLL_closedInterior_iff x).mp hxU
      have ⟨_, _, hx1⟩ := nv_seg_j1 hxs
      exact mem_seg_vec2 (t := 1 - x 0) (by linarith) (by linarith) rfl hx1 (by ring) (by ring)
  have hL1_0 : ∀ x ∈ nvL1.closedInterior, 0 ≤ x 1 ∧ x 1 ≤ x 0 := fun x hx ↦
    ⟨((mem_nvL1_closedInterior_iff x).mp hx).1, ((mem_nvL1_closedInterior_iff x).mp hx).2.1⟩
  have hLL_0 : ∀ x ∈ nvLL.closedInterior, 0 ≤ x 1 ∧ x 1 ≤ x 0 := fun x hx ↦
    ⟨((mem_nvLL_closedInterior_iff x).mp hx).1, ((mem_nvLL_closedInterior_iff x).mp hx).2.1⟩
  have hR1_1 : ∀ x ∈ nvR1.closedInterior, 0 ≤ x 0 ∧ x 0 ≤ x 1 := fun x hx ↦
    ⟨((mem_nvR1_closedInterior_iff x).mp hx).1, ((mem_nvR1_closedInterior_iff x).mp hx).2.1⟩
  have hRR_1 : ∀ x ∈ nvRR.closedInterior, 0 ≤ x 0 ∧ x 0 ≤ x 1 := fun x hx ↦
    ⟨((mem_nvRR_closedInterior_iff x).mp hx).1, ((mem_nvRR_closedInterior_iff x).mp hx).2.1⟩
  rw [nvbValidBools_iff] at hv
  rcases bRef with _ | _ <;> rcases bLeft with _ | _ <;> rcases bRight with _ | _
  · rw [mem_nvbLeaves_nvbTreeOfBools_false] at hU
    subst hU; rcases fin3_cases j with rfl | rfl | rfl
    · exact t0_ref
    · exact t1_ref
    · exact t2_ref
  · exact absurd (hv (Or.inr rfl)) (by decide)
  · exact absurd (hv (Or.inl rfl)) (by decide)
  · exact absurd (hv (Or.inl rfl)) (by decide)
  · rw [mem_nvbLeaves_nvRefTri_tff] at hU
    rcases hU with rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    exacts [t0_L hL1_0 v00_L1, t1_L1, t2_L1, t0_R1, t1_R hR1_1 v00_R1, t2_R1]
  · rw [mem_nvbLeaves_nvRefTri_tft] at hU
    rcases hU with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    exacts [t0_L hL1_0 v00_L1, t1_L1, t2_L1, t0_RL, t1_RL, t2_RL, t0_RR, t1_R hRR_1 v00_RR, t2_RR]
  · rw [mem_nvbLeaves_nvRefTri_ttf] at hU
    rcases hU with (rfl | rfl) | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    exacts [t0_L hLL_0 v00_LL, t1_LL, t2_LL, t0_LR, t1_LR, t2_LR, t0_R1, t1_R hR1_1 v00_R1, t2_R1]
  · rw [mem_nvbLeaves_nvRefTri_ttt] at hU
    rcases hU with (rfl | rfl) | (rfl | rfl) <;> rcases fin3_cases j with rfl | rfl | rfl
    exacts [t0_L hLL_0 v00_LL, t1_LL, t2_LL, t0_LR, t1_LR, t2_LR, t0_RL, t1_RL, t2_RL,
      t0_RR, t1_R hRR_1 v00_RR, t2_RR]

theorem nvbLeaves_trace_segment (T : Affine.Triangle ℝ Euc2) {bRef bLeft bRight : Bool}
    (hv : NVBValidBools bRef bLeft bRight) {U : Affine.Triangle ℝ Euc2}
    (hU : U ∈ nvbLeaves T (nvbTreeOfBools bRef bLeft bRight)) (j : Fin 3) :
    EdgeTrace U (facetVerts T j).1 (facetVerts T j).2
      (match j with | 0 => bRight | 1 => bLeft | 2 => bRef) := by
  have hU' := hU
  rw [← map_nvRefTri_nvChart T, mem_nvbLeaves_map_iff] at hU'
  obtain ⟨V, hV, rfl⟩ := hU'
  have htr := edgeTrace_map (nvChart T) (nvRefTri_trace_segment hv hV j)
  have hf1 : (facetVerts T j).1 = nvChart T (facetVerts nvRefTri j).1 := by
    fin_cases j <;> exact (nvChart_apply_vertex T _).symm
  have hf2 : (facetVerts T j).2 = nvChart T (facetVerts nvRefTri j).2 := by
    fin_cases j <;> exact (nvChart_apply_vertex T _).symm
  rwa [← hf1, ← hf2] at htr

private lemma mem_interior_nvRefTri_iff (x : Euc2) :
    x ∈ interior nvRefTri.closedInterior ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 2 := by
  constructor
  · intro hx
    obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hd0 : 0 < r / 4 := by positivity
    have hstep : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ (r / 4) ^ 2 →
        x + FiniteElement.TaylorHood.vec2 a b ∈ nvRefTri.closedInterior := fun a b hab ↦ by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖FiniteElement.TaylorHood.vec2 a b‖ ^ 2 < r ^ 2 := by
        rw [FiniteElement.TaylorHood.norm_vec2_sq]; nlinarith
      nlinarith [norm_nonneg (FiniteElement.TaylorHood.vec2 a b)]
    have h1 := (mem_nvRefTri_closedInterior_iff _).mp (hstep (-(r / 4)) 0 (by nlinarith))
    have h2 := (mem_nvRefTri_closedInterior_iff _).mp (hstep 0 (-(r / 4)) (by nlinarith))
    have h3 := (mem_nvRefTri_closedInterior_iff _).mp (hstep (r / 4) 0 (by nlinarith))
    simp only [PiLp.add_apply, FiniteElement.TaylorHood.vec2_zero,
      FiniteElement.TaylorHood.vec2_one, add_zero] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, hsum⟩
    let O : Set Euc2 := {y | 0 < y 0 ∧ 0 < y 1 ∧ y 0 + y 1 < 2}
    have hO : IsOpen O := by
      have hc0 : Continuous (fun y : Euc2 ↦ y 0) :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
      have hc1 : Continuous (fun y : Euc2 ↦ y 1) :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
      exact (isOpen_Ioi.preimage hc0).inter ((isOpen_Ioi.preimage hc1).inter
        (isOpen_Iio.preimage (hc0.add hc1)))
    exact interior_maximal (fun (y : Euc2) (hy : y ∈ O) ↦ (mem_nvRefTri_closedInterior_iff y).mpr
      ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩) hO ⟨h0, h1, hsum⟩

private lemma openSeg_mid_left_sub (a b : Euc2) :
    openSegment ℝ a (midpoint ℝ a b) ⊆ openSegment ℝ a b := by
  intro x hx; rw [openSegment_eq_image] at hx ⊢
  rcases hx with ⟨u, ⟨hu0, hu1⟩, rfl⟩
  refine ⟨u / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div, smul_add]; module

private lemma openSeg_mid_right_sub (a b : Euc2) :
    openSegment ℝ (midpoint ℝ a b) b ⊆ openSegment ℝ a b := by
  intro x hx; rw [openSegment_eq_image] at hx ⊢
  rcases hx with ⟨u, ⟨hu0, hu1⟩, rfl⟩
  refine ⟨(1 + u) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div, smul_add]; module

private lemma seg_mid_left_sub (a b : Euc2) :
    segment ℝ a (midpoint ℝ a b) ⊆ segment ℝ a b :=
  (convex_segment a b).segment_subset (left_mem_segment ℝ a b) (midpoint_mem_segment a b)

private lemma seg_mid_right_sub (a b : Euc2) :
    segment ℝ (midpoint ℝ a b) b ⊆ segment ℝ a b :=
  (convex_segment a b).segment_subset (midpoint_mem_segment a b) (right_mem_segment ℝ a b)

private lemma openSeg_int {a0 a1 b0 b1 : ℝ}
    (ha : (0 < a0 ∨ 0 < b0) ∧ (0 < a1 ∨ 0 < b1) ∧ (a0 + a1 < 2 ∨ b0 + b1 < 2))
    (h0 : 0 ≤ a0 ∧ 0 ≤ a1 ∧ a0 + a1 ≤ 2) (h1 : 0 ≤ b0 ∧ 0 ≤ b1 ∧ b0 + b1 ≤ 2) :
    openSegment ℝ (FiniteElement.TaylorHood.vec2 a0 a1)
      (FiniteElement.TaylorHood.vec2 b0 b1) ⊆ interior nvRefTri.closedInterior := by
  intro x hx; rw [openSegment_eq_image] at hx; rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [mem_interior_nvRefTri_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one]
  refine ⟨?_, ?_, ?_⟩
  · rcases ha.1 with h | h <;> nlinarith
  · rcases ha.2.1 with h | h <;> nlinarith
  · rcases ha.2.2 with h | h <;> nlinarith

private lemma sf_fv {U : Affine.Triangle ℝ Euc2} {k : Fin 3} {a b : Euc2}
    (h : facetVerts U k = (a, b)) : FiniteElement.simplexFace U k = segment ℝ a b := by
  rw [simplexFace_eq_segment, h]

private lemma osf_fv {U : Affine.Triangle ℝ Euc2} {k : Fin 3} {a b : Euc2}
    (h : facetVerts U k = (a, b)) : FiniteElement.openSimplexFace U k = openSegment ℝ a b := by
  rw [openSimplexFace_eq_openSegment, h]

private lemma fvL1_0 : facetVerts nvL1 0 = (FiniteElement.TaylorHood.vec2 2 0,
    FiniteElement.TaylorHood.vec2 1 1) := by simp [nvL1_points]
private lemma fvL1_1 : facetVerts nvL1 1 = (FiniteElement.TaylorHood.vec2 0 0,
    FiniteElement.TaylorHood.vec2 1 1) := by simp [nvL1_points]
private lemma fvL1_2 : facetVerts nvL1 2 = (FiniteElement.TaylorHood.vec2 0 0,
    FiniteElement.TaylorHood.vec2 2 0) := by simp [nvL1_points]
private lemma fvR1_0 : facetVerts nvR1 0 = (FiniteElement.TaylorHood.vec2 0 0,
    FiniteElement.TaylorHood.vec2 1 1) := by simp [nvR1_points]
private lemma fvR1_1 : facetVerts nvR1 1 = (FiniteElement.TaylorHood.vec2 0 2,
    FiniteElement.TaylorHood.vec2 1 1) := by simp [nvR1_points]
private lemma fvR1_2 : facetVerts nvR1 2 = (FiniteElement.TaylorHood.vec2 0 2,
    FiniteElement.TaylorHood.vec2 0 0) := by simp [nvR1_points]
private lemma fvLL_0 : facetVerts nvLL 0 = (FiniteElement.TaylorHood.vec2 0 0,
    FiniteElement.TaylorHood.vec2 1 0) := by simp [nvLL_points]
private lemma fvLL_1 : facetVerts nvLL 1 = (FiniteElement.TaylorHood.vec2 1 1,
    FiniteElement.TaylorHood.vec2 1 0) := by simp [nvLL_points]
private lemma fvLL_2 : facetVerts nvLL 2 = (FiniteElement.TaylorHood.vec2 1 1,
    FiniteElement.TaylorHood.vec2 0 0) := by simp [nvLL_points]
private lemma fvLR_0 : facetVerts nvLR 0 = (FiniteElement.TaylorHood.vec2 1 1,
    FiniteElement.TaylorHood.vec2 1 0) := by simp [nvLR_points]
private lemma fvLR_1 : facetVerts nvLR 1 = (FiniteElement.TaylorHood.vec2 2 0,
    FiniteElement.TaylorHood.vec2 1 0) := by simp [nvLR_points]
private lemma fvLR_2 : facetVerts nvLR 2 = (FiniteElement.TaylorHood.vec2 2 0,
    FiniteElement.TaylorHood.vec2 1 1) := by simp [nvLR_points]
private lemma fvRL_0 : facetVerts nvRL 0 = (FiniteElement.TaylorHood.vec2 0 2,
    FiniteElement.TaylorHood.vec2 0 1) := by simp [nvRL_points]
private lemma fvRL_1 : facetVerts nvRL 1 = (FiniteElement.TaylorHood.vec2 1 1,
    FiniteElement.TaylorHood.vec2 0 1) := by simp [nvRL_points]
private lemma fvRL_2 : facetVerts nvRL 2 = (FiniteElement.TaylorHood.vec2 1 1,
    FiniteElement.TaylorHood.vec2 0 2) := by simp [nvRL_points]
private lemma fvRR_0 : facetVerts nvRR 0 = (FiniteElement.TaylorHood.vec2 1 1,
    FiniteElement.TaylorHood.vec2 0 1) := by simp [nvRR_points]
private lemma fvRR_1 : facetVerts nvRR 1 = (FiniteElement.TaylorHood.vec2 0 0,
    FiniteElement.TaylorHood.vec2 0 1) := by simp [nvRR_points]
private lemma fvRR_2 : facetVerts nvRR 2 = (FiniteElement.TaylorHood.vec2 0 0,
    FiniteElement.TaylorHood.vec2 1 1) := by simp [nvRR_points]

private lemma tri_ne_of_pt {S₁ S₂ : Affine.Triangle ℝ Euc2} {i : Fin 3} {c : Fin 2}
    (h : (S₁.points i) c ≠ (S₂.points i) c) : S₁ ≠ S₂ :=
  fun heq ↦ h (by rw [heq])

private lemma os_00_11 : openSegment ℝ (FiniteElement.TaylorHood.vec2 0 0)
    (FiniteElement.TaylorHood.vec2 1 1) ⊆ interior nvRefTri.closedInterior :=
  openSeg_int (by norm_num) (by norm_num) (by norm_num)

private lemma os_11_00 : openSegment ℝ (FiniteElement.TaylorHood.vec2 1 1)
    (FiniteElement.TaylorHood.vec2 0 0) ⊆ interior nvRefTri.closedInterior := by
  rw [openSegment_symm]; exact os_00_11

private lemma os_11_10 : openSegment ℝ (FiniteElement.TaylorHood.vec2 1 1)
    (FiniteElement.TaylorHood.vec2 1 0) ⊆ interior nvRefTri.closedInterior :=
  openSeg_int (by norm_num) (by norm_num) (by norm_num)

private lemma os_11_01 : openSegment ℝ (FiniteElement.TaylorHood.vec2 1 1)
    (FiniteElement.TaylorHood.vec2 0 1) ⊆ interior nvRefTri.closedInterior :=
  openSeg_int (by norm_num) (by norm_num) (by norm_num)

private lemma b_L1_0 : FiniteElement.simplexFace nvL1 0 ⊆ FiniteElement.simplexFace nvRefTri 2 ∧
    FiniteElement.openSimplexFace nvL1 0 ⊆ FiniteElement.openSimplexFace nvRefTri 2 ∧
    FiniteElement.simplexFace nvL1 0 = segment ℝ (facetVerts nvRefTri 2).1
      (midpoint ℝ (facetVerts nvRefTri 2).1 (facetVerts nvRefTri 2).2) := by
  rw [sf_fv fvL1_0, osf_fv fvL1_0, sf_fv nvRefTri_fv2, osf_fv nvRefTri_fv2, nvRefTri_fv2]
  dsimp only
  rw [← nv_mid_20_02]
  exact ⟨seg_mid_left_sub _ _, openSeg_mid_left_sub _ _, rfl⟩

private lemma b_R1_1 : FiniteElement.simplexFace nvR1 1 ⊆ FiniteElement.simplexFace nvRefTri 2 ∧
    FiniteElement.openSimplexFace nvR1 1 ⊆ FiniteElement.openSimplexFace nvRefTri 2 ∧
    FiniteElement.simplexFace nvR1 1 =
      segment ℝ (midpoint ℝ (facetVerts nvRefTri 2).1 (facetVerts nvRefTri 2).2)
        (facetVerts nvRefTri 2).2 := by
  rw [sf_fv fvR1_1, osf_fv fvR1_1, sf_fv nvRefTri_fv2, osf_fv nvRefTri_fv2, nvRefTri_fv2]
  dsimp only
  rw [← nv_mid_20_02, segment_symm, openSegment_symm]
  exact ⟨seg_mid_right_sub _ _, openSeg_mid_right_sub _ _, rfl⟩

private lemma b_L1_2 : FiniteElement.simplexFace nvL1 2 = FiniteElement.simplexFace nvRefTri 1 ∧
    FiniteElement.openSimplexFace nvL1 2 = FiniteElement.openSimplexFace nvRefTri 1 := by
  rw [sf_fv fvL1_2, osf_fv fvL1_2, sf_fv nvRefTri_fv1, osf_fv nvRefTri_fv1,
    segment_symm, openSegment_symm]
  exact ⟨rfl, rfl⟩

private lemma b_R1_2 : FiniteElement.simplexFace nvR1 2 = FiniteElement.simplexFace nvRefTri 0 ∧
    FiniteElement.openSimplexFace nvR1 2 = FiniteElement.openSimplexFace nvRefTri 0 := by
  rw [sf_fv fvR1_2, osf_fv fvR1_2, sf_fv nvRefTri_fv0, osf_fv nvRefTri_fv0]
  exact ⟨rfl, rfl⟩

private lemma b_LL_0 : FiniteElement.simplexFace nvLL 0 ⊆ FiniteElement.simplexFace nvRefTri 1 ∧
    FiniteElement.openSimplexFace nvLL 0 ⊆ FiniteElement.openSimplexFace nvRefTri 1 ∧
    FiniteElement.simplexFace nvLL 0 =
      segment ℝ (midpoint ℝ (facetVerts nvRefTri 1).1 (facetVerts nvRefTri 1).2)
        (facetVerts nvRefTri 1).2 := by
  rw [sf_fv fvLL_0, osf_fv fvLL_0, sf_fv nvRefTri_fv1, osf_fv nvRefTri_fv1, nvRefTri_fv1]
  dsimp only
  rw [← nv_mid_20_00, segment_symm, openSegment_symm]
  exact ⟨seg_mid_right_sub _ _, openSeg_mid_right_sub _ _, rfl⟩

private lemma b_LR_1 : FiniteElement.simplexFace nvLR 1 ⊆ FiniteElement.simplexFace nvRefTri 1 ∧
    FiniteElement.openSimplexFace nvLR 1 ⊆ FiniteElement.openSimplexFace nvRefTri 1 ∧
    FiniteElement.simplexFace nvLR 1 = segment ℝ (facetVerts nvRefTri 1).1
      (midpoint ℝ (facetVerts nvRefTri 1).1 (facetVerts nvRefTri 1).2) := by
  rw [sf_fv fvLR_1, osf_fv fvLR_1, sf_fv nvRefTri_fv1, osf_fv nvRefTri_fv1, nvRefTri_fv1]
  dsimp only
  rw [← nv_mid_20_00]
  exact ⟨seg_mid_left_sub _ _, openSeg_mid_left_sub _ _, rfl⟩

private lemma b_LR_2 : FiniteElement.simplexFace nvLR 2 ⊆ FiniteElement.simplexFace nvRefTri 2 ∧
    FiniteElement.openSimplexFace nvLR 2 ⊆ FiniteElement.openSimplexFace nvRefTri 2 ∧
    FiniteElement.simplexFace nvLR 2 = segment ℝ (facetVerts nvRefTri 2).1
      (midpoint ℝ (facetVerts nvRefTri 2).1 (facetVerts nvRefTri 2).2) := by
  rw [sf_fv fvLR_2, osf_fv fvLR_2, sf_fv nvRefTri_fv2, osf_fv nvRefTri_fv2, nvRefTri_fv2]
  dsimp only
  rw [← nv_mid_20_02]
  exact ⟨seg_mid_left_sub _ _, openSeg_mid_left_sub _ _, rfl⟩

private lemma b_RL_0 : FiniteElement.simplexFace nvRL 0 ⊆ FiniteElement.simplexFace nvRefTri 0 ∧
    FiniteElement.openSimplexFace nvRL 0 ⊆ FiniteElement.openSimplexFace nvRefTri 0 ∧
    FiniteElement.simplexFace nvRL 0 = segment ℝ (facetVerts nvRefTri 0).1
      (midpoint ℝ (facetVerts nvRefTri 0).1 (facetVerts nvRefTri 0).2) := by
  rw [sf_fv fvRL_0, osf_fv fvRL_0, sf_fv nvRefTri_fv0, osf_fv nvRefTri_fv0, nvRefTri_fv0]
  dsimp only
  rw [← nv_mid_02_00]
  exact ⟨seg_mid_left_sub _ _, openSeg_mid_left_sub _ _, rfl⟩

private lemma b_RL_2 : FiniteElement.simplexFace nvRL 2 ⊆ FiniteElement.simplexFace nvRefTri 2 ∧
    FiniteElement.openSimplexFace nvRL 2 ⊆ FiniteElement.openSimplexFace nvRefTri 2 ∧
    FiniteElement.simplexFace nvRL 2 =
      segment ℝ (midpoint ℝ (facetVerts nvRefTri 2).1 (facetVerts nvRefTri 2).2)
        (facetVerts nvRefTri 2).2 := by
  rw [sf_fv fvRL_2, osf_fv fvRL_2, sf_fv nvRefTri_fv2, osf_fv nvRefTri_fv2, nvRefTri_fv2]
  dsimp only
  rw [← nv_mid_20_02]
  exact ⟨seg_mid_right_sub _ _, openSeg_mid_right_sub _ _, rfl⟩

private lemma b_RR_1 : FiniteElement.simplexFace nvRR 1 ⊆ FiniteElement.simplexFace nvRefTri 0 ∧
    FiniteElement.openSimplexFace nvRR 1 ⊆ FiniteElement.openSimplexFace nvRefTri 0 ∧
    FiniteElement.simplexFace nvRR 1 =
      segment ℝ (midpoint ℝ (facetVerts nvRefTri 0).1 (facetVerts nvRefTri 0).2)
        (facetVerts nvRefTri 0).2 := by
  rw [sf_fv fvRR_1, osf_fv fvRR_1, sf_fv nvRefTri_fv0, osf_fv nvRefTri_fv0, nvRefTri_fv0]
  dsimp only
  rw [← nv_mid_02_00, segment_symm, openSegment_symm]
  exact ⟨seg_mid_right_sub _ _, openSeg_mid_right_sub _ _, rfl⟩

private abbrev DichGoal (bRef bLeft bRight : Bool) (U : Affine.Triangle ℝ Euc2) (k : Fin 3) :
    Prop :=
  (FiniteElement.openSimplexFace U k ⊆ interior nvRefTri.closedInterior ∧
    ∃ U' ∈ nvbLeaves nvRefTri (nvbTreeOfBools bRef bLeft bRight), U' ≠ U ∧
      ∃ k' : Fin 3, FiniteElement.simplexFace U k = FiniteElement.simplexFace U' k') ∨
  ∃ j : Fin 3, FiniteElement.simplexFace U k ⊆ FiniteElement.simplexFace nvRefTri j ∧
    FiniteElement.openSimplexFace U k ⊆ FiniteElement.openSimplexFace nvRefTri j ∧
    let bj := match j with | 0 => bRight | 1 => bLeft | 2 => bRef
    if bj then
      FiniteElement.simplexFace U k =
        segment ℝ (facetVerts nvRefTri j).1
          (midpoint ℝ (facetVerts nvRefTri j).1 (facetVerts nvRefTri j).2) ∨
      FiniteElement.simplexFace U k =
        segment ℝ (midpoint ℝ (facetVerts nvRefTri j).1 (facetVerts nvRefTri j).2)
          (facetVerts nvRefTri j).2
    else FiniteElement.simplexFace U k = FiniteElement.simplexFace nvRefTri j

private lemma dich_tff {U : Affine.Triangle ℝ Euc2}
    (hU : U ∈ nvbLeaves nvRefTri (nvbTreeOfBools true false false)) (k : Fin 3) :
    DichGoal true false false U k := by
  have hi_L1 : nvR1 ≠ nvL1 := tri_ne_of_pt (i := 0) (c := 1) (by simp [nvR1_points, nvL1_points])
  rw [mem_nvbLeaves_nvRefTri_tff] at hU
  rcases hU with rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl
  · exact Or.inr ⟨2, b_L1_0.1, b_L1_0.2.1, Or.inl b_L1_0.2.2⟩
  · exact Or.inl ⟨by rw [osf_fv fvL1_1]; exact os_00_11,
      nvR1, (mem_nvbLeaves_nvRefTri_tff _).mpr (Or.inr rfl), hi_L1, 0,
      by rw [sf_fv fvL1_1, sf_fv fvR1_0]⟩
  · exact Or.inr ⟨1, b_L1_2.1.subset, b_L1_2.2.subset, b_L1_2.1⟩
  · exact Or.inl ⟨by rw [osf_fv fvR1_0]; exact os_00_11,
      nvL1, (mem_nvbLeaves_nvRefTri_tff _).mpr (Or.inl rfl), hi_L1.symm, 1,
      by rw [sf_fv fvR1_0, sf_fv fvL1_1]⟩
  · exact Or.inr ⟨2, b_R1_1.1, b_R1_1.2.1, Or.inr b_R1_1.2.2⟩
  · exact Or.inr ⟨0, b_R1_2.1.subset, b_R1_2.2.subset, b_R1_2.1⟩

private lemma dich_tft {U : Affine.Triangle ℝ Euc2}
    (hU : U ∈ nvbLeaves nvRefTri (nvbTreeOfBools true false true)) (k : Fin 3) :
    DichGoal true false true U k := by
  have hi_RL_RR : nvRR ≠ nvRL := tri_ne_of_pt (i := 0) (c := 0) (by simp [nvRR_points, nvRL_points])
  have hi_L1_RR : nvRR ≠ nvL1 := tri_ne_of_pt (i := 2) (c := 0) (by simp [nvRR_points, nvL1_points])
  rw [mem_nvbLeaves_nvRefTri_tft] at hU
  rcases hU with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl
  · exact Or.inr ⟨2, b_L1_0.1, b_L1_0.2.1, Or.inl b_L1_0.2.2⟩
  · exact Or.inl ⟨by rw [osf_fv fvL1_1]; exact os_00_11,
      nvRR, (mem_nvbLeaves_nvRefTri_tft _).mpr (Or.inr (Or.inr rfl)), hi_L1_RR, 2,
      by rw [sf_fv fvL1_1, sf_fv fvRR_2]⟩
  · exact Or.inr ⟨1, b_L1_2.1.subset, b_L1_2.2.subset, b_L1_2.1⟩
  · exact Or.inr ⟨0, b_RL_0.1, b_RL_0.2.1, Or.inl b_RL_0.2.2⟩
  · exact Or.inl ⟨by rw [osf_fv fvRL_1]; exact os_11_01,
      nvRR, (mem_nvbLeaves_nvRefTri_tft _).mpr (Or.inr (Or.inr rfl)), hi_RL_RR, 0,
      by rw [sf_fv fvRL_1, sf_fv fvRR_0]⟩
  · exact Or.inr ⟨2, b_RL_2.1, b_RL_2.2.1, Or.inr b_RL_2.2.2⟩
  · exact Or.inl ⟨by rw [osf_fv fvRR_0]; exact os_11_01, nvRL,
      (mem_nvbLeaves_nvRefTri_tft _).mpr (Or.inr (Or.inl rfl)), hi_RL_RR.symm, 1,
      by rw [sf_fv fvRR_0, sf_fv fvRL_1]⟩
  · exact Or.inr ⟨0, b_RR_1.1, b_RR_1.2.1, Or.inr b_RR_1.2.2⟩
  · exact Or.inl ⟨by rw [osf_fv fvRR_2]; exact os_00_11, nvL1,
      (mem_nvbLeaves_nvRefTri_tft _).mpr (Or.inl rfl), hi_L1_RR.symm, 1,
      by rw [sf_fv fvRR_2, sf_fv fvL1_1]⟩

private lemma dich_ttf {U : Affine.Triangle ℝ Euc2}
    (hU : U ∈ nvbLeaves nvRefTri (nvbTreeOfBools true true false)) (k : Fin 3) :
    DichGoal true true false U k := by
  have hi_LL_LR : nvLR ≠ nvLL := tri_ne_of_pt (i := 0) (c := 0) (by simp [nvLR_points, nvLL_points])
  have hi_LL_R1 : nvR1 ≠ nvLL := tri_ne_of_pt (i := 0) (c := 0) (by simp [nvR1_points, nvLL_points])
  rw [mem_nvbLeaves_nvRefTri_ttf] at hU
  rcases hU with (rfl | rfl) | rfl <;> rcases fin3_cases k with rfl | rfl | rfl
  · exact Or.inr ⟨1, b_LL_0.1, b_LL_0.2.1, Or.inr b_LL_0.2.2⟩
  · exact Or.inl ⟨by rw [osf_fv fvLL_1]; exact os_11_10,
      nvLR, (mem_nvbLeaves_nvRefTri_ttf _).mpr (Or.inl (Or.inr rfl)), hi_LL_LR, 0,
      by rw [sf_fv fvLL_1, sf_fv fvLR_0]⟩
  · exact Or.inl ⟨by rw [osf_fv fvLL_2]; exact os_11_00, nvR1,
      (mem_nvbLeaves_nvRefTri_ttf _).mpr (Or.inr rfl),
      hi_LL_R1, 0, by rw [sf_fv fvLL_2, sf_fv fvR1_0, segment_symm]⟩
  · exact Or.inl ⟨by rw [osf_fv fvLR_0]; exact os_11_10, nvLL,
      (mem_nvbLeaves_nvRefTri_ttf _).mpr (Or.inl (Or.inl rfl)), hi_LL_LR.symm, 1,
      by rw [sf_fv fvLR_0, sf_fv fvLL_1]⟩
  · exact Or.inr ⟨1, b_LR_1.1, b_LR_1.2.1, Or.inl b_LR_1.2.2⟩
  · exact Or.inr ⟨2, b_LR_2.1, b_LR_2.2.1, Or.inl b_LR_2.2.2⟩
  · exact Or.inl ⟨by rw [osf_fv fvR1_0]; exact os_00_11, nvLL,
      (mem_nvbLeaves_nvRefTri_ttf _).mpr (Or.inl (Or.inl rfl)),
      hi_LL_R1.symm, 2, by rw [sf_fv fvR1_0, sf_fv fvLL_2, segment_symm]⟩
  · exact Or.inr ⟨2, b_R1_1.1, b_R1_1.2.1, Or.inr b_R1_1.2.2⟩
  · exact Or.inr ⟨0, b_R1_2.1.subset, b_R1_2.2.subset, b_R1_2.1⟩

private lemma dich_ttt {U : Affine.Triangle ℝ Euc2}
    (hU : U ∈ nvbLeaves nvRefTri (nvbTreeOfBools true true true)) (k : Fin 3) :
    DichGoal true true true U k := by
  have hi_LL_LR : nvLR ≠ nvLL := tri_ne_of_pt (i := 0) (c := 0) (by simp [nvLR_points, nvLL_points])
  have hi_RL_RR : nvRR ≠ nvRL := tri_ne_of_pt (i := 0) (c := 0) (by simp [nvRR_points, nvRL_points])
  have hi_LL_RR : nvRR ≠ nvLL := tri_ne_of_pt (i := 0) (c := 0) (by simp [nvRR_points, nvLL_points])
  rw [mem_nvbLeaves_nvRefTri_ttt] at hU
  rcases hU with (rfl | rfl) | (rfl | rfl) <;> rcases fin3_cases k with rfl | rfl | rfl
  · exact Or.inr ⟨1, b_LL_0.1, b_LL_0.2.1, Or.inr b_LL_0.2.2⟩
  · exact Or.inl ⟨by rw [osf_fv fvLL_1]; exact os_11_10,
      nvLR, (mem_nvbLeaves_nvRefTri_ttt _).mpr (Or.inl (Or.inr rfl)), hi_LL_LR, 0,
      by rw [sf_fv fvLL_1, sf_fv fvLR_0]⟩
  · exact Or.inl ⟨by rw [osf_fv fvLL_2]; exact os_11_00, nvRR,
      (mem_nvbLeaves_nvRefTri_ttt _).mpr (Or.inr (Or.inr rfl)),
      hi_LL_RR, 2, by rw [sf_fv fvLL_2, sf_fv fvRR_2, segment_symm]⟩
  · exact Or.inl ⟨by rw [osf_fv fvLR_0]; exact os_11_10, nvLL,
      (mem_nvbLeaves_nvRefTri_ttt _).mpr (Or.inl (Or.inl rfl)), hi_LL_LR.symm, 1,
      by rw [sf_fv fvLR_0, sf_fv fvLL_1]⟩
  · exact Or.inr ⟨1, b_LR_1.1, b_LR_1.2.1, Or.inl b_LR_1.2.2⟩
  · exact Or.inr ⟨2, b_LR_2.1, b_LR_2.2.1, Or.inl b_LR_2.2.2⟩
  · exact Or.inr ⟨0, b_RL_0.1, b_RL_0.2.1, Or.inl b_RL_0.2.2⟩
  · exact Or.inl ⟨by rw [osf_fv fvRL_1]; exact os_11_01,
      nvRR, (mem_nvbLeaves_nvRefTri_ttt _).mpr (Or.inr (Or.inr rfl)), hi_RL_RR, 0,
      by rw [sf_fv fvRL_1, sf_fv fvRR_0]⟩
  · exact Or.inr ⟨2, b_RL_2.1, b_RL_2.2.1, Or.inr b_RL_2.2.2⟩
  · exact Or.inl ⟨by rw [osf_fv fvRR_0]; exact os_11_01, nvRL,
      (mem_nvbLeaves_nvRefTri_ttt _).mpr (Or.inr (Or.inl rfl)), hi_RL_RR.symm, 1,
      by rw [sf_fv fvRR_0, sf_fv fvRL_1]⟩
  · exact Or.inr ⟨0, b_RR_1.1, b_RR_1.2.1, Or.inr b_RR_1.2.2⟩
  · exact Or.inl ⟨by rw [osf_fv fvRR_2]; exact os_00_11, nvLL,
      (mem_nvbLeaves_nvRefTri_ttt _).mpr (Or.inl (Or.inl rfl)),
      hi_LL_RR.symm, 2, by rw [sf_fv fvRR_2, sf_fv fvLL_2, segment_symm]⟩

private lemma nvRefTri_facet_dichotomy {bRef bLeft bRight : Bool}
    (hv : NVBValidBools bRef bLeft bRight) {U : Affine.Triangle ℝ Euc2}
    (hU : U ∈ nvbLeaves nvRefTri (nvbTreeOfBools bRef bLeft bRight)) (k : Fin 3) :
    DichGoal bRef bLeft bRight U k := by
  rw [nvbValidBools_iff] at hv
  rcases bRef with _ | _ <;> rcases bLeft with _ | _ <;> rcases bRight with _ | _
  · rw [mem_nvbLeaves_nvbTreeOfBools_false] at hU
    subst hU; exact Or.inr ⟨k, Subset.rfl, Subset.rfl, by fin_cases k <;> rfl⟩
  · exact absurd (hv (Or.inr rfl)) (by decide)
  · exact absurd (hv (Or.inl rfl)) (by decide)
  · exact absurd (hv (Or.inl rfl)) (by decide)
  · exact dich_tff hU k
  · exact dich_tft hU k
  · exact dich_ttf hU k
  · exact dich_ttt hU k

theorem nvbLeaves_facet_dichotomy (T : Affine.Triangle ℝ Euc2) {bRef bLeft bRight : Bool}
    (hv : NVBValidBools bRef bLeft bRight) {U : Affine.Triangle ℝ Euc2}
    (hU : U ∈ nvbLeaves T (nvbTreeOfBools bRef bLeft bRight)) (k : Fin 3) :
    (FiniteElement.openSimplexFace U k ⊆ interior T.closedInterior ∧
      ∃ U' ∈ nvbLeaves T (nvbTreeOfBools bRef bLeft bRight), U' ≠ U ∧
        ∃ k' : Fin 3, FiniteElement.simplexFace U k = FiniteElement.simplexFace U' k') ∨
    ∃ j : Fin 3, FiniteElement.simplexFace U k ⊆ FiniteElement.simplexFace T j ∧
      FiniteElement.openSimplexFace U k ⊆ FiniteElement.openSimplexFace T j ∧
      let bj := match j with | 0 => bRight | 1 => bLeft | 2 => bRef
      if bj then
        FiniteElement.simplexFace U k =
          segment ℝ (facetVerts T j).1 (midpoint ℝ (facetVerts T j).1 (facetVerts T j).2) ∨
        FiniteElement.simplexFace U k =
          segment ℝ (midpoint ℝ (facetVerts T j).1 (facetVerts T j).2) (facetVerts T j).2
      else FiniteElement.simplexFace U k = FiniteElement.simplexFace T j := by
  have hU' := hU
  rw [← map_nvRefTri_nvChart T, mem_nvbLeaves_map_iff] at hU'
  obtain ⟨V, hV, rfl⟩ := hU'
  let Φ := nvChart T
  let H := Φ.toContinuousAffineEquiv.toHomeomorph
  have hH : (H : Euc2 → Euc2) = Φ := rfl
  rcases nvRefTri_facet_dichotomy hv hV k with
    ⟨hopen, V', hV', hne, k', hface⟩ | ⟨j, hsub, hopen, hb⟩
  · refine Or.inl ⟨?_, V'.map Φ.toAffineMap Φ.injective, ?_, ?_, k', ?_⟩
    · rw [openSimplexFace_map]
      have hT : interior T.closedInterior = H '' interior nvRefTri.closedInterior := by
        have hm := nvRefTri.closedInterior_map (f := (nvChart T).toAffineMap) (nvChart T).injective
        rw [AffineEquiv.coe_toAffineMap, map_nvRefTri_nvChart T] at hm
        rw [H.image_interior, hH, hm]
      rw [hT]; exact Set.image_mono hopen
    · rw [← map_nvRefTri_nvChart T, mem_nvbLeaves_map_iff]; exact ⟨V', hV', rfl⟩
    · intro heq
      apply hne
      refine Affine.Simplex.ext fun i ↦ Φ.injective ?_
      exact congrArg (fun S : Affine.Triangle ℝ Euc2 ↦ S.points i) heq
    · rw [simplexFace_map, simplexFace_map, hface]
  · have hsf : FiniteElement.simplexFace T j =
        Φ '' FiniteElement.simplexFace nvRefTri j := by
      nth_rw 1 [← map_nvRefTri_nvChart T]; exact simplexFace_map nvRefTri j (nvChart T)
    have hosf : FiniteElement.openSimplexFace T j =
        Φ '' FiniteElement.openSimplexFace nvRefTri j := by
      nth_rw 1 [← map_nvRefTri_nvChart T]; exact openSimplexFace_map nvRefTri j (nvChart T)
    refine Or.inr ⟨j, ?_, ?_, ?_⟩
    · rw [simplexFace_map, hsf]; exact Set.image_mono hsub
    · rw [openSimplexFace_map, hosf]; exact Set.image_mono hopen
    · have hf1 : (facetVerts T j).1 = Φ (facetVerts nvRefTri j).1 := by
        fin_cases j <;> exact (nvChart_apply_vertex T _).symm
      have hf2 : (facetVerts T j).2 = Φ (facetVerts nvRefTri j).2 := by
        fin_cases j <;> exact (nvChart_apply_vertex T _).symm
      have hmid : midpoint ℝ (facetVerts T j).1 (facetVerts T j).2 =
          Φ (midpoint ℝ (facetVerts nvRefTri j).1 (facetVerts nvRefTri j).2) := by
        rw [hf1, hf2]; exact (Φ.toAffineMap.map_midpoint _ _).symm
      have hseg_img : ∀ a b : Euc2, segment ℝ (Φ a) (Φ b) = Φ '' segment ℝ a b := fun a b ↦ by
        simp only [segment_eq_image]
        ext y; simp only [Set.mem_image]
        exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨(1 - t) • a + t • b, ⟨t, ht, rfl⟩,
            by rw [← h, ← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_apply_module]
               exact Φ.toAffineMap.apply_lineMap a b t⟩,
          fun ⟨x, ⟨t, ht, hx⟩, h⟩ ↦ ⟨t, ht, by rw [← h, ← hx, ← AffineMap.lineMap_apply_module,
            ← AffineMap.lineMap_apply_module]; exact (Φ.toAffineMap.apply_lineMap a b t).symm⟩⟩
      dsimp only at hb ⊢
      have hite : ∀ bj : Bool,
          (if bj then
            FiniteElement.simplexFace V k =
              segment ℝ (facetVerts nvRefTri j).1
                (midpoint ℝ (facetVerts nvRefTri j).1 (facetVerts nvRefTri j).2) ∨
            FiniteElement.simplexFace V k =
              segment ℝ (midpoint ℝ (facetVerts nvRefTri j).1 (facetVerts nvRefTri j).2)
                (facetVerts nvRefTri j).2
          else FiniteElement.simplexFace V k = FiniteElement.simplexFace nvRefTri j) →
          if bj then
            FiniteElement.simplexFace (V.map Φ.toAffineMap Φ.injective) k =
              segment ℝ (facetVerts T j).1
                (midpoint ℝ (facetVerts T j).1 (facetVerts T j).2) ∨
            FiniteElement.simplexFace (V.map Φ.toAffineMap Φ.injective) k =
              segment ℝ (midpoint ℝ (facetVerts T j).1 (facetVerts T j).2)
                (facetVerts T j).2
          else FiniteElement.simplexFace (V.map Φ.toAffineMap Φ.injective) k =
            FiniteElement.simplexFace T j := by
        intro bj hbj
        cases bj
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbj ⊢
          rw [simplexFace_map, hbj, hsf]
        · simp only [↓reduceIte] at hbj ⊢
          rcases hbj with hL | hR
          · left; rw [simplexFace_map, hL, hmid, hf1, hseg_img]
          · right; rw [simplexFace_map, hR, hmid, hf2, hseg_img]
      exact hite _ hb

private lemma cov_pt {U : Affine.Triangle ℝ Euc2} {k j : Fin 3} {x : Euc2}
    {bRef bLeft bRight : Bool} (hU : U ∈ nvbLeaves nvRefTri (nvbTreeOfBools bRef bLeft bRight))
    (hsub : FiniteElement.simplexFace U k ⊆ FiniteElement.simplexFace nvRefTri j)
    (hx : x ∈ FiniteElement.simplexFace U k) :
    x ∈ ⋃ U ∈ nvbLeaves nvRefTri (nvbTreeOfBools bRef bLeft bRight),
      ⋃ (k : Fin 3) (_ : FiniteElement.simplexFace U k ⊆ FiniteElement.simplexFace nvRefTri j),
        FiniteElement.simplexFace U k :=
  Set.mem_iUnion₂.mpr ⟨U, hU, Set.mem_iUnion₂.mpr ⟨k, hsub, hx⟩⟩

private lemma nvRefTri_facet_cover {bRef bLeft bRight : Bool}
    (hv : NVBValidBools bRef bLeft bRight) (j : Fin 3) :
    FiniteElement.simplexFace nvRefTri j ⊆
      ⋃ U ∈ nvbLeaves nvRefTri (nvbTreeOfBools bRef bLeft bRight),
        ⋃ (k : Fin 3) (_ : FiniteElement.simplexFace U k ⊆ FiniteElement.simplexFace nvRefTri j),
          FiniteElement.simplexFace U k := by
  have s0_RL : FiniteElement.simplexFace nvRL 0 ⊆ FiniteElement.simplexFace nvRefTri 0 := by
    rw [sf_fv fvRL_0, sf_fv nvRefTri_fv0, ← nv_mid_02_00]; exact seg_mid_left_sub _ _
  have s0_RR : FiniteElement.simplexFace nvRR 1 ⊆ FiniteElement.simplexFace nvRefTri 0 := by
    rw [sf_fv fvRR_1, sf_fv nvRefTri_fv0, ← nv_mid_02_00, segment_symm]; exact seg_mid_right_sub _ _
  have s1_LR : FiniteElement.simplexFace nvLR 1 ⊆ FiniteElement.simplexFace nvRefTri 1 := by
    rw [sf_fv fvLR_1, sf_fv nvRefTri_fv1, ← nv_mid_20_00]; exact seg_mid_left_sub _ _
  have s1_LL : FiniteElement.simplexFace nvLL 0 ⊆ FiniteElement.simplexFace nvRefTri 1 := by
    rw [sf_fv fvLL_0, sf_fv nvRefTri_fv1, ← nv_mid_20_00, segment_symm]; exact seg_mid_right_sub _ _
  have s2_L1 : FiniteElement.simplexFace nvL1 0 ⊆ FiniteElement.simplexFace nvRefTri 2 := by
    rw [sf_fv fvL1_0, sf_fv nvRefTri_fv2, ← nv_mid_20_02]; exact seg_mid_left_sub _ _
  have s2_LR : FiniteElement.simplexFace nvLR 2 ⊆ FiniteElement.simplexFace nvRefTri 2 := by
    rw [sf_fv fvLR_2, sf_fv nvRefTri_fv2, ← nv_mid_20_02]; exact seg_mid_left_sub _ _
  have s2_R1 : FiniteElement.simplexFace nvR1 1 ⊆ FiniteElement.simplexFace nvRefTri 2 := by
    rw [sf_fv fvR1_1, sf_fv nvRefTri_fv2, ← nv_mid_20_02, segment_symm]; exact seg_mid_right_sub _ _
  have s2_RL : FiniteElement.simplexFace nvRL 2 ⊆ FiniteElement.simplexFace nvRefTri 2 := by
    rw [sf_fv fvRL_2, sf_fv nvRefTri_fv2, ← nv_mid_20_02]; exact seg_mid_right_sub _ _
  have s0_R1 : FiniteElement.simplexFace nvR1 2 ⊆ FiniteElement.simplexFace nvRefTri 0 := by
    rw [sf_fv fvR1_2, sf_fv nvRefTri_fv0]
  have s1_L1 : FiniteElement.simplexFace nvL1 2 ⊆ FiniteElement.simplexFace nvRefTri 1 := by
    rw [sf_fv fvL1_2, sf_fv nvRefTri_fv1, segment_symm]
  intro x hx
  rw [nvbValidBools_iff] at hv
  rcases bRef with _ | _ <;> rcases bLeft with _ | _ <;> rcases bRight with _ | _
  · exact cov_pt ((mem_nvbLeaves_nvbTreeOfBools_false _ _ _ _).mpr rfl) Subset.rfl hx
  · exact absurd (hv (Or.inr rfl)) (by decide)
  · exact absurd (hv (Or.inl rfl)) (by decide)
  · exact absurd (hv (Or.inl rfl)) (by decide)
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact cov_pt ((mem_nvbLeaves_nvRefTri_tff _).mpr (Or.inr rfl)) s0_R1
        (by rw [sf_fv fvR1_2]; rw [sf_fv nvRefTri_fv0] at hx; exact hx)
    · exact cov_pt ((mem_nvbLeaves_nvRefTri_tff _).mpr (Or.inl rfl)) s1_L1
        (by rw [sf_fv fvL1_2, segment_symm]; rw [sf_fv nvRefTri_fv1] at hx; exact hx)
    · rw [sf_fv nvRefTri_fv2] at hx; have ⟨h0, h1, hsum⟩ := nv_seg_j2 hx
      rcases le_total 1 (x 0) with hx0 | hx0
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_tff _).mpr (Or.inl rfl)) s2_L1 (by
          rw [sf_fv fvL1_0]; exact mem_seg_vec2 (t := 2 - x 0) (by linarith) (by linarith)
            rfl rfl (by ring) (by linarith))
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_tff _).mpr (Or.inr rfl)) s2_R1 (by
          rw [sf_fv fvR1_1]; exact mem_seg_vec2 (t := x 0) (by linarith) (by linarith)
            rfl rfl (by ring) (by linarith))
  · rcases fin3_cases j with rfl | rfl | rfl
    · rw [sf_fv nvRefTri_fv0] at hx; have ⟨hx0, h0, h2⟩ := nv_seg_j0 hx
      rcases le_total 1 (x 1) with hx1 | hx1
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_tft _).mpr (Or.inr (Or.inl rfl))) s0_RL (by
          rw [sf_fv fvRL_0]; exact mem_seg_vec2 (t := 2 - x 1) (by linarith) (by linarith)
            hx0 rfl (by ring) (by ring))
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_tft _).mpr (Or.inr (Or.inr rfl))) s0_RR (by
          rw [sf_fv fvRR_1]; exact mem_seg_vec2 (t := x 1) (by linarith) (by linarith)
            hx0 rfl (by ring) (by ring))
    · exact cov_pt ((mem_nvbLeaves_nvRefTri_tft _).mpr (Or.inl rfl)) s1_L1
        (by rw [sf_fv fvL1_2, segment_symm]; rw [sf_fv nvRefTri_fv1] at hx; exact hx)
    · rw [sf_fv nvRefTri_fv2] at hx; have ⟨h0, h1, hsum⟩ := nv_seg_j2 hx
      rcases le_total 1 (x 0) with hx0 | hx0
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_tft _).mpr (Or.inl rfl)) s2_L1 (by
          rw [sf_fv fvL1_0]; exact mem_seg_vec2 (t := 2 - x 0) (by linarith) (by linarith)
            rfl rfl (by ring) (by linarith))
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_tft _).mpr (Or.inr (Or.inl rfl))) s2_RL (by
          rw [sf_fv fvRL_2]; exact mem_seg_vec2 (t := 1 - x 0) (by linarith) (by linarith)
            rfl rfl (by ring) (by linarith))
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact cov_pt ((mem_nvbLeaves_nvRefTri_ttf _).mpr (Or.inr rfl)) s0_R1
        (by rw [sf_fv fvR1_2]; rw [sf_fv nvRefTri_fv0] at hx; exact hx)
    · rw [sf_fv nvRefTri_fv1] at hx; have ⟨h0, h2, hx1⟩ := nv_seg_j1 hx
      rcases le_total 1 (x 0) with hx0 | hx0
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_ttf _).mpr (Or.inl (Or.inr rfl))) s1_LR (by
          rw [sf_fv fvLR_1]; exact mem_seg_vec2 (t := 2 - x 0) (by linarith) (by linarith)
            rfl hx1 (by ring) (by ring))
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_ttf _).mpr (Or.inl (Or.inl rfl))) s1_LL (by
          rw [sf_fv fvLL_0]; exact mem_seg_vec2 (t := x 0) (by linarith) (by linarith)
            rfl hx1 (by ring) (by ring))
    · rw [sf_fv nvRefTri_fv2] at hx; have ⟨h0, h1, hsum⟩ := nv_seg_j2 hx
      rcases le_total 1 (x 0) with hx0 | hx0
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_ttf _).mpr (Or.inl (Or.inr rfl))) s2_LR (by
          rw [sf_fv fvLR_2]; exact mem_seg_vec2 (t := 2 - x 0) (by linarith) (by linarith)
            rfl rfl (by ring) (by linarith))
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_ttf _).mpr (Or.inr rfl)) s2_R1 (by
          rw [sf_fv fvR1_1]; exact mem_seg_vec2 (t := x 0) (by linarith) (by linarith)
            rfl rfl (by ring) (by linarith))
  · rcases fin3_cases j with rfl | rfl | rfl
    · rw [sf_fv nvRefTri_fv0] at hx; have ⟨hx0, h0, h2⟩ := nv_seg_j0 hx
      rcases le_total 1 (x 1) with hx1 | hx1
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_ttt _).mpr (Or.inr (Or.inl rfl))) s0_RL (by
          rw [sf_fv fvRL_0]; exact mem_seg_vec2 (t := 2 - x 1) (by linarith) (by linarith)
            hx0 rfl (by ring) (by ring))
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_ttt _).mpr (Or.inr (Or.inr rfl))) s0_RR (by
          rw [sf_fv fvRR_1]; exact mem_seg_vec2 (t := x 1) (by linarith) (by linarith)
            hx0 rfl (by ring) (by ring))
    · rw [sf_fv nvRefTri_fv1] at hx; have ⟨h0, h2, hx1⟩ := nv_seg_j1 hx
      rcases le_total 1 (x 0) with hx0 | hx0
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_ttt _).mpr (Or.inl (Or.inr rfl))) s1_LR (by
          rw [sf_fv fvLR_1]; exact mem_seg_vec2 (t := 2 - x 0) (by linarith) (by linarith)
            rfl hx1 (by ring) (by ring))
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_ttt _).mpr (Or.inl (Or.inl rfl))) s1_LL (by
          rw [sf_fv fvLL_0]; exact mem_seg_vec2 (t := x 0) (by linarith) (by linarith)
            rfl hx1 (by ring) (by ring))
    · rw [sf_fv nvRefTri_fv2] at hx; have ⟨h0, h1, hsum⟩ := nv_seg_j2 hx
      rcases le_total 1 (x 0) with hx0 | hx0
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_ttt _).mpr (Or.inl (Or.inr rfl))) s2_LR (by
          rw [sf_fv fvLR_2]; exact mem_seg_vec2 (t := 2 - x 0) (by linarith) (by linarith)
            rfl rfl (by ring) (by linarith))
      · exact cov_pt ((mem_nvbLeaves_nvRefTri_ttt _).mpr (Or.inr (Or.inl rfl))) s2_RL (by
          rw [sf_fv fvRL_2]; exact mem_seg_vec2 (t := 1 - x 0) (by linarith) (by linarith)
            rfl rfl (by ring) (by linarith))

theorem nvbLeaves_facet_cover (T : Affine.Triangle ℝ Euc2) {bRef bLeft bRight : Bool}
    (hv : NVBValidBools bRef bLeft bRight) (j : Fin 3) :
    FiniteElement.simplexFace T j ⊆
      ⋃ U ∈ nvbLeaves T (nvbTreeOfBools bRef bLeft bRight),
        ⋃ (k : Fin 3) (_ : FiniteElement.simplexFace U k ⊆ FiniteElement.simplexFace T j),
          FiniteElement.simplexFace U k := by
  let Φ := nvChart T
  intro y hy
  rw [← map_nvRefTri_nvChart T, simplexFace_map] at hy
  rcases hy with ⟨x, hx, rfl⟩
  have hcov := nvRefTri_facet_cover hv j hx
  simp only [Set.mem_iUnion, exists_prop] at hcov
  rcases hcov with ⟨V, hV, k, hsub, hxV⟩
  refine Set.mem_iUnion₂.mpr ⟨V.map Φ.toAffineMap Φ.injective, ?_, Set.mem_iUnion₂.mpr ⟨k, ?_, ?_⟩⟩
  · rw [← map_nvRefTri_nvChart T, mem_nvbLeaves_map_iff]; exact ⟨V, hV, rfl⟩
  · rw [simplexFace_map, ← map_nvRefTri_nvChart T, simplexFace_map]; exact Set.image_mono hsub
  · rw [simplexFace_map]; exact Set.mem_image_of_mem _ hxV

theorem nvbLeaves_triVertices_subset (T : Affine.Triangle ℝ Euc2) {bRef bLeft bRight : Bool}
    {U : Affine.Triangle ℝ Euc2} (hU : U ∈ nvbLeaves T (nvbTreeOfBools bRef bLeft bRight)) :
    ∀ ξ ∈ triVertices U, ξ ∈ triVertices T ∨
      (bRef = true ∧ ξ = Geometry.SimplicialComplex.edgeMidpoint (refEdge T)) ∨
      (bRef = true ∧ bLeft = true ∧
        ξ = Geometry.SimplicialComplex.edgeMidpoint (leftEdge T)) ∨
      (bRef = true ∧ bRight = true ∧
        ξ = Geometry.SimplicialComplex.edgeMidpoint (rightEdge T)) := by
  classical
  have href_mid : midpoint ℝ (T.points 0) (T.points 1) =
      Geometry.SimplicialComplex.edgeMidpoint (refEdge T) := by
    rw [refEdge_def, Geometry.SimplicialComplex.edgeMidpoint_pair
      (fun h ↦ by have := T.independent.injective h; contradiction)]
  have hleft_mid : midpoint ℝ (T.points 2) (T.points 0) =
      Geometry.SimplicialComplex.edgeMidpoint (leftEdge T) := by
    rw [leftEdge_def, Geometry.SimplicialComplex.edgeMidpoint_pair
      (fun h ↦ by have := T.independent.injective h; contradiction)]
  have hright_mid : midpoint ℝ (T.points 1) (T.points 2) =
      Geometry.SimplicialComplex.edgeMidpoint (rightEdge T) := by
    rw [rightEdge_def, Geometry.SimplicialComplex.edgeMidpoint_pair
      (fun h ↦ by have := T.independent.injective h; contradiction)]
  intro ξ hξ
  rcases mem_triVertices_iff.mp hξ with ⟨i, rfl⟩
  rcases bRef with _ | _ <;> rcases bLeft with _ | _ <;> rcases bRight with _ | _
  · rw [mem_nvbLeaves_nvbTreeOfBools_false] at hU
    subst hU; exact Or.inl (mem_triVertices_iff.mpr ⟨i, rfl⟩)
  · rw [mem_nvbLeaves_nvbTreeOfBools_false] at hU
    subst hU; exact Or.inl (mem_triVertices_iff.mpr ⟨i, rfl⟩)
  · rw [mem_nvbLeaves_nvbTreeOfBools_false] at hU
    subst hU; exact Or.inl (mem_triVertices_iff.mpr ⟨i, rfl⟩)
  · rw [mem_nvbLeaves_nvbTreeOfBools_false] at hU
    subst hU; exact Or.inl (mem_triVertices_iff.mpr ⟨i, rfl⟩)
  · rw [mem_nvbLeaves_nvbTreeOfBools_tff] at hU
    rcases hU with rfl | rfl <;> fin_cases i <;>
      simp [href_mid, mem_triVertices_iff]
  · rw [mem_nvbLeaves_nvbTreeOfBools_tft] at hU
    rcases hU with rfl | rfl | rfl <;> fin_cases i <;>
      simp [href_mid, hright_mid, mem_triVertices_iff]
  · rw [mem_nvbLeaves_nvbTreeOfBools_ttf] at hU
    rcases hU with (rfl | rfl) | rfl <;> fin_cases i <;>
      simp [href_mid, hleft_mid, mem_triVertices_iff]
  · rw [mem_nvbLeaves_nvbTreeOfBools_ttt] at hU
    rcases hU with (rfl | rfl) | (rfl | rfl) <;> fin_cases i <;>
      simp [href_mid, hleft_mid, hright_mid, mem_triVertices_iff]

end NVBTransport

end Papers.arxiv_2406_05028

end
