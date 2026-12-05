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

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import Papers.arxiv_2406_05028.SpatialMeshRefine

/-!
# Uniform NVB Refinement, Midpoint Marking, and Initial Square Mesh (Section 3.1)

This module completes the spatial mesh refinement framework of Section 3.1 of Bespalov,
Praetorius, Round, and Savinov (`arXiv:2406.05028`, `goascfem_revised.tex`, lines 545–588):

* Uniform 3-bisection NVB refinement `uniformRefine` (`\widehat{\mathcal{T}}_\bullet`) and the
  set `newInteriorVertices` (`\mathcal{N}_\bullet^+ = (\widehat{\mathcal{N}}_\bullet \setminus
  \mathcal{N}_\bullet) \setminus \partial D`) of newly created interior edge midpoints.
* Edge-midpoint marking `edgesOfMidpoints`, the coarsest conforming NVB refinement routine
  `nvbRefineByMidpoints` (`\mathrm{refine}(\mathcal{T}_\bullet, \mathcal{M}_\bullet)`), and the
  coarsest-refinement optimality theorem `nvbRefineByMidpoints_coarsest` over arbitrary multi-step
  NVB refinements `IsNVBRefinement`.
* Child-triangle adjacency and diameter-scaling estimates on `uniformRefine` used in Section 3.3
  for the two-level spatial error indicator bound, plus the concrete initial triangulation
  `uniformSquareInitialMesh` of the unit square `(0, 1)^2`.

## Main declarations

* `Papers.arxiv_2406_05028.uniformRefine`, `Papers.arxiv_2406_05028.newInteriorVertices`:
  uniform 3-bisection refinement and new interior edge midpoints.
* `Papers.arxiv_2406_05028.edgesOfMidpoints`, `Papers.arxiv_2406_05028.nvbRefineByMidpoints`,
  `Papers.arxiv_2406_05028.IsNVBRefinement`,
  `Papers.arxiv_2406_05028.nvbRefineByMidpoints_coarsest`: midpoint-driven NVB refinement and
  its coarsest-refinement property.
* `Papers.arxiv_2406_05028.exists_uniformRefine_edge_children`,
  `Papers.arxiv_2406_05028.diam_parent_le_four_mul_diam_child`: geometric child estimates on
  uniform NVB refinements.
* `Papers.arxiv_2406_05028.unitSquareOpens`,
  `Papers.arxiv_2406_05028.uniformSquareInitialMesh`: concrete initial `SimplicialMesh2D` on
  `(0, 1)^2`.

## Source correspondence

* `goascfem_revised.tex`, Section 3.1 (`\label{sec:spatial:discrete}`, lines 561–588):
  * Uniform refinement `\widehat{\mathcal{T}}_\bullet` and new interior vertices
    `\mathcal{N}_\bullet^+`: `uniformRefine`, `newInteriorVertices`,
    `mem_newInteriorVertices_iff_exists_edge`.
  * Coarsest NVB refinement `\mathrm{refine}(\mathcal{T}_\bullet, \mathcal{M}_\bullet)`:
    `nvbRefineByMidpoints`, `IsNVBRefinement`, `subset_vertices_nvbRefineByMidpoints`,
    `nvbRefineByMidpoints_coarsest`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_05028

open Bornology Filter MeasureTheory Metric Set TopologicalSpace

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Uniform NVB Refinement and New Interior Vertices -/

section UniformRefinement

/-- Uniform 3-bisection NVB refinement `\widehat{\mathcal{T}}_\bullet` obtained by bisecting all
edges of `T_b`. -/
def uniformRefine {D : Opens Euc2} (T_b : SimplicialMesh2D D) : SimplicialMesh2D D :=
  nvbRefineByEdges T_b T_b.edges

theorem uniformRefine_def {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    uniformRefine T_b = nvbRefineByEdges T_b T_b.edges := by rfl

private lemma refEdge_mem_edges_of_mem {D : Opens Euc2} {T_b : SimplicialMesh2D D}
    {T : Affine.Triangle ℝ Euc2} (hT : T ∈ T_b.mesh) : refEdge T ∈ T_b.edges := by
  rw [← facetEdge_two_eq_refEdge, T_b.mem_edges_iff]
  exact ⟨T, hT, facetEdge_subset_triVertices T 2, card_facetEdge T 2⟩

private lemma leftEdge_mem_edges_of_mem {D : Opens Euc2} {T_b : SimplicialMesh2D D}
    {T : Affine.Triangle ℝ Euc2} (hT : T ∈ T_b.mesh) : leftEdge T ∈ T_b.edges := by
  rw [← facetEdge_one_eq_leftEdge, T_b.mem_edges_iff]
  exact ⟨T, hT, facetEdge_subset_triVertices T 1, card_facetEdge T 1⟩

private lemma rightEdge_mem_edges_of_mem {D : Opens Euc2} {T_b : SimplicialMesh2D D}
    {T : Affine.Triangle ℝ Euc2} (hT : T ∈ T_b.mesh) : rightEdge T ∈ T_b.edges := by
  rw [← facetEdge_zero_eq_rightEdge, T_b.mem_edges_iff]
  exact ⟨T, hT, facetEdge_subset_triVertices T 0, card_facetEdge T 0⟩

private lemma nvbTreeOfEdges_edges_of_mem {D : Opens Euc2} {T_b : SimplicialMesh2D D}
    {T : Affine.Triangle ℝ Euc2} (hT : T ∈ T_b.mesh) :
    nvbTreeOfEdges T_b.edges T = uniformNVBTree := by
  classical
  rw [nvbTreeOfEdges_def, uniformNVBTree_def, nvbTreeOfBools_def]
  simp [refEdge_mem_edges_of_mem hT, leftEdge_mem_edges_of_mem hT, rightEdge_mem_edges_of_mem hT]

/-- A triangle `U` belongs to `(uniformRefine T_b).mesh` iff it is one of the four uniform NVB
children (`nvbLeaves T uniformNVBTree`) of some `T ∈ T_b.mesh`. -/
theorem mem_uniformRefine_mesh_iff {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {U : Affine.Triangle ℝ Euc2} :
    U ∈ (uniformRefine T_b).mesh ↔ ∃ T ∈ T_b.mesh, U ∈ nvbLeaves T uniformNVBTree := by
  rw [uniformRefine_def, mem_nvbRefineByEdges_mesh_iff, nvbEdgeClosure_edges]
  constructor
  · rintro ⟨T, hT, hU⟩
    rw [nvbTreeOfEdges_edges_of_mem hT] at hU
    exact ⟨T, hT, hU⟩
  · rintro ⟨T, hT, hU⟩
    refine ⟨T, hT, ?_⟩
    rwa [nvbTreeOfEdges_edges_of_mem hT]

/-- Every vertex of `T_b` remains a vertex of `uniformRefine T_b`. -/
theorem vertices_subset_uniformRefine {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    T_b.vertices ⊆ (uniformRefine T_b).vertices :=
  vertices_subset_nvbRefineByEdges T_b T_b.edges

/-- Every interior vertex of `T_b` remains an interior vertex of `uniformRefine T_b`. -/
theorem interiorVertices_subset_uniformRefine {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    T_b.interiorVertices ⊆ (uniformRefine T_b).interiorVertices :=
  interiorVertices_subset_nvbRefineByEdges T_b T_b.edges

/-- Exact vertex characterization for `uniformRefine T_b`. -/
theorem mem_uniformRefine_vertices_iff {D : Opens Euc2} (T_b : SimplicialMesh2D D) {ξ : Euc2} :
    ξ ∈ (uniformRefine T_b).vertices ↔
      ξ ∈ T_b.vertices ∨ ∃ e ∈ T_b.edges, ξ = Geometry.SimplicialComplex.edgeMidpoint e := by
  rw [uniformRefine_def, mem_nvbRefineByEdges_vertices_iff, nvbEdgeClosure_edges]

/-- Every edge midpoint of `T_b` lies outside `T_b.vertices`. -/
theorem edgeMidpoint_notMem_vertices_of_mem_edges {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {e : Finset Euc2} (he : e ∈ T_b.edges) :
    Geometry.SimplicialComplex.edgeMidpoint e ∉ T_b.vertices := by
  obtain ⟨T, hT, heT, hcard⟩ := T_b.mem_edges_iff.mp he
  have hface : e ∈ T_b.toSimplicialComplex.faces :=
    (T_b.mem_toSimplicialComplex_faces_iff).mpr
      ⟨Finset.card_pos.mp (by omega), T, hT, heT⟩
  have hnot := T_b.toSimplicialComplex.edgeMidpoint_notMem_vertices hface hcard
  rwa [T_b.toSimplicialComplex_vertices, Finset.mem_coe] at hnot

/-- Distinct edges of `T_b` have distinct midpoints. -/
theorem edgeMidpoint_injOn_edges {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {e₁ e₂ : Finset Euc2} (he₁ : e₁ ∈ T_b.edges) (he₂ : e₂ ∈ T_b.edges)
    (heq : Geometry.SimplicialComplex.edgeMidpoint e₁ =
      Geometry.SimplicialComplex.edgeMidpoint e₂) :
    e₁ = e₂ := by
  obtain ⟨T₁, hT₁, he₁T, hc₁⟩ := T_b.mem_edges_iff.mp he₁
  obtain ⟨T₂, hT₂, he₂T, hc₂⟩ := T_b.mem_edges_iff.mp he₂
  have hf₁ : e₁ ∈ T_b.toSimplicialComplex.faces :=
    (T_b.mem_toSimplicialComplex_faces_iff).mpr ⟨Finset.card_pos.mp (by omega), T₁, hT₁, he₁T⟩
  have hf₂ : e₂ ∈ T_b.toSimplicialComplex.faces :=
    (T_b.mem_toSimplicialComplex_faces_iff).mpr ⟨Finset.card_pos.mp (by omega), T₂, hT₂, he₂T⟩
  exact T_b.toSimplicialComplex.edgeMidpoint_injOn_edges hf₁ hf₂ hc₁ hc₂ heq

/-- Set `\mathcal{N}_\bullet^+ := (\widehat{\mathcal{N}}_\bullet \setminus \mathcal{N}_\bullet)
\setminus \partial D` of new interior vertices created by uniform refinement of `T_b`. -/
def newInteriorVertices {D : Opens Euc2} (T_b : SimplicialMesh2D D) : Finset Euc2 :=
  by
    classical
    exact ((uniformRefine T_b).vertices \ T_b.vertices).filter (· ∉ frontier (D : Set Euc2))

theorem newInteriorVertices_def {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    newInteriorVertices T_b =
      (by
        classical
        exact ((uniformRefine T_b).vertices \ T_b.vertices).filter
          (· ∉ frontier (D : Set Euc2))) := by
  rfl

@[simp, grind =]
theorem mem_newInteriorVertices_iff {D : Opens Euc2} (T_b : SimplicialMesh2D D) {ξ : Euc2} :
    ξ ∈ newInteriorVertices T_b ↔
      (ξ ∈ (uniformRefine T_b).vertices ∧ ξ ∉ T_b.vertices) ∧ ξ ∉ frontier (D : Set Euc2) := by
  classical simp [newInteriorVertices_def]

/-- `newInteriorVertices T_b` equals `(uniformRefine T_b).interiorVertices \ T_b.vertices`. -/
theorem newInteriorVertices_eq_interiorVertices_sdiff {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    newInteriorVertices T_b =
      (by classical exact (uniformRefine T_b).interiorVertices \ T_b.vertices) := by
  classical
  ext ξ
  simp only [mem_newInteriorVertices_iff, Finset.mem_sdiff,
    SimplicialMesh2D.mem_interiorVertices_iff]
  tauto

/-- Every new interior vertex is an interior vertex of `uniformRefine T_b`. -/
theorem newInteriorVertices_subset_uniformRefine_interiorVertices {D : Opens Euc2}
    (T_b : SimplicialMesh2D D) :
    newInteriorVertices T_b ⊆ (uniformRefine T_b).interiorVertices := by
  classical
  rw [newInteriorVertices_eq_interiorVertices_sdiff]
  exact Finset.sdiff_subset

/-- Every new interior vertex lies in the open spatial domain `D`. -/
theorem newInteriorVertices_subset_domain {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    ∀ ξ ∈ newInteriorVertices T_b, ξ ∈ (D : Set Euc2) := fun ξ hξ ↦
  (uniformRefine T_b).interiorVertices_subset_domain ξ
    (newInteriorVertices_subset_uniformRefine_interiorVertices T_b hξ)

/-- `newInteriorVertices T_b` is disjoint from the coarse vertex set `T_b.vertices`. -/
theorem disjoint_newInteriorVertices_vertices {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    Disjoint (newInteriorVertices T_b) T_b.vertices := by
  refine Finset.disjoint_left.mpr fun ξ hξ₁ hξ₂ ↦ ?_
  exact ((mem_newInteriorVertices_iff T_b).mp hξ₁).1.2 hξ₂

/-- A point `ξ` belongs to `newInteriorVertices T_b` iff it is the midpoint of an edge of `T_b`
and does not lie on `frontier D`. -/
theorem mem_newInteriorVertices_iff_exists_edge {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {ξ : Euc2} :
    ξ ∈ newInteriorVertices T_b ↔
      ∃ e ∈ T_b.edges, ξ = Geometry.SimplicialComplex.edgeMidpoint e ∧
        ξ ∉ frontier (D : Set Euc2) := by
  rw [mem_newInteriorVertices_iff, mem_uniformRefine_vertices_iff]
  constructor
  · rintro ⟨⟨hcoarse | ⟨e, he, rfl⟩, hnot⟩, hfr⟩
    · exact (hnot hcoarse).elim
    · exact ⟨e, he, rfl, hfr⟩
  · rintro ⟨e, he, rfl, hfr⟩
    exact ⟨⟨Or.inr ⟨e, he, rfl⟩, edgeMidpoint_notMem_vertices_of_mem_edges T_b he⟩, hfr⟩

end UniformRefinement

/-! ### 2. Midpoint Marking, Multi-Step NVB Refinements, and Coarsest Refinement -/

section CoarsestNVBRefinement

/-- Coarse edges of `T_b` whose midpoint lies in the marked midpoint set `M_b`. -/
def edgesOfMidpoints {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (M_b : Finset Euc2) : Finset (Finset Euc2) :=
  by
    classical
    exact T_b.edges.filter fun e ↦ Geometry.SimplicialComplex.edgeMidpoint e ∈ M_b

theorem edgesOfMidpoints_def {D : Opens Euc2} (T_b : SimplicialMesh2D D) (M_b : Finset Euc2) :
    edgesOfMidpoints T_b M_b =
      (by
        classical
        exact T_b.edges.filter fun e ↦ Geometry.SimplicialComplex.edgeMidpoint e ∈ M_b) := by
  rfl

@[simp, grind =]
theorem mem_edgesOfMidpoints_iff {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (M_b : Finset Euc2) {e : Finset Euc2} :
    e ∈ edgesOfMidpoints T_b M_b ↔
      e ∈ T_b.edges ∧ Geometry.SimplicialComplex.edgeMidpoint e ∈ M_b := by
  classical simp [edgesOfMidpoints_def]

/-- Coarsest conforming NVB refinement `\mathrm{refine}(\mathcal{T}_\bullet, \mathcal{M}_\bullet)`
determined by a set `M_b ⊆ \mathcal{N}_\bullet^+` of marked edge midpoints. -/
def nvbRefineByMidpoints {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (M_b : Finset Euc2) : SimplicialMesh2D D :=
  nvbRefineByEdges T_b (edgesOfMidpoints T_b M_b)

theorem nvbRefineByMidpoints_def {D : Opens Euc2} (T_b : SimplicialMesh2D D) (M_b : Finset Euc2) :
    nvbRefineByMidpoints T_b M_b = nvbRefineByEdges T_b (edgesOfMidpoints T_b M_b) := by rfl

/-- When `M_b ⊆ newInteriorVertices T_b`, every marked node `ξ ∈ M_b` is a vertex of
`nvbRefineByMidpoints T_b M_b`. -/
theorem subset_vertices_nvbRefineByMidpoints {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {M_b : Finset Euc2} (hM : M_b ⊆ newInteriorVertices T_b) :
    M_b ⊆ (nvbRefineByMidpoints T_b M_b).vertices := by
  intro ξ hξM
  obtain ⟨e, he, rfl, _⟩ := (mem_newInteriorVertices_iff_exists_edge T_b).mp (hM hξM)
  have heM : e ∈ edgesOfMidpoints T_b M_b := (mem_edgesOfMidpoints_iff T_b M_b).mpr ⟨he, hξM⟩
  have heCl : e ∈ nvbEdgeClosure T_b (edgesOfMidpoints T_b M_b) :=
    subset_nvbEdgeClosure T_b (fun _ h ↦ ((mem_edgesOfMidpoints_iff T_b M_b).mp h).1) heM
  exact edgeMidpoint_mem_vertices_of_mem_nvbEdgeClosure T_b heCl

/-- Relation stating that `T_c` is a conforming NVB refinement of `T_b`, i.e., `T_c.mesh` is
obtained by subdividing every triangle `T ∈ T_b.mesh` along an NVB bisection tree `t T`. -/
def IsNVBRefinement {D : Opens Euc2} (T_b T_c : SimplicialMesh2D D) : Prop :=
  ∃ t : Affine.Triangle ℝ Euc2 → NVBTree,
    T_c.mesh = by classical exact T_b.mesh.biUnion fun T ↦ nvbLeaves T (t T)

theorem isNVBRefinement_iff {D : Opens Euc2} (T_b T_c : SimplicialMesh2D D) :
    IsNVBRefinement T_b T_c ↔
      ∃ t : Affine.Triangle ℝ Euc2 → NVBTree,
        T_c.mesh = by classical exact T_b.mesh.biUnion fun T ↦ nvbLeaves T (t T) :=
  Iff.rfl

/-- Reflexivity of `IsNVBRefinement`. -/
theorem isNVBRefinement_refl {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    IsNVBRefinement T_b T_b := by
  classical
  refine ⟨fun _ ↦ .leaf, ?_⟩
  ext U
  simp [nvbLeaves_leaf]

/-- Transitivity of `IsNVBRefinement` via `NVBTree.graft`. -/
theorem IsNVBRefinement.trans {D : Opens Euc2} {T₁ T₂ T₃ : SimplicialMesh2D D}
    (h₁₂ : IsNVBRefinement T₁ T₂) (h₂₃ : IsNVBRefinement T₂ T₃) :
    IsNVBRefinement T₁ T₃ := by
  classical
  obtain ⟨t₁, ht₁⟩ := h₁₂
  obtain ⟨t₂, ht₂⟩ := h₂₃
  refine ⟨fun T ↦ (t₁ T).graft t₂ T, ?_⟩
  rw [ht₂, ht₁]
  ext U
  simp only [Finset.mem_biUnion, nvbLeaves_graft]
  constructor
  · rintro ⟨S, ⟨T, hT, hST⟩, hUS⟩
    exact ⟨T, hT, S, hST, hUS⟩
  · rintro ⟨T, hT, S, hST, hUS⟩
    exact ⟨S, ⟨T, hT, hST⟩, hUS⟩

/-- Every single-step edge-closure NVB refinement `nvbRefineByEdges T_b E_m` is an
`IsNVBRefinement`. -/
theorem isNVBRefinement_nvbRefineByEdges {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E_m : Finset (Finset Euc2)) :
    IsNVBRefinement T_b (nvbRefineByEdges T_b E_m) := by
  classical
  refine ⟨fun T ↦ nvbTreeOfEdges (nvbEdgeClosure T_b E_m) T, ?_⟩
  ext U
  rw [mem_nvbRefineByEdges_mesh_iff, Finset.mem_biUnion]

/-- `uniformRefine T_b` is an `IsNVBRefinement` of `T_b`. -/
theorem isNVBRefinement_uniformRefine {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    IsNVBRefinement T_b (uniformRefine T_b) :=
  isNVBRefinement_nvbRefineByEdges T_b T_b.edges

/-- `nvbRefineByMidpoints T_b M_b` is an `IsNVBRefinement` of `T_b`. -/
theorem isNVBRefinement_nvbRefineByMidpoints {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (M_b : Finset Euc2) :
    IsNVBRefinement T_b (nvbRefineByMidpoints T_b M_b) :=
  isNVBRefinement_nvbRefineByEdges T_b (edgesOfMidpoints T_b M_b)

/-- Vertex inclusion along any NVB refinement. -/
theorem IsNVBRefinement.vertices_subset {D : Opens Euc2} {T_b T_c : SimplicialMesh2D D}
    (h : IsNVBRefinement T_b T_c) : T_b.vertices ⊆ T_c.vertices := by
  classical
  obtain ⟨t, ht⟩ := h
  intro ξ hξ
  obtain ⟨T, hT, hξT⟩ := T_b.mem_vertices_iff.mp hξ
  obtain ⟨U, hU, hξU⟩ := mem_triVertices_biUnion_nvbLeaves (t := t T) hξT
  refine T_c.mem_vertices_iff.mpr ⟨U, ?_, hξU⟩
  rw [ht]
  exact Finset.mem_biUnion.mpr ⟨T, hT, hU⟩

/-- Interior vertex inclusion along any NVB refinement. -/
theorem IsNVBRefinement.interiorVertices_subset {D : Opens Euc2} {T_b T_c : SimplicialMesh2D D}
    (h : IsNVBRefinement T_b T_c) : T_b.interiorVertices ⊆ T_c.interiorVertices := by
  intro ξ hξ
  rw [SimplicialMesh2D.mem_interiorVertices_iff] at hξ ⊢
  exact ⟨h.vertices_subset hξ.1, hξ.2⟩

/-- Every triangle in a refinement `T_c` is contained in a coarse triangle of `T_b`. -/
theorem IsNVBRefinement.closedInterior_subset_parent {D : Opens Euc2}
    {T_b T_c : SimplicialMesh2D D} (h : IsNVBRefinement T_b T_c)
    {U : Affine.Triangle ℝ Euc2} (hU : U ∈ T_c.mesh) :
    ∃ T ∈ T_b.mesh, U.closedInterior ⊆ T.closedInterior := by
  classical
  obtain ⟨t, ht⟩ := h
  rw [ht, Finset.mem_biUnion] at hU
  obtain ⟨T, hT, hUT⟩ := hU
  exact ⟨T, hT, closedInterior_subset_of_mem_nvbLeaves hUT⟩

private lemma disjoint_interior_nvbLeft_nvbRight' (T : Affine.Triangle ℝ Euc2) :
    Disjoint (interior (nvbLeft T).closedInterior) (interior (nvbRight T).closedInterior) := by
  refine disjoint_interior_of_mem_nvbLeaves (t := .node .leaf .leaf)
    (mem_nvbLeaves_node.mpr (Or.inl (mem_nvbLeaves_leaf.mpr rfl)))
    (mem_nvbLeaves_node.mpr (Or.inr (mem_nvbLeaves_leaf.mpr rfl))) ?_
  intro h
  have h0 := congrArg (fun S : Affine.Triangle ℝ Euc2 ↦ S.points 0) h
  simp only [nvbLeft_points_zero, nvbRight_points_zero] at h0
  exact absurd (T.independent.injective h0) (by decide)

private lemma graft_congr_on_leaves (T : Affine.Triangle ℝ Euc2) (t : NVBTree)
    {f g : Affine.Triangle ℝ Euc2 → NVBTree} (h : ∀ S ∈ nvbLeaves T t, f S = g S) :
    t.graft f T = t.graft g T := by
  induction t generalizing T with
  | leaf =>
      exact h T (mem_nvbLeaves_leaf.mpr rfl)
  | node l r ihl ihr =>
      refine congrArg₂ NVBTree.node ?_ ?_
      · exact ihl (nvbLeft T) fun S hS ↦ h S (mem_nvbLeaves_node.mpr (Or.inl hS))
      · exact ihr (nvbRight T) fun S hS ↦ h S (mem_nvbLeaves_node.mpr (Or.inr hS))

private lemma exists_graft_of_subtree (T : Affine.Triangle ℝ Euc2) {t₁ t₂ : NVBTree}
    (h : t₁.Subtree t₂) :
    ∃ f : Affine.Triangle ℝ Euc2 → NVBTree, t₁.graft f T = t₂ := by
  classical
  induction t₁ generalizing T t₂ with
  | leaf =>
      exact ⟨fun _ ↦ t₂, rfl⟩
  | node l₁ r₁ ihl ihr =>
      cases t₂ with
      | leaf => exact False.elim h
      | node l₂ r₂ =>
          obtain ⟨fL, hfL⟩ := ihl (nvbLeft T) h.1
          obtain ⟨fR, hfR⟩ := ihr (nvbRight T) h.2
          let f : Affine.Triangle ℝ Euc2 → NVBTree :=
            fun S ↦ if S ∈ nvbLeaves (nvbLeft T) l₁ then fL S else fR S
          refine ⟨f, ?_⟩
          refine congrArg₂ NVBTree.node ?_ ?_
          · rw [graft_congr_on_leaves (nvbLeft T) l₁ (g := fL)
              (fun S hS ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot hS).elim), hfL]
          · refine (graft_congr_on_leaves (nvbRight T) r₁ (g := fR) fun S hS ↦ ?_).trans hfR
            refine ite_eq_right_iff.mpr fun hSL ↦ ?_
            obtain ⟨z, hz⟩ := FiniteElement.nonempty_interior_closedInterior S
            have hzL : z ∈ interior (nvbLeft T).closedInterior :=
              interior_closedInterior_subset_of_mem_nvbLeaves hSL hz
            have hzR : z ∈ interior (nvbRight T).closedInterior :=
              interior_closedInterior_subset_of_mem_nvbLeaves hS hz
            exact False.elim
              (Set.disjoint_left.mp (disjoint_interior_nvbLeft_nvbRight' T) hzL hzR)

private lemma midpoint_mem_closedInterior_of_pair_subset {T : Affine.Triangle ℝ Euc2}
    {a b : Euc2} (hab : a ≠ b) (ha : a ∈ triVertices T) (hb : b ∈ triVertices T) :
    Geometry.SimplicialComplex.edgeMidpoint (by classical exact {a, b}) ∈ T.closedInterior := by
  classical
  rw [← convexHull_triVertices]
  refine convexHull_mono (Finset.coe_subset.mpr ?_)
    (Geometry.SimplicialComplex.edgeMidpoint_mem_convexHull (Finset.card_pair hab))
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

private lemma midpoint_notMem_triVertices {T : Affine.Triangle ℝ Euc2}
    {a b : Euc2} (hab : a ≠ b) (ha : a ∈ triVertices T) (hb : b ∈ triVertices T) :
    Geometry.SimplicialComplex.edgeMidpoint (by classical exact {a, b}) ∉ triVertices T := by
  classical
  intro hm
  obtain ⟨ia, hia⟩ := mem_triVertices_iff.mp ha
  obtain ⟨ib, hib⟩ := mem_triVertices_iff.mp hb
  obtain ⟨im, him⟩ := mem_triVertices_iff.mp hm
  have hmid : midpoint ℝ (T.points ia) (T.points ib) = T.points im := by
    rw [hia, hib, him, ← Geometry.SimplicialComplex.edgeMidpoint_pair hab]
  let w : Fin 3 → ℝ := fun j ↦
    (if j = ia then (1 / 2 : ℝ) else 0) + (if j = ib then (1 / 2 : ℝ) else 0)
  have hsum1 : Finset.univ.sum w = 1 := by
    simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have hcomb : Finset.univ.affineCombination ℝ T.points w =
      midpoint ℝ (T.points ia) (T.points ib) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1]
    simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div, smul_add]
  have hcim : (FiniteElement.simplexAffineBasis T).coord im
      (Finset.univ.affineCombination ℝ (FiniteElement.simplexAffineBasis T) w) = w im :=
    (FiniteElement.simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ im) hsum1
  have hb_eq : (⇑(FiniteElement.simplexAffineBasis T) : Fin 3 → Euc2) = T.points :=
    funext fun j ↦ FiniteElement.simplexAffineBasis_apply T j
  rw [hb_eq, hcomb, hmid, ← FiniteElement.simplexAffineBasis_apply T im] at hcim
  simp only [AffineBasis.coord_apply, ↓reduceIte, w] at hcim
  split_ifs at hcim with h1 h2 h3
  · exact absurd (hia.symm.trans ((congrArg T.points (h1.symm.trans h2)).trans hib)) hab
  · norm_num at hcim
  · norm_num at hcim
  · norm_num at hcim

/-- **Coarsest NVB Refinement Theorem**
(`\mathrm{refine}(\mathcal{T}_\bullet, \mathcal{M}_\bullet)`):
If `T_c` is any conforming NVB refinement of `T_b` whose vertex set contains `M_b`, then `T_c` is
a conforming NVB refinement of `nvbRefineByMidpoints T_b M_b` (and in particular
`(nvbRefineByMidpoints T_b M_b).vertices ⊆ T_c.vertices`). -/
theorem nvbRefineByMidpoints_coarsest {D : Opens Euc2} (T_b T_c : SimplicialMesh2D D)
    {M_b : Finset Euc2} (hT_c : IsNVBRefinement T_b T_c) (hM_c : M_b ⊆ T_c.vertices) :
    IsNVBRefinement (nvbRefineByMidpoints T_b M_b) T_c ∧
      (nvbRefineByMidpoints T_b M_b).vertices ⊆ T_c.vertices := by
  classical
  obtain ⟨t, ht⟩ := hT_c
  let E₁ : Finset (Finset Euc2) :=
    T_b.edges.filter fun e ↦ Geometry.SimplicialComplex.edgeMidpoint e ∈ T_c.vertices
  have hM_sub_E₁ : edgesOfMidpoints T_b M_b ⊆ E₁ := by
    intro e he
    rw [mem_edgesOfMidpoints_iff] at he
    exact Finset.mem_filter.mpr ⟨he.1, hM_c he.2⟩
  have hE₁_closed : IsNVBClosed T_b E₁ := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro T hT hlhr
    have hnotleaf : ∀ e, e ∈ E₁ → (e = leftEdge T ∨ e = rightEdge T) → t T ≠ .leaf := by
      intro e heE heLR hleaf
      have hTin : T ∈ T_c.mesh := by
        rw [ht, Finset.mem_biUnion]
        exact ⟨T, hT, hleaf ▸ mem_nvbLeaves_leaf.mpr rfl⟩
      have hmid_vert : Geometry.SimplicialComplex.edgeMidpoint e ∈ T_c.vertices :=
        (Finset.mem_filter.mp heE).2
      have hpair : ∃ a b, a ≠ b ∧ a ∈ triVertices T ∧ b ∈ triVertices T ∧ e = {a, b} := by
        rcases heLR with rfl | rfl
        · refine ⟨T.points 2, T.points 0, ?_, mem_triVertices_iff.mpr ⟨2, rfl⟩,
            mem_triVertices_iff.mpr ⟨0, rfl⟩, leftEdge_def T⟩
          intro h; exact absurd (T.independent.injective h) (by decide)
        · refine ⟨T.points 1, T.points 2, ?_, mem_triVertices_iff.mpr ⟨1, rfl⟩,
            mem_triVertices_iff.mpr ⟨2, rfl⟩, rightEdge_def T⟩
          intro h; exact absurd (T.independent.injective h) (by decide)
      obtain ⟨a, b, hab, ha, hb, rfl⟩ := hpair
      refine midpoint_notMem_triVertices hab ha hb ?_
      exact T_c.mem_triVertices_of_mem_vertices_of_mem_closedInterior hmid_vert hTin
        (midpoint_mem_closedInterior_of_pair_subset hab ha hb)
    have htne : t T ≠ .leaf := by
      rcases hlhr with hl | hr
      · exact hnotleaf (leftEdge T) hl (Or.inl rfl)
      · exact hnotleaf (rightEdge T) hr (Or.inr rfl)
    cases htree : t T with
    | leaf => exact (htne htree).elim
    | node l r =>
        refine Finset.mem_filter.mpr ⟨refEdge_mem_edges_of_mem hT, ?_⟩
        have h01 : T.points 0 ≠ T.points 1 := by
          intro h; exact absurd (T.independent.injective h) (by decide)
        have hmid_eq : Geometry.SimplicialComplex.edgeMidpoint (refEdge T) =
            (nvbLeft T).points 2 := by
          rw [refEdge_def, Geometry.SimplicialComplex.edgeMidpoint_pair h01, nvbLeft_points_two]
        obtain ⟨U, hUl, hmidU⟩ := mem_triVertices_biUnion_nvbLeaves (T := nvbLeft T) (t := l)
          (ξ := (nvbLeft T).points 2) (mem_triVertices_iff.mpr ⟨2, rfl⟩)
        refine T_c.mem_vertices_iff.mpr ⟨U, ?_, hmid_eq ▸ hmidU⟩
        rw [ht, Finset.mem_biUnion]
        exact ⟨T, hT, htree ▸ mem_nvbLeaves_node.mpr (Or.inl hUl)⟩
  let E_c := nvbEdgeClosure T_b (edgesOfMidpoints T_b M_b)
  have hEc_sub : E_c ⊆ E₁ := nvbEdgeClosure_minimal T_b hM_sub_E₁ hE₁_closed
  have hsub_tree : ∀ T ∈ T_b.mesh, (nvbTreeOfEdges E_c T).Subtree (t T) := by
    intro T hT
    rw [nvbTreeOfEdges_def, nvbTreeOfBools_def]
    by_cases href : refEdge T ∈ E_c
    · simp only [decide_eq_true href, ↓reduceIte]
      have href₁ : Geometry.SimplicialComplex.edgeMidpoint (refEdge T) ∈ T_c.vertices :=
        (Finset.mem_filter.mp (hEc_sub href)).2
      have htne : t T ≠ .leaf := by
        intro hleaf
        have hTin : T ∈ T_c.mesh := by
          rw [ht, Finset.mem_biUnion]
          exact ⟨T, hT, hleaf ▸ mem_nvbLeaves_leaf.mpr rfl⟩
        have h01 : T.points 0 ≠ T.points 1 := by
          intro h; exact absurd (T.independent.injective h) (by decide)
        have ha : T.points 0 ∈ triVertices T := mem_triVertices_iff.mpr ⟨0, rfl⟩
        have hb : T.points 1 ∈ triVertices T := mem_triVertices_iff.mpr ⟨1, rfl⟩
        rw [refEdge_def] at href₁
        exact midpoint_notMem_triVertices h01 ha hb
          (T_c.mem_triVertices_of_mem_vertices_of_mem_closedInterior href₁ hTin
            (midpoint_mem_closedInterior_of_pair_subset h01 ha hb))
      cases htree : t T with
      | leaf => exact (htne htree).elim
      | node l r =>
          refine ⟨?_, ?_⟩
          · by_cases hleft : leftEdge T ∈ E_c
            · simp only [decide_eq_true hleft, ↓reduceIte]
              have hleft₁ : Geometry.SimplicialComplex.edgeMidpoint (leftEdge T) ∈ T_c.vertices :=
                (Finset.mem_filter.mp (hEc_sub hleft)).2
              cases hl : l with
              | node _ _ => exact ⟨trivial, trivial⟩
              | leaf =>
                  have hLin : nvbLeft T ∈ T_c.mesh := by
                    rw [ht, Finset.mem_biUnion]
                    exact ⟨T, hT, htree ▸ mem_nvbLeaves_node.mpr
                      (Or.inl (hl ▸ mem_nvbLeaves_leaf.mpr rfl))⟩
                  have h20 : T.points 2 ≠ T.points 0 := by
                    intro h; exact absurd (T.independent.injective h) (by decide)
                  have ha : T.points 2 ∈ triVertices (nvbLeft T) :=
                    mem_triVertices_iff.mpr ⟨0, nvbLeft_points_zero T⟩
                  have hb : T.points 0 ∈ triVertices (nvbLeft T) :=
                    mem_triVertices_iff.mpr ⟨1, nvbLeft_points_one T⟩
                  rw [leftEdge_def] at hleft₁
                  exact False.elim (midpoint_notMem_triVertices h20 ha hb
                    (T_c.mem_triVertices_of_mem_vertices_of_mem_closedInterior hleft₁ hLin
                      (midpoint_mem_closedInterior_of_pair_subset h20 ha hb)))
            · simp only [decide_eq_false hleft, Bool.false_eq_true, ↓reduceIte]
              exact trivial
          · by_cases hright : rightEdge T ∈ E_c
            · simp only [decide_eq_true hright, ↓reduceIte]
              have hright₁ :
                  Geometry.SimplicialComplex.edgeMidpoint (rightEdge T) ∈ T_c.vertices :=
                (Finset.mem_filter.mp (hEc_sub hright)).2
              cases hr : r with
              | node _ _ => exact ⟨trivial, trivial⟩
              | leaf =>
                  have hRin : nvbRight T ∈ T_c.mesh := by
                    rw [ht, Finset.mem_biUnion]
                    exact ⟨T, hT, htree ▸ mem_nvbLeaves_node.mpr
                      (Or.inr (hr ▸ mem_nvbLeaves_leaf.mpr rfl))⟩
                  have h12 : T.points 1 ≠ T.points 2 := by
                    intro h; exact absurd (T.independent.injective h) (by decide)
                  have ha : T.points 1 ∈ triVertices (nvbRight T) :=
                    mem_triVertices_iff.mpr ⟨0, nvbRight_points_zero T⟩
                  have hb : T.points 2 ∈ triVertices (nvbRight T) :=
                    mem_triVertices_iff.mpr ⟨1, nvbRight_points_one T⟩
                  rw [rightEdge_def] at hright₁
                  exact False.elim (midpoint_notMem_triVertices h12 ha hb
                    (T_c.mem_triVertices_of_mem_vertices_of_mem_closedInterior hright₁ hRin
                      (midpoint_mem_closedInterior_of_pair_subset h12 ha hb)))
            · simp only [decide_eq_false hright, Bool.false_eq_true, ↓reduceIte]
              exact trivial
    · simp only [decide_eq_false href, Bool.false_eq_true, ↓reduceIte]
      exact trivial
  have hgraft_T : ∀ T ∈ T_b.mesh,
      ∃ f : Affine.Triangle ℝ Euc2 → NVBTree, (nvbTreeOfEdges E_c T).graft f T = t T :=
    fun T hT ↦ exists_graft_of_subtree T (hsub_tree T hT)
  let T_mid := nvbRefineByMidpoints T_b M_b
  have hparent : ∀ U ∈ T_mid.mesh,
      ∃ T ∈ T_b.mesh, U ∈ nvbLeaves T (nvbTreeOfEdges E_c T) := by
    intro U hU
    exact (mem_nvbRefineByEdges_mesh_iff T_b (edgesOfMidpoints T_b M_b)).mp hU
  let g : Affine.Triangle ℝ Euc2 → NVBTree := fun U ↦
    if hU : U ∈ T_mid.mesh then
      (hgraft_T (hparent U hU).choose (hparent U hU).choose_spec.1).choose U
    else .leaf
  have href_mid : IsNVBRefinement T_mid T_c := by
    refine ⟨g, ?_⟩
    rw [ht]
    ext V
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨T, hT, hVT⟩
      rw [← (hgraft_T T hT).choose_spec, nvbLeaves_graft, Finset.mem_biUnion] at hVT
      obtain ⟨U, hUT, hVU⟩ := hVT
      have hU : U ∈ T_mid.mesh :=
        (mem_nvbRefineByEdges_mesh_iff T_b (edgesOfMidpoints T_b M_b)).mpr ⟨T, hT, hUT⟩
      refine ⟨U, hU, ?_⟩
      have hTeq : (hparent U hU).choose = T := by
        by_contra hne
        obtain ⟨z, hz⟩ := FiniteElement.nonempty_interior_closedInterior U
        have hz1 := interior_closedInterior_subset_of_mem_nvbLeaves
          (hparent U hU).choose_spec.2 hz
        have hz2 := interior_closedInterior_subset_of_mem_nvbLeaves hUT hz
        exact Set.disjoint_left.mp
          (T_b.conforming.disjoint_interior (hparent U hU).choose_spec.1 hT hne) hz1 hz2
      have hgU : g U = (hgraft_T T hT).choose U := by
        have h1 : g U =
            (hgraft_T (hparent U hU).choose (hparent U hU).choose_spec.1).choose U := by
          dsimp only [g]
          split_ifs
          rfl
        rw [h1]
        subst hTeq
        rfl
      rwa [hgU]
    · rintro ⟨U, hU, hVU⟩
      obtain ⟨T, hT, hUT⟩ := hparent U hU
      have hTeq : (hparent U hU).choose = T := by
        by_contra hne
        obtain ⟨z, hz⟩ := FiniteElement.nonempty_interior_closedInterior U
        have hz1 := interior_closedInterior_subset_of_mem_nvbLeaves
          (hparent U hU).choose_spec.2 hz
        have hz2 := interior_closedInterior_subset_of_mem_nvbLeaves hUT hz
        exact Set.disjoint_left.mp
          (T_b.conforming.disjoint_interior (hparent U hU).choose_spec.1 hT hne) hz1 hz2
      have hgU : g U = (hgraft_T T hT).choose U := by
        have h1 : g U =
            (hgraft_T (hparent U hU).choose (hparent U hU).choose_spec.1).choose U := by
          dsimp only [g]
          split_ifs
          rfl
        rw [h1]
        subst hTeq
        rfl
      rw [hgU] at hVU
      refine ⟨T, hT, ?_⟩
      rw [← (hgraft_T T hT).choose_spec, nvbLeaves_graft, Finset.mem_biUnion]
      exact ⟨U, hUT, hVU⟩
  exact ⟨href_mid, href_mid.vertices_subset⟩

end CoarsestNVBRefinement

/-! ### 3. Child Adjacency and Diameter Bounds on `uniformRefine` -/

section UniformChildrenGeometry

private lemma exists_nvRefTri_edge_children {a b : Euc2} (hab : a ≠ b)
    (he : (by classical exact ({a, b} : Finset Euc2)) = refEdge nvRefTri ∨
      ({a, b} : Finset Euc2) = leftEdge nvRefTri ∨
      ({a, b} : Finset Euc2) = rightEdge nvRefTri) :
    ∃ V₁ ∈ nvbLeaves nvRefTri uniformNVBTree, ∃ V₂ ∈ nvbLeaves nvRefTri uniformNVBTree,
      a ∈ triVertices V₁ ∧ midpoint ℝ a b ∈ triVertices V₁ ∧
        midpoint ℝ a b ∈ triVertices V₂ ∧ b ∈ triVertices V₂ := by
  classical
  have hmem : ∀ V, V ∈ nvbLeaves nvRefTri uniformNVBTree ↔
      (V = nvLL ∨ V = nvLR) ∨ (V = nvRL ∨ V = nvRR) := by
    intro V
    simp only [uniformNVBTree_def, mem_nvbLeaves_node, mem_nvbLeaves_leaf]
    rfl
  have hpair : ∀ {p₀ p₁ : Euc2}, ({a, b} : Finset Euc2) = {p₀, p₁} →
      (a = p₀ ∧ b = p₁) ∨ (a = p₁ ∧ b = p₀) := by
    intro p₀ p₁ h
    have ha : a ∈ ({p₀, p₁} : Finset Euc2) := h ▸ Finset.mem_insert_self _ _
    have hb : b ∈ ({p₀, p₁} : Finset Euc2) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hab rfl).elim
  have hLR_in : nvLR ∈ nvbLeaves nvRefTri uniformNVBTree := (hmem _).mpr (Or.inl (Or.inr rfl))
  have hRL_in : nvRL ∈ nvbLeaves nvRefTri uniformNVBTree := (hmem _).mpr (Or.inr (Or.inl rfl))
  have hLL_in : nvLL ∈ nvbLeaves nvRefTri uniformNVBTree := (hmem _).mpr (Or.inl (Or.inl rfl))
  have hRR_in : nvRR ∈ nvbLeaves nvRefTri uniformNVBTree := (hmem _).mpr (Or.inr (Or.inr rfl))
  rcases he with href | hleft | hright
  · rw [refEdge_def] at href
    rcases hpair href with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨nvLR, hLR_in, nvRL, hRL_in,
        mem_triVertices_iff.mpr ⟨0, by simp [nvLR_points]⟩,
        mem_triVertices_iff.mpr ⟨1, by simp [nvLR_points, midpoint_eq_smul_add]⟩,
        mem_triVertices_iff.mpr ⟨0, by simp [nvRL_points, midpoint_eq_smul_add]⟩,
        mem_triVertices_iff.mpr ⟨1, by simp [nvRL_points]⟩⟩
    · rw [midpoint_comm]
      refine ⟨nvRL, hRL_in, nvLR, hLR_in,
        mem_triVertices_iff.mpr ⟨1, by simp [nvRL_points]⟩,
        mem_triVertices_iff.mpr ⟨0, by simp [nvRL_points, midpoint_eq_smul_add]⟩,
        mem_triVertices_iff.mpr ⟨1, by simp [nvLR_points, midpoint_eq_smul_add]⟩,
        mem_triVertices_iff.mpr ⟨0, by simp [nvLR_points]⟩⟩
  · rw [leftEdge_def] at hleft
    rcases hpair hleft with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨nvLL, hLL_in, nvLR, hLR_in,
        mem_triVertices_iff.mpr ⟨1, by simp [nvLL_points]⟩,
        mem_triVertices_iff.mpr ⟨2, by simp [nvLL_points, midpoint_eq_smul_add]⟩,
        mem_triVertices_iff.mpr ⟨2, by simp [nvLR_points, midpoint_eq_smul_add]⟩,
        mem_triVertices_iff.mpr ⟨0, by simp [nvLR_points]⟩⟩
    · rw [midpoint_comm]
      refine ⟨nvLR, hLR_in, nvLL, hLL_in,
        mem_triVertices_iff.mpr ⟨0, by simp [nvLR_points]⟩,
        mem_triVertices_iff.mpr ⟨2, by simp [nvLR_points, midpoint_eq_smul_add]⟩,
        mem_triVertices_iff.mpr ⟨2, by simp [nvLL_points, midpoint_eq_smul_add]⟩,
        mem_triVertices_iff.mpr ⟨1, by simp [nvLL_points]⟩⟩
  · rw [rightEdge_def] at hright
    rcases hpair hright with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨nvRL, hRL_in, nvRR, hRR_in,
        mem_triVertices_iff.mpr ⟨1, by simp [nvRL_points]⟩,
        mem_triVertices_iff.mpr ⟨2, by simp [nvRL_points, midpoint_eq_smul_add]⟩,
        mem_triVertices_iff.mpr ⟨2, by simp [nvRR_points, midpoint_eq_smul_add]⟩,
        mem_triVertices_iff.mpr ⟨0, by simp [nvRR_points]⟩⟩
    · rw [midpoint_comm]
      refine ⟨nvRR, hRR_in, nvRL, hRL_in,
        mem_triVertices_iff.mpr ⟨0, by simp [nvRR_points]⟩,
        mem_triVertices_iff.mpr ⟨2, by simp [nvRR_points, midpoint_eq_smul_add]⟩,
        mem_triVertices_iff.mpr ⟨2, by simp [nvRL_points, midpoint_eq_smul_add]⟩,
        mem_triVertices_iff.mpr ⟨1, by simp [nvRL_points]⟩⟩

/-- For any coarse triangle `T` and any edge `{a, b}` of `T`, two uniform NVB children
`U₁, U₂ ∈ nvbLeaves T uniformNVBTree` meet at `midpoint ℝ a b` with `a ∈ triVertices U₁` and
`b ∈ triVertices U₂`. -/
theorem exists_uniformRefine_edge_children (T : Affine.Triangle ℝ Euc2) {a b : Euc2}
    (hab : a ≠ b) (he : (by classical exact ({a, b} : Finset Euc2)) ⊆ triVertices T) :
    ∃ U₁ ∈ nvbLeaves T uniformNVBTree, ∃ U₂ ∈ nvbLeaves T uniformNVBTree,
      a ∈ triVertices U₁ ∧ midpoint ℝ a b ∈ triVertices U₁ ∧
        midpoint ℝ a b ∈ triVertices U₂ ∧ b ∈ triVertices U₂ := by
  classical
  obtain ⟨k, hk⟩ := edge_eq_facetEdge_of_subset_triVertices he (Finset.card_pair hab)
  let Φ := nvChart T
  let a₀ := Φ.symm a
  let b₀ := Φ.symm b
  have hab₀ : a₀ ≠ b₀ := fun h ↦ hab (Φ.symm.injective h)
  have he₀ : ({a₀, b₀} : Finset Euc2) = refEdge nvRefTri ∨
      ({a₀, b₀} : Finset Euc2) = leftEdge nvRefTri ∨
      ({a₀, b₀} : Finset Euc2) = rightEdge nvRefTri := by
    have hmap_pair : Φ '' (({a₀, b₀} : Finset Euc2) : Set Euc2) = ({a, b} : Finset Euc2) := by
      ext z
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton, Φ.apply_symm_apply, a₀, b₀]
    have himg_edge : ∀ j : Fin 3,
        Φ '' ((facetEdge nvRefTri j : Finset Euc2) : Set Euc2) =
          (facetEdge T j : Finset Euc2) := by
      intro j
      ext z
      simp only [facetEdge_def, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton, Φ]
      fin_cases j
      · change z ∈ {nvChart T (facetVerts nvRefTri 0).1, nvChart T (facetVerts nvRefTri 0).2} ↔
          z ∈ {(facetVerts T 0).1, (facetVerts T 0).2}
        simp only [facetVerts_zero, nvChart_apply_vertex]
      · change z ∈ {nvChart T (facetVerts nvRefTri 1).1, nvChart T (facetVerts nvRefTri 1).2} ↔
          z ∈ {(facetVerts T 1).1, (facetVerts T 1).2}
        simp only [facetVerts_one, nvChart_apply_vertex]
      · change z ∈ {nvChart T (facetVerts nvRefTri 2).1, nvChart T (facetVerts nvRefTri 2).2} ↔
          z ∈ {(facetVerts T 2).1, (facetVerts T 2).2}
        simp only [facetVerts_two, nvChart_apply_vertex]
    have hsub0 : ∀ j : Fin 3, facetEdge T j = {a, b} → {a₀, b₀} = facetEdge nvRefTri j := by
      intro j hj
      ext z
      rw [← Finset.mem_coe, ← Finset.mem_coe]
      constructor
      · intro hz
        have hΦz : Φ z ∈ (facetEdge T j : Set Euc2) := by
          rw [hj, ← hmap_pair]; exact Set.mem_image_of_mem Φ hz
        rw [← himg_edge j] at hΦz
        rcases hΦz with ⟨w, hw, hwz⟩
        rwa [← Φ.injective hwz]
      · intro hz
        have hΦz : Φ z ∈ (({a, b} : Finset Euc2) : Set Euc2) := by
          rw [← hj, ← himg_edge j]; exact Set.mem_image_of_mem Φ hz
        rw [← hmap_pair] at hΦz
        rcases hΦz with ⟨w, hw, hwz⟩
        rwa [← Φ.injective hwz]
    match k with
    | 0 =>
        have h0 := hsub0 0 hk
        rw [facetEdge_zero_eq_rightEdge] at h0
        exact Or.inr (Or.inr h0)
    | 1 =>
        have h1 := hsub0 1 hk
        rw [facetEdge_one_eq_leftEdge] at h1
        exact Or.inr (Or.inl h1)
    | 2 =>
        have h2 := hsub0 2 hk
        rw [facetEdge_two_eq_refEdge] at h2
        exact Or.inl h2
  obtain ⟨V₁, hV₁, V₂, hV₂, ha₁, hm₁, hm₂, hb₂⟩ := exists_nvRefTri_edge_children hab₀ he₀
  let U₁ := V₁.map Φ.toAffineMap Φ.injective
  let U₂ := V₂.map Φ.toAffineMap Φ.injective
  have hU₁ : U₁ ∈ nvbLeaves T uniformNVBTree := by
    rw [← map_nvRefTri_nvChart T, mem_nvbLeaves_map_iff]
    exact ⟨V₁, hV₁, rfl⟩
  have hU₂ : U₂ ∈ nvbLeaves T uniformNVBTree := by
    rw [← map_nvRefTri_nvChart T, mem_nvbLeaves_map_iff]
    exact ⟨V₂, hV₂, rfl⟩
  have hmap_vert : ∀ (V : Affine.Triangle ℝ Euc2) {x : Euc2},
      x ∈ triVertices V → Φ x ∈ triVertices (V.map Φ.toAffineMap Φ.injective) := by
    intro V x hx
    rw [← Finset.mem_coe, triVertices_map_set]
    exact Set.mem_image_of_mem Φ hx
  have hmidΦ : Φ (midpoint ℝ a₀ b₀) = midpoint ℝ a b := by
    simp [a₀, b₀]
  refine ⟨U₁, hU₁, U₂, hU₂, ?_, ?_, ?_, ?_⟩
  · simpa [a₀] using hmap_vert V₁ ha₁
  · simpa [hmidΦ] using hmap_vert V₁ hm₁
  · simpa [hmidΦ] using hmap_vert V₂ hm₂
  · simpa [b₀] using hmap_vert V₂ hb₂

/-- Every uniform NVB child `U ∈ nvbLeaves T uniformNVBTree` has diameter at least one quarter
of its parent `T`'s diameter. -/
theorem diam_parent_le_four_mul_diam_child (T : Affine.Triangle ℝ Euc2)
    {U : Affine.Triangle ℝ Euc2} (hU : U ∈ nvbLeaves T uniformNVBTree) :
    Metric.diam T.closedInterior ≤ 4 * Metric.diam U.closedInterior := by
  classical
  have hU_cases :
      U = nvbLeft (nvbLeft T) ∨ U = nvbRight (nvbLeft T) ∨
        U = nvbLeft (nvbRight T) ∨ U = nvbRight (nvbRight T) := by
    simp only [uniformNVBTree_def, mem_nvbLeaves_node, mem_nvbLeaves_leaf] at hU
    rcases hU with (h | h) | (h | h) <;> tauto
  have hverts_bound : ∀ i j : Fin 3, dist (T.points i) (T.points j) ≤
      4 * Metric.diam U.closedInterior := by
    have hmem_vert : ∀ k : Fin 3, U.points k ∈ U.closedInterior := fun k ↦ by
      rw [← convexHull_triVertices]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_triVertices_iff.mpr ⟨k, rfl⟩))
    have hdU : ∀ p q : Fin 3, norm (U.points p - U.points q) ≤ Metric.diam U.closedInterior :=
      fun p q ↦ by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem (FiniteElement.isBounded_closedInterior U)
          (hmem_vert p) (hmem_vert q)
    have h02 : norm (T.points 0 - T.points 2) ≤ 2 * Metric.diam U.closedInterior := by
      rcases hU_cases with rfl | rfl | rfl | rfl
      · have hvec : T.points 0 - T.points 2 =
            (2 : ℝ) • ((nvbLeft (nvbLeft T)).points 2 - (nvbLeft (nvbLeft T)).points 1) := by
          simp only [nvbLeft_points_two, nvbLeft_points_one, nvbLeft_points_zero,
            midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div]
          module
        rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [hdU 2 1]
      · have hvec : T.points 0 - T.points 2 =
            (2 : ℝ) • ((nvbRight (nvbLeft T)).points 0 - (nvbRight (nvbLeft T)).points 2) := by
          simp only [nvbRight_points_zero, nvbRight_points_two, nvbLeft_points_zero,
            nvbLeft_points_one, midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div]
          module
        rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [hdU 0 2]
      · have hvec : T.points 0 - T.points 2 =
            (2 : ℝ) • ((nvbLeft (nvbRight T)).points 0 - (nvbLeft (nvbRight T)).points 2) := by
          simp only [nvbLeft_points_zero, nvbLeft_points_two, nvbRight_points_zero,
            nvbRight_points_one, nvbRight_points_two, midpoint_eq_smul_add, invOf_eq_inv,
            inv_eq_one_div]
          module
        rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [hdU 0 2]
      · have hvec : T.points 0 - T.points 2 =
            (2 : ℝ) • ((nvbRight (nvbRight T)).points 1 - (nvbRight (nvbRight T)).points 2) := by
          simp only [nvbRight_points_one, nvbRight_points_two, nvbRight_points_zero,
            midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div]
          module
        rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [hdU 1 2]
    have h12 : norm (T.points 1 - T.points 2) ≤ 2 * Metric.diam U.closedInterior := by
      rcases hU_cases with rfl | rfl | rfl | rfl
      · have hvec : T.points 1 - T.points 2 =
            (2 : ℝ) • ((nvbLeft (nvbLeft T)).points 0 - (nvbLeft (nvbLeft T)).points 2) := by
          simp only [nvbLeft_points_zero, nvbLeft_points_two, nvbLeft_points_one,
            midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div]
          module
        rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [hdU 0 2]
      · have hvec : T.points 1 - T.points 2 =
            (2 : ℝ) • ((nvbRight (nvbLeft T)).points 1 - (nvbRight (nvbLeft T)).points 2) := by
          simp only [nvbRight_points_one, nvbRight_points_two, nvbLeft_points_zero,
            nvbLeft_points_one, nvbLeft_points_two, midpoint_eq_smul_add, invOf_eq_inv,
            inv_eq_one_div]
          module
        rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [hdU 1 2]
      · have hvec : T.points 1 - T.points 2 =
            (2 : ℝ) • ((nvbLeft (nvbRight T)).points 1 - (nvbLeft (nvbRight T)).points 2) := by
          simp only [nvbLeft_points_one, nvbLeft_points_two, nvbRight_points_zero,
            nvbRight_points_one, midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div]
          module
        rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [hdU 1 2]
      · have hvec : T.points 1 - T.points 2 =
            (2 : ℝ) • ((nvbRight (nvbRight T)).points 2 - (nvbRight (nvbRight T)).points 0) := by
          simp only [nvbRight_points_two, nvbRight_points_zero, nvbRight_points_one,
            midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div]
          module
        rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [hdU 2 0]
    have h01 : norm (T.points 0 - T.points 1) ≤ 4 * Metric.diam U.closedInterior := by
      have hsub : T.points 0 - T.points 1 = (T.points 0 - T.points 2) - (T.points 1 - T.points 2) :=
        by abel
      rw [hsub]
      exact (norm_sub_le _ _).trans (by linarith)
    have hd_nonneg : 0 ≤ Metric.diam U.closedInterior := Metric.diam_nonneg
    intro i j
    rw [dist_eq_norm]
    match i, j with
    | 0, 0 => rw [sub_self, norm_zero]; positivity
    | 0, 1 => exact h01
    | 0, 2 => linarith
    | 1, 0 => rw [norm_sub_rev]; exact h01
    | 1, 1 => rw [sub_self, norm_zero]; positivity
    | 1, 2 => linarith
    | 2, 0 => rw [norm_sub_rev]; linarith
    | 2, 1 => rw [norm_sub_rev]; linarith
    | 2, 2 => rw [sub_self, norm_zero]; positivity
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  have hx_mem : x ∈ convexHull ℝ (Set.range T.points) :=
    T.convexHull_eq_closedInterior.symm ▸ hx
  have hy_mem : y ∈ convexHull ℝ (Set.range T.points) :=
    T.convexHull_eq_closedInterior.symm ▸ hy
  rw [convexHull_range_eq_exists_affineCombination T.points] at hx_mem hy_mem
  obtain ⟨sx, wx, hwx0, hwx1, rfl⟩ := hx_mem
  obtain ⟨sy, wy, hwy0, hwy1, rfl⟩ := hy_mem
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hwx1,
    Finset.affineCombination_eq_linear_combination _ _ _ hwy1, dist_eq_norm]
  have hdiff : ∑ i ∈ sx, wx i • T.points i - ∑ j ∈ sy, wy j • T.points j =
      ∑ i ∈ sx, ∑ j ∈ sy, (wx i * wy j) • (T.points i - T.points j) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    have hL : ∑ i ∈ sx, ∑ j ∈ sy, (wx i * wy j) • T.points i =
        ∑ i ∈ sx, wx i • T.points i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        ∑ j ∈ sy, (wx i * wy j) • T.points i = ∑ j ∈ sy, wy j • (wx i • T.points i) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, mul_smul]
        _ = (∑ j ∈ sy, wy j) • (wx i • T.points i) := (Finset.sum_smul).symm
        _ = wx i • T.points i := by rw [hwy1, one_smul]
    have hR : ∑ i ∈ sx, ∑ j ∈ sy, (wx i * wy j) • T.points j =
        ∑ j ∈ sy, wy j • T.points j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc
        ∑ i ∈ sx, (wx i * wy j) • T.points j = (∑ i ∈ sx, wx i) • (wy j • T.points j) := by
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
        _ = wy j • T.points j := by rw [hwx1, one_smul]
    rw [hL, hR]
  rw [hdiff]
  calc
    norm (∑ i ∈ sx, ∑ j ∈ sy, (wx i * wy j) • (T.points i - T.points j))
        ≤ ∑ i ∈ sx, norm (∑ j ∈ sy, (wx i * wy j) • (T.points i - T.points j)) :=
          norm_sum_le _ _
    _ ≤ ∑ i ∈ sx, ∑ j ∈ sy, norm ((wx i * wy j) • (T.points i - T.points j)) :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ = ∑ i ∈ sx, ∑ j ∈ sy, (wx i * wy j) * dist (T.points i) (T.points j) := by
          refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hwx0 i hi) (hwy0 j hj)), dist_eq_norm]
    _ ≤ ∑ i ∈ sx, ∑ j ∈ sy, (wx i * wy j) * (4 * Metric.diam U.closedInterior) := by
          refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
          exact mul_le_mul_of_nonneg_left (hverts_bound i j) (mul_nonneg (hwx0 i hi) (hwy0 j hj))
    _ = 4 * Metric.diam U.closedInterior := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hwy1, mul_one, hwx1, one_mul]

end UniformChildrenGeometry

/-! ### 4. Initial Unit-Square Triangulation -/

section UnitSquareInitialMesh

/-- Open unit square `(0, 1)^2` packaged as `TopologicalSpace.Opens Euc2`. -/
def unitSquareOpens : Opens Euc2 :=
  ⟨FiniteElement.TaylorHood.unitSquareOpen, FiniteElement.TaylorHood.isOpen_unitSquareOpen⟩

theorem unitSquareOpens_coe :
    (unitSquareOpens : Set Euc2) = FiniteElement.TaylorHood.unitSquareOpen := by rfl

/-- Uniform `N × N` (`2 N^2` triangles) conforming initial triangulation of `(0, 1)^2`
with newest vertices at the right-angle corners (`points 2`), ready for NVB refinement. -/
def uniformSquareInitialMesh (N : ℕ) (hN : 0 < N) : SimplicialMesh2D unitSquareOpens where
  mesh := FiniteElement.TaylorHood.uniformTriMesh N hN
  σ := 2 + 2 * Real.sqrt 2
  Q := 1
  conforming := FiniteElement.isConformingMesh_uniformTriMesh N hN
  vertexMatching := by
    classical
    intro T₁ h₁ T₂ h₂ x hx
    by_cases hne : T₁ = T₂
    · subst hne
      have hx' : x ∈ T₁.closedInterior := hx.1
      have hconv : convexHull ℝ
          ((Finset.univ.image T₁.points ∩ Finset.univ.image T₁.points : Finset Euc2) :
            Set Euc2) = T₁.closedInterior := by
        have hinter : Finset.univ.image T₁.points ∩ Finset.univ.image T₁.points =
            Finset.univ.image T₁.points := by ext z; simp
        rw [hinter, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          T₁.convexHull_eq_closedInterior]
      rwa [hconv]
    · have hconf := (FiniteElement.TaylorHood.isConformingTriangulation2D_uniformTriMesh N hN).2.2
        T₁ h₁ T₂ h₂ hne
      rcases hconf with hemp | ⟨i, j, hij, heq⟩ | ⟨i₁, i₂, j₁, j₂, _, _, h1, h2, heq⟩
      · rw [hemp] at hx; exact False.elim hx
      · rw [heq, Set.mem_singleton_iff] at hx
        subst hx
        refine subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨?_, ?_⟩))
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hij.symm⟩
      · rw [heq] at hx
        refine (convex_convexHull ℝ _).segment_subset ?_ ?_ hx
        · refine subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨?_, ?_⟩))
          · exact Finset.mem_image.mpr ⟨i₁, Finset.mem_univ i₁, rfl⟩
          · exact Finset.mem_image.mpr ⟨j₁, Finset.mem_univ j₁, h1.symm⟩
        · refine subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨?_, ?_⟩))
          · exact Finset.mem_image.mpr ⟨i₂, Finset.mem_univ i₂, rfl⟩
          · exact Finset.mem_image.mpr ⟨j₂, Finset.mem_univ j₂, h2.symm⟩

theorem uniformSquareInitialMesh_mesh (N : ℕ) (hN : 0 < N) :
    (uniformSquareInitialMesh N hN).mesh = FiniteElement.TaylorHood.uniformTriMesh N hN := by rfl

end UnitSquareInitialMesh

end Papers.arxiv_2406_05028

end
