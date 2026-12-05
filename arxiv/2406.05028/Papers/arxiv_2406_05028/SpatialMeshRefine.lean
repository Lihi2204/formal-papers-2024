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

public import Papers.arxiv_2406_05028.SpatialMesh

/-!
# Newest Vertex Bisection Edge Closure and Conforming Refinement (Section 3.1)

This module formalizes NVB edge closure (`IsNVBClosed`, `nvbEdgeClosure`, `nvbTreeOfEdges`) and
the resulting conforming 2D simplicial mesh refinement `nvbRefineByEdges` (Section 3.1), together
with exact vertex-set and parent-containment lemmas.
Uniform 3-bisection refinement (`uniformRefine`), midpoint refinement (`nvbRefineByMidpoints`),
and the initial unit-square mesh live in `SpatialMeshUniform`.

## Main declarations

* `Papers.arxiv_2406_05028.IsNVBClosed`, `Papers.arxiv_2406_05028.nvbEdgeClosure`,
  `Papers.arxiv_2406_05028.nvbTreeOfEdges`: NVB edge closure and its minimal closure API.
* `Papers.arxiv_2406_05028.nvbRefineByEdges`: conforming `SimplicialMesh2D D` obtained by closing
  a marked edge set and bisecting every triangle via `nvbTreeOfBools`.
* `Papers.arxiv_2406_05028.mem_nvbRefineByEdges_mesh_iff`,
  `Papers.arxiv_2406_05028.mem_nvbRefineByEdges_vertices_iff`: exact triangle and vertex
  characterizations for `nvbRefineByEdges`.

## Source correspondence

* `goascfem_revised.tex`, Section 3.1 (`\label{sec:spatial:discrete}`, lines 545–588):
  * NVB mesh closure and conforming bisection refinement building block for
    `\mathrm{refine}(T_•, M_•)`: `IsNVBClosed`, `nvbEdgeClosure`, `nvbRefineByEdges`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_05028

open Bornology Filter MeasureTheory Metric PaperLib Set TopologicalSpace

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. NVB Edge Closure and Per-Triangle Bisection Trees -/

section NVBClosure

/-- A subset `E_c ⊆ T_b.edges` is NVB-closed when marking either non-reference edge (`leftEdge T`
or `rightEdge T`) of any coarse triangle `T ∈ T_b.mesh` forces marking `refEdge T`. -/
def IsNVBClosed {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E_c : Finset (Finset Euc2)) : Prop :=
  E_c ⊆ T_b.edges ∧
    ∀ T ∈ T_b.mesh, leftEdge T ∈ E_c ∨ rightEdge T ∈ E_c → refEdge T ∈ E_c

/-- Characterization of `IsNVBClosed T_b E_c`. -/
theorem isNVBClosed_iff {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E_c : Finset (Finset Euc2)) :
    IsNVBClosed T_b E_c ↔ E_c ⊆ T_b.edges ∧
      ∀ T ∈ T_b.mesh, leftEdge T ∈ E_c ∨ rightEdge T ∈ E_c → refEdge T ∈ E_c :=
  Iff.rfl

/-- Single NVB closure step adding `refEdge T` whenever `leftEdge T` or `rightEdge T` is marked. -/
def nvbEdgeStep {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E : Finset (Finset Euc2)) : Finset (Finset Euc2) :=
  by
    classical
    exact E ∪ (T_b.mesh.filter fun T ↦ leftEdge T ∈ E ∨ rightEdge T ∈ E).image refEdge

/-- Minimal NVB-closed superset of `E_m ∩ T_b.edges` inside `T_b.edges`. -/
def nvbEdgeClosure {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E_m : Finset (Finset Euc2)) : Finset (Finset Euc2) :=
  by
    classical
    exact (nvbEdgeStep T_b)^[T_b.edges.card] (E_m ∩ T_b.edges)

/-- Definitional unfolding of `nvbEdgeStep`. -/
theorem nvbEdgeStep_def {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E : Finset (Finset Euc2)) :
    nvbEdgeStep T_b E =
      (by classical exact E ∪
        (T_b.mesh.filter fun T ↦ leftEdge T ∈ E ∨ rightEdge T ∈ E).image refEdge) :=
  rfl

/-- Definitional unfolding of `nvbEdgeClosure`. -/
theorem nvbEdgeClosure_def {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E_m : Finset (Finset Euc2)) :
    nvbEdgeClosure T_b E_m =
      (by classical exact (nvbEdgeStep T_b)^[T_b.edges.card] (E_m ∩ T_b.edges)) :=
  rfl

private lemma refEdge_mem_edges {D : Opens Euc2} {T_b : SimplicialMesh2D D}
    {T : Affine.Triangle ℝ Euc2} (hT : T ∈ T_b.mesh) : refEdge T ∈ T_b.edges := by
  rw [← facetEdge_two_eq_refEdge, T_b.mem_edges_iff]
  exact ⟨T, hT, facetEdge_subset_triVertices T 2, card_facetEdge T 2⟩

private lemma leftEdge_mem_edges {D : Opens Euc2} {T_b : SimplicialMesh2D D}
    {T : Affine.Triangle ℝ Euc2} (hT : T ∈ T_b.mesh) : leftEdge T ∈ T_b.edges := by
  rw [← facetEdge_one_eq_leftEdge, T_b.mem_edges_iff]
  exact ⟨T, hT, facetEdge_subset_triVertices T 1, card_facetEdge T 1⟩

private lemma rightEdge_mem_edges {D : Opens Euc2} {T_b : SimplicialMesh2D D}
    {T : Affine.Triangle ℝ Euc2} (hT : T ∈ T_b.mesh) : rightEdge T ∈ T_b.edges := by
  rw [← facetEdge_zero_eq_rightEdge, T_b.mem_edges_iff]
  exact ⟨T, hT, facetEdge_subset_triVertices T 0, card_facetEdge T 0⟩

private lemma subset_nvbEdgeStep {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E : Finset (Finset Euc2)) : E ⊆ nvbEdgeStep T_b E := by
  classical rw [nvbEdgeStep_def]; exact Finset.subset_union_left

private lemma nvbEdgeStep_subset_edges {D : Opens Euc2} {T_b : SimplicialMesh2D D}
    {E : Finset (Finset Euc2)} (hE : E ⊆ T_b.edges) : nvbEdgeStep T_b E ⊆ T_b.edges := by
  classical
  rw [nvbEdgeStep_def, Finset.union_subset_iff]
  refine ⟨hE, ?_⟩
  intro e he
  rcases Finset.mem_image.mp he with ⟨T, hTf, rfl⟩
  exact refEdge_mem_edges (Finset.mem_filter.mp hTf).1

private lemma nvbEdgeStep_mono {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {E₁ E₂ : Finset (Finset Euc2)} (h : E₁ ⊆ E₂) :
    nvbEdgeStep T_b E₁ ⊆ nvbEdgeStep T_b E₂ := by
  classical
  simp only [nvbEdgeStep_def]
  intro e he
  rcases Finset.mem_union.mp he with he₁ | he₂
  · exact Finset.mem_union_left _ (h he₁)
  · rcases Finset.mem_image.mp he₂ with ⟨T, hTf, rfl⟩
    rcases Finset.mem_filter.mp hTf with ⟨hT, hl | hr⟩
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, Or.inl (h hl)⟩, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, Or.inr (h hr)⟩, rfl⟩)

private lemma iterate_subset_iterate_add {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (S : Finset (Finset Euc2)) (k : ℕ) :
    (nvbEdgeStep T_b)^[k] S ⊆ (nvbEdgeStep T_b)^[k + 1] S := by
  rw [Function.iterate_succ_apply']
  exact subset_nvbEdgeStep T_b _

private lemma iterate_subset_edges {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {S : Finset (Finset Euc2)} (hS : S ⊆ T_b.edges) (k : ℕ) :
    (nvbEdgeStep T_b)^[k] S ⊆ T_b.edges := by
  induction k with
  | zero => exact hS
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact nvbEdgeStep_subset_edges ih

private lemma iterate_stabilizes_of_eq {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (S : Finset (Finset Euc2)) {k : ℕ}
    (hk : (nvbEdgeStep T_b)^[k + 1] S = (nvbEdgeStep T_b)^[k] S) (m : ℕ) :
    (nvbEdgeStep T_b)^[k + m] S = (nvbEdgeStep T_b)^[k] S := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [show k + (m + 1) = (k + m) + 1 by omega, Function.iterate_succ_apply', ih,
        ← Function.iterate_succ_apply' (nvbEdgeStep T_b) k S, hk]

/-- The NVB edge closure `nvbEdgeClosure T_b E_m` is contained in `T_b.edges`. -/
theorem nvbEdgeClosure_subset_edges {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E_m : Finset (Finset Euc2)) : nvbEdgeClosure T_b E_m ⊆ T_b.edges := by
  classical
  rw [nvbEdgeClosure_def]
  exact iterate_subset_edges T_b Finset.inter_subset_right _

/-- Every edge of `T_b` in `E_m` is included in `nvbEdgeClosure T_b E_m`. -/
theorem inter_edges_subset_nvbEdgeClosure {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E_m : Finset (Finset Euc2)) :
    (by classical exact E_m ∩ T_b.edges) ⊆ nvbEdgeClosure T_b E_m := by
  classical
  rw [nvbEdgeClosure_def]
  have hmono : ∀ n : ℕ, E_m ∩ T_b.edges ⊆ (nvbEdgeStep T_b)^[n] (E_m ∩ T_b.edges) := fun n ↦ by
    induction n with
    | zero => exact Finset.Subset.rfl
    | succ n ih => exact ih.trans (iterate_subset_iterate_add T_b _ n)
  exact hmono T_b.edges.card

/-- When `E_m ⊆ T_b.edges`, `E_m` is contained in `nvbEdgeClosure T_b E_m`. -/
theorem subset_nvbEdgeClosure {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {E_m : Finset (Finset Euc2)} (hE : E_m ⊆ T_b.edges) :
    E_m ⊆ nvbEdgeClosure T_b E_m := by
  classical
  rw [nvbEdgeClosure_def, Finset.inter_eq_left.mpr hE]
  have hmono : ∀ n : ℕ, E_m ⊆ (nvbEdgeStep T_b)^[n] E_m := fun n ↦ by
    induction n with
    | zero => exact Finset.Subset.rfl
    | succ n ih => exact ih.trans (iterate_subset_iterate_add T_b _ n)
  exact hmono T_b.edges.card

/-- `nvbEdgeClosure T_b E_m` is NVB-closed on `T_b`. -/
theorem isNVBClosed_nvbEdgeClosure {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E_m : Finset (Finset Euc2)) : IsNVBClosed T_b (nvbEdgeClosure T_b E_m) := by
  classical
  refine ⟨nvbEdgeClosure_subset_edges T_b E_m, ?_⟩
  let S := E_m ∩ T_b.edges
  let f := nvbEdgeStep T_b
  have hfix : f (nvbEdgeClosure T_b E_m) = nvbEdgeClosure T_b E_m := by
    by_contra hne
    have hstep : ∀ k ≤ T_b.edges.card, f^[k] S ≠ f^[k + 1] S := by
      intro k hk heq
      apply hne
      have hm := iterate_stabilizes_of_eq T_b S heq.symm (T_b.edges.card - k)
      have hm1 := iterate_stabilizes_of_eq T_b S heq.symm (T_b.edges.card + 1 - k)
      rw [show k + (T_b.edges.card - k) = T_b.edges.card by omega] at hm
      rw [show k + (T_b.edges.card + 1 - k) = T_b.edges.card + 1 by omega] at hm1
      change f (nvbEdgeClosure T_b E_m) = nvbEdgeClosure T_b E_m
      rw [nvbEdgeClosure_def]
      change f (f^[T_b.edges.card] S) = f^[T_b.edges.card] S
      rw [← Function.iterate_succ_apply' f T_b.edges.card S]
      exact hm1.trans hm.symm
    have hcard : ∀ k ≤ T_b.edges.card + 1, k ≤ (f^[k] S).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
          have hsub : f^[k] S ⊂ f^[k + 1] S :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨iterate_subset_iterate_add T_b S k, hstep k (by omega)⟩
          have hlt := Finset.card_lt_card hsub
          have ihk := ih (by omega)
          omega
    have hbig := hcard (T_b.edges.card + 1) le_rfl
    have hle : (f^[T_b.edges.card + 1] S).card ≤ T_b.edges.card :=
      Finset.card_le_card (iterate_subset_edges T_b
        (Finset.inter_subset_right (s₁ := E_m) (s₂ := T_b.edges)) (T_b.edges.card + 1))
    omega
  change nvbEdgeStep T_b (nvbEdgeClosure T_b E_m) = nvbEdgeClosure T_b E_m at hfix
  intro T hT hlhr
  have hmem : refEdge T ∈ nvbEdgeStep T_b (nvbEdgeClosure T_b E_m) := by
    rw [nvbEdgeStep_def]
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hlhr⟩, rfl⟩)
  rwa [hfix] at hmem

/-- `nvbEdgeClosure T_b E_m` is the minimal NVB-closed superset of `E_m ∩ T_b.edges`. -/
theorem nvbEdgeClosure_minimal {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {E_m E_c : Finset (Finset Euc2)} (hm : E_m ⊆ E_c) (hc : IsNVBClosed T_b E_c) :
    nvbEdgeClosure T_b E_m ⊆ E_c := by
  classical
  have hstep : ∀ {E : Finset (Finset Euc2)}, E ⊆ E_c → nvbEdgeStep T_b E ⊆ E_c := by
    intro E hE e he
    rw [nvbEdgeStep_def] at he
    rcases Finset.mem_union.mp he with heE | heImg
    · exact hE heE
    · rcases Finset.mem_image.mp heImg with ⟨T, hTf, rfl⟩
      rcases Finset.mem_filter.mp hTf with ⟨hT, hl | hr⟩
      · exact hc.2 T hT (Or.inl (hE hl))
      · exact hc.2 T hT (Or.inr (hE hr))
  have hiter : ∀ k : ℕ, (nvbEdgeStep T_b)^[k] (E_m ∩ T_b.edges) ⊆ E_c := by
    intro k
    induction k with
    | zero => exact Finset.inter_subset_left.trans hm
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hstep ih
  rw [nvbEdgeClosure_def]
  exact hiter T_b.edges.card

/-- Closing the full edge set `T_b.edges` yields `T_b.edges`. -/
@[simp]
theorem nvbEdgeClosure_edges {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    nvbEdgeClosure T_b T_b.edges = T_b.edges :=
  Finset.Subset.antisymm (nvbEdgeClosure_subset_edges T_b T_b.edges)
    (subset_nvbEdgeClosure T_b Finset.Subset.rfl)

/-- NVB bisection tree assigned to triangle `T` by edge-marking set `E`. -/
def nvbTreeOfEdges (E : Finset (Finset Euc2)) (T : Affine.Triangle ℝ Euc2) : NVBTree :=
  by
    classical
    exact nvbTreeOfBools
      (decide (refEdge T ∈ E)) (decide (leftEdge T ∈ E)) (decide (rightEdge T ∈ E))

/-- Definitional unfolding of `nvbTreeOfEdges`. -/
theorem nvbTreeOfEdges_def (E : Finset (Finset Euc2)) (T : Affine.Triangle ℝ Euc2) :
    nvbTreeOfEdges E T =
      (by
        classical
        exact nvbTreeOfBools
          (decide (refEdge T ∈ E)) (decide (leftEdge T ∈ E)) (decide (rightEdge T ∈ E))) :=
  rfl

/-- An NVB-closed edge set induces valid 3-edge booleans on every triangle in `T_b.mesh`. -/
theorem nvbValidBools_of_isNVBClosed {D : Opens Euc2} {T_b : SimplicialMesh2D D}
    {E_c : Finset (Finset Euc2)} (hc : IsNVBClosed T_b E_c) {T : Affine.Triangle ℝ Euc2}
    (hT : T ∈ T_b.mesh) :
    by
      classical
      exact NVBValidBools
        (decide (refEdge T ∈ E_c)) (decide (leftEdge T ∈ E_c)) (decide (rightEdge T ∈ E_c)) := by
  classical
  rw [nvbValidBools_iff]
  intro h
  simp only [decide_eq_true_eq] at h ⊢
  exact hc.2 T hT h

end NVBClosure

/-! ### 2. Conforming NVB Refinement from Marked Edges (`nvbRefineByEdges`) -/

section NVBRefineByEdges

private lemma edgeTrace_symm {U : Affine.Triangle ℝ Euc2} {p₀ p₁ : Euc2} {split : Bool}
    (h : EdgeTrace U p₀ p₁ split) : EdgeTrace U p₁ p₀ split := by
  classical
  rcases h with ⟨s, hsV, hsC, hsT⟩
  refine ⟨s, hsV, ?_, ?_⟩
  · rwa [segment_symm]
  · cases split
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsT ⊢
      exact hsT.trans (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        tauto)
    · simp only [↓reduceIte] at hsT ⊢
      have hmid : midpoint ℝ p₀ p₁ = midpoint ℝ p₁ p₀ := midpoint_comm p₀ p₁
      have hpair0 : ({p₀, midpoint ℝ p₀ p₁} : Finset Euc2) = {midpoint ℝ p₁ p₀, p₀} := by
        rw [hmid]; ext z; simp [or_comm]
      have hpair1 : ({midpoint ℝ p₀ p₁, p₁} : Finset Euc2) = {p₁, midpoint ℝ p₁ p₀} := by
        rw [hmid]; ext z; simp [or_comm]
      rcases hsT with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl (by rw [hmid])))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpair0))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpair1))))

private lemma nvRefTri_mem_triVertices_of_closedInterior {bRef bLeft bRight : Bool}
    (hv : NVBValidBools bRef bLeft bRight)
    {V : Affine.Triangle ℝ Euc2} (hV : V ∈ nvbLeaves nvRefTri (nvbTreeOfBools bRef bLeft bRight))
    {q : Euc2} (hq : q ∈ triVertices nvRefTri) (hqV : q ∈ V.closedInterior) :
    q ∈ triVertices V := by
  have hq' : q = FiniteElement.TaylorHood.vec2 2 0 ∨
      q = FiniteElement.TaylorHood.vec2 0 2 ∨ q = FiniteElement.TaylorHood.vec2 0 0 := by
    rcases mem_triVertices_iff.mp hq with ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl nvRefTri_points_zero
    · exact Or.inr (Or.inl nvRefTri_points_one)
    · exact Or.inr (Or.inr nvRefTri_points_two)
  have check_nvL1 : q ∈ nvL1.closedInterior → q ∈ triVertices nvL1 := fun hx ↦ by
    have ⟨h1, hdiag, hsum⟩ := (mem_nvL1_closedInterior_iff q).mp hx
    rcases hq' with rfl | rfl | rfl
    · exact mem_triVertices_iff.mpr ⟨1, by simp [nvL1_points]⟩
    · simp only [FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one] at hdiag
      linarith
    · exact mem_triVertices_iff.mpr ⟨0, by simp [nvL1_points]⟩
  have check_nvR1 : q ∈ nvR1.closedInterior → q ∈ triVertices nvR1 := fun hx ↦ by
    have ⟨h0, hdiag, hsum⟩ := (mem_nvR1_closedInterior_iff q).mp hx
    rcases hq' with rfl | rfl | rfl
    · simp only [FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one] at hdiag
      linarith
    · exact mem_triVertices_iff.mpr ⟨0, by simp [nvR1_points]⟩
    · exact mem_triVertices_iff.mpr ⟨1, by simp [nvR1_points]⟩
  have check_nvLL : q ∈ nvLL.closedInterior → q ∈ triVertices nvLL := fun hx ↦ by
    have ⟨h1, hdiag, hx0⟩ := (mem_nvLL_closedInterior_iff q).mp hx
    rcases hq' with rfl | rfl | rfl
    · simp only [FiniteElement.TaylorHood.vec2_zero] at hx0; linarith
    · simp only [FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one] at hdiag
      linarith
    · exact mem_triVertices_iff.mpr ⟨1, by simp [nvLL_points]⟩
  have check_nvLR : q ∈ nvLR.closedInterior → q ∈ triVertices nvLR := fun hx ↦ by
    have ⟨hx0, h1, hsum⟩ := (mem_nvLR_closedInterior_iff q).mp hx
    rcases hq' with rfl | rfl | rfl
    · exact mem_triVertices_iff.mpr ⟨0, by simp [nvLR_points]⟩
    · simp only [FiniteElement.TaylorHood.vec2_zero] at hx0; linarith
    · simp only [FiniteElement.TaylorHood.vec2_zero] at hx0; linarith
  have check_nvRL : q ∈ nvRL.closedInterior → q ∈ triVertices nvRL := fun hx ↦ by
    have ⟨h0, hx1, hsum⟩ := (mem_nvRL_closedInterior_iff q).mp hx
    rcases hq' with rfl | rfl | rfl
    · simp only [FiniteElement.TaylorHood.vec2_one] at hx1; linarith
    · exact mem_triVertices_iff.mpr ⟨1, by simp [nvRL_points]⟩
    · simp only [FiniteElement.TaylorHood.vec2_one] at hx1; linarith
  have check_nvRR : q ∈ nvRR.closedInterior → q ∈ triVertices nvRR := fun hx ↦ by
    have ⟨h0, hdiag, hx1⟩ := (mem_nvRR_closedInterior_iff q).mp hx
    rcases hq' with rfl | rfl | rfl
    · simp only [FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one] at hdiag
      linarith
    · simp only [FiniteElement.TaylorHood.vec2_one] at hx1; linarith
    · exact mem_triVertices_iff.mpr ⟨0, by simp [nvRR_points]⟩
  rw [nvbValidBools_iff] at hv
  rcases bRef with _ | _ <;> rcases bLeft with _ | _ <;> rcases bRight with _ | _
  · rw [mem_nvbLeaves_nvbTreeOfBools_false] at hV; subst hV; exact hq
  · exact absurd (hv (Or.inr rfl)) (by decide)
  · exact absurd (hv (Or.inl rfl)) (by decide)
  · exact absurd (hv (Or.inl rfl)) (by decide)
  · rcases (mem_nvbLeaves_nvRefTri_tff V).mp hV with rfl | rfl
    exacts [check_nvL1 hqV, check_nvR1 hqV]
  · rcases (mem_nvbLeaves_nvRefTri_tft V).mp hV with rfl | rfl | rfl
    exacts [check_nvL1 hqV, check_nvRL hqV, check_nvRR hqV]
  · rcases (mem_nvbLeaves_nvRefTri_ttf V).mp hV with (rfl | rfl) | rfl
    exacts [check_nvLL hqV, check_nvLR hqV, check_nvR1 hqV]
  · rcases (mem_nvbLeaves_nvRefTri_ttt V).mp hV with (rfl | rfl) | (rfl | rfl)
    exacts [check_nvLL hqV, check_nvLR hqV, check_nvRL hqV, check_nvRR hqV]

private lemma mem_triVertices_of_closedInterior_nvbLeaves (T : Affine.Triangle ℝ Euc2)
    {bRef bLeft bRight : Bool} (hv : NVBValidBools bRef bLeft bRight)
    {U : Affine.Triangle ℝ Euc2} (hU : U ∈ nvbLeaves T (nvbTreeOfBools bRef bLeft bRight))
    {q : Euc2} (hq : q ∈ triVertices T) (hqU : q ∈ U.closedInterior) :
    q ∈ triVertices U := by
  have hU' := hU
  rw [← map_nvRefTri_nvChart T, mem_nvbLeaves_map_iff] at hU'
  obtain ⟨V, hV, rfl⟩ := hU'
  let Φ := nvChart T
  have hq0 : Φ.symm q ∈ triVertices nvRefTri := by
    have hmem : q ∈ Φ '' (triVertices nvRefTri : Set Euc2) := by
      rw [← triVertices_map_set, map_nvRefTri_nvChart]
      exact Finset.mem_coe.mpr hq
    rcases hmem with ⟨x, hx, rfl⟩
    rwa [AffineEquiv.symm_apply_apply]
  have hqV : Φ.symm q ∈ V.closedInterior := by
    have himg : q ∈ Φ '' V.closedInterior := by
      rw [← AffineEquiv.coe_toAffineMap Φ, ← V.closedInterior_map (f := Φ.toAffineMap) Φ.injective]
      exact hqU
    rcases himg with ⟨x, hx, rfl⟩
    rwa [AffineEquiv.symm_apply_apply]
  have hres := nvRefTri_mem_triVertices_of_closedInterior hv hV hq0 hqV
  have hcoe : q ∈ (triVertices (V.map Φ.toAffineMap Φ.injective) : Set Euc2) := by
    rw [triVertices_map_set]
    exact ⟨Φ.symm q, Finset.mem_coe.mpr hres, Φ.apply_symm_apply q⟩
  exact Finset.mem_coe.mp hcoe

private lemma segParam_injective {p₀ p₁ : Euc2} (hne : p₀ ≠ p₁) :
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

private lemma pair_eq_of_segment_eq {p₀ p₁ q₀ q₁ : Euc2} (hp : p₀ ≠ p₁)
    (hseg : segment ℝ p₀ p₁ = segment ℝ q₀ q₁) :
    (by classical exact ({p₀, p₁} : Finset Euc2) = {q₀, q₁}) := by
  classical
  have hq0 : q₀ ∈ segment ℝ p₀ p₁ := hseg ▸ left_mem_segment ℝ q₀ q₁
  have hq1 : q₁ ∈ segment ℝ p₀ p₁ := hseg ▸ right_mem_segment ℝ q₀ q₁
  have hp0 : p₀ ∈ segment ℝ q₀ q₁ := hseg ▸ left_mem_segment ℝ p₀ p₁
  have hp1 : p₁ ∈ segment ℝ q₀ q₁ := hseg ▸ right_mem_segment ℝ p₀ p₁
  rw [segment_eq_image] at hq0 hq1 hp0 hp1
  rcases hq0 with ⟨t₀, ⟨ht0a, ht0b⟩, hqt0⟩
  rcases hq1 with ⟨t₁, ⟨ht1a, ht1b⟩, hqt1⟩
  rcases hp0 with ⟨s₀, ⟨hs0a, hs0b⟩, hps0⟩
  rcases hp1 with ⟨s₁, ⟨hs1a, hs1b⟩, hps1⟩
  dsimp only at hqt0 hqt1 hps0 hps1
  have hcomb0 : ((1 - s₀) * t₀ + s₀ * t₁) = 0 := by
    refine segParam_injective hp ?_
    calc
      (1 - ((1 - s₀) * t₀ + s₀ * t₁)) • p₀ + ((1 - s₀) * t₀ + s₀ * t₁) • p₁
          = (1 - s₀) • ((1 - t₀) • p₀ + t₀ • p₁) + s₀ • ((1 - t₁) • p₀ + t₁ • p₁) := by module
      _ = (1 - s₀) • q₀ + s₀ • q₁ := by rw [hqt0, hqt1]
      _ = p₀ := hps0
      _ = (1 - (0 : ℝ)) • p₀ + (0 : ℝ) • p₁ := by simp
  have hcomb1 : ((1 - s₁) * t₀ + s₁ * t₁) = 1 := by
    refine segParam_injective hp ?_
    calc
      (1 - ((1 - s₁) * t₀ + s₁ * t₁)) • p₀ + ((1 - s₁) * t₀ + s₁ * t₁) • p₁
          = (1 - s₁) • ((1 - t₀) • p₀ + t₀ • p₁) + s₁ • ((1 - t₁) • p₀ + t₁ • p₁) := by module
      _ = (1 - s₁) • q₀ + s₁ • q₁ := by rw [hqt0, hqt1]
      _ = p₁ := hps1
      _ = (1 - (1 : ℝ)) • p₀ + (1 : ℝ) • p₁ := by simp
  have hp0_mem : p₀ = q₀ ∨ p₀ = q₁ := by
    by_cases hs : s₀ < 1
    · have ht : t₀ = 0 := by nlinarith
      left; rw [← hqt0, ht]; simp
    · have hs1 : s₀ = 1 := by linarith
      have ht : t₁ = 0 := by rw [hs1] at hcomb0; linarith
      right; rw [← hqt1, ht]; simp
  have hp1_mem : p₁ = q₀ ∨ p₁ = q₁ := by
    have hcomb1' : (1 - s₁) * (1 - t₀) + s₁ * (1 - t₁) = 0 := by linarith
    by_cases hs : s₁ < 1
    · have ht : 1 - t₀ = 0 := by nlinarith
      left; rw [← hqt0, show t₀ = 1 by linarith]; simp
    · have hs1 : s₁ = 1 := by linarith
      have ht : 1 - t₁ = 0 := by rw [hs1] at hcomb1'; linarith
      right; rw [← hqt1, show t₁ = 1 by linarith]; simp
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact hp0_mem
    · exact hp1_mem
  · rintro (rfl | rfl)
    · rcases hp0_mem with h | h <;> rcases hp1_mem with h' | h'
      · exact (hp (h.trans h'.symm)).elim
      · exact Or.inl h.symm
      · exact Or.inr h'.symm
      · exact (hp (h.trans h'.symm)).elim
    · rcases hp0_mem with h | h <;> rcases hp1_mem with h' | h'
      · exact (hp (h.trans h'.symm)).elim
      · exact Or.inr h'.symm
      · exact Or.inl h.symm
      · exact (hp (h.trans h'.symm)).elim

private lemma facetEdge_eq_of_simplexFace_eq {T T' : Affine.Triangle ℝ Euc2} {j j' : Fin 3}
    (hface : FiniteElement.simplexFace T j = FiniteElement.simplexFace T' j') :
    facetEdge T j = facetEdge T' j' := by
  classical
  rw [simplexFace_eq_segment, simplexFace_eq_segment] at hface
  have hne : (facetVerts T j).1 ≠ (facetVerts T j).2 := by
    have hinj := T.independent.injective
    fin_cases j <;> exact fun h ↦ by have := hinj h; contradiction
  exact pair_eq_of_segment_eq hne hface

private def boolOfFacet (bRef bLeft bRight : Bool) (j : Fin 3) : Bool :=
  match j with
  | 0 => bRight
  | 1 => bLeft
  | 2 => bRef

private lemma boolOfFacet_decide {T : Affine.Triangle ℝ Euc2} {E : Finset (Finset Euc2)}
    (j : Fin 3) :
    (by
      classical
      exact boolOfFacet (decide (refEdge T ∈ E)) (decide (leftEdge T ∈ E))
        (decide (rightEdge T ∈ E)) j) =
      (by classical exact decide (facetEdge T j ∈ E)) := by
  classical
  fin_cases j
  · simp [boolOfFacet, facetEdge_zero_eq_rightEdge]
  · simp [boolOfFacet, facetEdge_one_eq_leftEdge]
  · simp [boolOfFacet, facetEdge_two_eq_refEdge]

private lemma openSimplexFace_sub_simplexFace (T : Affine.Triangle ℝ Euc2) (i : Fin 3) :
    FiniteElement.openSimplexFace T i ⊆ FiniteElement.simplexFace T i := by
  intro x hx
  rw [FiniteElement.mem_openSimplexFace_iff] at hx
  refine FiniteElement.mem_simplexFace_iff.mpr
    ⟨(FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg T x).mpr fun j ↦ ?_, hx.1⟩
  by_cases hj : j = i
  · rw [hj, hx.1]
  · exact (hx.2 j hj).le

private lemma facetVerts_ne (T : Affine.Triangle ℝ Euc2) (j : Fin 3) :
    (facetVerts T j).1 ≠ (facetVerts T j).2 := by
  have hinj := T.independent.injective
  fin_cases j <;> exact fun h ↦ by have := hinj h; contradiction

private lemma simplexFace_inter_subsingleton_of_ne (T : Affine.Triangle ℝ Euc2)
    {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂) :
    (FiniteElement.simplexFace T j₁ ∩ FiniteElement.simplexFace T j₂).Subsingleton := by
  intro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩
  have h1x := (FiniteElement.mem_simplexFace_iff.mp hx₁).2
  have h2x := (FiniteElement.mem_simplexFace_iff.mp hx₂).2
  have h1y := (FiniteElement.mem_simplexFace_iff.mp hy₁).2
  have h2y := (FiniteElement.mem_simplexFace_iff.mp hy₂).2
  have hsx := FiniteElement.sum_barycentricCoord T x
  have hsy := FiniteElement.sum_barycentricCoord T y
  rw [Fin.sum_univ_three] at hsx hsy
  have hcoord : ∀ m : Fin 3, FiniteElement.barycentricCoord T m x =
      FiniteElement.barycentricCoord T m y := by
    intro m
    fin_cases j₁ <;> fin_cases j₂ <;>
      first | exact (hne rfl).elim | (fin_cases m <;> simp_all)
  have hx := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
  have hy := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self y
  rw [← hx, ← hy]
  refine congrArg (Finset.univ.affineCombination ℝ T.points) (funext fun m ↦ ?_)
  simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_def] using
    hcoord m

private lemma simplexFace_disjoint_interior (T : Affine.Triangle ℝ Euc2) (j : Fin 3) :
    Disjoint (FiniteElement.simplexFace T j) (interior T.closedInterior) := by
  rw [Set.disjoint_left]
  intro x hxf hxi
  have hfront : x ∈ frontier T.closedInterior :=
    (FiniteElement.frontier_closedInterior_eq_iUnion_simplexFace T).symm ▸
      Set.mem_iUnion.mpr ⟨j, hxf⟩
  exact hfront.2 hxi

private lemma facet_cover_equal_face {T T' : Affine.Triangle ℝ Euc2}
    {bRef bLeft bRight bRef' bLeft' bRight' : Bool}
    (hv' : NVBValidBools bRef' bLeft' bRight')
    {j j' : Fin 3} (hface : FiniteElement.simplexFace T j = FiniteElement.simplexFace T' j')
    (hb_eq : boolOfFacet bRef bLeft bRight j = boolOfFacet bRef' bLeft' bRight' j')
    {U : Affine.Triangle ℝ Euc2} {k : Fin 3}
    (hsub : FiniteElement.simplexFace U k ⊆ FiniteElement.simplexFace T j)
    (hbU : let bj := match j with | 0 => bRight | 1 => bLeft | 2 => bRef
      if bj then
        FiniteElement.simplexFace U k =
          segment ℝ (facetVerts T j).1 (midpoint ℝ (facetVerts T j).1 (facetVerts T j).2) ∨
        FiniteElement.simplexFace U k =
          segment ℝ (midpoint ℝ (facetVerts T j).1 (facetVerts T j).2) (facetVerts T j).2
      else FiniteElement.simplexFace U k = FiniteElement.simplexFace T j) :
    ∃ U' ∈ nvbLeaves T' (nvbTreeOfBools bRef' bLeft' bRight'), ∃ k' : Fin 3,
      FiniteElement.simplexFace U k = FiniteElement.simplexFace U' k' := by
  have hTne := facetVerts_ne T j
  have hinjSeg := segParam_injective hTne
  have hmid_ne_1 : midpoint ℝ (facetVerts T j).1 (facetVerts T j).2 ≠ (facetVerts T j).1 := by
    intro h
    have heq := hinjSeg (by
      calc
        (1 - (1 / 2 : ℝ)) • (facetVerts T j).1 + (1 / 2 : ℝ) • (facetVerts T j).2
            = midpoint ℝ (facetVerts T j).1 (facetVerts T j).2 := by
              rw [midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div]; module
        _ = (facetVerts T j).1 := h
        _ = (1 - (0 : ℝ)) • (facetVerts T j).1 + (0 : ℝ) • (facetVerts T j).2 := by simp)
    norm_num at heq
  have hmid_ne_2 : midpoint ℝ (facetVerts T j).1 (facetVerts T j).2 ≠ (facetVerts T j).2 := by
    intro h
    have heq := hinjSeg (by
      calc
        (1 - (1 / 2 : ℝ)) • (facetVerts T j).1 + (1 / 2 : ℝ) • (facetVerts T j).2
            = midpoint ℝ (facetVerts T j).1 (facetVerts T j).2 := by
              rw [midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div]; module
        _ = (facetVerts T j).2 := h
        _ = (1 - (1 : ℝ)) • (facetVerts T j).1 + (1 : ℝ) • (facetVerts T j).2 := by simp)
    norm_num at heq
  have hpair := facetEdge_eq_of_simplexFace_eq hface
  have hend : ((facetVerts T' j').1 = (facetVerts T j).1 ∧
      (facetVerts T' j').2 = (facetVerts T j).2) ∨
      ((facetVerts T' j').1 = (facetVerts T j).2 ∧
      (facetVerts T' j').2 = (facetVerts T j).1) := by
    classical
    have hf1 : (facetVerts T' j').1 ∈ facetEdge T j := by
      rw [hpair, facetEdge_def]; exact Finset.mem_insert_self _ _
    have hf2 : (facetVerts T' j').2 ∈ facetEdge T j := by
      rw [hpair, facetEdge_def]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hT'ne := facetVerts_ne T' j'
    simp only [facetEdge_def, Finset.mem_insert, Finset.mem_singleton] at hf1 hf2
    rcases hf1 with h1 | h1 <;> rcases hf2 with h2 | h2
    · exact (hT'ne (h1.trans h2.symm)).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (hT'ne (h1.trans h2.symm)).elim
  have hUne := facetVerts_ne U k
  set m₀ := midpoint ℝ (facetVerts U k).1 (facetVerts U k).2
  have hm₀_mem : m₀ ∈ FiniteElement.simplexFace U k :=
    openSimplexFace_sub_simplexFace U k (midpoint_mem_openSimplexFace U k)
  have hm₀_T' : m₀ ∈ FiniteElement.simplexFace T' j' := hface ▸ hsub hm₀_mem
  have hcov := nvbLeaves_facet_cover T' hv' j' hm₀_T'
  simp only [Set.mem_iUnion, exists_prop] at hcov
  rcases hcov with ⟨U', hU', k', hsub', hm₀'⟩
  have hnot_in_int : ¬ FiniteElement.openSimplexFace U' k' ⊆ interior T'.closedInterior := by
    intro hopen'
    have hmid_mem := midpoint_mem_openSimplexFace U' k'
    exact Set.disjoint_left.mp (simplexFace_disjoint_interior T' j')
      (hsub' (openSimplexFace_sub_simplexFace U' k' hmid_mem)) (hopen' hmid_mem)
  rcases nvbLeaves_facet_dichotomy T' hv' hU' k' with
    ⟨hopen', -⟩ | ⟨j₀, hsub₀, _, hbj₀⟩
  · exact (hnot_in_int hopen').elim
  · have hj₀ : j₀ = j' := by
      by_contra hne
      have hU'ne := facetVerts_ne U' k'
      have hu1 : (facetVerts U' k').1 ∈ FiniteElement.simplexFace T' j' ∩
          FiniteElement.simplexFace T' j₀ :=
        ⟨hsub' (simplexFace_eq_segment U' k' ▸ left_mem_segment _ _ _),
         hsub₀ (simplexFace_eq_segment U' k' ▸ left_mem_segment _ _ _)⟩
      have hu2 : (facetVerts U' k').2 ∈ FiniteElement.simplexFace T' j' ∩
          FiniteElement.simplexFace T' j₀ :=
        ⟨hsub' (simplexFace_eq_segment U' k' ▸ right_mem_segment _ _ _),
         hsub₀ (simplexFace_eq_segment U' k' ▸ right_mem_segment _ _ _)⟩
      exact hU'ne (simplexFace_inter_subsingleton_of_ne T' (Ne.symm hne) hu1 hu2)
    rw [hj₀] at hbj₀
    dsimp only at hbj₀ hbU
    refine ⟨U', hU', k', ?_⟩
    set bj := boolOfFacet bRef bLeft bRight j
    set bj' := boolOfFacet bRef' bLeft' bRight' j'
    change (if bj then _ else _) at hbU
    change (if bj' then _ else _) at hbj₀
    cases hbj : bj
    · have hbj' : bj' = false := hb_eq.symm.trans hbj
      simp only [hbj, hbj', Bool.false_eq_true, ↓reduceIte] at hbU hbj₀
      exact hbU.trans (hface.trans hbj₀.symm)
    · have hbj' : bj' = true := hb_eq.symm.trans hbj
      simp only [hbj, hbj', ↓reduceIte] at hbU hbj₀
      set p₀ := (facetVerts T j).1
      set p₁ := (facetVerts T j).2
      set m := midpoint ℝ p₀ p₁
      have hm₀_ne_m : m₀ ≠ m := by
        intro heq
        have hmid_l : ∀ a b : Euc2, midpoint ℝ a b = a → a = b := fun a b hmeq ↦ by
          have h' : (1 / 2 : ℝ) • (b - a) = 0 := by
            have hsub0 : midpoint ℝ a b - a = 0 := sub_eq_zero.mpr hmeq
            rw [midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div] at hsub0
            rw [← hsub0]; module
          exact ((smul_eq_zero.mp h').resolve_left (by norm_num) |> sub_eq_zero.mp).symm
        have hmid_r : ∀ a b : Euc2, midpoint ℝ a b = b → a = b := fun a b hmeq ↦
          (hmid_l b a (by rwa [midpoint_comm])).symm
        have hmid_ne_ends : ∀ {a b : Euc2}, a ≠ b →
            (by classical exact ({a, b} : Finset Euc2) = {p₀, m} ∨
              ({a, b} : Finset Euc2) = {m, p₁}) →
            midpoint ℝ a b ≠ m := fun {a b} hab hcases hmeq ↦ by
          classical
          have hab' : (a = p₀ ∧ b = m) ∨ (a = m ∧ b = p₀) ∨
              (a = m ∧ b = p₁) ∨ (a = p₁ ∧ b = m) := by
            rcases hcases with hL | hR
            · have ha : a ∈ ({p₀, m} : Finset Euc2) := hL ▸ Finset.mem_insert_self _ _
              have hb : b ∈ ({p₀, m} : Finset Euc2) :=
                hL ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact (hab rfl).elim
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact (hab rfl).elim
            · have ha : a ∈ ({m, p₁} : Finset Euc2) := hR ▸ Finset.mem_insert_self _ _
              have hb : b ∈ ({m, p₁} : Finset Euc2) :=
                hR ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact (hab rfl).elim
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
              · exact (hab rfl).elim
          rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hmid_ne_1 (hmid_r p₀ m hmeq).symm
          · exact hmid_ne_1 (hmid_l m p₀ hmeq)
          · exact hmid_ne_2 (hmid_l m p₁ hmeq)
          · exact hmid_ne_2 (hmid_r p₁ m hmeq).symm
        rcases hbU with hL | hR
        · exact hmid_ne_ends hUne
            (Or.inl (pair_eq_of_segment_eq hUne (simplexFace_eq_segment U k ▸ hL))) heq
        · exact hmid_ne_ends hUne
            (Or.inr (pair_eq_of_segment_eq hUne (simplexFace_eq_segment U k ▸ hR))) heq
      have hmid_comm : midpoint ℝ (facetVerts T' j').1 (facetVerts T' j').2 = m := by
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, midpoint_comm]
      have hsegL : segment ℝ (facetVerts T' j').1
          (midpoint ℝ (facetVerts T' j').1 (facetVerts T' j').2) =
          segment ℝ p₀ m ∨
          segment ℝ (facetVerts T' j').1
            (midpoint ℝ (facetVerts T' j').1 (facetVerts T' j').2) =
          segment ℝ m p₁ := by
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [hmid_comm, h1]
        · right; rw [hmid_comm, h1, segment_symm]
      have hsegR : segment ℝ (midpoint ℝ (facetVerts T' j').1 (facetVerts T' j').2)
          (facetVerts T' j').2 = segment ℝ p₀ m ∨
          segment ℝ (midpoint ℝ (facetVerts T' j').1 (facetVerts T' j').2)
            (facetVerts T' j').2 = segment ℝ m p₁ := by
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; rw [hmid_comm, h2]
        · left; rw [hmid_comm, h2, segment_symm]
      have hdisj_seg : ∀ x ∈ segment ℝ p₀ m, x ∈ segment ℝ m p₁ → x = m := fun x hx1 hx2 ↦ by
        rw [segment_eq_image] at hx1 hx2
        rcases hx1 with ⟨u, ⟨hu0, hu1⟩, rfl⟩
        rcases hx2 with ⟨v, ⟨hv0, hv1⟩, hxv⟩
        have hpt1 : (1 - u) • p₀ + u • m = (1 - (u / 2)) • p₀ + (u / 2) • p₁ := by
          simp only [m, midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div, smul_add]; module
        have hpt2 : (1 - v) • m + v • p₁ = (1 - ((1 + v) / 2)) • p₀ + ((1 + v) / 2) • p₁ := by
          simp only [m, midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div, smul_add]; module
        have ht : u / 2 = (1 + v) / 2 := hinjSeg (hpt1.symm.trans (hxv.symm.trans hpt2))
        have hu_eq : u = 1 := by linarith
        rw [hu_eq]; simp
      have hU'cases : FiniteElement.simplexFace U' k' = segment ℝ p₀ m ∨
          FiniteElement.simplexFace U' k' = segment ℝ m p₁ := by
        rcases hbj₀ with hL' | hR'
        · rcases hsegL with hs | hs
          · exact Or.inl (hL'.trans hs)
          · exact Or.inr (hL'.trans hs)
        · rcases hsegR with hs | hs
          · exact Or.inl (hR'.trans hs)
          · exact Or.inr (hR'.trans hs)
      rcases hbU with hU_L | hU_R <;> rcases hU'cases with hU'_L | hU'_R
      · exact hU_L.trans hU'_L.symm
      · exact (hm₀_ne_m (hdisj_seg m₀ (hU_L ▸ hm₀_mem) (hU'_R ▸ hm₀'))).elim
      · exact (hm₀_ne_m (hdisj_seg m₀ (hU'_L ▸ hm₀') (hU_R ▸ hm₀_mem))).elim
      · exact hU_R.trans hU'_R.symm

/-- Conforming 2D simplicial triangulation `nvbRefineByEdges T_b E_m` obtained by taking the NVB
edge closure of `E_m ∩ T_b.edges` and bisecting each coarse triangle accordingly. -/
def nvbRefineByEdges {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E_m : Finset (Finset Euc2)) : SimplicialMesh2D D :=
  let mesh' : Finset (Affine.Triangle ℝ Euc2) :=
    @Finset.biUnion _ _ (Classical.decEq _) T_b.mesh
      fun T ↦ nvbLeaves T (nvbTreeOfEdges (nvbEdgeClosure T_b E_m) T)
  have hne' : mesh'.Nonempty := by
    classical
    obtain ⟨T, hT⟩ := T_b.conforming.nonempty
    obtain ⟨U, hU⟩ := nvbLeaves_nonempty T (nvbTreeOfEdges (nvbEdgeClosure T_b E_m) T)
    exact ⟨U, Finset.mem_biUnion.mpr ⟨T, hT, hU⟩⟩
  let σ' : ℝ := mesh'.sup' hne' fun U ↦
    Metric.diam U.closedInterior / FiniteElement.simplexInradius U
  let Q' : ℝ := max 1
    (FiniteElement.simplexMeshDiam mesh' / mesh'.inf' hne' fun U ↦ Metric.diam U.closedInterior)
  let E_c := nvbEdgeClosure T_b E_m
  have hc : IsNVBClosed T_b E_c := isNVBClosed_nvbEdgeClosure T_b E_m
  have hmem_iff : ∀ U, U ∈ mesh' ↔ ∃ T ∈ T_b.mesh, U ∈ nvbLeaves T (nvbTreeOfEdges E_c T) := by
    classical intro U; exact Finset.mem_biUnion
  have hdisj : ∀ {U₁}, U₁ ∈ mesh' → ∀ {U₂}, U₂ ∈ mesh' → U₁ ≠ U₂ →
      Disjoint (interior U₁.closedInterior) (interior U₂.closedInterior) := by
    intro U₁ h₁ U₂ h₂ hne
    obtain ⟨T₁, hT₁, hU₁⟩ := (hmem_iff U₁).mp h₁
    obtain ⟨T₂, hT₂, hU₂⟩ := (hmem_iff U₂).mp h₂
    by_cases hT : T₁ = T₂
    · subst hT
      exact disjoint_interior_of_mem_nvbLeaves hU₁ hU₂ hne
    · exact (T_b.conforming.disjoint_interior hT₁ hT₂ hT).mono
        (interior_closedInterior_subset_of_mem_nvbLeaves hU₁)
        (interior_closedInterior_subset_of_mem_nvbLeaves hU₂)
  { mesh := mesh'
    σ := σ'
    Q := Q'
    conforming :=
      { isOpen := D.isOpen
        nonempty := hne'
        one_le_Q := le_max_left _ _
        iUnion_closedInterior := by
          rw [← T_b.conforming.iUnion_closedInterior]
          ext x
          simp only [Set.mem_iUnion, exists_prop, hmem_iff]
          constructor
          · rintro ⟨U, ⟨T, hT, hUT⟩, hx⟩
            exact ⟨T, hT, closedInterior_subset_of_mem_nvbLeaves hUT hx⟩
          · rintro ⟨T, hT, hx⟩
            have hx' : x ∈ ⋃ U ∈ nvbLeaves T (nvbTreeOfEdges E_c T), U.closedInterior := by
              rwa [iUnion_closedInterior_nvbLeaves]
            obtain ⟨U, hUT, hxU⟩ := Set.mem_iUnion₂.mp hx'
            exact ⟨U, ⟨T, hT, hUT⟩, hxU⟩
        interior_subset := @fun U hU ↦ by
          obtain ⟨T, hT, hUT⟩ := (hmem_iff U).mp hU
          exact (interior_closedInterior_subset_of_mem_nvbLeaves hUT).trans
            (T_b.conforming.interior_subset hT)
        interior_closure := T_b.conforming.interior_closure
        disjoint_interior := @fun U₁ h₁ U₂ h₂ hne ↦ hdisj h₁ h₂ hne
        isShapeRegularSimplex := @fun U hU ↦ by
          rw [FiniteElement.isShapeRegularSimplex_iff]
          have hle : Metric.diam U.closedInterior / FiniteElement.simplexInradius U ≤ σ' :=
            Finset.le_sup' (fun V : Affine.Triangle ℝ Euc2 ↦
              Metric.diam V.closedInterior / FiniteElement.simplexInradius V) hU
          exact (div_le_iff₀ (FiniteElement.simplexInradius_pos U)).mp hle
        simplexMeshDiam_le_mul_diam := @fun U hU ↦ by
          have hinf_pos : 0 < mesh'.inf' hne' fun V ↦ Metric.diam V.closedInterior :=
            (Finset.lt_inf'_iff hne').mpr fun V _ ↦ FiniteElement.diam_closedInterior_pos V
          have hinf_le : mesh'.inf' hne' (fun V ↦ Metric.diam V.closedInterior) ≤
              Metric.diam U.closedInterior :=
            Finset.inf'_le (fun V : Affine.Triangle ℝ Euc2 ↦ Metric.diam V.closedInterior) hU
          calc
            FiniteElement.simplexMeshDiam mesh'
                = (FiniteElement.simplexMeshDiam mesh' /
                    mesh'.inf' hne' fun V ↦ Metric.diam V.closedInterior) *
                    (mesh'.inf' hne' fun V ↦ Metric.diam V.closedInterior) :=
                  (div_mul_cancel₀ _ hinf_pos.ne').symm
            _ ≤ Q' * Metric.diam U.closedInterior :=
                  mul_le_mul (le_max_right _ _) hinf_le hinf_pos.le
                    (le_trans zero_le_one (le_max_left _ _))
        frontier_eq := by
          refine Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
          · have hfr := T_b.conforming.frontier_eq
            have hxf : x ∈ ⋃ T ∈ T_b.mesh,
                ⋃ (j : Fin 3) (_ : FiniteElement.simplexFace T j ⊆ frontier (D : Set Euc2)),
                  FiniteElement.simplexFace T j := hfr ▸ hx
            simp only [Set.mem_iUnion, exists_prop] at hxf
            obtain ⟨T, hT, j, hsub, hxT⟩ := hxf
            have hv := nvbValidBools_of_isNVBClosed hc hT
            have hcov := nvbLeaves_facet_cover T hv j hxT
            simp only [Set.mem_iUnion, exists_prop] at hcov
            obtain ⟨U, hUT, k, hksub, hxU⟩ := hcov
            exact Set.mem_iUnion₂.mpr ⟨U, (hmem_iff U).mpr ⟨T, hT, hUT⟩,
              Set.mem_iUnion₂.mpr ⟨k, hksub.trans hsub, hxU⟩⟩
          · simp only [Set.mem_iUnion, exists_prop] at hx
            obtain ⟨U, _, k, hsub, hxU⟩ := hx
            exact hsub hxU
        facet_dichotomy := @fun U hU k ↦ by
          obtain ⟨T, hT, hUT⟩ := (hmem_iff U).mp hU
          have hv := nvbValidBools_of_isNVBClosed hc hT
          rcases nvbLeaves_facet_dichotomy T hv hUT k with
            ⟨hopen, U', hU', hne, k', hface⟩ | ⟨j, hsub, hopen_sub, hbj⟩
          · refine Or.inr ⟨hopen.trans (T_b.conforming.interior_subset hT),
              U', (hmem_iff U').mpr ⟨T, hT, hU'⟩, k', hface, ?_⟩
            exact FiniteElement.simplexOutwardNormal_eq_neg_of_simplexFace_eq
              (hdisj ((hmem_iff U').mpr ⟨T, hT, hU'⟩) hU hne) hface.symm
          · rcases T_b.conforming.facet_dichotomy hT j with hfr | ⟨hopen, T', hT', j', hface, hnorm⟩
            · exact Or.inl (hsub.trans hfr)
            · have hv' := nvbValidBools_of_isNVBClosed hc hT'
              have hb_eq :
                  boolOfFacet (decide (refEdge T ∈ E_c)) (decide (leftEdge T ∈ E_c))
                    (decide (rightEdge T ∈ E_c)) j =
                  boolOfFacet (decide (refEdge T' ∈ E_c)) (decide (leftEdge T' ∈ E_c))
                    (decide (rightEdge T' ∈ E_c)) j' := by
                classical
                rw [boolOfFacet_decide, boolOfFacet_decide, facetEdge_eq_of_simplexFace_eq hface]
              obtain ⟨U', hU', k', hface'⟩ :=
                facet_cover_equal_face hv' hface hb_eq hsub hbj
              have hTne : T ≠ T' := ne_of_opposite_outwardNormal hface hnorm
              have hUne : U ≠ U' := fun heq ↦ by
                have hne_int := FiniteElement.nonempty_interior_closedInterior U
                obtain ⟨z, hz⟩ := hne_int
                have hz1 : z ∈ interior T.closedInterior :=
                  interior_closedInterior_subset_of_mem_nvbLeaves hUT hz
                have hz2 : z ∈ interior T'.closedInterior :=
                  interior_closedInterior_subset_of_mem_nvbLeaves (heq ▸ hU') hz
                exact Set.disjoint_left.mp (T_b.conforming.disjoint_interior hT hT' hTne) hz1 hz2
              refine Or.inr ⟨hopen_sub.trans hopen, U', (hmem_iff U').mpr ⟨T', hT', hU'⟩, k',
                hface', FiniteElement.simplexOutwardNormal_eq_neg_of_simplexFace_eq
                  (hdisj ((hmem_iff U').mpr ⟨T', hT', hU'⟩) hU hUne.symm) hface'.symm⟩ }
    vertexMatching := by
      classical
      rintro U₁ hU₁ U₂ hU₂ x ⟨hx₁, hx₂⟩
      obtain ⟨T₁, hT₁, hU₁T⟩ := (hmem_iff U₁).mp hU₁
      obtain ⟨T₂, hT₂, hU₂T⟩ := (hmem_iff U₂).mp hU₂
      have hfin_match : x ∈ convexHull ℝ ((triVertices U₁ ∩ triVertices U₂ : Finset Euc2) :
          Set Euc2) → x ∈ convexHull ℝ
            (((Finset.univ.image U₁.points ∩ Finset.univ.image U₂.points : Finset Euc2) :
              Set Euc2)) := by
        intro hx_cov
        refine convexHull_mono (Finset.coe_subset.mpr ?_) hx_cov
        intro z hz
        simp only [Finset.mem_inter] at hz
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨mem_triVertices_iff.mp hz.1, mem_triVertices_iff.mp hz.2⟩
      apply hfin_match
      by_cases hTeq : T₁ = T₂
      · subst hTeq
        have hv := nvbValidBools_of_isNVBClosed hc hT₁
        exact nvbLeaves_vertexMatching_self T₁ hv hU₁T hU₂T ⟨hx₁, hx₂⟩
      · have hxT₁ : x ∈ T₁.closedInterior := closedInterior_subset_of_mem_nvbLeaves hU₁T hx₁
        have hxT₂ : x ∈ T₂.closedInterior := closedInterior_subset_of_mem_nvbLeaves hU₂T hx₂
        have hxT := vertexMatching_triVertices T_b hT₁ hT₂ ⟨hxT₁, hxT₂⟩
        set interV := triVertices T₁ ∩ triVertices T₂
        have hinter_ne : interV.Nonempty := by
          rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
          exact ⟨x, hxT⟩
        have hcard_pos : 0 < interV.card := Finset.card_pos.mpr hinter_ne
        have hcard_le : interV.card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (card_triVertices T₁).le
        have hcard_ne3 : interV.card ≠ 3 := by
          intro hc3
          have hsub1 : interV = triVertices T₁ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              (by rw [hc3, card_triVertices T₁])
          have hsub2 : interV = triVertices T₂ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (by rw [hc3, card_triVertices T₂])
          have hclo : T₁.closedInterior = T₂.closedInterior := by
            rw [← convexHull_triVertices, ← convexHull_triVertices, ← hsub1, ← hsub2]
          obtain ⟨z, hz⟩ := FiniteElement.nonempty_interior_closedInterior T₁
          exact Set.disjoint_left.mp (T_b.conforming.disjoint_interior hT₁ hT₂ hTeq) hz
            (hclo ▸ hz)
        have h1or2 : interV.card = 1 ∨ interV.card = 2 := by omega
        rcases h1or2 with hc1 | hc2
        · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hc1
          rw [hq_eq, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxT
          subst hxT
          have hq1 : x ∈ triVertices T₁ :=
            Finset.inter_subset_left (hq_eq ▸ Finset.mem_singleton_self x)
          have hq2 : x ∈ triVertices T₂ :=
            Finset.inter_subset_right (hq_eq ▸ Finset.mem_singleton_self x)
          have hv₁ := nvbValidBools_of_isNVBClosed hc hT₁
          have hv₂ := nvbValidBools_of_isNVBClosed hc hT₂
          have hqu1 := mem_triVertices_of_closedInterior_nvbLeaves T₁ hv₁ hU₁T hq1 hx₁
          have hqu2 := mem_triVertices_of_closedInterior_nvbLeaves T₂ hv₂ hU₂T hq2 hx₂
          exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hqu1, hqu2⟩))
        · obtain ⟨k₁, hk₁⟩ := edge_eq_facetEdge_of_subset_triVertices
            Finset.inter_subset_left hc2
          obtain ⟨k₂, hk₂⟩ := edge_eq_facetEdge_of_subset_triVertices
            Finset.inter_subset_right hc2
          set p₀ := (facetVerts T₁ k₁).1
          set p₁ := (facetVerts T₁ k₁).2
          have hpne := facetVerts_ne T₁ k₁
          have hpair₁ : ({p₀, p₁} : Finset Euc2) = interV := by
            change ({(facetVerts T₁ k₁).1, (facetVerts T₁ k₁).2} : Finset Euc2) =
              triVertices T₁ ∩ triVertices T₂
            rw [← hk₁, facetEdge_def]
          have hxseg : x ∈ segment ℝ p₀ p₁ := by
            rwa [← convexHull_pair, ← Finset.coe_singleton, ← Finset.coe_insert, hpair₁]
          have hv₁ := nvbValidBools_of_isNVBClosed hc hT₁
          have hv₂ := nvbValidBools_of_isNVBClosed hc hT₂
          have htr1 := nvbLeaves_trace_segment T₁ hv₁ hU₁T k₁
          have htr2 := nvbLeaves_trace_segment T₂ hv₂ hU₂T k₂
          have hb1 : boolOfFacet (decide (refEdge T₁ ∈ E_c)) (decide (leftEdge T₁ ∈ E_c))
              (decide (rightEdge T₁ ∈ E_c)) k₁ = decide (interV ∈ E_c) := by
            rw [boolOfFacet_decide, hk₁]
          have hb2 : boolOfFacet (decide (refEdge T₂ ∈ E_c)) (decide (leftEdge T₂ ∈ E_c))
              (decide (rightEdge T₂ ∈ E_c)) k₂ = decide (interV ∈ E_c) := by
            rw [boolOfFacet_decide, hk₂]
          change EdgeTrace U₁ p₀ p₁ (boolOfFacet _ _ _ k₁) at htr1
          change EdgeTrace U₂ (facetVerts T₂ k₂).1 (facetVerts T₂ k₂).2
            (boolOfFacet _ _ _ k₂) at htr2
          rw [hb1] at htr1
          rw [hb2] at htr2
          have hpair₂ : ({(facetVerts T₂ k₂).1, (facetVerts T₂ k₂).2} : Finset Euc2) =
              {p₀, p₁} := by
            rw [hpair₁]
            change ({(facetVerts T₂ k₂).1, (facetVerts T₂ k₂).2} : Finset Euc2) =
              triVertices T₁ ∩ triVertices T₂
            rw [← hk₂, facetEdge_def]
          have hf1 : (facetVerts T₂ k₂).1 ∈ ({p₀, p₁} : Finset Euc2) :=
            hpair₂ ▸ Finset.mem_insert_self _ _
          have hf2 : (facetVerts T₂ k₂).2 ∈ ({p₀, p₁} : Finset Euc2) :=
            hpair₂ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hT₂ne := facetVerts_ne T₂ k₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf1 hf2
          have htr2' : EdgeTrace U₂ p₀ p₁ (decide (interV ∈ E_c)) := by
            rcases hf1 with h1 | h1 <;> rcases hf2 with h2 | h2
            · exact (hT₂ne (h1.trans h2.symm)).elim
            · rwa [h1, h2] at htr2
            · rw [h1, h2] at htr2; exact edgeTrace_symm htr2
            · exact (hT₂ne (h1.trans h2.symm)).elim
          exact inter_segment_of_edgeTrace hpne htr1 htr2' ⟨⟨hx₁, hx₂⟩, hxseg⟩ }

/-- Membership characterization for triangles in `nvbRefineByEdges T_b E_m`. -/
theorem mem_nvbRefineByEdges_mesh_iff {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E_m : Finset (Finset Euc2)) {U : Affine.Triangle ℝ Euc2} :
    U ∈ (nvbRefineByEdges T_b E_m).mesh ↔
      ∃ T ∈ T_b.mesh, U ∈ nvbLeaves T (nvbTreeOfEdges (nvbEdgeClosure T_b E_m) T) := by
  classical
  dsimp only [nvbRefineByEdges]
  exact Finset.mem_biUnion

/-- Every vertex of `T_b` remains a vertex of `nvbRefineByEdges T_b E_m`. -/
theorem vertices_subset_nvbRefineByEdges {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E_m : Finset (Finset Euc2)) :
    T_b.vertices ⊆ (nvbRefineByEdges T_b E_m).vertices := by
  intro ξ hξ
  obtain ⟨T, hT, hξT⟩ := T_b.mem_vertices_iff.mp hξ
  obtain ⟨U, hU, hξU⟩ := mem_triVertices_biUnion_nvbLeaves
    (t := nvbTreeOfEdges (nvbEdgeClosure T_b E_m) T) hξT
  exact (nvbRefineByEdges T_b E_m).mem_vertices_iff.mpr
    ⟨U, (mem_nvbRefineByEdges_mesh_iff T_b E_m).mpr ⟨T, hT, hU⟩, hξU⟩

/-- Every interior vertex of `T_b` remains an interior vertex of `nvbRefineByEdges T_b E_m`. -/
theorem interiorVertices_subset_nvbRefineByEdges {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E_m : Finset (Finset Euc2)) :
    T_b.interiorVertices ⊆ (nvbRefineByEdges T_b E_m).interiorVertices := by
  intro ξ hξ
  rw [SimplicialMesh2D.mem_interiorVertices_iff] at hξ ⊢
  exact ⟨vertices_subset_nvbRefineByEdges T_b E_m hξ.1, hξ.2⟩

/-- Every child triangle of `nvbRefineByEdges T_b E_m` lies inside a parent triangle of `T_b`. -/
theorem closedInterior_subset_parent_of_mem_nvbRefineByEdges {D : Opens Euc2}
    (T_b : SimplicialMesh2D D) (E_m : Finset (Finset Euc2)) {U : Affine.Triangle ℝ Euc2}
    (hU : U ∈ (nvbRefineByEdges T_b E_m).mesh) :
    ∃ T ∈ T_b.mesh, U.closedInterior ⊆ T.closedInterior := by
  obtain ⟨T, hT, hUT⟩ := (mem_nvbRefineByEdges_mesh_iff T_b E_m).mp hU
  exact ⟨T, hT, closedInterior_subset_of_mem_nvbLeaves hUT⟩

/-- Every midpoint of an edge in the NVB closure belongs to the refined mesh vertices. -/
theorem edgeMidpoint_mem_vertices_of_mem_nvbEdgeClosure {D : Opens Euc2}
    (T_b : SimplicialMesh2D D) {E_m : Finset (Finset Euc2)} {e : Finset Euc2}
    (he : e ∈ nvbEdgeClosure T_b E_m) :
    Geometry.SimplicialComplex.edgeMidpoint e ∈ (nvbRefineByEdges T_b E_m).vertices := by
  classical
  have hc := isNVBClosed_nvbEdgeClosure T_b E_m
  have he_edges : e ∈ T_b.edges := hc.1 he
  obtain ⟨T, hT, heT, hcard⟩ := T_b.mem_edges_iff.mp he_edges
  obtain ⟨j, hj⟩ := edge_eq_facetEdge_of_subset_triVertices heT hcard
  have hmid_eq : Geometry.SimplicialComplex.edgeMidpoint e =
      midpoint ℝ (facetVerts T j).1 (facetVerts T j).2 := by
    rw [← hj, facetEdge_def, Geometry.SimplicialComplex.edgeMidpoint_pair (facetVerts_ne T j)]
  have hmid_mem : Geometry.SimplicialComplex.edgeMidpoint e ∈ FiniteElement.simplexFace T j := by
    rw [hmid_eq]
    exact openSimplexFace_sub_simplexFace T j (midpoint_mem_openSimplexFace T j)
  have hv := nvbValidBools_of_isNVBClosed hc hT
  have hcov := nvbLeaves_facet_cover T hv j hmid_mem
  simp only [Set.mem_iUnion, exists_prop] at hcov
  obtain ⟨U, hUT, k, hksub, hmidU⟩ := hcov
  rcases nvbLeaves_facet_dichotomy T hv hUT k with
    ⟨hopen, -⟩ | ⟨j₀, hsub₀, _, hbj₀⟩
  · have hmid_int := hopen (midpoint_mem_openSimplexFace U k)
    have hmid_fr := hksub (openSimplexFace_sub_simplexFace U k (midpoint_mem_openSimplexFace U k))
    exact (Set.disjoint_left.mp (simplexFace_disjoint_interior T j) hmid_fr hmid_int).elim
  · have hj₀ : j₀ = j := by
      by_contra hne
      have hu1 : (facetVerts U k).1 ∈ FiniteElement.simplexFace T j ∩
          FiniteElement.simplexFace T j₀ :=
        ⟨hksub (simplexFace_eq_segment U k ▸ left_mem_segment _ _ _),
         hsub₀ (simplexFace_eq_segment U k ▸ left_mem_segment _ _ _)⟩
      have hu2 : (facetVerts U k).2 ∈ FiniteElement.simplexFace T j ∩
          FiniteElement.simplexFace T j₀ :=
        ⟨hksub (simplexFace_eq_segment U k ▸ right_mem_segment _ _ _),
         hsub₀ (simplexFace_eq_segment U k ▸ right_mem_segment _ _ _)⟩
      exact (facetVerts_ne U k)
        (simplexFace_inter_subsingleton_of_ne T (Ne.symm hne) hu1 hu2)
    rw [hj₀] at hbj₀
    dsimp only at hbj₀
    have hbj_true :
        boolOfFacet (decide (refEdge T ∈ nvbEdgeClosure T_b E_m))
          (decide (leftEdge T ∈ nvbEdgeClosure T_b E_m))
          (decide (rightEdge T ∈ nvbEdgeClosure T_b E_m)) j = true := by
      rw [boolOfFacet_decide, hj]
      exact decide_eq_true he
    change (if boolOfFacet _ _ _ j = true then _ else _) at hbj₀
    simp only [hbj_true, ↓reduceIte] at hbj₀
    have hmid_triU : Geometry.SimplicialComplex.edgeMidpoint e ∈ triVertices U := by
      rw [hmid_eq]
      have hmid_of_seg : ∀ {a b : Euc2},
          FiniteElement.simplexFace U k = segment ℝ a b →
          midpoint ℝ (facetVerts T j).1 (facetVerts T j).2 = a ∨
          midpoint ℝ (facetVerts T j).1 (facetVerts T j).2 = b →
          midpoint ℝ (facetVerts T j).1 (facetVerts T j).2 ∈ triVertices U := by
        intro a b hseg hab
        have hpair := pair_eq_of_segment_eq (facetVerts_ne U k) (simplexFace_eq_segment U k ▸ hseg)
        have hmem : midpoint ℝ (facetVerts T j).1 (facetVerts T j).2 ∈
            ({(facetVerts U k).1, (facetVerts U k).2} : Finset Euc2) := by
          rw [hpair]
          rcases hab with rfl | rfl <;> simp
        exact facetEdge_subset_triVertices U k (by simpa [facetEdge_def] using hmem)
      rcases hbj₀ with hL | hR
      · exact hmid_of_seg hL (Or.inr rfl)
      · exact hmid_of_seg hR (Or.inl rfl)
    exact (nvbRefineByEdges T_b E_m).mem_vertices_iff.mpr
      ⟨U, (mem_nvbRefineByEdges_mesh_iff T_b E_m).mpr ⟨T, hT, hUT⟩, hmid_triU⟩

/-- Exact vertex set characterization of the NVB edge-closure refinement `nvbRefineByEdges`. -/
theorem mem_nvbRefineByEdges_vertices_iff {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (E_m : Finset (Finset Euc2)) {ξ : Euc2} :
    ξ ∈ (nvbRefineByEdges T_b E_m).vertices ↔
      ξ ∈ T_b.vertices ∨
        ∃ e ∈ nvbEdgeClosure T_b E_m, ξ = Geometry.SimplicialComplex.edgeMidpoint e := by
  classical
  constructor
  · intro hξ
    obtain ⟨U, hU, hξU⟩ := (nvbRefineByEdges T_b E_m).mem_vertices_iff.mp hξ
    obtain ⟨T, hT, hUT⟩ := (mem_nvbRefineByEdges_mesh_iff T_b E_m).mp hU
    rcases nvbLeaves_triVertices_subset T hUT ξ hξU with
      hTvert | ⟨hbref, rfl⟩ | ⟨hbref, hbleft, rfl⟩ | ⟨hbref, hbright, rfl⟩
    · exact Or.inl (T_b.mem_vertices_iff.mpr ⟨T, hT, hTvert⟩)
    · exact Or.inr ⟨refEdge T, of_decide_eq_true hbref, rfl⟩
    · exact Or.inr ⟨leftEdge T, of_decide_eq_true hbleft, rfl⟩
    · exact Or.inr ⟨rightEdge T, of_decide_eq_true hbright, rfl⟩
  · rintro (hξ | ⟨e, he, rfl⟩)
    · exact vertices_subset_nvbRefineByEdges T_b E_m hξ
    · exact edgeMidpoint_mem_vertices_of_mem_nvbEdgeClosure T_b he

end NVBRefineByEdges

end Papers.arxiv_2406_05028

end

