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

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import PaperLib.NumericalAnalysis.FiniteElement.RedGreenRefinement


/-!
# Newest Vertex Bisection Geometry on 2D Triangles (Section 3.1)

This module provides the geometric newest vertex bisection (NVB) machinery on 2D
affine triangles for Section 3.1 of Bespalov, Praetorius, Round, and Savinov (`arXiv:2406.05028`).

## Main declarations

* `Papers.arxiv_2406_05028.NVBTree`, `nvbLeft`, `nvbRight`, `nvbLeaves`, `uniformNVBTree`,
  `nvbTreeOfBools`, `NVBValidBools`: NVB bisection trees, facets, and conforming matching lemmas.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_05028

open Bornology Filter MeasureTheory Metric PaperLib Set TopologicalSpace

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Triangle Vertices and Facet Segments -/

section TriVertices

/-- Vertex finset `{T.points 0, T.points 1, T.points 2}` of a 2D affine triangle. -/
def triVertices (T : Affine.Triangle ℝ Euc2) : Finset Euc2 :=
  @Finset.image _ _ (Classical.decEq _) T.points Finset.univ

theorem triVertices_def (T : Affine.Triangle ℝ Euc2) :
    triVertices T = @Finset.image _ _ (Classical.decEq _) T.points Finset.univ := rfl

@[simp, grind =]
theorem mem_triVertices_iff {T : Affine.Triangle ℝ Euc2} {x : Euc2} :
    x ∈ triVertices T ↔ ∃ i : Fin 3, T.points i = x := by
  classical simp [triVertices_def]

theorem coe_triVertices (T : Affine.Triangle ℝ Euc2) :
    (triVertices T : Set Euc2) = Set.range T.points := by
  ext x; simp

theorem convexHull_triVertices (T : Affine.Triangle ℝ Euc2) :
    convexHull ℝ (triVertices T : Set Euc2) = T.closedInterior := by
  rw [coe_triVertices, T.convexHull_eq_closedInterior]

theorem card_triVertices (T : Affine.Triangle ℝ Euc2) : (triVertices T).card = 3 := by
  classical
  have h : triVertices T = Finset.univ.image T.points := by ext; simp
  rw [h, Finset.card_image_of_injective _ T.independent.injective, Finset.card_univ,
    Fintype.card_fin]

theorem triVertices_nonempty (T : Affine.Triangle ℝ Euc2) : (triVertices T).Nonempty :=
  ⟨T.points 0, mem_triVertices_iff.mpr ⟨0, rfl⟩⟩


end TriVertices

/-! ### 2. Newest Vertex Bisection, `NVBTree`, and Reference-Triangle Geometry -/

section NVBBisection

private lemma midpoint_vsub_point_two (T : Affine.Triangle ℝ Euc2) :
    midpoint ℝ (T.points 0) (T.points 1) -ᵥ T.points 2 =
      (1 / 2 : ℝ) • (T.points 0 -ᵥ T.points 2) +
        (1 / 2 : ℝ) • (T.points 1 -ᵥ T.points 2) := by
  simp only [midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div, vsub_eq_sub]
  module

private lemma linearIndependent_vsub_two (T : Affine.Triangle ℝ Euc2) :
    LinearIndependent ℝ ![T.points 0 -ᵥ T.points 2, T.points 1 -ᵥ T.points 2] := by
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 2).mp T.independent
  rw [← linearIndependent_equiv (finSuccAboveEquiv (2 : Fin 3))] at hli
  have heq : (fun i : {x : Fin 3 // x ≠ 2} ↦ T.points i -ᵥ T.points 2) ∘
      finSuccAboveEquiv (2 : Fin 3) =
      ![T.points 0 -ᵥ T.points 2, T.points 1 -ᵥ T.points 2] := by
    ext i; fin_cases i <;> rfl
  rwa [heq] at hli

theorem affineIndependent_nvbLeft (T : Affine.Triangle ℝ Euc2) :
    AffineIndependent ℝ ![T.points 2, T.points 0, midpoint ℝ (T.points 0) (T.points 1)] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3)), Fintype.linearIndependent_iff]
  intro g hg k
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_vsub_two T)
  have hsum : (g 0 + g 1 / 2) • (T.points 0 -ᵥ T.points 2) +
      (g 1 / 2) • (T.points 1 -ᵥ T.points 2) = 0 := by
    rw [Fin.sum_univ_two] at hg
    simp only [Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove_zero,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, midpoint_vsub_point_two] at hg
    rw [← hg]
    module
  have h0 := hli ![g 0 + g 1 / 2, g 1 / 2] (by simpa [Fin.sum_univ_two] using hsum) 0
  have h1 := hli ![g 0 + g 1 / 2, g 1 / 2] (by simpa [Fin.sum_univ_two] using hsum) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hg1 : g 1 = 0 := by linarith
  have hg0 : g 0 = 0 := by linarith
  fin_cases k
  · exact hg0
  · exact hg1

theorem affineIndependent_nvbRight (T : Affine.Triangle ℝ Euc2) :
    AffineIndependent ℝ ![T.points 1, T.points 2, midpoint ℝ (T.points 0) (T.points 1)] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 1,
    ← linearIndependent_equiv (finSuccAboveEquiv (1 : Fin 3)), Fintype.linearIndependent_iff]
  intro g hg k
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_vsub_two T)
  have hsum : (g 1 / 2) • (T.points 0 -ᵥ T.points 2) +
      (g 0 + g 1 / 2) • (T.points 1 -ᵥ T.points 2) = 0 := by
    rw [Fin.sum_univ_two] at hg
    simp only [Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove,
      Fin.castSucc_zero, Fin.reduceLT, ↓reduceIte, Fin.castSucc_one, lt_self_iff_false,
      Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, midpoint_vsub_point_two] at hg
    rw [← hg]
    module
  have h0 := hli ![g 1 / 2, g 0 + g 1 / 2] (by simpa [Fin.sum_univ_two] using hsum) 0
  have h1 := hli ![g 1 / 2, g 0 + g 1 / 2] (by simpa [Fin.sum_univ_two] using hsum) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hg1 : g 1 = 0 := by linarith
  have hg0 : g 0 = 0 := by linarith
  fin_cases k
  · exact hg0
  · exact hg1

/-- Left child triangle of NVB bisection across the reference edge `{T.points 0, T.points 1}`:
vertices `![T.points 2, T.points 0, mid]` with newest vertex `mid` at index `2`. -/
def nvbLeft (T : Affine.Triangle ℝ Euc2) : Affine.Triangle ℝ Euc2 where
  points := ![T.points 2, T.points 0, midpoint ℝ (T.points 0) (T.points 1)]
  independent := affineIndependent_nvbLeft T

/-- Right child triangle of NVB bisection across the reference edge `{T.points 0, T.points 1}`:
vertices `![T.points 1, T.points 2, mid]` with newest vertex `mid` at index `2`. -/
def nvbRight (T : Affine.Triangle ℝ Euc2) : Affine.Triangle ℝ Euc2 where
  points := ![T.points 1, T.points 2, midpoint ℝ (T.points 0) (T.points 1)]
  independent := affineIndependent_nvbRight T

@[simp]
theorem nvbLeft_points_zero (T : Affine.Triangle ℝ Euc2) :
    (nvbLeft T).points 0 = T.points 2 := rfl
@[simp]
theorem nvbLeft_points_one (T : Affine.Triangle ℝ Euc2) :
    (nvbLeft T).points 1 = T.points 0 := rfl
@[simp]
theorem nvbLeft_points_two (T : Affine.Triangle ℝ Euc2) :
    (nvbLeft T).points 2 = midpoint ℝ (T.points 0) (T.points 1) := rfl

@[simp]
theorem nvbRight_points_zero (T : Affine.Triangle ℝ Euc2) :
    (nvbRight T).points 0 = T.points 1 := rfl
@[simp]
theorem nvbRight_points_one (T : Affine.Triangle ℝ Euc2) :
    (nvbRight T).points 1 = T.points 2 := rfl
@[simp]
theorem nvbRight_points_two (T : Affine.Triangle ℝ Euc2) :
    (nvbRight T).points 2 = midpoint ℝ (T.points 0) (T.points 1) := rfl

/-- Binary NVB bisection tree recording newest vertex bisections of a triangle. -/
inductive NVBTree
  | leaf
  | node (left right : NVBTree)
  deriving DecidableEq

/-- Substitute `t₂` at every leaf of `t₁` (tree composition for iterated NVB refinement). -/
def NVBTree.comp : NVBTree → NVBTree → NVBTree
  | .leaf, t₂ => t₂
  | .node l r, t₂ => .node (l.comp t₂) (r.comp t₂)

theorem NVBTree.comp_leaf (t : NVBTree) : NVBTree.leaf.comp t = t := rfl

theorem NVBTree.comp_node (l r t : NVBTree) :
    (NVBTree.node l r).comp t = .node (l.comp t) (r.comp t) := rfl

/-- Graft a triangle-dependent NVB tree `f` onto the leaves of `t` rooted at `T`. -/
def NVBTree.graft :
    NVBTree → (Affine.Triangle ℝ Euc2 → NVBTree) → Affine.Triangle ℝ Euc2 → NVBTree
  | .leaf, f, T => f T
  | .node l r, f, T => .node (l.graft f (nvbLeft T)) (r.graft f (nvbRight T))

/-- Prefix subtree partial order on `NVBTree`. -/
def NVBTree.Subtree : NVBTree → NVBTree → Prop
  | .leaf, _ => True
  | .node _ _, .leaf => False
  | .node l₁ r₁, .node l₂ r₂ => l₁.Subtree l₂ ∧ r₁.Subtree r₂

theorem NVBTree.subtree_refl (t : NVBTree) : t.Subtree t := by
  induction t with
  | leaf => trivial
  | node l r ihl ihr => exact ⟨ihl, ihr⟩

/-- Finite set of leaf subtriangles produced by bisecting `T` according to `t : NVBTree`. -/
def nvbLeaves (T : Affine.Triangle ℝ Euc2) : NVBTree → Finset (Affine.Triangle ℝ Euc2)
  | .leaf => {T}
  | .node l r => by
      classical exact nvbLeaves (nvbLeft T) l ∪ nvbLeaves (nvbRight T) r

theorem nvbLeaves_leaf (T : Affine.Triangle ℝ Euc2) : nvbLeaves T .leaf = {T} := rfl

theorem nvbLeaves_node (T : Affine.Triangle ℝ Euc2) (l r : NVBTree) :
    nvbLeaves T (.node l r) =
      (by classical exact nvbLeaves (nvbLeft T) l ∪ nvbLeaves (nvbRight T) r) := rfl

@[simp, grind =]
theorem mem_nvbLeaves_leaf {T U : Affine.Triangle ℝ Euc2} :
    U ∈ nvbLeaves T .leaf ↔ U = T := by
  simp [nvbLeaves_leaf]

@[simp, grind =]
theorem mem_nvbLeaves_node {T U : Affine.Triangle ℝ Euc2} {l r : NVBTree} :
    U ∈ nvbLeaves T (.node l r) ↔
      U ∈ nvbLeaves (nvbLeft T) l ∨ U ∈ nvbLeaves (nvbRight T) r := by
  classical simp [nvbLeaves]

theorem nvbLeaves_nonempty (T : Affine.Triangle ℝ Euc2) (t : NVBTree) :
    (nvbLeaves T t).Nonempty := by
  induction t generalizing T with
  | leaf => exact ⟨T, mem_nvbLeaves_leaf.mpr rfl⟩
  | node l _ ihl _ =>
      obtain ⟨U, hU⟩ := ihl (nvbLeft T)
      exact ⟨U, mem_nvbLeaves_node.mpr (Or.inl hU)⟩

theorem nvbLeaves_graft (T : Affine.Triangle ℝ Euc2) (t : NVBTree)
    (f : Affine.Triangle ℝ Euc2 → NVBTree) :
    nvbLeaves T (t.graft f T) =
      @Finset.biUnion _ _ (Classical.decEq _) (nvbLeaves T t) (fun S ↦ nvbLeaves S (f S)) := by
  classical
  induction t generalizing T with
  | leaf =>
      ext U
      simp [NVBTree.graft, nvbLeaves_leaf]
  | node l r ihl ihr =>
      ext U
      simp only [NVBTree.graft, mem_nvbLeaves_node, Finset.mem_biUnion]
      rw [ihl (nvbLeft T), ihr (nvbRight T)]
      simp only [Finset.mem_biUnion]
      constructor
      · rintro (⟨S, hS, hU⟩ | ⟨S, hS, hU⟩)
        · exact ⟨S, Or.inl hS, hU⟩
        · exact ⟨S, Or.inr hS, hU⟩
      · rintro ⟨S, hSl | hSr, hU⟩
        · exact Or.inl ⟨S, hSl, hU⟩
        · exact Or.inr ⟨S, hSr, hU⟩

theorem nvbLeaves_comp (T : Affine.Triangle ℝ Euc2) (t₁ t₂ : NVBTree) :
    nvbLeaves T (t₁.comp t₂) =
      @Finset.biUnion _ _ (Classical.decEq _) (nvbLeaves T t₁) (fun S ↦ nvbLeaves S t₂) := by
  have hgraft : ∀ t : NVBTree, ∀ S, t.graft (fun _ ↦ t₂) S = t.comp t₂ := by
    intro t
    induction t with
    | leaf => intro _; rfl
    | node l r ihl ihr =>
        intro S
        simp only [NVBTree.graft, NVBTree.comp, ihl, ihr]
  rw [← hgraft t₁ T, nvbLeaves_graft]

/-- Uniform 3-bisection NVB tree splitting a triangle into 4 congruent subtriangles. -/
def uniformNVBTree : NVBTree :=
  .node (.node .leaf .leaf) (.node .leaf .leaf)

theorem uniformNVBTree_def :
    uniformNVBTree = .node (.node .leaf .leaf) (.node .leaf .leaf) := rfl

theorem uniformNVBTree_eq_comp :
    uniformNVBTree = (NVBTree.node .leaf .leaf).comp (.node .leaf .leaf) := rfl

theorem nvbLeft_map (T : Affine.Triangle ℝ Euc2) (Φ : Euc2 ≃ᵃ[ℝ] Euc2) :
    nvbLeft (T.map Φ.toAffineMap Φ.injective) =
      (nvbLeft T).map Φ.toAffineMap Φ.injective := by
  refine Affine.Simplex.ext fun i ↦ ?_
  fin_cases i
  · rfl
  · rfl
  · exact (Φ.toAffineMap.map_midpoint (T.points 0) (T.points 1)).symm

theorem nvbRight_map (T : Affine.Triangle ℝ Euc2) (Φ : Euc2 ≃ᵃ[ℝ] Euc2) :
    nvbRight (T.map Φ.toAffineMap Φ.injective) =
      (nvbRight T).map Φ.toAffineMap Φ.injective := by
  refine Affine.Simplex.ext fun i ↦ ?_
  fin_cases i
  · rfl
  · rfl
  · exact (Φ.toAffineMap.map_midpoint (T.points 0) (T.points 1)).symm

theorem mem_nvbLeaves_map_iff (T U : Affine.Triangle ℝ Euc2) (t : NVBTree)
    (Φ : Euc2 ≃ᵃ[ℝ] Euc2) :
    U ∈ nvbLeaves (T.map Φ.toAffineMap Φ.injective) t ↔
      ∃ V ∈ nvbLeaves T t, V.map Φ.toAffineMap Φ.injective = U := by
  induction t generalizing T with
  | leaf =>
      simp only [mem_nvbLeaves_leaf]
      exact ⟨fun h ↦ ⟨T, rfl, h.symm⟩, fun ⟨V, hV, hU⟩ ↦ by subst hV; exact hU.symm⟩
  | node l r ihl ihr =>
      simp only [mem_nvbLeaves_node, nvbLeft_map, nvbRight_map]
      rw [ihl (nvbLeft T), ihr (nvbRight T)]
      exact ⟨by rintro (⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩); exacts [⟨V, Or.inl hV, rfl⟩,
          ⟨V, Or.inr hV, rfl⟩],
        by rintro ⟨V, hV | hV, rfl⟩; exacts [Or.inl ⟨V, hV, rfl⟩, Or.inr ⟨V, hV, rfl⟩]⟩

private lemma triVertices_nvbLeft_subset_closedInterior (T : Affine.Triangle ℝ Euc2) :
    ((triVertices (nvbLeft T)) : Set Euc2) ⊆ T.closedInterior := by
  intro x hx
  rcases mem_triVertices_iff.mp (Finset.mem_coe.mp hx) with ⟨i, rfl⟩
  fin_cases i
  · exact T.point_mem_closedInterior 2
  · exact T.point_mem_closedInterior 0
  · change midpoint ℝ (T.points 0) (T.points 1) ∈ T.closedInterior
    rw [← convexHull_triVertices, midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div, smul_add]
    exact (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_triVertices_iff.mpr ⟨0, rfl⟩)))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_triVertices_iff.mpr ⟨1, rfl⟩)))
      (by norm_num) (by norm_num) (by norm_num)

private lemma closedInterior_nvbLeft_subset (T : Affine.Triangle ℝ Euc2) :
    (nvbLeft T).closedInterior ⊆ T.closedInterior := by
  rw [← convexHull_triVertices, ← T.convexHull_eq_closedInterior]
  exact convexHull_min
    ((triVertices_nvbLeft_subset_closedInterior T).trans T.convexHull_eq_closedInterior.symm.le)
    (convex_convexHull ℝ _)

private lemma triVertices_nvbRight_subset_closedInterior (T : Affine.Triangle ℝ Euc2) :
    ((triVertices (nvbRight T)) : Set Euc2) ⊆ T.closedInterior := by
  intro x hx
  rcases mem_triVertices_iff.mp (Finset.mem_coe.mp hx) with ⟨i, rfl⟩
  fin_cases i
  · exact T.point_mem_closedInterior 1
  · exact T.point_mem_closedInterior 2
  · change midpoint ℝ (T.points 0) (T.points 1) ∈ T.closedInterior
    rw [← convexHull_triVertices, midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div, smul_add]
    exact (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_triVertices_iff.mpr ⟨0, rfl⟩)))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_triVertices_iff.mpr ⟨1, rfl⟩)))
      (by norm_num) (by norm_num) (by norm_num)

private lemma closedInterior_nvbRight_subset (T : Affine.Triangle ℝ Euc2) :
    (nvbRight T).closedInterior ⊆ T.closedInterior := by
  rw [← convexHull_triVertices, ← T.convexHull_eq_closedInterior]
  exact convexHull_min
    ((triVertices_nvbRight_subset_closedInterior T).trans T.convexHull_eq_closedInterior.symm.le)
    (convex_convexHull ℝ _)

theorem closedInterior_subset_of_mem_nvbLeaves {T U : Affine.Triangle ℝ Euc2} {t : NVBTree}
    (hU : U ∈ nvbLeaves T t) : U.closedInterior ⊆ T.closedInterior := by
  induction t generalizing T with
  | leaf =>
      rw [mem_nvbLeaves_leaf.mp hU]
  | node l r ihl ihr =>
      rcases mem_nvbLeaves_node.mp hU with h | h
      · exact (ihl h).trans (closedInterior_nvbLeft_subset T)
      · exact (ihr h).trans (closedInterior_nvbRight_subset T)

theorem mem_triVertices_biUnion_nvbLeaves {T : Affine.Triangle ℝ Euc2} {t : NVBTree}
    {ξ : Euc2} (hξ : ξ ∈ triVertices T) :
    ∃ U ∈ nvbLeaves T t, ξ ∈ triVertices U := by
  induction t generalizing T with
  | leaf =>
      exact ⟨T, mem_nvbLeaves_leaf.mpr rfl, hξ⟩
  | node l r ihl ihr =>
      rcases mem_triVertices_iff.mp hξ with ⟨i, rfl⟩
      fin_cases i
      · obtain ⟨U, hUl, hUξ⟩ := ihl (mem_triVertices_iff.mpr ⟨1, nvbLeft_points_one T⟩)
        exact ⟨U, mem_nvbLeaves_node.mpr (Or.inl hUl), hUξ⟩
      · obtain ⟨U, hUr, hUξ⟩ := ihr (mem_triVertices_iff.mpr ⟨0, nvbRight_points_zero T⟩)
        exact ⟨U, mem_nvbLeaves_node.mpr (Or.inr hUr), hUξ⟩
      · obtain ⟨U, hUl, hUξ⟩ := ihl (mem_triVertices_iff.mpr ⟨0, nvbLeft_points_zero T⟩)
        exact ⟨U, mem_nvbLeaves_node.mpr (Or.inl hUl), hUξ⟩

theorem triVertices_subset_biUnion_nvbLeaves (T : Affine.Triangle ℝ Euc2) (t : NVBTree) :
    triVertices T ⊆ @Finset.biUnion _ _ (Classical.decEq _) (nvbLeaves T t) triVertices := by
  classical
  intro ξ hξ
  obtain ⟨U, hU, hξU⟩ := mem_triVertices_biUnion_nvbLeaves (t := t) hξ
  have hmem : ξ ∈ (nvbLeaves T t).biUnion triVertices := Finset.mem_biUnion.mpr ⟨U, hU, hξU⟩
  convert hmem

/-- Vertices `!(2, 0), !(0, 2), !(0, 0)` of the canonical reference triangle for NVB. -/
def nvRefTriPoints : Fin 3 → Euc2 :=
  ![FiniteElement.TaylorHood.vec2 2 0,
    FiniteElement.TaylorHood.vec2 0 2,
    FiniteElement.TaylorHood.vec2 0 0]

theorem affineIndependent_nvRefTriPoints : AffineIndependent ℝ nvRefTriPoints := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ nvRefTriPoints 2,
    ← linearIndependent_equiv (finSuccAboveEquiv (2 : Fin 3)), Fintype.linearIndependent_iff]
  intro g hg k
  have h0 := congrArg (fun v : Euc2 ↦ v 0) hg
  have h1 := congrArg (fun v : Euc2 ↦ v 1) hg
  simp only [Fin.sum_univ_two, Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove,
    Fin.castSucc_zero, Fin.reduceLT, ↓reduceIte, Fin.castSucc_one, Fin.isValue,
    vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    smul_eq_mul, nvRefTriPoints, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one] at h0 h1
  have hg0 : g 0 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  fin_cases k
  · exact hg0
  · exact hg1

/-- Canonical reference triangle with vertices `(2, 0)`, `(0, 2)`, `(0, 0)` and newest vertex
`(0, 0)`. -/
def nvRefTri : Affine.Triangle ℝ Euc2 where
  points := nvRefTriPoints
  independent := affineIndependent_nvRefTriPoints

@[simp]
theorem nvRefTri_points_zero :
    nvRefTri.points 0 = FiniteElement.TaylorHood.vec2 2 0 := rfl
@[simp]
theorem nvRefTri_points_one :
    nvRefTri.points 1 = FiniteElement.TaylorHood.vec2 0 2 := rfl
@[simp]
theorem nvRefTri_points_two :
    nvRefTri.points 2 = FiniteElement.TaylorHood.vec2 0 0 := rfl

/-- Affine equivalence mapping the canonical NVB reference triangle `nvRefTri` onto `T`. -/
def nvChart (T : Affine.Triangle ℝ Euc2) : Euc2 ≃ᵃ[ℝ] Euc2 :=
  (FiniteElement.simplexChart nvRefTri).symm.trans (FiniteElement.simplexChart T)

theorem nvChart_apply_vertex (T : Affine.Triangle ℝ Euc2) (i : Fin 3) :
    nvChart T (nvRefTri.points i) = T.points i := by
  rw [nvChart, AffineEquiv.trans_apply, ← FiniteElement.simplexChart_apply_vertex nvRefTri i,
    AffineEquiv.symm_apply_apply, FiniteElement.simplexChart_apply_vertex]

theorem map_nvRefTri_nvChart (T : Affine.Triangle ℝ Euc2) :
    nvRefTri.map (nvChart T).toAffineMap (nvChart T).injective = T :=
  Affine.Simplex.ext (nvChart_apply_vertex T)

/-- Left child of `nvRefTri` after one newest vertex bisection. -/
def nvL1 : Affine.Triangle ℝ Euc2 := nvbLeft nvRefTri
/-- Right child of `nvRefTri` after one newest vertex bisection. -/
def nvR1 : Affine.Triangle ℝ Euc2 := nvbRight nvRefTri
/-- Left-left grandchild of `nvRefTri` after two newest vertex bisections. -/
def nvLL : Affine.Triangle ℝ Euc2 := nvbLeft nvL1
/-- Left-right grandchild of `nvRefTri` after two newest vertex bisections. -/
def nvLR : Affine.Triangle ℝ Euc2 := nvbRight nvL1
/-- Right-left grandchild of `nvRefTri` after two newest vertex bisections. -/
def nvRL : Affine.Triangle ℝ Euc2 := nvbLeft nvR1
/-- Right-right grandchild of `nvRefTri` after two newest vertex bisections. -/
def nvRR : Affine.Triangle ℝ Euc2 := nvbRight nvR1

theorem nvL1_points :
    nvL1.points = ![FiniteElement.TaylorHood.vec2 0 0,
      FiniteElement.TaylorHood.vec2 2 0,
      FiniteElement.TaylorHood.vec2 1 1] := by
  ext i c
  fin_cases i <;> fin_cases c <;> simp [nvL1, midpoint_eq_smul_add]

theorem nvR1_points :
    nvR1.points = ![FiniteElement.TaylorHood.vec2 0 2,
      FiniteElement.TaylorHood.vec2 0 0,
      FiniteElement.TaylorHood.vec2 1 1] := by
  ext i c
  fin_cases i <;> fin_cases c <;> simp [nvR1, midpoint_eq_smul_add]

theorem nvLL_points :
    nvLL.points = ![FiniteElement.TaylorHood.vec2 1 1,
      FiniteElement.TaylorHood.vec2 0 0,
      FiniteElement.TaylorHood.vec2 1 0] := by
  ext i c
  fin_cases i <;> fin_cases c <;> simp [nvLL, nvL1_points, midpoint_eq_smul_add]

theorem nvLR_points :
    nvLR.points = ![FiniteElement.TaylorHood.vec2 2 0,
      FiniteElement.TaylorHood.vec2 1 1,
      FiniteElement.TaylorHood.vec2 1 0] := by
  ext i c
  fin_cases i <;> fin_cases c <;> simp [nvLR, nvL1_points, midpoint_eq_smul_add]

theorem nvRL_points :
    nvRL.points = ![FiniteElement.TaylorHood.vec2 1 1,
      FiniteElement.TaylorHood.vec2 0 2,
      FiniteElement.TaylorHood.vec2 0 1] := by
  ext i c
  fin_cases i <;> fin_cases c <;> simp [nvRL, nvR1_points, midpoint_eq_smul_add]

theorem nvRR_points :
    nvRR.points = ![FiniteElement.TaylorHood.vec2 0 0,
      FiniteElement.TaylorHood.vec2 1 1,
      FiniteElement.TaylorHood.vec2 0 1] := by
  ext i c
  fin_cases i <;> fin_cases c <;> simp [nvRR, nvR1_points, midpoint_eq_smul_add]

private lemma mem_closedInterior_of_bary3 {T : Affine.Triangle ℝ Euc2} {x : Euc2}
    (w0 w1 w2 : ℝ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hs : w0 + w1 + w2 = 1)
    (hx : w0 • T.points 0 + w1 • T.points 1 + w2 • T.points 2 = x) :
    x ∈ T.closedInterior := by
  rw [← T.convexHull_eq_closedInterior, convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ, ![w0, w1, w2], fun k _ ↦ by fin_cases k <;> assumption,
    by simpa [Fin.sum_univ_three] using hs, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simpa [Fin.sum_univ_three] using hs),
    Fin.sum_univ_three]
  simpa using hx

private lemma exists_bary3_of_mem_closedInterior {T : Affine.Triangle ℝ Euc2} {x : Euc2}
    (hx : x ∈ T.closedInterior) :
    ∃ w0 w1 w2 : ℝ, 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ w0 + w1 + w2 = 1 ∧
      w0 • T.points 0 + w1 • T.points 1 + w2 • T.points 2 = x := by
  refine ⟨FiniteElement.barycentricCoord T 0 x, FiniteElement.barycentricCoord T 1 x,
    FiniteElement.barycentricCoord T 2 x, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx) 0
  · exact ((FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx) 1
  · exact ((FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx) 2
  · have hs := FiniteElement.sum_barycentricCoord T x
    rwa [Fin.sum_univ_three] at hs
  · have hc := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
    rw [Finset.affineCombination_eq_linear_combination _ _ _
      ((FiniteElement.simplexAffineBasis T).sum_coord_apply_eq_one x), Fin.sum_univ_three] at hc
    simpa [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_apply] using hc

theorem mem_nvRefTri_closedInterior_iff (x : Euc2) :
    x ∈ nvRefTri.closedInterior ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2 := by
  constructor
  · intro hx
    obtain ⟨w0, w1, w2, h0, h1, h2, hs, rfl⟩ := exists_bary3_of_mem_closedInterior hx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nvRefTri_points_zero,
      nvRefTri_points_one, nvRefTri_points_two, FiniteElement.TaylorHood.vec2_zero,
      FiniteElement.TaylorHood.vec2_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, hsum⟩
    refine mem_closedInterior_of_bary3 (x 0 / 2) (x 1 / 2) (1 - x 0 / 2 - x 1 / 2)
      (by linarith) (by linarith) (by linarith) (by ring) ?_
    ext c; fin_cases c <;> simp [nvRefTri, nvRefTriPoints]

theorem mem_nvL1_closedInterior_iff (x : Euc2) :
    x ∈ nvL1.closedInterior ↔ 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 + x 1 ≤ 2 := by
  constructor
  · intro hx
    obtain ⟨w0, w1, w2, h0, h1, h2, hs, rfl⟩ := exists_bary3_of_mem_closedInterior hx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nvL1_points,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, hdiag, hsum⟩
    refine mem_closedInterior_of_bary3 (1 - (x 0 + x 1) / 2) ((x 0 - x 1) / 2) (x 1)
      (by linarith) (by linarith) h1 (by ring) ?_
    ext c; fin_cases c <;> simp [nvL1_points]

theorem mem_nvR1_closedInterior_iff (x : Euc2) :
    x ∈ nvR1.closedInterior ↔ 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2 := by
  constructor
  · intro hx
    obtain ⟨w0, w1, w2, h0, h1, h2, hs, rfl⟩ := exists_bary3_of_mem_closedInterior hx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nvR1_points,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, hdiag, hsum⟩
    refine mem_closedInterior_of_bary3 ((x 1 - x 0) / 2) (1 - (x 0 + x 1) / 2) (x 0)
      (by linarith) (by linarith) h0 (by ring) ?_
    ext c; fin_cases c <;> simp [nvR1_points]

theorem mem_nvLL_closedInterior_iff (x : Euc2) :
    x ∈ nvLL.closedInterior ↔ 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 := by
  constructor
  · intro hx
    obtain ⟨w0, w1, w2, h0, h1, h2, hs, rfl⟩ := exists_bary3_of_mem_closedInterior hx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nvLL_points,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, hdiag, hx0⟩
    refine mem_closedInterior_of_bary3 (x 1) (1 - x 0) (x 0 - x 1)
      h1 (by linarith) (by linarith) (by ring) ?_
    ext c; fin_cases c <;> simp [nvLL_points]

theorem mem_nvLR_closedInterior_iff (x : Euc2) :
    x ∈ nvLR.closedInterior ↔ 1 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2 := by
  constructor
  · intro hx
    obtain ⟨w0, w1, w2, h0, h1, h2, hs, rfl⟩ := exists_bary3_of_mem_closedInterior hx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nvLR_points,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0, h1, hsum⟩
    refine mem_closedInterior_of_bary3 (x 0 - 1) (x 1) (2 - x 0 - x 1)
      (by linarith) h1 (by linarith) (by ring) ?_
    ext c; fin_cases c <;> simp [nvLR_points]; ring

theorem mem_nvRL_closedInterior_iff (x : Euc2) :
    x ∈ nvRL.closedInterior ↔ 0 ≤ x 0 ∧ 1 ≤ x 1 ∧ x 0 + x 1 ≤ 2 := by
  constructor
  · intro hx
    obtain ⟨w0, w1, w2, h0, h1, h2, hs, rfl⟩ := exists_bary3_of_mem_closedInterior hx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nvRL_points,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, hx1, hsum⟩
    refine mem_closedInterior_of_bary3 (x 0) (x 1 - 1) (2 - x 0 - x 1)
      h0 (by linarith) (by linarith) (by ring) ?_
    ext c; fin_cases c <;> simp [nvRL_points]; ring

theorem mem_nvRR_closedInterior_iff (x : Euc2) :
    x ∈ nvRR.closedInterior ↔ 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  constructor
  · intro hx
    obtain ⟨w0, w1, w2, h0, h1, h2, hs, rfl⟩ := exists_bary3_of_mem_closedInterior hx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nvRR_points,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, FiniteElement.TaylorHood.vec2_zero, FiniteElement.TaylorHood.vec2_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, hdiag, hx1⟩
    refine mem_closedInterior_of_bary3 (1 - x 1) (x 0) (x 1 - x 0)
      (by linarith) h0 (by linarith) (by ring) ?_
    ext c; fin_cases c <;> simp [nvRR_points]

private lemma closedInterior_nvbLeft_union_nvbRight (T : Affine.Triangle ℝ Euc2) :
    (nvbLeft T).closedInterior ∪ (nvbRight T).closedInterior = T.closedInterior := by
  have href : nvL1.closedInterior ∪ nvR1.closedInterior = nvRefTri.closedInterior := by
    ext x
    simp only [Set.mem_union, mem_nvL1_closedInterior_iff, mem_nvR1_closedInterior_iff,
      mem_nvRefTri_closedInterior_iff]
    constructor
    · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩) <;> exact ⟨by linarith, by linarith, c⟩
    · rintro ⟨a, b, c⟩
      rcases le_total (x 1) (x 0) with h | h
      · exact Or.inl ⟨b, h, c⟩
      · exact Or.inr ⟨a, h, c⟩
  have hmap := congrArg (fun s : Set Euc2 ↦ (nvChart T) '' s) href
  rw [Set.image_union] at hmap
  have h1 : (nvChart T) '' nvL1.closedInterior = (nvbLeft T).closedInterior := by
    have hm := nvL1.closedInterior_map (f := (nvChart T).toAffineMap) (nvChart T).injective
    simp only [AffineEquiv.coe_toAffineMap, nvL1, ← nvbLeft_map, map_nvRefTri_nvChart] at hm
    exact hm.symm
  have h2 : (nvChart T) '' nvR1.closedInterior = (nvbRight T).closedInterior := by
    have hm := nvR1.closedInterior_map (f := (nvChart T).toAffineMap) (nvChart T).injective
    simp only [AffineEquiv.coe_toAffineMap, nvR1, ← nvbRight_map, map_nvRefTri_nvChart] at hm
    exact hm.symm
  have h3 : (nvChart T) '' nvRefTri.closedInterior = T.closedInterior := by
    have hm := nvRefTri.closedInterior_map (f := (nvChart T).toAffineMap) (nvChart T).injective
    simp only [AffineEquiv.coe_toAffineMap, map_nvRefTri_nvChart] at hm
    exact hm.symm
  rwa [h1, h2, h3] at hmap

private lemma disjoint_interior_nvbLeft_nvbRight (T : Affine.Triangle ℝ Euc2) :
    Disjoint (interior (nvbLeft T).closedInterior) (interior (nvbRight T).closedInterior) := by
  have href : Disjoint (interior nvL1.closedInterior) (interior nvR1.closedInterior) := by
    rw [Set.disjoint_left]
    intro x hxL hxR
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp isOpen_interior x hxL
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp isOpen_interior x hxR
    let r := min r₁ r₂ / 2
    have hr0 : 0 < r := half_pos (lt_min hr₁ hr₂)
    have hpt₁ : x + FiniteElement.TaylorHood.vec2 0 r ∈ nvL1.closedInterior := by
      refine interior_subset (hb₁ ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖FiniteElement.TaylorHood.vec2 0 r‖ ^ 2 = r ^ 2 := by
        rw [FiniteElement.TaylorHood.norm_vec2_sq]; ring
      have hnr : ‖FiniteElement.TaylorHood.vec2 0 r‖ = r := by
        nlinarith [norm_nonneg (FiniteElement.TaylorHood.vec2 0 r)]
      rw [hnr]
      exact (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left r₁ r₂)
    have hpt₂ : x + FiniteElement.TaylorHood.vec2 r 0 ∈ nvR1.closedInterior := by
      refine interior_subset (hb₂ ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖FiniteElement.TaylorHood.vec2 r 0‖ ^ 2 = r ^ 2 := by
        rw [FiniteElement.TaylorHood.norm_vec2_sq]; ring
      have hnr : ‖FiniteElement.TaylorHood.vec2 r 0‖ = r := by
        nlinarith [norm_nonneg (FiniteElement.TaylorHood.vec2 r 0)]
      rw [hnr]
      exact (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right r₁ r₂)
    have hL := (mem_nvL1_closedInterior_iff _).mp hpt₁
    have hR := (mem_nvR1_closedInterior_iff _).mp hpt₂
    simp only [PiLp.add_apply, FiniteElement.TaylorHood.vec2_zero,
      FiniteElement.TaylorHood.vec2_one, add_zero] at hL hR
    linarith
  let H := (nvChart T).toContinuousAffineEquiv.toHomeomorph
  have hH : (H : Euc2 → Euc2) = nvChart T := rfl
  have h1 : interior (nvbLeft T).closedInterior = H '' interior nvL1.closedInterior := by
    have hm := nvL1.closedInterior_map (f := (nvChart T).toAffineMap) (nvChart T).injective
    simp only [AffineEquiv.coe_toAffineMap] at hm
    rw [H.image_interior, hH, ← hm, nvL1, ← nvbLeft_map, map_nvRefTri_nvChart]
  have h2 : interior (nvbRight T).closedInterior = H '' interior nvR1.closedInterior := by
    have hm := nvR1.closedInterior_map (f := (nvChart T).toAffineMap) (nvChart T).injective
    simp only [AffineEquiv.coe_toAffineMap] at hm
    rw [H.image_interior, hH, ← hm, nvR1, ← nvbRight_map, map_nvRefTri_nvChart]
  rw [h1, h2, Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  obtain rfl := H.injective hyx
  exact (Set.disjoint_left.mp href) hx hy

theorem iUnion_closedInterior_nvbLeaves (T : Affine.Triangle ℝ Euc2) (t : NVBTree) :
    (⋃ U ∈ nvbLeaves T t, U.closedInterior) = T.closedInterior := by
  induction t generalizing T with
  | leaf =>
      simp [nvbLeaves_leaf]
  | node l r ihl ihr =>
      ext x
      simp only [Set.mem_iUnion, mem_nvbLeaves_node, exists_prop]
      constructor
      · rintro ⟨U, hU, hx⟩
        exact closedInterior_subset_of_mem_nvbLeaves (mem_nvbLeaves_node.mpr hU) hx
      · intro hx
        rw [← closedInterior_nvbLeft_union_nvbRight T] at hx
        rcases hx with hxL | hxR
        · have hxL' : x ∈ ⋃ U ∈ nvbLeaves (nvbLeft T) l, U.closedInterior :=
            (ihl (nvbLeft T)).symm ▸ hxL
          obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp hxL'
          exact ⟨U, Or.inl hU, hxU⟩
        · have hxR' : x ∈ ⋃ U ∈ nvbLeaves (nvbRight T) r, U.closedInterior :=
            (ihr (nvbRight T)).symm ▸ hxR
          obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp hxR'
          exact ⟨U, Or.inr hU, hxU⟩

theorem interior_closedInterior_subset_of_mem_nvbLeaves {T U : Affine.Triangle ℝ Euc2}
    {t : NVBTree} (hU : U ∈ nvbLeaves T t) :
    interior U.closedInterior ⊆ interior T.closedInterior :=
  interior_mono (closedInterior_subset_of_mem_nvbLeaves hU)

theorem disjoint_interior_of_mem_nvbLeaves {T U₁ U₂ : Affine.Triangle ℝ Euc2} {t : NVBTree}
    (h₁ : U₁ ∈ nvbLeaves T t) (h₂ : U₂ ∈ nvbLeaves T t) (hne : U₁ ≠ U₂) :
    Disjoint (interior U₁.closedInterior) (interior U₂.closedInterior) := by
  induction t generalizing T with
  | leaf =>
      rw [mem_nvbLeaves_leaf.mp h₁, mem_nvbLeaves_leaf.mp h₂] at hne
      exact (hne rfl).elim
  | node l r ihl ihr =>
      rcases mem_nvbLeaves_node.mp h₁ with h₁L | h₁R <;>
        rcases mem_nvbLeaves_node.mp h₂ with h₂L | h₂R
      · exact ihl h₁L h₂L
      · exact (disjoint_interior_nvbLeft_nvbRight T).mono
          (interior_closedInterior_subset_of_mem_nvbLeaves h₁L)
          (interior_closedInterior_subset_of_mem_nvbLeaves h₂R)
      · exact (disjoint_interior_nvbLeft_nvbRight T).symm.mono
          (interior_closedInterior_subset_of_mem_nvbLeaves h₁R)
          (interior_closedInterior_subset_of_mem_nvbLeaves h₂L)
      · exact ihr h₁R h₂R

end NVBBisection

/-! ### 3. Facet Segments, 5-Mode NVB Matching, and Dichotomy -/

section NVBRefinement

/-- Reference edge `{T.points 0, T.points 1}` opposite the newest vertex `T.points 2`. -/
def refEdge (T : Affine.Triangle ℝ Euc2) : Finset Euc2 :=
  by classical exact {T.points 0, T.points 1}

/-- Left edge `{T.points 2, T.points 0}` of triangle `T`. -/
def leftEdge (T : Affine.Triangle ℝ Euc2) : Finset Euc2 :=
  by classical exact {T.points 2, T.points 0}

/-- Right edge `{T.points 1, T.points 2}` of triangle `T`. -/
def rightEdge (T : Affine.Triangle ℝ Euc2) : Finset Euc2 :=
  by classical exact {T.points 1, T.points 2}

/-- Ordered endpoint pair `(p₀, p₁)` of the `k`-th facet of `T` (`k : Fin 3`). -/
def facetVerts (T : Affine.Triangle ℝ Euc2) : Fin 3 → Euc2 × Euc2
  | 0 => (T.points 1, T.points 2)
  | 1 => (T.points 0, T.points 2)
  | 2 => (T.points 0, T.points 1)

/-- Two-element edge finset corresponding to the `k`-th facet of `T` (`k : Fin 3`). -/
def facetEdge (T : Affine.Triangle ℝ Euc2) (k : Fin 3) : Finset Euc2 :=
  by classical exact {(facetVerts T k).1, (facetVerts T k).2}

theorem facetEdge_subset_triVertices (T : Affine.Triangle ℝ Euc2) (k : Fin 3) :
    facetEdge T k ⊆ triVertices T := by
  classical
  intro x hx
  fin_cases k <;>
    simp only [facetEdge, facetVerts, Finset.mem_insert, Finset.mem_singleton] at hx <;>
    rcases hx with rfl | rfl <;> exact mem_triVertices_iff.mpr ⟨_, rfl⟩

theorem card_facetEdge (T : Affine.Triangle ℝ Euc2) (k : Fin 3) :
    (facetEdge T k).card = 2 := by
  classical
  have hinj := T.independent.injective
  fin_cases k <;> simp only [facetEdge, facetVerts] <;>
    exact Finset.card_pair (fun h ↦ by have := hinj h; contradiction)

theorem facetEdge_two_eq_refEdge (T : Affine.Triangle ℝ Euc2) :
    facetEdge T 2 = refEdge T := by
  classical ext x; simp [facetEdge, facetVerts, refEdge]

theorem facetEdge_one_eq_leftEdge (T : Affine.Triangle ℝ Euc2) :
    facetEdge T 1 = leftEdge T := by
  classical ext x; simp [facetEdge, facetVerts, leftEdge, or_comm]

theorem facetEdge_zero_eq_rightEdge (T : Affine.Triangle ℝ Euc2) :
    facetEdge T 0 = rightEdge T := by
  classical ext x; simp [facetEdge, facetVerts, rightEdge]

theorem edge_eq_facetEdge_of_subset_triVertices {T : Affine.Triangle ℝ Euc2}
    {e : Finset Euc2} (he : e ⊆ triVertices T) (hcard : e.card = 2) :
    ∃ k : Fin 3, facetEdge T k = e := by
  classical
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨a, ha⟩ := mem_triVertices_iff.mp (he (Finset.mem_insert_self _ _))
  obtain ⟨b, hb⟩ :=
    mem_triVertices_iff.mp (he (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hab : a ≠ b := fun h ↦ hxy (by rw [← ha, ← hb, h])
  subst ha hb
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact ⟨2, by ext z; simp [facetEdge, facetVerts]⟩
  · exact ⟨1, by ext z; simp [facetEdge, facetVerts]⟩
  · exact ⟨2, by ext z; simp [facetEdge, facetVerts, or_comm]⟩
  · exact (hab rfl).elim
  · exact ⟨0, by ext z; simp [facetEdge, facetVerts]⟩
  · exact ⟨1, by ext z; simp [facetEdge, facetVerts, or_comm]⟩
  · exact ⟨0, by ext z; simp [facetEdge, facetVerts, or_comm]⟩
  · exact (hab rfl).elim

private lemma barycentricCoord_lineMap_of_ne (T : Affine.Triangle ℝ Euc2) {k i j : Fin 3}
    (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) (t : ℝ) :
    let x := (1 - t) • T.points i + t • T.points j
    FiniteElement.barycentricCoord T k x = 0 ∧
      FiniteElement.barycentricCoord T i x = 1 - t ∧
      FiniteElement.barycentricCoord T j x = t := by
  classical
  intro x
  let w : Fin 3 → ℝ := fun m ↦ if m = i then 1 - t else if m = j then t else 0
  have hw_sum : ∑ m : Fin 3, w m = 1 := by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three, w]
  have hcomb : Finset.univ.affineCombination ℝ T.points w = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [w, x] <;> module
  have hbar : ∀ m : Fin 3, FiniteElement.barycentricCoord T m x = w m := fun m ↦ by
    rw [← hcomb, FiniteElement.barycentricCoord_def]
    exact (FiniteElement.simplexAffineBasis T).coord_apply_combination_of_mem
      (Finset.mem_univ m) hw_sum
  refine ⟨?_, ?_, ?_⟩ <;> rw [hbar] <;> simp [w, hki, hkj, hij.symm]

private lemma barycentricCoord_sum3_eq {T : Affine.Triangle ℝ Euc2} (w0 w1 w2 : ℝ)
    (hs : w0 + w1 + w2 = 1) (m : Fin 3) :
    FiniteElement.barycentricCoord T m (w0 • T.points 0 + w1 • T.points 1 + w2 • T.points 2) =
      ![w0, w1, w2] m := by
  have hcomb : Finset.univ.affineCombination ℝ T.points ![w0, w1, w2] =
      w0 • T.points 0 + w1 • T.points 1 + w2 • T.points 2 := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simpa [Fin.sum_univ_three]),
      Fin.sum_univ_three]; rfl
  rw [← hcomb, FiniteElement.barycentricCoord_def]
  exact (FiniteElement.simplexAffineBasis T).coord_apply_combination_of_mem
    (Finset.mem_univ m) (by simpa [Fin.sum_univ_three])

theorem simplexFace_eq_segment (T : Affine.Triangle ℝ Euc2) (k : Fin 3) :
    FiniteElement.simplexFace T k = segment ℝ (facetVerts T k).1 (facetVerts T k).2 := by
  ext x
  rw [FiniteElement.mem_simplexFace_iff, segment_eq_image]
  constructor
  · rintro ⟨hx, hxk⟩
    obtain ⟨w0, w1, w2, hw0, hw1, hw2, hsum, rfl⟩ := exists_bary3_of_mem_closedInterior hx
    rw [barycentricCoord_sum3_eq w0 w1 w2 hsum k] at hxk
    fin_cases k
    · refine ⟨w2, ⟨hw2, by linarith⟩, ?_⟩
      have : (w0 : ℝ) = 0 := hxk
      simp only [facetVerts, this, zero_smul, zero_add]
      rw [show 1 - w2 = w1 by linarith]
    · refine ⟨w2, ⟨hw2, by linarith⟩, ?_⟩
      have : (w1 : ℝ) = 0 := hxk
      simp only [facetVerts, this, zero_smul, add_zero]
      rw [show 1 - w2 = w0 by linarith]
    · refine ⟨w1, ⟨hw1, by linarith⟩, ?_⟩
      have : (w2 : ℝ) = 0 := hxk
      simp only [facetVerts, this, zero_smul, add_zero]
      rw [show 1 - w1 = w0 by linarith]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hbc : ∀ {a b : Fin 3} (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b),
        ((1 - t) • T.points a + t • T.points b) ∈ T.closedInterior ∧
          FiniteElement.barycentricCoord T k ((1 - t) • T.points a + t • T.points b) = 0 := by
      intro a b hka hkb hab
      obtain ⟨hk0, hia, hjb⟩ := barycentricCoord_lineMap_of_ne T hka hkb hab t
      refine ⟨(FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg T _).mpr fun m ↦ ?_,
        hk0⟩
      fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases m <;> simp_all
    fin_cases k
    · exact hbc (by decide) (by decide) (by decide)
    · exact hbc (by decide) (by decide) (by decide)
    · exact hbc (by decide) (by decide) (by decide)

theorem openSimplexFace_eq_openSegment (T : Affine.Triangle ℝ Euc2) (k : Fin 3) :
    FiniteElement.openSimplexFace T k = openSegment ℝ (facetVerts T k).1 (facetVerts T k).2 := by
  ext x
  rw [FiniteElement.mem_openSimplexFace_iff, openSegment_eq_image]
  constructor
  · rintro ⟨hxk, hpos⟩
    have hxcl : x ∈ T.closedInterior :=
      (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg T x).mpr fun m ↦ by
        by_cases hm : m = k
        · subst hm; exact hxk.symm.le
        · exact (hpos m hm).le
    obtain ⟨w0, w1, w2, _, _, _, hsum, hcomb⟩ := exists_bary3_of_mem_closedInterior hxcl
    have hbar : ∀ m : Fin 3, FiniteElement.barycentricCoord T m x = ![w0, w1, w2] m := fun m ↦ by
      rw [← hcomb]; exact barycentricCoord_sum3_eq w0 w1 w2 hsum m
    fin_cases k
    · have hw0 : w0 = 0 := by simpa [hbar 0] using hxk
      have hw1 : 0 < w1 := by simpa [hbar 1] using hpos 1 (by decide)
      have hw2 : 0 < w2 := by simpa [hbar 2] using hpos 2 (by decide)
      refine ⟨w2, ⟨hw2, by linarith⟩, ?_⟩
      simp only [facetVerts, ← hcomb, hw0, zero_smul, zero_add]
      rw [show 1 - w2 = w1 by linarith]
    · have hw1 : w1 = 0 := by simpa [hbar 1] using hxk
      have hw0 : 0 < w0 := by simpa [hbar 0] using hpos 0 (by decide)
      have hw2 : 0 < w2 := by simpa [hbar 2] using hpos 2 (by decide)
      refine ⟨w2, ⟨hw2, by linarith⟩, ?_⟩
      simp only [facetVerts, ← hcomb, hw1, zero_smul, add_zero]
      rw [show 1 - w2 = w0 by linarith]
    · have hw2 : w2 = 0 := by simpa [hbar 2] using hxk
      have hw0 : 0 < w0 := by simpa [hbar 0] using hpos 0 (by decide)
      have hw1 : 0 < w1 := by simpa [hbar 1] using hpos 1 (by decide)
      refine ⟨w1, ⟨hw1, by linarith⟩, ?_⟩
      simp only [facetVerts, ← hcomb, hw2, zero_smul, add_zero]
      rw [show 1 - w1 = w0 by linarith]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hbc : ∀ {a b : Fin 3} (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b),
        FiniteElement.barycentricCoord T k ((1 - t) • T.points a + t • T.points b) = 0 ∧
          ∀ j ≠ k, 0 < FiniteElement.barycentricCoord T j
            ((1 - t) • T.points a + t • T.points b) := by
      intro a b hka hkb hab
      obtain ⟨hk0, hia, hjb⟩ := barycentricCoord_lineMap_of_ne T hka hkb hab t
      refine ⟨hk0, fun j hj ↦ ?_⟩
      fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases j <;> simp_all
    fin_cases k
    · exact hbc (by decide) (by decide) (by decide)
    · exact hbc (by decide) (by decide) (by decide)
    · exact hbc (by decide) (by decide) (by decide)

private lemma image_affine_param (Φ : Euc2 ≃ᵃ[ℝ] Euc2) (a b : Euc2) (S : Set ℝ) :
    (fun θ ↦ (1 - θ) • Φ a + θ • Φ b) '' S =
      Φ '' ((fun θ ↦ (1 - θ) • a + θ • b) '' S) := by
  ext y
  simp only [Set.mem_image]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨(1 - t) • a + t • b, ⟨t, ht, rfl⟩,
      by rw [← h, ← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_apply_module]
         exact Φ.toAffineMap.apply_lineMap a b t⟩,
    fun ⟨x, ⟨t, ht, hx⟩, h⟩ ↦ ⟨t, ht, by rw [← h, ← hx, ← AffineMap.lineMap_apply_module,
      ← AffineMap.lineMap_apply_module]; exact (Φ.toAffineMap.apply_lineMap a b t).symm⟩⟩

theorem simplexFace_map (T : Affine.Triangle ℝ Euc2) (k : Fin 3) (Φ : Euc2 ≃ᵃ[ℝ] Euc2) :
    FiniteElement.simplexFace (T.map Φ.toAffineMap Φ.injective) k =
      Φ '' FiniteElement.simplexFace T k := by
  rw [simplexFace_eq_segment, simplexFace_eq_segment]
  have hf : facetVerts (T.map Φ.toAffineMap Φ.injective) k =
      (Φ (facetVerts T k).1, Φ (facetVerts T k).2) := by fin_cases k <;> rfl
  rw [hf]
  simpa only [segment_eq_image] using image_affine_param Φ _ _ (Icc 0 1)

theorem openSimplexFace_map (T : Affine.Triangle ℝ Euc2) (k : Fin 3) (Φ : Euc2 ≃ᵃ[ℝ] Euc2) :
    FiniteElement.openSimplexFace (T.map Φ.toAffineMap Φ.injective) k =
      Φ '' FiniteElement.openSimplexFace T k := by
  rw [openSimplexFace_eq_openSegment, openSimplexFace_eq_openSegment]
  have hf : facetVerts (T.map Φ.toAffineMap Φ.injective) k =
      (Φ (facetVerts T k).1, Φ (facetVerts T k).2) := by fin_cases k <;> rfl
  rw [hf]
  simpa only [openSegment_eq_image] using image_affine_param Φ _ _ (Ioo 0 1)

theorem midpoint_mem_openSimplexFace (T : Affine.Triangle ℝ Euc2) (k : Fin 3) :
    midpoint ℝ (facetVerts T k).1 (facetVerts T k).2 ∈ FiniteElement.openSimplexFace T k := by
  rw [openSimplexFace_eq_openSegment, openSegment_eq_image]
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div, smul_add]
  module

theorem ne_of_opposite_outwardNormal {T T' : Affine.Triangle ℝ Euc2} {j j' : Fin 3}
    (hface : FiniteElement.simplexFace T j = FiniteElement.simplexFace T' j')
    (hnorm : FiniteElement.simplexOutwardNormal T' j' = -FiniteElement.simplexOutwardNormal T j) :
    T ≠ T' := by
  rintro rfl
  have hj : j = j' := by
    by_contra hne
    have hpt : T.points j ∈ FiniteElement.simplexFace T j' := by
      rw [FiniteElement.mem_simplexFace_iff, FiniteElement.barycentricCoord_apply_vertex]
      exact ⟨T.point_mem_closedInterior j, by simp [Ne.symm hne]⟩
    rw [← hface, FiniteElement.mem_simplexFace_iff,
      FiniteElement.barycentricCoord_apply_vertex] at hpt
    simp at hpt
  subst hj
  have h0 : FiniteElement.simplexOutwardNormal T j = 0 := by
    ext c
    have hc := congrArg (fun v : Euc2 ↦ v c) hnorm
    simp only [PiLp.neg_apply] at hc
    simp only [PiLp.zero_apply]
    linarith
  have h1 := FiniteElement.norm_simplexOutwardNormal T j
  simp [h0] at h1

/-- NVB bisection tree determined by booleans `(bRef, bLeft, bRight)` indicating which coarse
edges of a triangle are marked for bisection. -/
def nvbTreeOfBools (bRef bLeft bRight : Bool) : NVBTree :=
  if bRef then
    .node (if bLeft then .node .leaf .leaf else .leaf)
          (if bRight then .node .leaf .leaf else .leaf)
  else .leaf

/-- Consistency condition for a 3-edge boolean triple on a triangle: splitting either non-reference
edge requires splitting the reference edge first. -/
def NVBValidBools (bRef bLeft bRight : Bool) : Prop :=
  (bLeft = true ∨ bRight = true) → bRef = true

private lemma triVertices_map (T : Affine.Triangle ℝ Euc2) (Φ : Euc2 ≃ᵃ[ℝ] Euc2) :
    (triVertices (T.map Φ.toAffineMap Φ.injective) : Set Euc2) =
      Φ '' (triVertices T : Set Euc2) := by
  ext y
  simp only [Finset.mem_coe, mem_triVertices_iff, Set.mem_image]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨T.points i, ⟨i, rfl⟩, hi⟩,
    fun ⟨x, ⟨i, hi⟩, hxy⟩ ↦ ⟨i, (congrArg Φ hi).trans hxy⟩⟩

private lemma image_inter_triVertices (U₁ U₂ : Affine.Triangle ℝ Euc2) (Φ : Euc2 ≃ᵃ[ℝ] Euc2) :
    ((triVertices (U₁.map Φ.toAffineMap Φ.injective) ∩
      triVertices (U₂.map Φ.toAffineMap Φ.injective) : Finset Euc2) : Set Euc2) =
      Φ '' ((triVertices U₁ ∩ triVertices U₂ : Finset Euc2) : Set Euc2) := by
  ext y
  simp only [Finset.coe_inter, Set.mem_inter_iff, triVertices_map, Set.mem_image]
  constructor
  · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hxx'⟩⟩
    obtain rfl := Φ.injective hxx'
    exact ⟨x₂, ⟨hx₁, hx₂⟩, rfl⟩
  · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩

private lemma inter_subset_convexHull_seg {U₁ U₂ : Affine.Triangle ℝ Euc2} {a b : Euc2}
    (ha₁ : a ∈ triVertices U₁) (ha₂ : a ∈ triVertices U₂)
    (hb₁ : b ∈ triVertices U₁) (hb₂ : b ∈ triVertices U₂)
    (hsub : U₁.closedInterior ∩ U₂.closedInterior ⊆ segment ℝ a b) :
    U₁.closedInterior ∩ U₂.closedInterior ⊆
      convexHull ℝ ((triVertices U₁ ∩ triVertices U₂ : Finset Euc2) : Set Euc2) := by
  classical
  refine hsub.trans ((convex_convexHull ℝ _).segment_subset ?_ ?_)
  · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨ha₁, ha₂⟩))
  · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hb₁, hb₂⟩))

private lemma inter_subset_convexHull_pt {U₁ U₂ : Affine.Triangle ℝ Euc2} {a : Euc2}
    (ha₁ : a ∈ triVertices U₁) (ha₂ : a ∈ triVertices U₂)
    (hsub : ∀ x, x ∈ U₁.closedInterior → x ∈ U₂.closedInterior → x = a) :
    U₁.closedInterior ∩ U₂.closedInterior ⊆
      convexHull ℝ ((triVertices U₁ ∩ triVertices U₂ : Finset Euc2) : Set Euc2) :=
  inter_subset_convexHull_seg ha₁ ha₂ ha₁ ha₂ fun x ⟨hx₁, hx₂⟩ ↦ by
    rw [hsub x hx₁ hx₂]; exact left_mem_segment ℝ a a

private lemma inter_comm_match {U₁ U₂ : Affine.Triangle ℝ Euc2}
    (h : U₁.closedInterior ∩ U₂.closedInterior ⊆
      convexHull ℝ ((triVertices U₁ ∩ triVertices U₂ : Finset Euc2) : Set Euc2)) :
    U₂.closedInterior ∩ U₁.closedInterior ⊆
      convexHull ℝ ((triVertices U₂ ∩ triVertices U₁ : Finset Euc2) : Set Euc2) := by
  classical
  rw [Set.inter_comm, Finset.inter_comm]
  exact h

private lemma refl_match (U : Affine.Triangle ℝ Euc2) :
    U.closedInterior ∩ U.closedInterior ⊆
      convexHull ℝ ((triVertices U ∩ triVertices U : Finset Euc2) : Set Euc2) := by
  classical
  rw [Set.inter_self, Finset.inter_self, convexHull_triVertices]

private lemma diag_mem_segment {x : Euc2} (h0 : 0 ≤ x 0) (h1 : x 0 ≤ 1) (hdiag : x 1 = x 0) :
    x ∈ segment ℝ (FiniteElement.TaylorHood.vec2 0 0) (FiniteElement.TaylorHood.vec2 1 1) := by
  rw [segment_eq_image]
  refine ⟨x 0, ⟨h0, h1⟩, ?_⟩
  ext c; fin_cases c <;> simp [hdiag]

private lemma vert1_mem_segment {x : Euc2} (hx0 : x 0 = 1) (h0 : 0 ≤ x 1) (h1 : x 1 ≤ 1) :
    x ∈ segment ℝ (FiniteElement.TaylorHood.vec2 1 0) (FiniteElement.TaylorHood.vec2 1 1) := by
  rw [segment_eq_image]
  refine ⟨x 1, ⟨h0, h1⟩, ?_⟩
  ext c; fin_cases c <;> simp [hx0]

private lemma horiz1_mem_segment {x : Euc2} (hx1 : x 1 = 1) (h0 : 0 ≤ x 0) (h1 : x 0 ≤ 1) :
    x ∈ segment ℝ (FiniteElement.TaylorHood.vec2 0 1) (FiniteElement.TaylorHood.vec2 1 1) := by
  rw [segment_eq_image]
  refine ⟨x 0, ⟨h0, h1⟩, ?_⟩
  ext c; fin_cases c <;> simp [hx1]

private lemma pt11_eq {x : Euc2} (h0 : x 0 = 1) (h1 : x 1 = 1) :
    x = FiniteElement.TaylorHood.vec2 1 1 := by
  ext c; fin_cases c <;> simp [h0, h1]

private lemma mem_tri_pts_eq {T : Affine.Triangle ℝ Euc2} {i : Fin 3} {p : Euc2}
    (h : T.points i = p) : p ∈ triVertices T :=
  mem_triVertices_iff.mpr ⟨i, h⟩

private lemma nvRefTri_internal_matching {bRef bLeft bRight : Bool}
    (hv : NVBValidBools bRef bLeft bRight) {U₁ U₂ : Affine.Triangle ℝ Euc2}
    (h₁ : U₁ ∈ nvbLeaves nvRefTri (nvbTreeOfBools bRef bLeft bRight))
    (h₂ : U₂ ∈ nvbLeaves nvRefTri (nvbTreeOfBools bRef bLeft bRight)) :
    U₁.closedInterior ∩ U₂.closedInterior ⊆
      convexHull ℝ ((triVertices U₁ ∩ triVertices U₂ : Finset Euc2) : Set Euc2) := by
  have m00_L1 : FiniteElement.TaylorHood.vec2 0 0 ∈ triVertices nvL1 :=
    mem_tri_pts_eq (i := 0) (by simp [nvL1_points])
  have m11_L1 : FiniteElement.TaylorHood.vec2 1 1 ∈ triVertices nvL1 :=
    mem_tri_pts_eq (i := 2) (by simp [nvL1_points])
  have m00_R1 : FiniteElement.TaylorHood.vec2 0 0 ∈ triVertices nvR1 :=
    mem_tri_pts_eq (i := 1) (by simp [nvR1_points])
  have m11_R1 : FiniteElement.TaylorHood.vec2 1 1 ∈ triVertices nvR1 :=
    mem_tri_pts_eq (i := 2) (by simp [nvR1_points])
  have m11_LL : FiniteElement.TaylorHood.vec2 1 1 ∈ triVertices nvLL :=
    mem_tri_pts_eq (i := 0) (by simp [nvLL_points])
  have m00_LL : FiniteElement.TaylorHood.vec2 0 0 ∈ triVertices nvLL :=
    mem_tri_pts_eq (i := 1) (by simp [nvLL_points])
  have m10_LL : FiniteElement.TaylorHood.vec2 1 0 ∈ triVertices nvLL :=
    mem_tri_pts_eq (i := 2) (by simp [nvLL_points])
  have m11_LR : FiniteElement.TaylorHood.vec2 1 1 ∈ triVertices nvLR :=
    mem_tri_pts_eq (i := 1) (by simp [nvLR_points])
  have m10_LR : FiniteElement.TaylorHood.vec2 1 0 ∈ triVertices nvLR :=
    mem_tri_pts_eq (i := 2) (by simp [nvLR_points])
  have m11_RL : FiniteElement.TaylorHood.vec2 1 1 ∈ triVertices nvRL :=
    mem_tri_pts_eq (i := 0) (by simp [nvRL_points])
  have m01_RL : FiniteElement.TaylorHood.vec2 0 1 ∈ triVertices nvRL :=
    mem_tri_pts_eq (i := 2) (by simp [nvRL_points])
  have m00_RR : FiniteElement.TaylorHood.vec2 0 0 ∈ triVertices nvRR :=
    mem_tri_pts_eq (i := 0) (by simp [nvRR_points])
  have m11_RR : FiniteElement.TaylorHood.vec2 1 1 ∈ triVertices nvRR :=
    mem_tri_pts_eq (i := 1) (by simp [nvRR_points])
  have m01_RR : FiniteElement.TaylorHood.vec2 0 1 ∈ triVertices nvRR :=
    mem_tri_pts_eq (i := 2) (by simp [nvRR_points])
  have hLR_L : ∀ {U₁ U₂ : Affine.Triangle ℝ Euc2},
      (∀ x ∈ U₁.closedInterior, 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 + x 1 ≤ 2) →
      (∀ x ∈ U₂.closedInterior, 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2) →
      FiniteElement.TaylorHood.vec2 0 0 ∈ triVertices U₁ →
      FiniteElement.TaylorHood.vec2 0 0 ∈ triVertices U₂ →
      FiniteElement.TaylorHood.vec2 1 1 ∈ triVertices U₁ →
      FiniteElement.TaylorHood.vec2 1 1 ∈ triVertices U₂ →
      U₁.closedInterior ∩ U₂.closedInterior ⊆
        convexHull ℝ ((triVertices U₁ ∩ triVertices U₂ : Finset Euc2) : Set Euc2) :=
    fun hA hB a1 a2 b1 b2 ↦ inter_subset_convexHull_seg a1 a2 b1 b2 fun x ⟨hx₁, hx₂⟩ ↦ by
      have ⟨_, _, _⟩ := hA x hx₁; have ⟨_, _, _⟩ := hB x hx₂
      exact diag_mem_segment (by linarith) (by linarith) (by linarith)
  have hPt11 : ∀ {U₁ U₂ : Affine.Triangle ℝ Euc2},
      (∀ x ∈ U₁.closedInterior, 1 ≤ x 0 ∧ x 1 ≤ x 0 ∧ x 0 + x 1 ≤ 2) →
      (∀ x ∈ U₂.closedInterior, 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2) →
      FiniteElement.TaylorHood.vec2 1 1 ∈ triVertices U₁ →
      FiniteElement.TaylorHood.vec2 1 1 ∈ triVertices U₂ →
      U₁.closedInterior ∩ U₂.closedInterior ⊆
        convexHull ℝ ((triVertices U₁ ∩ triVertices U₂ : Finset Euc2) : Set Euc2) :=
    fun hA hB b1 b2 ↦ inter_subset_convexHull_pt b1 b2 fun x hx₁ hx₂ ↦ by
      have ⟨_, _, _⟩ := hA x hx₁; have ⟨_, _, _⟩ := hB x hx₂
      exact pt11_eq (by linarith) (by linarith)
  have hPt11R : ∀ {U₁ U₂ : Affine.Triangle ℝ Euc2},
      (∀ x ∈ U₁.closedInterior, 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 + x 1 ≤ 2) →
      (∀ x ∈ U₂.closedInterior, 1 ≤ x 1 ∧ x 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2) →
      FiniteElement.TaylorHood.vec2 1 1 ∈ triVertices U₁ →
      FiniteElement.TaylorHood.vec2 1 1 ∈ triVertices U₂ →
      U₁.closedInterior ∩ U₂.closedInterior ⊆
        convexHull ℝ ((triVertices U₁ ∩ triVertices U₂ : Finset Euc2) : Set Euc2) :=
    fun hA hB b1 b2 ↦ inter_subset_convexHull_pt b1 b2 fun x hx₁ hx₂ ↦ by
      have ⟨_, _, _⟩ := hA x hx₁; have ⟨_, _, _⟩ := hB x hx₂
      exact pt11_eq (by linarith) (by linarith)
  have hL1 : ∀ x ∈ nvL1.closedInterior, 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 + x 1 ≤ 2 := fun x hx ↦
    (mem_nvL1_closedInterior_iff x).mp hx
  have hR1 : ∀ x ∈ nvR1.closedInterior, 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2 := fun x hx ↦
    (mem_nvR1_closedInterior_iff x).mp hx
  have hLL : ∀ x ∈ nvLL.closedInterior, 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 + x 1 ≤ 2 := fun x hx ↦ by
    have := (mem_nvLL_closedInterior_iff x).mp hx; exact ⟨this.1, this.2.1, by linarith⟩
  have hRR : ∀ x ∈ nvRR.closedInterior, 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2 := fun x hx ↦ by
    have := (mem_nvRR_closedInterior_iff x).mp hx; exact ⟨this.1, this.2.1, by linarith⟩
  have hLR : ∀ x ∈ nvLR.closedInterior, 1 ≤ x 0 ∧ x 1 ≤ x 0 ∧ x 0 + x 1 ≤ 2 := fun x hx ↦ by
    have := (mem_nvLR_closedInterior_iff x).mp hx; exact ⟨this.1, by linarith, this.2.2⟩
  have hRL : ∀ x ∈ nvRL.closedInterior, 1 ≤ x 1 ∧ x 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2 := fun x hx ↦ by
    have := (mem_nvRL_closedInterior_iff x).mp hx; exact ⟨this.2.1, by linarith, this.2.2⟩
  have hRL' : ∀ x ∈ nvRL.closedInterior, 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2 := fun x hx ↦ by
    have := (mem_nvRL_closedInterior_iff x).mp hx; exact ⟨this.1, by linarith, this.2.2⟩
  have hLL_LR : nvLL.closedInterior ∩ nvLR.closedInterior ⊆
      convexHull ℝ ((triVertices nvLL ∩ triVertices nvLR : Finset Euc2) : Set Euc2) :=
    inter_subset_convexHull_seg m10_LL m10_LR m11_LL m11_LR fun x ⟨hxL, hxR⟩ ↦ by
      rw [mem_nvLL_closedInterior_iff] at hxL; rw [mem_nvLR_closedInterior_iff] at hxR
      exact vert1_mem_segment (by linarith) (by linarith) (by linarith)
  have hRL_RR : nvRL.closedInterior ∩ nvRR.closedInterior ⊆
      convexHull ℝ ((triVertices nvRL ∩ triVertices nvRR : Finset Euc2) : Set Euc2) :=
    inter_subset_convexHull_seg m01_RL m01_RR m11_RL m11_RR fun x ⟨hxL, hxR⟩ ↦ by
      rw [mem_nvRL_closedInterior_iff] at hxL; rw [mem_nvRR_closedInterior_iff] at hxR
      exact horiz1_mem_segment (by linarith) (by linarith) (by linarith)
  rcases bRef with _ | _ <;> rcases bLeft with _ | _ <;> rcases bRight with _ | _
  · simp only [nvbTreeOfBools, Bool.false_eq_true, ↓reduceIte, mem_nvbLeaves_leaf] at h₁ h₂
    subst h₁ h₂; exact refl_match _
  · exact absurd (hv (Or.inr rfl)) (by decide)
  · exact absurd (hv (Or.inl rfl)) (by decide)
  · exact absurd (hv (Or.inl rfl)) (by decide)
  · simp only [nvbTreeOfBools, ↓reduceIte, Bool.false_eq_true, mem_nvbLeaves_node,
      mem_nvbLeaves_leaf] at h₁ h₂
    change U₁ = nvL1 ∨ U₁ = nvR1 at h₁; change U₂ = nvL1 ∨ U₂ = nvR1 at h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact refl_match _
    · exact hLR_L hL1 hR1 m00_L1 m00_R1 m11_L1 m11_R1
    · exact inter_comm_match (hLR_L hL1 hR1 m00_L1 m00_R1 m11_L1 m11_R1)
    · exact refl_match _
  · simp only [nvbTreeOfBools, ↓reduceIte, Bool.false_eq_true, mem_nvbLeaves_node,
      mem_nvbLeaves_leaf] at h₁ h₂
    change U₁ = nvL1 ∨ (U₁ = nvRL ∨ U₁ = nvRR) at h₁
    change U₂ = nvL1 ∨ (U₂ = nvRL ∨ U₂ = nvRR) at h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      first
      | exact refl_match _
      | exact hPt11R hL1 hRL m11_L1 m11_RL
      | exact inter_comm_match (hPt11R hL1 hRL m11_L1 m11_RL)
      | exact hLR_L hL1 hRR m00_L1 m00_RR m11_L1 m11_RR
      | exact inter_comm_match (hLR_L hL1 hRR m00_L1 m00_RR m11_L1 m11_RR)
      | exact hRL_RR | exact inter_comm_match hRL_RR
  · simp only [nvbTreeOfBools, ↓reduceIte, Bool.false_eq_true, mem_nvbLeaves_node,
      mem_nvbLeaves_leaf] at h₁ h₂
    change (U₁ = nvLL ∨ U₁ = nvLR) ∨ U₁ = nvR1 at h₁
    change (U₂ = nvLL ∨ U₂ = nvLR) ∨ U₂ = nvR1 at h₂
    rcases h₁ with (rfl | rfl) | rfl <;> rcases h₂ with (rfl | rfl) | rfl <;>
      first
      | exact refl_match _
      | exact hLL_LR | exact inter_comm_match hLL_LR
      | exact hLR_L hLL hR1 m00_LL m00_R1 m11_LL m11_R1
      | exact inter_comm_match (hLR_L hLL hR1 m00_LL m00_R1 m11_LL m11_R1)
      | exact hPt11 hLR hR1 m11_LR m11_R1
      | exact inter_comm_match (hPt11 hLR hR1 m11_LR m11_R1)
  · simp only [nvbTreeOfBools, ↓reduceIte, mem_nvbLeaves_node, mem_nvbLeaves_leaf] at h₁ h₂
    change (U₁ = nvLL ∨ U₁ = nvLR) ∨ (U₁ = nvRL ∨ U₁ = nvRR) at h₁
    change (U₂ = nvLL ∨ U₂ = nvLR) ∨ (U₂ = nvRL ∨ U₂ = nvRR) at h₂
    rcases h₁ with (rfl | rfl) | (rfl | rfl) <;> rcases h₂ with (rfl | rfl) | (rfl | rfl) <;>
      first
      | exact refl_match _
      | exact hLL_LR | exact inter_comm_match hLL_LR
      | exact hRL_RR | exact inter_comm_match hRL_RR
      | exact hPt11R hLL hRL m11_LL m11_RL
      | exact inter_comm_match (hPt11R hLL hRL m11_LL m11_RL)
      | exact hLR_L hLL hRR m00_LL m00_RR m11_LL m11_RR
      | exact inter_comm_match (hLR_L hLL hRR m00_LL m00_RR m11_LL m11_RR)
      | exact hPt11 hLR hRL' m11_LR m11_RL
      | exact inter_comm_match (hPt11 hLR hRL' m11_LR m11_RL)
      | exact hPt11 hLR hRR m11_LR m11_RR
      | exact inter_comm_match (hPt11 hLR hRR m11_LR m11_RR)

theorem nvbLeaves_vertexMatching_self (T : Affine.Triangle ℝ Euc2) {bRef bLeft bRight : Bool}
    (hv : NVBValidBools bRef bLeft bRight) {U₁ U₂ : Affine.Triangle ℝ Euc2}
    (h₁ : U₁ ∈ nvbLeaves T (nvbTreeOfBools bRef bLeft bRight))
    (h₂ : U₂ ∈ nvbLeaves T (nvbTreeOfBools bRef bLeft bRight)) :
    U₁.closedInterior ∩ U₂.closedInterior ⊆
      convexHull ℝ ((triVertices U₁ ∩ triVertices U₂ : Finset Euc2) : Set Euc2) := by
  have h₁' := h₁; have h₂' := h₂
  rw [← map_nvRefTri_nvChart T, mem_nvbLeaves_map_iff] at h₁' h₂'
  obtain ⟨V₁, hV₁, rfl⟩ := h₁'
  obtain ⟨V₂, hV₂, rfl⟩ := h₂'
  have hmatch := nvRefTri_internal_matching hv hV₁ hV₂
  rw [V₁.closedInterior_map (f := (nvChart T).toAffineMap) (nvChart T).injective,
    V₂.closedInterior_map (f := (nvChart T).toAffineMap) (nvChart T).injective]
  simp only [AffineEquiv.coe_toAffineMap]
  rw [← Set.image_inter (nvChart T).injective, image_inter_triVertices]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hmatch hx
  have himg := AffineMap.image_convexHull (nvChart T).toAffineMap
    ((triVertices V₁ ∩ triVertices V₂ : Finset Euc2) : Set Euc2)
  rw [AffineEquiv.coe_toAffineMap] at himg
  rw [← himg]
  exact Set.mem_image_of_mem _ hx'

theorem nvbLeft_def (T : Affine.Triangle ℝ Euc2) :
    nvbLeft T =
      ⟨![T.points 2, T.points 0, midpoint ℝ (T.points 0) (T.points 1)],
        affineIndependent_nvbLeft T⟩ := rfl

theorem nvbRight_def (T : Affine.Triangle ℝ Euc2) :
    nvbRight T =
      ⟨![T.points 1, T.points 2, midpoint ℝ (T.points 0) (T.points 1)],
        affineIndependent_nvbRight T⟩ := rfl

theorem nvL1_def : nvL1 = nvbLeft nvRefTri := rfl
theorem nvR1_def : nvR1 = nvbRight nvRefTri := rfl
theorem nvLL_def : nvLL = nvbLeft nvL1 := rfl
theorem nvLR_def : nvLR = nvbRight nvL1 := rfl
theorem nvRL_def : nvRL = nvbLeft nvR1 := rfl
theorem nvRR_def : nvRR = nvbRight nvR1 := rfl

theorem refEdge_def (T : Affine.Triangle ℝ Euc2) :
    refEdge T = (by classical exact {T.points 0, T.points 1}) := rfl

theorem leftEdge_def (T : Affine.Triangle ℝ Euc2) :
    leftEdge T = (by classical exact {T.points 2, T.points 0}) := rfl

theorem rightEdge_def (T : Affine.Triangle ℝ Euc2) :
    rightEdge T = (by classical exact {T.points 1, T.points 2}) := rfl

theorem facetEdge_def (T : Affine.Triangle ℝ Euc2) (k : Fin 3) :
    facetEdge T k = (by classical exact {(facetVerts T k).1, (facetVerts T k).2}) := rfl

@[simp]
theorem facetVerts_zero (T : Affine.Triangle ℝ Euc2) :
    facetVerts T 0 = (T.points 1, T.points 2) := rfl

@[simp]
theorem facetVerts_one (T : Affine.Triangle ℝ Euc2) :
    facetVerts T 1 = (T.points 0, T.points 2) := rfl

@[simp]
theorem facetVerts_two (T : Affine.Triangle ℝ Euc2) :
    facetVerts T 2 = (T.points 0, T.points 1) := rfl

theorem nvbTreeOfBools_def (bRef bLeft bRight : Bool) :
    nvbTreeOfBools bRef bLeft bRight =
      if bRef then
        .node (if bLeft then .node .leaf .leaf else .leaf)
              (if bRight then .node .leaf .leaf else .leaf)
      else .leaf := rfl

theorem nvbValidBools_iff (bRef bLeft bRight : Bool) :
    NVBValidBools bRef bLeft bRight ↔ ((bLeft = true ∨ bRight = true) → bRef = true) := Iff.rfl

@[simp]
theorem nvbTreeOfBools_false (bLeft bRight : Bool) :
    nvbTreeOfBools false bLeft bRight = .leaf := rfl

theorem nvbTreeOfBools_true (bLeft bRight : Bool) :
    nvbTreeOfBools true bLeft bRight =
      .node (if bLeft then .node .leaf .leaf else .leaf)
            (if bRight then .node .leaf .leaf else .leaf) := rfl

theorem mem_nvbLeaves_nvbTreeOfBools_false (T U : Affine.Triangle ℝ Euc2)
    (bLeft bRight : Bool) :
    U ∈ nvbLeaves T (nvbTreeOfBools false bLeft bRight) ↔ U = T := by
  simp [nvbTreeOfBools_false]

theorem mem_nvbLeaves_nvbTreeOfBools_tff (T U : Affine.Triangle ℝ Euc2) :
    U ∈ nvbLeaves T (nvbTreeOfBools true false false) ↔ U = nvbLeft T ∨ U = nvbRight T := by
  simp [nvbTreeOfBools_true]

theorem mem_nvbLeaves_nvbTreeOfBools_tft (T U : Affine.Triangle ℝ Euc2) :
    U ∈ nvbLeaves T (nvbTreeOfBools true false true) ↔
      U = nvbLeft T ∨ U = nvbLeft (nvbRight T) ∨ U = nvbRight (nvbRight T) := by
  simp [nvbTreeOfBools_true]

theorem mem_nvbLeaves_nvbTreeOfBools_ttf (T U : Affine.Triangle ℝ Euc2) :
    U ∈ nvbLeaves T (nvbTreeOfBools true true false) ↔
      (U = nvbLeft (nvbLeft T) ∨ U = nvbRight (nvbLeft T)) ∨ U = nvbRight T := by
  simp [nvbTreeOfBools_true]

theorem mem_nvbLeaves_nvbTreeOfBools_ttt (T U : Affine.Triangle ℝ Euc2) :
    U ∈ nvbLeaves T (nvbTreeOfBools true true true) ↔
      (U = nvbLeft (nvbLeft T) ∨ U = nvbRight (nvbLeft T)) ∨
        (U = nvbLeft (nvbRight T) ∨ U = nvbRight (nvbRight T)) := by
  simp [nvbTreeOfBools_true]

theorem mem_nvbLeaves_nvRefTri_tff (U : Affine.Triangle ℝ Euc2) :
    U ∈ nvbLeaves nvRefTri (nvbTreeOfBools true false false) ↔ U = nvL1 ∨ U = nvR1 :=
  mem_nvbLeaves_nvbTreeOfBools_tff nvRefTri U

theorem mem_nvbLeaves_nvRefTri_tft (U : Affine.Triangle ℝ Euc2) :
    U ∈ nvbLeaves nvRefTri (nvbTreeOfBools true false true) ↔
      U = nvL1 ∨ U = nvRL ∨ U = nvRR :=
  mem_nvbLeaves_nvbTreeOfBools_tft nvRefTri U

theorem mem_nvbLeaves_nvRefTri_ttf (U : Affine.Triangle ℝ Euc2) :
    U ∈ nvbLeaves nvRefTri (nvbTreeOfBools true true false) ↔
      (U = nvLL ∨ U = nvLR) ∨ U = nvR1 :=
  mem_nvbLeaves_nvbTreeOfBools_ttf nvRefTri U

theorem mem_nvbLeaves_nvRefTri_ttt (U : Affine.Triangle ℝ Euc2) :
    U ∈ nvbLeaves nvRefTri (nvbTreeOfBools true true true) ↔
      (U = nvLL ∨ U = nvLR) ∨ (U = nvRL ∨ U = nvRR) :=
  mem_nvbLeaves_nvbTreeOfBools_ttt nvRefTri U

theorem triVertices_map_set (T : Affine.Triangle ℝ Euc2) (Φ : Euc2 ≃ᵃ[ℝ] Euc2) :
    (triVertices (T.map Φ.toAffineMap Φ.injective) : Set Euc2) =
      Φ '' (triVertices T : Set Euc2) :=
  triVertices_map T Φ

theorem image_affine_param_eq (Φ : Euc2 ≃ᵃ[ℝ] Euc2) (a b : Euc2) (S : Set ℝ) :
    (fun θ ↦ (1 - θ) • Φ a + θ • Φ b) '' S =
      Φ '' ((fun θ ↦ (1 - θ) • a + θ • b) '' S) :=
  image_affine_param Φ a b S

end NVBRefinement

end Papers.arxiv_2406_05028

end
