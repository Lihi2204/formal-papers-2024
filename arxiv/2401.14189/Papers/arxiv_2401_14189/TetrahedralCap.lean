module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Form Convex Hull to
   Concavity: Surface Contraction Around a Point Set", arXiv:2401.14189v1,
   https://arxiv.org/abs/2401.14189v1. Original paper copyright (c) 2024 Netzer Moriya, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2401_14189.Defs
public import Papers.arxiv_2401_14189.Methodology

import PaperLib.Geometry.Convex.PolytopeTriangulation.Boundary
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Convex.Join

/-!
# 1-to-3 Tetrahedral Facet Replacement, 2-Manifold Edge Links, and Figure 2 Geometry

Formalization of Section 5 tetrahedral 1-to-3 facet replacement, 2-manifold edge-link consistency,
convex-hull boundary indentation, unconditional ridge-extension proximity minimization, and TikZ
Figure 2 of Netzer Moriya (`arXiv:2401.14189v1`,
`CC11.tex:422-430, 442-465, 525-591`).

## Main declarations

- **Section 1 (`CC11.tex:422-430, 446-465`)**: `replaceTriFacet`, `card_replaceTriFacet_eq_add_two`,
  `tetraBoundaryTriangles`, `card_tetraBoundaryTriangles_containing_edge`,
  `card_replaceTriFacet_containing_edge`, `facetHulls`, `tentFacets`, `tent_inter_eq_segment`,
  `card_tentFacets`, `isNonCrossingFacetFamily_tentFacets`,
  `isNonCrossingFacetFamily_replaceTriFacet`, `frontier_inter_tetrahedron_subset_base`,
  `firstStep_hull_replaceTriFacet_nonCrossing`, `admissibleRidgeExtensions_two_nonempty_of_hull`,
  `exists_min_hull_ridgeExtension_proximityIntegral`.
- **Section 2 (`CC11.tex:525-591`)**: `fig2A`, `fig2B`, `fig2C`, `fig2P`, `fig2_coords_def`,
  `ruled_segment_subset_convexHull_triple`, `fig2_tetrahedron_valid`.

## Source correspondence & errata

`CC11.tex` (`arXiv:2401.14189v1`), Section 5 & Figure 2. In
`CC11.tex:448, 456`, `∂F_i ∪ ∂F_new` is repaired to `intrinsicFrontier` intersection
(`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2401_14189

open Set Finset Filter Metric MeasureTheory
open scoped Pointwise Topology ENNReal

/-! ### 1. 1-to-3 tetrahedral replacement, 2-manifold edge links, and CH indentation -/

section TetrahedralReplacement

/-- Replace `{A, B, C}` in `ℱ` with `{A, B, P}`, `{B, C, P}`, `{C, A, P}` (`CC11.tex:423-425`). -/
noncomputable def replaceTriFacet {E : Type*} (ℱ : Finset (Finset E)) (A B C P : E) :
    Finset (Finset E) := by
  classical exact insert {A, B, P} (insert {B, C, P} (insert {C, A, P} (ℱ.erase {A, B, C})))

/-- Definitional unfolding of `replaceTriFacet` under `[DecidableEq E]`. -/
theorem replaceTriFacet_def {E : Type*} [DecidableEq E] (ℱ : Finset (Finset E)) (A B C P : E) :
    replaceTriFacet ℱ A B C P =
      insert {A, B, P} (insert {B, C, P} (insert {C, A, P} (ℱ.erase {A, B, C}))) := by
  classical simp only [replaceTriFacet]; convert rfl

/-- Set-level membership characterization for `replaceTriFacet` (independent of `DecidableEq`). -/
@[simp, grind =]
theorem mem_replaceTriFacet_iff {E : Type*} (ℱ : Finset (Finset E)) (A B C P : E) (F : Finset E) :
    F ∈ replaceTriFacet ℱ A B C P ↔
      (F : Set E) = {A, B, P} ∨ (F : Set E) = {B, C, P} ∨ (F : Set E) = {C, A, P} ∨
        (F ∈ ℱ ∧ (F : Set E) ≠ {A, B, C}) := by
  classical
  simp only [replaceTriFacet_def, Finset.mem_insert, Finset.mem_erase, ne_eq, ← Finset.coe_inj,
    Finset.coe_insert, Finset.coe_singleton]; tauto

/-- `Finset` membership characterization for `replaceTriFacet` under `[DecidableEq E]`. -/
theorem mem_replaceTriFacet_iff_of_decidable {E : Type*} [DecidableEq E]
    (ℱ : Finset (Finset E)) (A B C P : E) (F : Finset E) :
    F ∈ replaceTriFacet ℱ A B C P ↔
      F = {A, B, P} ∨ F = {B, C, P} ∨ F = {C, A, P} ∨ (F ∈ ℱ ∧ F ≠ {A, B, C}) := by
  rw [replaceTriFacet_def]; simp only [Finset.mem_insert, Finset.mem_erase]; tauto

/-- Replacing one facet by three adds at most three facets to `ℱ`. -/
theorem card_replaceTriFacet_le {E : Type*} (ℱ : Finset (Finset E)) (A B C P : E) :
    (replaceTriFacet ℱ A B C P).card ≤ ℱ.card + 3 := by
  classical
  rw [replaceTriFacet_def]
  exact (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
    <| Nat.add_le_add_right ((Finset.card_insert_le _ _).trans <|
      Nat.add_le_add_right Finset.card_erase_le 1) 1) 1

/-- Cyclic permutation of `A, B, C` leaves `replaceTriFacet` unchanged. -/
theorem replaceTriFacet_rotate {E : Type*} (ℱ : Finset (Finset E)) (A B C P : E) :
    replaceTriFacet ℱ B C A P = replaceTriFacet ℱ A B C P := by
  ext F; simp only [mem_replaceTriFacet_iff]
  rw [show ({B, C, A} : Set E) = {A, B, C} by ext; simp; tauto]; tauto

/-- The integrated point `P` lies on the union of convex hulls of `replaceTriFacet ℱ A B C P`. -/
theorem mem_convexHull_union_replaceTriFacet {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℱ : Finset (Finset E)) (A B C P : E) :
    P ∈ ⋃ F ∈ replaceTriFacet ℱ A B C P, convexHull ℝ (F : Set E) := by
  refine Set.mem_iUnion₂.mpr ?_
  classical exact ⟨{A, B, P}, by simp, subset_convexHull ℝ _ (by simp)⟩

/-- Equivalences commute with `replaceTriFacet`. -/
theorem replaceTriFacet_map {E F : Type*} (e : E ≃ F) (ℱ : Finset (Finset E)) (A B C P : E) :
    (replaceTriFacet ℱ A B C P).map (Finset.mapEmbedding e.toEmbedding).toEmbedding =
      replaceTriFacet (ℱ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding)
        (e A) (e B) (e C) (e P) := by
  ext T; simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
    mem_replaceTriFacet_iff]
  refine ⟨fun ⟨S, hS, hST⟩ ↦ ?_, fun hT ↦ ?_⟩
  · subst hST; rcases hS with h | h | h | ⟨hSmem, hSne⟩
    · exact Or.inl (by rw [Finset.coe_map, Equiv.coe_toEmbedding, h]; ext; simp)
    · exact Or.inr (Or.inl (by rw [Finset.coe_map, Equiv.coe_toEmbedding, h]; ext; simp))
    · exact Or.inr (Or.inr (Or.inl (by rw [Finset.coe_map, Equiv.coe_toEmbedding, h]; ext; simp)))
    · refine Or.inr (Or.inr (Or.inr ⟨⟨S, hSmem, rfl⟩, fun heq ↦ hSne ?_⟩))
      rw [Finset.coe_map, Equiv.coe_toEmbedding] at heq
      ext x; simpa using congrArg (fun s : Set F ↦ e x ∈ s) heq
  · let S := T.map e.symm.toEmbedding
    have hST : S.map e.toEmbedding = T := by ext y; simp [S]
    have hScoe : (S : Set E) = e.symm '' (T : Set F) := by ext; simp [S]
    refine ⟨S, ?_, hST⟩; rw [hScoe]
    rcases hT with h | h | h | ⟨⟨U, hU, hUT⟩, hTne⟩
    · exact Or.inl (by rw [h]; ext; simp [eq_comm])
    · exact Or.inr (Or.inl (by rw [h]; ext; simp [eq_comm]))
    · exact Or.inr (Or.inr (Or.inl (by rw [h]; ext; simp [eq_comm])))
    · refine Or.inr (Or.inr (Or.inr ⟨?_, fun hSne ↦ hTne ?_⟩))
      · convert hU; ext x; simpa [S] using (congrArg (fun K : Finset F ↦ e x ∈ K) hUT).symm
      · rw [← hScoe] at hSne; rw [← hST, Finset.coe_map, Equiv.coe_toEmbedding, hSne]; ext; simp

/-- When `{A, B, C} ∈ ℱ` (`A, B, C` distinct) and `P` is outside `ℱ`, replacement adds `2`. -/
theorem card_replaceTriFacet_eq_add_two {E : Type*} {ℱ : Finset (Finset E)} {A B C P : E}
    (hABC : ∃ V₀ ∈ ℱ, (V₀ : Set E) = {A, B, C})
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hP : P ∉ ⋃ V ∈ ℱ, (V : Set E)) :
    (replaceTriFacet ℱ A B C P).card = ℱ.card + 2 := by
  classical
  obtain ⟨V₀, hV₀mem, hV₀eq⟩ := hABC
  have hV₀ : V₀ = {A, B, C} := Finset.coe_inj.mp (by simpa using hV₀eq); subst hV₀
  have hPA : P ≠ A := fun h ↦ hP (Set.mem_iUnion₂.mpr ⟨{A, B, C}, hV₀mem, by simp [h]⟩)
  have hPB : P ≠ B := fun h ↦ hP (Set.mem_iUnion₂.mpr ⟨{A, B, C}, hV₀mem, by simp [h]⟩)
  have hnot_er (T : Finset E) (hPT : P ∈ T) : T ∉ ℱ.erase {A, B, C} := fun hmem ↦
    hP (Set.mem_iUnion₂.mpr ⟨T, Finset.mem_of_mem_erase hmem, hPT⟩)
  have h12 : ({A, B, P} : Finset E) ≠ {B, C, P} := fun h ↦ by
    have hA : A ∈ ({B, C, P} : Finset E) := h ▸ (by simp); simp [hAB, hAC, hPA.symm] at hA
  have h13 : ({A, B, P} : Finset E) ≠ {C, A, P} := fun h ↦ by
    have hB : B ∈ ({C, A, P} : Finset E) := h ▸ (by simp); simp [hAB.symm, hBC, hPB.symm] at hB
  have h23 : ({B, C, P} : Finset E) ≠ {C, A, P} := fun h ↦ by
    have hB : B ∈ ({C, A, P} : Finset E) := h ▸ (by simp); simp [hAB.symm, hBC, hPB.symm] at hB
  rw [replaceTriFacet_def,
    Finset.card_insert_of_notMem (by simp [h12, h13, hnot_er {A, B, P} (by simp)]),
    Finset.card_insert_of_notMem (by simp [h23, hnot_er {B, C, P} (by simp)]),
    Finset.card_insert_of_notMem (hnot_er {C, A, P} (by simp))]
  have her := Finset.card_erase_add_one hV₀mem; omega

/-- The four triangular boundary vertex sets `{{A, B, C}, {A, B, P}, {B, C, P}, {C, A, P}}` of the
tetrahedron `ABCP` (`CC11.tex:460-461, 526-527`). -/
noncomputable def tetraBoundaryTriangles {E : Type*} (A B C P : E) : Finset (Finset E) := by
  classical exact {{A, B, C}, {A, B, P}, {B, C, P}, {C, A, P}}

/-- Definitional unfolding of `tetraBoundaryTriangles` under `[DecidableEq E]`. -/
theorem tetraBoundaryTriangles_def {E : Type*} [DecidableEq E] (A B C P : E) :
    tetraBoundaryTriangles A B C P = {{A, B, C}, {A, B, P}, {B, C, P}, {C, A, P}} := by
  classical simp only [tetraBoundaryTriangles]; convert rfl

/-- Set-level membership characterization for `tetraBoundaryTriangles`. -/
@[simp, grind =]
theorem mem_tetraBoundaryTriangles_iff {E : Type*} {A B C P : E} {F : Finset E} :
    F ∈ tetraBoundaryTriangles A B C P ↔
      (F : Set E) = {A, B, C} ∨ (F : Set E) = {A, B, P} ∨
        (F : Set E) = {B, C, P} ∨ (F : Set E) = {C, A, P} := by
  classical
  simp only [tetraBoundaryTriangles_def, Finset.mem_insert, Finset.mem_singleton, ← Finset.coe_inj,
    Finset.coe_insert, Finset.coe_singleton]

private lemma fin4_tetra_edge_link :
    ∀ I : Finset (Fin 4), I.card = 2 →
      (({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {1, 2, 3}, {2, 0, 3}} :
          Finset (Finset (Fin 4))).filter (fun J ↦ I ⊆ J)).card = 2 := by
  decide

/-- **2-manifold edge-link consistency** (`CC11.tex:460-461`): for any four pairwise distinct
vertices `A, B, C, P`, every 2-vertex edge `e ⊆ {A, B, C, P}` is shared by **exactly `2`**
triangular facets of `tetraBoundaryTriangles A B C P` (zero boundary or non-manifold edges). -/
theorem card_tetraBoundaryTriangles_containing_edge {E : Type*} [DecidableEq E] {A B C P : E}
    (hinj : Function.Injective ![A, B, C, P]) {e : Finset E}
    (he_sub : e ⊆ {A, B, C, P}) (he_card : e.card = 2) :
    ((tetraBoundaryTriangles A B C P).filter (fun F ↦ e ⊆ F)).card = 2 := by
  let emb : Fin 4 ↪ E := ⟨![A, B, C, P], hinj⟩
  let I : Finset (Fin 4) := Finset.univ.filter (fun i ↦ emb i ∈ e)
  have hIe : I.map emb = e := by
    ext x; simp only [I, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ?_⟩
    have hx4 := he_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
    rcases hx4 with rfl | rfl | rfl | rfl
    exacts [⟨0, hx, rfl⟩, ⟨1, hx, rfl⟩, ⟨2, hx, rfl⟩, ⟨3, hx, rfl⟩]
  let K4 : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}, {1, 2, 3}, {2, 0, 3}}
  have hmap_tetra : K4.map (Finset.mapEmbedding emb).toEmbedding =
      tetraBoundaryTriangles A B C P := by
    ext F; simp only [K4, tetraBoundaryTriangles_def, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨J, hJ, hJF⟩ ↦ ?_, fun hF ↦ ?_⟩
    · rcases hJ with rfl | rfl | rfl | rfl <;> subst hJF
      exacts [Or.inl (by ext; simp [emb]), Or.inr (Or.inl (by ext; simp [emb])),
        Or.inr (Or.inr (Or.inl (by ext; simp [emb]))),
        Or.inr (Or.inr (Or.inr (by ext; simp [emb])))]
    · rcases hF with rfl | rfl | rfl | rfl
      exacts [⟨{0, 1, 2}, Or.inl rfl, by ext; simp [emb]⟩,
        ⟨{0, 1, 3}, Or.inr (Or.inl rfl), by ext; simp [emb]⟩,
        ⟨{1, 2, 3}, Or.inr (Or.inr (Or.inl rfl)), by ext; simp [emb]⟩,
        ⟨{2, 0, 3}, Or.inr (Or.inr (Or.inr rfl)), by ext; simp [emb]⟩]
  rw [← hmap_tetra, Finset.filter_map, Finset.card_map,
    Finset.filter_congr fun J _ ↦ by dsimp; rw [← hIe, Finset.map_subset_map]]
  exact fin4_tetra_edge_link I (by simpa [← hIe] using he_card)

/-- **Mesh-level 2-manifold edge-link preservation** (`CC11.tex:459-462`): if `ℱ` is a 3-uniform
triangle family (`∀ V ∈ ℱ, V.card = 3`) in which every 2-element edge `e ⊆ V ∈ ℱ` belongs to
**exactly `2`** triangles of `ℱ`, `{A, B, C} ∈ ℱ`, and `P ∉ ⋃ V ∈ ℱ, (V : Set E)`, then
`replaceTriFacet ℱ A B C P` is 3-uniform and every 2-element edge `e` of any triangle in
`replaceTriFacet ℱ A B C P` belongs to **exactly `2`** triangles of `replaceTriFacet ℱ A B C P`. -/
theorem card_replaceTriFacet_containing_edge {E : Type*} [DecidableEq E]
    {ℱ : Finset (Finset E)} (h3 : ∀ V ∈ ℱ, V.card = 3)
    (hlink : ∀ V ∈ ℱ, ∀ e ⊆ V, e.card = 2 → (ℱ.filter (fun F ↦ e ⊆ F)).card = 2)
    {A B C P : E} (hABC : {A, B, C} ∈ ℱ) (hP : P ∉ ⋃ V ∈ ℱ, (V : Set E)) :
    (∀ V ∈ replaceTriFacet ℱ A B C P, V.card = 3) ∧
      ∀ V ∈ replaceTriFacet ℱ A B C P, ∀ e ⊆ V, e.card = 2 →
        ((replaceTriFacet ℱ A B C P).filter (fun F ↦ e ⊆ F)).card = 2 := by
  have hc3 : ({A, B, C} : Finset E).card = 3 := h3 {A, B, C} hABC
  have hA_not : A ∉ ({B, C} : Finset E) := fun h ↦ by
    have h1 := Finset.card_insert_of_mem h; have h2 := Finset.card_le_two (a := B) (b := C); omega
  have hAB : A ≠ B := fun h ↦ hA_not (by simp [h])
  have hAC : A ≠ C := fun h ↦ hA_not (by simp [h])
  have hBC : B ≠ C := fun h ↦ by subst h; simp [hAB] at hc3
  have hPn (W : Finset E) (hW : W ∈ ℱ) : P ∉ W := fun hPW ↦ hP (Set.mem_iUnion₂.mpr ⟨W, hW, hPW⟩)
  have hPA : P ≠ A := fun h ↦ hPn {A, B, C} hABC (by simp [h])
  have hPB : P ≠ B := fun h ↦ hPn {A, B, C} hABC (by simp [h])
  have hPC : P ≠ C := fun h ↦ hPn {A, B, C} hABC (by simp [h])
  have hinj : Function.Injective ![A, B, C, P] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [hAB, hAB.symm, hAC, hAC.symm, hBC, hBC.symm, hPA, hPA.symm, hPB, hPB.symm, hPC,
        hPC.symm] at hij ⊢
  let 𝒯₁ := (tetraBoundaryTriangles A B C P).erase {A, B, C}
  let 𝒯₂ := ℱ.erase {A, B, C}
  have h𝒯₁ : 𝒯₁ = {{A, B, P}, {B, C, P}, {C, A, P}} := by
    ext F; simp only [𝒯₁, tetraBoundaryTriangles_def, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun h ↦ ⟨fun heq ↦ ?_, Or.inr h⟩⟩
    rcases h with rfl | rfl | rfl <;> exact hPn {A, B, C} hABC (heq ▸ by simp)
  have hrep_eq : replaceTriFacet ℱ A B C P = 𝒯₁ ∪ 𝒯₂ := by
    ext F; simp [replaceTriFacet_def, h𝒯₁, 𝒯₂]
  have hdisj : Disjoint 𝒯₁ 𝒯₂ := Finset.disjoint_left.mpr fun F hF₁ hF₂ ↦ by
    rw [h𝒯₁] at hF₁; simp only [Finset.mem_insert, Finset.mem_singleton] at hF₁
    rcases hF₁ with rfl | rfl | rfl <;> exact hPn _ (Finset.mem_of_mem_erase hF₂) (by simp)
  refine ⟨fun V hV ↦ ?_, fun V hV e heV he_card ↦ ?_⟩
  · rcases Finset.mem_union.mp (hrep_eq ▸ hV) with hV₁ | hV₂
    · rw [h𝒯₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hV₁
      rcases hV₁ with rfl | rfl | rfl
      · rw [Finset.card_insert_of_notMem (by simp [hAB, hPA.symm]), Finset.card_pair hPB.symm]
      · rw [Finset.card_insert_of_notMem (by simp [hBC, hPB.symm]), Finset.card_pair hPC.symm]
      · rw [Finset.card_insert_of_notMem (by simp [hAC.symm, hPC.symm]), Finset.card_pair hPA.symm]
    · exact h3 V (Finset.mem_of_mem_erase hV₂)
  · rw [hrep_eq, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have h₁_er : 𝒯₁.filter (fun F ↦ e ⊆ F) =
        ((tetraBoundaryTriangles A B C P).filter (fun F ↦ e ⊆ F)).erase {A, B, C} :=
      Finset.filter_erase _ _ _
    have h₂_er : 𝒯₂.filter (fun F ↦ e ⊆ F) = (ℱ.filter (fun F ↦ e ⊆ F)).erase {A, B, C} :=
      Finset.filter_erase _ _ _
    by_cases he3 : e ⊆ {A, B, C}
    · have hc_tet := card_tetraBoundaryTriangles_containing_edge hinj
        (he3.trans (by intro x; simp; tauto)) he_card
      have hc_ℱ := hlink {A, B, C} hABC e he3 he_card
      have h1 : (𝒯₁.filter (fun F ↦ e ⊆ F)).card + 1 = 2 := by
        rw [h₁_er, ← hc_tet]
        exact Finset.card_erase_add_one
          (Finset.mem_filter.mpr ⟨by simp [tetraBoundaryTriangles_def], he3⟩)
      have h2 : (𝒯₂.filter (fun F ↦ e ⊆ F)).card + 1 = 2 := by
        rw [h₂_er, ← hc_ℱ]; exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hABC, he3⟩)
      omega
    · by_cases hPe : P ∈ e
      · have hV₁ : V ∈ 𝒯₁ := (Finset.mem_union.mp (hrep_eq ▸ hV)).resolve_right fun hV₂ ↦
          hPn V (Finset.mem_of_mem_erase hV₂) (heV hPe)
        have he4 : e ⊆ {A, B, C, P} := heV.trans fun x hx ↦ by
          rw [h𝒯₁] at hV₁; simp only [Finset.mem_insert, Finset.mem_singleton] at hV₁ ⊢
          rcases hV₁ with rfl | rfl | rfl <;> simp at hx <;> tauto
        have h1 : (𝒯₁.filter (fun F ↦ e ⊆ F)).card = 2 := by
          rw [h₁_er, Finset.erase_eq_of_notMem (by simp [he3])]
          exact card_tetraBoundaryTriangles_containing_edge hinj he4 he_card
        have h2 : 𝒯₂.filter (fun F ↦ e ⊆ F) = ∅ := Finset.filter_eq_empty_iff.mpr fun F hF heF ↦
          hPn F (Finset.mem_of_mem_erase hF) (heF hPe)
        rw [h1, h2, Finset.card_empty]
      · have h1 : 𝒯₁.filter (fun F ↦ e ⊆ F) = ∅ := Finset.filter_eq_empty_iff.mpr fun F hF heF ↦
          he3 fun x hx ↦ by
            have hxF := heF hx; rw [h𝒯₁] at hF; have hxP : x ≠ P := fun h ↦ hPe (h ▸ hx)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hF ⊢
            rcases hF with rfl | rfl | rfl <;> simp [hxP] at hxF <;> tauto
        have hV₂ : V ∈ 𝒯₂ := (Finset.mem_union.mp (hrep_eq ▸ hV)).resolve_left fun hV₁ ↦
          Finset.eq_empty_iff_forall_notMem.mp h1 V (Finset.mem_filter.mpr ⟨hV₁, heV⟩)
        have h2 : (𝒯₂.filter (fun F ↦ e ⊆ F)).card = 2 := by
          rw [h₂_er, Finset.erase_eq_of_notMem (by simp [he3])]
          exact hlink V (Finset.mem_of_mem_erase hV₂) e heV he_card
        rw [h1, Finset.card_empty, zero_add, h2]

/-- Map a finite family of vertex `Finset`s to the finite family of their `ℝ`-convex hulls. -/
noncomputable def facetHulls {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℱ : Finset (Finset E)) : Finset (Set E) := by
  classical exact Finset.image (fun V : Finset E ↦ convexHull ℝ (V : Set E)) ℱ

/-- Definitional unfolding of `facetHulls` under `[DecidableEq (Set E)]`. -/
theorem facetHulls_def {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq (Set E)]
    (ℱ : Finset (Finset E)) :
    facetHulls ℱ = Finset.image (fun V : Finset E ↦ convexHull ℝ (V : Set E)) ℱ := by
  classical simp only [facetHulls]; convert rfl

/-- Membership characterization for `facetHulls`. -/
@[simp, grind =]
theorem mem_facetHulls_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ℱ : Finset (Finset E)} {F : Set E} :
    F ∈ facetHulls ℱ ↔ ∃ V ∈ ℱ, convexHull ℝ (V : Set E) = F := by
  classical simp [facetHulls_def]

/-- The 3-facet tetrahedral tent over base `{A, B, C}` with apex `P`
(`CC11.tex:423-425, 526-527`). -/
noncomputable def tentFacets {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B C P : E) : Finset (Set E) := by
  classical
  exact {convexHull ℝ ({A, B, P} : Set E), convexHull ℝ ({B, C, P} : Set E),
    convexHull ℝ ({C, A, P} : Set E)}

/-- Membership characterization for `tentFacets`. -/
@[simp, grind =]
theorem mem_tentFacets_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {A B C P : E} {F : Set E} :
    F ∈ tentFacets A B C P ↔
      F = convexHull ℝ ({A, B, P} : Set E) ∨ F = convexHull ℝ ({B, C, P} : Set E) ∨
        F = convexHull ℝ ({C, A, P} : Set E) := by
  classical simp [tentFacets]

/-- `tentFacets A B C P` equals `facetHulls (replaceTriFacet {{A, B, C}} A B C P)`. -/
theorem tentFacets_eq_facetHulls_replaceTriFacet {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B C P : E) :
    tentFacets A B C P =
      facetHulls (replaceTriFacet (by classical exact {{A, B, C}}) A B C P) := by
  classical
  ext F
  simp only [mem_tentFacets_iff, mem_facetHulls_iff, mem_replaceTriFacet_iff, Finset.mem_singleton,
    ← Finset.coe_inj, Finset.coe_insert, Finset.coe_singleton, and_not_self, or_false]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | rfl | rfl
    exacts [⟨{A, B, P}, Or.inl (by simp), by simp⟩,
      ⟨{B, C, P}, Or.inr (Or.inl (by simp)), by simp⟩,
      ⟨{C, A, P}, Or.inr (Or.inr (by simp)), by simp⟩]
  · rcases h with ⟨V, hV | hV | hV, rfl⟩
    exacts [Or.inl (by rw [hV]), Or.inr (Or.inl (by rw [hV])), Or.inr (Or.inr (by rw [hV]))]

private lemma pairwise_ne_tetra {E : Type*} {A B C P : E}
    (hinj : Function.Injective ![A, B, C, P]) :
    A ≠ B ∧ A ≠ C ∧ A ≠ P ∧ B ≠ C ∧ B ≠ P ∧ C ≠ P := by
  have mk {i j : Fin 4} (hij : i ≠ j) : ![A, B, C, P] i ≠ ![A, B, C, P] j := fun h ↦ hij (hinj h)
  exact ⟨mk (i := 0) (j := 1) (by decide), mk (i := 0) (j := 2) (by decide),
    mk (i := 0) (j := 3) (by decide), mk (i := 1) (j := 2) (by decide),
    mk (i := 1) (j := 3) (by decide), mk (i := 2) (j := 3) (by decide)⟩

private lemma extremePoints_convexHull_eq_of_affineIndependent {E : Type*} [AddCommGroup E]
    [Module ℝ E] {V : Finset E} (hV : AffineIndependent ℝ (Subtype.val : V → E)) :
    (convexHull ℝ (V : Set E)).extremePoints ℝ = (V : Set E) := by
  classical
  refine Subset.antisymm extremePoints_convexHull_subset fun u hu ↦ ?_
  refine ⟨subset_convexHull ℝ (V : Set E) hu, fun x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  obtain ⟨wx, hwx0, hwx1, rfl⟩ := Finset.mem_convexHull'.mp hx
  obtain ⟨wy, hwy0, hwy1, rfl⟩ := Finset.mem_convexHull'.mp hy
  let wu : E → ℝ := fun v ↦ if v = u then 1 else 0
  have hwu1 : ∑ v ∈ V, wu v = 1 := by simp [wu, Finset.mem_coe.mp hu]
  have hwuc : ∑ v ∈ V, wu v • v = u := by simp [wu, Finset.mem_coe.mp hu]
  have hmix1 : ∑ v ∈ V, (a * wx v + b * wy v) = 1 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hwx1, hwy1, mul_one, hab]
  have hmixc : ∑ v ∈ V, (a * wx v + b * wy v) • v = ∑ v ∈ V, wu v • v := by
    rw [hwuc, ← hcomb]; simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have heq := Convex.eq_of_affineIndependent_sum_eq_sum hV (hmix1.trans hwu1.symm) hmixc
  have hwx_zero : ∀ z ∈ V, z ≠ u → wx z = 0 := fun z hz hzu ↦ by
    have hz_eq := heq z hz; simp only [wu, hzu, ↓reduceIte] at hz_eq
    have hm1 := mul_nonneg ha.le (hwx0 z hz); have hm2 := mul_nonneg hb.le (hwy0 z hz)
    exact (mul_eq_zero.mp (by linarith : a * wx z = 0)).resolve_left ha.ne'
  have hwx_eq : ∀ v ∈ V, wx v = wu v := fun v hv ↦ by
    by_cases hvu : v = u
    · subst hvu
      have hsum_er := Finset.add_sum_erase V wx hv
      rw [Finset.sum_eq_zero fun z hz ↦ hwx_zero z (Finset.mem_of_mem_erase hz)
        (Finset.mem_erase.mp hz).1, add_zero, hwx1] at hsum_er
      simp [wu, hsum_er]
    · simp [wu, hvu, hwx_zero v hv hvu]
  exact (Finset.sum_congr rfl fun v hv ↦ by rw [hwx_eq v hv]).trans hwuc

private lemma affineIndependent_tetra_finset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {A B C P : E} (hind : AffineIndependent ℝ ![A, B, C, P]) :
    AffineIndependent ℝ (Subtype.val : ({A, B, C, P} : Finset E) → E) := by
  obtain ⟨hAB, hAC, hAP, hBC, hBP, hCP⟩ := pairwise_ne_tetra hind.injective
  let S : Finset E := {A, B, C, P}
  let f : E → Fin 4 := fun x ↦
    if x = A then 0 else if x = B then 1 else if x = C then 2 else 3
  have hval : ∀ x ∈ S, (![A, B, C, P] : Fin 4 → E) (f x) = x := by
    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx <;> simp [f, hx, hAB.symm, hAC.symm, hAP.symm, hBC.symm,
      hBP.symm, hCP.symm]
  have hfinj : Function.Injective (fun z : S ↦ f z.1) := fun x y hfy ↦
    Subtype.ext (by dsimp at hfy; rw [← hval x.1 x.2, ← hval y.1 y.2, hfy])
  rw [show (Subtype.val : S → E) = ![A, B, C, P] ∘ (fun z : S ↦ f z.1) from
    funext fun z ↦ (hval z.1 z.2).symm]
  exact hind.comp_embedding ⟨fun z : S ↦ f z.1, hfinj⟩

private lemma affineIndependent_sub_tetra {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {A B C P : E} (hind : AffineIndependent ℝ ![A, B, C, P])
    {U : Finset E} (hU : U ⊆ {A, B, C, P}) :
    AffineIndependent ℝ (Subtype.val : U → E) := by
  let emb : U ↪ ({A, B, C, P} : Finset E) :=
    ⟨fun u ↦ ⟨u.1, hU u.2⟩, fun _ _ h ↦ Subtype.ext (by simpa using h)⟩
  exact (affineIndependent_tetra_finset hind).comp_embedding emb

private lemma subset_intrinsicFrontier_of_proper_sub_simplex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V W : Finset E}
    (hV : AffineIndependent ℝ (Subtype.val : V → E)) (hWV : W ⊆ V)
    {v₀ : E} (hv₀V : v₀ ∈ V) (hv₀W : v₀ ∉ W) :
    convexHull ℝ (W : Set E) ⊆ intrinsicFrontier ℝ (convexHull ℝ (V : Set E)) := by
  classical
  intro x hxW
  have hxV : x ∈ convexHull ℝ (V : Set E) := convexHull_mono (Finset.coe_subset.mpr hWV) hxW
  rw [← intrinsicClosure_sdiff_intrinsicInterior]
  refine ⟨subset_intrinsicClosure hxV, fun hxint ↦ hv₀W ?_⟩
  obtain ⟨w, hwpos, hw1, rfl⟩ := (Convex.mem_intrinsicInterior_convexHull_finset_iff hV).mp hxint
  let wE : E → ℝ := fun z ↦ if hz : z ∈ V then w ⟨z, hz⟩ else 0
  have hwE0 : ∀ z ∈ V, 0 ≤ wE z := fun z hz ↦ by simp only [wE, hz, ↓reduceDIte]; exact (hwpos _).le
  have hwE1 : ∑ z ∈ V, wE z = 1 := (Finset.sum_coe_sort V wE).symm.trans (by simpa [wE] using hw1)
  have hwEc : ∑ z ∈ V, wE z • z = ∑ v : V, w v • (v : E) :=
    (Finset.sum_coe_sort V (fun z ↦ wE z • z)).symm.trans (by simp [wE])
  rw [← hwEc] at hxW
  exact (Convex.mem_convexHull_subset_iff_weights hV hWV hwE0 hwE1).mp hxW v₀ hv₀V
    (by simp only [wE, hv₀V, ↓reduceDIte]; exact (hwpos ⟨v₀, hv₀V⟩).ne')

private lemma mem_tentFacets_exists_finset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {A B C P : E} (hind : AffineIndependent ℝ ![A, B, C, P]) {F : Set E}
    (hF : F ∈ tentFacets A B C P) :
    ∃ U : Finset E, U ⊆ {A, B, C, P} ∧ U.card = 3 ∧ P ∈ U ∧ F = convexHull ℝ (U : Set E) := by
  obtain ⟨hAB, hAC, hAP, hBC, hBP, hCP⟩ := pairwise_ne_tetra hind.injective
  rcases mem_tentFacets_iff.mp hF with rfl | rfl | rfl
  · refine ⟨{A, B, P}, by intro z; simp; tauto, ?_, by simp, by simp⟩
    rw [Finset.card_insert_of_notMem (by simp [hAB, hAP]), Finset.card_pair hBP]
  · refine ⟨{B, C, P}, by intro z; simp; tauto, ?_, by simp, by simp⟩
    rw [Finset.card_insert_of_notMem (by simp [hBC, hBP]), Finset.card_pair hCP]
  · refine ⟨{C, A, P}, by intro z; simp; tauto, ?_, by simp, by simp⟩
    rw [Finset.card_insert_of_notMem (by simp [hAC.symm, hCP]), Finset.card_pair hAP]

/-- Pairwise shared-edge intersection of two adjacent tetrahedral faces: for affinely independent
`![A, B, C, P]`, `convexHull ℝ {A, B, P}` and `convexHull ℝ {B, C, P}` intersect in `segment ℝ B P`.
-/
theorem tent_inter_eq_segment {E : Type*} [AddCommGroup E] [Module ℝ E] {A B C P : E}
    (hind : AffineIndependent ℝ ![A, B, C, P]) :
    convexHull ℝ ({A, B, P} : Set E) ∩ convexHull ℝ ({B, C, P} : Set E) = segment ℝ B P := by
  classical
  obtain ⟨hAB, hAC, hAP, -, -, -⟩ := pairwise_ne_tetra hind.injective
  rw [show ({A, B, P} : Set E) = (({A, B, P} : Finset E) : Set E) by simp,
    show ({B, C, P} : Set E) = (({B, C, P} : Finset E) : Set E) by simp,
    Convex.convexHull_inter_of_subset_affineIndependent (affineIndependent_tetra_finset hind)
      (by intro x; simp; tauto) (by intro x; simp; tauto)]
  have hinter : ({A, B, P} : Set E) ∩ ({B, C, P} : Set E) = {B, P} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
    rcases h1 with hx | hx | hx
    · exfalso; rw [hx] at h2; rcases h2 with h | h | h; exacts [hAB h, hAC h, hAP h]
    · exact Or.inl hx
    · exact Or.inr hx
  simp only [Finset.coe_insert, Finset.coe_singleton, hinter, convexHull_pair]

/-- For affinely independent `![A, B, C, P]`, `tentFacets A B C P` has cardinality `3`. -/
theorem card_tentFacets {E : Type*} [AddCommGroup E] [Module ℝ E] {A B C P : E}
    (hind : AffineIndependent ℝ ![A, B, C, P]) :
    (tentFacets A B C P).card = 3 := by
  classical
  obtain ⟨hAB, hAC, hAP, hBC, hBP, -⟩ := pairwise_ne_tetra hind.injective
  have hne (U₁ U₂ : Finset E) (h₁ : U₁ ⊆ {A, B, C, P}) (h₂ : U₂ ⊆ {A, B, C, P}) {v : E}
      (hv₁ : v ∈ U₁) (hv₂ : v ∉ U₂) :
      convexHull ℝ (U₁ : Set E) ≠ convexHull ℝ (U₂ : Set E) := fun h ↦ by
    have he := congrArg (fun S : Set E ↦ v ∈ S.extremePoints ℝ) h
    rw [extremePoints_convexHull_eq_of_affineIndependent (affineIndependent_sub_tetra hind h₁),
      extremePoints_convexHull_eq_of_affineIndependent (affineIndependent_sub_tetra hind h₂)] at he
    exact hv₂ (he.mp hv₁)
  have h12 := hne {A, B, P} {B, C, P} (by intro x; simp; tauto) (by intro x; simp; tauto)
    (v := A) (by simp) (by simp [hAB, hAC, hAP])
  have h13 := hne {A, B, P} {C, A, P} (by intro x; simp; tauto) (by intro x; simp; tauto)
    (v := B) (by simp) (by simp [hBC, hAB.symm, hBP])
  have h23 := hne {B, C, P} {C, A, P} (by intro x; simp; tauto) (by intro x; simp; tauto)
    (v := B) (by simp) (by simp [hBC, hAB.symm, hBP])
  simp only [Finset.coe_insert, Finset.coe_singleton] at h12 h13 h23
  change ({convexHull ℝ ({A, B, P} : Set E), convexHull ℝ ({B, C, P} : Set E),
    convexHull ℝ ({C, A, P} : Set E)} : Finset (Set E)).card = 3
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

/-- For affinely independent `![A, B, C, P]`, the 3-facet tent `tentFacets A B C P` is a
non-crossing facet family containing `A, B, C, P` on its surface. -/
theorem isNonCrossingFacetFamily_tentFacets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C P : E} (hind : AffineIndependent ℝ ![A, B, C, P]) :
    IsNonCrossingFacetFamily (tentFacets A B C P) ∧
      ({A, B, C, P} : Set E) ⊆ surfaceOfFacets (tentFacets A B C P) := by
  classical
  rw [isNonCrossingFacetFamily_iff]
  refine ⟨⟨fun F hF ↦ ?_, fun F₁ h₁ F₂ h₂ hne ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨U, _, _, hPU, rfl⟩ := mem_tentFacets_exists_finset hind hF
    exact ⟨⟨P, subset_convexHull ℝ _ hPU⟩, ⟨U, rfl⟩⟩
  · obtain ⟨U₁, hU₁, hc₁, _, rfl⟩ := mem_tentFacets_exists_finset hind h₁
    obtain ⟨U₂, hU₂, hc₂, _, rfl⟩ := mem_tentFacets_exists_finset hind h₂
    have hUne : U₁ ≠ U₂ := fun h ↦ hne (by rw [h])
    obtain ⟨v₁, hv₁, hv₁_not⟩ := Finset.not_subset.mp fun hsub ↦
      hUne (Finset.eq_of_subset_of_card_le hsub (by rw [hc₁, hc₂]))
    obtain ⟨v₂, hv₂, hv₂_not⟩ := Finset.not_subset.mp fun hsub ↦
      hUne.symm (Finset.eq_of_subset_of_card_le hsub (by rw [hc₁, hc₂]))
    rw [Convex.convexHull_inter_of_subset_affineIndependent (affineIndependent_tetra_finset hind)
      hU₁ hU₂, ← Finset.coe_inter]
    exact subset_inter
      (subset_intrinsicFrontier_of_proper_sub_simplex (affineIndependent_sub_tetra hind hU₁)
        Finset.inter_subset_left hv₁ (by simp [hv₁_not]))
      (subset_intrinsicFrontier_of_proper_sub_simplex (affineIndependent_sub_tetra hind hU₂)
        Finset.inter_subset_right hv₂ (by simp [hv₂_not]))
  · rw [mem_surfaceOfFacets_iff]
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    · exact ⟨convexHull ℝ ({A, B, P} : Set E), by simp, subset_convexHull ℝ _ (by simp)⟩
    · exact ⟨convexHull ℝ ({A, B, P} : Set E), by simp, subset_convexHull ℝ _ (by simp)⟩
    · exact ⟨convexHull ℝ ({B, C, P} : Set E), by simp, subset_convexHull ℝ _ (by simp)⟩
    · exact ⟨convexHull ℝ ({A, B, P} : Set E), by simp, subset_convexHull ℝ _ (by simp)⟩

/-- **General inductive non-crossing preservation under 1-to-3 facet replacement**: if `ℱ` is a
simplicial facet family whose convex hulls form a non-crossing family, `{A, B, C}` belongs to `ℱ`,
`![A, B, C, P]` is affinely independent, and every other facet `convexHull V` meets the tetrahedron
`convexHull {A, B, C, P}` only inside the base `convexHull {A, B, C}`, then
`facetHulls (replaceTriFacet ℱ A B C P)` is also a non-crossing facet family. -/
theorem isNonCrossingFacetFamily_replaceTriFacet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ℱ : Finset (Finset E)} {A B C P : E}
    (hℱ_simp : ∀ V ∈ ℱ, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E))
    (hℱ_nc : IsNonCrossingFacetFamily (facetHulls ℱ))
    (hABC_mem : ∃ V₀ ∈ ℱ, (V₀ : Set E) = {A, B, C})
    (hind : AffineIndependent ℝ ![A, B, C, P])
    (hvis : ∀ V ∈ ℱ, (V : Set E) ≠ {A, B, C} →
      convexHull ℝ (V : Set E) ∩ convexHull ℝ ({A, B, C, P} : Set E) ⊆
        convexHull ℝ ({A, B, C} : Set E)) :
    IsNonCrossingFacetFamily (facetHulls (replaceTriFacet ℱ A B C P)) := by
  classical
  have htent := isNonCrossingFacetFamily_iff.mp (isNonCrossingFacetFamily_tentFacets hind).1
  have hnc_old := isNonCrossingFacetFamily_iff.mp hℱ_nc
  obtain ⟨V₀, hV₀mem, hV₀eq⟩ := hABC_mem
  obtain ⟨-, -, hAP, -, hBP, hCP⟩ := pairwise_ne_tetra hind.injective
  have hcross {V T : Finset E} (hV : V ∈ ℱ) (hVne : (V : Set E) ≠ {A, B, C})
      (hT_sub : T ⊆ {A, B, C, P}) (hPT : P ∈ T) :
      convexHull ℝ (V : Set E) ∩ convexHull ℝ (T : Set E) ⊆
        intrinsicFrontier ℝ (convexHull ℝ (V : Set E)) ∩
          intrinsicFrontier ℝ (convexHull ℝ (T : Set E)) := by
    intro x ⟨hxV, hxT⟩
    have hxABC : x ∈ convexHull ℝ ({A, B, C} : Set E) := hvis V hV hVne
      ⟨hxV, convexHull_mono (by simpa using Finset.coe_subset.mpr hT_sub) hxT⟩
    have hGne : convexHull ℝ (V : Set E) ≠ convexHull ℝ ({A, B, C} : Set E) := fun heq ↦ by
      have heV := extremePoints_convexHull_eq_of_affineIndependent (hℱ_simp V hV).2
      have he0 := extremePoints_convexHull_eq_of_affineIndependent (hℱ_simp V₀ hV₀mem).2
      rw [hV₀eq] at he0; exact hVne (by rw [← heV, heq, he0])
    have hxfrV : x ∈ intrinsicFrontier ℝ (convexHull ℝ (V : Set E)) :=
      (hnc_old.2 _ (mem_facetHulls_iff.mpr ⟨V, hV, rfl⟩) _
        (mem_facetHulls_iff.mpr ⟨V₀, hV₀mem, by rw [hV₀eq]⟩) hGne ⟨hxV, hxABC⟩).1
    have hx_inter : x ∈ convexHull ℝ (((T ∩ {A, B, C} : Finset E) : Set E)) := by
      rw [Finset.coe_inter, ← Convex.convexHull_inter_of_subset_affineIndependent
        (affineIndependent_tetra_finset hind) hT_sub (by intro z; simp; tauto)]
      exact ⟨hxT, by simpa using hxABC⟩
    exact ⟨hxfrV, subset_intrinsicFrontier_of_proper_sub_simplex
      (affineIndependent_sub_tetra hind hT_sub) Finset.inter_subset_left hPT
      (by simp [hAP.symm, hBP.symm, hCP.symm]) hx_inter⟩
  rw [isNonCrossingFacetFamily_iff]
  refine ⟨fun F hF ↦ ?_, fun F₁ h₁ F₂ h₂ hne ↦ ?_⟩
  · obtain ⟨V, hV, rfl⟩ := mem_facetHulls_iff.mp hF
    rcases (mem_replaceTriFacet_iff ℱ A B C P V).mp hV with h | h | h | ⟨hVℱ, _⟩
    · exact ⟨⟨A, subset_convexHull ℝ _ (h ▸ by simp)⟩, ⟨V, rfl⟩⟩
    · exact ⟨⟨B, subset_convexHull ℝ _ (h ▸ by simp)⟩, ⟨V, rfl⟩⟩
    · exact ⟨⟨C, subset_convexHull ℝ _ (h ▸ by simp)⟩, ⟨V, rfl⟩⟩
    · exact ⟨(Finset.coe_nonempty.mpr (hℱ_simp V hVℱ).1).convexHull, ⟨V, rfl⟩⟩
  · obtain ⟨V₁, hV₁, rfl⟩ := mem_facetHulls_iff.mp h₁
    obtain ⟨V₂, hV₂, rfl⟩ := mem_facetHulls_iff.mp h₂
    have classify (V : Finset E) (hV : V ∈ replaceTriFacet ℱ A B C P) :
        convexHull ℝ (V : Set E) ∈ tentFacets A B C P ∨ (V ∈ ℱ ∧ (V : Set E) ≠ {A, B, C}) := by
      rcases (mem_replaceTriFacet_iff ℱ A B C P V).mp hV with h | h | h | hrem
      exacts [Or.inl (by rw [h]; simp), Or.inl (by rw [h]; simp), Or.inl (by rw [h]; simp),
        Or.inr hrem]
    rcases classify V₁ hV₁ with ht₁ | ⟨hV₁ℱ, hV₁ne⟩ <;>
      rcases classify V₂ hV₂ with ht₂ | ⟨hV₂ℱ, hV₂ne⟩
    · exact htent.2 _ ht₁ _ ht₂ hne
    · obtain ⟨T, hT, _, hPT, heq⟩ := mem_tentFacets_exists_finset hind ht₁
      rw [heq, Set.inter_comm, Set.inter_comm (intrinsicFrontier ℝ _)]
      exact hcross hV₂ℱ hV₂ne hT hPT
    · obtain ⟨T, hT, _, hPT, heq⟩ := mem_tentFacets_exists_finset hind ht₂
      rw [heq]; exact hcross hV₁ℱ hV₁ne hT hPT
    · exact hnc_old.2 _ (mem_facetHulls_iff.mpr ⟨V₁, hV₁ℱ, rfl⟩) _
        (mem_facetHulls_iff.mpr ⟨V₂, hV₂ℱ, rfl⟩) hne

/-- Unconditional convex-hull visibility: for convex `Q`, `{A, B, C} ⊆ Q`, and `P ∈ interior Q`,
any `G ⊆ frontier Q` meets `convexHull ℝ {A, B, C, P}` only inside `convexHull ℝ {A, B, C}`. -/
theorem frontier_inter_tetrahedron_subset_base {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {Q G : Set E}
    (hQ : Convex ℝ Q) {A B C P : E} (hABC : ({A, B, C} : Set E) ⊆ Q) (hP : P ∈ interior Q)
    (hG : G ⊆ frontier Q) :
    G ∩ convexHull ℝ ({A, B, C, P} : Set E) ⊆ convexHull ℝ ({A, B, C} : Set E) := by
  intro x ⟨hxG, hx4⟩; have hx_not_int : x ∉ interior Q := (hG hxG).2
  have hset : ({A, B, C, P} : Set E) = insert P ({A, B, C} : Set E) := by ext z; simp; tauto
  rw [hset, TauCeti.mem_convexHull_insert] at hx4
  rcases hx4 with rfl | ⟨y, hyABC, a, b, ha, hb, hab, rfl⟩
  · exact False.elim (hx_not_int hP)
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [show b = 1 by linarith, zero_smul, one_smul, zero_add]; exact hyABC
    · exact False.elim (hx_not_int
        (hQ.combo_interior_self_mem_interior hP (convexHull_min hABC hQ hyABC) ha_pos hb hab))

/-- **Unconditional first-step convex-hull indentation**: for closed convex `Q`, boundary
triangulation `ℱ` of `frontier Q`, `{A, B, C} ∈ ℱ`, `P ∈ interior Q`, and `AffineIndependent ℝ
![A, B, C, P]`, `replaceTriFacet ℱ A B C P` is non-crossing, encloses `P`, with `+2` facets. -/
theorem firstStep_hull_replaceTriFacet_nonCrossing {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q : Set E} (hQconv : Convex ℝ Q) (hQcl : IsClosed Q) {ℱ : Finset (Finset E)}
    (hℱ_simp : ∀ V ∈ ℱ, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E))
    (hℱ_nc : IsNonCrossingFacetFamily (facetHulls ℱ))
    (hℱ_fr : surfaceOfFacets (facetHulls ℱ) ⊆ frontier Q)
    {A B C P : E} (hABC_mem : ∃ V₀ ∈ ℱ, (V₀ : Set E) = {A, B, C})
    (hP : P ∈ interior Q) (hind : AffineIndependent ℝ ![A, B, C, P]) :
    IsNonCrossingFacetFamily (facetHulls (replaceTriFacet ℱ A B C P)) ∧
      P ∈ surfaceOfFacets (facetHulls (replaceTriFacet ℱ A B C P)) ∧
      (replaceTriFacet ℱ A B C P).card = ℱ.card + 2 := by
  obtain ⟨V₀, hV₀mem, hV₀eq⟩ := hABC_mem
  have hsub_fr (V : Finset E) (hV : V ∈ ℱ) : convexHull ℝ (V : Set E) ⊆ frontier Q := fun x hx ↦
    hℱ_fr (mem_surfaceOfFacets_iff.mpr ⟨_, mem_facetHulls_iff.mpr ⟨V, hV, rfl⟩, hx⟩)
  have hABC_Q : ({A, B, C} : Set E) ⊆ Q := hV₀eq ▸
    (subset_convexHull ℝ (V₀ : Set E)).trans ((hsub_fr V₀ hV₀mem).trans hQcl.frontier_subset)
  have hnc := isNonCrossingFacetFamily_replaceTriFacet hℱ_simp hℱ_nc ⟨V₀, hV₀mem, hV₀eq⟩ hind
    fun V hV _ ↦ frontier_inter_tetrahedron_subset_base hQconv hABC_Q hP (hsub_fr V hV)
  obtain ⟨W, hW, hPW⟩ := Set.mem_iUnion₂.mp (mem_convexHull_union_replaceTriFacet ℱ A B C P)
  obtain ⟨hAB, hAC, -, hBC, -, -⟩ := pairwise_ne_tetra hind.injective
  have hPnot : P ∉ ⋃ V ∈ ℱ, (V : Set E) := fun hmem ↦ by
    obtain ⟨V, hV, hPV⟩ := Set.mem_iUnion₂.mp hmem
    exact (hsub_fr V hV (subset_convexHull ℝ (V : Set E) hPV)).2 hP
  exact ⟨hnc, mem_surfaceOfFacets_iff.mpr ⟨_, mem_facetHulls_iff.mpr ⟨W, hW, rfl⟩, hPW⟩,
    card_replaceTriFacet_eq_add_two ⟨V₀, hV₀mem, hV₀eq⟩ hAB hAC hBC hPnot⟩

/-- Under the hypotheses of `firstStep_hull_replaceTriFacet_nonCrossing`, extending ridge `{A, B}`
to `P` belongs to `admissibleRidgeExtensions 2 ℱ P`, which is thus nonempty (`CC11.tex:446-456`). -/
theorem admissibleRidgeExtensions_two_nonempty_of_hull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q : Set E} (hQconv : Convex ℝ Q) (hQcl : IsClosed Q) {ℱ : Finset (Finset E)}
    (hℱ_simp : ∀ V ∈ ℱ, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E))
    (hℱ_nc : IsNonCrossingFacetFamily (facetHulls ℱ))
    (hℱ_fr : surfaceOfFacets (facetHulls ℱ) ⊆ frontier Q)
    {A B C P : E} (hABC_mem : ∃ V₀ ∈ ℱ, (V₀ : Set E) = {A, B, C})
    (hP : P ∈ interior Q) (hind : AffineIndependent ℝ ![A, B, C, P]) :
    extendFacet (convexHull ℝ ({A, B} : Set E)) P ∈ admissibleRidgeExtensions 2 ℱ P ∧
      (admissibleRidgeExtensions 2 ℱ P).Nonempty := by
  classical
  obtain ⟨V₀, hV₀mem, hV₀eq⟩ := hABC_mem
  obtain ⟨hAB, hAC, hAP, hBC, hBP, hCP⟩ := pairwise_ne_tetra hind.injective
  have hnc' := isNonCrossingFacetFamily_iff.mp (firstStep_hull_replaceTriFacet_nonCrossing hQconv
    hQcl hℱ_simp hℱ_nc hℱ_fr ⟨V₀, hV₀mem, hV₀eq⟩ hP hind).1
  have hF_eq : extendFacet (convexHull ℝ ({A, B} : Set E)) P =
      convexHull ℝ ({A, B, P} : Set E) := by
    rw [show ({A, B} : Set E) = ↑({A, B} : Finset E) by simp, extendFacet_convexHull_insert]
    congr 1; ext x; simp; tauto
  have hmem : extendFacet (convexHull ℝ ({A, B} : Set E)) P ∈ admissibleRidgeExtensions 2 ℱ P := by
    rw [mem_admissibleRidgeExtensions_iff]
    refine ⟨⟨V₀, hV₀mem, {A, B}, Finset.coe_subset.mp (by rw [hV₀eq]; intro x; simp; tauto),
      Finset.card_pair hAB, by simp⟩, fun W hW hne ↦ ?_⟩
    rw [hF_eq] at hne ⊢; by_cases hW_eq : (W : Set E) = {A, B, C}
    · rw [hW_eq, show ({A, B, P} : Set E) = (({A, B, P} : Finset E) : Set E) by simp,
        show ({A, B, C} : Set E) = (({A, B, C} : Finset E) : Set E) by simp,
        Convex.convexHull_inter_of_subset_affineIndependent (affineIndependent_tetra_finset hind)
          (by intro z; simp; tauto) (by intro z; simp; tauto), ← Finset.coe_inter]
      exact subset_inter (subset_intrinsicFrontier_of_proper_sub_simplex
          (affineIndependent_sub_tetra hind (by intro z; simp; tauto)) Finset.inter_subset_left
          (v₀ := P) (by simp) (by simp [hAP.symm, hBP.symm, hCP.symm]))
        (subset_intrinsicFrontier_of_proper_sub_simplex
          (affineIndependent_sub_tetra hind (by intro z; simp; tauto)) Finset.inter_subset_right
          (v₀ := C) (by simp) (by simp [hAC.symm, hBC.symm, hCP]))
    · exact hnc'.2 _ (mem_facetHulls_iff.mpr ⟨{A, B, P}, by simp, by simp⟩) _
        (mem_facetHulls_iff.mpr ⟨W, (mem_replaceTriFacet_iff ℱ A B C P W).mpr
          (Or.inr (Or.inr (Or.inr ⟨hW, hW_eq⟩))), rfl⟩) hne
  exact ⟨hmem, ⟨_, hmem⟩⟩

/-- **Unconditional Convex-Hull Ridge-Extension Proximity Minimization** (`CC11.tex:446-456`):
under `P_cloud.Nonempty` and the convex-hull boundary hypotheses above, there unconditionally exists
a compact, finite-`μH[2]`, Bochner-integrable non-crossing ridge extension `F_opt` minimizing
`facetProximityIntegral 2 P_cloud` over `admissibleRidgeExtensions 2 ℱ p`. -/
theorem exists_min_hull_ridgeExtension_proximityIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P_cloud : Finset E} (hP_cloud : P_cloud.Nonempty)
    {Q : Set E} (hQconv : Convex ℝ Q) (hQcl : IsClosed Q) {ℱ : Finset (Finset E)}
    (hℱ_simp : ∀ V ∈ ℱ, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E))
    (hℱ_nc : IsNonCrossingFacetFamily (facetHulls ℱ))
    (hℱ_fr : surfaceOfFacets (facetHulls ℱ) ⊆ frontier Q)
    {A B C p : E} (hABC_mem : ∃ V₀ ∈ ℱ, (V₀ : Set E) = {A, B, C})
    (hp : p ∈ interior Q) (hind : AffineIndependent ℝ ![A, B, C, p]) :
    ∃ F_opt ∈ admissibleRidgeExtensions 2 ℱ p,
      p ∈ F_opt ∧ IsCompact F_opt ∧ μH[(2 : ℝ)] F_opt ≠ ⊤ ∧
      IntegrableOn (fun x ↦ Metric.infDist x (P_cloud : Set E)) F_opt (μH[(2 : ℝ)]) ∧
      (∃ q ∈ P_cloud, dist p q = Metric.infDist p (P_cloud : Set E)) ∧
      (∀ W ∈ ℱ, F_opt ≠ convexHull ℝ (W : Set E) →
        F_opt ∩ convexHull ℝ (W : Set E) ⊆
          intrinsicFrontier ℝ F_opt ∩ intrinsicFrontier ℝ (convexHull ℝ (W : Set E))) ∧
      ∀ F_new ∈ admissibleRidgeExtensions 2 ℱ p,
        facetProximityIntegral 2 P_cloud F_opt ≤ facetProximityIntegral 2 P_cloud F_new :=
  exists_min_facetProximityIntegral 2 hP_cloud (admissibleRidgeExtensions_two_nonempty_of_hull
    hQconv hQcl hℱ_simp hℱ_nc hℱ_fr hABC_mem hp hind).2

end TetrahedralReplacement

/-! ### 2. TikZ Figure 2 exact verification (`CC11.tex:525-591`) -/

section Figure2

/-- Vertex `A = (0, 0, -0.1)` of TikZ Figure 2 (`CC11.tex:535`). -/
noncomputable def fig2A : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -(1 / 10 : ℝ)]
/-- Vertex `B = (1, 0, 0.2)` of TikZ Figure 2 (`CC11.tex:536`). -/
noncomputable def fig2B : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, (1 / 5 : ℝ)]
/-- Vertex `C = (0.5, 0.8, 0.3)` of TikZ Figure 2 (`CC11.tex:537`). -/
noncomputable def fig2C : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 4 / 5, 3 / 10]
/-- External point `P = (0.5, 0.4, 1)` of TikZ Figure 2 (`CC11.tex:540`). -/
noncomputable def fig2P : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 2 / 5, 1]

/-- Definitional unfolding of `fig2A`, `fig2B`, `fig2C`, and `fig2P`. -/
theorem fig2_coords_def :
    fig2A = WithLp.toLp 2 ![0, 0, -(1 / 10 : ℝ)] ∧ fig2B = WithLp.toLp 2 ![1, 0, (1 / 5 : ℝ)] ∧
      fig2C = WithLp.toLp 2 ![(1 / 2 : ℝ), (4 / 5 : ℝ), (3 / 10 : ℝ)] ∧
      fig2P = WithLp.toLp 2 ![(1 / 2 : ℝ), (2 / 5 : ℝ), (1 : ℝ)] := ⟨rfl, rfl, rfl, rfl⟩

/-- Ruled-segment property (`CC11.tex:546-548, 567-577`): every proportional segment
`segment ℝ (lineMap U W t) (lineMap V W t)` (`t ∈ [0, 1]`) lies inside `convexHull ℝ {U, V, W}`. -/
theorem ruled_segment_subset_convexHull_triple {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U V W : E) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segment ℝ (AffineMap.lineMap U W t) (AffineMap.lineMap V W t) ⊆
      convexHull ℝ ({U, V, W} : Set E) := by
  have hmem (X : E) (hX : X ∈ ({U, V, W} : Set E)) :
      AffineMap.lineMap X W t ∈ convexHull ℝ ({U, V, W} : Set E) :=
    segment_subset_convexHull hX (show W ∈ ({U, V, W} : Set E) by simp) ⟨1 - t, t,
      sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by rw [AffineMap.lineMap_apply_module]⟩
  exact (convex_convexHull ℝ _).segment_subset (hmem U (by simp)) (hmem V (by simp))

/-- Complete geometric verification of TikZ Figure 2 (`CC11.tex:535-591`): `![fig2A, fig2B, fig2C,
fig2P]` is affinely independent in `EuclideanSpace ℝ (Fin 3)`, `tentFacets` is non-crossing, all
ruled segments lie inside their triangles, and the tetrahedron has strictly positive 3D volume. -/
theorem fig2_tetrahedron_valid :
    AffineIndependent ℝ ![fig2A, fig2B, fig2C, fig2P] ∧
      IsNonCrossingFacetFamily (tentFacets fig2A fig2B fig2C fig2P) ∧
      (∀ (U V W : EuclideanSpace ℝ (Fin 3)) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        segment ℝ (AffineMap.lineMap U W t) (AffineMap.lineMap V W t) ⊆
          convexHull ℝ ({U, V, W} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      0 < MeasureTheory.volume
        (convexHull ℝ ({fig2A, fig2B, fig2C, fig2P} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![fig2A, fig2B, fig2C, fig2P]
  have hind : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0, Fintype.linearIndependent_iff]
    intro g hg
    have huniv : (Finset.univ : Finset {j : Fin 4 // j ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
    have hcoord (k : Fin 3) :
        g ⟨1, by decide⟩ * (fig2B k - fig2A k) + g ⟨2, by decide⟩ * (fig2C k - fig2A k) +
          g ⟨3, by decide⟩ * (fig2P k - fig2A k) = 0 := by
      have hk := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) hg
      rw [huniv] at hk; simpa [v, vsub_eq_sub, add_assoc] using hk
    have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    simp only [fig2A, fig2B, fig2C, fig2P, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
    have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
    have hg3 : g ⟨3, by decide⟩ = 0 := by linarith
    rintro ⟨j, hj⟩; fin_cases j; exacts [absurd rfl hj, hg1, hg2, hg3]
  have hspan : affineSpan ℝ (Set.range v) = ⊤ := by
    have h4 := hind.finrank_vectorSpan_add_one; rw [Fintype.card_fin] at h4
    have hdir : (affineSpan ℝ (Set.range v)).direction = ⊤ := by
      rw [direction_affineSpan]
      exact Submodule.eq_top_of_finrank_eq (by rw [finrank_euclideanSpace_fin]; omega)
    rw [eq_top_iff]; intro x _
    have hmem : x -ᵥ v 0 ∈ (affineSpan ℝ (Set.range v)).direction := hdir ▸ Submodule.mem_top
    simpa [vsub_vadd] using
      AffineSubspace.vadd_mem_of_mem_direction hmem (subset_affineSpan ℝ _ ⟨0, rfl⟩)
  let b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) := ⟨v, hind, hspan⟩
  have hrange : Set.range v = ({fig2A, fig2B, fig2C, fig2P} : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x; simp only [v, Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff,
      eq_comm]
  have hint_ne : (interior (convexHull ℝ
      ({fig2A, fig2B, fig2C, fig2P} : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty :=
    ⟨Finset.univ.centroid ℝ v, hrange ▸ b.centroid_mem_interior_convexHull⟩
  exact ⟨hind, (isNonCrossingFacetFamily_tentFacets hind).1,
    fun U V W _ ht ↦ ruled_segment_subset_convexHull_triple U V W ht,
    lt_of_lt_of_le (isOpen_interior.measure_pos MeasureTheory.volume hint_ne)
      (measure_mono interior_subset)⟩

end Figure2

end Papers.arxiv_2401_14189
