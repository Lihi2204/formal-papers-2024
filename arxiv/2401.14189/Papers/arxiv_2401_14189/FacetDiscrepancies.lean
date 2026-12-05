module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Form Convex Hull to
   Concavity: Surface Contraction Around a Point Set", arXiv:2401.14189v1,
   https://arxiv.org/abs/2401.14189v1. Original paper copyright (c) 2024 Netzer Moriya, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2401_14189.Defs

import PaperLib.Geometry.Convex.Polytope.NormalCone
import PaperLib.Geometry.Convex.PolytopeTriangulation.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Facet-Intersection and Boundary-Condition Discrepancy Counterexamples

Compiling 3D counterexamples in `EuclideanSpace ℝ (Fin 3)` witnessing the facet-disjointness,
subset-hyperplane, and union-of-frontiers statement discrepancies in Netzer Moriya, *Form Convex
Hull to Concavity: Surface Contraction Around a Point Set* (`arXiv:2401.14189v1`, `CC11.tex`).

## Main declarations

- `Papers.arxiv_2401_14189.exists_hullSurface_facets_inter_nonempty`:
  distinct closed facets of `hullSurface P` on a 3D simplex intersect along shared edges and cannot
  satisfy `F₁ ∩ F₂ = ∅` (`CC11.tex:242-245`).
- `Papers.arxiv_2401_14189.exists_disjoint_subset_hyperplanes_inter_nonempty`:
  disjoint 4-point subsets `C₁, C₂ ⊆ P` in `EuclideanSpace ℝ (Fin 3)` spanning 2D affine
  hyperplanes can have intersecting affine spans and convex hulls (`CC11.tex:394`).
- `Papers.arxiv_2401_14189.exists_triangles_inter_subset_union_frontier_crossing`:
  two explicit 3D triangles `F₁, F₂` satisfy `F₁ ∩ F₂ ⊆ ∂F₁ ∪ ∂F₂` (`CC11.tex:448, 456`) while a
  vertex of `F₂` pierces `intrinsicInterior ℝ F₁`, violating `IsNonCrossingFacetFamily {F₁, F₂}`.

## Source correspondence

- `CC11.tex` (`arXiv:2401.14189v1`):
  `CC11.tex:242-245, 394, 448, 456`.

## Formalization Notes

See `README.md#formalization-notes` for full prose commentary pairing each witness below with
its repaired positive counterpart in `Defs.lean`, `ContractionTheorem.lean`, and `Methodology.lean`.
-/

public section

namespace Papers.arxiv_2401_14189

open Set Finset Filter Metric
open scoped Pointwise Topology

private noncomputable def e3Basis (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i (1 : ℝ)

private lemma e3Basis_apply (i j : Fin 3) :
    e3Basis i j = if i = j then (1 : ℝ) else 0 := by
  simp [e3Basis, PiLp.single_apply, eq_comm]

private lemma norm_e3Basis (i : Fin 3) : ‖e3Basis i‖ = 1 := by
  simp [e3Basis]

private lemma hullSurface_sub_nonneg_of_simplex5
    (p₀ p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 3))
    (hp₀ : p₀ = 0) (hp₁ : p₁ = e3Basis 0) (hp₂ : p₂ = e3Basis 1) (hp₃ : p₃ = e3Basis 2)
    (hp₄ : p₄ = (1 / 4 : ℝ) • (e3Basis 0 + e3Basis 1 + e3Basis 2))
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ convexHull ℝ ({p₀, p₁, p₂, p₃, p₄} : Set (EuclideanSpace ℝ (Fin 3)))) :
    (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 ≤ 1 := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {y | (∀ i, 0 ≤ y i) ∧ y 0 + y 1 + y 2 ≤ 1}
  have hKconv : Convex ℝ K := by
    intro a ha b hb u v hu hv huv
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hu (ha.1 i)) (mul_nonneg hv (hb.1 i))
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [ha.2, hb.2]
  have hsub : ({p₀, p₁, p₂, p₃, p₄} : Set (EuclideanSpace ℝ (Fin 3))) ⊆ K := by
    intro y hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · simp [K, hp₀]
    · simp only [K, hp₁, Set.mem_ofPred_eq, e3Basis_apply]
      refine ⟨fun i ↦ by split_ifs <;> norm_num, by norm_num⟩
    · simp only [K, hp₂, Set.mem_ofPred_eq, e3Basis_apply]
      refine ⟨fun i ↦ by split_ifs <;> norm_num, by norm_num⟩
    · simp only [K, hp₃, Set.mem_ofPred_eq, e3Basis_apply]
      refine ⟨fun i ↦ by split_ifs <;> norm_num, by norm_num⟩
    · simp only [K, hp₄, Set.mem_ofPred_eq, PiLp.smul_apply, PiLp.add_apply, e3Basis_apply,
        smul_eq_mul]
      refine ⟨fun i ↦ ?_, by norm_num⟩
      fin_cases i <;> norm_num
  exact convexHull_min hsub hKconv hx

private lemma notMem_interior_of_coord_zero
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : ∀ x ∈ K, ∀ i, 0 ≤ x i)
    {y : EuclideanSpace ℝ (Fin 3)} {i : Fin 3} (hy : y i = 0) :
    y ∉ interior K := by
  intro hyint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hyint
  let z : EuclideanSpace ℝ (Fin 3) := y - (r / 2) • e3Basis i
  have hzball : z ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - y = -((r / 2) • e3Basis i) := by simp only [z]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), norm_e3Basis, mul_one]
    linarith
  have hzK := hK z (interior_subset (hball hzball)) i
  have hzi : z i = -(r / 2) := by
    simp [z, hy, e3Basis_apply]
  linarith


/-- For a non-degenerate 3-simplex `P` in `EuclideanSpace ℝ (Fin 3)`, distinct closed facets of
`hullSurface P` meet along shared edges/ridges and cannot satisfy `F₁ ∩ F₂ = ∅`. -/
theorem exists_hullSurface_facets_inter_nonempty :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 3)))
      (F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))),
      Convex.IsFacet (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) F₁ ∧
      Convex.IsFacet (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) F₂ ∧
      F₁ ⊆ hullSurface P ∧ F₂ ⊆ hullSurface P ∧ F₁ ≠ F₂ ∧
      (F₁ ∩ F₂).Nonempty := by
  classical
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![0, e3Basis 0, e3Basis 1, e3Basis 2]
  have hv_ind : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0, Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g ⟨1, by decide⟩ • e3Basis 0 + g ⟨2, by decide⟩ • e3Basis 1 +
        g ⟨3, by decide⟩ • e3Basis 2 = 0 := by
      have hg' : ∑ j : {j : Fin 4 // j ≠ 0}, g j • (v j.1 -ᵥ v 0) = 0 := hg
      have heq : (∑ j : {j : Fin 4 // j ≠ 0}, g j • (v j.1 -ᵥ v 0)) =
          g ⟨1, by decide⟩ • e3Basis 0 + g ⟨2, by decide⟩ • e3Basis 1 +
          g ⟨3, by decide⟩ • e3Basis 2 := by
        have huniv : (Finset.univ : Finset {j : Fin 4 // j ≠ 0}) =
            {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
          ext ⟨j, hj⟩
          fin_cases j <;> simp at hj ⊢
        rw [huniv]
        simp [v, vsub_eq_sub, add_assoc]
      rw [← heq]
      exact hg'
    have h1 : g ⟨1, by decide⟩ = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hsum
      simpa [e3Basis_apply] using this
    have h2 : g ⟨2, by decide⟩ = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hsum
      simpa [e3Basis_apply] using this
    have h3 : g ⟨3, by decide⟩ = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hsum
      simpa [e3Basis_apply] using this
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · exact h1
    · exact h2
    · exact h3
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨v, hv_ind⟩
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image v
  have hP_eq : (P : Set (EuclideanSpace ℝ (Fin 3))) = Set.range v := by
    simp [P]
  have hK_eq : convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3))) = s.closedSimplex := by
    rw [hP_eq, Affine.Simplex.closedSimplex_def]
  let F₁ : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (v '' ({0, 1, 2} : Set (Fin 4)))
  let F₂ : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (v '' ({0, 1, 3} : Set (Fin 4)))
  have hF₁_face : Convex.IsFace s.closedSimplex F₁ :=
    (Convex.isFace_closedSimplex_iff s).mpr ⟨{0, 1, 2}, rfl⟩
  have hF₂_face : Convex.IsFace s.closedSimplex F₂ :=
    (Convex.isFace_closedSimplex_iff s).mpr ⟨{0, 1, 3}, rfl⟩
  let f₁ : Fin 3 ↪ Fin 4 := ⟨![0, 1, 2], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩
  let f₂ : Fin 3 ↪ Fin 4 := ⟨![0, 1, 3], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩
  let s₁ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 2 := ⟨v ∘ f₁, hv_ind.comp_embedding f₁⟩
  let s₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 2 := ⟨v ∘ f₂, hv_ind.comp_embedding f₂⟩
  have hrange₁ : Set.range s₁.points = v '' ({0, 1, 2} : Set (Fin 4)) := by
    ext x
    simp only [s₁, Set.mem_range, Function.comp_apply, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨2, Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨j, rfl | rfl | rfl, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hrange₂ : Set.range s₂.points = v '' ({0, 1, 3} : Set (Fin 4)) := by
    ext x
    simp only [s₂, Set.mem_range, Function.comp_apply, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨3, Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨j, rfl | rfl | rfl, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hdimK : Module.finrank ℝ (vectorSpan ℝ s.closedSimplex) = 3 := by
    rw [Affine.Simplex.closedSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan]
    exact s.independent.finrank_vectorSpan (Fintype.card_fin 4)
  have hdimF₁ : Module.finrank ℝ (vectorSpan ℝ F₁) = 2 := by
    rw [show F₁ = convexHull ℝ (Set.range s₁.points) by rw [hrange₁], ← direction_affineSpan,
      affineSpan_convexHull, direction_affineSpan]
    exact s₁.independent.finrank_vectorSpan (Fintype.card_fin 3)
  have hdimF₂ : Module.finrank ℝ (vectorSpan ℝ F₂) = 2 := by
    rw [show F₂ = convexHull ℝ (Set.range s₂.points) by rw [hrange₂], ← direction_affineSpan,
      affineSpan_convexHull, direction_affineSpan]
    exact s₂.independent.finrank_vectorSpan (Fintype.card_fin 3)
  have hF₁_fac : Convex.IsFacet (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) F₁ := by
    rw [hK_eq, Convex.isFacet_iff_finrank_vectorSpan]
    exact ⟨hF₁_face, ⟨0, subset_convexHull ℝ _ ⟨0, by simp, rfl⟩⟩, by omega⟩
  have hF₂_fac : Convex.IsFacet (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) F₂ := by
    rw [hK_eq, Convex.isFacet_iff_finrank_vectorSpan]
    exact ⟨hF₂_face, ⟨0, subset_convexHull ℝ _ ⟨0, by simp, rfl⟩⟩, by omega⟩
  have hP_nonneg : ∀ x ∈ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3))), ∀ i, 0 ≤ x i := by
    intro x hx
    refine (hullSurface_sub_nonneg_of_simplex5 0 (e3Basis 0) (e3Basis 1) (e3Basis 2)
      ((1 / 4 : ℝ) • (e3Basis 0 + e3Basis 1 + e3Basis 2)) rfl rfl rfl rfl rfl ?_).1
    refine convexHull_mono (fun z hz ↦ ?_) hx
    rw [hP_eq] at hz
    obtain ⟨j, rfl⟩ := hz
    fin_cases j <;> simp [v]
  have hF₁_z2 : ∀ x ∈ F₁, x 2 = 0 := fun x hx ↦ by
    have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin 3) | y 2 = 0} :=
      (convex_singleton (0 : ℝ)).linear_preimage (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
    refine convexHull_min (fun y hy ↦ ?_) hconv hx
    obtain ⟨j, hj, rfl⟩ := hy
    rcases hj with rfl | rfl | rfl <;> simp [v, e3Basis_apply]
  have hF₂_z1 : ∀ x ∈ F₂, x 1 = 0 := fun x hx ↦ by
    have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin 3) | y 1 = 0} :=
      (convex_singleton (0 : ℝ)).linear_preimage (EuclideanSpace.proj (1 : Fin 3)).toLinearMap
    refine convexHull_min (fun y hy ↦ ?_) hconv hx
    obtain ⟨j, hj, rfl⟩ := hy
    rcases hj with rfl | rfl | rfl <;> simp [v, e3Basis_apply]
  have hF₁_surf : F₁ ⊆ hullSurface P := fun x hx ↦ by
    rw [mem_hullSurface_iff]
    exact ⟨subset_closure (hK_eq ▸ hF₁_face.subset hx),
      notMem_interior_of_coord_zero hP_nonneg (hF₁_z2 x hx)⟩
  have hF₂_surf : F₂ ⊆ hullSurface P := fun x hx ↦ by
    rw [mem_hullSurface_iff]
    exact ⟨subset_closure (hK_eq ▸ hF₂_face.subset hx),
      notMem_interior_of_coord_zero hP_nonneg (hF₂_z1 x hx)⟩
  have hF_ne : F₁ ≠ F₂ := fun heq ↦ by
    have he1 : e3Basis 1 ∈ F₁ := subset_convexHull ℝ _ ⟨2, by simp, rfl⟩
    rw [heq] at he1
    have h0 := hF₂_z1 (e3Basis 1) he1
    simp [e3Basis_apply] at h0
  have hinter_ne : (F₁ ∩ F₂).Nonempty :=
    ⟨0, subset_convexHull ℝ _ ⟨0, by simp, rfl⟩, subset_convexHull ℝ _ ⟨0, by simp, rfl⟩⟩
  exact ⟨P, F₁, F₂, hF₁_fac, hF₂_fac, hF₁_surf, hF₂_surf, hF_ne, hinter_ne⟩

/-- In `EuclideanSpace ℝ (Fin 3)`, disjoint 4-point subsets `C₁, C₂ ⊆ P` spanning 2-dimensional
affine hyperplanes can have nonempty intersection of both their affine hyperplanes and their convex
hulls, even though `C₁ ∩ C₂ = ∅`. -/
theorem exists_disjoint_subset_hyperplanes_inter_nonempty :
    ∃ (P C₁ C₂ : Finset (EuclideanSpace ℝ (Fin 3))),
      C₁ ⊆ P ∧ C₂ ⊆ P ∧ 4 ≤ C₁.card ∧ 4 ≤ C₂.card ∧ Disjoint C₁ C₂ ∧
      Module.finrank ℝ (affineSpan ℝ (C₁ : Set (EuclideanSpace ℝ (Fin 3)))).direction = 2 ∧
      Module.finrank ℝ (affineSpan ℝ (C₂ : Set (EuclideanSpace ℝ (Fin 3)))).direction = 2 ∧
      ((affineSpan ℝ (C₁ : Set (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) ∩
        (affineSpan ℝ (C₂ : Set (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3)))).Nonempty ∧
      (convexHull ℝ (C₁ : Set (EuclideanSpace ℝ (Fin 3))) ∩
        convexHull ℝ (C₂ : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
  classical
  let a₀ : EuclideanSpace ℝ (Fin 3) := 0
  let a₁ : EuclideanSpace ℝ (Fin 3) := e3Basis 0
  let a₂ : EuclideanSpace ℝ (Fin 3) := e3Basis 1
  let a₃ : EuclideanSpace ℝ (Fin 3) := e3Basis 0 + e3Basis 1
  let b₀ : EuclideanSpace ℝ (Fin 3) := e3Basis 2
  let b₁ : EuclideanSpace ℝ (Fin 3) := e3Basis 1 + e3Basis 2
  let b₂ : EuclideanSpace ℝ (Fin 3) := -e3Basis 2
  let b₃ : EuclideanSpace ℝ (Fin 3) := e3Basis 1 - e3Basis 2
  let C₁ : Finset (EuclideanSpace ℝ (Fin 3)) := {a₀, a₁, a₂, a₃}
  let C₂ : Finset (EuclideanSpace ℝ (Fin 3)) := {b₀, b₁, b₂, b₃}
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := C₁ ∪ C₂
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hz1 : x 2 = 0 := by
      simp only [C₁, Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl | rfl | rfl <;> simp [a₀, a₁, a₂, a₃, e3Basis_apply]
    have hz2 : x 2 = 1 ∨ x 2 = -1 := by
      simp only [C₂, Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl | rfl | rfl <;>
        simp [b₀, b₁, b₂, b₃, e3Basis_apply]
    rcases hz2 with h | h <;> linarith [hz1, h]
  have hC₁_card : 4 ≤ C₁.card := by
    have ha01 : a₀ ≠ a₁ := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
      simp [a₀, a₁, e3Basis_apply] at this
    have ha02 : a₀ ≠ a₂ := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
      simp [a₀, a₂, e3Basis_apply] at this
    have ha03 : a₀ ≠ a₃ := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
      simp [a₀, a₃, e3Basis_apply] at this
    have ha12 : a₁ ≠ a₂ := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
      simp [a₁, a₂, e3Basis_apply] at this
    have ha13 : a₁ ≠ a₃ := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
      simp [a₁, a₃, e3Basis_apply] at this
    have ha23 : a₂ ≠ a₃ := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
      simp [a₂, a₃, e3Basis_apply] at this
    simp only [C₁]
    rw [Finset.card_insert_of_notMem (by simp [ha01, ha02, ha03]),
      Finset.card_insert_of_notMem (by simp [ha12, ha13]),
      Finset.card_insert_of_notMem (by simp [ha23]),
      Finset.card_singleton]
  have hC₂_card : 4 ≤ C₂.card := by
    have hb01 : b₀ ≠ b₁ := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
      simp [b₀, b₁, e3Basis_apply] at this
    have hb02 : b₀ ≠ b₂ := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
      simp [b₀, b₂, e3Basis_apply] at this
      norm_num at this
    have hb03 : b₀ ≠ b₃ := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
      simp [b₀, b₃, e3Basis_apply] at this
      norm_num at this
    have hb12 : b₁ ≠ b₂ := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
      simp [b₁, b₂, e3Basis_apply] at this
      norm_num at this
    have hb13 : b₁ ≠ b₃ := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
      simp [b₁, b₃, e3Basis_apply] at this
      norm_num at this
    have hb23 : b₂ ≠ b₃ := fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
      simp [b₂, b₃, e3Basis_apply] at this
    simp only [C₂]
    rw [Finset.card_insert_of_notMem (by simp [hb01, hb02, hb03]),
      Finset.card_insert_of_notMem (by simp [hb12, hb13]),
      Finset.card_insert_of_notMem (by simp [hb23]),
      Finset.card_singleton]
  have hdir₁ : (affineSpan ℝ (C₁ : Set (EuclideanSpace ℝ (Fin 3)))).direction =
      LinearMap.ker (EuclideanSpace.proj (2 : Fin 3)).toLinearMap := by
    rw [direction_affineSpan]
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change (EuclideanSpace.proj (2 : Fin 3)) (x -ᵥ y) = 0
      rw [PiLp.proj_apply, vsub_eq_sub, PiLp.sub_apply]
      have hx2 : x 2 = 0 := by
        simp only [Finset.mem_coe, C₁, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [a₀, a₁, a₂, a₃, e3Basis_apply]
      have hy2 : y 2 = 0 := by
        simp only [Finset.mem_coe, C₁, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> simp [a₀, a₁, a₂, a₃, e3Basis_apply]
      linarith
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      change (EuclideanSpace.proj (2 : Fin 3)) v = 0 at hv
      rw [PiLp.proj_apply] at hv
      have hv_eq : v = v 0 • (a₁ -ᵥ a₀) + v 1 • (a₂ -ᵥ a₀) := by
        ext i
        simp only [a₀, a₁, a₂, vsub_eq_sub, sub_zero, PiLp.add_apply, PiLp.smul_apply,
          e3Basis_apply, smul_eq_mul]
        fin_cases i <;> simp [hv]
      rw [hv_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp [C₁]) (by simp [C₁])))
        (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp [C₁]) (by simp [C₁])))
  have hdir₂ : (affineSpan ℝ (C₂ : Set (EuclideanSpace ℝ (Fin 3)))).direction =
      LinearMap.ker (EuclideanSpace.proj (0 : Fin 3)).toLinearMap := by
    rw [direction_affineSpan]
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change (EuclideanSpace.proj (0 : Fin 3)) (x -ᵥ y) = 0
      rw [PiLp.proj_apply, vsub_eq_sub, PiLp.sub_apply]
      have hx0 : x 0 = 0 := by
        simp only [Finset.mem_coe, C₂, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [b₀, b₁, b₂, b₃, e3Basis_apply]
      have hy0 : y 0 = 0 := by
        simp only [Finset.mem_coe, C₂, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> simp [b₀, b₁, b₂, b₃, e3Basis_apply]
      linarith
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      change (EuclideanSpace.proj (0 : Fin 3)) v = 0 at hv
      rw [PiLp.proj_apply] at hv
      have hv_eq2 : v = v 1 • (b₁ -ᵥ b₀) + (v 2 / 2) • (b₀ -ᵥ b₂) := by
        ext i
        simp only [b₀, b₁, b₂, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.neg_apply, e3Basis_apply, smul_eq_mul]
        fin_cases i
        · simp [hv]
        · norm_num
        · norm_num
      rw [hv_eq2]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp [C₂]) (by simp [C₂])))
        (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp [C₂]) (by simp [C₂])))
  have hrank₁ :
      Module.finrank ℝ (affineSpan ℝ (C₁ : Set (EuclideanSpace ℝ (Fin 3)))).direction = 2 := by
    rw [hdir₁]
    have hne : (EuclideanSpace.proj (2 : Fin 3)).toLinearMap ≠ 0 := fun h ↦ by
      have := LinearMap.congr_fun h (e3Basis 2)
      change (EuclideanSpace.proj (2 : Fin 3)) (e3Basis 2) = 0 at this
      simp [e3Basis_apply] at this
    have hadd := Module.Dual.finrank_ker_add_one_of_ne_zero hne
    rw [finrank_euclideanSpace_fin] at hadd
    omega
  have hrank₂ :
      Module.finrank ℝ (affineSpan ℝ (C₂ : Set (EuclideanSpace ℝ (Fin 3)))).direction = 2 := by
    rw [hdir₂]
    have hne : (EuclideanSpace.proj (0 : Fin 3)).toLinearMap ≠ 0 := fun h ↦ by
      have := LinearMap.congr_fun h (e3Basis 0)
      change (EuclideanSpace.proj (0 : Fin 3)) (e3Basis 0) = 0 at this
      simp [e3Basis_apply] at this
    have hadd := Module.Dual.finrank_ker_add_one_of_ne_zero hne
    rw [finrank_euclideanSpace_fin] at hadd
    omega
  let mid : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • e3Basis 1
  have hmid₁ : mid ∈ convexHull ℝ (C₁ : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine mem_convexHull_of_exists_fintype ![1 / 2, 1 / 2] ![a₀, a₂]
      (fun i ↦ by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num)
      (fun i ↦ by fin_cases i <;> simp [C₁]) ?_
    simp [mid, a₀, a₂]
  have hmid₂ : mid ∈ convexHull ℝ (C₂ : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine mem_convexHull_of_exists_fintype ![1 / 2, 1 / 2] ![b₀, b₃]
      (fun i ↦ by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num)
      (fun i ↦ by fin_cases i <;> simp [C₂]) ?_
    ext i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, b₀, b₃, mid,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  refine ⟨P, C₁, C₂, Finset.subset_union_left, Finset.subset_union_right,
    hC₁_card, hC₂_card, hdisj, hrank₁, hrank₂, ?_, ⟨mid, hmid₁, hmid₂⟩⟩
  exact ⟨mid, convexHull_subset_affineSpan _ hmid₁, convexHull_subset_affineSpan _ hmid₂⟩


private lemma affineIndependent_finset_triple {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {u₀ u₁ u₂ : E} (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hind : AffineIndependent ℝ ![u₀, u₁, u₂]) :
    AffineIndependent ℝ (Subtype.val : ({u₀, u₁, u₂} : Finset E) → E) := by
  let T : Finset E := {u₀, u₁, u₂}
  have hcard : T.card = 3 := by
    simp only [T]
    rw [Finset.card_insert_of_notMem (by simp [hu01, hu02]),
      Finset.card_insert_of_notMem (by simp [hu12]), Finset.card_singleton]
  let emb : Fin 3 ↪ T := ⟨fun i ↦ match i with
    | 0 => ⟨u₀, by simp [T]⟩
    | 1 => ⟨u₁, by simp [T]⟩
    | 2 => ⟨u₂, by simp [T]⟩, by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (congrArg Subtype.val hij) hu01
      · exact absurd (congrArg Subtype.val hij) hu02
      · exact absurd (congrArg Subtype.val hij) hu01.symm
      · rfl
      · exact absurd (congrArg Subtype.val hij) hu12
      · exact absurd (congrArg Subtype.val hij) hu02.symm
      · exact absurd (congrArg Subtype.val hij) hu12.symm
      · rfl⟩
  have hbij : Function.Bijective emb :=
    (Fintype.bijective_iff_injective_and_card emb).mpr
      ⟨emb.injective, by simp [Fintype.card_coe, hcard]⟩
  let eqv : Fin 3 ≃ T := Equiv.ofBijective emb hbij
  have hcomp : (Subtype.val : T → E) = ![u₀, u₁, u₂] ∘ eqv.symm.toEmbedding := by
    funext x
    obtain ⟨i, rfl⟩ := eqv.surjective x
    have hsymm : eqv.symm (eqv i) = i := eqv.symm_apply_apply i
    change (eqv i : E) = (![u₀, u₁, u₂] (eqv.symm (eqv i)))
    rw [hsymm]
    fin_cases i <;> rfl
  rw [hcomp]
  exact hind.comp_embedding eqv.symm.toEmbedding

/-- Counterexample for the union-of-boundaries constraint `F_i ∩ F_new ⊆ ∂F_i ∪ ∂F_new` in
`CC11.tex:448, 456`: there exist two non-degenerate 2D triangular facets `F₁, F₂` in
`EuclideanSpace ℝ (Fin 3)` whose intersection `{q₀}` lies in
`intrinsicFrontier ℝ F₁ ∪ intrinsicFrontier ℝ F₂`, yet `q₀ ∈ intrinsicInterior ℝ F₁ ∩ F₂` so `F₂`
pierces the relative interior of `F₁` and `¬ IsNonCrossingFacetFamily {F₁, F₂}`. -/
theorem exists_triangles_inter_subset_union_frontier_crossing :
    ∃ (T₁ T₂ : Finset (EuclideanSpace ℝ (Fin 3))),
      T₁.card = 3 ∧ T₂.card = 3 ∧
      AffineIndependent ℝ (Subtype.val : T₁ → EuclideanSpace ℝ (Fin 3)) ∧
      AffineIndependent ℝ (Subtype.val : T₂ → EuclideanSpace ℝ (Fin 3)) ∧
      let F₁ := convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin 3)))
      let F₂ := convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin 3)))
      F₁ ≠ F₂ ∧
      F₁ ∩ F₂ ⊆ intrinsicFrontier ℝ F₁ ∪ intrinsicFrontier ℝ F₂ ∧
      (intrinsicInterior ℝ F₁ ∩ F₂).Nonempty ∧
      ¬ IsNonCrossingFacetFamily ({F₁, F₂} : Finset (Set (EuclideanSpace ℝ (Fin 3)))) := by
  classical
  let a₀ : EuclideanSpace ℝ (Fin 3) := 0
  let a₁ : EuclideanSpace ℝ (Fin 3) := e3Basis 0
  let a₂ : EuclideanSpace ℝ (Fin 3) := e3Basis 1
  let q₀ : EuclideanSpace ℝ (Fin 3) := (1 / 4 : ℝ) • (e3Basis 0 + e3Basis 1)
  let q₁ : EuclideanSpace ℝ (Fin 3) := q₀ + e3Basis 2
  let q₂ : EuclideanSpace ℝ (Fin 3) := q₀ + e3Basis 0 + e3Basis 2
  let T₁ : Finset (EuclideanSpace ℝ (Fin 3)) := {a₀, a₁, a₂}
  let T₂ : Finset (EuclideanSpace ℝ (Fin 3)) := {q₀, q₁, q₂}
  have ha01 : a₀ ≠ a₁ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
    simp [a₀, a₁, e3Basis_apply] at this
  have ha02 : a₀ ≠ a₂ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
    simp [a₀, a₂, e3Basis_apply] at this
  have ha12 : a₁ ≠ a₂ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
    simp [a₁, a₂, e3Basis_apply] at this
  have hq01 : q₀ ≠ q₁ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
    simp [q₀, q₁, e3Basis_apply] at this
  have hq02 : q₀ ≠ q₂ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
    simp [q₀, q₂, e3Basis_apply] at this
  have hq12 : q₁ ≠ q₂ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
    simp [q₀, q₁, q₂, e3Basis_apply] at this
  have hT₁_card : T₁.card = 3 := by
    simp only [T₁]
    rw [Finset.card_insert_of_notMem (by simp [ha01, ha02]),
      Finset.card_insert_of_notMem (by simp [ha12]), Finset.card_singleton]
  have hT₂_card : T₂.card = 3 := by
    simp only [T₂]
    rw [Finset.card_insert_of_notMem (by simp [hq01, hq02]),
      Finset.card_insert_of_notMem (by simp [hq12]), Finset.card_singleton]
  have hT₁_ind : AffineIndependent ℝ (Subtype.val : T₁ → EuclideanSpace ℝ (Fin 3)) := by
    refine affineIndependent_finset_triple ha01 ha02 ha12 ?_
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
    intro g hg j
    have hsum : g ⟨1, by decide⟩ • e3Basis 0 + g ⟨2, by decide⟩ • e3Basis 1 = 0 := by
      have hg' : ∑ k : {k : Fin 3 // k ≠ 0}, g k • (![a₀, a₁, a₂] k.1 -ᵥ ![a₀, a₁, a₂] 0) = 0 := hg
      have huniv : (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨k, hk⟩
        fin_cases k <;> simp at hk ⊢
      rw [huniv] at hg'
      simpa [a₀, a₁, a₂, vsub_eq_sub] using hg'
    have hg1 : g ⟨1, by decide⟩ = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hsum
      simpa [e3Basis_apply] using this
    have hg2 : g ⟨2, by decide⟩ = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hsum
      simpa [e3Basis_apply] using this
    rcases j with ⟨k, hk⟩
    fin_cases k
    · exact absurd rfl hk
    · exact hg1
    · exact hg2
  have hT₂_ind : AffineIndependent ℝ (Subtype.val : T₂ → EuclideanSpace ℝ (Fin 3)) := by
    refine affineIndependent_finset_triple hq01 hq02 hq12 ?_
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
    intro g hg j
    have hsum : g ⟨1, by decide⟩ • e3Basis 2 +
        g ⟨2, by decide⟩ • (e3Basis 0 + e3Basis 2) = 0 := by
      have hg' : ∑ k : {k : Fin 3 // k ≠ 0}, g k • (![q₀, q₁, q₂] k.1 -ᵥ ![q₀, q₁, q₂] 0) = 0 := hg
      have huniv : (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨k, hk⟩
        fin_cases k <;> simp at hk ⊢
      rw [huniv] at hg'
      simpa [q₁, q₂, vsub_eq_sub, add_sub_cancel_left, add_assoc] using hg'
    have hg2 : g ⟨2, by decide⟩ = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hsum
      simpa [e3Basis_apply] using this
    have hg1 : g ⟨1, by decide⟩ = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hsum
      simpa [hg2, e3Basis_apply] using this
    rcases j with ⟨k, hk⟩
    fin_cases k
    · exact absurd rfl hk
    · exact hg1
    · exact hg2
  let F₁ : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin 3)))
  let F₂ : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (T₂ : Set (EuclideanSpace ℝ (Fin 3)))
  have hF₁_z2 : ∀ x ∈ F₁, x 2 = 0 := fun x hx ↦ by
    have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin 3) | y 2 = 0} :=
      (convex_singleton (0 : ℝ)).linear_preimage (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
    refine convexHull_min (fun y hy ↦ ?_) hconv hx
    simp only [T₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> simp [a₀, a₁, a₂, e3Basis_apply]
  have hq₀_intF₁ : q₀ ∈ intrinsicInterior ℝ F₁ := by
    rw [Convex.mem_intrinsicInterior_convexHull_finset_iff hT₁_ind]
    refine ⟨fun v ↦ if v.1 = a₀ then 1 / 2 else 1 / 4,
      fun v ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · rw [Finset.sum_coe_sort T₁ (fun x ↦ if x = a₀ then (1 / 2 : ℝ) else 1 / 4)]
      simp only [T₁]
      rw [Finset.sum_insert (by simp [ha01, ha02]),
        Finset.sum_insert (by simp [ha12]), Finset.sum_singleton]
      simp [ha01.symm, ha02.symm]
      norm_num
    · rw [Finset.sum_coe_sort T₁ (fun x ↦ (if x = a₀ then (1 / 2 : ℝ) else 1 / 4) • x)]
      simp only [T₁]
      rw [Finset.sum_insert (by simp [ha01, ha02]),
        Finset.sum_insert (by simp [ha12]), Finset.sum_singleton]
      ext i
      simp only [ha01.symm, ha02.symm, ↓reduceIte, a₀, a₁, a₂, q₀, smul_zero, zero_add,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  have hq₀_F₂ : q₀ ∈ F₂ := subset_convexHull ℝ _ (by simp [T₂])
  have hinter_eq : F₁ ∩ F₂ = {q₀} := by
    refine Set.Subset.antisymm (fun x ⟨hx₁, hx₂⟩ ↦ ?_)
      (Set.singleton_subset_iff.mpr ⟨intrinsicInterior_subset hq₀_intF₁, hq₀_F₂⟩)
    obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hx₂
    have hz : (∑ p ∈ T₂, w p • p) 2 = w q₁ + w q₂ := by
      simp only [T₂]
      rw [Finset.sum_insert (by simp [hq01, hq02]),
        Finset.sum_insert (by simp [hq12]), Finset.sum_singleton]
      simp [q₀, q₁, q₂, e3Basis_apply]
    have hz0 := hF₁_z2 _ hx₁
    have hwq₁_nn : 0 ≤ w q₁ := hw0 q₁ (by simp [T₂])
    have hwq₂_nn : 0 ≤ w q₂ := hw0 q₂ (by simp [T₂])
    have hwq₁ : w q₁ = 0 := by linarith
    have hwq₂ : w q₂ = 0 := by linarith
    have hwsum : ∑ p ∈ T₂, w p = w q₀ + w q₁ + w q₂ := by
      simp only [T₂]
      rw [Finset.sum_insert (by simp [hq01, hq02]),
        Finset.sum_insert (by simp [hq12]), Finset.sum_singleton, add_assoc]
    have hwq₀ : w q₀ = 1 := by linarith
    rw [Set.mem_singleton_iff]
    simp only [T₂]
    rw [Finset.sum_insert (by simp [hq01, hq02]),
      Finset.sum_insert (by simp [hq12]), Finset.sum_singleton, hwq₀, hwq₁, hwq₂]
    simp
  have hq₀_frF₂ : q₀ ∈ intrinsicFrontier ℝ F₂ := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior]
    refine ⟨subset_intrinsicClosure hq₀_F₂, fun hq₀_int ↦ ?_⟩
    rw [Convex.mem_intrinsicInterior_convexHull_finset_iff hT₂_ind] at hq₀_int
    obtain ⟨w, hw_pos, -, hw_eq⟩ := hq₀_int
    have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hw_eq
    have hsum_z : (∑ v : T₂, w v • (v : EuclideanSpace ℝ (Fin 3))) 2 =
        w ⟨q₁, by simp [T₂]⟩ + w ⟨q₂, by simp [T₂]⟩ := by
      have huniv : (Finset.univ : Finset T₂) =
          {⟨q₀, by simp [T₂]⟩, ⟨q₁, by simp [T₂]⟩, ⟨q₂, by simp [T₂]⟩} := by
        ext ⟨y, hy⟩
        simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> simp
      rw [huniv, Finset.sum_insert (by simp [hq01, hq02]),
        Finset.sum_insert (by simp [hq12]), Finset.sum_singleton]
      simp [q₀, q₁, q₂, e3Basis_apply]
    have hq₀_z : q₀ 2 = 0 := by simp [q₀, e3Basis_apply]
    have hw1_pos := hw_pos ⟨q₁, by simp [T₂]⟩
    have hw2_pos := hw_pos ⟨q₂, by simp [T₂]⟩
    linarith
  have hF_ne : F₁ ≠ F₂ := fun heq ↦ by
    have hq₁_F₂ : q₁ ∈ F₂ := subset_convexHull ℝ _ (by simp [T₂])
    have hz := hF₁_z2 q₁ (heq ▸ hq₁_F₂)
    simp [q₀, q₁, e3Basis_apply] at hz
  refine ⟨T₁, T₂, hT₁_card, hT₂_card, hT₁_ind, hT₂_ind, hF_ne, ?_, ⟨q₀, hq₀_intF₁, hq₀_F₂⟩,
    fun hnc ↦ ?_⟩
  · rw [hinter_eq, Set.singleton_subset_iff]
    exact Or.inr hq₀_frF₂
  · have hfr₁ : q₀ ∈ intrinsicFrontier ℝ F₁ :=
      ((isNonCrossingFacetFamily_iff.mp hnc).2 F₁ (Finset.mem_insert_self _ _) F₂
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hF_ne
        ⟨intrinsicInterior_subset hq₀_intF₁, hq₀_F₂⟩).1
    rw [← intrinsicClosure_sdiff_intrinsicInterior] at hfr₁
    exact hfr₁.2 hq₀_intF₁

end Papers.arxiv_2401_14189
