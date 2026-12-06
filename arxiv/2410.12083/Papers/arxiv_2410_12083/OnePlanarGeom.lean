module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12083.CollarTriangles

import Mathlib.Analysis.Convex.Combination

/-!
# Convex Polygon Geometry Bridges and 1-Planarity Criterion for Cubic Bézier Drawings

Provides the `ℂ` ↔ `ℝ²` geometric bridge lemmas, barycentric 3-face collars, pairwise-disjoint
4-face collars, and the general `isOnePlanar_of_at_most_one_crossing` and uniform curvature-bound
theorems for cubic Bézier drawings.
-/

public section

open SimpleGraph Complex Set EuclideanGeometry
open scoped Real InnerProductSpace EuclideanSpace unitInterval

namespace Papers.arxiv_2410_12083

/-! ### 1. `ℂ` ↔ `ℝ²` Bridge and Polygon–Hull Equivalences -/

section GeometryBridge

/-- Inverse of `planarToComplex`, mapping `z : ℂ` to `(z.re, z.im)` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def complexToPlanar (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  mkPt z.re z.im

@[simp]
lemma complexToPlanar_zero (z : ℂ) : complexToPlanar z 0 = z.re := rfl

@[simp]
lemma complexToPlanar_one (z : ℂ) : complexToPlanar z 1 = z.im := rfl

lemma planarToComplex_complexToPlanar (z : ℂ) : planarToComplex (complexToPlanar z) = z := by
  apply Complex.ext <;> simp [complexToPlanar]

lemma complexToPlanar_planarToComplex (p : EuclideanSpace ℝ (Fin 2)) :
    complexToPlanar (planarToComplex p) = p := by
  apply mkPt_ext <;> simp [complexToPlanar]

lemma planarToComplex_injective : Function.Injective planarToComplex :=
  Function.LeftInverse.injective complexToPlanar_planarToComplex

lemma complexToPlanar_injective : Function.Injective complexToPlanar :=
  Function.LeftInverse.injective planarToComplex_complexToPlanar

lemma planarToComplex_add (p q : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (p + q) = planarToComplex p + planarToComplex q := by
  apply Complex.ext <;> simp

lemma planarToComplex_sub (p q : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (p - q) = planarToComplex p - planarToComplex q := by
  apply Complex.ext <;> simp

lemma planarToComplex_smul (r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (r • p) = r • planarToComplex p := by
  apply Complex.ext <;> simp [Complex.real_smul]

lemma complexToPlanar_add (z w : ℂ) :
    complexToPlanar (z + w) = complexToPlanar z + complexToPlanar w := by
  apply mkPt_ext <;> simp [complexToPlanar]

lemma complexToPlanar_sub (z w : ℂ) :
    complexToPlanar (z - w) = complexToPlanar z - complexToPlanar w := by
  apply mkPt_ext <;> simp [complexToPlanar]

lemma complexToPlanar_smul (r : ℝ) (z : ℂ) :
    complexToPlanar (r • z) = r • complexToPlanar z := by
  apply mkPt_ext <;> simp [complexToPlanar, Complex.real_smul]

lemma cross2D_planarToComplex (p q : EuclideanSpace ℝ (Fin 2)) :
    cross2D (planarToComplex p) (planarToComplex q) = planarCross p q := by
  rw [cross2D_def, planarCross_def]; simp

lemma planarCross_complexToPlanar (z w : ℂ) :
    planarCross (complexToPlanar z) (complexToPlanar w) = cross2D z w := by
  rw [← cross2D_planarToComplex, planarToComplex_complexToPlanar, planarToComplex_complexToPlanar]

lemma mem_segment_planarToComplex_iff {a b p : EuclideanSpace ℝ (Fin 2)} :
    planarToComplex p ∈ segment ℝ (planarToComplex a) (planarToComplex b) ↔
      p ∈ segment ℝ a b := by
  constructor
  · rintro ⟨r, s, hr, hs, hrs, hEq⟩
    refine ⟨r, s, hr, hs, hrs, planarToComplex_injective ?_⟩
    rw [planarToComplex_add, planarToComplex_smul, planarToComplex_smul, hEq]
  · rintro ⟨r, s, hr, hs, hrs, rfl⟩
    exact ⟨r, s, hr, hs, hrs, by
      rw [planarToComplex_add, planarToComplex_smul, planarToComplex_smul]⟩

lemma mem_openSegment_planarToComplex_iff {a b p : EuclideanSpace ℝ (Fin 2)} :
    planarToComplex p ∈ openSegment ℝ (planarToComplex a) (planarToComplex b) ↔
      p ∈ openSegment ℝ a b := by
  constructor
  · rintro ⟨r, s, hr, hs, hrs, hEq⟩
    refine ⟨r, s, hr, hs, hrs, planarToComplex_injective ?_⟩
    rw [planarToComplex_add, planarToComplex_smul, planarToComplex_smul, hEq]
  · rintro ⟨r, s, hr, hs, hrs, rfl⟩
    exact ⟨r, s, hr, hs, hrs, by
      rw [planarToComplex_add, planarToComplex_smul, planarToComplex_smul]⟩

lemma openTriangle_swap (a b c : EuclideanSpace ℝ (Fin 2)) :
    openTriangle a b c = openTriangle b a c := by
  ext p; constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    exact ⟨β, α, γ, hβ, hα, hγ, by linarith, by abel⟩
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    exact ⟨β, α, γ, hβ, hα, hγ, by linarith, by abel⟩

lemma closedTriangle_swap (a b c : EuclideanSpace ℝ (Fin 2)) :
    closedTriangle a b c = closedTriangle b a c := by
  simp only [closedTriangle_eq_convexHull]; congr 1; ext p; simp; tauto

lemma segment_subset_closedTriangle (a b c : EuclideanSpace ℝ (Fin 2)) :
    segment ℝ a b ⊆ closedTriangle a b c := by
  rintro p ⟨r, s, hr, hs, hrs, rfl⟩
  exact mem_closedTriangle_iff.mpr ⟨r, s, 0, hr, hs, le_rfl, by linarith, by simp⟩

lemma segment_subset_closedQuad_ab (a b c d : EuclideanSpace ℝ (Fin 2)) :
    segment ℝ a b ⊆ closedQuad a b c d := by
  have ha : a ∈ closedQuad a b c d := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ closedQuad a b c d := subset_convexHull ℝ _ (by simp)
  exact (convex_convexHull ℝ _).segment_subset ha hb

/-- For a strictly convex CCW triangle `[v₀, v₁, v₂]`, `polyClosed ν [v₀, v₁, v₂]` equals the
image of `closedTriangle` under `planarToComplex`. -/
lemma mem_polyClosed_triangle_iff {V : Type*} {ν : V → ℂ} {v₀ v₁ v₂ : V}
    (hL : IsStrictConvexPoly ν [v₀, v₁, v₂]) (p : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex p ∈ polyClosed ν [v₀, v₁, v₂] ↔
      p ∈ closedTriangle (complexToPlanar (ν v₀)) (complexToPlanar (ν v₁))
        (complexToPlanar (ν v₂)) := by
  let A := complexToPlanar (ν v₀)
  let B := complexToPlanar (ν v₁)
  let C := complexToPlanar (ν v₂)
  constructor
  · intro hp
    have h0 : 0 ≤ cross2D (ν v₁ - ν v₀) (planarToComplex p - ν v₀) := by simpa using hp ⟨0, by simp⟩
    have h1 : 0 ≤ cross2D (ν v₂ - ν v₁) (planarToComplex p - ν v₁) := by simpa using hp ⟨1, by simp⟩
    have h2 : 0 ≤ cross2D (ν v₀ - ν v₂) (planarToComplex p - ν v₂) := by simpa using hp ⟨2, by simp⟩
    have hdet : 0 < cross2D (ν v₁ - ν v₀) (ν v₂ - ν v₀) := by
      simpa using hL.2.2 ⟨0, by simp⟩ ⟨2, by simp⟩ (by simp [Fin.ext_iff]) (by simp)
    have hcomb := cross2D_linear_comb (u := ν v₁ - ν v₀) (v := ν v₂ - ν v₀)
      (w := planarToComplex p - ν v₀) hdet.ne'
    let β := cross2D (planarToComplex p - ν v₀) (ν v₂ - ν v₀) / cross2D (ν v₁ - ν v₀) (ν v₂ - ν v₀)
    let γ := cross2D (ν v₁ - ν v₀) (planarToComplex p - ν v₀) / cross2D (ν v₁ - ν v₀) (ν v₂ - ν v₀)
    let α := 1 - β - γ
    have hβ_num : cross2D (planarToComplex p - ν v₀) (ν v₂ - ν v₀) =
        cross2D (ν v₀ - ν v₂) (planarToComplex p - ν v₂) := by
      simp only [cross2D_def, Complex.sub_re, Complex.sub_im]; ring
    have hα_num : cross2D (ν v₁ - ν v₀) (ν v₂ - ν v₀) -
        cross2D (planarToComplex p - ν v₀) (ν v₂ - ν v₀) -
        cross2D (ν v₁ - ν v₀) (planarToComplex p - ν v₀) =
        cross2D (ν v₂ - ν v₁) (planarToComplex p - ν v₁) := by
      simp only [cross2D_def, Complex.sub_re, Complex.sub_im]; ring
    have hβ0 : 0 ≤ β := div_nonneg (hβ_num ▸ h2) hdet.le
    have hγ0 : 0 ≤ γ := div_nonneg h0 hdet.le
    have hα0 : 0 ≤ α := by
      have : α = cross2D (ν v₂ - ν v₁) (planarToComplex p - ν v₁) /
          cross2D (ν v₁ - ν v₀) (ν v₂ - ν v₀) := by
        dsimp only [α, β, γ]; rw [← hα_num]; field_simp [hdet.ne']
      rw [this]; exact div_nonneg h1 hdet.le
    refine mem_closedTriangle_iff.mpr ⟨α, β, γ, hα0, hβ0, hγ0, by dsimp only [α]; ring, ?_⟩
    apply planarToComplex_injective
    rw [planarToComplex_add, planarToComplex_add, planarToComplex_smul, planarToComplex_smul,
      planarToComplex_smul, planarToComplex_complexToPlanar, planarToComplex_complexToPlanar,
      planarToComplex_complexToPlanar]
    have hp_eq : planarToComplex p = ν v₀ + β • (ν v₁ - ν v₀) + γ • (ν v₂ - ν v₀) := by
      calc planarToComplex p = ν v₀ + (planarToComplex p - ν v₀) := by abel
        _ = ν v₀ + (β • (ν v₁ - ν v₀) + γ • (ν v₂ - ν v₀)) := by rw [← hcomb]
        _ = _ := by abel
    rw [hp_eq]; dsimp only [α]; module
  · intro hp
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := mem_closedTriangle_iff.mp hp
    rw [planarToComplex_add, planarToComplex_add, planarToComplex_smul, planarToComplex_smul,
      planarToComplex_smul, planarToComplex_complexToPlanar, planarToComplex_complexToPlanar,
      planarToComplex_complexToPlanar]
    have h0 : ν v₀ ∈ polyClosed ν [v₀, v₁, v₂] := hL.vertex_mem_polyClosed ⟨0, by simp⟩
    have h1 : ν v₁ ∈ polyClosed ν [v₀, v₁, v₂] := hL.vertex_mem_polyClosed ⟨1, by simp⟩
    have h2 : ν v₂ ∈ polyClosed ν [v₀, v₁, v₂] := hL.vertex_mem_polyClosed ⟨2, by simp⟩
    by_cases hαβ : α + β = 0
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      have hγ1 : γ = 1 := by linarith
      simpa [hα0, hβ0, hγ1] using h2
    · have hab_pos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm hαβ)
      have hab_mem := convex_polyClosed ν [v₀, v₁, v₂] h0 h1
        (div_nonneg hα hab_pos.le) (div_nonneg hβ hab_pos.le) (by field_simp [hab_pos.ne'])
      have htot := convex_polyClosed ν [v₀, v₁, v₂] hab_mem h2 hab_pos.le hγ hsum
      have heq : (α + β) • ((α / (α + β)) • ν v₀ + (β / (α + β)) • ν v₁) + γ • ν v₂ =
          α • ν v₀ + β • ν v₁ + γ • ν v₂ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab_pos.ne',
          mul_div_cancel₀ _ hab_pos.ne']
      rwa [heq] at htot

/-- For a strictly convex CCW quadrilateral `[v₀, v₁, v₂, v₃]`, `polyClosed ν [v₀, v₁, v₂, v₃]`
equals the image of `closedQuad` under `planarToComplex`. -/
lemma mem_polyClosed_quad_iff {V : Type*} {ν : V → ℂ} {v₀ v₁ v₂ v₃ : V}
    (hL : IsStrictConvexPoly ν [v₀, v₁, v₂, v₃]) (p : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex p ∈ polyClosed ν [v₀, v₁, v₂, v₃] ↔
      p ∈ closedQuad (complexToPlanar (ν v₀)) (complexToPlanar (ν v₁))
        (complexToPlanar (ν v₂)) (complexToPlanar (ν v₃)) := by
  let A := complexToPlanar (ν v₀)
  let B := complexToPlanar (ν v₁)
  let C := complexToPlanar (ν v₂)
  let D := complexToPlanar (ν v₃)
  constructor
  · intro hp
    have hnd := hL.2.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨h01, h02, h03⟩, ⟨h12, _⟩, h23⟩
    have h012 : IsStrictConvexPoly ν [v₀, v₁, v₂] := by
      have hpos : 0 < cross2D (ν v₁ - ν v₀) (ν v₂ - ν v₀) := by
        simpa using hL.2.2 ⟨0, by simp⟩ ⟨2, by simp⟩ (by simp [Fin.ext_iff]) (by simp)
      exact isStrictConvexPoly_triangle h01 h12 h02 hpos
    have h023 : IsStrictConvexPoly ν [v₀, v₂, v₃] := by
      have hpos : 0 < cross2D (ν v₂ - ν v₀) (ν v₃ - ν v₀) := by
        have h1 : 0 < cross2D (ν v₀ - ν v₃) (ν v₂ - ν v₃) := by
          simpa using hL.2.2 ⟨3, by simp⟩ ⟨2, by simp⟩ (by simp [Fin.ext_iff]) (by simp)
        have hEq : cross2D (ν v₂ - ν v₀) (ν v₃ - ν v₀) =
            cross2D (ν v₀ - ν v₃) (ν v₂ - ν v₃) := by
          simp only [cross2D_def, Complex.sub_re, Complex.sub_im]; ring
        linarith
      exact isStrictConvexPoly_triangle h02 h23.1 h03 hpos
    by_cases hdiag : 0 ≤ cross2D (ν v₀ - ν v₂) (planarToComplex p - ν v₂)
    · have hp1 : planarToComplex p ∈ polyClosed ν [v₀, v₁, v₂] := by
        intro i; fin_cases i
        · simpa using hp ⟨0, by simp⟩
        · simpa using hp ⟨1, by simp⟩
        · simpa using hdiag
      have ht := (mem_polyClosed_triangle_iff h012 p).mp hp1
      have hsub3 : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {A, B, C, D} := by
        intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> tauto
      exact convexHull_mono hsub3 ht
    · push Not at hdiag
      have hdiag' : 0 ≤ cross2D (ν v₂ - ν v₀) (planarToComplex p - ν v₀) := by
        have : cross2D (ν v₂ - ν v₀) (planarToComplex p - ν v₀) =
            -cross2D (ν v₀ - ν v₂) (planarToComplex p - ν v₂) := by
          simp only [cross2D_def, Complex.sub_re, Complex.sub_im]; ring
        linarith
      have hp2 : planarToComplex p ∈ polyClosed ν [v₀, v₂, v₃] := by
        intro i; fin_cases i
        · simpa using hdiag'
        · simpa using hp ⟨2, by simp⟩
        · simpa using hp ⟨3, by simp⟩
      have ht := (mem_polyClosed_triangle_iff h023 p).mp hp2
      have hsub3 : ({A, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {A, B, C, D} := by
        intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> tauto
      exact convexHull_mono hsub3 ht
  · intro hp
    have hsub : closedQuad A B C D ⊆ {q | planarToComplex q ∈ polyClosed ν [v₀, v₁, v₂, v₃]} := by
      refine convexHull_min ?_ ?_
      · intro q hq
        simp only [mem_insert_iff, mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · simpa [A, planarToComplex_complexToPlanar] using hL.vertex_mem_polyClosed ⟨0, by simp⟩
        · simpa [B, planarToComplex_complexToPlanar] using hL.vertex_mem_polyClosed ⟨1, by simp⟩
        · simpa [C, planarToComplex_complexToPlanar] using hL.vertex_mem_polyClosed ⟨2, by simp⟩
        · simpa [D, planarToComplex_complexToPlanar] using hL.vertex_mem_polyClosed ⟨3, by simp⟩
      · intro x hx y hy a b ha hb hab
        change planarToComplex (a • x + b • y) ∈ polyClosed ν [v₀, v₁, v₂, v₃]
        rw [planarToComplex_add, planarToComplex_smul, planarToComplex_smul]
        exact convex_polyClosed ν [v₀, v₁, v₂, v₃] hx hy ha hb hab
    exact hsub hp

/-- Any strictly convex CCW 4-cycle `[v₀, v₁, v₂, v₃]` satisfies `IsStrictConvexQuad`. -/
lemma isStrictConvexQuad_of_isStrictConvexPoly {V : Type*} {ν : V → ℂ} {v₀ v₁ v₂ v₃ : V}
    (hL : IsStrictConvexPoly ν [v₀, v₁, v₂, v₃]) :
    IsStrictConvexQuad (complexToPlanar (ν v₀)) (complexToPlanar (ν v₁))
      (complexToPlanar (ν v₂)) (complexToPlanar (ν v₃)) := by
  have hcr : ∀ a b c : ℂ, planarCross (complexToPlanar b - complexToPlanar a)
      (complexToPlanar c - complexToPlanar b) = cross2D (b - a) (c - a) := fun a b c ↦ by
    rw [← complexToPlanar_sub, ← complexToPlanar_sub, planarCross_complexToPlanar]
    simp only [cross2D_def, Complex.sub_re, Complex.sub_im]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcr]; simpa using hL.2.2 ⟨0, by simp⟩ ⟨2, by simp⟩ (by simp [Fin.ext_iff]) (by simp)
  · rw [hcr]; simpa using hL.2.2 ⟨1, by simp⟩ ⟨3, by simp⟩ (by simp [Fin.ext_iff]) (by simp)
  · rw [hcr]; simpa using hL.2.2 ⟨2, by simp⟩ ⟨0, by simp⟩ (by simp [Fin.ext_iff]) (by simp)
  · rw [hcr]; simpa using hL.2.2 ⟨3, by simp⟩ ⟨1, by simp⟩ (by simp [Fin.ext_iff]) (by simp)

/-- Any point in the shrunk inner quad `closedQuad B E_δ A F_δ` other than `B` and `A` lies in the
open interior `polyOpen ν [v₀, v₁, v₂, v₃]` of the strictly convex quad `[B, E, A, F]`. -/
lemma mem_polyOpen_of_mem_shrunk_quad {V : Type*} {ν : V → ℂ} {v₀ v₁ v₂ v₃ : V}
    (hL : IsStrictConvexPoly ν [v₀, v₁, v₂, v₃])
    {X : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hX_BA : X ∈ openSegment ℝ (complexToPlanar (ν v₀)) (complexToPlanar (ν v₂)))
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ closedQuad (complexToPlanar (ν v₀))
      ((1 - δ) • X + δ • complexToPlanar (ν v₁))
      (complexToPlanar (ν v₂))
      ((1 - δ) • X + δ • complexToPlanar (ν v₃)))
    (hpB : p ≠ complexToPlanar (ν v₀)) (hpA : p ≠ complexToPlanar (ν v₂)) :
    planarToComplex p ∈ polyOpen ν [v₀, v₁, v₂, v₃] := by
  let B := complexToPlanar (ν v₀)
  let E := complexToPlanar (ν v₁)
  let A := complexToPlanar (ν v₂)
  let F := complexToPlanar (ν v₃)
  let E_δ := (1 - δ) • X + δ • E
  let F_δ := (1 - δ) • X + δ • F
  have hcl : ∀ q ∈ ({B, E, A, F} : Set (EuclideanSpace ℝ (Fin 2))),
      planarToComplex q ∈ polyClosed ν [v₀, v₁, v₂, v₃] := by
    intro q hq; simp only [mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · simpa [B, planarToComplex_complexToPlanar] using hL.vertex_mem_polyClosed ⟨0, by simp⟩
    · simpa [E, planarToComplex_complexToPlanar] using hL.vertex_mem_polyClosed ⟨1, by simp⟩
    · simpa [A, planarToComplex_complexToPlanar] using hL.vertex_mem_polyClosed ⟨2, by simp⟩
    · simpa [F, planarToComplex_complexToPlanar] using hL.vertex_mem_polyClosed ⟨3, by simp⟩
  have hopen_diag : ∀ q ∈ openSegment ℝ B A, planarToComplex q ∈ polyOpen ν [v₀, v₁, v₂, v₃] := by
    rintro q ⟨r, s, hr, hs, hrs, rfl⟩ i
    rw [planarToComplex_add, planarToComplex_smul, planarToComplex_smul,
      planarToComplex_complexToPlanar, planarToComplex_complexToPlanar]
    have hsub : (r • ν v₀ + s • ν v₂) - ν ([v₀, v₁, v₂, v₃][i.val]) =
        r • (ν v₀ - ν ([v₀, v₁, v₂, v₃][i.val])) + s • (ν v₂ - ν ([v₀, v₁, v₂, v₃][i.val])) := by
      have h1 : ν ([v₀, v₁, v₂, v₃][i.val]) = (r + s) • ν ([v₀, v₁, v₂, v₃][i.val]) := by
        rw [hrs, one_smul]
      rw [add_smul] at h1
      calc r • ν v₀ + s • ν v₂ - ν ([v₀, v₁, v₂, v₃][i.val])
          = r • ν v₀ + s • ν v₂ - (r • ν ([v₀, v₁, v₂, v₃][i.val]) +
            s • ν ([v₀, v₁, v₂, v₃][i.val])) := by rw [← h1]
        _ = _ := by simp only [smul_sub]; abel
    rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
    have h0 := hL.vertex_mem_polyClosed ⟨0, by simp⟩ i
    have h2 := hL.vertex_mem_polyClosed ⟨2, by simp⟩ i
    fin_cases i
    · have hp2 := hL.2.2 ⟨0, by simp⟩ ⟨2, by simp⟩ (by simp [Fin.ext_iff]) (by simp)
      exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le h0) (mul_pos hs hp2)
    · have hp0 := hL.2.2 ⟨1, by simp⟩ ⟨0, by simp⟩ (by simp) (by simp)
      exact add_pos_of_pos_of_nonneg (mul_pos hr hp0) (mul_nonneg hs.le h2)
    · have hp0 := hL.2.2 ⟨2, by simp⟩ ⟨0, by simp⟩ (by simp [Fin.ext_iff]) (by simp)
      exact add_pos_of_pos_of_nonneg (mul_pos hr hp0) (mul_nonneg hs.le h2)
    · have hp2 := hL.2.2 ⟨3, by simp⟩ ⟨2, by simp⟩ (by simp [Fin.ext_iff]) (by simp)
      exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le h0) (mul_pos hs hp2)
  have hX_open : planarToComplex X ∈ polyOpen ν [v₀, v₁, v₂, v₃] := hopen_diag X hX_BA
  have hmix : ∀ {x y : EuclideanSpace ℝ (Fin 2)} {a b : ℝ},
      0 < a → 0 ≤ b → a + b = 1 →
      planarToComplex x ∈ polyOpen ν [v₀, v₁, v₂, v₃] →
      planarToComplex y ∈ polyClosed ν [v₀, v₁, v₂, v₃] →
      planarToComplex (a • x + b • y) ∈ polyOpen ν [v₀, v₁, v₂, v₃] := by
    intro x y a b ha hb hab hx hy i
    rw [planarToComplex_add, planarToComplex_smul, planarToComplex_smul]
    have hsub : (a • planarToComplex x + b • planarToComplex y) - ν ([v₀, v₁, v₂, v₃][i.val]) =
        a • (planarToComplex x - ν ([v₀, v₁, v₂, v₃][i.val])) +
        b • (planarToComplex y - ν ([v₀, v₁, v₂, v₃][i.val])) := by
      have h1 : ν ([v₀, v₁, v₂, v₃][i.val]) = (a + b) • ν ([v₀, v₁, v₂, v₃][i.val]) := by
        rw [hab, one_smul]
      rw [add_smul] at h1
      calc a • planarToComplex x + b • planarToComplex y - ν ([v₀, v₁, v₂, v₃][i.val])
          = a • planarToComplex x + b • planarToComplex y -
            (a • ν ([v₀, v₁, v₂, v₃][i.val]) + b • ν ([v₀, v₁, v₂, v₃][i.val])) := by rw [← h1]
        _ = _ := by simp only [smul_sub]; abel
    rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
    exact add_pos_of_pos_of_nonneg (mul_pos ha (hx i)) (mul_nonneg hb (hy i))
  have hEδ_open : planarToComplex E_δ ∈ polyOpen ν [v₀, v₁, v₂, v₃] :=
    hmix (sub_pos.mpr hδ.2) hδ.1.le (by ring) hX_open (hcl E (by simp))
  have hFδ_open : planarToComplex F_δ ∈ polyOpen ν [v₀, v₁, v₂, v₃] :=
    hmix (sub_pos.mpr hδ.2) hδ.1.le (by ring) hX_open (hcl F (by simp))
  have hsub : closedQuad B E_δ A F_δ ⊆
      {q | planarToComplex q ∈ polyOpen ν [v₀, v₁, v₂, v₃] ∨ q = B ∨ q = A} := by
    refine convexHull_min ?_ ?_
    · intro q hq; simp only [mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hEδ_open
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl hFδ_open
    · intro x hx y hy a b ha hb hab
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        simpa [ha0, hb1] using hy
      · by_cases hb0 : b = 0
        · have ha1 : a = 1 := by linarith
          simpa [ha1, hb0] using hx
        · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have hx_cl : planarToComplex x ∈ polyClosed ν [v₀, v₁, v₂, v₃] := by
            rcases hx with h | rfl | rfl
            · exact polyOpen_subset_polyClosed _ _ h
            · exact hcl B (by simp)
            · exact hcl A (by simp)
          have hy_cl : planarToComplex y ∈ polyClosed ν [v₀, v₁, v₂, v₃] := by
            rcases hy with h | rfl | rfl
            · exact polyOpen_subset_polyClosed _ _ h
            · exact hcl B (by simp)
            · exact hcl A (by simp)
          rcases hx with hxO | rfl | rfl
          · exact Or.inl (hmix ha' hb hab hxO hy_cl)
          · rcases hy with hyO | rfl | rfl
            · rw [add_comm]; exact Or.inl (hmix hb' ha (by linarith) hyO hx_cl)
            · exact Or.inr (Or.inl (by rw [← add_smul, hab, one_smul]))
            · exact Or.inl (hopen_diag _ ⟨a, b, ha', hb', hab, rfl⟩)
          · rcases hy with hyO | rfl | rfl
            · rw [add_comm]; exact Or.inl (hmix hb' ha (by linarith) hyO hx_cl)
            · exact Or.inl (hopen_diag _ ⟨b, a, hb', ha', by linarith, by abel⟩)
            · exact Or.inr (Or.inr (by rw [← add_smul, hab, one_smul]))
  rcases hsub hp with hO | hB | hA
  · exact hO
  · exact (hpB hB).elim
  · exact (hpA hA).elim

/-! ### 2. Barycentric 3-Face Collars and Pairwise-Disjoint 4-Face Collars -/

/-- **Barycentric Collars of a Non-Degenerate Triangle**: for `0 < planarCross (b - a) (c - a)`
and barycenter `M = (1/3) • a + (1/3) • b + (1/3) • c`, the three open subtriangles
`openTriangle a b M`, `openTriangle b c M`, `openTriangle c a M` are positively oriented,
contained in `openTriangle a b c`, and pairwise disjoint. -/
theorem triangle_barycentric_collars {a b c : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < planarCross (b - a) (c - a)) :
    let M : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
    (0 < planarCross (b - a) (M - a) ∧
     0 < planarCross (c - b) (M - b) ∧
     0 < planarCross (a - c) (M - c)) ∧
    (openTriangle a b M ⊆ openTriangle a b c ∧
     openTriangle b c M ⊆ openTriangle a b c ∧
     openTriangle c a M ⊆ openTriangle a b c) ∧
    (Disjoint (openTriangle a b M) (openTriangle b c M) ∧
     Disjoint (openTriangle b c M) (openTriangle c a M) ∧
     Disjoint (openTriangle c a M) (openTriangle a b M)) := by
  intro M
  have hcyc1 : planarCross (c - b) (a - b) = planarCross (b - a) (c - a) := by
    simp only [planarCross_def, PiLp.sub_apply]; ring
  have hcyc2 : planarCross (a - c) (b - c) = planarCross (b - a) (c - a) := by
    simp only [planarCross_def, PiLp.sub_apply]; ring
  have hMa : planarCross (b - a) (M - a) = (1 / 3 : ℝ) * planarCross (b - a) (c - a) := by
    dsimp only [M]; simp only [planarCross_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  have hMb : planarCross (c - b) (M - b) = (1 / 3 : ℝ) * planarCross (b - a) (c - a) := by
    dsimp only [M]; simp only [planarCross_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  have hMc : planarCross (a - c) (M - c) = (1 / 3 : ℝ) * planarCross (b - a) (c - a) := by
    dsimp only [M]; simp only [planarCross_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  -- Uniqueness of barycentric coordinates in a non-degenerate triangle!
  have hbary_uniq : ∀ (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ),
      α₁ + β₁ + γ₁ = 1 → α₂ + β₂ + γ₂ = 1 →
      α₁ • a + β₁ • b + γ₁ • c = α₂ • a + β₂ • b + γ₂ • c →
      α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
    intro α₁ β₁ γ₁ α₂ β₂ γ₂ hs1 hs2 hEq
    have hdiff : (β₁ - β₂) • (b - a) + (γ₁ - γ₂) • (c - a) = 0 := by
      have hsub : (α₁ - α₂) • a + (β₁ - β₂) • b + (γ₁ - γ₂) • c = 0 := by
        calc (α₁ - α₂) • a + (β₁ - β₂) • b + (γ₁ - γ₂) • c
            = (α₁ • a + β₁ • b + γ₁ • c) - (α₂ • a + β₂ • b + γ₂ • c) := by module
          _ = 0 := by rw [hEq, sub_self]
      have hα : α₁ - α₂ = -(β₁ - β₂) - (γ₁ - γ₂) := by linarith
      rw [hα] at hsub
      calc (β₁ - β₂) • (b - a) + (γ₁ - γ₂) • (c - a)
          = (-(β₁ - β₂) - (γ₁ - γ₂)) • a + (β₁ - β₂) • b + (γ₁ - γ₂) • c := by module
        _ = 0 := hsub
    have hγ : γ₁ = γ₂ := by
      have h0 : planarCross (b - a) ((β₁ - β₂) • (b - a) + (γ₁ - γ₂) • (c - a)) = 0 := by
        rw [hdiff, planarCross_zero_right]
      rw [planarCross_add_right, planarCross_smul_right, planarCross_smul_right,
        planarCross_self, mul_zero, zero_add] at h0
      linarith [(mul_eq_zero.mp h0).resolve_right hpos.ne']
    have hβ : β₁ = β₂ := by
      have h0 : planarCross ((β₁ - β₂) • (b - a) + (γ₁ - γ₂) • (c - a)) (c - a) = 0 := by
        rw [hdiff, planarCross_zero_left]
      rw [planarCross_add_left, planarCross_smul_left, planarCross_smul_left,
        planarCross_self, mul_zero, add_zero] at h0
      linarith [(mul_eq_zero.mp h0).resolve_right hpos.ne']
    exact ⟨by linarith, hβ, hγ⟩
  have hrep_ab : ∀ p ∈ openTriangle a b M,
      ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        w₂ < w₀ ∧ w₂ < w₁ ∧ p = w₀ • a + w₁ • b + w₂ • c := by
    rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    refine ⟨α + γ / 3, β + γ / 3, γ / 3, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, ?_⟩
    dsimp only [M]; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hrep_bc : ∀ p ∈ openTriangle b c M,
      ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        w₀ < w₁ ∧ w₀ < w₂ ∧ p = w₀ • a + w₁ • b + w₂ • c := by
    rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    refine ⟨γ / 3, α + γ / 3, β + γ / 3, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, ?_⟩
    dsimp only [M]; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hrep_ca : ∀ p ∈ openTriangle c a M,
      ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        w₁ < w₂ ∧ w₁ < w₀ ∧ p = w₀ • a + w₁ • b + w₂ • c := by
    rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    refine ⟨β + γ / 3, γ / 3, α + γ / 3, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, ?_⟩
    dsimp only [M]; apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  refine ⟨⟨by linarith, by linarith, by linarith⟩,
    ⟨fun p hp ↦ by obtain ⟨w0, w1, w2, h0, h1, h2, hs, -, -, rfl⟩ := hrep_ab p hp
                   exact ⟨w0, w1, w2, h0, h1, h2, hs, rfl⟩,
     fun p hp ↦ by obtain ⟨w0, w1, w2, h0, h1, h2, hs, -, -, rfl⟩ := hrep_bc p hp
                   exact ⟨w0, w1, w2, h0, h1, h2, hs, rfl⟩,
     fun p hp ↦ by obtain ⟨w0, w1, w2, h0, h1, h2, hs, -, -, rfl⟩ := hrep_ca p hp
                   exact ⟨w0, w1, w2, h0, h1, h2, hs, rfl⟩⟩,
    ⟨Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
        obtain ⟨u0, u1, u2, -, -, -, hs1, hu, -, hEq1⟩ := hrep_ab p hp1
        obtain ⟨v0, v1, v2, -, -, -, hs2, -, hv, hEq2⟩ := hrep_bc p hp2
        obtain ⟨rfl, rfl, rfl⟩ := hbary_uniq u0 u1 u2 v0 v1 v2 hs1 hs2 (hEq1.symm.trans hEq2)
        linarith,
     Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
        obtain ⟨u0, u1, u2, -, -, -, hs1, hu, -, hEq1⟩ := hrep_bc p hp1
        obtain ⟨v0, v1, v2, -, -, -, hs2, -, hv, hEq2⟩ := hrep_ca p hp2
        obtain ⟨rfl, rfl, rfl⟩ := hbary_uniq u0 u1 u2 v0 v1 v2 hs1 hs2 (hEq1.symm.trans hEq2)
        linarith,
     Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
        obtain ⟨u0, u1, u2, -, -, -, hs1, hu, -, hEq1⟩ := hrep_ca p hp1
        obtain ⟨v0, v1, v2, -, -, -, hs2, -, hv, hEq2⟩ := hrep_ab p hp2
        obtain ⟨rfl, rfl, rfl⟩ := hbary_uniq u0 u1 u2 v0 v1 v2 hs1 hs2 (hEq1.symm.trans hEq2)
        linarith⟩⟩

/-- **Pairwise Disjointness and Interiority of the Four Quadrilateral Collars**: in a strictly
convex CCW quadrilateral `B E A F` with diagonal intersection `X` and `δ ∈ (0, 1)`, the four open
collar triangles `openTriangle B E E_δ`, `openTriangle E A E_δ`, `openTriangle A F F_δ`, and
`openTriangle F B F_δ` are pairwise disjoint and each maps into `polyOpen ν [v₀, v₁, v₂, v₃]`. -/
theorem quad_four_collars_disjoint {V : Type*} {ν : V → ℂ} {v₀ v₁ v₂ v₃ : V}
    (hL : IsStrictConvexPoly ν [v₀, v₁, v₂, v₃])
    {X : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hX_BA : X ∈ openSegment ℝ (complexToPlanar (ν v₀)) (complexToPlanar (ν v₂)))
    (hX_EF : X ∈ openSegment ℝ (complexToPlanar (ν v₁)) (complexToPlanar (ν v₃))) :
    let B := complexToPlanar (ν v₀)
    let E := complexToPlanar (ν v₁)
    let A := complexToPlanar (ν v₂)
    let F := complexToPlanar (ν v₃)
    let E_δ := (1 - δ) • X + δ • E
    let F_δ := (1 - δ) • X + δ • F
    let T0 := openTriangle B E E_δ
    let T1 := openTriangle E A E_δ
    let T2 := openTriangle A F F_δ
    let T3 := openTriangle F B F_δ
    (∀ p ∈ T0 ∪ T1 ∪ T2 ∪ T3, planarToComplex p ∈ polyOpen ν [v₀, v₁, v₂, v₃]) ∧
    Disjoint T0 T1 ∧ Disjoint T0 T2 ∧ Disjoint T0 T3 ∧
    Disjoint T1 T2 ∧ Disjoint T1 T3 ∧ Disjoint T2 T3 := by
  intro B E A F E_δ F_δ T0 T1 T2 T3
  have hQ := isStrictConvexQuad_of_isStrictConvexPoly hL
  -- Every point of `T0, T1, T2, T3` has a positive weight on `E_δ` or `F_δ` (`∈ polyOpen`)!
  have hEδ_open : planarToComplex E_δ ∈ polyOpen ν [v₀, v₁, v₂, v₃] := by
    have hEδ_mem : E_δ ∈ closedQuad B E_δ A F_δ := subset_convexHull ℝ _ (by simp)
    have hEδ_ne_B : E_δ ≠ B := by
      have hcr : 0 < planarCross (E - B) (E_δ - B) :=
        (quad_four_empty_collars hQ hX_BA hX_EF hδ).1.1
      intro hEq; rw [hEq, sub_self, planarCross_zero_right] at hcr; linarith
    have hEδ_ne_A : E_δ ≠ A := by
      have hcr : 0 < planarCross (A - E) (E_δ - E) :=
        (quad_four_empty_collars hQ hX_BA hX_EF hδ).2.1.1
      intro hEq; rw [hEq, planarCross_self] at hcr; linarith
    exact mem_polyOpen_of_mem_shrunk_quad hL hδ hX_BA hEδ_mem hEδ_ne_B hEδ_ne_A
  have hFδ_open : planarToComplex F_δ ∈ polyOpen ν [v₀, v₁, v₂, v₃] := by
    have hFδ_mem : F_δ ∈ closedQuad B E_δ A F_δ := subset_convexHull ℝ _ (by simp)
    have hFδ_ne_B : F_δ ≠ B := by
      have hcr : 0 < planarCross (B - F) (F_δ - F) :=
        (quad_four_empty_collars hQ hX_BA hX_EF hδ).2.2.2.1
      intro hEq; rw [hEq, planarCross_self] at hcr; linarith
    have hFδ_ne_A : F_δ ≠ A := by
      have hcr : 0 < planarCross (F - A) (F_δ - A) :=
        (quad_four_empty_collars hQ hX_BA hX_EF hδ).2.2.1.1
      intro hEq; rw [hEq, sub_self, planarCross_zero_right] at hcr; linarith
    exact mem_polyOpen_of_mem_shrunk_quad hL hδ hX_BA hFδ_mem hFδ_ne_B hFδ_ne_A
  have htri_open : ∀ (x y z : EuclideanSpace ℝ (Fin 2)),
      planarToComplex x ∈ polyClosed ν [v₀, v₁, v₂, v₃] →
      planarToComplex y ∈ polyClosed ν [v₀, v₁, v₂, v₃] →
      planarToComplex z ∈ polyOpen ν [v₀, v₁, v₂, v₃] →
      ∀ p ∈ openTriangle x y z, planarToComplex p ∈ polyOpen ν [v₀, v₁, v₂, v₃] := by
    rintro x y z hx hy hz p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ i
    rw [planarToComplex_add, planarToComplex_add, planarToComplex_smul, planarToComplex_smul,
      planarToComplex_smul]
    have hsub : (α • planarToComplex x + β • planarToComplex y + γ • planarToComplex z) -
        ν ([v₀, v₁, v₂, v₃][i.val]) =
        α • (planarToComplex x - ν ([v₀, v₁, v₂, v₃][i.val])) +
        β • (planarToComplex y - ν ([v₀, v₁, v₂, v₃][i.val])) +
        γ • (planarToComplex z - ν ([v₀, v₁, v₂, v₃][i.val])) := by
      have h1 : ν ([v₀, v₁, v₂, v₃][i.val]) = (α + β + γ) • ν ([v₀, v₁, v₂, v₃][i.val]) := by
        rw [hsum, one_smul]
      rw [add_smul, add_smul] at h1
      calc α • planarToComplex x + β • planarToComplex y + γ • planarToComplex z -
            ν ([v₀, v₁, v₂, v₃][i.val])
          = α • planarToComplex x + β • planarToComplex y + γ • planarToComplex z -
            (α • ν ([v₀, v₁, v₂, v₃][i.val]) + β • ν ([v₀, v₁, v₂, v₃][i.val]) +
              γ • ν ([v₀, v₁, v₂, v₃][i.val])) := by rw [← h1]
        _ = _ := by simp only [smul_sub]; abel
    rw [hsub, cross2D_add_right, cross2D_add_right, cross2D_smul_right, cross2D_smul_right,
      cross2D_smul_right]
    have h1 := mul_nonneg hα.le (hx i)
    have h2 := mul_nonneg hβ.le (hy i)
    have h3 := mul_pos hγ (hz i)
    linarith
  have hB_cl : planarToComplex B ∈ polyClosed ν [v₀, v₁, v₂, v₃] := by
    simpa [B, planarToComplex_complexToPlanar] using hL.vertex_mem_polyClosed ⟨0, by simp⟩
  have hE_cl : planarToComplex E ∈ polyClosed ν [v₀, v₁, v₂, v₃] := by
    simpa [E, planarToComplex_complexToPlanar] using hL.vertex_mem_polyClosed ⟨1, by simp⟩
  have hA_cl : planarToComplex A ∈ polyClosed ν [v₀, v₁, v₂, v₃] := by
    simpa [A, planarToComplex_complexToPlanar] using hL.vertex_mem_polyClosed ⟨2, by simp⟩
  have hF_cl : planarToComplex F ∈ polyClosed ν [v₀, v₁, v₂, v₃] := by
    simpa [F, planarToComplex_complexToPlanar] using hL.vertex_mem_polyClosed ⟨3, by simp⟩
  -- Line `BA` separates `{T0, T1}` (`cross (A - B) (p - B) < 0`) from `{T2, T3}` (`> 0`).
  -- Line `EF` separates `{T0, T3}` (`cross (F - E) (p - E) > 0`) from `{T1, T2}` (`< 0`).
  have hBA_E : planarCross (A - B) (E - B) < 0 := by
    have : planarCross (A - B) (E - B) = -planarCross (E - B) (A - E) := by
      simp only [planarCross_def, PiLp.sub_apply]; ring
    linarith [hQ.1]
  have hBA_F : 0 < planarCross (A - B) (F - B) := by
    have : planarCross (A - B) (F - B) = planarCross (F - A) (B - F) := by
      simp only [planarCross_def, PiLp.sub_apply]; ring
    linarith [hQ.2.2.1]
  have hEF_B : 0 < planarCross (F - E) (B - E) := by
    have : planarCross (F - E) (B - E) = planarCross (B - F) (E - B) := by
      simp only [planarCross_def, PiLp.sub_apply]; ring
    linarith [hQ.2.2.2]
  have hEF_A : planarCross (F - E) (A - E) < 0 := by
    have : planarCross (F - E) (A - E) = -planarCross (A - E) (F - A) := by
      simp only [planarCross_def, PiLp.sub_apply]; ring
    linarith [hQ.2.1]
  obtain ⟨r₁, r₂, _, _, hr12, hX_eq1⟩ := hX_BA
  obtain ⟨s₁, s₂, _, _, hs12, hX_eq2⟩ := hX_EF
  have hBA_X : planarCross (A - B) (X - B) = 0 := by
    have hsub : r₁ • B + r₂ • A - B = r₂ • (A - B) := by
      have : B = (r₁ + r₂) • B := by rw [hr12, one_smul]
      rw [add_smul] at this
      calc r₁ • B + r₂ • A - B = r₁ • B + r₂ • A - (r₁ • B + r₂ • B) := by rw [← this]
        _ = r₂ • (A - B) := by module
    rw [← hX_eq1, hsub, planarCross_smul_right, planarCross_self, mul_zero]
  have hEF_X : planarCross (F - E) (X - E) = 0 := by
    have hsub : s₁ • E + s₂ • F - E = s₂ • (F - E) := by
      have : E = (s₁ + s₂) • E := by rw [hs12, one_smul]
      rw [add_smul] at this
      calc s₁ • E + s₂ • F - E = s₁ • E + s₂ • F - (s₁ • E + s₂ • E) := by rw [← this]
        _ = s₂ • (F - E) := by module
    rw [← hX_eq2, hsub, planarCross_smul_right, planarCross_self, mul_zero]
  have hBA_Eδ : planarCross (A - B) (E_δ - B) < 0 := by
    have hsub : E_δ - B = (1 - δ) • (X - B) + δ • (E - B) := by
      dsimp only [E_δ]; module
    rw [hsub, planarCross_add_right, planarCross_smul_right, planarCross_smul_right, hBA_X,
      mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg hδ.1 hBA_E
  have hBA_Fδ : 0 < planarCross (A - B) (F_δ - B) := by
    have hsub : F_δ - B = (1 - δ) • (X - B) + δ • (F - B) := by
      dsimp only [F_δ]; module
    rw [hsub, planarCross_add_right, planarCross_smul_right, planarCross_smul_right, hBA_X,
      mul_zero, zero_add]
    exact mul_pos hδ.1 hBA_F
  have hEF_Eδ : planarCross (F - E) (E_δ - E) = 0 := by
    have hsub : E_δ - E = (1 - δ) • (X - E) := by dsimp only [E_δ]; module
    rw [hsub, planarCross_smul_right, hEF_X, mul_zero]
  have hEF_Fδ : planarCross (F - E) (F_δ - E) = 0 := by
    have hsub : F_δ - E = (1 - δ) • (X - E) + δ • (F - E) := by dsimp only [F_δ]; module
    rw [hsub, planarCross_add_right, planarCross_smul_right, planarCross_smul_right, hEF_X,
      planarCross_self, mul_zero, mul_zero, add_zero]
  have hcross_tri : ∀ (u p₀ x y z p : EuclideanSpace ℝ (Fin 2)) (α β γ : ℝ),
      α + β + γ = 1 → p = α • x + β • y + γ • z →
      planarCross u (p - p₀) =
        α * planarCross u (x - p₀) + β * planarCross u (y - p₀) + γ * planarCross u (z - p₀) := by
    intro u p₀ x y z p α β γ hsum rfl
    have hsub : α • x + β • y + γ • z - p₀ = α • (x - p₀) + β • (y - p₀) + γ • (z - p₀) := by
      have : p₀ = (α + β + γ) • p₀ := by rw [hsum, one_smul]
      rw [add_smul, add_smul] at this
      calc α • x + β • y + γ • z - p₀
          = α • x + β • y + γ • z - (α • p₀ + β • p₀ + γ • p₀) := by rw [← this]
        _ = _ := by module
    rw [hsub, planarCross_add_right, planarCross_add_right, planarCross_smul_right,
      planarCross_smul_right, planarCross_smul_right]
  have hT0_BA : ∀ p ∈ T0, planarCross (A - B) (p - B) < 0 := by
    rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    rw [hcross_tri (A - B) B B E E_δ _ α β γ hsum rfl, sub_self, planarCross_zero_right, mul_zero,
      zero_add]
    nlinarith
  have hT1_BA : ∀ p ∈ T1, planarCross (A - B) (p - B) < 0 := by
    rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    rw [hcross_tri (A - B) B E A E_δ _ α β γ hsum rfl, planarCross_self, mul_zero, add_zero]
    nlinarith
  have hT2_BA : ∀ p ∈ T2, 0 < planarCross (A - B) (p - B) := by
    rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    rw [hcross_tri (A - B) B A F F_δ _ α β γ hsum rfl, planarCross_self, mul_zero, zero_add]
    nlinarith
  have hT3_BA : ∀ p ∈ T3, 0 < planarCross (A - B) (p - B) := by
    rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    rw [hcross_tri (A - B) B F B F_δ _ α β γ hsum rfl, sub_self, planarCross_zero_right, mul_zero,
      add_zero]
    nlinarith
  have hT0_EF : ∀ p ∈ T0, 0 < planarCross (F - E) (p - E) := by
    rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    rw [hcross_tri (F - E) E B E E_δ _ α β γ hsum rfl, sub_self, planarCross_zero_right,
      hEF_Eδ, mul_zero, mul_zero, add_zero, add_zero]
    exact mul_pos hα hEF_B
  have hT1_EF : ∀ p ∈ T1, planarCross (F - E) (p - E) < 0 := by
    rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    rw [hcross_tri (F - E) E E A E_δ _ α β γ hsum rfl, sub_self, planarCross_zero_right,
      hEF_Eδ, mul_zero, mul_zero, zero_add, add_zero]
    exact mul_neg_of_pos_of_neg hβ hEF_A
  have hT2_EF : ∀ p ∈ T2, planarCross (F - E) (p - E) < 0 := by
    rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    rw [hcross_tri (F - E) E A F F_δ _ α β γ hsum rfl, planarCross_self, hEF_Fδ,
      mul_zero, mul_zero, add_zero, add_zero]
    exact mul_neg_of_pos_of_neg hα hEF_A
  have hT3_EF : ∀ p ∈ T3, 0 < planarCross (F - E) (p - E) := by
    rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    rw [hcross_tri (F - E) E F B F_δ _ α β γ hsum rfl, planarCross_self, hEF_Fδ,
      mul_zero, mul_zero, zero_add, add_zero]
    exact mul_pos hβ hEF_B
  refine ⟨fun p hp ↦ ?_,
    Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [hT0_EF p h1, hT1_EF p h2],
    Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [hT0_BA p h1, hT2_BA p h2],
    Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [hT0_BA p h1, hT3_BA p h2],
    Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [hT1_BA p h1, hT2_BA p h2],
    Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [hT1_BA p h1, hT3_BA p h2],
    Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [hT2_EF p h1, hT3_EF p h2]⟩
  rcases hp with ((h | h) | h) | h
  · exact htri_open B E E_δ hB_cl hE_cl hEδ_open p h
  · exact htri_open E A E_δ hE_cl hA_cl hEδ_open p h
  · exact htri_open A F F_δ hA_cl hF_cl hFδ_open p h
  · exact htri_open F B F_δ hF_cl hB_cl hFδ_open p h

/-! ### 3. General 1-Planarity Criterion for Cubic Bézier Drawings -/

/-- Image of `D.toPath h` on `Ioo (0 : I) 1` matches
`planarToComplex '' ((D.edgeCurve h).eval '' Ioo 0 1)`. -/
lemma toPath_image_Ioo {V : Type*} {G : SimpleGraph V} (D : CubicBezierDrawing G)
    {u v : V} (h : G.Adj u v) :
    D.toPath h '' Ioo (0 : I) 1 =
      planarToComplex '' ((D.edgeCurve h).eval '' Ioo (0 : ℝ) 1) := by
  ext z; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨(D.edgeCurve h).eval (t : ℝ), ⟨(t : ℝ), ⟨ht0, ht1⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ⟨ht0, ht1⟩, rfl⟩, rfl⟩
    exact ⟨⟨t, ht0.le, ht1.le⟩, ⟨ht0, ht1⟩, rfl⟩

/-- **General 1-Planarity Criterion**: a `CubicBezierDrawing G` with injective vertex positions,
simple edge curves avoiding all vertices on `(0, 1)`, no crossings between incident edges, at most
one crossing point per pair of edges, and at most one crossing partner per edge is `1`-planar. -/
theorem isOnePlanar_of_at_most_one_crossing {V : Type*} {G : SimpleGraph V}
    (D : CubicBezierDrawing G)
    (hpos : Function.Injective D.pos)
    (hsimp : ∀ ⦃u v : V⦄ (h : G.Adj u v), (D.edgeCurve h).IsSimple)
    (hvert : ∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V),
      ∀ t ∈ Ioo (0 : ℝ) 1, (D.edgeCurve h).eval t ≠ D.pos w)
    (hadj_disj : ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') → (∃ w, w ∈ s(u, v) ∧ w ∈ s(u', v')) →
      ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
        (D.edgeCurve h).eval t₁ ≠ (D.edgeCurve h').eval t₂)
    (huniq_pt : ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') →
      ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
      ∀ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s₂ ∈ Ioo (0 : ℝ) 1,
        (D.edgeCurve h).eval t₁ = (D.edgeCurve h').eval t₂ →
        (D.edgeCurve h).eval s₁ = (D.edgeCurve h').eval s₂ →
        (D.edgeCurve h).eval t₁ = (D.edgeCurve h).eval s₁)
    (huniq_edge : ∀ ⦃u v u₁ v₁ u₂ v₂ : V⦄ (h : G.Adj u v) (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      s(u, v) ≠ s(u₁, v₁) → s(u, v) ≠ s(u₂, v₂) →
      (∃ t ∈ Ioo (0 : ℝ) 1, ∃ t₁ ∈ Ioo (0 : ℝ) 1,
        (D.edgeCurve h).eval t = (D.edgeCurve h₁).eval t₁) →
      (∃ s ∈ Ioo (0 : ℝ) 1, ∃ t₂ ∈ Ioo (0 : ℝ) 1,
        (D.edgeCurve h).eval s = (D.edgeCurve h₂).eval t₂) →
      s(u₁, v₁) = s(u₂, v₂)) :
    D.IsOnePlanar := by
  rw [CubicBezierDrawing.isOnePlanar_iff, SimpleGraph.isKPlanarDrawing_iff]
  have hgood : G.IsGoodDrawing (planarToComplex ∘ D.pos) D.toPath := by
    rw [SimpleGraph.isGoodDrawing_iff]
    refine ⟨planarToComplex_injective.comp hpos, ?_, ?_, ?_, ?_⟩
    · intro u v h t₁ t₂ hEq
      have h1 : (D.edgeCurve h).eval (t₁ : ℝ) = (D.edgeCurve h).eval (t₂ : ℝ) :=
        planarToComplex_injective hEq
      exact Subtype.ext (hsimp h t₁.2 t₂.2 h1)
    · intro u v h
      ext z; constructor
      · rintro ⟨t, rfl⟩
        refine ⟨⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, by linarith [t.2.1]⟩, ?_⟩
        change planarToComplex ((D.edgeCurve h).eval (1 - (t : ℝ))) =
          planarToComplex ((D.edgeCurve h.symm).eval (t : ℝ))
        rw [D.symm_curve h, CubicBezier.eval_reverse]
      · rintro ⟨t, rfl⟩
        refine ⟨⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, by linarith [t.2.1]⟩, ?_⟩
        change planarToComplex ((D.edgeCurve h.symm).eval (1 - (t : ℝ))) =
          planarToComplex ((D.edgeCurve h).eval (t : ℝ))
        rw [D.symm_curve h, CubicBezier.eval_reverse, sub_sub_cancel]
    · intro u v h w hz
      rw [toPath_image_Ioo] at hz
      rcases hz with ⟨_, ⟨t, ht, rfl⟩, hEq⟩
      exact hvert h w t ht (planarToComplex_injective hEq)
    · intro u v u' v' h h' hne hsh
      rw [toPath_image_Ioo, toPath_image_Ioo]
      refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      rcases hz1 with ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩
      rcases hz2 with ⟨_, ⟨t₂, ht₂, rfl⟩, hEq⟩
      exact hadj_disj h h' hne hsh t₁ ht₁ t₂ ht₂ (planarToComplex_injective hEq.symm)
  have hsimple : G.IsSimpleDrawing (planarToComplex ∘ D.pos) D.toPath := by
    rw [SimpleGraph.isSimpleDrawing_iff]
    refine ⟨hgood, ?_, ?_⟩
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
      apply Set.Subsingleton.finite
      intro z₁ hz₁ z₂ hz₂
      rw [toPath_image_Ioo, toPath_image_Ioo] at hz₁ hz₂
      rcases hz₁.1 with ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩
      rcases hz₁.2 with ⟨_, ⟨t₂, ht₂, rfl⟩, hEq1⟩
      rcases hz₂.1 with ⟨_, ⟨s₁, hs₁, rfl⟩, rfl⟩
      rcases hz₂.2 with ⟨_, ⟨s₂, hs₂, rfl⟩, hEq2⟩
      exact congrArg planarToComplex (huniq_pt h₁ h₂ hne t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂
        (planarToComplex_injective hEq1.symm) (planarToComplex_injective hEq2.symm))
    · intro u₁ v₁ u₂ v₂ u₃ v₃ h₁ h₂ h₃ h12 h13 h23
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨⟨hz1, hz2⟩, hz3⟩
      rw [toPath_image_Ioo] at hz1 hz2 hz3
      rcases hz1 with ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩
      rcases hz2 with ⟨_, ⟨t₂, ht₂, rfl⟩, hEq2⟩
      rcases hz3 with ⟨_, ⟨t₃, ht₃, rfl⟩, hEq3⟩
      exact h23 (huniq_edge h₁ h₂ h₃ h12 h13
        ⟨t₁, ht₁, t₂, ht₂, planarToComplex_injective hEq2.symm⟩
        ⟨t₁, ht₁, t₃, ht₃, planarToComplex_injective hEq3.symm⟩)
  refine ⟨hsimple, fun e _ ↦ ?_⟩
  rw [SimpleGraph.edgeCrossingCount_def]
  have hss : {q : Sym2 (Sym2 V) × ℂ |
      (∃ u v u' v', ∃ (h : G.Adj u v) (h' : G.Adj u' v'),
        q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
        q.2 ∈ (D.toPath h '' Ioo (0 : I) 1) ∩ (D.toPath h' '' Ioo (0 : I) 1)) ∧
      e ∈ q.1}.Subsingleton := by
    rintro ⟨p₁, z₁⟩ ⟨⟨u₁, v₁, a₁, b₁, hu1, ha1, rfl, hne1, hz1⟩, he1⟩
           ⟨p₂, z₂⟩ ⟨⟨u₂, v₂, a₂, b₂, hu2, ha2, rfl, hne2, hz2⟩, he2⟩
    -- Normalize both crossing pairs so `e` is the first edge in each!
    have hnorm : ∀ {x y w z : V} (hxy : G.Adj x y) (hwz : G.Adj w z) (p : ℂ),
        s(x, y) ≠ s(w, z) → p ∈ (D.toPath hxy '' Ioo (0 : I) 1) ∩ (D.toPath hwz '' Ioo (0 : I) 1) →
        e ∈ s(s(x, y), s(w, z)) →
        ∃ (x' y' w' z' : V) (h1 : G.Adj x' y') (h2 : G.Adj w' z'),
          s(x', y') = e ∧ s(s(x, y), s(w, z)) = s(e, s(w', z')) ∧ s(x', y') ≠ s(w', z') ∧
          ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ t₂ ∈ Ioo (0 : ℝ) 1,
            (D.edgeCurve h1).eval t₁ = (D.edgeCurve h2).eval t₂ ∧
            p = planarToComplex ((D.edgeCurve h1).eval t₁) := by
      intro x y w z hxy hwz p hne hp he
      rw [toPath_image_Ioo, toPath_image_Ioo] at hp
      rcases hp.1 with ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩
      rcases hp.2 with ⟨_, ⟨t₂, ht₂, rfl⟩, hEq⟩
      have hEq' := planarToComplex_injective hEq.symm
      rcases Sym2.mem_iff.mp he with rfl | rfl
      · exact ⟨x, y, w, z, hxy, hwz, rfl, rfl, hne, t₁, ht₁, t₂, ht₂, hEq', rfl⟩
      · exact ⟨w, z, x, y, hwz, hxy, rfl, Sym2.eq_swap, hne.symm, t₂, ht₂, t₁, ht₁, hEq'.symm,
          congrArg planarToComplex hEq'⟩
    obtain ⟨x₁, y₁, w₁, z₁', h1a, h1b, he1_eq, hp1_eq, hne1', t₁, ht₁, r₁, hr₁, hEq1, hz1_eq⟩ :=
      hnorm hu1 ha1 z₁ hne1 hz1 he1
    obtain ⟨x₂, y₂, w₂, z₂', h2a, h2b, he2_eq, hp2_eq, hne2', t₂, ht₂, r₂, hr₂, hEq2, hz2_eq⟩ :=
      hnorm hu2 ha2 z₂ hne2 hz2 he2
    have halign : ∃ t₂' ∈ Ioo (0 : ℝ) 1,
        (D.edgeCurve h1a).eval t₂' = (D.edgeCurve h2a).eval t₂ := by
      have hs : s(x₁, y₁) = s(x₂, y₂) := he1_eq.trans he2_eq.symm
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t₂, ht₂, rfl⟩
      · refine ⟨1 - t₂, ⟨sub_pos.mpr ht₂.2, by linarith [ht₂.1]⟩, ?_⟩
        rw [show h1a = h2a.symm from rfl, D.symm_curve h2a,
          CubicBezier.eval_reverse, sub_sub_cancel]
    obtain ⟨t₂', ht₂', ht2_eq⟩ := halign
    have hpartner_eq : s(w₁, z₁') = s(w₂, z₂') :=
      huniq_edge h1a h1b h2b hne1' (by rw [he1_eq, ← he2_eq]; exact hne2')
        ⟨t₁, ht₁, r₁, hr₁, hEq1⟩ ⟨t₂', ht₂', r₂, hr₂, ht2_eq.trans hEq2⟩
    have halign_b : ∃ r₂' ∈ Ioo (0 : ℝ) 1,
        (D.edgeCurve h1b).eval r₂' = (D.edgeCurve h2b).eval r₂ := by
      rcases Sym2.eq_iff.mp hpartner_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨r₂, hr₂, rfl⟩
      · refine ⟨1 - r₂, ⟨sub_pos.mpr hr₂.2, by linarith [hr₂.1]⟩, ?_⟩
        rw [show h1b = h2b.symm from rfl, D.symm_curve h2b,
          CubicBezier.eval_reverse, sub_sub_cancel]
    obtain ⟨r₂', hr₂', hr2_eq⟩ := halign_b
    apply Prod.ext
    · rw [hp1_eq, hp2_eq, hpartner_eq]
    · rw [hz1_eq, hz2_eq, ← ht2_eq]
      exact congrArg planarToComplex
        (huniq_pt h1a h1b hne1' t₁ ht₁ r₁ hr₁ t₂' ht₂' r₂' hr₂' hEq1
          (ht2_eq.trans (hEq2.trans hr2_eq.symm)))
  by_cases hne : {q : Sym2 (Sym2 V) × ℂ |
      (∃ u v u' v', ∃ (h : G.Adj u v) (h' : G.Adj u' v'),
        q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
        q.2 ∈ (D.toPath h '' Ioo (0 : I) 1) ∩ (D.toPath h' '' Ioo (0 : I) 1)) ∧
      e ∈ q.1}.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hne
    have hsub : _ ⊆ ({q₀} : Set _) := fun q hq ↦ Set.mem_singleton_iff.mpr (hss hq hq₀)
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton q₀)).trans (by simp)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; omega

/-- Any regular `CubicBezierDrawing` on a finite graph has a uniform finite curvature bound. -/
theorem CubicBezierDrawing.IsRegular.exists_curvature_bound {V : Type*} [Finite V]
    {G : SimpleGraph V} {D : CubicBezierDrawing G} (hreg : D.IsRegular) :
    ∃ K : ℝ, D.HasCurvatureBound K := by
  classical
  let _ := Fintype.ofFinite V
  let bound : V × V → ℝ := fun p ↦
    if h : G.Adj p.1 p.2 then ((hreg h).exists_curvature_bound).choose else 0
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    let K₀ : ℝ := Finset.univ.sup' ⟨(v₀, v₀), Finset.mem_univ _⟩ (fun p : V × V ↦ max 0 (bound p))
    refine ⟨K₀, ?_, fun u v huv t ht ↦ ?_⟩
    · exact le_trans (le_max_left 0 _)
        (Finset.le_sup' (f := fun p : V × V ↦ max 0 (bound p)) (Finset.mem_univ (v₀, v₀)))
    · have hspec := ((hreg huv).exists_curvature_bound).choose_spec
      have hle : bound (u, v) ≤ K₀ := by
        calc bound (u, v) ≤ max 0 (bound (u, v)) := le_max_right _ _
          _ ≤ K₀ := Finset.le_sup' (f := fun p : V × V ↦ max 0 (bound p)) (Finset.mem_univ (u, v))
      have hb_eq : bound (u, v) = ((hreg huv).exists_curvature_bound).choose := by
        dsimp only [bound]; simp only [huv, ↓reduceDIte]
      exact (hspec.2 t ht).trans (hb_eq ▸ hle)
  · refine ⟨0, le_rfl, fun u _ _ _ _ ↦ (hV ⟨u⟩).elim⟩

end GeometryBridge

end Papers.arxiv_2410_12083
