module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Jaber, Shachar Lovett, Anthony
   Ostuni, "Strong Bounds for Skew-Corner-Free Sets", arXiv:2404.07380,
   https://arxiv.org/abs/2404.07380. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BohrConvolution
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Combinatorics.Additive.Corner.Defs

import Mathlib.Algebra.Order.Chebyshev

/-!
# Definitions, Shift Invariance, Skew-Corner Counting, and Norm Helpers

This module introduces the foundational definitions and background lemmas for `arXiv:2404.07380`
on finite additive abelian groups `G`, built on top of `PaperLib.Combinatorics.Additive`
(`AddChar.indicatorFun`, `AddChar.normalizedDensity`, `AddChar.normalizedIndicator`,
`AddChar.expectInner`, `AddChar.expectLpNorm`, `AddChar.expectLpNormWeighted`,
`AddChar.expectConv`, `AddChar.diffConv`, `AddChar.translateFun`, `AddChar.IsSpectrallyNonneg`)
and Mathlib's `IsCorner` / `IsCornerFree`.

## Main declarations

- `Papers.arxiv_2404_07380.IsSkewCorner`, `IsNontrivialSkewCorner`, `IsSkewCornerFree`
- `Papers.arxiv_2404_07380.isCornerFree_of_isSkewCornerFree`
- `Papers.arxiv_2404_07380.columnSlice`, `columnSize`, `skewCornerCount`
- `Papers.arxiv_2404_07380.hShift`, `vShift` and shift invariance of `skewCornerCount`
- `Papers.arxiv_2404_07380.skewConvSum`, `diagConvSum`
- `Papers.arxiv_2404_07380.corners_count`, `normalized_corners_count`
- `Papers.arxiv_2404_07380.fourierConv`, `iterFourierConv`,
  `fourierTransform_pow_eq_iterFourierConv`
- Weighted $L^p$ triangle/scaling/boundedness helpers and normalized-density bridges

## Source correspondence

Corresponds to Section 2 (`sec:background`, `\label{sec:background}`) and Section 2.1
(`ostuni_2025.tex`, lines 143–233) of `arXiv:2404.07380`:
- Definitions of Corners and Skew corners (`ostuni_2025.tex:183-190`):
  `IsSkewCorner`, `IsNontrivialSkewCorner`, `IsSkewCornerFree`,
  `isCornerFree_of_isSkewCornerFree`
- Observation `\label{obs:shift}` (`ostuni_2025.tex:193-195`):
  `skewCornerCount_hShift`, `skewCornerCount_vShift`, `isSkewCornerFree_hShift`,
  `isSkewCornerFree_vShift`
- Lemma `\label{lem:corners_count}` (`ostuni_2025.tex:198-203`): `corners_count`
- Lemma `\label{lem:normalized_corners_count}` (`ostuni_2025.tex:219-224`):
  `normalized_corners_count`
- Fourier power-convolution identity $\widehat{f^p} = \widehat{f}^{(p)}$
  (`ostuni_2025.tex:176-179`): `fourierTransform_pow_eq_iterFourierConv`
-/

public section

open Finset AddChar
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07380

/-! ### Skew Corners and Link to Corners -/

section SkewCorners

/-- A skew corner in `A ⊆ G × G` with parameters `(x, y, y', h)` consists of the three points
`(x, y)`, `(x, y + h)`, and `(x + h, y')` in `A`. -/
def IsSkewCorner {G : Type*} [Add G] (A : Set (G × G)) (x y y' h : G) : Prop :=
  (x, y) ∈ A ∧ (x, y + h) ∈ A ∧ (x + h, y') ∈ A

theorem isSkewCorner_def {G : Type*} [Add G] (A : Set (G × G)) (x y y' h : G) :
    IsSkewCorner A x y y' h ↔ (x, y) ∈ A ∧ (x, y + h) ∈ A ∧ (x + h, y') ∈ A := by
  rfl

/-- A skew corner `(x, y), (x, y + h), (x + h, y')` is nontrivial if `h ≠ 0`. -/
def IsNontrivialSkewCorner {G : Type*} [AddZeroClass G] (A : Set (G × G))
    (x y y' h : G) : Prop :=
  IsSkewCorner A x y y' h ∧ h ≠ 0

@[simp]
theorem isNontrivialSkewCorner_iff {G : Type*} [AddZeroClass G] (A : Set (G × G))
    (x y y' h : G) :
    IsNontrivialSkewCorner A x y y' h ↔
      (x, y) ∈ A ∧ (x, y + h) ∈ A ∧ (x + h, y') ∈ A ∧ h ≠ 0 := by
  simp [IsNontrivialSkewCorner, isSkewCorner_def, and_assoc]

/-- A subset `A ⊆ G × G` is skew-corner-free if it contains no nontrivial skew corners. -/
def IsSkewCornerFree {G : Type*} [AddZeroClass G] (A : Set (G × G)) : Prop :=
  ∀ x y y' h : G, IsSkewCorner A x y y' h → h = 0

theorem isSkewCornerFree_def {G : Type*} [AddZeroClass G] (A : Set (G × G)) :
    IsSkewCornerFree A ↔ ∀ x y y' h : G, IsSkewCorner A x y y' h → h = 0 := by
  rfl

theorem IsSkewCorner.mono {G : Type*} [Add G] {A B : Set (G × G)} (hAB : A ⊆ B)
    {x y y' h : G} (hA : IsSkewCorner A x y y' h) : IsSkewCorner B x y y' h := by
  rw [isSkewCorner_def] at hA ⊢
  exact ⟨hAB hA.1, hAB hA.2.1, hAB hA.2.2⟩

theorem IsSkewCornerFree.mono {G : Type*} [AddZeroClass G] {A B : Set (G × G)}
    (hAB : A ⊆ B) (hB : IsSkewCornerFree B) : IsSkewCornerFree A := by
  rw [isSkewCornerFree_def] at hB ⊢
  intro x y y' h hA
  exact hB x y y' h (hA.mono hAB)

@[simp]
theorem isSkewCornerFree_empty {G : Type*} [AddZeroClass G] :
    IsSkewCornerFree (∅ : Set (G × G)) := by
  rw [isSkewCornerFree_def]
  intro x y y' h hA
  rw [isSkewCorner_def] at hA
  exact False.elim hA.1

theorem isSkewCorner_of_isCorner {G : Type*} [AddCommGroup G] {A : Set (G × G)}
    {x y x₂ y₂ : G} (hC : IsCorner A x y x₂ y₂) :
    IsSkewCorner A x y y (x₂ - x) := by
  rw [isSkewCorner_def]
  have hy₂ : y + (x₂ - x) = y₂ := by
    calc
      y + (x₂ - x) = (x₂ + y) - x := by abel
      _ = (x + y₂) - x := by rw [← hC.add_eq_add]
      _ = y₂ := by abel
  exact ⟨hC.fst_fst_mem, hy₂ ▸ hC.fst_snd_mem,
    by rw [add_sub_cancel]; exact hC.snd_fst_mem⟩

/-- Any skew-corner-free subset of `G × G` is corner-free (`Mathlib`'s `IsCornerFree`). -/
theorem isCornerFree_of_isSkewCornerFree {G : Type*} [AddCommGroup G] {A : Set (G × G)}
    (hA : IsSkewCornerFree A) : IsCornerFree A := by
  intro x₁ y₁ x₂ y₂ hC
  have hh : x₂ - x₁ = 0 := hA x₁ y₁ y₁ (x₂ - x₁) (isSkewCorner_of_isCorner hC)
  exact (sub_eq_zero.mp hh).symm

end SkewCorners

/-! ### Column Slices, Skew-Corner Count, and Shift Invariance (`obs:shift`) -/

section ColumnSlices

/-- The vertical slice `A_x = {y : (x, y) ∈ A}` of `A ⊆ G × G`. -/
def columnSlice {G : Type*} [DecidableEq G] (A : Finset (G × G)) (x : G) : Finset G :=
  (A.filter fun p ↦ p.1 = x).image Prod.snd

@[simp]
theorem mem_columnSlice_iff {G : Type*} [DecidableEq G] (A : Finset (G × G)) (x y : G) :
    y ∈ columnSlice A x ↔ (x, y) ∈ A := by
  simp only [columnSlice, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro hxy
    exact ⟨x, y, ⟨hxy, rfl⟩, rfl⟩

theorem sum_card_columnSlice_eq {G : Type*} [Fintype G] [DecidableEq G] (A : Finset (G × G)) :
    ∑ x : G, #(columnSlice A x) = #A := by
  have hfib : #A = ∑ x : G, #(A.filter fun p ↦ p.1 = x) :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := A) (t := Finset.univ)
      fun p _ ↦ Finset.mem_univ p.1
  rw [hfib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [columnSlice]
  refine Finset.card_image_of_injOn (s := A.filter fun p ↦ p.1 = x) (f := Prod.snd) ?_
  intro p₁ hp₁ p₂ hp₂ hsnd
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp₁ hp₂
  exact Prod.ext (hp₁.2.trans hp₂.2.symm) hsnd

/-- The column-size weight function `D(x) = |A_x|` as a real-valued function on `G`. -/
def columnSize {G : Type*} [DecidableEq G] (A : Finset (G × G)) (x : G) : ℝ :=
  (#(columnSlice A x) : ℝ)

@[simp]
theorem columnSize_apply {G : Type*} [DecidableEq G] (A : Finset (G × G)) (x : G) :
    columnSize A x = (#(columnSlice A x) : ℝ) := by
  rfl

theorem columnSize_nonneg {G : Type*} [DecidableEq G] (A : Finset (G × G)) (x : G) :
    0 ≤ columnSize A x := by
  rw [columnSize_apply]
  exact Nat.cast_nonneg _

theorem columnSize_le_card {G : Type*} [Fintype G] [DecidableEq G]
    (A : Finset (G × G)) (x : G) :
    columnSize A x ≤ Fintype.card G := by
  rw [columnSize_apply]
  exact_mod_cast Finset.card_le_univ (columnSlice A x)

theorem expect_columnSize {G : Type*} [Fintype G] [DecidableEq G] (A : Finset (G × G)) :
    𝔼 x : G, columnSize A x = (#A : ℝ) / Fintype.card G := by
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [columnSize_apply]
  congr 1
  exact_mod_cast sum_card_columnSlice_eq A

end ColumnSlices

section CountingAndShifts

variable {G : Type*} [AddCommGroup G]

/-- The number of skew-corner quadruples `(x, y, y', h)` in `A ⊆ G × G`. -/
def skewCornerCount [Fintype G] [DecidableEq G] (A : Finset (G × G)) : ℕ :=
  #(Finset.univ.filter fun q : G × G × G × G ↦
    (q.1, q.2.1) ∈ A ∧ (q.1, q.2.1 + q.2.2.2) ∈ A ∧ (q.1 + q.2.2.2, q.2.2.1) ∈ A)

theorem skewCornerCount_def [Fintype G] [DecidableEq G] (A : Finset (G × G)) :
    skewCornerCount A = #(Finset.univ.filter fun q : G × G × G × G ↦
      (q.1, q.2.1) ∈ A ∧ (q.1, q.2.1 + q.2.2.2) ∈ A ∧ (q.1 + q.2.2.2, q.2.2.1) ∈ A) := by
  rfl

theorem skewCornerCount_mono [Fintype G] [DecidableEq G] {A B : Finset (G × G)} (hAB : A ⊆ B) :
    skewCornerCount A ≤ skewCornerCount B := by
  rw [skewCornerCount_def, skewCornerCount_def]
  refine Finset.card_le_card fun q hq ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  exact ⟨hAB hq.1, hAB hq.2.1, hAB hq.2.2⟩

theorem skewCornerCount_eq_sum [Fintype G] [DecidableEq G] (A : Finset (G × G)) :
    (skewCornerCount A : ℝ) = ∑ x : G, ∑ y : G, ∑ y' : G, ∑ h : G,
      indicatorFun A (x, y) * indicatorFun A (x, y + h) * indicatorFun A (x + h, y') := by
  rw [skewCornerCount_def]
  have hcard :
      (#(Finset.univ.filter fun q : G × G × G × G ↦
        (q.1, q.2.1) ∈ A ∧ (q.1, q.2.1 + q.2.2.2) ∈ A ∧ (q.1 + q.2.2.2, q.2.2.1) ∈ A) : ℝ) =
      ∑ q : G × G × G × G,
        indicatorFun A (q.1, q.2.1) * indicatorFun A (q.1, q.2.1 + q.2.2.2) *
          indicatorFun A (q.1 + q.2.2.2, q.2.2.1) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h1 : (q.1, q.2.1) ∈ A <;>
      by_cases h2 : (q.1, q.2.1 + q.2.2.2) ∈ A <;>
      by_cases h3 : (q.1 + q.2.2.2, q.2.2.1) ∈ A <;>
      simp [indicatorFun_apply, h1, h2, h3]
  rw [hcard, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]

theorem skewCornerCount_eq_of_isSkewCornerFree [Fintype G] [DecidableEq G]
    {A : Finset (G × G)} (hA : IsSkewCornerFree (A : Set (G × G))) :
    skewCornerCount A = ∑ x : G, #(columnSlice A x) ^ 2 := by
  rw [skewCornerCount_def]
  have hsig : ∑ x : G, #(columnSlice A x) ^ 2 =
      #(Finset.univ.sigma fun x : G ↦ columnSlice A x ×ˢ columnSlice A x) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_product, sq]
  rw [hsig]
  refine Finset.card_bij (fun q _ ↦ ⟨q.1, (q.2.1, q.2.2.1)⟩) ?_ ?_ ?_
  · intro ⟨x, y, y', h⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hh0 : h = 0 := hA x y y' h ⟨hq.1, hq.2.1, hq.2.2⟩
    subst hh0
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, mem_columnSlice_iff,
      true_and]
    exact ⟨hq.1, by simpa using hq.2.2⟩
  · intro ⟨x₁, y₁, y₁', h₁⟩ hq₁ ⟨x₂, y₂, y₂', h₂⟩ hq₂ hpeq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
    have hh₁ : h₁ = 0 := hA x₁ y₁ y₁' h₁ ⟨hq₁.1, hq₁.2.1, hq₁.2.2⟩
    have hh₂ : h₂ = 0 := hA x₂ y₂ y₂' h₂ ⟨hq₂.1, hq₂.2.1, hq₂.2.2⟩
    simp only [Sigma.mk.injEq] at hpeq
    obtain ⟨rfl, hsnd⟩ := hpeq
    rw [heq_iff_eq] at hsnd
    rcases Prod.ext_iff.mp hsnd with ⟨rfl, rfl⟩
    subst hh₁
    subst hh₂
    rfl
  · rintro ⟨x, y, y'⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, mem_columnSlice_iff,
      true_and] at hs
    refine ⟨(x, y, y', 0), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero]
    exact ⟨hs.1, hs.1, hs.2⟩

theorem skewCornerCount_le_card_cube_of_isSkewCornerFree [Fintype G] [DecidableEq G]
    {A : Finset (G × G)} (hA : IsSkewCornerFree (A : Set (G × G))) :
    skewCornerCount A ≤ Fintype.card G ^ 3 := by
  rw [skewCornerCount_eq_of_isSkewCornerFree hA]
  calc
    ∑ x : G, #(columnSlice A x) ^ 2
      ≤ ∑ _x : G, Fintype.card G ^ 2 := Finset.sum_le_sum fun x _ ↦
          Nat.pow_le_pow_left (Finset.card_le_univ _) 2
    _ = Fintype.card G ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          ring

theorem not_isSkewCornerFree_of_card_cube_lt [Fintype G] [DecidableEq G]
    {A : Finset (G × G)} (hlt : Fintype.card G ^ 3 < skewCornerCount A) :
    ¬ IsSkewCornerFree (A : Set (G × G)) :=
  fun hA ↦ (skewCornerCount_le_card_cube_of_isSkewCornerFree hA).not_gt hlt

/-- Horizontal shift of `A ⊆ G × G` by `a`: `{(x + a, y) | (x, y) ∈ A}`. -/
def hShift [DecidableEq G] (A : Finset (G × G)) (a : G) : Finset (G × G) :=
  A.image fun p ↦ (p.1 + a, p.2)

@[simp]
theorem mem_hShift_iff [DecidableEq G] (A : Finset (G × G)) (a x y : G) :
    (x, y) ∈ hShift A a ↔ (x - a, y) ∈ A := by
  simp only [hShift, Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x₀, y₀, hmem, rfl, rfl⟩
    simpa using hmem
  · intro hmem
    exact ⟨x - a, y, hmem, sub_add_cancel x a, rfl⟩

theorem card_hShift [DecidableEq G] (A : Finset (G × G)) (a : G) :
    #(hShift A a) = #A := by
  refine Finset.card_image_of_injective A ?_
  intro p₁ p₂ hp
  simp only [Prod.mk.injEq, add_left_inj] at hp
  exact Prod.ext hp.1 hp.2

/-- Vertical columnwise shift of `A ⊆ G × G` by `b`: `{(x, y + b x) | (x, y) ∈ A}`. -/
def vShift [DecidableEq G] (A : Finset (G × G)) (b : G → G) : Finset (G × G) :=
  A.image fun p ↦ (p.1, p.2 + b p.1)

@[simp]
theorem mem_vShift_iff [DecidableEq G] (A : Finset (G × G)) (b : G → G) (x y : G) :
    (x, y) ∈ vShift A b ↔ (x, y - b x) ∈ A := by
  simp only [vShift, Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x₀, y₀, hmem, rfl, rfl⟩
    simpa using hmem
  · intro hmem
    exact ⟨x, y - b x, hmem, rfl, sub_add_cancel y (b x)⟩

theorem card_vShift [DecidableEq G] (A : Finset (G × G)) (b : G → G) :
    #(vShift A b) = #A := by
  refine Finset.card_image_of_injective A ?_
  intro p₁ p₂ hp
  simp only [Prod.mk.injEq] at hp
  rcases hp with ⟨hx, hy⟩
  rw [hx, add_left_inj] at hy
  exact Prod.ext hx hy

/-- **Horizontal shift invariance** (`obs:shift`): shifting `A` horizontally preserves the number
of skew corners. -/
theorem skewCornerCount_hShift [Fintype G] [DecidableEq G] (A : Finset (G × G)) (a : G) :
    skewCornerCount (hShift A a) = skewCornerCount A := by
  rw [skewCornerCount_def, skewCornerCount_def]
  refine Finset.card_bij (fun q _ ↦ (q.1 - a, q.2.1, q.2.2.1, q.2.2.2)) ?_ ?_ ?_
  · intro ⟨x, y, y', h⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_hShift_iff] at hq ⊢
    refine ⟨hq.1, hq.2.1, ?_⟩
    simpa [add_sub_right_comm] using hq.2.2
  · intro ⟨x₁, y₁, y₁', h₁⟩ _ ⟨x₂, y₂, y₂', h₂⟩ _ h
    simp only [Prod.mk.injEq, sub_left_inj] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  · intro ⟨x, y, y', h⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(x + a, y, y', h), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_hShift_iff, add_sub_cancel_right]
      refine ⟨hq.1, hq.2.1, ?_⟩
      have hsub : x + a + h - a = x + h := by abel
      rw [hsub]
      exact hq.2.2
    · simp

/-- **Vertical shift invariance** (`obs:shift`): shifting each column of `A` vertically by `b x`
preserves the number of skew corners. -/
theorem skewCornerCount_vShift [Fintype G] [DecidableEq G] (A : Finset (G × G)) (b : G → G) :
    skewCornerCount (vShift A b) = skewCornerCount A := by
  rw [skewCornerCount_def, skewCornerCount_def]
  refine Finset.card_bij
      (fun q _ ↦ (q.1, q.2.1 - b q.1, q.2.2.1 - b (q.1 + q.2.2.2), q.2.2.2)) ?_ ?_ ?_
  · intro ⟨x, y, y', h⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_vShift_iff] at hq ⊢
    refine ⟨hq.1, ?_, hq.2.2⟩
    simpa [add_sub_right_comm] using hq.2.1
  · intro ⟨x₁, y₁, y₁', h₁⟩ _ ⟨x₂, y₂, y₂', h₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, hy, hy', rfl⟩
    rw [sub_left_inj] at hy hy'
    subst hy
    subst hy'
    rfl
  · intro ⟨x, y, y', h⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(x, y + b x, y' + b (x + h), h), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_vShift_iff, add_sub_cancel_right]
      refine ⟨hq.1, ?_, hq.2.2⟩
      have hsub : y + b x + h - b x = y + h := by abel
      rw [hsub]
      exact hq.2.1
    · simp

theorem isSkewCornerFree_hShift [DecidableEq G] {A : Finset (G × G)} (a : G)
    (hA : IsSkewCornerFree (A : Set (G × G))) :
    IsSkewCornerFree ((hShift A a : Finset (G × G)) : Set (G × G)) := by
  rw [isSkewCornerFree_def]
  intro x y y' h hc
  rw [isSkewCorner_def] at hc
  simp only [Finset.mem_coe, mem_hShift_iff] at hc
  refine hA (x - a) y y' h ?_
  rw [isSkewCorner_def]
  refine ⟨hc.1, hc.2.1, ?_⟩
  simpa [add_sub_right_comm] using hc.2.2

theorem isSkewCornerFree_vShift [DecidableEq G] {A : Finset (G × G)} (b : G → G)
    (hA : IsSkewCornerFree (A : Set (G × G))) :
    IsSkewCornerFree ((vShift A b : Finset (G × G)) : Set (G × G)) := by
  rw [isSkewCornerFree_def]
  intro x y y' h hc
  rw [isSkewCorner_def] at hc
  simp only [Finset.mem_coe, mem_vShift_iff] at hc
  refine hA x (y - b x) (y' - b (x + h)) h ?_
  rw [isSkewCorner_def]
  refine ⟨hc.1, ?_, hc.2.2⟩
  simpa [add_sub_right_comm] using hc.2.1

end CountingAndShifts

/-! ### Summed Difference Convolutions and Skew-Corner Counting (`lem:corners_count`,
`lem:normalized_corners_count`) -/

section CornerCountingAnalytic

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The skew-corner convolution sum `∑_{g ∈ S} 1_{A_g} ∘ 1_{A_g + g}`. -/
noncomputable def skewConvSum [DecidableEq G] (col : G → Finset G) (S : Finset G) (x : G) : ℝ :=
  ∑ g ∈ S, diffConv (indicatorFun (col g)) (indicatorFun (g +ᵥ col g)) x

theorem skewConvSum_def [DecidableEq G] (col : G → Finset G) (S : Finset G) :
    skewConvSum col S = fun x ↦
      ∑ g ∈ S, diffConv (indicatorFun (col g)) (indicatorFun (g +ᵥ col g)) x := by
  rfl

@[simp]
theorem skewConvSum_apply [DecidableEq G] (col : G → Finset G) (S : Finset G) (x : G) :
    skewConvSum col S x =
      ∑ g ∈ S, diffConv (indicatorFun (col g)) (indicatorFun (g +ᵥ col g)) x := by
  rfl

theorem skewConvSum_nonneg [DecidableEq G] (col : G → Finset G) (S : Finset G) (x : G) :
    0 ≤ skewConvSum col S x :=
  Finset.sum_nonneg fun _ _ ↦
    diffConv_nonneg (indicatorFun_nonneg _) (indicatorFun_nonneg _) x

/-- The diagonal difference-convolution sum `∑_{g ∈ S} 1_{A_g} ∘ 1_{A_g}`. -/
noncomputable def diagConvSum (col : G → Finset G) (S : Finset G) (x : G) : ℝ :=
  ∑ g ∈ S, diffConv (indicatorFun (col g)) (indicatorFun (col g)) x

theorem diagConvSum_def (col : G → Finset G) (S : Finset G) :
    diagConvSum col S = fun x ↦
      ∑ g ∈ S, diffConv (indicatorFun (col g)) (indicatorFun (col g)) x := by
  rfl

@[simp]
theorem diagConvSum_apply (col : G → Finset G) (S : Finset G) (x : G) :
    diagConvSum col S x =
      ∑ g ∈ S, diffConv (indicatorFun (col g)) (indicatorFun (col g)) x := by
  rfl

theorem diagConvSum_nonneg (col : G → Finset G) (S : Finset G) (x : G) :
    0 ≤ diagConvSum col S x :=
  Finset.sum_nonneg fun _ _ ↦
    diffConv_nonneg (indicatorFun_nonneg _) (indicatorFun_nonneg _) x

theorem isSpectrallyNonneg_diagConvSum (col : G → Finset G) (S : Finset G) :
    IsSpectrallyNonneg (diagConvSum col S) :=
  isSpectrallyNonneg_sum S _ fun _ _ ↦ isSpectrallyNonneg_diffConv_self _

omit [AddCommGroup G] in
private lemma expect_sum_comm {ι : Type*} (s : Finset ι) (f : ι → G → ℝ) :
    𝔼 x : G, ∑ i ∈ s, f i x = ∑ i ∈ s, 𝔼 x : G, f i x := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.sum_div]
  rw [Finset.sum_comm]

theorem expect_skewConvSum [DecidableEq G] (col : G → Finset G) (S : Finset G) :
    𝔼 x : G, skewConvSum col S x = ∑ g ∈ S, ((#(col g) : ℝ) / Fintype.card G) ^ 2 := by
  simp_rw [skewConvSum_apply]
  rw [expect_sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [expect_diffConv, expect_indicatorFun, expect_indicatorFun, Finset.card_vadd_finset, sq]

theorem expect_diagConvSum (col : G → Finset G) (S : Finset G) :
    𝔼 x : G, diagConvSum col S x = ∑ g ∈ S, ((#(col g) : ℝ) / Fintype.card G) ^ 2 := by
  simp_rw [diagConvSum_apply]
  rw [expect_sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [expect_diffConv, expect_indicatorFun, sq]

/-- **Analytic skew-corner counting identity** (`lem:corners_count`): for `A ⊆ G × G` with
vertical slices `A_x` and `D(x) = |A_x|`,
`skewCornerCount A = |G|^2 * ∑ x, ⟨1_{A_x} ∘ 1_{A_x + x}, D⟩`. -/
theorem corners_count [DecidableEq G] (A : Finset (G × G)) :
    (skewCornerCount A : ℝ) = (Fintype.card G : ℝ) ^ 2 *
      ∑ x : G, expectInner
        (diffConv (indicatorFun (columnSlice A x)) (indicatorFun (x +ᵥ columnSlice A x)))
        (columnSize A) := by
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ x : G,
      (Fintype.card G : ℝ) ^ 2 *
        expectInner
          (diffConv (indicatorFun (columnSlice A x)) (indicatorFun (x +ᵥ columnSlice A x)))
          (columnSize A) =
      ∑ y : G, ∑ y' : G, ∑ h : G,
        indicatorFun A (x, y) * indicatorFun A (x, y + h) * indicatorFun A (x + h, y') := by
    intro x
    rw [expectInner_def, Fintype.expect_eq_sum_div_card]
    have hreidx :
        ∑ z : G, diffConv (indicatorFun (columnSlice A x))
            (indicatorFun (x +ᵥ columnSlice A x)) z * columnSize A z =
          ∑ h : G, diffConv (indicatorFun (columnSlice A x))
            (indicatorFun (x +ᵥ columnSlice A x)) (x + h) * columnSize A (x + h) :=
      (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl).symm
    rw [hreidx]
    have hdiff : ∀ h : G,
        (Fintype.card G : ℝ) *
          diffConv (indicatorFun (columnSlice A x)) (indicatorFun (x +ᵥ columnSlice A x))
            (x + h) =
          ∑ y : G, indicatorFun A (x, y) * indicatorFun A (x, y + h) := by
      intro h
      rw [diffConv_apply, Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hG_ne]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have h1 : indicatorFun (columnSlice A x) y = indicatorFun A (x, y) := by
        by_cases hy : (x, y) ∈ A <;> simp [indicatorFun_apply, mem_columnSlice_iff, hy]
      have h2 : indicatorFun (x +ᵥ columnSlice A x) (x + h + y) =
          indicatorFun A (x, y + h) := by
        have hmem : x + h + y ∈ x +ᵥ columnSlice A x ↔ (x, y + h) ∈ A := by
          rw [Finset.mem_vadd_finset]
          constructor
          · rintro ⟨z, hz, hzeq⟩
            rw [vadd_eq_add] at hzeq
            have hyz : y + h = z := by
              have : x + z = x + (y + h) := hzeq.trans (by abel)
              exact (add_left_cancel this).symm
            rw [hyz]
            exact (mem_columnSlice_iff A x z).mp hz
          · intro hmem
            refine ⟨y + h, (mem_columnSlice_iff A x (y + h)).mpr hmem, ?_⟩
            rw [vadd_eq_add]
            abel
        by_cases hyh : (x, y + h) ∈ A
        · rw [indicatorFun_eq_one_of_mem (hmem.mpr hyh), indicatorFun_eq_one_of_mem hyh]
        · have hn : x + h + y ∉ x +ᵥ columnSlice A x := fun h' ↦ hyh (hmem.mp h')
          rw [indicatorFun_eq_zero_of_notMem hn, indicatorFun_eq_zero_of_notMem hyh]
      rw [h1, h2]
    have hD : ∀ h : G, columnSize A (x + h) = ∑ y' : G, indicatorFun A (x + h, y') := by
      intro h
      rw [columnSize_apply]
      have heq : #(columnSlice A (x + h)) =
          #(Finset.univ.filter fun y' : G ↦ (x + h, y') ∈ A) := by
        congr 1
        ext y'
        simp [mem_columnSlice_iff]
      rw [heq, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      by_cases hy' : (x + h, y') ∈ A <;> simp [indicatorFun_apply, hy']
    calc
      (Fintype.card G : ℝ) ^ 2 *
          ((∑ h : G, diffConv (indicatorFun (columnSlice A x))
              (indicatorFun (x +ᵥ columnSlice A x)) (x + h) * columnSize A (x + h)) /
            Fintype.card G)
        = (Fintype.card G : ℝ) *
            ∑ h : G, diffConv (indicatorFun (columnSlice A x))
              (indicatorFun (x +ᵥ columnSlice A x)) (x + h) * columnSize A (x + h) := by
            field_simp [hG_ne]
      _ = ∑ h : G, ((Fintype.card G : ℝ) *
            diffConv (indicatorFun (columnSlice A x))
              (indicatorFun (x +ᵥ columnSlice A x)) (x + h)) * columnSize A (x + h) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ ↦ by ring
      _ = ∑ h : G, (∑ y : G, indicatorFun A (x, y) * indicatorFun A (x, y + h)) *
            (∑ y' : G, indicatorFun A (x + h, y')) := by
            refine Finset.sum_congr rfl fun h _ ↦ by rw [hdiff h, hD h]
      _ = ∑ y : G, ∑ y' : G, ∑ h : G,
            indicatorFun A (x, y) * indicatorFun A (x, y + h) * indicatorFun A (x + h, y') := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_comm]
  rw [skewCornerCount_eq_sum, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun x _ ↦ hterm x).symm

/-- **Normalized analytic skew-corner lower bound** (`lem:normalized_corners_count`): if
`f = ∑ x, 1_{A_x} ∘ 1_{A_x + x}`, `D(x) = |A_x|`, `0 ≤ η`, and `η ≤ ⟨μ_f, μ_D⟩`, then
`A` has at least `η * |A|^3 / |G|^2` skew corners. -/
theorem normalized_corners_count [DecidableEq G] (A : Finset (G × G)) {η : ℝ} (hη : 0 ≤ η)
    (hinner : η ≤ expectInner
      (normalizedDensity (skewConvSum (columnSlice A) Finset.univ))
      (normalizedDensity (columnSize A))) :
    η * (#A : ℝ) ^ 3 / (Fintype.card G : ℝ) ^ 2 ≤ (skewCornerCount A : ℝ) := by
  by_cases hA : A = ∅
  · simp [hA]
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA).card_pos
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hEf : 𝔼 x : G, skewConvSum (columnSlice A) Finset.univ x =
      (∑ x : G, (#(columnSlice A x) : ℝ) ^ 2) / (Fintype.card G : ℝ) ^ 2 := by
    rw [expect_skewConvSum]
    simp_rw [div_pow, ← Finset.sum_div]
  have hCS : (#A : ℝ) ^ 2 ≤ (Fintype.card G : ℝ) * ∑ x : G, (#(columnSlice A x) : ℝ) ^ 2 := by
    have hsumA : (#A : ℝ) = ∑ x : G, (#(columnSlice A x) : ℝ) := by
      exact_mod_cast (sum_card_columnSlice_eq A).symm
    rw [hsumA]
    simpa [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset G))
        (f := fun x : G ↦ (#(columnSlice A x) : ℝ)))
  have hEf_ge : (#A : ℝ) ^ 2 / (Fintype.card G : ℝ) ^ 3 ≤
      𝔼 x : G, skewConvSum (columnSlice A) Finset.univ x := by
    rw [hEf, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (#A : ℝ) ^ 2 * (Fintype.card G : ℝ) ^ 2
        ≤ ((Fintype.card G : ℝ) * ∑ x : G, (#(columnSlice A x) : ℝ) ^ 2) *
            (Fintype.card G : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hCS (by positivity)
      _ = (∑ x : G, (#(columnSlice A x) : ℝ) ^ 2) * (Fintype.card G : ℝ) ^ 3 := by ring
  have hEf_pos : 0 < 𝔼 x : G, skewConvSum (columnSlice A) Finset.univ x :=
    lt_of_lt_of_le (by positivity) hEf_ge
  have hED_eq : 𝔼 x : G, columnSize A x = (#A : ℝ) / Fintype.card G := expect_columnSize A
  have hED_pos : 0 < 𝔼 x : G, columnSize A x := by
    rw [hED_eq]
    positivity
  have hsum_inner :
      expectInner (normalizedDensity (skewConvSum (columnSlice A) Finset.univ))
        (normalizedDensity (columnSize A)) =
      (∑ x : G, expectInner
          (diffConv (indicatorFun (columnSlice A x)) (indicatorFun (x +ᵥ columnSlice A x)))
          (columnSize A)) /
        ((𝔼 x : G, skewConvSum (columnSlice A) Finset.univ x) * (𝔼 x : G, columnSize A x)) := by
    rw [expectInner_def]
    simp_rw [normalizedDensity_apply]
    calc
      𝔼 y : G,
          (skewConvSum (columnSlice A) Finset.univ y /
            𝔼 z : G, skewConvSum (columnSlice A) Finset.univ z) *
          (columnSize A y / 𝔼 z : G, columnSize A z)
        = 𝔼 y : G,
            (∑ x : G, diffConv (indicatorFun (columnSlice A x))
                (indicatorFun (x +ᵥ columnSlice A x)) y * columnSize A y) /
              ((𝔼 z : G, skewConvSum (columnSlice A) Finset.univ z) *
                (𝔼 z : G, columnSize A z)) := by
            refine Finset.expect_congr rfl fun y _ ↦ ?_
            rw [div_mul_div_comm, skewConvSum_apply, Finset.sum_mul]
      _ = (𝔼 y : G,
            ∑ x : G, diffConv (indicatorFun (columnSlice A x))
              (indicatorFun (x +ᵥ columnSlice A x)) y * columnSize A y) /
            ((𝔼 z : G, skewConvSum (columnSlice A) Finset.univ z) *
              (𝔼 z : G, columnSize A z)) := (Finset.expect_div _ _ _).symm
      _ = (∑ x : G, expectInner
              (diffConv (indicatorFun (columnSlice A x)) (indicatorFun (x +ᵥ columnSlice A x)))
              (columnSize A)) /
            ((𝔼 z : G, skewConvSum (columnSlice A) Finset.univ z) *
              (𝔼 z : G, columnSize A z)) := by
            rw [expect_sum_comm]
            simp_rw [expectInner_def]
  rw [hsum_inner, le_div_iff₀ (mul_pos hEf_pos hED_pos)] at hinner
  have hprod_ge : η * ((#A : ℝ) ^ 3 / (Fintype.card G : ℝ) ^ 4) ≤
      η * ((𝔼 x : G, skewConvSum (columnSlice A) Finset.univ x) * (𝔼 x : G, columnSize A x)) := by
    refine mul_le_mul_of_nonneg_left ?_ hη
    calc
      (#A : ℝ) ^ 3 / (Fintype.card G : ℝ) ^ 4
        = ((#A : ℝ) ^ 2 / (Fintype.card G : ℝ) ^ 3) * ((#A : ℝ) / Fintype.card G) := by
            field_simp [hG_pos.ne']
      _ ≤ (𝔼 x : G, skewConvSum (columnSlice A) Finset.univ x) * (𝔼 x : G, columnSize A x) :=
            mul_le_mul hEf_ge hED_eq.symm.le (by positivity) hEf_pos.le
  have hsum_ge := hprod_ge.trans hinner
  rw [corners_count A]
  have hmul := mul_le_mul_of_nonneg_left hsum_ge
    (by positivity : (0 : ℝ) ≤ (Fintype.card G : ℝ) ^ 2)
  have hleft : η * (#A : ℝ) ^ 3 / (Fintype.card G : ℝ) ^ 2 =
      (Fintype.card G : ℝ) ^ 2 * (η * ((#A : ℝ) ^ 3 / (Fintype.card G : ℝ) ^ 4)) := by
    field_simp [hG_pos.ne']
  exact hleft.symm ▸ hmul

end CornerCountingAnalytic

/-! ### Fourier Convolution Power Identity and Weighted $L^p$ Norm Helpers -/

section FourierPowers

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Counting-measure convolution of functions on the dual group `AddChar G ℂ`. -/
noncomputable def fourierConv (F₁ F₂ : AddChar G ℂ → ℂ) (γ : AddChar G ℂ) : ℂ :=
  ∑ τ : AddChar G ℂ, F₁ τ * F₂ (γ - τ)

theorem fourierConv_def (F₁ F₂ : AddChar G ℂ → ℂ) :
    fourierConv F₁ F₂ = fun γ ↦ ∑ τ : AddChar G ℂ, F₁ τ * F₂ (γ - τ) := by
  rfl

@[simp]
theorem fourierConv_apply (F₁ F₂ : AddChar G ℂ → ℂ) (γ : AddChar G ℂ) :
    fourierConv F₁ F₂ γ = ∑ τ : AddChar G ℂ, F₁ τ * F₂ (γ - τ) := by
  rfl

/-- Iterated counting-measure convolution on `AddChar G ℂ`, defined for `p ≥ 1` with
`iterFourierConv 1 F = F` and `iterFourierConv (p + 1) F = fourierConv F (iterFourierConv p F)`. -/
noncomputable def iterFourierConv : ℕ → (AddChar G ℂ → ℂ) → (AddChar G ℂ → ℂ)
  | 0, _ => 0
  | 1, F => F
  | n + 2, F => fourierConv F (iterFourierConv (n + 1) F)

@[simp]
theorem iterFourierConv_one (F : AddChar G ℂ → ℂ) :
    iterFourierConv 1 F = F := by
  rfl

theorem iterFourierConv_add_one {n : ℕ} (hn : 1 ≤ n) (F : AddChar G ℂ → ℂ) :
    iterFourierConv (n + 1) F = fourierConv F (iterFourierConv n F) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  rfl

/-- Fourier transform of a positive integer power (`ostuni_2025.tex:179`):
`\widehat{f^p} = \widehat{f}^{(p)}` for all `p ≥ 1`. -/
theorem fourierTransform_pow_eq_iterFourierConv (f : G → ℂ) :
    ∀ {p : ℕ}, 1 ≤ p →
      fourierTransform (fun x : G ↦ f x ^ p) = iterFourierConv p (fourierTransform f)
  | 0, hp => by omega
  | 1, _ => by simp
  | p + 2, _ => by
      have ih := fourierTransform_pow_eq_iterFourierConv f (show 1 ≤ p + 1 by omega)
      have hmul : (fun x : G ↦ f x ^ (p + 2)) = f * (fun x : G ↦ f x ^ (p + 1)) := by
        ext x
        rw [Pi.mul_apply, pow_succ']
      rw [hmul, iterFourierConv_add_one (show 1 ≤ p + 1 by omega)]
      ext γ
      rw [fourierTransform_mul, fourierConv_apply, ih]

private lemma iterFourierConv_ofReal_im (F : AddChar G ℂ → ℝ) :
    ∀ {p : ℕ} (γ : AddChar G ℂ),
      (iterFourierConv p (fun χ ↦ (F χ : ℂ)) γ).im = 0
  | 0, _ => by simp [iterFourierConv]
  | 1, _ => by simp
  | p + 2, γ => by
      rw [iterFourierConv_add_one (show 1 ≤ p + 1 by omega), fourierConv_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      have ih := iterFourierConv_ofReal_im F (p := p + 1) (γ - τ)
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ih,
        mul_zero]

private lemma iterFourierConv_ofReal_re_nonneg {F : AddChar G ℂ → ℝ} (hF : ∀ γ, 0 ≤ F γ) :
    ∀ {p : ℕ} (γ : AddChar G ℂ),
      0 ≤ (iterFourierConv p (fun χ ↦ (F χ : ℂ)) γ).re
  | 0, _ => by simp [iterFourierConv]
  | 1, γ => by simpa using hF γ
  | p + 2, γ => by
      rw [iterFourierConv_add_one (show 1 ≤ p + 1 by omega), fourierConv_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun τ _ ↦ ?_
      have ih := iterFourierConv_ofReal_re_nonneg hF (p := p + 1) (γ - τ)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (hF τ) ih

theorem iterFourierConv_norm_le (F : AddChar G ℂ → ℂ) :
    ∀ {p : ℕ} (γ : AddChar G ℂ),
      ‖iterFourierConv p F γ‖ ≤ (iterFourierConv p (fun χ ↦ (‖F χ‖ : ℂ)) γ).re
  | 0, _ => by simp [iterFourierConv]
  | 1, γ => by simp
  | p + 2, γ => by
      rw [iterFourierConv_add_one (show 1 ≤ p + 1 by omega),
        iterFourierConv_add_one (show 1 ≤ p + 1 by omega), fourierConv_apply, fourierConv_apply]
      have ih := fun χ ↦ iterFourierConv_norm_le F (p := p + 1) χ
      calc
        ‖∑ τ : AddChar G ℂ, F τ * iterFourierConv (p + 1) F (γ - τ)‖
          ≤ ∑ τ : AddChar G ℂ, ‖F τ * iterFourierConv (p + 1) F (γ - τ)‖ :=
              norm_sum_le Finset.univ _
        _ = ∑ τ : AddChar G ℂ, ‖F τ‖ * ‖iterFourierConv (p + 1) F (γ - τ)‖ := by
              simp_rw [norm_mul]
        _ ≤ ∑ τ : AddChar G ℂ,
              ‖F τ‖ * (iterFourierConv (p + 1) (fun χ ↦ (‖F χ‖ : ℂ)) (γ - τ)).re :=
              Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (ih (γ - τ)) (norm_nonneg _)
        _ = (∑ τ : AddChar G ℂ,
              (‖F τ‖ : ℂ) * iterFourierConv (p + 1) (fun χ ↦ (‖F χ‖ : ℂ)) (γ - τ)).re := by
              rw [Complex.re_sum]
              refine Finset.sum_congr rfl fun τ _ ↦ ?_
              simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem iterFourierConv_mono_real {F₁ F₂ : AddChar G ℂ → ℝ}
    (h1 : ∀ γ, 0 ≤ F₁ γ) (h12 : ∀ γ, F₁ γ ≤ F₂ γ) :
    ∀ {p : ℕ} (γ : AddChar G ℂ),
      (iterFourierConv p (fun χ ↦ (F₁ χ : ℂ)) γ).re ≤
        (iterFourierConv p (fun χ ↦ (F₂ χ : ℂ)) γ).re
  | 0, _ => by simp [iterFourierConv]
  | 1, γ => h12 γ
  | p + 2, γ => by
      have ih := fun χ ↦ iterFourierConv_mono_real h1 h12 (p := p + 1) χ
      have hnn₁ := fun χ ↦ iterFourierConv_ofReal_re_nonneg h1 (p := p + 1) χ
      rw [iterFourierConv_add_one (show 1 ≤ p + 1 by omega),
        iterFourierConv_add_one (show 1 ≤ p + 1 by omega), fourierConv_apply, fourierConv_apply,
        Complex.re_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_le_mul (h12 τ) (ih (γ - τ)) (hnn₁ (γ - τ)) ((h1 τ).trans (h12 τ))

/-- Fourier expansion of `𝔼 x, ν (x - t) * (f x) ^ p` in terms of `fourierTransform ν` and
`iterFourierConv p (fourierTransform f)` (`p ≥ 1`). -/
theorem expect_translate_mul_pow_eq_sum_iterFourierConv (ν f : G → ℂ) (t : G)
    {p : ℕ} (hp : 1 ≤ p) :
    𝔼 x : G, ν (x - t) * f x ^ p = ∑ γ : AddChar G ℂ,
      fourierTransform ν γ * γ (-t) * iterFourierConv p (fourierTransform f) (-γ) := by
  have hν_exp : ∀ x : G,
      ν (x - t) = ∑ γ : AddChar G ℂ, fourierTransform ν γ * γ (-t) * γ x := by
    intro x
    conv_lhs => rw [← invFourierTransform_fourierTransform ν, invFourierTransform_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [sub_eq_add_neg, map_add_eq_mul]
    ring
  have hsum_expect : ∀ (g : AddChar G ℂ → G → ℂ),
      𝔼 x : G, ∑ γ : AddChar G ℂ, g γ x = ∑ γ : AddChar G ℂ, 𝔼 x : G, g γ x := by
    intro g
    simp only [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    rw [Finset.sum_comm]
  calc
    𝔼 x : G, ν (x - t) * f x ^ p
      = 𝔼 x : G, ∑ γ : AddChar G ℂ, (fourierTransform ν γ * γ (-t)) * (f x ^ p * γ x) := by
          refine Finset.expect_congr rfl fun x _ ↦ ?_
          rw [hν_exp x, Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ _ ↦ by ring
    _ = ∑ γ : AddChar G ℂ, 𝔼 x : G, (fourierTransform ν γ * γ (-t)) * (f x ^ p * γ x) :=
          hsum_expect _
    _ = ∑ γ : AddChar G ℂ, (fourierTransform ν γ * γ (-t)) *
          (𝔼 x : G, f x ^ p * (-γ) (-x)) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [← Finset.mul_expect]
          congr 1
          refine Finset.expect_congr rfl fun x _ ↦ ?_
          simp only [AddChar.neg_apply, AddChar.map_neg_eq_inv, inv_inv]
    _ = ∑ γ : AddChar G ℂ, fourierTransform ν γ * γ (-t) *
          iterFourierConv p (fourierTransform f) (-γ) := by
          simp_rw [← fourierTransform_apply, fourierTransform_pow_eq_iterFourierConv f hp]

end FourierPowers

section WeightedLpHelpers

variable {G : Type*} [Fintype G]

theorem expectInner_normalizedIndicator_eq (C : Finset G) (g : G → ℝ) :
    expectInner (normalizedIndicator C) g = (∑ x ∈ C, g x) / (#C : ℝ) := by
  classical
  by_cases hC : C = ∅
  · simp [hC, expectInner_def, normalizedIndicator_apply]
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := by
    obtain ⟨x₀⟩ := C.nonempty_iff_ne_empty.mpr hC
    exact Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero G _ ⟨x₀⟩)
  have hC_ne : (#C : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hC))
  rw [expectInner_def, Fintype.expect_eq_sum_div_card]
  have hsum : ∑ x : G, normalizedIndicator C x * g x =
      ∑ x ∈ C, ((Fintype.card G : ℝ) / (#C : ℝ)) * g x := by
    rw [← Finset.sum_subset (Finset.subset_univ C)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [normalizedIndicator_eq_of_mem hx]
    · intro x _ hx
      rw [normalizedIndicator_eq_zero_of_notMem hx, zero_mul]
  rw [hsum, ← Finset.mul_sum]
  field_simp [hG_ne, hC_ne]

/-- Scaling property of weighted $L^p(\nu)$ norms for nonnegative scalars `0 ≤ c` (`p ≥ 1`). -/
theorem expectLpNormWeighted_smul_of_nonneg (ν : G → ℝ) (hν : ∀ x, 0 ≤ ν x)
    {p : ℕ} (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c) (f : G → ℝ) :
    expectLpNormWeighted ν p (fun x ↦ c * f x) = c * expectLpNormWeighted ν p f := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hnn : 0 ≤ 𝔼 x : G, ν x * |f x| ^ p := by
    rw [Fintype.expect_eq_sum_div_card]
    exact div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν x) (by positivity))
      (Nat.cast_nonneg _)
  have hexp : 𝔼 x : G, ν x * |c * f x| ^ p = c ^ p * 𝔼 x : G, ν x * |f x| ^ p := by
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [abs_mul, abs_of_nonneg hc, mul_pow]
    ring
  rw [expectLpNormWeighted_def, expectLpNormWeighted_def, hexp,
    Real.mul_rpow (pow_nonneg hc p) hnn, ← Real.rpow_natCast c p,
    ← Real.rpow_mul hc, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]

/-- Triangle inequality for weighted $L^p(\nu)$ norms (`p ≥ 1`, `ν ≥ 0`). -/
theorem expectLpNormWeighted_add_le {ν : G → ℝ} (hν : ∀ x, 0 ≤ ν x)
    {p : ℕ} (hp : 1 ≤ p) (f g : G → ℝ) :
    expectLpNormWeighted ν p (f + g) ≤
      expectLpNormWeighted ν p f + expectLpNormWeighted ν p g := by
  by_cases hG : IsEmpty G
  · have hzero : ∀ h : G → ℝ, expectLpNormWeighted ν p h = 0 := by
      intro h
      rw [expectLpNormWeighted_def, Fintype.expect_eq_sum_div_card, Fintype.card_eq_zero,
        Nat.cast_zero, div_zero]
      exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    rw [hzero (f + g), hzero f, hzero g, add_zero]
  have : Nonempty G := not_isEmpty_iff.mp hG
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  let w : G → ℝ := fun x ↦ (ν x / Fintype.card G) ^ ((p : ℝ)⁻¹)
  have hw_pow : ∀ x : G, w x ^ (p : ℝ) = ν x / Fintype.card G := by
    intro x
    have hq_nn : 0 ≤ ν x / Fintype.card G := div_nonneg (hν x) hG_pos.le
    dsimp [w]
    rw [← Real.rpow_mul hq_nn, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  have hmink := Real.Lp_add_le (s := (Finset.univ : Finset G))
    (f := fun x ↦ w x * f x) (g := fun x ↦ w x * g x) hp1
  have hrewrite : ∀ h : G → ℝ,
      (∑ x : G, |w x * h x| ^ (p : ℝ)) ^ (1 / (p : ℝ)) = expectLpNormWeighted ν p h := by
    intro h
    rw [expectLpNormWeighted_def, one_div, Fintype.expect_eq_sum_div_card, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hw_nn : 0 ≤ w x := Real.rpow_nonneg (div_nonneg (hν x) hG_pos.le) _
    rw [abs_mul, abs_of_nonneg hw_nn, Real.mul_rpow hw_nn (abs_nonneg _), hw_pow x,
      Real.rpow_natCast]
    ring
  have hsum_fg :
      ∑ x : G, |w x * (f + g) x| ^ (p : ℝ) = ∑ i : G, |w i * f i + w i * g i| ^ (p : ℝ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [mul_add]
  calc
    expectLpNormWeighted ν p (f + g)
      = (∑ x : G, |w x * (f + g) x| ^ (p : ℝ)) ^ (1 / (p : ℝ)) := (hrewrite (f + g)).symm
    _ = (∑ i : G, |w i * f i + w i * g i| ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by rw [hsum_fg]
    _ ≤ (∑ i : G, |w i * f i| ^ (p : ℝ)) ^ (1 / (p : ℝ)) +
          (∑ i : G, |w i * g i| ^ (p : ℝ)) ^ (1 / (p : ℝ)) := hmink
    _ = expectLpNormWeighted ν p f + expectLpNormWeighted ν p g := by
          rw [hrewrite f, hrewrite g]

/-- Reverse triangle inequality for weighted $L^p(\nu)$ norms (`p ≥ 1`, `ν ≥ 0`). -/
theorem expectLpNormWeighted_sub_le {ν : G → ℝ} (hν : ∀ x, 0 ≤ ν x)
    {p : ℕ} (hp : 1 ≤ p) (f g : G → ℝ) :
    expectLpNormWeighted ν p f - expectLpNormWeighted ν p g ≤
      expectLpNormWeighted ν p (f - g) := by
  have htri := expectLpNormWeighted_add_le hν hp (f - g) g
  have hadd : (f - g) + g = f := sub_add_cancel f g
  rw [hadd] at htri
  linarith

/-- Pointwise `L^∞` bound on a distribution's support controls `expectLpNormWeighted ν p f`
(`p ≥ 1`, `IsProbDist ν`). -/
theorem expectLpNormWeighted_le_of_forall_le {ν : G → ℝ} (hν : IsProbDist ν)
    {p : ℕ} (hp : 1 ≤ p) {f : G → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x : G, ν x ≠ 0 → |f x| ≤ M) :
    expectLpNormWeighted ν p f ≤ M := by
  have hν_nn : ∀ x, 0 ≤ ν x := ((isProbDist_def ν).mp hν).1
  have hν_exp : 𝔼 x : G, ν x = 1 := ((isProbDist_def ν).mp hν).2
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hnn : 0 ≤ 𝔼 x : G, ν x * |f x| ^ p := by
    rw [Fintype.expect_eq_sum_div_card]
    exact div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν_nn x) (by positivity))
      (Nat.cast_nonneg _)
  have hpow : 𝔼 x : G, ν x * |f x| ^ p ≤ M ^ p := by
    calc
      𝔼 x : G, ν x * |f x| ^ p
        ≤ 𝔼 x : G, ν x * M ^ p := by
            refine Finset.expect_le_expect fun x _ ↦ ?_
            by_cases hx : ν x = 0
            · simp [hx]
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hf x hx) p)
                (hν_nn x)
      _ = (𝔼 x : G, ν x) * M ^ p := (Finset.expect_mul Finset.univ ν (M ^ p)).symm
      _ = M ^ p := by rw [hν_exp, one_mul]
  rw [expectLpNormWeighted_def]
  calc
    (𝔼 x : G, ν x * |f x| ^ p) ^ ((p : ℝ)⁻¹)
      ≤ (M ^ p) ^ ((p : ℝ)⁻¹) := Real.rpow_le_rpow hnn hpow (inv_nonneg.mpr hp_pos.le)
    _ = M := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]

private lemma expectLpNormWeighted_one_eq {f g : G → ℝ} :
    expectLpNormWeighted f 1 g = 𝔼 x : G, f x * |g x| := by
  simp [expectLpNormWeighted_def]

end WeightedLpHelpers

end Papers.arxiv_2404_07380
