module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seunghwan Oh, John R. Schmitt, Xianzhi
   Wang, "Repeatedly applying the Combinatorial Nullstellensatz for Zero-sum Grids to Martin
   Gardner’s minimum no-3-in-a-line problem", arXiv:2401.03119,
   https://arxiv.org/abs/2401.03119v1, DOI: https://doi.org/10.1016/j.ejc.2024.104095. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03119.Symmetries

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Uncovered Sub-Board, Equal Span, and Perimeter Exhaustion (`arXiv:2401.03119v1`, Section 3)

Formalizes the uncovered sub-board $U \subseteq \overline{B}_{4k+1}$, its $8k$-square perimeter
$C_a \cup C_b \cup R_{a'} \cup R_{b'}$ (Figure 4), the unconditional equal-span theorem
$b - a = b' - a'$, the general Case 2 perimeter-exhaustion contradiction when the lonely queen lies
outside the perimeter, and the centered zero-sum Case 2 contradiction from Section 3 of Oh,
Schmitt, and Wang (`arXiv:2401.03119v1`).

## Main declarations

- **Uncovered sub-board and perimeter carriers**: `uncovCols`, `uncovRows`, `uncoveredBoard`,
  `uncovPerimeter`, `uncoveredBoard_subset_centeredBoardFinset`, `mem_uncoveredBoard_iff`,
  `uncovPerimeter_subset_uncoveredBoard`, `uncovPerimeter_eq_union`, `isRectangularBoard_uncovered`,
  `uncoveredBoard_subset_Icc_prod`.
- **Unconditional sub-board bounds and equal span**: `card_uncovCols_eq`, `card_uncovRows_eq`,
  `lonely_fst_mem_uncovCols`, `lonely_snd_mem_uncovRows`, `lonely_mem_uncoveredBoard`,
  `two_mul_le_uncovCols_span`, `uncovCols_min'_lt_max'`, `two_mul_le_uncovRows_span`,
  `uncovRows_min'_lt_max'`, `card_uncovPerimeter_eq`, `uncoveredBoard_inter_eq_singleton_lonely`,
  `caseTwo_uncov_span_eq`.
- **Perimeter exhaustion and centered Case 2 contradiction**:
  `caseTwo_not_isGoodPlacement_of_notMem_uncovPerimeter`, `lonely_mem_uncovPerimeter_of_caseTwo`,
  `origin_notMem_uncovPerimeter`, `disjoint_uncovPerimeter_of_lonely_origin`,
  `caseTwo_perimeter_contradiction`.

## Source correspondence

`No3_1mod4Case.tex` (`arXiv:2401.03119v1`):
- Section 3, Case 2 uncovered sub-board $U$ and Figure 4 (`updated_tikz_image.tex`, lines
  599–600, 612–617): `uncovCols`, `uncovRows`,
  `uncoveredBoard`, `uncovPerimeter`, `mem_uncoveredBoard_iff`, `uncovPerimeter_eq_union`,
  `card_uncovCols_eq`, `card_uncovRows_eq`, `card_uncovPerimeter_eq`.
- Section 3, Case 2 equal-span argument (line 601): `two_mul_le_uncovCols_span`,
  `two_mul_le_uncovRows_span`, `caseTwo_uncov_span_eq`.
- Section 3, Case 2 perimeter emptiness and diagonal parity exhaustion (lines 603–622):
  `caseTwo_not_isGoodPlacement_of_notMem_uncovPerimeter`, `origin_notMem_uncovPerimeter`,
  `disjoint_uncovPerimeter_of_lonely_origin`, `caseTwo_perimeter_contradiction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_03119

open Combinatorics.Chessboard

/-! ### 1. Uncovered Sub-Board $U$ and Perimeter Carriers -/

section UncoveredSubBoard

/-- Column indices in `[-m, m]` left uncovered by vertical lines defined by `Q`. -/
@[expose] def uncovCols (m : ℕ) (Q : Finset (ℤ × ℤ)) : Finset ℤ :=
  Finset.Icc (-(m : ℤ)) m \ interceptFinset Q .vertical

/-- Row indices in `[-m, m]` left uncovered by horizontal lines defined by `Q`. -/
@[expose] def uncovRows (m : ℕ) (Q : Finset (ℤ × ℤ)) : Finset ℤ :=
  Finset.Icc (-(m : ℤ)) m \ interceptFinset Q .horizontal

/-- The uncovered sub-board $U \subseteq \overline{B}_{2m+1}$ of squares on `centeredBoard m` not
covered by any vertical or horizontal line defined by `Q`. -/
@[expose] def uncoveredBoard (m : ℕ) (Q : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  uncovCols m Q ×ˢ uncovRows m Q

/-- The perimeter $C_a \cup C_b \cup R_{a'} \cup R_{b'}$ of `uncoveredBoard m Q`, consisting of
squares in `uncoveredBoard m Q` achieving an extremal uncovered column or row index. -/
@[expose] def uncovPerimeter (m : ℕ) (Q : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (uncoveredBoard m Q).filter fun p ↦
    (∀ x ∈ uncovCols m Q, p.1 ≤ x) ∨ (∀ x ∈ uncovCols m Q, x ≤ p.1) ∨
    (∀ y ∈ uncovRows m Q, p.2 ≤ y) ∨ (∀ y ∈ uncovRows m Q, y ≤ p.2)

lemma uncovCols_def (m : ℕ) (Q : Finset (ℤ × ℤ)) :
    uncovCols m Q = Finset.Icc (-(m : ℤ)) m \ interceptFinset Q .vertical := by rfl

lemma uncovRows_def (m : ℕ) (Q : Finset (ℤ × ℤ)) :
    uncovRows m Q = Finset.Icc (-(m : ℤ)) m \ interceptFinset Q .horizontal := by rfl

lemma uncoveredBoard_def (m : ℕ) (Q : Finset (ℤ × ℤ)) :
    uncoveredBoard m Q = uncovCols m Q ×ˢ uncovRows m Q := by rfl

lemma uncovPerimeter_def (m : ℕ) (Q : Finset (ℤ × ℤ)) :
    uncovPerimeter m Q = (uncoveredBoard m Q).filter fun p ↦
      (∀ x ∈ uncovCols m Q, p.1 ≤ x) ∨ (∀ x ∈ uncovCols m Q, x ≤ p.1) ∨
      (∀ y ∈ uncovRows m Q, p.2 ≤ y) ∨ (∀ y ∈ uncovRows m Q, y ≤ p.2) := by rfl

/-- Every square of `uncoveredBoard m Q` belongs to `centeredBoardFinset m`. -/
theorem uncoveredBoard_subset_centeredBoardFinset (m : ℕ) (Q : Finset (ℤ × ℤ)) :
    uncoveredBoard m Q ⊆ centeredBoardFinset m := fun _ hp ↦ by
  rw [uncoveredBoard_def, uncovCols_def, uncovRows_def, Finset.mem_product,
    Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hp
  exact mem_centeredBoardFinset_iff.mpr ⟨hp.1.1.1, hp.1.1.2, hp.2.1.1, hp.2.1.2⟩

/-- A square `p` belongs to `uncoveredBoard m Q` iff `p ∈ centeredBoard m` and no vertical or
horizontal line in `definedLinesFinset Q` covers `p`. -/
theorem mem_uncoveredBoard_iff {m : ℕ} {Q : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ uncoveredBoard m Q ↔
      p ∈ centeredBoard m ∧
        ∀ L ∈ definedLinesFinset Q, (L.slope = .vertical ∨ L.slope = .horizontal) →
          ¬ L.Covers p := by
  simp only [uncoveredBoard_def, uncovCols_def, uncovRows_def, Finset.mem_product,
    Finset.mem_sdiff, Finset.mem_Icc, mem_interceptFinset_iff, mem_centeredBoard_iff]
  refine ⟨fun ⟨⟨⟨hx1, hx2⟩, hxV⟩, ⟨⟨hy1, hy2⟩, hyH⟩⟩ ↦ ⟨⟨hx1, hx2, hy1, hy2⟩, ?_⟩,
    fun ⟨⟨hx1, hx2, hy1, hy2⟩, hnc⟩ ↦ ⟨⟨⟨hx1, hx2⟩, fun hV ↦ ?_⟩, ⟨⟨hy1, hy2⟩, fun hH ↦ ?_⟩⟩⟩
  · rintro ⟨s, c⟩ hL (hs | hs) hcov <;> dsimp only at hs <;> subst hs
    · rw [QueenLine.covers_vertical_iff] at hcov; exact hxV (hcov ▸ hL)
    · rw [QueenLine.covers_horizontal_iff] at hcov; exact hyH (hcov ▸ hL)
  · exact hnc ⟨.vertical, p.1⟩ hV (Or.inl rfl) (by simp)
  · exact hnc ⟨.horizontal, p.2⟩ hH (Or.inr rfl) (by simp)

/-- The perimeter `uncovPerimeter m Q` is a subset of `uncoveredBoard m Q`. -/
theorem uncovPerimeter_subset_uncoveredBoard (m : ℕ) (Q : Finset (ℤ × ℤ)) :
    uncovPerimeter m Q ⊆ uncoveredBoard m Q := Finset.filter_subset _ _

/-- When `uncovCols m Q` and `uncovRows m Q` are nonempty with extrema $a, b$ and $a', b'$, the
perimeter `uncovPerimeter m Q` equals $C_a \cup C_b \cup R_{a'} \cup R_{b'}$. -/
theorem uncovPerimeter_eq_union {m : ℕ} {Q : Finset (ℤ × ℤ)}
    (hUc : (uncovCols m Q).Nonempty) (hUr : (uncovRows m Q).Nonempty) :
    uncovPerimeter m Q =
      ({(uncovCols m Q).min' hUc, (uncovCols m Q).max' hUc} ×ˢ uncovRows m Q) ∪
        (uncovCols m Q ×ˢ {(uncovRows m Q).min' hUr, (uncovRows m Q).max' hUr}) := by
  ext ⟨x, y⟩
  simp only [uncovPerimeter_def, uncoveredBoard_def, Finset.mem_filter, Finset.mem_union,
    Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨⟨hx, hy⟩, hbd⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hbd with h | h | h | h
    · exact Or.inl ⟨Or.inl (le_antisymm (h _ (Finset.min'_mem _ hUc))
        (Finset.min'_le _ x hx)), hy⟩
    · exact Or.inl ⟨Or.inr (le_antisymm (Finset.le_max' _ x hx)
        (h _ (Finset.max'_mem _ hUc))), hy⟩
    · exact Or.inr ⟨hx, Or.inl (le_antisymm (h _ (Finset.min'_mem _ hUr))
        (Finset.min'_le _ y hy))⟩
    · exact Or.inr ⟨hx, Or.inr (le_antisymm (Finset.le_max' _ y hy)
        (h _ (Finset.max'_mem _ hUr)))⟩
  · rcases h with ⟨hx | hx, hy⟩ | ⟨hx, hy | hy⟩
    · exact ⟨⟨hx ▸ Finset.min'_mem _ hUc, hy⟩, Or.inl fun z hz ↦ hx ▸ Finset.min'_le _ z hz⟩
    · exact ⟨⟨hx ▸ Finset.max'_mem _ hUc, hy⟩,
        Or.inr (Or.inl fun z hz ↦ hx ▸ Finset.le_max' _ z hz)⟩
    · exact ⟨⟨hx, hy ▸ Finset.min'_mem _ hUr⟩,
        Or.inr (Or.inr (Or.inl fun z hz ↦ hy ▸ Finset.min'_le _ z hz))⟩
    · exact ⟨⟨hx, hy ▸ Finset.max'_mem _ hUr⟩,
        Or.inr (Or.inr (Or.inr fun z hz ↦ hy ▸ Finset.le_max' _ z hz))⟩

/-- The bounding box $[a, b] \times [a', b']$ of a nonempty `uncoveredBoard m Q` is a rectangular
board (`IsRectangularBoard`). -/
theorem isRectangularBoard_uncovered {m : ℕ} {Q : Finset (ℤ × ℤ)}
    (hUc : (uncovCols m Q).Nonempty) (hUr : (uncovRows m Q).Nonempty) :
    IsRectangularBoard
      (Set.Icc ((uncovCols m Q).min' hUc) ((uncovCols m Q).max' hUc) ×ˢ
        Set.Icc ((uncovRows m Q).min' hUr) ((uncovRows m Q).max' hUr)) :=
  IsRectangularBoard.prod Set.ordConnected_Icc Set.ordConnected_Icc

/-- Every square of `uncoveredBoard m Q` lies in its rectangular bounding box
$[a, b] \times [a', b']$. -/
theorem uncoveredBoard_subset_Icc_prod {m : ℕ} {Q : Finset (ℤ × ℤ)}
    (hUc : (uncovCols m Q).Nonempty) (hUr : (uncovRows m Q).Nonempty) :
    (uncoveredBoard m Q : Set (ℤ × ℤ)) ⊆
      Set.Icc ((uncovCols m Q).min' hUc) ((uncovCols m Q).max' hUc) ×ˢ
        Set.Icc ((uncovRows m Q).min' hUr) ((uncovRows m Q).max' hUr) := fun p hp ↦ by
  rw [Finset.mem_coe, uncoveredBoard_def, Finset.mem_product] at hp
  exact ⟨⟨Finset.min'_le _ p.1 hp.1, Finset.le_max' _ p.1 hp.1⟩,
    ⟨Finset.min'_le _ p.2 hp.2, Finset.le_max' _ p.2 hp.2⟩⟩

end UncoveredSubBoard

/-! ### 2. Unconditional Properties of $U$ and Equal Span ($b - a = b' - a'$) -/

section UncoveredBounds

private lemma intercept_mem_vertical {Q : Finset (ℤ × ℤ)} {L : QueenLine} {p : ℤ × ℤ}
    (hL : L ∈ definedLinesFinset Q) (hs : L.slope = .vertical) (hp : L.Covers p) :
    p.1 ∈ interceptFinset Q .vertical := by
  rcases L with ⟨sl, c⟩; dsimp only at hs; subst hs
  rw [mem_interceptFinset_iff]; rw [QueenLine.covers_vertical_iff] at hp; exact hp ▸ hL

private lemma diagPos_covers_iff {L : QueenLine} (hs : L.slope = .diagPos) (p : ℤ × ℤ) :
    L.Covers p ↔ p.1 - p.2 = L.intercept := by
  rcases L with ⟨sl, c⟩; dsimp only at hs; subst hs; exact QueenLine.covers_diagPos_iff c p

private lemma diagNeg_covers_iff {L : QueenLine} (hs : L.slope = .diagNeg) (p : ℤ × ℤ) :
    L.Covers p ↔ p.1 + p.2 = L.intercept := by
  rcases L with ⟨sl, c⟩; dsimp only at hs; subst hs; exact QueenLine.covers_diagNeg_iff c p

private lemma disjoint_diagPos_diagNeg (Q : Finset (ℤ × ℤ)) :
    Disjoint (slopeLines Q .diagPos) (slopeLines Q .diagNeg) := by
  rw [Finset.disjoint_left]; intro L h1 h2
  cases (mem_slopeLines_iff.mp h1).2.symm.trans (mem_slopeLines_iff.mp h2).2

private lemma interceptFinset_vertical_subset {m : ℕ} {Q : Finset (ℤ × ℤ)}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard m) :
    interceptFinset Q .vertical ⊆ Finset.Icc (-(m : ℤ)) m := fun c hc ↦ by
  rw [mem_interceptFinset_iff, mem_definedLinesFinset_iff, isDefinedLine_def] at hc
  obtain ⟨p, hpQ, _, _, _, hLp, _⟩ := hc
  have hpB := mem_centeredBoard_iff.mp (hsub hpQ)
  rw [QueenLine.covers_vertical_iff] at hLp; rw [Finset.mem_Icc]; omega

private lemma interceptFinset_horizontal_subset {m : ℕ} {Q : Finset (ℤ × ℤ)}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard m) :
    interceptFinset Q .horizontal ⊆ Finset.Icc (-(m : ℤ)) m := fun c hc ↦ by
  rw [mem_interceptFinset_iff, mem_definedLinesFinset_iff, isDefinedLine_def] at hc
  obtain ⟨p, hpQ, _, _, _, hLp, _⟩ := hc
  have hpB := mem_centeredBoard_iff.mp (hsub hpQ)
  rw [QueenLine.covers_horizontal_iff] at hLp; rw [Finset.mem_Icc]; omega

private lemma card_Icc_two_mul (k : ℕ) :
    (Finset.Icc (-(2 * k : ℤ)) (2 * k)).card = 4 * k + 1 := by rw [Int.card_Icc]; omega

private lemma pred_card_le_span {U : Finset ℤ} (hU : U.Nonempty) :
    (U.card : ℤ) - 1 ≤ U.max' hU - U.min' hU := by
  have hle := Finset.card_le_card (s := U) (t := Finset.Icc (U.min' hU) (U.max' hU))
    fun x hx ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le U x hx, Finset.le_max' U x hx⟩
  have := Finset.min'_le U _ (Finset.max'_mem U hU); rw [Int.card_Icc] at hle; omega

/-- When `Q ⊆ centeredBoard (2 * k)` defines `2 * k` vertical lines, exactly `2 * k + 1` column
indices of `centeredBoard (2 * k)` remain uncovered. -/
theorem card_uncovCols_eq {k : ℕ} {Q : Finset (ℤ × ℤ)}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard (2 * k))
    (hcardV : (slopeLines Q .vertical).card = 2 * k) :
    (uncovCols (2 * k) Q).card = 2 * k + 1 := by
  rw [uncovCols_def, Finset.card_sdiff_of_subset (interceptFinset_vertical_subset hsub),
    Nat.cast_mul, Nat.cast_ofNat, card_Icc_two_mul, card_interceptFinset, hcardV]; omega

/-- When `Q ⊆ centeredBoard (2 * k)` defines `2 * k` horizontal lines, exactly `2 * k + 1` row
indices of `centeredBoard (2 * k)` remain uncovered. -/
theorem card_uncovRows_eq {k : ℕ} {Q : Finset (ℤ × ℤ)}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard (2 * k))
    (hcardH : (slopeLines Q .horizontal).card = 2 * k) :
    (uncovRows (2 * k) Q).card = 2 * k + 1 := by
  rw [uncovRows_def, Finset.card_sdiff_of_subset (interceptFinset_horizontal_subset hsub),
    Nat.cast_mul, Nat.cast_ofNat, card_Icc_two_mul, card_interceptFinset, hcardH]; omega

/-- The column index of any lonely queen `q₀ ∈ lonelyQueensFinset Q` on `centeredBoard m` belongs
to `uncovCols m Q`. -/
theorem lonely_fst_mem_uncovCols {m : ℕ} {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard m) (hq₀ : q₀ ∈ lonelyQueensFinset Q) :
    q₀.1 ∈ uncovCols m Q := by
  have hB := mem_centeredBoard_iff.mp (hsub (lonelyQueensFinset_subset Q hq₀))
  rw [uncovCols_def, Finset.mem_sdiff, Finset.mem_Icc, mem_interceptFinset_iff]
  exact ⟨⟨hB.1, hB.2.1⟩, fun hL ↦ not_covers_of_mem_lonelyQueensFinset hq₀ hL rfl⟩

/-- The row index of any lonely queen `q₀ ∈ lonelyQueensFinset Q` on `centeredBoard m` belongs to
`uncovRows m Q`. -/
theorem lonely_snd_mem_uncovRows {m : ℕ} {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard m) (hq₀ : q₀ ∈ lonelyQueensFinset Q) :
    q₀.2 ∈ uncovRows m Q := by
  have hB := mem_centeredBoard_iff.mp (hsub (lonelyQueensFinset_subset Q hq₀))
  rw [uncovRows_def, Finset.mem_sdiff, Finset.mem_Icc, mem_interceptFinset_iff]
  exact ⟨⟨hB.2.2.1, hB.2.2.2⟩, fun hL ↦ not_covers_of_mem_lonelyQueensFinset hq₀ hL rfl⟩

/-- Every lonely queen `q₀ ∈ lonelyQueensFinset Q` on `centeredBoard m` belongs to
`uncoveredBoard m Q`. -/
theorem lonely_mem_uncoveredBoard {m : ℕ} {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard m) (hq₀ : q₀ ∈ lonelyQueensFinset Q) :
    q₀ ∈ uncoveredBoard m Q :=
  Finset.mem_product.mpr ⟨lonely_fst_mem_uncovCols hsub hq₀, lonely_snd_mem_uncovRows hsub hq₀⟩

/-- Because `uncovCols (2 * k) Q` contains `2 * k + 1` integers, its span $b - a$ is at least
$2k$. -/
theorem two_mul_le_uncovCols_span {k : ℕ} {Q : Finset (ℤ × ℤ)}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard (2 * k))
    (hcardV : (slopeLines Q .vertical).card = 2 * k)
    (hUc : (uncovCols (2 * k) Q).Nonempty) :
    (2 * k : ℤ) ≤ (uncovCols (2 * k) Q).max' hUc - (uncovCols (2 * k) Q).min' hUc := by
  have hle := pred_card_le_span hUc; rw [card_uncovCols_eq hsub hcardV] at hle; omega

/-- For $k \ge 1$, the minimum uncovered column index is strictly less than the maximum uncovered
column index ($a < b$). -/
theorem uncovCols_min'_lt_max' {k : ℕ} (hk : 1 ≤ k) {Q : Finset (ℤ × ℤ)}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard (2 * k))
    (hcardV : (slopeLines Q .vertical).card = 2 * k)
    (hUc : (uncovCols (2 * k) Q).Nonempty) :
    (uncovCols (2 * k) Q).min' hUc < (uncovCols (2 * k) Q).max' hUc := by
  have := two_mul_le_uncovCols_span hsub hcardV hUc; omega

/-- Because `uncovRows (2 * k) Q` contains `2 * k + 1` integers, its span $b' - a'$ is at least
$2k$. -/
theorem two_mul_le_uncovRows_span {k : ℕ} {Q : Finset (ℤ × ℤ)}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard (2 * k))
    (hcardH : (slopeLines Q .horizontal).card = 2 * k)
    (hUr : (uncovRows (2 * k) Q).Nonempty) :
    (2 * k : ℤ) ≤ (uncovRows (2 * k) Q).max' hUr - (uncovRows (2 * k) Q).min' hUr := by
  have hle := pred_card_le_span hUr; rw [card_uncovRows_eq hsub hcardH] at hle; omega

/-- For $k \ge 1$, the minimum uncovered row index is strictly less than the maximum uncovered row
index ($a' < b'$). -/
theorem uncovRows_min'_lt_max' {k : ℕ} (hk : 1 ≤ k) {Q : Finset (ℤ × ℤ)}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard (2 * k))
    (hcardH : (slopeLines Q .horizontal).card = 2 * k)
    (hUr : (uncovRows (2 * k) Q).Nonempty) :
    (uncovRows (2 * k) Q).min' hUr < (uncovRows (2 * k) Q).max' hUr := by
  have := two_mul_le_uncovRows_span hsub hcardH hUr; omega

/-- For $k \ge 1$, when `Q ⊆ centeredBoard (2 * k)` defines `2 * k` vertical and `2 * k` horizontal
lines, the perimeter `uncovPerimeter (2 * k) Q` has cardinality $8k$. -/
theorem card_uncovPerimeter_eq {k : ℕ} (hk : 1 ≤ k) {Q : Finset (ℤ × ℤ)}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard (2 * k))
    (hcardV : (slopeLines Q .vertical).card = 2 * k)
    (hcardH : (slopeLines Q .horizontal).card = 2 * k) :
    (uncovPerimeter (2 * k) Q).card = 8 * k := by
  have hcardUc := card_uncovCols_eq hsub hcardV
  have hcardUr := card_uncovRows_eq hsub hcardH
  have hUc : (uncovCols (2 * k) Q).Nonempty := Finset.card_pos.mp (by omega)
  have hUr : (uncovRows (2 * k) Q).Nonempty := Finset.card_pos.mp (by omega)
  rw [uncovPerimeter_eq_union hUc hUr]
  set a := (uncovCols (2 * k) Q).min' hUc; set b := (uncovCols (2 * k) Q).max' hUc
  set a' := (uncovRows (2 * k) Q).min' hUr; set b' := (uncovRows (2 * k) Q).max' hUr
  have hab : a < b := uncovCols_min'_lt_max' hk hsub hcardV hUc
  have ha'b' : a' < b' := uncovRows_min'_lt_max' hk hsub hcardH hUr
  have h1 : ({a, b} ×ˢ uncovRows (2 * k) Q).card = 4 * k + 2 := by
    rw [Finset.card_product, Finset.card_pair hab.ne, hcardUr]; omega
  have h2 : (uncovCols (2 * k) Q ×ˢ {a', b'}).card = 4 * k + 2 := by
    rw [Finset.card_product, hcardUc, Finset.card_pair ha'b'.ne]; omega
  have hinter : ({a, b} ×ˢ uncovRows (2 * k) Q) ∩ (uncovCols (2 * k) Q ×ˢ {a', b'}) =
      ({a, b} ×ˢ {a', b'} : Finset (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hx, _⟩, ⟨_, hy⟩⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦
      ⟨⟨hx, hy.elim (· ▸ Finset.min'_mem _ hUr) (· ▸ Finset.max'_mem _ hUr)⟩,
        ⟨hx.elim (· ▸ Finset.min'_mem _ hUc) (· ▸ Finset.max'_mem _ hUc), hy⟩⟩⟩
  have hinter_card :
      (({a, b} ×ˢ uncovRows (2 * k) Q) ∩ (uncovCols (2 * k) Q ×ˢ {a', b'})).card = 4 := by
    rw [hinter, Finset.card_product, Finset.card_pair hab.ne, Finset.card_pair ha'b'.ne]
  have hun := Finset.card_union_add_card_inter
    ({a, b} ×ˢ uncovRows (2 * k) Q) (uncovCols (2 * k) Q ×ˢ {a', b'})
  omega

/-- Under `NoThreeInALine Q` on `centeredBoard (2 * k)` with `Q.card = 4 * k + 1`,
`lonelyQueensFinset Q = {q₀}`, and `2 * k` defined vertical lines, the only queen of `Q` lying in
`uncoveredBoard (2 * k) Q` is `q₀`. -/
theorem uncoveredBoard_inter_eq_singleton_lonely {k : ℕ} {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard (2 * k))
    (hno : NoThreeInALine (Q : Set (ℤ × ℤ)))
    (hcardQ : Q.card = 4 * k + 1) (hlon : lonelyQueensFinset Q = {q₀})
    (hcardV : (slopeLines Q .vertical).card = 2 * k) :
    uncoveredBoard (2 * k) Q ∩ Q = {q₀} := by
  have hq₀ : q₀ ∈ lonelyQueensFinset Q := hlon ▸ Finset.mem_singleton_self q₀
  ext p; simp only [Finset.mem_inter, Finset.mem_singleton]
  refine ⟨fun ⟨hpU, hpQ⟩ ↦ ?_, fun h ↦ h ▸
    ⟨lonely_mem_uncoveredBoard hsub hq₀, lonelyQueensFinset_subset Q hq₀⟩⟩
  by_contra hpq₀
  obtain ⟨L, hL, hLp⟩ := exists_slopeLine_covers_of_card_eq hno .vertical
    (by rw [hlon, Finset.card_singleton, hcardQ, hcardV]; omega)
    (Finset.mem_sdiff.mpr ⟨hpQ, hlon ▸ Finset.notMem_singleton.mpr hpq₀⟩)
  rw [uncoveredBoard_def, Finset.mem_product, uncovCols_def, Finset.mem_sdiff] at hpU
  exact hpU.1.2 (intercept_mem_vertical (mem_slopeLines_iff.mp hL).1 (mem_slopeLines_iff.mp hL).2
    hLp)

private lemma diag_covering_of_uncov {k : ℕ} {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hgood : IsGoodPlacement (centeredBoard (2 * k)) Q)
    (hcardQ : Q.card = 4 * k + 1) (hlon : lonelyQueensFinset Q = {q₀})
    (hcardV : (slopeLines Q .vertical).card = 2 * k)
    {p : ℤ × ℤ} (hpU : p ∈ uncoveredBoard (2 * k) Q) (hpq₀ : p ≠ q₀) :
    ∃ L ∈ slopeLines Q .diagPos ∪ slopeLines Q .diagNeg, L.Covers p := by
  have hpB : p ∈ centeredBoard (2 * k) := (mem_uncoveredBoard_iff.mp hpU).1
  have hpQ : p ∉ Q := fun hQ ↦ hpq₀ (Finset.mem_singleton.mp
    (uncoveredBoard_inter_eq_singleton_lonely hgood.subset hgood.noThreeInALine hcardQ hlon hcardV ▸
      Finset.mem_inter.mpr ⟨hpU, hQ⟩))
  obtain ⟨L, hL, hLp⟩ := hgood.exists_definedLine_covers hpB hpQ
  rcases hs : L.slope with _ | _ | _ | _
  · exact False.elim ((mem_uncoveredBoard_iff.mp hpU).2 L hL (Or.inl hs) hLp)
  · exact False.elim ((mem_uncoveredBoard_iff.mp hpU).2 L hL (Or.inr hs) hLp)
  · exact ⟨L, Finset.mem_union_left _ (mem_slopeLines_iff.mpr ⟨hL, hs⟩), hLp⟩
  · exact ⟨L, Finset.mem_union_right _ (mem_slopeLines_iff.mpr ⟨hL, hs⟩), hLp⟩

private lemma caseTwo_uncovCols_span_le_uncovRows_span {k : ℕ} (hk : 1 ≤ k)
    {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hgood : IsGoodPlacement (centeredBoard (2 * k)) Q)
    (hcardQ : Q.card = 4 * k + 1) (hlon : lonelyQueensFinset Q = {q₀})
    (hcardL : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k)
    (hUc : (uncovCols (2 * k) Q).Nonempty) (hUr : (uncovRows (2 * k) Q).Nonempty) :
    (uncovCols (2 * k) Q).max' hUc - (uncovCols (2 * k) Q).min' hUc ≤
      (uncovRows (2 * k) Q).max' hUr - (uncovRows (2 * k) Q).min' hUr := by
  by_contra hlt; push Not at hlt
  set U_c := uncovCols (2 * k) Q; set U_r := uncovRows (2 * k) Q
  set a := U_c.min' hUc; set b := U_c.max' hUc
  set a' := U_r.min' hUr; set b' := U_r.max' hUr
  have hab : a < b := uncovCols_min'_lt_max' hk hgood.subset (hcardL .vertical) hUc
  have hcardUr : U_r.card = 2 * k + 1 := card_uncovRows_eq hgood.subset (hcardL .horizontal)
  set Ls_diag := slopeLines Q .diagPos ∪ slopeLines Q .diagNeg
  have hcardLs_diag : Ls_diag.card = 4 * k := by
    rw [Finset.card_union_of_disjoint (disjoint_diagPos_diagNeg Q), hcardL, hcardL]; omega
  set S₁ : Finset (ℤ × ℤ) := ({a, b} ×ˢ U_r).erase q₀
  have hS₁_card : 4 * k + 1 ≤ S₁.card := by
    have hprod : ({a, b} ×ˢ U_r).card = 4 * k + 2 := by
      rw [Finset.card_product, Finset.card_pair hab.ne, hcardUr]; omega
    have hle : ({a, b} ×ˢ U_r).card - 1 ≤ S₁.card := Finset.pred_card_le_card_erase
    omega
  have hS₁_le : ∀ L ∈ Ls_diag, (S₁.filter (fun p ↦ L.Covers p)).card ≤ 1 := fun L hL ↦
    Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ by
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_product,
        Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
      have hy₁ : a' ≤ p₁.2 ∧ p₁.2 ≤ b' :=
        ⟨Finset.min'_le U_r p₁.2 hp₁.1.2.2, Finset.le_max' U_r p₁.2 hp₁.1.2.2⟩
      have hy₂ : a' ≤ p₂.2 ∧ p₂.2 ≤ b' :=
        ⟨Finset.min'_le U_r p₂.2 hp₂.1.2.2, Finset.le_max' U_r p₂.2 hp₂.1.2.2⟩
      rcases Finset.mem_union.mp hL with h | h
      · rw [diagPos_covers_iff (mem_slopeLines_iff.mp h).2] at hp₁ hp₂
        rcases hp₁.1.2.1 with h1 | h1 <;> rcases hp₂.1.2.1 with h2 | h2 <;>
          exact Prod.ext (by omega) (by omega)
      · rw [diagNeg_covers_iff (mem_slopeLines_iff.mp h).2] at hp₁ hp₂
        rcases hp₁.1.2.1 with h1 | h1 <;> rcases hp₂.1.2.1 with h2 | h2 <;>
          exact Prod.ext (by omega) (by omega)
  have hS₁_sub : S₁ ⊆ Ls_diag.biUnion (fun L ↦ S₁.filter (fun p ↦ L.Covers p)) := fun p hp ↦ by
    have hp' := hp
    rw [Finset.mem_erase, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp'
    have hp1 : p.1 ∈ U_c :=
      hp'.2.1.elim (· ▸ Finset.min'_mem U_c hUc) (· ▸ Finset.max'_mem U_c hUc)
    obtain ⟨L, hL, hLp⟩ := diag_covering_of_uncov hgood hcardQ hlon (hcardL .vertical)
      (Finset.mem_product.mpr ⟨hp1, hp'.2.2⟩) hp'.1
    exact Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_filter.mpr ⟨hp, hLp⟩⟩
  have hcontr : 4 * k + 1 ≤ 4 * k := calc
    4 * k + 1 ≤ S₁.card := hS₁_card
    _ ≤ (Ls_diag.biUnion (fun L ↦ S₁.filter (fun p ↦ L.Covers p))).card :=
        Finset.card_le_card hS₁_sub
    _ ≤ ∑ L ∈ Ls_diag, (S₁.filter (fun p ↦ L.Covers p)).card := Finset.card_biUnion_le
    _ ≤ ∑ _L ∈ Ls_diag, 1 := Finset.sum_le_sum hS₁_le
    _ = 4 * k := by rw [Finset.sum_const, hcardLs_diag, smul_eq_mul, mul_one]
  omega

private lemma rot90_covers_iff (L : QueenLine) (p : ℤ × ℤ) :
    L.rot90.Covers p ↔ L.Covers (p.2, -p.1) := by
  have h : p = rot90 (p.2, -p.1) := by rw [rot90_def]; ext <;> simp
  nth_rw 1 [h]; exact QueenLine.rot90_covers_rot90 L (p.2, -p.1)

private lemma rot90_eq_of_slope (L : QueenLine) :
    L.rot90 = match L.slope with
      | .vertical => ⟨.horizontal, L.intercept⟩
      | .horizontal => ⟨.vertical, -L.intercept⟩
      | .diagPos => ⟨.diagNeg, L.intercept⟩
      | .diagNeg => ⟨.diagPos, -L.intercept⟩ := by
  refine QueenLine.ext_set (Set.ext fun p ↦ ?_)
  simp only [Set.mem_ofPred_eq, rot90_covers_iff]
  rcases L with ⟨s, c⟩
  cases s <;> simp only [QueenLine.covers_vertical_iff, QueenLine.covers_horizontal_iff,
    QueenLine.covers_diagPos_iff, QueenLine.covers_diagNeg_iff] <;> omega

private def rot90InvSlope : QueenSlope → QueenSlope
  | .vertical => .horizontal | .horizontal => .vertical
  | .diagPos => .diagNeg | .diagNeg => .diagPos

private lemma max'_image_neg {S : Finset ℤ} (hS : S.Nonempty) :
    (S.image Neg.neg).max' (hS.image Neg.neg) = -S.min' hS := by
  refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
    (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem S hS)))
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact neg_le_neg (Finset.min'_le S x hx)

private lemma min'_image_neg {S : Finset ℤ} (hS : S.Nonempty) :
    (S.image Neg.neg).min' (hS.image Neg.neg) = -S.max' hS := by
  refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.max'_mem S hS)))
    (Finset.le_min' _ _ _ fun y hy ↦ ?_)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact neg_le_neg (Finset.le_max' S x hx)

private lemma uncovCols_image_rot90 (m : ℕ) (Q : Finset (ℤ × ℤ)) :
    uncovCols m (Q.image rot90) = (uncovRows m Q).image Neg.neg := by
  have hV' : interceptFinset (Q.image rot90) .vertical =
      (interceptFinset Q .horizontal).image Neg.neg := by
    ext c
    rw [mem_interceptFinset_iff, definedLinesFinset_image_rot90, Finset.mem_image,
      Finset.mem_image]
    refine ⟨fun ⟨M, hM, hMeq⟩ ↦ ?_, fun ⟨d, hd, hdc⟩ ↦ ?_⟩
    · have hMeq' : M = ⟨.horizontal, -c⟩ := QueenLine.rot90Equiv.injective (by
        simp only [QueenLine.rot90Equiv_apply, hMeq, rot90_eq_of_slope]; ext <;> simp)
      exact ⟨-c, mem_interceptFinset_iff.mpr (hMeq' ▸ hM), neg_neg c⟩
    · refine ⟨⟨.horizontal, d⟩, mem_interceptFinset_iff.mp hd, ?_⟩
      rw [rot90_eq_of_slope]; dsimp only; rw [hdc]
  ext c
  simp only [uncovCols_def, uncovRows_def, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_image, hV']
  refine ⟨fun ⟨hcI, hcV⟩ ↦ ⟨-c, ⟨⟨by omega, by omega⟩, fun h ↦ hcV ⟨-c, h, neg_neg c⟩⟩,
    neg_neg c⟩, ?_⟩
  rintro ⟨d, ⟨hdI, hdH⟩, rfl⟩
  exact ⟨⟨by omega, by omega⟩, fun ⟨e, he, hed⟩ ↦ hdH (by rwa [show d = e by omega])⟩

private lemma uncovRows_image_rot90 (m : ℕ) (Q : Finset (ℤ × ℤ)) :
    uncovRows m (Q.image rot90) = uncovCols m Q := by
  have hH' : interceptFinset (Q.image rot90) .horizontal = interceptFinset Q .vertical := by
    ext c
    rw [mem_interceptFinset_iff, definedLinesFinset_image_rot90, Finset.mem_image,
      mem_interceptFinset_iff]
    refine ⟨fun ⟨M, hM, hMeq⟩ ↦ ?_, fun hM ↦ ⟨⟨.vertical, c⟩, hM, by rw [rot90_eq_of_slope]⟩⟩
    have hMeq' : M = ⟨.vertical, c⟩ := QueenLine.rot90Equiv.injective (by
      simp only [QueenLine.rot90Equiv_apply, hMeq, rot90_eq_of_slope])
    exact hMeq' ▸ hM
  simp only [uncovRows_def, uncovCols_def, hH']

/-- Unconditional equal-span theorem in Case 2: for any good placement `Q` of $4k + 1$ queens on
`centeredBoard (2 * k)` ($k \ge 1$) with a unique lonely queen `q₀` and $2k$ defined lines of each
slope, the uncovered column span $b - a$ equals the uncovered row span $b' - a'$. -/
theorem caseTwo_uncov_span_eq {k : ℕ} (hk : 1 ≤ k) {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hgood : IsGoodPlacement (centeredBoard (2 * k)) Q)
    (hcardQ : Q.card = 4 * k + 1) (hlon : lonelyQueensFinset Q = {q₀})
    (hcardL : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k)
    (hUc : (uncovCols (2 * k) Q).Nonempty) (hUr : (uncovRows (2 * k) Q).Nonempty) :
    (uncovCols (2 * k) Q).max' hUc - (uncovCols (2 * k) Q).min' hUc =
      (uncovRows (2 * k) Q).max' hUr - (uncovRows (2 * k) Q).min' hUr := by
  refine le_antisymm
    (caseTwo_uncovCols_span_le_uncovRows_span hk hgood hcardQ hlon hcardL hUc hUr) ?_
  let Q' : Finset (ℤ × ℤ) := Q.image rot90
  have hLrot_inj : Function.Injective QueenLine.rot90 := fun L₁ L₂ h ↦
    QueenLine.rot90Equiv.injective (by simpa only [QueenLine.rot90Equiv_apply] using h)
  have hgood' : IsGoodPlacement (centeredBoard (2 * k)) Q' :=
    (isGoodPlacement_centeredBoard_image_rot90 (2 * k) Q).mpr hgood
  have hcardQ' : Q'.card = 4 * k + 1 := by
    rw [Finset.card_image_of_injective Q rot90_injective, hcardQ]
  have hlon' : lonelyQueensFinset Q' = {rot90 q₀} := by
    rw [lonelyQueensFinset_image_rot90, hlon, Finset.image_singleton]
  have hslope_rot : ∀ L : QueenLine, ∀ s : QueenSlope,
      L.rot90.slope = s ↔ L.slope = rot90InvSlope s := fun L s ↦ by
    rw [rot90_eq_of_slope]; cases L.slope <;> cases s <;> simp [rot90InvSlope]
  have hslopeLines' : ∀ s : QueenSlope,
      slopeLines Q' s = (slopeLines Q (rot90InvSlope s)).image QueenLine.rot90 := fun s ↦ by
    ext L; simp only [Q', mem_slopeLines_iff, definedLinesFinset_image_rot90, Finset.mem_image]
    exact ⟨fun ⟨⟨M, hM, hML⟩, hs⟩ ↦ ⟨M, ⟨hM, (hslope_rot M s).mp (hML ▸ hs)⟩, hML⟩,
      fun ⟨M, ⟨hM, hs⟩, hML⟩ ↦ ⟨⟨M, hM, hML⟩, hML ▸ (hslope_rot M s).mpr hs⟩⟩
  have hcardL' : ∀ s : QueenSlope, (slopeLines Q' s).card = 2 * k := fun s ↦ by
    rw [hslopeLines', Finset.card_image_of_injective _ hLrot_inj, hcardL]
  have hUc' : (uncovCols (2 * k) Q').Nonempty := by
    rw [uncovCols_image_rot90]; exact hUr.image Neg.neg
  have hUr' : (uncovRows (2 * k) Q').Nonempty := by rw [uncovRows_image_rot90]; exact hUc
  have hle' := caseTwo_uncovCols_span_le_uncovRows_span hk hgood' hcardQ' hlon' hcardL' hUc' hUr'
  have hmaxC' : (uncovCols (2 * k) Q').max' hUc' = -(uncovRows (2 * k) Q).min' hUr := by
    simp only [Q', uncovCols_image_rot90]; exact max'_image_neg hUr
  have hminC' : (uncovCols (2 * k) Q').min' hUc' = -(uncovRows (2 * k) Q).max' hUr := by
    simp only [Q', uncovCols_image_rot90]; exact min'_image_neg hUr
  have hmaxR' : (uncovRows (2 * k) Q').max' hUr' = (uncovCols (2 * k) Q).max' hUc := by
    simp only [Q', uncovRows_image_rot90]
  have hminR' : (uncovRows (2 * k) Q').min' hUr' = (uncovCols (2 * k) Q).min' hUc := by
    simp only [Q', uncovRows_image_rot90]
  rw [hmaxC', hminC', hmaxR', hminR'] at hle'; omega

end UncoveredBounds

/-! ### 3. General Perimeter Exhaustion and Centered Case 2 Contradiction -/

section PerimeterExhaustion

private lemma card_diag_filter_rect_boundary_le_two {a b a' b' : ℤ} {P : Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, a ≤ p.1 ∧ p.1 ≤ b ∧ a' ≤ p.2 ∧ p.2 ≤ b' ∧
      (p.1 = a ∨ p.1 = b ∨ p.2 = a' ∨ p.2 = b'))
    {L : QueenLine} (hs : L.slope = .diagPos ∨ L.slope = .diagNeg) :
    (P.filter (fun p ↦ L.Covers p)).card ≤ 2 := by
  rcases hs with hs | hs
  · let A := P.filter fun p ↦ L.Covers p ∧ (p.1 = a ∨ p.2 = a')
    let B := P.filter fun p ↦ L.Covers p ∧ (p.1 = b ∨ p.2 = b')
    have hsub : P.filter (fun p ↦ L.Covers p) ⊆ A ∪ B := fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      rcases (hP p hp.1).2.2.2.2 with h | h | h | h
      exacts [Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.1, hp.2, Or.inl h⟩),
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp.1, hp.2, Or.inl h⟩),
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.1, hp.2, Or.inr h⟩),
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp.1, hp.2, Or.inr h⟩)]
    have hA : A.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
      rw [Finset.mem_filter, diagPos_covers_iff hs] at hu hv
      have := hP u hu.1; have := hP v hv.1; exact Prod.ext (by omega) (by omega)
    have hB : B.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
      rw [Finset.mem_filter, diagPos_covers_iff hs] at hu hv
      have := hP u hu.1; have := hP v hv.1; exact Prod.ext (by omega) (by omega)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans (by omega))
  · let A := P.filter fun p ↦ L.Covers p ∧ (p.1 = a ∨ p.2 = b')
    let B := P.filter fun p ↦ L.Covers p ∧ (p.1 = b ∨ p.2 = a')
    have hsub : P.filter (fun p ↦ L.Covers p) ⊆ A ∪ B := fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      rcases (hP p hp.1).2.2.2.2 with h | h | h | h
      exacts [Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.1, hp.2, Or.inl h⟩),
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp.1, hp.2, Or.inl h⟩),
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp.1, hp.2, Or.inr h⟩),
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.1, hp.2, Or.inr h⟩)]
    have hA : A.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
      rw [Finset.mem_filter, diagNeg_covers_iff hs] at hu hv
      have := hP u hu.1; have := hP v hv.1; exact Prod.ext (by omega) (by omega)
    have hB : B.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
      rw [Finset.mem_filter, diagNeg_covers_iff hs] at hu hv
      have := hP u hu.1; have := hP v hv.1; exact Prod.ext (by omega) (by omega)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans (by omega))

private lemma card_filter_eq_two_and_unique_of_exhaust {α β : Type*}
    {P : Finset α} {Ls : Finset β} {cov : β → α → Prop}
    [∀ L a, Decidable (cov L a)] {m : ℕ}
    (hcardP : P.card = 2 * m) (hcardLs : Ls.card = m)
    (hcov : ∀ p ∈ P, ∃ L ∈ Ls, cov L p)
    (hle : ∀ L ∈ Ls, (P.filter (cov L ·)).card ≤ 2) :
    (∀ L ∈ Ls, (P.filter (cov L ·)).card = 2) ∧
      (∀ p ∈ P, ∀ L₁ ∈ Ls, ∀ L₂ ∈ Ls, cov L₁ p → cov L₂ p → L₁ = L₂) := by
  classical
  have hsub : P ⊆ Ls.biUnion (fun L ↦ P.filter (cov L ·)) := fun p hp ↦ by
    obtain ⟨L, hL, hLp⟩ := hcov p hp
    exact Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_filter.mpr ⟨hp, hLp⟩⟩
  have hsum_ge : 2 * m ≤ ∑ L ∈ Ls, (P.filter (cov L ·)).card := calc
    2 * m = P.card := hcardP.symm
    _ ≤ (Ls.biUnion (fun L ↦ P.filter (cov L ·))).card := Finset.card_le_card hsub
    _ ≤ ∑ L ∈ Ls, (P.filter (cov L ·)).card := Finset.card_biUnion_le
  have hsum_two : ∑ _L ∈ Ls, 2 = 2 * m := by
    rw [Finset.sum_const, hcardLs, smul_eq_mul, mul_comm]
  have hsum_eq : ∑ L ∈ Ls, (P.filter (cov L ·)).card = ∑ _L ∈ Ls, 2 :=
    le_antisymm (Finset.sum_le_sum hle) (hsum_two.symm ▸ hsum_ge)
  have htwo : ∀ L ∈ Ls, (P.filter (cov L ·)).card = 2 := fun L hL ↦
    (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq L hL
  refine ⟨htwo, fun p hp L₁ hL₁ L₂ hL₂ h1 h2 ↦ ?_⟩
  by_contra hne
  have hsub' : P ⊆ (Ls.erase L₁).biUnion (fun L ↦ P.filter (cov L ·)) ∪
      (P.filter (cov L₁ ·)).erase p := fun q hq ↦ by
    by_cases hqp : q = p
    · subst hqp; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨L₂, Finset.mem_erase.mpr ⟨Ne.symm hne, hL₂⟩, Finset.mem_filter.mpr ⟨hq, h2⟩⟩)
    · obtain ⟨L, hL, hLq⟩ := hcov q hq
      by_cases hLL₁ : L = L₁
      · subst hLL₁; exact Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨hq, hLq⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨L, Finset.mem_erase.mpr ⟨hLL₁, hL⟩, Finset.mem_filter.mpr ⟨hq, hLq⟩⟩)
  have hcard_erase : ((P.filter (cov L₁ ·)).erase p).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, h1⟩), htwo L₁ hL₁]
  have hle_bi : ((Ls.erase L₁).biUnion (fun L ↦ P.filter (cov L ·))).card ≤ 2 * (m - 1) := calc
    ((Ls.erase L₁).biUnion (fun L ↦ P.filter (cov L ·))).card
      ≤ ∑ L ∈ Ls.erase L₁, (P.filter (cov L ·)).card := Finset.card_biUnion_le
    _ = ∑ _L ∈ Ls.erase L₁, 2 := Finset.sum_congr rfl fun L hL ↦
        htwo L (Finset.mem_of_mem_erase hL)
    _ = 2 * (m - 1) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hL₁, hcardLs, mul_comm]
  have hcontr : 2 * m ≤ 2 * (m - 1) + 1 := calc
    2 * m = P.card := hcardP.symm
    _ ≤ ((Ls.erase L₁).biUnion (fun L ↦ P.filter (cov L ·)) ∪
        (P.filter (cov L₁ ·)).erase p).card := Finset.card_le_card hsub'
    _ ≤ ((Ls.erase L₁).biUnion (fun L ↦ P.filter (cov L ·))).card +
        ((P.filter (cov L₁ ·)).erase p).card := Finset.card_union_le _ _
    _ ≤ 2 * (m - 1) + 1 := by omega
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, Finset.card_eq_zero] at hcardLs; exact Finset.notMem_empty L₁ (hcardLs ▸ hL₁)
  omega

/-- General Case 2 perimeter-exhaustion contradiction: no good placement `Q` of $4k + 1$ queens on
`centeredBoard (2 * k)` ($k \ge 1$) with a unique lonely queen `q₀` and $2k$ defined lines of each
slope can have `q₀ ∉ uncovPerimeter (2 * k) Q`. -/
theorem caseTwo_not_isGoodPlacement_of_notMem_uncovPerimeter {k : ℕ} (hk : 1 ≤ k)
    {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hgood : IsGoodPlacement (centeredBoard (2 * k)) Q)
    (hcardQ : Q.card = 4 * k + 1) (hlon : lonelyQueensFinset Q = {q₀})
    (hcardL : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k)
    (hperim : q₀ ∉ uncovPerimeter (2 * k) Q) : False := by
  have hq₀ : q₀ ∈ lonelyQueensFinset Q := hlon ▸ Finset.mem_singleton_self q₀
  set U_c := uncovCols (2 * k) Q; set U_r := uncovRows (2 * k) Q
  have hUc : U_c.Nonempty := ⟨q₀.1, lonely_fst_mem_uncovCols hgood.subset hq₀⟩
  have hUr : U_r.Nonempty := ⟨q₀.2, lonely_snd_mem_uncovRows hgood.subset hq₀⟩
  have hcardUc : U_c.card = 2 * k + 1 := card_uncovCols_eq hgood.subset (hcardL .vertical)
  have hcardUr : U_r.card = 2 * k + 1 := card_uncovRows_eq hgood.subset (hcardL .horizontal)
  set a := U_c.min' hUc; set b := U_c.max' hUc
  set a' := U_r.min' hUr; set b' := U_r.max' hUr
  have hab : a < b := uncovCols_min'_lt_max' hk hgood.subset (hcardL .vertical) hUc
  have ha'b' : a' < b' := uncovRows_min'_lt_max' hk hgood.subset (hcardL .horizontal) hUr
  have hspan_eq : b - a = b' - a' := caseTwo_uncov_span_eq hk hgood hcardQ hlon hcardL hUc hUr
  set Perim := uncovPerimeter (2 * k) Q
  have hPerim_union : Perim = ({a, b} ×ˢ U_r) ∪ (U_c ×ˢ {a', b'}) :=
    uncovPerimeter_eq_union hUc hUr
  have hPerim_card : Perim.card = 8 * k :=
    card_uncovPerimeter_eq hk hgood.subset (hcardL .vertical) (hcardL .horizontal)
  have hPerim_bd : ∀ p ∈ Perim, a ≤ p.1 ∧ p.1 ≤ b ∧ a' ≤ p.2 ∧ p.2 ≤ b' ∧
      (p.1 = a ∨ p.1 = b ∨ p.2 = a' ∨ p.2 = b') := fun p hp ↦ by
    have hpU := Finset.mem_product.mp (uncovPerimeter_subset_uncoveredBoard _ _ hp)
    rw [hPerim_union] at hp
    refine ⟨Finset.min'_le _ p.1 hpU.1, Finset.le_max' _ p.1 hpU.1,
      Finset.min'_le _ p.2 hpU.2, Finset.le_max' _ p.2 hpU.2, ?_⟩
    rcases Finset.mem_union.mp hp with h | h <;>
      rw [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h
    · exact h.1.elim Or.inl (fun e ↦ Or.inr (Or.inl e))
    · exact h.2.elim (fun e ↦ Or.inr (Or.inr (Or.inl e))) (fun e ↦ Or.inr (Or.inr (Or.inr e)))
  set P := slopeLines Q .diagPos; set N := slopeLines Q .diagNeg; set Ls_diag := P ∪ N
  have hdiag_disj : Disjoint P N := disjoint_diagPos_diagNeg Q
  have hcardLs_diag : Ls_diag.card = 4 * k := by
    rw [Finset.card_union_of_disjoint hdiag_disj, hcardL, hcardL]; omega
  have hPerim_cov : ∀ p ∈ Perim, ∃ L ∈ Ls_diag, L.Covers p := fun p hp ↦
    diag_covering_of_uncov hgood hcardQ hlon (hcardL .vertical)
      (uncovPerimeter_subset_uncoveredBoard _ _ hp) (fun h ↦ hperim (h ▸ hp))
  have hPerim_le2 : ∀ L ∈ Ls_diag, (Perim.filter (fun p ↦ L.Covers p)).card ≤ 2 := fun L hL ↦
    card_diag_filter_rect_boundary_le_two hPerim_bd
      ((Finset.mem_union.mp hL).elim (fun h ↦ Or.inl (mem_slopeLines_iff.mp h).2)
        (fun h ↦ Or.inr (mem_slopeLines_iff.mp h).2))
  obtain ⟨hPerim_eq2, hPerim_uniq⟩ := card_filter_eq_two_and_unique_of_exhaust
    (by rw [hPerim_card]; omega) hcardLs_diag hPerim_cov hPerim_le2
  set W : Finset (ℤ × ℤ) := (({a} : Finset ℤ) ×ˢ U_r) ∪ (U_c ×ˢ ({b'} : Finset ℤ))
  have hW_sub : W ⊆ Perim := fun p hp ↦ by
    rw [hPerim_union]
    rcases Finset.mem_union.mp hp with h | h <;> rw [Finset.mem_product, Finset.mem_singleton] at h
    · exact Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨h.1 ▸ Finset.mem_insert_self _ _, h.2⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨h.1, h.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  have hW_iff : ∀ {p : ℤ × ℤ}, p ∈ Perim → (p ∈ W ↔ p.1 = a ∨ p.2 = b') := fun {p} hp ↦ by
    have hpU := Finset.mem_product.mp (uncovPerimeter_subset_uncoveredBoard _ _ hp)
    simp only [W, Finset.mem_union, Finset.mem_product, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.2),
      fun h ↦ h.elim (fun hx ↦ Or.inl ⟨hx, hpU.2⟩) (fun hy ↦ Or.inr ⟨hpU.1, hy⟩)⟩
  have hW_diff_iff : ∀ {p : ℤ × ℤ}, p ∈ Perim → (p ∈ W ↔ p.1 - p.2 ≤ a - a') := fun {p} hp ↦ by
    rw [hW_iff hp]; have hbd := hPerim_bd p hp; rcases hbd.2.2.2.2 with h | h | h | h <;> omega
  have hW_card : W.card = 4 * k + 1 := by
    have h1 : (({a} : Finset ℤ) ×ˢ U_r).card = 2 * k + 1 := by
      rw [Finset.card_product, Finset.card_singleton, one_mul, hcardUr]
    have h2 : (U_c ×ˢ ({b'} : Finset ℤ)).card = 2 * k + 1 := by
      rw [Finset.card_product, hcardUc, Finset.card_singleton, mul_one]
    have hinter : (({a} : Finset ℤ) ×ˢ U_r) ∩ (U_c ×ˢ ({b'} : Finset ℤ)) = {(a, b')} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_singleton, Prod.ext_iff]
      exact ⟨fun ⟨⟨hx, _⟩, ⟨_, hy⟩⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦
        ⟨⟨hx, hy ▸ Finset.max'_mem _ hUr⟩, ⟨hx ▸ Finset.min'_mem _ hUc, hy⟩⟩⟩
    have hun : W.card + ((({a} : Finset ℤ) ×ˢ U_r) ∩ (U_c ×ˢ ({b'} : Finset ℤ))).card =
        (({a} : Finset ℤ) ×ˢ U_r).card + (U_c ×ˢ ({b'} : Finset ℤ)).card :=
      Finset.card_union_add_card_inter _ _
    rw [h1, h2, hinter, Finset.card_singleton] at hun; omega
  have hW_biUnion : W = Ls_diag.biUnion (fun L ↦ W.filter (fun p ↦ L.Covers p)) := by
    refine Finset.Subset.antisymm (fun p hp ↦ ?_) (fun _ hp ↦ ?_)
    · obtain ⟨L, hL, hLp⟩ := hPerim_cov p (hW_sub hp)
      exact Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_filter.mpr ⟨hp, hLp⟩⟩
    · obtain ⟨_, _, hpL⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_filter.mp hpL).1
  have hW_disj : ((Ls_diag : Finset QueenLine) : Set QueenLine).PairwiseDisjoint
      (fun L ↦ W.filter (fun p ↦ L.Covers p)) := by
    intro L₁ hL₁ L₂ hL₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂; rw [Finset.mem_filter] at hp₁ hp₂
    exact hne (hPerim_uniq p (hW_sub hp₁.1) L₁ hL₁ L₂ hL₂ hp₁.2 hp₂.2)
  have hP_even : ∀ L ∈ P,
      (W.filter (fun p ↦ L.Covers p)).card = 2 * if L.intercept ≤ a - a' then 1 else 0 := by
    intro L hL; have hs := (mem_slopeLines_iff.mp hL).2
    split_ifs with hle
    · have heq : W.filter (fun p ↦ L.Covers p) = Perim.filter (fun p ↦ L.Covers p) := by
        refine Finset.Subset.antisymm (Finset.filter_subset_filter _ hW_sub) fun p hp ↦ ?_
        rw [Finset.mem_filter] at hp ⊢; have hc := (diagPos_covers_iff hs p).mp hp.2
        exact ⟨(hW_diff_iff hp.1).mpr (by omega), hp.2⟩
      rw [heq, hPerim_eq2 L (Finset.mem_union_left _ hL), mul_one]
    · rw [mul_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hpW hLp
      have hle' := (hW_diff_iff (hW_sub hpW)).mp hpW
      have hc := (diagPos_covers_iff hs p).mp hLp; omega
  have hN_one : ∀ L ∈ N, (W.filter (fun p ↦ L.Covers p)).card = 1 := fun L hL ↦ by
    have hs := (mem_slopeLines_iff.mp hL).2
    refine le_antisymm (Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_) ?_
    · rw [Finset.mem_filter] at hp₁ hp₂
      have hb1 := hPerim_bd p₁ (hW_sub hp₁.1); have hb2 := hPerim_bd p₂ (hW_sub hp₂.1)
      have hw1 := (hW_iff (hW_sub hp₁.1)).mp hp₁.1
      have hw2 := (hW_iff (hW_sub hp₂.1)).mp hp₂.1
      rw [diagNeg_covers_iff hs] at hp₁ hp₂; exact Prod.ext (by omega) (by omega)
    · by_contra h0
      have hemp : W.filter (fun p ↦ L.Covers p) = ∅ := Finset.card_eq_zero.mp (by omega)
      obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp
        (by rw [hPerim_eq2 L (Finset.mem_union_right _ hL)]; decide)
      rw [Finset.mem_filter] at hp₁ hp₂
      have hnw1 : ¬ (p₁.1 = a ∨ p₁.2 = b') := fun hw ↦
        Finset.notMem_empty p₁ (hemp ▸ Finset.mem_filter.mpr ⟨(hW_iff hp₁.1).mpr hw, hp₁.2⟩)
      have hnw2 : ¬ (p₂.1 = a ∨ p₂.2 = b') := fun hw ↦
        Finset.notMem_empty p₂ (hemp ▸ Finset.mem_filter.mpr ⟨(hW_iff hp₂.1).mpr hw, hp₂.2⟩)
      have hb1 := hPerim_bd p₁ hp₁.1; have hb2 := hPerim_bd p₂ hp₂.1
      rw [diagNeg_covers_iff hs] at hp₁ hp₂; exact hne (Prod.ext (by omega) (by omega))
  have hsum_eq : W.card = 2 * (∑ L ∈ P, if L.intercept ≤ a - a' then 1 else 0) + 2 * k := calc
    W.card = (Ls_diag.biUnion (fun L ↦ W.filter (fun p ↦ L.Covers p))).card :=
        congrArg Finset.card hW_biUnion
    _ = ∑ L ∈ Ls_diag, (W.filter (fun p ↦ L.Covers p)).card := Finset.card_biUnion hW_disj
    _ = (∑ L ∈ P, (W.filter (fun p ↦ L.Covers p)).card) +
          (∑ L ∈ N, (W.filter (fun p ↦ L.Covers p)).card) := Finset.sum_union hdiag_disj
    _ = 2 * (∑ L ∈ P, if L.intercept ≤ a - a' then 1 else 0) + 2 * k := by
        rw [Finset.sum_congr rfl hP_even, ← Finset.mul_sum, Finset.sum_congr rfl hN_one,
          Finset.sum_const, hcardL, smul_eq_mul, mul_one]
  omega

/-- Contrapositive form of `caseTwo_not_isGoodPlacement_of_notMem_uncovPerimeter`: in any Case 2
good placement of $4k + 1$ queens on `centeredBoard (2 * k)` ($k \ge 1$) with unique lonely queen
`q₀` and $2k$ defined lines of each slope, `q₀` must lie on `uncovPerimeter (2 * k) Q`. -/
theorem lonely_mem_uncovPerimeter_of_caseTwo {k : ℕ} (hk : 1 ≤ k)
    {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ}
    (hgood : IsGoodPlacement (centeredBoard (2 * k)) Q)
    (hcardQ : Q.card = 4 * k + 1) (hlon : lonelyQueensFinset Q = {q₀})
    (hcardL : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k) :
    q₀ ∈ uncovPerimeter (2 * k) Q := by
  by_contra hperim
  exact caseTwo_not_isGoodPlacement_of_notMem_uncovPerimeter hk hgood hcardQ hlon hcardL hperim

private lemma uncov_zero_sum_strict_bounds {k : ℕ} (hk : 1 ≤ k) {S : Finset ℤ}
    (hsub : S ⊆ Finset.Icc (-(2 * k : ℤ)) (2 * k)) (hcard : S.card = 2 * k)
    (hsum : ∑ c ∈ S, c = 0) (h0 : (0 : ℤ) ∉ S)
    (hU : (Finset.Icc (-(2 * k : ℤ)) (2 * k) \ S).Nonempty) :
    (Finset.Icc (-(2 * k : ℤ)) (2 * k) \ S).min' hU < 0 ∧
      0 < (Finset.Icc (-(2 * k : ℤ)) (2 * k) \ S).max' hU := by
  set U : Finset ℤ := Finset.Icc (-(2 * k : ℤ)) (2 * k) \ S
  have h0U : (0 : ℤ) ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h0⟩
  have hcardU : U.card = 2 * k + 1 := by
    rw [Finset.card_sdiff_of_subset hsub, card_Icc_two_mul, hcard]; omega
  have hSpos : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨lt_of_le_of_ne (Finset.min'_le U 0 h0U) fun hmin0 ↦ ?_,
    lt_of_le_of_ne (Finset.le_max' U 0 h0U) fun hmax0 ↦ ?_⟩
  · have hUeq : U = Finset.Icc 0 (2 * k : ℤ) := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ Finset.mem_Icc.mpr
        ⟨hmin0 ▸ Finset.min'_le U x hx, (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2⟩)
      (by rw [hcardU, Int.card_Icc]; omega)
    refine absurd hsum (ne_of_lt (Finset.sum_neg (fun c hc ↦ ?_) hSpos))
    have hcI := Finset.mem_Icc.mp (hsub hc)
    have hcU : c ∉ U := fun h ↦ (Finset.mem_sdiff.mp h).2 hc
    rw [hUeq, Finset.mem_Icc] at hcU; omega
  · have hUeq : U = Finset.Icc (-(2 * k : ℤ)) 0 := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1, hmax0.symm ▸ Finset.le_max' U x hx⟩)
      (by rw [hcardU, Int.card_Icc]; omega)
    refine absurd hsum (ne_of_gt (Finset.sum_pos (fun c hc ↦ ?_) hSpos))
    have hcI := Finset.mem_Icc.mp (hsub hc)
    have hcU : c ∉ U := fun h ↦ (Finset.mem_sdiff.mp h).2 hc
    rw [hUeq, Finset.mem_Icc] at hcU; omega

/-- When `Q ⊆ centeredBoard (2 * k)` ($k \ge 1$) has `(0, 0)` as a lonely queen and its $2k$
vertical and $2k$ horizontal defined lines each have zero intercept sum, `(0, 0)` does not lie on
`uncovPerimeter (2 * k) Q` ($a < 0 < b$ and $a' < 0 < b'$). -/
theorem origin_notMem_uncovPerimeter {k : ℕ} (hk : 1 ≤ k) {Q : Finset (ℤ × ℤ)}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard (2 * k))
    (h0lon : (0, 0) ∈ lonelyQueensFinset Q)
    (hcardV : (slopeLines Q .vertical).card = 2 * k)
    (hcardH : (slopeLines Q .horizontal).card = 2 * k)
    (hsumV : (∑ L ∈ slopeLines Q .vertical, L.intercept) = 0)
    (hsumH : (∑ L ∈ slopeLines Q .horizontal, L.intercept) = 0) :
    (0, 0) ∉ uncovPerimeter (2 * k) Q := by
  have hUc : (uncovCols (2 * k) Q).Nonempty := ⟨0, lonely_fst_mem_uncovCols hsub h0lon⟩
  have hUr : (uncovRows (2 * k) Q).Nonempty := ⟨0, lonely_snd_mem_uncovRows hsub h0lon⟩
  have h0V : (0 : ℤ) ∉ interceptFinset Q .vertical := fun h ↦
    not_covers_of_mem_lonelyQueensFinset h0lon (mem_interceptFinset_iff.mp h) rfl
  have h0H : (0 : ℤ) ∉ interceptFinset Q .horizontal := fun h ↦
    not_covers_of_mem_lonelyQueensFinset h0lon (mem_interceptFinset_iff.mp h) rfl
  have ⟨ha_lt, hb_gt⟩ := uncov_zero_sum_strict_bounds hk (interceptFinset_vertical_subset hsub)
    (by rw [card_interceptFinset, hcardV]) (by rw [sum_interceptFinset, hsumV]) h0V hUc
  have ⟨ha'_lt, hb'_gt⟩ := uncov_zero_sum_strict_bounds hk (interceptFinset_horizontal_subset hsub)
    (by rw [card_interceptFinset, hcardH]) (by rw [sum_interceptFinset, hsumH]) h0H hUr
  intro hmem
  rcases (Finset.mem_filter.mp hmem).2 with h | h | h | h
  · exact not_le.mpr ha_lt (h _ (Finset.min'_mem _ hUc))
  · exact not_le.mpr hb_gt (h _ (Finset.max'_mem _ hUc))
  · exact not_le.mpr ha'_lt (h _ (Finset.min'_mem _ hUr))
  · exact not_le.mpr hb'_gt (h _ (Finset.max'_mem _ hUr))

/-- Under `NoThreeInALine Q` on `centeredBoard (2 * k)` ($k \ge 1$) with `Q.card = 4 * k + 1`,
`lonelyQueensFinset Q = {(0, 0)}`, and $2k$ vertical and $2k$ horizontal defined lines of zero
intercept sum, the perimeter `uncovPerimeter (2 * k) Q` is empty of queens. -/
theorem disjoint_uncovPerimeter_of_lonely_origin {k : ℕ} (hk : 1 ≤ k) {Q : Finset (ℤ × ℤ)}
    (hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard (2 * k))
    (hno : NoThreeInALine (Q : Set (ℤ × ℤ)))
    (hcardQ : Q.card = 4 * k + 1) (hlon : lonelyQueensFinset Q = {(0, 0)})
    (hcardV : (slopeLines Q .vertical).card = 2 * k)
    (hcardH : (slopeLines Q .horizontal).card = 2 * k)
    (hsumV : (∑ L ∈ slopeLines Q .vertical, L.intercept) = 0)
    (hsumH : (∑ L ∈ slopeLines Q .horizontal, L.intercept) = 0) :
    Disjoint (uncovPerimeter (2 * k) Q) Q := by
  rw [Finset.disjoint_left]
  intro p hpP hpQ
  have hp0 : p = (0, 0) := Finset.mem_singleton.mp
    (uncoveredBoard_inter_eq_singleton_lonely hsub hno hcardQ hlon hcardV ▸
      Finset.mem_inter.mpr ⟨uncovPerimeter_subset_uncoveredBoard _ _ hpP, hpQ⟩)
  exact origin_notMem_uncovPerimeter hk hsub (hlon ▸ Finset.mem_singleton_self _)
    hcardV hcardH hsumV hsumH (hp0 ▸ hpP)

/-- Centered Case 2 perimeter contradiction: no good placement `Q` of $4k + 1$ queens exists on
`centeredBoard (2 * k)` ($k \ge 1$) with lonely queen `(0, 0)`, $2k$ defined lines of each slope,
and zero intercept sum for each slope. -/
theorem caseTwo_perimeter_contradiction {k : ℕ} (hk : 1 ≤ k) {Q : Finset (ℤ × ℤ)}
    (hgood : IsGoodPlacement (centeredBoard (2 * k)) Q)
    (hcardQ : Q.card = 4 * k + 1)
    (hlon : lonelyQueensFinset Q = {(0, 0)})
    (hcardL : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k)
    (hsumL : ∀ s : QueenSlope, (∑ L ∈ slopeLines Q s, L.intercept) = 0) : False :=
  caseTwo_not_isGoodPlacement_of_notMem_uncovPerimeter hk hgood hcardQ hlon hcardL
    (origin_notMem_uncovPerimeter hk hgood.subset (hlon ▸ Finset.mem_singleton_self _)
      (hcardL .vertical) (hcardL .horizontal) (hsumL .vertical) (hsumL .horizontal))

end PerimeterExhaustion

end Papers.arxiv_2401_03119
