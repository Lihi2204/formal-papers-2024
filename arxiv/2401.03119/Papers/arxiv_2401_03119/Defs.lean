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

public import PaperLib.Combinatorics.Chessboard.Basic
public import PaperLib.Combinatorics.Chessboard.QueenLines
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

import Mathlib.Order.Lattice.Nat

/-!
# Centered Chessboards, Queen Lines, and Good Placements (`arXiv:2401.03119v1`, Section 2)

Core definitions and incidence lemmas from Section 2 of Oh,
Schmitt, and Wang, *Repeatedly applying the Combinatorial Nullstellensatz for Zero-sum Grids to
Martin Gardner's minimum no-3-in-a-line problem* (`arXiv:2401.03119v1`), built on the canonical
chessboard carriers in `PaperLib.Combinatorics.Chessboard`.

## Main declarations

- **Centered boards**: `centeredBoard`, `centeredBoardFinset`, `centeredSquareBoard`,
  `squareBoardFinset`, `centeredSquareBoard_two_mul_add_one`, `isRectangularBoard_centeredBoard`,
  `centeredBoard_eq_vadd_squareBoard`, `queenGraphCenteredIso`.
- **Queen lines**: `QueenSlope`, `QueenLine`, `QueenLine.Covers`, `QueenLine.through`,
  `QueenLine.eq_of_covers_two`, `QueenLine.ext_set`, `collinear_iff_exists_queenLine`, and bridges
  to `boardCol`, `boardRow`, `boardDiag`, and `boardAntidiag`.
- **No-3-in-a-line and good placements**: `NoThreeInALine`, `IsDefinedLine`, `definedLinesFinset`,
  `slopeLines`, `interceptFinset`, `IsLonelyQueen`, `lonelyQueensFinset`, `IsGoodPlacement`,
  `isGoodPlacement_iff_covered`, `card_filter_covers_eq_two`, `two_mul_card_definedLinesSlope_le`,
  `card_nonLonely_eq_two_mul_card_definedLinesSlope`, `exists_slopeLine_covers_of_card_eq`,
  `sum_intercept_nonLonely_eq_two_mul_sum_definedLines`.

## Source correspondence

`No3_1mod4Case.tex` (`arXiv:2401.03119v1`):
- Section 2 (`\label{section:definitions}`, lines 231–245): `centeredBoard`,
  `centeredSquareBoard` ($\overline{B}_n$), `QueenSlope`, `QueenLine`, `QueenLine.Covers`,
  `NoThreeInALine`, `IsDefinedLine`, `definedLinesFinset`, `IsLonelyQueen`,
  `lonelyQueensFinset`, `IsGoodPlacement`, `isGoodPlacement_iff_covered`,
  `two_mul_card_definedLinesSlope_le`, and `sum_intercept_nonLonely_eq_two_mul_sum_definedLines`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_03119

open Combinatorics.Chessboard
open scoped Pointwise

/-! ### 1. Centered Boards and Standard Finsets -/

section CenteredBoards

/-- The centered $(2m + 1) \times (2m + 1)$ chessboard $\{-m, \ldots, m\}^2$ on $\mathbb{Z}^2$. -/
def centeredBoard (m : ℕ) : Set (ℤ × ℤ) :=
  Set.Icc (-(m : ℤ)) m ×ˢ Set.Icc (-(m : ℤ)) m

/-- The centered $(2m + 1) \times (2m + 1)$ chessboard as a `Finset (ℤ × ℤ)`. -/
@[expose] def centeredBoardFinset (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m

/-- The centered $n \times n$ chessboard $\left[-\frac{n - 1}{2}, \frac{n - 1}{2}\right]^2$
($\overline{B}_n$ for odd $n$). -/
def centeredSquareBoard (n : ℕ) : Set (ℤ × ℤ) :=
  Set.Icc (-((n - 1 : ℤ) / 2)) ((n - 1 : ℤ) / 2) ×ˢ
    Set.Icc (-((n - 1 : ℤ) / 2)) ((n - 1 : ℤ) / 2)

/-- The $n \times n$ square chessboard $\{1, \ldots, n\}^2$ as a `Finset (ℤ × ℤ)`. -/
@[expose] def squareBoardFinset (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n

lemma centeredBoard_def (m : ℕ) :
    centeredBoard m = Set.Icc (-(m : ℤ)) m ×ˢ Set.Icc (-(m : ℤ)) m := by rfl

lemma centeredBoardFinset_def (m : ℕ) :
    centeredBoardFinset m = Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m := by rfl

lemma centeredSquareBoard_def (n : ℕ) :
    centeredSquareBoard n = Set.Icc (-((n - 1 : ℤ) / 2)) ((n - 1 : ℤ) / 2) ×ˢ
      Set.Icc (-((n - 1 : ℤ) / 2)) ((n - 1 : ℤ) / 2) := by rfl

lemma squareBoardFinset_def (n : ℕ) :
    squareBoardFinset n = Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n := by rfl

@[simp, grind =] lemma mem_centeredBoard_iff {m : ℕ} {p : ℤ × ℤ} :
    p ∈ centeredBoard m ↔ -(m : ℤ) ≤ p.1 ∧ p.1 ≤ m ∧ -(m : ℤ) ≤ p.2 ∧ p.2 ≤ m := by
  simp only [centeredBoard_def, Set.mem_prod, Set.mem_Icc, and_assoc]

@[simp, grind =] lemma mem_centeredBoardFinset_iff {m : ℕ} {p : ℤ × ℤ} :
    p ∈ centeredBoardFinset m ↔ -(m : ℤ) ≤ p.1 ∧ p.1 ≤ m ∧ -(m : ℤ) ≤ p.2 ∧ p.2 ≤ m := by
  simp only [centeredBoardFinset_def, Finset.mem_product, Finset.mem_Icc, and_assoc]

@[simp, grind =] lemma mem_centeredSquareBoard_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ centeredSquareBoard n ↔ -((n - 1 : ℤ) / 2) ≤ p.1 ∧ p.1 ≤ (n - 1 : ℤ) / 2 ∧
      -((n - 1 : ℤ) / 2) ≤ p.2 ∧ p.2 ≤ (n - 1 : ℤ) / 2 := by
  simp only [centeredSquareBoard_def, Set.mem_prod, Set.mem_Icc, and_assoc]

@[simp, grind =] lemma mem_squareBoardFinset_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ squareBoardFinset n ↔ 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n := by
  simp only [squareBoardFinset_def, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- For odd $n = 2m + 1$, `centeredSquareBoard (2 * m + 1)` equals `centeredBoard m`. -/
@[simp] theorem centeredSquareBoard_two_mul_add_one (m : ℕ) :
    centeredSquareBoard (2 * m + 1) = centeredBoard m := by
  ext ⟨x, y⟩
  simp only [mem_centeredSquareBoard_iff, mem_centeredBoard_iff]
  rw [show ((↑(2 * m + 1) : ℤ) - 1) / 2 = m by omega]

@[simp, norm_cast] lemma coe_centeredBoardFinset (m : ℕ) :
    (centeredBoardFinset m : Set (ℤ × ℤ)) = centeredBoard m := by
  ext p
  simp only [Finset.mem_coe, mem_centeredBoardFinset_iff, mem_centeredBoard_iff]

@[simp, norm_cast] lemma coe_squareBoardFinset (n : ℕ) :
    (squareBoardFinset n : Set (ℤ × ℤ)) = squareBoard n := by
  ext p
  simp only [Finset.mem_coe, mem_squareBoardFinset_iff, mem_squareBoard_iff]

@[simp] theorem card_centeredBoardFinset (m : ℕ) :
    (centeredBoardFinset m).card = (2 * m + 1) ^ 2 := by
  rw [centeredBoardFinset_def, Finset.card_product, Int.card_Icc,
    show ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 by omega, sq]

@[simp] theorem card_squareBoardFinset (n : ℕ) :
    (squareBoardFinset n).card = n ^ 2 := by
  rw [squareBoardFinset_def, Finset.card_product, Int.card_Icc,
    show ((n : ℤ) + 1 - 1).toNat = n by omega, sq]

/-- Finiteness of `centeredBoard m`. -/
theorem finite_centeredBoard (m : ℕ) : (centeredBoard m).Finite := by
  rw [← coe_centeredBoardFinset]
  exact Finset.finite_toSet _

@[simp, grind =] theorem ncard_centeredBoard (m : ℕ) :
    (centeredBoard m).ncard = (2 * m + 1) ^ 2 := by
  rw [← coe_centeredBoardFinset, Set.ncard_coe_finset, card_centeredBoardFinset]

/-- Every centered board `centeredBoard m` is rectangular. -/
theorem isRectangularBoard_centeredBoard (m : ℕ) : IsRectangularBoard (centeredBoard m) := by
  rw [centeredBoard_def]
  exact IsRectangularBoard.prod Set.ordConnected_Icc Set.ordConnected_Icc

/-- `centeredBoard m` is the translate of `squareBoard (2 * m + 1)` by $(-m - 1, -m - 1)$. -/
theorem centeredBoard_eq_vadd_squareBoard (m : ℕ) :
    centeredBoard m = (-(m : ℤ) - 1, -(m : ℤ) - 1) +ᵥ squareBoard (2 * m + 1) := by
  ext ⟨x, y⟩
  simp only [mem_centeredBoard_iff, Set.mem_vadd_set, vadd_eq_add,
    mem_squareBoard_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  exact ⟨fun h ↦ ⟨(x + m + 1, y + m + 1), by omega⟩, fun ⟨_, _, _, _⟩ ↦ by omega⟩

/-- `squareBoard (2 * m + 1)` is the translate of `centeredBoard m` by $(m + 1, m + 1)$. -/
theorem squareBoard_two_mul_add_one_eq_vadd_centeredBoard (m : ℕ) :
    squareBoard (2 * m + 1) = ((m : ℤ) + 1, (m : ℤ) + 1) +ᵥ centeredBoard m := by
  ext ⟨x, y⟩
  simp only [mem_squareBoard_iff, Set.mem_vadd_set, vadd_eq_add,
    mem_centeredBoard_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  exact ⟨fun h ↦ ⟨(x - m - 1, y - m - 1), by omega⟩, fun ⟨_, _, _, _⟩ ↦ by omega⟩

/-- Canonical graph isomorphism from `queenGraph (squareBoard (2 * m + 1))` to
`queenGraph (centeredBoard m)` induced by translation. -/
def queenGraphCenteredIso (m : ℕ) :
    queenGraph (squareBoard (2 * m + 1)) ≃g queenGraph (centeredBoard m) where
  toEquiv :=
    { toFun := fun w ↦
        ⟨(queenGraphTranslateIso _ (-(m : ℤ) - 1) (-(m : ℤ) - 1) w : ℤ × ℤ),
          (centeredBoard_eq_vadd_squareBoard m).symm ▸
            (queenGraphTranslateIso _ (-(m : ℤ) - 1) (-(m : ℤ) - 1) w).2⟩
      invFun := fun z ↦ (queenGraphTranslateIso _ (-(m : ℤ) - 1) (-(m : ℤ) - 1)).symm
        ⟨z.1, centeredBoard_eq_vadd_squareBoard m ▸ z.2⟩
      left_inv := fun w ↦ by ext <;> simp [queenGraphTranslateIso_apply]
      right_inv := fun z ↦ by ext <;> simp }
  map_rel_iff' {w₁ w₂} := by
    rw [queenGraph_adj]
    exact (queenGraphTranslateIso (squareBoard (2 * m + 1))
      (-(m : ℤ) - 1) (-(m : ℤ) - 1)).map_adj_iff (v := w₁) (w := w₂)

@[simp, grind =] lemma queenGraphCenteredIso_apply (m : ℕ) (w : squareBoard (2 * m + 1)) :
    (queenGraphCenteredIso m w : ℤ × ℤ) = (w.1.1 - m - 1, w.1.2 - m - 1) := by
  rw [show (queenGraphCenteredIso m w : ℤ × ℤ) =
      (queenGraphTranslateIso _ (-(m : ℤ) - 1) (-(m : ℤ) - 1) w : ℤ × ℤ) from rfl,
    queenGraphTranslateIso_apply]
  ext <;> dsimp <;> omega

@[simp, grind =] lemma queenGraphCenteredIso_symm_apply (m : ℕ) (z : centeredBoard m) :
    ((queenGraphCenteredIso m).symm z : ℤ × ℤ) = (z.1.1 + m + 1, z.1.2 + m + 1) := by
  rw [show ((queenGraphCenteredIso m).symm z : ℤ × ℤ) =
      ((queenGraphTranslateIso _ (-(m : ℤ) - 1) (-(m : ℤ) - 1)).symm
        ⟨z.1, centeredBoard_eq_vadd_squareBoard m ▸ z.2⟩ : ℤ × ℤ) from rfl,
    queenGraphTranslateIso_symm_apply]
  ext <;> dsimp <;> omega

end CenteredBoards

/-! ### 2. Queen Lines and Bridges to `QueenLines` -/

section QueenLines

/-- The four queen-line directions: vertical ($\infty$), horizontal ($0$), positive diagonal ($+1$),
and negative antidiagonal ($-1$). -/
inductive QueenSlope : Type
  | vertical
  | horizontal
  | diagPos
  | diagNeg
  deriving Repr

/-- Explicit kernel-reducible `DecidableEq` instance for `QueenSlope`. -/
instance instDecidableEqQueenSlope : DecidableEq QueenSlope
  | .vertical, .vertical => isTrue rfl
  | .vertical, .horizontal => isFalse nofun
  | .vertical, .diagPos => isFalse nofun
  | .vertical, .diagNeg => isFalse nofun
  | .horizontal, .vertical => isFalse nofun
  | .horizontal, .horizontal => isTrue rfl
  | .horizontal, .diagPos => isFalse nofun
  | .horizontal, .diagNeg => isFalse nofun
  | .diagPos, .vertical => isFalse nofun
  | .diagPos, .horizontal => isFalse nofun
  | .diagPos, .diagPos => isTrue rfl
  | .diagPos, .diagNeg => isFalse nofun
  | .diagNeg, .vertical => isFalse nofun
  | .diagNeg, .horizontal => isFalse nofun
  | .diagNeg, .diagPos => isFalse nofun
  | .diagNeg, .diagNeg => isTrue rfl

/-- Explicit `Fintype` instance for `QueenSlope`. -/
instance instFintypeQueenSlope : Fintype QueenSlope where
  elems := ⟨↑[QueenSlope.vertical, .horizontal, .diagPos, .diagNeg], by decide⟩
  complete s := by cases s <;> decide

@[simp] lemma card_queenSlope : Fintype.card QueenSlope = 4 := rfl

/-- A lattice queen line, determined by its `slope` and integer `intercept`. -/
@[ext] structure QueenLine : Type where
  /-- The direction (slope $\infty, 0, +1, -1$) of the line. -/
  slope : QueenSlope
  /-- The integer intercept ($x$, $y$, $x - y$, or $x + y$) of the line. -/
  intercept : ℤ
  deriving Repr

/-- Explicit kernel-reducible `DecidableEq` instance for `QueenLine`. -/
instance instDecidableEqQueenLine : DecidableEq QueenLine := fun ⟨s₁, c₁⟩ ⟨s₂, c₂⟩ ↦
  match decEq s₁ s₂, decEq c₁ c₂ with
  | isTrue hs, isTrue hc => isTrue (hs ▸ hc ▸ rfl)
  | isFalse hs, _ => isFalse (fun h ↦ hs (congrArg QueenLine.slope h))
  | _, isFalse hc => isFalse (fun h ↦ hc (congrArg QueenLine.intercept h))

/-- Incidence predicate: `L` covers `p : ℤ × ℤ` when `p` lies in the zero locus of `L`. -/
@[expose] def QueenLine.Covers (L : QueenLine) (p : ℤ × ℤ) : Prop :=
  match L.slope with
  | .vertical => p.1 = L.intercept
  | .horizontal => p.2 = L.intercept
  | .diagPos => p.1 - p.2 = L.intercept
  | .diagNeg => p.1 + p.2 = L.intercept

lemma QueenLine.covers_def (L : QueenLine) (p : ℤ × ℤ) :
    L.Covers p ↔ match L.slope with
      | .vertical => p.1 = L.intercept
      | .horizontal => p.2 = L.intercept
      | .diagPos => p.1 - p.2 = L.intercept
      | .diagNeg => p.1 + p.2 = L.intercept := by rfl

/-- Decidability of `QueenLine.Covers`, defined in term mode for kernel `decide` reduction. -/
instance instDecidableRelQueenLineCovers : DecidableRel QueenLine.Covers := fun L p ↦
  match L with
  | ⟨.vertical, _⟩ => inferInstanceAs (Decidable (p.1 = _))
  | ⟨.horizontal, _⟩ => inferInstanceAs (Decidable (p.2 = _))
  | ⟨.diagPos, _⟩ => inferInstanceAs (Decidable (p.1 - p.2 = _))
  | ⟨.diagNeg, _⟩ => inferInstanceAs (Decidable (p.1 + p.2 = _))

@[simp, grind =] lemma QueenLine.covers_vertical_iff (c : ℤ) (p : ℤ × ℤ) :
    (⟨.vertical, c⟩ : QueenLine).Covers p ↔ p.1 = c := by rfl

@[simp, grind =] lemma QueenLine.covers_horizontal_iff (c : ℤ) (p : ℤ × ℤ) :
    (⟨.horizontal, c⟩ : QueenLine).Covers p ↔ p.2 = c := by rfl

@[simp, grind =] lemma QueenLine.covers_diagPos_iff (c : ℤ) (p : ℤ × ℤ) :
    (⟨.diagPos, c⟩ : QueenLine).Covers p ↔ p.1 - p.2 = c := by rfl

@[simp, grind =] lemma QueenLine.covers_diagNeg_iff (c : ℤ) (p : ℤ × ℤ) :
    (⟨.diagNeg, c⟩ : QueenLine).Covers p ↔ p.1 + p.2 = c := by rfl

/-- The unique queen line of slope `s` passing through `p : ℤ × ℤ`. -/
@[expose] def QueenLine.through (s : QueenSlope) (p : ℤ × ℤ) : QueenLine where
  slope := s
  intercept := match s with
    | .vertical => p.1
    | .horizontal => p.2
    | .diagPos => p.1 - p.2
    | .diagNeg => p.1 + p.2

@[simp] lemma QueenLine.slope_through (s : QueenSlope) (p : ℤ × ℤ) :
    (QueenLine.through s p).slope = s := by rfl

lemma QueenLine.intercept_through_vertical (p : ℤ × ℤ) :
    (QueenLine.through .vertical p).intercept = p.1 := by rfl

lemma QueenLine.intercept_through_horizontal (p : ℤ × ℤ) :
    (QueenLine.through .horizontal p).intercept = p.2 := by rfl

lemma QueenLine.intercept_through_diagPos (p : ℤ × ℤ) :
    (QueenLine.through .diagPos p).intercept = p.1 - p.2 := by rfl

lemma QueenLine.intercept_through_diagNeg (p : ℤ × ℤ) :
    (QueenLine.through .diagNeg p).intercept = p.1 + p.2 := by rfl

@[simp] lemma QueenLine.through_vertical (p : ℤ × ℤ) :
    QueenLine.through .vertical p = ⟨.vertical, p.1⟩ := by rfl

@[simp] lemma QueenLine.through_horizontal (p : ℤ × ℤ) :
    QueenLine.through .horizontal p = ⟨.horizontal, p.2⟩ := by rfl

@[simp] lemma QueenLine.through_diagPos (p : ℤ × ℤ) :
    QueenLine.through .diagPos p = ⟨.diagPos, p.1 - p.2⟩ := by rfl

@[simp] lemma QueenLine.through_diagNeg (p : ℤ × ℤ) :
    QueenLine.through .diagNeg p = ⟨.diagNeg, p.1 + p.2⟩ := by rfl

@[simp] lemma QueenLine.through_covers_self (s : QueenSlope) (p : ℤ × ℤ) :
    (QueenLine.through s p).Covers p := by
  cases s <;> simp

lemma QueenLine.covers_iff_eq_through {L : QueenLine} {p : ℤ × ℤ} :
    L.Covers p ↔ L = QueenLine.through L.slope p := by
  rcases L with ⟨s, c⟩
  cases s <;> simp [QueenLine.ext_iff, eq_comm]

lemma QueenLine.through_covers_iff (s : QueenSlope) (p q : ℤ × ℤ) :
    (QueenLine.through s p).Covers q ↔ QueenLine.through s p = QueenLine.through s q :=
  QueenLine.covers_iff_eq_through

lemma QueenLine.eq_of_covers_of_slope_eq {L₁ L₂ : QueenLine} {p : ℤ × ℤ}
    (h₁ : L₁.Covers p) (h₂ : L₂.Covers p) (hs : L₁.slope = L₂.slope) : L₁ = L₂ := by
  rw [QueenLine.covers_iff_eq_through.mp h₁, QueenLine.covers_iff_eq_through.mp h₂, hs]

/-- Any two distinct squares `u ≠ v` are covered by at most one common `QueenLine`. -/
theorem QueenLine.eq_of_covers_two {L₁ L₂ : QueenLine} {u v : ℤ × ℤ} (huv : u ≠ v)
    (h₁u : L₁.Covers u) (h₁v : L₁.Covers v) (h₂u : L₂.Covers u) (h₂v : L₂.Covers v) :
    L₁ = L₂ := by
  rcases L₁ with ⟨s₁, c₁⟩
  rcases L₂ with ⟨s₂, c₂⟩
  cases s₁ <;> cases s₂ <;>
    simp only [covers_vertical_iff, covers_horizontal_iff, covers_diagPos_iff,
      covers_diagNeg_iff] at h₁u h₁v h₂u h₂v <;>
    first | exact congrArg (QueenLine.mk _) (by omega)
          | exact False.elim (huv (Prod.ext (by omega) (by omega)))

lemma QueenLine.exists_pair_covers (L : QueenLine) :
    ∃ u v : ℤ × ℤ, u ≠ v ∧ L.Covers u ∧ L.Covers v := by
  rcases L with ⟨s, c⟩
  cases s
  · exact ⟨(c, 0), (c, 1), fun h ↦ by have := congrArg Prod.snd h; omega, by simp, by simp⟩
  · exact ⟨(0, c), (1, c), fun h ↦ by have := congrArg Prod.fst h; omega, by simp, by simp⟩
  · exact ⟨(c, 0), (c + 1, 1), fun h ↦ by have := congrArg Prod.snd h; omega, by simp, by simp⟩
  · exact ⟨(c, 0), (c - 1, 1), fun h ↦ by have := congrArg Prod.snd h; omega, by simp, by simp⟩

lemma QueenLine.ext_covers {L₁ L₂ : QueenLine} (h : ∀ p : ℤ × ℤ, L₁.Covers p ↔ L₂.Covers p) :
    L₁ = L₂ :=
  let ⟨u, v, huv, h₁u, h₁v⟩ := L₁.exists_pair_covers
  QueenLine.eq_of_covers_two huv h₁u h₁v ((h u).mp h₁u) ((h v).mp h₁v)

/-- Extensionality of `QueenLine` via its zero locus set in $\mathbb{Z} \times \mathbb{Z}$. -/
theorem QueenLine.ext_set {L₁ L₂ : QueenLine}
    (h : {p : ℤ × ℤ | L₁.Covers p} = {p : ℤ × ℤ | L₂.Covers p}) : L₁ = L₂ :=
  QueenLine.ext_covers fun p ↦ by simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp h p

/-- Two distinct squares `u ≠ v` are queen-adjacent iff they are covered by a common `QueenLine`.
-/
theorem collinear_iff_exists_queenLine {u v : ℤ × ℤ} (huv : u ≠ v) :
    queenAdj u v ↔ ∃ L : QueenLine, L.Covers u ∧ L.Covers v := by
  rw [queenAdj_iff_sub_or_add]
  refine ⟨?_, fun ⟨⟨s, c⟩, hu, hv⟩ ↦ ⟨huv, ?_⟩⟩
  · rintro ⟨_, h | h | h | h⟩
    exacts [⟨⟨.vertical, u.1⟩, by simp, by simp [h.symm]⟩,
      ⟨⟨.horizontal, u.2⟩, by simp, by simp [h.symm]⟩,
      ⟨⟨.diagPos, u.1 - u.2⟩, by simp, by simp [h.symm]⟩,
      ⟨⟨.diagNeg, u.1 + u.2⟩, by simp, by simp [h.symm]⟩]
  · cases s <;> simp only [QueenLine.covers_vertical_iff, QueenLine.covers_horizontal_iff,
      QueenLine.covers_diagPos_iff, QueenLine.covers_diagNeg_iff] at hu hv
    exacts [Or.inl (hu.trans hv.symm), Or.inr (Or.inl (hu.trans hv.symm)),
      Or.inr (Or.inr (Or.inl (hu.trans hv.symm))), Or.inr (Or.inr (Or.inr (hu.trans hv.symm)))]

/-- Every queen-adjacent pair `u, v` determines a unique `QueenLine` covering both. -/
theorem existsUnique_queenLine_of_queenAdj {u v : ℤ × ℤ} (h : queenAdj u v) :
    ∃! L : QueenLine, L.Covers u ∧ L.Covers v :=
  have huv : u ≠ v := ((queenAdj_def u v).mp h).1
  let ⟨L, hLu, hLv⟩ := (collinear_iff_exists_queenLine huv).mp h
  ⟨L, ⟨hLu, hLv⟩, fun _ ⟨hL'u, hL'v⟩ ↦ QueenLine.eq_of_covers_two huv hL'u hL'v hLu hLv⟩

lemma subsingleton_inter_covers_of_ne {L₁ L₂ : QueenLine} (hne : L₁ ≠ L₂) :
    ({p : ℤ × ℤ | L₁.Covers p} ∩ {p : ℤ × ℤ | L₂.Covers p}).Subsingleton := fun _ hu _ hv ↦ by
  by_contra huv
  exact hne (QueenLine.eq_of_covers_two huv hu.1 hv.1 hu.2 hv.2)

lemma setOf_covers_vertical_eq_boardCol (B : Set (ℤ × ℤ)) (a : ℤ) :
    {v : B | (⟨.vertical, a⟩ : QueenLine).Covers v.1} = boardCol B a := by
  ext v
  simp

lemma setOf_covers_horizontal_eq_boardRow (B : Set (ℤ × ℤ)) (b : ℤ) :
    {v : B | (⟨.horizontal, b⟩ : QueenLine).Covers v.1} = boardRow B b := by
  ext v
  simp

lemma setOf_covers_diagPos_eq_boardDiag (B : Set (ℤ × ℤ)) (c : ℤ) :
    {v : B | (⟨.diagPos, c⟩ : QueenLine).Covers v.1} = boardDiag B c := by
  ext v
  simp

lemma setOf_covers_diagNeg_eq_boardAntidiag (B : Set (ℤ × ℤ)) (d : ℤ) :
    {v : B | (⟨.diagNeg, d⟩ : QueenLine).Covers v.1} = boardAntidiag B d := by
  ext v
  simp

/-- Every `QueenLine` restricted to a board `B` forms a clique in `queenGraph B`. -/
theorem isClique_setOf_covers (B : Set (ℤ × ℤ)) (L : QueenLine) :
    (queenGraph B).IsClique {v : B | L.Covers v.1} := by
  rcases L with ⟨s, c⟩
  cases s
  · rw [setOf_covers_vertical_eq_boardCol]; exact isClique_boardCol B c
  · rw [setOf_covers_horizontal_eq_boardRow]; exact isClique_boardRow B c
  · rw [setOf_covers_diagPos_eq_boardDiag]; exact isClique_boardDiag B c
  · rw [setOf_covers_diagNeg_eq_boardAntidiag]; exact isClique_boardAntidiag B c

end QueenLines

/-! ### 3. No-3-in-a-Line, Defined Lines, Lonely Queens, and Good Placements -/

section GoodPlacements

/-- A placement `S : Set (ℤ × ℤ)` has no three queens in a line if no `QueenLine` covers three
distinct points of `S`. -/
def NoThreeInALine (S : Set (ℤ × ℤ)) : Prop :=
  ∀ L : QueenLine, ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S,
    L.Covers p₁ → L.Covers p₂ → L.Covers p₃ → p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃

lemma noThreeInALine_def (S : Set (ℤ × ℤ)) :
    NoThreeInALine S ↔ ∀ L : QueenLine, ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S,
      L.Covers p₁ → L.Covers p₂ → L.Covers p₃ → p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by rfl

lemma noThreeInALine_iff_not_exists (S : Set (ℤ × ℤ)) :
    NoThreeInALine S ↔ ¬ ∃ L : QueenLine, ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S,
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L.Covers p₁ ∧ L.Covers p₂ ∧ L.Covers p₃ :=
  ⟨fun h ⟨L, p₁, hp₁, p₂, hp₂, p₃, hp₃, _, _, _, h1, h2, h3⟩ ↦ by
    rcases h L p₁ hp₁ p₂ hp₂ p₃ hp₃ h1 h2 h3 with rfl | rfl | rfl <;> contradiction,
   fun h L p₁ hp₁ p₂ hp₂ p₃ hp₃ h1 h2 h3 ↦ by
    by_contra hne; push Not at hne
    exact h ⟨L, p₁, hp₁, p₂, hp₂, p₃, hp₃, hne.1, hne.2.1, hne.2.2, h1, h2, h3⟩⟩

lemma NoThreeInALine.mono {S T : Set (ℤ × ℤ)} (hST : S ⊆ T) (hT : NoThreeInALine T) :
    NoThreeInALine S := fun L p₁ hp₁ p₂ hp₂ p₃ hp₃ ↦ hT L p₁ (hST hp₁) p₂ (hST hp₂) p₃ (hST hp₃)

@[simp] lemma noThreeInALine_empty : NoThreeInALine ∅ := fun _ _ hp₁ ↦ hp₁.elim

lemma noThreeInALine_singleton (p : ℤ × ℤ) : NoThreeInALine {p} := fun _ _ h1 _ h2 _ _ _ _ _ ↦
  Or.inl (h1.trans h2.symm)

lemma noThreeInALine_pair (p q : ℤ × ℤ) : NoThreeInALine {p, q} := fun _ _ h1 _ h2 _ h3 _ _ _ ↦ by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> tauto

/-- Decidability of `NoThreeInALine` on finite `Finset` placements. -/
theorem noThreeInALine_finset_iff {Q : Finset (ℤ × ℤ)} :
    NoThreeInALine (Q : Set (ℤ × ℤ)) ↔
      ∀ L : QueenLine, (Q.filter (fun p ↦ L.Covers p)).card ≤ 2 := by
  rw [noThreeInALine_iff_not_exists]
  refine ⟨fun h L ↦ ?_, fun h ⟨L, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, h1, h2, h3⟩ ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hlt
    simp only [Finset.mem_filter] at hp₁ hp₂ hp₃
    exact h ⟨L, p₁, hp₁.1, p₂, hp₂.1, p₃, hp₃.1, h12, h13, h23, hp₁.2, hp₂.2, hp₃.2⟩
  · exact absurd (Finset.two_lt_card.mpr ⟨p₁, Finset.mem_filter.mpr ⟨hp₁, h1⟩,
      p₂, Finset.mem_filter.mpr ⟨hp₂, h2⟩, p₃, Finset.mem_filter.mpr ⟨hp₃, h3⟩, h12, h13, h23⟩)
      (not_lt.mpr (h L))

/-- Finite characterization of `NoThreeInALine` avoiding quantification over all `QueenLine`s. -/
theorem noThreeInALine_finset_iff_forall_mem {Q : Finset (ℤ × ℤ)} :
    NoThreeInALine (Q : Set (ℤ × ℤ)) ↔
      ∀ p₁ ∈ Q, ∀ p₂ ∈ Q, ∀ p₃ ∈ Q, ∀ s : QueenSlope,
        (QueenLine.through s p₁).Covers p₂ → (QueenLine.through s p₁).Covers p₃ →
          p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
  refine ⟨fun h p₁ hp₁ p₂ hp₂ p₃ hp₃ s h2 h3 ↦
    h (QueenLine.through s p₁) p₁ hp₁ p₂ hp₂ p₃ hp₃ (QueenLine.through_covers_self s p₁) h2 h3,
    fun h L p₁ hp₁ p₂ hp₂ p₃ hp₃ h1 h2 h3 ↦ ?_⟩
  have hL : L = QueenLine.through L.slope p₁ := QueenLine.covers_iff_eq_through.mp h1
  rw [hL] at h2 h3
  exact h p₁ hp₁ p₂ hp₂ p₃ hp₃ L.slope h2 h3

/-- A `QueenLine` is defined by `S` if it covers at least two distinct queens of `S`. -/
def IsDefinedLine (S : Set (ℤ × ℤ)) (L : QueenLine) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L.Covers p ∧ L.Covers q

lemma isDefinedLine_def (S : Set (ℤ × ℤ)) (L : QueenLine) :
    IsDefinedLine S L ↔ ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L.Covers p ∧ L.Covers q := by rfl

lemma IsDefinedLine.mono {S T : Set (ℤ × ℤ)} (hST : S ⊆ T) {L : QueenLine}
    (hL : IsDefinedLine S L) : IsDefinedLine T L :=
  let ⟨p, hp, q, hq, hpq, hLp, hLq⟩ := hL
  ⟨p, hST hp, q, hST hq, hpq, hLp, hLq⟩

lemma isDefinedLine_finset_iff {Q : Finset (ℤ × ℤ)} {L : QueenLine} :
    IsDefinedLine (Q : Set (ℤ × ℤ)) L ↔ 2 ≤ (Q.filter (fun p ↦ L.Covers p)).card :=
  ⟨fun ⟨p, hp, q, hq, hpq, hLp, hLq⟩ ↦ Finset.one_lt_card.mpr
    ⟨p, Finset.mem_filter.mpr ⟨hp, hLp⟩, q, Finset.mem_filter.mpr ⟨hq, hLq⟩, hpq⟩, fun h ↦ by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h
    simp only [Finset.mem_filter] at hp hq
    exact ⟨p, hp.1, q, hq.1, hpq, hp.2, hq.2⟩⟩

/-- The finite set of all `QueenLine`s defined by collinear pairs of `Q : Finset (ℤ × ℤ)`. -/
@[expose] def definedLinesFinset (Q : Finset (ℤ × ℤ)) : Finset QueenLine :=
  (Q.biUnion fun p ↦ (Finset.univ : Finset QueenSlope).image (QueenLine.through · p)).filter
    (fun L ↦ 2 ≤ (Q.filter (fun p ↦ L.Covers p)).card)

@[simp, grind =] theorem mem_definedLinesFinset_iff {Q : Finset (ℤ × ℤ)} {L : QueenLine} :
    L ∈ definedLinesFinset Q ↔ IsDefinedLine (Q : Set (ℤ × ℤ)) L := by
  rw [definedLinesFinset, Finset.mem_filter, isDefinedLine_finset_iff, and_iff_right_iff_imp]
  intro hcard
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hcard)
  rw [Finset.mem_filter] at hp
  exact Finset.mem_biUnion.mpr ⟨p, hp.1, Finset.mem_image.mpr
    ⟨L.slope, Finset.mem_univ _, (QueenLine.covers_iff_eq_through.mp hp.2).symm⟩⟩

@[simp] lemma definedLinesFinset_empty : definedLinesFinset ∅ = ∅ := by
  ext L
  simp [isDefinedLine_def]

lemma definedLinesFinset_mono {Q₁ Q₂ : Finset (ℤ × ℤ)} (h : Q₁ ⊆ Q₂) :
    definedLinesFinset Q₁ ⊆ definedLinesFinset Q₂ := fun _ hL ↦
  mem_definedLinesFinset_iff.mpr ((mem_definedLinesFinset_iff.mp hL).mono (Finset.coe_subset.mpr h))

/-- The finite set of lines defined by `Q` having fixed slope `s`. -/
@[expose] def slopeLines (Q : Finset (ℤ × ℤ)) (s : QueenSlope) : Finset QueenLine :=
  (definedLinesFinset Q).filter (fun L ↦ L.slope = s)

lemma slopeLines_def (Q : Finset (ℤ × ℤ)) (s : QueenSlope) :
    slopeLines Q s = (definedLinesFinset Q).filter (fun L ↦ L.slope = s) := by rfl

@[simp, grind =] lemma mem_slopeLines_iff {Q : Finset (ℤ × ℤ)} {s : QueenSlope} {L : QueenLine} :
    L ∈ slopeLines Q s ↔ L ∈ definedLinesFinset Q ∧ L.slope = s :=
  Finset.mem_filter

/-- The finite set of integer intercepts of lines defined by `Q` of slope `s`. -/
@[expose] def interceptFinset (Q : Finset (ℤ × ℤ)) (s : QueenSlope) : Finset ℤ :=
  (slopeLines Q s).image QueenLine.intercept

lemma interceptFinset_def (Q : Finset (ℤ × ℤ)) (s : QueenSlope) :
    interceptFinset Q s = (slopeLines Q s).image QueenLine.intercept := by rfl

@[simp, grind =] lemma mem_interceptFinset_iff {Q : Finset (ℤ × ℤ)} {s : QueenSlope} {c : ℤ} :
    c ∈ interceptFinset Q s ↔ (⟨s, c⟩ : QueenLine) ∈ definedLinesFinset Q := by
  simp only [interceptFinset, Finset.mem_image, mem_slopeLines_iff]
  refine ⟨fun ⟨L, ⟨hL, hs⟩, hc⟩ ↦ ?_, fun h ↦ ⟨⟨s, c⟩, ⟨h, rfl⟩, rfl⟩⟩
  exact (QueenLine.ext hs hc : L = ⟨s, c⟩) ▸ hL

lemma injOn_intercept_slopeLines (Q : Finset (ℤ × ℤ)) (s : QueenSlope) :
    ((slopeLines Q s : Finset QueenLine) : Set QueenLine).InjOn QueenLine.intercept := by
  intro L₁ hL₁ L₂ hL₂ hc
  rw [Finset.mem_coe, mem_slopeLines_iff] at hL₁ hL₂
  exact QueenLine.ext (hL₁.2.trans hL₂.2.symm) hc

@[simp] lemma card_interceptFinset (Q : Finset (ℤ × ℤ)) (s : QueenSlope) :
    (interceptFinset Q s).card = (slopeLines Q s).card :=
  Finset.card_image_of_injOn (injOn_intercept_slopeLines Q s)

lemma sum_interceptFinset (Q : Finset (ℤ × ℤ)) (s : QueenSlope) :
    ∑ c ∈ interceptFinset Q s, c = ∑ L ∈ slopeLines Q s, L.intercept :=
  Finset.sum_image (injOn_intercept_slopeLines Q s)

/-- A queen `q ∈ S` is lonely if it is not queen-adjacent to any other queen in `S`. -/
def IsLonelyQueen (S : Set (ℤ × ℤ)) (q : ℤ × ℤ) : Prop :=
  q ∈ S ∧ ∀ r ∈ S, r ≠ q → ¬ queenAdj q r

lemma isLonelyQueen_def (S : Set (ℤ × ℤ)) (q : ℤ × ℤ) :
    IsLonelyQueen S q ↔ q ∈ S ∧ ∀ r ∈ S, r ≠ q → ¬ queenAdj q r := by rfl

lemma IsLonelyQueen.mem {S : Set (ℤ × ℤ)} {q : ℤ × ℤ} (h : IsLonelyQueen S q) : q ∈ S := h.1

/-- A queen `q ∈ S` is lonely iff it is not covered by any line defined by `S`. -/
theorem isLonelyQueen_iff_not_isDefinedLine {S : Set (ℤ × ℤ)} {q : ℤ × ℤ} :
    IsLonelyQueen S q ↔ q ∈ S ∧ ∀ L : QueenLine, IsDefinedLine S L → ¬ L.Covers q := by
  refine and_congr_right fun hq ↦ ⟨fun h L ⟨p₁, hp₁, p₂, hp₂, hp12, h1, h2⟩ hLq ↦ ?_,
    fun h r hr hrq hadj ↦ ?_⟩
  · by_cases hp1q : p₁ = q
    · exact h p₂ hp₂ (fun h2q ↦ hp12 (hp1q.trans h2q.symm))
        ((collinear_iff_exists_queenLine (fun hq2 ↦ hp12 (hp1q.trans hq2))).mpr ⟨L, hLq, h2⟩)
    · exact h p₁ hp₁ hp1q ((collinear_iff_exists_queenLine (Ne.symm hp1q)).mpr ⟨L, hLq, h1⟩)
  · obtain ⟨L, hLq, hLr⟩ := (collinear_iff_exists_queenLine hrq.symm).mp hadj
    exact h L ⟨q, hq, r, hr, hrq.symm, hLq, hLr⟩ hLq

lemma isLonelyQueen_iff_not_isDefinedLine_of_mem {S : Set (ℤ × ℤ)} {q : ℤ × ℤ} (hq : q ∈ S) :
    IsLonelyQueen S q ↔ ∀ L : QueenLine, IsDefinedLine S L → ¬ L.Covers q := by
  rw [isLonelyQueen_iff_not_isDefinedLine, and_iff_right hq]

/-- The finite set of lonely queens in `Q : Finset (ℤ × ℤ)`. -/
@[expose] def lonelyQueensFinset (Q : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  Q.filter (fun q ↦ ∀ r ∈ Q, r ≠ q → ∀ s : QueenSlope, ¬ (QueenLine.through s q).Covers r)

@[simp, grind =] theorem mem_lonelyQueensFinset_iff {Q : Finset (ℤ × ℤ)} {q : ℤ × ℤ} :
    q ∈ lonelyQueensFinset Q ↔ IsLonelyQueen (Q : Set (ℤ × ℤ)) q := by
  simp only [lonelyQueensFinset, Finset.mem_filter, Finset.mem_coe, isLonelyQueen_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ forall_congr' fun hrq ↦ ?_
  rw [collinear_iff_exists_queenLine hrq.symm]
  refine ⟨fun h ⟨L, hLq, hLr⟩ ↦ h L.slope (QueenLine.covers_iff_eq_through.mp hLq ▸ hLr),
    fun h s hs ↦ h ⟨QueenLine.through s q, QueenLine.through_covers_self s q, hs⟩⟩

/-- Every lonely queen of `Q` belongs to `Q`. -/
theorem lonelyQueensFinset_subset (Q : Finset (ℤ × ℤ)) : lonelyQueensFinset Q ⊆ Q :=
  Finset.filter_subset _ _

@[simp] lemma lonelyQueensFinset_empty : lonelyQueensFinset ∅ = ∅ := by
  ext q
  simp [isLonelyQueen_def]

lemma not_covers_of_mem_lonelyQueensFinset {Q : Finset (ℤ × ℤ)} {q : ℤ × ℤ}
    (hq : q ∈ lonelyQueensFinset Q) {L : QueenLine} (hL : L ∈ definedLinesFinset Q) :
    ¬ L.Covers q := by
  rw [mem_lonelyQueensFinset_iff, isLonelyQueen_iff_not_isDefinedLine] at hq
  exact hq.2 L (mem_definedLinesFinset_iff.mp hL)

lemma mem_sdiff_lonelyQueensFinset_iff_exists_definedLine {Q : Finset (ℤ × ℤ)} {q : ℤ × ℤ} :
    q ∈ Q \ lonelyQueensFinset Q ↔ q ∈ Q ∧ ∃ L ∈ definedLinesFinset Q, L.Covers q := by
  rw [Finset.mem_sdiff, mem_lonelyQueensFinset_iff, isLonelyQueen_iff_not_isDefinedLine]
  refine ⟨fun ⟨hq, h⟩ ↦ ⟨hq, ?_⟩,
    fun ⟨hq, L, hL, hLq⟩ ↦ ⟨hq, fun ⟨_, h⟩ ↦ h L (mem_definedLinesFinset_iff.mp hL) hLq⟩⟩
  by_contra hnone; push Not at hnone
  exact h ⟨hq, fun L hL ↦ hnone L (mem_definedLinesFinset_iff.mpr hL)⟩

/-- A finite placement `Q` on `B` is good if `Q ⊆ B`, `NoThreeInALine Q`, and adding a queen to
any unoccupied square of `B` creates three in a line. -/
def IsGoodPlacement (B : Set (ℤ × ℤ)) (Q : Finset (ℤ × ℤ)) : Prop :=
  (Q : Set (ℤ × ℤ)) ⊆ B ∧ NoThreeInALine (Q : Set (ℤ × ℤ)) ∧
    ∀ p ∈ B, p ∉ Q → ¬ NoThreeInALine (insert p (Q : Set (ℤ × ℤ)))

lemma isGoodPlacement_def (B : Set (ℤ × ℤ)) (Q : Finset (ℤ × ℤ)) :
    IsGoodPlacement B Q ↔ (Q : Set (ℤ × ℤ)) ⊆ B ∧ NoThreeInALine (Q : Set (ℤ × ℤ)) ∧
      ∀ p ∈ B, p ∉ Q → ¬ NoThreeInALine (insert p (Q : Set (ℤ × ℤ))) := by rfl

lemma IsGoodPlacement.subset {B : Set (ℤ × ℤ)} {Q : Finset (ℤ × ℤ)}
    (h : IsGoodPlacement B Q) : (Q : Set (ℤ × ℤ)) ⊆ B := h.1

lemma IsGoodPlacement.noThreeInALine {B : Set (ℤ × ℤ)} {Q : Finset (ℤ × ℤ)}
    (h : IsGoodPlacement B Q) : NoThreeInALine (Q : Set (ℤ × ℤ)) := h.2.1

/-- Adding `p ∉ S` to a `NoThreeInALine` placement `S` preserves `NoThreeInALine` iff `p` is not
covered by any line defined by `S`. -/
theorem noThreeInALine_insert_iff {S : Set (ℤ × ℤ)} {p : ℤ × ℤ} (hS : NoThreeInALine S)
    (hp : p ∉ S) :
    NoThreeInALine (insert p S) ↔ ∀ L : QueenLine, IsDefinedLine S L → ¬ L.Covers p := by
  refine ⟨fun h L ⟨q₁, hq₁, q₂, hq₂, hq12, hLq₁, hLq₂⟩ hLp ↦ ?_,
    fun h L x hx y hy z hz hLx hLy hLz ↦ ?_⟩
  · rcases h L p (Set.mem_insert _ _) q₁ (Set.mem_insert_of_mem _ hq₁)
      q₂ (Set.mem_insert_of_mem _ hq₂) hLp hLq₁ hLq₂ with h' | h' | h'
    exacts [hp (h' ▸ hq₁), hp (h' ▸ hq₂), hq12 h']
  · rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> rcases hz with rfl | hz <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
            | exact hS L x hx y hy z hz hLx hLy hLz
            | (by_contra hne; push Not at hne;
               first | exact h L ⟨y, hy, z, hz, hne.2.2, hLy, hLz⟩ hLx
                     | exact h L ⟨x, hx, z, hz, hne.2.1, hLx, hLz⟩ hLy
                     | exact h L ⟨x, hx, y, hy, hne.1, hLx, hLy⟩ hLz)

/-- A placement `Q` on `B` is good iff `Q ⊆ B`, `NoThreeInALine Q`, and every unoccupied square of
`B` is covered by at least one line in `definedLinesFinset Q`. -/
theorem isGoodPlacement_iff_covered {B : Set (ℤ × ℤ)} {Q : Finset (ℤ × ℤ)} :
    IsGoodPlacement B Q ↔ (Q : Set (ℤ × ℤ)) ⊆ B ∧ NoThreeInALine (Q : Set (ℤ × ℤ)) ∧
      ∀ p ∈ B, p ∉ Q → ∃ L ∈ definedLinesFinset Q, L.Covers p := by
  refine and_congr_right fun _ ↦ and_congr_right fun hno ↦
    forall₂_congr fun p _ ↦ forall_congr' fun hpQ ↦ ?_
  rw [noThreeInALine_insert_iff hno (by simpa using hpQ)]
  push Not
  simp only [mem_definedLinesFinset_iff]

lemma IsGoodPlacement.exists_definedLine_covers {B : Set (ℤ × ℤ)} {Q : Finset (ℤ × ℤ)}
    (hQ : IsGoodPlacement B Q) {p : ℤ × ℤ} (hpB : p ∈ B) (hpQ : p ∉ Q) :
    ∃ L ∈ definedLinesFinset Q, L.Covers p := (isGoodPlacement_iff_covered.mp hQ).2.2 p hpB hpQ

lemma IsGoodPlacement.mem_lonely_or_exists_definedLine_covers {B : Set (ℤ × ℤ)}
    {Q : Finset (ℤ × ℤ)} (hQ : IsGoodPlacement B Q) {p : ℤ × ℤ} (hpB : p ∈ B) :
    p ∈ lonelyQueensFinset Q ∨ ∃ L ∈ definedLinesFinset Q, L.Covers p := by
  by_cases hpQ : p ∈ Q
  · by_cases hlon : p ∈ lonelyQueensFinset Q
    · exact Or.inl hlon
    · exact Or.inr (mem_sdiff_lonelyQueensFinset_iff_exists_definedLine.mp
        (Finset.mem_sdiff.mpr ⟨hpQ, hlon⟩)).2
  · exact Or.inr (hQ.exists_definedLine_covers hpB hpQ)

/-- Under `NoThreeInALine Q`, every line defined by `Q` covers exactly two queens of `Q`. -/
theorem card_filter_covers_eq_two {Q : Finset (ℤ × ℤ)} (hQ : NoThreeInALine (Q : Set (ℤ × ℤ)))
    {L : QueenLine} (hL : L ∈ definedLinesFinset Q) :
    (Q.filter (fun q ↦ L.Covers q)).card = 2 :=
  le_antisymm (noThreeInALine_finset_iff.mp hQ L)
    (isDefinedLine_finset_iff.mp (mem_definedLinesFinset_iff.mp hL))

private lemma pairwiseDisjoint_filter_covers_slope (Q : Finset (ℤ × ℤ)) (s : QueenSlope) :
    ((slopeLines Q s : Finset QueenLine) : Set QueenLine).PairwiseDisjoint
      (fun L ↦ Q.filter (fun q ↦ L.Covers q)) := by
  intro L₁ hL₁ L₂ hL₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro q hq₁ hq₂
  rw [Finset.mem_coe, mem_slopeLines_iff] at hL₁ hL₂
  rw [Finset.mem_filter] at hq₁ hq₂
  exact hne (QueenLine.eq_of_covers_of_slope_eq hq₁.2 hq₂.2 (hL₁.2.trans hL₂.2.symm))

private lemma biUnion_filter_covers_subset_nonLonely (Q : Finset (ℤ × ℤ)) (s : QueenSlope) :
    (slopeLines Q s).biUnion (fun L ↦ Q.filter (fun q ↦ L.Covers q)) ⊆
      Q \ lonelyQueensFinset Q := by
  intro q hq
  obtain ⟨L, hL, hqL⟩ := Finset.mem_biUnion.mp hq
  rw [mem_slopeLines_iff] at hL
  rw [Finset.mem_filter] at hqL
  exact mem_sdiff_lonelyQueensFinset_iff_exists_definedLine.mpr ⟨hqL.1, L, hL.1, hqL.2⟩

private lemma card_biUnion_filter_covers_slope {Q : Finset (ℤ × ℤ)}
    (hQ : NoThreeInALine (Q : Set (ℤ × ℤ))) (s : QueenSlope) :
    ((slopeLines Q s).biUnion (fun L ↦ Q.filter (fun q ↦ L.Covers q))).card =
      2 * (slopeLines Q s).card := by
  rw [Finset.card_biUnion (pairwiseDisjoint_filter_covers_slope Q s),
    Finset.sum_congr rfl fun L hL ↦ card_filter_covers_eq_two hQ (mem_slopeLines_iff.mp hL).1,
    Finset.sum_const, smul_eq_mul, mul_comm]

private lemma nonLonely_eq_biUnion_filter_covers {Q : Finset (ℤ × ℤ)} (s : QueenSlope)
    (hs : ∀ q ∈ Q \ lonelyQueensFinset Q, ∃ L ∈ slopeLines Q s, L.Covers q) :
    Q \ lonelyQueensFinset Q =
      (slopeLines Q s).biUnion (fun L ↦ Q.filter (fun q ↦ L.Covers q)) := by
  refine Finset.Subset.antisymm (fun q hq ↦ ?_) (biUnion_filter_covers_subset_nonLonely Q s)
  obtain ⟨L, hLs, hLq⟩ := hs q hq
  exact Finset.mem_biUnion.mpr ⟨L, hLs, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, hLq⟩⟩

/-- Double-counting bound: under `NoThreeInALine Q`, twice the number of defined lines of slope
`s` is at most the number of non-lonely queens in `Q`. -/
theorem two_mul_card_definedLinesSlope_le {Q : Finset (ℤ × ℤ)}
    (hQ : NoThreeInALine (Q : Set (ℤ × ℤ))) (s : QueenSlope) :
    2 * (slopeLines Q s).card ≤ Q.card - (lonelyQueensFinset Q).card := by
  have hle := Finset.card_le_card (biUnion_filter_covers_subset_nonLonely Q s)
  rwa [card_biUnion_filter_covers_slope hQ s,
    Finset.card_sdiff_of_subset (lonelyQueensFinset_subset Q)] at hle

/-- When every non-lonely queen lies on a defined line of slope `s`,
`|Q \ Q'| = 2 * |slopeLines Q s|`. -/
theorem card_nonLonely_eq_two_mul_card_definedLinesSlope {Q : Finset (ℤ × ℤ)}
    (hQ : NoThreeInALine (Q : Set (ℤ × ℤ))) (s : QueenSlope)
    (hs : ∀ q ∈ Q \ lonelyQueensFinset Q, ∃ L ∈ slopeLines Q s, L.Covers q) :
    Q.card - (lonelyQueensFinset Q).card = 2 * (slopeLines Q s).card := by
  rw [← Finset.card_sdiff_of_subset (lonelyQueensFinset_subset Q),
    nonLonely_eq_biUnion_filter_covers s hs, card_biUnion_filter_covers_slope hQ s]

/-- Converse equality case: if `|Q \ Q'| = 2 * |slopeLines Q s|` under `NoThreeInALine Q`, then
every non-lonely queen of `Q` is covered by a line in `slopeLines Q s`. -/
theorem exists_slopeLine_covers_of_card_eq {Q : Finset (ℤ × ℤ)}
    (hno : NoThreeInALine (Q : Set (ℤ × ℤ))) (s : QueenSlope)
    (hcard : Q.card - (lonelyQueensFinset Q).card = 2 * (slopeLines Q s).card)
    {q : ℤ × ℤ} (hq : q ∈ Q \ lonelyQueensFinset Q) :
    ∃ L ∈ slopeLines Q s, L.Covers q := by
  have heq : (slopeLines Q s).biUnion (fun L ↦ Q.filter (fun p ↦ L.Covers p)) =
      Q \ lonelyQueensFinset Q :=
    Finset.eq_of_subset_of_card_le (biUnion_filter_covers_subset_nonLonely Q s) (by
      rw [Finset.card_sdiff_of_subset (lonelyQueensFinset_subset Q), hcard,
        card_biUnion_filter_covers_slope hno s])
  rw [← heq] at hq
  obtain ⟨L, hL, hqL⟩ := Finset.mem_biUnion.mp hq
  exact ⟨L, hL, (Finset.mem_filter.mp hqL).2⟩

/-- Fiber intercept-sum identity: when every non-lonely queen lies on a defined line of slope `s`,
the sum of `(QueenLine.through s q).intercept` over non-lonely queens equals twice the sum of
`L.intercept` over `slopeLines Q s`. -/
theorem sum_intercept_nonLonely_eq_two_mul_sum_definedLines {Q : Finset (ℤ × ℤ)}
    (hQ : NoThreeInALine (Q : Set (ℤ × ℤ))) (s : QueenSlope)
    (hs : ∀ q ∈ Q \ lonelyQueensFinset Q, ∃ L ∈ slopeLines Q s, L.Covers q) :
    ∑ q ∈ Q \ lonelyQueensFinset Q, (QueenLine.through s q).intercept =
      2 * ∑ L ∈ slopeLines Q s, L.intercept := by
  rw [nonLonely_eq_biUnion_filter_covers s hs,
    Finset.sum_biUnion (pairwiseDisjoint_filter_covers_slope Q s)]
  refine (Finset.sum_congr rfl fun L hL ↦ ?_).trans (Finset.mul_sum ..).symm
  have hL' := mem_slopeLines_iff.mp hL
  rw [Finset.sum_congr rfl fun q hq ↦ congrArg QueenLine.intercept
      (hL'.2 ▸ (QueenLine.covers_iff_eq_through.mp (Finset.mem_filter.mp hq).2).symm),
    Finset.sum_const, card_filter_covers_eq_two hQ hL'.1, nsmul_eq_mul]
  rfl

end GoodPlacements

end Papers.arxiv_2401_03119
