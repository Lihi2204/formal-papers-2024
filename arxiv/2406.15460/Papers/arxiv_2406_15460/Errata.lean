module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Engaging Students Through
   Math Competitions", arXiv:2406.15460 (v1), https://arxiv.org/abs/2406.15460v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2406_15460.TrominoDivisibility
public import Papers.arxiv_2406_15460.TrominoGame

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Erratum: Omitted Multiplicity Coefficients in Clearing Polynomials

This module formalizes the source erratum in Béla Bajnok's *Engaging Students Through Math
Competitions* (`main.tex`, `arXiv:2406.15460v1`, lines 286–291).

## Mathematical Overview

In `main.tex` (lines 286–291), after introducing the multiplicity counts $t_{i,j}$
(trominoes placed with lower-left corner $(i, j)$), $c_i$ (times column $i$ is cleared), and
$r_j$ (times row $j$ is cleared), the displayed formulas for the column-clearing and
row-clearing polynomials $C(x, y)$ and $R(x, y)$ omit the multiplicity coefficients $c_i$ and $r_j$:
$$C_{\mathrm{printed}}(x, y) = \sum_{i=0}^{n-1} x^i \sum_{j=0}^{n-1} y^j, \qquad
  R_{\mathrm{printed}}(x, y) = \sum_{j=0}^{n-1} y^j \sum_{i=0}^{n-1} x^i$$
(printed for $n = 4$ with upper summation limit $3$). Including $c_i$ and $r_j$ yields the
multiplicity-weighted polynomials `colClearPoly` and `rowClearPoly` from `TrominoGame`, under
which `boardPoly` satisfies the exact invariant
`boardPoly R n B = boardPoly R n B₀ + trominoPoly R n moves - colClearPoly R n moves -
rowClearPoly R n moves` (`boardPoly_reachable`), and in particular
`trominoPoly R n moves - colClearPoly R n moves - rowClearPoly R n moves = 0` for any legal
sequence returning from `∅` to `∅` (`trominoPoly_eq_clearPolys_of_empty`).

We formalize the unweighted printed polynomials `printedColClearPoly` and `printedRowClearPoly`
and provide two explicit counterexamples showing that the unweighted formulas fail:
1. `errata_four_single_move_counterexample`: on the `4 × 4` board, placing a single tromino at
   `(0, 0)` legally reaches `B₁` from `∅` and satisfies the multiplicity-weighted invariant,
   whereas replacing `colClearPoly` and `rowClearPoly` by `printedColClearPoly` and
   `printedRowClearPoly` fails (evaluating at `(1, 1)` gives `3 ≠ -29`).
2. `errata_three_empty_board_counterexample`: on the `3 × 3` board, the six-move empty-board
   clearing sequence `figure3Moves` satisfies the multiplicity-weighted zero-sum equation,
   whereas the unweighted difference `trominoPoly ℂ 3 figure3Moves - printedColClearPoly ℂ 3 -
   printedRowClearPoly ℂ 3` is nonzero (evaluating at `(1, 1)` gives `-9 ≠ 0`).

## Main declarations

- `Papers.arxiv_2406_15460.printedColClearPoly`: unweighted printed column-clear polynomial
  $\sum_{i : \mathrm{Fin}\, n} X_0^i \sum_{j : \mathrm{Fin}\, n} X_1^j$.
- `Papers.arxiv_2406_15460.printedRowClearPoly`: unweighted printed row-clear polynomial
  $\sum_{j : \mathrm{Fin}\, n} X_1^j \sum_{i : \mathrm{Fin}\, n} X_0^i$.
- `Papers.arxiv_2406_15460.printedColClearPoly_def`,
  `Papers.arxiv_2406_15460.printedRowClearPoly_def`: definitional unfolding lemmas.
- `Papers.arxiv_2406_15460.eval_printedColClearPoly`,
  `Papers.arxiv_2406_15460.eval_printedRowClearPoly`: evaluation formulas for the printed
  clearing polynomials.
- `Papers.arxiv_2406_15460.errata_four_single_move_counterexample`: counterexample on the
  `4 × 4` board via a single legal tromino placement.
- `Papers.arxiv_2406_15460.errata_three_empty_board_counterexample`: counterexample on the
  `3 × 3` board via the empty-board clearing sequence `figure3Moves`.

## Source correspondence

- `main.tex` (`arXiv:2406.15460v1`), lines 286–291 (displayed
  formulas for $C(x, y)$ and $R(x, y)$) and lines 107–140 / Figure 3 (six-move empty-board
  clearing sequence on the `3 × 3` board).

## Formalization Notes

- In `main.tex` (`arXiv:2406.15460v1`), lines 290–291, the
  displayed formulas for $C(x, y)$ and $R(x, y)$ omit the clearing multiplicity coefficients $c_i$
  and $r_j$ defined on line 286.
-/

@[expose] public section

namespace Papers.arxiv_2406_15460

/-- The unweighted column-clear polynomial $\sum_{i : \mathrm{Fin}\, n} X_0^i
\sum_{j : \mathrm{Fin}\, n} X_1^j$ omitting the column-clearing multiplicity coefficients. -/
noncomputable def printedColClearPoly (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin 2) R :=
  ∑ i : Fin n, MvPolynomial.X 0 ^ i.val * ∑ j : Fin n, MvPolynomial.X 1 ^ j.val

/-- The unweighted row-clear polynomial $\sum_{j : \mathrm{Fin}\, n} X_1^j
\sum_{i : \mathrm{Fin}\, n} X_0^i$ omitting the row-clearing multiplicity coefficients. -/
noncomputable def printedRowClearPoly (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin 2) R :=
  ∑ j : Fin n, MvPolynomial.X 1 ^ j.val * ∑ i : Fin n, MvPolynomial.X 0 ^ i.val

/-- Definitional unfolding of `printedColClearPoly`. -/
theorem printedColClearPoly_def (R : Type*) [CommRing R] (n : ℕ) :
    printedColClearPoly R n =
      ∑ i : Fin n, MvPolynomial.X 0 ^ i.val * ∑ j : Fin n, MvPolynomial.X 1 ^ j.val :=
  rfl

/-- Definitional unfolding of `printedRowClearPoly`. -/
theorem printedRowClearPoly_def (R : Type*) [CommRing R] (n : ℕ) :
    printedRowClearPoly R n =
      ∑ j : Fin n, MvPolynomial.X 1 ^ j.val * ∑ i : Fin n, MvPolynomial.X 0 ^ i.val :=
  rfl

/-- Evaluating `printedColClearPoly R n` at `v : Fin 2 → R` yields
$\sum_{i : \mathrm{Fin}\, n} v_0^i \sum_{j : \mathrm{Fin}\, n} v_1^j$. -/
theorem eval_printedColClearPoly (R : Type*) [CommRing R] (n : ℕ) (v : Fin 2 → R) :
    MvPolynomial.eval v (printedColClearPoly R n) =
      ∑ i : Fin n, v 0 ^ i.val * ∑ j : Fin n, v 1 ^ j.val := by
  rw [printedColClearPoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, MvPolynomial.eval_X, map_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_pow, MvPolynomial.eval_X]

/-- Evaluating `printedRowClearPoly R n` at `v : Fin 2 → R` yields
$\sum_{j : \mathrm{Fin}\, n} v_1^j \sum_{i : \mathrm{Fin}\, n} v_0^i$. -/
theorem eval_printedRowClearPoly (R : Type*) [CommRing R] (n : ℕ) (v : Fin 2 → R) :
    MvPolynomial.eval v (printedRowClearPoly R n) =
      ∑ j : Fin n, v 1 ^ j.val * ∑ i : Fin n, v 0 ^ i.val := by
  rw [printedRowClearPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, MvPolynomial.eval_X, map_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_pow, MvPolynomial.eval_X]

private lemma eval_ones_printedColClearPoly (n : ℕ) :
    MvPolynomial.eval (![1, 1] : Fin 2 → ℂ) (printedColClearPoly ℂ n) = (n : ℂ) * (n : ℂ) := by
  rw [eval_printedColClearPoly]
  simp

private lemma eval_ones_printedRowClearPoly (n : ℕ) :
    MvPolynomial.eval (![1, 1] : Fin 2 → ℂ) (printedRowClearPoly ℂ n) = (n : ℂ) * (n : ℂ) := by
  rw [eval_printedRowClearPoly]
  simp

private lemma eval_ones_trominoPoly (n : ℕ) (moves : List (Move n)) :
    MvPolynomial.eval (![1, 1] : Fin 2 → ℂ) (trominoPoly ℂ n moves) =
      ∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.range (n - 1),
        (trominoCount moves i j : ℂ) * 3 := by
  rw [trominoPoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_natCast, map_pow, map_add, map_one, MvPolynomial.eval_X]
  norm_num

private lemma figure3Moves_eq :
    figure3Moves =
      [ .placeTromino 0 0 (by omega) (by omega),
        .placeTromino 1 1 (by omega) (by omega),
        .clearRow 1,
        .placeTromino 0 1 (by omega) (by omega),
        .clearCol 0,
        .clearCol 1 ] :=
  rfl

/-- On the `4 × 4` board, the single legal tromino placement at `(0, 0)` reaches `B₁` from `∅` and
satisfies the multiplicity-weighted polynomial invariant, whereas omitting the column and row
clearing multiplicities yields a false polynomial identity (evaluating at `(1, 1)` gives
`3 ≠ -29`). -/
theorem errata_four_single_move_counterexample :
    let moves : List (Move 4) := [Move.placeTromino 0 0 (by omega) (by omega)]
    let B₁ : Finset (Fin 4 × Fin 4) := trominoCells 4 0 0 (by omega) (by omega)
    ReachableFrom 4 ∅ moves B₁ ∧
      boardPoly ℂ 4 B₁ =
        trominoPoly ℂ 4 moves - colClearPoly ℂ 4 moves - rowClearPoly ℂ 4 moves ∧
      boardPoly ℂ 4 B₁ ≠
        trominoPoly ℂ 4 moves - printedColClearPoly ℂ 4 - printedRowClearPoly ℂ 4 := by
  intro moves B₁
  have hreach : ReachableFrom 4 ∅ moves B₁ := by
    rw [reachableFrom_singleton, Move.isLegal_placeTromino, Move.apply_placeTromino,
      Finset.empty_union]
    exact ⟨Finset.disjoint_empty_right _, rfl⟩
  have hweighted :
      boardPoly ℂ 4 B₁ =
        trominoPoly ℂ 4 moves - colClearPoly ℂ 4 moves - rowClearPoly ℂ 4 moves := by
    have hpoly := boardPoly_reachable ℂ hreach
    rw [boardPoly_empty, zero_add] at hpoly
    exact hpoly
  refine ⟨hreach, hweighted, ?_⟩
  intro heq
  have heval := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → ℂ)) heq
  have hlhs : MvPolynomial.eval (![1, 1] : Fin 2 → ℂ) (boardPoly ℂ 4 B₁) = 3 := by
    change MvPolynomial.eval (![1, 1] : Fin 2 → ℂ)
      (boardPoly ℂ 4 (trominoCells 4 0 0 (by omega) (by omega))) = 3
    rw [boardPoly_trominoCells]
    simp only [map_mul, map_pow, map_add, map_one, MvPolynomial.eval_X]
    norm_num
  have htromino : MvPolynomial.eval (![1, 1] : Fin 2 → ℂ) (trominoPoly ℂ 4 moves) = 3 := by
    rw [eval_ones_trominoPoly]
    simp only [moves, Finset.sum_range_succ, Finset.sum_range_zero,
      trominoCount_cons_placeTromino, trominoCount_nil]
    norm_num
  rw [map_sub, map_sub, hlhs, htromino, eval_ones_printedColClearPoly,
    eval_ones_printedRowClearPoly] at heval
  norm_num at heval

/-- On the `3 × 3` board, the six-move empty-board clearing sequence satisfies the
multiplicity-weighted zero-sum invariant, whereas omitting the column and row clearing
multiplicities yields a nonzero polynomial (evaluating at `(1, 1)` gives `-9 ≠ 0`). -/
theorem errata_three_empty_board_counterexample :
    ReachableFrom 3 ∅ figure3Moves ∅ ∧
      trominoPoly ℂ 3 figure3Moves -
        colClearPoly ℂ 3 figure3Moves - rowClearPoly ℂ 3 figure3Moves = 0 ∧
      trominoPoly ℂ 3 figure3Moves -
        printedColClearPoly ℂ 3 - printedRowClearPoly ℂ 3 ≠ 0 := by
  have hweighted :
      trominoPoly ℂ 3 figure3Moves -
        colClearPoly ℂ 3 figure3Moves - rowClearPoly ℂ 3 figure3Moves = 0 := by
    rw [trominoPoly_eq_clearPolys_of_empty ℂ figure3Moves_reachable]
    ring
  refine ⟨figure3Moves_reachable, hweighted, ?_⟩
  intro heq
  have heval := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → ℂ)) heq
  have htromino :
      MvPolynomial.eval (![1, 1] : Fin 2 → ℂ) (trominoPoly ℂ 3 figure3Moves) = 9 := by
    rw [eval_ones_trominoPoly, figure3Moves_eq]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      trominoCount_cons_placeTromino, trominoCount_cons_clearRow,
      trominoCount_cons_clearCol, trominoCount_nil]
    norm_num
  rw [map_sub, map_sub, map_zero, htromino, eval_ones_printedColClearPoly,
    eval_ones_printedRowClearPoly] at heval
  norm_num at heval

end Papers.arxiv_2406_15460
