module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the 2-Dimensional Paperfolding Sequence", arXiv:2409.03068v1 (arXiv:2409.03068),
   https://arxiv.org/abs/2409.03068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03068.Recursions
public import Papers.arxiv_2409_03068.VerticalRecursions

/-!
# Verification of Phase-Split Pattern Counts and Complexity Values for `n ≤ 10`

This module derives all remaining entries (`n ≤ 10`) of the initial-value table for the
phase-split subpattern cardinality sequences `termA`, `termB`, and `termC` (`a_{i,j}(n)`,
`b_{i,j}(n)`, and `c_{i,j}(n)`) with `i, j ∈ {1, 2}`, together with the square pattern
complexities `patternComplexity n` (`A_n`) for `5 ≤ n ≤ 10` and complete ten-term row summaries
for `1 ≤ n ≤ 10`, in Lean under standard Lean axioms:

1. Exact values of `a_{i,j}(n)` for `5 ≤ n ≤ 10` and `i, j ∈ {1, 2}` from the mod-4 square
   recursion system.
2. Exact values of `b_{i,j}(n)` for `4 ≤ n ≤ 10` and `i, j ∈ {1, 2}` from the mod-4 horizontal
   recursion system.
3. Exact values of `c_{i,j}(n)` for `4 ≤ n ≤ 10` and `i, j ∈ {1, 2}` from the mod-4 vertical
   recursion system.
4. Exact square pattern complexities `A_5 = 520`, `A_6 = 748`, `A_7 = 1000`, `A_8 = 1276`,
   `A_9 = 1672`, and `A_{10} = 2092`, and bundled row summaries `table1_termA_values`,
   `table1_termB_values`, `table1_termC_values`, and `table1_patternComplexity_values`.

## Main declarations

* `Papers.«arxiv-2409.03068».termA_one_one_five` through
  `Papers.«arxiv-2409.03068».termA_two_two_ten`
* `Papers.«arxiv-2409.03068».termB_one_one_four` through
  `Papers.«arxiv-2409.03068».termB_two_two_ten`
* `Papers.«arxiv-2409.03068».termC_one_one_four` through
  `Papers.«arxiv-2409.03068».termC_two_two_ten`
* `Papers.«arxiv-2409.03068».patternComplexity_five` through
  `Papers.«arxiv-2409.03068».patternComplexity_ten`
* `Papers.«arxiv-2409.03068».table1_termA_values`,
  `Papers.«arxiv-2409.03068».table1_termB_values`,
  `Papers.«arxiv-2409.03068».table1_termC_values`,
  `Papers.«arxiv-2409.03068».table1_patternComplexity_values`

## Source correspondence

* Section 5 (`\label{sec:recursions}`), Table `\label{table:initialvalues}` (`arXiv:2409.03068v1`).
-/

public section

namespace Papers.arxiv_2409_03068

/-! ### 1. Square Phase-Count Values `a_{i,j}(n)` for `5 ≤ n ≤ 10` -/

private theorem termB_one_two_five_aux : termB 1 2 5 = 136 := by
  simpa using termB_one_two_four_mul_add_one (n := 1) (by decide)

/-- Exact value `a_{1,1}(5) = 136`. -/
@[simp] theorem termA_one_one_five : termA 1 1 5 = 136 := by
  simpa using termA_one_one_four_mul_add_one (n := 1) (by decide)

/-- Exact value `a_{1,2}(5) = 80`. -/
@[simp] theorem termA_one_two_five : termA 1 2 5 = 80 := by
  simpa using termA_one_two_four_mul_add_one (n := 1) (by decide)

/-- Exact value `a_{2,1}(5) = 184`. -/
@[simp] theorem termA_two_one_five : termA 2 1 5 = 184 := by
  simpa using termA_two_one_four_mul_add_one (n := 1) (by decide)

/-- Exact value `a_{2,2}(5) = 120`. -/
@[simp] theorem termA_two_two_five : termA 2 2 5 = 120 := by
  simpa using termA_two_two_four_mul_add_one (n := 1) (by decide)

/-- Exact value `a_{1,1}(6) = 184`. -/
@[simp] theorem termA_one_one_six : termA 1 1 6 = 184 := by
  simpa using termA_one_one_four_mul_add_two (n := 1) (by decide)

/-- Exact value `a_{1,2}(6) = 188`. -/
@[simp] theorem termA_one_two_six : termA 1 2 6 = 188 := by
  simpa using termA_one_two_four_mul_add_two (n := 1) (by decide)

/-- Exact value `a_{2,1}(6) = 188`. -/
@[simp] theorem termA_two_one_six : termA 2 1 6 = 188 := by
  simpa using termA_two_one_four_mul_add_two (n := 1) (by decide)

/-- Exact value `a_{2,2}(6) = 188`. -/
@[simp] theorem termA_two_two_six : termA 2 2 6 = 188 := by
  simpa using termA_two_two_four_mul_add_two (n := 1) (by decide)

/-- Exact value `a_{1,1}(7) = 256`. -/
@[simp] theorem termA_one_one_seven : termA 1 1 7 = 256 := by
  simpa using termA_one_one_four_mul_add_three (n := 1) (by decide)

/-- Exact value `a_{1,2}(7) = 188`. -/
@[simp] theorem termA_one_two_seven : termA 1 2 7 = 188 := by
  simpa using termA_one_two_four_mul_add_three (n := 1) (by decide)

/-- Exact value `a_{2,1}(7) = 316`. -/
@[simp] theorem termA_two_one_seven : termA 2 1 7 = 316 := by
  simpa using termA_two_one_four_mul_add_three (n := 1) (by decide)

/-- Exact value `a_{2,2}(7) = 240`. -/
@[simp] theorem termA_two_two_seven : termA 2 2 7 = 240 := by
  simpa using termA_two_two_four_mul_add_three (n := 1) (by decide)

/-- Exact value `a_{1,1}(8) = 316`. -/
@[simp] theorem termA_one_one_eight : termA 1 1 8 = 316 := by
  simpa using termA_one_one_four_mul (n := 2) (by decide)

/-- Exact value `a_{1,2}(8) = 320`. -/
@[simp] theorem termA_one_two_eight : termA 1 2 8 = 320 := by
  simpa using termA_one_two_four_mul (n := 2) (by decide)

/-- Exact value `a_{2,1}(8) = 320`. -/
@[simp] theorem termA_two_one_eight : termA 2 1 8 = 320 := by
  simpa using termA_two_one_four_mul (n := 2) (by decide)

/-- Exact value `a_{2,2}(8) = 320`. -/
@[simp] theorem termA_two_two_eight : termA 2 2 8 = 320 := by
  simpa using termA_two_two_four_mul (n := 2) (by decide)

/-- Exact value `a_{1,1}(9) = 432`. -/
@[simp] theorem termA_one_one_nine : termA 1 1 9 = 432 := by
  simpa using termA_one_one_four_mul_add_one (n := 2) (by decide)

/-- Exact value `a_{1,2}(9) = 320`. -/
@[simp] theorem termA_one_two_nine : termA 1 2 9 = 320 := by
  simpa using termA_one_two_four_mul_add_one (n := 2) (by decide)

/-- Exact value `a_{2,1}(9) = 520`. -/
@[simp] theorem termA_two_one_nine : termA 2 1 9 = 520 := by
  simpa using termA_two_one_four_mul_add_one (n := 2) (by decide)

/-- Exact value `a_{2,2}(9) = 400`. -/
@[simp] theorem termA_two_two_nine : termA 2 2 9 = 400 := by
  simpa using termA_two_two_four_mul_add_one (n := 2) (by decide)

/-- Exact value `a_{1,1}(10) = 520`. -/
@[simp] theorem termA_one_one_ten : termA 1 1 10 = 520 := by
  simpa using termA_one_one_four_mul_add_two (n := 2) (by decide)

/-- Exact value `a_{1,2}(10) = 524`. -/
@[simp] theorem termA_one_two_ten : termA 1 2 10 = 524 := by
  simpa [termB_one_two_five_aux] using termA_one_two_four_mul_add_two (n := 2) (by decide)

/-- Exact value `a_{2,1}(10) = 524`. -/
@[simp] theorem termA_two_one_ten : termA 2 1 10 = 524 := by
  simpa using termA_two_one_four_mul_add_two (n := 2) (by decide)

/-- Exact value `a_{2,2}(10) = 524`. -/
@[simp] theorem termA_two_two_ten : termA 2 2 10 = 524 := by
  simpa [termB_one_two_five_aux] using termA_two_two_four_mul_add_two (n := 2) (by decide)

private theorem termA_one_one_eleven : termA 1 1 11 = 648 := by
  simpa [termB_one_two_five_aux] using termA_one_one_four_mul_add_three (n := 2) (by decide)

private theorem termA_two_two_eleven : termA 2 2 11 = 616 := by
  simpa using termA_two_two_four_mul_add_three (n := 2) (by decide)

/-! ### 2. Horizontal Rectangular Phase-Count Values `b_{i,j}(n)` for `4 ≤ n ≤ 10` -/

/-- Exact value `b_{1,1}(4) = 128`. -/
@[simp] theorem termB_one_one_four : termB 1 1 4 = 128 := by
  simpa using termB_one_one_four_mul (n := 1) (by decide)

/-- Exact value `b_{1,2}(4) = 80`. -/
@[simp] theorem termB_one_two_four : termB 1 2 4 = 80 := by
  simpa using termB_one_two_four_mul (n := 1) (by decide)

/-- Exact value `b_{2,1}(4) = 136`. -/
@[simp] theorem termB_two_one_four : termB 2 1 4 = 136 := by
  simpa using termB_two_one_four_mul (n := 1) (by decide)

/-- Exact value `b_{2,2}(4) = 80`. -/
@[simp] theorem termB_two_two_four : termB 2 2 4 = 80 := by
  simpa using termB_two_two_four_mul (n := 1) (by decide)

/-- Exact value `b_{1,1}(5) = 136`. -/
@[simp] theorem termB_one_one_five : termB 1 1 5 = 136 := by
  simpa using termB_one_one_four_mul_add_one (n := 1) (by decide)

/-- Exact value `b_{1,2}(5) = 136`. -/
@[simp] theorem termB_one_two_five : termB 1 2 5 = 136 :=
  termB_one_two_five_aux

/-- Exact value `b_{2,1}(5) = 184`. -/
@[simp] theorem termB_two_one_five : termB 2 1 5 = 184 := by
  simpa using termB_two_one_four_mul_add_one (n := 1) (by decide)

/-- Exact value `b_{2,2}(5) = 188`. -/
@[simp] theorem termB_two_two_five : termB 2 2 5 = 188 := by
  simpa using termB_two_two_four_mul_add_one (n := 1) (by decide)

/-- Exact value `b_{1,1}(6) = 252`. -/
@[simp] theorem termB_one_one_six : termB 1 1 6 = 252 := by
  simpa using termB_one_one_four_mul_add_two (n := 1) (by decide)

/-- Exact value `b_{1,2}(6) = 188`. -/
@[simp] theorem termB_one_two_six : termB 1 2 6 = 188 := by
  simpa using termB_one_two_four_mul_add_two (n := 1) (by decide)

/-- Exact value `b_{2,1}(6) = 256`. -/
@[simp] theorem termB_two_one_six : termB 2 1 6 = 256 := by
  simpa using termB_two_one_four_mul_add_two (n := 1) (by decide)

/-- Exact value `b_{2,2}(6) = 188`. -/
@[simp] theorem termB_two_two_six : termB 2 2 6 = 188 := by
  simpa using termB_two_two_four_mul_add_two (n := 1) (by decide)

/-- Exact value `b_{1,1}(7) = 256`. -/
@[simp] theorem termB_one_one_seven : termB 1 1 7 = 256 := by
  simpa using termB_one_one_four_mul_add_three (n := 1) (by decide)

/-- Exact value `b_{1,2}(7) = 256`. -/
@[simp] theorem termB_one_two_seven : termB 1 2 7 = 256 := by
  simpa using termB_one_two_four_mul_add_three (n := 1) (by decide)

/-- Exact value `b_{2,1}(7) = 316`. -/
@[simp] theorem termB_two_one_seven : termB 2 1 7 = 316 := by
  simpa using termB_two_one_four_mul_add_three (n := 1) (by decide)

/-- Exact value `b_{2,2}(7) = 320`. -/
@[simp] theorem termB_two_two_seven : termB 2 2 7 = 320 := by
  simpa using termB_two_two_four_mul_add_three (n := 1) (by decide)

/-- Exact value `b_{1,1}(8) = 424`. -/
@[simp] theorem termB_one_one_eight : termB 1 1 8 = 424 := by
  simpa using termB_one_one_four_mul (n := 2) (by decide)

/-- Exact value `b_{1,2}(8) = 320`. -/
@[simp] theorem termB_one_two_eight : termB 1 2 8 = 320 := by
  simpa using termB_one_two_four_mul (n := 2) (by decide)

/-- Exact value `b_{2,1}(8) = 432`. -/
@[simp] theorem termB_two_one_eight : termB 2 1 8 = 432 := by
  simpa using termB_two_one_four_mul (n := 2) (by decide)

/-- Exact value `b_{2,2}(8) = 320`. -/
@[simp] theorem termB_two_two_eight : termB 2 2 8 = 320 := by
  simpa using termB_two_two_four_mul (n := 2) (by decide)

/-- Exact value `b_{1,1}(9) = 432`. -/
@[simp] theorem termB_one_one_nine : termB 1 1 9 = 432 := by
  simpa using termB_one_one_four_mul_add_one (n := 2) (by decide)

/-- Exact value `b_{1,2}(9) = 432`. -/
@[simp] theorem termB_one_two_nine : termB 1 2 9 = 432 := by
  simpa using termB_one_two_four_mul_add_one (n := 2) (by decide)

/-- Exact value `b_{2,1}(9) = 520`. -/
@[simp] theorem termB_two_one_nine : termB 2 1 9 = 520 := by
  simpa using termB_two_one_four_mul_add_one (n := 2) (by decide)

/-- Exact value `b_{2,2}(9) = 524`. -/
@[simp] theorem termB_two_two_nine : termB 2 2 9 = 524 := by
  simpa using termB_two_two_four_mul_add_one (n := 2) (by decide)

/-- Exact value `b_{1,1}(10) = 644`. -/
@[simp] theorem termB_one_one_ten : termB 1 1 10 = 644 := by
  simpa using termB_one_one_four_mul_add_two (n := 2) (by decide)

/-- Exact value `b_{1,2}(10) = 524`. -/
@[simp] theorem termB_one_two_ten : termB 1 2 10 = 524 := by
  simpa using termB_one_two_four_mul_add_two (n := 2) (by decide)

/-- Exact value `b_{2,1}(10) = 648`. -/
@[simp] theorem termB_two_one_ten : termB 2 1 10 = 648 := by
  simpa [termA_one_one_eleven] using termB_two_one_four_mul_add_two (n := 2) (by decide)

/-- Exact value `b_{2,2}(10) = 524`. -/
@[simp] theorem termB_two_two_ten : termB 2 2 10 = 524 := by
  simpa using termB_two_two_four_mul_add_two (n := 2) (by decide)

/-! ### 3. Vertical Rectangular Phase-Count Values `c_{i,j}(n)` for `4 ≤ n ≤ 10` -/

/-- Exact value `c_{1,1}(4) = 80`. -/
@[simp] theorem termC_one_one_four : termC 1 1 4 = 80 := by
  simpa using termC_one_one_four_mul (n := 1) (by decide)

/-- Exact value `c_{1,2}(4) = 80`. -/
@[simp] theorem termC_one_two_four : termC 1 2 4 = 80 := by
  simpa using termC_one_two_four_mul (n := 1) (by decide)

/-- Exact value `c_{2,1}(4) = 116`. -/
@[simp] theorem termC_two_one_four : termC 2 1 4 = 116 := by
  simpa using termC_two_one_four_mul (n := 1) (by decide)

/-- Exact value `c_{2,2}(4) = 120`. -/
@[simp] theorem termC_two_two_four : termC 2 2 4 = 120 := by
  simpa using termC_two_two_four_mul (n := 1) (by decide)

/-- Exact value `c_{1,1}(5) = 184`. -/
@[simp] theorem termC_one_one_five : termC 1 1 5 = 184 := by
  simpa using termC_one_one_four_mul_add_one (n := 1) (by decide)

/-- Exact value `c_{1,2}(5) = 120`. -/
@[simp] theorem termC_one_two_five : termC 1 2 5 = 120 := by
  simpa using termC_one_two_four_mul_add_one (n := 1) (by decide)

/-- Exact value `c_{2,1}(5) = 188`. -/
@[simp] theorem termC_two_one_five : termC 2 1 5 = 188 := by
  simpa using termC_two_one_four_mul_add_one (n := 1) (by decide)

/-- Exact value `c_{2,2}(5) = 120`. -/
@[simp] theorem termC_two_two_five : termC 2 2 5 = 120 := by
  simpa using termC_two_two_four_mul_add_one (n := 1) (by decide)

/-- Exact value `c_{1,1}(6) = 188`. -/
@[simp] theorem termC_one_one_six : termC 1 1 6 = 188 := by
  simpa using termC_one_one_four_mul_add_two (n := 1) (by decide)

/-- Exact value `c_{1,2}(6) = 188`. -/
@[simp] theorem termC_one_two_six : termC 1 2 6 = 188 := by
  simpa using termC_one_two_four_mul_add_two (n := 1) (by decide)

/-- Exact value `c_{2,1}(6) = 236`. -/
@[simp] theorem termC_two_one_six : termC 2 1 6 = 236 := by
  simpa using termC_two_one_four_mul_add_two (n := 1) (by decide)

/-- Exact value `c_{2,2}(6) = 240`. -/
@[simp] theorem termC_two_two_six : termC 2 2 6 = 240 := by
  simpa using termC_two_two_four_mul_add_two (n := 1) (by decide)

/-- Exact value `c_{1,1}(7) = 316`. -/
@[simp] theorem termC_one_one_seven : termC 1 1 7 = 316 := by
  simpa using termC_one_one_four_mul_add_three (n := 1) (by decide)

/-- Exact value `c_{1,2}(7) = 240`. -/
@[simp] theorem termC_one_two_seven : termC 1 2 7 = 240 := by
  simpa using termC_one_two_four_mul_add_three (n := 1) (by decide)

/-- Exact value `c_{2,1}(7) = 320`. -/
@[simp] theorem termC_two_one_seven : termC 2 1 7 = 320 := by
  simpa using termC_two_one_four_mul_add_three (n := 1) (by decide)

/-- Exact value `c_{2,2}(7) = 240`. -/
@[simp] theorem termC_two_two_seven : termC 2 2 7 = 240 := by
  simpa using termC_two_two_four_mul_add_three (n := 1) (by decide)

/-- Exact value `c_{1,1}(8) = 320`. -/
@[simp] theorem termC_one_one_eight : termC 1 1 8 = 320 := by
  simpa using termC_one_one_four_mul (n := 2) (by decide)

/-- Exact value `c_{1,2}(8) = 320`. -/
@[simp] theorem termC_one_two_eight : termC 1 2 8 = 320 := by
  simpa using termC_one_two_four_mul (n := 2) (by decide)

/-- Exact value `c_{2,1}(8) = 396`. -/
@[simp] theorem termC_two_one_eight : termC 2 1 8 = 396 := by
  simpa using termC_two_one_four_mul (n := 2) (by decide)

/-- Exact value `c_{2,2}(8) = 400`. -/
@[simp] theorem termC_two_two_eight : termC 2 2 8 = 400 := by
  simpa using termC_two_two_four_mul (n := 2) (by decide)

/-- Exact value `c_{1,1}(9) = 520`. -/
@[simp] theorem termC_one_one_nine : termC 1 1 9 = 520 := by
  simpa using termC_one_one_four_mul_add_one (n := 2) (by decide)

/-- Exact value `c_{1,2}(9) = 400`. -/
@[simp] theorem termC_one_two_nine : termC 1 2 9 = 400 := by
  simpa using termC_one_two_four_mul_add_one (n := 2) (by decide)

/-- Exact value `c_{2,1}(9) = 524`. -/
@[simp] theorem termC_two_one_nine : termC 2 1 9 = 524 := by
  simpa using termC_two_one_four_mul_add_one (n := 2) (by decide)

/-- Exact value `c_{2,2}(9) = 400`. -/
@[simp] theorem termC_two_two_nine : termC 2 2 9 = 400 := by
  simpa using termC_two_two_four_mul_add_one (n := 2) (by decide)

/-- Exact value `c_{1,1}(10) = 524`. -/
@[simp] theorem termC_one_one_ten : termC 1 1 10 = 524 := by
  simpa using termC_one_one_four_mul_add_two (n := 2) (by decide)

/-- Exact value `c_{1,2}(10) = 524`. -/
@[simp] theorem termC_one_two_ten : termC 1 2 10 = 524 := by
  simpa using termC_one_two_four_mul_add_two (n := 2) (by decide)

/-- Exact value `c_{2,1}(10) = 612`. -/
@[simp] theorem termC_two_one_ten : termC 2 1 10 = 612 := by
  simpa using termC_two_one_four_mul_add_two (n := 2) (by decide)

/-- Exact value `c_{2,2}(10) = 616`. -/
@[simp] theorem termC_two_two_ten : termC 2 2 10 = 616 := by
  simpa [termA_two_two_eleven] using termC_two_two_four_mul_add_two (n := 2) (by decide)

/-! ### 4. Square Pattern Complexity Values `A_n` (`5 ≤ n ≤ 10`) and Complete Row Summaries -/

/-- Exact `5 × 5` pattern complexity `A_5 = 520` of the coded paperfolding grid `infS`. -/
@[simp] theorem patternComplexity_five : patternComplexity 5 = 520 := by
  simpa using patternComplexity_eq_sum_termA (n := 5) (by decide)

/-- Exact `6 × 6` pattern complexity `A_6 = 748` of the coded paperfolding grid `infS`. -/
@[simp] theorem patternComplexity_six : patternComplexity 6 = 748 := by
  simpa using patternComplexity_eq_sum_termA (n := 6) (by decide)

/-- Exact `7 × 7` pattern complexity `A_7 = 1000` of the coded paperfolding grid `infS`. -/
@[simp] theorem patternComplexity_seven : patternComplexity 7 = 1000 := by
  simpa using patternComplexity_eq_sum_termA (n := 7) (by decide)

/-- Exact `8 × 8` pattern complexity `A_8 = 1276` of the coded paperfolding grid `infS`. -/
@[simp] theorem patternComplexity_eight : patternComplexity 8 = 1276 := by
  simpa using patternComplexity_eq_sum_termA (n := 8) (by decide)

/-- Exact `9 × 9` pattern complexity `A_9 = 1672` of the coded paperfolding grid `infS`. -/
@[simp] theorem patternComplexity_nine : patternComplexity 9 = 1672 := by
  simpa using patternComplexity_eq_sum_termA (n := 9) (by decide)

/-- Exact `10 × 10` pattern complexity `A_{10} = 2092` of the coded paperfolding grid `infS`. -/
@[simp] theorem patternComplexity_ten : patternComplexity 10 = 2092 := by
  simpa using patternComplexity_eq_sum_termA (n := 10) (by decide)

/-- Complete ten-term values of the square phase-split counts `a_{i,j}(n)` (`1 ≤ n ≤ 10`) for
`i, j ∈ {1, 2}`. -/
theorem table1_termA_values :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (termA 1 1) =
      [4, 16, 48, 76, 136, 184, 256, 316, 432, 520] ∧
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (termA 1 2) =
      [4, 20, 20, 80, 80, 188, 188, 320, 320, 524] ∧
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (termA 2 1) =
      [4, 20, 76, 80, 184, 188, 316, 320, 520, 524] ∧
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (termA 2 2) =
      [4, 20, 40, 80, 120, 188, 240, 320, 400, 524] := by
  simp

/-- Complete ten-term values of the horizontal rectangular phase-split counts `b_{i,j}(n)`
(`1 ≤ n ≤ 10`) for `i, j ∈ {1, 2}`. -/
theorem table1_termB_values :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (termB 1 1) =
      [8, 40, 48, 128, 136, 252, 256, 424, 432, 644] ∧
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (termB 1 2) =
      [8, 20, 48, 80, 136, 188, 256, 320, 432, 524] ∧
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (termB 2 1) =
      [8, 48, 76, 136, 184, 256, 316, 432, 520, 648] ∧
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (termB 2 2) =
      [16, 20, 80, 80, 188, 188, 320, 320, 524, 524] := by
  simp

/-- Complete ten-term values of the vertical rectangular phase-split counts `c_{i,j}(n)`
(`1 ≤ n ≤ 10`) for `i, j ∈ {1, 2}`. -/
theorem table1_termC_values :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (termC 1 1) =
      [8, 20, 76, 80, 184, 188, 316, 320, 520, 524] ∧
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (termC 1 2) =
      [8, 20, 40, 80, 120, 188, 240, 320, 400, 524] ∧
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (termC 2 1) =
      [12, 36, 80, 116, 188, 236, 320, 396, 524, 612] ∧
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (termC 2 2) =
      [8, 40, 40, 120, 120, 240, 240, 400, 400, 616] := by
  simp

/-- Complete ten-term values of the square pattern complexity `A_n` (`1 ≤ n ≤ 10`) of the coded
paperfolding grid `infS`. -/
theorem table1_patternComplexity_values :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map patternComplexity =
      [4, 68, 184, 316, 520, 748, 1000, 1276, 1672, 2092] := by
  simp

end Papers.arxiv_2409_03068
