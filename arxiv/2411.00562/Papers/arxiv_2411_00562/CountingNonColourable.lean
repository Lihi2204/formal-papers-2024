module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Garbe, "An alternating colouring
   function on strings", arXiv:2411.00562 (v1), https://arxiv.org/abs/2411.00562. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00562.AlternatingColouring

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counting Non-Colourable Binary Strings and Jacobsthal Numbers

Exact enumeration, recurrence relations, parity formulas, and asymptotic density for the number
$K_n$ of non-colourable binary strings of length $n$, formalizing Section 5 of Jonathan Garbe,
*An alternating colouring function on strings* (`arXiv:2411.00562v1`) under standard Lean axioms.

## Main declarations

* `isColourableWord_iff_not_palindrome_of_length_le_five`,
  `not_isColourableWord_and_not_palindrome_length_six`: equivalence of colourability and
  non-palindromicity for binary strings of length at most `5`, together with the length-`6`
  counterexample $\mathbf{001101}$.
* `card_middleInfix_xi_eq_zero_and_xi_ne_zero`,
  `card_middleInfix_xi_eq_zero_and_xi_ne_zero_of_even`,
  `card_middleInfix_xi_eq_zero_and_xi_ne_zero_of_odd`: exact count $6 - 2 (-1)^n$ of strings
  $w \in \{0, 1\}^n$ ($n \ge 4$) satisfying $\xi(m(w)) = 0$ and $\xi(w) \ne 0$, specialized to `4`
  for even $n$ and `8` for odd $n$.
* `nonColourableCount`, `nonColourableCount_def`,
  `nonColourableCount_eq_card_not_isColourableWord`, `nonColourableCount_eq_card_xi_eq_zero`,
  `nonColourableCount_zero`, `nonColourableCount_one`, `nonColourableCount_two`,
  `nonColourableCount_three`, `nonColourableCount_rec_int`: the count $K_n$ of non-colourable
  strings in $\{0, 1\}^n$, small-length evaluations, and the order-$2$ recurrence
  $K_n = 4 K_{n - 2} - 6 + 2 (-1)^n$ for $n \ge 4$.
* `jacobsthalNum`, `jacobsthalNum_def`, `three_dvd_two_pow_sub_neg_one_pow`,
  `two_pow_sub_neg_one_pow_nonneg`, `three_mul_jacobsthalNum_int`, `jacobsthalNum_cast_rat`,
  `jacobsthalNum_cast_real`, `jacobsthalNum_zero`, `jacobsthalNum_one`, `table_jacobsthalNum`,
  `jacobsthalNum_succ_int`, `jacobsthalNum_add_two`: the Jacobsthal numbers
  $J_n = (2^n - (-1)^n) / 3$, exact divisibility and nonnegativity guards, casts to `ℚ` and `ℝ`,
  tabulated values for $n \le 11$, and first- and second-order recurrences.
* `nonColourableCount_add_two`, `nonColourableCount_eq_two_mul_jacobsthalNum_add_one`,
  `table_nonColourableCount`, `four_le_nonColourableCount`: closed-form identity
  $K_{n + 2} = 2 (J_n + 1)$, tabulated values of $K_n$ for $n \le 11$, and the lower bound
  $4 \le K_n$ for $n \ge 3$.
* `six_mul_nonColourableCount_of_even`, `six_dvd_two_pow_add_eight_of_even`,
  `nonColourableCount_of_even`, `nonColourableCount_cast_rat_of_even`,
  `six_mul_nonColourableCount_of_odd`, `six_dvd_two_pow_add_sixteen_of_odd`,
  `nonColourableCount_of_odd`, `nonColourableCount_cast_rat_of_odd`: explicit even and odd formulas
  $K_n = (2^n + 8) / 6$ and $K_n = (2^n + 16) / 6$ for $n \ge 2$ with divisibility guards.
* `nonColourableCount_succ_of_even`, `tendsto_nonColourableCount_div_two_pow`,
  `four_mul_nonColourableCount_le_five_mul`, `nonColourableCount_add_four_int`,
  `nonColourableCount_add_four`: doubling law $K_{n + 1} = 2 K_n$ for even $n$, asymptotic limit
  $\lim_{n \to \infty} K_n / 2^n = 1 / 6$, and the homogeneous recurrence
  $K_{n + 4} = 5 K_{n + 2} - 4 K_n$ for $n \ge 2$.

## Source correspondence

Corresponds to `chapters/content.tex`, Section 5
(*Counting the non-colourable strings*, lines 1839–2089):
* Observation 5.0 (`\label{observ:coliffpalin}`, lines 1842–1844):
  `isColourableWord_iff_not_palindrome_of_length_le_five`,
  `not_isColourableWord_and_not_palindrome_length_six`.
* Lemma 5.1 (`\label{eq:hashxm0xn0}`, lines 1846–1901):
  `card_middleInfix_xi_eq_zero_and_xi_ne_zero`,
  `card_middleInfix_xi_eq_zero_and_xi_ne_zero_of_even`,
  `card_middleInfix_xi_eq_zero_and_xi_ne_zero_of_odd`.
* Corollary 5.2 (`\label{corll:KnKn2}`, lines 1903–1932):
  `nonColourableCount`, `nonColourableCount_rec_int`.
* Definition of $J_n$, Table 3, and Fact 5.3 (`\label{eq:Jn}`, lines 1934–1968):
  `jacobsthalNum`, `three_dvd_two_pow_sub_neg_one_pow`, `two_pow_sub_neg_one_pow_nonneg`,
  `three_mul_jacobsthalNum_int`, `jacobsthalNum_cast_rat`, `jacobsthalNum_cast_real`,
  `table_jacobsthalNum`, `jacobsthalNum_succ_int`, `jacobsthalNum_add_two`.
* Theorem 5.4 and Table 4 (`\label{thrm:Kn2}`, lines 1970–2013):
  `nonColourableCount_add_two`, `nonColourableCount_eq_two_mul_jacobsthalNum_add_one`,
  `table_nonColourableCount`, `four_le_nonColourableCount`.
* Corollary 5.5 (`\label{corll:Kn}`, lines 2015–2038):
  `six_mul_nonColourableCount_of_even`, `six_dvd_two_pow_add_eight_of_even`,
  `nonColourableCount_of_even`, `nonColourableCount_cast_rat_of_even`,
  `six_mul_nonColourableCount_of_odd`, `six_dvd_two_pow_add_sixteen_of_odd`,
  `nonColourableCount_of_odd`, `nonColourableCount_cast_rat_of_odd`.
* Corollary 5.6 (`\label{corll:Kn1Kneven}`, lines 2040–2057):
  `nonColourableCount_succ_of_even`.
* Corollary 5.7 (`\label{corll:Kn2n}`, lines 2059–2068):
  `tendsto_nonColourableCount_div_two_pow`.
* Corollary 5.8 (lines 2074–2088):
  `four_mul_nonColourableCount_le_five_mul`, `nonColourableCount_add_four_int`,
  `nonColourableCount_add_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_00562

/-! ### 1. Palindromes and Colourability for Length at Most 5 -/

private theorem xi_length_two_eq_zero_imp_eq {a b : Bool} (h : xi [a, b] = 0) : a = b := by
  obtain ⟨_, _, _, _, h01, h10, _, _⟩ := xi_table_le_three
  cases a <;> cases b <;> [rfl; omega; omega; rfl]

private theorem xi_length_three_eq_zero_imp_eq {a b c : Bool} (h : xi [a, b, c] = 0) : a = c := by
  obtain ⟨_, _, _, _, _, _, _, _, h001, _, h011, h100, _, h110, _⟩ := xi_table_le_three
  cases a <;> cases b <;> cases c <;> first | rfl | omega

private theorem xi_length_four_false_true_eq_one (b : Bool) :
    xi [false, b, b, true] = 1 := by
  cases b
  · have h : [false, false, false, true] = allZero 3 ++ allOne 1 := rfl
    rw [h]
    exact xi_allZero_append_allOne (by omega) le_rfl
  · have h : [false, true, true, true] = allZero 1 ++ allOne 3 := rfl
    rw [h]
    exact xi_allZero_append_allOne le_rfl (by omega)

private theorem xi_length_five_false_true_eq_one (b c : Bool) :
    xi [false, b, c, b, true] = 1 := by
  cases b <;> cases c
  · have h : [false, false, false, false, true] = allZero 4 ++ allOne 1 := rfl
    rw [h]
    exact xi_allZero_append_allOne (by omega) le_rfl
  · have h : [false, false, true, false, true] = false :: altZero 4 := by decide
    rw [h]
    exact xi_false_cons_altZero (by omega)
  · have h : [false, true, false, true, true] = altZero 4 ++ [true] := by decide
    rw [h]
    exact xi_altZero_concat_true (by omega)
  · have h : [false, true, true, true, true] = allZero 1 ++ allOne 4 := rfl
    rw [h]
    exact xi_allZero_append_allOne le_rfl (by omega)

private theorem xi_eq_zero_iff_palindrome_of_length_le_five {w : List Bool} (hw : w.length ≤ 5) :
    xi w = 0 ↔ w.Palindrome := by
  refine ⟨fun hxi ↦ ?_, xi_eq_zero_of_palindrome⟩
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩
  · exact palindrome_iff_wordRev_eq.2 rfl
  · exact palindrome_iff_wordRev_eq.2 rfl
  · obtain rfl := xi_length_two_eq_zero_imp_eq hxi
    exact palindrome_iff_wordRev_eq.2 rfl
  · obtain rfl := xi_length_three_eq_zero_imp_eq hxi
    exact palindrome_iff_wordRev_eq.2 rfl
  · have hm : xi [b, c] = 0 := by
      simpa [middleInfix_def] using xi_middleInfix_eq_zero (w := [a, b, c, d]) (by simp) hxi
    obtain rfl := xi_length_two_eq_zero_imp_eq hm
    cases a <;> cases d
    · exact palindrome_iff_wordRev_eq.2 rfl
    · rw [xi_length_four_false_true_eq_one b] at hxi
      omega
    · have hc : xi (wordComp [true, b, b, false]) = -xi [true, b, b, false] := xi_wordComp _
      have hcw : wordComp [true, b, b, false] = [false, !b, !b, true] := rfl
      rw [hcw, xi_length_four_false_true_eq_one (!b), hxi] at hc
      omega
    · exact palindrome_iff_wordRev_eq.2 rfl
  · have hm : xi [b, c, d] = 0 := by
      simpa [middleInfix_def] using xi_middleInfix_eq_zero (w := [a, b, c, d, e]) (by simp) hxi
    obtain rfl := xi_length_three_eq_zero_imp_eq hm
    cases a <;> cases e
    · exact palindrome_iff_wordRev_eq.2 rfl
    · rw [xi_length_five_false_true_eq_one b c] at hxi
      omega
    · have hc : xi (wordComp [true, b, c, b, false]) = -xi [true, b, c, b, false] := xi_wordComp _
      have hcw : wordComp [true, b, c, b, false] = [false, !b, !c, !b, true] := rfl
      rw [hcw, xi_length_five_false_true_eq_one (!b) (!c), hxi] at hc
      omega
    · exact palindrome_iff_wordRev_eq.2 rfl
  · simp only [List.length_cons] at hw; omega

/-- A binary string `w` of length at most `5` is colourable if and only if it is not a
palindrome. -/
theorem isColourableWord_iff_not_palindrome_of_length_le_five {w : List Bool}
    (hw : w.length ≤ 5) :
    IsColourableWord w ↔ ¬ w.Palindrome := by
  rw [isColourableWord_iff_xi_ne_zero, not_iff_not,
    xi_eq_zero_iff_palindrome_of_length_le_five hw]

/-- Sharpness of the length bound `5`: the binary string `[false, false, true, true, false, true]`
has length `6`, is not a palindrome, and is not colourable. -/
theorem not_isColourableWord_and_not_palindrome_length_six :
    [false, false, true, true, false, true].length = 6 ∧
      ¬ [false, false, true, true, false, true].Palindrome ∧
      ¬ IsColourableWord [false, false, true, true, false, true] := by
  obtain ⟨hnpal, hxi0⟩ := not_palindrome_and_xi_eq_zero_counterexample
  exact ⟨rfl, hnpal, by rw [isColourableWord_iff_xi_ne_zero, not_not]; exact hxi0⟩

/-! ### 2. Counting Strings with Vanishing Middle-Infix `xi` and Nonzero `xi` -/

private def nonzeroSumPairs : Finset (ℤ × ℤ) :=
  {(0, 1), (0, -1), (1, 0), (-1, 0), (1, 1), (-1, -1)}

private def lrFibre (n : ℕ) (p : ℤ × ℤ) : Finset (List Bool) :=
  (wordsOfLength n).filter fun w ↦
    xi (middleInfix w) = 0 ∧ xi (leftPrefix w) = p.1 ∧ xi (rightSuffix w) = p.2

private theorem not_posEvenAlt_of_xi_middleInfix_eq_zero {w : List Bool} (hw4 : 4 ≤ w.length)
    (hm : xi (middleInfix w) = 0) :
    ¬ IsPosEvenAltZero w ∧ ¬ IsPosEvenAltOne w := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · obtain ⟨_, hev, heq⟩ := isPosEvenAltZero_iff.1 h0
    have hev2 : Even (w.length - 2) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, w = altZero n := ⟨w.length, heq⟩
    rw [length_altZero] at hw4 hev2
    rw [middleInfix_altZero, xi_altOne_of_even_pos hev2 (by omega)] at hm
    omega
  · obtain ⟨_, hev, heq⟩ := isPosEvenAltOne_iff.1 h1
    have hev2 : Even (w.length - 2) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, w = altOne n := ⟨w.length, heq⟩
    rw [length_altOne] at hw4 hev2
    rw [middleInfix_altOne, xi_altZero_of_even_pos hev2 (by omega)] at hm
    omega

private theorem filter_middleInfix_xi_ne_zero_eq_biUnion {n : ℕ} (hn : 4 ≤ n) :
    ((wordsOfLength n).filter fun w ↦ xi (middleInfix w) = 0 ∧ xi w ≠ 0) =
      nonzeroSumPairs.biUnion (lrFibre n) := by
  ext w
  simp only [lrFibre, nonzeroSumPairs, Finset.mem_biUnion, Finset.mem_filter, mem_wordsOfLength,
    Finset.mem_insert, Finset.mem_singleton, Prod.exists]
  refine ⟨fun ⟨hlen, hm, hne⟩ ↦ ?_, fun ⟨a, b, hab, hlen, hm, hl, hr⟩ ↦ ?_⟩
  · obtain ⟨hnot0, hnot1⟩ := not_posEvenAlt_of_xi_middleInfix_eq_zero (hlen ▸ hn) hm
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hsum : xi (leftPrefix w) ≠ -xi (rightSuffix w) := fun h ↦
      hne ((xi_eq_zero_iff hw_ne).2 ⟨hnot0, hnot1, h⟩)
    refine ⟨xi (leftPrefix w), xi (rightSuffix w), ?_, hlen, hm, rfl, rfl⟩
    rcases xi_mem_three_values (leftPrefix w) with hl | hl | hl <;>
      rcases xi_mem_three_values (rightSuffix w) with hr | hr | hr <;> simp_all
  · obtain ⟨hnot0, hnot1⟩ := not_posEvenAlt_of_xi_middleInfix_eq_zero (hlen ▸ hn) hm
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨hlen, hm, fun hxi0 ↦ ?_⟩
    have hsum := ((xi_eq_zero_iff hw_ne).1 hxi0).2.2
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      omega

private theorem pairwiseDisjoint_lrFibre (n : ℕ) :
    (nonzeroSumPairs : Set (ℤ × ℤ)).PairwiseDisjoint (lrFibre n) := by
  intro p _ q _ hpq
  refine Finset.disjoint_left.2 fun w hwp hwq ↦ hpq ?_
  simp only [lrFibre, Finset.mem_filter] at hwp hwq
  exact Prod.ext (hwp.2.2.1.symm.trans hwq.2.2.1) (hwp.2.2.2.symm.trans hwq.2.2.2)

private theorem card_lrFibre_zero_one {n : ℕ} (hn : 4 ≤ n) :
    (lrFibre n (0, 1)).card = 1 := by
  suffices h : lrFibre n (0, 1) = {allZero (n - 1) ++ [true]} by rw [h, Finset.card_singleton]
  ext w
  simp only [lrFibre, Finset.mem_filter, mem_wordsOfLength, Finset.mem_singleton]
  refine ⟨fun ⟨hlen, hm, hl, hr⟩ ↦
      (xi_left_eq_zero_and_xi_right_eq_one_iff (by omega) hlen hm).1 ⟨hl, hr⟩, ?_⟩
  rintro rfl
  have hlen : (allZero (n - 1) ++ [true]).length = n := by
    simp only [List.length_append, length_allZero, List.length_singleton]; omega
  have hm : xi (middleInfix (allZero (n - 1) ++ [true])) = 0 := by
    rw [middleInfix_concat, rightSuffix_allZero, xi_allZero]
  exact ⟨hlen, hm, (xi_left_eq_zero_and_xi_right_eq_one_iff (by omega) hlen hm).2 rfl⟩

private theorem card_lrFibre_zero_neg_one {n : ℕ} (hn : 4 ≤ n) :
    (lrFibre n (0, -1)).card = 1 := by
  suffices h : lrFibre n (0, -1) = {allOne (n - 1) ++ [false]} by rw [h, Finset.card_singleton]
  ext w
  simp only [lrFibre, Finset.mem_filter, mem_wordsOfLength, Finset.mem_singleton]
  refine ⟨fun ⟨hlen, hm, hl, hr⟩ ↦
      (xi_left_eq_zero_and_xi_right_eq_neg_one_iff (by omega) hlen hm).1 ⟨hl, hr⟩, ?_⟩
  rintro rfl
  have hlen : (allOne (n - 1) ++ [false]).length = n := by
    simp only [List.length_append, length_allOne, List.length_singleton]; omega
  have hm : xi (middleInfix (allOne (n - 1) ++ [false])) = 0 := by
    rw [middleInfix_concat, rightSuffix_allOne, xi_allOne]
  exact ⟨hlen, hm, (xi_left_eq_zero_and_xi_right_eq_neg_one_iff (by omega) hlen hm).2 rfl⟩

private theorem card_lrFibre_one_zero {n : ℕ} (hn : 4 ≤ n) :
    (lrFibre n (1, 0)).card = 1 := by
  suffices h : lrFibre n (1, 0) = {false :: allOne (n - 1)} by rw [h, Finset.card_singleton]
  ext w
  simp only [lrFibre, Finset.mem_filter, mem_wordsOfLength, Finset.mem_singleton]
  refine ⟨fun ⟨hlen, hm, hl, hr⟩ ↦
      (xi_left_eq_one_and_xi_right_eq_zero_iff (by omega) hlen hm).1 ⟨hl, hr⟩, ?_⟩
  rintro rfl
  have hlen : (false :: allOne (n - 1)).length = n := by
    simp only [List.length_cons, length_allOne]; omega
  have hm : xi (middleInfix (false :: allOne (n - 1))) = 0 := by
    rw [middleInfix_cons, leftPrefix_allOne, xi_allOne]
  exact ⟨hlen, hm, (xi_left_eq_one_and_xi_right_eq_zero_iff (by omega) hlen hm).2 rfl⟩

private theorem card_lrFibre_neg_one_zero {n : ℕ} (hn : 4 ≤ n) :
    (lrFibre n (-1, 0)).card = 1 := by
  suffices h : lrFibre n (-1, 0) = {true :: allZero (n - 1)} by rw [h, Finset.card_singleton]
  ext w
  simp only [lrFibre, Finset.mem_filter, mem_wordsOfLength, Finset.mem_singleton]
  refine ⟨fun ⟨hlen, hm, hl, hr⟩ ↦
      (xi_left_eq_neg_one_and_xi_right_eq_zero_iff (by omega) hlen hm).1 ⟨hl, hr⟩, ?_⟩
  rintro rfl
  have hlen : (true :: allZero (n - 1)).length = n := by
    simp only [List.length_cons, length_allZero]; omega
  have hm : xi (middleInfix (true :: allZero (n - 1))) = 0 := by
    rw [middleInfix_cons, leftPrefix_allZero, xi_allZero]
  exact ⟨hlen, hm, (xi_left_eq_neg_one_and_xi_right_eq_zero_iff (by omega) hlen hm).2 rfl⟩

private theorem false_cons_altZero_ne_altZero_concat_true {k : ℕ} (hk : 2 ≤ k) :
    false :: altZero k ≠ altZero k ++ [true] := by
  intro h
  have hget := congrArg (·[1]?) h
  have hlt1 : 1 < (false :: altZero k).length := by
    simp only [List.length_cons, length_altZero]; omega
  have hlt2 : 1 < (altZero k ++ [true]).length := by
    simp only [List.length_append, length_altZero, List.length_singleton]; omega
  have hlt3 : 1 < (altZero k).length := by
    simp only [length_altZero]; omega
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, List.getElem_cons_succ,
    List.getElem_append_left hlt3, getElem_altZero, getElem_altZero] at hget
  simp at hget

private theorem card_lrFibre_one_one_of_even {n : ℕ} (hn : 4 ≤ n) (hev : Even n) :
    (lrFibre n (1, 1)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  simp only [lrFibre, Finset.mem_filter, mem_wordsOfLength] at hw
  obtain ⟨hlen, hm, hl, hr⟩ := hw
  have hodd := ((xi_left_eq_one_and_xi_right_eq_one_iff hn hlen hm).1 ⟨hl, hr⟩).2
  exact Nat.not_even_iff_odd.2 hodd hev

private theorem card_lrFibre_neg_one_neg_one_of_even {n : ℕ} (hn : 4 ≤ n) (hev : Even n) :
    (lrFibre n (-1, -1)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  simp only [lrFibre, Finset.mem_filter, mem_wordsOfLength] at hw
  obtain ⟨hlen, hm, hl, hr⟩ := hw
  have hodd := ((xi_left_eq_neg_one_and_xi_right_eq_neg_one_iff hn hlen hm).1 ⟨hl, hr⟩).2
  exact Nat.not_even_iff_odd.2 hodd hev

private theorem card_lrFibre_one_one_of_odd {n : ℕ} (hn : 4 ≤ n) (hodd : Odd n) :
    (lrFibre n (1, 1)).card = 2 := by
  have hn5 : 5 ≤ n := by rcases hodd with ⟨q, hq⟩; omega
  have hodd2 : Odd (n - 2) := by rcases hodd with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
  suffices h : lrFibre n (1, 1) = {false :: altZero (n - 1), altZero (n - 1) ++ [true]} by
    rw [h]
    exact Finset.card_pair (false_cons_altZero_ne_altZero_concat_true (by omega))
  ext w
  simp only [lrFibre, Finset.mem_filter, mem_wordsOfLength, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hlen, hm, hl, hr⟩ ↦
      ((xi_left_eq_one_and_xi_right_eq_one_iff hn hlen hm).1 ⟨hl, hr⟩).1, ?_⟩
  rintro (rfl | rfl)
  · have hlen : (false :: altZero (n - 1)).length = n := by
      simp only [List.length_cons, length_altZero]; omega
    have hm : xi (middleInfix (false :: altZero (n - 1))) = 0 := by
      rw [middleInfix_cons, leftPrefix_altZero, Nat.sub_sub]
      exact xi_altZero_of_odd hodd2
    exact ⟨hlen, hm, (xi_left_eq_one_and_xi_right_eq_one_iff hn hlen hm).2 ⟨.inl rfl, hodd⟩⟩
  · have hlen : (altZero (n - 1) ++ [true]).length = n := by
      simp only [List.length_append, length_altZero, List.length_singleton]; omega
    have hm : xi (middleInfix (altZero (n - 1) ++ [true])) = 0 := by
      rw [middleInfix_concat, rightSuffix_altZero, Nat.sub_sub]
      exact xi_altOne_of_odd hodd2
    exact ⟨hlen, hm, (xi_left_eq_one_and_xi_right_eq_one_iff hn hlen hm).2 ⟨.inr rfl, hodd⟩⟩

private theorem card_lrFibre_neg_one_neg_one_of_odd {n : ℕ} (hn : 4 ≤ n) (hodd : Odd n) :
    (lrFibre n (-1, -1)).card = 2 := by
  have hn5 : 5 ≤ n := by rcases hodd with ⟨q, hq⟩; omega
  have hodd2 : Odd (n - 2) := by rcases hodd with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
  have hne : altOne (n - 1) ++ [false] ≠ true :: altOne (n - 1) := fun h ↦ by
    have hc := congrArg wordComp h
    simp only [wordComp_append, wordComp_altOne, wordComp_cons, wordComp_nil, Bool.not_false,
      Bool.not_true] at hc
    exact false_cons_altZero_ne_altZero_concat_true (by omega) hc.symm
  suffices h : lrFibre n (-1, -1) = {altOne (n - 1) ++ [false], true :: altOne (n - 1)} by
    rw [h]
    exact Finset.card_pair hne
  ext w
  simp only [lrFibre, Finset.mem_filter, mem_wordsOfLength, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hlen, hm, hl, hr⟩ ↦
      ((xi_left_eq_neg_one_and_xi_right_eq_neg_one_iff hn hlen hm).1 ⟨hl, hr⟩).1, ?_⟩
  rintro (rfl | rfl)
  · have hlen : (altOne (n - 1) ++ [false]).length = n := by
      simp only [List.length_append, length_altOne, List.length_singleton]; omega
    have hm : xi (middleInfix (altOne (n - 1) ++ [false])) = 0 := by
      rw [middleInfix_concat, rightSuffix_altOne, Nat.sub_sub]
      exact xi_altZero_of_odd hodd2
    exact ⟨hlen, hm, (xi_left_eq_neg_one_and_xi_right_eq_neg_one_iff hn hlen hm).2 ⟨.inl rfl, hodd⟩⟩
  · have hlen : (true :: altOne (n - 1)).length = n := by
      simp only [List.length_cons, length_altOne]; omega
    have hm : xi (middleInfix (true :: altOne (n - 1))) = 0 := by
      rw [middleInfix_cons, leftPrefix_altOne, Nat.sub_sub]
      exact xi_altOne_of_odd hodd2
    exact ⟨hlen, hm, (xi_left_eq_neg_one_and_xi_right_eq_neg_one_iff hn hlen hm).2 ⟨.inr rfl, hodd⟩⟩

private theorem sum_nonzeroSumPairs (f : ℤ × ℤ → ℕ) :
    ∑ p ∈ nonzeroSumPairs, f p =
      f (0, 1) + f (0, -1) + f (1, 0) + f (-1, 0) + f (1, 1) + f (-1, -1) := by
  simp only [nonzeroSumPairs]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  omega

/-- For even `n ≥ 4`, exactly `4` binary strings `w` of length `n` satisfy `xi (middleInfix w) = 0`
and `xi w ≠ 0`. -/
theorem card_middleInfix_xi_eq_zero_and_xi_ne_zero_of_even {n : ℕ} (hn : 4 ≤ n) (hev : Even n) :
    ((wordsOfLength n).filter fun w ↦ xi (middleInfix w) = 0 ∧ xi w ≠ 0).card = 4 := by
  rw [filter_middleInfix_xi_ne_zero_eq_biUnion hn,
    Finset.card_biUnion (pairwiseDisjoint_lrFibre n), sum_nonzeroSumPairs,
    card_lrFibre_zero_one hn, card_lrFibre_zero_neg_one hn,
    card_lrFibre_one_zero hn, card_lrFibre_neg_one_zero hn,
    card_lrFibre_one_one_of_even hn hev, card_lrFibre_neg_one_neg_one_of_even hn hev]

/-- For odd `n ≥ 4`, exactly `8` binary strings `w` of length `n` satisfy `xi (middleInfix w) = 0`
and `xi w ≠ 0`. -/
theorem card_middleInfix_xi_eq_zero_and_xi_ne_zero_of_odd {n : ℕ} (hn : 4 ≤ n) (hodd : Odd n) :
    ((wordsOfLength n).filter fun w ↦ xi (middleInfix w) = 0 ∧ xi w ≠ 0).card = 8 := by
  rw [filter_middleInfix_xi_ne_zero_eq_biUnion hn,
    Finset.card_biUnion (pairwiseDisjoint_lrFibre n), sum_nonzeroSumPairs,
    card_lrFibre_zero_one hn, card_lrFibre_zero_neg_one hn,
    card_lrFibre_one_zero hn, card_lrFibre_neg_one_zero hn,
    card_lrFibre_one_one_of_odd hn hodd, card_lrFibre_neg_one_neg_one_of_odd hn hodd]

/-- For every `n ≥ 4`, the number of binary strings `w` of length `n` satisfying
`xi (middleInfix w) = 0` and `xi w ≠ 0` equals `6 - 2 * (-1) ^ n`. -/
theorem card_middleInfix_xi_eq_zero_and_xi_ne_zero {n : ℕ} (hn : 4 ≤ n) :
    (((wordsOfLength n).filter fun w ↦ xi (middleInfix w) = 0 ∧ xi w ≠ 0).card : ℤ) =
      6 - 2 * (-1 : ℤ) ^ n := by
  rcases Nat.even_or_odd n with hev | hodd
  · rw [card_middleInfix_xi_eq_zero_and_xi_ne_zero_of_even hn hev, Even.neg_one_pow hev]
    norm_num
  · rw [card_middleInfix_xi_eq_zero_and_xi_ne_zero_of_odd hn hodd, Odd.neg_one_pow hodd]
    norm_num

/-! ### 3. The Non-Colourable String Count $K_n$ and Two-Step Recurrence -/

/-- The number $K_n = \#\{w \in \{0, 1\}^n \mid \psi(w) = 0\}$ of non-colourable binary strings of
length `n`. -/
def nonColourableCount (n : ℕ) : ℕ :=
  ((wordsOfLength n).filter fun w ↦ psi w = 0).card

/-- Definitional unfolding of `nonColourableCount`. -/
theorem nonColourableCount_def (n : ℕ) :
    nonColourableCount n = ((wordsOfLength n).filter fun w ↦ psi w = 0).card := rfl

/-- `nonColourableCount n` equals the number of length-`n` binary strings failing
`IsColourableWord`. -/
theorem nonColourableCount_eq_card_not_isColourableWord (n : ℕ) :
    nonColourableCount n = ((wordsOfLength n).filter fun w ↦ ¬ IsColourableWord w).card := by
  rw [nonColourableCount_def]
  congr 1
  refine Finset.filter_congr fun w _ ↦ ?_
  rw [isColourableWord_iff, not_not]

/-- `nonColourableCount n` equals the number of length-`n` binary strings with `xi w = 0`. -/
theorem nonColourableCount_eq_card_xi_eq_zero (n : ℕ) :
    nonColourableCount n = ((wordsOfLength n).filter fun w ↦ xi w = 0).card := by
  rw [nonColourableCount_def]
  congr 1
  exact Finset.filter_congr fun _ _ ↦ psi_eq_zero_iff_xi_eq_zero

/-- The unique binary string `[]` of length `0` is non-colourable (`K_0 = 1`). -/
@[simp, grind =] theorem nonColourableCount_zero : nonColourableCount 0 = 1 := by
  rw [nonColourableCount_def, wordsOfLength_zero, Finset.filter_singleton,
    ite_eq_left psi_nil, Finset.card_singleton]

/-- Both binary strings of length `1` are non-colourable (`K_1 = 2`). -/
@[simp, grind =] theorem nonColourableCount_one : nonColourableCount 1 = 2 := by
  have hw1 : wordsOfLength 1 = {[false], [true]} := by
    rw [wordsOfLength_succ_eq_cons_union, wordsOfLength_zero]
    decide
  rw [nonColourableCount_def, hw1]
  have hfilter :
      (({[false], [true]} : Finset (List Bool)).filter fun w ↦ psi w = 0) = {[false], [true]} := by
    rw [Finset.filter_eq_self]
    rintro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact psi_singleton _
  rw [hfilter]
  decide

/-- Exactly `2` binary strings of length `2` (`00` and `11`) are non-colourable (`K_2 = 2`). -/
theorem nonColourableCount_two : nonColourableCount 2 = 2 := by
  obtain ⟨_, _, _, hp00, hp01, hp10, hp11, _⟩ := psi_table_le_three
  have hw2 : wordsOfLength 2 = {[false, false], [false, true], [true, false], [true, true]} := by
    rw [wordsOfLength_succ_eq_cons_union, wordsOfLength_succ_eq_cons_union, wordsOfLength_zero]
    decide
  have hfilter :
      ((wordsOfLength 2).filter fun w ↦ psi w = 0) = {[false, false], [true, true]} := by
    ext w
    rw [Finset.mem_filter, hw2]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hp⟩
      · exact .inl rfl
      · omega
      · omega
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨.inl rfl, hp00⟩
      · exact ⟨.inr (.inr (.inr rfl)), hp11⟩
  rw [nonColourableCount_def, hfilter]
  decide

/-- Exactly `4` binary strings of length `3` are non-colourable (`K_3 = 4`). -/
theorem nonColourableCount_three : nonColourableCount 3 = 4 := by
  obtain ⟨_, _, _, _, _, _, _, hp000, hp001, hp010, hp011, hp100, hp101, hp110, hp111⟩ :=
    psi_table_le_three
  have hw3 : wordsOfLength 3 =
      {[false, false, false], [false, false, true], [false, true, false], [false, true, true],
        [true, false, false], [true, false, true], [true, true, false], [true, true, true]} := by
    rw [wordsOfLength_succ_eq_cons_union, wordsOfLength_succ_eq_cons_union,
      wordsOfLength_succ_eq_cons_union, wordsOfLength_zero]
    decide
  have hfilter :
      ((wordsOfLength 3).filter fun w ↦ psi w = 0) =
        {[false, false, false], [false, true, false],
          [true, false, true], [true, true, true]} := by
    ext w
    rw [Finset.mem_filter, hw3]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hp⟩
      · exact .inl rfl
      · omega
      · exact .inr (.inl rfl)
      · omega
      · omega
      · exact .inr (.inr (.inl rfl))
      · omega
      · exact .inr (.inr (.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨.inl rfl, hp000⟩
      · exact ⟨.inr (.inr (.inl rfl)), hp010⟩
      · exact ⟨.inr (.inr (.inr (.inr (.inr (.inl rfl))))), hp101⟩
      · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))), hp111⟩
  rw [nonColourableCount_def, hfilter]
  decide

/-- Two-step inhomogeneous recurrence $K_n = 4 K_{n - 2} - 6 + 2 (-1)^n$ over `ℤ` for `n ≥ 4`. -/
theorem nonColourableCount_rec_int {n : ℕ} (hn : 4 ≤ n) :
    (nonColourableCount n : ℤ) =
      4 * (nonColourableCount (n - 2) : ℤ) - 6 + 2 * (-1 : ℤ) ^ n := by
  let A := (wordsOfLength n).filter fun w ↦ xi w = 0
  let B := (wordsOfLength n).filter fun w ↦ xi (middleInfix w) = 0 ∧ xi w ≠ 0
  let M := (wordsOfLength n).filter fun w ↦ xi (middleInfix w) = 0
  have hdisj : Disjoint A B :=
    Finset.disjoint_filter.2 fun _ _ hxi0 ⟨_, hxin⟩ ↦ hxin hxi0
  have hunion : A ∪ B = M := by
    ext w
    simp only [A, B, M, Finset.mem_union, Finset.mem_filter, mem_wordsOfLength]
    refine ⟨?_, fun ⟨hlen, hm⟩ ↦ ?_⟩
    · rintro (⟨hlen, hxi0⟩ | ⟨hlen, hm, _⟩)
      · exact ⟨hlen, xi_middleInfix_eq_zero (by omega) hxi0⟩
      · exact ⟨hlen, hm⟩
    · by_cases hxi0 : xi w = 0
      · exact .inl ⟨hlen, hxi0⟩
      · exact .inr ⟨hlen, hm, hxi0⟩
  have hM_card : M.card = 4 * nonColourableCount (n - 2) := by
    have hn_eq : n = n - 2 + 2 := by omega
    dsimp only [M]
    conv_lhs => rw [hn_eq]
    rw [card_filter_middleInfix_wordsOfLength (n - 2) (fun u ↦ xi u = 0),
      ← nonColourableCount_eq_card_xi_eq_zero]
  have hsum_nat : nonColourableCount n + B.card = 4 * nonColourableCount (n - 2) := by
    rw [nonColourableCount_eq_card_xi_eq_zero]
    change A.card + B.card = _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hM_card]
  have hsum_int :
      (nonColourableCount n : ℤ) + (B.card : ℤ) = 4 * (nonColourableCount (n - 2) : ℤ) := by
    exact_mod_cast hsum_nat
  have hB_int : (B.card : ℤ) = 6 - 2 * (-1 : ℤ) ^ n :=
    card_middleInfix_xi_eq_zero_and_xi_ne_zero hn
  linarith

/-! ### 4. Jacobsthal Numbers $J_n$, Divisibility Guards, and Recurrences -/

/-- The Jacobsthal number $J_n = (2^n - (-1)^n) / 3$ as a natural number. -/
def jacobsthalNum (n : ℕ) : ℕ :=
  (((2 : ℤ) ^ n - (-1 : ℤ) ^ n) / 3).toNat

/-- Definitional unfolding of `jacobsthalNum`. -/
theorem jacobsthalNum_def (n : ℕ) :
    jacobsthalNum n = (((2 : ℤ) ^ n - (-1 : ℤ) ^ n) / 3).toNat := rfl

/-- Exact divisibility guard `3 ∣ 2 ^ n - (-1) ^ n` in `ℤ` for every `n : ℕ`. -/
theorem three_dvd_two_pow_sub_neg_one_pow (n : ℕ) :
    (3 : ℤ) ∣ (2 : ℤ) ^ n - (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨2 * q + (-1 : ℤ) ^ k, ?_⟩
    have hstep :
        (2 : ℤ) ^ (k + 1) - (-1 : ℤ) ^ (k + 1) =
          2 * ((2 : ℤ) ^ k - (-1 : ℤ) ^ k) + 3 * (-1 : ℤ) ^ k := by
      rw [pow_succ, pow_succ]
      ring
    rw [hstep, hq]
    ring

/-- Nonnegativity guard `0 ≤ 2 ^ n - (-1) ^ n` in `ℤ` for every `n : ℕ`. -/
theorem two_pow_sub_neg_one_pow_nonneg (n : ℕ) :
    0 ≤ (2 : ℤ) ^ n - (-1 : ℤ) ^ n := by
  have h2 : (1 : ℤ) ≤ (2 : ℤ) ^ n := one_le_pow₀ (by norm_num)
  rcases Nat.even_or_odd n with hev | hodd
  · rw [Even.neg_one_pow hev]; omega
  · rw [Odd.neg_one_pow hodd]; omega

/-- Exact integer identity `3 * (jacobsthalNum n : ℤ) = 2 ^ n - (-1) ^ n`. -/
theorem three_mul_jacobsthalNum_int (n : ℕ) :
    3 * (jacobsthalNum n : ℤ) = (2 : ℤ) ^ n - (-1 : ℤ) ^ n := by
  rw [jacobsthalNum_def,
    Int.toNat_of_nonneg (Int.ediv_nonneg (two_pow_sub_neg_one_pow_nonneg n) (by norm_num))]
  exact Int.mul_ediv_cancel' (three_dvd_two_pow_sub_neg_one_pow n)

/-- Rational closed form `(jacobsthalNum n : ℚ) = (2 ^ n - (-1) ^ n) / 3`. -/
theorem jacobsthalNum_cast_rat (n : ℕ) :
    (jacobsthalNum n : ℚ) = ((2 : ℚ) ^ n - (-1 : ℚ) ^ n) / 3 := by
  have h : (3 : ℚ) * (jacobsthalNum n : ℚ) = (2 : ℚ) ^ n - (-1 : ℚ) ^ n := by
    exact_mod_cast three_mul_jacobsthalNum_int n
  linarith

/-- Real closed form `(jacobsthalNum n : ℝ) = (2 ^ n - (-1) ^ n) / 3`. -/
theorem jacobsthalNum_cast_real (n : ℕ) :
    (jacobsthalNum n : ℝ) = ((2 : ℝ) ^ n - (-1 : ℝ) ^ n) / 3 := by
  have h : (3 : ℝ) * (jacobsthalNum n : ℝ) = (2 : ℝ) ^ n - (-1 : ℝ) ^ n := by
    exact_mod_cast three_mul_jacobsthalNum_int n
  linarith

/-- Base value `jacobsthalNum 0 = 0`. -/
@[simp, grind =] theorem jacobsthalNum_zero : jacobsthalNum 0 = 0 := rfl

/-- Base value `jacobsthalNum 1 = 1`. -/
@[simp, grind =] theorem jacobsthalNum_one : jacobsthalNum 1 = 1 := rfl

/-- Values of the first twelve Jacobsthal numbers `jacobsthalNum n` for `0 ≤ n ≤ 11`. -/
theorem table_jacobsthalNum :
    jacobsthalNum 0 = 0 ∧ jacobsthalNum 1 = 1 ∧ jacobsthalNum 2 = 1 ∧ jacobsthalNum 3 = 3 ∧
      jacobsthalNum 4 = 5 ∧ jacobsthalNum 5 = 11 ∧ jacobsthalNum 6 = 21 ∧ jacobsthalNum 7 = 43 ∧
      jacobsthalNum 8 = 85 ∧ jacobsthalNum 9 = 171 ∧ jacobsthalNum 10 = 341 ∧
      jacobsthalNum 11 = 683 := by
  decide

/-- First-order inhomogeneous recurrence `J_{n + 1} = 2 * J_n + (-1) ^ n` over `ℤ`. -/
theorem jacobsthalNum_succ_int (n : ℕ) :
    (jacobsthalNum (n + 1) : ℤ) = 2 * (jacobsthalNum n : ℤ) + (-1 : ℤ) ^ n := by
  have h1 := three_mul_jacobsthalNum_int (n + 1)
  have h0 := three_mul_jacobsthalNum_int n
  have hpow2 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by rw [pow_succ]; ring
  have hpown1 : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by rw [pow_succ]; ring
  linarith

/-- Second-order linear recurrence `J_{n + 2} = J_{n + 1} + 2 * J_n` over `ℕ`. -/
theorem jacobsthalNum_add_two (n : ℕ) :
    jacobsthalNum (n + 2) = jacobsthalNum (n + 1) + 2 * jacobsthalNum n := by
  have h1 := jacobsthalNum_succ_int (n + 1)
  have h0 := jacobsthalNum_succ_int n
  have hpown1 : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by rw [pow_succ]; ring
  have hint :
      (jacobsthalNum (n + 2) : ℤ) = (jacobsthalNum (n + 1) : ℤ) + 2 * (jacobsthalNum n : ℤ) := by
    linarith
  omega

/-! ### 5. Exact Formula $K_{n + 2} = 2 (J_n + 1)$ and Tabulated Values -/

/-- For every `n : ℕ`, the number of non-colourable binary strings of length `n + 2` satisfies
`nonColourableCount (n + 2) = 2 * (jacobsthalNum n + 1)`. -/
theorem nonColourableCount_add_two (n : ℕ) :
    nonColourableCount (n + 2) = 2 * (jacobsthalNum n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | m
    · rw [nonColourableCount_two, jacobsthalNum_zero]
    · rw [nonColourableCount_three, jacobsthalNum_one]
    · have ih_m : nonColourableCount (m + 2) = 2 * (jacobsthalNum m + 1) := ih m (by omega)
      have hrec := nonColourableCount_rec_int (n := m + 4) (by omega)
      have hsub : m + 4 - 2 = m + 2 := by omega
      have hpow : (-1 : ℤ) ^ (m + 4) = (-1 : ℤ) ^ m := by
        rw [pow_add]
        norm_num
      rw [hsub, ih_m, hpow] at hrec
      have hj1 := jacobsthalNum_succ_int m
      have hj2 := jacobsthalNum_add_two m
      have hj2_int :
          (jacobsthalNum (m + 2) : ℤ) =
            (jacobsthalNum (m + 1) : ℤ) + 2 * (jacobsthalNum m : ℤ) := by
        exact_mod_cast hj2
      have hgoal_int :
          (nonColourableCount (m + 4) : ℤ) = 2 * ((jacobsthalNum (m + 2) : ℤ) + 1) := by
        push_cast at hrec
        linarith
      exact_mod_cast hgoal_int

/-- Closed form `nonColourableCount n = 2 * (jacobsthalNum (n - 2) + 1)` for all `n ≥ 2`. -/
theorem nonColourableCount_eq_two_mul_jacobsthalNum_add_one {n : ℕ} (hn : 2 ≤ n) :
    nonColourableCount n = 2 * (jacobsthalNum (n - 2) + 1) := by
  have hn_eq : n = n - 2 + 2 := (Nat.sub_add_cancel hn).symm
  conv_lhs => rw [hn_eq]
  exact nonColourableCount_add_two (n - 2)

/-- Values of `nonColourableCount n` for `0 ≤ n ≤ 11`. -/
theorem table_nonColourableCount :
    nonColourableCount 0 = 1 ∧ nonColourableCount 1 = 2 ∧ nonColourableCount 2 = 2 ∧
      nonColourableCount 3 = 4 ∧ nonColourableCount 4 = 4 ∧ nonColourableCount 5 = 8 ∧
      nonColourableCount 6 = 12 ∧ nonColourableCount 7 = 24 ∧ nonColourableCount 8 = 44 ∧
      nonColourableCount 9 = 88 ∧ nonColourableCount 10 = 172 ∧ nonColourableCount 11 = 344 := by
  obtain ⟨hj0, hj1, hj2, hj3, hj4, hj5, hj6, hj7, hj8, hj9, _, _⟩ := table_jacobsthalNum
  refine ⟨nonColourableCount_zero, nonColourableCount_one, ?_⟩
  simp only [nonColourableCount_add_two, hj0, hj1, hj2, hj3, hj4, hj5, hj6, hj7, hj8, hj9]
  decide

/-- For every `n ≥ 3`, there are at least `4` non-colourable binary strings of length `n`. -/
theorem four_le_nonColourableCount {n : ℕ} (hn : 3 ≤ n) :
    4 ≤ nonColourableCount n := by
  rw [nonColourableCount_eq_two_mul_jacobsthalNum_add_one (by omega)]
  have hk_pos : 1 ≤ n - 2 := by omega
  have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ (n - 2) := by
    have hpow := pow_le_pow_right₀ (a := (2 : ℤ)) (by norm_num) hk_pos
    simpa using hpow
  have hn1 : (-1 : ℤ) ^ (n - 2) ≤ 1 := by
    rcases Nat.even_or_odd (n - 2) with hev | hodd
    · rw [Even.neg_one_pow hev]
    · rw [Odd.neg_one_pow hodd]; norm_num
  have h3 := three_mul_jacobsthalNum_int (n - 2)
  omega

/-! ### 6. Explicit Parity Formulas, Doubling Law, Asymptotic Limit, and Homogeneous Recurrence -/

private theorem six_mul_nonColourableCount_int {n : ℕ} (hn : 2 ≤ n) :
    6 * (nonColourableCount n : ℤ) = (2 : ℤ) ^ n + 12 - 4 * (-1 : ℤ) ^ n := by
  have hk := nonColourableCount_eq_two_mul_jacobsthalNum_add_one hn
  have hk_int : (nonColourableCount n : ℤ) = 2 * ((jacobsthalNum (n - 2) : ℤ) + 1) := by
    exact_mod_cast hk
  have hj := three_mul_jacobsthalNum_int (n - 2)
  have h2pow : 4 * (2 : ℤ) ^ (n - 2) = (2 : ℤ) ^ n := by
    have hn_eq : n = n - 2 + 2 := (Nat.sub_add_cancel hn).symm
    conv_rhs => rw [hn_eq, pow_add]
    ring
  have hn1pow : (-1 : ℤ) ^ (n - 2) = (-1 : ℤ) ^ n := by
    have hn_eq : n = n - 2 + 2 := (Nat.sub_add_cancel hn).symm
    conv_rhs => rw [hn_eq, pow_add]
    norm_num
  linarith

/-- Exact multiplicative formula `6 * nonColourableCount n = 2 ^ n + 8` for even `n ≥ 2`. -/
theorem six_mul_nonColourableCount_of_even {n : ℕ} (hn : 2 ≤ n) (hev : Even n) :
    6 * nonColourableCount n = 2 ^ n + 8 := by
  have h := six_mul_nonColourableCount_int hn
  rw [Even.neg_one_pow hev] at h
  have h' : (6 * nonColourableCount n : ℤ) = ((2 ^ n + 8 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast h'

/-- Divisibility guard `6 ∣ 2 ^ n + 8` for even `n ≥ 2`. -/
theorem six_dvd_two_pow_add_eight_of_even {n : ℕ} (hn : 2 ≤ n) (hev : Even n) :
    6 ∣ 2 ^ n + 8 :=
  ⟨nonColourableCount n, (six_mul_nonColourableCount_of_even hn hev).symm⟩

/-- Closed-form natural-number division formula `nonColourableCount n = (2 ^ n + 8) / 6` for even
`n ≥ 2`. -/
theorem nonColourableCount_of_even {n : ℕ} (hn : 2 ≤ n) (hev : Even n) :
    nonColourableCount n = (2 ^ n + 8) / 6 := by
  have h := six_mul_nonColourableCount_of_even hn hev
  omega

/-- Rational formula `(nonColourableCount n : ℚ) = (2 ^ n + 8) / 6` for even `n ≥ 2`. -/
theorem nonColourableCount_cast_rat_of_even {n : ℕ} (hn : 2 ≤ n) (hev : Even n) :
    (nonColourableCount n : ℚ) = ((2 : ℚ) ^ n + 8) / 6 := by
  have h : (6 : ℚ) * (nonColourableCount n : ℚ) = (2 : ℚ) ^ n + 8 := by
    exact_mod_cast six_mul_nonColourableCount_of_even hn hev
  linarith

/-- Exact multiplicative formula `6 * nonColourableCount n = 2 ^ n + 16` for odd `n ≥ 2`. -/
theorem six_mul_nonColourableCount_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    6 * nonColourableCount n = 2 ^ n + 16 := by
  have h := six_mul_nonColourableCount_int hn
  rw [Odd.neg_one_pow hodd] at h
  have h' : (6 * nonColourableCount n : ℤ) = ((2 ^ n + 16 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast h'

/-- Divisibility guard `6 ∣ 2 ^ n + 16` for odd `n ≥ 2`. -/
theorem six_dvd_two_pow_add_sixteen_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    6 ∣ 2 ^ n + 16 :=
  ⟨nonColourableCount n, (six_mul_nonColourableCount_of_odd hn hodd).symm⟩

/-- Closed-form natural-number division formula `nonColourableCount n = (2 ^ n + 16) / 6` for odd
`n ≥ 2`. -/
theorem nonColourableCount_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    nonColourableCount n = (2 ^ n + 16) / 6 := by
  have h := six_mul_nonColourableCount_of_odd hn hodd
  omega

/-- Rational formula `(nonColourableCount n : ℚ) = (2 ^ n + 16) / 6` for odd `n ≥ 2`. -/
theorem nonColourableCount_cast_rat_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    (nonColourableCount n : ℚ) = ((2 : ℚ) ^ n + 16) / 6 := by
  have h : (6 : ℚ) * (nonColourableCount n : ℚ) = (2 : ℚ) ^ n + 16 := by
    exact_mod_cast six_mul_nonColourableCount_of_odd hn hodd
  linarith

/-- Doubling identity `nonColourableCount (n + 1) = 2 * nonColourableCount n` for every even
`n : ℕ`. -/
theorem nonColourableCount_succ_of_even {n : ℕ} (hev : Even n) :
    nonColourableCount (n + 1) = 2 * nonColourableCount n := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [nonColourableCount_one, nonColourableCount_zero]
  · have hn2 : 2 ≤ n := by rcases hev with ⟨k, rfl⟩; omega
    have hev_eq := six_mul_nonColourableCount_of_even hn2 hev
    have hodd_eq := six_mul_nonColourableCount_of_odd (n := n + 1) (by omega) hev.add_one
    rw [pow_succ] at hodd_eq
    omega

/-- Asymptotic density of non-colourable binary strings:
`lim_{n → ∞} (nonColourableCount n : ℝ) / 2 ^ n = 1 / 6`. -/
theorem tendsto_nonColourableCount_div_two_pow :
    Filter.Tendsto (fun n : ℕ ↦ (nonColourableCount n : ℝ) / (2 : ℝ) ^ n)
      Filter.atTop (nhds (1 / 6 : ℝ)) := by
  have hhalf : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hnhalf : Filter.Tendsto (fun n : ℕ ↦ (-1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_iff.2 (by norm_num)
  have hcomb :
      Filter.Tendsto
        (fun n : ℕ ↦ (1 / 6 : ℝ) + 2 * (1 / 2 : ℝ) ^ n - (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ n)
        Filter.atTop (nhds ((1 / 6 : ℝ) + 2 * 0 - (2 / 3 : ℝ) * 0)) :=
    (tendsto_const_nhds.add (hhalf.const_mul 2)).sub (hnhalf.const_mul (2 / 3))
  have hlim_eq : ((1 / 6 : ℝ) + 2 * 0 - (2 / 3 : ℝ) * 0) = (1 / 6 : ℝ) := by norm_num
  rw [hlim_eq] at hcomb
  refine hcomb.congr' (Filter.eventually_atTop.2 ⟨2, fun n hn ↦ ?_⟩)
  have h6 : 6 * (nonColourableCount n : ℝ) = (2 : ℝ) ^ n + 12 - 4 * (-1 : ℝ) ^ n := by
    exact_mod_cast six_mul_nonColourableCount_int hn
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h2inv : (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have hpow_half : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    rw [one_div, inv_pow]
  have hnhalf_eq : (-1 / 2 : ℝ) = (-1 : ℝ) / (2 : ℝ) := by ring
  have hpow_nhalf : (-1 / 2 : ℝ) ^ n = (-1 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ := by
    rw [hnhalf_eq, div_pow, div_eq_mul_inv]
  rw [hpow_half, hpow_nhalf]
  calc
    (1 / 6 : ℝ) + 2 * ((2 : ℝ) ^ n)⁻¹ - (2 / 3 : ℝ) * ((-1 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹)
      = (1 / 6 : ℝ) * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹) + 2 * ((2 : ℝ) ^ n)⁻¹ -
          (2 / 3 : ℝ) * ((-1 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹) := by
          rw [h2inv, mul_one]
    _ = ((2 : ℝ) ^ n + 12 - 4 * (-1 : ℝ) ^ n) * ((6 : ℝ)⁻¹ * ((2 : ℝ) ^ n)⁻¹) := by ring
    _ = ((2 : ℝ) ^ n + 12 - 4 * (-1 : ℝ) ^ n) / ((6 : ℝ) * (2 : ℝ) ^ n) := by
          rw [div_eq_mul_inv, mul_inv]
    _ = (6 * (nonColourableCount n : ℝ)) / ((6 : ℝ) * (2 : ℝ) ^ n) := by rw [← h6]
    _ = (nonColourableCount n : ℝ) / (2 : ℝ) ^ n := mul_div_mul_left _ _ (by norm_num)

/-- Homogeneous fourth-order recurrence `K_{n + 4} = 5 * K_{n + 2} - 4 * K_n` over `ℤ` for
`n ≥ 2`. -/
theorem nonColourableCount_add_four_int {n : ℕ} (hn : 2 ≤ n) :
    (nonColourableCount (n + 4) : ℤ) =
      5 * (nonColourableCount (n + 2) : ℤ) - 4 * (nonColourableCount n : ℤ) := by
  have h0 := six_mul_nonColourableCount_int hn
  have h2 := six_mul_nonColourableCount_int (n := n + 2) (by omega)
  have h4 := six_mul_nonColourableCount_int (n := n + 4) (by omega)
  have hp2 : (2 : ℤ) ^ (n + 2) = 4 * (2 : ℤ) ^ n := by rw [pow_add]; ring
  have hp4 : (2 : ℤ) ^ (n + 4) = 16 * (2 : ℤ) ^ n := by rw [pow_add]; ring
  have hn2 : (-1 : ℤ) ^ (n + 2) = (-1 : ℤ) ^ n := by rw [pow_add]; norm_num
  have hn4 : (-1 : ℤ) ^ (n + 4) = (-1 : ℤ) ^ n := by rw [pow_add]; norm_num
  rw [hp2, hn2] at h2
  rw [hp4, hn4] at h4
  linarith

/-- Nonnegativity guard `4 * nonColourableCount n ≤ 5 * nonColourableCount (n + 2)` ensuring that
natural-number subtraction in `nonColourableCount_add_four` does not underflow (`n ≥ 2`). -/
theorem four_mul_nonColourableCount_le_five_mul {n : ℕ} (hn : 2 ≤ n) :
    4 * nonColourableCount n ≤ 5 * nonColourableCount (n + 2) := by
  have h := nonColourableCount_add_four_int hn
  omega

/-- Homogeneous fourth-order recurrence `nonColourableCount (n + 4) =
5 * nonColourableCount (n + 2) - 4 * nonColourableCount n` over `ℕ` for `n ≥ 2`. -/
theorem nonColourableCount_add_four {n : ℕ} (hn : 2 ≤ n) :
    nonColourableCount (n + 4) =
      5 * nonColourableCount (n + 2) - 4 * nonColourableCount n := by
  have h := nonColourableCount_add_four_int hn
  have hle := four_mul_nonColourableCount_le_five_mul hn
  omega

end Papers.arxiv_2411_00562
