module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Prosper Kaggwa, "Perrin
   numbers that are palindromic concatenations of two repdigits", arXiv:2408.10712,
   https://arxiv.org/abs/2408.10712, DOI: https://doi.org/10.5281/zenodo.13886753. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10712.BakerDavenportSteps
public import Papers.arxiv_2408_10712.Defs
public import Papers.arxiv_2408_10712.LowRange
public import Papers.arxiv_2408_10712.MatveevBounds

/-!
# Main Theorem 1.1 of `arXiv:2408.10712`

Combines the Matveev initial bounds (`MatveevBounds`), the iterated Dujella–Pethő /
Baker–Davenport and homogeneous continued-fraction reductions (`BakerDavenportSteps`), and the
low-range verification for $n \le 700$ (`LowRange`) to prove Theorem 1.1: $22 = P_{11}$ is the
unique Perrin number that is a palindromic concatenation of two repdigits.
-/

namespace Papers.arxiv_2408_10712

public section

/-- No Perrin number $P_n$ with $n > 700$ is a palindromic concatenation of two repdigits
(allowing $m = 0$ as well as $m \ge 1$). -/
theorem no_palindromic_concat_gt_700 {n d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l)
    (heq : perrin n = palindromicRepdigitConcat d₁ d₂ l m) (hn : 700 < n) : False := by
  have hM1 : 2 * l + m ≤ 21 * 10 ^ 30 :=
    two_mul_add_le_M1_of_eq hd₁ hd₁9 hd₂9 hl heq hn
  have hl36 : l ≤ 36 :=
    step1_bound_of_M1 hd₁ hd₁9 hd₂9 hl heq hn hM1
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact no_solution_of_digit_length_le_72 hd₁ hd₁9 hd₂9 hl heq hn (by omega)
  · have hsol : IsPerrinSolution n d₁ d₂ l m :=
      isPerrinSolution_iff.mpr ⟨hd₁, hd₁9, hd₂9, hl, hm_pos, heq⟩
    have hn_ub : (n : ℝ) < 2.8e48 := (lemma_nbound hsol hn).2.2
    have hm_ub : (m : ℝ) < 6.8e16 := mbound_of_l_le_36 hsol hn hl36 hn_ub
    have hm_nat : m ≤ 68 * 10 ^ 15 := by
      have hcast : (m : ℝ) < ((68 * 10 ^ 15 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.le_of_lt (Nat.cast_lt.mp hcast)
    have hM2 : 2 * l + m ≤ 7 * 10 ^ 16 := by omega
    have hl22 : l ≤ 22 := step1_bound_of_M2 hd₁ hd₁9 hd₂9 hl heq hn hM2
    have hm25 : m ≤ 25 := step2_bound_of_M2 hsol hn hl22 hM2
    exact no_solution_of_digit_length_le_72 hd₁ hd₁9 hd₂9 hl heq hn (by omega)

/-- **Theorem 1.1 (index characterization)**: A Perrin number $P_n$ is a palindromic concatenation
of two repdigits if and only if $n = 11$ (yielding $P_{11} = 22$). -/
theorem perrin_palindromic_concat_iff (n : ℕ) :
    IsPalindromicConcatTwoRepdigits (perrin n) ↔ n = 11 := by
  by_cases hn : n ≤ 700
  · exact perrin_low_range_iff hn
  · constructor
    · intro hpal
      rcases isPalindromicConcatTwoRepdigits_iff.mp hpal with
        ⟨d₁, d₂, l, m, hd₁, hd₁9, hd₂9, hl, heq⟩
      exact (no_palindromic_concat_gt_700 hd₁ hd₁9 hd₂9 hl heq (by omega)).elim
    · intro h11
      omega

/-- **Theorem 1.1 (value characterization)**: $22$ is the only Perrin number that is a palindromic
concatenation of two repdigits. -/
theorem theorem_1_1 (N : ℕ) :
    ((∃ n : ℕ, perrin n = N) ∧ IsPalindromicConcatTwoRepdigits N) ↔ N = 22 := by
  constructor
  · rintro ⟨⟨n, rfl⟩, hpal⟩
    have h11 : n = 11 := (perrin_palindromic_concat_iff n).mp hpal
    subst h11
    exact perrin_eleven
  · rintro rfl
    refine ⟨⟨11, perrin_eleven⟩, ?_⟩
    rw [← perrin_eleven]
    exact (perrin_palindromic_concat_iff 11).mpr rfl

/-- **Theorem 1.1 (literal two-block concatenation characterization)**: A Perrin number $P_n$ is
a literal palindromic concatenation of two nonempty base-10 repdigits if and only if $n = 11$. -/
theorem perrin_two_block_palindromic_concat_iff (n : ℕ) :
    IsPalindromicTwoBlockConcat (perrin n) ↔ n = 11 := by
  constructor
  · intro h
    exact (perrin_palindromic_concat_iff n).mp h.to_isPalindromicConcatTwoRepdigits
  · rintro rfl
    rw [isPalindromicTwoBlockConcat_iff, perrin_eleven]
    refine ⟨2, 2, 1, 1, by decide, by decide, by decide, le_rfl, le_rfl, ?_, ?_⟩
    · decide
    · decide

/-- **Theorem 1.1 (value form for literal two-block concatenations)**: $22$ is the unique Perrin
number that is a literal palindromic concatenation of two nonempty base-10 repdigits. -/
theorem theorem_1_1_two_block (N : ℕ) :
    ((∃ n : ℕ, perrin n = N) ∧ IsPalindromicTwoBlockConcat N) ↔ N = 22 := by
  constructor
  · rintro ⟨⟨n, rfl⟩, hpal⟩
    have h11 : n = 11 := (perrin_two_block_palindromic_concat_iff n).mp hpal
    subst h11
    exact perrin_eleven
  · rintro rfl
    refine ⟨⟨11, perrin_eleven⟩, ?_⟩
    rw [← perrin_eleven]
    exact (perrin_two_block_palindromic_concat_iff 11).mpr rfl

/-- **Strict three-block equation (1.1) ($\ell \ge 1, m \ge 1$)**: There are no solutions
$(n, d_1, d_2, \ell, m)$ to (1.1) with both block lengths $\ell \ge 1$ and $m \ge 1$ (the unique
solution $P_{11} = 22$ corresponds to $\ell = 1, m = 0, d_1 = 2$). -/
theorem no_perrin_strict_three_block_solution (n d₁ d₂ l m : ℕ) :
    ¬ IsPerrinSolution n d₁ d₂ l m := by
  intro hsol
  by_cases hn : n ≤ 700
  · exact no_perrin_solution_le_700 hn hsol
  · rcases isPerrinSolution_iff.mp hsol with ⟨hd₁, hd₁9, hd₂9, hl, _, heq⟩
    exact no_palindromic_concat_gt_700 hd₁ hd₁9 hd₂9 hl heq (by omega)

/-- Concrete non-vacuity witness: $P_{11} = 22$ satisfies both `IsPalindromicConcatTwoRepdigits`
and `IsPalindromicTwoBlockConcat`, proved directly under standard Lean axioms. -/
theorem theorem_1_1_witness :
    perrin 11 = 22 ∧ IsPalindromicConcatTwoRepdigits 22 ∧ IsPalindromicTwoBlockConcat 22 := by
  refine ⟨perrin_eleven, ?_, ?_⟩
  · exact isPalindromicConcatTwoRepdigits_iff.mpr
      ⟨2, 0, 1, 0, by decide, by decide, by decide, le_rfl,
        (palindromicRepdigitConcat_two_one_zero 0).symm⟩
  · exact isPalindromicTwoBlockConcat_iff.mpr
      ⟨2, 2, 1, 1, by decide, by decide, by decide, le_rfl, le_rfl, by decide, by decide⟩

end

end Papers.arxiv_2408_10712
