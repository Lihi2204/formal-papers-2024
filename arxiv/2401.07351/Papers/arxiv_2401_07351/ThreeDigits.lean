module

/- Source paper attribution (adapted work):
   Adapted from: Donald L. Kreher and Douglas R. Stinson,
   "On min-base palindromic representations of powers of 2", arXiv:2401.07351 (2024-01-14),
   https://arxiv.org/abs/2401.07351. Copyright (c) 2024 Donald L. Kreher and Douglas R. Stinson,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/
public import PaperLib.NumberTheory.Diophantine.PalindromicDigits.BinomialForm
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Even-Length Divisibility and Three-Digit Palindromic Representations of Powers of 2

Lean 4 formalization of Section 2 (first part: Lemmas 2.1--2.2, Corollary 2.3, Theorems 2.4--2.6,
Example 2.7, and Table 2) of Donald L. Kreher and Douglas R. Stinson,
*On min-base palindromic representations of powers of 2* (`arXiv:2401.07351`), strictly under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_07351.lemma_bin_of_two_digits_le`,
  `Papers.arxiv_2401_07351.lemma_bin_counterexample`: repaired base-$2^x - 1$ restriction for
  binomial-form representations of $2^n$ with at least two digits, and a one-digit counterexample
  $2^1 = (2)_4$.
- `Papers.arxiv_2401_07351.lemma_marco`: divisibility $b + 1 \mid N$ for even-length base-$b$
  palindromes.
- `Papers.arxiv_2401_07351.corollary_leonard_two`: base-$2^x - 1$ restriction for even-length
  palindromic representations of $2^n$.
- `Papers.arxiv_2401_07351.theorem_three_digit_palindrome`,
  `Papers.arxiv_2401_07351.theorem_three_digit_palindrome_real`: exact characterization of 3-digit
  base-$b$ palindromic representations of $2^n$ (in `ℚ` and `ℝ`).
- `Papers.arxiv_2401_07351.theorem_three_digit_binomial_form`: exact classification of 3-digit
  binomial-form representations $(2^i)(1, 2, 1)_{2^{(n-i)/2}-1}$ of $2^n$.
- `Papers.arxiv_2401_07351.theorem_one_c_one_non_binomial`: characterization of non-binomial 3-digit
  palindromic representations $2^n = (1, c, 1)_b$.
- `Papers.arxiv_2401_07351.example_fifteen_base_151`,
  `Papers.arxiv_2401_07351.example_fifteen_erratum_witness`: worked Example 2.7
  $2^{15} = (1, 66, 1)_{151}$ and witness that $2^{15-1} \ne 7 \times 31 \times 151$.
- `Papers.arxiv_2401_07351.tableK2Entries`, `Papers.arxiv_2401_07351.tableK2Entries_def`,
  `Papers.arxiv_2401_07351.tableK2_entries_valid`, `Papers.arxiv_2401_07351.tableK2_exhaustive`:
  complete enumeration and verified exhaustiveness of all 3-digit non-binomial palindromic
  representations of $2^n$ for $n \le 20$.

## Source correspondence

- `main.tex` (Section 2, lines 276--458):
  - Lemma 2.1 (`\label{bin.lem}`, lines 278--291):
    `Papers.arxiv_2401_07351.lemma_bin_of_two_digits_le`,
    `Papers.arxiv_2401_07351.lemma_bin_counterexample`.
  - Lemma 2.2 (`\label{Marco}`, lines 293--308): `Papers.arxiv_2401_07351.lemma_marco`.
  - Corollary 2.3 (`\label{Leonard-2}`, lines 310--318):
    `Papers.arxiv_2401_07351.corollary_leonard_two`.
  - Theorem 2.4 (`\label{k=2}`, lines 327--360, equations `(2)`--`(3)`):
    `Papers.arxiv_2401_07351.theorem_three_digit_palindrome`,
    `Papers.arxiv_2401_07351.theorem_three_digit_palindrome_real`.
  - Theorem 2.5 (`\label{k=2 BNF}`, lines 362--384):
    `Papers.arxiv_2401_07351.theorem_three_digit_binomial_form`.
  - Theorem 2.6 (`\label{c=1.thm}`, lines 393--415):
    `Papers.arxiv_2401_07351.theorem_one_c_one_non_binomial`.
  - Example 2.7 (lines 417--420): `Papers.arxiv_2401_07351.example_fifteen_base_151`,
    `Papers.arxiv_2401_07351.example_fifteen_erratum_witness`.
  - Table 2 (`\label{k=2tab}`, lines 426--457):
    `Papers.arxiv_2401_07351.tableK2Entries`, `Papers.arxiv_2401_07351.tableK2Entries_def`,
    `Papers.arxiv_2401_07351.tableK2_entries_valid`, `Papers.arxiv_2401_07351.tableK2_exhaustive`.

## Formalization notes

- In `main.tex`, Section 2, Lemma 2.1 (`\label{bin.lem}`,
  lines 278--291) omits the hypothesis that the binomial-form representation has at least two
  digits ($k \ge 1$). In the one-digit case $k = 0$, $2^n = \alpha (b + 1)^0 = (\alpha)_b$ holds
  for every base $b > 2^n$, such as $b = 4, n = 1$ where $2^1 = (2)_4 = 2 \cdot \binom{0}{0}_4$
  and $b \ne 2^x - 1$ (`Papers.arxiv_2401_07351.lemma_bin_counterexample`). Adding
  `2 ≤ (Nat.digits b (2 ^ n)).length` repairs the conclusion (`2 ≤ x ≤ n` and `b = 2 ^ x - 1`)
  in `Papers.arxiv_2401_07351.lemma_bin_of_two_digits_le`.
- In `main.tex`, Section 2, Example 2.7 (`lines 417–420`), line `418`
  prints `$2^{15-1} = 7 \times 31 \times 151$` (`2 ^ (15 - 1) = 16384 ≠ 32767`, witnessed by
  `Papers.arxiv_2401_07351.example_fifteen_erratum_witness`) in place of
  `$2^{15} - 1 = 7 \times 31 \times 151$` (`Papers.arxiv_2401_07351.example_fifteen_base_151`).
-/

@[expose] public section

namespace Papers.arxiv_2401_07351

/-! ### Even-Length Divisibility and Binomial-Form Base Restrictions -/

/-- Any binomial-form representation of `2 ^ n` in base `b` having at least two digits satisfies
`b = 2 ^ x - 1` for some `2 ≤ x ≤ n`, with digits scaled by `2 ^ r` for some `r`. -/
theorem lemma_bin_of_two_digits_le {b n : ℕ}
    (h : PaperLib.Nat.IsBinomialFormInBase b (2 ^ n))
    (hlen : 2 ≤ (Nat.digits b (2 ^ n)).length) :
    ∃ x, 2 ≤ x ∧ x ≤ n ∧ b = 2 ^ x - 1 ∧
      ∃ r, Nat.digits b (2 ^ n) =
        (PaperLib.Nat.binomialDigits ((Nat.digits b (2 ^ n)).length - 1)).map (2 ^ r * ·) :=
  PaperLib.Nat.exists_base_eq_two_pow_sub_one_of_isBinomialFormInBase h hlen

/-- Counterexample showing the two-digit hypothesis in `lemma_bin_of_two_digits_le` is necessary:
`2 ^ 1 = (2)_4` is a one-digit binomial-form representation (`α = 2, k = 0`), while `4 ≠ 2 ^ x - 1`
for every `x`. -/
theorem lemma_bin_counterexample :
    ∃ b n : ℕ, 1 < b ∧ 0 < n ∧ PaperLib.Nat.IsBinomialFormInBase b (2 ^ n) ∧
      ¬ ∃ x : ℕ, b = 2 ^ x - 1 := by
  refine ⟨4, 1, by decide, one_pos, ?_, ?_⟩
  · exact (PaperLib.Nat.isBinomialFormInBase_of_mul_choose_lt
      (b := 4) (α := 2) (k := 0) (N := 2 ^ 1)
      (by decide) (by decide) (by decide)).1
  · rintro ⟨x, hx⟩
    rcases Nat.lt_or_ge x 3 with hx3 | hx3
    · interval_cases x <;> contradiction
    · have hpow : 8 ≤ 2 ^ x := (by decide : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right two_pos hx3
      omega

/-- Every number `N` with an even-length palindromic representation in base `b` is divisible by
`b + 1`. -/
theorem lemma_marco {b N : ℕ}
    (hpal : PaperLib.Nat.IsPalindromicInBase b N) (hlen : Even (Nat.digits b N).length) :
    b + 1 ∣ N :=
  PaperLib.Nat.add_one_dvd_of_isPalindromicInBase_even hpal hlen

/-- Every even-length palindromic representation of `2 ^ n` in base `b` has `b = 2 ^ x - 1` for
some `1 ≤ x ≤ n`. -/
theorem corollary_leonard_two {b n : ℕ}
    (hpal : PaperLib.Nat.IsPalindromicInBase b (2 ^ n))
    (hlen : Even (Nat.digits b (2 ^ n)).length) :
    ∃ x, 1 ≤ x ∧ x ≤ n ∧ b = 2 ^ x - 1 :=
  PaperLib.Nat.exists_base_eq_prime_pow_sub_one_of_even_digits Nat.prime_two hpal hlen

/-! ### Three-Digit Palindromes and Binomial Forms -/

private lemma three_digit_palindrome_nat_iff {b n : ℕ} (hb : 1 < b) :
    PaperLib.Nat.IsPalindromicOfDigitsLen b 3 (2 ^ n) ↔
      b ^ 2 + 1 ≤ 2 ^ n ∧ 2 ^ n ≤ b ^ 3 - 1 ∧ 2 ^ n % b ≠ 0 ∧
        (2 ^ n % b) * b ≤ 2 ^ n / b ∧ 2 ^ n / b - (2 ^ n % b) * b < b := by
  constructor
  · intro hpal
    obtain ⟨_, c, d, hc_pos, hcb, hdb, hpow⟩ := PaperLib.Nat.three_digit_palindrome_iff.mp hpal
    have hlo : b ^ 2 + 1 ≤ 2 ^ n := by nlinarith
    have hhi_aux : 2 ^ n + 1 ≤ b ^ 3 := by nlinarith
    have hhi : 2 ^ n ≤ b ^ 3 - 1 := by omega
    have hdecomp : 2 ^ n = c + b * (d + c * b) := by rw [hpow]; ring
    have hb_pos : 0 < b := by omega
    have hmod : 2 ^ n % b = c := by
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcb]
    have hdiv : 2 ^ n / b = d + c * b := by
      rw [hdecomp, Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt hcb, zero_add]
    refine ⟨hlo, hhi, ?_, ?_, ?_⟩
    · rw [hmod]
      exact hc_pos.ne'
    · rw [hmod, hdiv]
      exact Nat.le_add_left (c * b) d
    · rw [hmod, hdiv, Nat.add_sub_cancel]
      exact hdb
  · rintro ⟨_, _, hc0, hle, hlt⟩
    refine PaperLib.Nat.three_digit_palindrome_iff.mpr
      ⟨hb, 2 ^ n % b, 2 ^ n / b - (2 ^ n % b) * b, Nat.pos_of_ne_zero hc0,
        Nat.mod_lt _ (by omega), hlt, ?_⟩
    have hmul : (2 ^ n / b - (2 ^ n % b) * b) * b + (2 ^ n % b) * b ^ 2 = (2 ^ n / b) * b := by
      calc
        (2 ^ n / b - (2 ^ n % b) * b) * b + (2 ^ n % b) * b ^ 2
            = (2 ^ n / b - (2 ^ n % b) * b + (2 ^ n % b) * b) * b := by ring
        _ = (2 ^ n / b) * b := by rw [Nat.sub_add_cancel hle]
    have hdiv_mod := Nat.mod_add_div (2 ^ n) b
    linarith

private lemma div_bounds_iff_field {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {b c q : ℕ} (hb : 1 < b) :
    (c * b ≤ q ∧ q - c * b < b) ↔
      ((1 / (b : K)) * (q : K) - ((b : K) - 1) / (b : K) ≤ (c : K) ∧
        (c : K) ≤ (1 / (b : K)) * (q : K)) := by
  have hb_pos : (0 : K) < (b : K) := Nat.cast_pos.mpr (by omega)
  have hupper : (c : K) ≤ (1 / (b : K)) * (q : K) ↔ c * b ≤ q := by
    rw [one_div_mul_eq_div, le_div_iff₀ hb_pos, ← Nat.cast_mul, Nat.cast_le]
  have hlower :
      (1 / (b : K)) * (q : K) - ((b : K) - 1) / (b : K) ≤ (c : K) ↔ q ≤ c * b + (b - 1) := by
    rw [one_div_mul_eq_div, ← sub_div, div_le_iff₀ hb_pos, sub_le_iff_le_add]
    have hsub : ((b - 1 : ℕ) : K) = (b : K) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hsub, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_le]
  have hnat : (c * b ≤ q ∧ q - c * b < b) ↔ (q ≤ c * b + (b - 1) ∧ c * b ≤ q) := by omega
  rw [hnat, hlower, hupper]

/-- Exact characterization of 3-digit base-`b` palindromic representations of `2 ^ n` via rational
inequalities on `2 ^ n / b` and `2 ^ n % b`. -/
theorem theorem_three_digit_palindrome {b n : ℕ} (hb : 1 < b) :
    PaperLib.Nat.IsPalindromicOfDigitsLen b 3 (2 ^ n) ↔
      b ^ 2 + 1 ≤ 2 ^ n ∧ 2 ^ n ≤ b ^ 3 - 1 ∧ 2 ^ n % b ≠ 0 ∧
        (1 / (b : ℚ)) * ((2 ^ n / b : ℕ) : ℚ) - ((b : ℚ) - 1) / (b : ℚ) ≤
          ((2 ^ n % b : ℕ) : ℚ) ∧
        ((2 ^ n % b : ℕ) : ℚ) ≤ (1 / (b : ℚ)) * ((2 ^ n / b : ℕ) : ℚ) := by
  rw [three_digit_palindrome_nat_iff hb]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact div_bounds_iff_field (K := ℚ) hb

/-- Real-valued variant of `theorem_three_digit_palindrome` characterizing 3-digit base-`b`
palindromic representations of `2 ^ n` over `ℝ`. -/
theorem theorem_three_digit_palindrome_real {b n : ℕ} (hb : 1 < b) :
    PaperLib.Nat.IsPalindromicOfDigitsLen b 3 (2 ^ n) ↔
      b ^ 2 + 1 ≤ 2 ^ n ∧ 2 ^ n ≤ b ^ 3 - 1 ∧ 2 ^ n % b ≠ 0 ∧
        (1 / (b : ℝ)) * ((2 ^ n / b : ℕ) : ℝ) - ((b : ℝ) - 1) / (b : ℝ) ≤
          ((2 ^ n % b : ℕ) : ℝ) ∧
        ((2 ^ n % b : ℕ) : ℝ) ≤ (1 / (b : ℝ)) * ((2 ^ n / b : ℕ) : ℝ) := by
  rw [three_digit_palindrome_nat_iff hb]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact div_bounds_iff_field (K := ℝ) hb

/-- Classification of 3-digit binomial-form representations of `2 ^ n`: they are precisely
`(2 ^ i)(1, 2, 1)_b` with `b = 2 ^ ((n - i) / 2) - 1`, `3 * i + 2 < n`, and `i % 2 = n % 2`. -/
theorem theorem_three_digit_binomial_form {b n : ℕ} :
    (PaperLib.Nat.IsBinomialFormInBase b (2 ^ n) ∧ (Nat.digits b (2 ^ n)).length = 3) ↔
      ∃ i, 3 * i + 2 < n ∧ i % 2 = n % 2 ∧ b = 2 ^ ((n - i) / 2) - 1 ∧
        Nat.digits b (2 ^ n) = [2 ^ i, 2 ^ (i + 1), 2 ^ i] := by
  have hbin2 : PaperLib.Nat.binomialDigits 2 = [1, 2, 1] := by
    rw [PaperLib.Nat.binomialDigits_def]
    decide
  constructor
  · rintro ⟨hbin, hlen⟩
    obtain ⟨x, hx2, _, rfl, i, hdig⟩ := lemma_bin_of_two_digits_le hbin (by omega)
    rw [hlen, hbin2] at hdig
    have hdig' : Nat.digits (2 ^ x - 1) (2 ^ n) = [2 ^ i, 2 ^ (i + 1), 2 ^ i] := by
      simpa [pow_succ, mul_one] using hdig
    have hmid_lt : 2 ^ (i + 1) < 2 ^ x - 1 :=
      Nat.digits_lt_base hbin.one_lt_base (by rw [hdig']; simp)
    have hpow_lt : 2 ^ (i + 1) < 2 ^ x := lt_of_lt_of_le hmid_lt (Nat.sub_le _ 1)
    have hi1_lt_x : i + 1 < x := (Nat.pow_lt_pow_iff_right one_lt_two).mp hpow_lt
    have h1x : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 two_pos
    have hpow_eq : 2 ^ n = 2 ^ (i + 2 * x) := by
      calc
        2 ^ n = Nat.ofDigits (2 ^ x - 1) (Nat.digits (2 ^ x - 1) (2 ^ n)) :=
          (Nat.ofDigits_digits _ _).symm
        _ = Nat.ofDigits (2 ^ x - 1) [2 ^ i, 2 ^ (i + 1), 2 ^ i] := by rw [hdig']
        _ = 2 ^ i * (1 + (2 ^ x - 1)) ^ 2 := by
          simp [Nat.ofDigits_cons, pow_succ]
          ring
        _ = 2 ^ i * (2 ^ x) ^ 2 := by rw [Nat.add_sub_cancel' h1x]
        _ = 2 ^ (i + 2 * x) := by rw [← pow_mul, mul_comm x 2, ← pow_add]
    have hn_eq : n = i + 2 * x := Nat.pow_right_injective le_rfl hpow_eq
    have hdiv_eq : (n - i) / 2 = x := by omega
    refine ⟨i, by omega, by omega, by rw [hdiv_eq], hdig'⟩
  · rintro ⟨i, hi_bound, hmod, rfl, hdig⟩
    have hx2 : 2 ≤ (n - i) / 2 := by omega
    have h4pow : 4 ≤ 2 ^ ((n - i) / 2) :=
      (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right two_pos hx2
    have hb1 : 1 < 2 ^ ((n - i) / 2) - 1 := by omega
    have hbin : PaperLib.Nat.IsBinomialFormInBase (2 ^ ((n - i) / 2) - 1) (2 ^ n) := by
      refine PaperLib.Nat.isBinomialFormInBase_iff.mpr
        ⟨hb1, pow_pos two_pos n, 2 ^ i, 2, pow_pos two_pos i, ?_⟩
      rw [hdig, hbin2]
      simp [pow_succ]
    exact ⟨hbin, by rw [hdig]; rfl⟩

/-! ### Non-Binomial `[1, c, 1]_b` Representations and Worked Example -/

private lemma digits_eq_one_c_one_iff {b n : ℕ} (hb : 1 < b) :
    (∃ c, c < b ∧ Nat.digits b (2 ^ n) = [1, c, 1]) ↔
      ∃ k, 2 ^ n - 1 = k * b ∧ b ≤ k ∧ k ≤ 2 * b - 1 := by
  constructor
  · rintro ⟨c, hcb, hdig⟩
    have hpow : 2 ^ n = Nat.ofDigits b [1, c, 1] := by rw [← hdig, Nat.ofDigits_digits]
    have hpow' : 2 ^ n = 1 + (c + b) * b := by
      calc
        2 ^ n = Nat.ofDigits b [1, c, 1] := hpow
        _ = 1 + (c + b) * b := by simp [Nat.ofDigits_cons]; ring
    exact ⟨c + b, by omega, by omega, by omega⟩
  · rintro ⟨k, hk, hbk, hkb⟩
    have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 two_pos
    have hof : Nat.ofDigits b [1, k - b, 1] = 2 ^ n := by
      have hmul : 1 + b * (k - b + b * 1) = 1 + k * b := by
        rw [mul_one, Nat.sub_add_cancel hbk, mul_comm b k]
      simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero]
      rw [hmul]
      omega
    have hdig : Nat.digits b (2 ^ n) = [1, k - b, 1] := by
      rw [← hof]
      refine Nat.digits_ofDigits b hb [1, k - b, 1] ?_ (fun _ ↦ by simp)
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> omega
    exact ⟨k - b, by omega, hdig⟩

/-- Characterization of non-binomial 3-digit palindromic representations of the form
`2 ^ n = (1, c, 1)_b`. -/
theorem theorem_one_c_one_non_binomial {b n : ℕ} (hb : 1 < b) :
    (∃ c, c < b ∧ Nat.digits b (2 ^ n) = [1, c, 1] ∧
        ¬ PaperLib.Nat.IsBinomialFormInBase b (2 ^ n)) ↔
      (∃ k, 2 ^ n - 1 = k * b ∧ b ≤ k ∧ k ≤ 2 * b - 1) ∧
        ¬ (Even n ∧ b = 2 ^ (n / 2) - 1) := by
  constructor
  · rintro ⟨c, hcb, hdig, hnon⟩
    refine ⟨(digits_eq_one_c_one_iff hb).mp ⟨c, hcb, hdig⟩, ?_⟩
    rintro ⟨⟨m, rfl⟩, rfl⟩
    have hdiv2 : (m + m) / 2 = m := by omega
    rw [hdiv2] at hb hdig hnon
    have hpow_half : 3 ≤ 2 ^ m := by omega
    have hm2 : 2 ≤ m := by
      by_contra! hlt
      have hle1 : m ≤ 1 := by omega
      have hle2 : 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos hle1
      omega
    have hpow_of_dig : 2 ^ (m + m) = 1 + c * (2 ^ m - 1) + (2 ^ m - 1) ^ 2 := by
      calc
        2 ^ (m + m) = Nat.ofDigits (2 ^ m - 1) (Nat.digits (2 ^ m - 1) (2 ^ (m + m))) :=
          (Nat.ofDigits_digits _ _).symm
        _ = Nat.ofDigits (2 ^ m - 1) [1, c, 1] := by rw [hdig]
        _ = 1 + c * (2 ^ m - 1) + (2 ^ m - 1) ^ 2 := by
          simp [Nat.ofDigits_cons]; ring
    have hpow_binom : 2 ^ (m + m) = 1 + 2 * (2 ^ m - 1) + (2 ^ m - 1) ^ 2 := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 two_pos
      calc
        2 ^ (m + m) = (2 ^ m) ^ 2 := by rw [← two_mul, mul_comm, pow_mul]
        _ = (1 + (2 ^ m - 1)) ^ 2 := by rw [Nat.add_sub_cancel' h1]
        _ = 1 + 2 * (2 ^ m - 1) + (2 ^ m - 1) ^ 2 := by ring
    have hmul_c : c * (2 ^ m - 1) = 2 * (2 ^ m - 1) := by omega
    have hc2 : c = 2 := Nat.eq_of_mul_eq_mul_right (by omega) hmul_c
    have hdig0 : Nat.digits (2 ^ m - 1) (2 ^ (m + m)) = [2 ^ 0, 2 ^ (0 + 1), 2 ^ 0] := by
      rw [hdig, hc2]
      rfl
    have hsub0 : (m + m - 0) / 2 = m := by omega
    have hmod0 : 0 % 2 = (m + m) % 2 := by omega
    have hbin : PaperLib.Nat.IsBinomialFormInBase (2 ^ m - 1) (2 ^ (m + m)) :=
      (theorem_three_digit_binomial_form.mpr
        ⟨0, by omega, hmod0, by rw [hsub0], hdig0⟩).1
    exact hnon hbin
  · rintro ⟨hk_ex, hnot⟩
    obtain ⟨c, hcb, hdig⟩ := (digits_eq_one_c_one_iff hb).mpr hk_ex
    refine ⟨c, hcb, hdig, ?_⟩
    intro hbin
    have hlen : (Nat.digits b (2 ^ n)).length = 3 := by rw [hdig]; rfl
    obtain ⟨i, _, hmod, hbeq, hdig_bin⟩ := theorem_three_digit_binomial_form.mp ⟨hbin, hlen⟩
    rw [hdig] at hdig_bin
    have hi_pow : 2 ^ i = 1 := ((List.cons.inj hdig_bin).1).symm
    have hi0 : i = 0 := (Nat.pow_eq_one (a := 2) (n := i)).mp hi_pow |>.resolve_left (by decide)
    subst hi0
    have heven : Even n := Nat.even_iff.mpr (by omega)
    exact hnot ⟨heven, by simpa using hbeq⟩

/-- Concrete example of a non-binomial 3-digit palindrome: `2 ^ 15 - 1 = 217 * 151` gives
`2 ^ 15 = (1, 66, 1)_{151}`. -/
theorem example_fifteen_base_151 :
    2 ^ 15 - 1 = 217 * 151 ∧ Nat.digits 151 (2 ^ 15) = [1, 66, 1] ∧
      ¬ PaperLib.Nat.IsBinomialFormInBase 151 (2 ^ 15) := by
  have hdig : Nat.digits 151 (2 ^ 15) = [1, 66, 1] := by
    rw [← (by decide : Nat.ofDigits 151 [1, 66, 1] = 2 ^ 15)]
    exact Nat.digits_ofDigits 151 (by decide) [1, 66, 1] (by decide) (by decide)
  have hnon : ¬ PaperLib.Nat.IsBinomialFormInBase 151 (2 ^ 15) := by
    have hr := (theorem_one_c_one_non_binomial (b := 151) (n := 15) (by decide)).mpr
      ⟨⟨217, by decide, by decide, by decide⟩, fun ⟨he, _⟩ ↦ absurd he (by decide)⟩
    obtain ⟨_, _, _, hnon'⟩ := hr
    exact hnon'
  exact ⟨by decide, hdig, hnon⟩

/-- Witness showing that `2 ^ (15 - 1) = 16384` is not equal to `7 * 31 * 151 = 32767`
(whereas `2 ^ 15 - 1 = 7 * 31 * 151`). -/
theorem example_fifteen_erratum_witness : 2 ^ (15 - 1) ≠ 7 * 31 * 151 := by decide

/-! ### Complete Table of Non-Binomial Three-Digit Representations for `n ≤ 20` -/

/-- All 14 quadruples `(n, b, c, d)` with `n ≤ 20` for which `2 ^ n = (c, d, c)_b` is a
non-binomial 3-digit palindrome. -/
def tableK2Entries : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (12, 19, 11, 6), (13, 27, 11, 6), (14, 27, 22, 12), (14, 60, 4, 33),
    (15, 37, 23, 34), (15, 151, 1, 66), (16, 151, 2, 132), (17, 142, 6, 71),
    (18, 399, 1, 258), (19, 269, 7, 66), (19, 438, 2, 321), (20, 269, 14, 132),
    (20, 775, 1, 578), (20, 825, 1, 446) ]

/-- Definitional equality for `tableK2Entries`. -/
theorem tableK2Entries_def :
    tableK2Entries =
      [ (12, 19, 11, 6), (13, 27, 11, 6), (14, 27, 22, 12), (14, 60, 4, 33),
        (15, 37, 23, 34), (15, 151, 1, 66), (16, 151, 2, 132), (17, 142, 6, 71),
        (18, 399, 1, 258), (19, 269, 7, 66), (19, 438, 2, 321), (20, 269, 14, 132),
        (20, 775, 1, 578), (20, 825, 1, 446) ] :=
  rfl

private def hasBinIdxAux (n b c d : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    (3 * k + 2 < n && k % 2 == n % 2 && b == 2 ^ ((n - k) / 2) - 1 &&
      c == 2 ^ k && d == 2 ^ (k + 1)) || hasBinIdxAux n b c d k

private def is3DigitBinomialBool (n b c d : ℕ) : Bool :=
  hasBinIdxAux n b c d n

private lemma hasBinIdxAux_eq_true_iff (n b c d m : ℕ) :
    hasBinIdxAux n b c d m = true ↔
      ∃ i < m, 3 * i + 2 < n ∧ i % 2 = n % 2 ∧ b = 2 ^ ((n - i) / 2) - 1 ∧
        c = 2 ^ i ∧ d = 2 ^ (i + 1) := by
  induction m with
  | zero => simp [hasBinIdxAux]
  | succ k ih =>
    simp only [hasBinIdxAux, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, ih]
    constructor
    · rintro (⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ | ⟨i, hik, hi⟩)
      · exact ⟨k, Nat.lt_succ_self k, h1, h2, h3, h4, h5⟩
      · exact ⟨i, Nat.lt_succ_of_lt hik, hi⟩
    · rintro ⟨i, hik, h1, h2, h3, h4, h5⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
      · exact Or.inr ⟨i, hlt, h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

private lemma is3DigitBinomialBool_iff {n b c d : ℕ}
    (hdig : Nat.digits b (2 ^ n) = [c, d, c]) :
    is3DigitBinomialBool n b c d = true ↔ PaperLib.Nat.IsBinomialFormInBase b (2 ^ n) := by
  rw [is3DigitBinomialBool, hasBinIdxAux_eq_true_iff]
  have hlen : (Nat.digits b (2 ^ n)).length = 3 := by rw [hdig]; rfl
  constructor
  · rintro ⟨i, -, h1, h2, h3, rfl, rfl⟩
    exact (theorem_three_digit_binomial_form.mpr ⟨i, h1, h2, h3, hdig⟩).1
  · intro hbin
    obtain ⟨i, h1, h2, h3, hdig'⟩ := theorem_three_digit_binomial_form.mp ⟨hbin, hlen⟩
    rw [hdig] at hdig'
    obtain ⟨hc, hd⟩ := List.cons.inj hdig'
    obtain ⟨hd', -⟩ := List.cons.inj hd
    exact ⟨i, by omega, h1, h2, h3, hc, hd'⟩

private def checkValidEntry (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n, b, c, d) := e
  n ≤ 20 && 1 < b && 0 < c && c < b && d < b &&
    c + d * b + c * b ^ 2 == 2 ^ n && !is3DigitBinomialBool n b c d

/-- Every quadruple `(n, b, c, d) ∈ tableK2Entries` satisfies `n ≤ 20`, `1 < b`, is a 3-digit
base-`b` palindrome `2 ^ n = (c, d, c)_b`, and does not have binomial form in base `b`. -/
theorem tableK2_entries_valid {n b c d : ℕ} (h : (n, b, c, d) ∈ tableK2Entries) :
    n ≤ 20 ∧ 1 < b ∧ PaperLib.Nat.IsPalindromicOfDigitsLen b 3 (2 ^ n) ∧
      ¬ PaperLib.Nat.IsBinomialFormInBase b (2 ^ n) ∧ Nat.digits b (2 ^ n) = [c, d, c] := by
  have hall : tableK2Entries.all checkValidEntry = true := by decide
  have hchk : checkValidEntry (n, b, c, d) = true := List.all_eq_true.mp hall _ h
  simp only [checkValidEntry, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hn, hb⟩, hc0⟩, hcb⟩, hdb⟩, hpow⟩, hnb⟩
  have hpal : PaperLib.Nat.IsPalindromicOfDigitsLen b 3 (2 ^ n) :=
    PaperLib.Nat.three_digit_palindrome_iff.mpr ⟨hb, c, d, hc0, hcb, hdb, hpow.symm⟩
  have hof : Nat.ofDigits b [c, d, c] = 2 ^ n := by
    calc
      Nat.ofDigits b [c, d, c] = c + d * b + c * b ^ 2 := by simp [Nat.ofDigits_cons]; ring
      _ = 2 ^ n := hpow
  have hdig : Nat.digits b (2 ^ n) = [c, d, c] := by
    rw [← hof]
    refine Nat.digits_ofDigits b hb [c, d, c] ?_ (fun _ ↦ by simpa using hc0.ne')
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hnot_bin : ¬ PaperLib.Nat.IsBinomialFormInBase b (2 ^ n) := by
    intro hbin
    have ht : is3DigitBinomialBool n b c d = true := (is3DigitBinomialBool_iff hdig).mpr hbin
    rw [hnb] at ht
    contradiction
  exact ⟨hn, hb, hpal, hnot_bin, hdig⟩

private def checkNonBin3Aux (n pow2n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, b =>
    let c := pow2n % b
    let q := pow2n / b
    let d := q - c * b
    let ok :=
      if 0 < c && c * b ≤ q && d < b && !is3DigitBinomialBool n b c d then
        tableK2Entries.elem (n, b, c, d)
      else true
    ok && checkNonBin3Aux n pow2n len (b + 1)

private def checkNonBin3Range (n lo len : ℕ) : Bool :=
  checkNonBin3Aux n (2 ^ n) len lo

private lemma checkNonBin3Aux_true {n pow2n len lo b : ℕ}
    (h : checkNonBin3Aux n pow2n len lo = true) (hlo : lo ≤ b) (hhi : b < lo + len) :
    (if 0 < pow2n % b && (pow2n % b) * b ≤ pow2n / b &&
        pow2n / b - (pow2n % b) * b < b &&
        !is3DigitBinomialBool n b (pow2n % b) (pow2n / b - (pow2n % b) * b) then
      tableK2Entries.elem (n, b, pow2n % b, pow2n / b - (pow2n % b) * b)
    else true) = true := by
  induction len generalizing lo with
  | zero => omega
  | succ k ih =>
    rw [checkNonBin3Aux, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact ih h.2 (by omega) (by omega)

private lemma mem_tableK2Entries_of_check {n b lo len : ℕ}
    (hchk : checkNonBin3Range n lo len = true) (hlo : lo ≤ b) (hhi : b < lo + len)
    (hb : 1 < b) (hpal : PaperLib.Nat.IsPalindromicOfDigitsLen b 3 (2 ^ n))
    (hnon : ¬ PaperLib.Nat.IsBinomialFormInBase b (2 ^ n)) :
    (n, b, 2 ^ n % b, 2 ^ n / b - (2 ^ n % b) * b) ∈ tableK2Entries := by
  have hcond := checkNonBin3Aux_true hchk hlo hhi
  have hnat := (three_digit_palindrome_nat_iff hb).mp hpal
  rcases hnat with ⟨_, _, hc0, hle, hlt⟩
  set c := 2 ^ n % b
  set d := 2 ^ n / b - c * b
  have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
  have hcb : c < b := Nat.mod_lt _ (by omega)
  have hof : Nat.ofDigits b [c, d, c] = 2 ^ n := by
    have hmul : d * b + c * b ^ 2 = (2 ^ n / b) * b := by
      calc
        d * b + c * b ^ 2 = (2 ^ n / b - c * b + c * b) * b := by ring
        _ = (2 ^ n / b) * b := by rw [Nat.sub_add_cancel hle]
    have hdm := Nat.mod_add_div (2 ^ n) b
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero]
    have hrearr : c + b * (d + b * c) = c + (d * b + c * b ^ 2) := by ring
    rw [hrearr, hmul, mul_comm (2 ^ n / b) b]
    exact hdm
  have hdig : Nat.digits b (2 ^ n) = [c, d, c] := by
    rw [← hof]
    refine Nat.digits_ofDigits b hb [c, d, c] ?_ (fun _ ↦ by simpa using hc_pos.ne')
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hnb : is3DigitBinomialBool n b c d = false := by
    by_contra hbt
    have hbt' : is3DigitBinomialBool n b c d = true := Bool.eq_true_of_not_eq_false hbt
    exact hnon ((is3DigitBinomialBool_iff hdig).mp hbt')
  have htrue :
      (0 < c && c * b ≤ 2 ^ n / b && d < b && !is3DigitBinomialBool n b c d) = true := by
    simp [hc_pos, hle, hlt, hnb]
  simp only [htrue, ↓reduceIte] at hcond
  exact List.mem_of_elem_eq_true hcond

private lemma lt_of_pow_lt {k a b : ℕ} (h : a ^ k < b ^ k) : a < b := by
  by_contra! hle
  have hpow : b ^ k ≤ a ^ k := Nat.pow_le_pow_left hle k
  omega

private lemma base_range_of_pal3 {n b lo hi : ℕ}
    (hb : 1 < b) (hpal : PaperLib.Nat.IsPalindromicOfDigitsLen b 3 (2 ^ n))
    (hlo : (lo - 1) ^ 3 ≤ 2 ^ n) (hhi : 2 ^ n ≤ hi ^ 2) :
    lo ≤ b ∧ b < hi := by
  have hbounds := (theorem_three_digit_palindrome hb).mp hpal
  have h1 : (lo - 1) ^ 3 < b ^ 3 := by
    have hb3 : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b (by omega)
    omega
  have h2 : b ^ 2 < hi ^ 2 := by omega
  constructor
  · have hlt : lo - 1 < b := lt_of_pow_lt h1
    omega
  · exact lt_of_pow_lt h2

private lemma mem_tableK2Entries_of_bounds {n b lo hi : ℕ}
    (hchk : checkNonBin3Range n lo (hi - lo) = true)
    (hb : 1 < b) (hpal : PaperLib.Nat.IsPalindromicOfDigitsLen b 3 (2 ^ n))
    (hnon : ¬ PaperLib.Nat.IsBinomialFormInBase b (2 ^ n))
    (hlo : (lo - 1) ^ 3 ≤ 2 ^ n) (hhi : 2 ^ n ≤ hi ^ 2) :
    (n, b, 2 ^ n % b, 2 ^ n / b - (2 ^ n % b) * b) ∈ tableK2Entries := by
  have ⟨h1, h2⟩ := base_range_of_pal3 hb hpal hlo hhi
  exact mem_tableK2Entries_of_check hchk h1 (by omega) hb hpal hnon

private lemma tableK2_exhaustive_split2 {n b lo mid hi : ℕ}
    (hb : 1 < b) (hpal : PaperLib.Nat.IsPalindromicOfDigitsLen b 3 (2 ^ n))
    (hnon : ¬ PaperLib.Nat.IsBinomialFormInBase b (2 ^ n))
    (hlo : (lo - 1) ^ 3 ≤ 2 ^ n) (hhi : 2 ^ n ≤ hi ^ 2)
    (hchk1 : checkNonBin3Range n lo (mid - lo) = true)
    (hchk2 : checkNonBin3Range n mid (hi - mid) = true)
    (hmid : lo ≤ mid ∧ mid ≤ hi) :
    (n, b, 2 ^ n % b, 2 ^ n / b - (2 ^ n % b) * b) ∈ tableK2Entries := by
  have ⟨hb_lo, hb_hi⟩ := base_range_of_pal3 hb hpal hlo hhi
  rcases Nat.lt_or_ge b mid with hlt | hge
  · exact mem_tableK2Entries_of_check hchk1 hb_lo (by omega) hb hpal hnon
  · exact mem_tableK2Entries_of_check hchk2 hge (by omega) hb hpal hnon

private lemma tableK2_exhaustive_split3 {n b lo m1 m2 hi : ℕ}
    (hb : 1 < b) (hpal : PaperLib.Nat.IsPalindromicOfDigitsLen b 3 (2 ^ n))
    (hnon : ¬ PaperLib.Nat.IsBinomialFormInBase b (2 ^ n))
    (hlo : (lo - 1) ^ 3 ≤ 2 ^ n) (hhi : 2 ^ n ≤ hi ^ 2)
    (hchk1 : checkNonBin3Range n lo (m1 - lo) = true)
    (hchk2 : checkNonBin3Range n m1 (m2 - m1) = true)
    (hchk3 : checkNonBin3Range n m2 (hi - m2) = true)
    (hm : lo ≤ m1 ∧ m1 ≤ m2 ∧ m2 ≤ hi) :
    (n, b, 2 ^ n % b, 2 ^ n / b - (2 ^ n % b) * b) ∈ tableK2Entries := by
  have ⟨hb_lo, hb_hi⟩ := base_range_of_pal3 hb hpal hlo hhi
  rcases Nat.lt_or_ge b m1 with hlt1 | hge1
  · exact mem_tableK2Entries_of_check hchk1 hb_lo (by omega) hb hpal hnon
  · rcases Nat.lt_or_ge b m2 with hlt2 | hge2
    · exact mem_tableK2Entries_of_check hchk2 hge1 (by omega) hb hpal hnon
    · exact mem_tableK2Entries_of_check hchk3 hge2 (by omega) hb hpal hnon

private lemma tableK2_exhaustive_split4 {n b lo m1 m2 m3 hi : ℕ}
    (hb : 1 < b) (hpal : PaperLib.Nat.IsPalindromicOfDigitsLen b 3 (2 ^ n))
    (hnon : ¬ PaperLib.Nat.IsBinomialFormInBase b (2 ^ n))
    (hlo : (lo - 1) ^ 3 ≤ 2 ^ n) (hhi : 2 ^ n ≤ hi ^ 2)
    (hchk1 : checkNonBin3Range n lo (m1 - lo) = true)
    (hchk2 : checkNonBin3Range n m1 (m2 - m1) = true)
    (hchk3 : checkNonBin3Range n m2 (m3 - m2) = true)
    (hchk4 : checkNonBin3Range n m3 (hi - m3) = true)
    (hm : lo ≤ m1 ∧ m1 ≤ m2 ∧ m2 ≤ m3 ∧ m3 ≤ hi) :
    (n, b, 2 ^ n % b, 2 ^ n / b - (2 ^ n % b) * b) ∈ tableK2Entries := by
  have ⟨hb_lo, hb_hi⟩ := base_range_of_pal3 hb hpal hlo hhi
  rcases Nat.lt_or_ge b m2 with hlt2 | hge2
  · rcases Nat.lt_or_ge b m1 with hlt1 | hge1
    · exact mem_tableK2Entries_of_check hchk1 hb_lo (by omega) hb hpal hnon
    · exact mem_tableK2Entries_of_check hchk2 hge1 (by omega) hb hpal hnon
  · rcases Nat.lt_or_ge b m3 with hlt3 | hge3
    · exact mem_tableK2Entries_of_check hchk3 hge2 (by omega) hb hpal hnon
    · exact mem_tableK2Entries_of_check hchk4 hge3 (by omega) hb hpal hnon

private lemma tableK2_exhaustive_split5 {n b lo m1 m2 m3 m4 hi : ℕ}
    (hb : 1 < b) (hpal : PaperLib.Nat.IsPalindromicOfDigitsLen b 3 (2 ^ n))
    (hnon : ¬ PaperLib.Nat.IsBinomialFormInBase b (2 ^ n))
    (hlo : (lo - 1) ^ 3 ≤ 2 ^ n) (hhi : 2 ^ n ≤ hi ^ 2)
    (hchk1 : checkNonBin3Range n lo (m1 - lo) = true)
    (hchk2 : checkNonBin3Range n m1 (m2 - m1) = true)
    (hchk3 : checkNonBin3Range n m2 (m3 - m2) = true)
    (hchk4 : checkNonBin3Range n m3 (m4 - m3) = true)
    (hchk5 : checkNonBin3Range n m4 (hi - m4) = true)
    (hm : lo ≤ m1 ∧ m1 ≤ m2 ∧ m2 ≤ m3 ∧ m3 ≤ m4 ∧ m4 ≤ hi) :
    (n, b, 2 ^ n % b, 2 ^ n / b - (2 ^ n % b) * b) ∈ tableK2Entries := by
  have ⟨hb_lo, hb_hi⟩ := base_range_of_pal3 hb hpal hlo hhi
  rcases Nat.lt_or_ge b m2 with hlt2 | hge2
  · rcases Nat.lt_or_ge b m1 with hlt1 | hge1
    · exact mem_tableK2Entries_of_check hchk1 hb_lo (by omega) hb hpal hnon
    · exact mem_tableK2Entries_of_check hchk2 hge1 (by omega) hb hpal hnon
  · rcases Nat.lt_or_ge b m3 with hlt3 | hge3
    · exact mem_tableK2Entries_of_check hchk3 hge2 (by omega) hb hpal hnon
    · rcases Nat.lt_or_ge b m4 with hlt4 | hge4
      · exact mem_tableK2Entries_of_check hchk4 hge3 (by omega) hb hpal hnon
      · exact mem_tableK2Entries_of_check hchk5 hge4 (by omega) hb hpal hnon

private lemma tableK2_exhaustive_small {n b : ℕ}
    (hn : 4 ≤ n) (hn11 : n ≤ 11) (hb : 1 < b)
    (hpal : PaperLib.Nat.IsPalindromicOfDigitsLen b 3 (2 ^ n))
    (hnon : ¬ PaperLib.Nat.IsBinomialFormInBase b (2 ^ n)) :
    (n, b, 2 ^ n % b, 2 ^ n / b - (2 ^ n % b) * b) ∈ tableK2Entries := by
  have hchk :
      [(4, 3, 4), (5, 4, 6), (6, 5, 8), (7, 6, 12), (8, 7, 16), (9, 9, 23),
        (10, 11, 32), (11, 13, 46)].all
          (fun r ↦ checkNonBin3Range r.1 r.2.1 (r.2.2 - r.2.1)) = true := by
    decide
  interval_cases n
  · exact mem_tableK2Entries_of_bounds (lo := 3) (hi := 4)
      (List.all_eq_true.mp hchk (4, 3, 4) (by decide)) hb hpal hnon (by decide) (by decide)
  · exact mem_tableK2Entries_of_bounds (lo := 4) (hi := 6)
      (List.all_eq_true.mp hchk (5, 4, 6) (by decide)) hb hpal hnon (by decide) (by decide)
  · exact mem_tableK2Entries_of_bounds (lo := 5) (hi := 8)
      (List.all_eq_true.mp hchk (6, 5, 8) (by decide)) hb hpal hnon (by decide) (by decide)
  · exact mem_tableK2Entries_of_bounds (lo := 6) (hi := 12)
      (List.all_eq_true.mp hchk (7, 6, 12) (by decide)) hb hpal hnon (by decide) (by decide)
  · exact mem_tableK2Entries_of_bounds (lo := 7) (hi := 16)
      (List.all_eq_true.mp hchk (8, 7, 16) (by decide)) hb hpal hnon (by decide) (by decide)
  · exact mem_tableK2Entries_of_bounds (lo := 9) (hi := 23)
      (List.all_eq_true.mp hchk (9, 9, 23) (by decide)) hb hpal hnon (by decide) (by decide)
  · exact mem_tableK2Entries_of_bounds (lo := 11) (hi := 32)
      (List.all_eq_true.mp hchk (10, 11, 32) (by decide)) hb hpal hnon (by decide) (by decide)
  · exact mem_tableK2Entries_of_bounds (lo := 13) (hi := 46)
      (List.all_eq_true.mp hchk (11, 13, 46) (by decide)) hb hpal hnon (by decide) (by decide)

/-- Exhaustiveness of `tableK2Entries`: every 3-digit non-binomial palindromic representation of
`2 ^ n` with `n ≤ 20` and `1 < b` appears in `tableK2Entries`. -/
theorem tableK2_exhaustive {n b : ℕ} (hn : n ≤ 20) (hb : 1 < b)
    (hpal : PaperLib.Nat.IsPalindromicOfDigitsLen b 3 (2 ^ n))
    (hnon : ¬ PaperLib.Nat.IsBinomialFormInBase b (2 ^ n)) :
    (n, b, 2 ^ n % b, 2 ^ n / b - (2 ^ n % b) * b) ∈ tableK2Entries := by
  rcases Nat.lt_or_ge n 4 with hn4 | hn4
  · have hbounds := (theorem_three_digit_palindrome hb).mp hpal
    exfalso
    interval_cases n
    · have hp0 : 2 ^ 0 = 1 := rfl; nlinarith
    · have hp1 : 2 ^ 1 = 2 := rfl; nlinarith
    · have hp2 : 2 ^ 2 = 4 := rfl; nlinarith
    · have hp3 : 2 ^ 3 = 8 := rfl
      rcases eq_or_lt_of_le (by omega : 2 ≤ b) with rfl | hb3
      · omega
      · nlinarith
  · rcases le_or_gt n 11 with hn11 | hn12
    · exact tableK2_exhaustive_small hn4 hn11 hb hpal hnon
    · interval_cases n
      · exact mem_tableK2Entries_of_bounds (lo := 17) (hi := 64) (by decide)
          hb hpal hnon (by decide) (by decide)
      · exact mem_tableK2Entries_of_bounds (lo := 21) (hi := 91) (by decide)
          hb hpal hnon (by decide) (by decide)
      · exact mem_tableK2Entries_of_bounds (lo := 26) (hi := 128) (by decide)
          hb hpal hnon (by decide) (by decide)
      · exact mem_tableK2Entries_of_bounds (lo := 33) (hi := 182) (by decide)
          hb hpal hnon (by decide) (by decide)
      · exact tableK2_exhaustive_split2 hb hpal hnon (lo := 41) (mid := 151) (hi := 256)
          (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact tableK2_exhaustive_split2 hb hpal hnon (lo := 51) (mid := 211) (hi := 363)
          (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact tableK2_exhaustive_split3 hb hpal hnon (lo := 65) (m1 := 225) (m2 := 385)
          (hi := 512) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact tableK2_exhaustive_split4 hb hpal hnon (lo := 81) (m1 := 251) (m2 := 421)
          (m3 := 591) (hi := 725) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
      · exact tableK2_exhaustive_split5 hb hpal hnon (lo := 102) (m1 := 292) (m2 := 482)
          (m3 := 672) (m4 := 862) (hi := 1024) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2401_07351
