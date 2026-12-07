module

/- Source paper attribution (adapted work):
   Adapted from: Donald L. Kreher and Douglas R. Stinson,
   "On min-base palindromic representations of powers of 2", arXiv:2401.07351 (2024-01-14),
   https://arxiv.org/abs/2401.07351. Copyright (c) 2024 Donald L. Kreher and Douglas R. Stinson,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/
public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.NumberTheory.Diophantine.PalindromicDigits.BinomialForm

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Positivity
import Papers.arxiv_2401_07351.Basic

/-!
# Binomial-Form Criteria, Square-Root Bound, and Table 3 for Powers of 2

Formalization of the second part of Section 2 of Donald L. Kreher and Douglas R. Stinson,
*On min-base palindromic representations of powers of 2* (`arXiv:2401.07351`, 2024-01-14),
under standard Lean axioms.

This module establishes the digit-length and binomial-form criteria for base-`(2 ^ x - 1)`
palindromic representations of `2 ^ n` (`lemma_L2_3_part1`, `lemma_L2_3_part2`, and the `n = 0`
boundary note `lemma_L2_3_part1_zero_note`), the general square-root base bound
`y ≤ ⌈√(2n)⌉ + 1` for binomial-form representations of `2 ^ n`
(`theorem_sqrt_binomial_form_exact_base` and `theorem_sqrt_binomial_form`), and the complete
verification of Table 3 for `1 ≤ n ≤ 64` (`tablePowersOfTwoEntries`,
`tablePowersOfTwoEntries_def`, `tablePowersOfTwoEntries_covers`,
`tablePowersOfTwo_binomial_and_upper`, `tablePowersOfTwo_L2_3_status`, and
`tablePowersOfTwo_exact`).

## Main declarations

- `Papers.arxiv_2401_07351.lemma_L2_3_part1`, `Papers.arxiv_2401_07351.lemma_L2_3_part2`,
  `Papers.arxiv_2401_07351.lemma_L2_3_part1_zero_note`: digit-length lower bound `k * (x - 1) < n`
  for positive `n`, numerical criteria forcing binomial form in base `2 ^ x - 1`, and the `n = 0`
  boundary note showing `0 < n` is required in part (1).
- `Papers.arxiv_2401_07351.theorem_sqrt_binomial_form_exact_base`,
  `Papers.arxiv_2401_07351.theorem_sqrt_binomial_form`: existence of a base `b = 2 ^ y - 1` with
  `y ≤ ⌈√(2n)⌉ + 1` in which `2 ^ n` has binomial form for all `n ≥ 2`.
- `Papers.arxiv_2401_07351.tablePowersOfTwoEntries`,
  `Papers.arxiv_2401_07351.tablePowersOfTwoEntries_def`,
  `Papers.arxiv_2401_07351.tablePowersOfTwoEntries_covers`,
  `Papers.arxiv_2401_07351.tablePowersOfTwo_binomial_and_upper`,
  `Papers.arxiv_2401_07351.tablePowersOfTwo_L2_3_status`,
  `Papers.arxiv_2401_07351.tablePowersOfTwo_exact`: full Table 3 data for `1 ≤ n ≤ 64`,
  binomial-form and upper-bound certification, hypothesis status across `n ≠ 63` versus `n = 63`,
  and exact determination of `PaperLib.Nat.minPalindromicBase (2 ^ n) = 2 ^ x - 1`.

## Source correspondence

- `main.tex`, Section 2 (second part, lines 460--664):
  - Lemma 2.8 (lines 464--553): `Papers.arxiv_2401_07351.lemma_L2_3_part1`,
    `Papers.arxiv_2401_07351.lemma_L2_3_part2`,
    `Papers.arxiv_2401_07351.lemma_L2_3_part1_zero_note`.
  - Theorem 2.9 (lines 557--570): `Papers.arxiv_2401_07351.theorem_sqrt_binomial_form_exact_base`,
    `Papers.arxiv_2401_07351.theorem_sqrt_binomial_form`.
  - Lines 572--576 and Table 3 (lines 578--664):
    `Papers.arxiv_2401_07351.tablePowersOfTwoEntries`,
    `Papers.arxiv_2401_07351.tablePowersOfTwoEntries_def`,
    `Papers.arxiv_2401_07351.tablePowersOfTwoEntries_covers`,
    `Papers.arxiv_2401_07351.tablePowersOfTwo_binomial_and_upper`,
    `Papers.arxiv_2401_07351.tablePowersOfTwo_L2_3_status`,
    `Papers.arxiv_2401_07351.tablePowersOfTwo_exact`.

## Formalization notes

1. In Lemma 2.8 part (1) (`main.tex`, lines 464–470 and 486–487), the proof writes
   `2 ^ n ≥ b ^ k + 1`, which implicitly assumes `k ≥ 1` (or `n ≥ 1`): when `n = 0` and `k = 0`,
   `2 ^ 0 = 1 = (1)_3` is a 1-digit palindrome in base `b = 2 ^ 2 - 1 = 3`, yet
   `0 * (2 - 1) < 0` fails (`lemma_L2_3_part1_zero_note`). Requiring `0 < n` makes part (1) hold
   for all `k ≥ 0` (`lemma_L2_3_part1`).
-/

public section

namespace Papers.arxiv_2401_07351

/-! ### Base-`(2 ^ x - 1)` Digit-Length Bound and Binomial-Form Criteria -/

private lemma two_le_exp_of_one_lt_two_pow_sub_one {x b : ℕ} (hb : b = 2 ^ x - 1) (hb1 : 1 < b) :
    2 ≤ x := by
  by_contra! hx_lt
  have hpow : 2 ^ x ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos (by omega)
  omega

/-- If `b = 2 ^ x - 1` and `2 ^ n` (with `0 < n`) has a `(k + 1)`-digit palindromic
representation in base `b`, then `k * (x - 1) < n`. -/
theorem lemma_L2_3_part1 {x n k b : ℕ} (hn : 0 < n) (hb : b = 2 ^ x - 1)
    (hpal : PaperLib.Nat.IsPalindromicInBase b (2 ^ n))
    (hlen : (Nat.digits b (2 ^ n)).length = k + 1) :
    k * (x - 1) < n := by
  have hb1 : 1 < b := hpal.one_lt_base
  have hx2 : 2 ≤ x := two_le_exp_of_one_lt_two_pow_sub_one hb hb1
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa using hn
  · have hlt_len : k < (Nat.digits b (2 ^ n)).length := by omega
    have hpow_le : b ^ k ≤ 2 ^ n := (Nat.lt_digits_length_iff hb1 (2 ^ n)).mp hlt_len
    have hhalf_lt : 2 ^ (x - 1) < b := by
      have h2 : 2 ^ 1 ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right two_pos (by omega)
      have hpow : 2 ^ x = 2 * 2 ^ (x - 1) := by
        have hx_eq : (x - 1) + 1 = x := by omega
        calc
          2 ^ x = 2 ^ ((x - 1) + 1) := by rw [hx_eq]
          _ = 2 * 2 ^ (x - 1) := pow_succ' 2 (x - 1)
      omega
    have hpow_lt : (2 ^ (x - 1)) ^ k < b ^ k := Nat.pow_lt_pow_left hhalf_lt hk_pos.ne'
    have h2_lt : 2 ^ (k * (x - 1)) < 2 ^ n := by
      calc
        2 ^ (k * (x - 1)) = 2 ^ ((x - 1) * k) := by rw [mul_comm]
        _ = (2 ^ (x - 1)) ^ k := pow_mul 2 (x - 1) k
        _ < b ^ k := hpow_lt
        _ ≤ 2 ^ n := hpow_le
    exact (Nat.pow_lt_pow_iff_right one_lt_two).mp h2_lt

/-- If `b = 2 ^ x - 1`, `2 ^ n` has a `(k + 1)`-digit palindromic representation in base `b` with
`k * x ≤ n`, and either `k ≤ x - (n - k * x)` or `3 ≤ k ≤ x - (n - k * x) + 1` with `3 ≤ x`, then
`2 ^ n` has binomial form in base `b` with multiplier `2 ^ (n - k * x)`. -/
theorem lemma_L2_3_part2 {x n k b : ℕ} (hb : b = 2 ^ x - 1)
    (hpal : PaperLib.Nat.IsPalindromicInBase b (2 ^ n))
    (hlen : (Nat.digits b (2 ^ n)).length = k + 1)
    (hkn : k * x ≤ n)
    (hcond : k ≤ x - (n - k * x) ∨ (3 ≤ k ∧ k ≤ x - (n - k * x) + 1 ∧ 3 ≤ x)) :
    PaperLib.Nat.IsBinomialFormInBase b (2 ^ n) ∧
      Nat.digits b (2 ^ n) = (PaperLib.Nat.binomialDigits k).map (2 ^ (n - k * x) * ·) := by
  have hb1 : 1 < b := hpal.one_lt_base
  have hx2 : 2 ≤ x := two_le_exp_of_one_lt_two_pow_sub_one hb hb1
  have hk0 : k = 0 → n - k * x < x := by
    intro hk
    subst hk
    have hlen1 : (Nat.digits b (2 ^ n)).length ≤ 1 := by omega
    have hlt_b : 2 ^ n < b ^ 1 := (Nat.digits_length_le_iff hb1 (2 ^ n)).mp hlen1
    rw [pow_one, hb] at hlt_b
    have hlt_pow : 2 ^ n < 2 ^ x := by omega
    have hnx : n < x := (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt_pow
    simpa using hnx
  have hcond' :
      (k ≤ x - (n - k * x) ∧ (k = 0 → n - k * x < x)) ∨
        (3 ≤ k ∧ k ≤ x - (n - k * x) + 1 ∧ 3 ≤ x) := by
    rcases hcond with h1 | h2
    · exact Or.inl ⟨h1, hk0⟩
    · exact Or.inr h2
  have hlt : 2 ^ (n - k * x) * k.choose ((k + 1) / 2) < b := by
    rw [hb]
    exact PaperLib.Nat.two_pow_mul_choose_ceil_half_lt_two_pow_sub_one hx2 hcond'
  have hn_eq : n = x * k + (n - k * x) := by
    rw [mul_comm]
    omega
  exact PaperLib.Nat.isBinomialFormInBase_two_pow_of_le hn_eq hb hlt

/-- Boundary witness documenting why `0 < n` is needed in `lemma_L2_3_part1`: for `n = 0`, `x = 2`,
`b = 3`, `2 ^ 0 = 1` is a 1-digit palindrome in base `3`, while `0 * (2 - 1) < 0` is false. -/
theorem lemma_L2_3_part1_zero_note :
    ∃ b x, b = 2 ^ x - 1 ∧ PaperLib.Nat.IsPalindromicInBase b (2 ^ 0) ∧
      (Nat.digits b (2 ^ 0)).length = 0 + 1 ∧ ¬ (0 * (x - 1) < 0) :=
  ⟨3, 2, rfl, PaperLib.Nat.isPalindromicInBase_of_lt (by decide) (by decide) (by decide),
    by decide, by decide⟩

/-! ### Square-Root Upper Bound on Binomial-Form Bases -/

/-- For every `n ≥ 2`, there exists `y ≤ Nat.ceil (Real.sqrt (2 * n : ℝ)) + 1` such that `2 ^ n`
has binomial form in base `2 ^ y - 1`. -/
theorem theorem_sqrt_binomial_form_exact_base {n : ℕ} (hn : 2 ≤ n) :
    ∃ y ≤ Nat.ceil (Real.sqrt (2 * n : ℝ)) + 1,
      PaperLib.Nat.IsBinomialFormInBase (2 ^ y - 1) (2 ^ n) := by
  set x : ℕ := Nat.ceil (Real.sqrt (2 * n : ℝ))
  have hx2 : 2 ≤ x := by
    have h4 : (2 : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * n)
    have hsqrt : (2 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := Real.le_sqrt_of_sq_le h4
    have hceil : (2 : ℝ) ≤ (x : ℝ) := hsqrt.trans (Nat.le_ceil _)
    exact_mod_cast hceil
  have h2n_le : 2 * n ≤ x ^ 2 := by
    have hle : Real.sqrt (2 * (n : ℝ)) ≤ (x : ℝ) := Nat.le_ceil _
    have hsq_eq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
    have hsq_le : 2 * (n : ℝ) ≤ (x : ℝ) ^ 2 := by
      rw [← hsq_eq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    exact_mod_cast hsq_le
  set k : ℕ := n / x
  set r : ℕ := n % x
  have hdiv_mod : x * k + r = n := Nat.div_add_mod n x
  have hr_lt : r < x := Nat.mod_lt n (by omega)
  have hkx_le : k * x ≤ n := Nat.div_mul_le_self n x
  have h2k_le : 2 * k ≤ x := by
    have hmul : (2 * k) * x ≤ x * x := by
      calc
        (2 * k) * x = 2 * (k * x) := by ring
        _ ≤ 2 * n := by omega
        _ ≤ x ^ 2 := h2n_le
        _ = x * x := sq x
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  by_cases hkr : k ≤ x - r
  · have hlt : 2 ^ r * k.choose ((k + 1) / 2) < 2 ^ x - 1 :=
      PaperLib.Nat.two_pow_mul_choose_ceil_half_lt_two_pow_sub_one hx2 (Or.inl ⟨hkr, fun _ ↦ hr_lt⟩)
    exact ⟨x, Nat.le_succ x,
      (PaperLib.Nat.isBinomialFormInBase_two_pow_of_le hdiv_mod.symm rfl hlt).1⟩
  · have hkr_gt : x < r + k := by omega
    have hk_le_r : k ≤ r := by omega
    set y : ℕ := x + 1
    set r' : ℕ := r - k
    have hy2 : 2 ≤ y := by omega
    have hr'_lt : r' < y := by omega
    have hky : k ≤ y - r' := by omega
    have hn_y : n = y * k + r' := by
      calc
        n = x * k + r := hdiv_mod.symm
        _ = x * k + (k + r') := by rw [Nat.add_sub_cancel' hk_le_r]
        _ = (x + 1) * k + r' := by ring
        _ = y * k + r' := rfl
    have hlt : 2 ^ r' * k.choose ((k + 1) / 2) < 2 ^ y - 1 :=
      PaperLib.Nat.two_pow_mul_choose_ceil_half_lt_two_pow_sub_one hy2
        (Or.inl ⟨hky, fun _ ↦ hr'_lt⟩)
    exact ⟨y, le_rfl, (PaperLib.Nat.isBinomialFormInBase_two_pow_of_le hn_y rfl hlt).1⟩

/-- For every `n ≥ 2`, there exist `y ≤ Nat.ceil (Real.sqrt (2 * n : ℝ)) + 1` and `b ≤ 2 ^ y - 1`
such that `2 ^ n` has binomial form in base `b`. -/
theorem theorem_sqrt_binomial_form {n : ℕ} (hn : 2 ≤ n) :
    ∃ y ≤ Nat.ceil (Real.sqrt (2 * n : ℝ)) + 1,
      ∃ b ≤ 2 ^ y - 1, PaperLib.Nat.IsBinomialFormInBase b (2 ^ n) := by
  obtain ⟨y, hy, hbin⟩ := theorem_sqrt_binomial_form_exact_base hn
  exact ⟨y, hy, 2 ^ y - 1, le_rfl, hbin⟩

/-! ### Table 3: Minimum Palindromic Bases of `2 ^ n` for `1 ≤ n ≤ 64` -/

/-- All 64 tuples `(n, k, x, r)` with `1 ≤ n ≤ 64` giving the minimum palindromic base
`2 ^ x - 1` and representation `2 ^ n = 2 ^ r * (1 + (2 ^ x - 1)) ^ k` (`n = k * x + r`). -/
@[expose]
def tablePowersOfTwoEntries : List (ℕ × ℕ × ℕ × ℕ) :=
  [ ( 1, 0,  2, 1), ( 2, 1,  2, 0), ( 3, 1,  2, 1), ( 4, 2,  2, 0),
    ( 5, 1,  3, 2), ( 6, 2,  3, 0), ( 7, 2,  3, 1), ( 8, 2,  4, 0),
    ( 9, 3,  3, 0), (10, 3,  3, 1), (11, 2,  5, 1), (12, 4,  3, 0),
    (13, 3,  4, 1), (14, 3,  4, 2), (15, 3,  5, 0), (16, 4,  4, 0),
    (17, 4,  4, 1), (18, 3,  5, 3), (19, 3,  6, 1), (20, 5,  4, 0),
    (21, 4,  5, 1), (22, 4,  5, 2), (23, 3,  7, 2), (24, 4,  6, 0),
    (25, 5,  5, 0), (26, 5,  5, 1), (27, 4,  6, 3), (28, 4,  7, 0),
    (29, 4,  7, 1), (30, 6,  5, 0), (31, 5,  6, 1), (32, 5,  6, 2),
    (33, 4,  8, 1), (34, 4,  8, 2), (35, 5,  7, 0), (36, 6,  6, 0),
    (37, 6,  6, 1), (38, 5,  7, 3), (39, 4,  9, 3), (40, 5,  8, 0),
    (41, 5,  8, 1), (42, 7,  6, 0), (43, 6,  7, 1), (44, 6,  7, 2),
    (45, 5,  9, 0), (46, 5,  9, 1), (47, 5,  9, 2), (48, 6,  8, 0),
    (49, 7,  7, 0), (50, 7,  7, 1), (51, 6,  8, 3), (52, 5, 10, 2),
    (53, 5, 10, 3), (54, 6,  9, 0), (55, 6,  9, 1), (56, 8,  7, 0),
    (57, 7,  8, 1), (58, 7,  8, 2), (59, 5, 11, 4), (60, 6, 10, 0),
    (61, 6, 10, 1), (62, 6, 10, 2), (63, 9,  7, 0), (64, 8,  8, 0) ]

/-- Definitional equality for `tablePowersOfTwoEntries`. -/
theorem tablePowersOfTwoEntries_def :
    tablePowersOfTwoEntries =
      [ ( 1, 0,  2, 1), ( 2, 1,  2, 0), ( 3, 1,  2, 1), ( 4, 2,  2, 0),
        ( 5, 1,  3, 2), ( 6, 2,  3, 0), ( 7, 2,  3, 1), ( 8, 2,  4, 0),
        ( 9, 3,  3, 0), (10, 3,  3, 1), (11, 2,  5, 1), (12, 4,  3, 0),
        (13, 3,  4, 1), (14, 3,  4, 2), (15, 3,  5, 0), (16, 4,  4, 0),
        (17, 4,  4, 1), (18, 3,  5, 3), (19, 3,  6, 1), (20, 5,  4, 0),
        (21, 4,  5, 1), (22, 4,  5, 2), (23, 3,  7, 2), (24, 4,  6, 0),
        (25, 5,  5, 0), (26, 5,  5, 1), (27, 4,  6, 3), (28, 4,  7, 0),
        (29, 4,  7, 1), (30, 6,  5, 0), (31, 5,  6, 1), (32, 5,  6, 2),
        (33, 4,  8, 1), (34, 4,  8, 2), (35, 5,  7, 0), (36, 6,  6, 0),
        (37, 6,  6, 1), (38, 5,  7, 3), (39, 4,  9, 3), (40, 5,  8, 0),
        (41, 5,  8, 1), (42, 7,  6, 0), (43, 6,  7, 1), (44, 6,  7, 2),
        (45, 5,  9, 0), (46, 5,  9, 1), (47, 5,  9, 2), (48, 6,  8, 0),
        (49, 7,  7, 0), (50, 7,  7, 1), (51, 6,  8, 3), (52, 5, 10, 2),
        (53, 5, 10, 3), (54, 6,  9, 0), (55, 6,  9, 1), (56, 8,  7, 0),
        (57, 7,  8, 1), (58, 7,  8, 2), (59, 5, 11, 4), (60, 6, 10, 0),
        (61, 6, 10, 1), (62, 6, 10, 2), (63, 9,  7, 0), (64, 8,  8, 0) ] :=
  rfl

/-- `tablePowersOfTwoEntries` contains an entry for every `n` with `1 ≤ n ≤ 64`. -/
theorem tablePowersOfTwoEntries_covers {n : ℕ} (h1 : 1 ≤ n) (h64 : n ≤ 64) :
    ∃ k x r, (n, k, x, r) ∈ tablePowersOfTwoEntries := by
  have hns : tablePowersOfTwoEntries.map (·.1) = List.range' 1 64 := by decide
  have hmem_range : n ∈ List.range' 1 64 := List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩
  rw [← hns] at hmem_range
  obtain ⟨⟨n', k, x, r⟩, hmem, hn_eq⟩ := List.mem_map.mp hmem_range
  dsimp at hn_eq
  subst hn_eq
  exact ⟨k, x, r, hmem⟩

private def checkTableEntryBool (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n, k, x, r) := e
  let cond := decide (k ≤ x - r) || decide (3 ≤ k && k ≤ x - r + 1 && 3 ≤ x)
  decide (1 ≤ n && n ≤ 64 && n == k * x + r) &&
    decide (2 ^ r * k.choose ((k + 1) / 2) < 2 ^ x - 1) &&
    (if n == 63 then !cond else decide (2 ≤ x) && cond)

/-- Every entry `(n, k, x, r) ∈ tablePowersOfTwoEntries` satisfies `1 ≤ n ≤ 64`, `n = k * x + r`,
binomial form of `2 ^ n` in base `2 ^ x - 1`, and
`PaperLib.Nat.minPalindromicBase (2 ^ n) ≤ 2 ^ x - 1`. -/
theorem tablePowersOfTwo_binomial_and_upper {n k x r : ℕ}
    (h : (n, k, x, r) ∈ tablePowersOfTwoEntries) :
    1 ≤ n ∧ n ≤ 64 ∧ n = k * x + r ∧
      PaperLib.Nat.IsBinomialFormInBase (2 ^ x - 1) (2 ^ n) ∧
      PaperLib.Nat.minPalindromicBase (2 ^ n) ≤ 2 ^ x - 1 := by
  have hall : tablePowersOfTwoEntries.all checkTableEntryBool = true := by decide
  have hchk := List.all_eq_true.mp hall (n, k, x, r) h
  simp only [checkTableEntryBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨h1, h64⟩, hnr⟩, hlt⟩, _⟩
  have hmul : n = x * k + r := by rw [hnr, mul_comm]
  have hbin : PaperLib.Nat.IsBinomialFormInBase (2 ^ x - 1) (2 ^ n) :=
    (PaperLib.Nat.isBinomialFormInBase_two_pow_of_le hmul rfl hlt).1
  exact ⟨h1, h64, hnr, hbin, PaperLib.Nat.minPalindromicBase_le hbin.isPalindromicInBase⟩

/-- Every entry `(n, k, x, r) ∈ tablePowersOfTwoEntries` with `n ≠ 63` satisfies `2 ≤ x` and the
binomial-form condition (`k ≤ x - r` or `3 ≤ k ≤ x - r + 1` with `3 ≤ x`); for `n = 63` those
conditions fail, yet the sharper middle-binomial bound `2 ^ r * k.choose ((k + 1) / 2) < 2 ^ x - 1`
still holds directly. -/
theorem tablePowersOfTwo_L2_3_status {n k x r : ℕ}
    (h : (n, k, x, r) ∈ tablePowersOfTwoEntries) :
    (n ≠ 63 → 2 ≤ x ∧ (k ≤ x - r ∨ (3 ≤ k ∧ k ≤ x - r + 1 ∧ 3 ≤ x))) ∧
      (n = 63 → ¬ (k ≤ x - r ∨ (3 ≤ k ∧ k ≤ x - r + 1 ∧ 3 ≤ x)) ∧
        2 ^ r * k.choose ((k + 1) / 2) < 2 ^ x - 1) := by
  have hall : tablePowersOfTwoEntries.all checkTableEntryBool = true := by decide
  have hchk := List.all_eq_true.mp hall (n, k, x, r) h
  simp only [checkTableEntryBool, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, hlt⟩, hbranch⟩
  constructor
  · intro hne
    have hbe : (n == 63) = false := beq_false_of_ne hne
    simp only [hbe, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hbranch
    rcases hbranch with ⟨hx2, h1 | ⟨⟨h2, h3⟩, h4⟩⟩
    · exact ⟨hx2, Or.inl h1⟩
    · exact ⟨hx2, Or.inr ⟨h2, h3, h4⟩⟩
  · intro heq
    subst heq
    simp only [BEq.rfl, ↓reduceIte, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not, not_and] at hbranch
    refine ⟨?_, hlt⟩
    rintro (h1 | ⟨h2, h3, h4⟩)
    · exact hbranch.1 h1
    · exact hbranch.2 ⟨h2, h3⟩ h4

private def allProps {α : Type*} (P : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => P x ∧ allProps P xs

private lemma mem_of_allProps {α : Type*} {P : α → Prop} :
    ∀ {xs : List α} {x : α}, allProps P xs → x ∈ xs → P x
  | [], _, _, h => by cases h
  | _ :: _, _, h, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact mem_of_allProps h.2 hx

private def NoPalBlocks (n lo : ℕ) : ℕ → ℕ → Prop
  | 0, rem => noPalLoop 65 (2 ^ n) lo rem = true
  | m + 1, rem => noPalLoop 65 (2 ^ n) lo 128 = true ∧ NoPalBlocks n (lo + 128) m rem

private lemma noPalLoop_of_blocks {n lo m rem : ℕ} (h : NoPalBlocks n lo m rem) :
    noPalLoop 65 (2 ^ n) lo (128 * m + rem) = true := by
  induction m generalizing lo with
  | zero =>
    dsimp only [NoPalBlocks] at h
    simpa using h
  | succ m ih =>
    have hadd : 128 * (m + 1) + rem = 128 + (128 * m + rem) := by omega
    rw [hadd, noPalLoop_add]
    dsimp only [NoPalBlocks] at h
    rw [h.1, ih h.2]
    rfl

private def smallNoPalBatches : List (List (ℕ × ℕ)) :=
  [ [( 1, 2), ( 2, 2), ( 3, 2), ( 4, 2), ( 5, 3), ( 6, 3), ( 7, 3), ( 9, 3),
     (10, 3), (12, 3), ( 8, 4), (13, 4), (14, 4), (16, 4), (17, 4), (20, 4)],
    [(11, 5), (15, 5), (18, 5), (21, 5)],
    [(22, 5), (25, 5), (26, 5), (30, 5)],
    [(19, 6), (24, 6)], [(27, 6), (31, 6)], [(32, 6), (36, 6)], [(37, 6), (42, 6)],
    [(23, 7)], [(28, 7)], [(29, 7)], [(35, 7)], [(38, 7)], [(43, 7)],
    [(44, 7)], [(49, 7)], [(50, 7)], [(56, 7)], [(63, 7)] ]

private lemma noPalLoop_smallBatches :
    allProps (fun b ↦ b.all (fun p ↦ noPalLoop 65 (2 ^ p.1) 2 (2 ^ p.2 - 3)) = true)
      smallNoPalBatches := by
  dsimp only [smallNoPalBatches, allProps]
  repeat' refine And.intro ?_ ?_
  all_goals (first | exact trivial | decide)

private lemma noPalLoop_of_x_le_7 {n x : ℕ}
    (h : smallNoPalBatches.any (fun b ↦ b.elem (n, x)) = true) :
    noPalLoop 65 (2 ^ n) 2 (2 ^ x - 3) = true := by
  rw [List.any_eq_true] at h
  obtain ⟨b, hb_mem, hp_elem⟩ := h
  have hp_mem : (n, x) ∈ b := List.mem_of_elem_eq_true hp_elem
  have hall_b : b.all (fun p ↦ noPalLoop 65 (2 ^ p.1) 2 (2 ^ p.2 - 3)) = true :=
    mem_of_allProps (P := fun b ↦ b.all (fun p ↦ noPalLoop 65 (2 ^ p.1) 2 (2 ^ p.2 - 3)) = true)
      noPalLoop_smallBatches hb_mem
  exact List.all_eq_true.mp hall_b (n, x) hp_mem

private lemma noPalLoop_x8_all :
    allProps (fun n ↦ NoPalBlocks n 2 1 125) [33, 34, 40, 41, 48, 51, 57, 58, 64] := by
  dsimp only [allProps, NoPalBlocks]
  repeat' refine And.intro ?_ ?_
  all_goals (first | exact trivial | decide)

private lemma noPalLoop_x9_all :
    allProps (fun n ↦ NoPalBlocks n 2 3 125) [39, 45, 46, 47, 54, 55] := by
  dsimp only [allProps, NoPalBlocks]
  repeat' refine And.intro ?_ ?_
  all_goals (first | exact trivial | decide)

private lemma noPalLoop_x10_all :
    allProps (fun n ↦ NoPalBlocks n 2 7 125) [52, 53, 60, 61, 62] := by
  dsimp only [allProps, NoPalBlocks]
  repeat' refine And.intro ?_ ?_
  all_goals (first | exact trivial | decide)

private lemma noPalLoop_59 : NoPalBlocks 59 2 15 125 := by
  dsimp only [NoPalBlocks]
  repeat' refine And.intro ?_ ?_
  all_goals decide

private lemma noPalLoop_table_entry {n k x r : ℕ}
    (h : (n, k, x, r) ∈ tablePowersOfTwoEntries) :
    noPalLoop 65 (2 ^ n) 2 ((2 ^ x - 1) - 2) = true := by
  have hcov : tablePowersOfTwoEntries.all (fun e ↦
      let nx := (e.1, e.2.2.1)
      smallNoPalBatches.any (fun b ↦ b.elem nx) ||
        (nx.2 == 8 && [33, 34, 40, 41, 48, 51, 57, 58, 64].elem nx.1) ||
        (nx.2 == 9 && [39, 45, 46, 47, 54, 55].elem nx.1) ||
        (nx.2 == 10 && [52, 53, 60, 61, 62].elem nx.1) ||
        (nx == (59, 11))) = true := by
    decide
  have hrow := List.all_eq_true.mp hcov (n, k, x, r) h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
  rcases hrow with ((((hsmall | ⟨hx8, hn8⟩) | ⟨hx9, hn9⟩) | ⟨hx10, hn10⟩) | h59)
  · have hsub : 2 ^ x - 1 - 2 = 2 ^ x - 3 := by omega
    rw [hsub]
    exact noPalLoop_of_x_le_7 hsmall
  · subst hx8
    rw [show (2 ^ 8 - 1) - 2 = 128 * 1 + 125 by decide]
    exact noPalLoop_of_blocks
      (mem_of_allProps (P := fun m ↦ NoPalBlocks m 2 1 125)
        noPalLoop_x8_all (List.mem_of_elem_eq_true hn8))
  · subst hx9
    rw [show (2 ^ 9 - 1) - 2 = 128 * 3 + 125 by decide]
    exact noPalLoop_of_blocks
      (mem_of_allProps (P := fun m ↦ NoPalBlocks m 2 3 125)
        noPalLoop_x9_all (List.mem_of_elem_eq_true hn9))
  · subst hx10
    rw [show (2 ^ 10 - 1) - 2 = 128 * 7 + 125 by decide]
    exact noPalLoop_of_blocks
      (mem_of_allProps (P := fun m ↦ NoPalBlocks m 2 7 125)
        noPalLoop_x10_all (List.mem_of_elem_eq_true hn10))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h59
    rw [show (2 ^ 11 - 1) - 2 = 128 * 15 + 125 by decide]
    exact noPalLoop_of_blocks noPalLoop_59

/-- Exact determination of `PaperLib.Nat.minPalindromicBase (2 ^ n)` across `1 ≤ n ≤ 64`: for every
`(n, k, x, r) ∈ tablePowersOfTwoEntries`, `PaperLib.Nat.minPalindromicBase (2 ^ n) = 2 ^ x - 1`. -/
theorem tablePowersOfTwo_exact {n k x r : ℕ}
    (h : (n, k, x, r) ∈ tablePowersOfTwoEntries) :
    PaperLib.Nat.minPalindromicBase (2 ^ n) = 2 ^ x - 1 := by
  obtain ⟨_, hn64, _, hbin, _⟩ := tablePowersOfTwo_binomial_and_upper h
  have hlt65 : 2 ^ n < 2 ^ 65 := Nat.pow_lt_pow_right one_lt_two (by omega)
  exact minPalindromicBase_eq_of_noPalLoop hbin.isPalindromicInBase hlt65
    (noPalLoop_table_entry h)

end Papers.arxiv_2401_07351
