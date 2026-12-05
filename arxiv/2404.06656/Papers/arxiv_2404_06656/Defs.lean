module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eudes Antonio Costa and Ronaldo Antônio Santos, "Reverse Divisors and Magic Numbers",
arXiv:2404.06656 (v1), https://arxiv.org/abs/2404.06656v1 (DOI: 10.2478/rmm-2025-0012).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Core Definitions for Ball's Magic Numbers and Reverse Divisors

This module introduces the base-10 digit, reversal, borrow-code, undulating-number, permultiple,
and reverse-divisor definitions used throughout the formalization of Costa and Santos's paper
"Reverse Divisors and Magic Numbers" (`arXiv:2404.06656v1`), together with definitional and
simplification APIs so downstream modules never unfold definitions.

## Main declarations

- Fixed-width base-10 digits and reversal: `Papers.arxiv_2404_06656.digit`,
  `Papers.arxiv_2404_06656.HasDigits`, `Papers.arxiv_2404_06656.revDigits`,
  `Papers.arxiv_2404_06656.revNum`.
- Ball's algorithm and magic numbers: `Papers.arxiv_2404_06656.ballDiff`,
  `Papers.arxiv_2404_06656.ballStep`, `Papers.arxiv_2404_06656.IsBallMagicOfLen`,
  `Papers.arxiv_2404_06656.IsBallMagic`, `Papers.arxiv_2404_06656.ballMagicSet`,
  `Papers.arxiv_2404_06656.ballMagicCount`.
- MSB base-10 decoding, borrow codes, and extended codes:
  `Papers.arxiv_2404_06656.fromDigitsMSB`, `Papers.arxiv_2404_06656.borrowSeq`,
  `Papers.arxiv_2404_06656.borrowCodeList`, `Papers.arxiv_2404_06656.truncCodeList`,
  `Papers.arxiv_2404_06656.borrowCode`, `Papers.arxiv_2404_06656.truncCode`,
  `Papers.arxiv_2404_06656.IsCodeList`, `Papers.arxiv_2404_06656.IsWebsterCode`,
  `Papers.arxiv_2404_06656.IsPaperSymCode`, `Papers.arxiv_2404_06656.IsCode`,
  `Papers.arxiv_2404_06656.IsTruncatedCode`, `Papers.arxiv_2404_06656.IsExtendedCodeList`,
  `Papers.arxiv_2404_06656.IsExtendedCode`.
- Undulating numbers: `Papers.arxiv_2404_06656.undulatingDigits`,
  `Papers.arxiv_2404_06656.undulating`, `Papers.arxiv_2404_06656.undulatingSet`.
- Permultiples, reverse divisors, and explicit `9`- and `4`-multiplier digit families:
  `Papers.arxiv_2404_06656.IsPermultiple`, `Papers.arxiv_2404_06656.IsReverseDivisorWith`,
  `Papers.arxiv_2404_06656.IsReverseDivisor`, `Papers.arxiv_2404_06656.nineFamilyDigits`,
  `Papers.arxiv_2404_06656.nineFamilyRevDigits`, `Papers.arxiv_2404_06656.fourFamilyDigits`,
  `Papers.arxiv_2404_06656.fourFamilyRevDigits`.

## Source correspondence

- Section 2 (`\ref{AnmBb}`, `\ref{E1089}`): fixed-width base-10 digits, reversal, Ball's
  algorithm, and Ball's magic numbers, including examples `99` and `1089`.
- Section 2.1 (`\ref{Dcod}`, `\ref{Pcod}`, `\ref{simetria}`, `\ref{est}`): borrow sequences,
  code lists, truncated codes, Webster symmetry, paper symmetry, extended codes, and undulating
  numbers `uz(n)`.
- Section 3 (`\ref{Dper}`, `\ref{E142857}`, `\ref{EP}`, `\ref{ET}`, `\ref{Ddr}`, `\ref{Ewebs}`,
  `\ref{Tnm}`, `\ref{Exdnm}`, `\ref{Tdnm}`): permultiples, reverse divisors, and the `9`- and
  `4`-multiplier families with concrete examples.

## Formalization Notes

- Definition `\ref{Dcod}` prints `a_{-1} = 0` where `z_{-1} = 0` is meant; the recursive
  definition `borrowSeq` handles the base case `i = 0` directly without a dummy index `-1`.
- Proposition `\ref{simetria}` quantifies over `i = 1, ..., n - 1` rather than `i = 0, ..., n - 1`;
  both the full Webster symmetry (`IsWebsterCode`) and the literal restricted condition
  (`IsPaperSymCode`) are defined here so downstream modules can state both the characterization
  and the discrepancy witness.
-/

public section

namespace Papers.arxiv_2404_06656

/-! ### Base-10 fixed-width digits and reversal -/

/-- The `i`-th base-10 digit of `x`, indexed from least significant (`i = 0`). -/
def digit (x i : ℕ) : ℕ := (x / 10 ^ i) % 10
/-- Definitional unfolding of `digit`. -/
theorem digit_def (x i : ℕ) : digit x i = (x / 10 ^ i) % 10 := by rfl

/-- Every base-10 digit is strictly less than `10`. -/
theorem digit_lt_ten (x i : ℕ) : digit x i < 10 := Nat.mod_lt _ (by decide)
/-- Every base-10 digit of `0` is `0`. -/
@[simp, grind =] theorem digit_zero (i : ℕ) : digit 0 i = 0 := by simp [digit]

/-- The least-significant base-10 digit of `10 * x + d` is `d` when `d < 10`. -/
@[simp, grind =]
theorem digit_mul_ten_add_zero {x d : ℕ} (hd : d < 10) : digit (10 * x + d) 0 = d := by
  simp [digit, Nat.mod_eq_of_lt hd]
/-- The `(i + 1)`-th base-10 digit of `10 * x + d` is the `i`-th digit of `x` when `d < 10`. -/
@[simp, grind =]
theorem digit_mul_ten_add_succ {x d : ℕ} (hd : d < 10) (i : ℕ) :
    digit (10 * x + d) (i + 1) = digit x i := by
  have hdiv : (10 * x + d) / 10 = x := by omega
  rw [digit, digit, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
/-- Base-10 digits of `10 * x + d` for `d < 10`. -/
theorem digit_mul_ten_add {x d : ℕ} (hd : d < 10) (i : ℕ) :
    digit (10 * x + d) i = if i = 0 then d else digit x (i - 1) := by cases i <;> simp [hd]

/-- Any base-10 digit at position `i` vanishes when `x < 10 ^ i`. -/
theorem digit_eq_zero_of_lt_pow {x i : ℕ} (hx : x < 10 ^ i) : digit x i = 0 := by
  rw [digit, Nat.div_eq_of_lt hx, Nat.zero_mod]

/-- A base-10 digit sum of length `n` with digits `< 10` is strictly less than `10 ^ n`. -/
theorem sum_mul_pow_lt_pow {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 10) :
    ∑ i ∈ Finset.range n, f i * 10 ^ i < 10 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hlt := ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
    have hmul : f n * 10 ^ n ≤ 9 * 10 ^ n :=
      Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (hf n (Nat.lt_succ_self n)))
    omega

/-- Reconstruct a natural number `x < 10 ^ n` from its first `n` base-10 digits. -/
theorem sum_digit_mul_pow_eq (n x : ℕ) (hx : x < 10 ^ n) :
    ∑ i ∈ Finset.range n, digit x i * 10 ^ i = x := by
  induction n generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    simp [hx0]
  | succ n ih =>
    have hdiv : x / 10 < 10 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]; simpa [pow_succ] using hx
    rw [Finset.sum_range_succ']
    have hshift : ∑ i ∈ Finset.range n, digit x (i + 1) * 10 ^ (i + 1) =
        (∑ i ∈ Finset.range n, digit (x / 10) i * 10 ^ i) * 10 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdig : digit x (i + 1) = digit (x / 10) i := by
        rw [digit, digit, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [hdig, pow_succ]; ring
    rw [hshift, ih (x / 10) hdiv]; simp only [digit, pow_zero, Nat.div_one, mul_one]; omega

/-- Recover the `j`-th coefficient of a base-10 digit sum of length `n`. -/
theorem digit_sum_eq {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 10) {j : ℕ} (hj : j < n) :
    digit (∑ i ∈ Finset.range n, f i * 10 ^ i) j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hsum : ∑ i ∈ Finset.range n, f (i + 1) * 10 ^ (i + 1) + f 0 * 10 ^ 0 =
        10 * (∑ i ∈ Finset.range n, f (i + 1) * 10 ^ i) + f 0 := by
      rw [Finset.mul_sum]; simp only [pow_zero, mul_one, pow_succ']
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    cases j with
    | zero => exact digit_mul_ten_add_zero (hf 0 (Nat.zero_lt_succ n))
    | succ j =>
      rw [digit_mul_ten_add_succ (hf 0 (Nat.zero_lt_succ n))]
      exact ih (fun i hi ↦ hf (i + 1) (Nat.succ_lt_succ hi)) (Nat.lt_of_succ_lt_succ hj)

/-- Two numbers strictly below `10 ^ n` with identical first `n` base-10 digits are equal. -/
theorem eq_of_digit_eq {n x y : ℕ} (hx : x < 10 ^ n) (hy : y < 10 ^ n)
    (h : ∀ i < n, digit x i = digit y i) : x = y := by
  rw [← sum_digit_mul_pow_eq n x hx, ← sum_digit_mul_pow_eq n y hy]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]

/-- A natural number `x` has exact base-10 digit length `n` when `0 < n` and
`10 ^ (n - 1) ≤ x < 10 ^ n`. -/
def HasDigits (n x : ℕ) : Prop := 0 < n ∧ 10 ^ (n - 1) ≤ x ∧ x < 10 ^ n
/-- Definitional unfolding of `HasDigits`. -/
theorem hasDigits_def (n x : ℕ) : HasDigits n x ↔ 0 < n ∧ 10 ^ (n - 1) ≤ x ∧ x < 10 ^ n := Iff.rfl

/-- If `HasDigits n x`, then `0 < n`. -/
theorem HasDigits.length_pos {n x : ℕ} (h : HasDigits n x) : 0 < n := h.1
/-- If `HasDigits n x`, then `10 ^ (n - 1) ≤ x`. -/
theorem HasDigits.pow_le {n x : ℕ} (h : HasDigits n x) : 10 ^ (n - 1) ≤ x := h.2.1
/-- If `HasDigits n x`, then `x < 10 ^ n`. -/
theorem HasDigits.lt_pow {n x : ℕ} (h : HasDigits n x) : x < 10 ^ n := h.2.2
/-- If `HasDigits n x`, then `0 < x`. -/
theorem HasDigits.pos {n x : ℕ} (h : HasDigits n x) : 0 < x :=
  lt_of_lt_of_le (pow_pos (by decide : 0 < 10) (n - 1)) h.pow_le

/-- If `HasDigits n x`, then the most significant base-10 digit `digit x (n - 1)` is positive. -/
theorem HasDigits.top_digit_pos {n x : ℕ} (h : HasDigits n x) : 0 < digit x (n - 1) := by
  have h1 : 1 ≤ x / 10 ^ (n - 1) :=
    (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 10) _)).2 (by simpa using h.pow_le)
  have h2 : x / 10 ^ (n - 1) < 10 := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 10) _)]
    have hn : 10 * 10 ^ (n - 1) = 10 ^ n := by
      cases n with
      | zero => exact absurd h.length_pos (Nat.lt_irrefl 0)
      | succ m => simp [pow_succ']
    rw [hn]; exact h.lt_pow
  rw [digit, Nat.mod_eq_of_lt h2]; exact h1

/-- For positive `n` and `x`, `HasDigits n x` is equivalent to `(Nat.digits 10 x).length = n`. -/
theorem hasDigits_iff_digits_length {n x : ℕ} (hn : 0 < n) (hx : 0 < x) :
    HasDigits n x ↔ (Nat.digits 10 x).length = n := by
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  rw [hasDigits_def, Nat.length_digits 10 x (by decide) hx0]
  refine ⟨fun ⟨_, hge, hlt⟩ ↦ ?_, fun h ↦ ⟨hn, ?_, ?_⟩⟩
  · have := Nat.le_log_of_pow_le (by decide : 1 < 10) hge
    have := Nat.log_lt_of_lt_pow hx0 hlt; omega
  · rw [show n - 1 = Nat.log 10 x by omega]; exact Nat.pow_log_le_self 10 hx0
  · rw [← h]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 10) x

/-- Reverse the first `n` base-10 digits of `x` (preserving fixed width `n`, including any
leading zeros). -/
def revDigits (n x : ℕ) : ℕ := ∑ i ∈ Finset.range n, digit x (n - 1 - i) * 10 ^ i
/-- Definitional unfolding of `revDigits`. -/
theorem revDigits_def (n x : ℕ) :
    revDigits n x = ∑ i ∈ Finset.range n, digit x (n - 1 - i) * 10 ^ i := by rfl

/-- Reverse the base-10 digits of `x` using its natural digit length `(Nat.digits 10 x).length`. -/
def revNum (x : ℕ) : ℕ := revDigits (Nat.digits 10 x).length x
/-- Definitional unfolding of `revNum`. -/
theorem revNum_def (x : ℕ) : revNum x = revDigits (Nat.digits 10 x).length x := by rfl

/-- The `n`-digit reversal of `x` is strictly less than `10 ^ n`. -/
theorem revDigits_lt_pow (n x : ℕ) : revDigits n x < 10 ^ n :=
  sum_mul_pow_lt_pow fun i _ ↦ digit_lt_ten x (n - 1 - i)

/-- The `i`-th base-10 digit of `revDigits n x` is `digit x (n - 1 - i)` for `i < n`. -/
theorem digit_revDigits {n x i : ℕ} (hi : i < n) :
    digit (revDigits n x) i = digit x (n - 1 - i) :=
  digit_sum_eq (fun k _ ↦ digit_lt_ten x (n - 1 - k)) hi

/-- Fixed-width digit reversal is an involution on numbers strictly less than `10 ^ n`. -/
theorem revDigits_revDigits {n x : ℕ} (hx : x < 10 ^ n) : revDigits n (revDigits n x) = x := by
  refine eq_of_digit_eq (revDigits_lt_pow n _) hx fun i hi ↦ ?_
  rw [digit_revDigits hi, digit_revDigits (by omega)]; congr 1; omega

private theorem ofDigits_eq_sum_range (l : List ℕ) :
    Nat.ofDigits 10 l = ∑ i ∈ Finset.range l.length, l.getD i 0 * 10 ^ i := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]; rw [Finset.mul_sum]
    have hshift : ∑ i ∈ Finset.range l.length, l.getD i 0 * 10 ^ (i + 1) =
        ∑ i ∈ Finset.range l.length, 10 * (l.getD i 0 * 10 ^ i) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ']; ring
    rw [hshift, add_comm]

/-- For an `n`-digit number `x`, `revDigits n x` coincides with `Nat.ofDigits 10` applied to the
reversed base-10 digit list of `x`. -/
theorem revDigits_eq_ofDigits_reverse {n x : ℕ} (h : HasDigits n x) :
    revDigits n x = Nat.ofDigits 10 (Nat.digits 10 x).reverse := by
  have hlen := (hasDigits_iff_digits_length h.length_pos h.pos).mp h
  rw [revDigits_def, ofDigits_eq_sum_range, List.length_reverse, hlen]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  have hrev_len : i < (Nat.digits 10 x).reverse.length := by simpa [hlen] using hi_lt
  have hsub_len : (Nat.digits 10 x).length - 1 - i < (Nat.digits 10 x).length := by omega
  have hget : (Nat.digits 10 x).reverse.getD i 0 =
      (Nat.digits 10 x).getD ((Nat.digits 10 x).length - 1 - i) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrev_len,
      List.getElem?_eq_getElem hsub_len, Option.getD_some, List.getElem_reverse]
  rw [hget, Nat.getD_digits x _ (by decide : 2 ≤ 10), hlen, digit_def]

/-- For an `n`-digit number `x`, `revDigits n x` equals `revNum x`. -/
theorem revDigits_eq_revNum_of_hasDigits {n x : ℕ} (h : HasDigits n x) :
    revDigits n x = revNum x := by
  rw [revNum_def, (hasDigits_iff_digits_length h.length_pos h.pos).mp h]

/-- Zero-width digit reversal is `0`. -/
@[simp, grind =] theorem revDigits_zero (x : ℕ) : revDigits 0 x = 0 := by simp [revDigits]
/-- One-digit reversal extracts the units digit. -/
theorem revDigits_one (x : ℕ) : revDigits 1 x = digit x 0 := by simp [revDigits]
/-- Explicit formula for 2-digit reversal. -/
theorem revDigits_two (x : ℕ) : revDigits 2 x = 10 * digit x 0 + digit x 1 := by
  simp only [revDigits, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; ring
/-- Explicit formula for 3-digit reversal. -/
theorem revDigits_three (x : ℕ) :
    revDigits 3 x = 100 * digit x 0 + 10 * digit x 1 + digit x 2 := by
  simp only [revDigits, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; ring
/-- Explicit formula for 4-digit reversal. -/
theorem revDigits_four (x : ℕ) :
    revDigits 4 x = 1000 * digit x 0 + 100 * digit x 1 + 10 * digit x 2 + digit x 3 := by
  simp only [revDigits, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; ring

private theorem digit_mul_pow_add {n z a i : ℕ} (hz : z < 10 ^ n) (ha : a < 10) :
    digit (a * 10 ^ n + z) i = if i < n then digit z i else if i = n then a else 0 := by
  split_ifs with hin hEq
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt hin))
    have hpow : 10 ^ n = 10 ^ i * 10 ^ (k + 1) := by
      have hsum : n = i + (k + 1) := by omega
      rw [hsum, pow_add]
    have hdiv : (a * 10 ^ n + z) / 10 ^ i = a * 10 ^ (k + 1) + z / 10 ^ i := by
      have heq : a * 10 ^ n + z = 10 ^ i * (a * 10 ^ (k + 1)) + z := by rw [hpow]; ring
      rw [heq, Nat.mul_add_div (pow_pos (by decide : 0 < 10) i)]
    have h10 : a * 10 ^ (k + 1) = 10 * (a * 10 ^ k) := by rw [pow_succ']; ring
    rw [digit_def, digit_def, hdiv, h10, Nat.mul_add_mod]
  · rw [hEq]
    have hdiv : (a * 10 ^ n + z) / 10 ^ n = a := by
      rw [mul_comm a (10 ^ n), Nat.mul_add_div (pow_pos (by decide : 0 < 10) n),
        Nat.div_eq_of_lt hz, add_zero]
    rw [digit_def, hdiv, Nat.mod_eq_of_lt ha]
  · have ha9 : a * 10 ^ n ≤ 9 * 10 ^ n := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp ha)
    have hsucc : 10 ^ (n + 1) ≤ 10 ^ i := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
    have hpow : 10 ^ (n + 1) = 10 * 10 ^ n := by rw [pow_succ']
    exact digit_eq_zero_of_lt_pow (by omega)

/-- Padding `x < 10 ^ n` on both ends with the same digit `a < 10` commutes with fixed-width
reversal. -/
theorem revDigits_pad_outer {n x a : ℕ} (hx : x < 10 ^ n) (ha : a < 10) :
    revDigits (n + 2) (a * 10 ^ (n + 1) + 10 * x + a) =
      a * 10 ^ (n + 1) + 10 * revDigits n x + a := by
  have hy_eq : a * 10 ^ (n + 1) + 10 * x + a = 10 * (a * 10 ^ n + x) + a := by rw [pow_succ']; ring
  have hrhs_eq : a * 10 ^ (n + 1) + 10 * revDigits n x + a =
      10 * (a * 10 ^ n + revDigits n x) + a := by rw [pow_succ']; ring
  have hrhs_lt : a * 10 ^ (n + 1) + 10 * revDigits n x + a < 10 ^ (n + 2) := by
    have hrev := revDigits_lt_pow n x
    have ha9 : a * 10 ^ (n + 1) ≤ 9 * 10 ^ (n + 1) :=
      Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp ha)
    have h1 : 10 ^ (n + 2) = 10 * 10 ^ (n + 1) := by rw [pow_succ']
    have h2 : 10 ^ (n + 1) = 10 * 10 ^ n := by rw [pow_succ']
    omega
  refine eq_of_digit_eq (revDigits_lt_pow (n + 2) _) hrhs_lt fun i hi ↦ ?_
  rw [digit_revDigits hi, hy_eq, hrhs_eq]
  cases i with
  | zero =>
    have hsub : n + 2 - 1 - 0 = n + 1 := by omega
    rw [hsub, digit_mul_ten_add_zero ha, digit_mul_ten_add_succ ha, digit_mul_pow_add hx ha]; simp
  | succ i =>
    rw [digit_mul_ten_add_succ ha, digit_mul_pow_add (revDigits_lt_pow n x) ha]
    by_cases hin : i < n
    · have hsub : n + 2 - 1 - (i + 1) = (n - 1 - i) + 1 := by omega
      have hlt' : n - 1 - i < n := by omega
      rw [hsub, digit_mul_ten_add_succ ha, digit_mul_pow_add hx ha]
      simp only [hlt', hin, ↓reduceIte, digit_revDigits hin]
    · have hi_eq : i = n := by omega
      have hsub : n + 2 - 1 - (i + 1) = 0 := by omega
      rw [hsub, digit_mul_ten_add_zero ha]; simp [hi_eq]

/-! ### Ball's algorithm and Ball's magic numbers -/

/-- The positive difference `|x - x'|` formed in Step 3 of Ball's algorithm at width `n`. -/
def ballDiff (n x : ℕ) : ℕ := Int.natAbs ((x : ℤ) - (revDigits n x : ℤ))
/-- Definitional unfolding of `ballDiff`. -/
theorem ballDiff_def (n x : ℕ) :
    ballDiff n x = Int.natAbs ((x : ℤ) - (revDigits n x : ℤ)) := by rfl

/-- The result `y + y'` of Ball's algorithm applied to `x` at width `n`, where `y = |x - x'|`. -/
def ballStep (n x : ℕ) : ℕ := ballDiff n x + revDigits n (ballDiff n x)
/-- Definitional unfolding of `ballStep`. -/
theorem ballStep_def (n x : ℕ) : ballStep n x = ballDiff n x + revDigits n (ballDiff n x) := by rfl

/-- `B` is a Ball magic number generated by a non-palindromic `n`-digit number (with `n ≥ 2`). -/
def IsBallMagicOfLen (n B : ℕ) : Prop :=
  ∃ x, 2 ≤ n ∧ HasDigits n x ∧ x ≠ revDigits n x ∧ ballStep n x = B
/-- Definitional unfolding of `IsBallMagicOfLen`. -/
theorem isBallMagicOfLen_def (n B : ℕ) :
    IsBallMagicOfLen n B ↔
      ∃ x, 2 ≤ n ∧ HasDigits n x ∧ x ≠ revDigits n x ∧ ballStep n x = B := Iff.rfl

/-- `B` is a Ball magic number (generated by some non-palindromic `n`-digit number with `n ≥ 2`). -/
def IsBallMagic (B : ℕ) : Prop := ∃ n, IsBallMagicOfLen n B
/-- Definitional unfolding of `IsBallMagic`. -/
theorem isBallMagic_def (B : ℕ) : IsBallMagic B ↔ ∃ n, IsBallMagicOfLen n B := Iff.rfl

/-- The finite set of all Ball magic numbers generated by non-palindromic `n`-digit numbers. -/
def ballMagicSet (n : ℕ) : Finset ℕ :=
  ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun x ↦ x ≠ revDigits n x)).image (ballStep n)
/-- Definitional unfolding of `ballMagicSet`. -/
theorem ballMagicSet_def (n : ℕ) :
    ballMagicSet n =
      ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun x ↦ x ≠ revDigits n x)).image
        (ballStep n) := by rfl

/-- The number of distinct Ball magic numbers generated by `n`-digit starting numbers. -/
def ballMagicCount (n : ℕ) : ℕ := (ballMagicSet n).card
/-- Definitional unfolding of `ballMagicCount`. -/
theorem ballMagicCount_def (n : ℕ) : ballMagicCount n = (ballMagicSet n).card := by rfl

/-- `ballDiff n` is invariant under `n`-digit reversal on numbers `< 10 ^ n`. -/
theorem ballDiff_symm {n x : ℕ} (hx : x < 10 ^ n) : ballDiff n (revDigits n x) = ballDiff n x := by
  rw [ballDiff, ballDiff, revDigits_revDigits hx]
  have hneg : ((revDigits n x : ℤ) - (x : ℤ)) = -((x : ℤ) - (revDigits n x : ℤ)) := by ring
  rw [hneg, Int.natAbs_neg]

/-- `ballStep n` is invariant under `n`-digit reversal on numbers `< 10 ^ n`. -/
theorem ballStep_symm {n x : ℕ} (hx : x < 10 ^ n) : ballStep n (revDigits n x) = ballStep n x := by
  rw [ballStep, ballStep, ballDiff_symm hx]

/-- When `x < 10 ^ n`, the Ball difference `ballDiff n x` is strictly less than `10 ^ n`. -/
theorem ballDiff_lt_pow {n x : ℕ} (hx : x < 10 ^ n) : ballDiff n x < 10 ^ n := by
  have hrev := revDigits_lt_pow n x; rw [ballDiff]; omega

/-- If `x ≠ revDigits n x`, then `ballDiff n x` is strictly positive. -/
theorem ballDiff_pos_of_ne {n x : ℕ} (h : x ≠ revDigits n x) : 0 < ballDiff n x := by
  rw [ballDiff]; omega

/-- Every Ball magic number of length `n` is strictly positive. -/
theorem IsBallMagicOfLen.pos {n B : ℕ} (h : IsBallMagicOfLen n B) : 0 < B := by
  rcases h with ⟨x, _, _, hne, rfl⟩
  exact Nat.add_pos_left (ballDiff_pos_of_ne hne) _
/-- Every Ball magic number is strictly positive. -/
theorem IsBallMagic.pos {B : ℕ} (h : IsBallMagic B) : 0 < B := by
  rcases h with ⟨_, hB⟩; exact hB.pos

/-- For `n ≥ 2`, membership in `ballMagicSet n` is equivalent to `IsBallMagicOfLen n B`. -/
theorem mem_ballMagicSet_iff {n B : ℕ} (hn : 2 ≤ n) :
    B ∈ ballMagicSet n ↔ IsBallMagicOfLen n B := by
  simp only [ballMagicSet, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico,
    IsBallMagicOfLen, HasDigits]
  exact ⟨fun ⟨x, ⟨⟨hge, hlt⟩, hne⟩, hB⟩ ↦ ⟨x, hn, ⟨by omega, hge, hlt⟩, hne, hB⟩,
    fun ⟨x, _, ⟨_, hge, hlt⟩, hne, hB⟩ ↦ ⟨x, ⟨⟨hge, hlt⟩, hne⟩, hB⟩⟩

/-- When `revDigits n x < x`, `ballDiff n x = x - revDigits n x`. -/
theorem ballDiff_eq_sub_of_lt {n x : ℕ} (h : revDigits n x < x) :
    ballDiff n x = x - revDigits n x := by rw [ballDiff]; omega
/-- When `revDigits n x < x`, `ballStep n x` equals `(x - x') + (x - x')'`. -/
theorem ballStep_eq_add_rev_of_lt {n x : ℕ} (h : revDigits n x < x) :
    ballStep n x = (x - revDigits n x) + revDigits n (x - revDigits n x) := by
  rw [ballStep, ballDiff_eq_sub_of_lt h]

/-- Every Ball magic number of length `n` is generated by some `n`-digit number strictly greater
than its `n`-digit reversal. -/
theorem isBallMagicOfLen_iff_exists_revDigits_lt {n B : ℕ} :
    IsBallMagicOfLen n B ↔
      ∃ x, 2 ≤ n ∧ HasDigits n x ∧ revDigits n x < x ∧ ballStep n x = B := by
  constructor
  · rintro ⟨x, hn, hx, hne, rfl⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨revDigits n x, hn,
        ⟨hx.length_pos, le_trans hx.pow_le (le_of_lt hlt), revDigits_lt_pow n x⟩,
        by rwa [revDigits_revDigits hx.lt_pow], ballStep_symm hx.lt_pow⟩
    · exact ⟨x, hn, hx, hgt, rfl⟩
  · rintro ⟨x, hn, hx, hlt, hB⟩; exact ⟨x, hn, hx, ne_of_gt hlt, hB⟩

/-- Concrete example of Ball's algorithm for `n = 2`, `x = 71`: `ballStep 2 71 = 99`. -/
theorem ballStep_two_71 : ballStep 2 71 = 99 := by decide
/-- Concrete example of Ball's algorithm for `n = 3`, `x = 843`: `ballStep 3 843 = 1089`. -/
theorem ballStep_three_843 : ballStep 3 843 = 1089 := by decide
/-- `99` is a Ball magic number (generated by `71`). -/
theorem isBallMagic_99 : IsBallMagic 99 :=
  ⟨2, 71, le_rfl, ⟨by decide, by decide, by decide⟩, by decide, ballStep_two_71⟩
/-- `1089` is a Ball magic number (generated by `843`). -/
theorem isBallMagic_1089 : IsBallMagic 1089 :=
  ⟨3, 843, by decide, ⟨by decide, by decide, by decide⟩, by decide, ballStep_three_843⟩

/-! ### MSB base-10 decoding, borrow codes, Webster symmetry, and extended codes -/

/-- Decode a most-significant-digit-first list of base-10 digits to a natural number. -/
def fromDigitsMSB (l : List ℕ) : ℕ := Nat.ofDigits 10 l.reverse
/-- Definitional unfolding of `fromDigitsMSB`. -/
theorem fromDigitsMSB_def (l : List ℕ) : fromDigitsMSB l = Nat.ofDigits 10 l.reverse := by rfl

/-- Decoding the empty digit list yields `0`. -/
@[simp, grind =] theorem fromDigitsMSB_nil : fromDigitsMSB [] = 0 := by simp [fromDigitsMSB]
/-- Decoding a singleton digit list yields its single entry. -/
@[simp, grind =] theorem fromDigitsMSB_singleton (d : ℕ) : fromDigitsMSB [d] = d := by
  simp [fromDigitsMSB]

/-- Appending a single digit on the right shifts by `10` and adds the digit. -/
@[simp, grind =]
theorem fromDigitsMSB_append_singleton (l : List ℕ) (d : ℕ) :
    fromDigitsMSB (l ++ [d]) = 10 * fromDigitsMSB l + d := by
  rw [fromDigitsMSB, fromDigitsMSB, List.reverse_append, List.reverse_singleton,
    List.singleton_append, Nat.ofDigits_cons, add_comm]

/-- Concatenating two MSB digit lists shifts the left part by `10 ^ l₂.length`. -/
theorem fromDigitsMSB_append (l₁ l₂ : List ℕ) :
    fromDigitsMSB (l₁ ++ l₂) = fromDigitsMSB l₁ * 10 ^ l₂.length + fromDigitsMSB l₂ := by
  induction l₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton l₂ d ih =>
    rw [← List.append_assoc, fromDigitsMSB_append_singleton, ih, fromDigitsMSB_append_singleton,
      List.length_append, List.length_singleton, pow_succ]; ring

/-- Prepending a most-significant digit `d` adds `d * 10 ^ l.length`. -/
theorem fromDigitsMSB_cons (d : ℕ) (l : List ℕ) :
    fromDigitsMSB (d :: l) = d * 10 ^ l.length + fromDigitsMSB l := by
  simpa using fromDigitsMSB_append [d] l

/-- Express `fromDigitsMSB l` as a base-10 weighted sum over `Finset.range l.length`. -/
theorem fromDigitsMSB_eq_sum (l : List ℕ) :
    fromDigitsMSB l = ∑ i ∈ Finset.range l.length, l.getD (l.length - 1 - i) 0 * 10 ^ i := by
  rw [fromDigitsMSB, ofDigits_eq_sum_range, List.length_reverse]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < l.length := Finset.mem_range.mp hi
  have hrev_lt : i < l.reverse.length := by simpa using hi_lt
  have hsub_lt : l.length - 1 - i < l.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrev_lt,
    List.getElem?_eq_getElem hsub_lt, Option.getD_some, List.getElem_reverse]

/-- Decoding a list of zeros yields `0`. -/
@[simp, grind =]
theorem fromDigitsMSB_replicate_zero (k : ℕ) : fromDigitsMSB (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, fromDigitsMSB_cons, ih]; simp

/-- Leading zeros do not change the MSB base-10 value. -/
@[simp, grind =]
theorem fromDigitsMSB_replicate_zero_append (k : ℕ) (l : List ℕ) :
    fromDigitsMSB (List.replicate k 0 ++ l) = fromDigitsMSB l := by
  rw [fromDigitsMSB_append, fromDigitsMSB_replicate_zero, zero_mul, zero_add]

/-- Trailing zeros multiply the MSB base-10 value by `10 ^ k`. -/
@[simp, grind =]
theorem fromDigitsMSB_append_replicate_zero (l : List ℕ) (k : ℕ) :
    fromDigitsMSB (l ++ List.replicate k 0) = fromDigitsMSB l * 10 ^ k := by
  rw [fromDigitsMSB_append, fromDigitsMSB_replicate_zero, List.length_replicate, add_zero]

/-- If every entry of `l` is `< 10`, then `fromDigitsMSB l < 10 ^ l.length`. -/
theorem fromDigitsMSB_lt_pow {l : List ℕ} (hl : ∀ d ∈ l, d < 10) :
    fromDigitsMSB l < 10 ^ l.length := by
  rw [fromDigitsMSB_eq_sum]
  refine sum_mul_pow_lt_pow fun i hi ↦ ?_
  have hsub : l.length - 1 - i < l.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsub, Option.getD_some]
  exact hl _ (List.getElem_mem hsub)

/-- For a valid base-10 digit list `l`, the `i`-th base-10 digit of `fromDigitsMSB l` is
`l[l.length - 1 - i]`. -/
theorem digit_fromDigitsMSB {l : List ℕ} (hl : ∀ d ∈ l, d < 10) {i : ℕ} (hi : i < l.length) :
    digit (fromDigitsMSB l) i = l[l.length - 1 - i] := by
  rw [fromDigitsMSB_eq_sum]
  have hlt : ∀ k < l.length, l.getD (l.length - 1 - k) 0 < 10 := fun k hk ↦ by
    have hsub : l.length - 1 - k < l.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsub, Option.getD_some]
    exact hl _ (List.getElem_mem hsub)
  rw [digit_sum_eq hlt hi]
  have hsub : l.length - 1 - i < l.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsub, Option.getD_some]

/-- For a valid base-10 digit list `l`, reversing the fixed-width digits of `fromDigitsMSB l`
matches `fromDigitsMSB l.reverse`. -/
theorem fromDigitsMSB_rev_eq_revDigits {l : List ℕ} (hl : ∀ d ∈ l, d < 10) :
    revDigits l.length (fromDigitsMSB l) = fromDigitsMSB l.reverse := by
  have hrev_lt : ∀ d ∈ l.reverse, d < 10 := fun d hd ↦ hl d (List.mem_reverse.mp hd)
  refine eq_of_digit_eq (revDigits_lt_pow l.length _)
    (by simpa [List.length_reverse] using fromDigitsMSB_lt_pow hrev_lt) fun i hi ↦ ?_
  rw [digit_revDigits hi, digit_fromDigitsMSB hl (by omega),
    digit_fromDigitsMSB hrev_lt (by simpa using hi), List.getElem_reverse]
  congr 1; simp only [List.length_reverse]

/-- A non-empty valid base-10 digit list with positive leading digit `d` has exact digit length
`l.length + 1`. -/
theorem hasDigits_fromDigitsMSB_cons {d : ℕ} {l : List ℕ} (hd0 : 0 < d) (hd : d < 10)
    (hl : ∀ x ∈ l, x < 10) : HasDigits (l.length + 1) (fromDigitsMSB (d :: l)) := by
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · rw [Nat.add_sub_cancel, fromDigitsMSB_cons]
    exact le_trans (by simpa using Nat.mul_le_mul_right (10 ^ l.length) hd0) (Nat.le_add_right _ _)
  · have hall : ∀ x ∈ d :: l, x < 10 := fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hd
      · exact hl x hx'
    simpa using fromDigitsMSB_lt_pow hall

/-- The borrow sequence `z_i ∈ {0, 1}` arising in column-by-column subtraction `x - x'` at
index bound `n` (for an `(n + 1)`-digit number `x = a_n ... a_0`). -/
def borrowSeq (n x : ℕ) : ℕ → ℕ
  | 0 => if digit x 0 < digit x n then 1 else 0
  | i + 1 =>
    if (digit x (i + 1) : ℤ) - (digit x (n - (i + 1)) : ℤ) - (borrowSeq n x i : ℤ) < 0
    then 1 else 0
/-- Initial value `z_0` of the borrow sequence. -/
theorem borrowSeq_zero (n x : ℕ) :
    borrowSeq n x 0 = if digit x 0 < digit x n then 1 else 0 := by rfl
/-- Recursive step `z_{i + 1}` of the borrow sequence. -/
theorem borrowSeq_succ (n x i : ℕ) :
    borrowSeq n x (i + 1) =
      if (digit x (i + 1) : ℤ) - (digit x (n - (i + 1)) : ℤ) - (borrowSeq n x i : ℤ) < 0
      then 1 else 0 := by rfl

/-- Every entry of `borrowSeq` is at most `1`. -/
theorem borrowSeq_le_one (n x i : ℕ) : borrowSeq n x i ≤ 1 := by
  cases i with
  | zero => rw [borrowSeq_zero]; split_ifs <;> omega
  | succ i => rw [borrowSeq_succ]; split_ifs <;> omega

/-- Every entry of `borrowSeq` is either `0` or `1`. -/
theorem borrowSeq_eq_zero_or_one (n x i : ℕ) : borrowSeq n x i = 0 ∨ borrowSeq n x i = 1 := by
  have h := borrowSeq_le_one n x i; omega

/-- If `digit x 0 < digit x n`, then the initial borrow `z_0` equals `1`. -/
theorem borrowSeq_zero_of_lt {n x : ℕ} (h : digit x 0 < digit x n) : borrowSeq n x 0 = 1 := by
  rw [borrowSeq_zero, ite_eq_left_iff]; exact fun hnot ↦ absurd h hnot

/-- If `1 ≤ n` and `digit x 0 < digit x n`, then the final borrow `z_n` equals `0`. -/
theorem borrowSeq_last_of_lt {n x : ℕ} (hn : 1 ≤ n) (h : digit x 0 < digit x n) :
    borrowSeq n x n = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have hbm := borrowSeq_le_one (m + 1) x m
    rw [borrowSeq_succ, Nat.sub_self, ite_eq_right_iff]; intro hneg; omega

private theorem borrowSeq_diff_digit_bounds (n x i : ℕ) :
    let d := (digit x i : ℤ) - (digit x (n - i) : ℤ) -
      (if i = 0 then 0 else (borrowSeq n x (i - 1) : ℤ)) + 10 * (borrowSeq n x i : ℤ)
    0 ≤ d ∧ d < 10 := by
  cases i with
  | zero =>
    have h1 := digit_lt_ten x 0; have h2 := digit_lt_ten x n
    simp only [borrowSeq_zero, ↓reduceIte, Nat.sub_zero, sub_zero]; split_ifs <;> omega
  | succ i =>
    have h1 := digit_lt_ten x (i + 1); have h2 := digit_lt_ten x (n - (i + 1))
    have hb := borrowSeq_le_one n x i
    simp only [borrowSeq_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    split_ifs <;> omega

/-- Each borrow-adjusted subtraction digit `a_i - a_{n - i} - z_{i - 1} + 10 * z_i` is
non-negative (with `z_{-1} = 0`). -/
theorem borrowSeq_diff_digit_nonneg (n x i : ℕ) :
    0 ≤ (digit x i : ℤ) - (digit x (n - i) : ℤ) -
      (if i = 0 then 0 else (borrowSeq n x (i - 1) : ℤ)) + 10 * (borrowSeq n x i : ℤ) :=
  (borrowSeq_diff_digit_bounds n x i).1

/-- Each borrow-adjusted subtraction digit `a_i - a_{n - i} - z_{i - 1} + 10 * z_i` is strictly
less than `10` (with `z_{-1} = 0`). -/
theorem borrowSeq_diff_digit_lt_ten (n x i : ℕ) :
    (digit x i : ℤ) - (digit x (n - i) : ℤ) -
      (if i = 0 then 0 else (borrowSeq n x (i - 1) : ℤ)) + 10 * (borrowSeq n x i : ℤ) < 10 :=
  (borrowSeq_diff_digit_bounds n x i).2

/-- The `(n + 1)`-element borrow code list `[z_0, z_1, ..., z_n]` associated to `x`. -/
def borrowCodeList (n x : ℕ) : List ℕ := List.ofFn (fun i : Fin (n + 1) ↦ borrowSeq n x i.val)
/-- Definitional unfolding of `borrowCodeList`. -/
theorem borrowCodeList_def (n x : ℕ) :
    borrowCodeList n x = List.ofFn (fun i : Fin (n + 1) ↦ borrowSeq n x i.val) := by rfl

/-- The `n`-element truncated borrow code list `[z_0, z_1, ..., z_{n - 1}]` associated to `x`. -/
def truncCodeList (n x : ℕ) : List ℕ := List.ofFn (fun i : Fin n ↦ borrowSeq n x i.val)
/-- Definitional unfolding of `truncCodeList`. -/
theorem truncCodeList_def (n x : ℕ) :
    truncCodeList n x = List.ofFn (fun i : Fin n ↦ borrowSeq n x i.val) := by rfl

/-- The decimal borrow code `Z_{n + 1} = z_0 z_1 ... z_n` associated to `x`. -/
def borrowCode (n x : ℕ) : ℕ := fromDigitsMSB (borrowCodeList n x)
/-- Definitional unfolding of `borrowCode`. -/
theorem borrowCode_def (n x : ℕ) : borrowCode n x = fromDigitsMSB (borrowCodeList n x) := by rfl

/-- The decimal truncated borrow code `Z_{\overline{n + 1}} = z_0 ... z_{n - 1}` associated
to `x`. -/
def truncCode (n x : ℕ) : ℕ := fromDigitsMSB (truncCodeList n x)
/-- Definitional unfolding of `truncCode`. -/
theorem truncCode_def (n x : ℕ) : truncCode n x = fromDigitsMSB (truncCodeList n x) := by rfl

/-- The length of `borrowCodeList n x` is `n + 1`. -/
@[simp, grind =] theorem length_borrowCodeList (n x : ℕ) : (borrowCodeList n x).length = n + 1 := by
  simp [borrowCodeList]
/-- The length of `truncCodeList n x` is `n`. -/
@[simp, grind =] theorem length_truncCodeList (n x : ℕ) : (truncCodeList n x).length = n := by
  simp [truncCodeList]
/-- Indexing into `borrowCodeList n x` recovers `borrowSeq n x i`. -/
@[simp, grind =]
theorem getElem_borrowCodeList (n x i : ℕ) (hi : i < (borrowCodeList n x).length) :
    (borrowCodeList n x)[i] = borrowSeq n x i := by simp only [borrowCodeList, List.getElem_ofFn]
/-- Indexing into `truncCodeList n x` recovers `borrowSeq n x i`. -/
@[simp, grind =]
theorem getElem_truncCodeList (n x i : ℕ) (hi : i < (truncCodeList n x).length) :
    (truncCodeList n x)[i] = borrowSeq n x i := by simp only [truncCodeList, List.getElem_ofFn]

/-- Optional indexing into `borrowCodeList n x` for `i ≤ n`. -/
theorem getElem?_borrowCodeList {n x i : ℕ} (hi : i ≤ n) :
    (borrowCodeList n x)[i]? = some (borrowSeq n x i) := by
  have hlt : i < (borrowCodeList n x).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt, getElem_borrowCodeList]

/-- Optional indexing into `truncCodeList n x` for `i < n`. -/
theorem getElem?_truncCodeList {n x i : ℕ} (hi : i < n) :
    (truncCodeList n x)[i]? = some (borrowSeq n x i) := by
  have hlt : i < (truncCodeList n x).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt, getElem_truncCodeList]

/-- `borrowCodeList n x` is `truncCodeList n x` followed by the final borrow `borrowSeq n x n`. -/
theorem borrowCodeList_eq_truncCodeList_append (n x : ℕ) :
    borrowCodeList n x = truncCodeList n x ++ [borrowSeq n x n] := by
  rw [borrowCodeList, truncCodeList, List.ofFn_succ']; simp

/-- Dropping the last entry of `borrowCodeList n x` yields `truncCodeList n x`. -/
@[simp, grind =]
theorem dropLast_borrowCodeList (n x : ℕ) :
    (borrowCodeList n x).dropLast = truncCodeList n x := by
  rw [borrowCodeList_eq_truncCodeList_append, List.dropLast_concat]

/-- When the final borrow `borrowSeq n x n` is `0`, `borrowCode n x = 10 * truncCode n x`. -/
theorem borrowCode_eq_ten_mul_truncCode {n x : ℕ} (h : borrowSeq n x n = 0) :
    borrowCode n x = 10 * truncCode n x := by
  rw [borrowCode, truncCode, borrowCodeList_eq_truncCodeList_append,
    fromDigitsMSB_append_singleton, h, add_zero]

/-- A list `z` is a borrow code list if it arises as `borrowCodeList (z.length - 1) x` for some
`z.length`-digit number `x` (with `z.length ≥ 2`) whose leading digit exceeds its units digit. -/
def IsCodeList (z : List ℕ) : Prop :=
  ∃ x, 2 ≤ z.length ∧ HasDigits z.length x ∧
    digit x 0 < digit x (z.length - 1) ∧ borrowCodeList (z.length - 1) x = z
/-- Definitional unfolding of `IsCodeList`. -/
theorem isCodeList_def (z : List ℕ) :
    IsCodeList z ↔
      ∃ x, 2 ≤ z.length ∧ HasDigits z.length x ∧
        digit x 0 < digit x (z.length - 1) ∧ borrowCodeList (z.length - 1) x = z := Iff.rfl

/-- Webster's characterization of borrow code lists: binary lists of length `≥ 2` starting with `1`,
ending with `0`, and satisfying the symmetry implications for all `0 ≤ i < z.length - 1`. -/
def IsWebsterCode (z : List ℕ) : Prop :=
  2 ≤ z.length ∧ (∀ d ∈ z, d = 0 ∨ d = 1) ∧ z[0]? = some 1 ∧ z[z.length - 1]? = some 0 ∧
  (∀ i, i + 1 < z.length → z[i + 1]? = some 1 → z[i]? = some 0 →
    z[z.length - 1 - i - 1]? = some 0) ∧
  (∀ i, i + 1 < z.length → z[i + 1]? = some 0 → z[i]? = some 1 →
    z[z.length - 1 - i - 1]? = some 1)
/-- Definitional unfolding of `IsWebsterCode`. -/
theorem isWebsterCode_def (z : List ℕ) :
    IsWebsterCode z ↔
      2 ≤ z.length ∧ (∀ d ∈ z, d = 0 ∨ d = 1) ∧ z[0]? = some 1 ∧ z[z.length - 1]? = some 0 ∧
      (∀ i, i + 1 < z.length → z[i + 1]? = some 1 → z[i]? = some 0 →
        z[z.length - 1 - i - 1]? = some 0) ∧
      (∀ i, i + 1 < z.length → z[i + 1]? = some 0 → z[i]? = some 1 →
        z[z.length - 1 - i - 1]? = some 1) := Iff.rfl

/-- The restricted symmetry condition literally stated in Costa and Santos, quantifying over
`1 ≤ i` and `i + 1 < z.length` (omitting `i = 0`). -/
def IsPaperSymCode (z : List ℕ) : Prop :=
  2 ≤ z.length ∧ (∀ d ∈ z, d = 0 ∨ d = 1) ∧ z[0]? = some 1 ∧ z[z.length - 1]? = some 0 ∧
  (∀ i, 1 ≤ i → i + 1 < z.length → z[i + 1]? = some 1 → z[i]? = some 0 →
    z[z.length - 1 - i - 1]? = some 0) ∧
  (∀ i, 1 ≤ i → i + 1 < z.length → z[i + 1]? = some 0 → z[i]? = some 1 →
    z[z.length - 1 - i - 1]? = some 1)
/-- Definitional unfolding of `IsPaperSymCode`. -/
theorem isPaperSymCode_def (z : List ℕ) :
    IsPaperSymCode z ↔
      2 ≤ z.length ∧ (∀ d ∈ z, d = 0 ∨ d = 1) ∧ z[0]? = some 1 ∧ z[z.length - 1]? = some 0 ∧
      (∀ i, 1 ≤ i → i + 1 < z.length → z[i + 1]? = some 1 → z[i]? = some 0 →
        z[z.length - 1 - i - 1]? = some 0) ∧
      (∀ i, 1 ≤ i → i + 1 < z.length → z[i + 1]? = some 0 → z[i]? = some 1 →
        z[z.length - 1 - i - 1]? = some 1) := Iff.rfl

/-- Every Webster code satisfies the restricted symmetry condition `IsPaperSymCode`. -/
theorem IsWebsterCode.isPaperSymCode {z : List ℕ} (h : IsWebsterCode z) : IsPaperSymCode z :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun i _ hi h1 h0 ↦ h.2.2.2.2.1 i hi h1 h0,
    fun i _ hi h0 h1 ↦ h.2.2.2.2.2 i hi h0 h1⟩

/-- A natural number `Z` is a code if it is the base-10 MSB decoding of some code list. -/
def IsCode (Z : ℕ) : Prop := ∃ z, IsCodeList z ∧ fromDigitsMSB z = Z
/-- Definitional unfolding of `IsCode`. -/
theorem isCode_def (Z : ℕ) : IsCode Z ↔ ∃ z, IsCodeList z ∧ fromDigitsMSB z = Z := Iff.rfl

/-- A natural number `T` is a truncated code if it is the base-10 MSB decoding of `z.dropLast`
for some code list `z`. -/
def IsTruncatedCode (T : ℕ) : Prop := ∃ z, IsCodeList z ∧ fromDigitsMSB z.dropLast = T
/-- Definitional unfolding of `IsTruncatedCode`. -/
theorem isTruncatedCode_def (T : ℕ) :
    IsTruncatedCode T ↔ ∃ z, IsCodeList z ∧ fromDigitsMSB z.dropLast = T := Iff.rfl

/-- An extended code list is obtained by padding a code list symmetrically with `j` zeros on both
ends. -/
def IsExtendedCodeList (z : List ℕ) : Prop :=
  ∃ j c, IsCodeList c ∧ z = List.replicate j 0 ++ c ++ List.replicate j 0
/-- Definitional unfolding of `IsExtendedCodeList`. -/
theorem isExtendedCodeList_def (z : List ℕ) :
    IsExtendedCodeList z ↔
      ∃ j c, IsCodeList c ∧ z = List.replicate j 0 ++ c ++ List.replicate j 0 := Iff.rfl

/-- A natural number `E` is an extended code if it is the base-10 MSB decoding of some extended
code list. -/
def IsExtendedCode (E : ℕ) : Prop := ∃ z, IsExtendedCodeList z ∧ fromDigitsMSB z = E
/-- Definitional unfolding of `IsExtendedCode`. -/
theorem isExtendedCode_def (E : ℕ) :
    IsExtendedCode E ↔ ∃ z, IsExtendedCodeList z ∧ fromDigitsMSB z = E := Iff.rfl

/-- A natural number is an extended code if and only if it equals `10 ^ j * fromDigitsMSB c` for
some `j : ℕ` and code list `c`. -/
@[grind =]
theorem isExtendedCode_iff (E : ℕ) :
    IsExtendedCode E ↔ ∃ j c, IsCodeList c ∧ E = 10 ^ j * fromDigitsMSB c := by
  constructor
  · rintro ⟨z, ⟨j, c, hc, rfl⟩, rfl⟩; refine ⟨j, c, hc, ?_⟩
    rw [fromDigitsMSB_append_replicate_zero, fromDigitsMSB_replicate_zero_append, mul_comm]
  · rintro ⟨j, c, hc, rfl⟩
    refine ⟨List.replicate j 0 ++ c ++ List.replicate j 0, ⟨j, c, hc, rfl⟩, ?_⟩
    rw [fromDigitsMSB_append_replicate_zero, fromDigitsMSB_replicate_zero_append, mul_comm]

/-- Every code is an extended code (with `j = 0` outer zeros). -/
theorem IsCode.isExtendedCode {Z : ℕ} (h : IsCode Z) : IsExtendedCode Z := by
  rcases h with ⟨c, hc, rfl⟩; rw [isExtendedCode_iff]; exact ⟨0, c, hc, by simp⟩

/-! ### Undulating numbers `uz(n)` -/

/-- The `n`-digit MSB list `[1, 0, 1, 0, ...]` of the `n`-th undulating number. -/
def undulatingDigits (n : ℕ) : List ℕ := List.ofFn (fun i : Fin n ↦ if Even i.val then 1 else 0)
/-- Definitional unfolding of `undulatingDigits`. -/
theorem undulatingDigits_def (n : ℕ) :
    undulatingDigits n = List.ofFn (fun i : Fin n ↦ if Even i.val then 1 else 0) := by rfl

/-- The `n`-th undulating number `uz(n)`, starting with `1` and alternating `0` and `1`. -/
def undulating (n : ℕ) : ℕ := fromDigitsMSB (undulatingDigits n)
/-- Definitional unfolding of `undulating`. -/
theorem undulating_def (n : ℕ) : undulating n = fromDigitsMSB (undulatingDigits n) := by rfl

/-- The set `UZ` of all undulating numbers `uz(n)` for `n ≥ 1`. -/
def undulatingSet : Set ℕ := {x | ∃ n ≥ 1, x = undulating n}
/-- Definitional unfolding of `undulatingSet`. -/
theorem undulatingSet_def (x : ℕ) : x ∈ undulatingSet ↔ ∃ n ≥ 1, x = undulating n := Iff.rfl

/-- The length of `undulatingDigits n` is `n`. -/
@[simp, grind =] theorem length_undulatingDigits (n : ℕ) : (undulatingDigits n).length = n := by
  simp [undulatingDigits]
/-- The `i`-th entry of `undulatingDigits n` is `1` when `i` is even and `0` otherwise. -/
@[simp, grind =]
theorem getElem_undulatingDigits (n i : ℕ) (hi : i < (undulatingDigits n).length) :
    (undulatingDigits n)[i] = if Even i then 1 else 0 := by simp [undulatingDigits]

/-- Appending the next alternating digit extends `undulatingDigits n` to `undulatingDigits (n + 1)`.
-/
theorem undulatingDigits_succ (n : ℕ) :
    undulatingDigits (n + 1) = undulatingDigits n ++ [if Even n then 1 else 0] := by
  rw [undulatingDigits, undulatingDigits, List.ofFn_succ']; simp

/-- Recurrence `uz(n + 1) = 10 * uz(n) + (if Even n then 1 else 0)`. -/
theorem undulating_succ (n : ℕ) :
    undulating (n + 1) = 10 * undulating n + if Even n then 1 else 0 := by
  rw [undulating, undulating, undulatingDigits_succ, fromDigitsMSB_append_singleton]

/-- `uz(0) = 0`. -/
@[simp, grind =] theorem undulating_zero : undulating 0 = 0 := by
  simp [undulating, undulatingDigits]
/-- `uz(1) = 1`. -/
@[simp, grind =] theorem undulating_one : undulating 1 = 1 := by
  rw [undulating_succ, undulating_zero]; simp
/-- `uz(2) = 10`. -/
theorem undulating_two : undulating 2 = 10 := by rw [undulating_succ, undulating_one]; decide
/-- `uz(3) = 101`. -/
theorem undulating_three : undulating 3 = 101 := by rw [undulating_succ, undulating_two]; decide
/-- `uz(4) = 1010`. -/
theorem undulating_four : undulating 4 = 1010 := by rw [undulating_succ, undulating_three]; decide
/-- `uz(5) = 10101`. -/
theorem undulating_five : undulating 5 = 10101 := by rw [undulating_succ, undulating_four]; decide
/-- `uz(11) = 10101010101`. -/
theorem undulating_eleven : undulating 11 = 10101010101 := by
  simp only [undulating_succ]; decide

/-! ### Permultiples, reverse divisors, and the `9`- and `4`-multiplier families -/

/-- Positive integers `x` and `y` form a permultiple pair if their base-10 digit lists are
permutations of one another and one divides the other. -/
def IsPermultiple (x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ (Nat.digits 10 x).Perm (Nat.digits 10 y) ∧ (x ∣ y ∨ y ∣ x)
/-- Definitional unfolding of `IsPermultiple`. -/
theorem isPermultiple_def (x y : ℕ) :
    IsPermultiple x y ↔
      0 < x ∧ 0 < y ∧ (Nat.digits 10 x).Perm (Nat.digits 10 y) ∧ (x ∣ y ∨ y ∣ x) := Iff.rfl

/-- Being a permultiple pair is symmetric. -/
theorem IsPermultiple.symm {x y : ℕ} (h : IsPermultiple x y) : IsPermultiple y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- `x` is a reverse divisor with multiplier `k` (`1 < k < 10`) if `x` is a non-palindromic
`n`-digit number (`n ≥ 2`) satisfying `x' = k * x`. -/
def IsReverseDivisorWith (k x : ℕ) : Prop :=
  ∃ n, 2 ≤ n ∧ HasDigits n x ∧ x ≠ revDigits n x ∧ 1 < k ∧ k < 10 ∧ revDigits n x = k * x
/-- Definitional unfolding of `IsReverseDivisorWith`. -/
theorem isReverseDivisorWith_def (k x : ℕ) :
    IsReverseDivisorWith k x ↔
      ∃ n, 2 ≤ n ∧ HasDigits n x ∧ x ≠ revDigits n x ∧ 1 < k ∧ k < 10 ∧
        revDigits n x = k * x := Iff.rfl

/-- `x` is a reverse divisor if `IsReverseDivisorWith k x` holds for some `k`. -/
def IsReverseDivisor (x : ℕ) : Prop := ∃ k, IsReverseDivisorWith k x
/-- Definitional unfolding of `IsReverseDivisor`. -/
theorem isReverseDivisor_def (x : ℕ) : IsReverseDivisor x ↔ ∃ k, IsReverseDivisorWith k x :=
  Iff.rfl

/-- Any reverse divisor with a given multiplier `k` is a reverse divisor. -/
theorem IsReverseDivisorWith.isReverseDivisor {k x : ℕ} (h : IsReverseDivisorWith k x) :
    IsReverseDivisor x := ⟨k, h⟩

/-- The MSB digit list `[1, 0, 9, ..., 9, 8, 9]` of length `n` (for `n ≥ 4`) in the `9`-multiplier
reverse-divisor family. -/
def nineFamilyDigits (n : ℕ) : List ℕ := [1, 0] ++ List.replicate (n - 4) 9 ++ [8, 9]
/-- Definitional unfolding of `nineFamilyDigits`. -/
theorem nineFamilyDigits_def (n : ℕ) :
    nineFamilyDigits n = [1, 0] ++ List.replicate (n - 4) 9 ++ [8, 9] := by rfl

/-- The MSB digit list `[9, 8, 9, ..., 9, 0, 1]` of length `n` (for `n ≥ 4`), the reverse of
`nineFamilyDigits n`. -/
def nineFamilyRevDigits (n : ℕ) : List ℕ := [9, 8] ++ List.replicate (n - 4) 9 ++ [0, 1]
/-- Definitional unfolding of `nineFamilyRevDigits`. -/
theorem nineFamilyRevDigits_def (n : ℕ) :
    nineFamilyRevDigits n = [9, 8] ++ List.replicate (n - 4) 9 ++ [0, 1] := by rfl

/-- The MSB digit list `[2, 1, 9, ..., 9, 7, 8]` of length `n` (for `n ≥ 4`) in the `4`-multiplier
reverse-divisor family. -/
def fourFamilyDigits (n : ℕ) : List ℕ := [2, 1] ++ List.replicate (n - 4) 9 ++ [7, 8]
/-- Definitional unfolding of `fourFamilyDigits`. -/
theorem fourFamilyDigits_def (n : ℕ) :
    fourFamilyDigits n = [2, 1] ++ List.replicate (n - 4) 9 ++ [7, 8] := by rfl

/-- The MSB digit list `[8, 7, 9, ..., 9, 1, 2]` of length `n` (for `n ≥ 4`), the reverse of
`fourFamilyDigits n`. -/
def fourFamilyRevDigits (n : ℕ) : List ℕ := [8, 7] ++ List.replicate (n - 4) 9 ++ [1, 2]
/-- Definitional unfolding of `fourFamilyRevDigits`. -/
theorem fourFamilyRevDigits_def (n : ℕ) :
    fourFamilyRevDigits n = [8, 7] ++ List.replicate (n - 4) 9 ++ [1, 2] := by rfl

/-- Reversing `nineFamilyDigits n` yields `nineFamilyRevDigits n`. -/
@[simp, grind =]
theorem nineFamilyDigits_reverse (n : ℕ) :
    (nineFamilyDigits n).reverse = nineFamilyRevDigits n := by
  simp [nineFamilyDigits, nineFamilyRevDigits, List.append_assoc]
/-- Reversing `fourFamilyDigits n` yields `fourFamilyRevDigits n`. -/
@[simp, grind =]
theorem fourFamilyDigits_reverse (n : ℕ) :
    (fourFamilyDigits n).reverse = fourFamilyRevDigits n := by
  simp [fourFamilyDigits, fourFamilyRevDigits, List.append_assoc]

/-- For `n ≥ 4`, `nineFamilyDigits n` has length `n`. -/
theorem length_nineFamilyDigits {n : ℕ} (hn : 4 ≤ n) : (nineFamilyDigits n).length = n := by
  simp [nineFamilyDigits]; omega
/-- For `n ≥ 4`, `nineFamilyRevDigits n` has length `n`. -/
theorem length_nineFamilyRevDigits {n : ℕ} (hn : 4 ≤ n) : (nineFamilyRevDigits n).length = n := by
  simp [nineFamilyRevDigits]; omega
/-- For `n ≥ 4`, `fourFamilyDigits n` has length `n`. -/
theorem length_fourFamilyDigits {n : ℕ} (hn : 4 ≤ n) : (fourFamilyDigits n).length = n := by
  simp [fourFamilyDigits]; omega
/-- For `n ≥ 4`, `fourFamilyRevDigits n` has length `n`. -/
theorem length_fourFamilyRevDigits {n : ℕ} (hn : 4 ≤ n) : (fourFamilyRevDigits n).length = n := by
  simp [fourFamilyRevDigits]; omega

/-- Every digit in `nineFamilyDigits n` is strictly less than `10`. -/
theorem nineFamilyDigits_lt_ten {n d : ℕ} (hd : d ∈ nineFamilyDigits n) : d < 10 := by
  simp only [nineFamilyDigits, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hd
  rcases hd with ((rfl | rfl) | ⟨_, rfl⟩) | (rfl | rfl) <;> decide
/-- Every digit in `nineFamilyRevDigits n` is strictly less than `10`. -/
theorem nineFamilyRevDigits_lt_ten {n d : ℕ} (hd : d ∈ nineFamilyRevDigits n) : d < 10 :=
  nineFamilyDigits_lt_ten (List.mem_reverse.mp (nineFamilyDigits_reverse n ▸ hd))
/-- Every digit in `fourFamilyDigits n` is strictly less than `10`. -/
theorem fourFamilyDigits_lt_ten {n d : ℕ} (hd : d ∈ fourFamilyDigits n) : d < 10 := by
  simp only [fourFamilyDigits, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hd
  rcases hd with ((rfl | rfl) | ⟨_, rfl⟩) | (rfl | rfl) <;> decide
/-- Every digit in `fourFamilyRevDigits n` is strictly less than `10`. -/
theorem fourFamilyRevDigits_lt_ten {n d : ℕ} (hd : d ∈ fourFamilyRevDigits n) : d < 10 :=
  fourFamilyDigits_lt_ten (List.mem_reverse.mp (fourFamilyDigits_reverse n ▸ hd))

/-- For `n ≥ 4`, `fromDigitsMSB (nineFamilyDigits n)` is an `n`-digit number. -/
theorem hasDigits_fromDigitsMSB_nineFamily {n : ℕ} (hn : 4 ≤ n) :
    HasDigits n (fromDigitsMSB (nineFamilyDigits n)) := by
  set tail := [0] ++ List.replicate (n - 4) 9 ++ [8, 9]
  have heq : nineFamilyDigits n = 1 :: tail := by simp [nineFamilyDigits, tail]
  have hlen : tail.length + 1 = n := by simp [tail]; omega
  have hd := hasDigits_fromDigitsMSB_cons (d := 1) (l := tail) (by decide) (by decide) fun d hd ↦
    nineFamilyDigits_lt_ten (by rw [heq]; exact List.mem_cons_of_mem _ hd)
  rwa [hlen, ← heq] at hd

/-- For `n ≥ 4`, `fromDigitsMSB (fourFamilyDigits n)` is an `n`-digit number. -/
theorem hasDigits_fromDigitsMSB_fourFamily {n : ℕ} (hn : 4 ≤ n) :
    HasDigits n (fromDigitsMSB (fourFamilyDigits n)) := by
  set tail := [1] ++ List.replicate (n - 4) 9 ++ [7, 8]
  have heq : fourFamilyDigits n = 2 :: tail := by simp [fourFamilyDigits, tail]
  have hlen : tail.length + 1 = n := by simp [tail]; omega
  have hd := hasDigits_fromDigitsMSB_cons (d := 2) (l := tail) (by decide) (by decide) fun d hd ↦
    fourFamilyDigits_lt_ten (by rw [heq]; exact List.mem_cons_of_mem _ hd)
  rwa [hlen, ← heq] at hd

/-- For `n ≥ 4`, the `n`-digit reversal of `fromDigitsMSB (nineFamilyDigits n)` equals
`fromDigitsMSB (nineFamilyRevDigits n)`. -/
theorem revDigits_fromDigitsMSB_nineFamily {n : ℕ} (hn : 4 ≤ n) :
    revDigits n (fromDigitsMSB (nineFamilyDigits n)) = fromDigitsMSB (nineFamilyRevDigits n) := by
  have h := fromDigitsMSB_rev_eq_revDigits (l := nineFamilyDigits n)
    (fun _ hd ↦ nineFamilyDigits_lt_ten hd)
  rwa [length_nineFamilyDigits hn, nineFamilyDigits_reverse] at h

/-- For `n ≥ 4`, the `n`-digit reversal of `fromDigitsMSB (fourFamilyDigits n)` equals
`fromDigitsMSB (fourFamilyRevDigits n)`. -/
theorem revDigits_fromDigitsMSB_fourFamily {n : ℕ} (hn : 4 ≤ n) :
    revDigits n (fromDigitsMSB (fourFamilyDigits n)) = fromDigitsMSB (fourFamilyRevDigits n) := by
  have h := fromDigitsMSB_rev_eq_revDigits (l := fourFamilyDigits n)
    (fun _ hd ↦ fourFamilyDigits_lt_ten hd)
  rwa [length_fourFamilyDigits hn, fourFamilyDigits_reverse] at h

/-- Concrete permultiple example: `142857` and `285714 = 2 * 142857`. -/
theorem isPermultiple_142857_285714 : IsPermultiple 142857 285714 := by
  refine ⟨by decide, by decide, ?_, Or.inl ⟨2, by decide⟩⟩
  have h1 : Nat.digits 10 142857 = [7, 5, 8, 2, 4, 1] := by decide
  have h2 : Nat.digits 10 285714 = [4, 1, 7, 5, 8, 2] := by decide
  rw [h1, h2]; decide
/-- Concrete permultiple example: `102564` and `410256 = 4 * 102564`. -/
theorem isPermultiple_102564_410256 : IsPermultiple 102564 410256 := by
  refine ⟨by decide, by decide, ?_, Or.inl ⟨4, by decide⟩⟩
  have h1 : Nat.digits 10 102564 = [4, 6, 5, 2, 0, 1] := by decide
  have h2 : Nat.digits 10 410256 = [6, 5, 2, 0, 1, 4] := by decide
  rw [h1, h2]; decide

/-- Concrete reverse-divisor example: `1089` with multiplier `9` (`9801 = 9 * 1089`). -/
theorem isReverseDivisorWith_nine_1089 : IsReverseDivisorWith 9 1089 :=
  ⟨4, by decide, ⟨by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩
/-- Concrete reverse-divisor example: `10989` with multiplier `9` (`98901 = 9 * 10989`). -/
theorem isReverseDivisorWith_nine_10989 : IsReverseDivisorWith 9 10989 :=
  ⟨5, by decide, ⟨by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩
/-- Concrete reverse-divisor example: `2178` with multiplier `4` (`8712 = 4 * 2178`). -/
theorem isReverseDivisorWith_four_2178 : IsReverseDivisorWith 4 2178 :=
  ⟨4, by decide, ⟨by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩
/-- Concrete reverse-divisor example: `21978` with multiplier `4` (`87912 = 4 * 21978`). -/
theorem isReverseDivisorWith_four_21978 : IsReverseDivisorWith 4 21978 :=
  ⟨5, by decide, ⟨by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩

end Papers.arxiv_2404_06656
