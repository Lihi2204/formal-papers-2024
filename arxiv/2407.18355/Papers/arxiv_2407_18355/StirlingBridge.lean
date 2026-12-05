module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Adam Dombrowski, "Connecting the
   Stirling numbers and $k$-bonacci sums", arXiv:2407.18355 (v1), https://arxiv.org/abs/2407.18355.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-Falling Factorial Stirling Identities and the $mk$-Sum Pyramid

This module formalizes, under standard Lean axioms, the algebraic Stirling-number bridge and the
rational coefficient pyramid for $mk$-sums of $k$-generalized Fibonacci numbers from Muhammad Adam
Dombrowski, *"Connecting the Stirling numbers and $k$-bonacci sums"* (`arXiv:2407.18355v1`).

## Main declarations

- `Papers.arxiv_2407_18355.descPochhammer_eval_sub_one_eq_sum_signedStirlingFirst`,
  `Papers.arxiv_2407_18355.prod_sub_eq_sum_stirlingFirst`,
  `Papers.arxiv_2407_18355.termwise_near_falling_factorial_eq_stirling`,
  `Papers.arxiv_2407_18355.termwise_choose_eq_stirling_div_factorial`: expansions of shifted
  falling Pochhammer polynomials $(x - 1)^{\underline{n}}$ and near-falling factorials
  $((a k - 1))_{i - 1}$ into signed and unsigned Stirling numbers of the first kind.
- `Papers.arxiv_2407_18355.near_falling_factorial_sum_eq_stirling`,
  `Papers.arxiv_2407_18355.signed_stirling_near_falling_sum_eq`,
  `Papers.arxiv_2407_18355.parksWills_coeff_sum_eq_descFactorial_sum`,
  `Papers.arxiv_2407_18355.parksWills_coeff_sum_eq_stirling_sum`: summation identities
  connecting the alternating binomial / near-falling factorial coefficients to double sums of
  unsigned Stirling numbers of the first kind.
- `Papers.arxiv_2407_18355.pyramidEntry`,
  `Papers.arxiv_2407_18355.pyramidEntry_right_diag`,
  `Papers.arxiv_2407_18355.pyramidEntry_den_dvd`,
  `Papers.arxiv_2407_18355.pyramidEntry_bottom_row_lcm_den`,
  `Papers.arxiv_2407_18355.abs_pyramidEntry_bottom_row_mul_lcm`: the rational $mk$-sum
  coefficient pyramid, its right-diagonal evaluation $1 / 2^r$, row denominator divisibility by
  $(r - 1)!\, 2^r$, exact bottom-row lowest common denominator $(m - 1)!\, 2^m$, and recovery of
  unsigned Stirling numbers of the first kind from the bottom-row numerators.

## Source correspondence

Source file: `main.tex` (`arXiv:2407.18355v1`):

- Section 2.1 $mk$-sum pyramid and empirical observations (lines 144--246) and `\label{fig:5}`:
  `pyramidEntry`, `pyramidEntry_def`, `pyramidEntry_of_mem`, `pyramidEntry_right_diag`,
  `pyramidEntry_den_dvd`, `pyramidEntry_six_row_three_lcm_ne`, `pyramidEntry_bottom_row_lcm_den`,
  `abs_pyramidEntry_bottom_row_mul_lcm`, `stirling_pyramid_rows_one_to_six`,
  `pyramidEntry_six_rows`.
- `\label{e.finalbijection}` and Eq. (14) (lines 292--320):
  `parksWills_coeff_sum_eq_descFactorial_sum`, `parksWills_coeff_sum_eq_stirling_sum`.
- `\label{fallingfactorial}` and Eq. (13) (lines 298--314):
  `descFactorial_div_factorial_eq_choose`.
- Eq. (16) and shifted falling-factorial Stirling expansion (lines 331--364):
  `descPochhammer_eval_sub_one_eq_sum_signedStirlingFirst`,
  `descPochhammer_eval_sub_one_ne_verbatim`, `prod_sub_eq_sum_stirlingFirst`,
  `termwise_near_falling_factorial_eq_stirling`, `termwise_choose_eq_stirling_div_factorial`.
- `\label{thelemma}` and `\label{finaleq}` (lines 324--375):
  `near_falling_factorial_sum_eq_stirling`, `near_falling_factorial_sum_ne_verbatim_rhs`,
  `signed_stirling_near_falling_sum_eq`.

## Formalization Notes

In `arXiv:2407.18355v1`, three minor indexing and denominator misstatements appear in Sections 2.1
and 3 while the main formula `\label{t.main}` and `\label{e.finalbijection}` are unaffected:

1. **Shifted base and exponent in `\label{thelemma}` and `\label{finaleq}`**: the right-hand sides
   of `\label{thelemma}` (whose hypothesis also prints $n \ge 1$ in place of $m \ge 1$) and
   `\label{finaleq}` write $(m - i)^j$ instead of $(m - i + 1)^{j - 1}$ (matching
   `\label{e.finalbijection}` and `\label{e.main}`). At $m = 2, k = 2$, the left-hand side equals
   $0$ whereas the printed right-hand side equals $1$
   (`near_falling_factorial_sum_ne_verbatim_rhs`); the repaired identities are
   `near_falling_factorial_sum_eq_stirling` and `signed_stirling_near_falling_sum_eq`.
2. **Signed Stirling row index in Eq. (16) and `\label{finaleq}`**: expanding $(k - 1)_n$ in powers
   of $k$ divides $(k)_{n + 1} = k (k - 1)_n$ by $k$, yielding coefficients $s(n + 1, j)$ for
   $1 \le j \le n + 1$ rather than $s(n, j)$ (witnessed at $n = 2, k = 2$ by
   `descPochhammer_eval_sub_one_ne_verbatim`, repaired in
   `descPochhammer_eval_sub_one_eq_sum_signedStirlingFirst`), and `\label{finaleq}`
   correspondingly has denominator $i!$ (not $j!$) and signed index $s(i + 1, j)$ over
   $1 \le j \le i + 1$.
3. **Common denominator versus lowest common denominator on interior pyramid rows**: Section 2.1
states that $(r - 1)!\, 2^r$ is each row's lowest common
   denominator and writes row $r_3$ of the $6k$-pyramid as $16/16, -12/16, 2/16$. While
   $(r - 1)!\, 2^r$ is a common denominator for every row (`pyramidEntry_den_dvd`) and is the exact
   lowest common denominator of the bottom row $r = m$ (`pyramidEntry_bottom_row_lcm_den`),
   interior rows can cancel factors of $2$ or primes dividing $m - r + 1$: on row $r = 3$ of the
   $6k$-pyramid ($1, -3/4, 1/8$), the lowest common denominator is $8$ rather than $16$
   (`pyramidEntry_six_row_three_lcm_ne`).
-/

public section

open Polynomial

namespace Papers.arxiv_2407_18355

/-! ### Private reindexing and polynomial helpers -/

private lemma prod_range_add_one_eq_prod_Icc {α : Type*} [CommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∏ j ∈ Finset.range n, f (j + 1) = ∏ j ∈ Finset.Icc 1 n, f j := by
  refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro a _ b _ hab
    omega
  · intro b hb
    rw [Finset.mem_Icc] at hb
    exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

private lemma sum_range_add_one_eq_sum_Icc {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.range n, f (j + 1) = ∑ j ∈ Finset.Icc 1 n, f j := by
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro a _ b _ hab
    omega
  · intro b hb
    rw [Finset.mem_Icc] at hb
    exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

private lemma ascPochhammer_int_succ_eq_X_mul_prod (n : ℕ) :
    ascPochhammer ℤ (n + 1) = X * ∏ t ∈ Finset.range n, (X + ((t + 1 : ℕ) : ℤ[X])) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, ih, Finset.prod_range_succ, mul_assoc]

private lemma eval_prod_X_add_natCast (n : ℕ) (z : ℤ) :
    (∏ t ∈ Finset.range n, (X + ((t + 1 : ℕ) : ℤ[X]))).eval z =
      ∏ t ∈ Finset.range n, (z + ((t + 1 : ℕ) : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, eval_mul, ih, eval_add, eval_X,
      eval_natCast]

private lemma signed_descFactorial_sub_one_eq_prod_Icc (n : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (-1 : ℤ) ^ n * ((N - 1).descFactorial n : ℤ) =
      ∏ t ∈ Finset.Icc 1 n, ((t : ℤ) - (N : ℤ)) := by
  rw [← prod_range_add_one_eq_prod_Icc]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.descFactorial_succ, pow_succ]
    rcases lt_trichotomy (n + 1) N with hlt | rfl | hgt
    · have hsub : ((N - 1 - n : ℕ) : ℤ) = (N : ℤ) - (n : ℤ) - 1 := by omega
      push_cast
      rw [hsub]
      ring
    · have hzero : n + 1 - 1 - n = 0 := by omega
      rw [hzero]
      simp
    · have hlt' : N - 1 < n := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt']
      simp

/-! ### Falling factorial and near-falling factorial Stirling identities -/

/-- Over $\mathbb{Q}$, dividing the falling factorial $n^{\underline{k}}$ by $k!$ yields the
binomial coefficient $\binom{n}{k}$. -/
theorem descFactorial_div_factorial_eq_choose (n k : ℕ) :
    (n.descFactorial k : ℚ) / (k.factorial : ℚ) = (n.choose k : ℚ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    mul_div_cancel_left₀ _ (by positivity)]

/-- Evaluating the falling Pochhammer polynomial $X^{\underline{n}}$ at $x - 1 \in \mathbb{Z}$
expands in powers of $x$ with signed Stirling coefficients $s(n + 1, j)$ for
$1 \le j \le n + 1$. -/
theorem descPochhammer_eval_sub_one_eq_sum_signedStirlingFirst (n : ℕ) (x : ℤ) :
    (descPochhammer ℤ n).eval (x - 1) =
      ∑ j ∈ Finset.Icc 1 (n + 1), Nat.signedStirlingFirst (n + 1) j * x ^ (j - 1) := by
  have hpoly : (descPochhammer ℤ n).comp (X - 1) =
      ∑ j ∈ Finset.range (n + 1), C (Nat.signedStirlingFirst (n + 1) (j + 1)) * (X : ℤ[X]) ^ j := by
    apply mul_left_cancel₀ (X_ne_zero : (X : ℤ[X]) ≠ 0)
    rw [← descPochhammer_succ_left, descPochhammer_eq_sum_C_signedStirlingFirst ℤ (n + 1),
      Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.signedStirlingFirst_succ_zero, Int.cast_id, map_zero, zero_mul, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    ring
  have heval := congrArg (Polynomial.eval x) hpoly
  rw [eval_comp, eval_sub, eval_X, eval_one, eval_finsetSum] at heval
  rw [heval, ← sum_range_add_one_eq_sum_Icc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Counterexample showing that $(k - 1)^{\underline{n}}$ does not in general equal
$\sum_{j=1}^{n} s(n, j)\, k^{j - 1}$ with unshifted row index $n$ ($n = 2$, $k = 2$). -/
theorem descPochhammer_eval_sub_one_ne_verbatim :
    ∃ n : ℕ, ∃ k : ℤ, 1 ≤ n ∧ 1 ≤ k ∧
      (descPochhammer ℤ n).eval (k - 1) ≠
        ∑ j ∈ Finset.Icc 1 n, Nat.signedStirlingFirst n j * k ^ (j - 1) := by
  refine ⟨2, 2, by decide, by decide, ?_⟩
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide), descPochhammer_succ_right, descPochhammer_one,
    Nat.signedStirlingFirst_one_right 1, Nat.signedStirlingFirst_self 2]
  simp

/-- Monomial expansion $\prod_{t=1}^{i-1} (t - x) =
\sum_{j=1}^{i} (-1)^{j-1} \genfrac{[}{]}{0pt}{}{i}{j} x^{j-1}$ over $\mathbb{Z}$ for $i \ge 1$. -/
theorem prod_sub_eq_sum_stirlingFirst {i : ℕ} (hi : 1 ≤ i) (x : ℤ) :
    ∏ t ∈ Finset.Icc 1 (i - 1), ((t : ℤ) - x) =
      ∑ j ∈ Finset.Icc 1 i, (-1 : ℤ) ^ (j - 1) * (Nat.stirlingFirst i j : ℤ) * x ^ (j - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hpoly : ∏ t ∈ Finset.range n, (X + ((t + 1 : ℕ) : ℤ[X])) =
      ∑ j ∈ Finset.range (n + 1),
        C (Nat.stirlingFirst (n + 1) (j + 1) : ℤ) * (X : ℤ[X]) ^ j := by
    apply mul_left_cancel₀ (X_ne_zero : (X : ℤ[X]) ≠ 0)
    rw [← ascPochhammer_int_succ_eq_X_mul_prod, ascPochhammer_eq_sum_C_stirlingFirst ℤ (n + 1),
      Finset.sum_range_succ' _ (n + 1), Nat.stirlingFirst_succ_zero, Nat.cast_zero, map_zero,
      zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    ring
  have heval := congrArg (Polynomial.eval (-x)) hpoly
  rw [eval_prod_X_add_natCast, eval_finsetSum] at heval
  rw [Nat.add_sub_cancel, ← prod_range_add_one_eq_prod_Icc, ← sum_range_add_one_eq_sum_Icc]
  have hprod : ∏ t ∈ Finset.range n, ((t + 1 : ℕ) - x : ℤ) =
      ∏ t ∈ Finset.range n, (-x + ((t + 1 : ℕ) : ℤ)) := by
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    ring
  rw [hprod, heval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_cancel]
  have hneg : (-x) ^ j = (-1 : ℤ) ^ j * x ^ j := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hneg]
  ring

/-- Termwise near-falling factorial identity
$(-1)^{i-1} (a k - 1)^{\underline{i-1}} =
\sum_{j=1}^{i} (-1)^{j-1} \genfrac{[}{]}{0pt}{}{i}{j} k^{j-1} a^{j-1}$ over $\mathbb{Z}$ for
$i, a, k \ge 1$. -/
theorem termwise_near_falling_factorial_eq_stirling {i a k : ℕ} (hi : 1 ≤ i) (ha : 1 ≤ a)
    (hk : 1 ≤ k) :
    (-1 : ℤ) ^ (i - 1) * ((a * k - 1).descFactorial (i - 1) : ℤ) =
      ∑ j ∈ Finset.Icc 1 i,
        (-1 : ℤ) ^ (j - 1) * (Nat.stirlingFirst i j : ℤ) *
          (k : ℤ) ^ (j - 1) * (a : ℤ) ^ (j - 1) := by
  have hak : 1 ≤ a * k := Nat.mul_pos ha hk
  rw [signed_descFactorial_sub_one_eq_prod_Icc (i - 1) hak,
    prod_sub_eq_sum_stirlingFirst hi ((a * k : ℕ) : ℤ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_mul, mul_pow]
  ring

/-- Termwise binomial-to-Stirling identity
$(-1)^{i-1} \binom{a k - 1}{i - 1} =
\sum_{j=1}^{i} (-1)^{j-1} \genfrac{[}{]}{0pt}{}{i}{j} k^{j-1} a^{j-1} / (i - 1)!$ over
$\mathbb{Q}$ for $i, a, k \ge 1$. -/
theorem termwise_choose_eq_stirling_div_factorial {i a k : ℕ} (hi : 1 ≤ i) (ha : 1 ≤ a)
    (hk : 1 ≤ k) :
    (-1 : ℚ) ^ (i - 1) * (((a * k - 1).choose (i - 1) : ℕ) : ℚ) =
      ∑ j ∈ Finset.Icc 1 i,
        (-1 : ℚ) ^ (j - 1) * (Nat.stirlingFirst i j : ℚ) * (k : ℚ) ^ (j - 1) *
          (a : ℚ) ^ (j - 1) / ((i - 1).factorial : ℚ) := by
  rw [← descFactorial_div_factorial_eq_choose, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  have h := congrArg (Int.cast (R := ℚ)) (termwise_near_falling_factorial_eq_stirling hi ha hk)
  simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast] using h

/-! ### Summation identities between near-falling factorials, binomials, and Stirling numbers -/

/-- Alternating sum of normalized near-falling factorials expressed as a double sum of unsigned
Stirling numbers of the first kind for $m \ge 1$ and $k \ge 1$. -/
theorem near_falling_factorial_sum_eq_stirling {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range m,
        (-1 : ℚ) ^ j * ((((m - j) * k - 1).descFactorial j : ℕ) : ℚ) / (j.factorial : ℚ) =
      ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 i,
        (-1 : ℚ) ^ (j - 1) * ((Nat.stirlingFirst i j : ℚ) * (k : ℚ) ^ (j - 1) *
          ((m - i + 1 : ℕ) : ℚ) ^ (j - 1) / ((i - 1).factorial : ℚ)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [← sum_range_add_one_eq_sum_Icc]
  refine Finset.sum_congr rfl fun idx hidx ↦ ?_
  rw [Finset.mem_range] at hidx
  have ha : 1 ≤ m' + 1 - idx := by omega
  have hsub : m' + 1 - (idx + 1) + 1 = m' + 1 - idx := by omega
  have hterm := congrArg (Int.cast (R := ℚ))
    (termwise_near_falling_factorial_eq_stirling (Nat.le_add_left 1 idx) ha hk)
  simp only [Nat.add_sub_cancel, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_sum] at hterm
  rw [hterm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsub, Nat.add_sub_cancel]
  ring

/-- Counterexample showing that replacing $(m - i + 1)^{j - 1}$ by $(m - i)^j$ on the right-hand
side of the near-falling factorial Stirling sum fails at $m = 2$, $k = 2$ (where $m - i \ge 0$ for
all $1 \le i \le m$, the left-hand side is $0$, and the unshifted right-hand side is $1$). -/
theorem near_falling_factorial_sum_ne_verbatim_rhs :
    ∃ m k : ℕ, 1 ≤ m ∧ 1 ≤ k ∧
      ∑ j ∈ Finset.range m,
          (-1 : ℚ) ^ j * ((((m - j) * k - 1).descFactorial j : ℕ) : ℚ) / (j.factorial : ℚ) ≠
        ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 i,
          (-1 : ℚ) ^ (j - 1) * ((Nat.stirlingFirst i j : ℚ) * (k : ℚ) ^ (j - 1) *
            ((m - i : ℕ) : ℚ) ^ j / ((i - 1).factorial : ℚ)) := by
  refine ⟨2, 2, by decide, by decide, ?_⟩
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [Finset.sum_range_succ, Finset.sum_range_one, hIcc2, Finset.sum_pair (by decide), hIcc1,
    Finset.sum_singleton, hIcc2, Finset.sum_pair (by decide)]
  norm_num [Nat.descFactorial, Nat.factorial, Nat.stirlingFirst_self, Nat.stirlingFirst_one_right]

/-- Equivalence between the alternating signed-Stirling expansion of the near-falling factorial
sum and the unsigned-Stirling double sum for $m \ge 1$ and $k \ge 1$. -/
theorem signed_stirling_near_falling_sum_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range m, (-1 : ℚ) ^ i *
        ∑ j ∈ Finset.Icc 1 (i + 1),
          ((m - i : ℕ) : ℚ) ^ (j - 1) * (Nat.signedStirlingFirst (i + 1) j : ℚ) *
            (k : ℚ) ^ (j - 1) / (i.factorial : ℚ) =
      ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 i,
        (-1 : ℚ) ^ (j - 1) * (Nat.stirlingFirst i j : ℚ) * (k : ℚ) ^ (j - 1) *
          ((m - i + 1 : ℕ) : ℚ) ^ (j - 1) / ((i - 1).factorial : ℚ) := by
  have hlhs :
      ∑ i ∈ Finset.range m, (-1 : ℚ) ^ i *
          ∑ j ∈ Finset.Icc 1 (i + 1),
            ((m - i : ℕ) : ℚ) ^ (j - 1) * (Nat.signedStirlingFirst (i + 1) j : ℚ) *
              (k : ℚ) ^ (j - 1) / (i.factorial : ℚ) =
        ∑ i ∈ Finset.range m,
          (-1 : ℚ) ^ i * ((((m - i) * k - 1).descFactorial i : ℕ) : ℚ) / (i.factorial : ℚ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hmk_pos : 1 ≤ (m - i) * k := Nat.mul_pos (Nat.sub_pos_of_lt hi) hk
    have heval := congrArg (Int.cast (R := ℚ))
      (descPochhammer_eval_sub_one_eq_sum_signedStirlingFirst i (((m - i) * k : ℕ) : ℤ))
    have hsub : (((m - i) * k : ℕ) : ℤ) - 1 = ((((m - i) * k - 1 : ℕ) : ℤ)) := by omega
    rw [hsub, descPochhammer_eval_eq_descFactorial] at heval
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Nat.cast_mul] at heval
    rw [← Finset.sum_div, mul_div_assoc']
    congr 1
    rw [heval]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hlhs, near_falling_factorial_sum_eq_stirling hm hk]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Rewriting the binomial coefficients $\binom{(m k - 1) - j k}{j}$ as normalized near-falling
factorials $((m - j) k - 1)^{\underline{j}} / j!$ inside the weighted $2^{-j - 1}$ sum for
$m \ge 1$ and $k \ge 1$. -/
theorem parksWills_coeff_sum_eq_descFactorial_sum {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range m,
        (-1 : ℚ) ^ j * ((((m * k - 1) - j * k).choose j : ℕ) : ℚ) * (2 : ℚ) ^ (-(j : ℤ) - 1) =
      ∑ j ∈ Finset.range m,
        (-1 : ℚ) ^ j * ((((m - j) * k - 1).descFactorial j : ℕ) : ℚ) / (j.factorial : ℚ) *
          (2 : ℚ) ^ (-(j : ℤ) - 1) := by
  have hmk : 1 ≤ m * k := Nat.mul_pos hm hk
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hmjk : 1 ≤ (m - j) * k := Nat.mul_pos (Nat.sub_pos_of_lt hj) hk
  have harg : (m * k - 1) - j * k = (m - j) * k - 1 := by
    apply Int.ofNat_inj.mp
    have hle : j * k ≤ m * k - 1 := by nlinarith [Nat.sub_add_cancel hmk]
    rw [Nat.cast_sub hle, Nat.cast_sub hmk, Nat.cast_sub hmjk]
    push_cast [hj.le]
    ring
  rw [harg, ← descFactorial_div_factorial_eq_choose, mul_div_assoc]

/-- Identity equating the alternating Parks--Wills binomial sum weighted by $2^{-j - 1}$ with the
double sum of unsigned Stirling numbers of the first kind for $m \ge 1$ and $k \ge 1$. -/
theorem parksWills_coeff_sum_eq_stirling_sum {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range m,
        (-1 : ℚ) ^ j * ((((m * k - 1) - j * k).choose j : ℕ) : ℚ) *
          (2 : ℚ) ^ (-(j : ℤ) - 1) =
      ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 i,
        (-1 : ℚ) ^ (j - 1) * (Nat.stirlingFirst i j : ℚ) * (k : ℚ) ^ (j - 1) *
          ((m - i + 1 : ℕ) : ℚ) ^ (j - 1) / (((i - 1).factorial : ℚ) * (2 : ℚ) ^ i) := by
  rw [parksWills_coeff_sum_eq_descFactorial_sum hm hk, ← sum_range_add_one_eq_sum_Icc]
  refine Finset.sum_congr rfl fun idx hidx ↦ ?_
  rw [Finset.mem_range] at hidx
  have ha : 1 ≤ m - idx := Nat.sub_pos_of_lt hidx
  have hsub : m - (idx + 1) + 1 = m - idx := by omega
  have hterm := congrArg (Int.cast (R := ℚ))
    (termwise_near_falling_factorial_eq_stirling (Nat.le_add_left 1 idx) ha hk)
  simp only [Nat.add_sub_cancel, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_sum] at hterm
  have hzpow : (2 : ℚ) ^ (-(idx : ℤ) - 1) = ((2 : ℚ) ^ (idx + 1))⁻¹ := by
    have hexp : -(idx : ℤ) - 1 = -((idx + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast]
  rw [hterm, hzpow, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsub, Nat.add_sub_cancel, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-! ### The $mk$-sum rational coefficient pyramid -/

/-- Entry at row $r$ and column $c$ ($1 \le c \le r \le m$) of the $mk$-sum coefficient pyramid:
column $c$ stores the coefficient of $k^{r - c}$ in the $(r - 1)$-st degree polynomial attached to
$2^{(m - r + 1) k}$, and vanishes outside the triangular bounds $1 \le c \le r \le m$. -/
def pyramidEntry (m r c : ℕ) : ℚ :=
  if 1 ≤ r ∧ r ≤ m ∧ 1 ≤ c ∧ c ≤ r then
    (-1 : ℚ) ^ (r - c) * (Nat.stirlingFirst r (r + 1 - c) : ℚ) *
      ((m - r + 1 : ℕ) : ℚ) ^ (r - c) / (((r - 1).factorial : ℚ) * (2 : ℚ) ^ r)
  else 0

/-- Definitional unfolding of `pyramidEntry`. -/
theorem pyramidEntry_def (m r c : ℕ) :
    pyramidEntry m r c =
      if 1 ≤ r ∧ r ≤ m ∧ 1 ≤ c ∧ c ≤ r then
        (-1 : ℚ) ^ (r - c) * (Nat.stirlingFirst r (r + 1 - c) : ℚ) *
          ((m - r + 1 : ℕ) : ℚ) ^ (r - c) / (((r - 1).factorial : ℚ) * (2 : ℚ) ^ r)
      else 0 := by
  rfl

/-- Evaluation of `pyramidEntry m r c` within the valid triangular bounds $1 \le c \le r \le m$. -/
theorem pyramidEntry_of_mem {m r c : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (hc1 : 1 ≤ c) (hcr : c ≤ r) :
    pyramidEntry m r c =
      (-1 : ℚ) ^ (r - c) * (Nat.stirlingFirst r (r + 1 - c) : ℚ) *
        ((m - r + 1 : ℕ) : ℚ) ^ (r - c) / (((r - 1).factorial : ℚ) * (2 : ℚ) ^ r) := by
  rw [pyramidEntry_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hr1, hrm, hc1, hcr⟩ h

/-- Every entry along the rightmost diagonal $c = r$ ($1 \le r \le m$) of the $mk$-sum pyramid
equals $1 / 2^r$. -/
theorem pyramidEntry_right_diag {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    pyramidEntry m r r = 1 / (2 : ℚ) ^ r := by
  rw [pyramidEntry_of_mem hr1 hrm hr1 le_rfl]
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr1
  have hsub : r' + 1 + 1 - (r' + 1) = 1 := by omega
  rw [Nat.sub_self, hsub, Nat.add_sub_cancel, Nat.stirlingFirst_one_right]
  simp only [pow_zero, one_mul, mul_one]
  have hfac : (r'.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hfac]

/-- For every $(m, r, c)$, the reduced denominator of `pyramidEntry m r c` divides the row common
denominator $(r - 1)!\, 2^r$. -/
theorem pyramidEntry_den_dvd (m r c : ℕ) :
    (pyramidEntry m r c).den ∣ (r - 1).factorial * 2 ^ r := by
  rw [pyramidEntry_def]
  split_ifs with h
  · let num : ℤ :=
      (-1 : ℤ) ^ (r - c) * (Nat.stirlingFirst r (r + 1 - c) : ℤ) * ((m - r + 1 : ℕ) : ℤ) ^ (r - c)
    let den : ℕ := (r - 1).factorial * 2 ^ r
    have hq :
        (-1 : ℚ) ^ (r - c) * (Nat.stirlingFirst r (r + 1 - c) : ℚ) *
            ((m - r + 1 : ℕ) : ℚ) ^ (r - c) / (((r - 1).factorial : ℚ) * (2 : ℚ) ^ r) =
          Rat.divInt num (den : ℤ) := by
      rw [Rat.divInt_eq_div]
      simp [num, den]
    rw [hq]
    exact Int.ofNat_dvd.mp (Rat.den_dvd num (den : ℤ))
  · simp

/-- On row $r = 3$ of the $6k$-sum pyramid ($1, -3/4, 1/8$), the lowest common denominator of the
row entries is $8$, which is strictly smaller than $(3 - 1)!\, 2^3 = 16$. -/
theorem pyramidEntry_six_row_three_lcm_ne :
    (Finset.Icc 1 3).lcm (fun c ↦ (pyramidEntry 6 3 c).den) = 8 ∧
      (Finset.Icc 1 3).lcm (fun c ↦ (pyramidEntry 6 3 c).den) ≠ (3 - 1).factorial * 2 ^ 3 := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hc1 : pyramidEntry 6 3 1 = 1 := by
    rw [pyramidEntry_of_mem (by decide) (by decide) (by decide) (by decide)]
    norm_num [Nat.stirlingFirst_self, Nat.factorial]
  have hc2 : pyramidEntry 6 3 2 = -3 / 4 := by
    rw [pyramidEntry_of_mem (by decide) (by decide) (by decide) (by decide)]
    have hs32 : Nat.stirlingFirst 3 2 = 3 := by decide
    norm_num [hs32, Nat.factorial]
  have hc3 : pyramidEntry 6 3 3 = 1 / 8 := by
    rw [pyramidEntry_right_diag (by decide) (by decide)]
    norm_num
  have hd1 : (pyramidEntry 6 3 1).den = 1 := by rw [hc1]; norm_num
  have hd2 : (pyramidEntry 6 3 2).den = 4 := by
    have h := Rat.den_div_eq_of_coprime (a := -3) (b := 4) (by decide) (by decide)
    rw [hc2]
    exact Int.ofNat_inj.mp (by simpa using h)
  have hd3 : (pyramidEntry 6 3 3).den = 8 := by rw [hc3]; simp
  have hlcm : (Finset.Icc 1 3).lcm (fun c ↦ (pyramidEntry 6 3 c).den) = 8 := by
    rw [hIcc, Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_singleton, hd1, hd2, hd3,
      normalize_eq, lcm_eq_nat_lcm, lcm_eq_nat_lcm]
    decide
  exact ⟨hlcm, by rw [hlcm]; decide⟩

/-- For every $m \ge 1$, the lowest common denominator of the bottom row $r = m$ of the $mk$-sum
pyramid is $(m - 1)!\, 2^m$. -/
theorem pyramidEntry_bottom_row_lcm_den {m : ℕ} (hm : 1 ≤ m) :
    (Finset.Icc 1 m).lcm (fun c ↦ (pyramidEntry m m c).den) = (m - 1).factorial * 2 ^ m := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun c _ ↦ pyramidEntry_den_dvd m m c
  · have hmem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
    refine dvd_trans ?_ (Finset.dvd_lcm hmem)
    have hval : pyramidEntry m m 1 =
        (((-1 : ℤ) ^ (m - 1) : ℤ) : ℚ) / ((((m - 1).factorial * 2 ^ m : ℕ) : ℤ) : ℚ) := by
      rw [pyramidEntry_of_mem hm le_rfl le_rfl hm]
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub, Nat.stirlingFirst_self, Nat.sub_self, zero_add]
      simp
    have hden_pos : (0 : ℤ) < (((m - 1).factorial * 2 ^ m : ℕ) : ℤ) := by positivity
    have hcop :
        Nat.Coprime ((-1 : ℤ) ^ (m - 1)).natAbs (((m - 1).factorial * 2 ^ m : ℕ) : ℤ).natAbs := by
      simp
    have hden := Rat.den_div_eq_of_coprime hden_pos hcop
    rw [← hval] at hden
    exact dvd_of_eq (Int.ofNat_inj.mp hden).symm

/-- Multiplying the $c$-th entry ($1 \le c \le m$) of the bottom row $r = m$ by its lowest common
denominator $(m - 1)!\, 2^m$ and taking the absolute value recovers the unsigned Stirling number of
the first kind $\genfrac{[}{]}{0pt}{}{m}{m + 1 - c}$. -/
theorem abs_pyramidEntry_bottom_row_mul_lcm {m c : ℕ} (hc1 : 1 ≤ c) (hcm : c ≤ m) :
    |pyramidEntry m m c * (((m - 1).factorial * 2 ^ m : ℕ) : ℚ)| =
      (Nat.stirlingFirst m (m + 1 - c) : ℚ) := by
  have hm : 1 ≤ m := hc1.trans hcm
  rw [pyramidEntry_of_mem hm le_rfl hc1 hcm]
  have hden_ne : (((m - 1).factorial : ℚ) * (2 : ℚ) ^ m) ≠ 0 := by positivity
  have hcast : (((m - 1).factorial * 2 ^ m : ℕ) : ℚ) = ((m - 1).factorial : ℚ) * (2 : ℚ) ^ m := by
    push_cast
    rfl
  rw [hcast, div_mul_cancel₀ _ hden_ne, Nat.sub_self, zero_add, Nat.cast_one, one_pow, mul_one,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Concatenating the unsigned Stirling numbers $\genfrac{[}{]}{0pt}{}{m}{m + 1 - c}$ across rows
$m = 1, \dots, 6$ and columns $c = 1, \dots, m$ yields the twenty-one-term triangle sequence from
the bottom rows of the $1k$- through $6k$-sum pyramids. -/
theorem stirling_pyramid_rows_one_to_six :
    ((List.range 6).flatMap fun mIdx ↦
      let m := mIdx + 1
      (List.range m).map fun cIdx ↦ Nat.stirlingFirst m (m - cIdx)) =
      [1, 1, 1, 1, 3, 2, 1, 6, 11, 6, 1, 10, 35, 50, 24, 1, 15, 85, 225, 274, 120] := by
  decide

private lemma stirlingFirst_le_six_table :
    Nat.stirlingFirst 1 1 = 1 ∧
    Nat.stirlingFirst 2 2 = 1 ∧ Nat.stirlingFirst 2 1 = 1 ∧
    Nat.stirlingFirst 3 3 = 1 ∧ Nat.stirlingFirst 3 2 = 3 ∧ Nat.stirlingFirst 3 1 = 2 ∧
    Nat.stirlingFirst 4 4 = 1 ∧ Nat.stirlingFirst 4 3 = 6 ∧
    Nat.stirlingFirst 4 2 = 11 ∧ Nat.stirlingFirst 4 1 = 6 ∧
    Nat.stirlingFirst 5 5 = 1 ∧ Nat.stirlingFirst 5 4 = 10 ∧ Nat.stirlingFirst 5 3 = 35 ∧
    Nat.stirlingFirst 5 2 = 50 ∧ Nat.stirlingFirst 5 1 = 24 ∧
    Nat.stirlingFirst 6 6 = 1 ∧ Nat.stirlingFirst 6 5 = 15 ∧ Nat.stirlingFirst 6 4 = 85 ∧
    Nat.stirlingFirst 6 3 = 225 ∧ Nat.stirlingFirst 6 2 = 274 ∧ Nat.stirlingFirst 6 1 = 120 := by
  decide

/-- Explicit rational entries of all six rows of the $6k$-sum coefficient pyramid. -/
theorem pyramidEntry_six_rows :
    ((List.range 6).map fun rIdx ↦
      let r := rIdx + 1
      (List.range r).map fun cIdx ↦ pyramidEntry 6 r (cIdx + 1)) =
      [[1 / 2],
       [-5 / 4, 1 / 4],
       [1, -3 / 4, 1 / 8],
       [-9 / 32, 9 / 16, -11 / 32, 1 / 16],
       [1 / 48, -5 / 48, 35 / 192, -25 / 192, 1 / 32],
       [-1 / 7680, 1 / 512, -17 / 1536, 15 / 512, -137 / 3840, 1 / 64]] := by
  obtain ⟨h11, h22, h21, h33, h32, h31, h44, h43, h42, h41,
    h55, h54, h53, h52, h51, h66, h65, h64, h63, h62, h61⟩ := stirlingFirst_le_six_table
  norm_num [List.range_succ, pyramidEntry_def, Nat.factorial,
    h11, h22, h21, h33, h32, h31, h44, h43, h42, h41,
    h55, h54, h53, h52, h51, h66, h65, h64, h63, h62, h61]

end Papers.arxiv_2407_18355
