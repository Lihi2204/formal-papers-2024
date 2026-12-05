module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yahia Djemmada, Abdelghani Mehdaoui,
László Németh, and László Szalay, "The Fibonacci-Fubini and Lucas-Fubini numbers",
arXiv:2407.04409 (v1), https://arxiv.org/abs/2407.04409. Original paper copyright (c) 2024
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.Minimal
public import Papers.arxiv_2407_04409.Defs

/-!
# Left-Down Diagonal Sequences of the Fibonacci-Fubini Triangle

This module formalizes Section 4 and Section 4.1 of Djemmada, Mehdaoui, Németh, and Szalay
(`arXiv:2407.04409v1`), establishing the row-to-row recurrence of the Fibonacci-Fubini arithmetic
triangle $\mathcal{T}_{FF}$ with entries $\mathcal{F}(n, k) = F_{k+1} \genfrac{\{}{\}}{0pt}{}{n}{k}$
and the constant-coefficient linear recurrence theory of its left-down diagonal sequences
$(\mathcal{F}(n, k))_{n=k}^\infty$:

1. **Arithmetic triangle benchmarks and two-term row recurrences**: verification of rows
   $1 \le n \le 9$ (`fibFubiniTriangle_table`), the division-free Fibonacci-weighted recurrence
   $F_k \mathcal{F}(n, k) = F_{k+1} \mathcal{F}(n - 1, k - 1) + k F_k \mathcal{F}(n - 1, k)$ for
   all $1 \le n$ and $1 \le k$ (`fib_mul_fibFubiniTriangle_eq`), and the rational neighbor
   recurrence over $\mathbb{Q}$ (`coe_fibFubiniTriangle_eq_div_add`).
2. **Signed-Stirling homogeneous linear recurrences along left-down diagonals**: verification of
   initial terms of the first five left-down diagonals (`fibFubiniTriangle_leftDiag_examples`),
   the $k$-th order homogeneous recurrence
   $0 = \sum_{j=0}^k s(k + 1, k - j + 1) \genfrac{\{}{\}}{0pt}{}{n - j}{k}$ for Stirling numbers of
   the second kind (`sum_signedStirlingFirst_mul_stirlingSecond_sub_eq_zero`), and the resulting
   $k$-th order recurrence $0 = \sum_{j=0}^k s(k + 1, k - j + 1) \mathcal{F}(n - j, k)$ for
   $n \ge k + 1$ (`sum_signedStirlingFirst_mul_fibFubiniTriangle_sub_eq_zero`).
3. **Explicit low-order recurrences ($1 \le k \le 5$)**: concrete recurrences for $k = 1, 2, 3, 4$
   (`fibFubiniTriangle_one_rec` through `fibFubiniTriangle_four_rec`), a concrete counterexample at
   $n = 9$ to the printed $k = 5$ coefficient $-27$ (`not_fibFubiniTriangle_five_printed_rec`), and
   the repaired $k = 5$ identity with $-274 = s(6, 2)$ (`fibFubiniTriangle_five_rec`).
4. **Characteristic and minimal characteristic polynomials**: the $0$-indexed diagonal sequence
   `leftDiagSeq k` and monic polynomial $p^{(k)}(X) = \prod_{i=1}^k (X - i)$ (`leftDiagCharPoly`),
   falling-factorial factorization $X \cdot p^{(k)}(X) = X^{\underline{k+1}}$
   (`X_mul_leftDiagCharPoly`), solution membership (`isSolution_leftDiagSeq`), and exact
   identification of `LinearRecurrence.minCharPoly` and minimal recurrence order for both the
   Stirling diagonal (`minCharPoly_stirlingSecond_leftDiag`,
   `minRecurrence_order_stirlingSecond_leftDiag`) and the Fibonacci-Fubini diagonal
   (`minCharPoly_leftDiagSeq`, `minRecurrence_order_leftDiagSeq`).

## Main declarations

- `Papers.arxiv_2407_04409.fibFubiniTriangle_table`,
  `Papers.arxiv_2407_04409.fib_mul_fibFubiniTriangle_eq`,
  `Papers.arxiv_2407_04409.coe_fibFubiniTriangle_eq_div_add`.
- `Papers.arxiv_2407_04409.fibFubiniTriangle_leftDiag_examples`,
  `Papers.arxiv_2407_04409.sum_signedStirlingFirst_mul_stirlingSecond_sub_eq_zero`,
  `Papers.arxiv_2407_04409.sum_signedStirlingFirst_mul_fibFubiniTriangle_sub_eq_zero`.
- `Papers.arxiv_2407_04409.fibFubiniTriangle_one_rec`,
  `Papers.arxiv_2407_04409.fibFubiniTriangle_two_rec`,
  `Papers.arxiv_2407_04409.fibFubiniTriangle_three_rec`,
  `Papers.arxiv_2407_04409.fibFubiniTriangle_four_rec`,
  `Papers.arxiv_2407_04409.not_fibFubiniTriangle_five_printed_rec`,
  `Papers.arxiv_2407_04409.fibFubiniTriangle_five_rec`.
- `Papers.arxiv_2407_04409.leftDiagSeq`,
  `Papers.arxiv_2407_04409.leftDiagSeq_def`,
  `Papers.arxiv_2407_04409.leftDiagSeq_zero_right`,
  `Papers.arxiv_2407_04409.leftDiagCharPoly`,
  `Papers.arxiv_2407_04409.leftDiagCharPoly_def`,
  `Papers.arxiv_2407_04409.leftDiagCharPoly_zero`,
  `Papers.arxiv_2407_04409.leftDiagCharPoly_succ`,
  `Papers.arxiv_2407_04409.monic_leftDiagCharPoly`,
  `Papers.arxiv_2407_04409.natDegree_leftDiagCharPoly`,
  `Papers.arxiv_2407_04409.degree_leftDiagCharPoly`,
  `Papers.arxiv_2407_04409.X_mul_leftDiagCharPoly`,
  `Papers.arxiv_2407_04409.coeff_leftDiagCharPoly`,
  `Papers.arxiv_2407_04409.isSolution_stirlingSecond_leftDiag`,
  `Papers.arxiv_2407_04409.isSolution_leftDiagSeq`,
  `Papers.arxiv_2407_04409.minCharPoly_stirlingSecond_leftDiag`,
  `Papers.arxiv_2407_04409.minRecurrence_order_stirlingSecond_leftDiag`,
  `Papers.arxiv_2407_04409.minCharPoly_leftDiagSeq`,
  `Papers.arxiv_2407_04409.minRecurrence_order_leftDiagSeq`.

## Source correspondence

- Section 4, Table 2 (`\label{tab:Triangle_FS}`): `fibFubiniTriangle_table`.
- Section 4, Theorem 9 (`\label{eq:FS_recu}`) & Section 4.1, Corollary 3:
  `fib_mul_fibFubiniTriangle_eq`, `coe_fibFubiniTriangle_eq_div_add`.
- Section 4.1, Left-down diagonal examples: `fibFubiniTriangle_leftDiag_examples`.
- Section 4.1, Theorem 10 (`\label{th:down1}`, `\label{eq:recu_t}`) & Corollary 2:
  `sum_signedStirlingFirst_mul_stirlingSecond_sub_eq_zero`,
  `sum_signedStirlingFirst_mul_fibFubiniTriangle_sub_eq_zero`.
- Section 4.1, Concrete recurrences ($1 \le k \le 5$):
  `fibFubiniTriangle_one_rec`, `fibFubiniTriangle_two_rec`, `fibFubiniTriangle_three_rec`,
  `fibFubiniTriangle_four_rec`, `not_fibFubiniTriangle_five_printed_rec`,
  `fibFubiniTriangle_five_rec`.
- Section 4.1, Corollary 1: `leftDiagSeq`, `leftDiagCharPoly`, `X_mul_leftDiagCharPoly`,
  `isSolution_stirlingSecond_leftDiag`, `isSolution_leftDiagSeq`,
  `minCharPoly_stirlingSecond_leftDiag`, `minRecurrence_order_stirlingSecond_leftDiag`,
  `minCharPoly_leftDiagSeq`, `minRecurrence_order_leftDiagSeq`.

## Formalization notes

- In `arXiv:2407.04409v1`, Section 4.1, line 610, the illustrative display of concrete left-down
  diagonal recurrences prints the coefficient of $\mathcal{F}(n - 4, 5)$ in the $k = 5$ relation as
  $-27$ (a typographical slip omitting the final digit of $-274 = s(6, 2)$). At $n = 9 \ge 6$,
  $\mathcal{F}(9, 5) = 55608$, whereas the printed right-hand side evaluates to $57584$
  (`not_fibFubiniTriangle_five_printed_rec`). Restoring the coefficient $-274$ gives the exact
  identity for all $n \ge 6$ (`fibFubiniTriangle_five_rec`), and Theorem 10 (`\label{th:down1}`)
  together with Corollaries 1–3 of Section 4.1 hold as stated.
-/

public section

open scoped Finset
open Polynomial

namespace Papers.arxiv_2407_04409

/-! ### 1. Arithmetic triangle table and triangular recurrences -/

section TriangleRecurrence

/-- Row-by-row verification of the Fibonacci-Fubini arithmetic triangle $\mathcal{F}(n, k)$ for
$1 \le n \le 9$ and $1 \le k \le n$. -/
theorem fibFubiniTriangle_table :
    [1].map (fibFubiniTriangle 1) = [1] ∧
      [1, 2].map (fibFubiniTriangle 2) = [1, 2] ∧
      [1, 2, 3].map (fibFubiniTriangle 3) = [1, 6, 3] ∧
      [1, 2, 3, 4].map (fibFubiniTriangle 4) = [1, 14, 18, 5] ∧
      [1, 2, 3, 4, 5].map (fibFubiniTriangle 5) = [1, 30, 75, 50, 8] ∧
      [1, 2, 3, 4, 5, 6].map (fibFubiniTriangle 6) = [1, 62, 270, 325, 120, 13] ∧
      [1, 2, 3, 4, 5, 6, 7].map (fibFubiniTriangle 7) =
        [1, 126, 903, 1750, 1120, 273, 21] ∧
      [1, 2, 3, 4, 5, 6, 7, 8].map (fibFubiniTriangle 8) =
        [1, 254, 2898, 8505, 8400, 3458, 588, 34] ∧
      [1, 2, 3, 4, 5, 6, 7, 8, 9].map (fibFubiniTriangle 9) =
        [1, 510, 9075, 38850, 55608, 34398, 9702, 1224, 55] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [List.map_cons, List.map_nil, fibFubiniTriangle_def]; decide

/-- Division-free Fibonacci-weighted triangular recurrence: for all $1 \le n$ and $1 \le k$,
$F_k \mathcal{F}(n, k) = F_{k+1} \mathcal{F}(n - 1, k - 1) + k F_k \mathcal{F}(n - 1, k)$. -/
theorem fib_mul_fibFubiniTriangle_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Nat.fib k * fibFubiniTriangle n k =
      Nat.fib (k + 1) * fibFubiniTriangle (n - 1) (k - 1) +
        k * Nat.fib k * fibFubiniTriangle (n - 1) k := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, fibFubiniTriangle_def, Nat.stirlingSecond_succ_succ]
  ring

/-- Rational row-to-row recurrence for the Fibonacci-Fubini triangle: for $2 \le n$ and
$1 \le k \le n$,
$\mathcal{F}(n, k) = \frac{F_{k+1}}{F_k} \mathcal{F}(n - 1, k - 1) + k \mathcal{F}(n - 1, k)$ in
$\mathbb{Q}$. -/
theorem coe_fibFubiniTriangle_eq_div_add {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (fibFubiniTriangle n k : ℚ) =
      (Nat.fib (k + 1) : ℚ) / (Nat.fib k : ℚ) * (fibFubiniTriangle (n - 1) (k - 1) : ℚ) +
        (k : ℚ) * (fibFubiniTriangle (n - 1) k : ℚ) := by
  rcases eq_or_lt_of_le hkn with rfl | hkn'
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hfk : (Nat.fib (m + 2) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub, fibFubiniTriangle_self, fibFubiniTriangle_self,
      fibFubiniTriangle_eq_zero_of_lt (Nat.lt_succ_self (m + 1)), Nat.cast_zero, mul_zero,
      add_zero, div_mul_cancel₀ _ hfk]
  · have hn1 : 1 ≤ n := hk.trans hkn'.le
    have hfk : (Nat.fib k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr hk).ne'
    have hmul := congrArg (Nat.cast (R := ℚ)) (fib_mul_fibFubiniTriangle_eq hn1 hk)
    push_cast at hmul
    apply mul_left_cancel₀ hfk
    calc
      (Nat.fib k : ℚ) * (fibFubiniTriangle n k : ℚ)
          = (Nat.fib (k + 1) : ℚ) * (fibFubiniTriangle (n - 1) (k - 1) : ℚ) +
              (k : ℚ) * (Nat.fib k : ℚ) * (fibFubiniTriangle (n - 1) k : ℚ) := hmul
      _ = (Nat.fib k : ℚ) *
            ((Nat.fib (k + 1) : ℚ) / (Nat.fib k : ℚ) *
              (fibFubiniTriangle (n - 1) (k - 1) : ℚ) +
              (k : ℚ) * (fibFubiniTriangle (n - 1) k : ℚ)) := by
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hfk]
          ring

end TriangleRecurrence

/-! ### 2. Left-down diagonal examples and signed-Stirling recurrences -/

section LeftDiagRecurrence

/-- Initial-segment verification of the left-down diagonal sequences $(\mathcal{F}(n, k))_{n \ge k}$
for $k = 1, 2, 3, 4, 5$. -/
theorem fibFubiniTriangle_leftDiag_examples :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].map (fibFubiniTriangle · 1) =
        [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
      [2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map (fibFubiniTriangle · 2) =
        [2, 6, 14, 30, 62, 126, 254, 510, 1022, 2046] ∧
      [3, 4, 5, 6, 7, 8, 9, 10, 11].map (fibFubiniTriangle · 3) =
        [3, 18, 75, 270, 903, 2898, 9075, 27990, 85503] ∧
      [4, 5, 6, 7, 8, 9, 10, 11].map (fibFubiniTriangle · 4) =
        [5, 50, 325, 1750, 8505, 38850, 170525, 728750] ∧
      [5, 6, 7, 8, 9, 10, 11].map (fibFubiniTriangle · 5) =
        [8, 120, 1120, 8400, 55608, 340200, 1973840] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [List.map_cons, List.map_nil, fibFubiniTriangle_def]; decide

/-- Constant-coefficient homogeneous linear recurrence of order $k$ for the $k$-th left-down
diagonal of Stirling numbers of the second kind, weighted by signed Stirling numbers of the first
kind: for $1 \le k$ and $k + 1 \le n$,
$0 = \sum_{j=0}^k s(k + 1, k - j + 1) \genfrac{\{}{\}}{0pt}{}{n - j}{k}$. -/
theorem sum_signedStirlingFirst_mul_stirlingSecond_sub_eq_zero {n k : ℕ}
    (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    (0 : ℤ) = ∑ j ∈ Finset.range (k + 1),
      Nat.signedStirlingFirst (k + 1) (k - j + 1) * ((n - j).stirlingSecond k : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m generalizing n with
  | zero =>
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
    simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
      Nat.sub_self, Nat.signedStirlingFirst_self, Nat.signedStirlingFirst_one_right, pow_one,
      Nat.factorial_one, show r + 2 - 1 = r + 1 by omega, Nat.stirlingSecond_one_right]
    ring
  | succ m ih =>
    set k' := m + 1
    have hrec :
        ∑ j ∈ Finset.range (k' + 2),
            Nat.signedStirlingFirst (k' + 2) (k' + 1 - j + 1) *
              ((n - j).stirlingSecond (k' + 1) : ℤ) =
          (∑ j ∈ Finset.range (k' + 2),
              Nat.signedStirlingFirst (k' + 1) (k' + 1 - j) *
                ((n - j).stirlingSecond (k' + 1) : ℤ)) -
            (k' + 1 : ℤ) *
              ∑ j ∈ Finset.range (k' + 2),
                Nat.signedStirlingFirst (k' + 1) (k' + 1 - j + 1) *
                  ((n - j).stirlingSecond (k' + 1) : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.signedStirlingFirst_succ_succ (k' + 1) (k' + 1 - j), Nat.cast_add, Nat.cast_one]
      ring
    have hsum1 :
        ∑ j ∈ Finset.range (k' + 2),
            Nat.signedStirlingFirst (k' + 1) (k' + 1 - j) *
              ((n - j).stirlingSecond (k' + 1) : ℤ) =
          ∑ j ∈ Finset.range (k' + 1),
            Nat.signedStirlingFirst (k' + 1) (k' - j + 1) *
              ((n - j).stirlingSecond (k' + 1) : ℤ) := by
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.signedStirlingFirst_succ_zero, zero_mul,
        add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show k' + 1 - j = k' - j + 1 by omega]
    have hsum2 :
        ∑ j ∈ Finset.range (k' + 2),
            Nat.signedStirlingFirst (k' + 1) (k' + 1 - j + 1) *
              ((n - j).stirlingSecond (k' + 1) : ℤ) =
          ∑ j ∈ Finset.range (k' + 1),
            Nat.signedStirlingFirst (k' + 1) (k' - j + 1) *
              ((n - 1 - j).stirlingSecond (k' + 1) : ℤ) := by
      rw [Finset.sum_range_succ', Nat.sub_zero,
        Nat.signedStirlingFirst_eq_zero_of_lt (Nat.lt_succ_self (k' + 1)), zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show k' + 1 - (j + 1) + 1 = k' - j + 1 by omega,
        show n - (j + 1) = n - 1 - j by omega]
    have hcomb :
        (∑ j ∈ Finset.range (k' + 1),
            Nat.signedStirlingFirst (k' + 1) (k' - j + 1) *
              ((n - j).stirlingSecond (k' + 1) : ℤ)) -
          (k' + 1 : ℤ) *
            ∑ j ∈ Finset.range (k' + 1),
              Nat.signedStirlingFirst (k' + 1) (k' - j + 1) *
                ((n - 1 - j).stirlingSecond (k' + 1) : ℤ) =
          ∑ j ∈ Finset.range (k' + 1),
            Nat.signedStirlingFirst (k' + 1) (k' - j + 1) *
              ((n - 1 - j).stirlingSecond k' : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hnj : n - j = (n - 1 - j) + 1 := by omega
      rw [hnj, Nat.stirlingSecond_succ_succ]
      push_cast
      ring
    change (0 : ℤ) = ∑ j ∈ Finset.range (k' + 2),
      Nat.signedStirlingFirst (k' + 2) (k' + 1 - j + 1) *
        ((n - j).stirlingSecond (k' + 1) : ℤ)
    rw [hrec, hsum1, hsum2, hcomb]
    exact ih (Nat.succ_pos m) (n := n - 1) (by omega)

/-- Constant-coefficient homogeneous linear recurrence of order $k$ for the $k$-th left-down
diagonal sequence $(\mathcal{F}(n, k))_{n=k}^\infty$ of the Fibonacci-Fubini triangle: for
$1 \le k$ and $k + 1 \le n$,
$0 = \sum_{j=0}^k s(k + 1, k - j + 1) \mathcal{F}(n - j, k)$. -/
theorem sum_signedStirlingFirst_mul_fibFubiniTriangle_sub_eq_zero {n k : ℕ}
    (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    (0 : ℤ) = ∑ j ∈ Finset.range (k + 1),
      Nat.signedStirlingFirst (k + 1) (k - j + 1) * (fibFubiniTriangle (n - j) k : ℤ) := by
  have hfactor :
      ∑ j ∈ Finset.range (k + 1),
          Nat.signedStirlingFirst (k + 1) (k - j + 1) * (fibFubiniTriangle (n - j) k : ℤ) =
        (Nat.fib (k + 1) : ℤ) *
          ∑ j ∈ Finset.range (k + 1),
            Nat.signedStirlingFirst (k + 1) (k - j + 1) * ((n - j).stirlingSecond k : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fibFubiniTriangle_def, Nat.cast_mul]
    ring
  rw [hfactor, ← sum_signedStirlingFirst_mul_stirlingSecond_sub_eq_zero hk hn, mul_zero]

end LeftDiagRecurrence

/-! ### 3. Concrete low-order recurrences and fifth-column coefficient repair -/

section ConcreteRecurrences

/-- Explicit first-order recurrence $\mathcal{F}(n, 1) = \mathcal{F}(n - 1, 1)$ for $2 \le n$. -/
theorem fibFubiniTriangle_one_rec {n : ℕ} (hn : 2 ≤ n) :
    fibFubiniTriangle n 1 = fibFubiniTriangle (n - 1) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, fibFubiniTriangle_succ_one, fibFubiniTriangle_succ_one]

/-- Explicit second-order recurrence
$\mathcal{F}(n, 2) = 3 \mathcal{F}(n - 1, 2) - 2 \mathcal{F}(n - 2, 2)$ for $3 \le n$. -/
theorem fibFubiniTriangle_two_rec {n : ℕ} (hn : 3 ≤ n) :
    (fibFubiniTriangle n 2 : ℤ) =
      3 * fibFubiniTriangle (n - 1) 2 - 2 * fibFubiniTriangle (n - 2) 2 := by
  have h := sum_signedStirlingFirst_mul_fibFubiniTriangle_sub_eq_zero (k := 2) (by decide) hn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero] at h
  have hs : (Nat.signedStirlingFirst 3 3, Nat.signedStirlingFirst 3 2,
      Nat.signedStirlingFirst 3 1) = (1, -3, 2) := by
    simp only [Nat.signedStirlingFirst_def]; decide
  rcases Prod.mk.inj hs with ⟨hs3, hsrest⟩
  rcases Prod.mk.inj hsrest with ⟨hs2, hs1⟩
  rw [hs3, hs2, hs1] at h
  linarith

/-- Explicit third-order recurrence
$\mathcal{F}(n, 3) = 6 \mathcal{F}(n - 1, 3) - 11 \mathcal{F}(n - 2, 3) +
6 \mathcal{F}(n - 3, 3)$ for $4 \le n$. -/
theorem fibFubiniTriangle_three_rec {n : ℕ} (hn : 4 ≤ n) :
    (fibFubiniTriangle n 3 : ℤ) =
      6 * fibFubiniTriangle (n - 1) 3 - 11 * fibFubiniTriangle (n - 2) 3 +
        6 * fibFubiniTriangle (n - 3) 3 := by
  have h := sum_signedStirlingFirst_mul_fibFubiniTriangle_sub_eq_zero (k := 3) (by decide) hn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero] at h
  have hs : (Nat.signedStirlingFirst 4 4, Nat.signedStirlingFirst 4 3,
      Nat.signedStirlingFirst 4 2, Nat.signedStirlingFirst 4 1) = (1, -6, 11, -6) := by
    simp only [Nat.signedStirlingFirst_def]; decide
  rcases Prod.mk.inj hs with ⟨hs4, hsrest⟩
  rcases Prod.mk.inj hsrest with ⟨hs3, hsrest'⟩
  rcases Prod.mk.inj hsrest' with ⟨hs2, hs1⟩
  rw [hs4, hs3, hs2, hs1] at h
  linarith

/-- Explicit fourth-order recurrence
$\mathcal{F}(n, 4) = 10 \mathcal{F}(n - 1, 4) - 35 \mathcal{F}(n - 2, 4) +
50 \mathcal{F}(n - 3, 4) - 24 \mathcal{F}(n - 4, 4)$ for $5 \le n$. -/
theorem fibFubiniTriangle_four_rec {n : ℕ} (hn : 5 ≤ n) :
    (fibFubiniTriangle n 4 : ℤ) =
      10 * fibFubiniTriangle (n - 1) 4 - 35 * fibFubiniTriangle (n - 2) 4 +
        50 * fibFubiniTriangle (n - 3) 4 - 24 * fibFubiniTriangle (n - 4) 4 := by
  have h := sum_signedStirlingFirst_mul_fibFubiniTriangle_sub_eq_zero (k := 4) (by decide) hn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero] at h
  have hs : (Nat.signedStirlingFirst 5 5, Nat.signedStirlingFirst 5 4,
      Nat.signedStirlingFirst 5 3, Nat.signedStirlingFirst 5 2,
      Nat.signedStirlingFirst 5 1) = (1, -10, 35, -50, 24) := by
    simp only [Nat.signedStirlingFirst_def]; decide
  rcases Prod.mk.inj hs with ⟨hs5, hsrest⟩
  rcases Prod.mk.inj hsrest with ⟨hs4, hsrest1⟩
  rcases Prod.mk.inj hsrest1 with ⟨hs3, hsrest2⟩
  rcases Prod.mk.inj hsrest2 with ⟨hs2, hs1⟩
  rw [hs5, hs4, hs3, hs2, hs1] at h
  linarith

/-- Concrete counterexample at $n = 9$ ($9 \ge 6$) showing that the printed coefficient $-27$ of
$\mathcal{F}(n - 4, 5)$ in the fifth-column recurrence fails on the Fibonacci-Fubini triangle
($55608 \ne 57584$). -/
theorem not_fibFubiniTriangle_five_printed_rec :
    (fibFubiniTriangle 9 5 : ℤ) ≠
      15 * fibFubiniTriangle 8 5 - 85 * fibFubiniTriangle 7 5 +
        225 * fibFubiniTriangle 6 5 - 27 * fibFubiniTriangle 5 5 +
        120 * fibFubiniTriangle 4 5 := by
  simp only [fibFubiniTriangle_def]
  decide

/-- Repaired fifth-order recurrence for the fifth left-down diagonal of the Fibonacci-Fubini
triangle with coefficient $-274 = -s(6, 2)$: for $6 \le n$,
$\mathcal{F}(n, 5) = 15 \mathcal{F}(n - 1, 5) - 85 \mathcal{F}(n - 2, 5) +
225 \mathcal{F}(n - 3, 5) - 274 \mathcal{F}(n - 4, 5) + 120 \mathcal{F}(n - 5, 5)$. -/
theorem fibFubiniTriangle_five_rec {n : ℕ} (hn : 6 ≤ n) :
    (fibFubiniTriangle n 5 : ℤ) =
      15 * fibFubiniTriangle (n - 1) 5 - 85 * fibFubiniTriangle (n - 2) 5 +
        225 * fibFubiniTriangle (n - 3) 5 - 274 * fibFubiniTriangle (n - 4) 5 +
        120 * fibFubiniTriangle (n - 5) 5 := by
  have h := sum_signedStirlingFirst_mul_fibFubiniTriangle_sub_eq_zero (k := 5) (by decide) hn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero] at h
  have hs : (Nat.signedStirlingFirst 6 6, Nat.signedStirlingFirst 6 5,
      Nat.signedStirlingFirst 6 4, Nat.signedStirlingFirst 6 3,
      Nat.signedStirlingFirst 6 2, Nat.signedStirlingFirst 6 1) =
        (1, -15, 85, -225, 274, -120) := by
    simp only [Nat.signedStirlingFirst_def]; decide
  rcases Prod.mk.inj hs with ⟨hs6, hsrest⟩
  rcases Prod.mk.inj hsrest with ⟨hs5, hsrest1⟩
  rcases Prod.mk.inj hsrest1 with ⟨hs4, hsrest2⟩
  rcases Prod.mk.inj hsrest2 with ⟨hs3, hsrest3⟩
  rcases Prod.mk.inj hsrest3 with ⟨hs2, hs1⟩
  rw [hs6, hs5, hs4, hs3, hs2, hs1] at h
  linarith

end ConcreteRecurrences

/-! ### 4. Characteristic and minimal polynomials of left-down diagonals -/

section CharacteristicPolynomial

/-- The $0$-indexed $k$-th left-down diagonal sequence $m \mapsto \mathcal{F}(k + m, k)$ of the
Fibonacci-Fubini triangle over $\mathbb{Q}$. -/
def leftDiagSeq (k m : ℕ) : ℚ :=
  (fibFubiniTriangle (k + m) k : ℚ)

/-- Explicit formula for `leftDiagSeq`. -/
theorem leftDiagSeq_def (k m : ℕ) :
    leftDiagSeq k m = (fibFubiniTriangle (k + m) k : ℚ) := by
  rfl

@[simp]
theorem leftDiagSeq_zero_right (k : ℕ) :
    leftDiagSeq k 0 = (Nat.fib (k + 1) : ℚ) := by
  rw [leftDiagSeq_def, add_zero, fibFubiniTriangle_self]

/-- The monic polynomial $p^{(k)}(X) = \prod_{i=1}^k (X - i) \in \mathbb{Q}[X]$ whose roots are
$1, 2, \dots, k$. -/
noncomputable def leftDiagCharPoly (k : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.Icc 1 k, (Polynomial.X - Polynomial.C (i : ℚ))

/-- Explicit product definition of `leftDiagCharPoly`. -/
theorem leftDiagCharPoly_def (k : ℕ) :
    leftDiagCharPoly k = ∏ i ∈ Finset.Icc 1 k, (Polynomial.X - Polynomial.C (i : ℚ)) := by
  rfl

@[simp]
theorem leftDiagCharPoly_zero : leftDiagCharPoly 0 = 1 := by
  simp [leftDiagCharPoly_def]

/-- Multiplicative step $p^{(k+1)}(X) = p^{(k)}(X) \cdot (X - (k + 1))$ in $\mathbb{Q}[X]$. -/
theorem leftDiagCharPoly_succ (k : ℕ) :
    leftDiagCharPoly (k + 1) =
      leftDiagCharPoly k * (Polynomial.X - Polynomial.C ((k + 1 : ℕ) : ℚ)) := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : k + 1 ∉ Finset.Icc 1 k := by
    simp only [Finset.mem_Icc]
    omega
  rw [leftDiagCharPoly_def, leftDiagCharPoly_def, hIcc, Finset.prod_insert hnotMem, mul_comm]

/-- For every $k \in \mathbb{N}$, `leftDiagCharPoly k` is monic. -/
theorem monic_leftDiagCharPoly (k : ℕ) : (leftDiagCharPoly k).Monic := by
  induction k with
  | zero =>
    rw [leftDiagCharPoly_zero]
    exact monic_one
  | succ k ih =>
    rw [leftDiagCharPoly_succ]
    exact ih.mul (monic_X_sub_C _)

/-- The polynomial degree `natDegree` of `leftDiagCharPoly k` equals $k$. -/
@[simp]
theorem natDegree_leftDiagCharPoly (k : ℕ) : (leftDiagCharPoly k).natDegree = k := by
  induction k with
  | zero =>
    rw [leftDiagCharPoly_zero, natDegree_one]
  | succ k ih =>
    rw [leftDiagCharPoly_succ,
      (monic_leftDiagCharPoly k).natDegree_mul (monic_X_sub_C _), ih, natDegree_X_sub_C]

/-- The `WithBot ℕ`-valued `degree` of `leftDiagCharPoly k` equals $k$. -/
@[simp]
theorem degree_leftDiagCharPoly (k : ℕ) : (leftDiagCharPoly k).degree = k := by
  rw [degree_eq_natDegree (monic_leftDiagCharPoly k).ne_zero, natDegree_leftDiagCharPoly]

/-- Falling-factorial factorization $X \cdot p^{(k)}(X) = X^{\underline{k+1}}$ in
$\mathbb{Q}[X]$. -/
theorem X_mul_leftDiagCharPoly (k : ℕ) :
    Polynomial.X * leftDiagCharPoly k = descPochhammer ℚ (k + 1) := by
  induction k with
  | zero =>
    simp [descPochhammer_succ_right]
  | succ k ih =>
    rw [leftDiagCharPoly_succ, ← mul_assoc, ih, descPochhammer_succ_right ℚ (k + 1),
      C_eq_natCast]

/-- The degree-$i$ coefficient of $p^{(k)}(X)$ equals the signed Stirling number of the first kind
$s(k + 1, i + 1)$. -/
@[simp]
theorem coeff_leftDiagCharPoly (k i : ℕ) :
    (leftDiagCharPoly k).coeff i = (Nat.signedStirlingFirst (k + 1) (i + 1) : ℚ) := by
  have h := congrArg (fun p : ℚ[X] ↦ p.coeff (i + 1)) (X_mul_leftDiagCharPoly k)
  simpa [coeff_X_mul, coeff_descPochhammer] using h

private lemma leftDiagSeq_eq_smul_stirlingSecond (k : ℕ) :
    leftDiagSeq k =
      (Nat.fib (k + 1) : ℚ) • fun m : ℕ ↦ ((k + m).stirlingSecond k : ℚ) := by
  ext m
  simp [leftDiagSeq_def, fibFubiniTriangle_def]

private lemma annihilatorIdeal_leftDiagSeq_eq (k : ℕ) :
    LinearRecurrence.annihilatorIdeal (leftDiagSeq k) =
      LinearRecurrence.annihilatorIdeal (fun m : ℕ ↦ ((k + m).stirlingSecond k : ℚ)) := by
  have hfib : (Nat.fib (k + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (Nat.succ_pos k)).ne'
  ext P
  rw [LinearRecurrence.mem_annihilatorIdeal_iff, LinearRecurrence.mem_annihilatorIdeal_iff,
    leftDiagSeq_eq_smul_stirlingSecond, map_smul, smul_eq_zero]
  exact or_iff_right hfib

/-- For $1 \le k$, the $0$-indexed Stirling left-down diagonal sequence
$m \mapsto \genfrac{\{}{\}}{0pt}{}{k + m}{k}$ over $\mathbb{Q}$ solves the monic linear recurrence
associated to $p^{(k)}(X) = \prod_{i=1}^k (X - i)$. -/
theorem isSolution_stirlingSecond_leftDiag {k : ℕ} (hk : 1 ≤ k) :
    (LinearRecurrence.ofMonic (leftDiagCharPoly k)).IsSolution
      (fun m : ℕ ↦ ((k + m).stirlingSecond k : ℚ)) := by
  set v : ℕ → ℚ := fun m ↦ ((k + m).stirlingSecond k : ℚ)
  intro m
  simp_rw [LinearRecurrence.ofMonic_coeffs]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ -(leftDiagCharPoly k).coeff i * v (m + i)),
    LinearRecurrence.ofMonic_order, natDegree_leftDiagCharPoly]
  have hlead : (leftDiagCharPoly k).coeff k = 1 := by
    have hm := (monic_leftDiagCharPoly k).coeff_natDegree
    rwa [natDegree_leftDiagCharPoly] at hm
  suffices hsum0 :
      ∑ i ∈ Finset.range (k + 1), (leftDiagCharPoly k).coeff i * v (m + i) = 0 by
    rw [Finset.sum_range_succ, hlead, one_mul] at hsum0
    have hneg :
        ∑ i ∈ Finset.range k, -(leftDiagCharPoly k).coeff i * v (m + i) =
          -∑ i ∈ Finset.range k, (leftDiagCharPoly k).coeff i * v (m + i) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib]
    linarith
  rw [← Finset.sum_range_reflect (fun i ↦ (leftDiagCharPoly k).coeff i * v (m + i)) (k + 1)]
  simp only [Nat.add_sub_cancel, coeff_leftDiagCharPoly]
  have hvan :=
    congrArg (Int.cast (R := ℚ))
      (sum_signedStirlingFirst_mul_stirlingSecond_sub_eq_zero hk
        (show k + 1 ≤ 2 * k + m by omega)).symm
  rw [Int.cast_zero, Int.cast_sum] at hvan
  refine Eq.trans (Finset.sum_congr rfl fun j hj ↦ ?_) hvan
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hidx : k + (m + (k - j)) = 2 * k + m - j := by omega
  simp only [v, hidx, Int.cast_mul, Int.cast_natCast]

/-- For $1 \le k$, the $0$-indexed left-down diagonal sequence `leftDiagSeq k` of the
Fibonacci-Fubini triangle solves `LinearRecurrence.ofMonic (leftDiagCharPoly k)`. -/
theorem isSolution_leftDiagSeq {k : ℕ} (hk : 1 ≤ k) :
    (LinearRecurrence.ofMonic (leftDiagCharPoly k)).IsSolution (leftDiagSeq k) := by
  rw [← LinearRecurrence.charPoly_mem_annihilatorIdeal_iff, annihilatorIdeal_leftDiagSeq_eq,
    LinearRecurrence.charPoly_mem_annihilatorIdeal_iff]
  exact isSolution_stirlingSecond_leftDiag hk

private lemma splits_leftDiagCharPoly (k : ℕ) : (leftDiagCharPoly k).Splits := by
  induction k with
  | zero =>
    rw [leftDiagCharPoly_zero]
    exact Splits.one
  | succ k ih =>
    rw [leftDiagCharPoly_succ]
    exact ih.mul (Splits.X_sub_C _)

private lemma eval_leftDiagCharPoly (k : ℕ) (x : ℚ) :
    (leftDiagCharPoly k).eval x = ∏ i ∈ Finset.Icc 1 k, (x - (i : ℚ)) := by
  rw [leftDiagCharPoly_def, eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

private lemma eval_zero_leftDiagCharPoly_ne_zero (k : ℕ) :
    (leftDiagCharPoly k).eval 0 ≠ 0 := by
  rw [eval_leftDiagCharPoly]
  refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hcast : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa using hcast

private lemma stirlingSecond_leftDiag_eq_sum_image {k : ℕ} (hk : 1 ≤ k) :
    let s : Finset ℚ := (Finset.Icc 1 k).image (Nat.cast : ℕ → ℚ)
    ∃ q : ℚ → ℚ[X],
      (∀ j ∈ Finset.Icc 1 k, q (j : ℚ) ≠ 0) ∧
        ∀ m : ℕ, ((k + m).stirlingSecond k : ℚ) =
          ∑ θ ∈ s, (q θ).eval (m : ℚ) * θ ^ m := by
  intro s
  let idx : ℚ → ℕ := Function.invFun (Nat.cast : ℕ → ℚ)
  have hidx : ∀ j : ℕ, idx (j : ℚ) = j :=
    Function.leftInverse_invFun (Nat.cast_injective (R := ℚ))
  let c : ℚ → ℚ := fun θ ↦
    (-1 : ℚ) ^ (k - idx θ) * (k.choose (idx θ) : ℚ) * θ ^ k / (k.factorial : ℚ)
  have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  refine ⟨fun θ ↦ Polynomial.C (c θ), fun j hj ↦ ?_, fun m ↦ ?_⟩
  · rw [ne_eq, C_eq_zero]
    dsimp only [c]
    rw [hidx j]
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have h1 : (-1 : ℚ) ^ (k - j) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (k.choose j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjk).ne'
    have h3 : (j : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) hfac
  · rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.cast_injective hab)]
    have halt := congrArg (Int.cast (R := ℚ))
      (Nat.factorial_mul_stirlingSecond_eq_alternating_sum (k + m) k)
    push_cast at halt
    have hsub_range : Finset.Icc 1 k ⊆ Finset.range (k + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
    have hsum_eq :
        ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * (j : ℚ) ^ (k + m) =
          ∑ j ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * (j : ℚ) ^ (k + m) := by
      refine (Finset.sum_subset hsub_range fun j hj hnot ↦ ?_).symm
      have hj0 : j = 0 := by
        simp only [Finset.mem_range, Finset.mem_Icc, not_and_or] at hj hnot
        omega
      rw [hj0, Nat.cast_zero, zero_pow (by omega : k + m ≠ 0), mul_zero]
    rw [hsum_eq] at halt
    apply mul_left_cancel₀ hfac
    rw [halt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [eval_C, c, hidx j, pow_add]
    calc
      (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * ((j : ℚ) ^ k * (j : ℚ) ^ m)
          = (k.factorial : ℚ) *
              ((-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * (j : ℚ) ^ k / (k.factorial : ℚ) *
                (j : ℚ) ^ m) := by
          rw [← mul_assoc (k.factorial : ℚ), mul_div_cancel₀ _ hfac]
          ring

/-- For $1 \le k$, the minimal characteristic polynomial `LinearRecurrence.minCharPoly` of the
Stirling left-down diagonal sequence $m \mapsto \genfrac{\{}{\}}{0pt}{}{k + m}{k}$ over
$\mathbb{Q}$ is $p^{(k)}(X) = \prod_{i=1}^k (X - i)$. -/
theorem minCharPoly_stirlingSecond_leftDiag {k : ℕ} (hk : 1 ≤ k) :
    LinearRecurrence.minCharPoly (fun m : ℕ ↦ ((k + m).stirlingSecond k : ℚ)) =
      leftDiagCharPoly k := by
  set v : ℕ → ℚ := fun m ↦ ((k + m).stirlingSecond k : ℚ)
  set M : ℚ[X] := LinearRecurrence.minCharPoly v
  have hsol : (LinearRecurrence.ofMonic (leftDiagCharPoly k)).IsSolution v :=
    isSolution_stirlingSecond_leftDiag hk
  have hv_cf : LinearRecurrence.IsCFinite v := hsol.isCFinite
  have hM_monic : M.Monic := LinearRecurrence.monic_minCharPoly hv_cf
  have hM_dvd : M ∣ leftDiagCharPoly k := by
    have hdvd :=
      (LinearRecurrence.minCharPoly_dvd_charPoly_iff
        (LinearRecurrence.ofMonic (leftDiagCharPoly k)) v).mpr hsol
    rwa [LinearRecurrence.charPoly_ofMonic (monic_leftDiagCharPoly k)] at hdvd
  obtain ⟨Q, hQ⟩ := hM_dvd
  have hM_split : (LinearRecurrence.minRecurrence v).charPoly.Splits := by
    rw [LinearRecurrence.charPoly_minRecurrence hv_cf]
    exact (splits_leftDiagCharPoly k).of_dvd (monic_leftDiagCharPoly k).ne_zero ⟨Q, hQ⟩
  have hM_c0 : (LinearRecurrence.minRecurrence v).charPoly.coeff 0 ≠ 0 := by
    rw [LinearRecurrence.charPoly_minRecurrence hv_cf, coeff_zero_eq_eval_zero]
    intro h0
    apply eval_zero_leftDiagCharPoly_ne_zero k
    rw [hQ, eval_mul, h0, zero_mul]
  set s : Finset ℚ := (Finset.Icc 1 k).image (Nat.cast : ℕ → ℚ)
  have hroots_sub : M.roots.toFinset ⊆ s := by
    intro θ hθ
    have hroot : M.eval θ = 0 :=
      (mem_roots hM_monic.ne_zero).mp (Multiset.mem_toFinset.mp hθ)
    have hevalP : (leftDiagCharPoly k).eval θ = 0 := by
      rw [hQ, eval_mul, hroot, zero_mul]
    rw [eval_leftDiagCharPoly, Finset.prod_eq_zero_iff] at hevalP
    obtain ⟨i, hi, hsub0⟩ := hevalP
    exact Finset.mem_image.mpr ⟨i, hi, (sub_eq_zero.mp hsub0).symm⟩
  obtain ⟨P, -, hPeq⟩ :=
    (LinearRecurrence.minRecurrence v).exists_eq_sum_eval_mul_pow hM_split hM_c0
      (LinearRecurrence.isSolution_minRecurrence hv_cf)
  simp only [LinearRecurrence.charPoly_minRecurrence hv_cf] at hPeq
  obtain ⟨q, hq_ne, hq_eq⟩ := stirlingSecond_leftDiag_eq_sum_image hk
  let P' : ℚ → ℚ[X] := fun θ ↦ if θ ∈ M.roots.toFinset then P θ else 0
  have hP'_sum : ∀ m : ℕ, ∑ θ ∈ s, (P' θ).eval (m : ℚ) * θ ^ m =
      ∑ θ ∈ s, (q θ).eval (m : ℚ) * θ ^ m := by
    intro m
    rw [← hq_eq m, ← Finset.sum_subset hroots_sub]
    · change ∑ θ ∈ M.roots.toFinset, (P' θ).eval (m : ℚ) * θ ^ m = v m
      rw [hPeq m]
      refine Finset.sum_congr rfl fun θ hθ ↦ ?_
      have hθM : θ ∈ M.roots.toFinset := hθ
      rw [show P' θ = P θ from ite_eq_left hθM]
    · intro θ _ hnot
      simp only [P', ite_eq_right hnot, eval_zero, zero_mul]
  have hs_ne_zero : ∀ θ ∈ s, θ ≠ 0 := by
    intro θ hθ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hθ
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact Nat.cast_ne_zero.mpr (by omega)
  have hPq : ∀ θ ∈ s, P' θ = q θ :=
    (TauCeti.sum_eval_mul_pow_eq_iff hs_ne_zero).mp hP'_sum
  have hs_sub_roots : s ⊆ M.roots.toFinset := by
    intro θ hθ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hθ
    by_contra hnot
    have heq := hPq (j : ℚ) hθ
    simp only [P', ite_eq_right hnot] at heq
    exact hq_ne j hj heq.symm
  have hs_card : #s = k := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc, Nat.add_sub_cancel]
  have hk_le_deg : k ≤ M.natDegree := by
    calc
      k = #s := hs_card.symm
      _ ≤ #M.roots.toFinset := Finset.card_le_card hs_sub_roots
      _ ≤ M.roots.card := Multiset.toFinset_card_le M.roots
      _ ≤ M.natDegree := card_roots' M
  have hQ_monic : Q.Monic := hM_monic.of_mul_monic_left (hQ ▸ monic_leftDiagCharPoly k)
  have hdeg_mul : k = M.natDegree + Q.natDegree := by
    have h := congrArg Polynomial.natDegree hQ
    rwa [natDegree_leftDiagCharPoly,
      Polynomial.natDegree_mul hM_monic.ne_zero hQ_monic.ne_zero] at h
  have hQ_deg : Q.natDegree = 0 := by omega
  have hQ_one : Q = 1 := eq_one_of_monic_natDegree_zero hQ_monic hQ_deg
  rw [hQ, hQ_one, mul_one]

/-- For $1 \le k$, the minimal linear recurrence of the Stirling left-down diagonal sequence
$m \mapsto \genfrac{\{}{\}}{0pt}{}{k + m}{k}$ over $\mathbb{Q}$ has exact order $k$. -/
theorem minRecurrence_order_stirlingSecond_leftDiag {k : ℕ} (hk : 1 ≤ k) :
    (LinearRecurrence.minRecurrence (fun m : ℕ ↦ ((k + m).stirlingSecond k : ℚ))).order = k := by
  rw [LinearRecurrence.minRecurrence_order, minCharPoly_stirlingSecond_leftDiag hk,
    natDegree_leftDiagCharPoly]

/-- For $1 \le k$, the minimal characteristic polynomial `LinearRecurrence.minCharPoly` of the
$k$-th left-down diagonal sequence `leftDiagSeq k` of the Fibonacci-Fubini triangle over
$\mathbb{Q}$ is $p^{(k)}(X) = \prod_{i=1}^k (X - i)$. -/
theorem minCharPoly_leftDiagSeq {k : ℕ} (hk : 1 ≤ k) :
    LinearRecurrence.minCharPoly (leftDiagSeq k) = leftDiagCharPoly k := by
  rw [LinearRecurrence.minCharPoly_def, annihilatorIdeal_leftDiagSeq_eq,
    ← LinearRecurrence.minCharPoly_def, minCharPoly_stirlingSecond_leftDiag hk]

/-- For $1 \le k$, the minimal linear recurrence of `leftDiagSeq k` over $\mathbb{Q}$ has exact
order $k$. -/
theorem minRecurrence_order_leftDiagSeq {k : ℕ} (hk : 1 ≤ k) :
    (LinearRecurrence.minRecurrence (leftDiagSeq k)).order = k := by
  rw [LinearRecurrence.minRecurrence_order, minCharPoly_leftDiagSeq hk, natDegree_leftDiagCharPoly]

end CharacteristicPolynomial

end Papers.arxiv_2407_04409
