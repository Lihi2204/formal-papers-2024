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

public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preliminaries on $k$-Bonacci Sequences, Stirling Recurrences, and Parks–Wills Sums

This module formalizes under standard Lean axioms the foundational sequences, recurrences,
initial-segment closed forms, compiled-source upper-bound analysis, and Parks–Wills partial-sum
identity from the introductory and preliminary sections of Muhammad Adam Dombrowski,
*Connecting the Stirling numbers and $k$-bonacci sums* (`arXiv:2407.18355v1`).

## Main declarations

* `Papers.arxiv_2407_18355.kBonacci`: the $k$-generalized Fibonacci ($k$-bonacci) sequence
  $f_n^{(k)}$ indexed by $n \in \mathbb{Z}$, with $f_n^{(k)} = 0$ for $n < 0$, $f_0^{(k)} = 1$,
  and $f_n^{(k)} = \sum_{i=1}^{k} f_{n-i}^{(k)}$ for $n \ge 1$.
* `Papers.arxiv_2407_18355.kBonacci_eq_two_pow`: closed form $f_n^{(k)} = 2^{n-1}$ for
  $1 \le n \le k$.
* `Papers.arxiv_2407_18355.kBonacci_step_recurrence`: two-term step recurrence
  $f_n^{(k)} = 2 f_{n-1}^{(k)} - f_{n-(k+1)}^{(k)}$ for $n \ge k + 1$.
* `Papers.arxiv_2407_18355.stirlingFirst_pos_recurrence`: positive-index recurrence for
  unsigned Stirling numbers of the first kind.
* `Papers.arxiv_2407_18355.kBonacciLiteralBound` and
  `Papers.arxiv_2407_18355.exists_kBonacciLiteralBound_discrepancy`: literal upper-limit $n$
  sequence and explicit discrepancy witness at $k = 2, m = 2$.
* `Papers.arxiv_2407_18355.kBonacciSum` and
  `Papers.arxiv_2407_18355.kBonacciSum_succ_eq_parksWills`: partial sums of non-zero
  $k$-bonacci numbers and the Parks–Wills alternating binomial summation formula.

## Source correspondence

Source file: `main.tex` (`arXiv:2407.18355v1`; see `Papers/arxiv_2407_18355/README.md` for
detailed formalization notes on the displayed $k$-bonacci recurrence):

* Section 1, Fibonacci introduction (`main.tex`, lines 87–91,
  `arXiv:2407.18355v1`): `fibonacci_initial_twelve` and `kBonacci_two_eq_fib`.
* Section 1, displayed $k$-bonacci recurrence and Footnote 2 (`main.tex`, lines 95–104, citing
  Parks and Wills, `arXiv:2208.01224`): `kBonacci`, `kBonacci_def`, `kBonacci_of_neg`,
  `kBonacci_zero`, `kBonacci_of_one_le`, `kBonacci_nat_succ`, `kBonacci_pos`, `kBonacci_pos_iff`,
  `kBonacci_eq_zero_iff`, `kBonacci_one`, `kBonacci_eq_two_pow`, and `kBonacci_step_recurrence`.
* Section 1, Eq. (1) (`main.tex`, line 109): `stirlingFirst_pos_recurrence`.
* Section 2.1, Footnote 3 (`main.tex`, line 128) and Section 3, Eq. (7)
  (`main.tex`, line 269, citing Parks and Wills, `arXiv:2208.01224`): `kBonacciSum`,
  `kBonacciSum_def`, `kBonacciSum_zero`, `kBonacciSum_succ`, `kBonacciSum_eq_two_pow`,
  `kBonacciSum_self`, `kBonacciSum_step_recurrence`, and `kBonacciSum_succ_eq_parksWills`.
-/

public section

namespace Papers.arxiv_2407_18355

/-! ### The $k$-bonacci sequence -/

private def kBonacciNat (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    ∑ i ∈ Finset.Icc 1 k,
      if h : 1 ≤ i ∧ i ≤ m + 1 then kBonacciNat k (m + 1 - i) else 0
  termination_by n => n
  decreasing_by omega

/-- The $k$-generalized Fibonacci ($k$-bonacci) sequence $f_n^{(k)}$ indexed by $n \in \mathbb{Z}$,
defined by $f_n^{(k)} = 0$ for $n < 0$, $f_0^{(k)} = 1$, and
$f_n^{(k)} = \sum_{i=1}^{k} f_{n-i}^{(k)}$ for $n \ge 1$. -/
def kBonacci (k : ℕ) (n : ℤ) : ℕ :=
  if n < 0 then 0 else kBonacciNat k n.toNat

/-- Every negative-index $k$-bonacci number vanishes. -/
theorem kBonacci_of_neg (k : ℕ) {n : ℤ} (hn : n < 0) : kBonacci k n = 0 := by
  simp [kBonacci, hn]

/-- The $0$-th $k$-bonacci number equals $1$ for every $k$. -/
@[simp, grind =]
theorem kBonacci_zero (k : ℕ) : kBonacci k 0 = 1 := by
  simp [kBonacci, kBonacciNat]

/-- For $n \ge 1$, the $n$-th $k$-bonacci number is the sum of the preceding $k$ terms. -/
theorem kBonacci_of_one_le (k : ℕ) {n : ℤ} (hn : 1 ≤ n) :
    kBonacci k n = ∑ i ∈ Finset.Icc 1 k, kBonacci k (n - (i : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
  clear hn
  rw [kBonacci]
  split_ifs with hnn
  · omega
  · have htoNat : (((m + 1 : ℕ) : ℤ)).toNat = m + 1 := by omega
    rw [htoNat, kBonacciNat]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [kBonacci]
    split_ifs with hcond hlt hlt
    · omega
    · have htn : (((m + 1 : ℕ) : ℤ) - (i : ℤ)).toNat = m + 1 - i := by omega
      rw [htn]
    · rfl
    · exfalso
      exact hcond ⟨hi1, by omega⟩

/-- Piecewise characterization of `kBonacci` over negative, zero, and positive integer indices. -/
theorem kBonacci_def (k : ℕ) (n : ℤ) :
    kBonacci k n =
      if n < 0 then 0
      else if n = 0 then 1
      else ∑ i ∈ Finset.Icc 1 k, kBonacci k (n - (i : ℤ)) := by
  split_ifs with hneg hzero
  · exact kBonacci_of_neg k hneg
  · subst hzero
    exact kBonacci_zero k
  · exact kBonacci_of_one_le k (by omega)

/-- Natural-number index recurrence for `kBonacci`, truncating negative-index summands at
$\min(k, m + 1)$. -/
theorem kBonacci_nat_succ (k m : ℕ) :
    kBonacci k ((m + 1 : ℕ) : ℤ) =
      ∑ i ∈ Finset.Icc 1 (min k (m + 1)), kBonacci k ((m + 1 - i : ℕ) : ℤ) := by
  rw [kBonacci_of_one_le k (by omega)]
  symm
  refine Finset.sum_subset_zero_on_sdiff
    (fun i hi => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      le_trans (Finset.mem_Icc.mp hi).2 (Nat.min_le_left _ _)⟩)
    (fun i hi => ?_)
    (fun i hi => ?_)
  · simp only [Finset.mem_sdiff, Finset.mem_Icc] at hi
    exact kBonacci_of_neg k (by omega)
  · have him : i ≤ m + 1 := le_trans (Finset.mem_Icc.mp hi).2 (Nat.min_le_right _ _)
    congr 1
    omega

/-- For $k \ge 1$ and $n \ge 0$, every $k$-bonacci number $f_n^{(k)}$ is strictly positive. -/
theorem kBonacci_pos {k : ℕ} (hk : 1 ≤ k) {n : ℤ} (hn : 0 ≤ n) : 0 < kBonacci k n := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [kBonacci_of_one_le k (by omega)]
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have heq : (((m + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (m : ℤ) := by omega
    rw [heq]
    omega

/-- For $k \ge 1$, $f_n^{(k)} > 0$ holds if and only if $n \ge 0$. -/
theorem kBonacci_pos_iff {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    0 < kBonacci k n ↔ 0 ≤ n := by
  refine ⟨fun h => ?_, kBonacci_pos hk⟩
  by_contra hneg
  rw [kBonacci_of_neg k (by omega)] at h
  exact lt_irrefl 0 h

/-- For $k \ge 1$, $f_n^{(k)} = 0$ holds if and only if $n < 0$. -/
theorem kBonacci_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    kBonacci k n = 0 ↔ n < 0 := by
  rw [← not_iff_not]
  push Not
  rw [Nat.pos_iff_ne_zero.symm]
  exact kBonacci_pos_iff hk n

/-- The $1$-bonacci sequence is identically $1$ on all non-negative integer indices. -/
theorem kBonacci_one (n : ℕ) : kBonacci 1 (n : ℤ) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [kBonacci_of_one_le 1 (by omega)]
    have hIcc : Finset.Icc (1 : ℕ) 1 = {1} := by decide
    rw [hIcc, Finset.sum_singleton]
    have heq : (((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (n : ℤ) := by omega
    rw [heq, ih]

/-- The $2$-bonacci sequence coincides with shifted standard Fibonacci numbers $F_{n+1}$. -/
theorem kBonacci_two_eq_fib (n : ℕ) : kBonacci 2 (n : ℤ) = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [kBonacci_of_one_le 2 (by omega)]
      have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      norm_num [kBonacci_of_neg]
    | m + 2 =>
      rw [kBonacci_of_one_le 2 (by omega)]
      have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      have h1 : (((m + 2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = ((m + 1 : ℕ) : ℤ) := by omega
      have h2 : (((m + 2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) = (m : ℤ) := by omega
      rw [h1, h2, ih (m + 1) (by omega), ih m (by omega), Nat.add_comm]
      exact (Nat.fib_add_two (n := m + 1)).symm

/-- The first twelve standard Fibonacci numbers $F_0, \dots, F_{11}$. -/
theorem fibonacci_initial_twelve :
    (List.range 12).map Nat.fib = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89] := by
  decide

/-- On the initial positive window $1 \le n \le k$, the $k$-bonacci numbers follow powers of two:
$f_n^{(k)} = 2^{n-1}$. -/
theorem kBonacci_eq_two_pow {k n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    kBonacci k (n : ℤ) = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  induction m with
  | zero =>
    rw [kBonacci_nat_succ]
    have hmin : min k (0 + 1) = 1 := by omega
    rw [hmin]
    simp
  | succ m ih =>
    have hmk : m + 1 ≤ k := by omega
    have ih' : kBonacci k ((m + 1 : ℕ) : ℤ) = 2 ^ m := ih (by omega) hmk
    rw [kBonacci_nat_succ k (m + 1)]
    have hmin : min k (m + 1 + 1) = m + 2 := by omega
    rw [hmin]
    have hsplit : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hshift :
        ∑ i ∈ Finset.Icc 2 (m + 2), kBonacci k ((m + 1 + 1 - i : ℕ) : ℤ) =
          ∑ j ∈ Finset.Icc 1 (m + 1), kBonacci k ((m + 1 - j : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Icc] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_Icc] at hi₁ hi₂
        omega
      · intro j hj
        refine ⟨j + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        congr 2
        omega
    have hprev :
        ∑ j ∈ Finset.Icc 1 (m + 1), kBonacci k ((m + 1 - j : ℕ) : ℤ) =
          kBonacci k ((m + 1 : ℕ) : ℤ) := by
      rw [kBonacci_nat_succ k m]
      have hmin' : min k (m + 1) = m + 1 := by omega
      rw [hmin']
    have hhead : (m + 1 + 1 - 1 : ℕ) = m + 1 := by omega
    rw [hhead, hshift, hprev, ih']
    simp [pow_succ]
    omega

/-- Two-term step recurrence $f_n^{(k)} = 2 f_{n-1}^{(k)} - f_{n-(k+1)}^{(k)}$ for $k \ge 1$ and
$n \ge k + 1$. -/
theorem kBonacci_step_recurrence {k n : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    (kBonacci k (n : ℤ) : ℤ) =
      2 * (kBonacci k ((n - 1 : ℕ) : ℤ) : ℤ) -
        (kBonacci k ((n - (k + 1) : ℕ) : ℤ) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hkm : k ≤ m := by omega
  have h1 : kBonacci k ((m + 1 : ℕ) : ℤ) =
      ∑ i ∈ Finset.Icc 1 k, kBonacci k (((m + 1 : ℕ) : ℤ) - (i : ℤ)) :=
    kBonacci_of_one_le k (by omega)
  have h2 : kBonacci k (m : ℤ) =
      ∑ j ∈ Finset.Icc 1 k, kBonacci k ((m : ℤ) - (j : ℤ)) :=
    kBonacci_of_one_le k (by omega)
  have hshift :
      ∑ j ∈ Finset.Icc 1 k, kBonacci k ((m : ℤ) - (j : ℤ)) =
        ∑ i ∈ Finset.Icc 2 (k + 1), kBonacci k (((m + 1 : ℕ) : ℤ) - (i : ℤ)) := by
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ _ j₂ _ h
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      refine ⟨i - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _
      congr 1
      omega
  have hadd :
      kBonacci k ((m + 1 : ℕ) : ℤ) + kBonacci k (((m + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) =
        ∑ i ∈ Finset.Icc 1 (k + 1), kBonacci k (((m + 1 : ℕ) : ℤ) - (i : ℤ)) := by
    have hsplitR : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplitR, Finset.sum_insert (by simp), h1, Nat.add_comm]
  have hsplitL :
      ∑ i ∈ Finset.Icc 1 (k + 1), kBonacci k (((m + 1 : ℕ) : ℤ) - (i : ℤ)) =
        kBonacci k (m : ℤ) + kBonacci k (m : ℤ) := by
    have hIcc : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ← hshift, ← h2]
    have hfirst : (((m + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (m : ℤ) := by omega
    rw [hfirst]
  have hsubNat : (((m + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) = ((m + 1 - (k + 1) : ℕ) : ℤ) :=
    (Nat.cast_sub (by omega : k + 1 ≤ m + 1)).symm
  have hnatEq :
      kBonacci k ((m + 1 : ℕ) : ℤ) + kBonacci k ((m + 1 - (k + 1) : ℕ) : ℤ) =
        2 * kBonacci k (m : ℤ) := by
    rw [← hsubNat, hadd, hsplitL, two_mul]
  have hintEq :
      (kBonacci k ((m + 1 : ℕ) : ℤ) : ℤ) + (kBonacci k ((m + 1 - (k + 1) : ℕ) : ℤ) : ℤ) =
        2 * (kBonacci k (m : ℤ) : ℤ) := by
    exact_mod_cast hnatEq
  have hm1 : (m + 1 - 1 : ℕ) = m := by omega
  rw [hm1]
  linarith

/-! ### Unsigned Stirling recurrence -/

/-- Recurrence relation for unsigned Stirling numbers of the first kind on positive arguments
$n > 0$ and $k > 0$: $S(n, k) = (n - 1) S(n - 1, k) + S(n - 1, k - 1)$. -/
theorem stirlingFirst_pos_recurrence {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    Nat.stirlingFirst n k =
      (n - 1) * Nat.stirlingFirst (n - 1) k + Nat.stirlingFirst (n - 1) (k - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-! ### Discrepancy analysis for literal upper summation bound $n$ -/

private def kBonacciLiteralBoundNat : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    ∑ i ∈ Finset.Icc 1 (m + 1),
      if h : 1 ≤ i ∧ i ≤ m + 1 then kBonacciLiteralBoundNat (m + 1 - i) else 0
  termination_by n => n
  decreasing_by omega

/-- Sequence defined by the literal upper summation limit $n$ in place of $k$: $0$ for $n < 0$,
$1$ for $n = 0$, and $\sum_{i=1}^{n} g_{n-i}$ for $n \ge 1$ (which omits $k$ altogether). -/
def kBonacciLiteralBound (n : ℤ) : ℕ :=
  if n < 0 then 0 else kBonacciLiteralBoundNat n.toNat

/-- Negative-index values of `kBonacciLiteralBound` vanish. -/
theorem kBonacciLiteralBound_of_neg {n : ℤ} (hn : n < 0) :
    kBonacciLiteralBound n = 0 := by
  simp [kBonacciLiteralBound, hn]

/-- At $n = 0$, `kBonacciLiteralBound` takes the value $1$. -/
@[simp, grind =]
theorem kBonacciLiteralBound_zero : kBonacciLiteralBound 0 = 1 := by
  simp [kBonacciLiteralBound, kBonacciLiteralBoundNat]

/-- For $n \ge 1$, `kBonacciLiteralBound` sums over $1 \le i \le n$. -/
theorem kBonacciLiteralBound_of_one_le {n : ℤ} (hn : 1 ≤ n) :
    kBonacciLiteralBound n =
      ∑ i ∈ Finset.Icc 1 n.toNat, kBonacciLiteralBound (n - (i : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
  clear hn
  have htoNat : (((m + 1 : ℕ) : ℤ)).toNat = m + 1 := by omega
  rw [kBonacciLiteralBound, htoNat]
  split_ifs with hnn
  · omega
  · rw [kBonacciLiteralBoundNat]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Icc.mp hi
    rw [kBonacciLiteralBound]
    split_ifs with hcond hlt hlt
    · omega
    · have htn : (((m + 1 : ℕ) : ℤ) - (i : ℤ)).toNat = m + 1 - i := by omega
      rw [htn]
    · exfalso
      exact hcond ⟨hi'.1, hi'.2⟩
    · exfalso
      exact hcond ⟨hi'.1, hi'.2⟩

/-- Piecewise characterization of `kBonacciLiteralBound` across negative, zero, and positive
integer indices. -/
theorem kBonacciLiteralBound_def (n : ℤ) :
    kBonacciLiteralBound n =
      if n < 0 then 0
      else if n = 0 then 1
      else ∑ i ∈ Finset.Icc 1 n.toNat, kBonacciLiteralBound (n - (i : ℤ)) := by
  split_ifs with hneg hzero
  · exact kBonacciLiteralBound_of_neg hneg
  · subst hzero
    exact kBonacciLiteralBound_zero
  · exact kBonacciLiteralBound_of_one_le (by omega)

/-- Under the literal upper summation limit $n$, `kBonacciLiteralBound n` equals $2^{n-1}$ for
all $n \ge 1$, independently of $k$. -/
theorem kBonacciLiteralBound_eq_two_pow {n : ℤ} (hn : 1 ≤ n) :
    kBonacciLiteralBound n = 2 ^ (n.toNat - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
  have htn : (((m + 1 : ℕ) : ℤ)).toNat = m + 1 := by omega
  rw [htn, Nat.add_sub_cancel]
  clear hn htn
  induction m with
  | zero =>
    rw [kBonacciLiteralBound_of_one_le (by omega)]
    have htn0 : (((0 + 1 : ℕ) : ℤ)).toNat = 1 := rfl
    rw [htn0]
    simp
  | succ m ih =>
    rw [kBonacciLiteralBound_of_one_le (by omega)]
    have htn1 : (((m + 1 + 1 : ℕ) : ℤ)).toNat = m + 2 := by omega
    rw [htn1]
    have hsplit : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hshift :
        ∑ i ∈ Finset.Icc 2 (m + 2),
            kBonacciLiteralBound (((m + 1 + 1 : ℕ) : ℤ) - (i : ℤ)) =
          ∑ j ∈ Finset.Icc 1 (m + 1),
            kBonacciLiteralBound (((m + 1 : ℕ) : ℤ) - (j : ℤ)) := by
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Icc] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_Icc] at hi₁ hi₂
        omega
      · intro j hj
        refine ⟨j + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        congr 1
        omega
    have hprev :
        ∑ j ∈ Finset.Icc 1 (m + 1),
            kBonacciLiteralBound (((m + 1 : ℕ) : ℤ) - (j : ℤ)) =
          kBonacciLiteralBound ((m + 1 : ℕ) : ℤ) := by
      rw [kBonacciLiteralBound_of_one_le (by omega)]
      have htnm : (((m + 1 : ℕ) : ℤ)).toNat = m + 1 := by omega
      rw [htnm]
    have hfirst : (((m + 1 + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = ((m + 1 : ℕ) : ℤ) := by omega
    rw [hfirst, hshift, hprev, ih, pow_succ]
    omega

/-- Witness at $k = 2, m = 2$ showing that `kBonacciLiteralBound` disagrees with both the shifted
Fibonacci sequence at $n = 3$ and the $2k$-bonacci partial-sum closed form. -/
theorem exists_kBonacciLiteralBound_discrepancy :
    ∃ k m : ℕ, 1 ≤ k ∧ 1 ≤ m ∧
      kBonacciLiteralBound 3 ≠ Nat.fib 4 ∧
      (∑ r ∈ Finset.range (m * k), (kBonacciLiteralBound (r : ℤ) : ℚ)) ≠
        (1 / 2 : ℚ) * (4 : ℚ) ^ k + (-(1 / 4 : ℚ) * (k : ℚ) + 1 / 4) * (2 : ℚ) ^ k := by
  refine ⟨2, 2, by omega, by omega, ?_, ?_⟩
  · rw [kBonacciLiteralBound_eq_two_pow (by omega)]
    decide
  · have hrange : Finset.range (2 * 2) = {0, 1, 2, 3} := by decide
    rw [hrange]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.sum_singleton]
    have h0 : kBonacciLiteralBound 0 = 1 := kBonacciLiteralBound_zero
    have h1 : kBonacciLiteralBound 1 = 1 := by
      simpa using kBonacciLiteralBound_eq_two_pow (n := 1) (by omega)
    have h2 : kBonacciLiteralBound 2 = 2 := by
      simpa using kBonacciLiteralBound_eq_two_pow (n := 2) (by omega)
    have h3 : kBonacciLiteralBound 3 = 4 := by
      simpa using kBonacciLiteralBound_eq_two_pow (n := 3) (by omega)
    norm_num [h0, h1, h2, h3]

/-! ### Partial sums of non-zero $k$-bonacci numbers and the Parks–Wills identity -/

/-- The sum $\sum_{r=0}^{N-1} f_r^{(k)}$ of the first $N$ non-zero $k$-bonacci numbers. -/
def kBonacciSum (k N : ℕ) : ℕ :=
  ∑ r ∈ Finset.range N, kBonacci k (r : ℤ)

/-- Unfolding characterization of `kBonacciSum` as a sum over `Finset.range N`. -/
theorem kBonacciSum_def (k N : ℕ) :
    kBonacciSum k N = ∑ r ∈ Finset.range N, kBonacci k (r : ℤ) := by
  rfl

/-- The empty partial sum of $k$-bonacci numbers vanishes. -/
@[simp, grind =]
theorem kBonacciSum_zero (k : ℕ) : kBonacciSum k 0 = 0 := by
  simp [kBonacciSum]

/-- Extending a $k$-bonacci partial sum by one term adds $f_N^{(k)}$. -/
theorem kBonacciSum_succ (k N : ℕ) :
    kBonacciSum k (N + 1) = kBonacciSum k N + kBonacci k (N : ℤ) := by
  simp [kBonacciSum, Finset.sum_range_succ]

private theorem kBonacciSum_eq_kBonacci_of_lt {k n : ℕ} (hnk : n < k) :
    kBonacciSum k (n + 1) = kBonacci k ((n + 1 : ℕ) : ℤ) := by
  rw [kBonacciSum_def, kBonacci_nat_succ k n]
  have hmin : min k (n + 1) = n + 1 := by omega
  rw [hmin]
  refine Finset.sum_bij (fun r _ => n + 1 - r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [Finset.mem_Icc]
    omega
  · intro r₁ hr₁ r₂ hr₂ h
    rw [Finset.mem_range] at hr₁ hr₂
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨n + 1 - i, ?_, by omega⟩
    rw [Finset.mem_range]
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    congr 2
    omega

/-- For $k \ge 1$ and $0 \le n \le k$, the sum of the first $n + 1$ non-zero $k$-bonacci numbers
equals $2^n$. -/
theorem kBonacciSum_eq_two_pow {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) :
    kBonacciSum k (n + 1) = 2 ^ n := by
  obtain hlt | rfl := lt_or_eq_of_le hn
  · rw [kBonacciSum_eq_kBonacci_of_lt hlt, kBonacci_eq_two_pow (by omega) (by omega)]
    simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [kBonacciSum_succ, kBonacciSum_eq_kBonacci_of_lt (Nat.lt_succ_self m),
      kBonacci_eq_two_pow (by omega) le_rfl]
    simp [pow_succ]
    omega

/-- For $k \ge 1$, the sum of the first $k$ non-zero $k$-bonacci numbers equals $2^{k-1}$. -/
theorem kBonacciSum_self {k : ℕ} (hk : 1 ≤ k) : kBonacciSum k k = 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using kBonacciSum_eq_two_pow (k := m + 1) (n := m) (by omega) (Nat.le_succ m)

/-- Two-term step recurrence for $k$-bonacci partial sums when $k \ge 1$ and $n \ge k + 1$:
$S_k(n + 1) = 2 S_k(n) - S_k(n - k)$. -/
theorem kBonacciSum_step_recurrence {k n : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    (kBonacciSum k (n + 1) : ℤ) =
      2 * (kBonacciSum k n : ℤ) - (kBonacciSum k (n - k) : ℤ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have hsum_k1 : kBonacciSum k (k + 1) = 2 ^ k := kBonacciSum_eq_two_pow hk le_rfl
    have hsum_1 : kBonacciSum k 1 = 1 := by
      simpa using kBonacciSum_eq_two_pow hk (Nat.zero_le k)
    have hsub : k + 1 - k = 1 := by omega
    have hterm := kBonacci_step_recurrence hk (le_rfl : k + 1 ≤ k + 1)
    have hk_val : kBonacci k (k : ℤ) = 2 ^ (k - 1) := kBonacci_eq_two_pow hk le_rfl
    have h2pow : 2 * (2 ^ (k - 1) : ℤ) = (2 ^ k : ℤ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp [pow_succ]
      ring
    rw [kBonacciSum_succ, Nat.cast_add, hsub, hsum_k1, hsum_1]
    have hk1 : (k + 1 - 1 : ℕ) = k := by omega
    have hk0 : (k + 1 - (k + 1) : ℕ) = 0 := by omega
    rw [hk1, hk0, Nat.cast_zero, kBonacci_zero, hk_val] at hterm
    push_cast at hterm ⊢
    linarith [hterm, h2pow]
  | succ d ih =>
    set m : ℕ := k + 1 + d
    have hm : k + 1 ≤ m := by omega
    have hstep := kBonacci_step_recurrence hk (by omega : k + 1 ≤ m + 1)
    have hm1 : (m + 1 - 1 : ℕ) = m := by omega
    have hmk : (m + 1 - (k + 1) : ℕ) = m - k := by omega
    rw [hm1, hmk] at hstep
    have hsub : m + 1 - k = (m - k) + 1 := by omega
    change (kBonacciSum k (m + 1 + 1) : ℤ) =
      2 * (kBonacciSum k (m + 1) : ℤ) - (kBonacciSum k (m + 1 - k) : ℤ)
    have hs1 : (kBonacciSum k (m + 1 + 1) : ℤ) =
        (kBonacciSum k (m + 1) : ℤ) + (kBonacci k ((m + 1 : ℕ) : ℤ) : ℤ) := by
      exact_mod_cast kBonacciSum_succ k (m + 1)
    have hs2 : (kBonacciSum k (m + 1) : ℤ) =
        (kBonacciSum k m : ℤ) + (kBonacci k (m : ℤ) : ℤ) := by
      exact_mod_cast kBonacciSum_succ k m
    have hs3 : (kBonacciSum k (m + 1 - k) : ℤ) =
        (kBonacciSum k (m - k) : ℤ) + (kBonacci k ((m - k : ℕ) : ℤ) : ℤ) := by
      rw [hsub]
      exact_mod_cast kBonacciSum_succ k (m - k)
    linarith [hs1, hs2, hs3, ih, hstep]

private def parksWillsTerm (k n j : ℕ) : ℤ :=
  (-1 : ℤ) ^ j * ((n - j * k).choose j : ℤ) * (2 : ℤ) ^ (n - j * (k + 1))

private theorem parksWillsTerm_eq_zero_of_div_lt {k n j : ℕ} (hj : n / (k + 1) < j) :
    parksWillsTerm k n j = 0 := by
  have hlt : n < j * (k + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp hj
  have hlt_sub : n - j * k < j := by
    rcases j with _ | j
    · simp at hlt
    · rw [Nat.mul_succ] at hlt
      omega
  have hchoose : (n - j * k).choose j = 0 := Nat.choose_eq_zero_of_lt hlt_sub
  simp [parksWillsTerm, hchoose]

private theorem parksWillsTerm_step {k n i : ℕ} (hi : (i + 1) * (k + 1) ≤ n) :
    2 * parksWillsTerm k (n - 1) (i + 1) - parksWillsTerm k (n - (k + 1)) i =
      parksWillsTerm k n (i + 1) := by
  have hjk : (i + 1) * k + 1 ≤ n := by nlinarith
  set a : ℕ := n - 1 - (i + 1) * k
  have ha_succ : n - (i + 1) * k = a + 1 := by omega
  have ha_sub : n - (k + 1) - i * k = a := by
    have hmul : (i + 1) * k = i * k + k := Nat.succ_mul i k
    omega
  set b : ℕ := n - (i + 1) * (k + 1)
  have hb_sub : n - (k + 1) - i * (k + 1) = b := by
    have hmul : (i + 1) * (k + 1) = i * (k + 1) + (k + 1) := Nat.succ_mul i (k + 1)
    omega
  have hpow_term :
      (a.choose (i + 1) : ℤ) * (2 * (2 : ℤ) ^ (n - 1 - (i + 1) * (k + 1))) =
        (a.choose (i + 1) : ℤ) * (2 : ℤ) ^ b := by
    obtain hlt | heq := lt_or_eq_of_le hi
    · have hb1 : b = (n - 1 - (i + 1) * (k + 1)) + 1 := by omega
      rw [hb1, pow_succ']
    · have hai : a = i := by
        have hmul : (i + 1) * (k + 1) = (i + 1) * k + (i + 1) := Nat.mul_succ (i + 1) k
        omega
      rw [hai, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)]
      simp
  have hpascal : ((a + 1).choose (i + 1) : ℤ) = (a.choose i : ℤ) + (a.choose (i + 1) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ a i
  unfold parksWillsTerm
  rw [ha_succ, ha_sub, hb_sub]
  change 2 * ((-1 : ℤ) ^ (i + 1) * (a.choose (i + 1) : ℤ) *
        (2 : ℤ) ^ (n - 1 - (i + 1) * (k + 1))) -
      (-1 : ℤ) ^ i * (a.choose i : ℤ) * (2 : ℤ) ^ b =
    (-1 : ℤ) ^ (i + 1) * ((a + 1).choose (i + 1) : ℤ) * (2 : ℤ) ^ b
  have hrew :
      2 * ((-1 : ℤ) ^ (i + 1) * (a.choose (i + 1) : ℤ) *
          (2 : ℤ) ^ (n - 1 - (i + 1) * (k + 1))) =
        (-1 : ℤ) ^ (i + 1) * ((a.choose (i + 1) : ℤ) *
          (2 * (2 : ℤ) ^ (n - 1 - (i + 1) * (k + 1)))) := by
    ring
  rw [hrew, hpow_term, hpascal, pow_succ]
  ring

/-- The Parks–Wills identity expressing the sum of the first $n + 1$ non-zero $k$-bonacci numbers
as an alternating binomial sum for $k \ge 1$:
$\sum_{r=0}^{n} f_r^{(k)} = \sum_{j=0}^{\lfloor n / (k+1) \rfloor} (-1)^j \binom{n - jk}{j}
2^{n - j(k+1)}$. -/
theorem kBonacciSum_succ_eq_parksWills {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (kBonacciSum k (n + 1) : ℤ) =
      ∑ j ∈ Finset.range (n / (k + 1) + 1),
        (-1 : ℤ) ^ j * ((n - j * k).choose j : ℤ) * (2 : ℤ) ^ (n - j * (k + 1)) := by
  change (kBonacciSum k (n + 1) : ℤ) = ∑ j ∈ Finset.range (n / (k + 1) + 1), parksWillsTerm k n j
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n ≤ k
    · have hdiv : n / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv, kBonacciSum_eq_two_pow hk hnk]
      simp [parksWillsTerm]
    · have hn : k + 1 ≤ n := by omega
      rw [kBonacciSum_step_recurrence hk hn]
      have hn1_succ : (n - 1) + 1 = n := by omega
      have hnk_succ : (n - (k + 1)) + 1 = n - k := by omega
      have ih1 : (kBonacciSum k n : ℤ) =
          ∑ j ∈ Finset.range ((n - 1) / (k + 1) + 1), parksWillsTerm k (n - 1) j := by
        simpa [hn1_succ] using ih (n - 1) (by omega)
      have ih2 : (kBonacciSum k (n - k) : ℤ) =
          ∑ j ∈ Finset.range ((n - (k + 1)) / (k + 1) + 1), parksWillsTerm k (n - (k + 1)) j := by
        simpa [hnk_succ] using ih (n - (k + 1)) (by omega)
      rw [ih1, ih2]
      set M : ℕ := (n - (k + 1)) / (k + 1)
      have hndiv : n / (k + 1) = M + 1 := by
        have hdecomp : n = (n - (k + 1)) + (k + 1) := by omega
        conv_lhs => rw [hdecomp]
        exact Nat.add_div_right (n - (k + 1)) (Nat.succ_pos k)
      have hn1_le : (n - 1) / (k + 1) + 1 ≤ M + 2 := by
        have hle := Nat.div_le_div_right (c := k + 1) (by omega : n - 1 ≤ n)
        omega
      have hext :
          ∑ j ∈ Finset.range ((n - 1) / (k + 1) + 1), parksWillsTerm k (n - 1) j =
            ∑ j ∈ Finset.range (M + 2), parksWillsTerm k (n - 1) j := by
        refine Finset.sum_subset (Finset.range_mono hn1_le) fun j _ hjNot => ?_
        rw [Finset.mem_range] at hjNot
        exact parksWillsTerm_eq_zero_of_div_lt (by omega)
      rw [hext, hndiv]
      change 2 * ∑ j ∈ Finset.range (M + 2), parksWillsTerm k (n - 1) j -
          ∑ i ∈ Finset.range (M + 1), parksWillsTerm k (n - (k + 1)) i =
        ∑ j ∈ Finset.range (M + 2), parksWillsTerm k n j
      rw [Finset.sum_range_succ' (fun j => parksWillsTerm k (n - 1) j) (M + 1),
        Finset.sum_range_succ' (fun j => parksWillsTerm k n j) (M + 1)]
      have hzero : 2 * parksWillsTerm k (n - 1) 0 = parksWillsTerm k n 0 := by
        unfold parksWillsTerm
        have hn_pos : n = (n - 1) + 1 := by omega
        conv_rhs => rw [hn_pos]
        simp [pow_succ']
      have hsum_eq :
          2 * ∑ i ∈ Finset.range (M + 1), parksWillsTerm k (n - 1) (i + 1) -
              ∑ i ∈ Finset.range (M + 1), parksWillsTerm k (n - (k + 1)) i =
            ∑ i ∈ Finset.range (M + 1), parksWillsTerm k n (i + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hiM : i ≤ M := by omega
        have hi_mul : i * (k + 1) ≤ n - (k + 1) :=
          le_trans (Nat.mul_le_mul_right (k + 1) hiM) (Nat.div_mul_le_self (n - (k + 1)) (k + 1))
        have hmul : (i + 1) * (k + 1) = i * (k + 1) + (k + 1) := Nat.succ_mul i (k + 1)
        exact parksWillsTerm_step (by omega)
      linarith

end Papers.arxiv_2407_18355
