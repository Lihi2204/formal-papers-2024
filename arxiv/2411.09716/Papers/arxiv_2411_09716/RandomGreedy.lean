module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Peng, "Stable Tables",
   arXiv:2411.09716 (v1), https://arxiv.org/abs/2411.09716 (2024). Original paper copyright (c)
   2024 Kenny Peng, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable Tables: Randomized Greedy Matching Comparison

This module formalizes Section 7 (`\label{sec:random-matching}`) of Kenny Peng, *"Stable Tables"*
(`arXiv:2411.09716v1`), comparing stable circular-table matchings under random preferences with
sequential randomized greedy matching on path and cycle graphs.

Under randomized greedy matching, feasible adjacent pairs are selected sequentially uniformly at
random until no adjacent unmatched pair remains. Selecting any single pair on an $n$-person cycle
$C_n$ ($n \ge 3$) reduces the remaining table to a path $P_{n-2}$ of $n - 2$ people, and choosing
an edge uniformly on a path $P_m$ ($m \ge 2$) splits it into two independent subpaths $P_j$ and
$P_{m-2-j}$. Solving the resulting recurrence recovers Flory's alternating closed-form formula for
the expected number of unmatched vertices on $P_m$ and establishes that the per-person unmatched
probability $f^*(n)$ on $C_n$ converges to $1 / e^2 > 1 / 9$ as $n \to \infty$.

## Main declarations

- **Randomized greedy matching on paths and cycles**:
  - `Papers.«arxiv-2411.09716».pathGreedyUnmatchedExpected`: expected number $U_m$ of unmatched
    vertices under randomized greedy matching on the path $P_m$.
  - `Papers.«arxiv-2411.09716».cycleGreedyUnmatchedProb`: probability $f^*(n)$ that a given person
    at an $n$-person circular table $C_n$ is unmatched under randomized greedy matching.
  - `Papers.«arxiv-2411.09716».pathGreedyAllMatchedProb`,
    `Papers.«arxiv-2411.09716».cycleGreedyAllMatchedProb`: probability that every person is matched
    on $P_m$ and $C_n$, together with the $6$-person table evaluation
    `Papers.«arxiv-2411.09716».cycleGreedyAllMatchedProb_six` ($2/3$) and
    `Papers.«arxiv-2411.09716».cycleGreedyUnmatchedProb_six` ($1/9$).
- **Recurrence and Flory's closed-form formula (`\label{prop:random1}`)**:
  - `Papers.«arxiv-2411.09716».mul_pathGreedyUnmatchedExpected_eq_two_mul_sum`,
    `Papers.«arxiv-2411.09716».pathGreedyUnmatchedExpected_recurrence`: linear recurrences for
    $U_m$.
  - `Papers.«arxiv-2411.09716».floryPathFormula`: Flory's closed-form expression
    $\sum_{k=0}^{m-1} (-2)^k (m - k) / k!$ for $U_m$.
  - `Papers.«arxiv-2411.09716».pathGreedyUnmatchedExpected_eq_flory`: proof that
    `pathGreedyUnmatchedExpected m = floryPathFormula m` for all $m \in \mathbb{N}$.
  - `Papers.«arxiv-2411.09716».cycleGreedyUnmatchedProb_eq_flory`: repaired formula for $f^*(n)$
    ($n \ge 3$) including the normalizing factor $1/n$.
  - `Papers.«arxiv-2411.09716».unnormalizedRandomFormula`,
    `Papers.«arxiv-2411.09716».unnormalizedRandomFormula_six_ne_cycleGreedyUnmatchedProb_six`:
    evaluation at $n = 6$ showing that omitting $1/n$ yields $2/3 \ne 1/9$.
- **Asymptotic limit and comparison with stable matching**:
  - `Papers.«arxiv-2411.09716».tendsto_cycleGreedyUnmatchedProb`,
    `Papers.«arxiv-2411.09716».tendsto_cycleGreedyUnmatchedProb_one_div_exp_two`: convergence
    $\lim_{n \to \infty} f^*(n) = e^{-2} = 1 / e^2$.
  - `Papers.«arxiv-2411.09716».one_ninth_lt_exp_neg_two`,
    `Papers.«arxiv-2411.09716».one_ninth_lt_one_div_exp_two`: strict inequality $1 / 9 < 1 / e^2$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.09716v1`):

- `sec:random-matching` (line 391): `pathGreedyUnmatchedExpected`, `cycleGreedyUnmatchedProb`.
- `sec:random-matching` (line 393): `pathGreedyAllMatchedProb`, `cycleGreedyAllMatchedProb`,
  `pathGreedyAllMatchedProb_four`, `cycleGreedyAllMatchedProb_six`, `cycleGreedyUnmatchedProb_six`.
- `sec:random-matching` (lines 397–402, `\label{prop:random1}`): `floryPathFormula`,
  `pathGreedyUnmatchedExpected_eq_flory`, `cycleGreedyUnmatchedProb_eq_flory`,
  `unnormalizedRandomFormula`, `unnormalizedRandomFormula_six_ne_cycleGreedyUnmatchedProb_six`.
- `sec:random-matching` (lines 403–408): `tendsto_cycleGreedyUnmatchedProb`,
  `tendsto_cycleGreedyUnmatchedProb_one_div_exp_two`, `one_ninth_lt_exp_neg_two`,
  `one_ninth_lt_one_div_exp_two`.

## Formalization Notes

- In `\label{prop:random1}` (line 400 of `main.tex`), the formula
  written for the probability $f^*(n)$ that a given individual at an $n$-person circular table is
  unmatched omits the normalizing factor $1/n$, yielding the expected total number of unmatched
  people $U_{n-2}$ rather than the per-person probability $f^*(n) = U_{n-2} / n$. For $n = 6$, the
  unnormalized sum evaluates to $2/3$ whereas $f^*(6) = 1/9$
  (`unnormalizedRandomFormula_six_ne_cycleGreedyUnmatchedProb_six`), and dividing by $n$ yields the
  stated limit $\lim_{n \to \infty} f^*(n) = 1 / e^2$ (`tendsto_cycleGreedyUnmatchedProb`).
-/

@[expose] public section

namespace Papers.arxiv_2411_09716

open Filter Topology

/-! ### 1. Randomized greedy matching on paths and cycles -/

/-- Expected number of unmatched vertices under randomized greedy matching on a path graph $P_m$
with $m$ vertices: $0$ for $m = 0$, $1$ for $m = 1$, and for $m \ge 2$ the uniform average over
the $m - 1$ edges of the sum of expected unmatched counts on the two resulting subpaths $P_j$ and
$P_{m - 2 - j}$. -/
noncomputable def pathGreedyUnmatchedExpected : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
      (1 / ((m + 1 : ℕ) : ℝ)) *
        ∑ j ∈ (Finset.range (m + 1)).attach,
          (pathGreedyUnmatchedExpected j.1 + pathGreedyUnmatchedExpected (m - j.1))
termination_by m => m
decreasing_by
  · have := Finset.mem_range.mp j.2
    omega
  · omega

@[simp]
theorem pathGreedyUnmatchedExpected_zero : pathGreedyUnmatchedExpected 0 = 0 := by
  simp [pathGreedyUnmatchedExpected]

@[simp]
theorem pathGreedyUnmatchedExpected_one : pathGreedyUnmatchedExpected 1 = 1 := by
  simp [pathGreedyUnmatchedExpected]

/-- Unfolding equation for `pathGreedyUnmatchedExpected` at `m + 2`. -/
theorem pathGreedyUnmatchedExpected_add_two (m : ℕ) :
    pathGreedyUnmatchedExpected (m + 2) =
      (1 / ((m + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (m + 1),
          (pathGreedyUnmatchedExpected j + pathGreedyUnmatchedExpected (m - j)) := by
  rw [pathGreedyUnmatchedExpected]
  congr 1
  exact Finset.sum_attach (Finset.range (m + 1))
    (fun j ↦ pathGreedyUnmatchedExpected j + pathGreedyUnmatchedExpected (m - j))

/-- Recurrence equation for `pathGreedyUnmatchedExpected m` when `2 ≤ m`. -/
theorem pathGreedyUnmatchedExpected_two_le {m : ℕ} (hm : 2 ≤ m) :
    pathGreedyUnmatchedExpected m =
      (1 / (m - 1 : ℝ)) *
        ∑ j ∈ Finset.range (m - 1),
          (pathGreedyUnmatchedExpected j + pathGreedyUnmatchedExpected (m - 2 - j)) := by
  rcases m with _ | _ | k
  · omega
  · omega
  · rw [pathGreedyUnmatchedExpected_add_two]
    have hcast : ((k + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) - 1 := by
      push_cast
      ring
    have hlen : k + 2 - 1 = k + 1 := by omega
    rw [hcast, hlen]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 2

/-- On $P_2$, the single edge matches both vertices with probability $1$. -/
theorem pathGreedyUnmatchedExpected_two : pathGreedyUnmatchedExpected 2 = 0 := by
  rw [pathGreedyUnmatchedExpected_add_two]
  norm_num

/-- On $P_3$, either edge leaves $P_1$, giving expected unmatched count $1$. -/
theorem pathGreedyUnmatchedExpected_three : pathGreedyUnmatchedExpected 3 = 1 := by
  rw [pathGreedyUnmatchedExpected_add_two]
  norm_num [Finset.sum_range_succ, pathGreedyUnmatchedExpected_two]

/-- On $P_4$, choosing the middle edge leaves two isolated vertices while either outer edge
leaves $P_2$, giving expected unmatched count $2 / 3$. -/
theorem pathGreedyUnmatchedExpected_four : pathGreedyUnmatchedExpected 4 = 2 / 3 := by
  rw [pathGreedyUnmatchedExpected_add_two]
  norm_num [Finset.sum_range_succ, pathGreedyUnmatchedExpected_two,
    pathGreedyUnmatchedExpected_three]

/-- Probability $f^*(n)$ that a given person at an $n$-person circular table $C_n$ is unmatched
under randomized greedy matching: $0$ for $n = 0$ or $n = 2$, $1$ for $n = 1$, and
$U_{n-2} / n$ for $n \ge 3$ (by rotational symmetry after the first randomly chosen match leaves
a path $P_{n-2}$). -/
noncomputable def cycleGreedyUnmatchedProb (n : ℕ) : ℝ :=
  if n ≤ 2 then (if n = 1 then 1 else 0) else pathGreedyUnmatchedExpected (n - 2) / n

@[simp]
theorem cycleGreedyUnmatchedProb_zero : cycleGreedyUnmatchedProb 0 = 0 := by
  simp [cycleGreedyUnmatchedProb]

@[simp]
theorem cycleGreedyUnmatchedProb_one : cycleGreedyUnmatchedProb 1 = 1 := by
  simp [cycleGreedyUnmatchedProb]

@[simp]
theorem cycleGreedyUnmatchedProb_two : cycleGreedyUnmatchedProb 2 = 0 := by
  simp [cycleGreedyUnmatchedProb]

/-- For $n \ge 3$, $f^*(n)$ equals `pathGreedyUnmatchedExpected (n - 2) / n`. -/
theorem cycleGreedyUnmatchedProb_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    cycleGreedyUnmatchedProb n = pathGreedyUnmatchedExpected (n - 2) / n := by
  simp [cycleGreedyUnmatchedProb, show ¬ n ≤ 2 by omega]

/-- Probability that randomized greedy matching leaves no unmatched vertices on a path graph
$P_m$: $1$ for $m = 0$, $0$ for $m = 1$, and for $m \ge 2$ the uniform average over the $m - 1$
edges of the product of perfection probabilities on the two independent subpaths $P_j$ and
$P_{m - 2 - j}$. -/
noncomputable def pathGreedyAllMatchedProb : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | m + 2 =>
      (1 / ((m + 1 : ℕ) : ℝ)) *
        ∑ j ∈ (Finset.range (m + 1)).attach,
          pathGreedyAllMatchedProb j.1 * pathGreedyAllMatchedProb (m - j.1)
termination_by m => m
decreasing_by
  · have := Finset.mem_range.mp j.2
    omega
  · omega

@[simp]
theorem pathGreedyAllMatchedProb_zero : pathGreedyAllMatchedProb 0 = 1 := by
  simp [pathGreedyAllMatchedProb]

@[simp]
theorem pathGreedyAllMatchedProb_one : pathGreedyAllMatchedProb 1 = 0 := by
  simp [pathGreedyAllMatchedProb]

/-- Unfolding equation for `pathGreedyAllMatchedProb` at `m + 2`. -/
theorem pathGreedyAllMatchedProb_add_two (m : ℕ) :
    pathGreedyAllMatchedProb (m + 2) =
      (1 / ((m + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (m + 1),
          pathGreedyAllMatchedProb j * pathGreedyAllMatchedProb (m - j) := by
  rw [pathGreedyAllMatchedProb]
  congr 1
  exact Finset.sum_attach (Finset.range (m + 1))
    (fun j ↦ pathGreedyAllMatchedProb j * pathGreedyAllMatchedProb (m - j))

/-- Recurrence equation for `pathGreedyAllMatchedProb m` when `2 ≤ m`. -/
theorem pathGreedyAllMatchedProb_two_le {m : ℕ} (hm : 2 ≤ m) :
    pathGreedyAllMatchedProb m =
      (1 / (m - 1 : ℝ)) *
        ∑ j ∈ Finset.range (m - 1),
          pathGreedyAllMatchedProb j * pathGreedyAllMatchedProb (m - 2 - j) := by
  rcases m with _ | _ | k
  · omega
  · omega
  · rw [pathGreedyAllMatchedProb_add_two]
    have hcast : ((k + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) - 1 := by
      push_cast
      ring
    have hlen : k + 2 - 1 = k + 1 := by omega
    rw [hcast, hlen]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 2

/-- On $P_2$, randomized greedy matching produces a perfect matching with probability $1$. -/
theorem pathGreedyAllMatchedProb_two : pathGreedyAllMatchedProb 2 = 1 := by
  rw [pathGreedyAllMatchedProb_add_two]
  norm_num

/-- On $P_3$, randomized greedy matching produces a perfect matching with probability $0$. -/
theorem pathGreedyAllMatchedProb_three : pathGreedyAllMatchedProb 3 = 0 := by
  rw [pathGreedyAllMatchedProb_add_two]
  norm_num [Finset.sum_range_succ, pathGreedyAllMatchedProb_two]

/-- On $P_4$, two of the three edges lead to a perfect matching while the middle edge leaves two
isolated vertices, giving perfection probability $2 / 3$ (Section 7, line 393). -/
theorem pathGreedyAllMatchedProb_four : pathGreedyAllMatchedProb 4 = 2 / 3 := by
  rw [pathGreedyAllMatchedProb_add_two]
  norm_num [Finset.sum_range_succ, pathGreedyAllMatchedProb_two,
    pathGreedyAllMatchedProb_three]

/-- Probability that randomized greedy matching leaves every person matched at an $n$-person
circular table $C_n$: $1$ for $n = 0$, $0$ for $n = 1$, and the path perfection probability on
$P_{n - 2}$ for $n \ge 2$. -/
noncomputable def cycleGreedyAllMatchedProb (n : ℕ) : ℝ :=
  if n ≤ 1 then (if n = 0 then 1 else 0) else pathGreedyAllMatchedProb (n - 2)

@[simp]
theorem cycleGreedyAllMatchedProb_zero : cycleGreedyAllMatchedProb 0 = 1 := by
  simp [cycleGreedyAllMatchedProb]

@[simp]
theorem cycleGreedyAllMatchedProb_one : cycleGreedyAllMatchedProb 1 = 0 := by
  simp [cycleGreedyAllMatchedProb]

/-- For $n \ge 2$, `cycleGreedyAllMatchedProb n` equals `pathGreedyAllMatchedProb (n - 2)`. -/
theorem cycleGreedyAllMatchedProb_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    cycleGreedyAllMatchedProb n = pathGreedyAllMatchedProb (n - 2) := by
  simp [cycleGreedyAllMatchedProb, show ¬ n ≤ 1 by omega]

/-- At a $6$-person circular table, randomized greedy matching leaves everyone matched with
probability $2 / 3$ (Section 7, line 393). -/
theorem cycleGreedyAllMatchedProb_six : cycleGreedyAllMatchedProb 6 = 2 / 3 := by
  rw [cycleGreedyAllMatchedProb_of_two_le (by omega)]
  exact pathGreedyAllMatchedProb_four

/-- At a $6$-person circular table, the probability that a given person is unmatched under
randomized greedy matching is $(2 / 3) / 6 = 1 / 9$. -/
theorem cycleGreedyUnmatchedProb_six : cycleGreedyUnmatchedProb 6 = 1 / 9 := by
  rw [cycleGreedyUnmatchedProb_of_three_le (by omega)]
  norm_num [pathGreedyUnmatchedExpected_four]

/-! ### 2. Linear recurrences for `pathGreedyUnmatchedExpected` -/

/-- Symmetry of the subpaths $P_j$ and $P_{m - 2 - j}$ yields
$(m - 1) U_m = 2 \sum_{r = 0}^{m - 2} U_r$ for all $m \ge 2$. -/
theorem mul_pathGreedyUnmatchedExpected_eq_two_mul_sum {m : ℕ} (hm : 2 ≤ m) :
    ((m - 1 : ℕ) : ℝ) * pathGreedyUnmatchedExpected m =
      2 * ∑ r ∈ Finset.range (m - 1), pathGreedyUnmatchedExpected r := by
  rcases m with _ | _ | k
  · omega
  · omega
  · rw [show k + 2 - 1 = k + 1 by omega, pathGreedyUnmatchedExpected_add_two]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel hne, one_mul, Finset.sum_add_distrib]
    have hrefl :
        ∑ j ∈ Finset.range (k + 1), pathGreedyUnmatchedExpected (k - j) =
          ∑ j ∈ Finset.range (k + 1), pathGreedyUnmatchedExpected j :=
      Finset.sum_range_reflect pathGreedyUnmatchedExpected (k + 1)
    rw [hrefl]
    ring

/-- Differencing consecutive cumulative recurrences yields the second-order linear recurrence
$(m - 1) U_m = (m - 2) U_{m - 1} + 2 U_{m - 2}$ for all $m \ge 3$. -/
theorem pathGreedyUnmatchedExpected_recurrence {m : ℕ} (hm : 3 ≤ m) :
    ((m - 1 : ℕ) : ℝ) * pathGreedyUnmatchedExpected m =
      ((m - 2 : ℕ) : ℝ) * pathGreedyUnmatchedExpected (m - 1) +
        2 * pathGreedyUnmatchedExpected (m - 2) := by
  rw [mul_pathGreedyUnmatchedExpected_eq_two_mul_sum (by omega)]
  have hm1 : m - 1 = (m - 2) + 1 := by omega
  conv_lhs => rw [hm1]
  rw [Finset.sum_range_succ, mul_add]
  have hprev := mul_pathGreedyUnmatchedExpected_eq_two_mul_sum (m := m - 1) (by omega)
  rw [show m - 1 - 1 = m - 2 by omega] at hprev
  rw [← hprev]

/-! ### 3. Flory's closed-form formula and repaired Proposition 6 -/

/-- Flory's alternating closed-form formula $\sum_{k=0}^{m-1} (-2)^k (m - k) / k!$ for the
expected number of unmatched vertices on a path $P_m$. -/
noncomputable def floryPathFormula (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, ((-2 : ℝ) ^ k * ((m - k : ℕ) : ℝ)) / (Nat.factorial k : ℝ)

@[simp]
theorem floryPathFormula_zero : floryPathFormula 0 = 0 := by
  simp [floryPathFormula]

@[simp]
theorem floryPathFormula_one : floryPathFormula 1 = 1 := by
  simp [floryPathFormula]

/-- Flory's formula vanishes at $m = 2$. -/
theorem floryPathFormula_two : floryPathFormula 2 = 0 := by
  simp only [floryPathFormula, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]

private noncomputable def expNegTwoPartialSum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (-2 : ℝ) ^ k / (Nat.factorial k : ℝ)

private lemma floryPathFormula_add_one_eq (m : ℕ) :
    floryPathFormula (m + 1) =
      ((m + 1 : ℕ) : ℝ) * expNegTwoPartialSum (m + 1) + 2 * expNegTwoPartialSum m := by
  unfold floryPathFormula expNegTwoPartialSum
  have hsplit :
      ∑ k ∈ Finset.range (m + 1), ((-2 : ℝ) ^ k * ((m + 1 - k : ℕ) : ℝ)) / (Nat.factorial k : ℝ) =
        ∑ k ∈ Finset.range (m + 1),
          (((m + 1 : ℕ) : ℝ) * ((-2 : ℝ) ^ k / (Nat.factorial k : ℝ)) -
            ((-2 : ℝ) ^ k * (k : ℝ)) / (Nat.factorial k : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
    rw [Nat.cast_sub hle]
    ring
  rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have htail :
      ∑ k ∈ Finset.range (m + 1), ((-2 : ℝ) ^ k * (k : ℝ)) / (Nat.factorial k : ℝ) =
        -2 * ∑ j ∈ Finset.range m, (-2 : ℝ) ^ j / (Nat.factorial j : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
    field_simp [hj1]
  rw [htail]
  ring

private lemma floryPathFormula_recurrence (m : ℕ) :
    ((m + 2 : ℕ) : ℝ) * floryPathFormula (m + 3) =
      ((m + 1 : ℕ) : ℝ) * floryPathFormula (m + 2) + 2 * floryPathFormula (m + 1) := by
  rw [floryPathFormula_add_one_eq (m + 2), floryPathFormula_add_one_eq (m + 1),
    floryPathFormula_add_one_eq m]
  have hS1 :
      expNegTwoPartialSum (m + 1) =
        expNegTwoPartialSum m + (-2 : ℝ) ^ m / (Nat.factorial m : ℝ) := by
    simp [expNegTwoPartialSum, Finset.sum_range_succ]
  have hS2 :
      expNegTwoPartialSum (m + 2) =
        expNegTwoPartialSum (m + 1) + (-2 : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
    simp [expNegTwoPartialSum, Finset.sum_range_succ]
  have hS3 :
      expNegTwoPartialSum (m + 3) =
        expNegTwoPartialSum (m + 2) + (-2 : ℝ) ^ (m + 2) / (Nat.factorial (m + 2) : ℝ) := by
    simp [expNegTwoPartialSum, Finset.sum_range_succ]
  set b : ℝ := (-2 : ℝ) ^ m / (Nat.factorial (m + 1) : ℝ)
  have ht0 : (-2 : ℝ) ^ m / (Nat.factorial m : ℝ) = ((m + 1 : ℕ) : ℝ) * b := by
    dsimp [b]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm1]
  have ht1 : (-2 : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) = -2 * b := by
    dsimp [b]
    rw [pow_succ']
    ring
  have ht2 :
      ((m + 2 : ℕ) : ℝ) * ((-2 : ℝ) ^ (m + 2) / (Nat.factorial (m + 2) : ℝ)) = 4 * b := by
    dsimp [b]
    rw [Nat.factorial_succ, Nat.cast_mul, show (-2 : ℝ) ^ (m + 2) = 4 * (-2 : ℝ) ^ m by
      rw [pow_succ', pow_succ']; ring]
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm2]
  rw [hS3, hS2, hS1, ht0, ht1]
  have hL :
      ((m + 2 : ℕ) : ℝ) *
        (((m + 3 : ℕ) : ℝ) *
            (expNegTwoPartialSum m + ((m + 1 : ℕ) : ℝ) * b + -2 * b +
              (-2 : ℝ) ^ (m + 2) / (Nat.factorial (m + 2) : ℝ)) +
          2 * (expNegTwoPartialSum m + ((m + 1 : ℕ) : ℝ) * b + -2 * b)) =
        ((m + 2 : ℕ) : ℝ) *
            (((m + 3 : ℕ) : ℝ) * (expNegTwoPartialSum m + ((m + 1 : ℕ) : ℝ) * b + -2 * b) +
              2 * (expNegTwoPartialSum m + ((m + 1 : ℕ) : ℝ) * b + -2 * b)) +
          ((m + 3 : ℕ) : ℝ) *
            (((m + 2 : ℕ) : ℝ) * ((-2 : ℝ) ^ (m + 2) / (Nat.factorial (m + 2) : ℝ))) := by
    ring
  rw [hL, ht2]
  push_cast
  ring

/-- For every path length $m$, the expected number of unmatched vertices under randomized greedy
matching equals Flory's alternating sum `floryPathFormula m`. -/
theorem pathGreedyUnmatchedExpected_eq_flory (m : ℕ) :
    pathGreedyUnmatchedExpected m = floryPathFormula m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      rcases m with _ | _ | _ | k
      · simp
      · simp
      · rw [pathGreedyUnmatchedExpected_two, floryPathFormula_two]
      · have hrec := pathGreedyUnmatchedExpected_recurrence (m := k + 3) (by omega)
        rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] at hrec
        rw [ih (k + 2) (by omega), ih (k + 1) (by omega), ← floryPathFormula_recurrence k] at hrec
        have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        exact mul_left_cancel₀ hk2 hrec

/-- Repaired Proposition 6 (`\label{prop:random1}`): for every circular table of size $n \ge 3$,
the probability $f^*(n)$ that a given person is unmatched under randomized greedy matching is
$(1 / n) \sum_{k=0}^{n-3} (-2)^k (n - 2 - k) / k!$. -/
theorem cycleGreedyUnmatchedProb_eq_flory {n : ℕ} (hn : 3 ≤ n) :
    cycleGreedyUnmatchedProb n =
      (1 / (n : ℝ)) *
        ∑ k ∈ Finset.range (n - 2),
          ((-2 : ℝ) ^ k * ((n - 2 - k : ℕ) : ℝ)) / (Nat.factorial k : ℝ) := by
  rw [cycleGreedyUnmatchedProb_of_three_le hn, pathGreedyUnmatchedExpected_eq_flory,
    floryPathFormula, one_div_mul_eq_div]

/-- The unnormalized expression $\sum_{k=0}^{n-3} (-2)^k (n - 2 - k) / k!$ written in
`\label{prop:random1}` (line 400 of `main.tex`), which equals the
expected total number of unmatched people $U_{n-2}$ rather than the per-person probability
$f^*(n) = U_{n-2} / n$. -/
noncomputable def unnormalizedRandomFormula (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n - 2), ((-2 : ℝ) ^ k * ((n - 2 - k : ℕ) : ℝ)) / (Nat.factorial k : ℝ)

/-- `unnormalizedRandomFormula n` equals `floryPathFormula (n - 2)`. -/
theorem unnormalizedRandomFormula_eq_flory (n : ℕ) :
    unnormalizedRandomFormula n = floryPathFormula (n - 2) := rfl

/-- At $n = 6$, the unnormalized sum in `\label{prop:random1}` evaluates to $2 / 3$ (the expected
number of unmatched people at a $6$-person table). -/
theorem unnormalizedRandomFormula_six : unnormalizedRandomFormula 6 = 2 / 3 := by
  rw [unnormalizedRandomFormula_eq_flory, ← pathGreedyUnmatchedExpected_eq_flory]
  exact pathGreedyUnmatchedExpected_four

/-- Counterexample at $n = 6$ showing that `unnormalizedRandomFormula 6 = 2 / 3` differs from the
true per-person unmatched probability `cycleGreedyUnmatchedProb 6 = 1 / 9`. -/
theorem unnormalizedRandomFormula_six_ne_cycleGreedyUnmatchedProb_six :
    unnormalizedRandomFormula 6 ≠ cycleGreedyUnmatchedProb 6 := by
  rw [unnormalizedRandomFormula_six, cycleGreedyUnmatchedProb_six]
  norm_num

/-! ### 4. Asymptotic limit $1 / e^2$ and comparison $1 / 9 < 1 / e^2$ -/

private lemma tendsto_expNegTwoPartialSum :
    Tendsto expNegTwoPartialSum atTop (nhds (Real.exp (-2))) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (-2 : ℝ)).tendsto_sum_nat

private lemma tendsto_ratio_add_one_div_add_three :
    Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) atTop (nhds 1) := by
  have hden : Tendsto (fun m : ℕ ↦ ((m + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hzero : Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((m + 3 : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (2 : ℝ) / ((m + 3 : ℕ) : ℝ)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hzero
  rw [sub_zero] at hsub
  refine hsub.congr fun m ↦ ?_
  have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hm3]
  push_cast
  ring

private lemma tendsto_two_div_add_three :
    Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((m + 3 : ℕ) : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))

/-- As the table size $n \to \infty$, the probability $f^*(n)$ that a given individual is
unmatched under randomized greedy matching converges to $e^{-2} = 1 / e^2$ (line 405). -/
theorem tendsto_cycleGreedyUnmatchedProb :
    Tendsto cycleGreedyUnmatchedProb atTop (nhds (Real.exp (-2))) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 3]
  have hrew :
      ∀ m : ℕ,
        cycleGreedyUnmatchedProb (m + 3) =
          (((m + 1 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * expNegTwoPartialSum (m + 1) +
            ((2 : ℝ) / ((m + 3 : ℕ) : ℝ)) * expNegTwoPartialSum m := by
    intro m
    rw [cycleGreedyUnmatchedProb_of_three_le (by omega), show m + 3 - 2 = m + 1 by omega,
      pathGreedyUnmatchedExpected_eq_flory, floryPathFormula_add_one_eq]
    have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm3]
  simp_rw [hrew]
  have h1 := tendsto_ratio_add_one_div_add_three.mul
    (tendsto_expNegTwoPartialSum.comp (tendsto_add_atTop_nat 1))
  have h2 := tendsto_two_div_add_three.mul tendsto_expNegTwoPartialSum
  simpa using h1.add h2

private lemma exp_neg_two_eq_one_div_exp_two : Real.exp (-2) = 1 / Real.exp 2 := by
  rw [Real.exp_neg, one_div]

private lemma exp_neg_two_eq_inv_exp_one_sq : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by
  rw [Real.exp_neg, sq, ← Real.exp_add]
  norm_num

/-- Equivalent form $\lim_{n \to \infty} f^*(n) = 1 / e^2$ matching line 405 of Section 7. -/
theorem tendsto_cycleGreedyUnmatchedProb_one_div_exp_two :
    Tendsto cycleGreedyUnmatchedProb atTop (nhds (1 / Real.exp 2)) := by
  rw [← exp_neg_two_eq_one_div_exp_two]
  exact tendsto_cycleGreedyUnmatchedProb

/-- Equivalent form $\lim_{n \to \infty} f^*(n) = (e^2)^{-1}$. -/
theorem tendsto_cycleGreedyUnmatchedProb_inv_exp_one_sq :
    Tendsto cycleGreedyUnmatchedProb atTop (nhds ((Real.exp 1 ^ 2)⁻¹)) := by
  rw [← exp_neg_two_eq_inv_exp_one_sq]
  exact tendsto_cycleGreedyUnmatchedProb

/-- The limiting unmatched probability under randomized greedy matching exceeds the stable
matching limit $1 / 9$: $1 / 9 < e^{-2}$ (lines 407–408). -/
theorem one_ninth_lt_exp_neg_two : (1 / 9 : ℝ) < Real.exp (-2) := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 2 < 9 := by
    calc
      Real.exp 2 = Real.exp (1 + 1) := by norm_num
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
      _ < 3 * 3 := mul_lt_mul'' h1 h1 h0 h0
      _ = 9 := by norm_num
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 2)]
  norm_num
  exact h2

/-- Equivalent comparison $1 / 9 < 1 / e^2$ between the limiting unmatched probabilities of
stable matching and randomized greedy matching. -/
theorem one_ninth_lt_one_div_exp_two : (1 / 9 : ℝ) < 1 / Real.exp 2 := by
  rw [← exp_neg_two_eq_one_div_exp_two]
  exact one_ninth_lt_exp_neg_two

end Papers.arxiv_2411_09716
