module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yehonatan Fridman,
   "A Random-Player Game and Derangement Numbers", arXiv:2402.10246v1,
   https://arxiv.org/abs/2402.10246v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Derangements.Finite
public import Papers.arxiv_2402_10246.Game

/-!
# Alternative Telescoping Derivation of the Pile-Game Winning Probabilities

This file formalizes the purely algebraic derivation of the closed-form winning probabilities $R_n$
and $D_n$ in the alternating pile-removal game between the random player $\mathfrak{R}$ and the
deterministic player $\mathfrak{D}$, avoiding generating functions and differential equations.

Starting from the second-order linear recurrence
\[
  R_n = \frac{1}{n}\bigl(R_{n-2} + (n - 1) R_{n-1}\bigr) \qquad (n \ge 2)
\]
established from the Markov path law in `Papers.arxiv_2402_10246.Game`, we introduce the
first-difference sequence $a_n := R_n - R_{n-1}$, show that it satisfies the first-order recurrence
$a_n = -\frac{1}{n} a_{n-1}$ for $n \ge 2$ with $a_1 = 1$, deduce $a_n = \frac{(-1)^{n+1}}{n!}$ for
all $n \ge 1$, and telescope $R_n = R_0 + \sum_{k=1}^n a_k$ to obtain the alternating factorial
series formulas for $R_n$ and $D_n$, together with explicit evaluations at $n = 3, 4$ and a
path-measure benchmark at $n = 3$.

## Main declarations

* `Papers.arxiv_2402_10246.randomWinDiff`: first-difference sequence $a_n := R_n - R_{n-1}$ of the
  random player's winning probability, with boundary evaluations `randomWinDiff_zero`,
  `randomWinDiff_one`, and `randomWinDiff_two`.
* `Papers.arxiv_2402_10246.randomWinProb_sub_pred_eq`, `Papers.arxiv_2402_10246.randomWinDiff_rec`:
  algebraic rearrangement of the three-term recurrence into $a_n = (-1 / n) a_{n-1}$ for $n \ge 2$.
* `Papers.arxiv_2402_10246.randomWinDiff_eq_neg_one_pow_div_factorial`: closed form
  $a_n = (-1)^{n+1} / n!$ for $n \ge 1$.
* `Papers.arxiv_2402_10246.randomWinProb_eq_zero_add_sum_randomWinDiff`,
  `Papers.arxiv_2402_10246.randomWinProb_eq_sum_Icc_neg_one_pow_div_factorial`,
  `Papers.arxiv_2402_10246.randomWinProb_eq_one_sub_altSum_of_diff`,
  `Papers.arxiv_2402_10246.deterministicWinProb_eq_altSum_of_diff`: telescoping sum identities and
  closed alternating-series formulas for $R_n$ and $D_n$.
* `Papers.arxiv_2402_10246.randomWinProb_three`,
  `Papers.arxiv_2402_10246.deterministicWinProb_three`,
  `Papers.arxiv_2402_10246.randomWinProb_four`,
  `Papers.arxiv_2402_10246.deterministicWinProb_four`,
  `Papers.arxiv_2402_10246.exists_pileGameLaw_three_benchmark`: exact small-pile evaluations for
  $n = 3, 4$ and multi-round path-law benchmark at $n = 3$.

## Source correspondence

* `main.tex` (`arXiv:2402.10246v1`), Section 2.1 (`\label{alter}`):
  * Equation `\label{eq11}`: consumed via `Papers.arxiv_2402_10246.randomWinProb_rec` from
    `Papers.arxiv_2402_10246.Game`.
  * Equation `\label{eq12}` and definition $a_n := R_n - R_{n-1}$: `randomWinDiff`,
    `randomWinDiff_def`, `randomWinDiff_zero`, `randomWinDiff_one`, `randomWinDiff_two`,
    `randomWinProb_sub_pred_eq`, `randomWinDiff_rec`.
  * Equation `\label{eq13}`: `randomWinDiff_eq_neg_one_pow_div_factorial`.
  * Equation `\label{eq14}`: `randomWinProb_eq_zero_add_sum_randomWinDiff`,
    `randomWinProb_eq_sum_Icc_neg_one_pow_div_factorial`,
    `randomWinProb_eq_one_sub_altSum_of_diff`, `deterministicWinProb_eq_altSum_of_diff`.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2402_10246

/-! ### Successive difference sequence -/

/-- First-difference sequence $a_n := R_n - R_{n-1}$ of the random player's winning probability
(with `0 - 1 = 0` on `ℕ`, so $a_0 = 0$). -/
noncomputable def randomWinDiff (n : ℕ) : ℝ :=
  randomWinProb n - randomWinProb (n - 1)

/-- Unfolding equation for `randomWinDiff`. -/
theorem randomWinDiff_def (n : ℕ) :
    randomWinDiff n = randomWinProb n - randomWinProb (n - 1) := by
  rfl

/-- Boundary evaluation $a_0 = 0$. -/
@[simp]
theorem randomWinDiff_zero : randomWinDiff 0 = 0 := by
  rw [randomWinDiff_def, Nat.zero_sub, sub_self]

/-- Initial difference $a_1 = R_1 - R_0 = 1$. -/
@[simp]
theorem randomWinDiff_one : randomWinDiff 1 = 1 := by
  rw [randomWinDiff_def, Nat.sub_self, randomWinProb_one, randomWinProb_zero, sub_zero]

/-- Second difference $a_2 = R_2 - R_1 = -1 / 2$. -/
@[simp]
theorem randomWinDiff_two : randomWinDiff 2 = -1 / 2 := by
  have h21 : (2 : ℕ) - 1 = 1 := rfl
  rw [randomWinDiff_def, h21, randomWinProb_two, randomWinProb_one]
  ring

/-! ### First-order recurrence and factorial closed form for the differences -/

/-- For $n \ge 2$, subtracting $R_{n-1}$ from the three-term recurrence for $R_n$ yields
$R_n - R_{n-1} = \frac{1}{n}(R_{n-2} - R_{n-1})$. -/
theorem randomWinProb_sub_pred_eq {n : ℕ} (hn : 2 ≤ n) :
    randomWinProb n - randomWinProb (n - 1) =
      (1 / (n : ℝ)) * (randomWinProb (n - 2) - randomWinProb (n - 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [randomWinProb_rec hn]
  calc
    (1 / (n : ℝ)) * (randomWinProb (n - 2) + ((n : ℝ) - 1) * randomWinProb (n - 1)) -
        randomWinProb (n - 1)
      = (1 / (n : ℝ)) * (randomWinProb (n - 2) + ((n : ℝ) - 1) * randomWinProb (n - 1)) -
          ((1 / (n : ℝ)) * (n : ℝ)) * randomWinProb (n - 1) := by
        rw [one_div_mul_cancel hn0, one_mul]
    _ = (1 / (n : ℝ)) * (randomWinProb (n - 2) - randomWinProb (n - 1)) := by ring

/-- First-order recurrence $a_n = (-1 / n) a_{n-1}$ for the difference sequence
$a_n = R_n - R_{n-1}$ when $n \ge 2$. -/
theorem randomWinDiff_rec {n : ℕ} (hn : 2 ≤ n) :
    randomWinDiff n = (-1 / (n : ℝ)) * randomWinDiff (n - 1) := by
  rw [randomWinDiff_def, randomWinDiff_def, Nat.sub_sub, randomWinProb_sub_pred_eq hn]
  ring

/-- Closed-form identity $a_n = \frac{(-1)^{n+1}}{n!}$ for every $n \ge 1$. -/
theorem randomWinDiff_eq_neg_one_pow_div_factorial {n : ℕ} (hn : 1 ≤ n) :
    randomWinDiff n = (-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · rw [randomWinDiff_one]
      norm_num
    · have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hm2 : 2 ≤ m + 1 + 1 := Nat.succ_le_succ hm1
      have hsub : m + 1 + 1 - 1 = m + 1 := rfl
      rw [randomWinDiff_rec hm2, hsub, ih hm1, div_mul_div_comm, ← pow_succ', ← Nat.cast_mul,
        ← Nat.factorial_succ]

/-! ### Telescoping sum and alternating-series formulas -/

/-- Telescoping decomposition $R_n = R_0 + \sum_{k=1}^n a_k$ valid for all $n \in \mathbb{N}$. -/
theorem randomWinProb_eq_zero_add_sum_randomWinDiff (n : ℕ) :
    randomWinProb n = randomWinProb 0 + ∑ k ∈ Finset.Icc 1 n, randomWinDiff k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotMem, randomWinDiff_def, Nat.add_sub_cancel]
    linarith [ih]

/-- Positive-index alternating factorial sum $R_n = \sum_{k=1}^n \frac{(-1)^{k+1}}{k!}$ valid for
all $n \in \mathbb{N}$. -/
theorem randomWinProb_eq_sum_Icc_neg_one_pow_div_factorial (n : ℕ) :
    randomWinProb n = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k + 1) / (k.factorial : ℝ) := by
  rw [randomWinProb_eq_zero_add_sum_randomWinDiff, randomWinProb_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact randomWinDiff_eq_neg_one_pow_div_factorial (Finset.mem_Icc.mp hk).1

/-- Closed-form alternating-sum formula $R_n = 1 - \sum_{k=0}^n \frac{(-1)^k}{k!}$ derived by
telescoping the first differences $a_k = R_k - R_{k-1}$. -/
theorem randomWinProb_eq_one_sub_altSum_of_diff (n : ℕ) :
    randomWinProb n = 1 - ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) := by
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  rw [randomWinProb_eq_sum_Icc_neg_one_pow_div_factorial, hrange, Finset.sum_insert h0, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]
  have hneg :
      (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) =
        -(∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k / (k.factorial : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring
  linarith [hneg]

/-- Closed-form alternating-sum formula $D_n = \sum_{k=0}^n \frac{(-1)^k}{k!}$ for the deterministic
player's winning probability, derived from $D_n = 1 - R_n$ and the telescoping difference
formula. -/
theorem deterministicWinProb_eq_altSum_of_diff (n : ℕ) :
    deterministicWinProb n = ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) := by
  rw [deterministicWinProb_eq_one_sub_randomWinProb, randomWinProb_eq_one_sub_altSum_of_diff,
    sub_sub_cancel]

/-! ### Small-pile evaluations and multi-round path-law benchmark -/

/-- With $3$ elements in the pile, the random player $\mathfrak{R}$ wins with probability $2 / 3$.
-/
@[simp]
theorem randomWinProb_three : randomWinProb 3 = 2 / 3 := by
  have h32 : (3 : ℕ) - 2 = 1 := rfl
  have h31 : (3 : ℕ) - 1 = 2 := rfl
  rw [randomWinProb_rec (by decide), h32, h31, randomWinProb_one, randomWinProb_two]
  norm_num

/-- With $3$ elements in the pile, the deterministic player $\mathfrak{D}$ wins with probability
$1 / 3$. -/
@[simp]
theorem deterministicWinProb_three : deterministicWinProb 3 = 1 / 3 := by
  rw [deterministicWinProb_eq_one_sub_randomWinProb, randomWinProb_three]
  ring

/-- With $4$ elements in the pile, the random player $\mathfrak{R}$ wins with probability $5 / 8$.
-/
@[simp]
theorem randomWinProb_four : randomWinProb 4 = 5 / 8 := by
  have h42 : (4 : ℕ) - 2 = 2 := rfl
  have h41 : (4 : ℕ) - 1 = 3 := rfl
  rw [randomWinProb_rec (by decide), h42, h41, randomWinProb_two, randomWinProb_three]
  norm_num

/-- With $4$ elements in the pile, the deterministic player $\mathfrak{D}$ wins with probability
$3 / 8$. -/
@[simp]
theorem deterministicWinProb_four : deterministicWinProb 4 = 3 / 8 := by
  rw [deterministicWinProb_eq_one_sub_randomWinProb, randomWinProb_four]
  ring

/-- Concrete multi-round path-measure benchmark at initial pile size $n = 3$ (the smallest pile size
at which all three first-turn outcomes occur simultaneously: $k = 1$ continues recursively, $k = 2$
loses after $\mathfrak{D}$'s reply, and $k = 3$ clears the pile immediately), verifying that
`pileGameLaw 3` is a probability measure assigning real probabilities $2 / 3$ and $1 / 3$ to the
active pile-clearing events and matching the derangement ratio $d_3 / 3! = 2 / 6 = 1 / 3$. -/
theorem exists_pileGameLaw_three_benchmark :
    IsProbabilityMeasure (pileGameLaw 3) ∧
      (pileGameLaw 3).real pileGameRandomClearsEvent = 2 / 3 ∧
      (pileGameLaw 3).real pileGameDeterministicClearsEvent = 1 / 3 ∧
      deterministicWinProb 3 = (numDerangements 3 : ℝ) / (Nat.factorial 3 : ℝ) := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [← randomWinProb_eq_measureReal_clears, randomWinProb_three]
  · rw [← deterministicWinProb_eq_measureReal_clears (by decide), deterministicWinProb_three]
  · have hd3 : numDerangements 3 = 2 := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, numDerangements_add_two,
        show (2 : ℕ) = 0 + 2 from rfl, numDerangements_add_two,
        numDerangements_zero, numDerangements_one]
    have hf3 : Nat.factorial 3 = 6 := by decide
    rw [deterministicWinProb_three, hd3, hf3]
    norm_num

end Papers.arxiv_2402_10246
