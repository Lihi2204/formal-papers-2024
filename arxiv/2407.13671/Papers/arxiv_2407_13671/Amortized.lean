module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan van Brügge, "Liquid Amortization:
   Proving Amortized Complexity with LiquidHaskell (Functional Pearl)", arXiv:2407.13671,
   https://arxiv.org/abs/2407.13671, DOI: https://doi.org/10.1145/3677999.3678282. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Amortized Complexity Foundations: Banker's Method, Physicist's Method, and List Preliminaries

This module formalizes Section 2 (`main.tex:125–150`, Equation (1) `\label{eq:sum}`) and the
illustrative
refinement-type specifications of Section 3 (`main.tex:151–256`) of
Jan van Brügge, *Liquid Amortization: Proving Amortized Complexity with LiquidHaskell (Functional
Pearl)* (`arXiv:2407.13671`). All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2407_13671.BankerTrace`: an `n`-step execution with actual costs `cost`,
  bank-account deposits/withdrawals `delta`, and non-negative running balances starting from `0`
  (Section 2.1, `main.tex:135–138`).
* `Papers.arxiv_2407_13671.amortizedCost`: physicist's-method amortized cost
  `c + Φ(h') - Φ(h)` of a single state transition (Section 2.2, `main.tex:141`).
* `Papers.arxiv_2407_13671.div'`, `Papers.arxiv_2407_13671.listLength`,
  `Papers.arxiv_2407_13671.listAppend`: the reflected precondition division, non-negative list
  length, and list append examples from Section 3 (`main.tex:156–255`).

## Main results

* `Papers.arxiv_2407_13671.BankerTrace.sum_amortized_eq`,
  `Papers.arxiv_2407_13671.BankerTrace.sum_cost_le_sum_amortized`: in the banker's method,
  cumulative amortized cost equals cumulative actual cost plus the final non-negative bank balance,
  hence upper-bounds total actual cost (Section 2.1, `main.tex:135–138`).
* `Papers.arxiv_2407_13671.physicist_telescoping_sum`: Equation (1) (`\label{eq:sum}`,
  `main.tex:143–147`),
  `∑ i ∈ Finset.range n, (c (i + 1) + Φ (h (i + 1)) - Φ (h i)) =
    (∑ i ∈ Finset.range n, c (i + 1)) + Φ (h n) - Φ (h 0)`.
* `Papers.arxiv_2407_13671.physicist_sum_cost_le`,
  `Papers.arxiv_2407_13671.physicist_sum_cost_le_of_step_bound`: when `Φ (h 0) = 0` and
  `0 ≤ Φ (h n)`, total amortized cost overestimates total actual cost by `Φ (h n)` and bounds it
  from above (`main.tex:141–147`).
* `Papers.arxiv_2407_13671.bankerTrace_of_physicist`: every valid physicist's-method potential
  `Φ` with `Φ (h 0) = 0` and `∀ i, 0 ≤ Φ (h i)` induces a valid `BankerTrace` with balance
  `b i = Φ (h i)` and identical amortized costs.
* `Papers.arxiv_2407_13671.listLength_nonneg`, `Papers.arxiv_2407_13671.lengthP`: non-negativity
  of reflected list length (`main.tex:166–173`) and additivity under `listAppend`
  (`main.tex:215–255`).
-/

public section

namespace Papers.arxiv_2407_13671

universe u

/-! ### Section 2.1: Banker's Method (`main.tex:135–138`) -/

/-- A valid `n`-step banker's-method accounting trace (`main.tex:135–138`): step `i` incurs
actual time cost `cost i`, deposits (or withdraws, when negative) `delta i` time units into the
bank account, and maintains a non-negative account balance `balance (i + 1) = balance i + delta i`
starting from `balance 0 = 0`. -/
@[ext]
structure BankerTrace (n : ℕ) where
  /-- Actual runtime cost of each step `i < n`. -/
  cost : ℕ → ℤ
  /-- Net deposit (positive) or withdrawal (negative) at step `i < n`. -/
  delta : ℕ → ℤ
  /-- Bank-account balance before step `i` (and final balance at `i = n`). -/
  balance : ℕ → ℤ
  /-- The bank account initially holds `0` time units. -/
  balance_zero : balance 0 = 0
  /-- Each step updates the bank balance by `delta i`. -/
  balance_succ : ∀ i < n, balance (i + 1) = balance i + delta i
  /-- Withdrawals never drive the bank account negative. -/
  balance_nonneg : ∀ i ≤ n, 0 ≤ balance i

namespace BankerTrace

/-- The banker's-method amortized cost of step `i`: actual runtime cost plus net deposit
(`main.tex:137`). -/
@[expose] def amortized {n : ℕ} (B : BankerTrace n) (i : ℕ) : ℤ :=
  B.cost i + B.delta i

/-- Over `n` operations, the sum of banker's-method deposits equals the final bank balance. -/
theorem sum_delta_eq_balance {n : ℕ} (B : BankerTrace n) :
    ∑ i ∈ Finset.range n, B.delta i = B.balance n := by
  have haux : ∀ k ≤ n, ∑ i ∈ Finset.range k, B.delta i = B.balance k := by
    intro k hk
    induction k with
    | zero => simp [B.balance_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega), B.balance_succ k (by omega)]
  exact haux n le_rfl

/-- In the banker's method, cumulative amortized cost equals cumulative actual cost plus the
remaining bank balance `B.balance n` (`main.tex:137`). -/
theorem sum_amortized_eq {n : ℕ} (B : BankerTrace n) :
    ∑ i ∈ Finset.range n, B.amortized i =
      (∑ i ∈ Finset.range n, B.cost i) + B.balance n := by
  simp only [amortized, Finset.sum_add_distrib, B.sum_delta_eq_balance]

/-- Banker's-method soundness (`main.tex:137–138`): cumulative actual runtime cost over `n`
operations never exceeds cumulative amortized cost. -/
theorem sum_cost_le_sum_amortized {n : ℕ} (B : BankerTrace n) :
    ∑ i ∈ Finset.range n, B.cost i ≤ ∑ i ∈ Finset.range n, B.amortized i := by
  have hbal := B.balance_nonneg n le_rfl
  rw [B.sum_amortized_eq]
  omega

end BankerTrace

/-! ### Section 2.2: Physicist's Method and Equation (1) (`main.tex:139–150`) -/

/-- Physicist's-method amortized cost `c + Φ(h') - Φ(h)` of an operation with actual time cost
`c` transitioning from pre-state `h` to post-state `h'` (`main.tex:141`). -/
@[expose] def amortizedCost {S : Type u} (Φ : S → ℤ) (c : ℤ) (h h' : S) : ℤ :=
  c + Φ h' - Φ h

/-- Equation (1) (`\label{eq:sum}`, `main.tex:143–147`): for any chain of `n` operations
`1, 2, ..., n` with actual costs `c 1, ..., c n` and state sequence `h 0, h 1, ..., h n`, the sum
of amortized costs telescopes to `(∑_{i=1}^n c_i) + Φ(h_n) - Φ(h_0)`. -/
theorem physicist_telescoping_sum {S : Type u} (Φ : S → ℤ) (c : ℕ → ℤ) (h : ℕ → S) (n : ℕ) :
    ∑ i ∈ Finset.range n, amortizedCost Φ (c (i + 1)) (h i) (h (i + 1)) =
      (∑ i ∈ Finset.range n, c (i + 1)) + Φ (h n) - Φ (h 0) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [amortizedCost]
    omega

/-- Physicist's-method exact overestimation identity (`main.tex:141–147`): when the initial state
has potential `Φ (h 0) = 0`, the total amortized cost exceeds the total actual cost by exactly
`Φ (h n)`. -/
theorem physicist_sum_eq_add_potential {S : Type u} (Φ : S → ℤ) (c : ℕ → ℤ) (h : ℕ → S)
    (n : ℕ) (h0 : Φ (h 0) = 0) :
    ∑ i ∈ Finset.range n, amortizedCost Φ (c (i + 1)) (h i) (h (i + 1)) =
      (∑ i ∈ Finset.range n, c (i + 1)) + Φ (h n) := by
  rw [physicist_telescoping_sum, h0, sub_zero]

/-- Physicist's-method soundness (`main.tex:141–147`): if `Φ (h 0) = 0` and `0 ≤ Φ (h n)`, the
sum of amortized costs over operations `1, ..., n` is an upper bound on the sum of actual runtime
costs. -/
theorem physicist_sum_cost_le {S : Type u} (Φ : S → ℤ) (c : ℕ → ℤ) (h : ℕ → S) (n : ℕ)
    (h0 : Φ (h 0) = 0) (hn : 0 ≤ Φ (h n)) :
    ∑ i ∈ Finset.range n, c (i + 1) ≤
      ∑ i ∈ Finset.range n, amortizedCost Φ (c (i + 1)) (h i) (h (i + 1)) := by
  rw [physicist_sum_eq_add_potential Φ c h n h0]
  omega

/-- Per-operation upper-bound transfer (`main.tex:141–147`): if `Φ (h 0) = 0`, `0 ≤ Φ (h n)`,
and each step `i` has amortized cost bounded by `u (i + 1)`, then the total actual cost is bounded
by `∑ i ∈ Finset.range n, u (i + 1)`. -/
theorem physicist_sum_cost_le_of_step_bound {S : Type u} (Φ : S → ℤ) (c u : ℕ → ℤ) (h : ℕ → S)
    (n : ℕ) (h0 : Φ (h 0) = 0) (hn : 0 ≤ Φ (h n))
    (hstep : ∀ i < n, amortizedCost Φ (c (i + 1)) (h i) (h (i + 1)) ≤ u (i + 1)) :
    ∑ i ∈ Finset.range n, c (i + 1) ≤ ∑ i ∈ Finset.range n, u (i + 1) := by
  have hsum :
      ∑ i ∈ Finset.range n, amortizedCost Φ (c (i + 1)) (h i) (h (i + 1)) ≤
        ∑ i ∈ Finset.range n, u (i + 1) := by
    have haux : ∀ k ≤ n,
        ∑ i ∈ Finset.range k, amortizedCost Φ (c (i + 1)) (h i) (h (i + 1)) ≤
          ∑ i ∈ Finset.range k, u (i + 1) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have ihk := ih (by omega)
        have hsk := hstep k (by omega)
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        omega
    exact haux n le_rfl
  exact (physicist_sum_cost_le Φ c h n h0 hn).trans hsum

/-- Correspondence between Section 2.2 and Section 2.1: any state sequence with non-negative
potential `Φ` starting at `Φ (h 0) = 0` induces a valid `BankerTrace` whose balance after `i`
steps is `Φ (h i)` and whose step amortized cost equals `amortizedCost Φ`. -/
@[expose] def bankerTrace_of_physicist {S : Type u} (Φ : S → ℤ) (c : ℕ → ℤ) (h : ℕ → S) (n : ℕ)
    (h0 : Φ (h 0) = 0) (hnn : ∀ i ≤ n, 0 ≤ Φ (h i)) : BankerTrace n where
  cost i := c (i + 1)
  delta i := Φ (h (i + 1)) - Φ (h i)
  balance i := Φ (h i)
  balance_zero := h0
  balance_succ _ _ := by omega
  balance_nonneg := hnn

/-! ### Section 3: Illustrative Refinement Specifications (`main.tex:151–256`) -/

/-- Integer division guarded by the non-zero denominator refinement `{ x : Int | x ≠ 0 }`
(`main.tex:156–158`), satisfying Euclidean division `y * div' x y + x % y = x`. -/
@[expose] def div' (x : ℤ) (y : { v : ℤ // v ≠ 0 }) : ℤ :=
  x / y.val

/-- Non-zero denominator specification for `div'` (`main.tex:156–158`): Euclidean division
reconstructs `x` with non-negative remainder strictly smaller than `y.val.natAbs`. -/
theorem div'_ediv_add_emod (x : ℤ) (y : { v : ℤ // v ≠ 0 }) :
    y.val * div' x y + x % y.val = x ∧ 0 ≤ x % y.val ∧ x % y.val < (y.val.natAbs : ℤ) :=
  ⟨Int.mul_ediv_add_emod x y.val, Int.emod_nonneg x y.property,
    Int.emod_lt x y.property⟩

/-- Reflected integer-valued list length measure from Section 3 (`main.tex:166–170`). -/
@[expose] def listLength {α : Type u} : List α → ℤ
  | [] => 0
  | _ :: xs => 1 + listLength xs

@[simp]
theorem listLength_eq_natCast_length {α : Type u} (xs : List α) :
    listLength xs = (xs.length : ℤ) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [listLength, ih, List.length_cons]
    omega

/-- Refinement theorem `length :: [a] -> { x : Int | x >= 0 }` (`main.tex:167–172`). -/
theorem listLength_nonneg {α : Type u} (xs : List α) : 0 ≤ listLength xs := by
  rw [listLength_eq_natCast_length]
  exact Int.natCast_nonneg xs.length

/-- Reflected list concatenation from Section 3 (`main.tex:210–213`). -/
@[expose] def listAppend {α : Type u} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: listAppend xs ys

@[simp]
theorem listAppend_eq_append {α : Type u} (xs ys : List α) :
    listAppend xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [listAppend, ih]

/-- Equational proof example `lengthP` (`main.tex:215–255`):
`length (append xs ys) = length xs + length ys`. -/
theorem lengthP {α : Type u} (xs ys : List α) :
    listLength (listAppend xs ys) = listLength xs + listLength ys := by
  induction xs with
  | nil => simp [listAppend, listLength]
  | cons x xs ih =>
    calc
      listLength (listAppend (x :: xs) ys)
          = 1 + listLength (listAppend xs ys) := rfl
      _ = 1 + (listLength xs + listLength ys) := by rw [ih]
      _ = (1 + listLength xs) + listLength ys := by omega
      _ = listLength (x :: xs) + listLength ys := rfl

end Papers.arxiv_2407_13671
