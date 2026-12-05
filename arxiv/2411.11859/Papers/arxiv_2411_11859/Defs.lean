module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze, "On sums of powers of
   natural numbers", arXiv:2411.11859 (v1), https://arxiv.org/abs/2411.11859v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Definitions for Rising-Factorial Polynomial Expansions and Power Sums

Core definitions for the formalization of Eteri Samsonadze, *"On sums of powers of natural
numbers"* (`arXiv:2411.11859v1`).

## Main declarations

- `Papers.arxiv_2411_11859.risingDiffCoeff`: The forward-difference coefficient
  $d_i = \sum_{k=0}^i \frac{(-1)^k f(-k)}{k!(i-k)!}$ in the rising-factorial expansion of a
  polynomial $f \in K[X]$.
- `Papers.arxiv_2411_11859.risingPolyExpansion`: The rising-factorial expansion
  $f(0) + \sum_{i=1}^n d_i \, x(x+1)\cdots(x+i-1)$ in $K[X]$.
- `Papers.arxiv_2411_11859.polyPrefixSum` and `Papers.arxiv_2411_11859.polyPrefixSumPoly`:
  The finite sum $g(m) = \sum_{x=1}^m f(x)$ and its interpolating polynomial in $K[X]$.
- `Papers.arxiv_2411_11859.powerSumCoeff`: The power-sum coefficient
  $a_i = \frac{1}{i+1} \sum_{k=1}^i \frac{(-1)^k k^n}{k!(i-k)!}$.
- `Papers.arxiv_2411_11859.powerSum` and `Papers.arxiv_2411_11859.powerSumPoly`:
  The $n$-th power sum $S_n(m) = \sum_{x=1}^m x^n$ and its rising-factorial polynomial in $K[X]$.

## Source correspondence

- `risingDiffCoeff` and `risingPolyExpansion`: Equations (2.1) and (2.2) of Section 2 in
  `main.tex` (`arXiv:2411.11859v1`).
- `polyPrefixSum` and `polyPrefixSumPoly`: Definition of $g(m)$ and Equation (2.6) of Section 2.
- `powerSumCoeff`, `powerSum`, and `powerSumPoly`: Equations (1.1)–(1.2) of Section 1 and
  Equations (2.7)–(2.8) of Section 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11859

open Polynomial Finset Nat

section RisingExpansion

variable {K : Type*} [Field K]

/-- The $i$-th rising-factorial expansion coefficient
$d_i = \sum_{k=0}^i \frac{(-1)^k f(-k)}{k!(i-k)!}$ of a polynomial $f \in K[X]$. -/
def risingDiffCoeff (f : K[X]) (i : ℕ) : K :=
  ∑ k ∈ range (i + 1), (-1 : K) ^ k * f.eval (-(k : K)) / ((k ! : K) * ((i - k)! : K))

theorem risingDiffCoeff_def (f : K[X]) (i : ℕ) :
    risingDiffCoeff f i =
      ∑ k ∈ range (i + 1), (-1 : K) ^ k * f.eval (-(k : K)) / ((k ! : K) * ((i - k)! : K)) := by
  unfold risingDiffCoeff
  rfl

@[simp]
theorem risingDiffCoeff_zero (f : K[X]) : risingDiffCoeff f 0 = f.eval 0 := by
  simp [risingDiffCoeff]

theorem risingDiffCoeff_eq_choose [CharZero K] (f : K[X]) (i : ℕ) :
    risingDiffCoeff f i =
      ((i ! : K))⁻¹ * ∑ k ∈ range (i + 1), (-1 : K) ^ k * (i.choose k : K) * f.eval (-(k : K)) := by
  rw [risingDiffCoeff_def, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hchoose : (i.choose k : K) * (k ! : K) * ((i - k)! : K) = (i ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hki
  have hch_ne : (i.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hki).ne'
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hik_ne : ((i - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i - k))
  rw [← hchoose]
  field_simp [hch_ne, hk_ne, hik_ne]

/-- The degree-`n` rising-factorial expansion polynomial
$f(0) + \sum_{i=1}^n d_i \, x(x+1)\cdots(x+i-1)$ in $K[X]$. -/
noncomputable def risingPolyExpansion (f : K[X]) (n : ℕ) : K[X] :=
  C (f.eval 0) + ∑ i ∈ Icc 1 n, C (risingDiffCoeff f i) * ascPochhammer K i

theorem risingPolyExpansion_def (f : K[X]) (n : ℕ) :
    risingPolyExpansion f n =
      C (f.eval 0) + ∑ i ∈ Icc 1 n, C (risingDiffCoeff f i) * ascPochhammer K i := by
  unfold risingPolyExpansion
  rfl

@[simp]
theorem risingPolyExpansion_zero (f : K[X]) : risingPolyExpansion f 0 = C (f.eval 0) := by
  simp [risingPolyExpansion]

@[simp]
theorem eval_risingPolyExpansion (f : K[X]) (n : ℕ) (x : K) :
    (risingPolyExpansion f n).eval x =
      f.eval 0 + ∑ i ∈ Icc 1 n, risingDiffCoeff f i * (ascPochhammer K i).eval x := by
  rw [risingPolyExpansion_def, eval_add, eval_C]
  congr 1
  change evalRingHom x (∑ i ∈ Icc 1 n, C (risingDiffCoeff f i) * ascPochhammer K i) = _
  rw [map_sum]
  simp

theorem natDegree_risingPolyExpansion_le (f : K[X]) (n : ℕ) :
    (risingPolyExpansion f n).natDegree ≤ n := by
  rw [risingPolyExpansion_def]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    have hin : i ≤ n := (mem_Icc.mp hi).2
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [ascPochhammer_natDegree]
    exact hin

/-- The sum $g(m) = \sum_{x=1}^m f(x)$ of the values of $f \in K[X]$ at $x = 1, 2, \dots, m$. -/
def polyPrefixSum (f : K[X]) (m : ℕ) : K :=
  ∑ x ∈ Icc 1 m, f.eval (x : K)

theorem polyPrefixSum_def (f : K[X]) (m : ℕ) :
    polyPrefixSum f m = ∑ x ∈ Icc 1 m, f.eval (x : K) := by
  unfold polyPrefixSum
  rfl

@[simp]
theorem polyPrefixSum_zero (f : K[X]) : polyPrefixSum f 0 = 0 := by
  simp [polyPrefixSum]

theorem polyPrefixSum_succ (f : K[X]) (m : ℕ) :
    polyPrefixSum f (m + 1) = polyPrefixSum f m + f.eval ((m + 1 : ℕ) : K) := by
  rw [polyPrefixSum_def, polyPrefixSum_def, sum_Icc_succ_top (Nat.le_add_left 1 m)]

/-- The interpolating polynomial
$f(0) X + \sum_{i=1}^n \frac{d_i}{i+1} X(X+1)\cdots(X+i)$ representing $g(m)$. -/
noncomputable def polyPrefixSumPoly (f : K[X]) (n : ℕ) : K[X] :=
  C (f.eval 0) * X +
    ∑ i ∈ Icc 1 n, C (risingDiffCoeff f i / ((i : K) + 1)) * ascPochhammer K (i + 1)

theorem polyPrefixSumPoly_def (f : K[X]) (n : ℕ) :
    polyPrefixSumPoly f n =
      C (f.eval 0) * X +
        ∑ i ∈ Icc 1 n, C (risingDiffCoeff f i / ((i : K) + 1)) * ascPochhammer K (i + 1) := by
  unfold polyPrefixSumPoly
  rfl

@[simp]
theorem eval_polyPrefixSumPoly (f : K[X]) (n : ℕ) (x : K) :
    (polyPrefixSumPoly f n).eval x =
      f.eval 0 * x +
        ∑ i ∈ Icc 1 n,
          (risingDiffCoeff f i / ((i : K) + 1)) * (ascPochhammer K (i + 1)).eval x := by
  rw [polyPrefixSumPoly_def, eval_add, eval_mul, eval_C, eval_X]
  congr 1
  change evalRingHom x
    (∑ i ∈ Icc 1 n, C (risingDiffCoeff f i / ((i : K) + 1)) * ascPochhammer K (i + 1)) = _
  rw [map_sum]
  simp

end RisingExpansion

section PowerSumDefs

/-- The $i$-th power-sum coefficient
$a_i = \frac{1}{i+1} \sum_{k=1}^i \frac{(-1)^k k^n}{k!(i-k)!}$. -/
def powerSumCoeff (K : Type*) [Field K] (n i : ℕ) : K :=
  ((i : K) + 1)⁻¹ *
    ∑ k ∈ Icc 1 i, (-1 : K) ^ k * (k : K) ^ n / ((k ! : K) * ((i - k)! : K))

theorem powerSumCoeff_def (K : Type*) [Field K] (n i : ℕ) :
    powerSumCoeff K n i =
      ((i : K) + 1)⁻¹ *
        ∑ k ∈ Icc 1 i, (-1 : K) ^ k * (k : K) ^ n / ((k ! : K) * ((i - k)! : K)) := by
  unfold powerSumCoeff
  rfl

theorem powerSumCoeff_eq_choose (K : Type*) [Field K] [CharZero K] (n i : ℕ) :
    powerSumCoeff K n i =
      (((i + 1)! : K))⁻¹ * ∑ k ∈ Icc 1 i, (-1 : K) ^ k * (i.choose k : K) * (k : K) ^ n := by
  rw [powerSumCoeff_def, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hki : k ≤ i := (mem_Icc.mp hk).2
  have hchoose : (i.choose k : K) * (k ! : K) * ((i - k)! : K) = (i ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hki
  have hfac : ((i + 1)! : K) = ((i : K) + 1) * (i ! : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hch_ne : (i.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hki).ne'
  have hi1_ne : (i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hik_ne : ((i - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i - k))
  rw [hfac, ← hchoose]
  field_simp [hch_ne, hi1_ne, hk_ne, hik_ne]

@[simp]
theorem powerSumCoeff_one (K : Type*) [Field K] (n : ℕ) :
    powerSumCoeff K n 1 = -(2 : K)⁻¹ := by
  rw [powerSumCoeff_def, Icc_self, sum_singleton]
  have h2 : (1 : K) + 1 = (2 : K) := by norm_num
  simp [h2]

/-- The sum of the $n$-th powers of the first $m$ positive natural numbers,
$S_n(m) = \sum_{x=1}^m x^n$. -/
def powerSum (K : Type*) [Semiring K] (n m : ℕ) : K :=
  ∑ x ∈ Icc 1 m, (x : K) ^ n

theorem powerSum_def (K : Type*) [Semiring K] (n m : ℕ) :
    powerSum K n m = ∑ x ∈ Icc 1 m, (x : K) ^ n := by
  unfold powerSum
  rfl

@[simp]
theorem powerSum_zero (K : Type*) [Semiring K] (n : ℕ) : powerSum K n 0 = 0 := by
  simp [powerSum]

theorem powerSum_succ (K : Type*) [Semiring K] (n m : ℕ) :
    powerSum K n (m + 1) = powerSum K n m + ((m + 1 : ℕ) : K) ^ n := by
  rw [powerSum_def, powerSum_def, sum_Icc_succ_top (Nat.le_add_left 1 m)]

/-- The polynomial $(-1)^n \sum_{i=1}^n a_i \, X(X+1)\cdots(X+i)$ representing
$S_n(m) = \sum_{x=1}^m x^n$ in $K[X]$. -/
noncomputable def powerSumPoly (K : Type*) [Field K] (n : ℕ) : K[X] :=
  (-1 : K[X]) ^ n * ∑ i ∈ Icc 1 n, C (powerSumCoeff K n i) * ascPochhammer K (i + 1)

theorem powerSumPoly_def (K : Type*) [Field K] (n : ℕ) :
    powerSumPoly K n =
      (-1 : K[X]) ^ n * ∑ i ∈ Icc 1 n, C (powerSumCoeff K n i) * ascPochhammer K (i + 1) := by
  unfold powerSumPoly
  rfl

@[simp]
theorem eval_powerSumPoly (K : Type*) [Field K] (n : ℕ) (x : K) :
    (powerSumPoly K n).eval x =
      (-1 : K) ^ n * ∑ i ∈ Icc 1 n, powerSumCoeff K n i * (ascPochhammer K (i + 1)).eval x := by
  rw [powerSumPoly_def, eval_mul, eval_pow, eval_neg, eval_one]
  congr 1
  change evalRingHom x (∑ i ∈ Icc 1 n, C (powerSumCoeff K n i) * ascPochhammer K (i + 1)) = _
  rw [map_sum]
  simp

end PowerSumDefs

end Papers.arxiv_2411_11859
