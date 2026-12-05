module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "New formulas involving
   Bernoulli and Stirling numbers of both kinds", arXiv:2410.05207,
   https://arxiv.org/abs/2410.05207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.UmbralCalculus.Integral
public import PaperLib.NumberTheory.BernoulliPolynomial.DiscreteAntidifference
public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Preliminaries on Stirling Numbers, Bernoulli Numbers of Both Kinds, and Polynomial Operators

This module formalizes Section 1 of Bakir Farhi, *New Formulas Involving Bernoulli and Stirling
Numbers of Both Kinds* (`arXiv:2410.05207`), under standard Lean axioms, together with
supporting Pochhammer and umbral-calculus lemmas used in Section 2.

## Main declarations

- **Stirling numbers and Pochhammer bases**:
  `descPochhammer_eq_sum_signedStirlingFirst_X_pow`,
  `X_pow_eq_sum_stirlingSecond_mul_descPochhammer`, `signedStirlingFirst_recurrence`,
  `stirlingSecond_recurrence`, `sum_Icc_signedStirlingFirst_mul_stirlingSecond`,
  `sum_Icc_stirlingSecond_mul_signedStirlingFirst`, `neg_one_pow_mul_signedStirlingFirst_eq`,
  `neg_one_pow_mul_signedStirlingFirst_nonneg`, `abs_signedStirlingFirst_int`,
  `abs_cast_signedStirlingFirst`, `signedStirlingFirst_eq_neg_one_pow_mul_abs`,
  `ascPochhammer_eq_prod_range`, `ascPochhammer_eq_sum_neg_one_pow_mul_signedStirlingFirst`,
  `ascPochhammer_eq_sum_abs_signedStirlingFirst`, `ascPochhammer_pred_comp_X_add_one_eq_sum_abs`,
  `prod_Icc_X_add_C_eq_sum_abs_signedStirlingFirst`, `eq_of_sum_C_mul_descPochhammer_eq`,
  `descPochhammer_mul_comp_sub`, `descPochhammer_comp_X_add_C`, `descPochhammer_eval_add`,
  `descPochhammer_eval_self`, `descPochhammer_eval_neg_one`.
- **Bernoulli numbers of the second kind**:
  `bernoulliSecondPowerSeries`, `bernoulliSecond`, `bernoulliSecondPowerSeries_mul_logOverX`,
  `bernoulliSecondPowerSeries_mul_log`, `coeff_bernoulliSecondPowerSeries`,
  `bernoulliSecondPowerSeries_eq_subst_log`, `bernoulliSecond_eq_sum_signedStirlingFirst_div`,
  `bernoulliSecond_eq_antideriv_descPochhammer`, `bernoulliSecond_eq_integral_descPochhammer`,
  `abs_bernoulliSecond_le_factorial`, `hasSum_bernoulliSecond_div_factorial`,
  `bernoulliSecond_zero`, `bernoulliSecond_one`, `bernoulliSecond_two`, `bernoulliSecond_three`,
  `bernoulliSecond_four`.
- **Polynomial operators and Bernoulli polynomial identities**:
  `bernoulliPoly_generating_series`, `bernoulli_eval_zero_eq`, `polyShift`,
  `fwdDiffLinearMap_eq_polyShift_sub_id`, `polyShift_eq_umbralAct_rescale_exp`,
  `fwdDiffLinearMap_eq_umbralAct_exp_sub_one`,
  `iterate_fwdDiffLinearMap_eq_umbralAct_exp_sub_one_pow`, `umbralAct_subst_exp_sub_one`,
  `derivative_eq_sum_iterate_fwdDiffLinearMap`, `fwdDiff_descPochhammer_succ`,
  `fwdDiff_descPochhammer`, `iterate_fwdDiff_descPochhammer`, `fwdDiff_bernoulli`,
  `derivative_bernoulli_eq`, `iterate_derivative_bernoulli`,
  `eval_zero_iterate_derivative_bernoulli`, `bernoulli_eq_sum_choose_bernoulli_mul_X_pow`,
  `antideriv_bernoulli`, `eval_one_antideriv_bernoulli`, `integral_bernoulli_eq_zero`,
  `derivative_eq_derivative_iff`, `fwdDiffLinearMap_eq_fwdDiffLinearMap_iff`,
  `fwdDiff_descPochhammer_div_succ`, `fwdDiff_eq_descPochhammer_iff`,
  `fwdDiff_bernoulli_div_succ`, `fwdDiff_eq_X_pow_iff`.

## Source correspondence

Source file: `main.tex`, Section 1 (`\label{sec1}`, lines 102–176):

- `\label{eq1}`: `descPochhammer_eq_sum_signedStirlingFirst_X_pow`
- `\label{eq2}`: `X_pow_eq_sum_stirlingSecond_mul_descPochhammer`
- `\label{eq3}`: `signedStirlingFirst_recurrence`
- `\label{eq4}`: `stirlingSecond_recurrence`
- `\label{eq5}`: `sum_Icc_signedStirlingFirst_mul_stirlingSecond`
- `\label{eq6}`: `sum_Icc_stirlingSecond_mul_signedStirlingFirst`
- `\label{eq17}`: `ascPochhammer_eq_prod_range`, `ascPochhammer_eq_sum_abs_signedStirlingFirst`,
  `ascPochhammer_eq_sum_neg_one_pow_mul_signedStirlingFirst`,
  `neg_one_pow_mul_signedStirlingFirst_eq`, `neg_one_pow_mul_signedStirlingFirst_nonneg`,
  `abs_signedStirlingFirst_int`, `abs_cast_signedStirlingFirst`,
  `signedStirlingFirst_eq_neg_one_pow_mul_abs`
- `\label{eq18}`: `ascPochhammer_pred_comp_X_add_one_eq_sum_abs`,
  `prod_Icc_X_add_C_eq_sum_abs_signedStirlingFirst`
- `\label{eq7}`: `bernoulliPoly_generating_series`, `bernoulli_eval_zero_eq`
- `\label{eq8}`: `bernoulliSecondPowerSeries`, `bernoulliSecondPowerSeries_def`, `bernoulliSecond`,
  `bernoulliSecond_def`, `constantCoeff_bernoulliSecondPowerSeries`,
  `map_bernoulliSecondPowerSeries`, `bernoulliSecondPowerSeries_mul_logOverX`,
  `logOverX_mul_bernoulliSecondPowerSeries`, `bernoulliSecondPowerSeries_mul_log`,
  `bernoulliSecond_div_factorial`, `coeff_bernoulliSecondPowerSeries`,
  `bernoulliSecondPowerSeries_eq_subst_log`, `hasSum_bernoulliSecond_div_factorial`,
  `bernoulliSecond_zero`, `bernoulliSecond_one`, `bernoulliSecond_two`, `bernoulliSecond_three`,
  `bernoulliSecond_four`
- `\label{eq13}`: `bernoulliSecond_eq_sum_signedStirlingFirst_div`,
  `bernoulliSecond_eq_antideriv_descPochhammer`, `bernoulliSecond_eq_integral_descPochhammer`,
  `abs_bernoulliSecond_le_factorial`
- `\label{eq9}`: `fwdDiff_descPochhammer_succ`, `fwdDiff_descPochhammer`,
  `iterate_fwdDiff_descPochhammer`
- `\label{eq10}`: `fwdDiff_bernoulli`
- `\label{eq11}`: `derivative_bernoulli_eq`, `iterate_derivative_bernoulli`,
  `eval_zero_iterate_derivative_bernoulli`
- `\label{eq14}`: `bernoulli_eq_sum_choose_bernoulli_mul_X_pow`
- `\label{eq12}`: `antideriv_bernoulli`, `eval_one_antideriv_bernoulli`,
  `integral_bernoulli_eq_zero`
- `\label{eq19}`: `fwdDiff_descPochhammer_div_succ`, `fwdDiff_eq_descPochhammer_iff`
- `\label{eq20}`: `fwdDiff_bernoulli_div_succ`, `fwdDiff_eq_X_pow_iff`
- Section 1 operator relations (`\label{sec1}`, lines 152, 166–167): `polyShift`, `polyShift_def`,
  `polyShift_apply`, `polyShift_zero`, `polyShift_add`, `fwdDiffLinearMap_eq_polyShift_sub_id`,
  `polyShift_eq_umbralAct_rescale_exp`, `fwdDiffLinearMap_eq_umbralAct_exp_sub_one`,
  `iterate_fwdDiffLinearMap_eq_umbralAct_exp_sub_one_pow`, `umbralAct_subst_exp_sub_one`,
  `derivative_eq_sum_iterate_fwdDiffLinearMap`, `derivative_eq_derivative_iff`,
  `fwdDiffLinearMap_eq_fwdDiffLinearMap_iff`

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial PaperLib
open scoped Polynomial PowerSeries

namespace Papers.arxiv_2410_05207

/-! ### 1. Stirling numbers and Pochhammer polynomial preliminaries -/

/-- Monomial expansion $X^{\underline{n}} = \sum_{k=0}^n s(n, k) X^k$ of the falling factorial
polynomial in $R[X]$ over any commutative ring $R$. -/
theorem descPochhammer_eq_sum_signedStirlingFirst_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    descPochhammer R n =
      ∑ k ∈ Finset.range (n + 1), C (Nat.signedStirlingFirst n k : R) * (X : R[X]) ^ k :=
  descPochhammer_eq_sum_C_signedStirlingFirst R n

/-- Falling-factorial expansion $X^n = \sum_{k=0}^n S(n, k) X^{\underline{k}}$ of monomials in
$R[X]$ over any commutative ring $R$. -/
theorem X_pow_eq_sum_stirlingSecond_mul_descPochhammer {R : Type*} [CommRing R] (n : ℕ) :
    (X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingSecond n k : R) * descPochhammer R k := by
  rw [X_pow_eq_sum_stirlingSecond_descPochhammer R n]
  exact Finset.sum_congr rfl fun k _ ↦ smul_eq_C_mul _

/-- Triangular recurrence $s(n, k) = s(n - 1, k - 1) - (n - 1) s(n - 1, k)$ for signed Stirling
numbers of the first kind for all $n \ge 1$ and $k \ge 1$. -/
theorem signedStirlingFirst_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Nat.signedStirlingFirst n k =
      Nat.signedStirlingFirst (n - 1) (k - 1) -
        ((n - 1 : ℕ) : ℤ) * Nat.signedStirlingFirst (n - 1) k := by
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k => simpa using Nat.signedStirlingFirst_succ_succ n k

/-- Triangular recurrence $S(n, k) = S(n - 1, k - 1) + k S(n - 1, k)$ for Stirling numbers of the
second kind for all $n \ge 1$ and $k \ge 1$. -/
theorem stirlingSecond_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Nat.stirlingSecond n k =
      Nat.stirlingSecond (n - 1) (k - 1) + k * Nat.stirlingSecond (n - 1) k := by
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.stirlingSecond_succ_succ, add_comm]

/-- First Stirling orthogonality relation $\sum_{m \le i \le n} s(n, i) S(i, m) = \delta_{n, m}$
over `Finset.Icc m n` for $m \le n$. -/
theorem sum_Icc_signedStirlingFirst_mul_stirlingSecond {n m : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.Icc m n, Nat.signedStirlingFirst n i * (Nat.stirlingSecond i m : ℤ) =
      if n = m then 1 else 0 := by
  rcases eq_or_lt_of_le hmn with rfl | _
  · simp [Nat.stirlingSecond_self]
  · rw [← Nat.sum_signedStirlingFirst_mul_stirlingSecond n m]
    exact Finset.sum_subset (fun _ hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
      fun i hi hni ↦ by
        rw [Nat.stirlingSecond_eq_zero_of_lt
          (by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hni; omega),
          Nat.cast_zero, mul_zero]

/-- Second Stirling orthogonality relation $\sum_{m \le i \le n} S(n, i) s(i, m) = \delta_{n, m}$
over `Finset.Icc m n` for $m \le n$. -/
theorem sum_Icc_stirlingSecond_mul_signedStirlingFirst {n m : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.Icc m n, (Nat.stirlingSecond n i : ℤ) * Nat.signedStirlingFirst i m =
      if n = m then 1 else 0 := by
  rcases eq_or_lt_of_le hmn with rfl | _
  · simp [Nat.stirlingSecond_self]
  · rw [← Nat.sum_stirlingSecond_mul_signedStirlingFirst n m]
    exact Finset.sum_subset (fun _ hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
      fun i hi hni ↦ by
        rw [Nat.signedStirlingFirst_eq_zero_of_lt
          (by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hni; omega), mul_zero]

/-- Multiplying $s(n, k)$ by $(-1)^{n - k}$ recovers the unsigned Stirling number of the first
kind. -/
theorem neg_one_pow_mul_signedStirlingFirst_eq (n k : ℕ) :
    (-1 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k = (Nat.stirlingFirst n k : ℤ) := by
  rw [Nat.signedStirlingFirst_def, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The integer $(-1)^{n - k} s(n, k)$ is nonnegative for all $n, k \in \mathbb{N}$. -/
theorem neg_one_pow_mul_signedStirlingFirst_nonneg (n k : ℕ) :
    0 ≤ (-1 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k := by
  rw [neg_one_pow_mul_signedStirlingFirst_eq]; exact Nat.cast_nonneg _

/-- Over $\mathbb{Z}$, $|s(n, k)|$ equals the unsigned Stirling number of the first kind. -/
@[simp, grind =] theorem abs_signedStirlingFirst_int (n k : ℕ) :
    |Nat.signedStirlingFirst n k| = (Nat.stirlingFirst n k : ℤ) := by
  rw [Nat.signedStirlingFirst_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]

/-- Over any linearly ordered strict ordered ring $R$, $|(s(n, k) : R)|$ equals the cast unsigned
Stirling number of the first kind. -/
@[simp, grind =]
theorem abs_cast_signedStirlingFirst {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (n k : ℕ) : |(Nat.signedStirlingFirst n k : R)| = (Nat.stirlingFirst n k : R) := by
  rw [← Int.cast_abs, abs_signedStirlingFirst_int, Int.cast_natCast]

/-- Sign-magnitude decomposition $s(n, k) = (-1)^{n - k} |s(n, k)|$ in $\mathbb{Z}$. -/
theorem signedStirlingFirst_eq_neg_one_pow_mul_abs (n k : ℕ) :
    Nat.signedStirlingFirst n k = (-1 : ℤ) ^ (n - k) * |Nat.signedStirlingFirst n k| := by
  rw [abs_signedStirlingFirst_int, ← Nat.signedStirlingFirst_def]

/-- Product representation $X^{\overline{n}} = \prod_{j=0}^{n-1} (X + j)$ of the rising Pochhammer
polynomial over any commutative ring $R$. -/
theorem ascPochhammer_eq_prod_range {R : Type*} [CommRing R] (n : ℕ) :
    ascPochhammer R n = ∏ j ∈ Finset.range n, ((X : R[X]) + C (j : R)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_right, ih, Finset.prod_range_succ, C_eq_natCast]

/-- Monomial expansion $X^{\overline{n}} = \sum_{k=0}^n (-1)^{n - k} s(n, k) X^k$ of the rising
Pochhammer polynomial over any commutative ring $R$. -/
theorem ascPochhammer_eq_sum_neg_one_pow_mul_signedStirlingFirst {R : Type*} [CommRing R] (n : ℕ) :
    ascPochhammer R n =
      ∑ k ∈ Finset.range (n + 1),
        C (((-1 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k : ℤ) : R) * (X : R[X]) ^ k := by
  rw [ascPochhammer_eq_sum_C_stirlingFirst R n]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [neg_one_pow_mul_signedStirlingFirst_eq, Int.cast_natCast]

/-- Rising-factorial absolute-value expansion $X^{\overline{n}} = \sum_{k=0}^n |s(n, k)| X^k$
over any linearly ordered commutative ring $R$. -/
theorem ascPochhammer_eq_sum_abs_signedStirlingFirst {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) :
    ascPochhammer R n =
      ∑ k ∈ Finset.range (n + 1), C |(Nat.signedStirlingFirst n k : R)| * (X : R[X]) ^ k := by
  rw [ascPochhammer_eq_sum_C_stirlingFirst R n]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [abs_cast_signedStirlingFirst]

/-- Divided rising-factorial expansion
$(X + 1)^{\overline{n - 1}} = \sum_{k=0}^{n - 1} |s(n, k + 1)| X^k$ for $n \ge 1$ over any
linearly ordered commutative ring $R$. -/
theorem ascPochhammer_pred_comp_X_add_one_eq_sum_abs {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (hn : 1 ≤ n) :
    (ascPochhammer R (n - 1)).comp (X + 1) =
      ∑ k ∈ Finset.range n, C |(Nat.signedStirlingFirst n (k + 1) : R)| * (X : R[X]) ^ k := by
  cases n with
  | zero => omega
  | succ m =>
    have hmul : (X : R[X]) * (ascPochhammer R m).comp (X + 1) =
        (X : R[X]) * ∑ k ∈ Finset.range (m + 1),
          C |(Nat.signedStirlingFirst (m + 1) (k + 1) : R)| * (X : R[X]) ^ k := by
      rw [← ascPochhammer_succ_left, ascPochhammer_eq_sum_abs_signedStirlingFirst (m + 1),
        Finset.sum_range_succ', Nat.signedStirlingFirst_succ_zero, Int.cast_zero, abs_zero,
        map_zero, zero_mul, add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ']; ring
    ext i
    simpa [coeff_X_mul] using congrArg (fun p : R[X] ↦ p.coeff (i + 1)) hmul

/-- Product form $\prod_{j=1}^{n - 1} (X + j) = \sum_{k=0}^{n - 1} |s(n, k + 1)| X^k$ of the
divided rising-factorial identity for $n \ge 1$ over any linearly ordered commutative ring $R$. -/
theorem prod_Icc_X_add_C_eq_sum_abs_signedStirlingFirst {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∏ j ∈ Finset.Icc 1 (n - 1), ((X : R[X]) + C (j : R)) =
      ∑ k ∈ Finset.range n, C |(Nat.signedStirlingFirst n (k + 1) : R)| * (X : R[X]) ^ k := by
  rw [← ascPochhammer_pred_comp_X_add_one_eq_sum_abs hn, ascPochhammer_eq_prod_range (n - 1),
    Polynomial.prod_comp]
  symm
  refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro i _ j _ hij; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    simp only [add_comp, X_comp, C_comp, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- Coefficient extraction in the falling-factorial basis: if two `Finset.range N` linear
combinations of `descPochhammer R k` agree in $R[X]$, all coefficients at indices $k < N$ agree. -/
theorem eq_of_sum_C_mul_descPochhammer_eq {R : Type*} [CommRing R] (N : ℕ) (a b : ℕ → R)
    (h : ∑ k ∈ Finset.range N, C (a k) * descPochhammer R k =
      ∑ k ∈ Finset.range N, C (b k) * descPochhammer R k) :
    ∀ k < N, a k = b k := by
  induction N with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ N ih =>
    have hcoeff := congrArg (fun p : R[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, coeff_add, finsetSum_coeff, coeff_C_mul,
      coeff_descPochhammer, Nat.signedStirlingFirst_self, Int.cast_one, mul_one] at hcoeff
    have hlow : ∀ c : ℕ → R,
        ∑ j ∈ Finset.range N, c j * (Nat.signedStirlingFirst j N : R) = 0 := fun c ↦
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hj), Int.cast_zero, mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact ih (add_right_cancel h) k hlt
    · exact hcoeff

/-- Falling-factorial concatenation identity
$X^{\underline{n}} (X - n)^{\underline{k}} = X^{\underline{n + k}}$ in $R[X]$ over any commutative
ring $R$. -/
theorem descPochhammer_mul_comp_sub {R : Type*} [CommRing R] (n k : ℕ) :
    descPochhammer R n * (descPochhammer R k).comp (X - C (n : R)) = descPochhammer R (n + k) := by
  rw [C_eq_natCast]
  exact descPochhammer_mul R n k

/-- Polynomial Chu–Vandermonde convolution for falling factorials:
$(X + y)^{\underline{m}} = \sum_{j=0}^m \binom{m}{j} y^{\underline{m - j}} X^{\underline{j}}$ in
$R[X]$ over any commutative ring $R$. -/
theorem descPochhammer_comp_X_add_C {R : Type*} [CommRing R] (m : ℕ) (y : R) :
    (descPochhammer R m).comp (X + C y) =
      ∑ j ∈ Finset.range (m + 1),
        C ((m.choose j : R) * (descPochhammer R (m - j)).eval y) * descPochhammer R j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, mul_comp, sub_comp, X_comp, natCast_comp, ih, Finset.sum_mul]
    have hsplit :
        ∑ j ∈ Finset.range (m + 1),
            C ((m.choose j : R) * (descPochhammer R (m - j)).eval y) * descPochhammer R j *
              (X + C y - (m : R[X])) =
          (∑ j ∈ Finset.range (m + 1),
            C ((m.choose j : R) * (descPochhammer R (m + 1 - (j + 1))).eval y) *
              descPochhammer R (j + 1)) +
          ∑ j ∈ Finset.range (m + 1),
            C ((m.choose j : R) * (descPochhammer R (m + 1 - j)).eval y) *
              descPochhammer R j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hm_split : (m : R[X]) = (j : R[X]) + C ((m - j : ℕ) : R) := by
        rw [C_eq_natCast, ← Nat.cast_add, Nat.add_sub_of_le hjm]
      have hfactor :
          (X + C y - (m : R[X])) = (X - (j : R[X])) + C (y - ((m - j : ℕ) : R)) := by
        rw [hm_split, map_sub]; ring
      rw [hfactor, mul_add, mul_assoc, ← descPochhammer_succ_right, Nat.succ_sub_succ_eq_sub m j,
        Nat.succ_sub hjm, descPochhammer_succ_eval]
      simp only [C_mul]; ring
    rw [hsplit, Finset.sum_range_succ (n := m), Finset.sum_range_succ' _ m]
    have hpas :
        (∑ j ∈ Finset.range m,
            C ((m.choose j : R) * (descPochhammer R (m + 1 - (j + 1))).eval y) *
              descPochhammer R (j + 1)) +
          ∑ j ∈ Finset.range m,
            C ((m.choose (j + 1) : R) * (descPochhammer R (m + 1 - (j + 1))).eval y) *
              descPochhammer R (j + 1) =
          ∑ j ∈ Finset.range m,
            C (((m + 1).choose (j + 1) : R) * (descPochhammer R (m + 1 - (j + 1))).eval y) *
              descPochhammer R (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, map_add, add_mul]
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_self,
      Nat.sub_zero, descPochhammer_zero, eval_one]
    linear_combination hpas

/-- Pointwise Chu–Vandermonde identity for falling factorials:
$(x + y)^{\underline{m}} = \sum_{j=0}^m \binom{m}{j} x^{\underline{j}} y^{\underline{m - j}}$ over
any commutative ring $R$. -/
theorem descPochhammer_eval_add {R : Type*} [CommRing R] (m : ℕ) (x y : R) :
    (descPochhammer R m).eval (x + y) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : R) * (descPochhammer R j).eval x * (descPochhammer R (m - j)).eval y := by
  have h := congrArg (Polynomial.eval x) (descPochhammer_comp_X_add_C m y)
  simp only [eval_comp, eval_add, eval_X, eval_C, eval_finsetSum, eval_mul] at h
  rw [h]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluating $X^{\underline{n}}$ at $n$ yields $n!$ over any commutative ring $R$. -/
theorem descPochhammer_eval_self {R : Type*} [CommRing R] (n : ℕ) :
    (descPochhammer R n).eval (n : R) = (n.factorial : R) := by
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]

/-- Evaluating $X^{\underline{k}}$ at $-1$ yields $(-1)^k k!$ over any commutative ring $R$. -/
theorem descPochhammer_eval_neg_one {R : Type*} [CommRing R] (k : ℕ) :
    (descPochhammer R k).eval (-1 : R) = (-1 : R) ^ k * (k.factorial : R) := by
  have h1 := ascPochhammer_eval_neg_eq_descPochhammer R (-1 : R) k
  rw [neg_neg, ascPochhammer_eval_one] at h1
  have h2 : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (-1 : R) ^ k * h1.symm - (descPochhammer R k).eval (-1 : R) * h2

/-! ### 2. Bernoulli numbers of the second kind -/

/-- Formal EGF $\frac{X}{\log(1 + X)} = \left(\frac{\log(1 + X)}{X}\right)^{-1} \in
R\llbracket X \rrbracket$ of Bernoulli numbers of the second kind over a commutative
$\mathbb{Q}$-algebra $R$. -/
noncomputable def bernoulliSecondPowerSeries (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  PowerSeries.invOfUnit (PowerSeries.logOverX R) 1

/-- Definitional unfolding of `bernoulliSecondPowerSeries`. -/
theorem bernoulliSecondPowerSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    bernoulliSecondPowerSeries R = PowerSeries.invOfUnit (PowerSeries.logOverX R) 1 := rfl

/-- The $n$-th Bernoulli number of the second kind $B_n^* \in \mathbb{Q}$. -/
noncomputable def bernoulliSecond (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (bernoulliSecondPowerSeries ℚ)

/-- Definitional unfolding of `bernoulliSecond`. -/
theorem bernoulliSecond_def (n : ℕ) : bernoulliSecond n =
    (n.factorial : ℚ) * PowerSeries.coeff n (bernoulliSecondPowerSeries ℚ) := rfl

/-- Constant term of `bernoulliSecondPowerSeries R`. -/
@[simp, grind =] theorem constantCoeff_bernoulliSecondPowerSeries (R : Type*) [CommRing R]
    [Algebra ℚ R] : PowerSeries.constantCoeff (bernoulliSecondPowerSeries R) = 1 := by
  rw [bernoulliSecondPowerSeries_def, PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]

/-- Right-inverse relation `bernoulliSecondPowerSeries R * PowerSeries.logOverX R = 1`. -/
theorem bernoulliSecondPowerSeries_mul_logOverX (R : Type*) [CommRing R] [Algebra ℚ R] :
    bernoulliSecondPowerSeries R * PowerSeries.logOverX R = 1 := by
  rw [bernoulliSecondPowerSeries_def]
  exact PowerSeries.invOfUnit_mul _ 1 PowerSeries.constantCoeff_logOverX

/-- Left-inverse relation `PowerSeries.logOverX R * bernoulliSecondPowerSeries R = 1`. -/
theorem logOverX_mul_bernoulliSecondPowerSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.logOverX R * bernoulliSecondPowerSeries R = 1 := by
  rw [mul_comm, bernoulliSecondPowerSeries_mul_logOverX]

/-- Formal exponential generating equation
$\left(\sum_{n=0}^{\infty} B_n^* \frac{X^n}{n!}\right) \log(1 + X) = X$ in
$R\llbracket X \rrbracket$. -/
theorem bernoulliSecondPowerSeries_mul_log (R : Type*) [CommRing R] [Algebra ℚ R] :
    bernoulliSecondPowerSeries R * PowerSeries.log R = PowerSeries.X := by
  rw [← PowerSeries.X_mul_logOverX, mul_left_comm, bernoulliSecondPowerSeries_mul_logOverX,
    mul_one]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`bernoulliSecondPowerSeries`. -/
@[simp] theorem map_bernoulliSecondPowerSeries {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (bernoulliSecondPowerSeries R) = bernoulliSecondPowerSeries S := by
  calc
    PowerSeries.map f (bernoulliSecondPowerSeries R)
        = PowerSeries.map f (bernoulliSecondPowerSeries R) *
            (PowerSeries.logOverX S * bernoulliSecondPowerSeries S) := by
          rw [logOverX_mul_bernoulliSecondPowerSeries, mul_one]
    _ = PowerSeries.map f (bernoulliSecondPowerSeries R * PowerSeries.logOverX R) *
          bernoulliSecondPowerSeries S := by
          rw [← PowerSeries.map_logOverX f, ← mul_assoc, ← map_mul]
    _ = bernoulliSecondPowerSeries S := by
          rw [bernoulliSecondPowerSeries_mul_logOverX, map_one, one_mul]

/-- Dividing `bernoulliSecond n` by $n!$ recovers `[X^n] (bernoulliSecondPowerSeries ℚ)`. -/
theorem bernoulliSecond_div_factorial (n : ℕ) :
    bernoulliSecond n / (n.factorial : ℚ) =
      PowerSeries.coeff n (bernoulliSecondPowerSeries ℚ) := by
  rw [bernoulliSecond_def, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Coefficient of $X^n$ in `bernoulliSecondPowerSeries R`. -/
@[simp, grind =] theorem coeff_bernoulliSecondPowerSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) : PowerSeries.coeff n (bernoulliSecondPowerSeries R) =
      algebraMap ℚ R (bernoulliSecond n / (n.factorial : ℚ)) := by
  rw [bernoulliSecond_div_factorial, ← PowerSeries.coeff_map,
    map_bernoulliSecondPowerSeries (algebraMap ℚ R)]

/-- Logarithmic substitution representation
`bernoulliSecondPowerSeries R = (expSubOneDivX 1).subst (log R)` in $R\llbracket X \rrbracket$. -/
theorem bernoulliSecondPowerSeries_eq_subst_log (R : Type*) [CommRing R] [Algebra ℚ R] :
    bernoulliSecondPowerSeries R =
      (PowerSeries.expSubOneDivX (1 : R)).subst (PowerSeries.log R) := by
  have hexp := congrArg (PowerSeries.subst (PowerSeries.log R))
    (PowerSeries.X_mul_expSubOneDivX (1 : R))
  have h1 : (1 : R⟦X⟧).subst (PowerSeries.log R) = 1 := by
    rw [← PowerSeries.coe_substAlgHom PowerSeries.HasSubst.log (R := R), map_one]
  rw [PowerSeries.rescale_one, RingHom.id_apply, PowerSeries.subst_mul PowerSeries.HasSubst.log,
    PowerSeries.subst_X PowerSeries.HasSubst.log, PowerSeries.subst_sub PowerSeries.HasSubst.log,
    PowerSeries.subst_exp_log R, h1, add_sub_cancel_left] at hexp
  have hinv : PowerSeries.logOverX R *
      (PowerSeries.expSubOneDivX (1 : R)).subst (PowerSeries.log R) = 1 := by
    rw [← PowerSeries.X_mul_inj, mul_one, ← mul_assoc, PowerSeries.X_mul_logOverX]
    exact hexp
  calc
    bernoulliSecondPowerSeries R
        = bernoulliSecondPowerSeries R *
            (PowerSeries.logOverX R *
              (PowerSeries.expSubOneDivX (1 : R)).subst (PowerSeries.log R)) := by
          rw [hinv, mul_one]
    _ = (PowerSeries.expSubOneDivX (1 : R)).subst (PowerSeries.log R) := by
          rw [← mul_assoc, bernoulliSecondPowerSeries_mul_logOverX, one_mul]

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {R : Type*} [CommRing R] {U : R⟦X⟧}
    (hU : PowerSeries.constantCoeff U = 0) {j k : ℕ} (hjk : j < k) :
    PowerSeries.coeff j (U ^ k) = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≤ j := Finset.mem_range_succ_iff.mp hi
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, hU, zero_mul]
    · rw [ih (by omega), mul_zero]

/-- Explicit expression of $B_n^*$ in terms of signed Stirling numbers of the first kind:
$B_n^* = \sum_{k=0}^n \frac{s(n, k)}{k + 1}$. -/
theorem bernoulliSecond_eq_sum_signedStirlingFirst_div (n : ℕ) :
    bernoulliSecond n =
      ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : ℚ) / ((k : ℚ) + 1) := by
  rw [bernoulliSecond_def, bernoulliSecondPowerSeries_eq_subst_log ℚ,
    PowerSeries.coeff_subst' PowerSeries.HasSubst.log,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [smul_eq_mul, PowerSeries.coeff_expSubOneDivX, one_pow, mul_one,
      PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul,
      PowerSeries.coeff_stirlingFirstPow, Algebra.algebraMap_self, RingHom.id_apply]
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hn0, hk0, hk1]
  · intro k hk
    rw [Function.mem_support, smul_eq_mul] at hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hkn
    exact hk (by
      rw [coeff_pow_eq_zero_of_constantCoeff_zero PowerSeries.constantCoeff_log (by omega),
        mul_zero])

/-- Polynomial-antiderivative formula
$B_n^* = \left(\int_0^X t^{\underline{n}} \,\mathrm{d}t\right)(1)$ in $\mathbb{Q}$. -/
theorem bernoulliSecond_eq_antideriv_descPochhammer (n : ℕ) :
    bernoulliSecond n = (Polynomial.antideriv (descPochhammer ℚ n)).eval 1 := by
  rw [bernoulliSecond_eq_sum_signedStirlingFirst_div,
    descPochhammer_eq_sum_signedStirlingFirst ℚ n, ← Polynomial.antiderivLinearMap_apply]
  have hzsmul :
      ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirst n k • (X : ℚ[X]) ^ k =
        ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : ℚ) • (X : ℚ[X]) ^ k :=
    Finset.sum_congr rfl fun _ _ ↦ (Int.cast_smul_eq_zsmul _ _ _).symm
  rw [hzsmul, map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [LinearMap.map_smul, Polynomial.antiderivLinearMap_apply, Polynomial.antideriv_X_pow,
    Algebra.algebraMap_self, RingHom.id_apply, eval_smul, eval_pow, eval_X, one_pow, smul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one, one_div]
  rw [div_eq_mul_inv]

private lemma map_antideriv {K L : Type*} [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L]
    (f : K →+* L) (p : K[X]) :
    (Polynomial.antideriv p).map f = Polynomial.antideriv (p.map f) := by
  ext k; cases k <;> simp [RingHom.map_rat_algebraMap]

/-- Roman's definite integral representation $B_n^* = \int_0^1 x^{\underline{n}} \,\mathrm{d}x$
for all $n \in \mathbb{N}$. -/
theorem bernoulliSecond_eq_integral_descPochhammer (n : ℕ) :
    (bernoulliSecond n : ℝ) = ∫ x in (0 : ℝ)..1, (descPochhammer ℝ n).eval x := by
  rw [Polynomial.intervalIntegral_real_eq_sub_antideriv, Polynomial.eval_zero_antideriv, sub_zero,
    ← descPochhammer_map (algebraMap ℚ ℝ) n, ← map_antideriv,
    show (1 : ℝ) = algebraMap ℚ ℝ 1 from (map_one _).symm, Polynomial.eval_map,
    Polynomial.eval₂_at_apply, bernoulliSecond_eq_antideriv_descPochhammer, eq_ratCast]

/-- Factorial bound $|B_n^*| \le n!$ for all $n \in \mathbb{N}$. -/
theorem abs_bernoulliSecond_le_factorial (n : ℕ) :
    |bernoulliSecond n| ≤ (n.factorial : ℚ) := by
  rw [bernoulliSecond_eq_sum_signedStirlingFirst_div, ← Nat.sum_stirlingFirst n, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_div, abs_cast_signedStirlingFirst, abs_of_pos (by positivity : (0 : ℚ) < (k : ℚ) + 1)]
  exact div_le_self (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℚ) k])

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} B_n^* \frac{t^n}{n!} = \frac{t}{\log(1 + t)}$ on $(-1, 1) \setminus \{0\}$. -/
theorem hasSum_bernoulliSecond_div_factorial {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) :
    HasSum (fun n : ℕ ↦ (bernoulliSecond n : ℝ) * t ^ n / (n.factorial : ℝ))
      (t / Real.log (1 + t)) := by
  let a : ℕ → ℝ := fun n ↦ (bernoulliSecond n : ℝ) * t ^ n / (n.factorial : ℝ)
  let b : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * t ^ n / ((n : ℝ) + 1)
  have hgeom : Summable (fun n : ℕ ↦ |t| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg t) ht
  have ha_norm : Summable (fun n : ℕ ↦ ‖a n‖) := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hle : |(bernoulliSecond n : ℝ)| ≤ (n.factorial : ℝ) := by
      exact_mod_cast abs_bernoulliSecond_le_factorial n
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hfac_pos, mul_div_right_comm]
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg t) n) ((div_le_one hfac_pos).mpr hle)
  have hb_norm : Summable (fun n : ℕ ↦ ‖b n‖) := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1)]
    exact div_le_self (pow_nonneg (abs_nonneg t) n) hn1
  have hb_sum : HasSum b (Real.log (1 + t) / t) := by
    have hlog := Real.hasSum_signedStirlingFirst_div_factorial 1 ht
    rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hlog
    have hshift0 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
      (Nat.signedStirlingFirst n 1 : ℝ) * t ^ n / (n.factorial : ℝ)) 1).mpr hlog
    have hshift :
        HasSum (fun n : ℕ ↦ (Nat.signedStirlingFirst (n + 1) 1 : ℝ) * t ^ (n + 1) /
          ((n + 1).factorial : ℝ)) (Real.log (1 + t)) := by
      simpa [Finset.sum_range_one, Nat.signedStirlingFirst_def] using hshift0
    have htb : HasSum (fun n : ℕ ↦ t * b n) (Real.log (1 + t)) := by
      refine hshift.congr_fun fun n ↦ ?_
      rw [Nat.signedStirlingFirst_one_right, Nat.factorial_succ]
      push_cast
      have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      dsimp only [b]
      field_simp [hn0, hn1]
      ring
    simpa [mul_div_cancel_left₀ _ ht0] using htb.div_const t
  have hprod : (∑' n, a n) * (Real.log (1 + t) / t) = 1 := by
    rw [← hb_sum.tsum_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm hb_norm]
    have hterm : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) =
        fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
      ext n
      have hc : ∑ k ∈ Finset.range (n + 1), a k * b (n - k) =
          PowerSeries.coeff n (bernoulliSecondPowerSeries ℝ * PowerSeries.logOverX ℝ) * t ^ n := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
        rw [coeff_bernoulliSecondPowerSeries, PowerSeries.coeff_logOverX]
        simp only [eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
          Rat.cast_natCast, Nat.cast_add, Nat.cast_one, Rat.cast_add, a, b]
        rw [← Nat.add_sub_of_le hkn, pow_add, Nat.add_sub_cancel_left]
        ring
      rw [hc, bernoulliSecondPowerSeries_mul_logOverX, PowerSeries.coeff_one]
      split_ifs with hn <;> [subst hn; skip] <;> simp
    rw [hterm, tsum_ite_eq]
  have hlog_ne : Real.log (1 + t) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div, mul_zero] at hprod; exact zero_ne_one hprod
  have htsum : ∑' n, a n = t / Real.log (1 + t) := by
    calc
      ∑' n, a n = ((∑' n, a n) * (Real.log (1 + t) / t)) * (t / Real.log (1 + t)) := by
        field_simp [ht0, hlog_ne]
      _ = t / Real.log (1 + t) := by rw [hprod, one_mul]
  rw [← htsum]
  exact ha_norm.of_norm.hasSum

/-- Evaluation $B_0^* = 1$. -/
@[simp, grind =] theorem bernoulliSecond_zero : bernoulliSecond 0 = 1 := by
  rw [bernoulliSecond_eq_sum_signedStirlingFirst_div]; simp [Nat.signedStirlingFirst_def]

/-- Evaluation $B_1^* = \frac{1}{2}$. -/
@[simp, grind =] theorem bernoulliSecond_one : bernoulliSecond 1 = 1 / 2 := by
  rw [bernoulliSecond_eq_sum_signedStirlingFirst_div]
  norm_num [Finset.sum_range_succ, Nat.signedStirlingFirst_def, Nat.stirlingFirst]

/-- Evaluation $B_2^* = -\frac{1}{6}$. -/
@[simp, grind =] theorem bernoulliSecond_two : bernoulliSecond 2 = -1 / 6 := by
  rw [bernoulliSecond_eq_sum_signedStirlingFirst_div]
  norm_num [Finset.sum_range_succ, Nat.signedStirlingFirst_def, Nat.stirlingFirst]

/-- Evaluation $B_3^* = \frac{1}{4}$. -/
@[simp, grind =] theorem bernoulliSecond_three : bernoulliSecond 3 = 1 / 4 := by
  rw [bernoulliSecond_eq_sum_signedStirlingFirst_div]
  norm_num [Finset.sum_range_succ, Nat.signedStirlingFirst_def, Nat.stirlingFirst]

/-- Evaluation $B_4^* = -\frac{19}{30}$. -/
@[simp, grind =] theorem bernoulliSecond_four : bernoulliSecond 4 = -19 / 30 := by
  rw [bernoulliSecond_eq_sum_signedStirlingFirst_div]
  norm_num [Finset.sum_range_succ, Nat.signedStirlingFirst_def, Nat.stirlingFirst]

/-! ### 3. Polynomial operators and Bernoulli polynomial identities -/

/-- Formal exponential generating series equation
$\left(\sum_{n=0}^{\infty} B_n(x) \frac{X^n}{n!}\right) (e^X - 1) = X e^{x X}$ for Bernoulli
polynomials over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem bernoulliPoly_generating_series {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.bernoulli n)) *
      (PowerSeries.exp R - 1) =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp R) := by
  rw [← Polynomial.bernoulli_generating_function x]
  congr 1; ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, one_div, map_smul]

/-- The $n$-th Bernoulli number of the first kind equals $B_n(0)$. -/
theorem bernoulli_eval_zero_eq (n : ℕ) :
    (Polynomial.bernoulli n).eval 0 = _root_.bernoulli n :=
  Polynomial.bernoulli_eval_zero n

/-- The $R$-linear polynomial translation operator $\tau_r : R[X] \to R[X]$ sending $P(X)$ to
$P(X + r)$. -/
noncomputable def polyShift {R : Type*} [CommRing R] (r : R) : R[X] →ₗ[R] R[X] where
  toFun P := P.comp (X + C r)
  map_add' _ _ := add_comp
  map_smul' _ _ := by simp [smul_comp]

/-- Bundled `LinearMap` definition of `polyShift`. -/
theorem polyShift_def {R : Type*} [CommRing R] (r : R) :
    polyShift r =
      { toFun := fun P : R[X] ↦ P.comp (X + C r)
        map_add' := fun _ _ ↦ add_comp
        map_smul' := fun _ _ ↦ by simp [smul_comp] } := rfl

/-- Applying `polyShift r` to $P \in R[X]$ evaluates $P(X + r)$. -/
@[simp, grind =] theorem polyShift_apply {R : Type*} [CommRing R] (r : R) (P : R[X]) :
    polyShift r P = P.comp (X + C r) := rfl

/-- Translation by $0$ is the identity linear operator on $R[X]$. -/
@[simp, grind =] theorem polyShift_zero {R : Type*} [CommRing R] :
    polyShift (0 : R) = LinearMap.id := by apply LinearMap.ext; intro P; simp

/-- Additive semigroup law $\tau_{r + s} = \tau_r \circ \tau_s$ for polynomial translations. -/
theorem polyShift_add {R : Type*} [CommRing R] (r s : R) :
    polyShift (r + s) = (polyShift r).comp (polyShift s) := by
  apply LinearMap.ext; intro P; simp [comp_assoc, add_assoc]

/-- Operator decomposition $\Delta = \tau_1 - I$ relating `Polynomial.fwdDiffLinearMap` and
`polyShift`. -/
theorem fwdDiffLinearMap_eq_polyShift_sub_id {R : Type*} [CommRing R] :
    (Polynomial.fwdDiffLinearMap : R[X] →ₗ[R] R[X]) = polyShift (1 : R) - LinearMap.id := by
  apply LinearMap.ext; intro P; simp

/-- Taylor exponential operator identity $\tau_r = e^{r D}$ on $R[X]$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem polyShift_eq_umbralAct_rescale_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : R) (P : R[X]) :
    polyShift r P = PowerSeries.umbralAct (PowerSeries.rescale r (PowerSeries.exp R)) P := by
  rw [PowerSeries.umbralAct_rescale_exp, Polynomial.taylor_apply, polyShift_apply]

/-- Exponential forward-difference identity $\Delta = e^D - I$ on $R[X]$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem fwdDiffLinearMap_eq_umbralAct_exp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : R[X]) :
    Polynomial.fwdDiffLinearMap P = PowerSeries.umbralAct (PowerSeries.exp R - 1) P := by
  have h1 := polyShift_eq_umbralAct_rescale_exp (1 : R) P
  rw [PowerSeries.rescale_one, RingHom.id_apply, polyShift_apply, map_one] at h1
  rw [PowerSeries.umbralAct_sub_left, ← h1, PowerSeries.umbralAct_one,
    Polynomial.fwdDiffLinearMap_apply]

/-- Iterated forward-difference identity $\Delta^k = (e^D - I)^k$ on $R[X]$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem iterate_fwdDiffLinearMap_eq_umbralAct_exp_sub_one_pow {R : Type*} [CommRing R]
    [Algebra ℚ R] (k : ℕ) (P : R[X]) :
    (Polynomial.fwdDiffLinearMap^[k]) P =
      PowerSeries.umbralAct ((PowerSeries.exp R - 1) ^ k) P := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', PowerSeries.umbralAct_mul, ← ih,
      fwdDiffLinearMap_eq_umbralAct_exp_sub_one]

/-- Formal power-series substitution in $\Delta = e^D - I$: for any $F \in R\llbracket X \rrbracket$
and $P \in R[X]$ with $\deg(P) < N$, acting by $F(e^D - I)$ equals $\sum_{k=0}^{N - 1} [X^k]F \cdot
\Delta^k P$. -/
theorem umbralAct_subst_exp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R] (F : R⟦X⟧) (P : R[X])
    {N : ℕ} (hN : P.natDegree + 1 ≤ N) :
    PowerSeries.umbralAct (F.subst (PowerSeries.exp R - 1)) P =
      ∑ k ∈ Finset.range N, PowerSeries.coeff k F • (Polynomial.fwdDiffLinearMap^[k]) P := by
  let U : R⟦X⟧ := PowerSeries.exp R - 1
  have hU0 : PowerSeries.constantCoeff U = 0 := by simp [U, PowerSeries.constantCoeff_exp]
  rw [PowerSeries.umbralAct_eq_sum_of_le _ P hN]
  have hsub : ∀ j < N, PowerSeries.coeff j (F.subst U) =
      ∑ k ∈ Finset.range N, PowerSeries.coeff k F * PowerSeries.coeff j (U ^ k) := by
    intro j _
    rw [PowerSeries.coeff_subst' PowerSeries.HasSubst.exp_sub_one,
      finsum_eq_sum_of_support_subset _ (s := Finset.range N)]
    · exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
    · intro k hk
      rw [Function.mem_support, smul_eq_mul] at hk
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hkn
      exact hk (by rw [coeff_pow_eq_zero_of_constantCoeff_zero hU0 (by omega), mul_zero])
  calc
    ∑ j ∈ Finset.range N, PowerSeries.coeff j (F.subst U) • (Polynomial.derivative^[j]) P
        = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            (PowerSeries.coeff k F * PowerSeries.coeff j (U ^ k)) •
              (Polynomial.derivative^[j]) P :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hsub j (Finset.mem_range.mp hj), Finset.sum_smul]
    _ = ∑ k ∈ Finset.range N, PowerSeries.coeff k F •
          ∑ j ∈ Finset.range N, PowerSeries.coeff j (U ^ k) • (Polynomial.derivative^[j]) P := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _
    _ = ∑ k ∈ Finset.range N, PowerSeries.coeff k F • (Polynomial.fwdDiffLinearMap^[k]) P :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [← PowerSeries.umbralAct_eq_sum_of_le (U ^ k) P hN,
              iterate_fwdDiffLinearMap_eq_umbralAct_exp_sub_one_pow]

/-- Logarithmic differential-difference operator identity
$D = \log(I + \Delta) = \sum_{k=1}^{\deg(P)} \frac{(-1)^{k + 1}}{k} \Delta^k$ on $R[X]$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem derivative_eq_sum_iterate_fwdDiffLinearMap {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : R[X]) :
    Polynomial.derivative P =
      ∑ k ∈ Finset.Icc 1 P.natDegree,
        algebraMap ℚ R ((-1 : ℚ) ^ (k + 1) / (k : ℚ)) • (Polynomial.fwdDiffLinearMap^[k]) P := by
  have h := umbralAct_subst_exp_sub_one (PowerSeries.log R) P (le_refl (P.natDegree + 1))
  rw [PowerSeries.subst_log_exp_sub_one R, PowerSeries.umbralAct_X] at h
  rw [h, Finset.sum_range_succ' _ P.natDegree, PowerSeries.coeff_log, ite_eq_left rfl, zero_smul,
    add_zero]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro i _ j _ hij; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    rw [PowerSeries.coeff_log, ite_eq_right (Nat.succ_ne_zero k), Nat.cast_add, Nat.cast_one]

/-- Forward difference $\Delta X^{\underline{n + 1}} = (n + 1) X^{\underline{n}}$ over any
commutative ring $R$. -/
theorem fwdDiff_descPochhammer_succ {R : Type*} [CommRing R] (n : ℕ) :
    Polynomial.fwdDiffLinearMap (descPochhammer R (n + 1)) =
      ((n + 1 : ℕ) : R) • descPochhammer R n := by
  have hcomp : (descPochhammer R (n + 1)).comp (X + 1) = (X + 1) * descPochhammer R n := by
    rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc, sub_comp, X_comp, one_comp,
      add_sub_cancel_right, comp_X]
  rw [Polynomial.fwdDiffLinearMap_apply, hcomp, descPochhammer_succ_right, smul_eq_C_mul,
    C_eq_natCast, Nat.cast_add, Nat.cast_one]; ring

/-- Forward difference $\Delta X^{\underline{n}} = n X^{\underline{n - 1}}$ for all
$n \in \mathbb{N}$ over any commutative ring $R$ (for $n = 0$, both sides vanish under `ℕ`
truncated subtraction, matching $n \ge 1$ in standard notation). -/
theorem fwdDiff_descPochhammer {R : Type*} [CommRing R] (n : ℕ) :
    Polynomial.fwdDiffLinearMap (descPochhammer R n) = (n : R) • descPochhammer R (n - 1) := by
  cases n with
  | zero => simp
  | succ n => exact fwdDiff_descPochhammer_succ n

/-- Iterated forward difference
$\Delta^k X^{\underline{n}} = n^{\underline{k}} X^{\underline{n - k}}$ for all
$k, n \in \mathbb{N}$ over any commutative ring $R$ (for $k > n$, both sides vanish under `ℕ`
truncated subtraction since $n^{\underline{k}} = 0$, matching $k \le n$ in standard notation). -/
theorem iterate_fwdDiff_descPochhammer {R : Type*} [CommRing R] (k n : ℕ) :
    (Polynomial.fwdDiffLinearMap^[k]) (descPochhammer R n) =
      (n.descFactorial k : R) • descPochhammer R (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, LinearMap.map_smul, fwdDiff_descPochhammer, smul_smul,
      ← Nat.cast_mul, mul_comm, ← Nat.descFactorial_succ, Nat.sub_sub]

/-- Forward difference $\Delta B_n(X) = n X^{n - 1}$ of Bernoulli polynomials for all
$n \in \mathbb{N}$ (for $n = 0$, both sides vanish under `ℕ` truncated subtraction, matching
$n \ge 1$ in standard notation). -/
theorem fwdDiff_bernoulli (n : ℕ) :
    Polynomial.fwdDiffLinearMap (Polynomial.bernoulli n) = (n : ℚ) • (X : ℚ[X]) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ n => simpa using Polynomial.fwdDiffLinearMap_bernoulli_succ n

/-- Formal derivative $B_n'(X) = n B_{n - 1}(X)$ of Bernoulli polynomials for all
$n \in \mathbb{N}$ (for $n = 0$, both sides vanish under `ℕ` truncated subtraction, matching
$n \ge 1$ in standard notation). -/
theorem derivative_bernoulli_eq (n : ℕ) :
    Polynomial.derivative (Polynomial.bernoulli n) = (n : ℚ) • Polynomial.bernoulli (n - 1) := by
  rw [Polynomial.derivative_bernoulli, smul_eq_C_mul, C_eq_natCast]

/-- Iterated formal derivative $B_n^{(k)}(X) = n^{\underline{k}} B_{n - k}(X)$ of Bernoulli
polynomials for all $n, k \in \mathbb{N}$ (for $k > n$, both sides vanish under `ℕ` truncated
subtraction since $n^{\underline{k}} = 0$, matching $k \le n$ in standard notation). -/
theorem iterate_derivative_bernoulli (n k : ℕ) :
    (Polynomial.derivative^[k]) (Polynomial.bernoulli n) =
      (n.descFactorial k : ℚ) • Polynomial.bernoulli (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul, derivative_bernoulli_eq,
      smul_smul, ← Nat.cast_mul, mul_comm, ← Nat.descFactorial_succ, Nat.sub_sub]

/-- Evaluation at $0$ of the $k$-th formal derivative of $B_n(X)$:
$B_n^{(k)}(0) = n^{\underline{k}} B_{n - k}$ for all $n, k \in \mathbb{N}$ (for $k > n$, both
sides vanish under `ℕ` truncated subtraction since $n^{\underline{k}} = 0$, matching $k \le n$ in
standard notation). -/
theorem eval_zero_iterate_derivative_bernoulli (n k : ℕ) :
    ((Polynomial.derivative^[k]) (Polynomial.bernoulli n)).eval 0 =
      (n.descFactorial k : ℚ) * _root_.bernoulli (n - k) := by
  rw [iterate_derivative_bernoulli, eval_smul, Polynomial.bernoulli_eval_zero, smul_eq_mul]

/-- Binomial-monomial expansion $B_n(X) = \sum_{k=0}^n \binom{n}{k} B_{n - k} X^k$ of the $n$-th
Bernoulli polynomial in $\mathbb{Q}[X]$. -/
theorem bernoulli_eq_sum_choose_bernoulli_mul_X_pow (n : ℕ) :
    Polynomial.bernoulli n =
      ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℚ) * _root_.bernoulli (n - k)) * X ^ k := by
  rw [Polynomial.bernoulli_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← C_mul_X_pow_eq_monomial, mul_comm (_root_.bernoulli _)]

/-- Normalized polynomial antiderivative
$\int_0^X B_n(t) \,\mathrm{d}t = \frac{B_{n + 1}(X) - B_{n + 1}}{n + 1}$ in $\mathbb{Q}[X]$. -/
theorem antideriv_bernoulli (n : ℕ) :
    Polynomial.antideriv (Polynomial.bernoulli n) =
      ((n : ℚ) + 1)⁻¹ • (Polynomial.bernoulli (n + 1) - C (_root_.bernoulli (n + 1))) := by
  symm
  refine Polynomial.antideriv_unique ?_ (by simp)
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  rw [Polynomial.derivative_smul, derivative_sub, derivative_C, sub_zero,
    Polynomial.derivative_bernoulli_add_one, ← C_eq_natCast, ← C_1, ← C_add, ← smul_eq_C_mul,
    smul_smul, inv_mul_cancel₀ hn1, one_smul]

/-- Rational antiderivative vanishing $\left(\int_0^X B_n(t) \,\mathrm{d}t\right)(1) = 0$ for all
$n \ge 1$. -/
theorem eval_one_antideriv_bernoulli {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.antideriv (Polynomial.bernoulli n)).eval 1 = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have heval1 : (Polynomial.bernoulli (m + 2)).eval 1 = _root_.bernoulli (m + 2) := by
      have h := Polynomial.bernoulli_eval_one_add (m + 2) 0
      simpa [show m + 2 - 1 = m + 1 from rfl, zero_pow (Nat.succ_ne_zero m)] using h
    rw [antideriv_bernoulli, eval_smul, eval_sub, eval_C, heval1, sub_self, smul_zero]

/-- Unit-interval integral vanishing $\int_0^1 B_n(x) \,\mathrm{d}x = 0$ for all $n \ge 1$. -/
theorem integral_bernoulli_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    (∫ x in (0 : ℝ)..1, Polynomial.aeval x (Polynomial.bernoulli n)) = 0 := by
  have heval : (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.bernoulli n)) =
      fun x : ℝ ↦ ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval x :=
    funext fun x ↦ (eval_map_algebraMap (Polynomial.bernoulli n) x).symm
  rw [heval, Polynomial.intervalIntegral_real_eq_sub_antideriv, Polynomial.eval_zero_antideriv,
    sub_zero, ← map_antideriv, show (1 : ℝ) = algebraMap ℚ ℝ 1 from (map_one _).symm,
    Polynomial.eval_map, Polynomial.eval₂_at_apply, eval_one_antideriv_bernoulli hn, map_zero]

/-- Two polynomials over a commutative $\mathbb{Q}$-algebra $K$ have the same formal derivative if
and only if they differ by a constant polynomial. -/
theorem derivative_eq_derivative_iff {K : Type*} [CommRing K] [Algebra ℚ K] {P Q : K[X]} :
    Polynomial.derivative P = Polynomial.derivative Q ↔ ∃ c : K, P = Q + C c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [hc, derivative_add, derivative_C, add_zero]⟩
  have h0 : Polynomial.antideriv (Polynomial.derivative (P - Q)) = 0 := by
    rw [derivative_sub, h, sub_self, Polynomial.antideriv_zero]
  rw [Polynomial.antideriv_derivative] at h0
  exact ⟨(P - Q).eval 0, by linear_combination (norm := abel) h0⟩

/-- Two polynomials over a commutative $\mathbb{Q}$-algebra $K$ have the same forward difference if
and only if they differ by a constant polynomial. -/
theorem fwdDiffLinearMap_eq_fwdDiffLinearMap_iff {K : Type*} [CommRing K] [Algebra ℚ K]
    {P Q : K[X]} :
    Polynomial.fwdDiffLinearMap P = Polynomial.fwdDiffLinearMap Q ↔ ∃ c : K, P = Q + C c := by
  refine ⟨fun h ↦ derivative_eq_derivative_iff.mp ?_,
    fun ⟨c, hc⟩ ↦ hc ▸ Polynomial.fwdDiffLinearMap_add_C Q c⟩
  have h0 : ∀ m : ℕ, (Polynomial.fwdDiffLinearMap^[m]) (0 : K[X]) = 0 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
  refine sub_eq_zero.mp ?_
  rw [← derivative_sub, derivative_eq_sum_iterate_fwdDiffLinearMap]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rcases Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1 with ⟨m, rfl⟩
  rw [Function.iterate_succ_apply, map_sub, h, sub_self, h0, smul_zero]

private lemma fwdDiffLinearMap_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Q : R[X]) :
    Polynomial.fwdDiffLinearMap (Q.map f) = (Polynomial.fwdDiffLinearMap Q).map f := by
  rw [Polynomial.fwdDiffLinearMap_apply, Polynomial.fwdDiffLinearMap_apply, Polynomial.map_sub,
    Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]

/-- Discrete antidifference $\Delta\left(\frac{X^{\underline{n + 1}}}{n + 1}\right) =
X^{\underline{n}}$ over any commutative $\mathbb{Q}$-algebra $K$. -/
theorem fwdDiff_descPochhammer_div_succ {K : Type*} [CommRing K] [Algebra ℚ K] (n : ℕ) :
    Polynomial.fwdDiffLinearMap
        (C (algebraMap ℚ K (1 / ((n : ℚ) + 1))) * descPochhammer K (n + 1)) =
      descPochhammer K n := by
  have hrat :
      Polynomial.fwdDiffLinearMap (C (1 / ((n : ℚ) + 1)) * descPochhammer ℚ (n + 1)) =
        descPochhammer ℚ n := by
    rw [← smul_eq_C_mul, LinearMap.map_smul, fwdDiff_descPochhammer_succ, smul_smul, Nat.cast_add,
      Nat.cast_one, one_div_mul_cancel (by positivity), one_smul]
  have hmap := congrArg (Polynomial.map (algebraMap ℚ K)) hrat
  rw [← fwdDiffLinearMap_map, Polynomial.map_mul, Polynomial.map_C, descPochhammer_map,
    descPochhammer_map] at hmap
  exact hmap

/-- Characterization of discrete antidifferences of $X^{\underline{n}}$ up to an additive constant
over any commutative $\mathbb{Q}$-algebra $K$. -/
theorem fwdDiff_eq_descPochhammer_iff {K : Type*} [CommRing K] [Algebra ℚ K] (P : K[X]) (n : ℕ) :
    Polynomial.fwdDiffLinearMap P = descPochhammer K n ↔
      ∃ c : K, P = C (algebraMap ℚ K (1 / ((n : ℚ) + 1))) * descPochhammer K (n + 1) + C c := by
  rw [← fwdDiff_descPochhammer_div_succ (K := K) n, fwdDiffLinearMap_eq_fwdDiffLinearMap_iff]

/-- Discrete antidifference $\Delta\left(\frac{B_{n + 1}(X)}{n + 1}\right) = X^n$ over any
commutative $\mathbb{Q}$-algebra $K$. -/
theorem fwdDiff_bernoulli_div_succ {K : Type*} [CommRing K] [Algebra ℚ K] (n : ℕ) :
    Polynomial.fwdDiffLinearMap
        (C (algebraMap ℚ K (1 / ((n : ℚ) + 1))) *
          (Polynomial.bernoulli (n + 1)).map (algebraMap ℚ K)) =
      (X : K[X]) ^ n := by
  have hrat :
      Polynomial.fwdDiffLinearMap (C (1 / ((n : ℚ) + 1)) * Polynomial.bernoulli (n + 1)) =
        (X : ℚ[X]) ^ n := by
    rw [← smul_eq_C_mul, LinearMap.map_smul, Polynomial.fwdDiffLinearMap_bernoulli_succ, smul_smul,
      one_div_mul_cancel (by positivity), one_smul]
  have hmap := congrArg (Polynomial.map (algebraMap ℚ K)) hrat
  rw [← fwdDiffLinearMap_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X] at hmap
  exact hmap

/-- Characterization of discrete antidifferences of $X^n$ up to an additive constant over any
commutative $\mathbb{Q}$-algebra $K$. -/
theorem fwdDiff_eq_X_pow_iff {K : Type*} [CommRing K] [Algebra ℚ K] (P : K[X]) (n : ℕ) :
    Polynomial.fwdDiffLinearMap P = (X : K[X]) ^ n ↔
      ∃ c : K,
        P = C (algebraMap ℚ K (1 / ((n : ℚ) + 1))) *
          (Polynomial.bernoulli (n + 1)).map (algebraMap ℚ K) + C c := by
  rw [← fwdDiff_bernoulli_div_succ (K := K) n, fwdDiffLinearMap_eq_fwdDiffLinearMap_iff]

end Papers.arxiv_2410_05207
