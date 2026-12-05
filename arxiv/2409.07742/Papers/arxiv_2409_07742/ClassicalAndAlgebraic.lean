module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "A probabilistic
   proof of a recurrence relation for sums of values of degenerate falling factorials",
   arXiv:2409.07742 (v1), https://arxiv.org/abs/2409.07742v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.HeterogeneousStirling
public import PaperLib.NumberTheory.BernoulliPolynomial.DegenerateBernoulli
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ZetaValues
public import Papers.arxiv_2409_07742.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Bernoulli Formulas and Algebraic Recurrences for Degenerate Falling Factorial Sums

Formalization of the classical Bernoulli polynomial identities from Section 1 and all algebraic
formulas and recurrence relations from Section 2 of Kim and Kim (`arXiv:2409.07742v1`):

- The generating-function and finite-sum identities connecting $(k + x)_{m,\lambda}$ to the
  Carlitz degenerate Bernoulli polynomials $\beta_{m,\lambda}(x)$ (Equations `(9)`–`(10)`) and
  their specialization to $S_{m,\lambda}(n - 1)$ (Proposition 2.1).
- The classical Bernoulli sum and integral representations for $S_m(n)$ (Equations `(2)`–`(4)`).
- The degenerate Stirling number of the second kind expansion for $S_{k,\lambda}(n)$
  (Theorem 2.2).
- Two algebraic recurrence relations for $S_{k,\lambda}(n)$ derived from forward and backward
  telescoping via the Chu--Vandermonde identity for degenerate falling factorials
  (Equations `(14)`–`(15)`, Theorem 2.3, Equations `(17)`–`(19)`, and Theorem 2.4).

## Main declarations

- `Papers.arxiv_2409_07742.sum_range_degenerateDescFactorial_eq_sub`,
  `Papers.arxiv_2409_07742.sum_range_degenerateDescFactorial_eq_sum`: Equation `(10)`.
- `Papers.arxiv_2409_07742.degFallingSum_pred_eq_sum_degenerateBernoulliNum`: Proposition 2.1.
- `Papers.arxiv_2409_07742.bernoulli_aeval_eq_sum_choose`,
  `Papers.arxiv_2409_07742.sum_range_add_pow_eq_bernoulli`,
  `Papers.arxiv_2409_07742.powerSum_eq_bernoulli_sum`,
  `Papers.arxiv_2409_07742.powerSum_eq_intervalIntegral_bernoulli`: Equations `(2)`–`(4)`.
- `Papers.arxiv_2409_07742.degFallingSum_eq_sum_degenerateStirlingSecond`: Theorem 2.2.
- `Papers.arxiv_2409_07742.degFallingSum_recurrence_forward`: Theorem 2.3.
- `Papers.arxiv_2409_07742.degFallingSum_recurrence_backward`: Theorem 2.4.

## Source correspondence

Source: `main.tex` (`arXiv:2409.07742v1`):

- Eq. `(2)` (`\label{2}`, line 100): `bernoulli_aeval_eq_sum_choose`.
- Eq. `(3)` (`\label{3}`, line 104): `sum_range_add_pow_eq_bernoulli`.
- Eq. `(4)` (`\label{4}`, line 109): `powerSum_eq_bernoulli_sum`,
  `powerSum_eq_intervalIntegral_bernoulli`.
- Eq. `(9)` (`\label{9}`, line 145): `X_mul_sum_degExp_add`,
  `powerSeries_sum_degenerateDescFactorial_eq`.
- Eq. `(10)` (`\label{10}`, lines 149–150): `sum_range_degenerateDescFactorial_eq_sub`,
  `sum_range_degenerateDescFactorial_eq_sum`.
- Proposition 2.1 (lines 154–159): `degFallingSum_pred_eq_sum_degenerateBernoulliNum`,
  `degFallingSum_eq_sum_degenerateBernoulliNum`.
- Theorem 2.2 (lines 163–168): `degFallingSum_eq_sum_degenerateStirlingSecond`.
- Eqs. `(14)`–`(15)` (`\label{14}`, lines 175–184):
  `sum_choose_degenerateDescFactorial_one_mul_degFallingSum`,
  `degenerateDescFactorial_succ_sub_one_eq_sum`.
- Theorem 2.3 (lines 186–191): `degFallingSum_recurrence_forward`.
- Eqs. `(17)`–`(19)` (`\label{17}`, lines 194–212):
  `degenerateDescFactorial_eq_sum_sub_pred`, `degenerateDescFactorial_sub_pred`,
  `degenerateDescFactorial_eq_mul_degFallingSum_sub`.
- Theorem 2.4 (lines 214–219): `degFallingSum_recurrence_backward`.

## Formalization Notes

In Equation `(4)` (`main.tex`, line 109), the summation index is printed as `k = 0` while the
summand uses `l`; `powerSum_eq_bernoulli_sum` uses the intended index `l`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_07742

open Finset
open scoped PowerSeries

/-! ### Degenerate Bernoulli power series and finite-sum identities -/

section DegenerateBernoulliSums

/-- Formal power-series telescoping identity for degenerate exponentials and degenerate Bernoulli
series: $X \sum_{k=0}^{n-1} e_\lambda^{k+x}(X) = \mathcal{B}_\lambda(n + x, X) -
\mathcal{B}_\lambda(x, X)$. -/
theorem X_mul_sum_degExp_add {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) (n : ℕ) :
    (PowerSeries.X : R⟦X⟧) * ∑ k ∈ Finset.range n, PowerSeries.degExp lam ((k : R) + x) =
      PowerSeries.degenerateBernoulliSeries lam ((n : R) + x) -
        PowerSeries.degenerateBernoulliSeries lam x := by
  rw [Finset.mul_sum]
  have hterm : ∀ k : ℕ,
      (PowerSeries.X : R⟦X⟧) * PowerSeries.degExp lam ((k : R) + x) =
        PowerSeries.degenerateBernoulliSeries lam (((k + 1 : ℕ) : R) + x) -
          PowerSeries.degenerateBernoulliSeries lam ((k : R) + x) := fun k ↦ by
    rw [← PowerSeries.degenerateBernoulliSeries_mul_degExp_sub_one, mul_sub, mul_one,
      ← PowerSeries.degenerateBernoulliSeries_add]
    have hadd : (k : R) + x + 1 = ((k + 1 : ℕ) : R) + x := by push_cast; ring
    rw [hadd]
  have hsum := Finset.sum_range_sub
    (fun k : ℕ ↦ PowerSeries.degenerateBernoulliSeries lam ((k : R) + x)) n
  simpa only [hterm, Nat.cast_zero, zero_add] using hsum

/-- Formal exponential generating function identity for shifted sums of degenerate falling
factorials:
$\sum_{m=0}^{\infty} \bigl(\sum_{k=0}^{n-1} (k + x)_{m,\lambda}\bigr) \frac{X^m}{m!} =
\sum_{m=0}^{\infty} \frac{\beta_{m+1,\lambda}(n + x) - \beta_{m+1,\lambda}(x)}{m + 1}
\frac{X^m}{m!}$. -/
theorem powerSeries_sum_degenerateDescFactorial_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) (n : ℕ) :
    (PowerSeries.mk fun m ↦ algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
        ∑ k ∈ Finset.range n, degenerateDescFactorial lam ((k : R) + x) m) =
      PowerSeries.mk fun m ↦ algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
        (algebraMap ℚ R (((m : ℚ) + 1)⁻¹) *
          (Bernoulli.degenerateBernoulli lam ((n : R) + x) (m + 1) -
            Bernoulli.degenerateBernoulli lam x (m + 1))) := by
  ext m
  simp only [PowerSeries.coeff_mk]
  have hcoeff := congr_arg (PowerSeries.coeff (m + 1)) (X_mul_sum_degExp_add lam x n)
  rw [PowerSeries.coeff_succ_X_mul, map_sum, map_sub,
    PowerSeries.coeff_degenerateBernoulliSeries, PowerSeries.coeff_degenerateBernoulliSeries]
    at hcoeff
  have hlhs : ∑ k ∈ Finset.range n, PowerSeries.coeff m (PowerSeries.degExp lam ((k : R) + x)) =
      algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
        ∑ k ∈ Finset.range n, degenerateDescFactorial lam ((k : R) + x) m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_degExp, Algebra.smul_def]
  rw [hlhs] at hcoeff
  rw [hcoeff]
  have hfac : (((m + 1).factorial : ℚ)⁻¹) = (m.factorial : ℚ)⁻¹ * ((m : ℚ) + 1)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, mul_comm]
  rw [hfac, map_mul]
  ring

private theorem sum_range_degenerateDescFactorial_eq_sub_algebra {R : Type*} [CommRing R]
    [Algebra ℚ R] (lam x : R) (m n : ℕ) :
    ∑ k ∈ Finset.range n, degenerateDescFactorial lam ((k : R) + x) m =
      algebraMap ℚ R (((m : ℚ) + 1)⁻¹) *
        (Bernoulli.degenerateBernoulli lam ((n : R) + x) (m + 1) -
          Bernoulli.degenerateBernoulli lam x (m + 1)) := by
  have hcoeff := congr_arg (PowerSeries.coeff m)
    (powerSeries_sum_degenerateDescFactorial_eq lam x n)
  simp only [PowerSeries.coeff_mk] at hcoeff
  have hmul := congr_arg (fun z ↦ algebraMap ℚ R (m.factorial : ℚ) * z) hcoeff
  have hcancel : algebraMap ℚ R (m.factorial : ℚ) * algebraMap ℚ R ((m.factorial : ℚ)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one]
  simpa only [← mul_assoc, hcancel, one_mul] using hmul

section FieldBernoulli

variable {K : Type*} [Field K] [Algebra ℚ K]

private theorem algebraMap_rat_inv_add_one (m : ℕ) :
    algebraMap ℚ K (((m : ℚ) + 1)⁻¹) = 1 / ((m : K) + 1) := by
  rw [map_inv₀, map_add, map_natCast, map_one, one_div]

/-- Finite-sum difference identity for degenerate falling factorials in terms of Carlitz
degenerate Bernoulli polynomials:
$\sum_{k=0}^{n-1} (k + x)_{m,\lambda} = \frac{1}{m + 1} (\beta_{m+1,\lambda}(n + x) -
\beta_{m+1,\lambda}(x))$. -/
theorem sum_range_degenerateDescFactorial_eq_sub (lam x : K) (m n : ℕ) :
    ∑ k ∈ Finset.range n, degenerateDescFactorial lam ((k : K) + x) m =
      (1 / ((m : K) + 1)) *
        (Bernoulli.degenerateBernoulli lam ((n : K) + x) (m + 1) -
          Bernoulli.degenerateBernoulli lam x (m + 1)) := by
  simpa only [algebraMap_rat_inv_add_one] using
    sum_range_degenerateDescFactorial_eq_sub_algebra lam x m n

/-- Binomial expansion of $\sum_{k=0}^{n-1} (k + x)_{m,\lambda}$ in terms of degenerate
Bernoulli polynomials and degenerate falling factorials:
$\sum_{k=0}^{n-1} (k + x)_{m,\lambda} = \frac{1}{m + 1} \sum_{l=0}^{m} \binom{m + 1}{l}
\beta_{l,\lambda}(x) (n)_{m + 1 - l, \lambda}$. -/
theorem sum_range_degenerateDescFactorial_eq_sum (lam x : K) (m n : ℕ) :
    ∑ k ∈ Finset.range n, degenerateDescFactorial lam ((k : K) + x) m =
      (1 / ((m : K) + 1)) *
        ∑ l ∈ Finset.range (m + 1),
          ((m + 1).choose l : K) * Bernoulli.degenerateBernoulli lam x l *
            degenerateDescFactorial lam (n : K) (m + 1 - l) := by
  rw [sum_range_degenerateDescFactorial_eq_sub, add_comm (n : K) x,
    Bernoulli.degenerateBernoulli_add lam x (n : K) (m + 1), Finset.sum_range_succ,
    Nat.choose_self, Nat.sub_self, degenerateDescFactorial_zero, Nat.cast_one, one_mul, one_mul,
    add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Formula for sums of degenerate falling factorials in terms of Carlitz degenerate Bernoulli
numbers (shifted form without natural-number subtraction): for $m \ge 1$ and any $n \in \mathbb{N}$,
$S_{m,\lambda}(n) = \frac{1}{m + 1} \sum_{l=0}^{m} \binom{m + 1}{l} (n + 1)_{m + 1 - l, \lambda}
\beta_{l,\lambda}$. -/
theorem degFallingSum_eq_sum_degenerateBernoulliNum (lam : K) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    degFallingSum lam m n =
      (1 / ((m : K) + 1)) *
        ∑ l ∈ Finset.range (m + 1),
          ((m + 1).choose l : K) * degenerateDescFactorial lam ((n : K) + 1) (m + 1 - l) *
            Bernoulli.degenerateBernoulliNum lam l := by
  rw [degFallingSum_eq_sum_range_succ lam hm n]
  have hsum := sum_range_degenerateDescFactorial_eq_sum lam (0 : K) m (n + 1)
  simp only [add_zero, Nat.cast_add, Nat.cast_one] at hsum
  rw [hsum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Bernoulli.degenerateBernoulliNum_def]
  ring

/-- Formula for sums of degenerate falling factorials in terms of Carlitz degenerate Bernoulli
numbers: for positive integers $m, n$,
$S_{m,\lambda}(n - 1) = \frac{1}{m + 1} \sum_{l=0}^{m} \binom{m + 1}{l} (n)_{m + 1 - l, \lambda}
\beta_{l,\lambda}$. -/
theorem degFallingSum_pred_eq_sum_degenerateBernoulliNum (lam : K) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    degFallingSum lam m (n - 1) =
      (1 / ((m : K) + 1)) *
        ∑ l ∈ Finset.range (m + 1),
          ((m + 1).choose l : K) * degenerateDescFactorial lam (n : K) (m + 1 - l) *
            Bernoulli.degenerateBernoulliNum lam l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.succ_eq_add_one]
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
    degFallingSum_eq_sum_degenerateBernoulliNum lam hm k

end FieldBernoulli

end DegenerateBernoulliSums

/-! ### Classical Bernoulli polynomial and power-sum identities (Section 1) -/

section ClassicalBernoulli

private theorem algebraMap_rat_eq_ratCast {K : Type*} [Field K] [Algebra ℚ K] (q : ℚ) :
    algebraMap ℚ K q = (q : K) := by
  simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) q

/-- Binomial expansion of the classical Bernoulli polynomial $B_n(x)$ in any field of
characteristic zero: $B_n(x) = \sum_{k=0}^{n} \binom{n}{k} B_k x^{n - k}$. -/
theorem bernoulli_aeval_eq_sum_choose {K : Type*} [Field K] [Algebra ℚ K] (x : K) (n : ℕ) :
    Polynomial.aeval x (Polynomial.bernoulli n) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (_root_.bernoulli k : K) * x ^ (n - k) := by
  have h := Bernoulli.degenerateBernoulli_eq_sum_choose (0 : K) x n
  rw [Bernoulli.degenerateBernoulli_zero_left] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degenerateDescFactorial_zero_left, Bernoulli.degenerateBernoulliNum_zero_left,
    algebraMap_rat_eq_ratCast]
  ring

/-- Classical shifted power-sum formula in terms of Bernoulli polynomials:
$\sum_{k=0}^{n-1} (k + x)^m = \frac{1}{m + 1} \sum_{l=0}^{m} \binom{m + 1}{l} B_l(x)
n^{m + 1 - l}$. -/
theorem sum_range_add_pow_eq_bernoulli {K : Type*} [Field K] [Algebra ℚ K] (x : K) (m n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : K) + x) ^ m =
      (1 / ((m : K) + 1)) *
        ∑ l ∈ Finset.range (m + 1),
          ((m + 1).choose l : K) * Polynomial.aeval x (Polynomial.bernoulli l) *
            (n : K) ^ (m + 1 - l) := by
  have h := sum_range_degenerateDescFactorial_eq_sum (0 : K) x m n
  simpa only [degenerateDescFactorial_zero_left, Bernoulli.degenerateBernoulli_zero_left] using h

/-- Faulhaber's formula for classical power sums in terms of Bernoulli numbers: for $m \ge 1$,
$S_m(n) = \frac{1}{m + 1} \sum_{l=0}^{m} \binom{m + 1}{l} B_l (n + 1)^{m + 1 - l}$. -/
theorem powerSum_eq_bernoulli_sum {K : Type*} [Field K] [Algebra ℚ K] {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) :
    (powerSum m n : K) =
      (1 / ((m : K) + 1)) *
        ∑ l ∈ Finset.range (m + 1),
          ((m + 1).choose l : K) * (_root_.bernoulli l : K) * ((n : K) + 1) ^ (m + 1 - l) := by
  have h := degFallingSum_eq_sum_degenerateBernoulliNum (0 : K) hm n
  rw [degFallingSum_zero_param] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [degenerateDescFactorial_zero_left, Bernoulli.degenerateBernoulliNum_zero_left,
    algebraMap_rat_eq_ratCast]
  ring

/-- Integral representation of classical power sums via Bernoulli polynomials: for $m \ge 1$,
$S_m(n) = \int_0^{n + 1} B_m(u)\, du$. -/
theorem powerSum_eq_intervalIntegral_bernoulli {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (powerSum m n : ℝ) = ∫ u in (0 : ℝ)..((n : ℝ) + 1), bernoulliFun m u := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) ((n : ℝ) + 1),
      HasDerivAt (fun t ↦ bernoulliFun (m + 1) t / ((m : ℝ) + 1)) (bernoulliFun m u) u := by
    intro u _
    have hd := hasDerivAt_bernoulliFun (m + 1) u
    have hm0 : ((m : ℝ) + 1) ≠ 0 := by positivity
    simpa [Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hm0] using
      hd.div_const ((m : ℝ) + 1)
  have hcont : Continuous (bernoulliFun m) :=
    ((Polynomial.bernoulli m).map (algebraMap ℚ ℝ)).continuous
  have hint : IntervalIntegrable (bernoulliFun m) MeasureTheory.volume (0 : ℝ) ((n : ℝ) + 1) :=
    hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsub := sum_range_degenerateDescFactorial_eq_sub (0 : ℝ) (0 : ℝ) m (n + 1)
  simp only [add_zero, degenerateDescFactorial_zero_left, Bernoulli.degenerateBernoulli_zero_left,
    Nat.cast_add, Nat.cast_one] at hsub
  have haeval : ∀ x : ℝ, Polynomial.aeval x (Polynomial.bernoulli (m + 1)) =
      bernoulliFun (m + 1) x := fun x ↦ by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    rfl
  rw [haeval, haeval] at hsub
  rw [powerSum_eq_sum_range_succ hm n, hsub]
  ring

end ClassicalBernoulli

/-! ### Degenerate Stirling formula for $S_{k,\lambda}(n)$ (Theorem 2.2) -/

section DegenerateStirlingFormula

private lemma eval_descPochhammer_natCast {A : Type*} [CommRing A] (j l : ℕ) :
    (descPochhammer A l).eval (j : A) = (j.choose l : A) * (l.factorial : A) := by
  have hnat : ∀ m : ℕ, (descPochhammer A m).eval (j : A) = (j.descFactorial m : A) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, ih, Nat.descFactorial_succ]
      by_cases hjm : m ≤ j
      · rw [Nat.cast_mul, Nat.cast_sub hjm, mul_comm]
      · have hzero : j.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [hzero]
  rw [hnat l, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]

private lemma sum_Icc_eval_descPochhammer {A : Type*} [CommRing A] {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (descPochhammer A l).eval (j : A) =
      ((n + 1).choose (l + 1) : A) * (l.factorial : A) := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty,
      Nat.choose_eq_zero_of_lt (by omega : 1 < l + 1), Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, eval_descPochhammer_natCast,
      Nat.choose_succ_succ (n + 1) l, Nat.cast_add]
    ring

/-- Expansion of $S_{k,\lambda}(n)$ in terms of degenerate Stirling numbers of the second kind:
for $k \ge 1$ and any $n \in \mathbb{N}$ over a commutative ring $A$,
$S_{k,\lambda}(n) = \sum_{l=1}^{k} {k \brace l}_\lambda \binom{n + 1}{l + 1} l!$. -/
theorem degFallingSum_eq_sum_degenerateStirlingSecond {A : Type*} [CommRing A] (lam : A)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    degFallingSum lam k n =
      ∑ l ∈ Finset.Icc 1 k,
        degenerateStirlingSecond lam k l * ((n + 1).choose (l + 1) : A) * (l.factorial : A) := by
  rw [degFallingSum_def]
  have hexp : ∀ j ∈ Finset.Icc 1 n,
      degenerateDescFactorial lam (j : A) k =
        ∑ l ∈ Finset.range (k + 1),
          degenerateStirlingSecond lam k l * (descPochhammer A l).eval (j : A) :=
    fun j _ ↦ degenerateDescFactorial_eq_sum_degenerateStirlingSecond lam (j : A) k
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Finset.sum_range_succ']
  simp only [degenerateStirlingSecond_succ_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hbij : ∑ l ∈ Finset.range (m + 1),
      ∑ j ∈ Finset.Icc 1 n,
        degenerateStirlingSecond lam (m + 1) (l + 1) *
          (descPochhammer A (l + 1)).eval (j : A) =
      ∑ l ∈ Finset.Icc 1 (m + 1),
        degenerateStirlingSecond lam (m + 1) l * ((n + 1).choose (l + 1) : A) *
          (l.factorial : A) := by
    refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_range] at hl
      simp only [Finset.mem_Icc]
      omega
    · intro l₁ _ l₂ _ h
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro l _
      rw [← Finset.mul_sum, sum_Icc_eval_descPochhammer (Nat.succ_pos l) n, mul_assoc]
  exact hbij

end DegenerateStirlingFormula

/-! ### Forward-telescoping recurrence relation (Equations `(14)`–`(15)` and Theorem 2.3) -/

section ForwardRecurrence

/-- Forward-difference telescoping identity:
$\sum_{r=0}^{k} \binom{k + 1}{r} (1)_{k + 1 - r, \lambda} S_{r,\lambda}(n) =
(n + 1)_{k + 1, \lambda} - (1)_{k + 1, \lambda}$. -/
theorem sum_choose_degenerateDescFactorial_one_mul_degFallingSum {A : Type*} [CommRing A]
    (lam : A) (k n : ℕ) :
    ∑ r ∈ Finset.range (k + 1),
        ((k + 1).choose r : A) * degenerateDescFactorial lam 1 (k + 1 - r) *
          degFallingSum lam r n =
      degenerateDescFactorial lam ((n : A) + 1) (k + 1) -
        degenerateDescFactorial lam 1 (k + 1) := by
  have hswap :
      ∑ r ∈ Finset.range (k + 1),
          ((k + 1).choose r : A) * degenerateDescFactorial lam 1 (k + 1 - r) *
            degFallingSum lam r n =
        ∑ j ∈ Finset.Icc 1 n,
          ∑ r ∈ Finset.range (k + 1),
            ((k + 1).choose r : A) * degenerateDescFactorial lam 1 (k + 1 - r) *
              degenerateDescFactorial lam (j : A) r := by
    simp_rw [degFallingSum_def, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ j ∈ Finset.Icc 1 n,
      ∑ r ∈ Finset.range (k + 1),
          ((k + 1).choose r : A) * degenerateDescFactorial lam 1 (k + 1 - r) *
            degenerateDescFactorial lam (j : A) r =
        degenerateDescFactorial lam ((j : A) + 1) (k + 1) -
          degenerateDescFactorial lam (j : A) (k + 1) := by
    intro j _
    have hadd := degenerateDescFactorial_add lam (j : A) 1 (k + 1)
    rw [Finset.sum_range_succ] at hadd
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, degenerateDescFactorial_zero,
      mul_one] at hadd
    have hreord :
        ∑ r ∈ Finset.range (k + 1),
            ((k + 1).choose r : A) * degenerateDescFactorial lam 1 (k + 1 - r) *
              degenerateDescFactorial lam (j : A) r =
          ∑ r ∈ Finset.range (k + 1),
            ((k + 1).choose r : A) * degenerateDescFactorial lam (j : A) r *
              degenerateDescFactorial lam 1 (k + 1 - r) :=
      Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hreord]
    linear_combination -hadd
  rw [Finset.sum_congr rfl hinner]
  clear hswap hinner
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
    push_cast
    ring

/-- Split form of the forward-difference telescoping identity isolating the leading term
$(k + 1) S_{k,\lambda}(n)$:
$(n + 1)_{k + 1, \lambda} - (1)_{k + 1, \lambda} =
\sum_{r=0}^{k-1} \binom{k + 1}{r} (1)_{k + 1 - r, \lambda} S_{r,\lambda}(n) +
(k + 1) S_{k,\lambda}(n)$. -/
theorem degenerateDescFactorial_succ_sub_one_eq_sum {A : Type*} [CommRing A]
    (lam : A) (k n : ℕ) :
    degenerateDescFactorial lam ((n : A) + 1) (k + 1) - degenerateDescFactorial lam 1 (k + 1) =
      (∑ r ∈ Finset.range k,
        ((k + 1).choose r : A) * degenerateDescFactorial lam 1 (k + 1 - r) *
          degFallingSum lam r n) +
        ((k : A) + 1) * degFallingSum lam k n := by
  rw [← sum_choose_degenerateDescFactorial_one_mul_degFallingSum lam k n, Finset.sum_range_succ]
  simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, degenerateDescFactorial_one,
    mul_one, Nat.cast_add, Nat.cast_one]

/-- First algebraic recurrence relation for sums of degenerate falling factorials:
for any $k, n \in \mathbb{N}$ over a field $K$ of characteristic zero,
$S_{k,\lambda}(n) = \frac{(n + 1)_{k + 1, \lambda} - (1)_{k + 1, \lambda}}{k + 1} -
\frac{1}{k + 1} \sum_{r=0}^{k-1} \binom{k + 1}{r} (1)_{k + 1 - r, \lambda} S_{r,\lambda}(n)$. -/
theorem degFallingSum_recurrence_forward {K : Type*} [Field K] [CharZero K]
    (lam : K) (k n : ℕ) :
    degFallingSum lam k n =
      (degenerateDescFactorial lam ((n : K) + 1) (k + 1) -
          degenerateDescFactorial lam 1 (k + 1)) / ((k : K) + 1) -
        (1 / ((k : K) + 1)) *
          ∑ r ∈ Finset.range k,
            ((k + 1).choose r : K) * degenerateDescFactorial lam 1 (k + 1 - r) *
              degFallingSum lam r n := by
  have h15 := degenerateDescFactorial_succ_sub_one_eq_sum lam k n
  have hk0 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp [hk0]
  linear_combination -h15

end ForwardRecurrence

/-! ### Backward-telescoping recurrence relation (Equations `(17)`–`(19)` and Theorem 2.4) -/

section BackwardRecurrence

/-- Backward-difference telescoping identity:
$(n)_{k + 1, \lambda} = \sum_{j=1}^{n} \bigl((j)_{k + 1, \lambda} -
(j - 1)_{k + 1, \lambda}\bigr)$. -/
theorem degenerateDescFactorial_eq_sum_sub_pred {A : Type*} [CommRing A] (lam : A) (k n : ℕ) :
    degenerateDescFactorial lam (n : A) (k + 1) =
      ∑ j ∈ Finset.Icc 1 n,
        (degenerateDescFactorial lam (j : A) (k + 1) -
          degenerateDescFactorial lam ((j : A) - 1) (k + 1)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ← ih]
    have hsub : (((n + 1 : ℕ) : A) - 1) = (n : A) := by push_cast; ring
    rw [hsub]
    ring

/-- Backward-difference expansion via degenerate rising factorials:
$(x)_{k + 1, \lambda} - (x - 1)_{k + 1, \lambda} = (k + 1) (x)_{k,\lambda} -
\sum_{r=0}^{k-1} \binom{k + 1}{r} (-1)^{k + 1 - r} \langle 1 \rangle_{k + 1 - r, \lambda}
(x)_{r,\lambda}$. -/
theorem degenerateDescFactorial_sub_pred {A : Type*} [CommRing A] (lam x : A) (k : ℕ) :
    degenerateDescFactorial lam x (k + 1) - degenerateDescFactorial lam (x - 1) (k + 1) =
      ((k : A) + 1) * degenerateDescFactorial lam x k -
        ∑ r ∈ Finset.range k,
          ((k + 1).choose r : A) * (-1 : A) ^ (k + 1 - r) *
            Combinatorics.degenerateAscFactorial lam 1 (k + 1 - r) *
            degenerateDescFactorial lam x r := by
  have hadd : degenerateDescFactorial lam (x - 1) (k + 1) =
      ∑ r ∈ Finset.range (k + 2),
        ((k + 1).choose r : A) * degenerateDescFactorial lam x r *
          degenerateDescFactorial lam (-1) (k + 1 - r) := by
    rw [sub_eq_add_neg]
    exact degenerateDescFactorial_add lam x (-1) (k + 1)
  have hrefl : ∀ m : ℕ,
      degenerateDescFactorial lam (-1) m =
        (-1 : A) ^ m * Combinatorics.degenerateAscFactorial lam 1 m := fun m ↦ by
    rw [Combinatorics.degenerateAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial,
      ← mul_assoc, ← mul_pow]
    simp
  rw [hadd, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.sub_self, degenerateDescFactorial_zero, Nat.cast_one, one_mul,
    mul_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left, degenerateDescFactorial_one,
    Nat.cast_add]
  have hsum :
      ∑ r ∈ Finset.range k,
          ((k + 1).choose r : A) * degenerateDescFactorial lam x r *
            degenerateDescFactorial lam (-1) (k + 1 - r) =
        ∑ r ∈ Finset.range k,
          ((k + 1).choose r : A) * (-1 : A) ^ (k + 1 - r) *
            Combinatorics.degenerateAscFactorial lam 1 (k + 1 - r) *
            degenerateDescFactorial lam x r :=
    Finset.sum_congr rfl fun r _ ↦ by rw [hrefl]; ring
  rw [hsum]
  ring

/-- Summed backward-telescoping identity:
$(n)_{k + 1, \lambda} = (k + 1) S_{k,\lambda}(n) -
\sum_{r=0}^{k-1} \binom{k + 1}{r} (-1)^{k + 1 - r} \langle 1 \rangle_{k + 1 - r, \lambda}
S_{r,\lambda}(n)$. -/
theorem degenerateDescFactorial_eq_mul_degFallingSum_sub {A : Type*} [CommRing A]
    (lam : A) (k n : ℕ) :
    degenerateDescFactorial lam (n : A) (k + 1) =
      ((k : A) + 1) * degFallingSum lam k n -
        ∑ r ∈ Finset.range k,
          ((k + 1).choose r : A) * (-1 : A) ^ (k + 1 - r) *
            Combinatorics.degenerateAscFactorial lam 1 (k + 1 - r) *
            degFallingSum lam r n := by
  rw [degenerateDescFactorial_eq_sum_sub_pred lam k n]
  have hinner : ∀ j ∈ Finset.Icc 1 n,
      degenerateDescFactorial lam (j : A) (k + 1) -
          degenerateDescFactorial lam ((j : A) - 1) (k + 1) =
        ((k : A) + 1) * degenerateDescFactorial lam (j : A) k -
          ∑ r ∈ Finset.range k,
            ((k + 1).choose r : A) * (-1 : A) ^ (k + 1 - r) *
              Combinatorics.degenerateAscFactorial lam 1 (k + 1 - r) *
              degenerateDescFactorial lam (j : A) r :=
    fun j _ ↦ degenerateDescFactorial_sub_pred lam (j : A) k
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, ← degFallingSum_def,
    Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum, ← degFallingSum_def]

/-- Second algebraic recurrence relation for sums of degenerate falling factorials:
for any $k, n \in \mathbb{N}$ over a field $K$ of characteristic zero,
$S_{k,\lambda}(n) = \frac{(n)_{k + 1, \lambda}}{k + 1} +
\frac{1}{k + 1} \sum_{r=0}^{k-1} \binom{k + 1}{r} (-1)^{k + 1 - r}
\langle 1 \rangle_{k + 1 - r, \lambda} S_{r,\lambda}(n)$. -/
theorem degFallingSum_recurrence_backward {K : Type*} [Field K] [CharZero K]
    (lam : K) (k n : ℕ) :
    degFallingSum lam k n =
      degenerateDescFactorial lam (n : K) (k + 1) / ((k : K) + 1) +
        (1 / ((k : K) + 1)) *
          ∑ r ∈ Finset.range k,
            ((k + 1).choose r : K) * (-1 : K) ^ (k + 1 - r) *
              Combinatorics.degenerateAscFactorial lam 1 (k + 1 - r) *
              degFallingSum lam r n := by
  have h19 := degenerateDescFactorial_eq_mul_degFallingSum_sub lam k n
  have hk0 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp [hk0]
  linear_combination -h19

end BackwardRecurrence

end Papers.arxiv_2409_07742
