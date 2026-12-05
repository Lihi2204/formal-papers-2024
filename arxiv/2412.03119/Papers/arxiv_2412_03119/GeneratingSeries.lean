module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim and Taekyun Kim,
   "Degenerate Eulerian polynomials and numbers", arXiv:2412.03119 (v1),
   https://arxiv.org/abs/2412.03119v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.DegenerateBernoulli
public import Papers.arxiv_2412_03119.Defs

import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Degenerate Eulerian Exponential Generating Series, Polynomial Recurrence, and Bernoulli Values

This module formalizes the exponential generating series, convolutional polynomial recurrence, and
degenerate Bernoulli specializations at $X = -1$ for classical and degenerate Eulerian polynomials
from Dae San Kim and Taekyun Kim, *Degenerate Eulerian polynomials and numbers*
(`arXiv:2412.03119v1`), under standard Lean axioms.

Specifically, we construct the formal exponential generating series `degenerateEulerianSeries` and
its unit-constant denominator factor `degEulerianDenomUnit`, prove the convolutional recurrence
$$
  A_{n, \lambda}(X) = \sum_{i = 0}^{n - 1} \binom{n}{i} A_{i, \lambda}(X) (1)_{n - i, -\lambda}
    (X - 1)^{n - i - 1} \qquad (n \ge 1)
$$
over arbitrary commutative rings via Chu--Vandermonde convolution in $R\llbracket X \rrbracket$,
deduce the formal and convergent real-analytic exponential generating identities
$$
  \frac{x - 1}{x - e_{-\lambda}((x - 1) t)} = \sum_{n = 0}^\infty A_{n, \lambda}(x) \frac{t^n}{n!},
$$
establish the classical $\lambda = 0$ specializations, evaluate the third Carlitz degenerate
Bernoulli number $\beta_{3, \lambda} = -\frac{1}{4} \lambda + \frac{1}{4} \lambda^3$, and express
$A_{n, \lambda}(-1) = \sum_{k = 0}^n A_\lambda(n, k) (-1)^k$ in terms of
$\beta_{n + 1, \lambda / 2}$ and $\beta_{n + 1, \lambda}$ for $n \ge 1$ (plus sharpness at
$n = 0$).

## Main declarations

* `Papers.arxiv_2412_03119.degenerateEulerianSeries`,
  `Papers.arxiv_2412_03119.coeff_degenerateEulerianSeries`,
  `Papers.arxiv_2412_03119.constantCoeff_degenerateEulerianSeries`,
  `Papers.arxiv_2412_03119.map_degenerateEulerianSeries`,
  `Papers.arxiv_2412_03119.degenerateEulerianSeries_zero_left`: formal exponential generating
  series $\sum_{n = 0}^\infty A_{n, \lambda}(x) \frac{X^n}{n!} \in R\llbracket X \rrbracket$.
* `Papers.arxiv_2412_03119.rescale_one_sub_degExp_neg_one`,
  `Papers.arxiv_2412_03119.degenerateExp_neg_one_one_sub`: formal and real rescaled inversion
  identity $e_\lambda^{-1}((1 - x) t) = e_{-\lambda}((x - 1) t)$.
* `Papers.arxiv_2412_03119.degenerateEulerianPoly_eq_sum_choose`,
  `Papers.arxiv_2412_03119.eval_degenerateEulerianPoly_eq_sum_choose`,
  `Papers.arxiv_2412_03119.parametrizedEulerianPoly_one_eq_sum_choose`,
  `Papers.arxiv_2412_03119.eval_parametrizedEulerianPoly_one_eq_sum_choose`,
  `Papers.arxiv_2412_03119.eval_degenerateEulerianPoly_div_sub_sum_zpow`: convolutional
  polynomial recurrences over arbitrary commutative rings and Laurent-exponent rational form over
  fields.
* `Papers.arxiv_2412_03119.degEulerianDenomUnit`,
  `Papers.arxiv_2412_03119.C_sub_one_mul_degEulerianDenomUnit`,
  `Papers.arxiv_2412_03119.degenerateEulerianSeries_mul_degEulerianDenomUnit`,
  `Papers.arxiv_2412_03119.degenerateEulerianSeries_mul_sub_degExp`,
  `Papers.arxiv_2412_03119.C_sub_one_mul_inv_sub_degExp`,
  `Papers.arxiv_2412_03119.eventually_hasSum_degenerateEulerianPoly`,
  `Papers.arxiv_2412_03119.eventually_tsum_degenerateEulerianPoly`: formal and convergent
  real-analytic exponential generating function of $A_{n, \lambda}(x)$ (plus classical
  $\lambda = 0$ counterparts).
* `Papers.arxiv_2412_03119.degenerateBernoulliNum_three`,
  `Papers.arxiv_2412_03119.eval_neg_one_degenerateEulerianPoly_zero`,
  `Papers.arxiv_2412_03119.eval_neg_one_degenerateEulerianPoly`,
  `Papers.arxiv_2412_03119.eval_neg_one_degenerateEulerianPoly_field`,
  `Papers.arxiv_2412_03119.sum_degenerateEulerian_mul_neg_one_pow`,
  `Papers.arxiv_2412_03119.sum_degenerateEulerian_mul_neg_one_pow_field`,
  `Papers.arxiv_2412_03119.eval_neg_one_degenerateEulerianPoly_zero_ne_bernoulli_formula`:
  explicit evaluation of $\beta_{3, \lambda}$, alternating row sum $A_{n, \lambda}(-1)$ in terms
  of degenerate Bernoulli numbers for $n \ge 1$, and sharpness at $n = 0$.

## Source correspondence

Source file: `main.tex` (`arXiv:2412.03119v1`):

* Section 1, Eq. `\eqref{8}` (`lines 140–143`):
  `classicalEulerianSeries_mul_sub_exp`, `C_sub_one_mul_inv_sub_exp`,
  `eventually_hasSum_parametrizedEulerianPoly_one`,
  `eventually_tsum_parametrizedEulerianPoly_one`.
* Section 1, Eq. `\eqref{9}` (`lines 145–147`):
  `parametrizedEulerianPoly_one_eq_sum_choose`,
  `eval_parametrizedEulerianPoly_one_eq_sum_choose`.
* Section 1, Eqs. `\eqref{12}`–`\eqref{13}` (`lines 158–165`):
  `degenerateBernoulliNum_three` (complementing `Bernoulli.degenerateBernoulliNum_zero`,
  `Bernoulli.degenerateBernoulliNum_one`, and `Bernoulli.degenerateBernoulliNum_two` from
  `PaperLib.NumberTheory.BernoulliPolynomial.DegenerateBernoulli`).
* Section 2, Eq. `\eqref{21}` and Proposition 2.1 (`lines 203–216`):
  `degenerateEulerianSeries`, `degEulerianDenomUnit`,
  `rescale_one_sub_degExp_neg_one`, `degenerateExp_neg_one_one_sub`,
  `degenerateEulerianSeries_mul_degEulerianDenomUnit`,
  `degenerateEulerianSeries_mul_sub_degExp`, `C_sub_one_mul_inv_sub_degExp`,
  `eventually_hasSum_degenerateEulerianPoly`, `eventually_tsum_degenerateEulerianPoly`.
* Section 2, Eqs. `\eqref{24}`–`\eqref{27}` and Theorem 2.3 (`lines 242–266`):
  `eval_degenerateEulerianPoly_div_sub_sum_zpow`,
  `degenerateEulerianPoly_eq_sum_choose`, `eval_degenerateEulerianPoly_eq_sum_choose`.
* Section 2, Eq. `\eqref{28}`, Theorem 2.4, and Corollary 2.5 (`lines 267–288`):
  `eval_neg_one_degenerateEulerianPoly_zero`, `eval_neg_one_degenerateEulerianPoly`,
  `eval_neg_one_degenerateEulerianPoly_field`, `sum_degenerateEulerian_mul_neg_one_pow`,
  `sum_degenerateEulerian_mul_neg_one_pow_field`,
  `eval_neg_one_degenerateEulerianPoly_zero_ne_bernoulli_formula`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_03119

open scoped Polynomial PowerSeries Topology NNReal ENNReal

/-! ### Rescaled degenerate exponential inversion and formal exponential generating series -/

private lemma degenerateDescFactorial_neg_one_mul_one_sub_pow {R : Type*} [CommRing R]
    (lam x : R) (n : ℕ) :
    degenerateDescFactorial lam (-1 : R) n * (1 - x) ^ n =
      degenerateDescFactorial (-lam) 1 n * (x - 1) ^ n := by
  have hscale := pow_mul_degenerateDescFactorial (-1 : R) (-lam) 1 n
  simp only [neg_mul, one_mul, neg_neg] at hscale
  calc
    degenerateDescFactorial lam (-1 : R) n * (1 - x) ^ n
      = ((-1 : R) ^ n * degenerateDescFactorial (-lam) 1 n) * (1 - x) ^ n := by rw [hscale]
    _ = degenerateDescFactorial (-lam) 1 n * ((-1 : R) * (1 - x)) ^ n := by
          rw [mul_pow]; ring
    _ = degenerateDescFactorial (-lam) 1 n * (x - 1) ^ n := by
          congr 2; ring

section DegenerateEulerianSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal exponential generating series
$\sum_{n = 0}^\infty A_{n, \lambda}(x) \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the
degenerate Eulerian polynomials evaluated at $x \in R$ over a commutative $\mathbb{Q}$-algebra
$R$. -/
noncomputable def degenerateEulerianSeries (lam x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (degenerateEulerianPoly R lam n).eval x

/-- Unfolding identity for `degenerateEulerianSeries`. -/
theorem degenerateEulerianSeries_def (lam x : R) :
    degenerateEulerianSeries lam x =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
          (degenerateEulerianPoly R lam n).eval x := rfl

@[simp, grind =]
theorem coeff_degenerateEulerianSeries (lam x : R) (n : ℕ) :
    PowerSeries.coeff n (degenerateEulerianSeries lam x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (degenerateEulerianPoly R lam n).eval x :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_degenerateEulerianSeries (lam x : R) :
    PowerSeries.constantCoeff (degenerateEulerianSeries lam x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degenerateEulerianSeries]
  simp

@[simp]
theorem map_degenerateEulerianSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam x : R) :
    PowerSeries.map f (degenerateEulerianSeries lam x) =
      degenerateEulerianSeries (f lam) (f x) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_degenerateEulerianSeries, coeff_degenerateEulerianSeries,
    map_mul, RingHom.map_rat_algebraMap, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map,
    map_degenerateEulerianPoly]

@[simp] theorem degenerateEulerianSeries_zero_left (x : R) :
    degenerateEulerianSeries (0 : R) x =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
          (Polynomial.parametrizedEulerianPoly R n 1).eval x := by
  ext n; simp

/-- Formal rescaled inversion identity
$e_\lambda^{-1}((1 - x) X) = e_{-\lambda}^1((x - 1) X)$ in $R\llbracket X \rrbracket$. -/
theorem rescale_one_sub_degExp_neg_one (lam x : R) :
    PowerSeries.rescale (1 - x) (PowerSeries.degExp lam (-1)) =
      PowerSeries.rescale (x - 1) (PowerSeries.degExp (-lam) 1) := by
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_degExp, Algebra.smul_def]
  have h := degenerateDescFactorial_neg_one_mul_one_sub_pow lam x n
  linear_combination algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * h

end DegenerateEulerianSeries

/-- Real rescaled inversion identity $e_\lambda^{-1}((1 - x) t) = e_{-\lambda}^1((x - 1) t)$ for all
$\lambda, x, t \in \mathbb{R}$. -/
theorem degenerateExp_neg_one_one_sub (lam x t : ℝ) :
    Real.degenerateExp lam (-1) ((1 - x) * t) =
      Real.degenerateExp (-lam) 1 ((x - 1) * t) := by
  by_cases hlam : lam = 0
  · subst hlam
    simp only [neg_zero, Real.degenerateExp_zero_left]
    congr 1; ring
  · have hnlam : -lam ≠ 0 := neg_ne_zero.mpr hlam
    rw [Real.degenerateExp_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hnlam]
    have hbase : 1 + lam * ((1 - x) * t) = 1 + -lam * ((x - 1) * t) := by ring
    have hexp : (-1 : ℝ) / lam = 1 / -lam := by rw [div_neg, neg_div]
    rw [hbase, hexp]

/-! ### Convolutional polynomial recurrence over arbitrary commutative rings -/

section PolynomialRecurrence

variable {R : Type*} [CommRing R]

private lemma X_sub_one_mul_cancel {P Q : R[X]}
    (h : (Polynomial.X - 1) * P = (Polynomial.X - 1) * Q) : P = Q := by
  have hsub : (Polynomial.X - 1) * (P - Q) = 0 := by rw [mul_sub, h, sub_self]
  have hcoeff : ∀ k : ℕ, (P - Q).coeff k = 0 := fun k ↦ by
    induction k with
    | zero =>
      have h0 := congrArg (fun p : R[X] ↦ p.coeff 0) hsub
      rwa [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub,
        Polynomial.coeff_zero, neg_eq_zero] at h0
    | succ k ih =>
      have hk := congrArg (fun p : R[X] ↦ p.coeff (k + 1)) hsub
      rwa [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, ih, zero_sub,
        Polynomial.coeff_zero, neg_eq_zero] at hk
  ext k
  have hk := hcoeff k
  rwa [Polynomial.coeff_sub, sub_eq_zero] at hk

private lemma sum_choose_degenerateEulerianPoly_mul_X_sub_one_pow (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1),
        (n.choose i : R[X]) * degenerateEulerianPoly R lam i *
          Polynomial.C (degenerateDescFactorial (-lam) 1 (n - i)) *
          (Polynomial.X - 1) ^ (n - i) =
      Polynomial.X * degenerateEulerianPoly R lam n := by
  set L : R[X] := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : R[X]) * degenerateEulerianPoly R lam i *
      Polynomial.C (degenerateDescFactorial (-lam) 1 (n - i)) * (Polynomial.X - 1) ^ (n - i)
  suffices hps : (L : R⟦X⟧) =
      ((Polynomial.X * degenerateEulerianPoly R lam n : R[X]) : R⟦X⟧) by
    ext k; simpa only [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff k) hps
  have hLcoe : (L : R⟦X⟧) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : R⟦X⟧) * (degenerateEulerianPoly R lam i : R⟦X⟧) *
          PowerSeries.C (degenerateDescFactorial (-lam) 1 (n - i)) *
          (PowerSeries.X - 1) ^ (n - i) := by
    ext k
    rw [Polynomial.coeff_coe, map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Polynomial.coeff_coe]
    have hcast : (((n.choose i : ℕ) : R[X]) : R⟦X⟧) = (n.choose i : R⟦X⟧) := by
      rw [← Polynomial.C_eq_natCast, Polynomial.coe_C, map_natCast]
    simp [hcast]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : R⟦X⟧) * (degenerateEulerianPoly R lam i : R⟦X⟧) *
          PowerSeries.C (degenerateDescFactorial (-lam) 1 (n - i)) *
          (PowerSeries.X - 1) ^ (n - i) =
        (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
          (PowerSeries.C ((n.choose i : R) * degenerateDescFactorial lam (-1) (n - i)) *
            PowerSeries.mk fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) i) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hexp : (i + 1) + (n - i) = n + 1 := by omega
    have hXsub : (PowerSeries.X - 1 : R⟦X⟧) ^ (n - i) =
        PowerSeries.C ((-1 : R) ^ (n - i)) * (1 - PowerSeries.X) ^ (n - i) := by
      rw [show (PowerSeries.X - 1 : R⟦X⟧) = PowerSeries.C (-1 : R) * (1 - PowerSeries.X) by
        rw [map_neg, map_one]; ring, mul_pow, ← map_pow]
    have hneg : degenerateDescFactorial (-lam) 1 (n - i) * (-1 : R) ^ (n - i) =
        degenerateDescFactorial lam (-1) (n - i) := by
      have hs := pow_mul_degenerateDescFactorial (-1 : R) (-lam) 1 (n - i)
      simp only [neg_mul, one_mul, neg_neg] at hs
      rw [mul_comm, hs]
    rw [← one_sub_X_pow_mul_mk_degenerateDescFactorial lam i, hXsub]
    have hchoose : (n.choose i : R⟦X⟧) = PowerSeries.C (n.choose i : R) := by simp
    rw [hchoose]
    calc
      PowerSeries.C (n.choose i : R) *
          ((1 - PowerSeries.X) ^ (i + 1) *
            PowerSeries.mk fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) i) *
          PowerSeries.C (degenerateDescFactorial (-lam) 1 (n - i)) *
          (PowerSeries.C ((-1 : R) ^ (n - i)) * (1 - PowerSeries.X) ^ (n - i))
        = ((1 - PowerSeries.X : R⟦X⟧) ^ (i + 1) * (1 - PowerSeries.X) ^ (n - i)) *
            ((PowerSeries.C (n.choose i : R) *
              (PowerSeries.C (degenerateDescFactorial (-lam) 1 (n - i)) *
                PowerSeries.C ((-1 : R) ^ (n - i)))) *
              PowerSeries.mk fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) i) := by ring
      _ = (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
            (PowerSeries.C ((n.choose i : R) * degenerateDescFactorial lam (-1) (n - i)) *
              PowerSeries.mk fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) i) := by
            rw [← pow_add, hexp, ← map_mul, ← map_mul, hneg]
  have hvand :
      (∑ i ∈ Finset.range (n + 1),
          PowerSeries.C ((n.choose i : R) * degenerateDescFactorial lam (-1) (n - i)) *
            PowerSeries.mk fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) i) =
        PowerSeries.X *
          PowerSeries.mk (fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) n) := by
    ext j
    rw [map_sum]
    simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    have hchu :
        ∑ i ∈ Finset.range (n + 1),
            (n.choose i : R) * degenerateDescFactorial lam (-1) (n - i) *
              degenerateDescFactorial lam ((j : R) + 1) i =
          degenerateDescFactorial lam (j : R) n := by
      have h := degenerateDescFactorial_add lam ((j : R) + 1) (-1) n
      rw [add_neg_cancel_right] at h
      rw [h]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hchu]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases j with
    | zero => simp
    | succ r => simp
  rw [hLcoe, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hvand, ← mul_assoc,
    mul_comm ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1)) PowerSeries.X, mul_assoc,
    one_sub_X_pow_mul_mk_degenerateDescFactorial, Polynomial.coe_mul, Polynomial.coe_X]

/-- Convolutional polynomial recurrence for degenerate Eulerian polynomials over any commutative
ring $R$: for every $n \ge 1$ and $\lambda \in R$,
$A_{n, \lambda}(X) = \sum_{i = 0}^{n - 1} \binom{n}{i} A_{i, \lambda}(X) (1)_{n - i, -\lambda}
(X - 1)^{n - i - 1}$. -/
theorem degenerateEulerianPoly_eq_sum_choose (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    degenerateEulerianPoly R lam n =
      ∑ i ∈ Finset.range n,
        (n.choose i : R[X]) * degenerateEulerianPoly R lam i *
          Polynomial.C (degenerateDescFactorial (-lam) 1 (n - i)) *
          (Polynomial.X - 1) ^ (n - i - 1) := by
  have hfull := sum_choose_degenerateEulerianPoly_mul_X_sub_one_pow lam hn
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    degenerateDescFactorial_zero, map_one, mul_one, pow_zero, mul_one] at hfull
  have hfactor :
      ∑ i ∈ Finset.range n,
          (n.choose i : R[X]) * degenerateEulerianPoly R lam i *
            Polynomial.C (degenerateDescFactorial (-lam) 1 (n - i)) *
            (Polynomial.X - 1) ^ (n - i) =
        (Polynomial.X - 1) *
          ∑ i ∈ Finset.range n,
            (n.choose i : R[X]) * degenerateEulerianPoly R lam i *
              Polynomial.C (degenerateDescFactorial (-lam) 1 (n - i)) *
              (Polynomial.X - 1) ^ (n - i - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    have hpow : (Polynomial.X - 1 : R[X]) ^ (n - i) =
        (Polynomial.X - 1) * (Polynomial.X - 1) ^ (n - i - 1) := by
      rw [← pow_succ', show n - i - 1 + 1 = n - i by omega]
    rw [hpow]
    ring
  rw [hfactor] at hfull
  refine (X_sub_one_mul_cancel ?_).symm
  linear_combination hfull

/-- Evaluation form of the convolutional recurrence for degenerate Eulerian polynomials over any
commutative ring $R$: for every $n \ge 1$ and $\lambda, x \in R$,
$A_{n, \lambda}(x) = \sum_{i = 0}^{n - 1} \binom{n}{i} A_{i, \lambda}(x) (1)_{n - i, -\lambda}
(x - 1)^{n - i - 1}$. -/
theorem eval_degenerateEulerianPoly_eq_sum_choose (lam x : R) {n : ℕ} (hn : 1 ≤ n) :
    (degenerateEulerianPoly R lam n).eval x =
      ∑ i ∈ Finset.range n,
        (n.choose i : R) * (degenerateEulerianPoly R lam i).eval x *
          degenerateDescFactorial (-lam) 1 (n - i) * (x - 1) ^ (n - i - 1) := by
  have h := congrArg (Polynomial.eval x) (degenerateEulerianPoly_eq_sum_choose lam hn)
  simpa [Polynomial.eval_finsetSum] using h

/-- Evaluation form of the convolutional recurrence for classical Eulerian polynomials: for every
$n \ge 1$ and $x \in R$,
$A_n(x) = \sum_{i = 0}^{n - 1} \binom{n}{i} A_i(x) (x - 1)^{n - i - 1}$. -/
theorem eval_parametrizedEulerianPoly_one_eq_sum_choose (x : R) {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.parametrizedEulerianPoly R n 1).eval x =
      ∑ i ∈ Finset.range n,
        (n.choose i : R) * (Polynomial.parametrizedEulerianPoly R i 1).eval x *
          (x - 1) ^ (n - i - 1) := by
  simpa using eval_degenerateEulerianPoly_eq_sum_choose (0 : R) x hn

end PolynomialRecurrence

/-- Convolutional polynomial recurrence for classical Eulerian polynomials $A_n(X) = A_n^1(X)$ over
any commutative ring $R$: for every $n \ge 1$,
$A_n(X) = \sum_{i = 0}^{n - 1} \binom{n}{i} A_i(X) (X - 1)^{n - i - 1}$. -/
theorem parametrizedEulerianPoly_one_eq_sum_choose (R : Type*) [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) :
    Polynomial.parametrizedEulerianPoly R n 1 =
      ∑ i ∈ Finset.range n,
        (n.choose i : R[X]) * Polynomial.parametrizedEulerianPoly R i 1 *
          (Polynomial.X - 1) ^ (n - i - 1) := by
  simpa using degenerateEulerianPoly_eq_sum_choose (R := R) 0 hn

/-- Rational Laurent-power identity over any field $K$ away from $x = 1$: for all $\lambda \in K$,
$x \neq 1$, and $n \in \mathbb{N}$,
$\frac{x}{x - 1} A_{n, -\lambda}(x)
- \sum_{i = 0}^n \binom{n}{i} A_{i, -\lambda}(x) (1)_{n - i, \lambda} (x - 1)^{n - i - 1}$
equals $1$ if $n = 0$ and $0$ if $n > 0$. -/
theorem eval_degenerateEulerianPoly_div_sub_sum_zpow {K : Type*} [Field K] (lam : K) {x : K}
    (hx : x ≠ 1) (n : ℕ) :
    x / (x - 1) * (degenerateEulerianPoly K (-lam) n).eval x -
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : K) * (degenerateEulerianPoly K (-lam) i).eval x *
            degenerateDescFactorial lam 1 (n - i) * (x - 1) ^ ((n : ℤ) - (i : ℤ) - 1) =
      if n = 0 then 1 else 0 := by
  have hdx : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  cases n with
  | zero =>
    rw [ite_eq_left rfl, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul,
      degenerateEulerianPoly_zero, Polynomial.eval_one, Nat.sub_zero,
      degenerateDescFactorial_zero, CharP.cast_eq_zero, sub_zero, zero_sub, zpow_neg_one]
    field_simp [hdx]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    rw [ite_eq_right (Nat.succ_ne_zero m), Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
      one_mul, Nat.sub_self, degenerateDescFactorial_zero, mul_one, sub_self, zero_sub,
      zpow_neg_one]
    have hlow :
        ∑ i ∈ Finset.range (m + 1),
            ((m + 1).choose i : K) * (degenerateEulerianPoly K (-lam) i).eval x *
              degenerateDescFactorial lam 1 (m + 1 - i) *
              (x - 1) ^ (((m + 1 : ℕ) : ℤ) - (i : ℤ) - 1) =
          (degenerateEulerianPoly K (-lam) (m + 1)).eval x := by
      have hrec := eval_degenerateEulerianPoly_eq_sum_choose (-lam) x hn
      rw [neg_neg] at hrec
      rw [hrec]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m + 1 := Finset.mem_range.mp hi
      have hexp : ((m + 1 : ℕ) : ℤ) - (i : ℤ) - 1 = ((m + 1 - i - 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
    rw [hlow]
    field_simp [hdx]
    ring

/-! ### Formal and real-analytic exponential generating identities -/

section GeneratingIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

@[simp] private lemma constantCoeff_rescale_eq {A : Type*} [CommSemiring A] (a : A) (f : A⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The unit-constant shifted denominator power series
$1 - \sum_{n = 1}^\infty (1)_{n, -\lambda} (x - 1)^{n - 1} \frac{X^n}{n!}
\in R\llbracket X \rrbracket$, satisfying
$(x - 1) \cdot \mathrm{degEulerianDenomUnit}(\lambda, x) = x - e_{-\lambda}^1((x - 1) X)$. -/
noncomputable def degEulerianDenomUnit (lam x : R) : R⟦X⟧ :=
  1 - PowerSeries.mk fun n ↦
    if n = 0 then 0
    else algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
      degenerateDescFactorial (-lam) 1 n * (x - 1) ^ (n - 1)

/-- Unfolding identity for `degEulerianDenomUnit`. -/
theorem degEulerianDenomUnit_def (lam x : R) :
    degEulerianDenomUnit lam x =
      1 - PowerSeries.mk fun n ↦
        if n = 0 then 0
        else algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
          degenerateDescFactorial (-lam) 1 n * (x - 1) ^ (n - 1) := rfl

@[simp] theorem constantCoeff_degEulerianDenomUnit (lam x : R) :
    PowerSeries.constantCoeff (degEulerianDenomUnit lam x) = 1 := by
  rw [degEulerianDenomUnit_def, map_sub, PowerSeries.constantCoeff_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
  simp

/-- Multiplication by $C(x - 1)$ recovers $C(x) - e_{-\lambda}^1((x - 1) X)$ in
$R\llbracket X \rrbracket$. -/
theorem C_sub_one_mul_degEulerianDenomUnit (lam x : R) :
    PowerSeries.C (x - 1) * degEulerianDenomUnit lam x =
      PowerSeries.C x - PowerSeries.rescale (x - 1) (PowerSeries.degExp (-lam) 1) := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_C,
      constantCoeff_degEulerianDenomUnit, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_sub, PowerSeries.constantCoeff_C, constantCoeff_rescale_eq,
      PowerSeries.constantCoeff_degExp]
  | succ m =>
    rw [degEulerianDenomUnit_def, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), zero_sub, mul_neg, PowerSeries.coeff_mk,
      ite_eq_right (Nat.succ_ne_zero m), map_sub, PowerSeries.coeff_C,
      ite_eq_right (Nat.succ_ne_zero m), zero_sub, PowerSeries.coeff_rescale,
      PowerSeries.coeff_degExp, Algebra.smul_def, Nat.add_sub_cancel]
    congr 1
    rw [pow_succ']
    ring

/-- Scalar-multiple form $(x - 1) \bullet \mathrm{degEulerianDenomUnit}(\lambda, x)
= C(x) - e_{-\lambda}^1((x - 1) X)$. -/
theorem smul_degEulerianDenomUnit (lam x : R) :
    (x - 1) • degEulerianDenomUnit lam x =
      PowerSeries.C x - PowerSeries.rescale (x - 1) (PowerSeries.degExp (-lam) 1) := by
  rw [PowerSeries.smul_eq_C_mul, C_sub_one_mul_degEulerianDenomUnit]

private lemma inv_factorial_mul_inv_factorial {n i : ℕ} (hi : i ≤ n) :
    algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * algebraMap ℚ R (((n - i).factorial : ℚ)⁻¹) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.choose i : R) := by
  have hch : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← map_mul, ← map_natCast (algebraMap ℚ R) (n.choose i), ← map_mul]
  congr 1; field_simp [hi0, hni0, hn0]; linarith

/-- Exact formal unit-inverse identity over any commutative $\mathbb{Q}$-algebra $R$ and all
$\lambda, x \in R$ (including $x = 1$):
$\mathrm{degenerateEulerianSeries}(\lambda, x) \cdot \mathrm{degEulerianDenomUnit}(\lambda, x)
= 1$. -/
theorem degenerateEulerianSeries_mul_degEulerianDenomUnit (lam x : R) :
    degenerateEulerianSeries lam x * degEulerianDenomUnit lam x = 1 := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_degenerateEulerianSeries, constantCoeff_degEulerianDenomUnit, mul_one,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_one]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_degEulerianDenomUnit, mul_one,
      coeff_degenerateEulerianSeries]
    dsimp only
    have hlow :
        ∑ i ∈ Finset.range (m + 1),
            PowerSeries.coeff i (degenerateEulerianSeries lam x) *
              PowerSeries.coeff (m + 1 - i) (degEulerianDenomUnit lam x) =
          -(algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) *
            ∑ i ∈ Finset.range (m + 1),
              ((m + 1).choose i : R) * (degenerateEulerianPoly R lam i).eval x *
                degenerateDescFactorial (-lam) 1 (m + 1 - i) * (x - 1) ^ (m + 1 - i - 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m + 1 := Finset.mem_range.mp hi
      have hpos : m + 1 - i ≠ 0 := by omega
      rw [coeff_degenerateEulerianSeries, degEulerianDenomUnit_def, map_sub, PowerSeries.coeff_one,
        ite_eq_right hpos, zero_sub, PowerSeries.coeff_mk, ite_eq_right hpos]
      have hfac := inv_factorial_mul_inv_factorial (R := R) (Nat.le_of_lt him)
      linear_combination
        -((degenerateEulerianPoly R lam i).eval x *
          degenerateDescFactorial (-lam) 1 (m + 1 - i) * (x - 1) ^ (m + 1 - i - 1) * hfac)
    rw [hlow, ← eval_degenerateEulerianPoly_eq_sum_choose lam x hn, neg_add_cancel]

/-- Cleared-denominator formal exponential generating identity for degenerate Eulerian polynomials
over any commutative $\mathbb{Q}$-algebra $R$:
$\bigl(\sum_{n = 0}^\infty A_{n, \lambda}(x) \frac{X^n}{n!}\bigr)
\bigl(x - e_{-\lambda}^1((x - 1) X)\bigr) = x - 1$. -/
theorem degenerateEulerianSeries_mul_sub_degExp (lam x : R) :
    degenerateEulerianSeries lam x *
        (PowerSeries.C x - PowerSeries.rescale (x - 1) (PowerSeries.degExp (-lam) 1)) =
      PowerSeries.C (x - 1) := by
  rw [← C_sub_one_mul_degEulerianDenomUnit, ← mul_assoc,
    mul_comm (degenerateEulerianSeries lam x) (PowerSeries.C (x - 1)), mul_assoc,
    degenerateEulerianSeries_mul_degEulerianDenomUnit, mul_one]

/-- Cleared-denominator formal exponential generating identity for classical Eulerian polynomials:
$\bigl(\sum_{n = 0}^\infty A_n(x) \frac{X^n}{n!}\bigr) \bigl(x - e^{(x - 1) X}\bigr) = x - 1$. -/
theorem classicalEulerianSeries_mul_sub_exp (x : R) :
    (PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
          (Polynomial.parametrizedEulerianPoly R n 1).eval x) *
      (PowerSeries.C x - PowerSeries.rescale (x - 1) (PowerSeries.exp R)) =
      PowerSeries.C (x - 1) := by
  simpa [PowerSeries.degExp_zero_left, PowerSeries.rescale_one] using
    degenerateEulerianSeries_mul_sub_degExp (0 : R) x

end GeneratingIdentities

section FieldGeneratingIdentities

/-- Formal fraction exponential generating identity over a characteristic-zero field $K$ for
$x \neq 1$:
$(x - 1) \bigl(x - e_{-\lambda}^1((x - 1) X)\bigr)^{-1}
= \sum_{n = 0}^\infty A_{n, \lambda}(x) \frac{X^n}{n!}$. -/
theorem C_sub_one_mul_inv_sub_degExp {K : Type*} [Field K] [CharZero K] (lam : K) {x : K}
    (hx : x ≠ 1) :
    PowerSeries.C (x - 1) *
        (PowerSeries.C x - PowerSeries.rescale (x - 1) (PowerSeries.degExp (-lam) 1))⁻¹ =
      degenerateEulerianSeries lam x := by
  have hconst : PowerSeries.constantCoeff
      (PowerSeries.C x - PowerSeries.rescale (x - 1) (PowerSeries.degExp (-lam) 1)) ≠ 0 := by
    simp [sub_ne_zero.mpr hx]
  exact ((PowerSeries.eq_mul_inv_iff_mul_eq hconst).mpr
    (degenerateEulerianSeries_mul_sub_degExp lam x)).symm

/-- Formal fraction exponential generating identity for classical Eulerian polynomials over a
characteristic-zero field $K$ for $x \neq 1$:
$(x - 1) \bigl(x - e^{(x - 1) X}\bigr)^{-1} = \sum_{n = 0}^\infty A_n(x) \frac{X^n}{n!}$. -/
theorem C_sub_one_mul_inv_sub_exp {K : Type*} [Field K] [CharZero K] {x : K} (hx : x ≠ 1) :
    PowerSeries.C (x - 1) *
        (PowerSeries.C x - PowerSeries.rescale (x - 1) (PowerSeries.exp K))⁻¹ =
      PowerSeries.mk fun n ↦
        algebraMap ℚ K ((n.factorial : ℚ)⁻¹) *
          (Polynomial.parametrizedEulerianPoly K n 1).eval x := by
  simpa [PowerSeries.degExp_zero_left, PowerSeries.rescale_one] using
    C_sub_one_mul_inv_sub_degExp (0 : K) hx

end FieldGeneratingIdentities

private lemma abs_mul_lt_one_of_lt_inv {a t : ℝ} (ht : |t| < (|a| + 1)⁻¹) : |a * t| < 1 := by
  have hpos : 0 < |a| + 1 := by positivity
  have hmul : (|a| + 1) * |t| < 1 := calc
    (|a| + 1) * |t| < (|a| + 1) * (|a| + 1)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hpos.ne'
  rw [abs_mul]
  nlinarith [abs_nonneg t]

private lemma hasFPowerSeriesOnBall_degenerateExp_mul (μ c : ℝ) :
    HasFPowerSeriesOnBall (fun t : ℝ ↦ Real.degenerateExp μ 1 (c * t))
      (.ofScalars ℝ fun k ↦ c ^ k * degenerateDescFactorial μ 1 k / (k.factorial : ℝ))
      0 (((‖μ * c‖₊ + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  let r0 : ℝ≥0 := (‖μ * c‖₊ + 1)⁻¹
  let p := FormalMultilinearSeries.ofScalars ℝ
    fun k ↦ c ^ k * degenerateDescFactorial μ 1 k / (k.factorial : ℝ)
  have hr0_pos : (0 : ℝ≥0) < r0 := by dsimp only [r0]; positivity
  have hrad : (r0 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_real : (r : ℝ) < (|μ * c| + 1)⁻¹ := by
      simpa [r0, Real.norm_eq_abs] using (mod_cast hr : (r : ℝ) < r0)
    have hlt : |μ * (c * (r : ℝ))| < 1 := by
      rw [← mul_assoc]
      exact abs_mul_lt_one_of_lt_inv (by simpa [abs_of_nonneg r.coe_nonneg] using hr_real)
    have hnorm := (Real.hasSum_degenerateExp (x := 1) hlt).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    refine p.le_radius_of_tendsto (l := 0) (hnorm.congr fun n ↦ ?_)
    dsimp only [p]
    simp only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_div, norm_pow,
      Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_pow]
    ring
  refine ⟨hrad, ENNReal.coe_pos.mpr hr0_pos, fun {y} hy ↦ ?_⟩
  rw [zero_add]
  have hy_lt : |y| < (|μ * c| + 1)⁻¹ := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr0_pos)]
      at hy
    simpa [r0, coe_nnNorm, Real.norm_eq_abs] using hy
  have hlt : |μ * (c * y)| < 1 := by
    rw [← mul_assoc]; exact abs_mul_lt_one_of_lt_inv hy_lt
  exact (Real.hasSum_degenerateExp (x := 1) hlt).congr_fun fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_pow]; ring

/-- Convergent real-analytic exponential generating function for degenerate Eulerian polynomials:
for every $\lambda \in \mathbb{R}$ and $x \neq 1$, there exists $r > 0$ such that for all $|t| < r$,
$x - e_{-\lambda}^1((x - 1) t) \neq 0$ and
$\sum_{n = 0}^\infty A_{n, \lambda}(x) \frac{t^n}{n!}
= \frac{x - 1}{x - e_{-\lambda}^1((x - 1) t)}$. -/
theorem eventually_hasSum_degenerateEulerianPoly (lam : ℝ) {x : ℝ} (hx : x ≠ 1) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      x - Real.degenerateExp (-lam) 1 ((x - 1) * t) ≠ 0 ∧
        HasSum (fun n : ℕ ↦
            (degenerateEulerianPoly ℝ lam n).eval x * (t ^ n / (n.factorial : ℝ)))
          ((x - 1) / (x - Real.degenerateExp (-lam) 1 ((x - 1) * t))) := by
  let g : ℝ → ℝ := fun t ↦ Real.degenerateExp (-lam) 1 ((x - 1) * t)
  have hpg := (hasFPowerSeriesOnBall_degenerateExp_mul (-lam) (x - 1)).hasFPowerSeriesAt
  have hag : AnalyticAt ℝ g 0 := hpg.analyticAt
  have htg : TauCeti.taylorSeries g 0 =
      PowerSeries.rescale (x - 1) (PowerSeries.degExp (-lam) 1) := by
    ext k
    rw [hpg.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      PowerSeries.coeff_rescale, PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast]
    push_cast; ring
  let D : ℝ → ℝ := (fun _ ↦ x) + (fun _ ↦ (-1 : ℝ)) * g
  have hD_eq : ∀ t, D t = x - g t := fun t ↦ by simp [D]; ring
  have haD : AnalyticAt ℝ D 0 := analyticAt_const.add (analyticAt_const.mul hag)
  have hD0 : D 0 ≠ 0 := by
    rw [hD_eq]
    simp [g, sub_ne_zero.mpr hx]
  have htD : TauCeti.taylorSeries D 0 =
      PowerSeries.C x - PowerSeries.rescale (x - 1) (PowerSeries.degExp (-lam) 1) := by
    rw [TauCeti.taylorSeries_add analyticAt_const (analyticAt_const.mul hag),
      TauCeti.taylorSeries_mul analyticAt_const hag, TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_const, htg, map_neg, map_one]
    ring
  let F : ℝ → ℝ := (fun _ ↦ x - 1) * D⁻¹
  have haF : AnalyticAt ℝ F 0 := analyticAt_const.mul (haD.inv hD0)
  have hev : F * D =ᶠ[𝓝 0] (fun _ : ℝ ↦ x - 1) := by
    filter_upwards [haD.continuousAt.eventually_ne hD0] with t ht
    simp only [Pi.mul_apply, Pi.inv_apply, F]
    field_simp [ht]
  have hF_mul : TauCeti.taylorSeries F 0 *
      (PowerSeries.C x - PowerSeries.rescale (x - 1) (PowerSeries.degExp (-lam) 1)) =
      PowerSeries.C (x - 1) := by
    rw [← htD, ← TauCeti.taylorSeries_mul haF haD, TauCeti.taylorSeries_congr hev,
      TauCeti.taylorSeries_const]
  have htF : TauCeti.taylorSeries F 0 = degenerateEulerianSeries lam x := by
    have hconst : PowerSeries.constantCoeff
        (PowerSeries.C x - PowerSeries.rescale (x - 1) (PowerSeries.degExp (-lam) 1)) ≠ 0 := by
      rw [map_sub, PowerSeries.constantCoeff_C, constantCoeff_rescale_eq,
        PowerSeries.constantCoeff_degExp]
      exact sub_ne_zero.mpr hx
    rw [(PowerSeries.eq_mul_inv_iff_mul_eq hconst).mpr hF_mul,
      C_sub_one_mul_inv_sub_degExp lam hx]
  obtain ⟨p, r_p, hp⟩ := haF
  have hnhds : Metric.eball (0 : ℝ) r_p ∩ {t : ℝ | D t ≠ 0} ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos) (haD.continuousAt.eventually_ne hD0)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨r, hr, fun t ht ↦ ?_⟩
  obtain ⟨ht_eb, ht_ne⟩ := hball (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  refine ⟨by rwa [← hD_eq], ?_⟩
  have hs := hp.hasSum ht_eb
  rw [zero_add] at hs
  have hFt : F t = (x - 1) / (x - g t) := by
    simp only [F, Pi.mul_apply, Pi.inv_apply, hD_eq, div_eq_mul_inv]
  rw [← hFt]
  refine hs.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← hp.hasFPowerSeriesAt.coeff_taylorSeries,
    htF, coeff_degenerateEulerianSeries, eq_ratCast]
  push_cast; ring

/-- `tsum` form of the real-analytic exponential generating function for degenerate Eulerian
polynomials away from $x = 1$. -/
theorem eventually_tsum_degenerateEulerianPoly (lam : ℝ) {x : ℝ} (hx : x ≠ 1) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      x - Real.degenerateExp (-lam) 1 ((x - 1) * t) ≠ 0 ∧
        (∑' n : ℕ,
            (degenerateEulerianPoly ℝ lam n).eval x * (t ^ n / (n.factorial : ℝ))) =
          (x - 1) / (x - Real.degenerateExp (-lam) 1 ((x - 1) * t)) := by
  obtain ⟨r, hr, h⟩ := eventually_hasSum_degenerateEulerianPoly lam hx
  exact ⟨r, hr, fun t ht ↦ ⟨(h t ht).1, (h t ht).2.tsum_eq⟩⟩

/-- Convergent real-analytic exponential generating function for classical Eulerian polynomials:
for every $x \neq 1$, there exists $r > 0$ such that for all $|t| < r$, $x - e^{(x - 1) t} \neq 0$
and $\sum_{n = 0}^\infty A_n(x) \frac{t^n}{n!} = \frac{x - 1}{x - e^{(x - 1) t}}$. -/
theorem eventually_hasSum_parametrizedEulerianPoly_one {x : ℝ} (hx : x ≠ 1) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      x - Real.exp ((x - 1) * t) ≠ 0 ∧
        HasSum (fun n : ℕ ↦
            (Polynomial.parametrizedEulerianPoly ℝ n 1).eval x * (t ^ n / (n.factorial : ℝ)))
          ((x - 1) / (x - Real.exp ((x - 1) * t))) := by
  simpa using eventually_hasSum_degenerateEulerianPoly 0 hx

/-- `tsum` form of the classical Eulerian exponential generating function away from $x = 1$. -/
theorem eventually_tsum_parametrizedEulerianPoly_one {x : ℝ} (hx : x ≠ 1) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      x - Real.exp ((x - 1) * t) ≠ 0 ∧
        (∑' n : ℕ,
            (Polynomial.parametrizedEulerianPoly ℝ n 1).eval x * (t ^ n / (n.factorial : ℝ))) =
          (x - 1) / (x - Real.exp ((x - 1) * t)) := by
  simpa using eventually_tsum_degenerateEulerianPoly 0 hx

/-! ### Third degenerate Bernoulli number and evaluation of $A_{n, \lambda}(-1)$ -/

/-- Third Carlitz degenerate Bernoulli number:
$\beta_3(\lambda) = -\frac{1}{4} \lambda + \frac{1}{4} \lambda^3$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem degenerateBernoulliNum_three {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    Bernoulli.degenerateBernoulliNum lam 3 =
      algebraMap ℚ R (-1 / 4) * lam + algebraMap ℚ R (1 / 4) * lam ^ 3 := by
  rw [Bernoulli.degenerateBernoulliNum_def, Bernoulli.degenerateBernoulli_eq_sub_sum,
    degenerateDescFactorial_zero_arg_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, zero_sub]
  rw [show (3 + 1 - 0 : ℕ) = 4 by rfl, show (3 + 1 - 1 : ℕ) = 3 by rfl,
    show (3 + 1 - 2 : ℕ) = 2 by rfl]
  rw [show (4 : ℕ) = 3 + 1 by rfl, degenerateDescFactorial_succ,
    show (3 : ℕ) = 2 + 1 by rfl, degenerateDescFactorial_succ, degenerateDescFactorial_two,
    Bernoulli.degenerateBernoulli_zero, Bernoulli.degenerateBernoulli_one, zero_add,
    ← Bernoulli.degenerateBernoulliNum_def, Bernoulli.degenerateBernoulliNum_two]
  have hc0 : (((3 + 1).choose 0 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) + 1) = 1 / 4 := by
    norm_num [Nat.choose]
  have hc1 : (((3 + 1).choose 1 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) + 1) = 1 := by norm_num [Nat.choose]
  have hc2 : (((3 + 1).choose 2 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) + 1) = 3 / 2 := by
    norm_num [Nat.choose]
  rw [hc0, hc1, hc2, map_one, one_mul, mul_one]
  have h12 : algebraMap ℚ R (1 / 2) = 2 * algebraMap ℚ R (1 / 4) := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; congr 1; norm_num
  have h32_16 : algebraMap ℚ R (3 / 2) * (algebraMap ℚ R (1 / 6) * (1 - lam ^ 2)) =
      algebraMap ℚ R (1 / 4) * (1 - lam ^ 2) := by
    rw [← mul_assoc, ← map_mul]; congr 2; norm_num
  have hneg : algebraMap ℚ R (-1 / 4) = -algebraMap ℚ R (1 / 4) := by
    rw [← map_neg]; congr 1; norm_num
  rw [h12, hneg]
  have hrw : algebraMap ℚ R (3 / 2) * (1 - lam) *
      (algebraMap ℚ R (1 / 6) * (1 - lam ^ 2)) =
      (1 - lam) * (algebraMap ℚ R (3 / 2) * (algebraMap ℚ R (1 / 6) * (1 - lam ^ 2))) := by ring
  rw [hrw, h32_16]
  push_cast
  ring

section EvalNegOne

/-- At $n = 0$, $A_{0, \lambda}(-1) = 1$ over any commutative ring $R$. -/
@[grind =]
theorem eval_neg_one_degenerateEulerianPoly_zero {R : Type*} [CommRing R] (lam : R) :
    (degenerateEulerianPoly R lam 0).eval (-1) = 1 := by
  simp

private lemma rescale_two_degExp_sq {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    PowerSeries.rescale (2 : R) (PowerSeries.degExp lam 1) ^ 2 =
      PowerSeries.rescale (4 : R) (PowerSeries.degExp (algebraMap ℚ R (1 / 2) * lam) 1) := by
  set μ : R := algebraMap ℚ R (1 / 2) * lam
  have hsq : PowerSeries.rescale (2 : R) (PowerSeries.degExp lam 1) ^ 2 =
      PowerSeries.rescale (2 : R) (PowerSeries.degExp lam 2) := by
    rw [sq, ← map_mul, ← PowerSeries.degExp_add, one_add_one_eq_two]
  rw [hsq]
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_degExp,
    PowerSeries.coeff_degExp, Algebra.smul_def, Algebra.smul_def]
  have h2μ : (2 : R) * μ = lam := by
    dsimp only [μ]
    rw [← mul_assoc, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    have hq : (2 : ℚ) * (1 / 2) = 1 := by norm_num
    rw [hq, map_one, one_mul]
  have hscale := pow_mul_degenerateDescFactorial (2 : R) μ 1 n
  rw [h2μ, mul_one] at hscale
  have h4 : (4 : R) ^ n = (2 : R) ^ n * (2 : R) ^ n := by
    rw [← mul_pow]; norm_num
  rw [h4, ← hscale]
  ring

private lemma X_mul_degenerateEulerianSeries_neg_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) :
    PowerSeries.X * degenerateEulerianSeries lam (-1) =
      (2 : R⟦X⟧) * PowerSeries.X +
        PowerSeries.rescale (4 : R)
          (PowerSeries.degenerateBernoulliNumberSeries (algebraMap ℚ R (1 / 2) * lam)) -
        PowerSeries.rescale (2 : R) (PowerSeries.degenerateBernoulliNumberSeries lam) := by
  set μ : R := algebraMap ℚ R (1 / 2) * lam
  set E : R⟦X⟧ := PowerSeries.rescale (2 : R) (PowerSeries.degExp lam 1)
  set Einv : R⟦X⟧ := PowerSeries.rescale (2 : R) (PowerSeries.degExp lam (-1))
  set B1 : R⟦X⟧ := PowerSeries.rescale (2 : R) (PowerSeries.degenerateBernoulliNumberSeries lam)
  set B2 : R⟦X⟧ := PowerSeries.rescale (4 : R) (PowerSeries.degenerateBernoulliNumberSeries μ)
  set S1 : R⟦X⟧ := PowerSeries.rescale (2 : R) (PowerSeries.degExpShift lam)
  set S2 : R⟦X⟧ := PowerSeries.rescale (4 : R) (PowerSeries.degExpShift μ)
  have hEEinv : E * Einv = 1 := by rw [← map_mul, PowerSeries.degExp_mul_neg, map_one]
  have hB1S1 : B1 * S1 = 1 := by
    rw [← map_mul, PowerSeries.degenerateBernoulliNumberSeries_mul_degExpShift, map_one]
  have hB2S2 : B2 * S2 = 1 := by
    rw [← map_mul, PowerSeries.degenerateBernoulliNumberSeries_mul_degExpShift, map_one]
  have hE_sub : E - 1 = (2 : R⟦X⟧) * PowerSeries.X * S1 := by
    have h := congrArg (PowerSeries.rescale (2 : R)) (PowerSeries.X_mul_degExpShift lam)
    rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, map_ofNat] at h
    exact h.symm
  have hE2_sub : E ^ 2 - 1 = (4 : R⟦X⟧) * PowerSeries.X * S2 := by
    have h := congrArg (PowerSeries.rescale (4 : R)) (PowerSeries.X_mul_degExpShift μ)
    rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, map_ofNat] at h
    rw [rescale_two_degExp_sq]
    exact h.symm
  have hgen := degenerateEulerianSeries_mul_sub_degExp lam (-1 : R)
  have hresc : PowerSeries.rescale ((-1 : R) - 1) (PowerSeries.degExp (-lam) 1) = Einv := by
    have hr := rescale_one_sub_degExp_neg_one lam (-1 : R)
    rw [show (1 : R) - (-1) = 2 by ring] at hr
    exact hr.symm
  rw [hresc] at hgen
  have hA_E1 : degenerateEulerianSeries lam (-1) * (E + 1) = (2 : R⟦X⟧) * E := by
    have hm := congrArg (· * (-E)) hgen
    have hsimp1 : (PowerSeries.C (-1 : R) - Einv) * (-E) = E + E * Einv := by
      simp only [map_neg, map_one]; ring
    have hsimp2 : PowerSeries.C (-1 - 1 : R) * (-E) = (2 : R⟦X⟧) * E := by
      rw [show (-1 - 1 : R) = -2 by ring, map_neg, map_ofNat]; ring
    rw [mul_assoc, hsimp1, hEEinv, hsimp2] at hm
    exact hm
  have hlhs : (PowerSeries.X * degenerateEulerianSeries lam (-1)) * (E ^ 2 - 1) =
      (2 : R⟦X⟧) * PowerSeries.X * E * (E - 1) := by
    calc
      (PowerSeries.X * degenerateEulerianSeries lam (-1)) * (E ^ 2 - 1)
        = PowerSeries.X * (degenerateEulerianSeries lam (-1) * (E + 1)) *
            (E - 1) := by ring
      _ = (2 : R⟦X⟧) * PowerSeries.X * E * (E - 1) := by rw [hA_E1]; ring
  have hB2_mul : B2 * (E ^ 2 - 1) = (4 : R⟦X⟧) * PowerSeries.X := by
    rw [hE2_sub, show B2 * ((4 : R⟦X⟧) * PowerSeries.X * S2) =
      (4 : R⟦X⟧) * PowerSeries.X * (B2 * S2) by ring, hB2S2, mul_one]
  have hB1_mul : B1 * (E ^ 2 - 1) = (2 : R⟦X⟧) * PowerSeries.X * (E + 1) := by
    have hB1E : B1 * (E - 1) = (2 : R⟦X⟧) * PowerSeries.X := by
      rw [hE_sub, show B1 * ((2 : R⟦X⟧) * PowerSeries.X * S1) =
        (2 : R⟦X⟧) * PowerSeries.X * (B1 * S1) by ring, hB1S1, mul_one]
    rw [show B1 * (E ^ 2 - 1) = (B1 * (E - 1)) * (E + 1) by ring, hB1E]
  have hrhs : ((2 : R⟦X⟧) * PowerSeries.X + B2 - B1) * (E ^ 2 - 1) =
      (2 : R⟦X⟧) * PowerSeries.X * E * (E - 1) := by
    rw [sub_mul, add_mul, hB2_mul, hB1_mul]; ring
  have heq : (PowerSeries.X * degenerateEulerianSeries lam (-1)) * (E ^ 2 - 1) =
      ((2 : R⟦X⟧) * PowerSeries.X + B2 - B1) * (E ^ 2 - 1) := hlhs.trans hrhs.symm
  rw [hE2_sub] at heq
  have hcancelS2 := congrArg (· * B2) heq
  have hS2B2 : S2 * B2 = 1 := by rw [mul_comm, hB2S2]
  have hrew : ∀ P : R⟦X⟧, P * ((4 : R⟦X⟧) * PowerSeries.X * S2) * B2 =
      (4 : R⟦X⟧) * (PowerSeries.X * P) * (S2 * B2) := fun P ↦ by ring
  rw [hrew, hrew, hS2B2, mul_one, mul_one] at hcancelS2
  have hquarter : PowerSeries.C (algebraMap ℚ R (1 / 4)) * (4 : R⟦X⟧) = 1 := by
    have h4 : (4 : R⟦X⟧) = PowerSeries.C (algebraMap ℚ R 4) := by rw [map_ofNat, map_ofNat]
    rw [h4, ← map_mul, ← map_mul]
    have hq : (1 / 4 : ℚ) * 4 = 1 := by norm_num
    rw [hq, map_one, map_one]
  have hcancel4 := congrArg (PowerSeries.C (algebraMap ℚ R (1 / 4)) * ·) hcancelS2
  rw [← mul_assoc (PowerSeries.C _), hquarter, one_mul, ← mul_assoc (PowerSeries.C _), hquarter,
    one_mul] at hcancel4
  exact PowerSeries.X_mul_inj.mp hcancel4

/-- Expression of $A_{n, \lambda}(-1)$ in terms of Carlitz degenerate Bernoulli numbers over any
commutative $\mathbb{Q}$-algebra $R$: for every $n \ge 1$ and $\lambda \in R$,
$A_{n, \lambda}(-1) = 2^{n + 1} (n + 1)^{-1}
\bigl(2^{n + 1} \beta_{n + 1}(\lambda / 2) - \beta_{n + 1}(\lambda)\bigr)$. -/
theorem eval_neg_one_degenerateEulerianPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    (degenerateEulerianPoly R lam n).eval (-1) =
      (2 : R) ^ (n + 1) * algebraMap ℚ R ((n + 1 : ℚ)⁻¹) *
        ((2 : R) ^ (n + 1) *
            Bernoulli.degenerateBernoulliNum (algebraMap ℚ R (1 / 2) * lam) (n + 1) -
          Bernoulli.degenerateBernoulliNum lam (n + 1)) := by
  have hc := congrArg (PowerSeries.coeff (n + 1)) (X_mul_degenerateEulerianSeries_neg_one lam)
  have h2X : PowerSeries.coeff (n + 1) ((2 : R⟦X⟧) * PowerSeries.X) = 0 := by
    rw [show (2 : R⟦X⟧) = PowerSeries.C (2 : R) by rw [map_ofNat], PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero]
  rw [PowerSeries.coeff_succ_X_mul, coeff_degenerateEulerianSeries, map_sub, map_add,
    h2X, zero_add, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    ← PowerSeries.degenerateBernoulliSeries_zero_right,
    ← PowerSeries.degenerateBernoulliSeries_zero_right,
    PowerSeries.coeff_degenerateBernoulliSeries, PowerSeries.coeff_degenerateBernoulliSeries,
    ← Bernoulli.degenerateBernoulliNum_def, ← Bernoulli.degenerateBernoulliNum_def] at hc
  have hmul := congrArg (algebraMap ℚ R (n.factorial : ℚ) * ·) hc
  have hfacL : algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  have hfacR : algebraMap ℚ R (n.factorial : ℚ) *
      algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) = algebraMap ℚ R ((n + 1 : ℚ)⁻¹) := by
    rw [← map_mul]; congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hn0, hn1]
  have h4 : (4 : R) ^ (n + 1) = (2 : R) ^ (n + 1) * (2 : R) ^ (n + 1) := by
    rw [← mul_pow]; norm_num
  rw [← mul_assoc, hfacL, one_mul, mul_sub] at hmul
  rw [hmul, h4]
  linear_combination
    ((2 : R) ^ (n + 1) * (2 : R) ^ (n + 1) *
      Bernoulli.degenerateBernoulliNum (algebraMap ℚ R (1 / 2) * lam) (n + 1) -
      (2 : R) ^ (n + 1) * Bernoulli.degenerateBernoulliNum lam (n + 1)) * hfacR

/-- Field-division form of $A_{n, \lambda}(-1)$ over a characteristic-zero field $K$: for every
$n \ge 1$ and $\lambda \in K$,
$A_{n, \lambda}(-1) = 2^{n + 1}
\frac{2^{n + 1} \beta_{n + 1}(\lambda / 2) - \beta_{n + 1}(\lambda)}{n + 1}$. -/
theorem eval_neg_one_degenerateEulerianPoly_field {K : Type*} [Field K] [CharZero K]
    (lam : K) {n : ℕ} (hn : 1 ≤ n) :
    (degenerateEulerianPoly K lam n).eval (-1) =
      2 ^ (n + 1) *
        ((2 ^ (n + 1) * Bernoulli.degenerateBernoulliNum (lam / 2) (n + 1) -
            Bernoulli.degenerateBernoulliNum lam (n + 1)) / (n + 1 : K)) := by
  rw [eval_neg_one_degenerateEulerianPoly lam hn]
  have hhalf : algebraMap ℚ K (1 / 2) * lam = lam / 2 := by rw [eq_ratCast]; push_cast; ring
  have hinv : algebraMap ℚ K ((n + 1 : ℚ)⁻¹) = (n + 1 : K)⁻¹ := by rw [eq_ratCast]; push_cast; rfl
  rw [hhalf, hinv, div_eq_mul_inv]; ring

/-- Alternating row-sum identity for degenerate Eulerian numbers over any commutative
$\mathbb{Q}$-algebra $R$: for every $n \ge 1$ and $\lambda \in R$,
$\sum_{k = 0}^n A_\lambda(n, k) (-1)^k = 2^{n + 1} (n + 1)^{-1}
\bigl(2^{n + 1} \beta_{n + 1}(\lambda / 2) - \beta_{n + 1}(\lambda)\bigr)$. -/
theorem sum_degenerateEulerian_mul_neg_one_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), degenerateEulerian lam n k * (-1 : R) ^ k =
      (2 : R) ^ (n + 1) * algebraMap ℚ R ((n + 1 : ℚ)⁻¹) *
        ((2 : R) ^ (n + 1) *
            Bernoulli.degenerateBernoulliNum (algebraMap ℚ R (1 / 2) * lam) (n + 1) -
          Bernoulli.degenerateBernoulliNum lam (n + 1)) := by
  rw [← eval_degenerateEulerianPoly_eq_sum,
    eval_neg_one_degenerateEulerianPoly lam hn]

/-- Field-division form of the alternating row sum $\sum_{k = 0}^n A_\lambda(n, k) (-1)^k$ over a
characteristic-zero field $K$ for $n \ge 1$. -/
theorem sum_degenerateEulerian_mul_neg_one_pow_field {K : Type*} [Field K] [CharZero K]
    (lam : K) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), degenerateEulerian lam n k * (-1 : K) ^ k =
      2 ^ (n + 1) *
        ((2 ^ (n + 1) * Bernoulli.degenerateBernoulliNum (lam / 2) (n + 1) -
            Bernoulli.degenerateBernoulliNum lam (n + 1)) / (n + 1 : K)) := by
  rw [← eval_degenerateEulerianPoly_eq_sum,
    eval_neg_one_degenerateEulerianPoly_field lam hn]

/-- Sharpness of the hypothesis $1 \le n$ in `eval_neg_one_degenerateEulerianPoly_field`:
at $n = 0$ over any characteristic-zero field $K$, the Bernoulli expression evaluates to $-1$,
whereas $A_{0, \lambda}(-1) = 1 \neq -1$. -/
theorem eval_neg_one_degenerateEulerianPoly_zero_ne_bernoulli_formula {K : Type*} [Field K]
    [CharZero K] (lam : K) :
    (degenerateEulerianPoly K lam 0).eval (-1) ≠
      2 ^ (0 + 1) *
        ((2 ^ (0 + 1) * Bernoulli.degenerateBernoulliNum (lam / 2) (0 + 1) -
            Bernoulli.degenerateBernoulliNum lam (0 + 1)) / (0 + 1 : K)) := by
  rw [eval_neg_one_degenerateEulerianPoly_zero, Bernoulli.degenerateBernoulliNum_one,
    Bernoulli.degenerateBernoulliNum_one]
  have hrhs :
      (2 : K) ^ (0 + 1) *
        (((2 : K) ^ (0 + 1) * (algebraMap ℚ K (1 / 2) * (lam / 2 - 1)) -
            algebraMap ℚ K (1 / 2) * (lam - 1)) / (0 + 1 : K)) = -1 := by
    rw [eq_ratCast]; push_cast; ring
  rw [hrhs]; norm_num

end EvalNegOne

end Papers.arxiv_2412_03119
