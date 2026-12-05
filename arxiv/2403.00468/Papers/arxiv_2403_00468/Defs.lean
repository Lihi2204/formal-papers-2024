module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rongrong Xu, Yuankui Ma, Taekyun Kim, Dae San Kim, and Salah Boulaaras,
"Probabilistic Central Bell Polynomials", arXiv:2403.00468 (v1),
https://arxiv.org/abs/2403.00468. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.LahBell
public import Mathlib.Probability.Moments.Basic
public import Mathlib.RingTheory.Binomial

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Central Factorials, Probabilistic Stirling Numbers, and Probabilistic Central Bell Definitions

This module defines the algebraic and formal generating-series objects of
Rongrong Xu, Yuankui Ma, Taekyun Kim, Dae San Kim, and Salah Boulaaras,
*Probabilistic Central Bell Polynomials* (`arXiv:2403.00468v1`,
`main.tex`, Section 1 and the core definitions of Section 2):

- Central factorials $x^{[n]}$, their binomial-factorial expression, central-factorial power
  expansion $x^n = \sum_{k=0}^n T(n, k) x^{[k]}$, and falling-factorial Stirling power expansion
  $x^n = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} (x)_k$.
- Classical central Bell polynomials $B_n^{(c)}(x)$ and numbers $B_n^{(c)}$ together with their
  formal exponential generating function.
- Formal moment generating series $\mathcal{M}_{Y, \mu}(X)$ of a real random variable $Y$ under a
  measure $\mu$, partial sums $S_k = \sum_{j < k} Y_j$, probabilistic Stirling numbers of the
  second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}_Y$, and probabilistic Bell polynomials $\phi_n^Y(x)$,
  together with their incomplete-Bell bridge, formal exponential generating series, and
  unit-constant specializations.
- Probabilistic central factorial numbers of the second kind $T^Y(n, k)$, probabilistic central
  Bell polynomials $B_n^{(c, Y)}(x)$ (both function and polynomial `ℝ[X]` carriers) and numbers
  $B_n^{(c, Y)}$, and probabilistic central Fubini polynomials $F_n^{(c, Y)}(x)$ and numbers
  $F_n^{(c, Y)}$, together with their boundary/diagonal evaluations and unit-constant
  specializations.

## Main declarations

- `Papers.arxiv_2403_00468.centralFactorial`,
  `Papers.arxiv_2403_00468.centralFactorial_eq_mul_choose_mul_factorial`,
  `Papers.arxiv_2403_00468.pow_eq_sum_centralFactorialSecond_mul_centralFactorial`,
  `Papers.arxiv_2403_00468.pow_eq_sum_stirlingSecond_descPochhammer`
- `Papers.arxiv_2403_00468.centralBellPoly`, `Papers.arxiv_2403_00468.centralBellNumber`,
  `Papers.arxiv_2403_00468.subst_exp_centralBellPoly`
- `Papers.arxiv_2403_00468.mgfSeries`, `Papers.arxiv_2403_00468.partialSum`,
  `Papers.arxiv_2403_00468.probStirlingSecond`, `Papers.arxiv_2403_00468.probBellPoly`,
  `Papers.arxiv_2403_00468.probStirlingSecond_const_one`,
  `Papers.arxiv_2403_00468.probBellPoly_const_one`
- `Papers.arxiv_2403_00468.probCentralFactorialSecond`,
  `Papers.arxiv_2403_00468.probCentralBellPoly`,
  `Papers.arxiv_2403_00468.probCentralBellPolynomial`,
  `Papers.arxiv_2403_00468.probCentralBellNumber`,
  `Papers.arxiv_2403_00468.probCentralFubiniPoly`,
  `Papers.arxiv_2403_00468.probCentralFubiniNumber`

## Source correspondence

Source file: `main.tex` (`arXiv:2403.00468v1`):

- Equations `(1)`, `(3)`--`(6)`, `(8)` (`main.tex:84-118`): `centralFactorial`,
  `centralFactorial_eq_mul_choose_mul_factorial`,
  `pow_eq_sum_centralFactorialSecond_mul_centralFactorial`, `centralBellPoly`,
  `centralBellNumber`, `subst_exp_centralBellPoly`, `pow_eq_sum_stirlingSecond_descPochhammer`.
- Equations `(16)`--`(18)` and lines `172`, `177` (`main.tex:161-177`): `mgfSeries`, `partialSum`,
  `probStirlingSecond`, `probBellPoly`, `subst_exp_probBellPoly`, `probStirlingSecond_const_one`,
  `probBellPoly_const_one`.
- Equation `(19)` and line `189` (`main.tex:187-189`): `probCentralFactorialSecond`,
  `inv_factorial_smul_centralDiff_mgfSeries_pow`, `probCentralFactorialSecond_const_one`.
- Equation `(22)` and line `207` (`main.tex:205-207`): `probCentralBellPoly`,
  `probCentralBellPolynomial`, `probCentralBellNumber`, `probCentralBellPoly_const_one`,
  `probCentralBellNumber_const_one`.
- Equation `(28)` and line `260` (`main.tex:258-260`): `probCentralFubiniPoly`,
  `probCentralFubiniNumber`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_00468

open Finset MeasureTheory ProbabilityTheory
open scoped Polynomial PowerSeries

/-! ### Section 1: Central factorials, central Bell polynomials, and Stirling recalls -/

section DescPochhammerHelper

private lemma smeval_descPochhammer_eq_prod {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    (descPochhammer ℤ m).smeval a = ∏ j ∈ range m, (a - (j : R)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, prod_range_succ]
    simp

end DescPochhammerHelper

section CentralFactorial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The central factorial $x^{[n]}$ over a commutative $\mathbb{Q}$-algebra $R$, defined by
$x^{[0]} = 1$ and $x^{[n]} = x \prod_{j=1}^{n-1} \left(x + \frac{n}{2} - j\right)$ for $n \ge 1$. -/
def centralFactorial (x : R) : ℕ → R
  | 0 => 1
  | n + 1 =>
      x * ∏ j ∈ Finset.range n,
        (x + algebraMap ℚ R (((n + 1 : ℕ) : ℚ) / 2) - ((j + 1 : ℕ) : R))

/-- Definitional unfolding of `centralFactorial`. -/
theorem centralFactorial_def (x : R) (n : ℕ) :
    centralFactorial x n =
      match n with
      | 0 => 1
      | m + 1 =>
          x * ∏ j ∈ Finset.range m,
            (x + algebraMap ℚ R (((m + 1 : ℕ) : ℚ) / 2) - ((j + 1 : ℕ) : R)) := by
  cases n <;> rfl

@[simp, grind =]
theorem centralFactorial_zero (x : R) : centralFactorial x 0 = 1 := by rfl

@[simp, grind =]
theorem centralFactorial_one (x : R) : centralFactorial x 1 = x := by
  simp [centralFactorial_def]

/-- Successor formula for `centralFactorial`. -/
theorem centralFactorial_succ (x : R) (n : ℕ) :
    centralFactorial x (n + 1) =
      x * ∏ j ∈ Finset.range n,
        (x + algebraMap ℚ R (((n + 1 : ℕ) : ℚ) / 2) - ((j + 1 : ℕ) : R)) := by rfl

/-- Quadratic evaluation $x^{[2]} = x^2$. -/
theorem centralFactorial_two (x : R) : centralFactorial x 2 = x ^ 2 := by
  rw [centralFactorial_succ x 1, prod_range_one]
  have hq : algebraMap ℚ R (((1 + 1 : ℕ) : ℚ) / 2) = 1 := by norm_num
  rw [hq]
  ring

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `centralFactorial`. -/
theorem map_centralFactorial {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (x : R)
    (n : ℕ) :
    f (centralFactorial x n) = centralFactorial (f x) n := by
  cases n with
  | zero => simp
  | succ n => simp [centralFactorial_succ, RingHom.map_rat_algebraMap]

/-- Two-step shift recurrence $x^{[n + 2]} = \left(x^2 - \frac{n^2}{4}\right) x^{[n]}$ for all
$n \in \mathbb{N}$. -/
theorem centralFactorial_add_two (x : R) (n : ℕ) :
    centralFactorial x (n + 2) =
      (x ^ 2 - algebraMap ℚ R (((n : ℚ) / 2) ^ 2)) * centralFactorial x n := by
  cases n with
  | zero =>
    rw [centralFactorial_two, centralFactorial_zero]
    norm_num
  | succ m =>
    rw [centralFactorial_succ x (m + 2), centralFactorial_succ x m,
      prod_range_succ' _ (m + 1), prod_range_succ]
    have hfirst : x + algebraMap ℚ R (((m + 2 + 1 : ℕ) : ℚ) / 2) - ((0 + 1 : ℕ) : R) =
        x + algebraMap ℚ R (((m + 1 : ℕ) : ℚ) / 2) := by
      have h1 : ((0 + 1 : ℕ) : R) = algebraMap ℚ R 1 := by simp
      rw [h1, sub_eq_add_neg, add_assoc, ← map_neg, ← map_add]
      congr 2
      push_cast
      ring
    have hlast : x + algebraMap ℚ R (((m + 2 + 1 : ℕ) : ℚ) / 2) - ((m + 1 + 1 : ℕ) : R) =
        x - algebraMap ℚ R (((m + 1 : ℕ) : ℚ) / 2) := by
      rw [← map_natCast (algebraMap ℚ R) (m + 1 + 1), sub_eq_add_neg, add_assoc, ← map_neg,
        ← map_add, sub_eq_add_neg, ← map_neg]
      congr 2
      push_cast
      ring
    have hmid : ∏ k ∈ range m,
          (x + algebraMap ℚ R (((m + 2 + 1 : ℕ) : ℚ) / 2) - ((k + 1 + 1 : ℕ) : R)) =
        ∏ k ∈ range m,
          (x + algebraMap ℚ R (((m + 1 : ℕ) : ℚ) / 2) - ((k + 1 : ℕ) : R)) := by
      refine prod_congr rfl fun k _ ↦ ?_
      rw [← map_natCast (algebraMap ℚ R) (k + 1 + 1), ← map_natCast (algebraMap ℚ R) (k + 1)]
      simp only [sub_eq_add_neg, add_assoc, ← map_neg, ← map_add]
      congr 2
      push_cast
      ring
    rw [hfirst, hlast, hmid, map_pow]
    ring

/-- Binomial-factorial representation of central factorials over any commutative binomial
$\mathbb{Q}$-algebra: for every $n \ge 1$,
$x^{[n]} = x \binom{x + \frac{n}{2} - 1}{n - 1} (n - 1)!$. -/
theorem centralFactorial_eq_mul_choose_mul_factorial [BinomialRing R] (x : R) {n : ℕ}
    (hn : 1 ≤ n) :
    centralFactorial x n =
      x * Ring.choose (x + algebraMap ℚ R ((n : ℚ) / 2) - 1) (n - 1) *
        ((n - 1).factorial : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, centralFactorial_succ]
  have hchoose := Ring.descPochhammer_eq_factorial_smul_choose
    (x + algebraMap ℚ R (((m + 1 : ℕ) : ℚ) / 2) - 1) m
  rw [nsmul_eq_mul, smeval_descPochhammer_eq_prod] at hchoose
  have hprod : ∏ j ∈ range m,
        (x + algebraMap ℚ R (((m + 1 : ℕ) : ℚ) / 2) - ((j + 1 : ℕ) : R)) =
      ∏ j ∈ range m, (x + algebraMap ℚ R (((m + 1 : ℕ) : ℚ) / 2) - 1 - (j : R)) := by
    refine prod_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [hprod, hchoose]
  ring

private lemma centralFactorialSecond_add_two_one (n : ℕ) :
    centralFactorialSecond (n + 2) 1 = (1 / 4 : ℚ) * centralFactorialSecond n 1 := by
  simp only [centralFactorialSecond_def, sum_range_succ, range_zero, sum_empty, zero_add,
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Nat.choose_zero_right, Nat.choose_self]
  norm_num
  rw [pow_add, pow_add]
  ring

private lemma derivative_rescale_exp (a : ℚ) :
    PowerSeries.derivative (R := ℚ) (PowerSeries.rescale a (PowerSeries.exp ℚ)) =
      PowerSeries.C a * PowerSeries.rescale a (PowerSeries.exp ℚ) := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_C_mul, eq_ratCast, Rat.cast_eq_id, id_eq]
  rw [Nat.factorial_succ]
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hn1]
  ring

private lemma derivative_C_mul_rat (a : ℚ) (f : ℚ⟦X⟧) :
    PowerSeries.derivative (R := ℚ) (PowerSeries.C a * f) =
      PowerSeries.C a * PowerSeries.derivative (R := ℚ) f := by
  rw [← PowerSeries.smul_eq_C_mul, Derivation.map_smul, PowerSeries.smul_eq_C_mul]

private lemma centralFactorialSecond_add_two_add_two (n k : ℕ) :
    centralFactorialSecond (n + 2) (k + 2) =
      centralFactorialSecond n k +
        (((k + 2 : ℕ) : ℚ) / 2) ^ 2 * centralFactorialSecond n (k + 2) := by
  let s : ℚ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) -
    PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)
  let c : ℚ⟦X⟧ := PowerSeries.C (1 / 2 : ℚ) *
    (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) +
      PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ))
  have hds : PowerSeries.derivative (R := ℚ) s = c := by
    dsimp [s, c]
    rw [map_sub, derivative_rescale_exp, derivative_rescale_exp]
    ext m
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul]
    ring
  have hdc : PowerSeries.derivative (R := ℚ) c = PowerSeries.C (1 / 4 : ℚ) * s := by
    dsimp [s, c]
    rw [derivative_C_mul_rat, map_add, derivative_rescale_exp, derivative_rescale_exp]
    ext m
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul]
    ring
  have hc_sq : c ^ 2 = 1 + PowerSeries.C (1 / 4 : ℚ) * s ^ 2 := by
    have hprod : PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) *
        PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ) = 1 := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add]
      norm_num
    let epos := PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)
    let eneg := PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)
    change (PowerSeries.C (1 / 2 : ℚ) * (epos + eneg)) ^ 2 =
      1 + PowerSeries.C (1 / 4 : ℚ) * (epos - eneg) ^ 2
    have halg : (PowerSeries.C (1 / 2 : ℚ) * (epos + eneg)) ^ 2 =
        PowerSeries.C (1 / 2 : ℚ) ^ 2 * (PowerSeries.C 4 * (epos * eneg) + (epos - eneg) ^ 2) := by
      rw [map_ofNat]
      ring
    rw [halg, hprod, mul_one, mul_add, ← map_pow, ← map_mul]
    norm_num
  have hd1 : PowerSeries.derivative (R := ℚ) (s ^ (k + 2)) =
      PowerSeries.C ((k + 2 : ℕ) : ℚ) * s ^ (k + 1) * c := by
    rw [PowerSeries.derivative_pow, show k + 2 - 1 = k + 1 by omega, hds, ← map_natCast
      (PowerSeries.C (R := ℚ))]
  have hd2 : PowerSeries.derivative (R := ℚ) (PowerSeries.derivative (R := ℚ) (s ^ (k + 2))) =
      PowerSeries.C (((k + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)) * s ^ k *
        (1 + PowerSeries.C (1 / 4 : ℚ) * s ^ 2) +
        PowerSeries.C ((k + 2 : ℕ) : ℚ) * s ^ (k + 1) * (PowerSeries.C (1 / 4 : ℚ) * s) := by
    rw [hd1, mul_assoc, derivative_C_mul_rat, Derivation.leibniz,
      PowerSeries.derivative_pow, Nat.add_sub_cancel, hds, hdc, smul_eq_mul, smul_eq_mul]
    calc
      PowerSeries.C ((k + 2 : ℕ) : ℚ) *
          (s ^ (k + 1) * (PowerSeries.C (1 / 4 : ℚ) * s) +
            c * (↑(k + 1) * s ^ k * c))
        = PowerSeries.C ((k + 2 : ℕ) : ℚ) * PowerSeries.C ((k + 1 : ℕ) : ℚ) * s ^ k * c ^ 2 +
            PowerSeries.C ((k + 2 : ℕ) : ℚ) * s ^ (k + 1) * (PowerSeries.C (1 / 4 : ℚ) * s) := by
          rw [← map_natCast (PowerSeries.C (R := ℚ)) (k + 1)]
          ring
      _ = _ := by rw [← map_mul, hc_sq]
  have hd2' : PowerSeries.derivative (R := ℚ) (PowerSeries.derivative (R := ℚ) (s ^ (k + 2))) =
      PowerSeries.C (((k + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)) * s ^ k +
        PowerSeries.C ((((k + 2 : ℕ) : ℚ) / 2) ^ 2) * s ^ (k + 2) := by
    rw [hd2]
    have hpow : s ^ k * s ^ 2 = s ^ (k + 2) := (pow_add s k 2).symm
    have hpow1 : s ^ (k + 1) * s = s ^ (k + 2) := (pow_succ s (k + 1)).symm
    have hexp :
        PowerSeries.C (((k + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)) * s ^ k *
          (1 + PowerSeries.C (1 / 4 : ℚ) * s ^ 2) +
          PowerSeries.C ((k + 2 : ℕ) : ℚ) * s ^ (k + 1) * (PowerSeries.C (1 / 4 : ℚ) * s) =
        PowerSeries.C (((k + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)) * s ^ k +
          (PowerSeries.C (((k + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)) * PowerSeries.C (1 / 4 : ℚ) *
            (s ^ k * s ^ 2) +
          PowerSeries.C ((k + 2 : ℕ) : ℚ) * PowerSeries.C (1 / 4 : ℚ) * (s ^ (k + 1) * s)) := by
      ring
    rw [hexp, hpow, hpow1, ← add_mul, ← map_mul, ← map_mul, ← map_add]
    congr 2
    push_cast
    ring_nf
  have hs_pow : ∀ r : ℕ, s ^ r = (r.factorial : ℚ) • PowerSeries.centralFactorialSecondSeries ℚ r :=
    fun r ↦ by simpa [s] using PowerSeries.exp_half_sub_exp_neg_half_pow ℚ r
  have hc_eq := congrArg (PowerSeries.coeff n) hd2'
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, hs_pow (k + 2), hs_pow k,
    map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hc_eq
  simp only [PowerSeries.coeff_smul, PowerSeries.coeff_centralFactorialSecondSeries, smul_eq_mul,
    eq_ratCast, Rat.cast_eq_id, id_eq] at hc_eq
  change ((k + 2).factorial : ℚ) *
      (centralFactorialSecond (n + 2) (k + 2) / ((n + 2).factorial : ℚ)) *
      (((n + 1 : ℕ) : ℚ) + 1) * ((n : ℚ) + 1) = _ at hc_eq
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hn2 : ((n + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℚ) + 1 + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, Nat.factorial_succ (k + 1),
    Nat.factorial_succ k] at hc_eq
  push_cast at hc_eq ⊢
  field_simp [hnf, hn1, hn2, hkf0, hk1, hk2] at hc_eq ⊢
  have hc_cancel : ((k : ℚ) + 2) * (centralFactorialSecond (n + 2) (k + 2) * 4) =
      ((k : ℚ) + 2) * (4 * centralFactorialSecond n k +
        ((k : ℚ) + 2) ^ 2 * centralFactorialSecond n (k + 2)) := by
    linear_combination hc_eq
  have h_eq := mul_left_cancel₀ (by positivity : (k : ℚ) + 2 ≠ 0) hc_cancel
  linarith

/-- Central-factorial expansion of powers:
$x^n = \sum_{k=0}^{n} T(n, k)\, x^{[k]}$ for all $n \in \mathbb{N}$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem pow_eq_sum_centralFactorialSecond_mul_centralFactorial (x : R) (n : ℕ) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (centralFactorialSecond n k) * centralFactorial x k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · rw [sum_range_succ, sum_range_one]
      simp [centralFactorialSecond_self]
    · have ih_m := ih m (by omega)
      have hmul : x ^ (m + 2) = x ^ 2 * x ^ m := by ring
      rw [hmul, ih_m, mul_sum]
      have hterm : ∀ k : ℕ,
          x ^ 2 * (algebraMap ℚ R (centralFactorialSecond m k) * centralFactorial x k) =
            algebraMap ℚ R (centralFactorialSecond m k) * centralFactorial x (k + 2) +
              algebraMap ℚ R ((((k : ℚ) / 2) ^ 2) * centralFactorialSecond m k) *
                centralFactorial x k := fun k ↦ by
        rw [centralFactorial_add_two, map_mul]
        ring
      simp_rw [hterm]
      rw [sum_add_distrib]
      have hshift : ∑ k ∈ range (m + 1),
            algebraMap ℚ R (centralFactorialSecond m k) * centralFactorial x (k + 2) =
          ∑ k ∈ range (m + 3),
            (if 2 ≤ k then algebraMap ℚ R (centralFactorialSecond m (k - 2)) else 0) *
              centralFactorial x k := by
        rw [sum_range_succ' _ (m + 2), sum_range_succ' _ (m + 1)]
        simp
      have hpad : ∑ k ∈ range (m + 1),
            algebraMap ℚ R ((((k : ℚ) / 2) ^ 2) * centralFactorialSecond m k) *
              centralFactorial x k =
          ∑ k ∈ range (m + 3),
            algebraMap ℚ R ((((k : ℚ) / 2) ^ 2) * centralFactorialSecond m k) *
              centralFactorial x k := by
        rw [sum_range_succ _ (m + 2), sum_range_succ _ (m + 1),
          centralFactorialSecond_eq_zero_of_lt (by omega : m < m + 1),
          centralFactorialSecond_eq_zero_of_lt (by omega : m < m + 2)]
        simp
      rw [hshift, hpad, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rcases k with _ | _ | k
      · simp
      · simp only [Nat.not_ofNat_le_one, ↓reduceIte, zero_mul, zero_add, Nat.cast_one]
        rw [centralFactorialSecond_add_two_one]
        congr 2
        norm_num
      · simp only [Nat.le_add_left, ↓reduceIte, ← add_mul, ← map_add]
        congr 2
        rw [show k + 1 + 1 - 2 = k by omega, show k + 1 + 1 = k + 2 from rfl,
          show m + 1 + 1 = m + 2 from rfl, centralFactorialSecond_add_two_add_two]

end CentralFactorial

/-- Classical Stirling expansion of powers in the falling factorial basis:
$x^n = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} (x)_k$ over any commutative ring $A$. -/
theorem pow_eq_sum_stirlingSecond_descPochhammer {A : Type*} [CommRing A] (x : A) (n : ℕ) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : A) * (descPochhammer A k).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, sum_mul]
    have hrec : ∀ k : ℕ, (descPochhammer A k).eval x * x =
        (descPochhammer A (k + 1)).eval x + (k : A) * (descPochhammer A k).eval x := fun k ↦ by
      rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_natCast]
      ring
    have hterm : ∀ k : ℕ,
        (Nat.stirlingSecond n k : A) * (descPochhammer A k).eval x * x =
          (Nat.stirlingSecond n k : A) * (descPochhammer A (k + 1)).eval x +
            ((k * Nat.stirlingSecond n k : ℕ) : A) * (descPochhammer A k).eval x := fun k ↦ by
      rw [mul_assoc, hrec k]
      push_cast
      ring
    simp_rw [hterm]
    rw [sum_add_distrib, sum_range_succ' _ (n + 1)]
    cases n with
    | zero =>
      simp [Nat.stirlingSecond_self]
    | succ m =>
      rw [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero,
        sum_range_succ _ (m + 1), sum_range_succ' _ (m + 1)]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [add_right_comm, ← sum_add_distrib, sum_range_succ _ (m + 1)]
      have hdiag : (Nat.stirlingSecond (m + 1) (m + 1) : A) =
          (Nat.stirlingSecond (m + 2) (m + 2) : A) := by
        simp [Nat.stirlingSecond_self]
      rw [hdiag]
      congr 1
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← add_mul, ← Nat.cast_add, add_comm, ← Nat.stirlingSecond_succ_succ (m + 1) k]

/-! ### Classical central Bell polynomials and numbers -/

section CentralBell

/-- The $n$-th classical central Bell polynomial
$B_n^{(c)}(x) = \sum_{k=0}^{n} T(n, k) x^k$ over a commutative $\mathbb{Q}$-algebra $R$. -/
def centralBellPoly (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (centralFactorialSecond n k) * x ^ k

/-- The $n$-th classical central Bell number $B_n^{(c)} = B_n^{(c)}(1)$ over a commutative
$\mathbb{Q}$-algebra $R$. -/
def centralBellNumber (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) : R :=
  centralBellPoly R n 1

section CentralBellAPI

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Definitional unfolding of `centralBellPoly`. -/
theorem centralBellPoly_def (n : ℕ) (x : R) :
    centralBellPoly R n x =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (centralFactorialSecond n k) * x ^ k := by rfl

/-- Definitional unfolding of `centralBellNumber`. -/
theorem centralBellNumber_def (n : ℕ) :
    centralBellNumber R n = centralBellPoly R n 1 := by rfl

@[simp, grind =]
theorem centralBellPoly_zero (x : R) : centralBellPoly R 0 x = 1 := by
  simp [centralBellPoly_def]

@[simp, grind =]
theorem centralBellNumber_zero : centralBellNumber R 0 = 1 := by
  simp [centralBellNumber_def]

/-- Linear evaluation $B_1^{(c)}(x) = x$. -/
theorem centralBellPoly_one (x : R) : centralBellPoly R 1 x = x := by
  rw [centralBellPoly_def, sum_range_succ, sum_range_one]
  simp [centralFactorialSecond_self]

/-- Evaluation $B_1^{(c)} = 1$. -/
theorem centralBellNumber_one : centralBellNumber R 1 = 1 := by
  rw [centralBellNumber_def, centralBellPoly_one]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `centralBellPoly`. -/
theorem map_centralBellPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (n : ℕ)
    (x : R) :
    f (centralBellPoly R n x) = centralBellPoly S n (f x) := by
  simp [centralBellPoly_def, RingHom.map_rat_algebraMap]

/-- Formal exponential generating function of the classical central Bell polynomials:
$\exp\!\left(x\left(e^{X/2} - e^{-X/2}\right)\right) = \sum_{n=0}^{\infty} B_n^{(c)}(x)
\frac{X^n}{n!}$. -/
theorem subst_exp_centralBellPoly (x : R) :
    (PowerSeries.exp R).subst
        (PowerSeries.C x *
          (PowerSeries.rescale (algebraMap ℚ R (1 / 2)) (PowerSeries.exp R) -
            PowerSeries.rescale (algebraMap ℚ R (-1 / 2)) (PowerSeries.exp R))) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * centralBellPoly R n x := by
  let s : R⟦X⟧ := PowerSeries.rescale (algebraMap ℚ R (1 / 2)) (PowerSeries.exp R) -
    PowerSeries.rescale (algebraMap ℚ R (-1 / 2)) (PowerSeries.exp R)
  have hs0 : PowerSeries.constantCoeff s = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale]
    simp
  have hcx0 : PowerSeries.constantCoeff (PowerSeries.C x * s) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C, hs0, mul_zero]
  ext n
  rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp R) hcx0 n, PowerSeries.coeff_mk,
    centralBellPoly_def, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, ← map_pow, PowerSeries.exp_half_sub_exp_neg_half_pow R k,
    PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_centralFactorialSecondSeries, PowerSeries.coeff_exp, smul_eq_mul]
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac : algebraMap ℚ R (1 / (k.factorial : ℚ)) * (x ^ k * (k.factorial : R)) = x ^ k := by
    rw [mul_comm (x ^ k), ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_cancel hkf, map_one, one_mul]
  rw [← mul_assoc, hfac, div_eq_mul_inv, map_mul]
  ring

end CentralBellAPI

end CentralBell

/-! ### Moment generating series, partial sums, and probabilistic Stirling/Bell/Fubini objects -/

section ProbabilisticDefs

/-- Partial sum $S_k = \sum_{j=0}^{k-1} Y_j$ of a sequence of random variables, with $S_0 = 0$. -/
def partialSum {Ω : Type*} (Y_seq : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  ∑ j ∈ Finset.range k, Y_seq j

/-- Definitional unfolding of `partialSum`. -/
theorem partialSum_def {Ω : Type*} (Y_seq : ℕ → Ω → ℝ) (k : ℕ) :
    partialSum Y_seq k = ∑ j ∈ Finset.range k, Y_seq j := by rfl

@[simp, grind =]
theorem partialSum_zero {Ω : Type*} (Y_seq : ℕ → Ω → ℝ) : partialSum Y_seq 0 = 0 := by
  simp [partialSum_def]

@[simp]
theorem partialSum_one {Ω : Type*} (Y_seq : ℕ → Ω → ℝ) : partialSum Y_seq 1 = Y_seq 0 := by
  simp [partialSum_def]

theorem partialSum_succ {Ω : Type*} (Y_seq : ℕ → Ω → ℝ) (k : ℕ) :
    partialSum Y_seq (k + 1) = partialSum Y_seq k + Y_seq k :=
  sum_range_succ Y_seq k

@[simp]
theorem partialSum_const_one (Ω : Type*) (k : ℕ) :
    partialSum (fun _ (_ : Ω) ↦ (1 : ℝ)) k = fun _ ↦ (k : ℝ) := by
  ext ω
  simp [partialSum_def]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The formal moment exponential generating series
$\mathcal{M}_{Y, \mu}(X) = \sum_{n=0}^{\infty} E[Y^n] \frac{X^n}{n!} \in \mathbb{R}\llbracket X
\rrbracket$ of a random variable $Y : \Omega \to \mathbb{R}$ under a measure $\mu$. -/
noncomputable def mgfSeries (Y : Ω → ℝ) (μ : Measure Ω) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * moment Y n μ

/-- Definitional unfolding of `mgfSeries`. -/
theorem mgfSeries_def (Y : Ω → ℝ) (μ : Measure Ω) :
    mgfSeries Y μ = PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * moment Y n μ := by rfl

@[simp, grind =]
theorem coeff_mgfSeries (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    PowerSeries.coeff n (mgfSeries Y μ) = (n.factorial : ℝ)⁻¹ * moment Y n μ :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_mgfSeries (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    PowerSeries.constantCoeff (mgfSeries Y μ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mgfSeries, moment_def]
  simp

/-- Decomposition $\mathcal{M}_{Y, \mu}(X) = 1 + E_{m \mapsto E[Y^m]}(X)$ on a probability space. -/
theorem mgfSeries_eq_one_add_expGenSeries (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    mgfSeries Y μ = 1 + PowerSeries.expGenSeries (fun m ↦ moment Y m μ) := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_mgfSeries]
    simp
  | succ n =>
    simp

/-- Constant-one moment generating series $\mathcal{M}_{1, \mu}(X) = e^X$. -/
@[simp]
theorem mgfSeries_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] :
    mgfSeries (fun _ ↦ (1 : ℝ)) μ = PowerSeries.exp ℝ := by
  ext n
  simp [coeff_mgfSeries, moment_def]

/-- Probabilistic Stirling number of the second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}_Y$ associated
with $(Y, \mu)$, defined as the $n$-th exponential coefficient of
$\frac{1}{k!}\left(\mathcal{M}_{Y, \mu}(X) - 1\right)^k$. -/
noncomputable def probStirlingSecond (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n (((k.factorial : ℝ)⁻¹) • (mgfSeries Y μ - 1) ^ k)

/-- Definitional unfolding of `probStirlingSecond`. -/
theorem probStirlingSecond_def (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probStirlingSecond Y μ n k =
      (n.factorial : ℝ) *
        PowerSeries.coeff n (((k.factorial : ℝ)⁻¹) • (mgfSeries Y μ - 1) ^ k) := by rfl

/-- Formal exponential generating series of `probStirlingSecond`:
$\frac{1}{k!}(\mathcal{M}_{Y, \mu}(X) - 1)^k = \sum_{n=0}^{\infty}
\genfrac{\{}{\}}{0pt}{}{n}{k}_Y \frac{X^n}{n!}$. -/
theorem inv_factorial_smul_mgfSeries_sub_one_pow (Y : Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    ((k.factorial : ℝ)⁻¹) • (mgfSeries Y μ - 1) ^ k =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probStirlingSecond Y μ n k := by
  ext n
  rw [PowerSeries.coeff_mk, probStirlingSecond_def, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- Probabilistic Bell polynomial $\phi_n^Y(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_Y x^k$
associated with $(Y, \mu)$. -/
noncomputable def probBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), probStirlingSecond Y μ n k * x ^ k

/-- Definitional unfolding of `probBellPoly`. -/
theorem probBellPoly_def (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    probBellPoly Y μ n x =
      ∑ k ∈ Finset.range (n + 1), probStirlingSecond Y μ n k * x ^ k := by rfl

/-- Probabilistic central factorial number of the second kind $T^Y(n, k)$ associated with
$(Y, \mu)$, defined as the $n$-th exponential coefficient of
$\frac{1}{k!}\left(\mathcal{M}_{Y, \mu}(X / 2) - \mathcal{M}_{Y, \mu}(-X / 2)\right)^k$. -/
noncomputable def probCentralFactorialSecond (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n
      (((k.factorial : ℝ)⁻¹) •
        (PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
          PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)) ^ k)

/-- Definitional unfolding of `probCentralFactorialSecond`. -/
theorem probCentralFactorialSecond_def (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probCentralFactorialSecond Y μ n k =
      (n.factorial : ℝ) *
        PowerSeries.coeff n
          (((k.factorial : ℝ)⁻¹) •
            (PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
              PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)) ^ k) := by rfl

/-- Formal exponential generating series of `probCentralFactorialSecond`:
$\frac{1}{k!}(\mathcal{M}_{Y, \mu}(X / 2) - \mathcal{M}_{Y, \mu}(-X / 2))^k =
\sum_{n=0}^{\infty} T^Y(n, k) \frac{X^n}{n!}$. -/
theorem inv_factorial_smul_centralDiff_mgfSeries_pow (Y : Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    ((k.factorial : ℝ)⁻¹) •
        (PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
          PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)) ^ k =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probCentralFactorialSecond Y μ n k := by
  ext n
  rw [PowerSeries.coeff_mk, probCentralFactorialSecond_def, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

@[grind =]
theorem probCentralFactorialSecond_zero_zero (Y : Ω → ℝ) (μ : Measure Ω) :
    probCentralFactorialSecond Y μ 0 0 = 1 := by
  simp [probCentralFactorialSecond_def]

@[simp, grind =]
theorem probCentralFactorialSecond_succ_zero (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    probCentralFactorialSecond Y μ (n + 1) 0 = 0 := by
  simp [probCentralFactorialSecond_def]

/-- Probabilistic central Bell polynomial
$B_n^{(c, Y)}(x) = \sum_{k=0}^{n} T^Y(n, k) x^k$ associated with $(Y, \mu)$. -/
noncomputable def probCentralBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), probCentralFactorialSecond Y μ n k * x ^ k

/-- Definitional unfolding of `probCentralBellPoly`. -/
theorem probCentralBellPoly_def (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    probCentralBellPoly Y μ n x =
      ∑ k ∈ Finset.range (n + 1), probCentralFactorialSecond Y μ n k * x ^ k := by rfl

/-- Polynomial carrier $B_n^{(c, Y)}(X) \in \mathbb{R}[X]$ of the probabilistic central Bell
polynomials associated with $(Y, \mu)$. -/
noncomputable def probCentralBellPolynomial (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (probCentralFactorialSecond Y μ n k) * Polynomial.X ^ k

/-- Definitional unfolding of `probCentralBellPolynomial`. -/
theorem probCentralBellPolynomial_def (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    probCentralBellPolynomial Y μ n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (probCentralFactorialSecond Y μ n k) * Polynomial.X ^ k := by rfl

@[simp, grind =]
theorem eval_probCentralBellPolynomial (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    (probCentralBellPolynomial Y μ n).eval x = probCentralBellPoly Y μ n x := by
  simp [probCentralBellPolynomial_def, probCentralBellPoly_def, Polynomial.eval_finsetSum]

/-- Probabilistic central Bell number $B_n^{(c, Y)} = B_n^{(c, Y)}(1)$ associated with
$(Y, \mu)$. -/
noncomputable def probCentralBellNumber (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) : ℝ :=
  probCentralBellPoly Y μ n 1

/-- Definitional unfolding of `probCentralBellNumber`. -/
theorem probCentralBellNumber_def (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    probCentralBellNumber Y μ n = probCentralBellPoly Y μ n 1 := by rfl

@[simp, grind =]
theorem probCentralBellPoly_zero (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    probCentralBellPoly Y μ 0 x = 1 := by
  simp [probCentralBellPoly_def, probCentralFactorialSecond_zero_zero]

@[simp, grind =]
theorem probCentralBellNumber_zero (Y : Ω → ℝ) (μ : Measure Ω) :
    probCentralBellNumber Y μ 0 = 1 := by
  simp [probCentralBellNumber_def]

/-- Probabilistic central Fubini polynomial $F_n^{(c, Y)}(x)$ associated with $(Y, \mu)$, defined
as the $n$-th exponential coefficient of the formal reciprocal generating series
$\left(1 - x\left(\mathcal{M}_{Y, \mu}(X / 2) - \mathcal{M}_{Y, \mu}(-X / 2)\right)\right)^{-1}$. -/
noncomputable def probCentralFubiniPoly (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n
      (PowerSeries.invOfUnit
        (1 - PowerSeries.C x *
          (PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
            PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ))) 1)

/-- Definitional unfolding of `probCentralFubiniPoly`. -/
theorem probCentralFubiniPoly_def (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    probCentralFubiniPoly Y μ n x =
      (n.factorial : ℝ) *
        PowerSeries.coeff n
          (PowerSeries.invOfUnit
            (1 - PowerSeries.C x *
              (PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
                PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ))) 1) := by rfl

/-- Probabilistic central Fubini number $F_n^{(c, Y)} = F_n^{(c, Y)}(1)$ associated with
$(Y, \mu)$. -/
noncomputable def probCentralFubiniNumber (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) : ℝ :=
  probCentralFubiniPoly Y μ n 1

/-- Definitional unfolding of `probCentralFubiniNumber`. -/
theorem probCentralFubiniNumber_def (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    probCentralFubiniNumber Y μ n = probCentralFubiniPoly Y μ n 1 := by rfl

@[simp, grind =]
theorem probCentralFubiniPoly_zero (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    probCentralFubiniPoly Y μ 0 x = 1 := by
  rw [probCentralFubiniPoly_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit]
  simp

@[simp, grind =]
theorem probCentralFubiniNumber_zero (Y : Ω → ℝ) (μ : Measure Ω) :
    probCentralFubiniNumber Y μ 0 = 1 := by
  simp [probCentralFubiniNumber_def]

/-- Formal exponential generating series of `probCentralFubiniPoly`:
$\left(1 - x\left(\mathcal{M}_{Y, \mu}(X / 2) - \mathcal{M}_{Y, \mu}(-X / 2)\right)\right)^{-1} =
\sum_{n=0}^{\infty} F_n^{(c, Y)}(x) \frac{X^n}{n!}$. -/
theorem invOfUnit_one_sub_centralDiff_mgfSeries (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    (PowerSeries.invOfUnit
        (1 - PowerSeries.C x *
          (PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
            PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ))) 1 : ℝ⟦X⟧) =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probCentralFubiniPoly Y μ n x := by
  ext n
  rw [PowerSeries.coeff_mk, probCentralFubiniPoly_def, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- Identification of the central difference series
$\mathcal{M}_{Y, \mu}(X / 2) - \mathcal{M}_{Y, \mu}(-X / 2)$ with `PowerSeries.expGenSeries`. -/
theorem rescale_half_sub_neg_half_mgfSeries (Y : Ω → ℝ) (μ : Measure Ω) :
    PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
        PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ) =
      PowerSeries.expGenSeries
        (fun m ↦ (1 / 2 : ℝ) ^ m * (1 - (-1 : ℝ) ^ m) * moment Y m μ) := by
  ext n
  cases n with
  | zero =>
    rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
    simp
  | succ m =>
    simp only [map_sub, PowerSeries.coeff_rescale, coeff_mgfSeries,
      PowerSeries.coeff_expGenSeries_succ, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
    have hneg : (-1 / 2 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1) := by
      rw [← mul_pow]
      ring_nf
    rw [hneg]
    ring

/-- Formal exponential generating series of `probCentralBellPoly`:
$\exp\!\left(x\left(\mathcal{M}_{Y, \mu}(X / 2) - \mathcal{M}_{Y, \mu}(-X / 2)\right)\right) =
\sum_{n=0}^{\infty} B_n^{(c, Y)}(x) \frac{X^n}{n!}$. -/
theorem subst_exp_probCentralBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    (PowerSeries.exp ℝ).subst
        (PowerSeries.C x *
          (PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
            PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ))) =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probCentralBellPoly Y μ n x := by
  let d : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
    PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)
  have hd0 : PowerSeries.constantCoeff d = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale]
    simp
  have hcx0 : PowerSeries.constantCoeff (PowerSeries.C x * d) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C, hd0, mul_zero]
  ext n
  rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp ℝ) hcx0 n, PowerSeries.coeff_mk,
    probCentralBellPoly_def, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have h1 := congrArg (PowerSeries.coeff n) (inv_factorial_smul_centralDiff_mgfSeries_pow Y μ k)
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul] at h1
  change (k.factorial : ℝ)⁻¹ * PowerSeries.coeff n (d ^ k) = _ at h1
  rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp, eq_ratCast, one_div,
    Rat.cast_inv, Rat.cast_natCast, smul_eq_mul, ← mul_assoc, mul_comm _ (x ^ k), mul_assoc, h1]
  ring

/-- Vanishing above the diagonal: $T^Y(n, k) = 0$ whenever $n < k$. -/
theorem probCentralFactorialSecond_eq_zero_of_lt (Y : Ω → ℝ) (μ : Measure Ω) {n k : ℕ}
    (h : n < k) :
    probCentralFactorialSecond Y μ n k = 0 := by
  rw [probCentralFactorialSecond_def, rescale_half_sub_neg_half_mgfSeries]
  have hc := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k
    (fun m ↦ (1 / 2 : ℝ) ^ m * (1 - (-1 : ℝ) ^ m) * moment Y m μ)
  rw [eq_ratCast, Rat.cast_inv, Rat.cast_natCast, eq_ratCast, Rat.cast_inv, Rat.cast_natCast] at hc
  rw [hc, Combinatorics.incompleteBellPoly_eq_zero_of_lt h, mul_zero, mul_zero]

@[simp, grind =]
theorem probCentralFactorialSecond_zero_succ (Y : Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    probCentralFactorialSecond Y μ 0 (k + 1) = 0 :=
  probCentralFactorialSecond_eq_zero_of_lt Y μ (Nat.zero_lt_succ k)

@[simp]
theorem probCentralFactorialSecond_self (Y : Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    probCentralFactorialSecond Y μ k k = moment Y 1 μ ^ k := by
  rw [probCentralFactorialSecond_def, rescale_half_sub_neg_half_mgfSeries]
  have hc := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow k k
    (fun m ↦ (1 / 2 : ℝ) ^ m * (1 - (-1 : ℝ) ^ m) * moment Y m μ)
  rw [eq_ratCast, Rat.cast_inv, Rat.cast_natCast] at hc
  rw [hc, Combinatorics.incompleteBellPoly_self, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  norm_num

@[simp]
theorem coeff_probCentralBellPolynomial (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    (probCentralBellPolynomial Y μ n).coeff k = probCentralFactorialSecond Y μ n k := by
  rw [probCentralBellPolynomial_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (probCentralFactorialSecond_eq_zero_of_lt Y μ (by omega)).symm

/-- Linear evaluation $B_1^{(c, Y)}(x) = E[Y]\, x$. -/
theorem probCentralBellPoly_one (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    probCentralBellPoly Y μ 1 x = moment Y 1 μ * x := by
  rw [probCentralBellPoly_def, sum_range_succ, sum_range_one]
  simp [probCentralFactorialSecond_self]

/-- Linear evaluation $B_1^{(c, Y)} = E[Y]$. -/
theorem probCentralBellNumber_one (Y : Ω → ℝ) (μ : Measure Ω) :
    probCentralBellNumber Y μ 1 = moment Y 1 μ := by
  rw [probCentralBellNumber_def, probCentralBellPoly_one, mul_one]

end ProbabilisticDefs

/-! ### Algebraic API, incomplete-Bell bridges, and unit specializations -/

section ProbabilisticAlgebraicAPI

variable {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Identification of `probStirlingSecond` with `Combinatorics.incompleteBellPoly` applied to the
moment sequence $m \mapsto E[Y^m]$. -/
theorem probStirlingSecond_eq_incompleteBellPoly (n k : ℕ) :
    probStirlingSecond Y μ n k =
      Combinatorics.incompleteBellPoly n k (fun m ↦ moment Y m μ) := by
  rw [probStirlingSecond_def, mgfSeries_eq_one_add_expGenSeries, add_sub_cancel_left]
  have hpow := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k (fun m ↦ moment Y m μ)
  rw [eq_ratCast, Rat.cast_inv, Rat.cast_natCast, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
    at hpow
  rw [hpow, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

theorem probStirlingSecond_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    probStirlingSecond Y μ n k = 0 := by
  rw [probStirlingSecond_eq_incompleteBellPoly, Combinatorics.incompleteBellPoly_eq_zero_of_lt h]

@[grind =]
theorem probStirlingSecond_zero_zero : probStirlingSecond Y μ 0 0 = 1 := by
  rw [probStirlingSecond_eq_incompleteBellPoly, Combinatorics.incompleteBellPoly_zero_zero]

@[simp, grind =]
theorem probStirlingSecond_succ_zero (n : ℕ) : probStirlingSecond Y μ (n + 1) 0 = 0 := by
  rw [probStirlingSecond_eq_incompleteBellPoly, Combinatorics.incompleteBellPoly_succ_zero]

@[simp, grind =]
theorem probStirlingSecond_zero_succ (k : ℕ) : probStirlingSecond Y μ 0 (k + 1) = 0 := by
  rw [probStirlingSecond_eq_incompleteBellPoly, Combinatorics.incompleteBellPoly_zero_succ]

@[simp]
theorem probStirlingSecond_self (n : ℕ) : probStirlingSecond Y μ n n = moment Y 1 μ ^ n := by
  rw [probStirlingSecond_eq_incompleteBellPoly, Combinatorics.incompleteBellPoly_self]

@[simp]
theorem probBellPoly_zero (x : ℝ) : probBellPoly Y μ 0 x = 1 := by
  simp [probBellPoly_def]

/-- Formal exponential generating series of `probBellPoly`:
$\exp\!\left(x(\mathcal{M}_{Y, \mu}(X) - 1)\right) =
\sum_{n=0}^{\infty} \phi_n^Y(x) \frac{X^n}{n!}$. -/
theorem subst_exp_probBellPoly (x : ℝ) :
    (PowerSeries.exp ℝ).subst (PowerSeries.C x * (mgfSeries Y μ - 1)) =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probBellPoly Y μ n x := by
  have hc0 : PowerSeries.constantCoeff (PowerSeries.C x * (mgfSeries Y μ - 1)) = 0 := by
    rw [map_mul, map_sub, constantCoeff_mgfSeries, map_one, sub_self, mul_zero]
  ext n
  rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp ℝ) hc0 n, PowerSeries.coeff_mk,
    probBellPoly_def, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have h1 := congrArg (PowerSeries.coeff n) (inv_factorial_smul_mgfSeries_sub_one_pow Y μ k)
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul] at h1
  rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp, eq_ratCast, one_div,
    Rat.cast_inv, Rat.cast_natCast, smul_eq_mul, ← mul_assoc, mul_comm _ (x ^ k), mul_assoc, h1]
  ring

/-- Unit-constant specialization of probabilistic Stirling numbers of the second kind. -/
@[simp]
theorem probStirlingSecond_const_one (n k : ℕ) :
    probStirlingSecond (fun _ ↦ (1 : ℝ)) μ n k = (Nat.stirlingSecond n k : ℝ) := by
  rw [probStirlingSecond_eq_incompleteBellPoly]
  have hm : (fun m : ℕ ↦ moment (fun _ : Ω ↦ (1 : ℝ)) m μ) = fun _ ↦ (1 : ℝ) := by
    ext m
    simp [moment_def]
  rw [hm, Combinatorics.incompleteBellPoly_const_one]

/-- Unit-constant specialization $\phi_n^1(x) = \phi_n(x)$. -/
@[simp]
theorem probBellPoly_const_one (n : ℕ) (x : ℝ) :
    probBellPoly (fun _ ↦ (1 : ℝ)) μ n x = Combinatorics.touchardBellPoly n x := by
  rw [probBellPoly_def, Combinatorics.touchardBellPoly_def]
  exact sum_congr rfl fun k _ ↦ by rw [probStirlingSecond_const_one]

/-- Unit-constant specialization $T^1(n, k) = T(n, k)$. -/
@[simp]
theorem probCentralFactorialSecond_const_one (n k : ℕ) :
    probCentralFactorialSecond (fun _ ↦ (1 : ℝ)) μ n k = (centralFactorialSecond n k : ℝ) := by
  rw [probCentralFactorialSecond_def, mgfSeries_const_one]
  have hpow := PowerSeries.exp_half_sub_exp_neg_half_pow ℝ k
  have h12 : algebraMap ℚ ℝ (1 / 2) = (1 / 2 : ℝ) := by norm_num
  have hm12 : algebraMap ℚ ℝ (-1 / 2) = (-1 / 2 : ℝ) := by norm_num
  rw [h12, hm12] at hpow
  rw [hpow, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul,
    PowerSeries.coeff_centralFactorialSecondSeries, eq_ratCast, Rat.cast_div, Rat.cast_natCast,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Unit-constant specialization $B_n^{(c, 1)}(x) = B_n^{(c)}(x)$. -/
@[simp]
theorem probCentralBellPoly_const_one (n : ℕ) (x : ℝ) :
    probCentralBellPoly (fun _ ↦ (1 : ℝ)) μ n x = centralBellPoly ℝ n x := by
  rw [probCentralBellPoly_def, centralBellPoly_def]
  exact sum_congr rfl fun k _ ↦ by rw [probCentralFactorialSecond_const_one, eq_ratCast]

/-- Unit-constant specialization $B_n^{(c, 1)} = B_n^{(c)}$. -/
@[simp]
theorem probCentralBellNumber_const_one (n : ℕ) :
    probCentralBellNumber (fun _ ↦ (1 : ℝ)) μ n = centralBellNumber ℝ n := by
  rw [probCentralBellNumber_def, centralBellNumber_def, probCentralBellPoly_const_one]

end ProbabilisticAlgebraicAPI

end Papers.arxiv_2403_00468
