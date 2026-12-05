module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lejla Smajlović, Zenan Šabanac, Lamija
   Šćeta, "Relations between Chebyshev, Fibonacci and Lucas polynomials via trigonometric sums",
   arXiv:2403.12516, https://arxiv.org/abs/2403.12516. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import PaperLib.NumberTheory.FibonacciPolynomial.ChebyshevRoots
public import PaperLib.NumberTheory.FibonacciPolynomial.ChebyshevTrigSum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Preliminaries: Fibonacci Hyperbolic Functions and Effective Resistance Sums

This module formalizes the preliminary definitions and identities of Smajlović, Šabanac, and Šćeta,
*Relations between Chebyshev, Fibonacci and Lucas polynomials via trigonometric sums*
(`arXiv:2403.12516v1`), building on `PaperLib.NumberTheory.FibonacciPolynomial.Basic`,
`PaperLib.NumberTheory.FibonacciPolynomial.Lucas`,
`PaperLib.NumberTheory.FibonacciPolynomial.ChebyshevRoots`, and
`PaperLib.NumberTheory.FibonacciPolynomial.ChebyshevTrigSum`:

1. **Companion Pell–Lucas numbers (`companionPellLucas`)**: the half-normalized sequence
   $Q_n = Q_n(1) / 2 = L_n(2) / 2 = \mathrm{Nat.pellLucas}\,n / 2$ used in `arXiv:2403.12516v1`,
   together with $Q_n = (-i)^n T_n(i)$ and $T_n(3) = Q_{2n}$.
2. **Fibonacci hyperbolic sine and cosine (`sFh`, `cFh`)**: Stakhov–Tkachenko's Fibonacci
   hyperbolic functions defined via powers of $\psi = (3 + \sqrt{5}) / 2$, their golden-ratio
   representations in terms of $\phi = (1 + \sqrt{5}) / 2$, their bridges to `Real.sinh` and
   `Real.cosh`, their specializations on $\mathbb{N}$ to even- and odd-indexed Fibonacci numbers,
   parity, positivity, and nonvanishing.
3. **Chebyshev evaluations at $-3 / 2$ (`chebyshevT_eval_neg_three_halves`,
   `chebyshevU_eval_neg_three_halves`)**: evaluations of $T_n(-3/2)$ and $U_n(-3/2)$ in terms of
   `Nat.lucas (2 * n)` and `Nat.fib (2 * n + 2)`.
4. **Effective resistance on the four-nearest-neighbor cycle graph $C_N(1, 2)$**: the cycle
   resistance constant `cycleResistanceConst` and its alternating-power Lucas–Fibonacci ratio
   `cycleResistanceConst_zpow_negOnePow`, Chair's trigonometric and Fibonacci expressions
   `cycleFourNeighborTrigResistance` and `cycleFourNeighborFibResistance`, the Chebyshev resolvent
   evaluation `sum_sin_sq_div_one_sub_four_fifths_sin_sq_eq_chebyshev`, and the unconditional proof
   `cycleFourNeighborTrigResistance_eq_fibResistance` equating Chair's two formulas.

## Main declarations

* `companionPellLucas`, `companionPellLucas_def`, `two_mul_companionPellLucas`,
  `companionPellLucas_pos`, `one_lt_companionPellLucas`,
  `companionPellLucas_complex_eq_chebyshev_T_I`, `chebyshev_T_eval_three_eq_companionPellLucas`:
  companion Pell–Lucas sequence $Q_n = L_n(2) / 2$ and Chebyshev specializations at $i$ and $3$.
* `sFh`, `cFh`, `sFh_def`, `cFh_def`: Fibonacci hyperbolic sine and cosine.
* `sFh_eq_goldenRatio`, `cFh_eq_goldenRatio`, `sFh_eq_sinh`, `cFh_eq_cosh`, `sFh_intCast`,
  `cFh_intCast`: golden-ratio and classical hyperbolic representations.
* `sFh_zero`, `sFh_natCast`, `cFh_natCast`, `sFh_neg`, `cFh_pos`, `sFh_pos_of_pos`,
  `sFh_ne_zero`: Fibonacci specializations at natural numbers, oddness, positivity, and
  nonvanishing.
* `chebyshevT_eval_neg_three_halves`, `chebyshevU_eval_neg_three_halves`: special values
  $T_n(-3/2) = (-1)^n L_{2n} / 2$ and $U_n(-3/2) = (-1)^n F_{2n+2}$.
* `cycleResistanceConst`, `cycleResistanceConst_def`, `cycleResistanceConst_pos`,
  `cycleResistanceConst_ne_zero`, `cycleResistanceConst_zpow_negOnePow`: the constant $C_N$ and
  the identity $C_N^{(-1)^N} = L_N / (\sqrt{5} F_N)$ for $1 \le N$.
* `cycleFourNeighborTrigResistance`, `cycleFourNeighborTrigResistance_def`,
  `cycleFourNeighborFibResistance`, `cycleFourNeighborFibResistance_def`: trigonometric and
  Fibonacci effective-resistance expressions on $C_N(1, 2)$.
* `sum_sin_sq_div_one_sub_four_fifths_sin_sq_eq_chebyshev`,
  `cycleFourNeighborTrigResistance_eq_fibResistance`: Chebyshev evaluation of the resistance
  trigonometric sum and unconditional equality of the two resistance formulas for $1 \le N$ and
  $\ell \le N$.

## Source correspondence

* Section 1 (`arXiv:2403.12516v1`, lines 98–133, 166–170):
  * Fibonacci and Lucas number recurrences: `Nat.fib_zero`, `Nat.fib_one`, `Nat.fib_add_two`,
    `Nat.lucas_zero`, `Nat.lucas_one`, `Nat.lucas_add_two`.
  * `\label{eq. recurr fib}` (`(1.1)`): `Polynomial.fibonacciPoly`,
    `Polynomial.fibonacciPoly_zero`, `Polynomial.fibonacciPoly_one`,
    `Polynomial.fibonacciPoly_add_two`, and `Polynomial.eval_one_fibonacciPoly`.
  * `\label{eq. recurr lucas}` (`(1.2)`): `Polynomial.lucasPoly`, `Polynomial.lucasPoly_zero`,
    `Polynomial.lucasPoly_one`, `Polynomial.lucasPoly_add_two`, and
    `Polynomial.eval_one_lucasPoly`.
  * `\label{C_N}` (`(1.4)`): `cycleResistanceConst`, `cycleResistanceConst_def`,
    `cycleResistanceConst_pos`, `cycleResistanceConst_ne_zero`,
    `cycleResistanceConst_zpow_negOnePow`.
* Section 2.1 (`arXiv:2403.12516v1`, lines 190–265):
  * Trigonometric and Laurent characterizations of $T_n$ and $U_n$:
    `Polynomial.Chebyshev.T_real_cos`, `Polynomial.Chebyshev.U_real_cos`,
    `Polynomial.Chebyshev.T_eval_half_add_inv`,
    `Polynomial.Chebyshev.sub_inv_mul_U_eval_half_add_inv`.
  * `\label{sym1}` (`(2.1)`), `\label{sym2}` (`(2.2)`): `Polynomial.Chebyshev.T_eval_neg`,
    `Polynomial.Chebyshev.U_eval_neg`.
  * `\label{CFL1}` (`(2.3)`): `Polynomial.Chebyshev.T_eval_three_halves`,
    `Polynomial.Chebyshev.U_eval_three_halves`.
  * `\label{CFL2}` (`(2.4)`): `Polynomial.Chebyshev.T_eval_seven_halves`,
    `Polynomial.Chebyshev.U_eval_seven_halves`.
  * `\label{CFL3}` (`(2.5)`): `Polynomial.Chebyshev.T_eval_sqrt_five_div_two`,
    `Polynomial.Chebyshev.T_eval_sqrt_five_div_two_of_even`,
    `Polynomial.Chebyshev.T_eval_sqrt_five_div_two_of_odd`,
    `Polynomial.Chebyshev.U_eval_sqrt_five_div_two`,
    `Polynomial.Chebyshev.U_eval_sqrt_five_div_two_of_even`,
    `Polynomial.Chebyshev.U_eval_sqrt_five_div_two_of_odd`.
  * `\label{CFL4}` (`(2.6)`): `Polynomial.Chebyshev.T_eval_sqrt_five`,
    `Polynomial.Chebyshev.T_eval_sqrt_five_of_even`,
    `Polynomial.Chebyshev.T_eval_sqrt_five_of_odd`,
    `Polynomial.Chebyshev.U_eval_sqrt_five`,
    `Polynomial.Chebyshev.U_eval_sqrt_five_of_even`,
    `Polynomial.Chebyshev.U_eval_sqrt_five_of_odd`.
  * `\label{chebluc}` (`(2.7)`), `\label{chebfib}` (`(2.8)`):
    `Polynomial.Chebyshev.T_eval_half_lucas_two_mul`,
    `Polynomial.Chebyshev.U_eval_half_lucas_two_mul`.
* Section 2.2 (`arXiv:2403.12516v1`, lines 267–324):
  * `\label{roots}` (`(2.9)`): `Polynomial.eval_fibonacciPoly_two_mul_sin_eq_zero`,
    `Polynomial.eval_fibonacciPoly_two_mul_neg_sin_eq_zero`,
    `Polynomial.eval_fibonacciPoly_two_mul_add_one_sin_eq_zero`,
    `Polynomial.eval_fibonacciPoly_two_mul_add_one_neg_sin_eq_zero`,
    `Polynomial.eval_lucasPoly_two_mul_sin_eq_zero`,
    `Polynomial.eval_lucasPoly_two_mul_neg_sin_eq_zero`,
    `Polynomial.eval_lucasPoly_two_mul_add_one_sin_eq_zero`,
    `Polynomial.eval_lucasPoly_two_mul_add_one_neg_sin_eq_zero`, and factorizations
    `Polynomial.fibonacciPoly_two_mul_eq_prod`,
    `Polynomial.fibonacciPoly_two_mul_add_one_eq_prod`,
    `Polynomial.lucasPoly_two_mul_eq_prod`, `Polynomial.lucasPoly_two_mul_add_one_eq_prod`.
  * `\label{eq. deriv lucas polyn}` (`(2.10)`): `Polynomial.derivative_lucasPoly`.
  * `\label{fibderivative}` (`(2.11)`): `Polynomial.X_sq_add_four_mul_derivative_fibonacciPoly`,
    `Polynomial.eval_derivative_fibonacciPoly_real`.
  * `\label{eq. relation luc fib to cheb}` (`(2.12)`):
    `Polynomial.eval_lucasPoly_two_mul_complex`, `Polynomial.eval_fibonacciPoly_two_mul_complex`
    (with repaired sign; see `Source discrepancies`).
  * `\label{PPL}` (`(2.13)`) and Pell / Pell–Lucas specializations: `Nat.pell`, `Nat.pellLucas`,
    `companionPellLucas`, `Polynomial.pellPoly`, `Polynomial.pellLucasPoly`,
    `Polynomial.pellPoly_eq_comp_two_mul_X`, `Polynomial.pellLucasPoly_eq_comp_two_mul_X`,
    `Polynomial.eval_pellPoly`, `Polynomial.eval_pellLucasPoly`, `Polynomial.eval_one_pellPoly`,
    `Polynomial.eval_two_fibonacciPoly`, `Polynomial.eval_one_pellLucasPoly`,
    `Polynomial.eval_two_lucasPoly`, `Polynomial.eval_pellPoly_complex`,
    `Polynomial.eval_pellLucasPoly_complex`, `Polynomial.pell_complex_eq_chebyshev_U_I`,
    `companionPellLucas_complex_eq_chebyshev_T_I`.
  * `\label{CPL1}` (`(2.14)`): `Polynomial.chebyshev_U_eval_three_real`,
    `Polynomial.two_mul_chebyshev_U_eval_three`,
    `chebyshev_T_eval_three_eq_companionPellLucas`.
* Section 2.3 (`arXiv:2403.12516v1`, lines 326–360):
  * Definitions and golden-ratio forms (lines 330–342): `sFh`, `cFh`, `sFh_def`, `cFh_def`,
    `sFh_eq_goldenRatio`, `cFh_eq_goldenRatio`.
  * `\label{Fh1}` (`(2.15)`): `sFh_eq_sinh`, `cFh_eq_cosh`, `sFh_intCast`, `cFh_intCast`.
  * `\label{Fh2}` (`(2.16)`): `sFh_zero`, `sFh_natCast`, `cFh_natCast`, together with `sFh_neg`,
    `cFh_pos`, `sFh_pos_of_pos`, `sFh_ne_zero`.
* Section 3.1 (`arXiv:2403.12516v1`, lines 365–390):
  * `\label{sum0}` (`(3.1)`): `Polynomial.Chebyshev.sum_twisted_circle_resolvent` (with repaired
    phase exponent; see `Source discrepancies`).
  * `\label{sum1}` (`(3.2)`): `Polynomial.Chebyshev.sum_circle_resolvent`.
* Section 3.2 and Section 4.2 (`arXiv:2403.12516v1`, lines 392–416, 566–578):
  * `\label{wu}` (`(3.3)`): `Polynomial.Chebyshev.sum_cos_div_cosh_sub_cos`.
  * `\label{R1}` (`(3.4)`), `\label{R2}` (`(3.5)`): `cycleFourNeighborTrigResistance`,
    `cycleFourNeighborTrigResistance_def`, `cycleFourNeighborFibResistance`,
    `cycleFourNeighborFibResistance_def`, `cycleFourNeighborTrigResistance_eq_fibResistance`.
  * `\label{sumCheb}` (`(4.5)`) and $-3 / 2$ Chebyshev values (lines 566–578):
    `sum_sin_sq_div_one_sub_four_fifths_sin_sq_eq_chebyshev`, `chebyshevT_eval_neg_three_halves`,
    `chebyshevU_eval_neg_three_halves`.

## Formalization Notes

* **Sign in `(2.12)` and `(2.13)` of
  `arXiv:2403.12516v1` (lines 298, 303, 309)**: the preprint writes
  $F_n(2x) = -(-i)^{n-1} U_{n-1}(ix)$, $P_n(x) = -(-i)^{n-1} U_{n-1}(ix)$, and
  $P_n = -(-i)^{n-1} U_{n-1}(i)$ for $n \ge 1$. At $n = 1$, $F_1(2x) = 1$ whereas
  $-(-i)^0 U_0(ix) = -1$. Omitting the leading minus sign gives the valid identities
  $F_n(2x) = (-i)^{n-1} U_{n-1}(ix)$, $P_n(x) = (-i)^{n-1} U_{n-1}(ix)$, and
  $P_n = (-i)^{n-1} U_{n-1}(i)$, formalized in
  `PaperLib.NumberTheory.FibonacciPolynomial.ChebyshevRoots`.
* **Phase exponent sign in `(3.1)` of `arXiv:2403.12516v1` (lines 378–382)**:
  the preprint states the prefactor on the right-hand side of the twisted discrete-circle
  resolvent sum as $e^{2\pi i \beta \ell / m}$ rather than $e^{-2\pi i \beta \ell / m}$ (all
  applications in Section 4.1 specialize to $\ell = 0$, where both prefactors equal $1$). The
  repaired identity with $e^{-2\pi i \beta \ell / m}$ and explicit nonvanishing hypothesis
  $T_m(s + 1) \ne \cos(2\pi\beta)$ is formalized as
  `Polynomial.Chebyshev.sum_twisted_circle_resolvent` in
  `PaperLib.NumberTheory.FibonacciPolynomial.ChebyshevTrigSum`.
-/

@[expose] public section

namespace Papers.arxiv_2403_12516

open Polynomial Polynomial.Chebyshev Real

/-! ### Companion Pell–Lucas sequence `Q_n = L_n(2) / 2` -/

/-- The companion Pell–Lucas sequence `Q_n = Q_n(1) / 2 = L_n(2) / 2 = Nat.pellLucas n / 2`
(`Q_0 = 1`, `Q_1 = 1`, `Q_{n+2} = 2 * Q_{n+1} + Q_n`). -/
def companionPellLucas (n : ℕ) : ℕ :=
  Nat.pellLucas n / 2

/-- Explicit defining formula for `companionPellLucas`. -/
theorem companionPellLucas_def (n : ℕ) :
    companionPellLucas n = Nat.pellLucas n / 2 :=
  rfl

/-- Doubling `companionPellLucas n` recovers `Nat.pellLucas n = L_n(2)`. -/
theorem two_mul_companionPellLucas (n : ℕ) :
    2 * companionPellLucas n = Nat.pellLucas n :=
  Nat.two_mul_div_two_of_even (Nat.even_pellLucas n)

/-- Every companion Pell–Lucas number is strictly positive. -/
theorem companionPellLucas_pos (n : ℕ) : 0 < companionPellLucas n := by
  have h2 := two_mul_companionPellLucas n
  have hp := Nat.pellLucas_pos n
  omega

/-- Every companion Pell–Lucas number `companionPellLucas n` with `2 ≤ n` exceeds `1`. -/
theorem one_lt_companionPellLucas {n : ℕ} (hn : 2 ≤ n) : 1 < companionPellLucas n := by
  have h2 := two_mul_companionPellLucas n
  have hp := Nat.two_lt_pellLucas hn
  omega

/-- Representation of `Q_n = Nat.pellLucas n / 2` via `T_n(i)`: `Q_n = (-i)^n * T_n(i)`. -/
theorem companionPellLucas_complex_eq_chebyshev_T_I (n : ℕ) :
    (companionPellLucas n : ℂ) = (-Complex.I) ^ n * (T ℂ n).eval Complex.I := by
  have h2 : (Nat.pellLucas n : ℂ) = 2 * (companionPellLucas n : ℂ) := by
    exact_mod_cast (two_mul_companionPellLucas n).symm
  have hT := pellLucas_complex_eq_chebyshev_T_I n
  rw [h2] at hT
  linear_combination hT / 2

/-- Real evaluation `T_n(3) = Q_{2n}` in terms of `companionPellLucas`. -/
theorem chebyshev_T_eval_three_eq_companionPellLucas (n : ℕ) :
    (T ℝ n).eval 3 = (companionPellLucas (2 * n) : ℝ) := by
  have h2 : (Nat.pellLucas (2 * n) : ℝ) = 2 * (companionPellLucas (2 * n) : ℝ) := by
    exact_mod_cast (two_mul_companionPellLucas (2 * n)).symm
  rw [chebyshev_T_eval_three_real, h2]
  ring

/-! ### Fibonacci hyperbolic sine and cosine functions -/

/-- The Fibonacci hyperbolic sine function
`sFh x = (((3 + √5) / 2) ^ x - ((3 + √5) / 2) ^ (-x)) / √5` for `x : ℝ`. -/
noncomputable def sFh (x : ℝ) : ℝ :=
  (((3 + Real.sqrt 5) / 2) ^ x - ((3 + Real.sqrt 5) / 2) ^ (-x)) / Real.sqrt 5

/-- The Fibonacci hyperbolic cosine function
`cFh x = (((3 + √5) / 2) ^ (x + 1 / 2) + ((3 + √5) / 2) ^ (-(x + 1 / 2))) / √5` for `x : ℝ`. -/
noncomputable def cFh (x : ℝ) : ℝ :=
  (((3 + Real.sqrt 5) / 2) ^ (x + 1 / 2) + ((3 + Real.sqrt 5) / 2) ^ (-(x + 1 / 2))) /
    Real.sqrt 5

/-- Explicit defining formula for the Fibonacci hyperbolic sine `sFh`. -/
theorem sFh_def (x : ℝ) :
    sFh x = (((3 + Real.sqrt 5) / 2) ^ x - ((3 + Real.sqrt 5) / 2) ^ (-x)) / Real.sqrt 5 :=
  rfl

/-- Explicit defining formula for the Fibonacci hyperbolic cosine `cFh`. -/
theorem cFh_def (x : ℝ) :
    cFh x = (((3 + Real.sqrt 5) / 2) ^ (x + 1 / 2) +
      ((3 + Real.sqrt 5) / 2) ^ (-(x + 1 / 2))) / Real.sqrt 5 :=
  rfl

private lemma three_add_sqrt_five_div_two_rpow (y : ℝ) :
    ((3 + Real.sqrt 5) / 2) ^ y = goldenRatio ^ (2 * y) := by
  have hsq : (3 + Real.sqrt 5) / 2 = goldenRatio ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, goldenRatio_sq, goldenRatio]
    ring
  rw [hsq, ← Real.rpow_mul goldenRatio_pos.le]

/-- Representation of the Fibonacci hyperbolic sine in terms of powers of the golden ratio:
`sFh x = (φ ^ (2 * x) - φ ^ (-(2 * x))) / √5`. -/
theorem sFh_eq_goldenRatio (x : ℝ) :
    sFh x = (goldenRatio ^ (2 * x) - goldenRatio ^ (-(2 * x))) / Real.sqrt 5 := by
  rw [sFh_def, three_add_sqrt_five_div_two_rpow, three_add_sqrt_five_div_two_rpow, mul_neg]

/-- Representation of the Fibonacci hyperbolic cosine in terms of powers of the golden ratio:
`cFh x = (φ ^ (2 * x + 1) + φ ^ (-(2 * x + 1))) / √5`. -/
theorem cFh_eq_goldenRatio (x : ℝ) :
    cFh x = (goldenRatio ^ (2 * x + 1) + goldenRatio ^ (-(2 * x + 1))) / Real.sqrt 5 := by
  rw [cFh_def, three_add_sqrt_five_div_two_rpow, three_add_sqrt_five_div_two_rpow]
  have h1 : 2 * (x + 1 / 2) = 2 * x + 1 := by ring
  have h2 : 2 * -(x + 1 / 2) = -(2 * x + 1) := by ring
  rw [h1, h2]

/-- Representation of the Fibonacci hyperbolic sine via the classical hyperbolic sine:
`sFh x = (2 / √5) * sinh (2 * x * log φ)`. -/
theorem sFh_eq_sinh (x : ℝ) :
    sFh x = (2 / Real.sqrt 5) * Real.sinh (2 * x * Real.log goldenRatio) := by
  rw [sFh_eq_goldenRatio, Real.rpow_def_of_pos goldenRatio_pos,
    Real.rpow_def_of_pos goldenRatio_pos, Real.sinh_eq]
  have h1 : Real.log goldenRatio * (2 * x) = 2 * x * Real.log goldenRatio := by ring
  have h2 : Real.log goldenRatio * -(2 * x) = -(2 * x * Real.log goldenRatio) := by ring
  rw [h1, h2]
  ring

/-- Representation of the Fibonacci hyperbolic cosine via the classical hyperbolic cosine:
`cFh x = (2 / √5) * cosh ((2 * x + 1) * log φ)`. -/
theorem cFh_eq_cosh (x : ℝ) :
    cFh x = (2 / Real.sqrt 5) * Real.cosh ((2 * x + 1) * Real.log goldenRatio) := by
  rw [cFh_eq_goldenRatio, Real.rpow_def_of_pos goldenRatio_pos,
    Real.rpow_def_of_pos goldenRatio_pos, Real.cosh_eq]
  have h1 : Real.log goldenRatio * (2 * x + 1) = (2 * x + 1) * Real.log goldenRatio := by ring
  have h2 : Real.log goldenRatio * -(2 * x + 1) = -((2 * x + 1) * Real.log goldenRatio) := by ring
  rw [h1, h2]
  ring

/-- Integer-argument specialization relating `sFh k` to `Real.sinh (2 * k * log φ)`. -/
theorem sFh_intCast (k : ℤ) :
    sFh k = (2 / Real.sqrt 5) * Real.sinh (2 * k * Real.log goldenRatio) :=
  sFh_eq_sinh k

/-- Integer-argument specialization relating `cFh k` to `Real.cosh ((2 * k + 1) * log φ)`. -/
theorem cFh_intCast (k : ℤ) :
    cFh k = (2 / Real.sqrt 5) * Real.cosh ((2 * k + 1) * Real.log goldenRatio) :=
  cFh_eq_cosh k

/-- The Fibonacci hyperbolic sine vanishes at `0`. -/
@[simp, grind =]
theorem sFh_zero : sFh 0 = 0 := by
  simp [sFh_def]

/-- At any natural number `k`, the Fibonacci hyperbolic sine equals the even-indexed Fibonacci
number `Nat.fib (2 * k)`. -/
@[simp, grind =]
theorem sFh_natCast (k : ℕ) : sFh k = (Nat.fib (2 * k) : ℝ) := by
  rw [sFh_eq_goldenRatio, Real.rpow_neg goldenRatio_pos.le,
    show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
    ← inv_pow, inv_goldenRatio, pow_mul (-goldenConj) 2 k, neg_sq, ← pow_mul, ← coe_fib_eq]

/-- At any natural number `k`, the Fibonacci hyperbolic cosine equals the odd-indexed Fibonacci
number `Nat.fib (2 * k + 1)`. -/
@[simp, grind =]
theorem cFh_natCast (k : ℕ) : cFh k = (Nat.fib (2 * k + 1) : ℝ) := by
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [cFh_eq_goldenRatio, Real.rpow_neg goldenRatio_pos.le,
    show 2 * (k : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
    ← inv_pow, inv_goldenRatio, hodd.neg_pow, ← sub_eq_add_neg, ← coe_fib_eq]

/-- The Fibonacci hyperbolic sine is an odd function on `ℝ`. -/
theorem sFh_neg (x : ℝ) : sFh (-x) = -sFh x := by
  rw [sFh_def, sFh_def, neg_neg]
  ring

/-- The Fibonacci hyperbolic cosine is strictly positive everywhere on `ℝ`. -/
theorem cFh_pos (x : ℝ) : 0 < cFh x := by
  rw [cFh_eq_cosh]
  have hcosh : 0 < Real.cosh ((2 * x + 1) * Real.log goldenRatio) := Real.cosh_pos _
  positivity

/-- The Fibonacci hyperbolic sine is strictly positive on `(0, ∞)`. -/
theorem sFh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < sFh x := by
  rw [sFh_eq_sinh, Real.sinh_eq]
  have hlog : 0 < Real.log goldenRatio := Real.log_pos one_lt_goldenRatio
  have ht : 0 < 2 * x * Real.log goldenRatio := by positivity
  have hexp : Real.exp (-(2 * x * Real.log goldenRatio)) <
      Real.exp (2 * x * Real.log goldenRatio) := Real.exp_lt_exp.mpr (by linarith)
  have hsinh : 0 < (Real.exp (2 * x * Real.log goldenRatio) -
      Real.exp (-(2 * x * Real.log goldenRatio))) / 2 := by linarith
  positivity

/-- The Fibonacci hyperbolic sine is nonzero at every nonzero real argument. -/
theorem sFh_ne_zero {x : ℝ} (hx : x ≠ 0) : sFh x ≠ 0 := by
  rcases hx.lt_or_gt with hlt | hgt
  · have hpos : 0 < sFh (-x) := sFh_pos_of_pos (neg_pos.mpr hlt)
    rw [sFh_neg] at hpos
    linarith
  · exact (sFh_pos_of_pos hgt).ne'

/-! ### Chebyshev polynomial evaluations at `-3 / 2` -/

private lemma coe_int_negOnePow_natCast (n : ℕ) :
    (((n : ℤ).negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, Int.cast_neg, ih, pow_succ]
    ring

/-- Evaluating the `n`-th Chebyshev polynomial of the first kind at `-3 / 2` gives
`(-1) ^ n * (Nat.lucas (2 * n) / 2)`. -/
theorem chebyshevT_eval_neg_three_halves (n : ℕ) :
    (T ℝ n).eval (-3 / 2) = (-1) ^ n * ((Nat.lucas (2 * n) : ℝ) / 2) := by
  rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, T_eval_neg, T_eval_three_halves,
    coe_int_negOnePow_natCast]

/-- Evaluating the `n`-th Chebyshev polynomial of the second kind at `-3 / 2` gives
`(-1) ^ n * Nat.fib (2 * n + 2)`. -/
theorem chebyshevU_eval_neg_three_halves (n : ℕ) :
    (U ℝ n).eval (-3 / 2) = (-1) ^ n * (Nat.fib (2 * n + 2) : ℝ) := by
  rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, U_eval_neg, U_eval_three_halves,
    coe_int_negOnePow_natCast]

/-! ### Effective resistance on the four-nearest-neighbor cycle graph -/

/-- The cycle-resistance constant
`C_N = (1 + ((3 - √5) / 2) ^ N) * (1 - ((3 - √5) / 2) ^ N)⁻¹` associated with the `N`-cycle graph
with four nearest neighbors. -/
noncomputable def cycleResistanceConst (N : ℕ) : ℝ :=
  (1 + ((3 - Real.sqrt 5) / 2) ^ N) * (1 - ((3 - Real.sqrt 5) / 2) ^ N)⁻¹

/-- Explicit defining formula for `cycleResistanceConst`. -/
theorem cycleResistanceConst_def (N : ℕ) :
    cycleResistanceConst N =
      (1 + ((3 - Real.sqrt 5) / 2) ^ N) * (1 - ((3 - Real.sqrt 5) / 2) ^ N)⁻¹ :=
  rfl

private lemma three_sub_sqrt_five_div_two_eq_goldenConj_sq :
    (3 - Real.sqrt 5) / 2 = goldenConj ^ 2 := by
  rw [goldenConj_sq, goldenConj]
  ring

private lemma three_sub_sqrt_five_div_two_bounds :
    0 < (3 - Real.sqrt 5) / 2 ∧ (3 - Real.sqrt 5) / 2 < 1 := by
  rw [three_sub_sqrt_five_div_two_eq_goldenConj_sq]
  refine ⟨sq_pos_of_ne_zero goldenConj_ne_zero, ?_⟩
  nlinarith [goldenConj_neg, neg_one_lt_goldenConj]

/-- For every `1 ≤ N`, the cycle-resistance constant `cycleResistanceConst N` is strictly
positive. -/
theorem cycleResistanceConst_pos {N : ℕ} (hN : 1 ≤ N) : 0 < cycleResistanceConst N := by
  rw [cycleResistanceConst_def]
  obtain ⟨hq0, hq1⟩ := three_sub_sqrt_five_div_two_bounds
  have hpow0 : 0 < ((3 - Real.sqrt 5) / 2) ^ N := pow_pos hq0 N
  have hpow1 : ((3 - Real.sqrt 5) / 2) ^ N < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hsub : 0 < 1 - ((3 - Real.sqrt 5) / 2) ^ N := sub_pos.mpr hpow1
  positivity

/-- For every `1 ≤ N`, the cycle-resistance constant `cycleResistanceConst N` is nonzero. -/
theorem cycleResistanceConst_ne_zero {N : ℕ} (hN : 1 ≤ N) : cycleResistanceConst N ≠ 0 :=
  (cycleResistanceConst_pos hN).ne'

private lemma coe_lucas_eq (n : ℕ) :
    (Nat.lucas n : ℝ) = goldenRatio ^ n + goldenConj ^ n := by
  suffices h : ∀ k : ℕ,
      (Nat.lucas k : ℝ) = goldenRatio ^ k + goldenConj ^ k ∧
        (Nat.lucas (k + 1) : ℝ) = goldenRatio ^ (k + 1) + goldenConj ^ (k + 1) from
    (h n).1
  intro k
  induction k with
  | zero =>
    refine ⟨by rw [Nat.lucas_zero, pow_zero, pow_zero]; norm_num, ?_⟩
    simp only [zero_add, Nat.lucas_one, Nat.cast_one, pow_one, goldenRatio, goldenConj]
    ring
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [Nat.lucas_add_two, Nat.cast_add, ih.2, ih.1, pow_succ, pow_succ,
      show m + 1 + 1 = m + 2 by rfl, pow_add, pow_add, goldenRatio_sq, goldenConj_sq]
    ring

/-- For every `1 ≤ N`, raising `cycleResistanceConst N` to the alternating integer power
`(-1) ^ N` yields `Nat.lucas N / (√5 * Nat.fib N)`. -/
theorem cycleResistanceConst_zpow_negOnePow {N : ℕ} (hN : 1 ≤ N) :
    cycleResistanceConst N ^ ((-1 : ℤ) ^ N) =
      (Nat.lucas N : ℝ) / (Real.sqrt 5 * (Nat.fib N : ℝ)) := by
  obtain ⟨hq0, hq1⟩ := three_sub_sqrt_five_div_two_bounds
  have hpow1 : ((3 - Real.sqrt 5) / 2) ^ N < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have h1sub : 1 - ((3 - Real.sqrt 5) / 2) ^ N ≠ 0 := (sub_pos.mpr hpow1).ne'
  have h1add : 1 + ((3 - Real.sqrt 5) / 2) ^ N ≠ 0 := by
    have := pow_pos hq0 N
    linarith
  have hfib_pos : (0 : ℝ) < Nat.fib N := Nat.cast_pos.mpr (Nat.fib_pos.mpr hN)
  have hden_ne : Real.sqrt 5 * (Nat.fib N : ℝ) ≠ 0 := by positivity
  have hfib_diff : Real.sqrt 5 * (Nat.fib N : ℝ) = goldenRatio ^ N - goldenConj ^ N := by
    rw [coe_fib_eq, mul_div_cancel₀ _ (by positivity)]
  have hprod : goldenRatio ^ N * goldenConj ^ N = (-1 : ℝ) ^ N := by
    rw [← mul_pow, goldenRatio_mul_goldenConj]
  have hqpow : ((3 - Real.sqrt 5) / 2) ^ N = goldenConj ^ N * goldenConj ^ N := by
    rw [three_sub_sqrt_five_div_two_eq_goldenConj_sq, ← pow_mul, two_mul, pow_add]
  have hφ_ne : goldenRatio ^ N ≠ 0 := pow_ne_zero N goldenRatio_ne_zero
  have hmul_add : goldenRatio ^ N * (1 + ((3 - Real.sqrt 5) / 2) ^ N) =
      goldenRatio ^ N + (-1 : ℝ) ^ N * goldenConj ^ N := by
    rw [hqpow, mul_add, mul_one, ← mul_assoc, hprod]
  have hmul_sub : goldenRatio ^ N * (1 - ((3 - Real.sqrt 5) / 2) ^ N) =
      goldenRatio ^ N - (-1 : ℝ) ^ N * goldenConj ^ N := by
    rw [hqpow, mul_sub, mul_one, ← mul_assoc, hprod]
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hz : (-1 : ℤ) ^ N = 1 := hEven.neg_one_pow
    have hr : (-1 : ℝ) ^ N = 1 := hEven.neg_one_pow
    rw [hz, zpow_one, cycleResistanceConst_def, ← div_eq_mul_inv, div_eq_div_iff h1sub hden_ne,
      coe_lucas_eq, hfib_diff]
    apply mul_left_cancel₀ hφ_ne
    calc
      goldenRatio ^ N * ((1 + ((3 - Real.sqrt 5) / 2) ^ N) * (goldenRatio ^ N - goldenConj ^ N))
        = (goldenRatio ^ N * (1 + ((3 - Real.sqrt 5) / 2) ^ N)) *
            (goldenRatio ^ N - goldenConj ^ N) := by ring
      _ = (goldenRatio ^ N + goldenConj ^ N) * (goldenRatio ^ N - goldenConj ^ N) := by
          rw [hmul_add, hr, one_mul]
      _ = (goldenRatio ^ N + goldenConj ^ N) *
            (goldenRatio ^ N * (1 - ((3 - Real.sqrt 5) / 2) ^ N)) := by
          rw [hmul_sub, hr, one_mul]
      _ = goldenRatio ^ N *
            ((goldenRatio ^ N + goldenConj ^ N) * (1 - ((3 - Real.sqrt 5) / 2) ^ N)) := by ring
  · have hz : (-1 : ℤ) ^ N = -1 := hOdd.neg_one_pow
    have hr : (-1 : ℝ) ^ N = -1 := hOdd.neg_one_pow
    rw [hz, zpow_neg_one, cycleResistanceConst_def, mul_inv_rev, inv_inv, ← div_eq_mul_inv,
      div_eq_div_iff h1add hden_ne, coe_lucas_eq, hfib_diff]
    apply mul_left_cancel₀ hφ_ne
    calc
      goldenRatio ^ N * ((1 - ((3 - Real.sqrt 5) / 2) ^ N) * (goldenRatio ^ N - goldenConj ^ N))
        = (goldenRatio ^ N * (1 - ((3 - Real.sqrt 5) / 2) ^ N)) *
            (goldenRatio ^ N - goldenConj ^ N) := by ring
      _ = (goldenRatio ^ N + goldenConj ^ N) * (goldenRatio ^ N - goldenConj ^ N) := by
          rw [hmul_sub, hr]; ring
      _ = (goldenRatio ^ N + goldenConj ^ N) *
            (goldenRatio ^ N * (1 + ((3 - Real.sqrt 5) / 2) ^ N)) := by
          rw [hmul_add, hr]; ring
      _ = goldenRatio ^ N *
            ((goldenRatio ^ N + goldenConj ^ N) * (1 + ((3 - Real.sqrt 5) / 2) ^ N)) := by ring

/-- Trigonometric spectral representation of the two-point effective resistance at lattice distance
`ℓ` on the `N`-cycle graph with four nearest neighbors. -/
noncomputable def cycleFourNeighborTrigResistance (N ℓ : ℕ) : ℝ :=
  (1 / 5 : ℝ) * ℓ * (1 - (ℓ : ℝ) / N) +
    (4 / (5 * (N : ℝ))) * ∑ j ∈ Finset.Ico 1 N,
      Real.sin (j * ℓ * Real.pi / N) ^ 2 / (5 * (1 - (4 / 5 : ℝ) * Real.sin (j * Real.pi / N) ^ 2))

/-- Explicit defining formula for `cycleFourNeighborTrigResistance`. -/
theorem cycleFourNeighborTrigResistance_def (N ℓ : ℕ) :
    cycleFourNeighborTrigResistance N ℓ =
      (1 / 5 : ℝ) * ℓ * (1 - (ℓ : ℝ) / N) +
        (4 / (5 * (N : ℝ))) * ∑ j ∈ Finset.Ico 1 N,
          Real.sin (j * ℓ * Real.pi / N) ^ 2 /
            (5 * (1 - (4 / 5 : ℝ) * Real.sin (j * Real.pi / N) ^ 2)) :=
  rfl

/-- Closed-form Fibonacci representation of the two-point effective resistance at lattice distance
`ℓ` on the `N`-cycle graph with four nearest neighbors. -/
noncomputable def cycleFourNeighborFibResistance (N ℓ : ℕ) : ℝ :=
  (1 / 5 : ℝ) * ℓ * (1 - (ℓ : ℝ) / N) +
    (-1) ^ (ℓ + 1) * ((Nat.fib ℓ : ℝ) ^ 2 / Real.sqrt 5) *
      cycleResistanceConst N ^ ((-1 : ℤ) ^ N) +
    (-1) ^ ℓ * ((Nat.fib (2 * ℓ) : ℝ) / 5)

/-- Explicit defining formula for `cycleFourNeighborFibResistance`. -/
theorem cycleFourNeighborFibResistance_def (N ℓ : ℕ) :
    cycleFourNeighborFibResistance N ℓ =
      (1 / 5 : ℝ) * ℓ * (1 - (ℓ : ℝ) / N) +
        (-1) ^ (ℓ + 1) * ((Nat.fib ℓ : ℝ) ^ 2 / Real.sqrt 5) *
          cycleResistanceConst N ^ ((-1 : ℤ) ^ N) +
        (-1) ^ ℓ * ((Nat.fib (2 * ℓ) : ℝ) / 5) :=
  rfl

private lemma chebyshevT_eval_neg_three_halves_ne_one {N : ℕ} (hN : 1 ≤ N) :
    (T ℝ N).eval (-3 / 2) ≠ 1 := by
  rw [chebyshevT_eval_neg_three_halves]
  have hlucas_ge : 3 ≤ Nat.lucas (2 * N) := by
    have hmono := Nat.lucas_strictMonoOn.monotoneOn
      (show (1 : ℕ) ≤ 2 by omega) (show (1 : ℕ) ≤ 2 * N by omega) (by omega)
    rwa [Nat.lucas_two] at hmono
  have hge_real : (3 : ℝ) ≤ (Nat.lucas (2 * N) : ℝ) := by exact_mod_cast hlucas_ge
  rcases Nat.even_or_odd N with hEven | hOdd
  · rw [hEven.neg_one_pow]
    linarith
  · rw [hOdd.neg_one_pow]
    linarith

private lemma sum_cos_div_neg_five_halves_add_two_sin_sq {N r : ℕ} (hN : 1 ≤ N) (hr : r ≤ N) :
    (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
        Real.cos (2 * (j * r * Real.pi / N)) /
          (-5 / 2 + 2 * Real.sin (Real.pi * j / N) ^ 2) =
      ((U ℝ ((N : ℤ) - r - 1)).eval (-3 / 2) +
          (U ℝ ((r : ℤ) - 1)).eval (-3 / 2)) /
        ((T ℝ N).eval (-3 / 2) - 1) := by
  have hT_real : (T ℝ N).eval (-3 / 2) ≠ 1 :=
    chebyshevT_eval_neg_three_halves_ne_one hN
  have hT_complex : (T ℂ N).eval (((-5 / 2 : ℝ) : ℂ) + 1) ≠ 1 := by
    rw [show ((-5 / 2 : ℝ) : ℂ) + 1 = ((-3 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← complex_ofReal_eval_T]
    exact_mod_cast hT_real
  have hres := congrArg Complex.re (sum_circle_resolvent hN hr hT_complex)
  have hlhs : ((1 / (N : ℂ)) * ∑ j ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (j * r : ℝ) / N) /
        (((-5 / 2 : ℝ) : ℂ) + 2 * (Real.sin (Real.pi * j / N) : ℂ) ^ 2)).re =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
        Real.cos (2 * (j * r * Real.pi / N)) /
          (-5 / 2 + 2 * Real.sin (Real.pi * j / N) ^ 2) := by
    rw [show (1 / (N : ℂ)) = ((1 / (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    refine congrArg ((1 / (N : ℝ)) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hden : ((-5 / 2 : ℝ) : ℂ) + 2 * (Real.sin (Real.pi * j / N) : ℂ) ^ 2 =
        ((-5 / 2 + 2 * Real.sin (Real.pi * j / N) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hnum : 2 * (Real.pi : ℂ) * Complex.I * (j * r : ℝ) / N =
        ((2 * (j * r * Real.pi / N) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hden, hnum, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
  have hrhs : (((U ℂ ((N : ℤ) - r - 1)).eval (((-5 / 2 : ℝ) : ℂ) + 1) +
        (U ℂ ((r : ℤ) - 1)).eval (((-5 / 2 : ℝ) : ℂ) + 1)) /
        ((T ℂ N).eval (((-5 / 2 : ℝ) : ℂ) + 1) - 1)).re =
      ((U ℝ ((N : ℤ) - r - 1)).eval (-3 / 2) +
          (U ℝ ((r : ℤ) - 1)).eval (-3 / 2)) /
        ((T ℝ N).eval (-3 / 2) - 1) := by
    rw [show ((-5 / 2 : ℝ) : ℂ) + 1 = ((-3 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← complex_ofReal_eval_U, ← complex_ofReal_eval_U, ← complex_ofReal_eval_T]
    norm_cast
  rwa [hlhs, hrhs] at hres

/-- Closed-form evaluation of the cycle-resistance finite trigonometric sum in terms of Chebyshev
polynomials of the first and second kinds at `-3 / 2` (`1 ≤ N`, `ℓ ≤ N`). -/
theorem sum_sin_sq_div_one_sub_four_fifths_sin_sq_eq_chebyshev {N ℓ : ℕ} (hN : 1 ≤ N)
    (hℓ : ℓ ≤ N) :
    (4 / (5 * (N : ℝ))) * ∑ j ∈ Finset.Ico 1 N,
        Real.sin (j * ℓ * Real.pi / N) ^ 2 / (1 - (4 / 5 : ℝ) * Real.sin (j * Real.pi / N) ^ 2) =
      ((U ℝ ((N : ℤ) - ℓ - 1)).eval (-3 / 2) +
          (U ℝ ((ℓ : ℤ) - 1)).eval (-3 / 2) -
          (U ℝ ((N : ℤ) - 1)).eval (-3 / 2)) /
        ((T ℝ N).eval (-3 / 2) - 1) := by
  have h1 := sum_cos_div_neg_five_halves_add_two_sin_sq hN hℓ
  have h0 := sum_cos_div_neg_five_halves_add_two_sin_sq hN (Nat.zero_le N)
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, sub_zero, zero_sub,
    U_neg_one, Polynomial.eval_zero, add_zero] at h0
  have hsub := congrArg₂ (· - ·) h1 h0
  rw [← mul_sub, ← Finset.sum_sub_distrib, ← sub_div] at hsub
  rw [← hsub]
  have hrange : ∑ j ∈ Finset.Ico 1 N,
        Real.sin (j * ℓ * Real.pi / N) ^ 2 / (1 - (4 / 5 : ℝ) * Real.sin (j * Real.pi / N) ^ 2) =
      ∑ j ∈ Finset.range N,
        Real.sin (j * ℓ * Real.pi / N) ^ 2 /
          (1 - (4 / 5 : ℝ) * Real.sin (j * Real.pi / N) ^ 2) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
    simp
  rw [hrange, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcos : Real.cos (2 * (j * ℓ * Real.pi / N)) - 1 =
      -2 * Real.sin (j * ℓ * Real.pi / N) ^ 2 := by
    rw [Real.cos_two_mul']
    have hsq := Real.sin_sq_add_cos_sq (j * ℓ * Real.pi / N)
    linarith
  have hsin_le : Real.sin (j * Real.pi / N) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hden1 : 1 - (4 / 5 : ℝ) * Real.sin (j * Real.pi / N) ^ 2 ≠ 0 := by linarith
  have hden2 : -5 / 2 + 2 * Real.sin (Real.pi * j / N) ^ 2 =
      (-5 / 2) * (1 - (4 / 5 : ℝ) * Real.sin (j * Real.pi / N) ^ 2) := by
    rw [show Real.pi * (j : ℝ) / N = j * Real.pi / N by ring]
    ring
  rw [← sub_div, hcos, hden2]
  field_simp [hden1]
  ring

private lemma chebyshevU_sub_one_eval_neg_three_halves (k : ℕ) :
    (U ℝ ((k : ℤ) - 1)).eval (-3 / 2) =
      (-1) ^ (k + 1) * (Nat.fib (2 * k) : ℝ) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.cast_succ, add_sub_cancel_right, chebyshevU_eval_neg_three_halves,
      show 2 * (m + 1) = 2 * m + 2 by ring, pow_succ, pow_succ]
    ring

private lemma binet_resistance_algebra {w z u v ε₁ ε₂ : ℝ}
    (hwz : w * z = ε₁) (huv : u * v = ε₂) (he1 : ε₁ ^ 2 = 1) (he2 : ε₂ ^ 2 = 1)
    (hwu_ne : w * u - z * v ≠ 0) :
    (1 / 5 : ℝ) *
        ((-ε₁ * ((w ^ 2 - z ^ 2) / Real.sqrt 5) +
            -ε₂ * ((u ^ 2 - v ^ 2) / Real.sqrt 5) -
            -(ε₁ * ε₂) * ((w ^ 2 * u ^ 2 - z ^ 2 * v ^ 2) / Real.sqrt 5)) /
          (ε₁ * ε₂ * ((w ^ 2 * u ^ 2 + z ^ 2 * v ^ 2) / 2) - 1)) =
      -ε₂ * (((u - v) / Real.sqrt 5) ^ 2 / Real.sqrt 5) *
          ((w * u + z * v) / (w * u - z * v)) +
        ε₂ * (((u ^ 2 - v ^ 2) / Real.sqrt 5) / 5) := by
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hden_T : ε₁ * ε₂ * ((w ^ 2 * u ^ 2 + z ^ 2 * v ^ 2) / 2) - 1 =
      ε₁ * ε₂ * (w * u - z * v) ^ 2 / 2 := by
    linear_combination ε₂ * u * v * (ε₁ * hwz + he1) + (ε₂ * huv + he2)
  have he1_ne : ε₁ ≠ 0 := fun h0 ↦ by rw [h0] at he1; norm_num at he1
  have he2_ne : ε₂ ≠ 0 := fun h0 ↦ by rw [h0] at he2; norm_num at he2
  have hnum1 :
      -ε₁ * (w ^ 2 - z ^ 2) - ε₂ * (u ^ 2 - v ^ 2) +
          ε₁ * ε₂ * (w ^ 2 * u ^ 2 - z ^ 2 * v ^ 2) =
        ε₁ * ε₂ * (w * u - z * v) * ((u - v) * (w - z)) := by
    linear_combination
      ε₁ * (w ^ 2 - z ^ 2) * (ε₂ * huv + he2) +
      ε₂ * (u ^ 2 - v ^ 2) * (ε₁ * hwz + he1)
  have hnum2 :
      -ε₂ * (u - v) ^ 2 * (w * u + z * v) + ε₂ * (u ^ 2 - v ^ 2) * (w * u - z * v) =
        2 * ((u - v) * (w - z)) := by
    linear_combination 2 * (u - v) * (w - z) * (ε₂ * huv + he2)
  have hlhs :
      (1 / 5 : ℝ) *
          ((-ε₁ * ((w ^ 2 - z ^ 2) / Real.sqrt 5) +
              -ε₂ * ((u ^ 2 - v ^ 2) / Real.sqrt 5) -
              -(ε₁ * ε₂) * ((w ^ 2 * u ^ 2 - z ^ 2 * v ^ 2) / Real.sqrt 5)) /
            (ε₁ * ε₂ * ((w ^ 2 * u ^ 2 + z ^ 2 * v ^ 2) / 2) - 1)) =
        2 * ((u - v) * (w - z)) / (5 * Real.sqrt 5 * (w * u - z * v)) := by
    have hnum_div :
        -ε₁ * ((w ^ 2 - z ^ 2) / Real.sqrt 5) +
            -ε₂ * ((u ^ 2 - v ^ 2) / Real.sqrt 5) -
            -(ε₁ * ε₂) * ((w ^ 2 * u ^ 2 - z ^ 2 * v ^ 2) / Real.sqrt 5) =
          (ε₁ * ε₂ * (w * u - z * v) * ((u - v) * (w - z))) / Real.sqrt 5 := by
      rw [← hnum1]
      ring
    rw [hnum_div, hden_T]
    field_simp [hs5, he1_ne, he2_ne, hwu_ne]
  have hrhs :
      -ε₂ * (((u - v) / Real.sqrt 5) ^ 2 / Real.sqrt 5) *
            ((w * u + z * v) / (w * u - z * v)) +
          ε₂ * (((u ^ 2 - v ^ 2) / Real.sqrt 5) / 5) =
        2 * ((u - v) * (w - z)) / (5 * Real.sqrt 5 * (w * u - z * v)) := by
    have hstep :
        -ε₂ * (((u - v) / Real.sqrt 5) ^ 2 / Real.sqrt 5) *
              ((w * u + z * v) / (w * u - z * v)) +
            ε₂ * (((u ^ 2 - v ^ 2) / Real.sqrt 5) / 5) =
          (-ε₂ * (u - v) ^ 2 * (w * u + z * v) + ε₂ * (u ^ 2 - v ^ 2) * (w * u - z * v)) /
            (5 * Real.sqrt 5 * (w * u - z * v)) := by
      clear hwz huv he1 he2 hden_T he1_ne he2_ne hnum1 hnum2 hlhs
      have huw_ne : u * w - v * z ≠ 0 := by rwa [mul_comm u w, mul_comm v z]
      rw [div_pow, hs5_sq]
      field_simp [hs5, hwu_ne, huw_ne]
    rw [hstep, hnum2]
  rw [hlhs, hrhs]

/-- Unconditional equality between the finite trigonometric sum formula and the Fibonacci closed
form for the two-point effective resistance on the `N`-cycle graph with four nearest neighbors
(`1 ≤ N`, `ℓ ≤ N`). -/
theorem cycleFourNeighborTrigResistance_eq_fibResistance {N ℓ : ℕ} (hN : 1 ≤ N) (hℓ : ℓ ≤ N) :
    cycleFourNeighborTrigResistance N ℓ = cycleFourNeighborFibResistance N ℓ := by
  rw [cycleFourNeighborTrigResistance_def, cycleFourNeighborFibResistance_def]
  have hpull : (4 / (5 * (N : ℝ))) * ∑ j ∈ Finset.Ico 1 N,
        Real.sin (j * ℓ * Real.pi / N) ^ 2 /
          (5 * (1 - (4 / 5 : ℝ) * Real.sin (j * Real.pi / N) ^ 2)) =
      (1 / 5 : ℝ) * ((4 / (5 * (N : ℝ))) * ∑ j ∈ Finset.Ico 1 N,
        Real.sin (j * ℓ * Real.pi / N) ^ 2 /
          (1 - (4 / 5 : ℝ) * Real.sin (j * Real.pi / N) ^ 2)) := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiv (a b : ℝ) : a / (5 * b) = (1 / 5 : ℝ) * (a / b) := by
      rw [mul_comm (5 : ℝ) b, ← div_div, div_eq_mul_one_div]
      ring
    rw [hdiv (Real.sin _ ^ 2)]
    ring
  rw [hpull, sum_sin_sq_div_one_sub_four_fifths_sin_sq_eq_chebyshev hN hℓ,
    cycleResistanceConst_zpow_negOnePow hN]
  have hsub_cast : (N : ℤ) - (ℓ : ℤ) = ((N - ℓ : ℕ) : ℤ) := (Nat.cast_sub hℓ).symm
  rw [hsub_cast, chebyshevU_sub_one_eval_neg_three_halves (N - ℓ),
    chebyshevU_sub_one_eval_neg_three_halves ℓ,
    chebyshevU_sub_one_eval_neg_three_halves N, chebyshevT_eval_neg_three_halves N]
  set w : ℝ := goldenRatio ^ (N - ℓ)
  set z : ℝ := goldenConj ^ (N - ℓ)
  set u : ℝ := goldenRatio ^ ℓ
  set v : ℝ := goldenConj ^ ℓ
  set ε₁ : ℝ := (-1 : ℝ) ^ (N - ℓ)
  set ε₂ : ℝ := (-1 : ℝ) ^ ℓ
  have hwz : w * z = ε₁ := by
    dsimp only [w, z, ε₁]
    rw [← mul_pow, goldenRatio_mul_goldenConj]
  have huv : u * v = ε₂ := by
    dsimp only [u, v, ε₂]
    rw [← mul_pow, goldenRatio_mul_goldenConj]
  have he1 : ε₁ ^ 2 = 1 := by
    dsimp only [ε₁]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have he2 : ε₂ ^ 2 = 1 := by
    dsimp only [ε₂]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hN_split : N - ℓ + ℓ = N := Nat.sub_add_cancel hℓ
  have hεN : (-1 : ℝ) ^ N = ε₁ * ε₂ := by
    rw [← hN_split, pow_add]
  have hφN : goldenRatio ^ N = w * u := by
    rw [← hN_split, pow_add]
  have hψN : goldenConj ^ N = z * v := by
    rw [← hN_split, pow_add]
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  have hf_sub : (Nat.fib (2 * (N - ℓ)) : ℝ) = (w ^ 2 - z ^ 2) / Real.sqrt 5 := by
    rw [coe_fib_eq, mul_comm 2 (N - ℓ), pow_mul, pow_mul]
  have hf_ℓ : (Nat.fib (2 * ℓ) : ℝ) = (u ^ 2 - v ^ 2) / Real.sqrt 5 := by
    rw [coe_fib_eq, mul_comm 2 ℓ, pow_mul, pow_mul]
  have hf_N2 : (Nat.fib (2 * N) : ℝ) = (w ^ 2 * u ^ 2 - z ^ 2 * v ^ 2) / Real.sqrt 5 := by
    rw [coe_fib_eq, mul_comm 2 N, pow_mul, pow_mul, hφN, hψN]
    ring
  have hL_N2 : (Nat.lucas (2 * N) : ℝ) = w ^ 2 * u ^ 2 + z ^ 2 * v ^ 2 := by
    rw [coe_lucas_eq, mul_comm 2 N, pow_mul, pow_mul, hφN, hψN]
    ring
  have hf1_ℓ : (Nat.fib ℓ : ℝ) = (u - v) / Real.sqrt 5 := coe_fib_eq ℓ
  have hf1_N : Real.sqrt 5 * (Nat.fib N : ℝ) = w * u - z * v := by
    rw [coe_fib_eq, mul_div_cancel₀ _ hs5, hφN, hψN]
  have hL1_N : (Nat.lucas N : ℝ) = w * u + z * v := by
    rw [coe_lucas_eq, hφN, hψN]
  have hwu_ne : w * u - z * v ≠ 0 := by
    rw [← hf1_N]
    have hfpos : (0 : ℝ) < Nat.fib N := Nat.cast_pos.mpr (Nat.fib_pos.mpr hN)
    positivity
  rw [hf_sub, hf_ℓ, hf_N2, hL_N2, hf1_ℓ, hf1_N, hL1_N,
    show (-1 : ℝ) ^ (N - ℓ + 1) = -ε₁ by dsimp only [ε₁]; rw [pow_succ]; ring,
    show (-1 : ℝ) ^ (ℓ + 1) = -ε₂ by dsimp only [ε₂]; rw [pow_succ]; ring,
    show (-1 : ℝ) ^ (N + 1) = -(ε₁ * ε₂) by rw [pow_succ, hεN]; ring,
    hεN]
  have hmain := binet_resistance_algebra hwz huv he1 he2 hwu_ne
  linarith

end Papers.arxiv_2403_12516
