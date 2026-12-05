module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lejla Smajlović, Zenan Šabanac, Lamija
   Šćeta, "Relations between Chebyshev, Fibonacci and Lucas polynomials via trigonometric sums",
   arXiv:2403.12516, https://arxiv.org/abs/2403.12516. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12516.Preliminaries

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Main Theorems: Fibonacci–Lucas–Chebyshev Ratios and Cycle-Resistance Identities

This module formalizes the two main theorems and the Chebyshev functional corollary of Smajlović,
Šabanac, and Šćeta, *Relations between Chebyshev, Fibonacci and Lucas polynomials via trigonometric
sums* (`arXiv:2403.12516v1`, Sections 1 and 4):

1. **Theorem 1.1**: For every integer $1 \le n$ and every nonzero real $x \ne 0$,
   connecting the logarithmic derivatives of the trigonometric quadratic product factorizations of
   $F_n(x)$ and $L_n(x)$ with the discrete-circle resolvent kernel sums (`\label{sum1}` and
   `\label{sum0}` at $\beta = 1/2$) yields the two rational polynomial identities
   $$
     \frac{L_n(2x)}{4x(x^2 + 1) F_n(2x)}
       = \frac{U_{n-1}(2x^2 + 1)}{T_n(2x^2 + 1) + (-1)^{n-1}}, \qquad
     \frac{F_n(2x)}{x L_n(2x)}
       = \frac{U_{n-1}(2x^2 + 1)}{T_n(2x^2 + 1) + (-1)^n},
   $$
   formalized as `fibonacci_lucas_chebyshev_ratio_one` (`(1.3)`) and
   `fibonacci_lucas_chebyshev_ratio_two` (`(1.4)`), together with the intermediate trigonometric
   sum evaluations from Section 4.1.
2. **Corollary 1.2**: The functional relation between Chebyshev polynomials at $x$ and $2x^2 - 1$,
   repaired with the factor $-2$ (`chebyshev_functional_rel`, `chebyshev_functional_rel_real`; see
   `Source discrepancies`):
   $$
     T_n(x)\bigl(1 - T_n(2x^2 - 1)\bigr) = -2x(x^2 - 1) U_{n-1}(x) U_{n-1}(2x^2 - 1).
   $$
3. **Theorem 1.3**: For $1 \le N$ and $\ell \le N$, comparing the
   spectral and closed-form expressions for the effective resistance on $C_N(1, 2)$ yields
   $$
     \frac{F_{2N - 2\ell} + (-1)^N F_{2\ell} + (-1)^{\ell + 1} F_{2N}}
          {\frac{1}{2} L_{2N} - (-1)^N}
       = \sqrt{5} F_\ell^2 C_N^{(-1)^N} - F_{2\ell},
   $$
   formalized as `fibonacci_lucas_cycle_resistance_identity`.

## Main declarations

* `sum_inv_half_sq_add_two_sin_sq_two_mul_eq_fib_lucas`,
  `half_sum_inv_half_sq_add_two_sin_sq_two_mul_eq_fib_lucas`,
  `half_sum_inv_half_sq_add_two_sin_sq_two_mul_eq_chebyshev`: intermediate
  trigonometric sums in Section 4.1.
* `chebyshevT_two_mul_sq_add_one_add_negOnePow_ne_zero`: strict positivity and nonvanishing of
  `T_n(2x^2 + 1) ± 1` for `1 ≤ n` and `x ≠ 0`.
* `fibonacci_lucas_chebyshev_ratio_one`, `fibonacci_lucas_chebyshev_ratio_two`: Theorem 1.1
  (`\label{th1}`, equations `\label{F1}` and `\label{F2}`).
* `chebyshev_functional_rel`, `chebyshev_functional_rel_real`: Corollary 1.2 (repaired with factor
  `-2`).
* `fibonacci_lucas_cycle_resistance_identity`: Theorem 1.3 (`\label{th2}`, equation
  `\label{newid1}`).

## Source correspondence

* Section 1 (`arXiv:2403.12516v1`, lines 140–176):
  * Theorem 1.1 (`\label{th1}`, `(1.3)` `\label{F1}` and `(1.4)` `\label{F2}`):
    `fibonacci_lucas_chebyshev_ratio_one`, `fibonacci_lucas_chebyshev_ratio_two`.
  * Corollary 1.2 (lines 157–162): `chebyshev_functional_rel`, `chebyshev_functional_rel_real`
    (with repaired factor `-2`; see `Source discrepancies`).
  * Theorem 1.3 (`\label{th2}`, `(1.5)` `\label{newid1}`):
    `fibonacci_lucas_cycle_resistance_identity`.
* Section 4.1 (`arXiv:2403.12516v1`, lines 422–542):
  * `\label{LF1}` (`(4.1)`): `sum_inv_half_sq_add_two_sin_sq_two_mul_eq_fib_lucas`.
  * `\label{LF2}` (`(4.2)`): `half_sum_inv_half_sq_add_two_sin_sq_two_mul_eq_fib_lucas`.
  * `\label{UT1}` (`(4.3)`): `half_sum_inv_half_sq_add_two_sin_sq_two_mul_eq_chebyshev`.
* Section 4.2 (`arXiv:2403.12516v1`, lines 544–579):
  * `\label{sumNeven}` (`(4.4)`): `sum_sin_sq_div_one_sub_four_fifths_sin_sq_eq_fib`.
  * Theorem 1.3: `fibonacci_lucas_cycle_resistance_identity`.

## Formalization Notes

* **Missing factor `-2` in Corollary 1.2 of `arXiv:2403.12516v1` (lines 157–162)**: the preprint
  writes $T_n(x)(1 - T_n(2x^2 - 1)) = x(x^2 - 1) U_{n-1}(x) U_{n-1}(2x^2 - 1)$. At $n = 1$ and
  $x = 2$, the left-hand side equals $T_1(2)(1 - T_1(7)) = 2(1 - 7) = -12$, whereas the stated
  right-hand side equals $2(2^2 - 1) U_0(2) U_0(7) = 6$. Including the factor $-2$ gives the
  valid identity $T_n(x)(1 - T_n(2x^2 - 1)) = -2x(x^2 - 1) U_{n-1}(x) U_{n-1}(2x^2 - 1)$,
  formalized in `chebyshev_functional_rel` and `chebyshev_functional_rel_real`.
-/

@[expose] public section

namespace Papers.arxiv_2403_12516

open Polynomial Polynomial.Chebyshev Real

/-! ### Logarithmic derivatives of quadratic product factorizations -/

private lemma eval_quad_prod_pos {S : Finset ℕ} (r : ℕ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    0 < (∏ j ∈ S, (X ^ 2 + C (4 * r j ^ 2))).eval x := by
  rw [eval_prod]
  refine Finset.prod_pos fun j _ ↦ ?_
  rw [eval_add, eval_pow, eval_X, eval_C]
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  positivity

private lemma eval_derivative_prod_quad_div {S : Finset ℕ} (r : ℕ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    (∏ j ∈ S, (X ^ 2 + C (4 * r j ^ 2))).derivative.eval x /
      (∏ j ∈ S, (X ^ 2 + C (4 * r j ^ 2))).eval x =
    ∑ j ∈ S, x / (x ^ 2 / 2 + 2 * r j ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, derivative_mul, eval_add,
      eval_mul, eval_mul, eval_mul]
    set P : ℝ[X] := ∏ j ∈ s, (X ^ 2 + C (4 * r j ^ 2))
    set Q : ℝ[X] := X ^ 2 + C (4 * r a ^ 2)
    have hP_ne : P.eval x ≠ 0 := (eval_quad_prod_pos r hx).ne'
    have hQ_pos : 0 < Q.eval x := by
      dsimp only [Q]
      rw [eval_add, eval_pow, eval_X, eval_C]
      have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      positivity
    have hQ_ne : Q.eval x ≠ 0 := hQ_pos.ne'
    have hQ_deriv : Q.derivative.eval x = 2 * x := by
      dsimp only [Q]
      rw [derivative_add, derivative_X_pow, derivative_C]
      simp
    have hQ_eval : Q.eval x = x ^ 2 + 4 * r a ^ 2 := by
      dsimp only [Q]
      simp
    have hden_half : x ^ 2 / 2 + 2 * r a ^ 2 ≠ 0 := by linarith
    have hterm : Q.derivative.eval x / Q.eval x = x / (x ^ 2 / 2 + 2 * r a ^ 2) := by
      rw [hQ_deriv, hQ_eval]
      field_simp [hQ_ne, hden_half]
      ring
    rw [← ih, ← hterm]
    field_simp [hQ_ne, hP_ne]

private lemma eval_derivative_X_mul_prod_quad_div {S : Finset ℕ} (r : ℕ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    (X * ∏ j ∈ S, (X ^ 2 + C (4 * r j ^ 2))).derivative.eval x /
      (X * ∏ j ∈ S, (X ^ 2 + C (4 * r j ^ 2))).eval x =
    1 / x + ∑ j ∈ S, x / (x ^ 2 / 2 + 2 * r j ^ 2) := by
  set P : ℝ[X] := ∏ j ∈ S, (X ^ 2 + C (4 * r j ^ 2))
  have hP_ne : P.eval x ≠ 0 := (eval_quad_prod_pos r hx).ne'
  rw [derivative_mul, derivative_X, eval_add, eval_mul, eval_mul, eval_mul, eval_one, eval_X,
    one_mul, ← eval_derivative_prod_quad_div r hx]
  dsimp only [P] at hP_ne ⊢
  field_simp [hx, hP_ne]

private lemma half_sq_add_two_sin_sq_ne_zero (θ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    x ^ 2 / 2 + 2 * Real.sin θ ^ 2 ≠ 0 := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  positivity

/-! ### Discrete-circle real resolvent specializations at `s = x ^ 2 / 2` -/

private lemma one_lt_chebyshevT_eval_of_one_lt {y : ℝ} (hy : 1 < y) :
    ∀ n : ℕ, 1 ≤ n → 1 < (T ℝ n).eval y ∧ (T ℝ n).eval y < (T ℝ (n + 1)).eval y
  | 0, h => by omega
  | 1, _ => by
    have hT1 : (T ℝ (1 : ℕ)).eval y = y := by
      rw [Nat.cast_one, T_one, eval_X]
    have hT2 : (T ℝ ((1 : ℕ) + 1)).eval y = 2 * y ^ 2 - 1 := by
      rw [Nat.cast_one, show ((1 : ℤ) + 1) = 2 by rfl, T_two]
      simp
    rw [hT1, hT2]
    have hy2 : 1 < y ^ 2 := by nlinarith
    exact ⟨hy, by nlinarith⟩
  | k + 2, _ => by
    obtain ⟨h1, h2⟩ := one_lt_chebyshevT_eval_of_one_lt hy (k + 1) (by omega)
    rw [show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by push_cast; ring] at h2
    have hstep : (T ℝ ((k + 2 : ℕ) + 1)).eval y =
        2 * y * (T ℝ (k + 2 : ℕ)).eval y - (T ℝ (k + 1 : ℕ)).eval y := by
      rw [show ((k + 2 : ℕ) : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) + 2 by push_cast; ring, T_add_two,
        show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by push_cast; ring]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [hstep]
    have h2y : 2 < 2 * y := by linarith
    have hprod :
        0 < 2 * y * (T ℝ (k + 2 : ℕ)).eval y - 2 * (T ℝ (k + 2 : ℕ)).eval y := by
      nlinarith
    exact ⟨by linarith, by linarith⟩

/-- For every `1 ≤ n` and every nonzero real `x ≠ 0`, `T_n(2 * x ^ 2 + 1) + (-1) ^ (n - 1) ≠ 0`
and `T_n(2 * x ^ 2 + 1) + (-1) ^ n ≠ 0`. -/
theorem chebyshevT_two_mul_sq_add_one_add_negOnePow_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ≠ 0) :
    (T ℝ n).eval (2 * x ^ 2 + 1) + (-1 : ℝ) ^ (n - 1) ≠ 0 ∧
      (T ℝ n).eval (2 * x ^ 2 + 1) + (-1 : ℝ) ^ n ≠ 0 := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hT_gt : 1 < (T ℝ n).eval (2 * x ^ 2 + 1) :=
    (one_lt_chebyshevT_eval_of_one_lt (by linarith) n hn).1
  refine ⟨?_, ?_⟩
  · rcases Nat.even_or_odd (n - 1) with he | ho
    · rw [he.neg_one_pow]; linarith
    · rw [ho.neg_one_pow]; linarith
  · rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow]; linarith
    · rw [ho.neg_one_pow]; linarith

private lemma sum_circle_resolvent_real_zero {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ≠ 0) :
    (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, 1 / (x ^ 2 / 2 + 2 * Real.sin (Real.pi * j / N) ^ 2) =
      (U ℝ ((N : ℤ) - 1)).eval (x ^ 2 / 2 + 1) / ((T ℝ N).eval (x ^ 2 / 2 + 1) - 1) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hT_gt : 1 < (T ℝ N).eval (x ^ 2 / 2 + 1) :=
    (one_lt_chebyshevT_eval_of_one_lt (by linarith) N hN).1
  have hT_complex : (T ℂ N).eval (((x ^ 2 / 2 : ℝ) : ℂ) + 1) ≠ 1 := by
    rw [show (((x ^ 2 / 2 : ℝ) : ℂ) + 1) = ((x ^ 2 / 2 + 1 : ℝ) : ℂ) by push_cast; ring,
      ← complex_ofReal_eval_T]
    exact_mod_cast hT_gt.ne'
  have hres := congrArg Complex.re (sum_circle_resolvent hN (Nat.zero_le N) hT_complex)
  have hlhs : ((1 / (N : ℂ)) * ∑ j ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (j * (0 : ℕ) : ℝ) / N) /
        (((x ^ 2 / 2 : ℝ) : ℂ) + 2 * (Real.sin (Real.pi * j / N) : ℂ) ^ 2)).re =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
        1 / (x ^ 2 / 2 + 2 * Real.sin (Real.pi * j / N) ^ 2) := by
    rw [show (1 / (N : ℂ)) = ((1 / (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    refine congrArg ((1 / (N : ℝ)) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hden : (((x ^ 2 / 2 : ℝ) : ℂ) + 2 * (Real.sin (Real.pi * j / N) : ℂ) ^ 2) =
        ((x ^ 2 / 2 + 2 * Real.sin (Real.pi * j / N) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hnum : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j * (0 : ℕ) : ℝ) / N) = 1 := by
      simp
    rw [hden, hnum, Complex.div_ofReal_re, Complex.one_re]
  have hrhs : (((U ℂ ((N : ℤ) - (0 : ℕ) - 1)).eval (((x ^ 2 / 2 : ℝ) : ℂ) + 1) +
        (U ℂ (((0 : ℕ) : ℤ) - 1)).eval (((x ^ 2 / 2 : ℝ) : ℂ) + 1)) /
        ((T ℂ N).eval (((x ^ 2 / 2 : ℝ) : ℂ) + 1) - 1)).re =
      (U ℝ ((N : ℤ) - 1)).eval (x ^ 2 / 2 + 1) / ((T ℝ N).eval (x ^ 2 / 2 + 1) - 1) := by
    simp only [Nat.cast_zero, sub_zero, zero_sub, U_neg_one, Polynomial.eval_zero, add_zero]
    rw [show (((x ^ 2 / 2 : ℝ) : ℂ) + 1) = ((x ^ 2 / 2 + 1 : ℝ) : ℂ) by push_cast; ring,
      ← complex_ofReal_eval_U, ← complex_ofReal_eval_T]
    norm_cast
  rwa [hlhs, hrhs] at hres

private lemma sum_twisted_circle_resolvent_real_half {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ≠ 0) :
    (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
        1 / (x ^ 2 / 2 + 2 * Real.sin (Real.pi * (j + 1 / 2 : ℝ) / N) ^ 2) =
      (U ℝ ((N : ℤ) - 1)).eval (x ^ 2 / 2 + 1) / ((T ℝ N).eval (x ^ 2 / 2 + 1) + 1) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hT_gt : 1 < (T ℝ N).eval (x ^ 2 / 2 + 1) :=
    (one_lt_chebyshevT_eval_of_one_lt (by linarith) N hN).1
  have hcos : Real.cos (2 * Real.pi * (1 / 2 : ℝ)) = -1 := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
  have hT_complex : (T ℂ N).eval (((x ^ 2 / 2 : ℝ) : ℂ) + 1) ≠
      (Real.cos (2 * Real.pi * (1 / 2 : ℝ)) : ℂ) := by
    rw [hcos, show (((x ^ 2 / 2 : ℝ) : ℂ) + 1) = ((x ^ 2 / 2 + 1 : ℝ) : ℂ) by push_cast; ring,
      ← complex_ofReal_eval_T]
    exact_mod_cast (by linarith : (T ℝ N).eval (x ^ 2 / 2 + 1) ≠ -1)
  have hres := congrArg Complex.re
    (sum_twisted_circle_resolvent hN (Nat.zero_le N) (β := 1 / 2) hT_complex)
  have hlhs : ((1 / (N : ℂ)) * ∑ j ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (j * (0 : ℕ) : ℝ) / N) /
        (((x ^ 2 / 2 : ℝ) : ℂ) +
          2 * (Real.sin (Real.pi * (j + (1 / 2 : ℝ)) / N) : ℂ) ^ 2)).re =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
        1 / (x ^ 2 / 2 + 2 * Real.sin (Real.pi * (j + 1 / 2 : ℝ) / N) ^ 2) := by
    rw [show (1 / (N : ℂ)) = ((1 / (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    refine congrArg ((1 / (N : ℝ)) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hden : (((x ^ 2 / 2 : ℝ) : ℂ) +
        2 * (Real.sin (Real.pi * (j + (1 / 2 : ℝ)) / N) : ℂ) ^ 2) =
        ((x ^ 2 / 2 + 2 * Real.sin (Real.pi * (j + 1 / 2 : ℝ) / N) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hnum : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j * (0 : ℕ) : ℝ) / N) = 1 := by
      simp
    rw [hden, hnum, Complex.div_ofReal_re, Complex.one_re]
  have hrhs : (Complex.exp (-2 * Real.pi * Complex.I * ((1 / 2 : ℝ) * (0 : ℕ)) / N) *
        ((U ℂ ((N : ℤ) - (0 : ℕ) - 1)).eval (((x ^ 2 / 2 : ℝ) : ℂ) + 1) +
          Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℝ)) *
            (U ℂ (((0 : ℕ) : ℤ) - 1)).eval (((x ^ 2 / 2 : ℝ) : ℂ) + 1)) /
        ((T ℂ N).eval (((x ^ 2 / 2 : ℝ) : ℂ) + 1) -
          (Real.cos (2 * Real.pi * (1 / 2 : ℝ)) : ℂ))).re =
      (U ℝ ((N : ℤ) - 1)).eval (x ^ 2 / 2 + 1) / ((T ℝ N).eval (x ^ 2 / 2 + 1) + 1) := by
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul, sub_zero, zero_sub,
      U_neg_one, Polynomial.eval_zero, add_zero]
    rw [hcos, show (((x ^ 2 / 2 : ℝ) : ℂ) + 1) = ((x ^ 2 / 2 + 1 : ℝ) : ℂ) by push_cast; ring,
      ← complex_ofReal_eval_U, ← complex_ofReal_eval_T]
    norm_cast
    simp only [Int.negSucc_eq, Nat.cast_zero, zero_add, Int.cast_neg, Int.cast_one]
    ring
  rwa [hlhs, hrhs] at hres

/-! ### Section 4.1 intermediate trigonometric sum identities -/

/-- Logarithmic-derivative partial fraction sum for `F_{2m}(x)` (`1 ≤ m`, `x ≠ 0`). -/
theorem sum_inv_half_sq_add_two_sin_sq_two_mul_eq_fib_lucas {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ≠ 0) :
    (2 * (m : ℝ) * (lucasPoly ℝ (2 * m)).eval x - x * (fibonacciPoly ℝ (2 * m)).eval x) /
        (x * (x ^ 2 + 4) * (fibonacciPoly ℝ (2 * m)).eval x) =
      (∑ j ∈ Finset.Ico 1 m, 1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2)) +
        1 / x ^ 2 := by
  have hF_ne : (fibonacciPoly ℝ (2 * m)).eval x ≠ 0 :=
    eval_fibonacciPoly_real_ne_zero (by omega) hx
  have hF_prod := congrArg (eval x)
    (congrArg Polynomial.derivative (fibonacciPoly_two_mul_eq_prod hm))
  have hF_eval := congrArg (eval x) (fibonacciPoly_two_mul_eq_prod hm)
  have hlog := eval_derivative_X_mul_prod_quad_div (S := Finset.Ico 1 m)
    (fun j : ℕ ↦ Real.sin (j * Real.pi / (2 * m))) hx
  rw [← hF_prod, ← hF_eval] at hlog
  have hderiv := eval_derivative_fibonacciPoly_real (2 * m) x
  rw [hderiv] at hlog
  have hleft : ((2 * m : ℕ) * (lucasPoly ℝ (2 * m)).eval x -
        x * (fibonacciPoly ℝ (2 * m)).eval x) / (x ^ 2 + 4) /
        (fibonacciPoly ℝ (2 * m)).eval x =
      x * ((2 * (m : ℝ) * (lucasPoly ℝ (2 * m)).eval x - x * (fibonacciPoly ℝ (2 * m)).eval x) /
        (x * (x ^ 2 + 4) * (fibonacciPoly ℝ (2 * m)).eval x)) := by
    push_cast
    field_simp [hx, hF_ne]
  rw [hleft] at hlog
  have hdiv := congrArg (· / x) hlog
  have hx_div : (1 / x) / x = 1 / x ^ 2 := by field_simp [hx]
  rw [mul_div_cancel_left₀ _ hx, add_div, hx_div, Finset.sum_div] at hdiv
  rw [hdiv, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hden := half_sq_add_two_sin_sq_ne_zero (j * Real.pi / (2 * m)) hx
  field_simp [hx, hden]

private lemma sum_Ico_symm_two_mul {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ∑ j ∈ Finset.Ico 1 m, 1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      ∑ j ∈ Finset.Ico (m + 1) (2 * m),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2) := by
  refine Finset.sum_nbij (fun j ↦ 2 * m - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ico] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    dsimp only at h
    rw [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
    omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Ico] at hk
    refine ⟨2 * m - k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
    dsimp only
    omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    have hm0 : (2 * (m : ℝ)) ≠ 0 := by positivity
    have hsin : Real.sin (((2 * m - j : ℕ) : ℝ) * Real.pi / (2 * m)) =
        Real.sin (j * Real.pi / (2 * m)) := by
      rw [Nat.cast_sub (by omega : j ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat]
      have hang : (2 * (m : ℝ) - j) * Real.pi / (2 * m) =
          Real.pi - j * Real.pi / (2 * m) := by
        field_simp [hm0]
      rw [hang, Real.sin_pi_sub]
    rw [hsin]

/-- Full discrete-circle sum over `0 ≤ j < 2m` expressed in terms of `L_{2m}(x)` and
`F_{2m}(x)` (`1 ≤ m`, `x ≠ 0`). -/
theorem half_sum_inv_half_sq_add_two_sin_sq_two_mul_eq_fib_lucas {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ≠ 0) :
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      (2 * (m : ℝ) * (lucasPoly ℝ (2 * m)).eval x) /
        (x * (x ^ 2 + 4) * (fibonacciPoly ℝ (2 * m)).eval x) := by
  have hm0 : (2 * (m : ℝ)) ≠ 0 := by positivity
  have hsplit1 : Finset.range (2 * m) = Finset.Ico 0 (2 * m) := Finset.range_eq_Ico (2 * m)
  have hsplit2 : ∑ j ∈ Finset.Ico 0 (2 * m),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      (1 / (x ^ 2 / 2 + 2 * Real.sin ((0 : ℕ) * Real.pi / (2 * m)) ^ 2)) +
        ∑ j ∈ Finset.Ico 1 (2 * m),
          1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2) :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  have hsplit3 : ∑ j ∈ Finset.Ico 1 (2 * m),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      (∑ j ∈ Finset.Ico 1 m, 1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2)) +
        ∑ j ∈ Finset.Ico m (2 * m),
          1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2) :=
    (Finset.sum_Ico_consecutive _ hm (by omega)).symm
  have hsplit4 : ∑ j ∈ Finset.Ico m (2 * m),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      (1 / (x ^ 2 / 2 + 2 * Real.sin ((m : ℕ) * Real.pi / (2 * m)) ^ 2)) +
        ∑ j ∈ Finset.Ico (m + 1) (2 * m),
          1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2) :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  have h0 : 1 / (x ^ 2 / 2 + 2 * Real.sin ((0 : ℕ) * Real.pi / (2 * m)) ^ 2) = 2 / x ^ 2 := by
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    field_simp [hx]
  have hm_term : 1 / (x ^ 2 / 2 + 2 * Real.sin ((m : ℕ) * Real.pi / (2 * m)) ^ 2) =
      2 / (x ^ 2 + 4) := by
    have hang : (m : ℝ) * Real.pi / (2 * m) = Real.pi / 2 := by field_simp [hm0]
    rw [hang, Real.sin_pi_div_two]
    field_simp
    ring
  rw [hsplit1, hsplit2, hsplit3, hsplit4, h0, hm_term, ← sum_Ico_symm_two_mul hm x]
  have hhalf : (1 / 2 : ℝ) * (2 / x ^ 2 +
        (∑ j ∈ Finset.Ico 1 m, 1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2) +
          (2 / (x ^ 2 + 4) +
            ∑ j ∈ Finset.Ico 1 m, 1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2)))) =
      ((∑ j ∈ Finset.Ico 1 m, 1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2)) +
        1 / x ^ 2) + 1 / (x ^ 2 + 4) := by ring
  rw [hhalf, ← sum_inv_half_sq_add_two_sin_sq_two_mul_eq_fib_lucas hm hx]
  have hF_ne : (fibonacciPoly ℝ (2 * m)).eval x ≠ 0 :=
    eval_fibonacciPoly_real_ne_zero (by omega) hx
  field_simp [hx, hF_ne]
  ring

/-- Full discrete-circle sum over `0 ≤ j < 2m` expressed in terms of Chebyshev polynomials
(`1 ≤ m`, `x ≠ 0`). -/
theorem half_sum_inv_half_sq_add_two_sin_sq_two_mul_eq_chebyshev {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ≠ 0) :
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m),
        1 / (x ^ 2 / 2 + 2 * Real.sin (Real.pi * j / (2 * m)) ^ 2) =
      (m : ℝ) * (U ℝ ((2 * m : ℤ) - 1)).eval (x ^ 2 / 2 + 1) /
        ((T ℝ (2 * m)).eval (x ^ 2 / 2 + 1) - 1) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := sum_circle_resolvent_real_zero (N := 2 * m) (by omega) hx
  push_cast at h ⊢
  calc
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m),
        1 / (x ^ 2 / 2 + 2 * Real.sin (Real.pi * j / (2 * m)) ^ 2)
      = (m : ℝ) * ((1 / (2 * (m : ℝ))) * ∑ j ∈ Finset.range (2 * m),
          1 / (x ^ 2 / 2 + 2 * Real.sin (Real.pi * j / (2 * m)) ^ 2)) := by
        field_simp [hm0]
    _ = (m : ℝ) * ((U ℝ (2 * (m : ℤ) - 1)).eval (x ^ 2 / 2 + 1) /
          ((T ℝ (2 * m)).eval (x ^ 2 / 2 + 1) - 1)) := by rw [h]
    _ = (m : ℝ) * (U ℝ (2 * (m : ℤ) - 1)).eval (x ^ 2 / 2 + 1) /
          ((T ℝ (2 * m)).eval (x ^ 2 / 2 + 1) - 1) := by ring

private lemma half_sum_odd_fib_lucas (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m + 1),
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2) =
      ((2 * (m : ℝ) + 1) * (lucasPoly ℝ (2 * m + 1)).eval x) /
        (x * (x ^ 2 + 4) * (fibonacciPoly ℝ (2 * m + 1)).eval x) := by
  have hm0 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hF_ne : (fibonacciPoly ℝ (2 * m + 1)).eval x ≠ 0 :=
    eval_fibonacciPoly_real_ne_zero (by omega) hx
  have hF_prod := congrArg (eval x)
    (congrArg Polynomial.derivative (fibonacciPoly_two_mul_add_one_eq_prod m))
  have hF_eval := congrArg (eval x) (fibonacciPoly_two_mul_add_one_eq_prod m)
  have hlog := eval_derivative_prod_quad_div (S := Finset.range m)
    (fun j : ℕ ↦ Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1))) hx
  rw [← hF_prod, ← hF_eval, eval_derivative_fibonacciPoly_real] at hlog
  have hpart : ∑ j ∈ Finset.range m,
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2) =
      ((2 * (m : ℝ) + 1) * (lucasPoly ℝ (2 * m + 1)).eval x -
        x * (fibonacciPoly ℝ (2 * m + 1)).eval x) /
        (x * (x ^ 2 + 4) * (fibonacciPoly ℝ (2 * m + 1)).eval x) := by
    have hdiv := congrArg (· / x) hlog
    rw [Finset.sum_div] at hdiv
    have hterm : ∑ j ∈ Finset.range m,
          (x / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2)) / x =
        ∑ j ∈ Finset.range m,
          1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hden := half_sq_add_two_sin_sq_ne_zero
        ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) hx
      field_simp [hx, hden]
    rw [hterm] at hdiv
    rw [← hdiv]
    push_cast
    field_simp [hx, hF_ne]
  have hsymm : ∑ j ∈ Finset.range m,
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2) =
      ∑ j ∈ Finset.Ico (m + 1) (2 * m + 1),
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2) := by
    refine Finset.sum_nbij (fun j ↦ 2 * m - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      dsimp only at h
      rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Ico] at hk
      refine ⟨2 * m - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      dsimp only
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have hsin : Real.sin ((((2 * m - j : ℕ) : ℝ) + 1 / 2) * Real.pi / (2 * m + 1)) =
          Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) := by
        rw [Nat.cast_sub (by omega : j ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat]
        have hang : ((2 * (m : ℝ) - j) + 1 / 2) * Real.pi / (2 * m + 1) =
            Real.pi - (j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1) := by
          field_simp [hm0]
          ring
        rw [hang, Real.sin_pi_sub]
      rw [hsin]
  have hsplit : ∑ j ∈ Finset.range (2 * m + 1),
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2) =
      (∑ j ∈ Finset.range m,
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2)) +
        (1 / (x ^ 2 / 2 + 2 * Real.sin ((m + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2) +
          ∑ j ∈ Finset.Ico (m + 1) (2 * m + 1),
            1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2)) := by
    rw [Finset.range_eq_Ico (2 * m + 1), Finset.range_eq_Ico m,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) (by omega : m ≤ 2 * m + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : m < 2 * m + 1)]
  have hmid : 1 / (x ^ 2 / 2 + 2 * Real.sin ((m + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2) =
      2 / (x ^ 2 + 4) := by
    have hang : ((m : ℝ) + 1 / 2) * Real.pi / (2 * m + 1) = Real.pi / 2 := by
      field_simp [hm0]
    rw [hang, Real.sin_pi_div_two]
    field_simp
    ring
  rw [hsplit, ← hsymm, hmid]
  have hhalf : (1 / 2 : ℝ) * ((∑ j ∈ Finset.range m,
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2)) +
      (2 / (x ^ 2 + 4) + ∑ j ∈ Finset.range m,
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2))) =
      (∑ j ∈ Finset.range m,
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2)) +
      1 / (x ^ 2 + 4) := by ring
  rw [hhalf, hpart]
  field_simp [hx, hF_ne]
  ring

private lemma half_sum_even_lucas {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≠ 0) :
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m),
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m)) ^ 2) =
      (2 * (m : ℝ) * (fibonacciPoly ℝ (2 * m)).eval x) / (x * (lucasPoly ℝ (2 * m)).eval x) := by
  have hm0 : (2 * (m : ℝ)) ≠ 0 := by positivity
  have hL_ne : (lucasPoly ℝ (2 * m)).eval x ≠ 0 := eval_lucasPoly_real_ne_zero (by omega) hx
  have hL_prod := congrArg (eval x)
    (congrArg Polynomial.derivative (lucasPoly_two_mul_eq_prod hm))
  have hL_eval := congrArg (eval x) (lucasPoly_two_mul_eq_prod hm)
  have hlog := eval_derivative_prod_quad_div (S := Finset.range m)
    (fun j : ℕ ↦ Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m))) hx
  rw [← hL_prod, ← hL_eval, derivative_lucasPoly] at hlog
  have hpart : ∑ j ∈ Finset.range m,
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m)) ^ 2) =
      (2 * (m : ℝ) * (fibonacciPoly ℝ (2 * m)).eval x) / (x * (lucasPoly ℝ (2 * m)).eval x) := by
    have hdiv := congrArg (· / x) hlog
    rw [Finset.sum_div] at hdiv
    have hterm : ∑ j ∈ Finset.range m,
          (x / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m)) ^ 2)) / x =
        ∑ j ∈ Finset.range m,
          1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m)) ^ 2) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hden := half_sq_add_two_sin_sq_ne_zero ((j + 1 / 2 : ℝ) * Real.pi / (2 * m)) hx
      field_simp [hx, hden]
    rw [hterm] at hdiv
    rw [← hdiv]
    simp only [eval_mul, eval_natCast]
    push_cast
    field_simp [hx, hL_ne]
  have hsymm : ∑ j ∈ Finset.range m,
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m)) ^ 2) =
      ∑ j ∈ Finset.Ico m (2 * m),
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m)) ^ 2) := by
    refine Finset.sum_nbij (fun j ↦ 2 * m - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      dsimp only at h
      rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Ico] at hk
      refine ⟨2 * m - 1 - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      dsimp only
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have hsin : Real.sin ((((2 * m - 1 - j : ℕ) : ℝ) + 1 / 2) * Real.pi / (2 * m)) =
          Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m)) := by
        rw [Nat.cast_sub (by omega : j ≤ 2 * m - 1), Nat.cast_sub (by omega : 1 ≤ 2 * m),
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have hang : ((2 * (m : ℝ) - 1 - j) + 1 / 2) * Real.pi / (2 * m) =
            Real.pi - (j + 1 / 2 : ℝ) * Real.pi / (2 * m) := by
          field_simp [hm0]
          ring
        rw [hang, Real.sin_pi_sub]
      rw [hsin]
  have hsplit : ∑ j ∈ Finset.range (2 * m),
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m)) ^ 2) =
      (∑ j ∈ Finset.range m,
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m)) ^ 2)) +
      ∑ j ∈ Finset.Ico m (2 * m),
        1 / (x ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m)) ^ 2) := by
    rw [Finset.range_eq_Ico (2 * m), Finset.range_eq_Ico m,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) (by omega : m ≤ 2 * m)]
  rw [hsplit, ← hsymm, ← two_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul, hpart]

private lemma half_sum_odd_lucas (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m + 1),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2) =
      ((2 * (m : ℝ) + 1) * (fibonacciPoly ℝ (2 * m + 1)).eval x) /
        (x * (lucasPoly ℝ (2 * m + 1)).eval x) := by
  have hm0 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hL_ne : (lucasPoly ℝ (2 * m + 1)).eval x ≠ 0 := eval_lucasPoly_real_ne_zero (by omega) hx
  have hL_prod := congrArg (eval x)
    (congrArg Polynomial.derivative (lucasPoly_two_mul_add_one_eq_prod m))
  have hL_eval := congrArg (eval x) (lucasPoly_two_mul_add_one_eq_prod m)
  have hlog := eval_derivative_X_mul_prod_quad_div (S := Finset.Ico 1 (m + 1))
    (fun j : ℕ ↦ Real.sin (j * Real.pi / (2 * m + 1))) hx
  rw [← hL_prod, ← hL_eval, derivative_lucasPoly] at hlog
  have hpart : (1 / x ^ 2) + ∑ j ∈ Finset.Ico 1 (m + 1),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2) =
      ((2 * (m : ℝ) + 1) * (fibonacciPoly ℝ (2 * m + 1)).eval x) /
        (x * (lucasPoly ℝ (2 * m + 1)).eval x) := by
    have hdiv := congrArg (· / x) hlog
    have hx_div : (1 / x) / x = 1 / x ^ 2 := by field_simp [hx]
    rw [add_div, hx_div, Finset.sum_div] at hdiv
    have hterm : ∑ j ∈ Finset.Ico 1 (m + 1),
          (x / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2)) / x =
        ∑ j ∈ Finset.Ico 1 (m + 1),
          1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hden := half_sq_add_two_sin_sq_ne_zero (j * Real.pi / (2 * m + 1)) hx
      field_simp [hx, hden]
    rw [hterm] at hdiv
    rw [← hdiv]
    simp only [eval_mul, eval_natCast]
    push_cast
    field_simp [hx, hL_ne]
  have hsymm : ∑ j ∈ Finset.Ico 1 (m + 1),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2) =
      ∑ j ∈ Finset.Ico (m + 1) (2 * m + 1),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2) := by
    refine Finset.sum_nbij (fun j ↦ 2 * m + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      dsimp only at h
      rw [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Ico] at hk
      refine ⟨2 * m + 1 - k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hsin : Real.sin (((2 * m + 1 - j : ℕ) : ℝ) * Real.pi / (2 * m + 1)) =
          Real.sin (j * Real.pi / (2 * m + 1)) := by
        rw [Nat.cast_sub (by omega : j ≤ 2 * m + 1), Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one]
        have hang : (2 * (m : ℝ) + 1 - j) * Real.pi / (2 * m + 1) =
            Real.pi - j * Real.pi / (2 * m + 1) := by
          field_simp [hm0]
        rw [hang, Real.sin_pi_sub]
      rw [hsin]
  have hsplit1 : Finset.range (2 * m + 1) = Finset.Ico 0 (2 * m + 1) :=
    Finset.range_eq_Ico (2 * m + 1)
  have hsplit2 : ∑ j ∈ Finset.Ico 0 (2 * m + 1),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2) =
      (1 / (x ^ 2 / 2 + 2 * Real.sin ((0 : ℕ) * Real.pi / (2 * m + 1)) ^ 2)) +
        ∑ j ∈ Finset.Ico 1 (2 * m + 1),
          1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2) :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  have hsplit3 : ∑ j ∈ Finset.Ico 1 (2 * m + 1),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2) =
      (∑ j ∈ Finset.Ico 1 (m + 1),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2)) +
      ∑ j ∈ Finset.Ico (m + 1) (2 * m + 1),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2) :=
    (Finset.sum_Ico_consecutive _ (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ 2 * m + 1)).symm
  have h0 : 1 / (x ^ 2 / 2 + 2 * Real.sin ((0 : ℕ) * Real.pi / (2 * m + 1)) ^ 2) = 2 / x ^ 2 := by
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    field_simp [hx]
  rw [hsplit1, hsplit2, hsplit3, h0, ← hsymm]
  have hhalf : (1 / 2 : ℝ) * (2 / x ^ 2 +
        (∑ j ∈ Finset.Ico 1 (m + 1),
          1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2) +
        ∑ j ∈ Finset.Ico 1 (m + 1),
          1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2))) =
      (1 / x ^ 2) + ∑ j ∈ Finset.Ico 1 (m + 1),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2) := by ring
  rw [hhalf, hpart]

/-! ### Theorem 1.1 (`\label{th1}`, equations `\label{F1}` and `\label{F2}`) -/

/-- Rational identity relating `L_n(2x) / F_n(2x)` to Chebyshev polynomials at `2x^2 + 1` for
every `1 ≤ n` and nonzero real `x ≠ 0`:
`L_n(2x) / (4x(x^2 + 1) F_n(2x)) = U_{n-1}(2x^2 + 1) / (T_n(2x^2 + 1) + (-1)^(n - 1))`. -/
theorem fibonacci_lucas_chebyshev_ratio_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    (lucasPoly ℝ n).eval (2 * x) / (4 * x * (x ^ 2 + 1) * (fibonacciPoly ℝ n).eval (2 * x)) =
      (U ℝ ((n : ℤ) - 1)).eval (2 * x ^ 2 + 1) /
        ((T ℝ n).eval (2 * x ^ 2 + 1) + (-1 : ℝ) ^ (n - 1)) := by
  have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
  have harg : (2 * x) ^ 2 / 2 + 1 = 2 * x ^ 2 + 1 := by ring
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 := half_sum_inv_half_sq_add_two_sin_sq_two_mul_eq_fib_lucas hm h2x
    have h2 := half_sum_inv_half_sq_add_two_sin_sq_two_mul_eq_chebyshev hm h2x
    have hsum_eq : ∑ j ∈ Finset.range (2 * m),
          1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2) =
        ∑ j ∈ Finset.range (2 * m),
          1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin (Real.pi * j / (2 * m)) ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ by ring_nf
    rw [hsum_eq, h2, harg] at h1
    have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
    rw [hodd.neg_one_pow, ← sub_eq_add_neg]
    have hF_ne : (fibonacciPoly ℝ (2 * m)).eval (2 * x) ≠ 0 :=
      eval_fibonacciPoly_real_ne_zero (by omega) h2x
    have hmul : 2 * (m : ℝ) * (lucasPoly ℝ (2 * m)).eval (2 * x) /
          (2 * x * ((2 * x) ^ 2 + 4) * (fibonacciPoly ℝ (2 * m)).eval (2 * x)) =
        (m : ℝ) * ((lucasPoly ℝ (2 * m)).eval (2 * x) /
          (4 * x * (x ^ 2 + 1) * (fibonacciPoly ℝ (2 * m)).eval (2 * x))) := by
      field_simp [hx, hF_ne]
      ring
    rw [hmul] at h1
    have hdiv := congrArg (· / (m : ℝ)) h1
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hm0, mul_div_cancel_left₀ _ hm0] at hdiv
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hdiv.symm
  · have hm0 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h1 := half_sum_odd_fib_lucas m h2x
    have h2 := sum_twisted_circle_resolvent_real_half (N := 2 * m + 1) (by omega) h2x
    have hsum_eq : ∑ j ∈ Finset.range (2 * m + 1),
          1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2) =
        ∑ j ∈ Finset.range (2 * m + 1),
          1 / ((2 * x) ^ 2 / 2 +
            2 * Real.sin (Real.pi * (j + 1 / 2 : ℝ) / (2 * m + 1)) ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ by ring_nf
    rw [hsum_eq] at h1
    have h2' : (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m + 1),
          1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin (Real.pi * (j + 1 / 2 : ℝ) / (2 * m + 1)) ^ 2) =
        ((2 * (m : ℝ) + 1) / 2) *
          ((U ℝ ((2 * m + 1 : ℕ) - 1)).eval (2 * x ^ 2 + 1) /
            ((T ℝ (2 * m + 1)).eval (2 * x ^ 2 + 1) + 1)) := by
      rw [← harg]
      push_cast at h2 ⊢
      calc
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m + 1),
            1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin (Real.pi * (j + 1 / 2 : ℝ) / (2 * m + 1)) ^ 2)
          = ((2 * (m : ℝ) + 1) / 2) * ((1 / (2 * (m : ℝ) + 1)) * ∑ j ∈ Finset.range (2 * m + 1),
              1 / ((2 * x) ^ 2 / 2 +
                2 * Real.sin (Real.pi * (j + 1 / 2 : ℝ) / (2 * m + 1)) ^ 2)) := by
            field_simp [hm0]
        _ = ((2 * (m : ℝ) + 1) / 2) *
              ((U ℝ (2 * (m : ℤ) + 1 - 1)).eval ((2 * x) ^ 2 / 2 + 1) /
                ((T ℝ (2 * m + 1)).eval ((2 * x) ^ 2 / 2 + 1) + 1)) := by rw [h2]
    rw [h2'] at h1
    have heven : Even (2 * m + 1 - 1) := ⟨m, by omega⟩
    rw [heven.neg_one_pow]
    have hF_ne : (fibonacciPoly ℝ (2 * m + 1)).eval (2 * x) ≠ 0 :=
      eval_fibonacciPoly_real_ne_zero (by omega) h2x
    have hmul : (2 * (m : ℝ) + 1) * (lucasPoly ℝ (2 * m + 1)).eval (2 * x) /
          (2 * x * ((2 * x) ^ 2 + 4) * (fibonacciPoly ℝ (2 * m + 1)).eval (2 * x)) =
        ((2 * (m : ℝ) + 1) / 2) * ((lucasPoly ℝ (2 * m + 1)).eval (2 * x) /
          (4 * x * (x ^ 2 + 1) * (fibonacciPoly ℝ (2 * m + 1)).eval (2 * x))) := by
      field_simp [hx, hF_ne]
      ring
    rw [hmul] at h1
    have hhalf0 : (2 * (m : ℝ) + 1) / 2 ≠ 0 := by positivity
    have hdiv := congrArg (· / ((2 * (m : ℝ) + 1) / 2)) h1
    rw [mul_div_cancel_left₀ _ hhalf0, mul_div_cancel_left₀ _ hhalf0] at hdiv
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hdiv.symm

/-- Rational identity relating `F_n(2x) / L_n(2x)` to Chebyshev polynomials at `2x^2 + 1` for
every `1 ≤ n` and nonzero real `x ≠ 0`:
`F_n(2x) / (x L_n(2x)) = U_{n-1}(2x^2 + 1) / (T_n(2x^2 + 1) + (-1)^n)`. -/
theorem fibonacci_lucas_chebyshev_ratio_two {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    (fibonacciPoly ℝ n).eval (2 * x) / (x * (lucasPoly ℝ n).eval (2 * x)) =
      (U ℝ ((n : ℤ) - 1)).eval (2 * x ^ 2 + 1) /
        ((T ℝ n).eval (2 * x ^ 2 + 1) + (-1 : ℝ) ^ n) := by
  have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
  have harg : (2 * x) ^ 2 / 2 + 1 = 2 * x ^ 2 + 1 := by ring
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 := half_sum_even_lucas hm h2x
    have h2 := sum_twisted_circle_resolvent_real_half (N := 2 * m) (by omega) h2x
    have hsum_eq : ∑ j ∈ Finset.range (2 * m),
          1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m)) ^ 2) =
        ∑ j ∈ Finset.range (2 * m),
          1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin (Real.pi * (j + 1 / 2 : ℝ) / (2 * m)) ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ by ring_nf
    rw [hsum_eq] at h1
    have h2' : (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m),
          1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin (Real.pi * (j + 1 / 2 : ℝ) / (2 * m)) ^ 2) =
        (m : ℝ) * ((U ℝ ((2 * m : ℕ) - 1)).eval (2 * x ^ 2 + 1) /
          ((T ℝ (2 * m)).eval (2 * x ^ 2 + 1) + 1)) := by
      rw [← harg]
      push_cast at h2 ⊢
      calc
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m),
            1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin (Real.pi * (j + 1 / 2 : ℝ) / (2 * m)) ^ 2)
          = (m : ℝ) * ((1 / (2 * (m : ℝ))) * ∑ j ∈ Finset.range (2 * m),
              1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin (Real.pi * (j + 1 / 2 : ℝ) / (2 * m)) ^ 2)) := by
            field_simp [hm0]
        _ = (m : ℝ) * ((U ℝ (2 * (m : ℤ) - 1)).eval ((2 * x) ^ 2 / 2 + 1) /
              ((T ℝ (2 * m)).eval ((2 * x) ^ 2 / 2 + 1) + 1)) := by rw [h2]
    rw [h2'] at h1
    have heven : Even (2 * m) := ⟨m, by ring⟩
    rw [heven.neg_one_pow]
    have hL_ne : (lucasPoly ℝ (2 * m)).eval (2 * x) ≠ 0 :=
      eval_lucasPoly_real_ne_zero (by omega) h2x
    have hmul : 2 * (m : ℝ) * (fibonacciPoly ℝ (2 * m)).eval (2 * x) /
          (2 * x * (lucasPoly ℝ (2 * m)).eval (2 * x)) =
        (m : ℝ) * ((fibonacciPoly ℝ (2 * m)).eval (2 * x) /
          (x * (lucasPoly ℝ (2 * m)).eval (2 * x))) := by
      field_simp [hx, hL_ne]
    rw [hmul] at h1
    have hdiv := congrArg (· / (m : ℝ)) h1
    rw [mul_div_cancel_left₀ _ hm0, mul_div_cancel_left₀ _ hm0] at hdiv
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hdiv.symm
  · have hm0 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h1 := half_sum_odd_lucas m h2x
    have h2 := sum_circle_resolvent_real_zero (N := 2 * m + 1) (by omega) h2x
    have hsum_eq : ∑ j ∈ Finset.range (2 * m + 1),
          1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2) =
        ∑ j ∈ Finset.range (2 * m + 1),
          1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin (Real.pi * j / (2 * m + 1)) ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ by ring_nf
    rw [hsum_eq] at h1
    have h2' : (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m + 1),
          1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin (Real.pi * j / (2 * m + 1)) ^ 2) =
        ((2 * (m : ℝ) + 1) / 2) *
          ((U ℝ ((2 * m + 1 : ℕ) - 1)).eval (2 * x ^ 2 + 1) /
            ((T ℝ (2 * m + 1)).eval (2 * x ^ 2 + 1) - 1)) := by
      rw [← harg]
      push_cast at h2 ⊢
      calc
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m + 1),
            1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin (Real.pi * j / (2 * m + 1)) ^ 2)
          = ((2 * (m : ℝ) + 1) / 2) * ((1 / (2 * (m : ℝ) + 1)) * ∑ j ∈ Finset.range (2 * m + 1),
              1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin (Real.pi * j / (2 * m + 1)) ^ 2)) := by
            field_simp [hm0]
        _ = ((2 * (m : ℝ) + 1) / 2) *
              ((U ℝ (2 * (m : ℤ) + 1 - 1)).eval ((2 * x) ^ 2 / 2 + 1) /
                ((T ℝ (2 * m + 1)).eval ((2 * x) ^ 2 / 2 + 1) - 1)) := by rw [h2]
    rw [h2'] at h1
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [hodd.neg_one_pow, ← sub_eq_add_neg]
    have hL_ne : (lucasPoly ℝ (2 * m + 1)).eval (2 * x) ≠ 0 :=
      eval_lucasPoly_real_ne_zero (by omega) h2x
    have hmul : (2 * (m : ℝ) + 1) * (fibonacciPoly ℝ (2 * m + 1)).eval (2 * x) /
          (2 * x * (lucasPoly ℝ (2 * m + 1)).eval (2 * x)) =
        ((2 * (m : ℝ) + 1) / 2) * ((fibonacciPoly ℝ (2 * m + 1)).eval (2 * x) /
          (x * (lucasPoly ℝ (2 * m + 1)).eval (2 * x))) := by
      field_simp [hx, hL_ne]
    rw [hmul] at h1
    have hhalf0 : (2 * (m : ℝ) + 1) / 2 ≠ 0 := by positivity
    have hdiv := congrArg (· / ((2 * (m : ℝ) + 1) / 2)) h1
    rw [mul_div_cancel_left₀ _ hhalf0, mul_div_cancel_left₀ _ hhalf0] at hdiv
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hdiv.symm

/-! ### Corollary 1.2 (functional relation between Chebyshev polynomials) -/

/-- Functional relation between Chebyshev polynomials at `x` and `2 * x ^ 2 - 1` over any
commutative ring `R`:
`T_n(x) * (1 - T_n(2 * x ^ 2 - 1)) = -2 * x * (x ^ 2 - 1) * U_{n-1}(x) * U_{n-1}(2 * x ^ 2 - 1)`. -/
theorem chebyshev_functional_rel (R : Type*) [CommRing R] (n : ℕ) (x : R) :
    (T R n).eval x * (1 - (T R n).eval (2 * x ^ 2 - 1)) =
      -2 * x * (x ^ 2 - 1) * (U R ((n : ℤ) - 1)).eval x *
        (U R ((n : ℤ) - 1)).eval (2 * x ^ 2 - 1) :=
  T_eval_mul_one_sub_T_eval_two_mul_sq_sub_one n x

/-- Functional relation between Chebyshev polynomials at `x` and `2 * x ^ 2 - 1` over `ℝ`. -/
theorem chebyshev_functional_rel_real (n : ℕ) (x : ℝ) :
    (T ℝ n).eval x * (1 - (T ℝ n).eval (2 * x ^ 2 - 1)) =
      -2 * x * (x ^ 2 - 1) * (U ℝ ((n : ℤ) - 1)).eval x *
        (U ℝ ((n : ℤ) - 1)).eval (2 * x ^ 2 - 1) :=
  chebyshev_functional_rel ℝ n x

/-! ### Theorem 1.3 (`\label{th2}`, equation `\label{newid1}`) -/

/-- Trigonometric resistance sum evaluated in terms of Fibonacci numbers and
`cycleResistanceConst N` (`1 ≤ N`, `ℓ ≤ N`). -/
theorem sum_sin_sq_div_one_sub_four_fifths_sin_sq_eq_fib {N ℓ : ℕ} (hN : 1 ≤ N) (hℓ : ℓ ≤ N) :
    (4 / (5 * (N : ℝ))) * ∑ j ∈ Finset.Ico 1 N,
        Real.sin (j * ℓ * Real.pi / N) ^ 2 / (1 - (4 / 5 : ℝ) * Real.sin (j * Real.pi / N) ^ 2) =
      (-1) ^ (ℓ + 1) * Real.sqrt 5 * (Nat.fib ℓ : ℝ) ^ 2 *
          cycleResistanceConst N ^ ((-1 : ℤ) ^ N) +
        (-1) ^ ℓ * (Nat.fib (2 * ℓ) : ℝ) := by
  have hres := cycleFourNeighborTrigResistance_eq_fibResistance hN hℓ
  rw [cycleFourNeighborTrigResistance_def, cycleFourNeighborFibResistance_def] at hres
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
  have h5div : (5 : ℝ) / Real.sqrt 5 = Real.sqrt 5 := by
    rw [div_eq_iff (by positivity), Real.mul_self_sqrt (by norm_num)]
  have h5res := congrArg (5 * ·) hres
  rw [hpull] at h5res
  calc
    (4 / (5 * (N : ℝ))) * ∑ j ∈ Finset.Ico 1 N,
        Real.sin (j * ℓ * Real.pi / N) ^ 2 / (1 - (4 / 5 : ℝ) * Real.sin (j * Real.pi / N) ^ 2)
      = 5 * ((1 / 5 : ℝ) * ℓ * (1 - (ℓ : ℝ) / N) +
          (1 / 5 : ℝ) * ((4 / (5 * (N : ℝ))) * ∑ j ∈ Finset.Ico 1 N,
            Real.sin (j * ℓ * Real.pi / N) ^ 2 /
              (1 - (4 / 5 : ℝ) * Real.sin (j * Real.pi / N) ^ 2))) -
          (ℓ : ℝ) * (1 - (ℓ : ℝ) / N) := by ring
    _ = 5 * ((1 / 5 : ℝ) * ℓ * (1 - (ℓ : ℝ) / N) +
          (-1) ^ (ℓ + 1) * ((Nat.fib ℓ : ℝ) ^ 2 / Real.sqrt 5) *
            cycleResistanceConst N ^ ((-1 : ℤ) ^ N) +
          (-1) ^ ℓ * ((Nat.fib (2 * ℓ) : ℝ) / 5)) -
          (ℓ : ℝ) * (1 - (ℓ : ℝ) / N) := by rw [h5res]
    _ = (-1) ^ (ℓ + 1) * ((5 : ℝ) / Real.sqrt 5) * (Nat.fib ℓ : ℝ) ^ 2 *
          cycleResistanceConst N ^ ((-1 : ℤ) ^ N) +
        (-1) ^ ℓ * (Nat.fib (2 * ℓ) : ℝ) := by ring
    _ = (-1) ^ (ℓ + 1) * Real.sqrt 5 * (Nat.fib ℓ : ℝ) ^ 2 *
          cycleResistanceConst N ^ ((-1 : ℤ) ^ N) +
        (-1) ^ ℓ * (Nat.fib (2 * ℓ) : ℝ) := by rw [h5div]

/-- Fibonacci–Lucas identity arising from effective resistance on `C_N(1, 2)` for `1 ≤ N` and
`ℓ ≤ N`:
`(F_{2N - 2ℓ} + (-1)^N F_{2ℓ} + (-1)^{ℓ + 1} F_{2N}) / (L_{2N} / 2 - (-1)^N) =
  √5 * F_ℓ^2 * C_N^{(-1)^N} - F_{2ℓ}`. -/
theorem fibonacci_lucas_cycle_resistance_identity {N ℓ : ℕ} (hN : 1 ≤ N) (hℓ : ℓ ≤ N) :
    ((Nat.fib (2 * N - 2 * ℓ) : ℝ) + (-1 : ℝ) ^ N * (Nat.fib (2 * ℓ) : ℝ) +
        (-1 : ℝ) ^ (ℓ + 1) * (Nat.fib (2 * N) : ℝ)) /
      ((1 / 2 : ℝ) * (Nat.lucas (2 * N) : ℝ) - (-1 : ℝ) ^ N) =
      Real.sqrt 5 * (Nat.fib ℓ : ℝ) ^ 2 * cycleResistanceConst N ^ ((-1 : ℤ) ^ N) -
        (Nat.fib (2 * ℓ) : ℝ) := by
  have h1 := sum_sin_sq_div_one_sub_four_fifths_sin_sq_eq_fib hN hℓ
  rw [sum_sin_sq_div_one_sub_four_fifths_sin_sq_eq_chebyshev hN hℓ] at h1
  have hsub_cast : (N : ℤ) - (ℓ : ℤ) = ((N - ℓ : ℕ) : ℤ) := (Nat.cast_sub hℓ).symm
  have hU : ∀ k : ℕ, (U ℝ ((k : ℤ) - 1)).eval (-3 / 2) =
      (-1 : ℝ) ^ (k + 1) * (Nat.fib (2 * k) : ℝ) := by
    intro k
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.cast_succ, add_sub_cancel_right, chebyshevU_eval_neg_three_halves,
        show 2 * (m + 1) = 2 * m + 2 by ring, pow_succ, pow_succ]
      ring
  rw [hsub_cast, hU (N - ℓ), hU ℓ, hU N, chebyshevT_eval_neg_three_halves N] at h1
  have hlucas_ge : 3 ≤ Nat.lucas (2 * N) := by
    have hmono := Nat.lucas_strictMonoOn.monotoneOn
      (show (1 : ℕ) ≤ 2 by omega) (show (1 : ℕ) ≤ 2 * N by omega) (by omega)
    rwa [Nat.lucas_two] at hmono
  have hge_real : (3 : ℝ) ≤ (Nat.lucas (2 * N) : ℝ) := by exact_mod_cast hlucas_ge
  have hden1 : (-1 : ℝ) ^ N * ((Nat.lucas (2 * N) : ℝ) / 2) - 1 ≠ 0 := by
    rcases Nat.even_or_odd N with he | ho
    · rw [he.neg_one_pow]; linarith
    · rw [ho.neg_one_pow]; linarith
  have hden2 : (1 / 2 : ℝ) * (Nat.lucas (2 * N) : ℝ) - (-1 : ℝ) ^ N ≠ 0 := by
    rcases Nat.even_or_odd N with he | ho
    · rw [he.neg_one_pow]; linarith
    · rw [ho.neg_one_pow]; linarith
  have hN_split : N - ℓ + ℓ = N := Nat.sub_add_cancel hℓ
  have hεN : (-1 : ℝ) ^ N = (-1 : ℝ) ^ (N - ℓ) * (-1 : ℝ) ^ ℓ := by
    conv_lhs => rw [← hN_split]
    rw [pow_add]
  have hε_sq : ((-1 : ℝ) ^ N) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hεℓ_sq : ((-1 : ℝ) ^ ℓ) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h2sub : 2 * (N - ℓ) = 2 * N - 2 * ℓ := by omega
  rw [h2sub] at h1
  rw [div_eq_iff hden2]
  have h1' := (div_eq_iff hden1).mp h1
  have hnum_rel :
      ((-1 : ℝ) ^ (N - ℓ + 1) * (Nat.fib (2 * N - 2 * ℓ) : ℝ) +
          (-1 : ℝ) ^ (ℓ + 1) * (Nat.fib (2 * ℓ) : ℝ) -
          (-1 : ℝ) ^ (N + 1) * (Nat.fib (2 * N) : ℝ)) =
        (-1 : ℝ) ^ (ℓ + 1) * (-1 : ℝ) ^ N *
          ((Nat.fib (2 * N - 2 * ℓ) : ℝ) + (-1 : ℝ) ^ N * (Nat.fib (2 * ℓ) : ℝ) +
            (-1 : ℝ) ^ (ℓ + 1) * (Nat.fib (2 * N) : ℝ)) := by
    rw [show (-1 : ℝ) ^ (N - ℓ + 1) = -(-1 : ℝ) ^ (N - ℓ) by rw [pow_succ]; ring,
      show (-1 : ℝ) ^ (ℓ + 1) = -(-1 : ℝ) ^ ℓ by rw [pow_succ]; ring,
      show (-1 : ℝ) ^ (N + 1) = -(-1 : ℝ) ^ N by rw [pow_succ]; ring, hεN]
    set a : ℝ := (-1 : ℝ) ^ (N - ℓ)
    set b : ℝ := (-1 : ℝ) ^ ℓ
    have ha2 : a ^ 2 = 1 := by
      dsimp only [a]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hb2 : b ^ 2 = 1 := hεℓ_sq
    linear_combination
      (a * (Nat.fib (2 * N - 2 * ℓ) : ℝ) + a ^ 2 * b * (Nat.fib (2 * ℓ) : ℝ) -
        a * b * (Nat.fib (2 * N) : ℝ)) * hb2 + (b * (Nat.fib (2 * ℓ) : ℝ)) * ha2
  have hden_rel :
      (-1 : ℝ) ^ N * ((Nat.lucas (2 * N) : ℝ) / 2) - 1 =
        (-1 : ℝ) ^ N * ((1 / 2 : ℝ) * (Nat.lucas (2 * N) : ℝ) - (-1 : ℝ) ^ N) := by
    calc
      (-1 : ℝ) ^ N * ((Nat.lucas (2 * N) : ℝ) / 2) - 1
        = (-1 : ℝ) ^ N * ((Nat.lucas (2 * N) : ℝ) / 2) - ((-1 : ℝ) ^ N) ^ 2 := by rw [hε_sq]
      _ = (-1 : ℝ) ^ N * ((1 / 2 : ℝ) * (Nat.lucas (2 * N) : ℝ) - (-1 : ℝ) ^ N) := by ring
  rw [hnum_rel, hden_rel] at h1'
  have hεℓ1_ne : (-1 : ℝ) ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hεN_ne : (-1 : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ (mul_ne_zero hεℓ1_ne hεN_ne)
  calc
    (-1 : ℝ) ^ (ℓ + 1) * (-1 : ℝ) ^ N *
        ((Nat.fib (2 * N - 2 * ℓ) : ℝ) + (-1 : ℝ) ^ N * (Nat.fib (2 * ℓ) : ℝ) +
          (-1 : ℝ) ^ (ℓ + 1) * (Nat.fib (2 * N) : ℝ))
      = ((-1 : ℝ) ^ (ℓ + 1) * Real.sqrt 5 * (Nat.fib ℓ : ℝ) ^ 2 *
            cycleResistanceConst N ^ ((-1 : ℤ) ^ N) +
          (-1 : ℝ) ^ ℓ * (Nat.fib (2 * ℓ) : ℝ)) *
          ((-1 : ℝ) ^ N * ((1 / 2 : ℝ) * (Nat.lucas (2 * N) : ℝ) - (-1 : ℝ) ^ N)) := h1'
    _ = (-1 : ℝ) ^ (ℓ + 1) * (-1 : ℝ) ^ N *
          ((Real.sqrt 5 * (Nat.fib ℓ : ℝ) ^ 2 * cycleResistanceConst N ^ ((-1 : ℤ) ^ N) -
              (Nat.fib (2 * ℓ) : ℝ)) *
            ((1 / 2 : ℝ) * (Nat.lucas (2 * N) : ℝ) - (-1 : ℝ) ^ N)) := by
        rw [show (-1 : ℝ) ^ (ℓ + 1) = -(-1 : ℝ) ^ ℓ by rw [pow_succ]; ring]
        ring

end Papers.arxiv_2403_12516
