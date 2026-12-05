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

public import Papers.arxiv_2403_12516.BejaiaPisa
public import Papers.arxiv_2403_12516.FurtherIdentities
public import Papers.arxiv_2403_12516.MainTheorems

/-!
# Source Statement Discrepancies and Concrete Counterexamples

This module records compiling counterexamples on genuine mathematical carriers (satisfying all
standing hypotheses of `arXiv:2403.12516v1`) for the statement discrepancies identified during
formalization:

1. **Leading sign in `(2.12)` and `(2.13)`**:
   `erratum_fib_chebyshev_sign_counterexample` refutes $F_n(2x) = -(-i)^{n-1} U_{n-1}(ix)$ at
   $n = 1$, $x = 1$ ($1 \ne -1$); repaired in `Polynomial.eval_fibonacciPoly_two_mul_complex`.
2. **Phase exponent sign in `(3.1)`**:
   `erratum_twisted_resolvent_phase_counterexample` refutes the positive phase exponent
   $e^{2\pi i \beta \ell / m}$ at $m = 2$, $\ell = 1$, $\beta = 1/4$, $s = 0$ (imaginary part $0$
   versus $\sqrt{2}$); repaired in `Polynomial.Chebyshev.sum_twisted_circle_resolvent`.
3. **Missing factor `-2` in Corollary 1.2**:
   `erratum_chebyshev_corollary_factor_counterexample` refutes
   $T_n(x)(1 - T_n(2x^2 - 1)) = x(x^2 - 1) U_{n-1}(x) U_{n-1}(2x^2 - 1)$ at $n = 1$, $x = 2$
   ($-12 \ne 6$); repaired in `chebyshev_functional_rel`.
4. **Parity condition in Proposition 5.5(iv)**:
   `erratum_prop2_iv_parity_counterexample` refutes the first branch of (iv) at $m = 6$, $\ell = 1$
   ($m \equiv 2 \pmod 4$, $\ell$ odd: rational $9/38$ versus irrational $(610\sqrt{5} + 4) /
   (2584\sqrt{5} - 2)$); repaired in `fib_hyperbolic_ratio_case4_odd_odd` and
   `fib_hyperbolic_ratio_case4_two_mod_four_odd`.
5. **Numerator Fibonacci index in Proposition 5.5(i) and (iii)**:
   `erratum_prop2_i_iii_index_counterexample` refutes the numerator index $3m/2 - 3\ell - 1$ at
   $m = 4$, $\ell = 1$ ($F_2 / F_6 = 1/8$ versus $(L_9 + L_3) / (L_{12} - 2) = 1/4$); repaired
   with $3m/2 - 3\ell$ in `fib_hyperbolic_ratio_case1` and `fib_hyperbolic_ratio_case3`.
6. **Fibonacci index in Example 5.9**:
   `erratum_example_bejaia_index_counterexample` refutes the numerator index $F_{2\ell k}$ in
   Example 5.9 at $k = 1$, $\ell = 1$, $N = 5$ ($48/125 \ne 50/125$); repaired with $F_{4\ell k}$
   in `bejaia_lucas_two_mul_fibonacci_identity`.

## Main declarations

* `erratum_fib_chebyshev_sign_counterexample`
* `erratum_twisted_resolvent_phase_counterexample`
* `erratum_chebyshev_corollary_factor_counterexample`
* `erratum_prop2_iv_parity_counterexample`
* `erratum_prop2_i_iii_index_counterexample`
* `erratum_example_bejaia_index_counterexample`

## Source correspondence

* `arXiv:2403.12516v1`: lines 298, 303, 309 (`(2.12)`, `(2.13)`), lines 378–382 (`(3.1)`),
  line 160 (Corollary 1.2), lines 729, 736, 741 (Proposition 5.5), and line 877 (Example 5.9).
-/

@[expose] public section

namespace Papers.arxiv_2403_12516

open Polynomial Polynomial.Chebyshev Real

private lemma lucas_two_eq : Nat.lucas 2 = 3 := by
  rw [show (2 : ℕ) = 0 + 2 by rfl, Nat.lucas_add_two, Nat.lucas_zero, Nat.lucas_one]

private lemma lucas_three_eq : Nat.lucas 3 = 4 := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, Nat.lucas_add_two, Nat.lucas_one, lucas_two_eq]

private lemma lucas_four_eq : Nat.lucas 4 = 7 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, Nat.lucas_add_two, lucas_two_eq, lucas_three_eq]

private lemma lucas_five_eq : Nat.lucas 5 = 11 := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, Nat.lucas_add_two, lucas_three_eq, lucas_four_eq]

private lemma lucas_six_eq : Nat.lucas 6 = 18 := by
  rw [show (6 : ℕ) = 4 + 2 by rfl, Nat.lucas_add_two, lucas_four_eq, lucas_five_eq]

private lemma lucas_seven_eq : Nat.lucas 7 = 29 := by
  rw [show (7 : ℕ) = 5 + 2 by rfl, Nat.lucas_add_two, lucas_five_eq, lucas_six_eq]

private lemma lucas_eight_eq : Nat.lucas 8 = 47 := by
  rw [show (8 : ℕ) = 6 + 2 by rfl, Nat.lucas_add_two, lucas_six_eq, lucas_seven_eq]

private lemma lucas_nine_eq : Nat.lucas 9 = 76 := by
  rw [show (9 : ℕ) = 7 + 2 by rfl, Nat.lucas_add_two, lucas_seven_eq, lucas_eight_eq]

private lemma lucas_ten_eq : Nat.lucas 10 = 123 := by
  rw [show (10 : ℕ) = 8 + 2 by rfl, Nat.lucas_add_two, lucas_eight_eq, lucas_nine_eq]

private lemma lucas_eleven_eq : Nat.lucas 11 = 199 := by
  rw [show (11 : ℕ) = 9 + 2 by rfl, Nat.lucas_add_two, lucas_nine_eq, lucas_ten_eq]

private lemma lucas_twelve_eq : Nat.lucas 12 = 322 := by
  rw [show (12 : ℕ) = 10 + 2 by rfl, Nat.lucas_add_two, lucas_ten_eq, lucas_eleven_eq]

private lemma lucas_thirteen_eq : Nat.lucas 13 = 521 := by
  rw [show (13 : ℕ) = 11 + 2 by rfl, Nat.lucas_add_two, lucas_eleven_eq, lucas_twelve_eq]

private lemma lucas_fourteen_eq : Nat.lucas 14 = 843 := by
  rw [show (14 : ℕ) = 12 + 2 by rfl, Nat.lucas_add_two, lucas_twelve_eq, lucas_thirteen_eq]

private lemma lucas_fifteen_eq : Nat.lucas 15 = 1364 := by
  rw [show (15 : ℕ) = 13 + 2 by rfl, Nat.lucas_add_two, lucas_thirteen_eq, lucas_fourteen_eq]

private lemma lucas_sixteen_eq : Nat.lucas 16 = 2207 := by
  rw [show (16 : ℕ) = 14 + 2 by rfl, Nat.lucas_add_two, lucas_fourteen_eq, lucas_fifteen_eq]

private lemma lucas_seventeen_eq : Nat.lucas 17 = 3571 := by
  rw [show (17 : ℕ) = 15 + 2 by rfl, Nat.lucas_add_two, lucas_fifteen_eq, lucas_sixteen_eq]

private lemma lucas_eighteen_eq : Nat.lucas 18 = 5778 := by
  rw [show (18 : ℕ) = 16 + 2 by rfl, Nat.lucas_add_two, lucas_sixteen_eq, lucas_seventeen_eq]

/-- Counterexample refuting `F_n(2x) = -(-i)^{n-1} U_{n-1}(ix)` at `n = 1` and `x = 1`:
`F_1(2) = 1 ≠ -1 = -(-i)^0 U_0(i)`. -/
theorem erratum_fib_chebyshev_sign_counterexample :
    (fibonacciPoly ℂ 1).eval (2 * (1 : ℂ)) ≠
      -(-Complex.I) ^ (1 - 1) * (U ℂ ((1 : ℤ) - 1)).eval (Complex.I * 1) := by
  simp
  norm_num

/-- Counterexample refuting the positive phase exponent `exp(2πi β ℓ / m)` in the twisted
discrete-circle resolvent sum at `m = 2`, `ℓ = 1`, `β = 1 / 4`, and `s = 0`: the left-hand side
is purely real (imaginary part `0`), whereas the right-hand side has imaginary part `√2 ≠ 0`. -/
theorem erratum_twisted_resolvent_phase_counterexample :
    (1 / (2 : ℂ)) * ∑ j ∈ Finset.range 2,
        Complex.exp (2 * Real.pi * Complex.I * (j * (1 : ℕ) : ℝ) / 2) /
          ((0 : ℂ) + 2 * (Real.sin (Real.pi * (j + (1 / 4 : ℝ)) / 2) : ℂ) ^ 2) ≠
      Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) * (1 : ℕ)) / 2) *
        ((U ℂ ((2 : ℤ) - (1 : ℕ) - 1)).eval ((0 : ℂ) + 1) +
          Complex.exp (2 * Real.pi * Complex.I * (1 / 4 : ℝ)) *
            (U ℂ ((1 : ℕ) - 1)).eval ((0 : ℂ) + 1)) /
        ((T ℂ 2).eval ((0 : ℂ) + 1) - (Real.cos (2 * Real.pi * (1 / 4 : ℝ)) : ℂ)) := by
  intro hEq
  have him := congrArg Complex.im hEq
  have hlhs_im : ((1 / (2 : ℂ)) * ∑ j ∈ Finset.range 2,
      Complex.exp (2 * Real.pi * Complex.I * (j * (1 : ℕ) : ℝ) / 2) /
        ((0 : ℂ) + 2 * (Real.sin (Real.pi * (j + (1 / 4 : ℝ)) / 2) : ℂ) ^ 2)).im = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, mul_one, zero_add]
    have hexp_zero : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (0 : ℝ) / 2) = 1 := by
      simp
    have hexp_pi : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 : ℝ) / 2) = -1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 : ℝ) / 2 = (Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
    rw [hexp_zero, hexp_pi]
    have hden0 : (2 : ℂ) * (Real.sin (Real.pi * (1 / 4 : ℝ) / 2) : ℂ) ^ 2 =
        ((2 * Real.sin (Real.pi * (1 / 4 : ℝ) / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hden1 : (2 : ℂ) * (Real.sin (Real.pi * (1 + (1 / 4 : ℝ)) / 2) : ℂ) ^ 2 =
        ((2 * Real.sin (Real.pi * (1 + (1 / 4 : ℝ)) / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hone_div : (1 / (2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hden0, hden1, hone_div, Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.div_ofReal_im, Complex.one_im, Complex.neg_im,
      neg_zero, zero_div, add_zero, mul_zero]
  have hrhs_im : (Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) * (1 : ℕ)) / 2) *
        ((U ℂ ((2 : ℤ) - (1 : ℕ) - 1)).eval ((0 : ℂ) + 1) +
          Complex.exp (2 * Real.pi * Complex.I * (1 / 4 : ℝ)) *
            (U ℂ ((1 : ℕ) - 1)).eval ((0 : ℂ) + 1)) /
        ((T ℂ 2).eval ((0 : ℂ) + 1) - (Real.cos (2 * Real.pi * (1 / 4 : ℝ)) : ℂ))).im =
      Real.cos (Real.pi / 4) + Real.sin (Real.pi / 4) := by
    simp only [Nat.cast_one, mul_one, zero_add, sub_self, U_zero, eval_one]
    have hU0 : (U ℂ ((2 : ℤ) - 1 - 1)).eval 1 = 1 := by
      rw [show (2 : ℤ) - 1 - 1 = 0 by rfl, U_zero, eval_one]
    have hT2 : (T ℂ 2).eval 1 = 1 := by
      rw [show (2 : ℤ) = 2 from rfl, T_two]
      simp
      norm_num
    have hcos : Real.cos (2 * Real.pi * (1 / 4 : ℝ)) = 0 := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hexp_half : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 / 4 : ℝ)) = Complex.I := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 4 : ℝ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hexp_quarter : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 / 4 : ℝ) / 2) =
        (Real.cos (Real.pi / 4) : ℂ) + (Real.sin (Real.pi / 4) : ℂ) * Complex.I := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 4 : ℝ) / 2 =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hU0, hT2, hcos, hexp_half, hexp_quarter]
    simp only [Complex.ofReal_zero, sub_zero, div_one, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.one_im, Complex.one_re, Complex.add_re]
    ring
  rw [hlhs_im, hrhs_im] at him
  have hcos_pos : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_pos : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

/-- Counterexample refuting `T_n(x) * (1 - T_n(2x^2 - 1)) = x(x^2 - 1) U_{n-1}(x) U_{n-1}(2x^2 - 1)`
at `n = 1` and `x = 2`: `-12 ≠ 6`. -/
theorem erratum_chebyshev_corollary_factor_counterexample :
    (T ℝ 1).eval 2 * (1 - (T ℝ 1).eval (2 * 2 ^ 2 - 1)) ≠
      2 * (2 ^ 2 - 1) * (U ℝ ((1 : ℤ) - 1)).eval 2 * (U ℝ ((1 : ℤ) - 1)).eval (2 * 2 ^ 2 - 1) := by
  have h := chebyshev_functional_rel_real 1 2
  push_cast at h
  rw [U_zero] at h
  rw [show (1 : ℤ) - 1 = 0 by rfl, U_zero]
  simp only [eval_one] at h ⊢
  have hT1 : (T ℝ 1).eval 2 = 2 := by rw [T_one, eval_X]
  rw [hT1] at h ⊢
  linarith

/-- Counterexample refuting the parity condition `"m not divisible by 4, ℓ odd"` for
`cFh((3m - 6ℓ - 2) / 4) / sFh(3m / 4) = (√5 F_{3m - 3ℓ} + L_{3ℓ}) / (√5 F_{3m} - 2)` at `m = 6`
and `ℓ = 1`: `9 / 38 ≠ (√5 F_{15} + L_3) / (√5 F_{18} - 2)`. -/
theorem erratum_prop2_iv_parity_counterexample :
    cFh (((3 * (6 : ℝ) - 6 * 1 - 2) / 4)) / sFh (3 * (6 : ℝ) / 4) ≠
      (Real.sqrt 5 * (Nat.fib (3 * 6 - 3 * 1) : ℝ) + (Nat.lucas (3 * 1) : ℝ)) /
        (Real.sqrt 5 * (Nat.fib (3 * 6) : ℝ) - 2) := by
  have hrep := fib_hyperbolic_ratio_case4_two_mod_four_odd (m := 6) (ℓ := 1) (by omega) (by omega)
    ⟨3, rfl⟩ ⟨0, rfl⟩
  push_cast at hrep
  rw [hrep]
  intro hEq
  have hF15 : Nat.fib 15 = 610 := by decide
  have hF18 : Nat.fib 18 = 2584 := by decide
  rw [show 3 * 6 - 3 * 1 = 15 by omega, show 3 * 1 = 3 by omega, show 3 * 6 = 18 by omega,
    lucas_fifteen_eq, lucas_three_eq, lucas_eighteen_eq, hF15, hF18] at hEq
  norm_num at hEq
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden : Real.sqrt 5 * 2584 - 2 ≠ 0 := by linarith
  have hcross := (div_eq_div_iff (by norm_num : (38 : ℝ) ≠ 0) hden).mp hEq
  have hrat : Real.sqrt 5 = 85 / 38 := by linarith
  have hsq := congrArg (· ^ 2) hrat
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Counterexample refuting the numerator index `3 * m / 2 - 3 * ℓ - 1` for `4 ∣ m` and `ℓ` odd at
`m = 4` and `ℓ = 1`: `F_2 / F_6 = 1 / 8 ≠ 1 / 4 = (L_9 + L_3) / (L_{12} - 2)`. -/
theorem erratum_prop2_i_iii_index_counterexample :
    (Nat.fib (3 * 4 / 2 - 3 * 1 - 1) : ℝ) / (Nat.fib (3 * 4 / 2) : ℝ) ≠
      ((Nat.lucas (3 * 4 - 3 * 1) : ℝ) + (Nat.lucas (3 * 1) : ℝ)) /
        ((Nat.lucas (3 * 4) : ℝ) - 2) := by
  have hF2 : Nat.fib 2 = 1 := by decide
  have hF6 : Nat.fib 6 = 8 := by decide
  simp only [show 3 * 4 / 2 - 3 * 1 - 1 = 2 by omega, show 3 * 4 / 2 = 6 by omega,
    show 3 * 4 - 3 * 1 = 9 by omega, show 3 * 1 = 3 by omega, show 3 * 4 = 12 by omega,
    hF2, hF6, lucas_nine_eq, lucas_three_eq, lucas_twelve_eq]
  norm_num

/-- Counterexample refuting the numerator index `F_{2ℓk}` at `N = L_{2k} + 2` for `k = 1`, `ℓ = 1`,
and `N = 5`: `(F_{10} + F_2 - F_6) / ((L_{10} + 2) F_2) = 48 / 125 ≠ 50 / 125`. -/
theorem erratum_example_bejaia_index_counterexample :
    let N := Nat.lucas (2 * 1) + 2
    ((Nat.fib (2 * N * 1) : ℝ) + (Nat.fib (2 * 1 * 1) : ℝ) -
          (Nat.fib (2 * (N - 2 * 1) * 1) : ℝ)) /
        (((Nat.lucas (2 * N * 1) : ℝ) + 2) * (Nat.fib (2 * 1) : ℝ)) ≠
      (1 / 2 : ℝ) * (bejaiaNumber N (2 * 1) -
        Real.sqrt ((N : ℝ) * ((N : ℝ) - 4)) * bejaiaNumber N 1 ^ 2 *
          oddCycleResistanceConst N) := by
  intro N
  have hN : N = 5 := by
    change Nat.lucas (2 * 1) + 2 = 5
    rw [show 2 * 1 = 2 by rfl, lucas_two_eq]
  have hodd : Odd (Nat.lucas (2 * 1)) := by
    rw [show 2 * 1 = 2 by rfl, lucas_two_eq]
    exact ⟨1, rfl⟩
  have hℓ_bound : 2 * 1 ≤ Nat.lucas (2 * 1) + 2 := by
    rw [show 2 * 1 = 2 by rfl, lucas_two_eq]
    omega
  have hrep :=
    bejaia_lucas_two_mul_fibonacci_identity (k := 1) (ℓ := 1) (by omega) hodd hℓ_bound
  dsimp only at hrep
  rw [← hrep, hN]
  have hF10 : Nat.fib 10 = 55 := by decide
  have hF2 : Nat.fib 2 = 1 := by decide
  have hF4 : Nat.fib 4 = 3 := by decide
  have hF6 : Nat.fib 6 = 8 := by decide
  simp only [mul_one, show 5 - 2 = 3 by omega, show 2 * 5 = 10 by omega, show 2 * 3 = 6 by omega,
    show 4 * 1 = 4 by omega, hF10, hF2, hF4, hF6, lucas_ten_eq]
  norm_num

end Papers.arxiv_2403_12516
