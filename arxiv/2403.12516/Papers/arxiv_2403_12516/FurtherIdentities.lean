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

public import Papers.arxiv_2403_12516.MainTheorems

/-!
# Further Identities: Trigonometric Sums, Fibonacci–Lucas Identities, and Hyperbolic Ratios

This module formalizes Sections 5.1–5.3 of Smajlović, Šabanac, and Šćeta, *Relations between
Chebyshev, Fibonacci and Lucas polynomials via trigonometric sums* (`arXiv:2403.12516v1`):

1. **Section 5.1 (Corollary 5.1, equations `(5.1)`–`(5.3)`)**: Trigonometric sums of
   $(x^2 + \sin^2(j\pi/(2m)))^{-1}$ and $(x^2 + 4\sin^2(j\pi/(2m)))^{-1}$ over $0 \le j < 2m$
   expressed in terms of Fibonacci, Lucas, Pell, and Pell–Lucas polynomials.
2. **Section 5.2 (Corollaries 5.3 and 5.4, equations `(5.4)`–`(5.9)`)**: Specializations at
   $x = 1/2$ and $x = 1$ and the resulting
   quadratic and weighted Fibonacci/Lucas/Pell identities.
3. **Section 5.3 (Proposition 5.5)**: Hyperbolic cosine kernel evaluation at
   $\lambda = 3\log\varphi$ and all parity cases relating $\mathrm{sFh}$, $\mathrm{cFh}$,
   Fibonacci numbers, and Lucas numbers (including the repaired parity condition in item (iv); see
   `Source discrepancies`).

## Main declarations

* `sum_inv_sq_add_sin_sq_eq_fib`,
  `sum_inv_sq_add_four_mul_sin_sq_eq_fib_lucas`,
  `sum_inv_sq_add_sin_sq_eq_pell_lucas`: Corollary 5.1.
* `sum_inv_quarter_add_sin_sq`,
  `sum_inv_one_add_four_mul_sin_sq`,
  `sum_inv_one_add_sin_sq`: Corollary 5.3.
* `pell_pellLucas_double_identity`,
  `fib_lucas_weighted_sum_ratio`,
  `fib_weighted_product_identity`: Corollary 5.4.
* `fib_hyperbolic_ratio_general`, `fib_hyperbolic_ratio_case1`,
  `fib_hyperbolic_ratio_case2`, `fib_hyperbolic_ratio_case3`,
  `fib_hyperbolic_ratio_case4_odd_odd`, `fib_hyperbolic_ratio_case4_odd_even`,
  `fib_hyperbolic_ratio_case4_two_mod_four_odd`: Proposition 5.5.

## Source correspondence

* Section 5.1 (`arXiv:2403.12516v1`, lines 590–640):
  * Corollary 5.1: `\label{sumeq2}` (`(5.1)`) `sum_inv_sq_add_sin_sq_eq_fib`, `\label{sumeq3}`
    (`(5.2)`) `sum_inv_sq_add_four_mul_sin_sq_eq_fib_lucas`, `\label{sumeq4}` (`(5.3)`)
    `sum_inv_sq_add_sin_sq_eq_pell_lucas`.
* Section 5.2 (`arXiv:2403.12516v1`, lines 655–717):
  * Corollary 5.3: `\label{sum3}` (`(5.4)`) `sum_inv_quarter_add_sin_sq`, `\label{sum4}` (`(5.5)`)
    `sum_inv_one_add_four_mul_sin_sq`, `\label{sum5}` (`(5.6)`) `sum_inv_one_add_sin_sq`.
  * Corollary 5.4: `\label{eq3}` (`(5.7)`) `pell_pellLucas_double_identity`, `\label{eq5}` (`(5.8)`)
    `fib_lucas_weighted_sum_ratio`, `\label{eq6}` (`(5.9)`) `fib_weighted_product_identity`.
* Section 5.3 (`arXiv:2403.12516v1`, lines 725–805):
  * Proposition 5.5: `fib_hyperbolic_ratio_general`,
    `fib_hyperbolic_ratio_case1`, `fib_hyperbolic_ratio_case2`, `fib_hyperbolic_ratio_case3`,
    `fib_hyperbolic_ratio_case4_odd_odd`, `fib_hyperbolic_ratio_case4_odd_even`,
    `fib_hyperbolic_ratio_case4_two_mod_four_odd`.

## Formalization Notes

* **Parity condition in Proposition 5.5(iv) of `arXiv:2403.12516v1`
  (lines 738–746)**: the first branch of (iv) states that
  $\mathrm{cFh}((3m - 6\ell - 2)/4) / \mathrm{sFh}(3m/4) =
  (\sqrt{5} F_{3m - 3\ell} + L_{3\ell}) / (\sqrt{5} F_{3m} - 2)$ for "$m$ not divisible by $4$,
  $\ell$ odd". When $m \equiv 2 \pmod 4$ and $\ell$ is odd (for example $m = 6$, $\ell = 1$), the
  ratio equals $(L_{3m - 3\ell} + L_{3\ell}) / (L_{3m} - 2) = 9 / 38$, whereas the stated formula
  evaluates to $(610\sqrt{5} + 4) / (2584\sqrt{5} - 2)$. The stated formula holds when $m$ is odd
  and $\ell$ is odd (`fib_hyperbolic_ratio_case4_odd_odd`), while for $m \equiv 2 \pmod 4$ and
  $\ell$ odd the value is $(L_{3m - 3\ell} + L_{3\ell}) / (L_{3m} - 2)$
  (`fib_hyperbolic_ratio_case4_two_mod_four_odd`).
* **Numerator Fibonacci index in Proposition 5.5(i) and (iii) of
  `arXiv:2403.12516v1` (lines 729, 736)**: the preprint writes $F_{\frac{3m}{2} - 3\ell - 1}$ in
  the numerator of items (i) and (iii), whereas evaluating $\mathrm{cFh}((3m - 6\ell - 2)/4)$ via
  `(2.16)` ($\mathrm{cFh}(k) = F_{2k+1}$) yields $F_{\frac{3m}{2} - 3\ell}$ (for example, at
  $m = 4, \ell = 1$, $F_2 / F_6 = 1/8 \ne 1/4 = (L_9 + L_3)/(L_{12} - 2)$), formalized in
  `fib_hyperbolic_ratio_case1` and `fib_hyperbolic_ratio_case3`.
-/

@[expose] public section

namespace Papers.arxiv_2403_12516

open Polynomial Polynomial.Chebyshev Real

/-! ### Section 5.1: Trigonometric sums and Fibonacci, Lucas, Pell, Pell–Lucas polynomials -/

/-- Trigonometric sum of `(x^2 + 4 sin^2(jπ / (2m)))⁻¹` over `0 ≤ j < 2m` expressed in terms of
Fibonacci and Lucas polynomials (`1 ≤ m`, `x ≠ 0`):
`∑_{j=0}^{2m-1} 1 / (x^2 + 4 sin^2(jπ / (2m))) =
  (2m L_{2m}(x) - x F_{2m}(x)) / (x(x^2 + 4) F_{2m}(x)) + 1 / (x^2 + 4)`. -/
theorem sum_inv_sq_add_four_mul_sin_sq_eq_fib_lucas {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≠ 0) :
    ∑ j ∈ Finset.range (2 * m), 1 / (x ^ 2 + 4 * Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      (2 * (m : ℝ) * (lucasPoly ℝ (2 * m)).eval x - x * (fibonacciPoly ℝ (2 * m)).eval x) /
        (x * (x ^ 2 + 4) * (fibonacciPoly ℝ (2 * m)).eval x) + 1 / (x ^ 2 + 4) := by
  have h := half_sum_inv_half_sq_add_two_sin_sq_two_mul_eq_fib_lucas hm hx
  have hF_ne : (fibonacciPoly ℝ (2 * m)).eval x ≠ 0 :=
    eval_fibonacciPoly_real_ne_zero (by omega) hx
  have hsum : ∑ j ∈ Finset.range (2 * m), 1 / (x ^ 2 + 4 * Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m),
        1 / (x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hden1 : x ^ 2 + 4 * Real.sin (j * Real.pi / (2 * m)) ^ 2 ≠ 0 := by positivity
    have hden2 : x ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2 ≠ 0 := by positivity
    field_simp [hden1, hden2]
    ring
  rw [hsum, h]
  field_simp [hx, hF_ne]
  ring

/-- Trigonometric sum of `(x^2 + sin^2(jπ / (2m)))⁻¹` over `0 ≤ j < 2m` expressed in terms of
Fibonacci polynomials (`1 ≤ m`, `x ≠ 0`):
`∑_{j=0}^{2m-1} 1 / (x^2 + sin^2(jπ / (2m))) =
  ((2m - 1) F_{2m+1}(2x) + (2m + 1) F_{2m-1}(2x)) / (2x(x^2 + 1) F_{2m}(2x)) + 1 / (x^2 + 1)`. -/
theorem sum_inv_sq_add_sin_sq_eq_fib {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≠ 0) :
    ∑ j ∈ Finset.range (2 * m), 1 / (x ^ 2 + Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      ((2 * (m : ℝ) - 1) * (fibonacciPoly ℝ (2 * m + 1)).eval (2 * x) +
        (2 * (m : ℝ) + 1) * (fibonacciPoly ℝ (2 * m - 1)).eval (2 * x)) /
        (2 * x * (x ^ 2 + 1) * (fibonacciPoly ℝ (2 * m)).eval (2 * x)) + 1 / (x ^ 2 + 1) := by
  have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
  have h := half_sum_inv_half_sq_add_two_sin_sq_two_mul_eq_fib_lucas hm h2x
  have hF_ne : (fibonacciPoly ℝ (2 * m)).eval (2 * x) ≠ 0 :=
    eval_fibonacciPoly_real_ne_zero (by omega) h2x
  have hsum : ∑ j ∈ Finset.range (2 * m), 1 / (x ^ 2 + Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      4 * ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m),
        1 / ((2 * x) ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2)) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hden1 : x ^ 2 + Real.sin (j * Real.pi / (2 * m)) ^ 2 ≠ 0 := by positivity
    have hden2 : (2 * x) ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2 ≠ 0 := by positivity
    field_simp [hden1, hden2]
    ring
  have hL : (lucasPoly ℝ (2 * m)).eval (2 * x) =
      (fibonacciPoly ℝ (2 * m + 1)).eval (2 * x) + (fibonacciPoly ℝ (2 * m - 1)).eval (2 * x) := by
    have hidx : 2 * m = (2 * m - 1) + 1 := by omega
    have hidx2 : (2 * m - 1) + 2 = 2 * m + 1 := by omega
    conv_lhs => rw [hidx, lucasPoly_succ, hidx2]
    rw [eval_add, add_comm]
  have hF_rec : (fibonacciPoly ℝ (2 * m + 1)).eval (2 * x) -
        (fibonacciPoly ℝ (2 * m - 1)).eval (2 * x) =
      2 * x * (fibonacciPoly ℝ (2 * m)).eval (2 * x) := by
    have hidx : 2 * m + 1 = (2 * m - 1) + 2 := by omega
    have hidx1 : (2 * m - 1) + 1 = 2 * m := by omega
    rw [hidx, fibonacciPoly_add_two, hidx1]
    simp
  rw [hsum, h, hL]
  calc
    4 * (2 * (m : ℝ) *
        ((fibonacciPoly ℝ (2 * m + 1)).eval (2 * x) +
          (fibonacciPoly ℝ (2 * m - 1)).eval (2 * x)) /
        (2 * x * ((2 * x) ^ 2 + 4) * (fibonacciPoly ℝ (2 * m)).eval (2 * x)))
      = ((2 * (m : ℝ) - 1) * (fibonacciPoly ℝ (2 * m + 1)).eval (2 * x) +
          (2 * (m : ℝ) + 1) * (fibonacciPoly ℝ (2 * m - 1)).eval (2 * x)) /
          (2 * x * (x ^ 2 + 1) * (fibonacciPoly ℝ (2 * m)).eval (2 * x)) +
        ((fibonacciPoly ℝ (2 * m + 1)).eval (2 * x) -
          (fibonacciPoly ℝ (2 * m - 1)).eval (2 * x)) /
          (2 * x * (x ^ 2 + 1) * (fibonacciPoly ℝ (2 * m)).eval (2 * x)) := by
        field_simp [hx, hF_ne]
        ring
    _ = ((2 * (m : ℝ) - 1) * (fibonacciPoly ℝ (2 * m + 1)).eval (2 * x) +
          (2 * (m : ℝ) + 1) * (fibonacciPoly ℝ (2 * m - 1)).eval (2 * x)) /
          (2 * x * (x ^ 2 + 1) * (fibonacciPoly ℝ (2 * m)).eval (2 * x)) +
        1 / (x ^ 2 + 1) := by
        rw [hF_rec]
        field_simp [hx, hF_ne]

/-- Trigonometric sum of `(x^2 + sin^2(jπ / (2m)))⁻¹` over `0 ≤ j < 2m` expressed in terms of
Pell and Pell–Lucas polynomials (`1 ≤ m`, `x ≠ 0`):
`∑_{j=0}^{2m-1} 1 / (x^2 + sin^2(jπ / (2m))) =
  (m Q_{2m}(x) - x P_{2m}(x)) / (x(x^2 + 1) P_{2m}(x)) + 1 / (x^2 + 1)`. -/
theorem sum_inv_sq_add_sin_sq_eq_pell_lucas {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≠ 0) :
    ∑ j ∈ Finset.range (2 * m), 1 / (x ^ 2 + Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      ((m : ℝ) * (pellLucasPoly ℝ (2 * m)).eval x - x * (pellPoly ℝ (2 * m)).eval x) /
        (x * (x ^ 2 + 1) * (pellPoly ℝ (2 * m)).eval x) + 1 / (x ^ 2 + 1) := by
  have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
  have h := sum_inv_sq_add_four_mul_sin_sq_eq_fib_lucas hm h2x
  have hF_ne : (fibonacciPoly ℝ (2 * m)).eval (2 * x) ≠ 0 :=
    eval_fibonacciPoly_real_ne_zero (by omega) h2x
  rw [eval_pellPoly, eval_pellLucasPoly]
  have hsum : ∑ j ∈ Finset.range (2 * m), 1 / (x ^ 2 + Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      4 * ∑ j ∈ Finset.range (2 * m),
        1 / ((2 * x) ^ 2 + 4 * Real.sin (j * Real.pi / (2 * m)) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hden1 : x ^ 2 + Real.sin (j * Real.pi / (2 * m)) ^ 2 ≠ 0 := by positivity
    have hden2 : (2 * x) ^ 2 + 4 * Real.sin (j * Real.pi / (2 * m)) ^ 2 ≠ 0 := by positivity
    field_simp [hden1, hden2]
    ring
  rw [hsum, h]
  field_simp [hx, hF_ne]
  ring

/-! ### Section 5.2: Identities involving Fibonacci, Lucas, Pell, and Pell–Lucas numbers -/

/-- Trigonometric sum at `x = 1 / 2` for every `1 ≤ m`:
`∑_{j=1}^{2m-1} 1 / (1/4 + sin^2(jπ / (2m))) =
  (4 / 5) * (((2m - 1) F_{2m+1} + (2m + 1) F_{2m-1}) / F_{2m}) - 16 / 5`. -/
theorem sum_inv_quarter_add_sin_sq {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Ico 1 (2 * m), 1 / (1 / 4 + Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      (4 / 5 : ℝ) * (((2 * (m : ℝ) - 1) * (Nat.fib (2 * m + 1) : ℝ) +
          (2 * (m : ℝ) + 1) * (Nat.fib (2 * m - 1) : ℝ)) / (Nat.fib (2 * m) : ℝ)) - 16 / 5 := by
  have h := sum_inv_sq_add_sin_sq_eq_fib hm (x := 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, show 2 * (1 / 2 : ℝ) = 1 by norm_num,
    eval_one_fibonacciPoly, eval_one_fibonacciPoly, eval_one_fibonacciPoly] at h
  have hsplit : ∑ j ∈ Finset.range (2 * m), 1 / (1 / 4 + Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      4 + ∑ j ∈ Finset.Ico 1 (2 * m), 1 / (1 / 4 + Real.sin (j * Real.pi / (2 * m)) ^ 2) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * m)]
    simp
  rw [hsplit] at h
  have hfib_ne : (Nat.fib (2 * m) : ℝ) ≠ 0 := by
    have hp : 0 < Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
    positivity
  calc
    ∑ j ∈ Finset.Ico 1 (2 * m), 1 / (1 / 4 + Real.sin (j * Real.pi / (2 * m)) ^ 2)
      = ((2 * (m : ℝ) - 1) * (Nat.fib (2 * m + 1) : ℝ) +
          (2 * (m : ℝ) + 1) * (Nat.fib (2 * m - 1) : ℝ)) /
          (2 * (1 / 2) * (1 / 4 + 1) * (Nat.fib (2 * m) : ℝ)) + 1 / (1 / 4 + 1) - 4 := by
        linarith
    _ = (4 / 5 : ℝ) * (((2 * (m : ℝ) - 1) * (Nat.fib (2 * m + 1) : ℝ) +
          (2 * (m : ℝ) + 1) * (Nat.fib (2 * m - 1) : ℝ)) / (Nat.fib (2 * m) : ℝ)) - 16 / 5 := by
        field_simp [hfib_ne]
        ring

/-- Trigonometric sum `∑_{j=0}^{2m-1} 1 / (1 + 4 sin^2(jπ / (2m))) = 2m L_{2m} / (5 F_{2m})`
for every `1 ≤ m`. -/
theorem sum_inv_one_add_four_mul_sin_sq {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (2 * m), 1 / (1 + 4 * Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      (2 * (m : ℝ) * (Nat.lucas (2 * m) : ℝ)) / (5 * (Nat.fib (2 * m) : ℝ)) := by
  have h := sum_inv_sq_add_four_mul_sin_sq_eq_fib_lucas hm (x := 1) one_ne_zero
  rw [one_pow, eval_one_lucasPoly, eval_one_fibonacciPoly] at h
  have hfib_ne : (Nat.fib (2 * m) : ℝ) ≠ 0 := by
    have hp : 0 < Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
    positivity
  rw [h]
  field_simp [hfib_ne]
  ring

/-- Trigonometric sum `∑_{j=0}^{2m-1} 1 / (1 + sin^2(jπ / (2m))) = m Q_{2m} / P_{2m}` where
`Q_n = L_n(2) / 2`, for every `1 ≤ m`. -/
theorem sum_inv_one_add_sin_sq {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (2 * m), 1 / (1 + Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      ((m : ℝ) * (companionPellLucas (2 * m) : ℝ)) / (Nat.pell (2 * m) : ℝ) := by
  have h := sum_inv_sq_add_sin_sq_eq_pell_lucas hm (x := 1) one_ne_zero
  rw [one_pow, eval_one_pellLucasPoly, eval_one_pellPoly] at h
  have hQ2 : (Nat.pellLucas (2 * m) : ℝ) = 2 * (companionPellLucas (2 * m) : ℝ) := by
    exact_mod_cast (two_mul_companionPellLucas (2 * m)).symm
  rw [hQ2] at h
  have hp_ne : (Nat.pell (2 * m) : ℝ) ≠ 0 := by
    have hp : 0 < Nat.pell (2 * m) := Nat.pell_pos (by omega)
    positivity
  rw [h]
  field_simp [hp_ne]
  ring

/-- Quadratic Pell and companion Pell–Lucas identity
`2 * P_{2m} * P_{4m} = Q_{2m} * (Q_{4m} - 1)` in `ℕ` (`Q_n = L_n(2) / 2`) for every `1 ≤ m`. -/
theorem pell_pellLucas_double_identity {m : ℕ} (hm : 1 ≤ m) :
    2 * Nat.pell (2 * m) * Nat.pell (4 * m) =
      companionPellLucas (2 * m) * (companionPellLucas (4 * m) - 1) := by
  have hres := half_sum_inv_half_sq_add_two_sin_sq_two_mul_eq_chebyshev hm (x := 2) two_ne_zero
  have hU_idx : (2 * (m : ℤ) - 1) = (((2 * m : ℕ) : ℤ) - 1) := by push_cast; rfl
  have hT_idx : (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) := by push_cast; rfl
  rw [show (2 : ℝ) ^ 2 / 2 + 1 = 3 by norm_num, hU_idx, hT_idx, chebyshev_U_eval_three_real,
    chebyshev_T_eval_three_eq_companionPellLucas] at hres
  have hmul_idx : 2 * (2 * m) = 4 * m := by ring
  rw [hmul_idx] at hres
  have hsum : ∑ j ∈ Finset.range (2 * m), 1 / (1 + Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      4 * ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m),
        1 / ((2 : ℝ) ^ 2 / 2 + 2 * Real.sin (Real.pi * j / (2 * m)) ^ 2)) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hang : Real.pi * (j : ℝ) / (2 * m) = j * Real.pi / (2 * m) := by ring
    rw [hang]
    have hden1 : 1 + Real.sin (j * Real.pi / (2 * m)) ^ 2 ≠ 0 := by positivity
    have hden2 : (2 : ℝ) ^ 2 / 2 + 2 * Real.sin (j * Real.pi / (2 * m)) ^ 2 ≠ 0 := by positivity
    field_simp [hden1, hden2]
    ring
  rw [hres, sum_inv_one_add_sin_sq hm] at hsum
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_ne : (Nat.pell (2 * m) : ℝ) ≠ 0 := by
    have hp : 0 < Nat.pell (2 * m) := Nat.pell_pos (by omega)
    positivity
  have hQ_gt : 1 < companionPellLucas (4 * m) := one_lt_companionPellLucas (by omega)
  have hQ_ne : (companionPellLucas (4 * m) : ℝ) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < companionPellLucas (4 * m) := by exact_mod_cast hQ_gt
    linarith
  have hreal : (2 * (Nat.pell (2 * m) : ℝ) * (Nat.pell (4 * m) : ℝ)) =
      (companionPellLucas (2 * m) : ℝ) * ((companionPellLucas (4 * m) : ℝ) - 1) := by
    have hsum' : ((m : ℝ) * (companionPellLucas (2 * m) : ℝ)) / (Nat.pell (2 * m) : ℝ) =
        (2 * (m : ℝ) * (Nat.pell (4 * m) : ℝ)) / ((companionPellLucas (4 * m) : ℝ) - 1) := by
      rw [hsum]
      ring
    have hcross := (div_eq_div_iff hp_ne hQ_ne).mp hsum'
    apply mul_left_cancel₀ hm0
    linear_combination -hcross
  have hcast : ((2 * Nat.pell (2 * m) * Nat.pell (4 * m) : ℕ) : ℝ) =
      ((companionPellLucas (2 * m) * (companionPellLucas (4 * m) - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_one]
    exact hreal
  exact Nat.cast_injective hcast

/-- Weighted Fibonacci–Lucas identity
`(2m - 1) F_{2m+1} + (2m + 1) F_{2m-1} + F_{2m} = 10 m F_{4m} F_{2m} / (L_{4m} - 2)`
for every `1 ≤ m`. -/
theorem fib_lucas_weighted_sum_ratio {m : ℕ} (hm : 1 ≤ m) :
    (2 * (m : ℝ) - 1) * (Nat.fib (2 * m + 1) : ℝ) +
        (2 * (m : ℝ) + 1) * (Nat.fib (2 * m - 1) : ℝ) + (Nat.fib (2 * m) : ℝ) =
      (10 * (m : ℝ) * (Nat.fib (4 * m) : ℝ) * (Nat.fib (2 * m) : ℝ)) /
        ((Nat.lucas (4 * m) : ℝ) - 2) := by
  have hres := half_sum_inv_half_sq_add_two_sin_sq_two_mul_eq_chebyshev hm (x := 1) one_ne_zero
  have hU_idx : (2 * (m : ℤ) - 1) = (((2 * m : ℕ) : ℤ) - 1) := by push_cast; rfl
  have hT_idx : (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) := by push_cast; rfl
  rw [show (1 : ℝ) ^ 2 / 2 + 1 = 3 / 2 by norm_num, hU_idx, hT_idx, T_eval_three_halves] at hres
  have hU : (U ℝ (((2 * m : ℕ) : ℤ) - 1)).eval (3 / 2) = (Nat.fib (4 * m) : ℝ) := by
    have hidx : (((2 * m : ℕ) : ℤ) - 1) = ((2 * m - 1 : ℕ) : ℤ) := by omega
    rw [hidx, U_eval_three_halves, show 2 * (2 * m - 1) + 2 = 4 * m by omega]
  rw [hU, show 2 * (2 * m) = 4 * m by ring] at hres
  have hsum : ∑ j ∈ Finset.Ico 1 (2 * m), 1 / (1 / 4 + Real.sin (j * Real.pi / (2 * m)) ^ 2) =
      4 * ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * m),
        1 / ((1 : ℝ) ^ 2 / 2 + 2 * Real.sin (Real.pi * j / (2 * m)) ^ 2)) - 4 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * m)]
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, one_pow]
    have hpull : ∑ j ∈ Finset.Ico 1 (2 * m),
          1 / ((1 : ℝ) / 2 + 2 * Real.sin (Real.pi * j / (2 * m)) ^ 2) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.Ico 1 (2 * m),
          1 / (1 / 4 + Real.sin (j * Real.pi / (2 * m)) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hang : Real.pi * (j : ℝ) / (2 * m) = j * Real.pi / (2 * m) := by ring
      rw [hang]
      have hden : 1 / 4 + Real.sin (j * Real.pi / (2 * m)) ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
    rw [hpull]
    ring
  rw [hres, sum_inv_quarter_add_sin_sq hm] at hsum
  have hfib_ne : (Nat.fib (2 * m) : ℝ) ≠ 0 := by
    have hp : 0 < Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
    positivity
  have hL_gt : 2 < Nat.lucas (4 * m) := by
    have hmono := Nat.lucas_strictMonoOn.monotoneOn
      (show (1 : ℕ) ≤ 2 by omega) (show (1 : ℕ) ≤ 4 * m by omega) (by omega)
    rw [Nat.lucas_two] at hmono
    omega
  have hL_ne : (Nat.lucas (4 * m) : ℝ) - 2 ≠ 0 := by
    have h1 : (2 : ℝ) < Nat.lucas (4 * m) := by exact_mod_cast hL_gt
    linarith
  have hL_half_ne : (Nat.lucas (4 * m) : ℝ) / 2 - 1 ≠ 0 := fun h0 ↦ hL_ne (by linarith)
  have hstep1 :
      ((2 * (m : ℝ) - 1) * (Nat.fib (2 * m + 1) : ℝ) +
          (2 * (m : ℝ) + 1) * (Nat.fib (2 * m - 1) : ℝ)) / (Nat.fib (2 * m) : ℝ) =
        (10 * (m : ℝ) * (Nat.fib (4 * m) : ℝ)) / ((Nat.lucas (4 * m) : ℝ) - 2) - 1 := by
    have h1 : (4 / 5 : ℝ) * (((2 * (m : ℝ) - 1) * (Nat.fib (2 * m + 1) : ℝ) +
          (2 * (m : ℝ) + 1) * (Nat.fib (2 * m - 1) : ℝ)) / (Nat.fib (2 * m) : ℝ)) =
        4 * (m : ℝ) * ((Nat.fib (4 * m) : ℝ) / ((Nat.lucas (4 * m) : ℝ) / 2 - 1)) - 4 / 5 := by
      linear_combination hsum
    have h2 : 4 * (m : ℝ) * ((Nat.fib (4 * m) : ℝ) / ((Nat.lucas (4 * m) : ℝ) / 2 - 1)) =
        8 * (m : ℝ) * (Nat.fib (4 * m) : ℝ) / ((Nat.lucas (4 * m) : ℝ) - 2) := by
      field_simp [hL_half_ne, hL_ne]
      ring
    linear_combination (5 / 4 : ℝ) * h1 + (5 / 4 : ℝ) * h2
  have hstep2 := (div_eq_iff hfib_ne).mp hstep1
  rw [eq_div_iff hL_ne]
  calc
    ((2 * (m : ℝ) - 1) * (Nat.fib (2 * m + 1) : ℝ) +
        (2 * (m : ℝ) + 1) * (Nat.fib (2 * m - 1) : ℝ) + (Nat.fib (2 * m) : ℝ)) *
      ((Nat.lucas (4 * m) : ℝ) - 2)
      = (((2 * (m : ℝ) - 1) * (Nat.fib (2 * m + 1) : ℝ) +
          (2 * (m : ℝ) + 1) * (Nat.fib (2 * m - 1) : ℝ)) + (Nat.fib (2 * m) : ℝ)) *
        ((Nat.lucas (4 * m) : ℝ) - 2) := by ring
    _ = ((10 * (m : ℝ) * (Nat.fib (4 * m) : ℝ)) / ((Nat.lucas (4 * m) : ℝ) - 2) - 1) *
          (Nat.fib (2 * m) : ℝ) * ((Nat.lucas (4 * m) : ℝ) - 2) +
        (Nat.fib (2 * m) : ℝ) * ((Nat.lucas (4 * m) : ℝ) - 2) := by
      rw [add_mul, hstep2]
    _ = 10 * (m : ℝ) * (Nat.fib (4 * m) : ℝ) * (Nat.fib (2 * m) : ℝ) := by
      field_simp [hL_ne]
      ring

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

private lemma coe_lucas_four_mul_eq (m : ℕ) :
    (Nat.lucas (4 * m) : ℝ) = 5 * (Nat.fib (2 * m) : ℝ) ^ 2 + 2 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hprod : goldenRatio ^ (2 * m) * goldenConj ^ (2 * m) = 1 := by
    rw [← mul_pow, goldenRatio_mul_goldenConj]
    exact Even.neg_one_pow ⟨m, by ring⟩
  have hgr : goldenRatio ^ (4 * m) = (goldenRatio ^ (2 * m)) ^ 2 := by
    rw [show 4 * m = 2 * m * 2 by ring, pow_mul]
  have hgc : goldenConj ^ (4 * m) = (goldenConj ^ (2 * m)) ^ 2 := by
    rw [show 4 * m = 2 * m * 2 by ring, pow_mul]
  have hdiv : ((goldenRatio ^ (2 * m) - goldenConj ^ (2 * m)) / Real.sqrt 5) ^ 2 =
      (goldenRatio ^ (2 * m) - goldenConj ^ (2 * m)) ^ 2 / 5 := by
    rw [div_pow, hs5]
  rw [coe_lucas_eq, coe_fib_eq, hgr, hgc, hdiv]
  linear_combination 2 * hprod

/-- Weighted Fibonacci product identity
`(2m - 1) F_{2m} F_{2m+1} + (2m + 1) F_{2m-1} F_{2m} + F_{2m}^2 = 2m F_{4m}`
for every `1 ≤ m`. -/
theorem fib_weighted_product_identity {m : ℕ} (hm : 1 ≤ m) :
    (2 * (m : ℝ) - 1) * (Nat.fib (2 * m) : ℝ) * (Nat.fib (2 * m + 1) : ℝ) +
        (2 * (m : ℝ) + 1) * (Nat.fib (2 * m - 1) : ℝ) * (Nat.fib (2 * m) : ℝ) +
        (Nat.fib (2 * m) : ℝ) ^ 2 =
      2 * (m : ℝ) * (Nat.fib (4 * m) : ℝ) := by
  have h := fib_lucas_weighted_sum_ratio hm
  rw [coe_lucas_four_mul_eq] at h
  have hfib_ne : (Nat.fib (2 * m) : ℝ) ≠ 0 := by
    have hp : 0 < Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
    positivity
  have hden_ne : 5 * (Nat.fib (2 * m) : ℝ) ^ 2 + 2 - 2 ≠ 0 := by
    have hsq : 0 < (Nat.fib (2 * m) : ℝ) ^ 2 := sq_pos_of_ne_zero hfib_ne
    linarith
  have hcross := (div_eq_iff hden_ne).mp h.symm
  apply mul_left_cancel₀ (show (5 * (Nat.fib (2 * m) : ℝ)) ≠ 0 by positivity)
  linear_combination -hcross

/-! ### Section 5.3: Identities involving Fibonacci hyperbolic functions -/

private lemma complex_ofReal_eval_T (n : ℤ) (x : ℝ) :
    (((T ℝ n).eval x : ℝ) : ℂ) = (T ℂ n).eval (x : ℂ) := by
  rw [← Polynomial.Chebyshev.map_T (algebraMap ℝ ℂ), Polynomial.eval_map]
  simp [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]

private lemma complex_ofReal_eval_U (n : ℤ) (x : ℝ) :
    (((U ℝ n).eval x : ℝ) : ℂ) = (U ℂ n).eval (x : ℂ) := by
  rw [← Polynomial.Chebyshev.map_U (algebraMap ℝ ℂ), Polynomial.eval_map]
  simp [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]

private lemma one_lt_chebyshevT_eval_sqrt_five {m : ℕ} (hm : 1 ≤ m) :
    1 < (T ℝ m).eval (Real.sqrt 5) := by
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · rw [T_eval_sqrt_five_of_even hm_even]
    have hL_gt : 2 < Nat.lucas (3 * m) := by
      have hmono := Nat.lucas_strictMonoOn.monotoneOn
        (show (1 : ℕ) ≤ 2 by omega) (show (1 : ℕ) ≤ 3 * m by omega) (by omega)
      rw [Nat.lucas_two] at hmono
      omega
    have hL_real : (2 : ℝ) < Nat.lucas (3 * m) := by exact_mod_cast hL_gt
    linarith
  · rw [T_eval_sqrt_five_of_odd hm_odd]
    have hF_ge : 2 ≤ Nat.fib (3 * m) := by
      have hmono := Nat.fib_mono (show 3 ≤ 3 * m by omega)
      rw [show Nat.fib 3 = 2 by decide] at hmono
      exact hmono
    have hF_real : (2 : ℝ) ≤ Nat.fib (3 * m) := by exact_mod_cast hF_ge
    have h5 : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith

private lemma cosh_three_mul_log_goldenRatio :
    Real.cosh (3 * Real.log goldenRatio) = Real.sqrt 5 := by
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [Real.cosh_eq, show 3 * Real.log goldenRatio = Real.log goldenRatio * 3 by ring,
    ← Real.rpow_def_of_pos goldenRatio_pos,
    show -(Real.log goldenRatio * 3) = Real.log goldenRatio * (-3 : ℝ) by ring,
    ← Real.rpow_def_of_pos goldenRatio_pos,
    show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg goldenRatio_pos.le,
    h3, Real.rpow_natCast, ← inv_pow, inv_goldenRatio]
  have hodd : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hfib3 : goldenRatio ^ 3 - goldenConj ^ 3 = (Nat.fib 3 : ℝ) * Real.sqrt 5 := by
    rw [coe_fib_eq, div_mul_cancel₀ _ (by positivity)]
  rw [hodd.neg_pow, ← sub_eq_add_neg, hfib3, show Nat.fib 3 = 2 by decide]
  push_cast
  ring

private lemma sinh_three_mul_log_goldenRatio :
    Real.sinh (3 * Real.log goldenRatio) = 2 := by
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [Real.sinh_eq, show 3 * Real.log goldenRatio = Real.log goldenRatio * 3 by ring,
    ← Real.rpow_def_of_pos goldenRatio_pos,
    show -(Real.log goldenRatio * 3) = Real.log goldenRatio * (-3 : ℝ) by ring,
    ← Real.rpow_def_of_pos goldenRatio_pos,
    show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg goldenRatio_pos.le,
    h3, Real.rpow_natCast, ← inv_pow, inv_goldenRatio]
  have hodd : Odd (3 : ℕ) := ⟨1, rfl⟩
  rw [hodd.neg_pow, sub_neg_eq_add, ← coe_lucas_eq, show (3 : ℕ) = 1 + 2 by rfl, Nat.lucas_add_two,
    Nat.lucas_one, Nat.lucas_two]
  norm_num

/-- General Fibonacci hyperbolic ratio `cFh((3m - 6ℓ - 2) / 4) / (2 sFh(3m / 4))` expressed in
terms of Chebyshev polynomials at `√5` for `1 ≤ m` and `2 * ℓ < m`. -/
theorem fib_hyperbolic_ratio_general {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 * ℓ < m) :
    cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / (2 * sFh (3 * (m : ℝ) / 4)) =
      ((U ℝ ((m : ℤ) - ℓ - 1)).eval (Real.sqrt 5) +
          (U ℝ ((ℓ : ℤ) - 1)).eval (Real.sqrt 5)) /
        ((T ℝ m).eval (Real.sqrt 5) - 1) := by
  have hlam : 3 * Real.log goldenRatio ≠ 0 := by
    have hlog : 0 < Real.log goldenRatio := Real.log_pos one_lt_goldenRatio
    positivity
  have hwu := sum_cos_div_cosh_sub_cos hm (by omega : ℓ ≤ m) hlam
  rw [cosh_three_mul_log_goldenRatio, sinh_three_mul_log_goldenRatio] at hwu
  have hT_gt : 1 < (T ℝ m).eval (Real.sqrt 5) := one_lt_chebyshevT_eval_sqrt_five hm
  have hT_complex : (T ℂ m).eval (((Real.sqrt 5 - 1 : ℝ) : ℂ) + 1) ≠ 1 := by
    rw [show (((Real.sqrt 5 - 1 : ℝ) : ℂ) + 1) = ((Real.sqrt 5 : ℝ) : ℂ) by push_cast; ring,
      ← complex_ofReal_eval_T]
    exact_mod_cast hT_gt.ne'
  have hres := congrArg Complex.re (sum_circle_resolvent hm (by omega : ℓ ≤ m) hT_complex)
  have hlhs : ((1 / (m : ℂ)) * ∑ j ∈ Finset.range m,
      Complex.exp (2 * Real.pi * Complex.I * (j * ℓ : ℝ) / m) /
        (((Real.sqrt 5 - 1 : ℝ) : ℂ) + 2 * (Real.sin (Real.pi * j / m) : ℂ) ^ 2)).re =
      (1 / (m : ℝ)) * ∑ j ∈ Finset.range m,
        Real.cos (2 * ℓ * j * Real.pi / m) /
          (Real.sqrt 5 - Real.cos (2 * j * Real.pi / m)) := by
    rw [show (1 / (m : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    refine congrArg ((1 / (m : ℝ)) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hden : (((Real.sqrt 5 - 1 : ℝ) : ℂ) +
        2 * (Real.sin (Real.pi * j / m) : ℂ) ^ 2) =
        ((Real.sqrt 5 - Real.cos (2 * j * Real.pi / m) : ℝ) : ℂ) := by
      have hcos : Real.cos (2 * j * Real.pi / m) = 1 - 2 * Real.sin (Real.pi * j / m) ^ 2 := by
        rw [show 2 * (j : ℝ) * Real.pi / m = 2 * (Real.pi * j / m) by ring, Real.cos_two_mul']
        have hsq := Real.sin_sq_add_cos_sq (Real.pi * j / m)
        linarith
      rw [hcos]
      push_cast
      ring
    have hnum : 2 * (Real.pi : ℂ) * Complex.I * (j * ℓ : ℝ) / m =
        ((2 * ℓ * j * Real.pi / m : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hden, hnum, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
  have hrhs : (((U ℂ ((m : ℤ) - ℓ - 1)).eval (((Real.sqrt 5 - 1 : ℝ) : ℂ) + 1) +
        (U ℂ ((ℓ : ℤ) - 1)).eval (((Real.sqrt 5 - 1 : ℝ) : ℂ) + 1)) /
        ((T ℂ m).eval (((Real.sqrt 5 - 1 : ℝ) : ℂ) + 1) - 1)).re =
      ((U ℝ ((m : ℤ) - ℓ - 1)).eval (Real.sqrt 5) +
          (U ℝ ((ℓ : ℤ) - 1)).eval (Real.sqrt 5)) /
        ((T ℝ m).eval (Real.sqrt 5) - 1) := by
    rw [show (((Real.sqrt 5 - 1 : ℝ) : ℂ) + 1) = ((Real.sqrt 5 : ℝ) : ℂ) by push_cast; ring,
      ← complex_ofReal_eval_U, ← complex_ofReal_eval_U, ← complex_ofReal_eval_T]
    norm_cast
  rw [hlhs, hrhs] at hres
  rw [hwu] at hres
  rw [cFh_eq_cosh, sFh_eq_sinh]
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  have hsinh_ne : Real.sinh (2 * (3 * (m : ℝ) / 4) * Real.log goldenRatio) ≠ 0 := by
    rw [Real.sinh_eq]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog : 0 < Real.log goldenRatio := Real.log_pos one_lt_goldenRatio
    have hpos : 0 < 2 * (3 * (m : ℝ) / 4) * Real.log goldenRatio := by positivity
    have hexp : Real.exp (-(2 * (3 * (m : ℝ) / 4) * Real.log goldenRatio)) <
        Real.exp (2 * (3 * (m : ℝ) / 4) * Real.log goldenRatio) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  have harg1 : (2 * ((3 * (m : ℝ) - 6 * ℓ - 2) / 4) + 1) * Real.log goldenRatio =
      ((m : ℝ) / 2 - ℓ) * (3 * Real.log goldenRatio) := by ring
  have harg2 : 2 * (3 * (m : ℝ) / 4) * Real.log goldenRatio =
      (m : ℝ) * (3 * Real.log goldenRatio) / 2 := by ring
  rw [harg1, harg2, ← hres]
  field_simp [hs5, hsinh_ne]

private lemma fib_hyperbolic_ratio_even_even {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 * ℓ < m)
    (hm_even : Even m) (hℓ_even : Even ℓ) :
    cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / sFh (3 * (m : ℝ) / 4) =
      (Real.sqrt 5 * ((Nat.fib (3 * m - 3 * ℓ) : ℝ) + (Nat.fib (3 * ℓ) : ℝ))) /
        ((Nat.lucas (3 * m) : ℝ) - 2) := by
  have hgen := fib_hyperbolic_ratio_general hm hℓ
  have hsub_cast : (m : ℤ) - (ℓ : ℤ) = ((m - ℓ : ℕ) : ℤ) := (Nat.cast_sub (by omega)).symm
  have hsub_odd : Odd (m - ℓ - 1) := by
    obtain ⟨a, rfl⟩ := hm_even
    obtain ⟨b, rfl⟩ := hℓ_even
    refine ⟨a - b - 1, by omega⟩
  have hU1 : (U ℝ ((m : ℤ) - ℓ - 1)).eval (Real.sqrt 5) =
      Real.sqrt 5 * (Nat.fib (3 * (m - ℓ)) : ℝ) / 4 := by
    rw [hsub_cast, show ((m - ℓ : ℕ) : ℤ) - 1 = ((m - ℓ - 1 : ℕ) : ℤ) by omega,
      U_eval_sqrt_five_of_odd hsub_odd, show 3 * (m - ℓ - 1) + 3 = 3 * (m - ℓ) by omega]
  have hU2 : (U ℝ ((ℓ : ℤ) - 1)).eval (Real.sqrt 5) =
      Real.sqrt 5 * (Nat.fib (3 * ℓ) : ℝ) / 4 := by
    cases ℓ with
    | zero => simp
    | succ k =>
      have hk_odd : Odd k := by
        obtain ⟨b, hb⟩ := hℓ_even
        exact ⟨b - 1, by omega⟩
      rw [Nat.cast_succ, add_sub_cancel_right, U_eval_sqrt_five_of_odd hk_odd,
        show 3 * k + 3 = 3 * (k + 1) by omega]
  rw [hU1, hU2, T_eval_sqrt_five_of_even hm_even, show 3 * (m - ℓ) = 3 * m - 3 * ℓ by omega] at hgen
  have hs_ne : sFh (3 * (m : ℝ) / 4) ≠ 0 :=
    sFh_ne_zero (by have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); positivity)
  have hL_gt : 2 < Nat.lucas (3 * m) := by
    have hmono := Nat.lucas_strictMonoOn.monotoneOn
      (show (1 : ℕ) ≤ 2 by omega) (show (1 : ℕ) ≤ 3 * m by omega) (by omega)
    rw [Nat.lucas_two] at hmono
    omega
  have hL_ne : (Nat.lucas (3 * m) : ℝ) - 2 ≠ 0 := by
    have h1 : (2 : ℝ) < Nat.lucas (3 * m) := by exact_mod_cast hL_gt
    linarith
  have hL_half_ne : (Nat.lucas (3 * m) : ℝ) / 2 - 1 ≠ 0 := fun h0 ↦ hL_ne (by linarith)
  calc
    cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / sFh (3 * (m : ℝ) / 4)
      = 2 * (cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / (2 * sFh (3 * (m : ℝ) / 4))) := by
        field_simp [hs_ne]
    _ = 2 * ((Real.sqrt 5 * (Nat.fib (3 * m - 3 * ℓ) : ℝ) / 4 +
          Real.sqrt 5 * (Nat.fib (3 * ℓ) : ℝ) / 4) / ((Nat.lucas (3 * m) : ℝ) / 2 - 1)) := by
        rw [hgen]
    _ = (Real.sqrt 5 * ((Nat.fib (3 * m - 3 * ℓ) : ℝ) + (Nat.fib (3 * ℓ) : ℝ))) /
          ((Nat.lucas (3 * m) : ℝ) - 2) := by
        field_simp [hL_half_ne, hL_ne]
        ring

private lemma fib_hyperbolic_ratio_even_odd {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 * ℓ < m)
    (hm_even : Even m) (hℓ_odd : Odd ℓ) :
    cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / sFh (3 * (m : ℝ) / 4) =
      ((Nat.lucas (3 * m - 3 * ℓ) : ℝ) + (Nat.lucas (3 * ℓ) : ℝ)) /
        ((Nat.lucas (3 * m) : ℝ) - 2) := by
  have hgen := fib_hyperbolic_ratio_general hm hℓ
  have hsub_cast : (m : ℤ) - (ℓ : ℤ) = ((m - ℓ : ℕ) : ℤ) := (Nat.cast_sub (by omega)).symm
  have hℓ_pos : 1 ≤ ℓ := by
    obtain ⟨b, rfl⟩ := hℓ_odd
    omega
  have hsub_even : Even (m - ℓ - 1) := by
    obtain ⟨a, rfl⟩ := hm_even
    obtain ⟨b, rfl⟩ := hℓ_odd
    refine ⟨a - b - 1, by omega⟩
  have hℓ1_even : Even (ℓ - 1) := by
    obtain ⟨b, rfl⟩ := hℓ_odd
    exact ⟨b, by omega⟩
  have hU1 : (U ℝ ((m : ℤ) - ℓ - 1)).eval (Real.sqrt 5) =
      (Nat.lucas (3 * (m - ℓ)) : ℝ) / 4 := by
    rw [hsub_cast, show ((m - ℓ : ℕ) : ℤ) - 1 = ((m - ℓ - 1 : ℕ) : ℤ) by omega,
      U_eval_sqrt_five_of_even hsub_even, show 3 * (m - ℓ - 1) + 3 = 3 * (m - ℓ) by omega]
  have hU2 : (U ℝ ((ℓ : ℤ) - 1)).eval (Real.sqrt 5) =
      (Nat.lucas (3 * ℓ) : ℝ) / 4 := by
    rw [show ((ℓ : ℤ) - 1) = ((ℓ - 1 : ℕ) : ℤ) by omega,
      U_eval_sqrt_five_of_even hℓ1_even, show 3 * (ℓ - 1) + 3 = 3 * ℓ by omega]
  rw [hU1, hU2, T_eval_sqrt_five_of_even hm_even, show 3 * (m - ℓ) = 3 * m - 3 * ℓ by omega] at hgen
  have hs_ne : sFh (3 * (m : ℝ) / 4) ≠ 0 :=
    sFh_ne_zero (by have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); positivity)
  have hL_gt : 2 < Nat.lucas (3 * m) := by
    have hmono := Nat.lucas_strictMonoOn.monotoneOn
      (show (1 : ℕ) ≤ 2 by omega) (show (1 : ℕ) ≤ 3 * m by omega) (by omega)
    rw [Nat.lucas_two] at hmono
    omega
  have hL_ne : (Nat.lucas (3 * m) : ℝ) - 2 ≠ 0 := by
    have h1 : (2 : ℝ) < Nat.lucas (3 * m) := by exact_mod_cast hL_gt
    linarith
  have hL_half_ne : (Nat.lucas (3 * m) : ℝ) / 2 - 1 ≠ 0 := fun h0 ↦ hL_ne (by linarith)
  calc
    cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / sFh (3 * (m : ℝ) / 4)
      = 2 * (cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / (2 * sFh (3 * (m : ℝ) / 4))) := by
        field_simp [hs_ne]
    _ = 2 * (((Nat.lucas (3 * m - 3 * ℓ) : ℝ) / 4 + (Nat.lucas (3 * ℓ) : ℝ) / 4) /
          ((Nat.lucas (3 * m) : ℝ) / 2 - 1)) := by rw [hgen]
    _ = ((Nat.lucas (3 * m - 3 * ℓ) : ℝ) + (Nat.lucas (3 * ℓ) : ℝ)) /
          ((Nat.lucas (3 * m) : ℝ) - 2) := by
        field_simp [hL_half_ne, hL_ne]
        ring

/-- Fibonacci hyperbolic ratio for `1 ≤ m`, `2 * ℓ < m`, `4 ∣ m`, and `ℓ` odd:
`F_{3m/2 - 3ℓ} / F_{3m/2} = (L_{3m - 3ℓ} + L_{3ℓ}) / (L_{3m} - 2)`. -/
theorem fib_hyperbolic_ratio_case1 {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 * ℓ < m)
    (hm4 : 4 ∣ m) (hℓ_odd : Odd ℓ) :
    (Nat.fib (3 * m / 2 - 3 * ℓ) : ℝ) / (Nat.fib (3 * m / 2) : ℝ) =
      ((Nat.lucas (3 * m - 3 * ℓ) : ℝ) + (Nat.lucas (3 * ℓ) : ℝ)) /
        ((Nat.lucas (3 * m) : ℝ) - 2) := by
  obtain ⟨q, rfl⟩ := hm4
  obtain ⟨b, rfl⟩ := hℓ_odd
  have h1 := fib_hyperbolic_ratio_even_odd (m := 4 * q) (ℓ := 2 * b + 1) hm hℓ
    ⟨2 * q, by ring⟩ ⟨b, rfl⟩
  have harg1 : (3 * ((4 * q : ℕ) : ℝ) - 6 * ((2 * b + 1 : ℕ) : ℝ) - 2) / 4 =
      ((3 * q - 3 * b - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have harg2 : 3 * ((4 * q : ℕ) : ℝ) / 4 = ((3 * q : ℕ) : ℝ) := by
    push_cast
    ring
  rw [harg1, harg2, cFh_natCast, sFh_natCast] at h1
  have hidx1 : 2 * (3 * q - 3 * b - 2) + 1 = 3 * (4 * q) / 2 - 3 * (2 * b + 1) := by omega
  have hidx2 : 2 * (3 * q) = 3 * (4 * q) / 2 := by omega
  rw [hidx1, hidx2] at h1
  exact h1

/-- Fibonacci hyperbolic ratio for `1 ≤ m`, `2 * ℓ < m`, `4 ∣ m`, and `ℓ` even:
`cFh((3m - 6ℓ - 2) / 4) / F_{3m/2} = √5 (F_{3m - 3ℓ} + F_{3ℓ}) / (L_{3m} - 2)`. -/
theorem fib_hyperbolic_ratio_case2 {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 * ℓ < m)
    (hm4 : 4 ∣ m) (hℓ_even : Even ℓ) :
    cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / (Nat.fib (3 * m / 2) : ℝ) =
      (Real.sqrt 5 * ((Nat.fib (3 * m - 3 * ℓ) : ℝ) + (Nat.fib (3 * ℓ) : ℝ))) /
        ((Nat.lucas (3 * m) : ℝ) - 2) := by
  obtain ⟨q, rfl⟩ := hm4
  have h1 := fib_hyperbolic_ratio_even_even (m := 4 * q) (ℓ := ℓ) hm hℓ
    ⟨2 * q, by ring⟩ hℓ_even
  have harg2 : 3 * ((4 * q : ℕ) : ℝ) / 4 = ((3 * q : ℕ) : ℝ) := by
    push_cast
    ring
  rw [harg2, sFh_natCast, show 2 * (3 * q) = 3 * (4 * q) / 2 by omega] at h1
  exact h1

/-- Fibonacci hyperbolic ratio for `1 ≤ m`, `2 * ℓ < m`, `m` even not divisible by `4`, and `ℓ`
even: `F_{3m/2 - 3ℓ} / sFh(3m / 4) = √5 (F_{3m - 3ℓ} + F_{3ℓ}) / (L_{3m} - 2)`. -/
theorem fib_hyperbolic_ratio_case3 {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 * ℓ < m)
    (hm_even : Even m) (hm4 : ¬ 4 ∣ m) (hℓ_even : Even ℓ) :
    (Nat.fib (3 * m / 2 - 3 * ℓ) : ℝ) / sFh (3 * (m : ℝ) / 4) =
      (Real.sqrt 5 * ((Nat.fib (3 * m - 3 * ℓ) : ℝ) + (Nat.fib (3 * ℓ) : ℝ))) /
        ((Nat.lucas (3 * m) : ℝ) - 2) := by
  obtain ⟨a, rfl⟩ := hm_even
  obtain ⟨b, rfl⟩ := hℓ_even
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  have h1 := fib_hyperbolic_ratio_even_even (m := 2 * k + 1 + (2 * k + 1)) (ℓ := b + b) hm hℓ
    ⟨2 * k + 1, rfl⟩ ⟨b, rfl⟩
  have harg1 :
      (3 * ((2 * k + 1 + (2 * k + 1) : ℕ) : ℝ) - 6 * ((b + b : ℕ) : ℝ) - 2) / 4 =
        ((3 * k + 1 - 3 * b : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [harg1, cFh_natCast] at h1
  have hidx : 2 * (3 * k + 1 - 3 * b) + 1 =
      3 * (2 * k + 1 + (2 * k + 1)) / 2 - 3 * (b + b) := by omega
  rw [hidx] at h1
  exact h1

/-- Fibonacci hyperbolic ratio for `1 ≤ m`, `2 * ℓ < m`, `m` odd, and `ℓ` odd:
`cFh((3m - 6ℓ - 2) / 4) / sFh(3m / 4) = (√5 F_{3m - 3ℓ} + L_{3ℓ}) / (√5 F_{3m} - 2)`. -/
theorem fib_hyperbolic_ratio_case4_odd_odd {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 * ℓ < m)
    (hm_odd : Odd m) (hℓ_odd : Odd ℓ) :
    cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / sFh (3 * (m : ℝ) / 4) =
      (Real.sqrt 5 * (Nat.fib (3 * m - 3 * ℓ) : ℝ) + (Nat.lucas (3 * ℓ) : ℝ)) /
        (Real.sqrt 5 * (Nat.fib (3 * m) : ℝ) - 2) := by
  have hgen := fib_hyperbolic_ratio_general hm hℓ
  have hsub_cast : (m : ℤ) - (ℓ : ℤ) = ((m - ℓ : ℕ) : ℤ) := (Nat.cast_sub (by omega)).symm
  have hℓ_pos : 1 ≤ ℓ := by
    obtain ⟨b, rfl⟩ := hℓ_odd
    omega
  have hsub_odd : Odd (m - ℓ - 1) := by
    obtain ⟨a, rfl⟩ := hm_odd
    obtain ⟨b, rfl⟩ := hℓ_odd
    refine ⟨a - b - 1, by omega⟩
  have hℓ1_even : Even (ℓ - 1) := by
    obtain ⟨b, rfl⟩ := hℓ_odd
    exact ⟨b, by omega⟩
  have hU1 : (U ℝ ((m : ℤ) - ℓ - 1)).eval (Real.sqrt 5) =
      Real.sqrt 5 * (Nat.fib (3 * (m - ℓ)) : ℝ) / 4 := by
    rw [hsub_cast, show ((m - ℓ : ℕ) : ℤ) - 1 = ((m - ℓ - 1 : ℕ) : ℤ) by omega,
      U_eval_sqrt_five_of_odd hsub_odd, show 3 * (m - ℓ - 1) + 3 = 3 * (m - ℓ) by omega]
  have hU2 : (U ℝ ((ℓ : ℤ) - 1)).eval (Real.sqrt 5) =
      (Nat.lucas (3 * ℓ) : ℝ) / 4 := by
    rw [show ((ℓ : ℤ) - 1) = ((ℓ - 1 : ℕ) : ℤ) by omega,
      U_eval_sqrt_five_of_even hℓ1_even, show 3 * (ℓ - 1) + 3 = 3 * ℓ by omega]
  rw [hU1, hU2, T_eval_sqrt_five_of_odd hm_odd, show 3 * (m - ℓ) = 3 * m - 3 * ℓ by omega] at hgen
  have hs_ne : sFh (3 * (m : ℝ) / 4) ≠ 0 :=
    sFh_ne_zero (by have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); positivity)
  have hF_ge : 2 ≤ Nat.fib (3 * m) := by
    have hmono := Nat.fib_mono (show 3 ≤ 3 * m by omega)
    rw [show Nat.fib 3 = 2 by decide] at hmono
    exact hmono
  have hden1 : Real.sqrt 5 * (Nat.fib (3 * m) : ℝ) - 2 ≠ 0 := by
    have h1 : (2 : ℝ) ≤ Nat.fib (3 * m) := by exact_mod_cast hF_ge
    have h5 : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  have hden2 : Real.sqrt 5 * (Nat.fib (3 * m) : ℝ) / 2 - 1 ≠ 0 := fun h0 ↦ hden1 (by linarith)
  calc
    cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / sFh (3 * (m : ℝ) / 4)
      = 2 * (cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / (2 * sFh (3 * (m : ℝ) / 4))) := by
        field_simp [hs_ne]
    _ = 2 * ((Real.sqrt 5 * (Nat.fib (3 * m - 3 * ℓ) : ℝ) / 4 +
          (Nat.lucas (3 * ℓ) : ℝ) / 4) / (Real.sqrt 5 * (Nat.fib (3 * m) : ℝ) / 2 - 1)) := by
        rw [hgen]
    _ = (Real.sqrt 5 * (Nat.fib (3 * m - 3 * ℓ) : ℝ) + (Nat.lucas (3 * ℓ) : ℝ)) /
          (Real.sqrt 5 * (Nat.fib (3 * m) : ℝ) - 2) := by
        field_simp [hden1, hden2]
        ring

/-- Fibonacci hyperbolic ratio for `1 ≤ m`, `2 * ℓ < m`, `m` odd, and `ℓ` even:
`cFh((3m - 6ℓ - 2) / 4) / sFh(3m / 4) = (L_{3m - 3ℓ} + √5 F_{3ℓ}) / (√5 F_{3m} - 2)`. -/
theorem fib_hyperbolic_ratio_case4_odd_even {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 * ℓ < m)
    (hm_odd : Odd m) (hℓ_even : Even ℓ) :
    cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / sFh (3 * (m : ℝ) / 4) =
      ((Nat.lucas (3 * m - 3 * ℓ) : ℝ) + Real.sqrt 5 * (Nat.fib (3 * ℓ) : ℝ)) /
        (Real.sqrt 5 * (Nat.fib (3 * m) : ℝ) - 2) := by
  have hgen := fib_hyperbolic_ratio_general hm hℓ
  have hsub_cast : (m : ℤ) - (ℓ : ℤ) = ((m - ℓ : ℕ) : ℤ) := (Nat.cast_sub (by omega)).symm
  have hsub_even : Even (m - ℓ - 1) := by
    obtain ⟨a, rfl⟩ := hm_odd
    obtain ⟨b, rfl⟩ := hℓ_even
    refine ⟨a - b, by omega⟩
  have hU1 : (U ℝ ((m : ℤ) - ℓ - 1)).eval (Real.sqrt 5) =
      (Nat.lucas (3 * (m - ℓ)) : ℝ) / 4 := by
    rw [hsub_cast, show ((m - ℓ : ℕ) : ℤ) - 1 = ((m - ℓ - 1 : ℕ) : ℤ) by omega,
      U_eval_sqrt_five_of_even hsub_even, show 3 * (m - ℓ - 1) + 3 = 3 * (m - ℓ) by omega]
  have hU2 : (U ℝ ((ℓ : ℤ) - 1)).eval (Real.sqrt 5) =
      Real.sqrt 5 * (Nat.fib (3 * ℓ) : ℝ) / 4 := by
    cases ℓ with
    | zero => simp
    | succ k =>
      have hk_odd : Odd k := by
        obtain ⟨b, hb⟩ := hℓ_even
        exact ⟨b - 1, by omega⟩
      rw [Nat.cast_succ, add_sub_cancel_right, U_eval_sqrt_five_of_odd hk_odd,
        show 3 * k + 3 = 3 * (k + 1) by omega]
  rw [hU1, hU2, T_eval_sqrt_five_of_odd hm_odd, show 3 * (m - ℓ) = 3 * m - 3 * ℓ by omega] at hgen
  have hs_ne : sFh (3 * (m : ℝ) / 4) ≠ 0 :=
    sFh_ne_zero (by have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); positivity)
  have hF_ge : 2 ≤ Nat.fib (3 * m) := by
    have hmono := Nat.fib_mono (show 3 ≤ 3 * m by omega)
    rw [show Nat.fib 3 = 2 by decide] at hmono
    exact hmono
  have hden1 : Real.sqrt 5 * (Nat.fib (3 * m) : ℝ) - 2 ≠ 0 := by
    have h1 : (2 : ℝ) ≤ Nat.fib (3 * m) := by exact_mod_cast hF_ge
    have h5 : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  have hden2 : Real.sqrt 5 * (Nat.fib (3 * m) : ℝ) / 2 - 1 ≠ 0 := fun h0 ↦ hden1 (by linarith)
  calc
    cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / sFh (3 * (m : ℝ) / 4)
      = 2 * (cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / (2 * sFh (3 * (m : ℝ) / 4))) := by
        field_simp [hs_ne]
    _ = 2 * (((Nat.lucas (3 * m - 3 * ℓ) : ℝ) / 4 +
          Real.sqrt 5 * (Nat.fib (3 * ℓ) : ℝ) / 4) /
          (Real.sqrt 5 * (Nat.fib (3 * m) : ℝ) / 2 - 1)) := by
        rw [hgen]
    _ = ((Nat.lucas (3 * m - 3 * ℓ) : ℝ) + Real.sqrt 5 * (Nat.fib (3 * ℓ) : ℝ)) /
          (Real.sqrt 5 * (Nat.fib (3 * m) : ℝ) - 2) := by
        field_simp [hden1, hden2]
        ring

/-- Fibonacci hyperbolic ratio for `1 ≤ m`, `2 * ℓ < m`, `m` even, and `ℓ` odd:
`cFh((3m - 6ℓ - 2) / 4) / sFh(3m / 4) = (L_{3m - 3ℓ} + L_{3ℓ}) / (L_{3m} - 2)`. -/
theorem fib_hyperbolic_ratio_case4_two_mod_four_odd {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 * ℓ < m)
    (hm_even : Even m) (hℓ_odd : Odd ℓ) :
    cFh (((3 * (m : ℝ) - 6 * ℓ - 2) / 4)) / sFh (3 * (m : ℝ) / 4) =
      ((Nat.lucas (3 * m - 3 * ℓ) : ℝ) + (Nat.lucas (3 * ℓ) : ℝ)) /
        ((Nat.lucas (3 * m) : ℝ) - 2) :=
  fib_hyperbolic_ratio_even_odd hm hℓ hm_even hℓ_odd

end Papers.arxiv_2403_12516
