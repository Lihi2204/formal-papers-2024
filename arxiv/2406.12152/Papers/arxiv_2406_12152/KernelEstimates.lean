module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonatan Gomez, "On the Stieltjes
   Approximation Error to the Logarithmic Integral", arXiv:2406.12152 (v4),
   https://arxiv.org/abs/2406.12152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2406_12152.Defs

import Papers.arxiv_2406_12152.LogExpBounds
import Papers.arxiv_2406_12152.FactorialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Kernel Integral Estimates and Sharp Increment Bound

This module formalizes Section 4 (`section4.tex`) of Jonatan
Gomez, *On the Stieltjes Approximation Error to the Logarithmic Integral* (`arXiv:2406.12152v4`),
together with the sharp upper bound $\Delta_{n+1} \le \sqrt{2\pi}\,B_n$, under standard Lean axioms.

## Main definitions

* `stieltjesKernelIntegralLower`, `stieltjesKernelIntegralUpper`: kernel integrals $J_n, L_n$.
* `stieltjesKernelBase`: baseline function $B_n$.
* `stieltjesKernelResidualLower`, `stieltjesKernelResidualUpper`: algebraic residuals $S_n, R_n$.

## Main results

* `stieltjesKernelBase_eq_sub`, `stieltjesKernelBase_eq_inv_sqrt_form`: exact algebraic identities
  for $B_n$.
* `stieltjesKernelBase_sub_le_integralLower`: Lemma 7, proving
  $B_n - S_n \le J_n$ for all $n \ge 10$.
* `stieltjesKernelIntegralUpper_le_base_add`, `stieltjesKernelIntegralUpper_twelve_le_base_add`:
  Lemma 8 and its $1 / (12n)$ variant for $n \ge 10$.
* `stieltjesPartialSeqError_succ_kernel_bounds`: Lemma 9, proving
  $\sqrt{2\pi}\,(B_n - S_n) \le \Delta_{n+1} \le \sqrt{2\pi}\,(B_n + R_n)$ for all $n \ge 10$.
* `stieltjesPartialSeqError_succ_le_sqrt_two_pi_mul_base`: sharp decrement upper bound
  $\Delta_{n+1} \le \sqrt{2\pi}\,B_n$ for all $n \ge 10$.
-/

public section

namespace Papers.arxiv_2406_12152

open MeasureTheory Real Set

/-! ### 1. Kernel definitions and baseline identities -/

/-- Lower kernel integral $J_n$ from Section 4. -/
@[expose] noncomputable def stieltjesKernelIntegralLower (n : ℕ) : ℝ :=
  ∫ α in (0 : ℝ)..1,
    exp (1 / (12 * (n : ℝ) + 1) - 1 / (16 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ))) *
      (α * (1 - α)) / ((n : ℝ) + α) ^ ((3 : ℝ) / 2)

/-- Upper kernel integral $L_n$ from Section 4. -/
@[expose] noncomputable def stieltjesKernelIntegralUpper (n : ℕ) : ℝ :=
  ∫ α in (0 : ℝ)..1,
    exp (1 / (12 * (n : ℝ) + 1) - α * (1 - α) / (4 * (n : ℝ))) * (α * (1 - α)) /
      ((n : ℝ) + α) ^ ((3 : ℝ) / 2)

/-- Algebraic baseline sequence $B_n$ from Section 4. -/
@[expose] noncomputable def stieltjesKernelBase (n : ℕ) : ℝ :=
  1 / (3 * √(n : ℝ) * ((n : ℝ) + 1) * (1 + √((n : ℝ) / ((n : ℝ) + 1))))

/-- Lower residual sequence $S_n$ from Section 4. -/
@[expose] noncomputable def stieltjesKernelResidualLower (n : ℕ) : ℝ :=
  (7 / 1440 + 1 / (8 * (n : ℝ))) / (n : ℝ) ^ ((5 : ℝ) / 2)

/-- Upper residual sequence $R_n$ from Section 4. -/
@[expose] noncomputable def stieltjesKernelResidualUpper (n : ℕ) : ℝ :=
  (49 / 720 + 97 / (1000 * (n : ℝ))) / (n : ℝ) ^ ((5 : ℝ) / 2)

/-- Telescoping difference identity $B_n = \frac{1}{3}\left(\frac{1}{\sqrt{n}} -
\frac{1}{\sqrt{n+1}}\right)$ for $n \ge 1$. -/
theorem stieltjesKernelBase_eq_sub {n : ℕ} (hn : 1 ≤ n) :
    stieltjesKernelBase n = (1 / √(n : ℝ) - 1 / √((n : ℝ) + 1)) / 3 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := sqrt_pos.mpr hn_pos
  have hsn1 : 0 < √((n : ℝ) + 1) := sqrt_pos.mpr (by positivity)
  have hdiv : √((n : ℝ) / ((n : ℝ) + 1)) = √(n : ℝ) / √((n : ℝ) + 1) :=
    sqrt_div hn_pos.le ((n : ℝ) + 1)
  have hsq1 : √((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := sq_sqrt (by positivity)
  have hsq0 : √(n : ℝ) ^ 2 = (n : ℝ) := sq_sqrt hn_pos.le
  have h1 : ((n : ℝ) + 1) * (1 + √(n : ℝ) / √((n : ℝ) + 1)) =
      √((n : ℝ) + 1) * (√((n : ℝ) + 1) + √(n : ℝ)) := by
    field_simp [hsn1.ne']
    rw [hsq1]
  have h2 : (√((n : ℝ) + 1) - √(n : ℝ)) * (√((n : ℝ) + 1) + √(n : ℝ)) = 1 := by nlinarith
  have hsum : √((n : ℝ) + 1) + √(n : ℝ) ≠ 0 := by positivity
  rw [stieltjesKernelBase, hdiv, mul_assoc (3 * √(n : ℝ)), h1]
  field_simp [hsn.ne', hsn1.ne', hsum]
  linarith

/-- Reciprocal-root form $B_n = \frac{1}{3 n^{3/2} (1 + 1/n + \sqrt{1 + 1/n})}$ for $n \ge 1$. -/
theorem stieltjesKernelBase_eq_inv_sqrt_form {n : ℕ} (hn : 1 ≤ n) :
    stieltjesKernelBase n =
      1 / (3 * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 + 1 / (n : ℝ) + √(1 + 1 / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := sqrt_pos.mpr hn_pos
  have hsn1 : 0 < √((n : ℝ) + 1) := sqrt_pos.mpr (by positivity)
  have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * √(n : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add hn_pos, rpow_one, sqrt_eq_rpow]
  have hsqrt_prod : √((n : ℝ) / ((n : ℝ) + 1)) = √(n : ℝ) / √((n : ℝ) + 1) :=
    sqrt_div hn_pos.le ((n : ℝ) + 1)
  have hsqrt_inv : √(1 + 1 / (n : ℝ)) = √((n : ℝ) + 1) / √(n : ℝ) := by
    rw [show 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) by field_simp [hn_pos.ne']]
    exact sqrt_div (by positivity) (n : ℝ)
  have hsq1 : √((n : ℝ) + 1) * √((n : ℝ) + 1) = (n : ℝ) + 1 := mul_self_sqrt (by positivity)
  have hsq0 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := mul_self_sqrt hn_pos.le
  have hlhs : 3 * √(n : ℝ) * ((n : ℝ) + 1) * (1 + √(n : ℝ) / √((n : ℝ) + 1)) =
      3 * √(n : ℝ) * ((n : ℝ) + 1) + 3 * (n : ℝ) * √((n : ℝ) + 1) := by
    calc
      3 * √(n : ℝ) * ((n : ℝ) + 1) * (1 + √(n : ℝ) / √((n : ℝ) + 1))
        = 3 * √(n : ℝ) * ((n : ℝ) + 1) +
            3 * (√(n : ℝ) * √(n : ℝ)) * (((n : ℝ) + 1) / √((n : ℝ) + 1)) := by
          field_simp [hsn1.ne']
      _ = 3 * √(n : ℝ) * ((n : ℝ) + 1) +
            3 * (n : ℝ) * ((√((n : ℝ) + 1) * √((n : ℝ) + 1)) / √((n : ℝ) + 1)) := by
          rw [hsq0, hsq1]
      _ = 3 * √(n : ℝ) * ((n : ℝ) + 1) + 3 * (n : ℝ) * √((n : ℝ) + 1) := by
          field_simp [hsn1.ne']
  have hrhs : 3 * ((n : ℝ) * √(n : ℝ)) * (1 + 1 / (n : ℝ) + √((n : ℝ) + 1) / √(n : ℝ)) =
      3 * √(n : ℝ) * ((n : ℝ) + 1) + 3 * (n : ℝ) * √((n : ℝ) + 1) := by
    field_simp [hn_pos.ne', hsn.ne']
  rw [stieltjesKernelBase, hrpow, hsqrt_prod, hsqrt_inv, hlhs, hrhs]

/-! ### 2. Private algebraic, square-root, and polynomial integral helpers -/

private lemma inv_nat_le_one_tenth {n : ℕ} (hn : 10 ≤ n) :
    1 ≤ n ∧ (0 : ℝ) < n ∧ 0 < 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ 1 / 10 := by
  have hn1 : 1 ≤ n := by omega
  have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  exact ⟨hn1, hn_pos, by positivity, one_div_le_one_div_of_le (by norm_num) hn10⟩

private lemma rpow_neg_three_halves_eq {t : ℝ} (ht : 0 < t) :
    t ^ (-(3 : ℝ) / 2) = 1 / (t * √t) := by
  rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, rpow_neg ht.le, one_div]
  congr 1
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add ht, rpow_one, sqrt_eq_rpow]

private lemma inv_rpow_three_halves_mul_factor {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) :
    1 / ((n : ℝ) + α) ^ ((3 : ℝ) / 2) =
      (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (1 + (1 / (n : ℝ)) * α) ^ (-(3 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1ax_pos : 0 < 1 + (1 / (n : ℝ)) * α := by positivity
  have hna_eq : (n : ℝ) + α = (n : ℝ) * (1 + (1 / (n : ℝ)) * α) := by field_simp [hn_pos.ne']
  rw [hna_eq, mul_rpow hn_pos.le h1ax_pos.le,
    show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, rpow_neg h1ax_pos.le]
  field_simp [(rpow_pos_of_pos hn_pos _).ne', (rpow_pos_of_pos h1ax_pos _).ne']

private lemma mul_mul_sqrt_sq {P y : ℝ} (h1y : 0 ≤ 1 + y) :
    (P * ((1 + y) * √(1 + y))) ^ 2 = P ^ 2 * (1 + y) ^ 3 := by
  calc
    (P * ((1 + y) * √(1 + y))) ^ 2 = P ^ 2 * (1 + y) ^ 2 * √(1 + y) ^ 2 := by ring
    _ = P ^ 2 * (1 + y) ^ 2 * (1 + y) := by rw [sq_sqrt h1y]
    _ = P ^ 2 * (1 + y) ^ 3 := by ring

private lemma sub_le_one_add_rpow_neg_three_halves {y : ℝ} (hy : 0 ≤ y) :
    1 - 3 / 2 * y ≤ (1 + y) ^ (-(3 : ℝ) / 2) := by
  have h1y : 0 < 1 + y := by linarith
  rw [rpow_neg_three_halves_eq h1y]
  rcases le_total (2 / 3) y with hy_hi | hy_lo
  · exact (show 1 - 3 / 2 * y ≤ 0 by linarith).trans (by positivity)
  · have hden : 0 < (1 + y) * √(1 + y) := by positivity
    rw [le_div_iff₀ hden]
    have hsq : ((1 - 3 / 2 * y) * ((1 + y) * √(1 + y))) ^ 2 ≤ 1 := by
      rw [mul_mul_sqrt_sq h1y.le]
      have hdiff : 1 - (1 - 3 / 2 * y) ^ 2 * (1 + y) ^ 3 =
          y ^ 2 * (15 * (1 - y ^ 2) + y * (5 - 9 * y ^ 2)) / 4 := by ring
      have ha : 0 ≤ 1 - y ^ 2 := by nlinarith
      have hb : 0 ≤ 5 - 9 * y ^ 2 := by nlinarith
      have hpos : 0 ≤ y ^ 2 * (15 * (1 - y ^ 2) + y * (5 - 9 * y ^ 2)) / 4 := by positivity
      linarith
    exact (abs_le_of_sq_le_sq' (by simpa using hsq) zero_le_one).2

private lemma one_add_rpow_neg_three_halves_le {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) ^ (-(3 : ℝ) / 2) ≤ 1 - 3 / 2 * y + 15 / 8 * y ^ 2 := by
  have h1y : 0 < 1 + y := by linarith
  rw [rpow_neg_three_halves_eq h1y]
  have hden : 0 < (1 + y) * √(1 + y) := by positivity
  rw [div_le_iff₀ hden]
  have hP : 0 ≤ 1 - 3 / 2 * y + 15 / 8 * y ^ 2 := by nlinarith [sq_nonneg (1 - 3 / 4 * y)]
  have hprod_nn : 0 ≤ (1 - 3 / 2 * y + 15 / 8 * y ^ 2) * ((1 + y) * √(1 + y)) :=
    mul_nonneg hP hden.le
  have hsq : 1 ≤ ((1 - 3 / 2 * y + 15 / 8 * y ^ 2) * ((1 + y) * √(1 + y))) ^ 2 := by
    rw [mul_mul_sqrt_sq h1y.le]
    have hdiff : (1 - 3 / 2 * y + 15 / 8 * y ^ 2) ^ 2 * (1 + y) ^ 3 - 1 =
        35 / 8 * y ^ 3 + 21 / 64 * y ^ 4 * (5 - y + 15 * y ^ 2) + 225 / 64 * y ^ 7 := by ring
    have hquad : 0 ≤ 5 - y + 15 * y ^ 2 := by nlinarith [sq_nonneg (y - 1 / 30)]
    have hpos :
        0 ≤ 35 / 8 * y ^ 3 + 21 / 64 * y ^ 4 * (5 - y + 15 * y ^ 2) + 225 / 64 * y ^ 7 := by
      positivity
    linarith
  nlinarith

private lemma exp_le_one_add_add_sq_div {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) :
    exp z ≤ 1 + z + z ^ 2 / ((1 - |z|) * 2) := by
  have h := exp_le_sum_even_pow_div_factorial_add_abs_rem hz0 hz1 1
  have hsum : (∑ k ∈ Finset.range (2 * 1), z ^ k / (k.factorial : ℝ)) = 1 + z := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hfac : (((2 * 1).factorial : ℝ)) = 2 := by norm_num [Nat.factorial]
  rw [hsum, hfac] at h
  exact h

private lemma sqrt_one_add_ge_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + x / 2 - x ^ 2 / 8 ≤ √(1 + x) := by
  have hdiff : (1 + x) - (1 + x / 2 - x ^ 2 / 8) ^ 2 = x ^ 3 * (8 - x) / 64 := by ring
  have hnn : 0 ≤ x ^ 3 * (8 - x) / 64 := by
    have : 0 ≤ 8 - x := by linarith
    positivity
  exact le_sqrt_of_sq_le (by linarith)

private lemma sqrt_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    √(1 + x) ≤ 1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16 := by
  have hdiff : (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16) ^ 2 - (1 + x) =
      x ^ 4 * ((x - 2) ^ 2 + 16) / 256 := by ring
  have hrhs_nn : 0 ≤ 1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16 := by nlinarith [sq_nonneg (x - 2)]
  exact sqrt_le_iff.mpr ⟨hrhs_nn, by nlinarith [sq_nonneg (x - 2), sq_nonneg (x ^ 2)]⟩

private lemma poly_le_base_of_mul_le {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hmul : 3 * q * (1 + 1 / (n : ℝ) + √(1 + 1 / (n : ℝ))) ≤ 1) :
    (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * q ≤ stieltjesKernelBase n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hden_pos : 0 < 1 + 1 / (n : ℝ) + √(1 + 1 / (n : ℝ)) := by positivity
  have hrpow_pos : 0 < (n : ℝ) ^ ((3 : ℝ) / 2) := rpow_pos_of_pos hn_pos _
  have hdiv_le : q ≤ 1 / (3 * (1 + 1 / (n : ℝ) + √(1 + 1 / (n : ℝ)))) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [stieltjesKernelBase_eq_inv_sqrt_form hn]
  calc
    (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * q
      ≤ (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (1 / (3 * (1 + 1 / (n : ℝ) + √(1 + 1 / (n : ℝ))))) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    _ = 1 / (3 * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 + 1 / (n : ℝ) + √(1 + 1 / (n : ℝ)))) := by
        field_simp [hrpow_pos.ne', hden_pos.ne']

private lemma base_le_poly_of_le_mul {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hmul : 1 ≤ 3 * q * (1 + 1 / (n : ℝ) + √(1 + 1 / (n : ℝ)))) :
    stieltjesKernelBase n ≤ (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * q := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hden_pos : 0 < 1 + 1 / (n : ℝ) + √(1 + 1 / (n : ℝ)) := by positivity
  have hrpow_pos : 0 < (n : ℝ) ^ ((3 : ℝ) / 2) := rpow_pos_of_pos hn_pos _
  have hdiv_le : 1 / (3 * (1 + 1 / (n : ℝ) + √(1 + 1 / (n : ℝ)))) ≤ q := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [stieltjesKernelBase_eq_inv_sqrt_form hn]
  calc
    1 / (3 * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 + 1 / (n : ℝ) + √(1 + 1 / (n : ℝ))))
      = (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (1 / (3 * (1 + 1 / (n : ℝ) + √(1 + 1 / (n : ℝ))))) := by
        field_simp [hrpow_pos.ne', hden_pos.ne']
    _ ≤ (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * q := mul_le_mul_of_nonneg_left hdiv_le (by positivity)

private lemma integral_lincomb_moments_01 (a b c d e : ℝ) :
    ∫ α in (0 : ℝ)..1,
      (a * (α * (1 - α)) + b * (α ^ 2 * (1 - α)) + c * (α ^ 2 * (1 - α) ^ 2) +
        d * (α ^ 3 * (1 - α)) + e * (α ^ 3 * (1 - α) ^ 2)) =
      a / 6 + b / 12 + c / 30 + d / 20 + e / 60 := by
  let F : ℝ → ℝ := fun α ↦
    a * (α ^ 2 / 2 - α ^ 3 / 3) + b * (α ^ 3 / 3 - α ^ 4 / 4) +
    c * (α ^ 3 / 3 - α ^ 4 / 2 + α ^ 5 / 5) + d * (α ^ 4 / 4 - α ^ 5 / 5) +
    e * (α ^ 4 / 4 - 2 * α ^ 5 / 5 + α ^ 6 / 6)
  have hderiv : ∀ α ∈ uIcc (0 : ℝ) 1, HasDerivAt F
      (a * (α * (1 - α)) + b * (α ^ 2 * (1 - α)) + c * (α ^ 2 * (1 - α) ^ 2) +
        d * (α ^ 3 * (1 - α)) + e * (α ^ 3 * (1 - α) ^ 2)) α := by
    intro α _
    have hp2 := (hasDerivAt_pow 2 α).div_const 2
    have hp3_3 := (hasDerivAt_pow 3 α).div_const 3
    have hp4_4 := (hasDerivAt_pow 4 α).div_const 4
    have hp4_2 := (hasDerivAt_pow 4 α).div_const 2
    have hp5_5 := (hasDerivAt_pow 5 α).div_const 5
    have hp5_25 := ((hasDerivAt_pow 5 α).const_mul 2).div_const 5
    have hp6_6 := (hasDerivAt_pow 6 α).div_const 6
    refine (((((hp2.sub hp3_3).const_mul a).add ((hp3_3.sub hp4_4).const_mul b)).add
      (((hp3_3.sub hp4_2).add hp5_5).const_mul c)).add
      ((hp4_4.sub hp5_5).const_mul d) |>.add
      (((hp4_4.sub hp5_25).add hp6_6).const_mul e)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun α : ℝ ↦
      a * (α * (1 - α)) + b * (α ^ 2 * (1 - α)) + c * (α ^ 2 * (1 - α) ^ 2) +
        d * (α ^ 3 * (1 - α)) + e * (α ^ 3 * (1 - α) ^ 2)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

private lemma intervalIntegrable_kernel_exp {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    IntervalIntegrable
      (fun α : ℝ ↦
        exp (c - α * (1 - α) / (4 * (n : ℝ))) * (α * (1 - α)) / ((n : ℝ) + α) ^ ((3 : ℝ) / 2))
      volume 0 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnum : ContinuousOn
      (fun α : ℝ ↦ exp (c - α * (1 - α) / (4 * (n : ℝ))) * (α * (1 - α))) (Icc 0 1) :=
    Continuous.continuousOn (by fun_prop)
  have hden : ContinuousOn (fun α : ℝ ↦ ((n : ℝ) + α) ^ ((3 : ℝ) / 2)) (Icc 0 1) :=
    (Continuous.continuousOn (by fun_prop)).rpow_const fun α hα ↦
      Or.inl (by linarith [hα.1])
  refine (hnum.div hden fun α hα ↦ ?_).intervalIntegrable_of_Icc (by norm_num)
  exact (rpow_pos_of_pos (by linarith [hα.1]) _).ne'

private lemma residual_eq_inv_three_halves {n : ℕ} (hn_pos : (0 : ℝ) < n) (a c d : ℝ) :
    (a + c / (d * (n : ℝ))) / (n : ℝ) ^ ((5 : ℝ) / 2) =
      (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (a * (1 / (n : ℝ)) + (c / d) * (1 / (n : ℝ)) ^ 2) := by
  rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, rpow_add hn_pos, rpow_one]
  have hrpow_ne : (n : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos hn_pos _).ne'
  field_simp [hn_pos.ne', hrpow_ne]

/-! ### 3. Lemma 7: Kernel lower bound -/

/-- Lemma 7 (`section4.tex`): for all $n \ge 10$,
$B_n - S_n \le J_n$. -/
theorem stieltjesKernelBase_sub_le_integralLower {n : ℕ} (hn : 10 ≤ n) :
    stieltjesKernelBase n - stieltjesKernelResidualLower n ≤ stieltjesKernelIntegralLower n := by
  obtain ⟨hn1, hn_pos, hx_pos, hx_le⟩ := inv_nat_le_one_tenth hn
  let x : ℝ := 1 / (n : ℝ)
  let A : ℝ := 1 / (12 * (n : ℝ) + 1) - 1 / (16 * (n : ℝ))
  have hA_eq : A = 1 / (48 * (n : ℝ)) - 1 / (12 * (n : ℝ) * (12 * (n : ℝ) + 1)) := by
    dsimp [A]; field_simp [hn_pos.ne', (by positivity : 12 * (n : ℝ) + 1 ≠ 0)]; ring
  have hA_low : x / 48 - x ^ 2 / 144 ≤ A := by
    rw [hA_eq]
    have hfrac := one_div_le_one_div_of_le (show (0 : ℝ) < 144 * (n : ℝ) ^ 2 by positivity)
      (show 144 * (n : ℝ) ^ 2 ≤ 12 * (n : ℝ) * (12 * (n : ℝ) + 1) by nlinarith)
    have h1 : x / 48 = 1 / (48 * (n : ℝ)) := by dsimp [x]; ring
    have h2 : x ^ 2 / 144 = 1 / (144 * (n : ℝ) ^ 2) := by dsimp [x]; ring
    linarith
  have hA_upp : A ≤ x / 48 := by
    rw [hA_eq]
    have hnn : 0 ≤ 1 / (12 * (n : ℝ) * (12 * (n : ℝ) + 1)) := by positivity
    have h1 : x / 48 = 1 / (48 * (n : ℝ)) := by dsimp [x]; ring
    linarith
  have hA_nn : 0 ≤ A := by nlinarith [hx_pos, hx_le, hA_low]
  let g : ℝ → ℝ := fun α ↦
    (1 + A) * (α * (1 - α)) - 3 / 2 * x * (1 + A) * (α ^ 2 * (1 - α)) -
      x / 4 * (α ^ 2 * (1 - α) ^ 2) + 3 / 8 * x ^ 2 * (α ^ 3 * (1 - α) ^ 2)
  have hg_mono : ∀ α ∈ Icc (0 : ℝ) 1,
      (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * g α ≤
        exp (1 / (12 * (n : ℝ) + 1) - 1 / (16 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ))) *
          (α * (1 - α)) / ((n : ℝ) + α) ^ ((3 : ℝ) / 2) := by
    intro α hα
    have hα0 : 0 ≤ α := hα.1
    have hα1 : α ≤ 1 := hα.2
    have hw_nn : 0 ≤ α * (1 - α) := mul_nonneg hα0 (sub_nonneg.mpr hα1)
    have hw_le : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
    have hfac1 : 1 - 3 / 2 * (x * α) ≤ (1 + x * α) ^ (-(3 : ℝ) / 2) :=
      sub_le_one_add_rpow_neg_three_halves (mul_nonneg hx_pos.le hα0)
    have hfac2 : 1 + A - x * (α * (1 - α)) / 4 ≤ exp (A - x * (α * (1 - α)) / 4) := by
      linarith [add_one_le_exp (A - x * (α * (1 - α)) / 4)]
    have hfac2_nn : 0 ≤ 1 + A - x * (α * (1 - α)) / 4 := by
      nlinarith [hw_nn, hw_le, hA_nn, hx_pos, hx_le]
    have hrpow_nn : 0 ≤ (1 + x * α) ^ (-(3 : ℝ) / 2) :=
      (rpow_pos_of_pos (by positivity) _).le
    have hprod : (1 - 3 / 2 * (x * α)) * (1 + A - x * (α * (1 - α)) / 4) ≤
        exp (A - x * (α * (1 - α)) / 4) * (1 + x * α) ^ (-(3 : ℝ) / 2) :=
      (mul_le_mul hfac1 hfac2 hfac2_nn hrpow_nn).trans_eq (mul_comm _ _)
    have hrpow3_nn : 0 ≤ 1 / (n : ℝ) ^ ((3 : ℝ) / 2) :=
      div_nonneg zero_le_one (rpow_pos_of_pos hn_pos _).le
    rw [div_eq_mul_one_div _ (((n : ℝ) +
      α) ^ ((3 : ℝ) / 2)), inv_rpow_three_halves_mul_factor hn1 hα0]
    have hg_eq : g α = α * (1 - α) * ((1 - 3 / 2 * (x * α)) *
        (1 + A - x * (α * (1 - α)) / 4)) := by dsimp [g]; ring
    have hexp_eq : 1 / (12 * (n : ℝ) + 1) - 1 / (16 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ)) =
        A - x * (α * (1 - α)) / 4 := by dsimp [A, x]; ring
    calc
      (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * g α
        ≤ (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (α * (1 - α) *
            (exp (A - x * (α * (1 - α)) / 4) * (1 + x * α) ^ (-(3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (hg_eq ▸ mul_le_mul_of_nonneg_left hprod hw_nn) hrpow3_nn
      _ = _ := by rw [hexp_eq]; dsimp [x]; ring
  have hJ_ge : (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * ∫ α in (0 : ℝ)..1, g α ≤
      stieltjesKernelIntegralLower n := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (intervalIntegrable_kernel_exp hn1 (1 / (12 * (n : ℝ) + 1) - 1 / (16 * (n : ℝ)))) hg_mono
  have hg_int : ∫ α in (0 : ℝ)..1, g α =
      (1 + A) / 6 - 3 / 2 * x * (1 + A) / 12 - x / 120 + 3 / 8 * x ^ 2 / 60 := by
    have hfun : g = fun α : ℝ ↦
        (1 + A) * (α * (1 - α)) + -(3 / 2 * x * (1 + A)) * (α ^ 2 * (1 - α)) +
        -(x / 4) * (α ^ 2 * (1 - α) ^ 2) + 0 * (α ^ 3 * (1 - α)) +
        3 / 8 * x ^ 2 * (α ^ 3 * (1 - α) ^ 2) := by ext α; dsimp [g]; ring
    rw [hfun, integral_lincomb_moments_01]
    ring
  have hg_low : 1 / 6 - 187 / 1440 * x ≤ ∫ α in (0 : ℝ)..1, g α := by
    rw [hg_int]
    have hx2 : 0 ≤ 43 / 17280 * x ^ 2 := by positivity
    nlinarith [hA_low, hA_upp, hx_pos]
  have hB_upp : stieltjesKernelBase n ≤
    (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (1 / 6 - x / 8 + x ^ 2 / 8) := by
    refine base_le_poly_of_le_mul hn1 ?_
    have hsq := sqrt_one_add_ge_quad hx_pos.le (by linarith)
    have hpoly : 3 * (1 / 6 - x / 8 + x ^ 2 / 8) * (2 + 3 / 2 * x - x ^ 2 / 8) - 1 =
        x ^ 2 * (8 + 39 * x - 3 * x ^ 2) / 64 := by ring
    have hpoly_nn : 0 ≤ x ^ 2 * (8 + 39 * x - 3 * x ^ 2) / 64 := by
      have : 0 ≤ 8 + 39 * x - 3 * x ^ 2 := by nlinarith [hx_pos, hx_le]
      positivity
    have hfac_nn : 0 ≤ 3 * (1 / 6 - x / 8 + x ^ 2 / 8) := by nlinarith [hx_pos, hx_le, sq_nonneg x]
    nlinarith
  have hS_eq := residual_eq_inv_three_halves hn_pos (7 / 1440) 1 8
  have hrpow3_nn : 0 ≤ 1 / (n : ℝ) ^ ((3 : ℝ) / 2) :=
    div_nonneg zero_le_one (rpow_pos_of_pos hn_pos _).le
  have hcomb : stieltjesKernelBase n - stieltjesKernelResidualLower n ≤
      (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (1 / 6 - 187 / 1440 * x) := by
    rw [stieltjesKernelResidualLower, hS_eq]
    have halg : (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (1 / 6 - x / 8 + x ^ 2 / 8) -
        (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (7 / 1440 * x + (1 / 8) * x ^ 2) =
        (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (1 / 6 - 187 / 1440 * x) := by dsimp [x]; ring
    linarith [hB_upp]
  exact hcomb.trans ((mul_le_mul_of_nonneg_left hg_low hrpow3_nn).trans hJ_ge)

/-! ### 4. Lemma 8: Kernel upper bounds -/

private lemma upper_twelve_pointwise {x α : ℝ} (hx_pos : 0 < x) (hx_le : x ≤ 1 / 10)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    exp (x * (1 / 12 - α * (1 - α) / 4)) * (1 + x * α) ^ (-(3 : ℝ) / 2) ≤
      1 + x * (1 / 12 - α * (1 - α) / 4 - 3 / 2 * α) +
        x ^ 2 * (11 / 1000 + 1896 / 1000 * α ^ 2) := by
  let w : ℝ := α * (1 - α)
  let b : ℝ := 1 / 12 - w / 4
  have hw_nn : 0 ≤ w := mul_nonneg hα0 (sub_nonneg.mpr hα1)
  have hw_le : w ≤ 1 / 4 := by dsimp [w]; nlinarith [sq_nonneg (α - 1 / 2)]
  have hb_nn : 0 ≤ b := by dsimp [b]; linarith
  have hb_le : b ≤ 1 / 12 := by dsimp [b]; linarith
  have hexp_upp : exp (x * b) ≤ 1 + x * b + 11 / 1000 * x ^ 2 := by
    let z : ℝ := x * b
    have hz_nn : 0 ≤ z := mul_nonneg hx_pos.le hb_nn
    have hz_le : z ≤ x / 12 := by dsimp [z]; nlinarith
    have hexp := exp_le_one_add_add_sq_div (z := z) (by linarith) (by linarith)
    rw [abs_of_nonneg hz_nn] at hexp
    have hz2 : z ^ 2 ≤ x ^ 2 / 144 := by nlinarith
    have hden : 238 / 120 ≤ (1 - z) * 2 := by linarith
    have hrem : z ^ 2 / ((1 - z) * 2) ≤ 11 / 1000 * x ^ 2 :=
      (div_le_div₀ (by positivity) hz2 (by norm_num) hden).trans
        (by nlinarith [sq_nonneg x])
    dsimp [z] at hexp hrem
    linarith
  have hrpow_upp : (1 + x * α) ^ (-(3 : ℝ) / 2) ≤ 1 - 3 / 2 * (x * α) + 15 / 8 * (x * α) ^ 2 :=
    one_add_rpow_neg_three_halves_le (mul_nonneg hx_pos.le hα0)
  have hrpow_nn : 0 ≤ (1 + x * α) ^ (-(3 : ℝ) / 2) := (rpow_pos_of_pos (by positivity) _).le
  have hexp_rhs_nn : 0 ≤ 1 + x * b + 11 / 1000 * x ^ 2 := by positivity
  have hprod := mul_le_mul hexp_upp hrpow_upp hrpow_nn hexp_rhs_nn
  have hdrop1 : 0 ≤ 3 / 2 * b * α * x ^ 2 := by positivity
  have hdrop2 : 0 ≤ 33 / 2000 * α * x ^ 3 := by positivity
  have ha2x2 : 0 ≤ α ^ 2 * x ^ 2 := by positivity
  have h1 : 15 / 8 * b * α ^ 2 * x ^ 3 ≤ 15 / 8 * (1 / 12) * (1 / 10) * (α ^ 2 * x ^ 2) := by
    calc
      15 / 8 * b * α ^ 2 * x ^ 3 = (15 / 8 * (b * x)) * (α ^ 2 * x ^ 2) := by ring
      _ ≤ (15 / 8 * (1 / 12 * (1 / 10))) * (α ^ 2 * x ^ 2) := by gcongr
      _ = 15 / 8 * (1 / 12) * (1 / 10) * (α ^ 2 * x ^ 2) := by ring
  have h2 : 165 / 8000 * α ^ 2 * x ^ 4 ≤ 165 / 8000 * (1 / 100) * (α ^ 2 * x ^ 2) := by
    have hx2 : x ^ 2 ≤ 1 / 100 := by nlinarith
    calc
      165 / 8000 * α ^ 2 * x ^ 4 = (165 / 8000 * x ^ 2) * (α ^ 2 * x ^ 2) := by ring
      _ ≤ (165 / 8000 * (1 / 100)) * (α ^ 2 * x ^ 2) := by gcongr
      _ = 165 / 8000 * (1 / 100) * (α ^ 2 * x ^ 2) := by ring
  have hsum : (15 / 8 * (1 / 12) * (1 / 10) + 165 / 8000 * (1 / 100)) * (α ^ 2 * x ^ 2) ≤
      21 / 1000 * (α ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) ha2x2
  have halg : (1 + x * b + 11 / 1000 * x ^ 2) * (1 - 3 / 2 * (x * α) + 15 / 8 * (x * α) ^ 2) =
      1 + x * (b - 3 / 2 * α) + x ^ 2 * (11 / 1000 + 15 / 8 * α ^ 2) -
        3 / 2 * b * α * x ^ 2 - 33 / 2000 * α * x ^ 3 +
        (15 / 8 * b * α ^ 2 * x ^ 3 + 165 / 8000 * α ^ 2 * x ^ 4) := by ring
  dsimp [b, w] at halg hprod hdrop1 hdrop2 h1 h2 hsum ⊢
  linarith

/-- $1 / (12n)$ variant of Lemma 8 (`section4.tex:166`), matching
`factorial_div_pow_mul_exp_bounds`. -/
theorem stieltjesKernelIntegralUpper_twelve_le_base_add {n : ℕ} (hn : 10 ≤ n) :
    (∫ α in (0 : ℝ)..1,
      exp (1 / (12 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ))) * (α * (1 - α)) /
        ((n : ℝ) + α) ^ ((3 : ℝ) / 2)) ≤
      stieltjesKernelBase n + stieltjesKernelResidualUpper n := by
  obtain ⟨hn1, hn_pos, hx_pos, hx_le⟩ := inv_nat_le_one_tenth hn
  let x : ℝ := 1 / (n : ℝ)
  let h : ℝ → ℝ := fun α ↦
    (1 + x * (1 / 12 - α * (1 - α) / 4 - 3 / 2 * α) +
      x ^ 2 * (11 / 1000 + 1896 / 1000 * α ^ 2)) * (α * (1 - α))
  have hh_mono : ∀ α ∈ Icc (0 : ℝ) 1,
      exp (1 / (12 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ))) * (α * (1 - α)) /
        ((n : ℝ) + α) ^ ((3 : ℝ) / 2) ≤ (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * h α := by
    intro α hα
    have hw_nn : 0 ≤ α * (1 - α) := mul_nonneg hα.1 (sub_nonneg.mpr hα.2)
    have hrpow3_nn : 0 ≤ 1 / (n : ℝ) ^ ((3 : ℝ) / 2) :=
      div_nonneg zero_le_one (rpow_pos_of_pos hn_pos _).le
    have hpt := mul_le_mul_of_nonneg_left (upper_twelve_pointwise hx_pos hx_le hα.1 hα.2) hw_nn
    rw [div_eq_mul_one_div, inv_rpow_three_halves_mul_factor hn1 hα.1]
    have hexp_eq : 1 / (12 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ)) =
        x * (1 / 12 - α * (1 - α) / 4) := by dsimp [x]; ring
    calc
      exp (1 / (12 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ))) * (α * (1 - α)) *
          ((1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (1 + 1 / (n : ℝ) * α) ^ (-(3 : ℝ) / 2))
        = (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (α * (1 - α) *
            (exp (x * (1 / 12 - α * (1 - α) / 4)) * (1 + x * α) ^ (-(3 : ℝ) / 2))) := by
          rw [hexp_eq]; dsimp [x]; ring
      _ ≤ (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * h α :=
          mul_le_mul_of_nonneg_left (hpt.trans_eq (by dsimp [h]; ring)) hrpow3_nn
  have hI_le : (∫ α in (0 : ℝ)..1,
      exp (1 / (12 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ))) * (α * (1 - α)) /
        ((n : ℝ) + α) ^ ((3 : ℝ) / 2)) ≤
      (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * ∫ α in (0 : ℝ)..1, h α := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_kernel_exp hn1 (1 / (12 * (n : ℝ))))
      (Continuous.intervalIntegrable (by fun_prop) 0 1) hh_mono
  have hh_int : ∫ α in (0 : ℝ)..1, h α =
      1 / 6 - 43 / 360 * x + (11 / 6000 + 1896 / 20000) * x ^ 2 := by
    have hfun : h = fun α : ℝ ↦
        (1 + x / 12 + 11 / 1000 * x ^ 2) * (α * (1 - α)) + -(3 / 2 * x) * (α ^ 2 * (1 - α)) +
        -(x / 4) * (α ^ 2 * (1 - α) ^ 2) + 1896 / 1000 * x ^ 2 * (α ^ 3 * (1 - α)) +
        0 * (α ^ 3 * (1 - α) ^ 2) := by ext α; dsimp [h]; ring
    rw [hfun, integral_lincomb_moments_01]
    ring
  have hh_upp : ∫ α in (0 : ℝ)..1, h α ≤ 1 / 6 - 41 / 720 * x + 97 / 1000 * x ^ 2 := by
    rw [hh_int]; nlinarith [hx_pos, sq_nonneg x]
  have hB_low : (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (1 / 6 - x / 8) ≤ stieltjesKernelBase n := by
    refine poly_le_base_of_mul_le hn1 ?_
    have hsq : √(1 + x) ≤ 1 + x / 2 := sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg x]⟩
    have h1 : 3 * (1 / 6 - x / 8) * (1 + x + √(1 + x)) ≤
        (1 - 3 / 4 * x) * (1 + 3 / 4 * x) := by nlinarith [hx_pos]
    nlinarith [sq_nonneg x]
  have hR_eq := residual_eq_inv_three_halves hn_pos (49 / 720) 97 1000
  have hrpow3_nn : 0 ≤ 1 / (n : ℝ) ^ ((3 : ℝ) / 2) :=
    div_nonneg zero_le_one (rpow_pos_of_pos hn_pos _).le
  calc
    (∫ α in (0 : ℝ)..1,
      exp (1 / (12 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ))) * (α * (1 - α)) /
        ((n : ℝ) + α) ^ ((3 : ℝ) / 2))
      ≤ (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * ∫ α in (0 : ℝ)..1, h α := hI_le
    _ ≤ (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (1 / 6 - 41 / 720 * x + 97 / 1000 * x ^ 2) :=
        mul_le_mul_of_nonneg_left hh_upp hrpow3_nn
    _ = (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (1 / 6 - x / 8) +
        (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (49 / 720 * x + 97 / 1000 * x ^ 2) := by ring
    _ ≤ stieltjesKernelBase n + stieltjesKernelResidualUpper n := by
        rw [stieltjesKernelResidualUpper, hR_eq]; linarith

/-- Lemma 8 (`section4.tex`): for all $n \ge 10$,
$L_n \le B_n + R_n$. -/
theorem stieltjesKernelIntegralUpper_le_base_add {n : ℕ} (hn : 10 ≤ n) :
    stieltjesKernelIntegralUpper n ≤ stieltjesKernelBase n + stieltjesKernelResidualUpper n := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  refine (intervalIntegral.integral_mono_on (by norm_num)
    (intervalIntegrable_kernel_exp hn1 (1 / (12 * (n : ℝ) + 1)))
    (intervalIntegrable_kernel_exp hn1 (1 / (12 * (n : ℝ)))) fun α hα ↦ ?_).trans
    (stieltjesKernelIntegralUpper_twelve_le_base_add hn)
  have hw_nn : 0 ≤ α * (1 - α) := mul_nonneg hα.1 (sub_nonneg.mpr hα.2)
  have hpow_pos : 0 < ((n : ℝ) + α) ^ ((3 : ℝ) / 2) := rpow_pos_of_pos (by linarith [hα.1]) _
  have h12 : 1 / (12 * (n : ℝ) + 1) ≤ 1 / (12 * (n : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  gcongr

/-! ### 5. Lemma 9: Kernel bounds for discrete endpoint decrements -/

private lemma stieltjesKernel_factor {n : ℕ} {α : ℝ} (hna_pos : 0 < (n : ℝ) + α) :
    stieltjesKernel n α =
      (α * (1 - α) / ((n : ℝ) + α)) *
        ((n.factorial : ℝ) / ((n : ℝ) + α) ^ (n + 1) * exp ((n : ℝ) + α)) := by
  rw [stieltjesKernel_def, pow_succ ((n : ℝ) + α) (n + 1)]
  have h1 : ((n : ℝ) + α) ^ (n + 1) ≠ 0 := pow_ne_zero _ hna_pos.ne'
  field_simp [hna_pos.ne', h1]

private lemma rpow_three_halves_eq_mul_sqrt {t : ℝ} (ht : 0 < t) :
    t ^ ((3 : ℝ) / 2) = t * √t := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add ht, rpow_one, sqrt_eq_rpow]

/-- Lemma 9 (`section4.tex`): for all $n \ge 10$,
$\sqrt{2\pi}\,(B_n - S_n) \le \Delta_{n+1} \le \sqrt{2\pi}\,(B_n + R_n)$. -/
theorem stieltjesPartialSeqError_succ_kernel_bounds {n : ℕ} (hn : 10 ≤ n) :
    √(2 * π) * (stieltjesKernelBase n - stieltjesKernelResidualLower n) ≤
        stieltjesPartialSeqError (n + 1) ∧
      stieltjesPartialSeqError (n + 1) ≤
        √(2 * π) * (stieltjesKernelBase n + stieltjesKernelResidualUpper n) := by
  have hn1 : 1 ≤ n := by omega
  have hpi_nn : 0 ≤ √(2 * π) := by positivity
  rw [stieltjesPartialSeqError_succ_eq_integral_kernel hn1]
  have hint_ker : IntervalIntegrable (stieltjesKernel n) volume 0 1 :=
    (continuousOn_stieltjesKernel hn1).intervalIntegrable_of_Icc (by norm_num)
  have hint_low := (intervalIntegrable_kernel_exp hn1
    (1 / (12 * (n : ℝ) + 1) - 1 / (16 * (n : ℝ)))).const_mul √(2 * π)
  have hint_upp := (intervalIntegrable_kernel_exp hn1 (1 / (12 * (n : ℝ)))).const_mul √(2 * π)
  have hpt : ∀ α ∈ Icc (0 : ℝ) 1,
      √(2 * π) * (exp (1 / (12 * (n : ℝ) + 1) - 1 / (16 * (n : ℝ)) -
          α * (1 - α) / (4 * (n : ℝ))) * (α * (1 - α)) / ((n : ℝ) + α) ^ ((3 : ℝ) / 2)) ≤
        stieltjesKernel n α ∧
      stieltjesKernel n α ≤
        √(2 * π) * (exp (1 / (12 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ))) *
          (α * (1 - α)) / ((n : ℝ) + α) ^ ((3 : ℝ) / 2)) := by
    intro α hα
    obtain ⟨hfac_low, hfac_upp⟩ := factorial_div_pow_mul_exp_bounds hn1 hα.1 hα.2
    have hna_pos : 0 < (n : ℝ) + α := by
      linarith [hα.1, show (0 : ℝ) < n from by exact_mod_cast hn1]
    have hsna_pos : 0 < √((n : ℝ) + α) := sqrt_pos.mpr hna_pos
    have hcoef_nn : 0 ≤ α * (1 - α) / ((n : ℝ) + α) :=
      div_nonneg (mul_nonneg hα.1 (sub_nonneg.mpr hα.2)) hna_pos.le
    rw [stieltjesKernel_factor hna_pos, rpow_three_halves_eq_mul_sqrt hna_pos]
    constructor
    · calc
        √(2 * π) * (exp (1 / (12 * (n : ℝ) + 1) - 1 / (16 * (n : ℝ)) -
            α * (1 - α) / (4 * (n : ℝ))) * (α * (1 - α)) / (((n : ℝ) + α) * √((n : ℝ) + α)))
          = (α * (1 - α) / ((n : ℝ) + α)) *
              (√(2 * π) * exp (1 / (12 * (n : ℝ) + 1) - 1 / (16 * (n : ℝ)) -
                α * (1 - α) / (4 * (n : ℝ))) / √((n : ℝ) + α)) := by
            field_simp [hna_pos.ne', hsna_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hfac_low.le hcoef_nn
    · calc
        (α * (1 - α) / ((n : ℝ) + α)) *
            ((n.factorial : ℝ) / ((n : ℝ) + α) ^ (n + 1) * exp ((n : ℝ) + α))
          ≤ (α * (1 - α) / ((n : ℝ) + α)) *
              (√(2 * π) * exp (1 / (12 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ))) /
                √((n : ℝ) + α)) := mul_le_mul_of_nonneg_left hfac_upp.le hcoef_nn
        _ = _ := by field_simp [hna_pos.ne', hsna_pos.ne']
  constructor
  · have hmono : √(2 * π) * stieltjesKernelIntegralLower n ≤
        ∫ α in (0 : ℝ)..1, stieltjesKernel n α := by
      rw [stieltjesKernelIntegralLower, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by norm_num) hint_low hint_ker fun α hα ↦
        (hpt α hα).1
    exact (mul_le_mul_of_nonneg_left (stieltjesKernelBase_sub_le_integralLower hn) hpi_nn).trans
      hmono
  · have hmono : (∫ α in (0 : ℝ)..1, stieltjesKernel n α) ≤
        √(2 * π) * ∫ α in (0 : ℝ)..1,
          exp (1 / (12 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ))) * (α * (1 - α)) /
            ((n : ℝ) + α) ^ ((3 : ℝ) / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by norm_num) hint_ker hint_upp fun α hα ↦
        (hpt α hα).2
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (stieltjesKernelIntegralUpper_twelve_le_base_add hn) hpi_nn)

/-! ### 6. Sharp decrement upper bound -/

private lemma stieltjesKernel_le_sqrt_two_pi_mul_exp_exact {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    stieltjesKernel n α ≤
      √(2 * π) * (exp (1 / (12 * (n : ℝ)) + α - ((n : ℝ) + 1 / 2) * log (1 + α / (n : ℝ))) *
        (α * (1 - α)) / ((n : ℝ) + α) ^ ((3 : ℝ) / 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hna_pos : 0 < (n : ℝ) + α := by linarith
  have hsna_pos : 0 < √((n : ℝ) + α) := sqrt_pos.mpr hna_pos
  have hdiv_pos : 0 < (n : ℝ) / ((n : ℝ) + α) := div_pos hn_pos hna_pos
  have hrob := (stirling_robbins_factorial_bounds hn).2
  have hlog_eq : -log (1 + α / (n : ℝ)) = log ((n : ℝ) / ((n : ℝ) + α)) := by
    rw [show 1 + α / (n : ℝ) = ((n : ℝ) + α) / (n : ℝ) by field_simp [hn_pos.ne'],
      log_div hna_pos.ne' hn_pos.ne', log_div hn_pos.ne' hna_pos.ne']
    ring
  have hexp_rpow : exp (1 / (12 * (n : ℝ)) + α - ((n : ℝ) + 1 / 2) * log (1 + α / (n : ℝ))) =
      ((n : ℝ) / ((n : ℝ) + α)) ^ ((n : ℝ) + 1 / 2) * exp (1 / (12 * (n : ℝ)) + α) := by
    rw [show 1 / (12 * (n : ℝ)) + α - ((n : ℝ) + 1 / 2) * log (1 + α / (n : ℝ)) =
        ((n : ℝ) + 1 / 2) * (-log (1 + α / (n : ℝ))) + (1 / (12 * (n : ℝ)) + α) by ring,
      exp_add, hlog_eq, mul_comm ((n : ℝ) + 1 / 2), ← rpow_def_of_pos hdiv_pos]
  have hrpow_split : ((n : ℝ) / ((n : ℝ) + α)) ^ ((n : ℝ) + 1 / 2) =
      ((n : ℝ) ^ n / ((n : ℝ) + α) ^ n) * (√(n : ℝ) / √((n : ℝ) + α)) := by
    rw [rpow_add hdiv_pos, rpow_natCast, div_pow, ← sqrt_eq_rpow, sqrt_div hn_pos.le]
  have hexpn : (exp 1) ^ n = exp (n : ℝ) := by rw [← exp_nat_mul, mul_one]
  have hexp_rhs_eq :
      √(2 * π) * (exp (1 / (12 * (n : ℝ)) + α - ((n : ℝ) + 1 / 2) * log (1 + α / (n : ℝ))) *
        (α * (1 - α)) / ((n : ℝ) + α) ^ ((3 : ℝ) / 2)) =
      (α * (1 - α) / ((n : ℝ) + α)) *
        ((√(2 * π * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n * exp (1 / (12 * (n : ℝ)))) /
          ((n : ℝ) + α) ^ (n + 1) * exp ((n : ℝ) + α)) := by
    rw [hexp_rpow, hrpow_split, rpow_three_halves_eq_mul_sqrt hna_pos,
      sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), div_pow, hexpn, exp_add (n : ℝ) α,
      exp_add (1 / (12 * (n : ℝ))) α, pow_succ ((n : ℝ) + α) n]
    have hexpn_ne : exp (n : ℝ) ≠ 0 := (exp_pos _).ne'
    have hpown_ne : ((n : ℝ) + α) ^ n ≠ 0 := pow_ne_zero n hna_pos.ne'
    field_simp [hexpn_ne, hpown_ne, hsna_pos.ne', hna_pos.ne']
    rw [sq_sqrt hna_pos.le]
  rw [stieltjesKernel_factor hna_pos, hexp_rhs_eq]
  have hfrac_le : (n.factorial : ℝ) / ((n : ℝ) + α) ^ (n + 1) * exp ((n : ℝ) + α) ≤
      (√(2 * π * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n * exp (1 / (12 * (n : ℝ)))) /
        ((n : ℝ) + α) ^ (n + 1) * exp ((n : ℝ) + α) := by
    gcongr
  exact mul_le_mul_of_nonneg_left hfrac_le
    (div_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hα1)) hna_pos.le)

private lemma exp_z_sharp_bound {n : ℕ} (hn : 10 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    exp (1 / (12 * (n : ℝ)) + α - ((n : ℝ) + 1 / 2) * log (1 + α / (n : ℝ))) ≤
      1 + (1 / (n : ℝ)) * (1 / 12 - α * (1 - α) / 2) + 7 / 192 * (1 / (n : ℝ)) ^ 2 := by
  obtain ⟨hn1, hn_pos, hx_pos, hx_le⟩ := inv_nat_le_one_tenth hn
  let x : ℝ := 1 / (n : ℝ)
  let w : ℝ := α * (1 - α)
  have hw_nn : 0 ≤ w := mul_nonneg hα0 (sub_nonneg.mpr hα1)
  have hw_le : w ≤ 1 / 4 := by dsimp [w]; nlinarith [sq_nonneg (α - 1 / 2)]
  let Z : ℝ := 1 / (12 * (n : ℝ)) + α - ((n : ℝ) + 1 / 2) * log (1 + α / (n : ℝ))
  have hZ_upp : Z ≤ x * (1 / 12 - w / 2) + x ^ 2 / 32 := by
    have hlog := log_one_add_ge_quartic (show 0 ≤ α * x by positivity)
    have hn_half_pos : 0 < (n : ℝ) + 1 / 2 := by linarith
    have hZ_sub : Z ≤ 1 / (12 * (n : ℝ)) + α -
        ((n : ℝ) + 1 / 2) * (α * x - (α * x) ^ 2 / 2 + (α * x) ^ 3 / 3 - (α * x) ^ 4 / 4) := by
      dsimp [Z]; rw [show α / (n : ℝ) = α * x by dsimp [x]; ring]; nlinarith [hlog]
    have halg : 1 / (12 * (n : ℝ)) + α -
        ((n : ℝ) + 1 / 2) * (α * x - (α * x) ^ 2 / 2 + (α * x) ^ 3 / 3 - (α * x) ^ 4 / 4) -
        (x * (1 / 12 - w / 2) + x ^ 2 / 32) =
        x ^ 2 * ((α ^ 2 * (3 - 4 * α) / 12 - 1 / 32) +
          α ^ 3 * (3 * α - 2) / 12 * x + α ^ 4 / 8 * x ^ 2) := by
      dsimp [x, w]; field_simp [hn_pos.ne']; ring
    have hcubic : α ^ 2 * (3 - 4 * α) ≤ 1 / 4 := by
      have : 1 / 4 - α ^ 2 * (3 - 4 * α) = (α - 1 / 2) ^ 2 * (4 * α + 1) := by ring
      have : 0 ≤ (α - 1 / 2) ^ 2 * (4 * α + 1) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have hterm2 : α ^ 3 * (3 * α - 2) / 12 * x ≤ 1 / 120 := by
      have ha3 : α ^ 3 ≤ 1 := pow_le_one₀ hα0 hα1
      have h1 : α ^ 3 * (3 * α - 2) ≤ 1 := by
        nlinarith [pow_nonneg hα0 3, show 3 * α - 2 ≤ 1 by linarith]
      nlinarith
    have hterm3 : α ^ 4 / 8 * x ^ 2 ≤ 1 / 800 := by
      have ha4 : α ^ 4 ≤ 1 := pow_le_one₀ hα0 hα1
      have hx2 : x ^ 2 ≤ 1 / 100 := by nlinarith
      nlinarith
    have hrem_nonpos : x ^ 2 * ((α ^ 2 * (3 - 4 * α) / 12 - 1 / 32) +
        α ^ 3 * (3 * α - 2) / 12 * x + α ^ 4 / 8 * x ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (by linarith)
    linarith
  have hZ_low : -(x / 10) ≤ Z := by
    have hadd := (add_half_mul_log_div_bounds hn1 hα0 hα1).1
    have hlog_eq : log (1 + α / (n : ℝ)) = -log ((n : ℝ) / ((n : ℝ) + α)) := by
      have hna_pos : 0 < (n : ℝ) + α := by linarith
      rw [show 1 + α / (n : ℝ) = ((n : ℝ) + α) / (n : ℝ) by field_simp [hn_pos.ne'],
        log_div hna_pos.ne' hn_pos.ne', log_div hn_pos.ne' hna_pos.ne']
      ring
    have hZ_alg : 1 / (12 * (n : ℝ)) - 1 / (16 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ)) =
        x / 48 - x * w / 4 := by dsimp [x, w]; ring
    have hZ_ge : x / 48 - x * w / 4 ≤ Z := by dsimp [Z]; rw [hlog_eq]; linarith [hadd, hZ_alg]
    nlinarith [hw_le, hx_pos]
  have hZ_upp2 : Z ≤ x / 10 := by nlinarith [hw_nn, hx_pos, hx_le, hZ_upp]
  have hZ_abs : |Z| ≤ x / 10 := abs_le.mpr ⟨hZ_low, hZ_upp2⟩
  have hexp_abs := exp_le_one_add_add_sq_div (z := Z) (by linarith) (by linarith)
  have hZ2 : Z ^ 2 ≤ (x / 10) ^ 2 := sq_le_sq' hZ_low hZ_upp2
  have hden : 2 * (99 / 100 : ℝ) ≤ (1 - |Z|) * 2 := by linarith
  have hrem : Z ^ 2 / ((1 - |Z|) * 2) ≤ x ^ 2 / 192 := by
    calc
      Z ^ 2 / ((1 - |Z|) * 2) ≤ (x / 10) ^ 2 / (2 * (99 / 100)) :=
        div_le_div₀ (by positivity) hZ2 (by norm_num) hden
      _ = x ^ 2 / 198 := by ring
      _ ≤ x ^ 2 / 192 := by nlinarith [sq_nonneg x]
  linarith

private lemma sharp_poly_product_bound {x α : ℝ} (hx_pos : 0 < x) (hx_le : x ≤ 1 / 10)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 + x * (1 / 12 - α * (1 - α) / 2) + 7 / 192 * x ^ 2) *
        (1 - 3 / 2 * (x * α) + 15 / 8 * (x * α) ^ 2) ≤
      1 + x * (1 / 12 - α * (1 - α) / 2 - 3 / 2 * α) +
        x ^ 2 * (7 / 192 + (15 / 8 + 1 / 60) * α ^ 2 - 1 / 8 * α + 3 / 4 * α * (α * (1 - α))) := by
  let w : ℝ := α * (1 - α)
  let c : ℝ := 1 / 12 - w / 2
  have hw_nn : 0 ≤ w := mul_nonneg hα0 (sub_nonneg.mpr hα1)
  have hc_le : c ≤ 1 / 12 := by dsimp [c]; linarith
  have hdrop : 0 ≤ 21 / 384 * α * x ^ 3 := by positivity
  have ha2x2 : 0 ≤ α ^ 2 * x ^ 2 := by positivity
  have hc_bound : 15 / 8 * α ^ 2 * c * x ^ 3 ≤ 15 / 8 * (1 / 12) * (1 / 10) * (α ^ 2 * x ^ 2) := by
    have hcx : c * x ≤ 1 / 12 * (1 / 10) :=
      (mul_le_mul_of_nonneg_right hc_le hx_pos.le).trans (by nlinarith)
    calc
      15 / 8 * α ^ 2 * c * x ^ 3 = (15 / 8 * (c * x)) * (α ^ 2 * x ^ 2) := by ring
      _ ≤ (15 / 8 * (1 / 12 * (1 / 10))) * (α ^ 2 * x ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcx (by norm_num)) ha2x2
      _ = 15 / 8 * (1 / 12) * (1 / 10) * (α ^ 2 * x ^ 2) := by ring
  have h4_bound : 105 / 1536 * α ^ 2 * x ^ 4 ≤ 105 / 1536 * (1 / 100) * (α ^ 2 * x ^ 2) := by
    have hx2 : x ^ 2 ≤ 1 / 100 := by nlinarith
    calc
      105 / 1536 * α ^ 2 * x ^ 4 = (105 / 1536 * x ^ 2) * (α ^ 2 * x ^ 2) := by ring
      _ ≤ (105 / 1536 * (1 / 100)) * (α ^ 2 * x ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 (by norm_num)) ha2x2
      _ = 105 / 1536 * (1 / 100) * (α ^ 2 * x ^ 2) := by ring
  have hsum : (15 / 8 * (1 / 12) * (1 / 10) + 105 / 1536 * (1 / 100)) * (α ^ 2 * x ^ 2) ≤
      1 / 60 * (α ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) ha2x2
  have halg : (1 + c * x + 7 / 192 * x ^ 2) * (1 - 3 / 2 * (x * α) + 15 / 8 * (x * α) ^ 2) -
      (1 + x * (1 / 12 - w / 2 - 3 / 2 * α) +
        x ^ 2 * (7 / 192 + 15 / 8 * α ^ 2 - 1 / 8 * α + 3 / 4 * α * w)) =
      15 / 8 * α ^ 2 * c * x ^ 3 + 105 / 1536 * α ^ 2 * x ^ 4 - 21 / 384 * α * x ^ 3 := by
    dsimp [c]; ring
  dsimp [c, w] at halg hc_bound h4_bound hsum ⊢
  linarith

private lemma poly_sharp_le_base {n : ℕ} (hn : 10 ≤ n) :
    (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) *
        (1 / 6 - 46 / 360 * (1 / (n : ℝ)) + 2959 / 28800 * (1 / (n : ℝ)) ^ 2) ≤
      stieltjesKernelBase n := by
  obtain ⟨hn1, _, hx_pos, hx_le⟩ := inv_nat_le_one_tenth hn
  let x : ℝ := 1 / (n : ℝ)
  refine poly_le_base_of_mul_le hn1 ?_
  have hsq := sqrt_one_add_le_cubic hx_pos.le
  have hA_nn : 0 ≤ 3 * (1 / 6 - 46 / 360 * x + 2959 / 28800 * x ^ 2) := by
    nlinarith [hx_pos, hx_le, sq_nonneg x]
  have hdiff : 1 - 3 * (1 / 6 - 46 / 360 * x + 2959 / 28800 * x ^ 2) *
      (2 + 3 / 2 * x - x ^ 2 / 8 + x ^ 3 / 16) =
      x * (1 / 60 + 101 / 4800 * x - 10397 / 19200 * x ^ 2 +
        (23 / 960 + 2959 / 76800) * x ^ 3 - 2959 / 153600 * x ^ 4) := by ring
  have hx2 : x ^ 2 ≤ 1 / 100 := by nlinarith
  have hx4 : x ^ 4 ≤ 1 / 10000 := by nlinarith
  have hbr : 0 ≤ 1 / 60 + 101 / 4800 * x - 10397 / 19200 * x ^ 2 +
      (23 / 960 + 2959 / 76800) * x ^ 3 - 2959 / 153600 * x ^ 4 := by
    nlinarith [show 0 ≤ 101 / 4800 * x by positivity,
      show 0 ≤ (23 / 960 + 2959 / 76800) * x ^ 3 by positivity]
  have hprod_le : 3 * (1 / 6 - 46 / 360 * x + 2959 / 28800 * x ^ 2) *
      (2 + 3 / 2 * x - x ^ 2 / 8 + x ^ 3 / 16) ≤ 1 := by
    nlinarith [mul_nonneg hx_pos.le hbr]
  exact (mul_le_mul_of_nonneg_left (by linarith) hA_nn).trans hprod_le

/-- Sharp increment upper bound: for all $n \ge 10$, $\Delta_{n+1} \le \sqrt{2\pi}\,B_n$. -/
theorem stieltjesPartialSeqError_succ_le_sqrt_two_pi_mul_base {n : ℕ} (hn : 10 ≤ n) :
    stieltjesPartialSeqError (n + 1) ≤ √(2 * π) * stieltjesKernelBase n := by
  obtain ⟨hn1, hn_pos, hx_pos, hx_le⟩ := inv_nat_le_one_tenth hn
  let x : ℝ := 1 / (n : ℝ)
  let p : ℝ → ℝ := fun α ↦
    (1 + x * (1 / 12 - α * (1 - α) / 2 - 3 / 2 * α) +
      x ^ 2 * (7 / 192 + (15 / 8 + 1 / 60) * α ^ 2 - 1 / 8 * α +
        3 / 4 * α * (α * (1 - α)))) * (α * (1 - α))
  have hp_mono : ∀ α ∈ Icc (0 : ℝ) 1,
      stieltjesKernel n α ≤ √(2 * π) * ((1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * p α) := by
    intro α hα
    have hα0 : 0 ≤ α := hα.1
    have hα1 : α ≤ 1 := hα.2
    have hw_nn : 0 ≤ α * (1 - α) := mul_nonneg hα0 (sub_nonneg.mpr hα1)
    have hw_le : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
    have hexp_upp := exp_z_sharp_bound hn hα0 hα1
    have hrpow_upp : (1 + x * α) ^ (-(3 : ℝ) / 2) ≤ 1 - 3 / 2 * (x * α) + 15 / 8 * (x * α) ^ 2 :=
      one_add_rpow_neg_three_halves_le (mul_nonneg hx_pos.le hα0)
    have hrpow_nn : 0 ≤ (1 + x * α) ^ (-(3 : ℝ) / 2) := (rpow_pos_of_pos (by positivity) _).le
    have hexp_rhs_nn : 0 ≤ 1 + x * (1 / 12 - α * (1 - α) / 2) + 7 / 192 * x ^ 2 := by
      nlinarith [hw_le, hx_pos, hx_le, sq_nonneg x]
    have hprod := (mul_le_mul hexp_upp hrpow_upp hrpow_nn hexp_rhs_nn).trans
      (sharp_poly_product_bound hx_pos hx_le hα0 hα1)
    have hinner := mul_le_mul_of_nonneg_left hprod hw_nn
    have hpi_nn : 0 ≤ √(2 * π) := by positivity
    have hrpow3_nn : 0 ≤ 1 / (n : ℝ) ^ ((3 : ℝ) / 2) :=
      div_nonneg zero_le_one (rpow_pos_of_pos hn_pos _).le
    refine (stieltjesKernel_le_sqrt_two_pi_mul_exp_exact hn1 hα0 hα1).trans ?_
    rw [div_eq_mul_one_div, inv_rpow_three_halves_mul_factor hn1 hα0]
    calc
      √(2 * π) * (exp (1 / (12 * (n : ℝ)) + α - ((n : ℝ) + 1 / 2) * log (1 + α / (n : ℝ))) *
          (α * (1 - α)) * ((1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * (1 + 1 / (n : ℝ) * α) ^ (-(3 : ℝ) / 2)))
        = √(2 * π) * ((1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * ((α * (1 - α)) *
            (exp (1 / (12 * (n : ℝ)) + α - ((n : ℝ) + 1 / 2) * log (1 + α / (n : ℝ))) *
              (1 + x * α) ^ (-(3 : ℝ) / 2)))) := by dsimp [x]; ring
      _ ≤ √(2 * π) * ((1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * p α) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hinner.trans_eq (by dsimp [p]; ring)) hrpow3_nn) hpi_nn
  rw [stieltjesPartialSeqError_succ_eq_integral_kernel hn1]
  have hI_le : (∫ α in (0 : ℝ)..1, stieltjesKernel n α) ≤
      √(2 * π) * ((1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * ∫ α in (0 : ℝ)..1, p α) := by
    calc
      (∫ α in (0 : ℝ)..1, stieltjesKernel n α)
        ≤ ∫ α in (0 : ℝ)..1, √(2 * π) * ((1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * p α) :=
          intervalIntegral.integral_mono_on (by norm_num)
            ((continuousOn_stieltjesKernel hn1).intervalIntegrable_of_Icc (by norm_num))
            (Continuous.intervalIntegrable (by fun_prop) 0 1) hp_mono
      _ = √(2 * π) * ∫ α in (0 : ℝ)..1, (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * p α :=
          intervalIntegral.integral_const_mul _ _
      _ = √(2 * π) * ((1 / (n : ℝ) ^ ((3 : ℝ) / 2)) * ∫ α in (0 : ℝ)..1, p α) := by
          rw [intervalIntegral.integral_const_mul]
  have hp_int : ∫ α in (0 : ℝ)..1, p α = 1 / 6 - 46 / 360 * x + 2959 / 28800 * x ^ 2 := by
    have hfun : p = fun α : ℝ ↦
        (1 + x / 12 + 7 / 192 * x ^ 2) * (α * (1 - α)) +
        (-(3 / 2 * x) - 1 / 8 * x ^ 2) * (α ^ 2 * (1 - α)) +
        -(x / 2) * (α ^ 2 * (1 - α) ^ 2) +
        (15 / 8 + 1 / 60) * x ^ 2 * (α ^ 3 * (1 - α)) +
        3 / 4 * x ^ 2 * (α ^ 3 * (1 - α) ^ 2) := by ext α; dsimp [p]; ring
    rw [hfun, integral_lincomb_moments_01]
    ring
  rw [hp_int] at hI_le
  exact hI_le.trans (mul_le_mul_of_nonneg_left (poly_sharp_le_base hn) (by positivity))

end Papers.arxiv_2406_12152
end
