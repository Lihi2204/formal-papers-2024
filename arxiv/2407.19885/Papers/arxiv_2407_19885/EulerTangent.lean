module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Explicit
   formulas related to Euler's product expansion for cosine function", arXiv:2407.19885 (v1),
   https://arxiv.org/abs/2407.19885. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Analysis.SpecialFunctions.LogCosine
import PaperLib.Analysis.SpecialFunctions.TangentSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Euler Numbers, Tangent Partial Fractions, and Cosine Products

This module formalizes Section 1 and the foundational identities of Section 2 from
Taekyun Kim and Dae San Kim, *Explicit formulas related to Euler's product expansion for cosine
function* (`arXiv:2407.19885v1`).

## Main declarations

- `eulerZero`: the sequence `E_n = E_n(0)` defined by `2 / (e^z + 1) = ∑ E_n z^n / n!`,
  constructed via the canonical Euler polynomials `Polynomial.euler`.
- `eulerZero_recurrence`, `eulerZero_eq_bernoulli`, `eulerZero_two_mul_sub_one_eq_tsum`,
  `eulerZero_two_mul_sub_one_eq_zeta`, `eulerZero_eq_tsum_int`: the algebraic, Bernoulli,
  odd-power, and Riemann zeta identities for `E_n`.
- `hasSum_tan_eulerZero`: power series expansion of `tan x` on `|x| < π / 2`.
- `hasSum_tan_partialFrac`, `tan_eq_tsum_scaled_partialFrac`, `tan_eq_eight_mul_split`,
  `tan_div_eight_mul_eq`: the partial fraction expansion of `tan x` for `cos x ≠ 0`.
- `tsum_inv_odd_product_eq_one_third`, `tsum_leibniz_tail`: specializations at `x = π` and
  `x = π / 4`.
- `hasProd_cos`, `hasProd_cos_complex`, `hasProd_cosh`, `hasProd_cosh_mul_cos`,
  `hasSum_tanh_partialFrac`, `tanh_sub_tan_div_eight_mul_eq`: the infinite product expansions of
  `cos`, `cosh`, and `cosh · cos`, and the partial fraction expansion of `tanh x - tan x`.

## Source correspondence (`arXiv:2407.19885v1`, `main.tex`)

- Equations `(7)`–`(11)`: `eulerZero`, `eulerZero_recurrence`, `eulerZero_eq_tsum_int`,
  `eulerZero_two_mul_sub_one_eq_tsum`, `eulerZero_two_mul_sub_one_eq_zeta`,
  `eulerZero_two_mul_sub_one_eq_bernoulli`, `eulerZero_eq_bernoulli`.
- Equations `(0)`, `(12)`–`(13)`, `(17)`–`(18)`: `hasSum_tan_eulerZero`,
  `hasSum_tan_partialFrac`, `tan_eq_tsum_scaled_partialFrac`, `tan_eq_eight_mul_split`,
  `tan_div_eight_mul_eq`.
- Equations `(16)`, `(19)`–`(23)`: `hasProd_cos`, `tsum_inv_odd_product_eq_one_third`,
  `tsum_leibniz_tail`.
- Equations `(37)`–`(42)`: `hasProd_cos_complex`, `hasProd_cosh`, `hasProd_cosh_mul_cos`,
  `hasSum_tanh_partialFrac`, `tanh_sub_tan_div_eight_mul_eq`.

## Formalization Notes

None for the results formalized in this module. (Minor typographical slips in intermediate display
lines `(15)` and `(27)` are self-corrected on subsequent lines in the source.)
-/

public section

namespace Papers.arxiv_2407_19885

open Filter Topology
open scoped Real Nat

/-! ### Euler numbers `E_n = E_n(0)` and Bernoulli / zeta relations -/

/-- The Euler numbers `E_n` with generating function `2 / (e^z + 1) = ∑ E_n z^n / n!`, defined
canonically as `E_n(0)` via `Polynomial.euler`. -/
noncomputable def eulerZero (n : ℕ) : ℚ :=
  (Polynomial.euler n).eval 0

theorem eulerZero_def (n : ℕ) : eulerZero n = (Polynomial.euler n).eval 0 := by
  rw [eulerZero]

@[simp]
theorem eulerZero_zero : eulerZero 0 = 1 := by
  simp [eulerZero_def, Polynomial.euler_zero]

@[simp]
theorem eulerZero_one : eulerZero 1 = -1 / 2 := by
  simp [eulerZero_def, Polynomial.euler_one]
  ring

@[simp]
theorem eulerZero_two : eulerZero 2 = 0 := by
  simp [eulerZero_def, Polynomial.euler_two]

@[simp]
theorem eulerZero_three : eulerZero 3 = 1 / 4 := by
  simp [eulerZero_def, Polynomial.euler_three]

/-- Relation between `E_n` and the Bernoulli numbers `B_{n+1}`:
`E_n = -(2 * (2^(n+1) - 1) / (n + 1)) * B_{n+1}` for all `n : ℕ`. -/
theorem eulerZero_eq_bernoulli (n : ℕ) :
    eulerZero n = -(2 * ((2 : ℚ) ^ (n + 1) - 1) / ((n : ℚ) + 1)) * bernoulli (n + 1) := by
  have h := Polynomial.aeval_euler_zero (R := ℚ) n
  rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    RingHom.id_apply] at h
  simpa [eulerZero_def] using h

/-- All positive even-indexed Euler numbers `E_{2k}` vanish for `k ≥ 1`. -/
theorem eulerZero_even_eq_zero {k : ℕ} (hk : 1 ≤ k) : eulerZero (2 * k) = 0 := by
  rw [eulerZero_eq_bernoulli, bernoulli_eq_zero_of_odd (by exact ⟨k, rfl⟩) (by omega), mul_zero]

/-- Binomial recurrence for `E_n`: for `n ≥ 1`, `E_n = -∑_{i=0}^n C(n, i) E_i`. -/
theorem eulerZero_recurrence {n : ℕ} (hn : 1 ≤ n) :
    eulerZero n = -∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * eulerZero i := by
  have h1 := Polynomial.aeval_euler_add_one_add (R := ℚ) n 0
  have h2 := Polynomial.aeval_euler_add (R := ℚ) n 0 1
  simp only [zero_add, zero_pow (by omega : n ≠ 0), mul_zero, one_pow, mul_one,
    Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at h1 h2
  have hsum : (Polynomial.euler n).eval 1 =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * eulerZero i := by
    simpa [eulerZero_def] using h2
  rw [hsum] at h1
  linarith [eulerZero_def n]

/-- Explicit Bernoulli formula for odd-indexed Euler numbers `E_{2n-1}` (`n ≥ 1`):
`E_{2n-1} = -((2^(2n) - 1) / n) * B_{2n}`. -/
theorem eulerZero_two_mul_sub_one_eq_bernoulli {n : ℕ} (hn : 1 ≤ n) :
    eulerZero (2 * n - 1) = -(((2 : ℚ) ^ (2 * n) - 1) / (n : ℚ)) * bernoulli (2 * n) := by
  rw [eulerZero_eq_bernoulli]
  have hsub : 2 * n - 1 + 1 = 2 * n := by omega
  have hcast : ((2 * n - 1 : ℕ) : ℚ) + 1 = 2 * (n : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
  rw [hsub, hcast]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- Odd-power series identity for `E_{2n-1}` (`n ≥ 1`):
`E_{2n-1} = 4 (2n-1)! ((-1)^n / π^(2n)) ∑_{k=0}^∞ 1 / (2k+1)^(2n)`. -/
theorem eulerZero_two_mul_sub_one_eq_tsum {n : ℕ} (hn : 1 ≤ n) :
    (eulerZero (2 * n - 1) : ℝ) =
      4 * ((2 * n - 1).factorial : ℝ) * ((-1 : ℝ) ^ n / π ^ (2 * n)) *
        ∑' k : ℕ, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ (2 * n) := by
  have hsum := (Real.hasSum_inv_odd_pow n hn).tsum_eq
  simp only [one_div] at hsum ⊢
  rw [hsum, Real.abs_bernoulli_two_mul n hn, eulerZero_two_mul_sub_one_eq_bernoulli hn]
  push_cast
  have hfac : ((2 * n).factorial : ℝ) = (2 * (n : ℝ)) * ((2 * n - 1).factorial : ℝ) := by
    have h1 : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    ring
  have hpow4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
    rw [pow_mul]; norm_num
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1) = -1 := by
    rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : π ^ (2 * n) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hfac0 : ((2 * n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac, hpow4]
  field_simp [hn0, hpi0, hfac0]
  linear_combination (4 * ((2 : ℝ) ^ (2 * n) - 1) * (bernoulli (2 * n) : ℝ)) * hsign.symm

/-- Real-valued formula for `ζ(2n)` (`n ≥ 1`) in terms of Bernoulli numbers. -/
theorem riemannZeta_two_mul_nat_re_eq {n : ℕ} (hn : 1 ≤ n) :
    (riemannZeta (2 * (n : ℕ))).re =
      (-1 : ℝ) ^ (n - 1) * (2 * π) ^ (2 * n) / (2 * ((2 * n).factorial : ℝ)) *
        (bernoulli (2 * n) : ℝ) := by
  have h := riemannZeta_two_mul_nat (k := n) (by omega)
  have hre := congrArg Complex.re h
  have hre_rhs :
      ((-1 : ℂ) ^ (n + 1) * (2 : ℂ) ^ (2 * n - 1) * (π : ℂ) ^ (2 * n) *
          (bernoulli (2 * n) : ℂ) / ((2 * n).factorial : ℂ)).re =
      (-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n - 1) * π ^ (2 * n) *
          (bernoulli (2 * n) : ℝ) / ((2 * n).factorial : ℝ) := by
    have hnorm : ((-1 : ℂ) ^ (n + 1) * (2 : ℂ) ^ (2 * n - 1) * (π : ℂ) ^ (2 * n) *
        (bernoulli (2 * n) : ℂ) / ((2 * n).factorial : ℂ)) =
        (((-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n - 1) * π ^ (2 * n) *
          (bernoulli (2 * n) : ℝ) / ((2 * n).factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hnorm, Complex.ofReal_re]
  rw [hre, hre_rhs]
  have hsign : (-1 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ (n - 1) := by
    have h1 : n + 1 = (n - 1) + 2 := by omega
    rw [h1, pow_add]; norm_num
  have h2pow : (2 : ℝ) ^ (2 * n) = 2 * (2 : ℝ) ^ (2 * n - 1) := by
    have h1 : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
  rw [hsign, mul_pow, h2pow]
  ring

/-- Relation between `E_{2n-1}` and `ζ(2n)` (`n ≥ 1`):
`E_{2n-1} = 4 (2n-1)! ((-1)^n / π^(2n)) (1 - 1 / 4^n) ζ(2n)`. -/
theorem eulerZero_two_mul_sub_one_eq_zeta {n : ℕ} (hn : 1 ≤ n) :
    (eulerZero (2 * n - 1) : ℝ) =
      4 * ((2 * n - 1).factorial : ℝ) * ((-1 : ℝ) ^ n / π ^ (2 * n)) *
        (1 - 1 / (4 : ℝ) ^ n) * (riemannZeta (2 * (n : ℕ))).re := by
  rw [eulerZero_two_mul_sub_one_eq_bernoulli hn, riemannZeta_two_mul_nat_re_eq hn]
  push_cast
  have hfac : ((2 * n).factorial : ℝ) = (2 * (n : ℝ)) * ((2 * n - 1).factorial : ℝ) := by
    have h1 : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    ring
  have hpow4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 1) = -1 := by
    rw [← pow_add, show n + (n - 1) = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : π ^ (2 * n) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have h2pow0 : (2 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hfac0 : ((2 * n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac, hpow4, mul_pow]
  field_simp [hn0, hpi0, h2pow0, hfac0]
  linear_combination (4 * ((2 : ℝ) ^ (2 * n) - 1) * (bernoulli (2 * n) : ℝ)) * hsign.symm

/-- Two-sided reciprocal odd-power series identity for `E_{n-1}` (`n ≥ 2`):
`E_{n-1} = 2 (n-1)! / (π i)^n * ∑_{k ∈ ℤ} 1 / (2k+1)^n`. -/
theorem eulerZero_eq_tsum_int {n : ℕ} (hn : 2 ≤ n) :
    (eulerZero (n - 1) : ℂ) =
      2 * ((n - 1).factorial : ℂ) * (1 / ((π : ℂ) * Complex.I) ^ n) *
        ∑' k : ℤ, (1 : ℂ) / (2 * (k : ℂ) + 1) ^ n := by
  have hnat : Summable (fun k : ℕ ↦ (1 : ℝ) / (2 * (k : ℝ) + 1) ^ n) := by
    have hbase : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) ^ n)) := by
      simpa [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < n)
    have hshift : Summable (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ n)) :=
      (summable_nat_add_iff 1).mpr hbase
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hshift
    gcongr
    push_cast; linarith
  have hsum_int : Summable (fun k : ℤ ↦ (1 : ℂ) / (2 * (k : ℂ) + 1) ^ n) := by
    rw [← summable_norm_iff, summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · refine hnat.congr fun k ↦ ?_
      have hcast : (2 * (((k : ℕ) : ℤ) : ℂ) + 1) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) := by
        push_cast; rfl
      simp only [one_div, norm_inv, norm_pow, hcast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1)]
    · have hshift : Summable (fun k : ℕ ↦
          ‖(1 : ℂ) / (2 * ((-(k + 1 : ℕ) : ℤ) : ℂ) + 1) ^ n‖) := by
        refine hnat.congr fun k ↦ ?_
        simp only [one_div, norm_inv, norm_pow]
        have hcast : (2 * ((-(k + 1 : ℕ) : ℤ) : ℂ) + 1) = -(((2 * (k : ℝ) + 1 : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hcast, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (summable_nat_add_iff 1).mp (by simpa [Int.cast_neg, Int.cast_natCast] using hshift)
  have hsplit := tsum_of_nat_of_neg_add_one
    (f := fun k : ℤ ↦ (1 : ℂ) / (2 * (k : ℂ) + 1) ^ n)
    (hsum_int.comp_injective Int.ofNat_injective)
    (hsum_int.comp_injective (fun a b h ↦ by omega))
  have hneg_shift :
      (∑' k : ℕ, (1 : ℂ) / (2 * ((-(k + 1 : ℕ) : ℤ) : ℂ) + 1) ^ n) =
        (-1 : ℂ) ^ n * ∑' k : ℕ, (1 : ℂ) / (2 * (k : ℂ) + 1) ^ n := by
    rw [← tsum_mul_left]
    congr 1; ext k
    have hcast : (2 * ((-(k + 1 : ℕ) : ℤ) : ℂ) + 1) = -((2 * (k : ℂ) + 1)) := by
      push_cast; ring
    rw [hcast, neg_pow, one_div, mul_inv, one_div, ← inv_pow, inv_neg_one]
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have hm1 : 1 ≤ m := by omega
    have h2m : m + m = 2 * m := by omega
    rw [h2m] at hsplit hneg_shift ⊢
    have htsum_eq :
        (∑' k : ℤ, (1 : ℂ) / (2 * (k : ℂ) + 1) ^ (2 * m)) =
          2 * ∑' k : ℕ, (1 : ℂ) / (2 * (k : ℂ) + 1) ^ (2 * m) := by
      have hneg_simp :
          (∑' k : ℕ, (1 : ℂ) / (2 * ((-(k + 1 : ℤ) : ℂ)) + 1) ^ (2 * m)) =
            (-1 : ℂ) ^ (2 * m) * ∑' k : ℕ, (1 : ℂ) / (2 * (k : ℂ) + 1) ^ (2 * m) := by
        simpa [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one] using hneg_shift
      have hsplit' :
          (∑' k : ℤ, (1 : ℂ) / (2 * (k : ℂ) + 1) ^ (2 * m)) =
            (∑' k : ℕ, (1 : ℂ) / (2 * (k : ℂ) + 1) ^ (2 * m)) +
              (∑' k : ℕ, (1 : ℂ) / (2 * ((-(k + 1 : ℤ) : ℂ)) + 1) ^ (2 * m)) := by
        simpa [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one] using hsplit
      rw [hsplit', hneg_simp, Even.neg_pow ⟨m, by omega⟩, one_pow, one_mul]
      ring
    rw [htsum_eq]
    have hreal := congrArg Complex.ofReal (eulerZero_two_mul_sub_one_eq_tsum hm1)
    have hofReal : ((eulerZero (2 * m - 1) : ℝ) : ℂ) = (eulerZero (2 * m - 1) : ℂ) := by
      simp
    rw [hofReal] at hreal
    rw [hreal]
    have htsum_cast :
        (((∑' k : ℕ, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ (2 * m)) : ℝ) : ℂ) =
          ∑' k : ℕ, (1 : ℂ) / (2 * (k : ℂ) + 1) ^ (2 * m) := by
      rw [Complex.ofReal_tsum]
      congr 1; ext k; push_cast; rfl
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, htsum_cast]
    have hIpow : ((π : ℂ) * Complex.I) ^ (2 * m) = (π : ℂ) ^ (2 * m) * (-1 : ℂ) ^ m := by
      rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
    have hsign_inv : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m := by
      rw [← inv_pow, inv_neg_one]
    rw [hIpow]
    push_cast
    rw [one_div, mul_inv, hsign_inv]
    ring
  · subst hm
    have hm1 : 1 ≤ m := by omega
    have hzero : eulerZero (2 * m + 1 - 1) = 0 := by
      simpa using eulerZero_even_eq_zero hm1
    rw [hzero, Rat.cast_zero]
    have htsum_zero :
        (∑' k : ℤ, (1 : ℂ) / (2 * (k : ℂ) + 1) ^ (2 * m + 1)) = 0 := by
      have hsplit' :
          (∑' k : ℤ, (1 : ℂ) / (2 * (k : ℂ) + 1) ^ (2 * m + 1)) =
            (∑' k : ℕ, (1 : ℂ) / (2 * (k : ℂ) + 1) ^ (2 * m + 1)) +
              (∑' k : ℕ, (1 : ℂ) / (2 * ((-(k + 1 : ℤ) : ℂ)) + 1) ^ (2 * m + 1)) := by
        simpa [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one] using hsplit
      have hneg_simp :
          (∑' k : ℕ, (1 : ℂ) / (2 * ((-(k + 1 : ℤ) : ℂ)) + 1) ^ (2 * m + 1)) =
            (-1 : ℂ) ^ (2 * m + 1) * ∑' k : ℕ, (1 : ℂ) / (2 * (k : ℂ) + 1) ^ (2 * m + 1) := by
        simpa [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one] using hneg_shift
      rw [hsplit', hneg_simp, Odd.neg_pow ⟨m, rfl⟩, one_pow, neg_one_mul, add_neg_cancel]
    rw [htsum_zero, mul_zero]

/-! ### Tangent power series and partial fraction expansion -/

/-- Power series expansion of `tan x` in terms of `E_{2n+1}` on `|x| < π / 2`:
`tan x = ∑_{n=0}^∞ (2^(2n+1) x^(2n+1) / (2n+1)!) (-1)^(n+1) E_{2n+1}`. -/
theorem hasSum_tan_eulerZero {x : ℝ} (hx : |x| < π / 2) :
    HasSum
      (fun n : ℕ ↦
        (2 : ℝ) ^ (2 * n + 1) * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) *
          (-1 : ℝ) ^ (n + 1) * (eulerZero (2 * n + 1) : ℝ))
      (Real.tan x) := by
  refine (Real.hasSum_tan hx).congr_fun fun n ↦ ?_
  rw [Real.tanSeriesCoeff_eq_bernoulli n]
  have he := eulerZero_two_mul_sub_one_eq_bernoulli (n := n + 1) (by omega)
  have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [hsub] at he
  rw [he]
  push_cast
  have hfac : ((2 * n + 2).factorial : ℝ) =
      (2 * (n : ℝ) + 2) * ((2 * n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpow16 : (16 : ℝ) ^ (n + 1) - (4 : ℝ) ^ (n + 1) =
      (2 : ℝ) ^ (2 * n + 2) * ((2 : ℝ) ^ (2 * (n + 1)) - 1) := by
    have h1 : (16 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (2 * n + 2) * (2 : ℝ) ^ (2 * (n + 1)) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, ← pow_add]
      congr 1; omega
    have h2 : (4 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (2 * n + 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, show 2 * (n + 1) = 2 * n + 2 by omega]
    rw [h1, h2]; ring
  have h2pow : (2 : ℝ) ^ (2 * n + 2) = 2 * (2 : ℝ) ^ (2 * n + 1) := by
    rw [pow_succ']
  have hsign : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by rw [pow_succ]; ring
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hfac0 : ((2 * n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2n2 : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [hfac, hpow16, h2pow, hsign, h2n2]
  field_simp [hn1, hfac0]

private lemma div_pi_sub_half_mem_integerComplement {z : ℂ} (hcos : Complex.cos z ≠ 0) :
    ((1 / 2 : ℂ) - z / (π : ℂ)) ∈ Complex.integerComplement := by
  rw [Complex.integerComplement, Set.mem_compl_iff, Set.mem_range]
  rintro ⟨m, hm⟩
  apply hcos
  have hz : z = (π : ℂ) / 2 - (m : ℂ) * (π : ℂ) := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h1 := congrArg (fun t ↦ t * (π : ℂ)) hm
    rw [sub_mul, div_mul_cancel₀ _ hpi, one_div_mul_eq_div] at h1
    linear_combination h1
  rw [hz, Complex.cos_pi_div_two_sub, Complex.sin_int_mul_pi]

private lemma summable_tan_partialFrac_complex (z : ℂ) :
    Summable (fun k : ℕ ↦ 8 * z / (((2 * (k : ℂ) + 1) * (π : ℂ)) ^ 2 - 4 * z ^ 2)) := by
  have hbound : ∃ N : ℕ, ∀ k ≥ N,
      ‖8 * z / (((2 * (k : ℂ) + 1) * (π : ℂ)) ^ 2 - 4 * z ^ 2)‖ ≤
        (16 * ‖z‖ / π ^ 2) * ((k : ℝ) + 1)⁻¹ ^ 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖z‖ / π)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hpi : 0 < π := Real.pi_pos
    have hkN : 2 * ‖z‖ / π < (k : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hk)
    have h2z : 4 * ‖z‖ ^ 2 ≤ ((2 * (k : ℝ) + 1) * π) ^ 2 / 2 := by
      have h1 : 2 * ‖z‖ < (k : ℝ) * π := (div_lt_iff₀ hpi).mp hkN
      have h2 : 2 * ‖z‖ ≤ (2 * (k : ℝ) + 1) * π / 2 := by nlinarith
      have h3 : (2 * ‖z‖) ^ 2 ≤ ((2 * (k : ℝ) + 1) * π / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      nlinarith
    have hnorm_a : ‖((2 * (k : ℂ) + 1) * (π : ℂ)) ^ 2‖ = ((2 * (k : ℝ) + 1) * π) ^ 2 := by
      rw [norm_pow, norm_mul,
        show (2 * (k : ℂ) + 1) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity), abs_of_pos hpi]
    have hnorm_b : ‖4 * z ^ 2‖ = 4 * ‖z‖ ^ 2 := by
      rw [norm_mul, norm_pow, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hden_ge : ((2 * (k : ℝ) + 1) * π) ^ 2 / 2 ≤
        ‖((2 * (k : ℂ) + 1) * (π : ℂ)) ^ 2 - 4 * z ^ 2‖ := by
      have hrev := norm_sub_norm_le (((2 * (k : ℂ) + 1) * (π : ℂ)) ^ 2) (4 * z ^ 2)
      rw [hnorm_a, hnorm_b] at hrev
      linarith
    have hpos_half : 0 < ((2 * (k : ℝ) + 1) * π) ^ 2 / 2 := by positivity
    rw [norm_div, norm_mul, show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    calc
      8 * ‖z‖ / ‖((2 * (k : ℂ) + 1) * (π : ℂ)) ^ 2 - 4 * z ^ 2‖
        ≤ 8 * ‖z‖ / (((2 * (k : ℝ) + 1) * π) ^ 2 / 2) :=
          div_le_div_of_nonneg_left (by positivity) hpos_half hden_ge
      _ = 16 * ‖z‖ / (((2 * (k : ℝ) + 1) ^ 2) * π ^ 2) := by field_simp; ring
      _ ≤ 16 * ‖z‖ / (((k : ℝ) + 1) ^ 2 * π ^ 2) := by
          gcongr
          nlinarith
      _ = (16 * ‖z‖ / π ^ 2) * ((k : ℝ) + 1)⁻¹ ^ 2 := by rw [inv_pow]; field_simp
  obtain ⟨N, hN⟩ := hbound
  rw [← summable_norm_iff, ← summable_nat_add_iff N]
  have hdom : Summable (fun k : ℕ ↦ (16 * ‖z‖ / π ^ 2) * (((k + N : ℕ) : ℝ) + 1)⁻¹ ^ 2) := by
    refine Summable.mul_left _ ?_
    have hbase : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    have hshift := (summable_nat_add_iff (N + 1)).mpr hbase
    refine hshift.congr fun k ↦ ?_
    rw [inv_pow]; push_cast; ring_nf
  exact Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ hN (k + N) (by omega)) hdom

/-- Complex partial fraction expansion of `tan z` for every `z : ℂ` with `cos z ≠ 0`:
`tan z = ∑_{k=0}^∞ 8 z / (((2k+1) π)^2 - 4 z^2)`. -/
theorem hasSum_tan_partialFrac_complex {z : ℂ} (hcos : Complex.cos z ≠ 0) :
    HasSum (fun k : ℕ ↦ 8 * z / (((2 * (k : ℂ) + 1) * (π : ℂ)) ^ 2 - 4 * z ^ 2))
      (Complex.tan z) := by
  have hw : ((1 / 2 : ℂ) - z / (π : ℂ)) ∈ Complex.integerComplement :=
    div_pi_sub_half_mem_integerComplement hcos
  set w : ℂ := 1 / 2 - z / (π : ℂ)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcot := cot_series_rep' hw
  have hcot_tan : (π : ℂ) * Complex.cot ((π : ℂ) * w) = (π : ℂ) * Complex.tan z := by
    have harg : (π : ℂ) * w = (π : ℂ) / 2 - z := by
      simp only [w]; field_simp [hpi]
    rw [harg, Complex.cot, Complex.cos_pi_div_two_sub, Complex.sin_pi_div_two_sub, Complex.tan]
  have htend_cot :
      Tendsto (fun N : ℕ ↦ 1 / w + ∑ n ∈ Finset.range N, cotTerm w n)
        atTop (𝓝 ((π : ℂ) * Complex.tan z)) := by
    have h1 := ((summable_cotTerm hw).hasSum_iff_tendsto_nat.mp
      ((summable_cotTerm hw).hasSum)).const_add (1 / w)
    rw [← hcot, hcot_tan] at h1
    simpa [add_sub_cancel] using h1
  have hstep : ∀ N : ℕ,
      1 / w + ∑ n ∈ Finset.range N, cotTerm w n =
        (∑ k ∈ Finset.range N,
          ((π : ℂ) * (8 * z / (((2 * (k : ℂ) + 1) * (π : ℂ)) ^ 2 - 4 * z ^ 2)))) +
          1 / (w + (N : ℂ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ]
      have hterm :
          1 / (w + (N : ℂ)) + cotTerm w N =
            (π : ℂ) * (8 * z / (((2 * (N : ℂ) + 1) * (π : ℂ)) ^ 2 - 4 * z ^ 2)) +
              1 / (w + ((N + 1 : ℕ) : ℂ)) := by
        simp only [cotTerm]
        have h1 : w + (N : ℂ) ≠ 0 := Complex.integerComplement_add_ne_zero hw (N : ℤ)
        have h2 : w - ((N : ℂ) + 1) ≠ 0 := by
          simpa [sub_eq_add_neg] using Complex.integerComplement_add_ne_zero hw (-(N + 1 : ℤ))
        have hrel1 : (2 * (N : ℂ) + 1) * (π : ℂ) - 2 * z = 2 * (π : ℂ) * (w + (N : ℂ)) := by
          simp only [w]; field_simp [hpi]; ring
        have hrel2 : (2 * (N : ℂ) + 1) * (π : ℂ) + 2 * z =
            -(2 * (π : ℂ) * (w - ((N : ℂ) + 1))) := by
          simp only [w]; field_simp [hpi]; ring
        have hden : ((2 * (N : ℂ) + 1) * (π : ℂ)) ^ 2 - 4 * z ^ 2 ≠ 0 := by
          have hfac : ((2 * (N : ℂ) + 1) * (π : ℂ)) ^ 2 - 4 * z ^ 2 =
              ((2 * (N : ℂ) + 1) * (π : ℂ) - 2 * z) * ((2 * (N : ℂ) + 1) * (π : ℂ) + 2 * z) := by
            ring
          rw [hfac, hrel1, hrel2]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) h1)
            (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hpi) h2))
        have hcast : w + ((N + 1 : ℕ) : ℂ) = w + ((N : ℂ) + 1) := by push_cast; ring
        rw [hcast]
        have hdiff : 1 / (w + (N : ℂ)) + 1 / (w - ((N : ℂ) + 1)) =
            (π : ℂ) * (8 * z / (((2 * (N : ℂ) + 1) * (π : ℂ)) ^ 2 - 4 * z ^ 2)) := by
          have hw1 : w + (N : ℂ) = ((2 * (N : ℂ) + 1) * (π : ℂ) - 2 * z) / (2 * (π : ℂ)) := by
            rw [hrel1]; field_simp [hpi]
          have hw2 : w - ((N : ℂ) + 1) =
              -(((2 * (N : ℂ) + 1) * (π : ℂ) + 2 * z) / (2 * (π : ℂ))) := by
            rw [hrel2]; field_simp [hpi]
          have ha : (2 * (N : ℂ) + 1) * (π : ℂ) - 2 * z ≠ 0 := by
            rw [hrel1]; exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) h1
          have hb : (2 * (N : ℂ) + 1) * (π : ℂ) + 2 * z ≠ 0 := by
            rw [hrel2]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hpi) h2)
          have hfac : ((2 * (N : ℂ) + 1) * (π : ℂ)) ^ 2 - 4 * z ^ 2 =
              ((2 * (N : ℂ) + 1) * (π : ℂ) - 2 * z) * ((2 * (N : ℂ) + 1) * (π : ℂ) + 2 * z) := by
            ring
          rw [hw1, hw2, hfac]
          field_simp [ha, hb, hpi]
          ring
        linear_combination hdiff
      linear_combination hterm
  have htail : Tendsto (fun N : ℕ ↦ 1 / (w + (N : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : Tendsto (fun N : ℕ ↦ ‖w + (N : ℂ)‖) atTop atTop := by
      refine tendsto_atTop_mono (fun N : ℕ ↦ ?_)
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -‖w‖)))
      have h1 := norm_sub_norm_le (N : ℂ) (-w)
      simpa [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_natCast, sub_eq_add_neg] using h1
    exact (tendsto_inv_atTop_zero.comp hnorm).congr fun N ↦ by
      simp [one_div, norm_inv]
  have hsum_tend :
      Tendsto
        (fun N : ℕ ↦
          ∑ k ∈ Finset.range N,
            (8 * z / (((2 * (k : ℂ) + 1) * (π : ℂ)) ^ 2 - 4 * z ^ 2)))
        atTop (𝓝 (Complex.tan z)) := by
    have hsub := (htend_cot.congr hstep).sub htail
    simp only [add_sub_cancel_right, sub_zero] at hsub
    have hdiv := hsub.const_mul (π : ℂ)⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul] at hdiv
    refine hdiv.congr fun N ↦ ?_
    rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  exact (summable_tan_partialFrac_complex z).hasSum_iff_tendsto_nat.mpr hsum_tend

/-- Real partial fraction expansion of `tan x` for every `x : ℝ` with `cos x ≠ 0`:
`tan x = ∑_{k=0}^∞ 8 x / (((2k+1) π)^2 - 4 x^2)`. -/
theorem hasSum_tan_partialFrac {x : ℝ} (hcos : Real.cos x ≠ 0) :
    HasSum (fun k : ℕ ↦ 8 * x / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2)) (Real.tan x) := by
  have hcosC : Complex.cos (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hcos
  have hC := hasSum_tan_partialFrac_complex hcosC
  have hre := Complex.reCLM.hasSum hC
  refine (hre.congr_fun ?_).trans_eq ?_
  · intro k
    have hcast : (8 * (x : ℂ) / (((2 * (k : ℂ) + 1) * (π : ℂ)) ^ 2 - 4 * (x : ℂ) ^ 2)) =
        ((8 * x / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [Complex.reCLM_apply, hcast, Complex.ofReal_re]
  · rw [Complex.reCLM_apply, ← Complex.ofReal_tan, Complex.ofReal_re]

/-- Scaled partial fraction expansion of `tan x` (equation `(0)`):
`tan x = ∑_{k=0}^∞ (2 / (π (2k+1)))^2 * (2 x) * (1 / (1 - (2 x / (π (2k+1)))^2))`. -/
theorem tan_eq_tsum_scaled_partialFrac {x : ℝ} (hcos : Real.cos x ≠ 0) :
    Real.tan x =
      ∑' k : ℕ,
        (2 / (π * (2 * (k : ℝ) + 1))) ^ 2 * (2 * x) *
          (1 / (1 - (2 * x / (π * (2 * (k : ℝ) + 1))) ^ 2)) := by
  rw [← (hasSum_tan_partialFrac hcos).tsum_eq]
  congr 1; ext k
  have hodd : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp [hodd, hpi]
  ring

/-- Split partial fraction expansion of `tan x` isolating the `k = 0` term:
`tan x = 8 x * (1 / (π^2 - 4 x^2) + ∑_{k=1}^∞ 1 / (((2k+1) π)^2 - 4 x^2))`. -/
theorem tan_eq_eight_mul_split {x : ℝ} (hcos : Real.cos x ≠ 0) :
    Real.tan x =
      8 * x *
        (1 / (π ^ 2 - 4 * x ^ 2) +
          ∑' k : ℕ+, 1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2)) := by
  have hsum_full := hasSum_tan_partialFrac hcos
  have hsum_inv :
      Summable (fun k : ℕ ↦ 1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2)) := by
    by_cases hx : x = 0
    · subst hx
      have hodd : Summable (fun k : ℕ ↦ ((2 * (k : ℝ) + 1) ^ 2)⁻¹) :=
        (Real.hasSum_inv_odd_sq).summable
      have hmul := hodd.mul_left (π ^ 2)⁻¹
      refine hmul.congr fun k ↦ ?_
      field_simp; ring
    · have hmul := hsum_full.summable.mul_left (8 * x)⁻¹
      refine hmul.congr fun k ↦ ?_
      have h8x : 8 * x ≠ 0 := mul_ne_zero (by norm_num) hx
      field_simp [h8x]
  rw [← hsum_full.tsum_eq]
  have hpull :
      (∑' k : ℕ, 8 * x / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2)) =
        8 * x * ∑' k : ℕ, 1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2) := by
    rw [← tsum_mul_left]
    congr 1; ext k; ring
  rw [hpull, hsum_inv.tsum_eq_zero_add]
  congr 1
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
  congr 1
  rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ 1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2))]

/-- Divided partial fraction expansion for `x ≠ 0` and `cos x ≠ 0`:
`tan x / (8 x) = 1 / (π^2 - 4 x^2) + ∑_{k=1}^∞ 1 / (((2k+1) π)^2 - 4 x^2)`. -/
theorem tan_div_eight_mul_eq {x : ℝ} (hx : x ≠ 0) (hcos : Real.cos x ≠ 0) :
    Real.tan x / (8 * x) =
      1 / (π ^ 2 - 4 * x ^ 2) +
        ∑' k : ℕ+, 1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2) := by
  rw [tan_eq_eight_mul_split hcos]
  have h8x : 8 * x ≠ 0 := mul_ne_zero (by norm_num) hx
  field_simp [h8x]

/-! ### Specializations at `x = π` and `x = π / 4` -/

/-- Specialization of the divided tangent expansion at `x = π`:
`∑_{k=1}^∞ 1 / ((2k - 1)(2k + 3)) = 1 / 3`. -/
theorem tsum_inv_odd_product_eq_one_third :
    ∑' k : ℕ+, (1 : ℝ) / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 3)) = 1 / 3 := by
  have hcos : Real.cos π ≠ 0 := by rw [Real.cos_pi]; norm_num
  have h := tan_div_eight_mul_eq Real.pi_ne_zero hcos
  rw [Real.tan_pi, zero_div] at h
  have hpi2 : π ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have h1 : (1 : ℝ) / (3 * π ^ 2) =
      ∑' k : ℕ+, 1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 3) * π ^ 2) := by
    have heq : (1 : ℝ) / (π ^ 2 - 4 * π ^ 2) = -(1 / (3 * π ^ 2)) := by
      field_simp [hpi2]; ring
    rw [heq] at h
    have h2 : ∑' k : ℕ+, 1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * π ^ 2) = 1 / (3 * π ^ 2) := by
      linarith
    rw [← h2]
    congr 1; ext k; ring_nf
  have hmul := congrArg (fun t ↦ π ^ 2 * t) h1
  rw [← tsum_mul_left] at hmul
  have hlhs : π ^ 2 * (1 / (3 * π ^ 2)) = 1 / 3 := by field_simp [hpi2]
  rw [hlhs] at hmul
  rw [hmul]
  congr 1; ext k
  field_simp [hpi2]

/-- Specialization of the divided tangent expansion at `x = π / 4`:
`(3 π - 8) / 12 = ∑_{k=1}^∞ (1 / (4k + 1) - 1 / (4k + 3))`. -/
theorem tsum_leibniz_tail :
    (3 * π - 8) / 12 = ∑' k : ℕ+, (1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3)) := by
  have hcos : Real.cos (π / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hx : π / 4 ≠ 0 := by positivity
  have h := tan_div_eight_mul_eq hx hcos
  rw [Real.tan_pi_div_four] at h
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hstep :
      1 / (2 * π) - 4 / (3 * π ^ 2) =
        ∑' k : ℕ+, 4 / ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) * π ^ 2) := by
    have h1 : 1 / (8 * (π / 4)) = 1 / (2 * π) := by field_simp [hpi]; ring
    have h2 : 1 / (π ^ 2 - 4 * (π / 4) ^ 2) = 4 / (3 * π ^ 2) := by field_simp [hpi]; ring
    rw [h1, h2] at h
    have h3 : 1 / (2 * π) - 4 / (3 * π ^ 2) =
        ∑' k : ℕ+, 1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * (π / 4) ^ 2) := by linarith
    rw [h3]
    congr 1; ext k
    have hden : ((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * (π / 4) ^ 2 =
        (4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) * π ^ 2 / 4 := by ring
    rw [hden]; field_simp
  have hmul := congrArg (fun t ↦ (π ^ 2 / 2) * t) hstep
  rw [← tsum_mul_left] at hmul
  have hlhs : (π ^ 2 / 2) * (1 / (2 * π) - 4 / (3 * π ^ 2)) = (3 * π - 8) / 12 := by
    field_simp [hpi]; ring
  rw [hlhs] at hmul
  rw [hmul]
  congr 1; ext k
  have hk1 : (4 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hk3 : (4 * (k : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hpi, hk1, hk3]
  ring

/-! ### Infinite products for `cos`, `cosh`, and `cosh · cos`, and `tanh x - tan x` -/

/-- Euler's infinite product expansion for the real cosine function:
`∏_{k=0}^∞ (1 - (2 x / ((2k+1) π))^2) = cos x`. -/
theorem hasProd_cos (x : ℝ) :
    HasProd (fun k : ℕ ↦ 1 - (2 * x / ((2 * (k : ℝ) + 1) * π)) ^ 2) (Real.cos x) := by
  have hmult : Multipliable (fun k : ℕ ↦ 1 - (2 * x / ((2 * (k : ℝ) + 1) * π)) ^ 2) := by
    have hsum : Summable (fun k : ℕ ↦ ‖-((2 * x / ((2 * (k : ℝ) + 1) * π)) ^ 2)‖) := by
      have hodd : Summable (fun k : ℕ ↦ ((2 * (k : ℝ) + 1) ^ 2)⁻¹) :=
        Real.hasSum_inv_odd_sq.summable
      refine (hodd.mul_left ((2 * x / π) ^ 2)).congr fun k ↦ ?_
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      field_simp
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hsum
  exact hmult.hasProd_iff_tendsto_nat.mpr (Real.tendsto_weierstrass_cos_prod x)

private lemma prod_range_two_mul_euler_sin (w : ℂ) (n : ℕ) :
    (∏ j ∈ Finset.range (2 * n), ((1 : ℂ) - (2 * w) ^ 2 / ((j : ℂ) + 1) ^ 2)) =
      (∏ k ∈ Finset.range n, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2)) *
        (∏ k ∈ Finset.range n, ((1 : ℂ) - (2 * w) ^ 2 / (2 * (k : ℂ) + 1) ^ 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ]
    have heven : (1 : ℂ) - (2 * w) ^ 2 / (((2 * n + 1 : ℕ) : ℂ) + 1) ^ 2 =
        (1 : ℂ) - w ^ 2 / ((n : ℂ) + 1) ^ 2 := by
      have hden : (((2 * n + 1 : ℕ) : ℂ) + 1) = 2 * ((n : ℂ) + 1) := by push_cast; ring
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [hden]; field_simp [hn1]
    have hodd : (1 : ℂ) - (2 * w) ^ 2 / (((2 * n : ℕ) : ℂ) + 1) ^ 2 =
        (1 : ℂ) - (2 * w) ^ 2 / (2 * (n : ℂ) + 1) ^ 2 := by
      push_cast; rfl
    rw [heven, hodd]
    ring

private lemma tendsto_cos_prod_complex_of_sin_ne_zero {z : ℂ} (hsin : Complex.sin z ≠ 0) :
    Tendsto
      (fun n : ℕ ↦ ∏ k ∈ Finset.range n, ((1 : ℂ) - (2 * z / ((2 * (k : ℂ) + 1) * (π : ℂ))) ^ 2))
      atTop (𝓝 (Complex.cos z)) := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin_z :
      Tendsto
        (fun n : ℕ ↦
          (π : ℂ) * (z / (π : ℂ)) *
            ∏ k ∈ Finset.range n, ((1 : ℂ) - (z / (π : ℂ)) ^ 2 / ((k : ℂ) + 1) ^ 2))
        atTop (𝓝 (Complex.sin z)) := by
    simpa [mul_div_cancel₀ z hpi] using Complex.tendsto_euler_sin_prod (z / (π : ℂ))
  have hsin_2z :
      Tendsto
        (fun n : ℕ ↦
          (π : ℂ) * (2 * (z / (π : ℂ))) *
            ∏ j ∈ Finset.range (2 * n),
              ((1 : ℂ) - (2 * (z / (π : ℂ))) ^ 2 / ((j : ℂ) + 1) ^ 2))
        atTop (𝓝 (Complex.sin (2 * z))) := by
    have harg : (π : ℂ) * (2 * (z / (π : ℂ))) = 2 * z := by field_simp [hpi]
    simpa [Function.comp_def, harg] using
      (Complex.tendsto_euler_sin_prod (2 * (z / (π : ℂ)))).comp
        (tendsto_id.const_mul_atTop' two_pos)
  have hden_ne : 2 * Complex.sin z ≠ 0 := mul_ne_zero two_ne_zero hsin
  have hdiv := hsin_2z.div (hsin_z.const_mul 2) hden_ne
  rw [show Complex.sin (2 * z) / (2 * Complex.sin z) = Complex.cos z by
    rw [Complex.sin_two_mul]; field_simp [hsin]] at hdiv
  have hz0 : z ≠ 0 := fun h ↦ hsin (by simp [h])
  have hnonvan : ∀ n : ℕ,
      2 * ((π : ℂ) * (z / (π : ℂ)) *
        ∏ k ∈ Finset.range n, ((1 : ℂ) - (z / (π : ℂ)) ^ 2 / ((k : ℂ) + 1) ^ 2)) ≠ 0 := by
    intro n
    refine mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero hpi (div_ne_zero hz0 hpi)) ?_)
    rw [Finset.prod_ne_zero_iff]
    intro k _ hzero
    apply hsin
    have hsq : (z / (π : ℂ)) ^ 2 = ((k : ℂ) + 1) ^ 2 := by
      have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have h1 : (z / (π : ℂ)) ^ 2 / ((k : ℂ) + 1) ^ 2 = 1 := sub_eq_zero.mp hzero |>.symm
      rwa [div_eq_one_iff_eq (pow_ne_zero 2 hk1)] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · have hz' : z = (((k + 1 : ℕ) : ℂ)) * (π : ℂ) := by
        rw [Nat.cast_add, Nat.cast_one, ← hpos, div_mul_cancel₀ _ hpi]
      rw [hz', Complex.sin_nat_mul_pi]
    · have hz' : z = -(((k + 1 : ℕ) : ℂ)) * (π : ℂ) := by
        have h1 : z = (z / (π : ℂ)) * (π : ℂ) := (div_mul_cancel₀ z hpi).symm
        rw [h1, hneg, Nat.cast_add, Nat.cast_one]
      rw [hz', neg_mul, Complex.sin_neg, Complex.sin_nat_mul_pi, neg_zero]
  refine hdiv.congr fun n ↦ ?_
  dsimp only [Pi.div_apply]
  rw [prod_range_two_mul_euler_sin (z / (π : ℂ)) n]
  have hcancel := hnonvan n
  have hfac_eq :
      (π : ℂ) * (2 * (z / (π : ℂ))) *
        ((∏ k ∈ Finset.range n, ((1 : ℂ) - (z / (π : ℂ)) ^ 2 / ((k : ℂ) + 1) ^ 2)) *
          (∏ k ∈ Finset.range n, ((1 : ℂ) - (2 * (z / (π : ℂ))) ^ 2 / (2 * (k : ℂ) + 1) ^ 2))) =
      (2 * ((π : ℂ) * (z / (π : ℂ)) *
        ∏ k ∈ Finset.range n, ((1 : ℂ) - (z / (π : ℂ)) ^ 2 / ((k : ℂ) + 1) ^ 2))) *
        ∏ k ∈ Finset.range n, ((1 : ℂ) - (2 * z / ((2 * (k : ℂ) + 1) * (π : ℂ))) ^ 2) := by
    rw [show (∏ k ∈ Finset.range n, ((1 : ℂ) - (2 * (z / (π : ℂ))) ^ 2 / (2 * (k : ℂ) + 1) ^ 2)) =
      ∏ k ∈ Finset.range n, ((1 : ℂ) - (2 * z / ((2 * (k : ℂ) + 1) * (π : ℂ))) ^ 2) by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hodd : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
        field_simp [hpi, hodd]]
    ring
  rw [hfac_eq, mul_div_cancel_left₀ _ hcancel]

/-- Euler's infinite product expansion for the complex cosine function:
`∏_{k=0}^∞ (1 - (2 z / ((2k+1) π))^2) = cos z` for every `z : ℂ`. -/
theorem hasProd_cos_complex (z : ℂ) :
    HasProd (fun k : ℕ ↦ (1 : ℂ) - (2 * z / ((2 * (k : ℂ) + 1) * (π : ℂ))) ^ 2)
      (Complex.cos z) := by
  have hmult :
      Multipliable (fun k : ℕ ↦ (1 : ℂ) - (2 * z / ((2 * (k : ℂ) + 1) * (π : ℂ))) ^ 2) := by
    have hsum : Summable (fun k : ℕ ↦ ‖-((2 * z / ((2 * (k : ℂ) + 1) * (π : ℂ))) ^ 2)‖) := by
      have hodd : Summable (fun k : ℕ ↦ ((2 * (k : ℝ) + 1) ^ 2)⁻¹) :=
        Real.hasSum_inv_odd_sq.summable
      refine (hodd.mul_left ((2 * ‖z‖ / π) ^ 2)).congr fun k ↦ ?_
      have hodd_norm : ‖2 * (k : ℂ) + 1‖ = 2 * (k : ℝ) + 1 := by
        rw [show (2 * (k : ℂ) + 1) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [norm_neg, norm_pow, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
        hodd_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      field_simp
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hsum
  rw [hmult.hasProd_iff_tendsto_nat]
  by_cases hsin : Complex.sin z = 0
  · obtain ⟨m, rfl⟩ := Complex.sin_eq_zero_iff.mp hsin
    have hreal := Real.tendsto_weierstrass_cos_prod ((m : ℝ) * π)
    have hC := (Complex.continuous_ofReal.tendsto _).comp hreal
    rw [Function.comp_def] at hC
    simpa [Complex.ofReal_cos] using hC
  · exact tendsto_cos_prod_complex_of_sin_ne_zero hsin

/-- Infinite product expansion for `cosh x` obtained by substituting `z = i x` into the complex
cosine product: `∏_{k=0}^∞ (1 + (2 x / ((2k+1) π))^2) = cosh x`. -/
theorem hasProd_cosh (x : ℝ) :
    HasProd (fun k : ℕ ↦ 1 + (2 * x / ((2 * (k : ℝ) + 1) * π)) ^ 2) (Real.cosh x) := by
  have hC := hasProd_cos_complex (Complex.I * (x : ℂ))
  have hcos_cosh : Complex.cos (Complex.I * (x : ℂ)) = (Real.cosh x : ℂ) := by
    rw [mul_comm, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  rw [hcos_cosh] at hC
  have hterm : ∀ k : ℕ,
      (1 : ℂ) - (2 * (Complex.I * (x : ℂ)) / ((2 * (k : ℂ) + 1) * (π : ℂ))) ^ 2 =
        ((1 + (2 * x / ((2 * (k : ℝ) + 1) * π)) ^ 2 : ℝ) : ℂ) := by
    intro k
    have hsq : (2 * (Complex.I * (x : ℂ)) / ((2 * (k : ℂ) + 1) * (π : ℂ))) ^ 2 =
        -((2 * (x : ℂ) / ((2 * (k : ℂ) + 1) * (π : ℂ))) ^ 2) := by
      have h1 : 2 * (Complex.I * (x : ℂ)) / ((2 * (k : ℂ) + 1) * (π : ℂ)) =
          Complex.I * (2 * (x : ℂ) / ((2 * (k : ℂ) + 1) * (π : ℂ))) := by ring
      rw [h1, mul_pow, Complex.I_sq]; ring
    rw [hsq, sub_neg_eq_add]
    push_cast; rfl
  simp_rw [hterm] at hC
  have hre := (Complex.continuous_re.tendsto _).comp hC
  rw [Function.comp_def, Complex.ofReal_re] at hre
  refine hre.congr fun s ↦ ?_
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

/-- Infinite product expansion for `cosh x * cos x`:
`∏_{k=0}^∞ (1 - (2 x / ((2k+1) π))^4) = cosh x * cos x`. -/
theorem hasProd_cosh_mul_cos (x : ℝ) :
    HasProd (fun k : ℕ ↦ 1 - (2 * x / ((2 * (k : ℝ) + 1) * π)) ^ 4)
      (Real.cosh x * Real.cos x) := by
  refine ((hasProd_cosh x).mul (hasProd_cos x)).congr_fun fun k ↦ ?_
  ring

/-- Partial fraction expansion for `tanh x`:
`tanh x = ∑_{k=0}^∞ 8 x / (((2k+1) π)^2 + 4 x^2)` for every `x : ℝ`. -/
theorem hasSum_tanh_partialFrac (x : ℝ) :
    HasSum (fun k : ℕ ↦ 8 * x / (((2 * (k : ℝ) + 1) * π) ^ 2 + 4 * x ^ 2)) (Real.tanh x) := by
  have hcos : Complex.cos ((x : ℂ) * Complex.I) ≠ 0 := by
    rw [Complex.cos_mul_I, ← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos x).ne'
  have hC := hasSum_tan_partialFrac_complex hcos
  rw [Complex.tan_mul_I, ← Complex.ofReal_tanh] at hC
  have him := Complex.imCLM.hasSum hC
  refine (him.congr_fun ?_).trans_eq ?_
  · intro k
    have hsq : ((x : ℂ) * Complex.I) ^ 2 = -((x : ℂ) ^ 2) := by
      rw [mul_pow, Complex.I_sq]; ring
    have hcast :
        (8 * ((x : ℂ) * Complex.I) /
            (((2 * (k : ℂ) + 1) * (π : ℂ)) ^ 2 - 4 * ((x : ℂ) * Complex.I) ^ 2)) =
          ((8 * x / (((2 * (k : ℝ) + 1) * π) ^ 2 + 4 * x ^ 2) : ℝ) : ℂ) * Complex.I := by
      rw [hsq]
      push_cast; ring
    rw [Complex.imCLM_apply, hcast, Complex.mul_I_im, Complex.ofReal_re]
  · rw [Complex.imCLM_apply, Complex.mul_I_im, Complex.ofReal_re]

/-- Partial fraction expansion for `(tanh x - tan x) / (8 x)` (`x ≠ 0`, `cos x ≠ 0`):
`(tanh x - tan x) / (8 x) = ∑_{k=0}^∞ (1 / ((2k+1)^2 π^2 + 4 x^2) - 1 / ((2k+1)^2 π^2 - 4 x^2))`. -/
theorem tanh_sub_tan_div_eight_mul_eq {x : ℝ} (hx : x ≠ 0) (hcos : Real.cos x ≠ 0) :
    (Real.tanh x - Real.tan x) / (8 * x) =
      ∑' k : ℕ,
        (1 / ((2 * (k : ℝ) + 1) ^ 2 * π ^ 2 + 4 * x ^ 2) -
          1 / ((2 * (k : ℝ) + 1) ^ 2 * π ^ 2 - 4 * x ^ 2)) := by
  have hsub := ((hasSum_tanh_partialFrac x).sub (hasSum_tan_partialFrac hcos)).mul_left (8 * x)⁻¹
  have h8x : 8 * x ≠ 0 := mul_ne_zero (by norm_num) hx
  rw [← div_eq_inv_mul] at hsub
  rw [← hsub.tsum_eq]
  congr 1; ext k
  field_simp [h8x]

end Papers.arxiv_2407_19885
