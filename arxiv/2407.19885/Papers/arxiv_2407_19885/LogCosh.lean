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

public import Papers.arxiv_2407_19885.EulerTangent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.SpecialFunctions.LogCosine
import PaperLib.Analysis.SpecialFunctions.TangentSeries
import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
import PaperLib.NumberTheory.LSeries.DirichletEta.Series
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Series Expansions for `log (cosh x)` and `tanh x`

This module formalizes the logarithmic cosine-product, Euler-number, and Riemann-zeta series
expansions for `log (cosh x)` and `tanh x` from Taekyun Kim and Dae San Kim, *Explicit formulas
related to Euler's product expansion for cosine function* (`arXiv:2407.19885v1`), together with
their exact domains of convergence and boundary behavior.

## Main declarations

- `hasSum_log_cosh_product`, `theorem_2_7_log_cosh_product`: the logarithmic infinite-product
  series `log (cosh x) = ∑_{k=1}^∞ log (1 + (2 x / ((2 k - 1) π))^2)`, valid for all `x : ℝ`.
- `hasSum_tanh_eulerZero`, `theorem_2_7_tanh`: the Euler-number power series for `tanh x` on
  `|x| < π / 2`.
- `log_cosh_euler_term_eq_zeta_term`, `hasSum_log_cosh_eulerZero`, `hasSum_log_cosh_zeta`,
  `theorem_2_7_log_cosh`: the Euler-number and Riemann-zeta power series for `log (cosh x)` on
  `|x| < π / 2`.
- `logCoshEulerPartialSum`, `tanhEulerPartialSum`: the `N`-th partial sums (`1 ≤ k ≤ N`).
- `not_tendsto_logCoshEulerPartialSum_of_pi_div_two_lt`, `counterexample_theorem_2_7_log_cosh_pi`:
  classical partial-sum divergence of the `log (cosh x)` power series for every `|x| > π / 2`,
  specialized at `x = π`.
- `not_tendsto_tanhEulerPartialSum_of_pi_div_two_le`,
  `counterexample_theorem_2_7_tanh_pi_div_two`: classical partial-sum divergence of the `tanh x`
  power series for every `|x| ≥ π / 2`, specialized at `x = π / 2`.
- `not_summable_log_cosh_eulerZero_boundary`, `tendsto_logCoshEulerPartialSum_boundary`: at the
  boundary `|x| = π / 2`, the `log (cosh x)` power series is not unconditionally summable, while
  its partial sums converge conditionally to `log (cosh x)`.

## Source correspondence (`arXiv:2407.19885v1`, `main.tex`)

- Equation `(50)` and first equality of Theorem 2.7: `hasSum_log_cosh_product`,
  `theorem_2_7_log_cosh_product`.
- Equation `(48)` and `tanh` identity of Theorem 2.7: `hasSum_tanh_eulerZero`,
  `theorem_2_7_tanh`.
- Equation `(49)` and power series identities of Theorem 2.7: `log_cosh_euler_term_eq_zeta_term`,
  `hasSum_log_cosh_eulerZero`, `hasSum_log_cosh_zeta`, `theorem_2_7_log_cosh`.

## Formalization Notes

In `arXiv:2407.19885v1`, Theorem 2.7 states the Euler-number and Riemann-zeta power series for
`log (cosh x)` and `tanh x` for all `x ∈ ℝ`. Only the logarithmic product series holds for all
`x ∈ ℝ`; both power series have radius of convergence `π / 2`. For `|x| > π / 2` both power series
diverge (`not_tendsto_logCoshEulerPartialSum_of_pi_div_two_lt`,
`not_tendsto_tanhEulerPartialSum_of_pi_div_two_le`), and at `|x| = π / 2` the `tanh x` series
diverges while the `log (cosh x)` series converges conditionally
(`tendsto_logCoshEulerPartialSum_boundary`) but not absolutely
(`not_summable_log_cosh_eulerZero_boundary`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_19885

open Filter Topology
open scoped Real Nat

/-! ### Logarithmic product series for `log (cosh x)` -/

private lemma hasSum_log_cosh_product_nat (x : ℝ) :
    HasSum (fun k : ℕ ↦ Real.log (1 + (2 * x / ((2 * (k : ℝ) + 1) * π)) ^ 2))
      (Real.log (Real.cosh x)) := by
  set f : ℕ → ℝ := fun k ↦ 1 + (2 * x / ((2 * (k : ℝ) + 1) * π)) ^ 2
  have hf_ge : ∀ k : ℕ, 1 ≤ f k := fun k ↦ by
    dsimp only [f]; linarith [sq_nonneg (2 * x / ((2 * (k : ℝ) + 1) * π))]
  have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦ lt_of_lt_of_le zero_lt_one (hf_ge k)
  have hsum_log : Summable (fun k : ℕ ↦ Real.log (f k)) := by
    have hdom : Summable (fun k : ℕ ↦ (2 * x / π) ^ 2 * ((2 * (k : ℝ) + 1) ^ 2)⁻¹) :=
      Real.hasSum_inv_odd_sq.summable.mul_left ((2 * x / π) ^ 2)
    refine Summable.of_nonneg_of_le (fun k ↦ Real.log_nonneg (hf_ge k)) (fun k ↦ ?_) hdom
    have hle := Real.log_le_sub_one_of_pos (hf_pos k)
    have hsub : f k - 1 = (2 * x / π) ^ 2 * ((2 * (k : ℝ) + 1) ^ 2)⁻¹ := by
      dsimp only [f]; field_simp; ring
    rwa [hsub] at hle
  have hlog_tend :
      Tendsto (fun N : ℕ ↦ Real.log (∏ k ∈ Finset.range N, f k))
        atTop (𝓝 (Real.log (Real.cosh x))) :=
    (Real.continuousAt_log (Real.cosh_pos x).ne').tendsto.comp (hasProd_cosh x).tendsto_prod_nat
  refine hsum_log.hasSum_iff_tendsto_nat.mpr (hlog_tend.congr fun N ↦ ?_)
  exact Real.log_prod (fun k _ ↦ (hf_pos k).ne')

/-- Logarithmic infinite-product series for `log (cosh x)`, valid for all real `x`:
`∑_{k=1}^∞ log (1 + (2 x / ((2 k - 1) π))^2) = log (cosh x)`. -/
theorem hasSum_log_cosh_product (x : ℝ) :
    HasSum (fun k : ℕ+ ↦ Real.log (1 + (2 * x / ((2 * (k : ℝ) - 1) * π)) ^ 2))
      (Real.log (Real.cosh x)) := by
  have h := (Equiv.pnatEquivNat.hasSum_iff (f := fun n : ℕ ↦
    Real.log (1 + (2 * x / ((2 * (n : ℝ) + 1) * π)) ^ 2))).mpr (hasSum_log_cosh_product_nat x)
  refine h.congr_fun fun k ↦ ?_
  have hk : 2 * ((Equiv.pnatEquivNat k : ℕ) : ℝ) + 1 = 2 * (k : ℝ) - 1 := by
    simp only [Equiv.pnatEquivNat, Equiv.coe_fn_mk, PNat.natPred]
    rw [Nat.cast_sub k.pos]; push_cast; ring
  simp only [Function.comp_apply, hk]

/-- Logarithmic infinite-product identity for `log (cosh x)` for all real `x`. -/
theorem theorem_2_7_log_cosh_product (x : ℝ) :
    Real.log (Real.cosh x) =
      ∑' k : ℕ+, Real.log (1 + (2 * x / ((2 * (k : ℝ) - 1) * π)) ^ 2) :=
  (hasSum_log_cosh_product x).tsum_eq.symm

/-! ### Euler-number power series for `tanh x` on `|x| < π / 2` -/

/-- Power series expansion of `tanh x` in terms of odd-indexed Euler numbers `E_{2k-1}` on
`|x| < π / 2`. -/
theorem hasSum_tanh_eulerZero {x : ℝ} (hx : |x| < π / 2) :
    HasSum
      (fun k : ℕ+ ↦
        -(eulerZero (2 * (k : ℕ) - 1) : ℝ) *
          ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / ((2 * (k : ℕ) - 1).factorial : ℝ)) *
          x ^ (2 * (k : ℕ) - 1))
      (Real.tanh x) := by
  have hB := (Bernoulli.hasSum_rescaled_bernoulli_div_factorial hx).neg
  rw [neg_neg] at hB
  have hP := (Equiv.pnatEquivNat.hasSum_iff (f := fun m : ℕ ↦
    -((_root_.bernoulli (2 * m + 2) : ℝ) * ((4 : ℝ) ^ (m + 1) - (16 : ℝ) ^ (m + 1)) /
      ((2 * m + 2).factorial : ℝ) * x ^ (2 * m + 1)))).mpr hB
  refine hP.congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, Equiv.pnatEquivNat, Equiv.coe_fn_mk, PNat.natPred]
  have hk1 : 1 ≤ (k : ℕ) := k.pos
  have h2m2 : 2 * ((k : ℕ) - 1) + 2 = 2 * (k : ℕ) := by omega
  have h2m1 : 2 * ((k : ℕ) - 1) + 1 = 2 * (k : ℕ) - 1 := by omega
  have hm1 : (k : ℕ) - 1 + 1 = (k : ℕ) := by omega
  rw [h2m2, h2m1, hm1, eulerZero_two_mul_sub_one_eq_bernoulli hk1]
  push_cast
  have hfac : ((2 * (k : ℕ)).factorial : ℝ) =
      (2 * (k : ℝ)) * ((2 * (k : ℕ) - 1).factorial : ℝ) := by
    conv_lhs => rw [show 2 * (k : ℕ) = (2 * (k : ℕ) - 1) + 1 by omega, Nat.factorial_succ]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2 * (k : ℕ))]; push_cast; ring
  have h4 : (4 : ℝ) ^ (k : ℕ) = (2 : ℝ) ^ (2 * (k : ℕ)) := by rw [pow_mul]; norm_num
  have h16 : (16 : ℝ) ^ (k : ℕ) = (2 : ℝ) ^ (2 * (k : ℕ)) * (2 : ℝ) ^ (2 * (k : ℕ)) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
  have h2pow : (2 : ℝ) ^ (2 * (k : ℕ)) = 2 * (2 : ℝ) ^ (2 * (k : ℕ) - 1) := by
    conv_lhs => rw [show 2 * (k : ℕ) = (2 * (k : ℕ) - 1) + 1 by omega, pow_succ']
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  have hfac0 : ((2 * (k : ℕ) - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac, h4, h16, h2pow]
  field_simp [hk0, hfac0]
  ring

/-- Series identity for `tanh x` in terms of odd-indexed Euler numbers on `|x| < π / 2`. -/
theorem theorem_2_7_tanh {x : ℝ} (hx : |x| < π / 2) :
    Real.tanh x =
      -∑' k : ℕ+,
        (eulerZero (2 * (k : ℕ) - 1) : ℝ) *
          ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / ((2 * (k : ℕ) - 1).factorial : ℝ)) *
          x ^ (2 * (k : ℕ) - 1) := by
  rw [← tsum_neg]
  exact (hasSum_tanh_eulerZero hx).tsum_eq.symm.trans (tsum_congr fun _ ↦ by ring)

/-! ### Euler-number and Riemann-zeta power series for `log (cosh x)` on `|x| < π / 2` -/

/-- Termwise equality relating the `k`-th Euler-number term and the `k`-th Riemann-zeta term of
the power series for `log (cosh x)`. -/
theorem log_cosh_euler_term_eq_zeta_term (k : ℕ+) (x : ℝ) :
    -((eulerZero (2 * (k : ℕ) - 1) : ℝ) *
        ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / (((2 * (k : ℕ) - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
        x ^ (2 * (k : ℕ))) =
      (2 * x / π) ^ (2 * (k : ℕ)) * ((-1 : ℝ) ^ ((k : ℕ) - 1) / (k : ℝ)) *
        (1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re := by
  have hk1 : 1 ≤ (k : ℕ) := k.pos
  rw [eulerZero_two_mul_sub_one_eq_zeta hk1]
  have h2pow : (2 : ℝ) ^ (2 * (k : ℕ)) = 2 * (2 : ℝ) ^ (2 * (k : ℕ) - 1) := by
    conv_lhs => rw [show 2 * (k : ℕ) = (2 * (k : ℕ) - 1) + 1 by omega, pow_succ']
  have hsign : (-1 : ℝ) ^ (k : ℕ) = -((-1 : ℝ) ^ ((k : ℕ) - 1)) := by
    conv_lhs => rw [show (k : ℕ) = ((k : ℕ) - 1) + 1 by omega, pow_succ]
    ring
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  have hpi0 : π ^ (2 * (k : ℕ)) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hfac0 : ((2 * (k : ℕ) - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_pow, mul_pow, h2pow, hsign]
  field_simp [hk0, hpi0, hfac0]
  ring

private lemma tanh_euler_term_eq_zeta_term (k : ℕ+) (x : ℝ) :
    -(eulerZero (2 * (k : ℕ) - 1) : ℝ) *
        ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / ((2 * (k : ℕ) - 1).factorial : ℝ)) *
        x ^ (2 * (k : ℕ) - 1) =
      (4 / π) * (2 * x / π) ^ (2 * (k : ℕ) - 1) * (-1 : ℝ) ^ ((k : ℕ) - 1) *
        (1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re := by
  have hk1 : 1 ≤ (k : ℕ) := k.pos
  rw [eulerZero_two_mul_sub_one_eq_zeta hk1]
  have hpi_pow : π ^ (2 * (k : ℕ)) = π * π ^ (2 * (k : ℕ) - 1) := by
    conv_lhs => rw [show 2 * (k : ℕ) = (2 * (k : ℕ) - 1) + 1 by omega, pow_succ']
  have hsign : (-1 : ℝ) ^ (k : ℕ) = -((-1 : ℝ) ^ ((k : ℕ) - 1)) := by
    conv_lhs => rw [show (k : ℕ) = ((k : ℕ) - 1) + 1 by omega, pow_succ]
    ring
  have hpi0 : π ≠ 0 := Real.pi_ne_zero
  have hpipow0 : π ^ (2 * (k : ℕ) - 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hfac0 : ((2 * (k : ℕ) - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_pow, mul_pow, hpi_pow, hsign]
  field_simp [hpi0, hpipow0, hfac0]

private lemma one_sub_inv_four_pow_mul_zeta_eq_tsum {n : ℕ} (hn : 1 ≤ n) :
    (1 - 1 / (4 : ℝ) ^ n) * (riemannZeta (2 * (n : ℕ))).re =
      ∑' j : ℕ, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ (2 * n) := by
  have heq :
      (4 * ((2 * n - 1).factorial : ℝ) * ((-1 : ℝ) ^ n / π ^ (2 * n))) *
          ((1 - 1 / (4 : ℝ) ^ n) * (riemannZeta (2 * (n : ℕ))).re) =
        (4 * ((2 * n - 1).factorial : ℝ) * ((-1 : ℝ) ^ n / π ^ (2 * n))) *
          ∑' j : ℕ, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ (2 * n) := by
    linarith [eulerZero_two_mul_sub_one_eq_tsum hn, eulerZero_two_mul_sub_one_eq_zeta hn]
  have hne : (4 * ((2 * n - 1).factorial : ℝ) * ((-1 : ℝ) ^ n / π ^ (2 * n))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ Real.pi_ne_zero))
  exact mul_left_cancel₀ hne heq

private lemma one_le_one_sub_inv_four_pow_mul_zeta {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (1 - 1 / (4 : ℝ) ^ n) * (riemannZeta (2 * (n : ℕ))).re := by
  rw [one_sub_inv_four_pow_mul_zeta_eq_tsum hn]
  have hsum : Summable (fun j : ℕ ↦ (1 : ℝ) / (2 * (j : ℝ) + 1) ^ (2 * n)) := by
    simpa [one_div] using (Real.hasSum_inv_odd_pow n hn).summable
  simpa using hsum.le_tsum 0 (fun _ _ ↦ by positivity)

private lemma one_sub_inv_four_pow_mul_zeta_le {n : ℕ} (hn : 1 ≤ n) :
    (1 - 1 / (4 : ℝ) ^ n) * (riemannZeta (2 * (n : ℕ))).re ≤ π ^ 2 / 6 := by
  have hpos : 0 < (riemannZeta (2 * (n : ℕ))).re := by
    have hs : (1 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * n)
    simpa [Nat.cast_mul, Nat.cast_ofNat] using Real.riemannZeta_re_pos_of_one_lt hs
  have hle : (riemannZeta (2 * (n : ℕ))).re ≤ π ^ 2 / 6 := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using Real.riemannZeta_two_mul_nat_le_two hn
  have hfac : 1 - 1 / (4 : ℝ) ^ n ≤ 1 := by
    linarith [show (0 : ℝ) ≤ 1 / (4 : ℝ) ^ n by positivity]
  nlinarith

private lemma abs_log_cosh_euler_term (k : ℕ+) (x : ℝ) :
    |-(eulerZero (2 * (k : ℕ) - 1) : ℝ) *
        ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / (((2 * (k : ℕ) - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
        x ^ (2 * (k : ℕ))| =
      ((2 * |x| / π) ^ 2) ^ (k : ℕ) / (k : ℝ) *
        ((1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re) := by
  have hterm :
      -(eulerZero (2 * (k : ℕ) - 1) : ℝ) *
          ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / (((2 * (k : ℕ) - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
          x ^ (2 * (k : ℕ)) =
        (2 * x / π) ^ (2 * (k : ℕ)) * ((-1 : ℝ) ^ ((k : ℕ) - 1) / (k : ℝ)) *
          ((1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re) := by
    have h := log_cosh_euler_term_eq_zeta_term k x
    linarith [h]
  have hzeta_nonneg : 0 ≤ (1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re :=
    le_trans zero_le_one (one_le_one_sub_inv_four_pow_mul_zeta k.pos)
  rw [hterm]
  simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
    abs_of_pos (Nat.cast_pos (α := ℝ).mpr k.pos), abs_of_nonneg hzeta_nonneg, pow_mul]
  ring

private lemma abs_tanh_euler_term (k : ℕ+) (x : ℝ) :
    |-(eulerZero (2 * (k : ℕ) - 1) : ℝ) *
        ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / ((2 * (k : ℕ) - 1).factorial : ℝ)) *
        x ^ (2 * (k : ℕ) - 1)| =
      (4 / π) * (2 * |x| / π) ^ (2 * (k : ℕ) - 1) *
        ((1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re) := by
  have hzeta_nonneg : 0 ≤ (1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re :=
    le_trans zero_le_one (one_le_one_sub_inv_four_pow_mul_zeta k.pos)
  rw [tanh_euler_term_eq_zeta_term k x, mul_assoc _ (1 - 1 / (4 : ℝ) ^ (k : ℕ))]
  simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_pos (by positivity : (0 : ℝ) < 4 / π), abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos, abs_of_nonneg hzeta_nonneg]

private lemma summable_log_cosh_eulerZero {x : ℝ} (hx : |x| < π / 2) :
    Summable
      (fun k : ℕ+ ↦
        -(eulerZero (2 * (k : ℕ) - 1) : ℝ) *
          ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / (((2 * (k : ℕ) - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
          x ^ (2 * (k : ℕ))) := by
  set r : ℝ := (2 * |x| / π) ^ 2
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r < 1 := by
    have h1 : 2 * |x| / π < 1 := (div_lt_one Real.pi_pos).mpr (by linarith)
    have h2 : 0 ≤ 2 * |x| / π := by positivity
    nlinarith
  have hgeom : Summable (fun k : ℕ+ ↦ (π ^ 2 / 6) * r ^ ((k : ℕ) - 1)) :=
    (Equiv.pnatEquivNat.summable_iff (f := fun n : ℕ ↦ (π ^ 2 / 6) * r ^ n)).mpr
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (π ^ 2 / 6))
  refine Summable.of_norm_bounded (g := fun k : ℕ+ ↦ (π ^ 2 / 6) * r ^ ((k : ℕ) - 1)) hgeom ?_
  intro k
  rw [Real.norm_eq_abs, abs_log_cosh_euler_term k x]
  have hk1 : 1 ≤ (k : ℕ) := k.pos
  have hinv_le : (1 : ℝ) / (k : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hk1)).mpr (by exact_mod_cast hk1)
  have hr_pow : r ^ (k : ℕ) ≤ r ^ ((k : ℕ) - 1) := by
    conv_lhs => rw [show (k : ℕ) = ((k : ℕ) - 1) + 1 by omega, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr0 _) hr1.le
  have hz_le := one_sub_inv_four_pow_mul_zeta_le hk1
  have hzeta_nonneg : 0 ≤ (1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re :=
    le_trans zero_le_one (one_le_one_sub_inv_four_pow_mul_zeta hk1)
  calc
    r ^ (k : ℕ) / (k : ℝ) * ((1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re)
      = r ^ (k : ℕ) * (1 / (k : ℝ)) *
          ((1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re) := by ring
    _ ≤ r ^ ((k : ℕ) - 1) * 1 * (π ^ 2 / 6) := by gcongr
    _ = (π ^ 2 / 6) * r ^ ((k : ℕ) - 1) := by ring

/-- Power series expansion of `log (cosh x)` in terms of odd-indexed Euler numbers `E_{2k-1}` on
`|x| < π / 2`. -/
theorem hasSum_log_cosh_eulerZero {x : ℝ} (hx : |x| < π / 2) :
    HasSum
      (fun k : ℕ+ ↦
        -(eulerZero (2 * (k : ℕ) - 1) : ℝ) *
          ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / (((2 * (k : ℕ) - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
          x ^ (2 * (k : ℕ)))
      (Real.log (Real.cosh x)) := by
  set F : ℕ+ → ℝ → ℝ := fun k t ↦
    -(eulerZero (2 * (k : ℕ) - 1) : ℝ) *
      ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / (((2 * (k : ℕ) - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
      t ^ (2 * (k : ℕ))
  set F' : ℕ+ → ℝ → ℝ := fun k t ↦
    -(eulerZero (2 * (k : ℕ) - 1) : ℝ) *
      ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / ((2 * (k : ℕ) - 1).factorial : ℝ)) *
      t ^ (2 * (k : ℕ) - 1)
  set r : ℝ := (|x| + π / 2) / 2
  have hxr : |x| < r := by dsimp only [r]; linarith
  have hr_lt : r < π / 2 := by dsimp only [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg x) hxr
  set q : ℝ := (2 * r / π) ^ 2
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q < 1 := by
    have h1 : 2 * r / π < 1 := (div_lt_one Real.pi_pos).mpr (by linarith)
    have h2 : 0 ≤ 2 * r / π := by positivity
    nlinarith
  set C : ℝ := (4 / π) * (π ^ 2 / 6) * (2 * r / π)
  set u : ℕ+ → ℝ := fun k ↦ C * q ^ ((k : ℕ) - 1)
  have hu : Summable u :=
    (Equiv.pnatEquivNat.summable_iff (f := fun n : ℕ ↦ C * q ^ n)).mpr
      ((summable_geometric_of_lt_one hq0 hq1).mul_left C)
  have hderivF : ∀ (k : ℕ+) (t : ℝ), t ∈ Set.Ioo (-r) r → HasDerivAt (F k) (F' k t) t := by
    intro k t _
    have hmul := (hasDerivAt_pow (2 * (k : ℕ)) t).const_mul
      (-(eulerZero (2 * (k : ℕ) - 1) : ℝ) *
        ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / (((2 * (k : ℕ) - 1).factorial : ℝ) * (2 * (k : ℝ)))))
    convert hmul using 1
    dsimp only [F']
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
    have hfac0 : ((2 * (k : ℕ) - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hk0, hfac0]
  have hboundF' : ∀ (k : ℕ+) (t : ℝ), t ∈ Set.Ioo (-r) r → ‖F' k t‖ ≤ u k := by
    intro k t ht
    have hk1 : 1 ≤ (k : ℕ) := k.pos
    have ht_abs : |t| < r := abs_lt.mpr ht
    dsimp only [F', u]
    rw [Real.norm_eq_abs, abs_tanh_euler_term k t]
    have hpow_le : (2 * |t| / π) ^ (2 * (k : ℕ) - 1) ≤ (2 * r / π) * q ^ ((k : ℕ) - 1) := by
      have h1 : (2 * |t| / π) ^ (2 * (k : ℕ) - 1) ≤ (2 * r / π) ^ (2 * (k : ℕ) - 1) := by gcongr
      have h2 : (2 * r / π) ^ (2 * (k : ℕ) - 1) = (2 * r / π) * q ^ ((k : ℕ) - 1) := by
        rw [show 2 * (k : ℕ) - 1 = 2 * ((k : ℕ) - 1) + 1 by omega, pow_succ', pow_mul]
      linarith
    have hzeta_nonneg : 0 ≤ (1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re :=
      le_trans zero_le_one (one_le_one_sub_inv_four_pow_mul_zeta hk1)
    have hz_le := one_sub_inv_four_pow_mul_zeta_le hk1
    calc
      (4 / π) * (2 * |t| / π) ^ (2 * (k : ℕ) - 1) *
          ((1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re)
        ≤ (4 / π) * ((2 * r / π) * q ^ ((k : ℕ) - 1)) * (π ^ 2 / 6) := by gcongr
      _ = C * q ^ ((k : ℕ) - 1) := by dsimp only [C]; ring
  have hF0_eq : ∀ k : ℕ+, F k 0 = 0 := by
    intro k
    have hk1 : 1 ≤ (k : ℕ) := k.pos
    dsimp only [F]
    rw [zero_pow (by omega : 2 * (k : ℕ) ≠ 0), mul_zero]
  have hF0 : Summable (fun k : ℕ+ ↦ F k 0) := by
    simp_rw [hF0_eq]
    exact summable_zero
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr_pos⟩
  have hx_mem : x ∈ Set.Ioo (-r) r := abs_lt.mp hxr
  have hdiff : ∀ t ∈ Set.Ioo (-r) r,
      HasDerivAt (fun z ↦ (∑' k : ℕ+, F k z) - Real.log (Real.cosh z)) 0 t := by
    intro t ht
    have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
      (convex_Ioo (-r) r).isPreconnected hderivF hboundF' h0_mem hF0 ht
    rw [(hasSum_tanh_eulerZero (lt_trans (abs_lt.mpr ht) hr_lt)).tsum_eq] at htsum_deriv
    have hlog_deriv : HasDerivAt (fun z ↦ Real.log (Real.cosh z)) (Real.tanh t) t := by
      have h1 := (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
      rwa [← Real.tanh_eq_sinh_div_cosh] at h1
    simpa [Pi.sub_def] using htsum_deriv.sub hlog_deriv
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-r) r).isPreconnected
    (fun t ht ↦ (hdiff t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hdiff t ht).deriv) hx_mem h0_mem
  have hzero_val : (∑' k : ℕ+, F k 0) - Real.log (Real.cosh 0) = 0 := by
    simp_rw [hF0_eq]
    rw [tsum_zero, Real.cosh_zero, Real.log_one, sub_self]
  have hval : (∑' k : ℕ+, F k x) = Real.log (Real.cosh x) := by linarith
  have hsum : HasSum (fun k : ℕ+ ↦ F k x) (∑' k : ℕ+, F k x) :=
    (summable_log_cosh_eulerZero hx).hasSum
  rwa [hval] at hsum

/-- Power series expansion of `log (cosh x)` in terms of even Riemann zeta values on
`|x| < π / 2`. -/
theorem hasSum_log_cosh_zeta {x : ℝ} (hx : |x| < π / 2) :
    HasSum
      (fun k : ℕ+ ↦
        (2 * x / π) ^ (2 * (k : ℕ)) * ((-1 : ℝ) ^ ((k : ℕ) - 1) / (k : ℝ)) *
          (1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re)
      (Real.log (Real.cosh x)) := by
  refine (hasSum_log_cosh_eulerZero hx).congr_fun fun k ↦ ?_
  simpa [neg_mul] using (log_cosh_euler_term_eq_zeta_term k x).symm

/-- Combined series identities for `log (cosh x)` on `|x| < π / 2`: the logarithmic product
series, the Euler-number power series, and the Riemann-zeta power series. -/
theorem theorem_2_7_log_cosh {x : ℝ} (hx : |x| < π / 2) :
    Real.log (Real.cosh x) =
        (∑' k : ℕ+, Real.log (1 + (2 * x / ((2 * (k : ℝ) - 1) * π)) ^ 2)) ∧
      Real.log (Real.cosh x) =
        -(∑' k : ℕ+,
          (eulerZero (2 * (k : ℕ) - 1) : ℝ) *
            ((2 : ℝ) ^ (2 * (k : ℕ) - 1) /
              (((2 * (k : ℕ) - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
            x ^ (2 * (k : ℕ))) ∧
      Real.log (Real.cosh x) =
        ∑' k : ℕ+,
          (2 * x / π) ^ (2 * (k : ℕ)) * ((-1 : ℝ) ^ ((k : ℕ) - 1) / (k : ℝ)) *
            (1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re := by
  refine ⟨theorem_2_7_log_cosh_product x, ?_, (hasSum_log_cosh_zeta hx).tsum_eq.symm⟩
  rw [← tsum_neg]
  exact (hasSum_log_cosh_eulerZero hx).tsum_eq.symm.trans (tsum_congr fun _ ↦ by ring)

/-! ### Partial sums, divergence outside the disk of convergence, and boundary behavior -/

private lemma Icc_one_succ (N : ℕ) : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma sum_Icc_one_eq_sum_range (g : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, g k = ∑ n ∈ Finset.range N, g (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]

/-- The `N`-th partial sum (`1 ≤ k ≤ N`) of the Euler-number power series for `log (cosh x)`. -/
noncomputable def logCoshEulerPartialSum (x : ℝ) (N : ℕ) : ℝ :=
  -∑ k ∈ Finset.Icc 1 N,
    (eulerZero (2 * k - 1) : ℝ) *
      ((2 : ℝ) ^ (2 * k - 1) / (((2 * k - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
      x ^ (2 * k)

/-- Explicit formula for `logCoshEulerPartialSum`. -/
theorem logCoshEulerPartialSum_def (x : ℝ) (N : ℕ) :
    logCoshEulerPartialSum x N =
      -∑ k ∈ Finset.Icc 1 N,
        (eulerZero (2 * k - 1) : ℝ) *
          ((2 : ℝ) ^ (2 * k - 1) / (((2 * k - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
          x ^ (2 * k) := by
  rw [logCoshEulerPartialSum]

/-- Base case `N = 0` for `logCoshEulerPartialSum`. -/
@[simp]
theorem logCoshEulerPartialSum_zero (x : ℝ) : logCoshEulerPartialSum x 0 = 0 := by
  simp [logCoshEulerPartialSum_def]

/-- Recurrence step for `logCoshEulerPartialSum`. -/
@[simp]
theorem logCoshEulerPartialSum_succ (x : ℝ) (N : ℕ) :
    logCoshEulerPartialSum x (N + 1) =
      logCoshEulerPartialSum x N -
        (eulerZero (2 * N + 1) : ℝ) *
          ((2 : ℝ) ^ (2 * N + 1) / (((2 * N + 1).factorial : ℝ) * (2 * ((N : ℝ) + 1)))) *
          x ^ (2 * (N + 1)) := by
  rw [logCoshEulerPartialSum_def, logCoshEulerPartialSum_def, Icc_one_succ,
    Finset.sum_insert (by simp), show 2 * (N + 1) - 1 = 2 * N + 1 by omega]
  push_cast; ring

/-- The `N`-th partial sum (`1 ≤ k ≤ N`) of the Euler-number power series for `tanh x`. -/
noncomputable def tanhEulerPartialSum (x : ℝ) (N : ℕ) : ℝ :=
  -∑ k ∈ Finset.Icc 1 N,
    (eulerZero (2 * k - 1) : ℝ) *
      ((2 : ℝ) ^ (2 * k - 1) / ((2 * k - 1).factorial : ℝ)) *
      x ^ (2 * k - 1)

/-- Explicit formula for `tanhEulerPartialSum`. -/
theorem tanhEulerPartialSum_def (x : ℝ) (N : ℕ) :
    tanhEulerPartialSum x N =
      -∑ k ∈ Finset.Icc 1 N,
        (eulerZero (2 * k - 1) : ℝ) *
          ((2 : ℝ) ^ (2 * k - 1) / ((2 * k - 1).factorial : ℝ)) *
          x ^ (2 * k - 1) := by
  rw [tanhEulerPartialSum]

/-- Base case `N = 0` for `tanhEulerPartialSum`. -/
@[simp]
theorem tanhEulerPartialSum_zero (x : ℝ) : tanhEulerPartialSum x 0 = 0 := by
  simp [tanhEulerPartialSum_def]

/-- Recurrence step for `tanhEulerPartialSum`. -/
@[simp]
theorem tanhEulerPartialSum_succ (x : ℝ) (N : ℕ) :
    tanhEulerPartialSum x (N + 1) =
      tanhEulerPartialSum x N -
        (eulerZero (2 * N + 1) : ℝ) *
          ((2 : ℝ) ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ)) *
          x ^ (2 * N + 1) := by
  rw [tanhEulerPartialSum_def, tanhEulerPartialSum_def, Icc_one_succ,
    Finset.sum_insert (by simp), show 2 * (N + 1) - 1 = 2 * N + 1 by omega]
  ring

private lemma tendsto_partialSum_of_summable_pnat (g : ℕ → ℝ)
    (hsum : Summable (fun k : ℕ+ ↦ g (k : ℕ))) :
    Tendsto (fun N : ℕ ↦ -∑ k ∈ Finset.Icc 1 N, g k) atTop (𝓝 (-∑' k : ℕ+, g (k : ℕ))) := by
  have hnat : Summable (fun n : ℕ ↦ g (n + 1)) :=
    ((Equiv.pnatEquivNat.symm.summable_iff (f := fun k : ℕ+ ↦ g (k : ℕ))).mpr hsum).congr
      fun _ ↦ rfl
  have htend := hnat.hasSum.tendsto_sum_nat.neg
  rw [← tsum_pnat_eq_tsum_succ (f := g)] at htend
  exact htend.congr fun N ↦ congrArg Neg.neg (sum_Icc_one_eq_sum_range g N).symm

/-- Classical partial-sum divergence of the Euler-number power series for `log (cosh x)` whenever
`π / 2 < |x|`. -/
theorem not_tendsto_logCoshEulerPartialSum_of_pi_div_two_lt {x : ℝ} (hx : π / 2 < |x|) :
    ¬ ∃ L : ℝ, Tendsto (logCoshEulerPartialSum x) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hdiff : Tendsto (fun N : ℕ ↦
      |logCoshEulerPartialSum x (N + 1) - logCoshEulerPartialSum x N|) atTop (𝓝 0) := by
    have h1 := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at h1
    simpa [abs_zero] using h1.abs
  set r : ℝ := (2 * |x| / π) ^ 2
  have hr1 : 1 < r := by
    have hratio : 1 < 2 * |x| / π := (one_lt_div Real.pi_pos).mpr (by linarith)
    dsimp only [r]; nlinarith
  set δ : ℝ := r - 1
  have hδ : 0 < δ := sub_pos.mpr hr1
  have hlb : ∀ N : ℕ, δ ≤ |logCoshEulerPartialSum x (N + 1) - logCoshEulerPartialSum x N| := by
    intro N
    set k : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
    have hk_val : (k : ℕ) = N + 1 := rfl
    have hstep : logCoshEulerPartialSum x (N + 1) - logCoshEulerPartialSum x N =
        -(eulerZero (2 * (k : ℕ) - 1) : ℝ) *
          ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / (((2 * (k : ℕ) - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
          x ^ (2 * (k : ℕ)) := by
      rw [logCoshEulerPartialSum_succ, hk_val, show 2 * (N + 1) - 1 = 2 * N + 1 by omega]
      push_cast; ring
    rw [hstep, abs_log_cosh_euler_term k x]
    have hbern : 1 + (k : ℝ) * δ ≤ r ^ (k : ℕ) := by
      have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (k : ℕ)
      simpa [δ] using h1
    have hdiv_ge : δ ≤ r ^ (k : ℕ) / (k : ℝ) :=
      (le_div_iff₀ (Nat.cast_pos.mpr k.pos)).mpr (by linarith)
    have hzeta_ge := one_le_one_sub_inv_four_pow_mul_zeta k.pos
    calc
      δ ≤ r ^ (k : ℕ) / (k : ℝ) * 1 := by linarith
      _ ≤ r ^ (k : ℕ) / (k : ℝ) *
            ((1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re) := by gcongr
  linarith [ge_of_tendsto hdiff (Eventually.of_forall hlb)]

/-- Concrete divergence counterexample at `x = π` for the Euler-number power series of
`log (cosh x)`: its partial sums diverge and its unconditional `tsum` does not equal
`log (cosh π)`. -/
theorem counterexample_theorem_2_7_log_cosh_pi :
    (¬ ∃ L : ℝ, Tendsto (logCoshEulerPartialSum π) atTop (𝓝 L)) ∧
      Real.log (Real.cosh π) ≠
        -(∑' k : ℕ+,
          (eulerZero (2 * (k : ℕ) - 1) : ℝ) *
            ((2 : ℝ) ^ (2 * (k : ℕ) - 1) /
              (((2 * (k : ℕ) - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
            π ^ (2 * (k : ℕ))) := by
  have hdiv : ¬ ∃ L : ℝ, Tendsto (logCoshEulerPartialSum π) atTop (𝓝 L) :=
    not_tendsto_logCoshEulerPartialSum_of_pi_div_two_lt
      (by rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])
  refine ⟨hdiv, ?_⟩
  have hnot_sum : ¬ Summable (fun k : ℕ+ ↦
      (eulerZero (2 * (k : ℕ) - 1) : ℝ) *
        ((2 : ℝ) ^ (2 * (k : ℕ) - 1) /
          (((2 * (k : ℕ) - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
        π ^ (2 * (k : ℕ))) := by
    intro hsum
    have ht := tendsto_partialSum_of_summable_pnat
      (fun k ↦ (eulerZero (2 * k - 1) : ℝ) *
        ((2 : ℝ) ^ (2 * k - 1) / (((2 * k - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
        π ^ (2 * k)) hsum
    exact hdiv ⟨_, ht.congr fun N ↦ (logCoshEulerPartialSum_def π N).symm⟩
  rw [tsum_eq_zero_of_not_summable hnot_sum, neg_zero]
  exact (Real.log_pos (Real.one_lt_cosh.mpr Real.pi_ne_zero)).ne'

/-- Classical partial-sum divergence of the Euler-number power series for `tanh x` whenever
`π / 2 ≤ |x|`. -/
theorem not_tendsto_tanhEulerPartialSum_of_pi_div_two_le {x : ℝ} (hx : π / 2 ≤ |x|) :
    ¬ ∃ L : ℝ, Tendsto (tanhEulerPartialSum x) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hdiff : Tendsto (fun N : ℕ ↦
      |tanhEulerPartialSum x (N + 1) - tanhEulerPartialSum x N|) atTop (𝓝 0) := by
    have h1 := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at h1
    simpa [abs_zero] using h1.abs
  have hratio : 1 ≤ 2 * |x| / π := (one_le_div Real.pi_pos).mpr (by linarith)
  have hlb : ∀ N : ℕ, 4 / π ≤ |tanhEulerPartialSum x (N + 1) - tanhEulerPartialSum x N| := by
    intro N
    set k : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
    have hk_val : (k : ℕ) = N + 1 := rfl
    have hstep : tanhEulerPartialSum x (N + 1) - tanhEulerPartialSum x N =
        -(eulerZero (2 * (k : ℕ) - 1) : ℝ) *
          ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / ((2 * (k : ℕ) - 1).factorial : ℝ)) *
          x ^ (2 * (k : ℕ) - 1) := by
      rw [tanhEulerPartialSum_succ, hk_val, show 2 * (N + 1) - 1 = 2 * N + 1 by omega]; ring
    rw [hstep, abs_tanh_euler_term k x]
    have hpow_ge : 1 ≤ (2 * |x| / π) ^ (2 * (k : ℕ) - 1) := one_le_pow₀ hratio
    have hzeta_ge := one_le_one_sub_inv_four_pow_mul_zeta k.pos
    calc
      4 / π = (4 / π) * 1 * 1 := by ring
      _ ≤ (4 / π) * (2 * |x| / π) ^ (2 * (k : ℕ) - 1) *
            ((1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re) := by gcongr
  have hpos : (0 : ℝ) < 4 / π := by positivity
  linarith [ge_of_tendsto hdiff (Eventually.of_forall hlb)]

/-- Concrete divergence counterexample at `x = π / 2` for the Euler-number power series of
`tanh x`: its partial sums diverge and its unconditional `tsum` does not equal `tanh (π / 2)`. -/
theorem counterexample_theorem_2_7_tanh_pi_div_two :
    (¬ ∃ L : ℝ, Tendsto (tanhEulerPartialSum (π / 2)) atTop (𝓝 L)) ∧
      Real.tanh (π / 2) ≠
        -(∑' k : ℕ+,
          (eulerZero (2 * (k : ℕ) - 1) : ℝ) *
            ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / ((2 * (k : ℕ) - 1).factorial : ℝ)) *
            (π / 2) ^ (2 * (k : ℕ) - 1)) := by
  have hdiv : ¬ ∃ L : ℝ, Tendsto (tanhEulerPartialSum (π / 2)) atTop (𝓝 L) :=
    not_tendsto_tanhEulerPartialSum_of_pi_div_two_le
      (by rw [abs_of_pos (by positivity : (0 : ℝ) < π / 2)])
  refine ⟨hdiv, ?_⟩
  have hnot_sum : ¬ Summable (fun k : ℕ+ ↦
      (eulerZero (2 * (k : ℕ) - 1) : ℝ) *
        ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / ((2 * (k : ℕ) - 1).factorial : ℝ)) *
        (π / 2) ^ (2 * (k : ℕ) - 1)) := by
    intro hsum
    have ht := tendsto_partialSum_of_summable_pnat
      (fun k ↦ (eulerZero (2 * k - 1) : ℝ) *
        ((2 : ℝ) ^ (2 * k - 1) / ((2 * k - 1).factorial : ℝ)) *
        (π / 2) ^ (2 * k - 1)) hsum
    exact hdiv ⟨_, ht.congr fun N ↦ (tanhEulerPartialSum_def (π / 2) N).symm⟩
  rw [tsum_eq_zero_of_not_summable hnot_sum, neg_zero, Real.tanh_eq_sinh_div_cosh]
  exact (div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)).ne'

/-- At the boundary `|x| = π / 2`, the Euler-number power series for `log (cosh x)` is not
unconditionally summable. -/
theorem not_summable_log_cosh_eulerZero_boundary {x : ℝ} (hx : |x| = π / 2) :
    ¬ Summable
      (fun k : ℕ+ ↦
        -(eulerZero (2 * (k : ℕ) - 1) : ℝ) *
          ((2 : ℝ) ^ (2 * (k : ℕ) - 1) /
            (((2 * (k : ℕ) - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
          x ^ (2 * (k : ℕ))) := by
  intro hsum
  have hnorm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
    have hnat := Equiv.pnatEquivNat.symm.summable_iff.mpr hsum.norm
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hnat
    set k : ℕ+ := Equiv.pnatEquivNat.symm n
    have hk_val : (k : ℕ) = n + 1 := rfl
    change (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖_‖
    rw [Real.norm_eq_abs, abs_log_cosh_euler_term k x]
    have h2x : 2 * |x| / π = 1 := by rw [hx]; field_simp [Real.pi_ne_zero]
    rw [h2x, one_pow, one_pow, hk_val, Nat.cast_add, Nat.cast_one]
    have hzeta_ge := one_le_one_sub_inv_four_pow_mul_zeta (Nat.succ_pos n)
    calc
      (1 : ℝ) / ((n : ℝ) + 1) = (1 / ((n : ℝ) + 1)) * 1 := (mul_one _).symm
      _ ≤ (1 / ((n : ℝ) + 1)) *
            ((1 - 1 / (4 : ℝ) ^ (n + 1)) * (riemannZeta (2 * (n + 1 : ℕ))).re) := by gcongr
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hnorm))

/-- At the boundary `|x| = π / 2`, the partial sums of the Euler-number power series for
`log (cosh x)` converge conditionally to `log (cosh x)`. -/
theorem tendsto_logCoshEulerPartialSum_boundary {x : ℝ} (hx : |x| = π / 2) :
    Tendsto (logCoshEulerPartialSum x) atTop (𝓝 (Real.log (Real.cosh x))) := by
  have hsq : (2 * x / π) ^ 2 = 1 := by
    have hxsq : x ^ 2 = (π / 2) ^ 2 := by rw [← sq_abs, hx]
    rw [div_pow, mul_pow, hxsq]; field_simp [Real.pi_ne_zero]
  have hcosh : Real.cosh x = Real.cosh (π / 2) := by rw [← Real.cosh_abs, hx]
  set f : ℕ → ℕ → ℝ := fun n j ↦
    ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) * (1 / (2 * (j : ℝ) + 3) ^ (2 * (n + 1)))
  have hsum_odd3 : Summable (fun j : ℕ ↦ (1 : ℝ) / (2 * (j : ℝ) + 3) ^ 2) := by
    refine ((summable_nat_add_iff 1).mpr Real.hasSum_inv_odd_sq.summable).congr fun j ↦ ?_
    rw [one_div]; congr 1; push_cast; ring
  have hsum_prod : Summable (Function.uncurry f) := by
    have hgeom : Summable (fun n : ℕ ↦ (1 / 9 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    have hdom : Summable (fun p : ℕ × ℕ ↦ (1 / 9 : ℝ) ^ p.1 * (1 / (2 * (p.2 : ℝ) + 3) ^ 2)) :=
      Summable.mul_of_nonneg hgeom hsum_odd3 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm_bounded hdom fun p ↦ ?_
    dsimp only [Function.uncurry, f]
    rw [Real.norm_eq_abs]
    simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (p.1 : ℝ) + 1),
      abs_of_pos (by positivity : (0 : ℝ) < (2 * (p.2 : ℝ) + 3) ^ (2 * (p.1 + 1)))]
    have hinv1 : (1 : ℝ) / ((p.1 : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) p.1])
    have hpow_ge : (9 : ℝ) ^ p.1 * (2 * (p.2 : ℝ) + 3) ^ 2 ≤
        (2 * (p.2 : ℝ) + 3) ^ (2 * (p.1 + 1)) := by
      have h9 : (9 : ℝ) ≤ (2 * (p.2 : ℝ) + 3) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) p.2]
      have h9p : (9 : ℝ) ^ p.1 ≤ ((2 * (p.2 : ℝ) + 3) ^ 2) ^ p.1 :=
        pow_le_pow_left₀ (by norm_num) h9 p.1
      rw [show 2 * (p.1 + 1) = 2 * p.1 + 2 by omega, pow_add, pow_mul]
      gcongr
    have hrec_le : 1 / (2 * (p.2 : ℝ) + 3) ^ (2 * (p.1 + 1)) ≤
        (1 / 9 : ℝ) ^ p.1 * (1 / (2 * (p.2 : ℝ) + 3) ^ 2) := by
      rw [one_div_pow, one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) hpow_ge
    calc
      1 / ((p.1 : ℝ) + 1) * (1 / (2 * (p.2 : ℝ) + 3) ^ (2 * (p.1 + 1)))
        ≤ 1 * ((1 / 9 : ℝ) ^ p.1 * (1 / (2 * (p.2 : ℝ) + 3) ^ 2)) := by gcongr
      _ = (1 / 9 : ℝ) ^ p.1 * (1 / (2 * (p.2 : ℝ) + 3) ^ 2) := one_mul _
  have hsum_left : Summable (fun n : ℕ ↦ ∑' j : ℕ, f n j) := hsum_prod.prod
  have hcomm : (∑' n : ℕ, ∑' j : ℕ, f n j) = ∑' j : ℕ, ∑' n : ℕ, f n j :=
    hsum_prod.tsum_comm.symm
  have hinner : ∀ j : ℕ, (∑' n : ℕ, f n j) = Real.log (1 + 1 / (2 * (j : ℝ) + 3) ^ 2) := by
    intro j
    set u : ℝ := 1 / (2 * (j : ℝ) + 3) ^ 2
    have hu_lt : |-u| < 1 := by
      rw [abs_neg, abs_of_pos (by positivity : 0 < u)]
      dsimp only [u]
      exact (div_lt_one (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    have hmerc := (Real.hasSum_pow_div_log_of_abs_lt_one hu_lt).neg
    rw [sub_neg_eq_add, neg_neg] at hmerc
    refine (hmerc.congr_fun fun n ↦ ?_).tsum_eq
    dsimp only [f, u]
    rw [neg_pow (1 / (2 * (j : ℝ) + 3) ^ 2), pow_succ (-1 : ℝ), div_pow, one_pow, ← pow_mul]
    ring
  have hsplit_partial : ∀ N : ℕ,
      logCoshEulerPartialSum x N =
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1)) +
          ∑ n ∈ Finset.range N, ∑' j : ℕ, f n j := by
    intro N
    rw [logCoshEulerPartialSum_def, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    set k : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    have hk_val : (k : ℕ) = n + 1 := rfl
    have hterm := log_cosh_euler_term_eq_zeta_term k x
    have hpow1 : (2 * x / π) ^ (2 * (k : ℕ)) = 1 := by rw [pow_mul, hsq, one_pow]
    have hzeta_split :
        (1 - 1 / (4 : ℝ) ^ (k : ℕ)) * (riemannZeta (2 * (k : ℕ))).re =
          1 + ∑' j : ℕ, (1 : ℝ) / (2 * (j : ℝ) + 3) ^ (2 * (n + 1)) := by
      rw [one_sub_inv_four_pow_mul_zeta_eq_tsum k.pos]
      have hodd_sum : Summable (fun j : ℕ ↦ (1 : ℝ) / (2 * (j : ℝ) + 1) ^ (2 * (k : ℕ))) := by
        simpa [one_div] using (Real.hasSum_inv_odd_pow (k : ℕ) k.pos).summable
      rw [hodd_sum.tsum_eq_zero_add]
      simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, div_one]
      congr 1
      refine tsum_congr fun j ↦ ?_
      rw [hk_val]; congr 2; push_cast; ring
    have hpull : (∑' j : ℕ, f n j) =
        ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) *
          ∑' j : ℕ, (1 : ℝ) / (2 * (j : ℝ) + 3) ^ (2 * (n + 1)) := by
      dsimp only [f]; exact tsum_mul_left
    have hlhs : -((eulerZero (2 * (n + 1) - 1) : ℝ) *
          ((2 : ℝ) ^ (2 * (n + 1) - 1) /
            (((2 * (n + 1) - 1).factorial : ℝ) * (2 * ((n + 1 : ℕ) : ℝ)))) *
          x ^ (2 * (n + 1))) =
        -((eulerZero (2 * (k : ℕ) - 1) : ℝ) *
          ((2 : ℝ) ^ (2 * (k : ℕ) - 1) / (((2 * (k : ℕ) - 1).factorial : ℝ) * (2 * (k : ℝ)))) *
          x ^ (2 * (k : ℕ))) := rfl
    rw [hlhs, hterm, hpow1, one_mul, mul_assoc, hzeta_split, hpull, hk_val]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hlim_rhs : Real.log 2 + ∑' n : ℕ, ∑' j : ℕ, f n j = Real.log (Real.cosh x) := by
    rw [hcomm, hcosh]
    simp_rw [hinner]
    have hprod := hasSum_log_cosh_product_nat (π / 2)
    rw [← hprod.tsum_eq, hprod.summable.tsum_eq_zero_add]
    have h0 : 1 + (2 * (π / 2) / ((2 * ((0 : ℕ) : ℝ) + 1) * π)) ^ 2 = 2 := by
      field_simp [Real.pi_ne_zero]; norm_num
    rw [h0]
    congr 1
    refine tsum_congr fun j ↦ ?_
    congr 2
    have hden : 2 * (π / 2) / ((2 * ((j + 1 : ℕ) : ℝ) + 1) * π) = 1 / (2 * (j : ℝ) + 3) := by
      have hpos : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
      push_cast; field_simp [Real.pi_ne_zero, hpos]; ring
    rw [hden, div_pow, one_pow]
  have htend_tot :=
    PaperLib.DirichletEta.tendsto_sum_alternating_harmonic.add hsum_left.hasSum.tendsto_sum_nat
  rw [hlim_rhs] at htend_tot
  exact htend_tot.congr fun N ↦ (hsplit_partial N).symm

end Papers.arxiv_2407_19885
