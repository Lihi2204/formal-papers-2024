module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Simple error bounds for an
   asymptotic expansion of the partition function", arXiv:2402.07115,
   https://arxiv.org/abs/2402.07115, DOI: https://doi.org/10.1007/s11139-024-00958-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import Papers.arxiv_2402_07115.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2402_07115.CoefficientAsymptotics
import Papers.arxiv_2402_07115.GeneratingFunction
import Papers.arxiv_2402_07115.RademacherBound

/-!
# Errata Counterexamples and Domain Sharpness for Partition Asymptotics

This module formalizes concrete counterexamples and domain-sharpness witnesses documenting two
statement discrepancies in `main.tex` (`arXiv:2402.07115`):

1. **Real-branch domain of $W_{-1}$ in the threshold $\nu_N(C)$**
   (`main.tex`, lines 108--109, 116--126, 283--295):
   The definition of $\nu_N(C)$ applies the real branch $W_{-1}$ at `nuArg N C`, which leaves
   the real domain $[-e^{-1}, 0)$ whenever $C$ is sufficiently large — already at $(N = 1, C = 1)$
   for the odd-index threshold and $(N = 2, C = 5)$ for the even-index threshold, and for every
   $N \ge 1$ at large $C > 0$. Using the domain-extended threshold `nuExtended`, the
   exponential-decay conclusion at $(N = 0, C = 1)$ holds for every $n \ge 1$ without requiring
   any real solution to $w e^w = \mathrm{nuArg}\ 1\ 1$.
2. **Partition generating-function lower summation index** (`main.tex`, line 38):
   The introductory identity omits the $n = 0$ constant term $p(0) = 1$, giving $1 \neq 0$ when
   evaluated at $z = 0$ and differing from the formal power series `Nat.Partition.partitionSeries`
   in its constant coefficient.

## Main declarations

* `Papers.arxiv_2402_07115.nuArg_one_one_lt_neg_exp_neg_one`,
  `Papers.arxiv_2402_07115.not_exists_mul_exp_eq_nuArg_one_one`:
  real-domain failure of `nuArg 1 1` (odd-index case $2 \cdot 0 + 1 = 1$, $C = 1$).
* `Papers.arxiv_2402_07115.nuArg_two_five_lt_neg_exp_neg_one`,
  `Papers.arxiv_2402_07115.not_exists_mul_exp_eq_nuArg_two_five`:
  real-domain failure of `nuArg 2 5` (even-index case $2 \cdot 1 = 2$, $C = 5$).
* `Papers.arxiv_2402_07115.exists_pos_C_nuArg_lt_neg_exp_neg_one`:
  for every $N \ge 1$, sufficiently large $C > 0$ forces `nuArg N C < -Real.exp (-1)`.
* `Papers.arxiv_2402_07115.nuExtended_one_one_eq_one`,
  `Papers.arxiv_2402_07115.remainderR_one_bounds_of_nuExtended_le`,
  `Papers.arxiv_2402_07115.remainderR_one_domain_sharpness`:
  domain-sharpness check showing `nuExtended 1 1 = 1` and the error bounds for $R_1(n)$ at $C = 1$
  hold for all $n \ge 1$ independently of any real solution $W_{-1}(\mathrm{nuArg}\ 1\ 1)$.
* `Papers.arxiv_2402_07115.generatingFunction_line38_ne_at_zero`,
  `Papers.arxiv_2402_07115.constantCoeff_partitionSeries_ne_zero`,
  `Papers.arxiv_2402_07115.partitionSeries_ne_posIndexSeries`:
  evaluation counterexample at $z = 0$ and formal constant-coefficient witness for the omitted
  $n = 0$ term in the partition generating function.

## Source correspondence

* `main.tex` (`arXiv:2402.07115`):
  - Line 38 (generating function starting at $n = 1$):
    `Papers.arxiv_2402_07115.generatingFunction_line38_ne_at_zero`,
    `Papers.arxiv_2402_07115.constantCoeff_partitionSeries_ne_zero`,
    `Papers.arxiv_2402_07115.partitionSeries_ne_posIndexSeries`.
  - Lines 108--109, `\label{thm3}` (lines 116--126), lines 283--295:
    `Papers.arxiv_2402_07115.nuArg_one_one_lt_neg_exp_neg_one`,
    `Papers.arxiv_2402_07115.not_exists_mul_exp_eq_nuArg_one_one`,
    `Papers.arxiv_2402_07115.nuArg_two_five_lt_neg_exp_neg_one`,
    `Papers.arxiv_2402_07115.not_exists_mul_exp_eq_nuArg_two_five`,
    `Papers.arxiv_2402_07115.exists_pos_C_nuArg_lt_neg_exp_neg_one`,
    `Papers.arxiv_2402_07115.nuExtended_one_one_eq_one`,
    `Papers.arxiv_2402_07115.remainderR_one_bounds_of_nuExtended_le`,
    `Papers.arxiv_2402_07115.remainderR_one_domain_sharpness`.

## Formalization Notes

* Statement discrepancy at lines 108--109, 116--126, and 283--295: the real
  Lambert branch $W_{-1}$ is defined on $[-e^{-1}, 0)$, whereas `nuArg N C < -Real.exp (-1)` for
  large $C > 0$ (including $(N = 1, C = 1)$ and $(N = 2, C = 5)$).
* Statement discrepancy at line 38: $\prod_{m=1}^\infty (1 - z^m)^{-1}$ has constant term
  $p(0) = 1$, whereas $\sum_{n=1}^\infty p(n) z^n$ omits the $n = 0$ term.
-/

public section

namespace Papers.arxiv_2402_07115

/-! ### Real-branch domain failure of `nuArg N C` -/

/-- The argument `nuArg 1 1` lies strictly below $-e^{-1}$, the lower endpoint of the real domain
of $W_{-1}$. -/
theorem nuArg_one_one_lt_neg_exp_neg_one : nuArg 1 1 < -Real.exp (-1) := by
  have hiff := nuArg_ge_neg_exp_neg_one_iff (N := 1) le_rfl (by norm_num : (0 : ℝ) < 1)
  rw [← not_le, hiff]
  push Not
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hsq2 : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpe : (8.539 : ℝ) < Real.pi * Real.exp 1 := by nlinarith
  have hden_pos : 0 < Real.pi * Real.exp 1 := mul_pos Real.pi_pos (Real.exp_pos 1)
  simp only [Nat.cast_one, mul_one, one_mul, pow_one]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, div_lt_iff₀ hden_pos]
  nlinarith

/-- There is no real solution $w$ to $w e^w = \mathrm{nuArg}\ 1\ 1$. -/
theorem not_exists_mul_exp_eq_nuArg_one_one : ¬ ∃ w : ℝ, w * Real.exp w = nuArg 1 1 :=
  not_exists_mul_exp_eq_of_lt_neg_exp_neg_one nuArg_one_one_lt_neg_exp_neg_one

/-- The argument `nuArg 2 5` lies strictly below $-e^{-1}$, the lower endpoint of the real domain
of $W_{-1}$. -/
theorem nuArg_two_five_lt_neg_exp_neg_one : nuArg 2 5 < -Real.exp (-1) := by
  have hiff := nuArg_ge_neg_exp_neg_one_iff (N := 2) (by decide) (by norm_num : (0 : ℝ) < 5)
  rw [← not_le, hiff]
  push Not
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hsq3 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpe : (8.5 : ℝ) < Real.pi * Real.exp 1 := by nlinarith
  have hpe2 : (72.25 : ℝ) < (Real.pi * Real.exp 1) ^ 2 := by nlinarith
  have hden_pos : 0 < (Real.pi * Real.exp 1) ^ 2 := by positivity
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num,
    show (12 * (2 : ℝ) / (Real.pi * Real.exp 1)) ^ 2 = 576 / (Real.pi * Real.exp 1) ^ 2 by ring,
    div_lt_iff₀ hden_pos]
  nlinarith

/-- There is no real solution $w$ to $w e^w = \mathrm{nuArg}\ 2\ 5$. -/
theorem not_exists_mul_exp_eq_nuArg_two_five : ¬ ∃ w : ℝ, w * Real.exp w = nuArg 2 5 :=
  not_exists_mul_exp_eq_of_lt_neg_exp_neg_one nuArg_two_five_lt_neg_exp_neg_one

/-- For every $N \ge 1$, there exists $C > 0$ such that `nuArg N C < -Real.exp (-1)` and no real
$w$ satisfies $w e^w = \mathrm{nuArg}\ N\ C$. -/
theorem exists_pos_C_nuArg_lt_neg_exp_neg_one (N : ℕ) (hN : 1 ≤ N) :
    ∃ C > 0, nuArg N C < -Real.exp (-1) ∧ ¬ ∃ w : ℝ, w * Real.exp w = nuArg N C := by
  set C : ℝ := (12 * (N : ℝ) / (Real.pi * Real.exp 1)) ^ N + 1
  have hC : 0 < C := by positivity
  have hsqrt : 1 ≤ Real.sqrt ((N : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hlt_bound :
      (12 * (N : ℝ) / (Real.pi * Real.exp 1)) ^ N < C * Real.sqrt ((N : ℝ) + 1) := by
    have hlt_C : (12 * (N : ℝ) / (Real.pi * Real.exp 1)) ^ N < C := by dsimp [C]; linarith
    exact hlt_C.trans_le (le_mul_of_one_le_right hC.le hsqrt)
  have hlt : nuArg N C < -Real.exp (-1) := by
    rw [← not_le, nuArg_ge_neg_exp_neg_one_iff hN hC]
    exact hlt_bound.not_ge
  exact ⟨C, hC, hlt, not_exists_mul_exp_eq_of_lt_neg_exp_neg_one hlt⟩

/-! ### Domain-sharpness check at `(N = 0, C = 1)` -/

/-- Since `nuArg 1 1 < -Real.exp (-1)`, the domain-extended threshold satisfies
`nuExtended 1 1 = 1`. -/
theorem nuExtended_one_one_eq_one : nuExtended 1 1 = 1 :=
  nuExtended_of_lt nuArg_one_one_lt_neg_exp_neg_one

private lemma tail_one_bounds {n : ℕ} (hn : 1 ≤ n) :
    coeffC 1 / Real.sqrt (n : ℝ) <
        ∑' k : ℕ, coeffC (1 + k) / (n : ℝ) ^ (((1 + k : ℕ) : ℝ) / 2) ∧
      ∑' k : ℕ, coeffC (1 + k) / (n : ℝ) ^ (((1 + k : ℕ) : ℝ) / 2) < 0 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set a : ℕ → ℝ := fun k ↦ |coeffC (1 + k)| / (n : ℝ) ^ (((1 + k : ℕ) : ℝ) / 2)
  have ha_strict : StrictAnti a := by
    refine strictAnti_nat_of_succ_lt fun k ↦ ?_
    dsimp [a]
    have hnum : |coeffC (1 + (k + 1))| < |coeffC (1 + k)| :=
      strictAnti_abs_coeffC (Nat.lt_succ_self (1 + k))
    have hden_pos : 0 < (n : ℝ) ^ (((1 + k : ℕ) : ℝ) / 2) := by positivity
    have hden_le :
        (n : ℝ) ^ (((1 + k : ℕ) : ℝ) / 2) ≤ (n : ℝ) ^ (((1 + (k + 1) : ℕ) : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      push_cast
      linarith
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_le).trans_lt
      (div_lt_div_of_pos_right hnum hden_pos)
  have hterm :
      (fun k : ℕ ↦ coeffC (1 + k) / (n : ℝ) ^ (((1 + k : ℕ) : ℝ) / 2)) =
        fun k : ℕ ↦ -((-1 : ℝ) ^ k * a k) := by
    ext k
    dsimp [a]
    have habs : |coeffC (1 + k)| = (-1 : ℝ) ^ (1 + k) * coeffC (1 + k) :=
      abs_coeffC_eq (1 + k)
    have hsign : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (1 + k)) = -1 := by
      rw [← pow_add, show k + (1 + k) = 2 * k + 1 by omega, pow_add, pow_mul]
      norm_num
    calc
      coeffC (1 + k) / (n : ℝ) ^ (((1 + k : ℕ) : ℝ) / 2)
        = -(-1 * coeffC (1 + k)) / (n : ℝ) ^ (((1 + k : ℕ) : ℝ) / 2) := by ring
      _ = -((-1 : ℝ) ^ k * ((-1 : ℝ) ^ (1 + k) * coeffC (1 + k))) /
            (n : ℝ) ^ (((1 + k : ℕ) : ℝ) / 2) := by
            rw [← mul_assoc, hsign]
      _ = -((-1 : ℝ) ^ k * (|coeffC (1 + k)| / (n : ℝ) ^ (((1 + k : ℕ) : ℝ) / 2))) := by
            rw [← habs]; ring
  have hsum_tail :
      Summable fun k : ℕ ↦ coeffC (1 + k) / (n : ℝ) ^ (((1 + k : ℕ) : ℝ) / 2) :=
    (summable_coeffC_div_rpow hn).comp_injective (add_right_injective 1)
  have hsum_alt : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * a k := by
    have h := hsum_tail.neg
    refine h.congr fun k ↦ ?_
    rw [congrFun hterm k]
    ring
  have hlim := hsum_alt.tendsto_sum_tsum_nat
  have hlo : ∑ i ∈ Finset.range 2, (-1 : ℝ) ^ i * a i ≤ ∑' i : ℕ, (-1 : ℝ) ^ i * a i :=
    ha_strict.antitone.alternating_series_le_tendsto hlim 1
  have hhi : ∑' i : ℕ, (-1 : ℝ) ^ i * a i ≤ ∑ i ∈ Finset.range 3, (-1 : ℝ) ^ i * a i :=
    ha_strict.antitone.tendsto_le_alternating_series hlim 1
  have hs2 : ∑ i ∈ Finset.range 2, (-1 : ℝ) ^ i * a i = a 0 - a 1 := by
    simp [Finset.sum_range_succ]; ring
  have hs3 : ∑ i ∈ Finset.range 3, (-1 : ℝ) ^ i * a i = a 0 - (a 1 - a 2) := by
    simp [Finset.sum_range_succ]; ring
  have hpos : 0 < ∑' i : ℕ, (-1 : ℝ) ^ i * a i := by
    have ha10 : a 1 < a 0 := ha_strict (by decide)
    linarith
  have hlt_a0 : ∑' i : ℕ, (-1 : ℝ) ^ i * a i < a 0 := by
    have ha21 : a 2 < a 1 := ha_strict (by decide)
    linarith
  have htsum_neg :
      ∑' k : ℕ, coeffC (1 + k) / (n : ℝ) ^ (((1 + k : ℕ) : ℝ) / 2) =
        -∑' k : ℕ, (-1 : ℝ) ^ k * a k := by
    rw [hterm, tsum_neg]
  have ha0_eq : -a 0 = coeffC 1 / Real.sqrt (n : ℝ) := by
    dsimp [a]
    have hc1 : |coeffC 1| = -coeffC 1 := abs_coeffC_two_mul_add_one 0
    have hsqrt : (n : ℝ) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt (n : ℝ) := by
      simp [Real.sqrt_eq_rpow]
    rw [hc1, hsqrt]
    ring
  rw [htsum_neg]
  exact ⟨by linarith, by linarith⟩

/-- For every `n ≥ nuExtended 1 1` (equivalently `n ≥ 1`), the odd-index remainder bound at
$N = 0$ and $C = 1$ holds unconditionally without requiring a real solution to
$w e^w = \mathrm{nuArg}\ 1\ 1$. -/
theorem remainderR_one_bounds_of_nuExtended_le {n : ℕ} (hn : nuExtended 1 1 ≤ n) :
    -(1 + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
        Real.sqrt (1 - 1 / 5)) *
      (Real.sqrt 2 / Real.sqrt (24 * (n : ℝ))) < remainderR 1 n ∧
    remainderR 1 n < 1 * (Real.sqrt 2 / Real.sqrt (24 * (n : ℝ))) := by
  have hn1 : 1 ≤ n := (one_le_nuExtended (N := 1) le_rfl (by norm_num)).trans hn
  have hR1 := remainderR_eq_remainderRHat_add_tsum (N := 1) hn1 (summable_coeffC_div_rpow hn1)
  have htail := tail_one_bounds hn1
  have hRHat_eq :
      remainderRHat n =
        (Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) /
          Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) - rademacherLead n := by
    rw [remainderRHat_def, tsum_coeffC_div_rpow_eq hn1, rademacherLead_def, mu_def]
  have hRHat_abs :
      |remainderRHat n| ≤ Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) := by
    rw [hRHat_eq]
    exact abs_leading_sub_rademacherLead_le hn1
  have hexp :
      Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) ≤
        1 * (Real.sqrt 2 / Real.sqrt (24 * (n : ℝ))) := by
    have h := exp_neg_le_of_nuExtended_le (N := 1) (C := 1) le_rfl (by norm_num) hn1 hn
    simpa [one_add_one_eq_two, pow_one] using h
  have hRHat_le : remainderRHat n ≤ 1 * (Real.sqrt 2 / Real.sqrt (24 * (n : ℝ))) :=
    (le_abs_self _).trans (hRHat_abs.trans hexp)
  have hneg_RHat : -(1 * (Real.sqrt 2 / Real.sqrt (24 * (n : ℝ)))) ≤ remainderRHat n :=
    (neg_le_of_abs_le hRHat_abs).trans' (neg_le_neg hexp)
  have hc1 := neg_le_coeffC_two_mul_add_one 0
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have hc1_div :
      -(6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
          Real.sqrt (1 - 1 / 5) * (Real.sqrt 2 / Real.sqrt (24 * (n : ℝ))) ≤
        coeffC 1 / Real.sqrt (n : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hc1 hsqrt_pos.le
    refine hdiv.trans_eq' ?_
    have hmul : Real.sqrt 24 * Real.sqrt (n : ℝ) = Real.sqrt (24 * (n : ℝ)) :=
      (Real.sqrt_mul (by norm_num) _).symm
    have hs24 : Real.sqrt 24 ≠ 0 := by positivity
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := hsqrt_pos.ne'
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_one]
    rw [← hmul]
    field_simp [hs24, hsn]
  constructor
  · linarith
  · linarith

/-- Combined domain-sharpness witness at $(N = 0, C = 1)$: `nuExtended 1 1 = 1`, no real $w$
solves $w e^w = \mathrm{nuArg}\ 1\ 1$, and the remainder inequalities for $R_1(n)$ hold for every
$n \ge \mathrm{nuExtended}\ 1\ 1$. -/
theorem remainderR_one_domain_sharpness :
    nuExtended 1 1 = 1 ∧
      ¬ (∃ w : ℝ, w * Real.exp w = nuArg 1 1) ∧
      ∀ n : ℕ, nuExtended 1 1 ≤ n →
        -(1 + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
            Real.sqrt (1 - 1 / 5)) *
          (Real.sqrt 2 / Real.sqrt (24 * (n : ℝ))) < remainderR 1 n ∧
        remainderR 1 n < 1 * (Real.sqrt 2 / Real.sqrt (24 * (n : ℝ))) :=
  ⟨nuExtended_one_one_eq_one, not_exists_mul_exp_eq_nuArg_one_one,
    fun _ hn ↦ remainderR_one_bounds_of_nuExtended_le hn⟩

/-! ### Introductory generating-function index discrepancy -/

/-- Evaluating the generating function identity written with lower summation index $n = 1$ at
$z = 0$ yields $1 \neq 0$, witnessing the omitted constant term $p(0) = 1$. -/
theorem generatingFunction_line38_ne_at_zero :
    (∏' m : ℕ+, (1 - (0 : ℝ) ^ (m : ℕ))⁻¹) ≠
      ∑' n : ℕ+, (Fintype.card (Nat.Partition (n : ℕ)) : ℝ) * (0 : ℝ) ^ (n : ℕ) := by
  have hlhs : (∏' m : ℕ+, (1 - (0 : ℝ) ^ (m : ℕ))⁻¹) = 1 := by
    have hfun : (fun m : ℕ+ ↦ (1 - (0 : ℝ) ^ (m : ℕ))⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext m
      rw [zero_pow m.pos.ne']
      norm_num
    rw [hfun, tprod_one]
  have hrhs :
      ∑' n : ℕ+, (Fintype.card (Nat.Partition (n : ℕ)) : ℝ) * (0 : ℝ) ^ (n : ℕ) = 0 := by
    have hfun :
        (fun n : ℕ+ ↦ (Fintype.card (Nat.Partition (n : ℕ)) : ℝ) * (0 : ℝ) ^ (n : ℕ)) =
          fun _ ↦ (0 : ℝ) := by
      ext n
      rw [zero_pow n.pos.ne', mul_zero]
    rw [hfun, tsum_zero]
  rw [hlhs, hrhs]
  exact one_ne_zero

/-- The constant coefficient of the partition generating series `Nat.Partition.partitionSeries ℝ`
is nonzero (equal to `p(0) = 1`). -/
theorem constantCoeff_partitionSeries_ne_zero :
    PowerSeries.constantCoeff (Nat.Partition.partitionSeries ℝ) ≠ 0 := by
  rw [Nat.Partition.constantCoeff_partitionSeries]
  exact one_ne_zero

/-- As a formal power series, `Nat.Partition.partitionSeries ℝ` differs from the series with
constant coefficient $0$ and $n$-th coefficient $p(n)$ for $n \ge 1$. -/
theorem partitionSeries_ne_posIndexSeries :
    Nat.Partition.partitionSeries ℝ ≠
      PowerSeries.mk fun n : ℕ ↦
        if n = 0 then (0 : ℝ) else (Fintype.card (Nat.Partition n) : ℝ) := by
  intro heq
  have h0 := congrArg PowerSeries.constantCoeff heq
  conv_rhs at h0 => rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
  simp only [↓reduceIte] at h0
  exact constantCoeff_partitionSeries_ne_zero h0

end Papers.arxiv_2402_07115
