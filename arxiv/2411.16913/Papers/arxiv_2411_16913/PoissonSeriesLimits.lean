module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Finkelshtein, Anatoliy Malyarenko,
   Yuliya Mishura, Kostiantyn Ralchenko, "Entropies of the Poisson distribution as functions of
   intensity: "normal" and "anomalous" behavior", arXiv:2411.16913,
   https://arxiv.org/abs/2411.16913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Poisson Series Limits, Saddle-Point Profile Taylor Bounds, and Gaussian Riemann Sums

This module provides analytic series-limit, Taylor-estimate, and lattice-sum comparison helpers
used in the formalization of `arXiv:2411.16913v1` (*Entropies of the Poisson distribution as
functions of intensity: "normal" and "anomalous" behavior*), proved under standard Lean axioms:

1. **Logarithmic Poisson series divergence**: summability and divergence to `+∞` as `λ → ∞` of
   `exp (-λ) * ∑' i : ℕ, λ ^ (i + 1) / (i + 1)! * log (i + 2)` (and its `0`-indexed variants).
2. **Factorial-power ratio limit**: summability of `(i!) ^ (-α)` and `i / (i!) ^ α` for `α > 0`,
   and the right-hand limit `lim_{α ↓ 0} α * (∑' i, i / (i!)^α) / (∑' i, (i!)^(-α)) = 0`.
3. **Saddle-point profile Taylor bounds and Gaussian Riemann-sum comparison**: two-sided and
   tail bounds for `t - (1 + t) * log (1 + t)` on `(-1, 0]`, `[-δ, δ]`, `[0, 1]`, and `[1, ∞)`,
   together with summability and the `2 * h` integral comparison for the shifted Gaussian lattice
   sum `h * ∑' n : ℤ, exp (-a * (n * h - c) ^ 2)`.

## Main declarations

* `Papers.arxiv_2411_16913.tendsto_exp_neg_mul_tsum_log_add_one`: divergence to `+∞` of the
  Poisson logarithmic series as `λ → ∞`.
* `Papers.arxiv_2411_16913.summable_rpow_inv_factorial`,
  `Papers.arxiv_2411_16913.summable_nat_mul_rpow_inv_factorial`,
  `Papers.arxiv_2411_16913.one_le_tsum_rpow_inv_factorial`,
  `Papers.arxiv_2411_16913.tsum_nat_mul_rpow_inv_factorial_eq_succ`,
  `Papers.arxiv_2411_16913.tendsto_alpha_mul_sum_div_sum_nhdsGT_zero`: summability,
  normalization lower bound, shifted-index identity, and zero limit as `α ↓ 0` of the
  factorial-power ratio.
* `Papers.arxiv_2411_16913.abs_sub_one_add_mul_log_add_sq_div_two_le`,
  `Papers.arxiv_2411_16913.sub_one_add_mul_log_le_neg_div_three_of_one_le`,
  `Papers.arxiv_2411_16913.summable_exp_neg_mul_int_mul_sub_sq`,
  `Papers.arxiv_2411_16913.abs_mul_tsum_exp_neg_mul_sq_sub_sqrt_le`: Taylor bounds for
  `t - (1 + t) * log (1 + t)` and Gaussian Riemann-sum comparison.

## Source correspondence

* Appendix (`entropies.tex`):
  * `l:series-to-inf`: `tendsto_exp_neg_mul_tsum_log_add_one`
  * `l:lim-ratio`: `summable_rpow_inv_factorial`, `summable_nat_mul_rpow_inv_factorial`,
    `one_le_tsum_rpow_inv_factorial`, `tsum_nat_mul_rpow_inv_factorial_eq_succ`,
    `tendsto_alpha_mul_sum_div_sum_nhdsGT_zero`
  * Saddle-point estimates for `le:psi-asymp`:
    `sub_one_add_mul_log_*` and `abs_mul_tsum_exp_neg_mul_sq_sub_sqrt_le`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_2411_16913

/-! ### 1. Divergence of the logarithmic Poisson series -/

/-- Summability of `i ↦ lam ^ i / i! * log (i + 1)` for every real `lam`. -/
theorem summable_pow_div_factorial_mul_log_add_one (lam : ℝ) :
    Summable (fun i : ℕ ↦ lam ^ i / (i.factorial : ℝ) * Real.log ((i : ℝ) + 1)) := by
  have hmaj : Summable (fun i : ℕ ↦ |lam| * ((|lam| ^ (i - 1)) / ((i - 1).factorial : ℝ))) := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa [Nat.add_sub_cancel] using (Real.summable_pow_div_factorial |lam|).mul_left |lam|
  refine Summable.of_norm_bounded hmaj fun i ↦ ?_
  rcases i with _ | k
  · simp
  · have hlog_nn : 0 ≤ Real.log (((k + 1 : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (by push_cast; linarith)
    have hlog_le : Real.log (((k + 1 : ℕ) : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1)]
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg hlog_nn]
    calc
      |lam| ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1)
          ≤ |lam| ^ (k + 1) / ((k + 1).factorial : ℝ) * ((k + 1 : ℕ) : ℝ) := by gcongr
      _ = |lam| * (|lam| ^ (k + 1 - 1) / ((k + 1 - 1).factorial : ℝ)) := by
          rw [Nat.add_sub_cancel, hfac, pow_succ']
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k),
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

/-- Summability of `i ↦ lam ^ (i + 1) / (i + 1)! * log (i + 2)` for every real `lam`. -/
theorem summable_succ_pow_div_factorial_mul_log_add_two (lam : ℝ) :
    Summable (fun i : ℕ ↦ lam ^ (i + 1) / ((i + 1).factorial : ℝ) * Real.log ((i : ℝ) + 2)) :=
  ((summable_nat_add_iff 1).mpr (summable_pow_div_factorial_mul_log_add_one lam)).congr fun i ↦ by
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]

/-- Equivalence between the `i = 0` and `i = 1` starting indices in the logarithmic Poisson
series. -/
theorem tsum_pow_div_factorial_mul_log_add_one_eq (lam : ℝ) :
    (∑' i : ℕ, lam ^ i / (i.factorial : ℝ) * Real.log ((i : ℝ) + 1)) =
      ∑' i : ℕ, lam ^ (i + 1) / ((i + 1).factorial : ℝ) * Real.log ((i : ℝ) + 2) := by
  rw [(summable_pow_div_factorial_mul_log_add_one lam).tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero, zero_add,
    Real.log_one, mul_zero]
  exact tsum_congr fun i ↦ by simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]

/-- Equivalence with the `if i = 0 then 0 else ...` form of the logarithmic Poisson series. -/
theorem tsum_ite_pow_div_factorial_mul_log_add_one_eq (lam : ℝ) :
    (∑' i : ℕ, if i = 0 then (0 : ℝ)
      else lam ^ i / (i.factorial : ℝ) * Real.log ((i : ℝ) + 1)) =
      ∑' i : ℕ, lam ^ i / (i.factorial : ℝ) * Real.log ((i : ℝ) + 1) :=
  tsum_congr fun i ↦ by split_ifs with hi <;> simp_all

/-- Divergence to `+∞` as `λ → ∞` of `exp (-λ) * ∑' i : ℕ, λ ^ i / i! * log (i + 1)`. -/
theorem tendsto_exp_neg_mul_tsum_log_add_one_from_zero :
    Filter.Tendsto
      (fun lam : ℝ ↦
        Real.exp (-lam) * ∑' i : ℕ, lam ^ i / (i.factorial : ℝ) * Real.log ((i : ℝ) + 1))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro C
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * max C 1))
  have hlogN : 2 * max C 1 ≤ Real.log ((N : ℝ) + 1) := by
    rw [← Real.log_exp (2 * max C 1)]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hlogN_pos : 0 < Real.log ((N : ℝ) + 1) := by
    linarith [lt_of_lt_of_le zero_lt_one (le_max_right C 1)]
  have hfin_lim : Filter.Tendsto
      (fun lam : ℝ ↦ Real.exp (-lam) * ∑ i ∈ Finset.range N, lam ^ i / (i.factorial : ℝ))
      Filter.atTop (𝓝 0) := by
    have hsum : Filter.Tendsto
        (fun lam : ℝ ↦ ∑ i ∈ Finset.range N, (lam ^ i * Real.exp (-lam)) / (i.factorial : ℝ))
        Filter.atTop (𝓝 (∑ _i ∈ Finset.range N, (0 : ℝ))) :=
      tendsto_finsetSum _ fun i _ ↦ by
        simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).div_const (i.factorial : ℝ)
    simp only [Finset.sum_const_zero] at hsum
    exact hsum.congr fun lam ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Metric.tendsto_atTop] at hfin_lim
  obtain ⟨R, hR⟩ := hfin_lim (1 / 2) (by norm_num)
  refine ⟨max R 1, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hlam)
  have hdist := hR lam ((le_max_left R 1).trans hlam)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hexp_split : Real.exp lam =
      (∑ i ∈ Finset.range N, lam ^ i / (i.factorial : ℝ)) +
        ∑' i : ℕ, lam ^ (i + N) / ((i + N).factorial : ℝ) := by
    have hexp_ser : Real.exp lam = ∑' i : ℕ, lam ^ i / (i.factorial : ℝ) :=
      congr_fun (Real.exp_eq_exp_ℝ.trans NormedSpace.exp_eq_tsum_div) lam
    rw [hexp_ser, ← (Real.summable_pow_div_factorial lam).sum_add_tsum_nat_add N]
  have htail_exp :
      1 / 2 ≤ Real.exp (-lam) * ∑' i : ℕ, lam ^ (i + N) / ((i + N).factorial : ℝ) := by
    have hsub : (∑' i : ℕ, lam ^ (i + N) / ((i + N).factorial : ℝ)) =
        Real.exp lam - ∑ i ∈ Finset.range N, lam ^ i / (i.factorial : ℝ) := by linarith
    rw [hsub, mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; linarith
  have hsum_nn :
      0 ≤ ∑ i ∈ Finset.range N, lam ^ i / (i.factorial : ℝ) * Real.log ((i : ℝ) + 1) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]))
  have htail_lb :
      Real.log ((N : ℝ) + 1) * ∑' i : ℕ, lam ^ (i + N) / ((i + N).factorial : ℝ) ≤
        ∑' i : ℕ, lam ^ (i + N) / ((i + N).factorial : ℝ) *
          Real.log (((i + N : ℕ) : ℝ) + 1) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i ↦ ?_)
      (((summable_nat_add_iff N).mpr (Real.summable_pow_div_factorial lam)).mul_left _)
      ((summable_nat_add_iff N).mpr (summable_pow_div_factorial_mul_log_add_one lam))
    rw [mul_comm (Real.log ((N : ℝ) + 1)) _]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])) (by positivity)
  have hcomb :
      Real.log ((N : ℝ) + 1) *
          (Real.exp (-lam) * ∑' i : ℕ, lam ^ (i + N) / ((i + N).factorial : ℝ)) ≤
        Real.exp (-lam) * ∑' i : ℕ, lam ^ i / (i.factorial : ℝ) * Real.log ((i : ℝ) + 1) := by
    rw [← (summable_pow_div_factorial_mul_log_add_one lam).sum_add_tsum_nat_add N]
    calc
      Real.log ((N : ℝ) + 1) *
          (Real.exp (-lam) * ∑' i : ℕ, lam ^ (i + N) / ((i + N).factorial : ℝ))
          = Real.exp (-lam) *
              (Real.log ((N : ℝ) + 1) * ∑' i : ℕ, lam ^ (i + N) / ((i + N).factorial : ℝ)) := by
            ring
      _ ≤ Real.exp (-lam) * ∑' i : ℕ, lam ^ (i + N) / ((i + N).factorial : ℝ) *
            Real.log (((i + N : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left htail_lb (Real.exp_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hsum_nn) (Real.exp_nonneg _)
  have h23 := mul_le_mul_of_nonneg_left htail_exp hlogN_pos.le
  exact (le_max_left C 1).trans ((by linarith : max C 1 ≤ Real.log ((N : ℝ) + 1) * (1 / 2)).trans
    (h23.trans hcomb))

/-- Divergence to `+∞` as `λ → ∞` of `exp (-λ) * ∑' i : ℕ, λ ^ (i + 1) / (i + 1)! * log (i + 2)`.
-/
theorem tendsto_exp_neg_mul_tsum_log_add_one :
    Filter.Tendsto
      (fun lam : ℝ ↦
        Real.exp (-lam) * ∑' i : ℕ, lam ^ (i + 1) / ((i + 1).factorial : ℝ) * Real.log (i + 2))
      Filter.atTop Filter.atTop :=
  tendsto_exp_neg_mul_tsum_log_add_one_from_zero.congr fun lam ↦ by
    rw [tsum_pow_div_factorial_mul_log_add_one_eq lam]

/-! ### 2. Factorial-power ratio limit as `α ↓ 0` -/

private lemma nat_le_two_pow (i : ℕ) : (i : ℝ) ≤ (2 : ℝ) ^ i := by
  induction i with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | m
    · norm_num
    · have h2m : ((m + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact h2m.trans ((mul_le_mul_of_nonneg_left ih zero_le_two).trans_eq (by ring))

private lemma factorial_ge_rpow_exp {i : ℕ} (hi1 : 1 ≤ i) :
    (i : ℝ) ^ ((i : ℝ) + 1 / 2) * Real.exp (-(i : ℝ)) ≤ (i.factorial : ℝ) := by
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
  have h2pi : 1 ≤ Real.sqrt (2 * Real.pi) := by rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  have hexp : 1 ≤ Real.exp (1 / (12 * (i : ℝ) + 1)) := Real.one_le_exp (by positivity)
  have hid : (i : ℝ) ^ ((i : ℝ) + 1 / 2) * Real.exp (-(i : ℝ)) =
      Real.sqrt (i : ℝ) * ((i : ℝ) / Real.exp 1) ^ i := by
    rw [Real.sqrt_eq_rpow (i : ℝ), div_pow, ← Real.rpow_natCast (i : ℝ),
      ← Real.rpow_natCast (Real.exp 1), Real.exp_one_rpow, Real.exp_neg]
    calc
      (i : ℝ) ^ ((i : ℝ) + 1 / 2) * (Real.exp (i : ℝ))⁻¹
          = ((i : ℝ) ^ (1 / 2 : ℝ) * (i : ℝ) ^ (i : ℝ)) * (Real.exp (i : ℝ))⁻¹ := by
            rw [← Real.rpow_add hi_pos, add_comm (1 / 2 : ℝ) (i : ℝ)]
      _ = (i : ℝ) ^ (1 / 2 : ℝ) * ((i : ℝ) ^ (i : ℝ) / Real.exp (i : ℝ)) := by ring
  rw [hid]
  calc
    Real.sqrt (i : ℝ) * ((i : ℝ) / Real.exp 1) ^ i
        ≤ Real.sqrt (2 * Real.pi) * Real.sqrt (i : ℝ) * ((i : ℝ) / Real.exp 1) ^ i := by
          have : 0 ≤ Real.sqrt (i : ℝ) * ((i : ℝ) / Real.exp 1) ^ i := by positivity
          nlinarith
    _ = Real.sqrt (2 * Real.pi * (i : ℝ)) * ((i : ℝ) / Real.exp 1) ^ i := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (i : ℝ)]
    _ ≤ Real.sqrt (2 * Real.pi * (i : ℝ)) * ((i : ℝ) / Real.exp 1) ^ i *
          Real.exp (1 / (12 * (i : ℝ) + 1)) := le_mul_of_one_le_right (by positivity) hexp
    _ ≤ (i.factorial : ℝ) := (Real.stirling_robbins_lt_factorial hi1).le

private lemma factorial_le_sqrt_rpow {i : ℕ} (hi1 : 1 ≤ i) :
    (i.factorial : ℝ) ≤ Real.sqrt (2 * Real.pi) * (i : ℝ) ^ ((i : ℝ) + 1 / 2) := by
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
  have hi_ge1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hexp_le : Real.exp (-(i : ℝ) + 1 / (12 * (i : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 12)
      (by linarith : (12 : ℝ) ≤ 12 * (i : ℝ))]
  have hi_pow : (i : ℝ) ^ (1 / 2 : ℝ) * (i : ℝ) ^ (i : ℝ) = (i : ℝ) ^ ((i : ℝ) + 1 / 2) := by
    rw [← Real.rpow_add hi_pos, add_comm (1 / 2 : ℝ) (i : ℝ)]
  have h1 : Real.sqrt (2 * Real.pi * (i : ℝ)) * ((i : ℝ) / Real.exp 1) ^ i *
        Real.exp (1 / (12 * (i : ℝ))) =
      Real.sqrt (2 * Real.pi) * (i : ℝ) ^ ((i : ℝ) + 1 / 2) *
        Real.exp (-(i : ℝ) + 1 / (12 * (i : ℝ))) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (i : ℝ),
      Real.sqrt_eq_rpow (i : ℝ), div_pow, ← Real.rpow_natCast (i : ℝ),
      ← Real.rpow_natCast (Real.exp 1), Real.exp_one_rpow, Real.exp_add, Real.exp_neg]
    calc
      Real.sqrt (2 * Real.pi) * (i : ℝ) ^ (1 / 2 : ℝ) *
          ((i : ℝ) ^ (i : ℝ) / Real.exp (i : ℝ)) * Real.exp (1 / (12 * (i : ℝ)))
          = Real.sqrt (2 * Real.pi) * ((i : ℝ) ^ (1 / 2 : ℝ) * (i : ℝ) ^ (i : ℝ)) *
              ((Real.exp (i : ℝ))⁻¹ * Real.exp (1 / (12 * (i : ℝ)))) := by ring
      _ = _ := by rw [hi_pow]
  calc
    (i.factorial : ℝ) ≤ _ := (Real.factorial_lt_stirling_robbins hi1).le
    _ = Real.sqrt (2 * Real.pi) * (i : ℝ) ^ ((i : ℝ) + 1 / 2) *
          Real.exp (-(i : ℝ) + 1 / (12 * (i : ℝ))) := h1
    _ ≤ Real.sqrt (2 * Real.pi) * (i : ℝ) ^ ((i : ℝ) + 1 / 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = _ := mul_one _

private lemma rpow_factorial_ge_four_pow {α : ℝ} (hα : 0 < α) {i : ℕ} (hi1 : 1 ≤ i)
    (hiM : 4 ^ (1 / α) * Real.exp 1 ≤ (i : ℝ)) :
    (4 : ℝ) ^ i ≤ (i.factorial : ℝ) ^ α := by
  have hi_ge1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hfac_ge : ((i : ℝ) / Real.exp 1) ^ i ≤ (i.factorial : ℝ) := by
    have := factorial_ge_rpow_exp hi1
    have hi_le_mul : ((i : ℝ) / Real.exp 1) ^ i ≤
        (i : ℝ) ^ ((i : ℝ) + 1 / 2) * Real.exp (-(i : ℝ)) := by
      rw [div_pow, ← Real.rpow_natCast (i : ℝ), ← Real.rpow_natCast (Real.exp 1),
        Real.exp_one_rpow, div_eq_mul_inv, ← Real.exp_neg]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hi_ge1 (by linarith)) (Real.exp_pos _).le
    exact hi_le_mul.trans this
  have hpow_ge : (4 : ℝ) ≤ ((i : ℝ) / Real.exp 1) ^ α := by
    have h := Real.rpow_le_rpow (by positivity) ((le_div_iff₀ (Real.exp_pos 1)).mpr hiM) hα.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hα.ne', Real.rpow_one] at h
  calc
    (4 : ℝ) ^ i ≤ (((i : ℝ) / Real.exp 1) ^ α) ^ i := pow_le_pow_left₀ (by norm_num) hpow_ge i
    _ = (((i : ℝ) / Real.exp 1) ^ i) ^ α := by
        simp only [← Real.rpow_natCast]
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
    _ ≤ (i.factorial : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hfac_ge hα.le

/-- Summability of `i ↦ ((i!) ^ α)⁻¹` for every `α > 0`. -/
theorem summable_rpow_inv_factorial {α : ℝ} (hα : 0 < α) :
    Summable (fun i : ℕ ↦ ((i.factorial : ℝ) ^ α)⁻¹) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (max 1 (4 ^ (1 / α) * Real.exp 1))
  have hM1 : 1 ≤ M := by exact_mod_cast (le_max_left (1 : ℝ) _).trans hM
  have hMe : 4 ^ (1 / α) * Real.exp 1 ≤ (M : ℝ) := (le_max_right _ _).trans hM
  have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + M)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun _ _ h ↦ by omega)
  refine (summable_nat_add_iff M).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ ?_) hgeom)
  have h4 := rpow_factorial_ge_four_pow hα (by omega : 1 ≤ k + M)
    (hMe.trans (by exact_mod_cast Nat.le_add_left M k))
  exact (inv_anti₀ (by positivity) h4).trans_eq (by rw [one_div, inv_pow])

/-- Summability of `i ↦ i / (i!) ^ α` for every `α > 0`. -/
theorem summable_nat_mul_rpow_inv_factorial {α : ℝ} (hα : 0 < α) :
    Summable (fun i : ℕ ↦ (i : ℝ) / (i.factorial : ℝ) ^ α) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (max 1 (4 ^ (1 / α) * Real.exp 1))
  have hM1 : 1 ≤ M := by exact_mod_cast (le_max_left (1 : ℝ) _).trans hM
  have hMe : 4 ^ (1 / α) * Real.exp 1 ≤ (M : ℝ) := (le_max_right _ _).trans hM
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + M)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun _ _ h ↦ by omega)
  refine (summable_nat_add_iff M).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ ?_) hgeom)
  have h4 := rpow_factorial_ge_four_pow hα (by omega : 1 ≤ k + M)
    (hMe.trans (by exact_mod_cast Nat.le_add_left M k))
  calc
    ((k + M : ℕ) : ℝ) / ((k + M).factorial : ℝ) ^ α
        ≤ (2 : ℝ) ^ (k + M) / (4 : ℝ) ^ (k + M) :=
          div_le_div₀ (by positivity) (nat_le_two_pow (k + M)) (by positivity) h4
    _ = (1 / 2 : ℝ) ^ (k + M) := by rw [← div_pow]; norm_num

/-- Lower bound `1 ≤ ∑' i : ℕ, ((i!) ^ α)⁻¹` for `α > 0`. -/
theorem one_le_tsum_rpow_inv_factorial {α : ℝ} (hα : 0 < α) :
    1 ≤ ∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹ := by
  simpa using (summable_rpow_inv_factorial hα).le_tsum 0 (fun _ _ ↦ by positivity)

/-- Shifted identity `∑' i : ℕ, i / (i!) ^ α = ∑' i : ℕ, (i + 1) / ((i + 1)!) ^ α`. -/
theorem tsum_nat_mul_rpow_inv_factorial_eq_succ {α : ℝ} (hα : 0 < α) :
    (∑' i : ℕ, (i : ℝ) / (i.factorial : ℝ) ^ α) =
      ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) / ((i + 1).factorial : ℝ) ^ α := by
  rw [(summable_nat_mul_rpow_inv_factorial hα).tsum_eq_zero_add]; simp

private lemma one_sub_exp_neg_ge_of_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have hexp_inv : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
  have hdiff : (1 - 1 / (1 + u)) - u / 2 = u * (1 - u) / (2 * (1 + u)) := by
    field_simp [(by linarith : 1 + u ≠ 0)]; ring
  linarith [div_nonneg (mul_nonneg hu0 (sub_nonneg.mpr hu1)) (by linarith : 0 ≤ 2 * (1 + u))]

private lemma ratio_tail_upper_bound {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hα_lt : α < δ / Real.exp 1) :
    let K := Nat.floor (δ / α)
    let x := (α * Real.exp 1 / δ) ^ α
    α * ∑' k : ℕ, ((k + (K + 1) : ℕ) : ℝ) / ((k + (K + 1)).factorial : ℝ) ^ α ≤
      Real.exp (δ + α) * (α / δ) ^ (δ + α / 2) * (α / (1 - x) ^ 2 + δ / (1 - x)) := by
  intro K x
  have hαδ : α < δ := lt_trans hα_lt (div_lt_self hδ (Real.one_lt_exp_iff.mpr zero_lt_one))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (by positivity) α
  have hx_lt1 : x < 1 := Real.rpow_lt_one (by positivity)
    ((div_lt_one hδ).mpr ((lt_div_iff₀ (Real.exp_pos 1)).mp hα_lt)) hα
  have hnorm_x : ‖x‖ < 1 := by simpa [Real.norm_of_nonneg hx_pos.le] using hx_lt1
  have hαK_le : α * (K : ℝ) ≤ δ := by
    rw [mul_comm]; exact (le_div_iff₀ hα).mp (Nat.floor_le (div_nonneg hδ.le hα.le))
  have hαK_gt : δ - α < α * (K : ℝ) := by
    have := mul_lt_mul_of_pos_left (Nat.sub_one_lt_floor (δ / α)) hα
    rw [mul_sub, mul_div_cancel₀ _ hα.ne', mul_one] at this; exact this
  have hpowK_le : (α / δ) ^ (α * (K : ℝ) + α / 2) ≤ (α / δ) ^ (δ - α / 2) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_lt_one hδ).mpr hαδ).le (by linarith)
  have hs1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * x ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (hasSum_coe_mul_geometric_of_norm_lt_one hnorm_x).summable
  have hs2 : Summable (fun k : ℕ ↦ x ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr
      (summable_geometric_of_abs_lt_one (by rw [abs_of_pos hx_pos]; exact hx_lt1))
  have hsum_k : Summable (fun k : ℕ ↦ Real.exp δ * (α / δ) ^ (δ - α / 2) *
      (α * (((k + 1 : ℕ) : ℝ) * x ^ (k + 1)) + δ * x ^ (k + 1))) :=
    ((hs1.mul_left α).add (hs2.mul_left δ)).mul_left _
  have hterm_le (k : ℕ) :
      α * (((k + (K + 1) : ℕ) : ℝ) / ((k + (K + 1)).factorial : ℝ) ^ α) ≤
        Real.exp δ * (α / δ) ^ (δ - α / 2) *
          (α * (((k + 1 : ℕ) : ℝ) * x ^ (k + 1)) + δ * x ^ (k + 1)) := by
    let i := k + (K + 1)
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
    have hfac_rpow :
        (i : ℝ) ^ (α * (i : ℝ) + α / 2) * Real.exp (-α * (i : ℝ)) ≤ (i.factorial : ℝ) ^ α := by
      have h := Real.rpow_le_rpow (by positivity) (factorial_ge_rpow_exp (by omega : 1 ≤ i)) hα.le
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_mul hi_pos.le,
        ← Real.exp_mul, show ((i : ℝ) + 1 / 2) * α = α * (i : ℝ) + α / 2 by ring,
        show -(i : ℝ) * α = -α * (i : ℝ) by ring] at h
      exact h
    have hi_gt_δα : δ / α < (i : ℝ) :=
      (Nat.lt_floor_add_one (δ / α)).trans_le (by dsimp [i]; push_cast; linarith)
    have hden_ge :
        (δ / α) ^ (α * (i : ℝ) + α / 2) * Real.exp (-α * (i : ℝ)) ≤ (i.factorial : ℝ) ^ α :=
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hi_gt_δα.le (by positivity))
        (Real.exp_pos _).le).trans hfac_rpow
    have hinv_le : ((i.factorial : ℝ) ^ α)⁻¹ ≤
        (α / δ) ^ (α * (i : ℝ) + α / 2) * Real.exp (α * (i : ℝ)) := by
      refine (inv_anti₀ (by positivity) hden_ge).trans_eq ?_
      rw [mul_inv, ← Real.exp_neg, show -(-α * (i : ℝ)) = α * (i : ℝ) by ring,
        ← Real.inv_rpow (by positivity), inv_div]
    have hexp_split : Real.exp (α * (i : ℝ)) ≤ Real.exp δ * Real.exp (α * ((k + 1 : ℕ) : ℝ)) := by
      rw [show α * (i : ℝ) = α * (K : ℝ) + α * ((k + 1 : ℕ) : ℝ) by dsimp [i]; push_cast; ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hαK_le) (Real.exp_pos _).le
    have hpow_split : (α / δ) ^ (α * (i : ℝ) + α / 2) =
        (α / δ) ^ (α * (K : ℝ) + α / 2) * (α / δ) ^ (α * ((k + 1 : ℕ) : ℝ)) := by
      rw [show α * (i : ℝ) + α / 2 = (α * (K : ℝ) + α / 2) + α * ((k + 1 : ℕ) : ℝ) by
        dsimp [i]; push_cast; ring, Real.rpow_add (by positivity)]
    have hx_pow_eq : (α / δ) ^ (α * ((k + 1 : ℕ) : ℝ)) * Real.exp (α * ((k + 1 : ℕ) : ℝ)) =
        x ^ (k + 1) := by
      dsimp [x]
      rw [← Real.rpow_natCast _ (k + 1), ← Real.rpow_mul (by positivity),
        ← Real.exp_one_rpow (α * ((k + 1 : ℕ) : ℝ)),
        ← Real.mul_rpow (by positivity) (Real.exp_pos 1).le,
        show α / δ * Real.exp 1 = α * Real.exp 1 / δ by ring]
    have hprod_le : (α / δ) ^ (α * (i : ℝ) + α / 2) * Real.exp (α * (i : ℝ)) ≤
        Real.exp δ * (α / δ) ^ (δ - α / 2) * x ^ (k + 1) := by
      calc
        (α / δ) ^ (α * (i : ℝ) + α / 2) * Real.exp (α * (i : ℝ))
            ≤ ((α / δ) ^ (α * (K : ℝ) + α / 2) * (α / δ) ^ (α * ((k + 1 : ℕ) : ℝ))) *
                (Real.exp δ * Real.exp (α * ((k + 1 : ℕ) : ℝ))) := by
              rw [hpow_split]; exact mul_le_mul_of_nonneg_left hexp_split (by positivity)
        _ = Real.exp δ * (α / δ) ^ (α * (K : ℝ) + α / 2) * x ^ (k + 1) := by
            rw [← hx_pow_eq]; ring
        _ ≤ Real.exp δ * (α / δ) ^ (δ - α / 2) * x ^ (k + 1) := by gcongr
    have hnum_le : α * (i : ℝ) ≤ α * ((k + 1 : ℕ) : ℝ) + δ := by
      have hi_eq : (i : ℝ) = ((k + 1 : ℕ) : ℝ) + (K : ℝ) := by dsimp [i]; push_cast; ring
      rw [hi_eq, mul_add]; linarith
    calc
      α * (((i : ℕ) : ℝ) / (i.factorial : ℝ) ^ α) = (α * (i : ℝ)) * ((i.factorial : ℝ) ^ α)⁻¹ := by
        ring
      _ ≤ (α * ((k + 1 : ℕ) : ℝ) + δ) * (Real.exp δ * (α / δ) ^ (δ - α / 2) * x ^ (k + 1)) :=
          mul_le_mul hnum_le (hinv_le.trans hprod_le) (by positivity) (by positivity)
      _ = Real.exp δ * (α / δ) ^ (δ - α / 2) *
            (α * (((k + 1 : ℕ) : ℝ) * x ^ (k + 1)) + δ * x ^ (k + 1)) := by ring
  have hle_sum := Summable.tsum_le_tsum hterm_le
    (((summable_nat_add_iff (K + 1)).mpr (summable_nat_mul_rpow_inv_factorial hα)).mul_left α)
    hsum_k
  rw [tsum_mul_left] at hle_sum
  have htsum1 : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * x ^ (k + 1)) = x / (1 - x) ^ 2 := by
    have h0 := tsum_coe_mul_geometric_of_norm_lt_one hnorm_x
    rw [(hasSum_coe_mul_geometric_of_norm_lt_one hnorm_x).summable.tsum_eq_zero_add] at h0
    simpa using h0
  have htsum2 : (∑' k : ℕ, x ^ (k + 1)) = x / (1 - x) := by
    rw [show (∑' k : ℕ, x ^ (k + 1)) = x * ∑' k : ℕ, x ^ k from by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_succ']]
    rw [tsum_geometric_of_abs_lt_one (by rw [abs_of_pos hx_pos]; exact hx_lt1), div_eq_mul_inv]
  have hx_factor : (α / δ) ^ (δ - α / 2) * x = Real.exp α * (α / δ) ^ (δ + α / 2) := by
    dsimp [x]
    calc
      (α / δ) ^ (δ - α / 2) * (α * Real.exp 1 / δ) ^ α
          = (α / δ) ^ (δ - α / 2) * ((α / δ) * Real.exp 1) ^ α := by
            rw [show α * Real.exp 1 / δ = (α / δ) * Real.exp 1 by ring]
      _ = (α / δ) ^ (δ - α / 2) * ((α / δ) ^ α * Real.exp α) := by
            rw [Real.mul_rpow (by positivity) (Real.exp_pos 1).le, Real.exp_one_rpow]
      _ = Real.exp α * ((α / δ) ^ (δ - α / 2) * (α / δ) ^ α) := by ring
      _ = Real.exp α * (α / δ) ^ (δ + α / 2) := by
            rw [← Real.rpow_add (by positivity), show (δ - α / 2) + α = δ + α / 2 by ring]
  refine hle_sum.trans_eq ?_
  rw [tsum_mul_left, Summable.tsum_add (hs1.mul_left α) (hs2.mul_left δ),
    tsum_mul_left, tsum_mul_left, htsum1, htsum2, Real.exp_add]
  calc
    Real.exp δ * (α / δ) ^ (δ - α / 2) * (α * (x / (1 - x) ^ 2) + δ * (x / (1 - x)))
        = Real.exp δ * ((α / δ) ^ (δ - α / 2) * x) * (α / (1 - x) ^ 2 + δ / (1 - x)) := by ring
    _ = Real.exp δ * Real.exp α * (α / δ) ^ (δ + α / 2) * (α / (1 - x) ^ 2 + δ / (1 - x)) := by
        rw [hx_factor]; ring

private lemma denom_lower_bound {α : ℝ} (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    (Real.sqrt (2 * Real.pi)) ^ (-α) * α ^ (3 * α / 2) * (1 / 2) / (-(α * Real.log α)) ≤
      ∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹ := by
  let N := Nat.floor (1 / α)
  have h1α : 4 ≤ 1 / α := (le_div_iff₀ hα0).mpr (by linarith)
  have hN_le : (N : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
  have hlog_neg : Real.log α < 0 := Real.log_neg hα0 (by linarith)
  have hαN_gt : 1 / 2 ≤ α * (N : ℝ) := by
    have := mul_lt_mul_of_pos_left (Nat.sub_one_lt_floor (1 / α)) hα0
    rw [mul_sub, mul_one_div_cancel hα0.ne', mul_one] at this; linarith
  have hα_pow_lt1 : α ^ α < 1 := Real.rpow_lt_one hα0.le (by linarith) hα0
  have hterm_ge (i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
      (Real.sqrt (2 * Real.pi)) ^ (-α) * α ^ (α / 2) * (α ^ α) ^ i ≤
        ((i.factorial : ℝ) ^ α)⁻¹ := by
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
    have hfac_ub : (i.factorial : ℝ) ≤ Real.sqrt (2 * Real.pi) * (1 / α) ^ ((i : ℝ) + 1 / 2) :=
      (factorial_le_sqrt_rpow hi1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hi_pos.le ((by exact_mod_cast hiN : (i : ℝ) ≤ N).trans hN_le)
          (by positivity)) (Real.sqrt_nonneg _))
    have hrpow_ub : (i.factorial : ℝ) ^ α ≤
        (Real.sqrt (2 * Real.pi)) ^ α * (1 / α) ^ (α * ((i : ℝ) + 1 / 2)) := by
      have h := Real.rpow_le_rpow (by positivity) hfac_ub hα0.le
      rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), ← Real.rpow_mul (by positivity),
        mul_comm ((i : ℝ) + 1 / 2) α] at h
      exact h
    refine le_trans ?_ (inv_anti₀ (by positivity) hrpow_ub)
    rw [mul_inv, ← Real.rpow_neg (Real.sqrt_nonneg _), ← Real.inv_rpow (by positivity), one_div,
      inv_inv, show α * ((i : ℝ) + 1 / 2) = α / 2 + α * (i : ℝ) by ring,
      Real.rpow_add hα0, Real.rpow_mul hα0.le, Real.rpow_natCast, mul_assoc]
  have hsum_Ico :
      (∑ i ∈ Finset.Ico 1 (N + 1),
          (Real.sqrt (2 * Real.pi)) ^ (-α) * α ^ (α / 2) * (α ^ α) ^ i) ≤
        ∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹ :=
    (Finset.sum_le_sum fun i hi ↦ hterm_ge i (Finset.mem_Ico.mp hi).1
      (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2)).trans
      ((summable_rpow_inv_factorial hα0).sum_le_tsum _ fun _ _ ↦ by positivity)
  have hgeom_eq :
      (∑ i ∈ Finset.Ico 1 (N + 1), (α ^ α) ^ i) = α ^ α * (1 - (α ^ α) ^ N) / (1 - α ^ α) := by
    have hshift : (∑ i ∈ Finset.Ico 1 (N + 1), (α ^ α) ^ i) =
        ∑ k ∈ Finset.range N, (α ^ α) ^ (k + 1) := by
      rw [Finset.range_eq_Ico]
      refine Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega)
        (fun a ha b hb h ↦ by rw [Finset.mem_Ico] at ha hb; omega)
        (fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun i hi ↦ by rw [Finset.mem_Ico] at hi; rw [Nat.sub_add_cancel hi.1])
    rw [hshift, show (∑ k ∈ Finset.range N, (α ^ α) ^ (k + 1)) =
        α ^ α * ∑ k ∈ Finset.range N, (α ^ α) ^ k from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ'],
      geom_sum_eq hα_pow_lt1.ne]
    field_simp [sub_ne_zero.mpr hα_pow_lt1.ne', sub_ne_zero.mpr hα_pow_lt1.ne]
    ring
  have h1_sub_pow : 1 / 2 ≤ 1 - (α ^ α) ^ N := by
    have hpow_le : (α ^ α) ^ N ≤ Real.sqrt α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα0.le, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hα0 (by linarith) hαN_gt
    linarith [(Real.sqrt_le_left (by norm_num)).mpr (by linarith : α ≤ (1 / 2 : ℝ) ^ 2)]
  have h1_sub_αα : 0 < 1 - α ^ α ∧ 1 - α ^ α ≤ -(α * Real.log α) := by
    refine ⟨sub_pos.mpr hα_pow_lt1, ?_⟩
    rw [Real.rpow_def_of_pos hα0, mul_comm (Real.log α) α]
    linarith [Real.add_one_le_exp (α * Real.log α)]
  have hgeom_lb : α ^ α * (1 / 2) / (-(α * Real.log α)) ≤
      ∑ i ∈ Finset.Ico 1 (N + 1), (α ^ α) ^ i := by
    rw [hgeom_eq]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1_sub_pow (by positivity))
      h1_sub_αα.1 h1_sub_αα.2
  have hpow32 : α ^ (α / 2) * α ^ α = α ^ (3 * α / 2) := by
    rw [← Real.rpow_add hα0]; congr 1; ring
  calc
    (Real.sqrt (2 * Real.pi)) ^ (-α) * α ^ (3 * α / 2) * (1 / 2) / (-(α * Real.log α))
        = (Real.sqrt (2 * Real.pi)) ^ (-α) * α ^ (α / 2) *
            (α ^ α * (1 / 2) / (-(α * Real.log α))) := by rw [← hpow32]; ring
    _ ≤ (Real.sqrt (2 * Real.pi)) ^ (-α) * α ^ (α / 2) *
          ∑ i ∈ Finset.Ico 1 (N + 1), (α ^ α) ^ i :=
        mul_le_mul_of_nonneg_left hgeom_lb (by positivity)
    _ = _ := by rw [Finset.mul_sum]
    _ ≤ ∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹ := hsum_Ico

/-- Right-hand limit `lim_{α ↓ 0} α * (∑' i, i / (i!)^α) / (∑' i, (i!)^(-α)) = 0`. -/
theorem tendsto_alpha_mul_sum_div_sum_nhdsGT_zero :
    Filter.Tendsto
      (fun α : ℝ ↦
        α * (∑' i : ℕ, (i : ℝ) / (i.factorial : ℝ) ^ α) /
          (∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hu_lim : Filter.Tendsto (fun α : ℝ ↦ -α * Real.log (α * Real.exp 1 / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hlog1 : Filter.Tendsto (fun α : ℝ ↦ α * Real.log α) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa [Real.rpow_one] using
        (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).congr (fun x ↦ mul_comm _ _)
    have hc : Filter.Tendsto (fun α : ℝ ↦ α * Real.log (Real.exp 1 / δ))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have h0 : Filter.Tendsto (fun α : ℝ ↦ α) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h0.mul_const (Real.log (Real.exp 1 / δ))
    have hsub := hlog1.neg.sub hc
    rw [neg_zero, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [mul_div_assoc, Real.log_mul hα.ne' (div_pos (Real.exp_pos 1) hδ).ne']; ring
  have hrhs_lim : Filter.Tendsto
      (fun α : ℝ ↦ 2 * Real.exp (δ + α) * (Real.sqrt (2 * Real.pi)) ^ α *
        δ ^ (-(δ + α / 2)) * α ^ (δ / 2) * (16 / (-Real.log α) + 4 * δ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun α : ℝ ↦ 2 * Real.exp (δ + α)) (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (2 * Real.exp (δ + 0))) :=
      (Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun α : ℝ ↦ (Real.sqrt (2 * Real.pi)) ^ α)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((Real.sqrt (2 * Real.pi)) ^ (0 : ℝ))) :=
      (continuous_const.rpow continuous_id
        (fun _ ↦ Or.inl (Real.sqrt_pos.mpr (by positivity)).ne')).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have h3 : Filter.Tendsto (fun α : ℝ ↦ δ ^ (-(δ + α / 2))) (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (δ ^ (-(δ + (0 : ℝ) / 2)))) :=
      (continuous_const.rpow (continuous_const.add (continuous_id.div_const 2)).neg
        (fun _ ↦ Or.inl hδ.ne')).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h4 : Filter.Tendsto (fun α : ℝ ↦ α ^ (δ / 2)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      refine (Real.tendsto_exp_atBot.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot
        (half_pos hδ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      simp [Real.rpow_def_of_pos hα, mul_comm]
    have h5 : Filter.Tendsto (fun α : ℝ ↦ 16 / (-Real.log α) + 4 * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (0 + 4 * δ)) :=
      (tendsto_const_nhds.div_atTop
        (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)).add tendsto_const_nhds
    simpa [mul_zero] using ((((h1.mul h2).mul h3).mul h4).mul h5)
  let B : ℝ := min (1 / 4) (min (δ / Real.exp 1) (min ((δ / Real.exp 1) ^ 2) (δ / 2)))
  have hB : 0 < B := by positivity
  have ha1 : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0), α < B := nhdsWithin_le_nhds (Iio_mem_nhds hB)
  have hev : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      α < B ∧ -α * Real.log (α * Real.exp 1 / δ) ≤ 1 ∧
        2 * Real.exp (δ + α) * (Real.sqrt (2 * Real.pi)) ^ α *
          δ ^ (-(δ + α / 2)) * α ^ (δ / 2) * (16 / (-Real.log α) + 4 * δ) < δ :=
    ha1.and ((hu_lim.eventually (Iic_mem_nhds zero_lt_one)).and
      (hrhs_lim.eventually (Iio_mem_nhds hδ)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  refine ⟨r, hr, fun {α} hα_pos hdist ↦ ?_⟩
  have hprops := hball hdist hα_pos
  have hα14 : α ≤ 1 / 4 := (hprops.1.trans_le (min_le_left _ _)).le
  have hα_lt_e : α < δ / Real.exp 1 :=
    hprops.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hα_sq : α < (δ / Real.exp 1) ^ 2 :=
    hprops.1.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα_half : α < δ / 2 :=
    hprops.1.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hu_le1 := hprops.2.1
  have hrhs_lt := hprops.2.2
  have hα_lt1 : α < 1 := lt_of_le_of_lt hα14 (by norm_num)
  have hsum_num := summable_nat_mul_rpow_inv_factorial hα_pos
  have hsum_den := summable_rpow_inv_factorial hα_pos
  have hden_pos : 0 < ∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹ :=
    lt_of_lt_of_le zero_lt_one (one_le_tsum_rpow_inv_factorial hα_pos)
  let K := Nat.floor (δ / α)
  have hfirst_le : α * (∑ i ∈ Finset.range (K + 1), (i : ℝ) / (i.factorial : ℝ) ^ α) ≤
      δ * ∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹ := by
    have h1 : (∑ i ∈ Finset.range (K + 1), α * ((i : ℝ) / (i.factorial : ℝ) ^ α)) ≤
        ∑ i ∈ Finset.range (K + 1), δ * ((i.factorial : ℝ) ^ α)⁻¹ := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : (i : ℝ) ≤ δ / α :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans
          (Nat.floor_le (div_nonneg hδ.le hα_pos.le))
      have hαi : α * (i : ℝ) ≤ δ := by rw [mul_comm]; exact (le_div_iff₀ hα_pos).mp hi_le
      rw [div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hαi
        (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rw [Finset.mul_sum]
    have h2 : (∑ i ∈ Finset.range (K + 1), δ * ((i.factorial : ℝ) ^ α)⁻¹) ≤
        δ * ∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum_den.sum_le_tsum (Finset.range (K + 1)) fun k _ ↦
        inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hδ.le
    exact h1.trans h2
  have hfirst_div : α * (∑ i ∈ Finset.range (K + 1), (i : ℝ) / (i.factorial : ℝ) ^ α) /
      (∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹) ≤ δ := (div_le_iff₀ hden_pos).mpr hfirst_le
  let x := (α * Real.exp 1 / δ) ^ α
  let u := -α * Real.log (α * Real.exp 1 / δ)
  have hL_pos : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα_pos hα_lt1)
  have hlog_ne : Real.log α ≠ 0 := by linarith
  have hαL_pos : 0 < -(α * Real.log α) := by
    rw [neg_mul_eq_mul_neg]; exact mul_pos hα_pos hL_pos
  have hu_gt_half : -Real.log α / 2 < -Real.log (α * Real.exp 1 / δ) := by
    have hlog_sq : Real.log α < 2 * Real.log (δ / Real.exp 1) := by
      calc Real.log α < Real.log ((δ / Real.exp 1) ^ 2) := Real.log_lt_log hα_pos hα_sq
        _ = 2 * Real.log (δ / Real.exp 1) := by rw [Real.log_pow]; norm_num
    rw [show α * Real.exp 1 / δ = α / (δ / Real.exp 1) by field_simp [hδ.ne', (Real.exp_pos 1).ne'],
      Real.log_div hα_pos.ne' (div_pos hδ (Real.exp_pos 1)).ne']
    linarith
  have hu_lb : -α * Real.log α / 2 < u := by
    have hmul := mul_lt_mul_of_pos_left hu_gt_half hα_pos
    dsimp [u]; linarith
  have h1mx_lb : -(α * Real.log α) / 4 < 1 - x := by
    have hx_pos_arg : 0 < α * Real.exp 1 / δ := div_pos (mul_pos hα_pos (Real.exp_pos 1)) hδ
    have hx_exp : x = Real.exp (-u) := by
      dsimp [x, u]; rw [Real.rpow_def_of_pos hx_pos_arg]; congr 1; ring
    have hu_nn : 0 ≤ u := (lt_trans (by linarith [hαL_pos] : 0 < -α * Real.log α / 2) hu_lb).le
    have h1 := one_sub_exp_neg_ge_of_le_one hu_nn hu_le1
    rw [← hx_exp] at h1; linarith
  have htail_bracket : α / (1 - x) ^ 2 + δ / (1 - x) ≤
      16 * α / (-(α * Real.log α)) ^ 2 + 4 * δ / (-(α * Real.log α)) := by
    have h1 : α / (1 - x) ^ 2 ≤ α / ((-(α * Real.log α) / 4) ^ 2) :=
      div_le_div_of_nonneg_left hα_pos.le (pow_pos (div_pos hαL_pos (by norm_num)) 2)
        (pow_le_pow_left₀ (div_nonneg hαL_pos.le (by norm_num)) h1mx_lb.le 2)
    have h2 : δ / (1 - x) ≤ δ / (-(α * Real.log α) / 4) :=
      div_le_div_of_nonneg_left hδ.le (div_pos hαL_pos (by norm_num)) h1mx_lb.le
    linarith [show α / ((-(α * Real.log α) / 4) ^ 2) = 16 * α / (-(α * Real.log α)) ^ 2 by ring,
      show δ / (-(α * Real.log α) / 4) = 4 * δ / (-(α * Real.log α)) by ring]
  have htail_div :
      (α * ∑' k : ℕ, ((k + (K + 1) : ℕ) : ℝ) / ((k + (K + 1)).factorial : ℝ) ^ α) /
        (∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹) ≤
        2 * Real.exp (δ + α) * (Real.sqrt (2 * Real.pi)) ^ α *
          δ ^ (-(δ + α / 2)) * α ^ (δ / 2) * (16 / (-Real.log α) + 4 * δ) := by
    have hnum_le := (ratio_tail_upper_bound hα_pos hδ hα_lt_e).trans (mul_le_mul_of_nonneg_left
      htail_bracket (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (div_pos hα_pos hδ).le _)))
    have hden_lb := denom_lower_bound hα_pos hα14
    have hden_lb_pos : 0 < (Real.sqrt (2 * Real.pi)) ^ (-α) * α ^ (3 * α / 2) * (1 / 2) /
        (-(α * Real.log α)) :=
      div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by positivity)) _)
        (Real.rpow_pos_of_pos hα_pos _)) (by norm_num)) hαL_pos
    have hdiv_le := div_le_div₀ (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg
      (div_pos hα_pos hδ).le _)) (add_nonneg (div_nonneg (mul_nonneg (by norm_num) hα_pos.le)
        (sq_nonneg _)) (div_nonneg (mul_nonneg (by norm_num) hδ.le) hαL_pos.le)))
      hnum_le hden_lb_pos hden_lb
    have hpow_alg : (α / δ) ^ (δ + α / 2) / α ^ (3 * α / 2) = δ ^ (-(δ + α / 2)) * α ^ (δ - α) := by
      rw [Real.div_rpow hα_pos.le hδ.le, Real.rpow_neg hδ.le]
      calc
        α ^ (δ + α / 2) / δ ^ (δ + α / 2) / α ^ (3 * α / 2)
            = (δ ^ (δ + α / 2))⁻¹ * (α ^ (δ + α / 2) / α ^ (3 * α / 2)) := by ring
        _ = (δ ^ (δ + α / 2))⁻¹ * α ^ (δ - α) := by
            rw [← Real.rpow_sub hα_pos, show δ + α / 2 - 3 * α / 2 = δ - α by ring]
    have hbracket_alg : (16 * α / (-(α * Real.log α)) ^ 2 + 4 * δ / (-(α * Real.log α))) /
        (1 / (-(α * Real.log α))) = 16 / (-Real.log α) + 4 * δ := by
      field_simp [hα_pos.ne', hlog_ne]; ring
    have hα_sub_le : α ^ (δ - α) ≤ α ^ (δ / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hα_pos hα_lt1.le (by linarith)
    have hsqrt_inv : ((Real.sqrt (2 * Real.pi)) ^ (-α))⁻¹ = (Real.sqrt (2 * Real.pi)) ^ α := by
      rw [Real.rpow_neg (Real.sqrt_nonneg _), inv_inv]
    have heq_alg :
        (Real.exp (δ + α) * (α / δ) ^ (δ + α / 2) *
          (16 * α / (-(α * Real.log α)) ^ 2 + 4 * δ / (-(α * Real.log α)))) /
          ((Real.sqrt (2 * Real.pi)) ^ (-α) * α ^ (3 * α / 2) * (1 / 2) / (-(α * Real.log α))) =
          2 * Real.exp (δ + α) * (Real.sqrt (2 * Real.pi)) ^ α *
            δ ^ (-(δ + α / 2)) * α ^ (δ - α) * (16 / (-Real.log α) + 4 * δ) := by
      calc
        _ = 2 * Real.exp (δ + α) * ((Real.sqrt (2 * Real.pi)) ^ (-α))⁻¹ *
              ((α / δ) ^ (δ + α / 2) / α ^ (3 * α / 2)) *
              ((16 * α / (-(α * Real.log α)) ^ 2 + 4 * δ / (-(α * Real.log α))) /
                (1 / (-(α * Real.log α)))) := by ring
        _ = _ := by rw [hsqrt_inv, hpow_alg, hbracket_alg]; ring
    rw [heq_alg] at hdiv_le
    refine hdiv_le.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_sub_le
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (Real.rpow_nonneg hδ.le _)))
      (add_nonneg (div_nonneg (by norm_num) hL_pos.le) (by linarith))
  have htotal :
      α * (∑' i : ℕ, (i : ℝ) / (i.factorial : ℝ) ^ α) / (∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹) =
        α * (∑ i ∈ Finset.range (K + 1), (i : ℝ) / (i.factorial : ℝ) ^ α) /
          (∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹) +
          (α * ∑' k : ℕ, ((k + (K + 1) : ℕ) : ℝ) / ((k + (K + 1)).factorial : ℝ) ^ α) /
            (∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹) := by
    rw [← hsum_num.sum_add_tsum_nat_add (K + 1), mul_add, add_div]
  have hval_nn :
      0 ≤ α * (∑' i : ℕ, (i : ℝ) / (i.factorial : ℝ) ^ α) /
        (∑' i : ℕ, ((i.factorial : ℝ) ^ α)⁻¹) :=
    div_nonneg (mul_nonneg hα_pos.le (tsum_nonneg fun _ ↦
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))) hden_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn]
  have hlt2 := lt_of_le_of_lt htail_div hrhs_lt
  linarith [htotal, hfirst_div, hlt2, show ε = δ + δ by dsimp [δ]; ring]

/-! ### 3. Taylor bounds for `t - (1 + t) * log (1 + t)` and Gaussian Riemann-sum comparison -/

private lemma hasDerivAt_saddleProfile {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun x : ℝ ↦ x - (1 + x) * Real.log (1 + x)) (-Real.log (1 + t)) t := by
  have h1t : 1 + t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  refine ((hasDerivAt_id t).sub (h1.mul (h1.log h1t))).congr_deriv ?_
  field_simp [h1t]; ring

/-- Global non-positivity `t - (1 + t) * log (1 + t) ≤ 0` on `(-1, ∞)`. -/
theorem sub_one_add_mul_log_nonpos {t : ℝ} (ht : -1 < t) :
    t - (1 + t) * Real.log (1 + t) ≤ 0 := by
  have h1t : 0 < 1 + t := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog h1t.le
  have heq : (1 + t) * ((1 + t)⁻¹ - 1) = -t := by field_simp [h1t.ne']; ring
  linarith

/-- Strict negativity `t - (1 + t) * log (1 + t) < 0` on `(-1, ∞) \ {0}`. -/
theorem sub_one_add_mul_log_neg {t : ℝ} (ht : -1 < t) (hne : t ≠ 0) :
    t - (1 + t) * Real.log (1 + t) < 0 := by
  have h1t : 0 < 1 + t := by linarith
  have hinv_ne : (1 + t)⁻¹ ≠ 1 := fun heq ↦
    hne (by have h := congrArg (·⁻¹) heq; simp at h; linarith)
  have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr h1t) hinv_ne
  rw [Real.log_inv] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog h1t
  have heq : (1 + t) * ((1 + t)⁻¹ - 1) = -t := by field_simp [h1t.ne']; ring
  linarith

private lemma saddle_add_sq_div_two_monotoneOn :
    MonotoneOn (fun x : ℝ ↦ x - (1 + x) * Real.log (1 + x) + x ^ 2 / 2) (Set.Ioi (-1)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ x - Real.log (1 + x))
    (convex_Ioi (-1)) ?_ ?_ ?_
  · exact continuousOn_of_forall_continuousAt fun x (hx : -1 < x) ↦
      ((hasDerivAt_saddleProfile hx).add ((hasDerivAt_pow 2 x).div_const 2)).continuousAt
  · intro x hx
    exact (((hasDerivAt_saddleProfile (interior_subset hx)).add
      ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)).hasDerivWithinAt
  · intro x hx
    have hlog := Real.log_le_sub_one_of_pos (by linarith [show -1 < x from interior_subset hx] :
      0 < 1 + x)
    linarith

/-- Quadratic upper bound `t - (1 + t) * log (1 + t) ≤ -t ^ 2 / 2` for `t ∈ (-1, 0]`. -/
theorem sub_one_add_mul_log_le_neg_sq_div_two {t : ℝ} (ht1 : -1 < t) (ht2 : t ≤ 0) :
    t - (1 + t) * Real.log (1 + t) ≤ -(t ^ 2 / 2) := by
  have h := saddle_add_sq_div_two_monotoneOn ht1 (by norm_num : (-1 : ℝ) < 0) ht2
  norm_num at h; linarith

/-- Quadratic lower bound `-t ^ 2 / 2 ≤ t - (1 + t) * log (1 + t)` for `t ≥ 0`. -/
theorem neg_sq_div_two_le_sub_one_add_mul_log {t : ℝ} (ht : 0 ≤ t) :
    -(t ^ 2 / 2) ≤ t - (1 + t) * Real.log (1 + t) := by
  have h := saddle_add_sq_div_two_monotoneOn (by norm_num : (-1 : ℝ) < 0) (by linarith : -1 < t) ht
  norm_num at h; linarith

/-- Cubic upper bound `t - (1 + t) * log (1 + t) ≤ -t ^ 2 / 2 + t ^ 3 / 6` for `t ≥ 0`. -/
theorem sub_one_add_mul_log_le_neg_sq_div_two_add_cube {t : ℝ} (ht : 0 ≤ t) :
    t - (1 + t) * Real.log (1 + t) ≤ -(t ^ 2 / 2) + t ^ 3 / 6 := by
  let F : ℝ → ℝ := fun x ↦ x - (1 + x) * Real.log (1 + x) + x ^ 2 / 2 - x ^ 3 / 6
  let F' : ℝ → ℝ := fun x ↦ x - Real.log (1 + x) - x ^ 2 / 2
  have hF'_anti : AntitoneOn F' (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y ↦ -(y ^ 2 / (1 + y)))
      (convex_Ici 0) ?_ ?_ ?_
    · exact continuousOn_of_forall_continuousAt fun y (hy : 0 ≤ y) ↦
        (((hasDerivAt_id y).sub (((hasDerivAt_id y).const_add 1).log
          (by simp only [id]; linarith))).sub ((hasDerivAt_pow 2 y).div_const 2)).continuousAt
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      have h1y : 1 + y ≠ 0 := by linarith
      refine ((((hasDerivAt_id y).sub (((hasDerivAt_id y).const_add 1).log h1y)).sub
        ((hasDerivAt_pow 2 y).div_const 2)).congr_deriv ?_).hasDerivWithinAt
      simp only [id]; field_simp [h1y]; ring
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg y) (by linarith))
  have hF_anti : AntitoneOn F (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := F') (convex_Ici 0) ?_ ?_ ?_
    · exact continuousOn_of_forall_continuousAt fun y (hy : 0 ≤ y) ↦
        (((hasDerivAt_saddleProfile (by linarith)).add ((hasDerivAt_pow 2 y).div_const 2)).sub
          ((hasDerivAt_pow 3 y).div_const 6)).continuousAt
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      exact ((((hasDerivAt_saddleProfile (by linarith)).add
        ((hasDerivAt_pow 2 y).div_const 2)).sub
        ((hasDerivAt_pow 3 y).div_const 6)).congr_deriv (by dsimp [F']; ring)).hasDerivWithinAt
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      have h0 := hF'_anti (le_refl 0) hy' hy'
      norm_num [F'] at h0; dsimp [F']; linarith
  have h0 := hF_anti (le_refl 0) ht ht
  norm_num [F] at h0; linarith

/-- Quadratic upper bound `t - (1 + t) * log (1 + t) ≤ -t ^ 2 / 3` on `(-1, 1]`. -/
theorem sub_one_add_mul_log_le_neg_sq_div_three {t : ℝ} (ht1 : -1 < t) (ht2 : t ≤ 1) :
    t - (1 + t) * Real.log (1 + t) ≤ -(t ^ 2 / 3) := by
  rcases le_total t 0 with hle | hge
  · linarith [sub_one_add_mul_log_le_neg_sq_div_two ht1 hle, sq_nonneg t]
  · have h := sub_one_add_mul_log_le_neg_sq_div_two_add_cube hge
    have hcube : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
    linarith

/-- Cubic lower bound on `[-δ, 0]` for `δ < 1`. -/
theorem neg_sq_div_two_add_cube_le_sub_one_add_mul_log {t δ : ℝ} (hδ : δ < 1)
    (ht1 : -δ ≤ t) (ht2 : t ≤ 0) :
    -(t ^ 2 / 2) + t ^ 3 / (6 * (1 - δ) ^ 2) ≤ t - (1 + t) * Real.log (1 + t) := by
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ
  have hδ_nn : 0 ≤ δ := by linarith
  let G : ℝ → ℝ := fun x ↦ x - (1 + x) * Real.log (1 + x) + x ^ 2 / 2 - x ^ 3 / (6 * (1 - δ) ^ 2)
  let G' : ℝ → ℝ := fun x ↦ x - Real.log (1 + x) - x ^ 2 / (2 * (1 - δ) ^ 2)
  have hG'_mono : MonotoneOn G' (Set.Icc (-δ) 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun y ↦ y * (1 / (1 + y) - 1 / (1 - δ) ^ 2)) (convex_Icc (-δ) 0) ?_ ?_ ?_
    · exact continuousOn_of_forall_continuousAt fun y hy ↦
        (((hasDerivAt_id y).sub (((hasDerivAt_id y).const_add 1).log
          (by simp only [id]; linarith [hy.1]))).sub
          ((hasDerivAt_pow 2 y).div_const _)).continuousAt
    · intro y hy
      have hy' := interior_subset hy
      have h1y : 1 + y ≠ 0 := by linarith [hy'.1]
      refine ((((hasDerivAt_id y).sub (((hasDerivAt_id y).const_add 1).log h1y)).sub
        ((hasDerivAt_pow 2 y).div_const (2 * (1 - δ) ^ 2))).congr_deriv ?_).hasDerivWithinAt
      simp only [id]; field_simp [h1y, h1mδ.ne']; ring
    · intro y hy
      have hy' := interior_subset hy
      have hsq_le : (1 - δ) ^ 2 ≤ 1 + y := by nlinarith [hy'.1]
      exact mul_nonneg_of_nonpos_of_nonpos hy'.2
        (sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) hsq_le))
  have hG_anti : AntitoneOn G (Set.Icc (-δ) 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := G') (convex_Icc (-δ) 0) ?_ ?_ ?_
    · exact continuousOn_of_forall_continuousAt fun y hy ↦
        (((hasDerivAt_saddleProfile (by linarith [hy.1])).add
          ((hasDerivAt_pow 2 y).div_const 2)).sub
          ((hasDerivAt_pow 3 y).div_const _)).continuousAt
    · intro y hy
      have hy' := interior_subset hy
      refine ((((hasDerivAt_saddleProfile (by linarith [hy'.1])).add
        ((hasDerivAt_pow 2 y).div_const 2)).sub
        ((hasDerivAt_pow 3 y).div_const (6 * (1 - δ) ^ 2))).congr_deriv ?_).hasDerivWithinAt
      dsimp [G']; field_simp [h1mδ.ne']; ring
    · intro y hy
      have hy' := interior_subset hy
      have h0 := hG'_mono hy' ⟨by linarith, le_refl 0⟩ hy'.2
      norm_num [G'] at h0; dsimp [G']; linarith
  have h0 := hG_anti ⟨ht1, ht2⟩ ⟨by linarith, le_refl 0⟩ ht2
  norm_num [G] at h0; linarith

/-- Symmetric two-sided Taylor error bound on `[-δ, δ]` for `δ < 1`:
`|t - (1 + t) * log (1 + t) + t ^ 2 / 2| ≤ |t| ^ 3 / (6 * (1 - δ) ^ 2)`. -/
theorem abs_sub_one_add_mul_log_add_sq_div_two_le {t δ : ℝ} (hδ : δ < 1) (ht : |t| ≤ δ) :
    |t - (1 + t) * Real.log (1 + t) + t ^ 2 / 2| ≤ |t| ^ 3 / (6 * (1 - δ) ^ 2) := by
  have hδ_nn : 0 ≤ δ := (abs_nonneg t).trans ht
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ
  have h1mδ_sq_le1 : (1 - δ) ^ 2 ≤ 1 := by nlinarith
  rcases le_total 0 t with ht0 | ht0
  · have hlo := neg_sq_div_two_le_sub_one_add_mul_log ht0
    have hhi := sub_one_add_mul_log_le_neg_sq_div_two_add_cube ht0
    rw [abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    exact (by linarith : t - (1 + t) * Real.log (1 + t) + t ^ 2 / 2 ≤ t ^ 3 / 6).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  · have ht1 : -δ ≤ t := by linarith [(abs_le.mp ht).1]
    have hlo := neg_sq_div_two_add_cube_le_sub_one_add_mul_log hδ ht1 ht0
    have hhi := sub_one_add_mul_log_le_neg_sq_div_two (by linarith) ht0
    rw [abs_of_nonpos (by linarith), abs_of_nonpos ht0,
      show (-t) ^ 3 = -t ^ 3 by ring, neg_div]
    linarith

/-- Linear upper bound `t - (1 + t) * log (1 + t) ≤ 1 - 2 * log 2 - log 2 * (t - 1)` on
`[1, ∞)`. -/
theorem sub_one_add_mul_log_le_linear_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    t - (1 + t) * Real.log (1 + t) ≤ 1 - 2 * Real.log 2 - Real.log 2 * (t - 1) := by
  let H : ℝ → ℝ := fun x ↦ x - (1 + x) * Real.log (1 + x) + Real.log 2 * x
  have hH_anti : AntitoneOn H (Set.Ici 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun y ↦ -Real.log (1 + y) + Real.log 2) (convex_Ici 1) ?_ ?_ ?_
    · exact continuousOn_of_forall_continuousAt fun y (hy : 1 ≤ y) ↦
        ((hasDerivAt_saddleProfile (by linarith)).add
          ((hasDerivAt_id y).const_mul (Real.log 2))).continuousAt
    · intro y hy
      have hy' : 1 ≤ y := interior_subset hy
      exact (((hasDerivAt_saddleProfile (by linarith)).add
        ((hasDerivAt_id y).const_mul (Real.log 2))).congr_deriv (by ring)).hasDerivWithinAt
    · intro y hy
      linarith [Real.log_le_log zero_lt_two (by linarith [show 1 ≤ y from interior_subset hy] :
        (2 : ℝ) ≤ 1 + y)]
  have h0 := hH_anti (le_refl 1) ht ht
  dsimp [H] at h0; norm_num at h0; linarith

/-- Linear decay bound `t - (1 + t) * log (1 + t) ≤ -(2 * log 2 - 1) * t` on `[1, ∞)`. -/
theorem sub_one_add_mul_log_le_neg_mul_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    t - (1 + t) * Real.log (1 + t) ≤ -(2 * Real.log 2 - 1) * t := by
  have h := sub_one_add_mul_log_le_linear_of_one_le ht
  have hlog2_lt1 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr Real.exp_one_gt_two
  linarith [mul_nonneg (by linarith : 0 ≤ 1 - Real.log 2) (by linarith : 0 ≤ t - 1)]

/-- Explicit linear decay bound `t - (1 + t) * log (1 + t) ≤ -(t / 3)` on `[1, ∞)`. -/
theorem sub_one_add_mul_log_le_neg_div_three_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    t - (1 + t) * Real.log (1 + t) ≤ -(t / 3) := by
  have h := sub_one_add_mul_log_le_neg_mul_of_one_le ht
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_right (by linarith : 1 / 3 ≤ 2 * Real.log 2 - 1)
    (by linarith : 0 ≤ t)]

private lemma gaussian_integrable_rescaled {a c h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * (x * h - c) ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < a * h ^ 2)).comp_sub_right
    (c / h)).congr (Eventually.of_forall fun x ↦ ?_)
  field_simp [hh.ne']

private lemma gaussian_integral_rescaled {a c h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    (∫ x : ℝ, Real.exp (-a * (x * h - c) ^ 2)) = Real.sqrt (Real.pi / a) / h := by
  have heq : (fun x : ℝ ↦ Real.exp (-a * (x * h - c) ^ 2)) =
      fun x : ℝ ↦ Real.exp (-(a * h ^ 2) * (x - c / h) ^ 2) := by
    ext x; congr 1; field_simp [hh.ne']
  rw [heq, integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-(a * h ^ 2) * x ^ 2)) (c / h),
    integral_gaussian (a * h ^ 2), show Real.pi / (a * h ^ 2) = (Real.pi / a) / h ^ 2 by ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq hh.le]

private lemma gaussian_unimodal_left {a c h : ℝ} (ha : 0 < a) (hh : 0 < h) {x y : ℝ}
    (hxy : x ≤ y) (hyc : y ≤ c / h) :
    Real.exp (-a * (x * h - c) ^ 2) ≤ Real.exp (-a * (y * h - c) ^ 2) := by
  refine Real.exp_le_exp.mpr ?_
  have hyh : y * h ≤ c := (le_div_iff₀ hh).mp hyc
  have hxh : x * h ≤ y * h := mul_le_mul_of_nonneg_right hxy hh.le
  have hdiff : -a * (x * h - c) ^ 2 - -a * (y * h - c) ^ 2 =
      -a * ((y * h - x * h) * ((c - x * h) + (c - y * h))) := by ring
  have hpos : 0 ≤ a * ((y * h - x * h) * ((c - x * h) + (c - y * h))) :=
    mul_nonneg ha.le (mul_nonneg (sub_nonneg.mpr hxh) (by linarith))
  linarith

private lemma gaussian_unimodal_right {a c h : ℝ} (ha : 0 < a) (hh : 0 < h) {x y : ℝ}
    (hcx : c / h ≤ x) (hxy : x ≤ y) :
    Real.exp (-a * (y * h - c) ^ 2) ≤ Real.exp (-a * (x * h - c) ^ 2) := by
  refine Real.exp_le_exp.mpr ?_
  have hch : c ≤ x * h := (div_le_iff₀ hh).mp hcx
  have hxh : x * h ≤ y * h := mul_le_mul_of_nonneg_right hxy hh.le
  have hdiff : -a * (y * h - c) ^ 2 - -a * (x * h - c) ^ 2 =
      -a * ((y * h - x * h) * ((x * h - c) + (y * h - c))) := by ring
  have hpos : 0 ≤ a * ((y * h - x * h) * ((x * h - c) + (y * h - c))) :=
    mul_nonneg ha.le (mul_nonneg (sub_nonneg.mpr hxh) (by linarith))
  linarith

private lemma tendsto_Icc_int_atTop (m : ℤ) :
    Filter.Tendsto (fun N : ℕ ↦ Finset.Icc (m - (N : ℤ)) (m + (N : ℤ)))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup (fun k : ℤ ↦ (k - m).natAbs) + 1, fun N hN k hk ↦ ?_⟩
  have hle : ((k - m).natAbs : ℤ) ≤ (N : ℤ) := by
    exact_mod_cast (Finset.le_sup (f := fun j : ℤ ↦ (j - m).natAbs) hk).trans (by omega)
  have habs := abs_le.mp (by rw [Int.abs_eq_natAbs]; exact hle : |(k - m : ℤ)| ≤ (N : ℤ))
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma tendsto_Ioc_int_atTop (m : ℤ) :
    Filter.Tendsto (fun N : ℕ ↦ Finset.Ioc (m - (N : ℤ)) (m + (N : ℤ)))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup (fun k : ℤ ↦ (k - m).natAbs) + 1, fun N hN k hk ↦ ?_⟩
  have hle : ((k - m).natAbs : ℤ) < (N : ℤ) := by
    exact_mod_cast lt_of_le_of_lt (Finset.le_sup (f := fun j : ℤ ↦ (j - m).natAbs) hk)
      (by omega : s.sup (fun j : ℤ ↦ (j - m).natAbs) < N)
  have habs := abs_lt.mp (by rw [Int.abs_eq_natAbs]; exact hle : |(k - m : ℤ)| < (N : ℤ))
  exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩

/-- Summability of the shifted Gaussian lattice series `∑' n : ℤ, exp (-a * (n * h - c) ^ 2)`
for `a > 0`, `h > 0`. -/
theorem summable_exp_neg_mul_int_mul_sub_sq {a c h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    Summable (fun n : ℤ ↦ Real.exp (-a * ((n : ℝ) * h - c) ^ 2)) := by
  let F : ℝ → ℝ := fun x ↦ Real.exp (-a * (x * h - c) ^ 2)
  have hF_int : Integrable F := gaussian_integrable_rescaled ha hh
  have hI_sum : Summable (fun n : ℤ ↦ ∫ x in (n : ℝ)..(n : ℝ) + 1, F x) := by
    refine (hF_int.hasSum_intervalIntegral 0).summable.congr fun n ↦ ?_
    simp [zero_add]
  have hI_shift : Summable (fun n : ℤ ↦ ∫ x in ((n - 1 : ℤ) : ℝ)..((n - 1 : ℤ) : ℝ) + 1, F x) :=
    hI_sum.comp_injective (Equiv.subRight 1).injective
  let m : ℤ := Int.floor (c / h)
  have hm_le : (m : ℝ) ≤ c / h := Int.floor_le (c / h)
  have hm_lt : c / h < (m : ℝ) + 1 := Int.lt_floor_add_one (c / h)
  have hfin : Summable (fun n : ℤ ↦ if n = m ∨ n = m + 1 then (1 : ℝ) else 0) := by
    refine ((hasSum_ite_eq m (1 : ℝ)).summable.add
      (hasSum_ite_eq (m + 1) (1 : ℝ)).summable).congr fun n ↦ ?_
    by_cases h1 : n = m <;> by_cases h2 : n = m + 1 <;> simp [h1, h2]
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
    ((hI_sum.add hI_shift).add hfin)
  have hint_pos (k : ℤ) : 0 ≤ ∫ x in (k : ℝ)..(k : ℝ) + 1, F x :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
  have hint_le1 : F n ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ((n : ℝ) * h - c)]
  have hite_nn : (0 : ℝ) ≤ if n = m ∨ n = m + 1 then 1 else 0 := by split_ifs <;> norm_num
  by_cases hn_lt : n < m
  · have hle_c : (n : ℝ) + 1 ≤ c / h :=
      (by exact_mod_cast (by omega : n + 1 ≤ m) : (n : ℝ) + 1 ≤ m).trans hm_le
    have hmono : F n ≤ ∫ x in (n : ℝ)..(n : ℝ) + 1, F x := by
      rw [← show ∫ _x in (n : ℝ)..(n : ℝ) + 1, F n = F n by simp]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        hF_int.intervalIntegrable fun x hx ↦ gaussian_unimodal_left ha hh hx.1 (hx.2.trans hle_c)
    linarith [hint_pos (n - 1)]
  · by_cases hnm : n = m ∨ n = m + 1
    · have h1 : (if n = m ∨ n = m + 1 then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd hnm h
      rw [h1]; linarith [hint_pos n, hint_pos (n - 1)]
    · have hle_c : c / h ≤ ((n - 1 : ℤ) : ℝ) := by
        have hcast : ((m + 1 : ℤ) : ℝ) ≤ ((n - 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : m + 1 ≤ n - 1)
        push_cast at hcast ⊢; linarith
      have hmono : F n ≤ ∫ x in ((n - 1 : ℤ) : ℝ)..((n - 1 : ℤ) : ℝ) + 1, F x := by
        rw [← show ∫ _x in ((n - 1 : ℤ) : ℝ)..((n - 1 : ℤ) : ℝ) + 1, F n = F n by simp]
        exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          hF_int.intervalIntegrable fun x hx ↦
            gaussian_unimodal_right ha hh (hle_c.trans hx.1) (by push_cast at hx ⊢; linarith [hx.2])
      linarith [hint_pos n]

/-- Unimodal Gaussian Riemann-sum comparison (`a > 0`, `h > 0`):
`|h * ∑' n : ℤ, exp (-a * (n * h - c) ^ 2) - √(π / a)| ≤ 2 * h`. -/
theorem abs_mul_tsum_exp_neg_mul_sq_sub_sqrt_le {a c h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    |h * (∑' n : ℤ, Real.exp (-a * ((n : ℝ) * h - c) ^ 2)) - Real.sqrt (Real.pi / a)| ≤ 2 * h := by
  let F : ℝ → ℝ := fun x ↦ Real.exp (-a * (x * h - c) ^ 2)
  have hF_int : Integrable F := gaussian_integrable_rescaled ha hh
  have hF_sum : Summable (fun n : ℤ ↦ F n) := summable_exp_neg_mul_int_mul_sub_sq ha hh
  have hI_hasSum : HasSum (fun n : ℤ ↦ ∫ x in (n : ℝ)..(n : ℝ) + 1, F x) (∫ x : ℝ, F x) := by
    simpa [zero_add] using hF_int.hasSum_intervalIntegral 0
  let m : ℤ := Int.floor (c / h)
  have hm_le : (m : ℝ) ≤ c / h := Int.floor_le (c / h)
  have hm_lt : c / h < (m : ℝ) + 1 := Int.lt_floor_add_one (c / h)
  let L : ℤ → ℝ := fun n ↦ if n < m then F n else if n = m then 0 else F (n + 1)
  let U : ℤ → ℝ := fun n ↦ if n < m then F (n + 1) else if n = m then 1 else F n
  have hLU (n : ℤ) : L n ≤ (∫ x in (n : ℝ)..(n : ℝ) + 1, F x) ∧
      (∫ x in (n : ℝ)..(n : ℝ) + 1, F x) ≤ U n := by
    have hcast : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    by_cases hn_lt : n < m
    · have hle_c : (n : ℝ) + 1 ≤ c / h :=
        (by exact_mod_cast (by omega : n + 1 ≤ m) : (n : ℝ) + 1 ≤ m).trans hm_le
      have hlo : F n ≤ ∫ x in (n : ℝ)..(n : ℝ) + 1, F x := by
        rw [← show ∫ _x in (n : ℝ)..(n : ℝ) + 1, F n = F n by simp]
        exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          hF_int.intervalIntegrable fun x hx ↦ gaussian_unimodal_left ha hh hx.1 (hx.2.trans hle_c)
      have hhi : (∫ x in (n : ℝ)..(n : ℝ) + 1, F x) ≤ F ((n : ℝ) + 1) := by
        rw [← show ∫ _x in (n : ℝ)..(n : ℝ) + 1, F ((n : ℝ) + 1) = F ((n : ℝ) + 1) by simp]
        exact intervalIntegral.integral_mono_on (by linarith) hF_int.intervalIntegrable
          intervalIntegrable_const fun x hx ↦ gaussian_unimodal_left ha hh hx.2 hle_c
      simpa [L, U, hn_lt, hcast] using ⟨hlo, hhi⟩
    · by_cases hnm : n = m
      · subst hnm
        have hlo : 0 ≤ ∫ x in (m : ℝ)..(m : ℝ) + 1, F x :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
        have hhi : (∫ x in (m : ℝ)..(m : ℝ) + 1, F x) ≤ 1 := by
          have h1_int : (1 : ℝ) = ∫ _x in (m : ℝ)..(m : ℝ) + 1, (1 : ℝ) := by simp
          conv_rhs => rw [h1_int]
          refine intervalIntegral.integral_mono_on (by linarith) hF_int.intervalIntegrable
            intervalIntegrable_const fun x _ ↦ ?_
          rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (x * h - c)]
        simpa [L, U] using ⟨hlo, hhi⟩
      · have hge_c : c / h ≤ (n : ℝ) :=
          hm_lt.le.trans (by exact_mod_cast (by omega : m + 1 ≤ n) : (m : ℝ) + 1 ≤ n)
        have hlo : F ((n : ℝ) + 1) ≤ ∫ x in (n : ℝ)..(n : ℝ) + 1, F x := by
          rw [← show ∫ _x in (n : ℝ)..(n : ℝ) + 1, F ((n : ℝ) + 1) = F ((n : ℝ) + 1) by simp]
          exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            hF_int.intervalIntegrable fun x hx ↦
              gaussian_unimodal_right ha hh (hge_c.trans hx.1) hx.2
        have hhi : (∫ x in (n : ℝ)..(n : ℝ) + 1, F x) ≤ F n := by
          rw [← show ∫ _x in (n : ℝ)..(n : ℝ) + 1, F n = F n by simp]
          exact intervalIntegral.integral_mono_on (by linarith) hF_int.intervalIntegrable
            intervalIntegrable_const fun x hx ↦ gaussian_unimodal_right ha hh hge_c hx.1
        simpa [L, U, hn_lt, hnm, hcast] using ⟨hlo, hhi⟩
  have hsplit_cc (N : ℕ) : Finset.Icc (m - (N : ℤ)) (m + (N : ℤ)) =
      Finset.Ico (m - (N : ℤ)) m ∪ insert m (Finset.Ioc m (m + (N : ℤ))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_Ioc]; omega
  have hdisj_cc (N : ℕ) :
      Disjoint (Finset.Ico (m - (N : ℤ)) m) (insert m (Finset.Ioc m (m + (N : ℤ)))) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc] at hk1 hk2; omega
  have hU_sum (N : ℕ) :
      (∑ n ∈ Finset.Icc (m - (N : ℤ)) (m + (N : ℤ)), U n) =
        (∑ k ∈ Finset.Ioc (m - (N : ℤ)) (m + (N : ℤ)), F k) + 1 := by
    rw [hsplit_cc N, Finset.sum_union (hdisj_cc N), Finset.sum_insert (by simp)]
    have hs1 : (∑ n ∈ Finset.Ico (m - (N : ℤ)) m, U n) =
        ∑ k ∈ Finset.Ioc (m - (N : ℤ)) m, F k := by
      have heq1 : (∑ n ∈ Finset.Ico (m - (N : ℤ)) m, U n) =
          ∑ n ∈ Finset.Ico (m - (N : ℤ)) m, F (n + 1) :=
        Finset.sum_congr rfl fun n hn ↦ by simp [U, (Finset.mem_Ico.mp hn).2]
      rw [heq1]
      exact Finset.sum_bij (fun n _ ↦ n + 1)
        (fun n hn ↦ by rw [Finset.mem_Ico] at hn; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ by
          rw [Finset.mem_Ioc] at hk
          exact ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ by push_cast; rfl)
    have hs3 : (∑ n ∈ Finset.Ioc m (m + (N : ℤ)), U n) =
        ∑ k ∈ Finset.Ioc m (m + (N : ℤ)), F k :=
      Finset.sum_congr rfl fun n hn ↦ by
        have h := Finset.mem_Ioc.mp hn; simp [U, show ¬ n < m by omega, show n ≠ m by omega]
    have hIoc_split : Finset.Ioc (m - (N : ℤ)) (m + (N : ℤ)) =
        Finset.Ioc (m - (N : ℤ)) m ∪ Finset.Ioc m (m + (N : ℤ)) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj2 : Disjoint (Finset.Ioc (m - (N : ℤ)) m) (Finset.Ioc m (m + (N : ℤ))) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; rw [Finset.mem_Ioc] at hk1 hk2; omega
    rw [hs1, show U m = 1 by simp [U], hs3, hIoc_split, Finset.sum_union hdisj2]; ring
  have hL_sum (N : ℕ) (hN : 1 ≤ N) :
      (∑ k ∈ Finset.Icc (m - (N : ℤ)) (m + (N : ℤ)), F k) - F m - F (m + 1) ≤
        ∑ n ∈ Finset.Icc (m - (N : ℤ)) (m + (N : ℤ)), L n := by
    conv_rhs => rw [hsplit_cc N, Finset.sum_union (hdisj_cc N), Finset.sum_insert (by simp)]
    conv_lhs => rw [hsplit_cc N, Finset.sum_union (hdisj_cc N), Finset.sum_insert (by simp)]
    have hs1 : (∑ n ∈ Finset.Ico (m - (N : ℤ)) m, L n) =
        ∑ k ∈ Finset.Ico (m - (N : ℤ)) m, F k :=
      Finset.sum_congr rfl fun n hn ↦ by simp [L, (Finset.mem_Ico.mp hn).2]
    have hs3 : (∑ n ∈ Finset.Ioc m (m + (N : ℤ)), L n) =
        ∑ k ∈ Finset.Icc (m + 2) (m + (N : ℤ) + 1), F k := by
      have heq : (∑ n ∈ Finset.Ioc m (m + (N : ℤ)), L n) =
          ∑ n ∈ Finset.Ioc m (m + (N : ℤ)), F (n + 1) :=
        Finset.sum_congr rfl fun n hn ↦ by
          have h := Finset.mem_Ioc.mp hn; simp [L, show ¬ n < m by omega, show n ≠ m by omega]
      rw [heq]
      exact Finset.sum_bij (fun n _ ↦ n + 1)
        (fun n hn ↦ by rw [Finset.mem_Ioc] at hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ by push_cast; rfl)
    have hIoc_split : Finset.Ioc m (m + (N : ℤ)) =
        insert (m + 1) (Finset.Icc (m + 2) (m + (N : ℤ))) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]; omega
    have hIcc_split : Finset.Icc (m + 2) (m + (N : ℤ) + 1) =
        insert (m + (N : ℤ) + 1) (Finset.Icc (m + 2) (m + (N : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs1, show L m = 0 by simp [L], hs3, hIoc_split,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hIcc_split,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hnn : 0 ≤ F ((m + (N : ℤ) + 1 : ℤ) : ℝ) := (Real.exp_pos _).le
    have hcast1 : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    rw [hcast1]
    linarith
  have hI_lim := hI_hasSum.comp (tendsto_Icc_int_atTop m)
  have hF_Icc_lim := hF_sum.hasSum.comp (tendsto_Icc_int_atTop m)
  have hF_Ioc_lim := hF_sum.hasSum.comp (tendsto_Ioc_int_atTop m)
  have hupper_lim : ∫ x : ℝ, F x ≤ (∑' k : ℤ, F k) + 1 := by
    refine le_of_tendsto_of_tendsto hI_lim (hF_Ioc_lim.add tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    change (∑ b ∈ Finset.Icc (m - (N : ℤ)) (m + (N : ℤ)), ∫ x in (b : ℝ)..(b : ℝ) + 1, F x) ≤
      (∑ k ∈ Finset.Ioc (m - (N : ℤ)) (m + (N : ℤ)), F k) + 1
    rw [← hU_sum N]
    exact Finset.sum_le_sum fun n _ ↦ (hLU n).2
  have hlower_lim : (∑' k : ℤ, F k) - F m - F (m + 1) ≤ ∫ x : ℝ, F x := by
    refine le_of_tendsto_of_tendsto ((hF_Icc_lim.sub tendsto_const_nhds).sub tendsto_const_nhds)
      hI_lim ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hL_sum N hN).trans (Finset.sum_le_sum fun n _ ↦ (hLU n).1)
  have hFm : F m ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ((m : ℝ) * h - c)]
  have hFm1 : F (m + 1) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (((m + 1 : ℤ) : ℝ) * h - c)]
  have hdiff_abs : |(∑' k : ℤ, F k) - ∫ x : ℝ, F x| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsqrt_eq : h * (∫ x : ℝ, F x) = Real.sqrt (Real.pi / a) := by
    rw [gaussian_integral_rescaled ha hh]; field_simp [hh.ne']
  calc
    |h * (∑' n : ℤ, Real.exp (-a * ((n : ℝ) * h - c) ^ 2)) - Real.sqrt (Real.pi / a)|
        = |h * ((∑' n : ℤ, F n) - ∫ x : ℝ, F x)| := by rw [← hsqrt_eq, mul_sub]
    _ = h * |(∑' n : ℤ, F n) - ∫ x : ℝ, F x| := by rw [abs_mul, abs_of_pos hh]
    _ ≤ h * 2 := mul_le_mul_of_nonneg_left hdiff_abs hh.le
    _ = 2 * h := by ring

end Papers.arxiv_2411_16913
