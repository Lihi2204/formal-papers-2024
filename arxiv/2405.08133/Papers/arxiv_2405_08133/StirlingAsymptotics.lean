module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.RingTheory.Binomial

import PaperLib.Combinatorics.Analytic.SingularityTransfer
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative Stirling Bounds and Half-Integer Multichoose Asymptotics

Quantitative Robbins–Stirling upper bounds and `O(n^{-5/2})` error estimates for
`Ring.multichoose (-1 / 2 : ℝ) n`, used in the univariate Catalan logarithm example
`eg:Catalan` of `arXiv:2405.08133`, proved under standard Lean axioms.

## Main declarations

- `log_stirlingSeq_sub_log_sqrt_pi_nonneg`, `log_stirlingSeq_sub_log_sqrt_pi_le`:
  two-sided logarithmic Stirling bounds `0 ≤ log (stirlingSeq n) - log (√π) ≤ 1 / (12 n)`.
- `stirlingSeq_sub_sqrt_pi_isBigO`: `stirlingSeq n - √π = O(1 / n)`.
- `two_mul_choose_sub_asymptotic_isBigO`:
  `binom(2n, n) - 4^n / √(π n) = O(4^n n^{-3/2})`.
- `multichoose_neg_one_half_isBigO`:
  `Ring.multichoose (-1 / 2) n + (1 / (2 √π)) n^{-3/2} = O(n^{-5/2})`.
-/

public section

namespace Papers.arxiv_2405_08133

open Filter Topology
open scoped Nat Asymptotics

/-- For `n ≠ 0`, `log (√π) ≤ log (stirlingSeq n)`. -/
theorem log_stirlingSeq_sub_log_sqrt_pi_nonneg {n : ℕ} (hn : n ≠ 0) :
    0 ≤ Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) :=
  sub_nonneg.mpr
    (Real.log_le_log (Real.sqrt_pos.mpr Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hn))

/-- Quantitative Robbins–Stirling upper bound: for `n ≠ 0`,
`log (stirlingSeq n) - log (√π) ≤ 1 / (12 * n)`. -/
theorem log_stirlingSeq_sub_log_sqrt_pi_le {n : ℕ} (hn : n ≠ 0) :
    Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (n : ℝ)) := by
  have hfin : ∀ k : ℕ, Real.log (Stirling.stirlingSeq n) - 1 / (12 * (n : ℝ)) ≤
      Real.log (Stirling.stirlingSeq (n + k)) := by
    intro k
    let f : ℕ → ℝ := fun j ↦ Real.log (Stirling.stirlingSeq (n + j))
    let g : ℕ → ℝ := fun j ↦ 1 / (12 * ((n + j : ℕ) : ℝ))
    have hf : ∀ j ∈ Finset.range k, f j - f (j + 1) ≤ g j - g (j + 1) := by
      intro j _
      have hstep := Stirling.log_stirlingSeq_sdiff_le (n + j)
      have hnj_pos : (0 : ℝ) < (n + j : ℕ) := by positivity
      have hg_eq :
          1 / (12 * ((n + j : ℕ) : ℝ) * (((n + j : ℕ) : ℝ) + 1)) = g j - g (j + 1) := by
        dsimp [g]
        push_cast
        field_simp
        ring
      exact hstep.trans_eq hg_eq
    have hsum := Finset.sum_le_sum hf
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    have hgk_nn : 0 ≤ g k := by dsimp [g]; positivity
    dsimp [f, g] at hsum
    linarith
  have hadd : Tendsto (fun k : ℕ ↦ n + k) atTop atTop :=
    (tendsto_add_atTop_nat n).congr fun k ↦ add_comm k n
  have htend : Tendsto (fun k : ℕ ↦ Real.log (Stirling.stirlingSeq (n + k))) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hadd)
  have hlim := ge_of_tendsto htend (Eventually.of_forall hfin)
  linarith

/-- Quantitative Stirling sequence convergence rate: `stirlingSeq n - √π = O(1 / n)`. -/
theorem stirlingSeq_sub_sqrt_pi_isBigO :
    (fun n : ℕ ↦ Stirling.stirlingSeq n - Real.sqrt Real.pi) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt Real.pi / 6) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hpos_st : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact Stirling.stirlingSeq'_pos m
  have hpos_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set d : ℝ := Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi)
  have hd0 : 0 ≤ d := log_stirlingSeq_sub_log_sqrt_pi_nonneg hn0
  have hd_le : d ≤ 1 / (12 * (n : ℝ)) := log_stirlingSeq_sub_log_sqrt_pi_le hn0
  have hd_abs : |d| ≤ 1 := by
    rw [abs_of_nonneg hd0]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact hd_le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  have hexp_eq : Stirling.stirlingSeq n = Real.sqrt Real.pi * Real.exp d := by
    dsimp [d]
    rw [Real.exp_sub, Real.exp_log hpos_st, Real.exp_log hpos_pi]
    field_simp [hpos_pi.ne']
  have hdiff_eq :
      Stirling.stirlingSeq n - Real.sqrt Real.pi = Real.sqrt Real.pi * (Real.exp d - 1) := by
    rw [hexp_eq]; ring
  rw [Real.norm_eq_abs, hdiff_eq, abs_mul, abs_of_pos hpos_pi,
    Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  have hexp_bd : |Real.exp d - 1| ≤ 2 * (1 / (12 * (n : ℝ))) :=
    (Real.abs_exp_sub_one_le hd_abs).trans (by
      rw [abs_of_nonneg hd0]
      exact mul_le_mul_of_nonneg_left hd_le (by norm_num))
  calc Real.sqrt Real.pi * |Real.exp d - 1|
      ≤ Real.sqrt Real.pi * (2 * (1 / (12 * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hexp_bd hpos_pi.le
    _ = Real.sqrt Real.pi / 6 * (n : ℝ)⁻¹ := by ring

private lemma two_mul_choose_eq_stirling_ratio {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n).choose n : ℝ) =
      (Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2) *
        ((4 : ℝ) ^ n / Real.sqrt n) := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have h2n0 : 2 * n ≠ 0 := by omega
  have hchoose : ((2 * n).choose n : ℝ) * (n ! : ℝ) ^ 2 = ((2 * n)! : ℝ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial n n
    rw [show n + n = 2 * n by ring] at h
    exact_mod_cast (by nlinarith [h] : (2 * n).choose n * n ! ^ 2 = (2 * n)!)
  have hfac_st : ∀ m : ℕ, m ≠ 0 →
      (m ! : ℝ) =
        Stirling.stirlingSeq m * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    intro m hm
    rw [Stirling.stirlingSeq]
    have hden : Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
    field_simp [hden]
  have h2n_fac := hfac_st (2 * n) h2n0
  have hn_fac := hfac_st n hn0
  have hst_n_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact Stirling.stirlingSeq'_pos m
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_4n : Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) = 2 * Real.sqrt n := by
    push_cast
    rw [show 2 * (2 * (n : ℝ)) = 4 * (n : ℝ) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsqrt_2n_sq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have hpow_2n : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
      (4 : ℝ) ^ n * (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
    push_cast
    rw [show 2 * (n : ℝ) / Real.exp 1 = 2 * ((n : ℝ) / Real.exp 1) by ring,
      mul_pow, pow_mul (2 : ℝ) 2 n, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_mul]
    ring
  have hnf_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  apply mul_right_cancel₀ (pow_ne_zero 2 hnf_ne)
  rw [hchoose, h2n_fac, hn_fac, hsqrt_4n, hpow_2n]
  calc Stirling.stirlingSeq (2 * n) * (2 * Real.sqrt n) *
        ((4 : ℝ) ^ n * (((n : ℝ) / Real.exp 1) ^ n) ^ 2)
      = (Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2) *
          ((4 : ℝ) ^ n / Real.sqrt n) *
          (Stirling.stirlingSeq n ^ 2 * (Real.sqrt (2 * (n : ℝ)) ^ 2) *
            (((n : ℝ) / Real.exp 1) ^ n) ^ 2) := by
          rw [hsqrt_2n_sq]
          field_simp [hst_n_pos.ne', Real.sqrt_ne_zero'.mpr hn_pos]
          rw [Real.sq_sqrt hn_pos.le]
    _ = (Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2) *
          ((4 : ℝ) ^ n / Real.sqrt n) *
          (Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) *
            ((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
          ring

/-- Quantitative asymptotic for central binomial coefficients with `O(4^n n^{-3/2})` error. -/
theorem two_mul_choose_sub_asymptotic_isBigO :
    (fun n : ℕ ↦ ((2 * n).choose n : ℝ) - (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hst := stirlingSeq_sub_sqrt_pi_isBigO
  have hst2 : (fun n : ℕ ↦ Stirling.stirlingSeq (2 * n) - Real.sqrt Real.pi) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    have h2n_tend : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have hc := hst.comp_tendsto h2n_tend
    have hdiv : (fun n : ℕ ↦ ((2 * n : ℕ) : ℝ)⁻¹) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      refine Asymptotics.IsBigO.of_bound (1 / 2) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, Nat.abs_cast, Nat.abs_cast]
      push_cast
      have hn_pos : (0 : ℝ) < n := by positivity
      calc (2 * (n : ℝ))⁻¹ = (1 / 2) * (n : ℝ)⁻¹ := by ring
        _ ≤ (1 / 2) * (n : ℝ)⁻¹ := le_rfl
    exact (hc.congr_left fun _ ↦ rfl).trans hdiv
  have hrat : (fun n : ℕ ↦ Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2 -
      1 / Real.sqrt Real.pi) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    have hnum1 :
        (fun n : ℕ ↦ Real.sqrt Real.pi * (Stirling.stirlingSeq (2 * n) - Real.sqrt Real.pi))
          =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
      hst2.const_mul_left _
    have hbdd_sum : (fun n : ℕ ↦ Stirling.stirlingSeq n + Real.sqrt Real.pi) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound (Stirling.stirlingSeq 1 + Real.sqrt Real.pi) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      have hle : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
        rw [hm]
        exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
      have hpos : 0 < Stirling.stirlingSeq n := by rw [hm]; exact Stirling.stirlingSeq'_pos m
      rw [norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hnum2 : (fun n : ℕ ↦ (Stirling.stirlingSeq n + Real.sqrt Real.pi) *
        (Stirling.stirlingSeq n - Real.sqrt Real.pi)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      simpa using hbdd_sum.mul hst
    have hnum : (fun n : ℕ ↦ Real.sqrt Real.pi * Stirling.stirlingSeq (2 * n) -
        Stirling.stirlingSeq n ^ 2) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      have heq : (fun n : ℕ ↦ Real.sqrt Real.pi * Stirling.stirlingSeq (2 * n) -
          Stirling.stirlingSeq n ^ 2) = fun n ↦
          Real.sqrt Real.pi * (Stirling.stirlingSeq (2 * n) - Real.sqrt Real.pi) -
            (Stirling.stirlingSeq n + Real.sqrt Real.pi) *
              (Stirling.stirlingSeq n - Real.sqrt Real.pi) := by
        ext n
        ring
      rw [heq]
      exact hnum1.sub hnum2
    have hden_lb : ∀ᶠ n : ℕ in atTop,
        Real.pi * Real.sqrt Real.pi ≤ ‖Real.sqrt Real.pi * Stirling.stirlingSeq n ^ 2‖ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
      have hle := Stirling.sqrt_pi_le_stirlingSeq hn0
      have hpi_nn : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg Real.pi
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc Real.pi * Real.sqrt Real.pi = Real.sqrt Real.pi * (Real.sqrt Real.pi ^ 2) := by
            rw [Real.sq_sqrt Real.pi_pos.le]; ring
        _ ≤ Real.sqrt Real.pi * Stirling.stirlingSeq n ^ 2 := by gcongr
    obtain ⟨C, hC_nn, hC_bd⟩ := hnum.exists_nonneg
    refine Asymptotics.IsBigO.of_bound (C / (Real.pi * Real.sqrt Real.pi)) ?_
    filter_upwards [hC_bd.bound, hden_lb, eventually_ge_atTop 1] with n hcn hden hn
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hst_pos : 0 < Stirling.stirlingSeq n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      exact Stirling.stirlingSeq'_pos m
    have hden_pos : 0 < Real.pi * Real.sqrt Real.pi := mul_pos Real.pi_pos hpi_pos
    have hrat_eq :
        Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2 - 1 / Real.sqrt Real.pi =
          (Real.sqrt Real.pi * Stirling.stirlingSeq (2 * n) - Stirling.stirlingSeq n ^ 2) /
            (Real.sqrt Real.pi * Stirling.stirlingSeq n ^ 2) := by
      field_simp [hpi_pos.ne', hst_pos.ne']
    rw [hrat_eq, norm_div]
    calc ‖Real.sqrt Real.pi * Stirling.stirlingSeq (2 * n) - Stirling.stirlingSeq n ^ 2‖ /
          ‖Real.sqrt Real.pi * Stirling.stirlingSeq n ^ 2‖
        ≤ (C * ‖(n : ℝ)⁻¹‖) / (Real.pi * Real.sqrt Real.pi) :=
          div_le_div₀ (by positivity) hcn hden_pos hden
      _ = (C / (Real.pi * Real.sqrt Real.pi)) * ‖(n : ℝ)⁻¹‖ := by ring
  obtain ⟨C, hC_nn, hC_bd⟩ := hrat.exists_nonneg
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC_bd.bound, eventually_ge_atTop 1] with n hn hge1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hchoose := two_mul_choose_eq_stirling_ratio hge1
  have hsqrt_pi_n : Real.sqrt (Real.pi * (n : ℝ)) = Real.sqrt Real.pi * Real.sqrt n :=
    Real.sqrt_mul Real.pi_pos.le _
  have heq : ((2 * n).choose n : ℝ) - (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) =
      (Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2 - 1 / Real.sqrt Real.pi) *
        ((4 : ℝ) ^ n / Real.sqrt n) := by
    rw [hchoose, hsqrt_pi_n]; ring
  have hfac_eq : ‖(n : ℝ)⁻¹‖ * ‖(4 : ℝ) ^ n / Real.sqrt n‖ =
      ‖(4 : ℝ) ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn_pos), abs_of_pos (by positivity), abs_of_pos (by positivity),
      Real.sqrt_eq_rpow]
    have hmul_rpow :
        (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    calc (n : ℝ)⁻¹ * ((4 : ℝ) ^ n / (n : ℝ) ^ (1 / 2 : ℝ))
        = (4 : ℝ) ^ n * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.rpow_neg_one, Real.rpow_neg hn_pos.le]; ring
      _ = (4 : ℝ) ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hmul_rpow]
  rw [heq, norm_mul, ← hfac_eq]
  calc ‖Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2 - 1 / Real.sqrt Real.pi‖ *
        ‖(4 : ℝ) ^ n / Real.sqrt n‖
      ≤ (C * ‖(n : ℝ)⁻¹‖) * ‖(4 : ℝ) ^ n / Real.sqrt n‖ :=
        mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    _ = C * (‖(n : ℝ)⁻¹‖ * ‖(4 : ℝ) ^ n / Real.sqrt n‖) := by ring

private lemma multichoose_neg_half_eq_choose {n : ℕ} (hn : 1 ≤ n) :
    Ring.multichoose (-(1 / 2 : ℝ)) n =
      -((2 * n).choose n : ℝ) / ((2 * (n : ℝ) - 1) * (4 : ℝ) ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hk1 : Ring.multichoose (-(1 / 2 : ℝ)) (k + 1) =
      (-(1 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ)) * Ring.multichoose (1 / 2 : ℝ) k := by
    rw [Ring.multichoose_eq_prod_range_div_factorial, Ring.multichoose_eq_prod_range_div_factorial,
      Finset.prod_range_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_zero, add_zero]
    have hprod : (∏ x ∈ Finset.range k, (-(1 / 2 : ℝ) + ((x + 1 : ℕ) : ℝ))) =
        ∏ x ∈ Finset.range k, ((1 / 2 : ℝ) + (x : ℝ)) := by
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      push_cast; ring
    rw [hprod]
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hk_ne, hkf]
  have hcb_k : (4 : ℝ) ^ k * Ring.multichoose (1 / 2 : ℝ) k = ((2 * k).choose k : ℝ) := by
    rw [← Nat.cast_two_mul_choose_eq_four_pow_mul_multichoose]
  have hstep : ((k + 1 : ℕ) : ℝ) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
    have hs := Nat.succ_mul_centralBinom_succ k
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hs
    exact_mod_cast hs
  have h2k1 : (2 * ((k + 1 : ℕ) : ℝ) - 1) = 2 * (k : ℝ) + 1 := by push_cast; ring
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2k1_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  rw [hk1, h2k1, pow_succ]
  rw [← hcb_k] at hstep
  apply mul_left_cancel₀ h2k1_ne
  apply mul_left_cancel₀ hk_ne
  have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
  calc ((k + 1 : ℕ) : ℝ) * ((2 * (k : ℝ) + 1) *
        (-(1 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) * Ring.multichoose (1 / 2 : ℝ) k))
      = -(1 / 2 : ℝ) * (2 * (k : ℝ) + 1) * Ring.multichoose (1 / 2 : ℝ) k := by
        field_simp [hk_ne]
    _ = -((4 : ℝ) ^ k * (2 * (2 * (k : ℝ) + 1) * Ring.multichoose (1 / 2 : ℝ) k)) /
          (4 * (4 : ℝ) ^ k) := by
        field_simp [h4k]; ring
    _ = -((2 * (2 * (k : ℝ) + 1) * ((4 : ℝ) ^ k * Ring.multichoose (1 / 2 : ℝ) k))) /
          (4 * (4 : ℝ) ^ k) := by ring
    _ = -(((k + 1 : ℕ) : ℝ) * ((2 * (k + 1)).choose (k + 1) : ℝ)) / (4 * (4 : ℝ) ^ k) := by
        rw [hstep]
    _ = ((k + 1 : ℕ) : ℝ) * ((2 * (k : ℝ) + 1) *
          (-((2 * (k + 1)).choose (k + 1) : ℝ) / ((2 * (k : ℝ) + 1) * ((4 : ℝ) ^ k * 4)))) := by
        field_simp [h2k1_ne, h4k]

/-- Quantitative half-integer multichoose asymptotic:
`Ring.multichoose (-1 / 2) n = - (1 / (2 √π)) * n ^ (-3 / 2) + O(n ^ (-5 / 2))`. -/
theorem multichoose_neg_one_half_isBigO :
    (fun n : ℕ ↦ Ring.multichoose (-(1 / 2 : ℝ)) n +
      (1 / (2 * Real.sqrt Real.pi)) * (n : ℝ) ^ (-(3 / 2 : ℝ))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  obtain ⟨C, hC_nn, hC_bd⟩ := two_mul_choose_sub_asymptotic_isBigO.exists_nonneg
  refine Asymptotics.IsBigO.of_bound (C + 1 / (2 * Real.sqrt Real.pi)) ?_
  filter_upwards [hC_bd.bound, eventually_ge_atTop 1] with n hcn hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2n1 : (n : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := hn_pos.trans_le h2n1
  have hmc := multichoose_neg_half_eq_choose hn
  let A : ℝ := ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n
  let B : ℝ := 1 / Real.sqrt (Real.pi * (n : ℝ))
  have hAB_norm : |B - A| ≤ C * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have heq :
        B - A = -(((2 * n).choose n : ℝ) - (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) /
          (4 : ℝ) ^ n := by
      dsimp [A, B]; field_simp [h4n_pos.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_pos h4n_pos]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos h4n_pos (Real.rpow_pos_of_pos hn_pos _))] at hcn
    calc |((2 * n).choose n : ℝ) - (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))| / (4 : ℝ) ^ n
        ≤ (C * ((4 : ℝ) ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ)))) / (4 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hcn h4n_pos.le
      _ = C * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by field_simp [h4n_pos.ne']
  have hB_eq :
      (1 / (2 * Real.sqrt Real.pi)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) = B / (2 * (n : ℝ)) := by
    dsimp [B]
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow (n : ℝ), Real.rpow_neg hn_pos.le]
    have hn32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
    rw [hn32]
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, hn_pos.ne',
      (Real.rpow_pos_of_pos hn_pos _).ne']
  have hsplit : Ring.multichoose (-(1 / 2 : ℝ)) n +
      (1 / (2 * Real.sqrt Real.pi)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) =
      (B - A) / (2 * (n : ℝ) - 1) - B / (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) := by
    rw [hmc, hB_eq]
    dsimp [A, B]
    field_simp [h2n1_pos.ne', hn_pos.ne']
    ring
  have h52 : (n : ℝ) ^ (-(5 / 2 : ℝ)) = (n : ℝ) ^ (-(3 / 2 : ℝ)) / (n : ℝ) := by
    rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hn_pos.le]
    have hsum : (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) := by
      rw [← Real.rpow_add_one' hn_pos.le (by norm_num)]; norm_num
    rw [hsum, mul_inv]
    ring
  have hB_52 : B / (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) ≤
      (1 / (2 * Real.sqrt Real.pi)) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have h1 : B / (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) ≤ B / (2 * (n : ℝ) * (n : ℝ)) :=
      div_le_div_of_nonneg_left hB_nn (by positivity)
        (mul_le_mul_of_nonneg_left h2n1 (by positivity))
    refine h1.trans_eq ?_
    have hn_rpow : (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1' : (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) =
          (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by simp
      rw [h1', ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      norm_num
    dsimp [B]
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow (n : ℝ), Real.rpow_neg hn_pos.le, hn_rpow]
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, hn_pos.ne',
      (Real.rpow_pos_of_pos hn_pos _).ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hn_pos (-(5 / 2 : ℝ))), hsplit]
  have hB_div_nn : 0 ≤ B / (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) := by dsimp [B]; positivity
  calc |((B - A) / (2 * (n : ℝ) - 1)) - B / (2 * (n : ℝ) * (2 * (n : ℝ) - 1))|
      ≤ |(B - A) / (2 * (n : ℝ) - 1)| + |B / (2 * (n : ℝ) * (2 * (n : ℝ) - 1))| :=
        abs_sub _ _
    _ = |B - A| / (2 * (n : ℝ) - 1) + B / (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) := by
        rw [abs_div, abs_of_pos h2n1_pos, abs_of_nonneg hB_div_nn]
    _ ≤ (C * (n : ℝ) ^ (-(3 / 2 : ℝ))) / (n : ℝ) +
          (1 / (2 * Real.sqrt Real.pi)) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
        refine add_le_add ?_ hB_52
        exact div_le_div₀ (by positivity) hAB_norm hn_pos h2n1
    _ = (C + 1 / (2 * Real.sqrt Real.pi)) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
        rw [h52]; ring

end Papers.arxiv_2405_08133
