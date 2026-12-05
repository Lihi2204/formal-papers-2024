module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis Aponte, Lourival Lima, José Sanabria,
   "The property $(E_A)$ and local spectral theory", arXiv:2402.10170 (v1),
   https://arxiv.org/abs/2402.10170v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Beta-Product Asymptotics for Shifted Ratios

This auxiliary module provides uniform Gamma/Beta-ratio bounds for finite products of the form
$\prod_{i=a}^{b-1} |i + z| / i$ and $\prod_{i=a}^{b-1} i / |i + z|$, used to verify the
weighted Schur hypotheses for the lower- and upper-triangular resolvent kernels of the discrete
Cesàro operator.

## Main declarations

* `Papers.arxiv_2402_10170.prod_Ico_norm_add_div_le`:
  $\prod_{i=a}^{b-1} |i + z| / i \le C b^{\mathrm{Re}(z)} a^{-\mathrm{Re}(z)}$.
* `Papers.arxiv_2402_10170.prod_Ico_norm_div_add_le`:
  $\prod_{i=a}^{b-1} i / |i + z| \le C b^{-\mathrm{Re}(z)} a^{\mathrm{Re}(z)}$ when $i + z \neq 0$
  for all $i \ge 1$.
* `Papers.arxiv_2402_10170.cesaroPole_partialSum_and_norm_le`: binomial growth and coordinate
  lower bound at integer poles $\mu = (m + 1)^{-1}$ of the Cesàro recurrence.

## Source correspondence

* `main.tex`, Example 3.4 (`\label{ejem11}`, lines 349–370):
  kernel decay and pole growth estimates for the spectrum and Fredholm theory of $C_p$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset
open scoped BigOperators

namespace Papers.arxiv_2402_10170

private lemma log_succ_div_eq_inv_add_rem {m : ℕ} (hm : 0 < m) :
    Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≥ (m : ℝ)⁻¹ - ((m : ℝ) ^ 2)⁻¹ := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1m : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
      (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 := Real.log_le_sub_one_of_pos h1m
  have hneg : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
      -Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    rw [← Real.log_inv, inv_div]
  have hsub : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = (((m + 1 : ℕ) : ℝ))⁻¹ := by
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hm1]
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
    ring
  have hdiff : (m : ℝ)⁻¹ - (((m + 1 : ℕ) : ℝ))⁻¹ ≤ ((m : ℝ) ^ 2)⁻¹ := by
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hm1]
    have hcalc : (m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹ = ((m : ℝ) * ((m : ℝ) + 1))⁻¹ := by
      field_simp [hm0.ne', show (m : ℝ) + 1 ≠ 0 by positivity]
      ring
    rw [hcalc, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith
  linarith

private lemma rpow_div_rpow_eq_prod_step {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    (b : ℝ) ^ c / (a : ℝ) ^ c = ∏ i ∈ Finset.Ico a b, (((i + 1 : ℕ) : ℝ) / (i : ℝ)) ^ c := by
  have hprod : ∏ i ∈ Finset.Ico a b, (((i + 1 : ℕ) : ℝ) ^ c / (i : ℝ) ^ c) =
      (b : ℝ) ^ c / (a : ℝ) ^ c := by
    induction b, hab using Nat.le_induction with
    | base =>
      have ha_ne : (a : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ha) c).ne'
      simp [div_self ha_ne]
    | succ k hk ih =>
      rw [Finset.prod_Ico_succ_top hk, ih]
      have hk_ne : (k : ℝ) ^ c ≠ 0 :=
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le ha hk)) c).ne'
      have ha_ne : (a : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ha) c).ne'
      field_simp [hk_ne, ha_ne]
  rw [← hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

private lemma complex_norm_add_div_bound (z : ℂ) {r : ℝ} (hr : ‖z‖ ≤ r / 2) (hr0 : 0 < r) :
    ‖((1 : ℂ) + z / (r : ℂ))‖ ≤
      ((1 : ℝ) + z.re / r) * Real.exp ((2 * ‖z‖ ^ 2) / r ^ 2) := by
  have hnormsq : ‖((1 : ℂ) + z / (r : ℂ))‖ ^ 2 =
      (1 + z.re / r) ^ 2 + (z.im / r) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      zero_add, Complex.div_ofReal_re, Complex.div_ofReal_im]
    ring
  have hre_pos : 1 / 2 ≤ 1 + z.re / r := by
    have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have h2 : -‖z‖ ≤ z.re := by linarith [neg_abs_le z.re]
    have h3 : -(r / 2) ≤ z.re := by linarith
    have h4 : -(1 / 2 : ℝ) ≤ z.re / r := by
      rw [le_div_iff₀ hr0]
      linarith
    linarith
  have hre0 : 0 < 1 + z.re / r := by linarith
  have him_sq : (z.im / r) ^ 2 ≤ ‖z‖ ^ 2 / r ^ 2 := by
    rw [div_pow]
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have h2 : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs z.im]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact div_le_div_of_nonneg_right h2 (sq_nonneg r)
  have hratio : ((1 + z.re / r) ^ 2 + (z.im / r) ^ 2) / (1 + z.re / r) ^ 2 ≤
      1 + (4 * ‖z‖ ^ 2) / r ^ 2 := by
    have hsq : (1 / 4 : ℝ) ≤ (1 + z.re / r) ^ 2 := by nlinarith
    rw [add_div, div_self (by positivity), add_le_add_iff_left,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (z.im / r) ^ 2 * r ^ 2 ≤ (‖z‖ ^ 2 / r ^ 2) * r ^ 2 :=
        mul_le_mul_of_nonneg_right him_sq (sq_nonneg r)
      _ = ‖z‖ ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hr0.ne')
      _ ≤ 4 * ‖z‖ ^ 2 * (1 + z.re / r) ^ 2 := by nlinarith [sq_nonneg ‖z‖]
  have hsq_le : ‖((1 : ℂ) + z / (r : ℂ))‖ ^ 2 ≤
      ((1 + z.re / r) * Real.exp ((2 * ‖z‖ ^ 2) / r ^ 2)) ^ 2 := by
    rw [hnormsq, mul_pow, ← Real.exp_nat_mul]
    have h1 : 1 + 4 * ‖z‖ ^ 2 / r ^ 2 ≤ Real.exp ((2 : ℕ) * (2 * ‖z‖ ^ 2 / r ^ 2)) := by
      have hexp := Real.add_one_le_exp (4 * ‖z‖ ^ 2 / r ^ 2)
      have h2 : (2 : ℕ) * (2 * ‖z‖ ^ 2 / r ^ 2) = 4 * ‖z‖ ^ 2 / r ^ 2 := by push_cast; ring
      rw [h2]
      linarith
    have h2 : ((1 + z.re / r) ^ 2 + (z.im / r) ^ 2) ≤
        (1 + z.re / r) ^ 2 * (1 + 4 * ‖z‖ ^ 2 / r ^ 2) := by
      have := mul_le_mul_of_nonneg_left hratio (sq_nonneg (1 + z.re / r))
      rwa [mul_div_cancel₀ _ (pow_ne_zero 2 hre0.ne')] at this
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 + z.re / r)))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

private lemma complex_inv_norm_add_div_bound (z : ℂ) {r : ℝ} (hr : ‖z‖ ≤ r / 2) (hr0 : 0 < r) :
    (‖((1 : ℂ) + z / (r : ℂ))‖)⁻¹ ≤
      ((1 : ℝ) + (-z.re) / r) * Real.exp ((2 * ‖z‖ ^ 2 + 4 * |z.re| ^ 2) / r ^ 2) := by
  have hre_ge : 1 / 2 ≤ 1 + z.re / r := by
    have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have h2 : -‖z‖ ≤ z.re := by linarith [neg_abs_le z.re]
    have h3 : -(r / 2) ≤ z.re := by linarith
    have h4 : -(1 / 2 : ℝ) ≤ z.re / r := by rw [le_div_iff₀ hr0]; linarith
    linarith
  have hre_neg_ge : 1 / 2 ≤ 1 + (-z.re) / r := by
    have h1 : z.re ≤ |z.re| := le_abs_self z.re
    have h2 : z.re ≤ ‖z‖ := h1.trans (Complex.abs_re_le_norm z)
    have h3 : z.re ≤ r / 2 := h2.trans hr
    have h4 : -(1 / 2 : ℝ) ≤ (-z.re) / r := by
      rw [le_div_iff₀ hr0]
      linarith
    linarith
  have hnorm_ge : 1 + z.re / r ≤ ‖((1 : ℂ) + z / (r : ℂ))‖ := by
    have hre_eq : (((1 : ℂ) + z / (r : ℂ))).re = 1 + z.re / r := by simp
    rw [← hre_eq]
    exact Complex.re_le_norm _
  have hre_pos : 0 < 1 + z.re / r := by linarith
  have hinv_re : (1 + z.re / r)⁻¹ ≤ (1 + (-z.re) / r) * (1 + 2 * (z.re / r) ^ 2) := by
    rw [inv_le_iff_one_le_mul₀ hre_pos]
    have hid : (1 + (-z.re) / r) * (1 + 2 * (z.re / r) ^ 2) * (1 + z.re / r) =
        (1 - (z.re / r) ^ 2) * (1 + 2 * (z.re / r) ^ 2) := by ring
    rw [hid]
    have hsq_le : (z.re / r) ^ 2 ≤ 1 / 4 := by
      have habs : |z.re / r| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
        linarith [Complex.abs_re_le_norm z]
      rw [← sq_abs (z.re / r)]
      nlinarith [abs_nonneg (z.re / r)]
    nlinarith [sq_nonneg (z.re / r)]
  have hexp1 : 1 + 2 * (z.re / r) ^ 2 ≤ Real.exp (2 * |z.re| ^ 2 / r ^ 2) := by
    have h := Real.add_one_le_exp (2 * |z.re| ^ 2 / r ^ 2)
    have hsq : 2 * (z.re / r) ^ 2 = 2 * |z.re| ^ 2 / r ^ 2 := by rw [div_pow, sq_abs, mul_div_assoc]
    linarith
  have hre_inv : (‖((1 : ℂ) + z / (r : ℂ))‖)⁻¹ ≤ (1 + z.re / r)⁻¹ :=
    inv_anti₀ hre_pos hnorm_ge
  have hexp_ge : 1 ≤ Real.exp ((2 * ‖z‖ ^ 2 + 2 * |z.re| ^ 2) / r ^ 2) :=
    Real.one_le_exp (by positivity)
  calc
    (‖((1 : ℂ) + z / (r : ℂ))‖)⁻¹ ≤ (1 + z.re / r)⁻¹ := hre_inv
    _ ≤ (1 + (-z.re) / r) * (1 + 2 * (z.re / r) ^ 2) := hinv_re
    _ ≤ (1 + (-z.re) / r) * Real.exp (2 * |z.re| ^ 2 / r ^ 2) := by
        gcongr
    _ ≤ (1 + (-z.re) / r) * (Real.exp (2 * |z.re| ^ 2 / r ^ 2) *
          Real.exp ((2 * ‖z‖ ^ 2 + 2 * |z.re| ^ 2) / r ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos (2 * |z.re| ^ 2 / r ^ 2)).le
        rw [mul_one] at this
        exact mul_le_mul_of_nonneg_left this (by linarith)
    _ = ((1 : ℝ) + (-z.re) / r) * Real.exp ((2 * ‖z‖ ^ 2 + 4 * |z.re| ^ 2) / r ^ 2) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma real_one_add_div_le_rpow_succ {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : |t| ≤ (m : ℝ) / 2) :
    1 + t / (m : ℝ) ≤
      (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ t * Real.exp ((|t| + t ^ 2) / (m : ℝ) ^ 2) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1t : 0 < 1 + t / (m : ℝ) := by
    have : -((m : ℝ) / 2) ≤ t := by linarith [neg_abs_le t]
    have : -(1 / 2 : ℝ) ≤ t / (m : ℝ) := by rw [le_div_iff₀ hm0]; linarith
    linarith
  have hlog_lhs : Real.log (1 + t / (m : ℝ)) ≤ t / (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos h1t]
  have hlog_step : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≥ (m : ℝ)⁻¹ - ((m : ℝ) ^ 2)⁻¹ :=
    log_succ_div_eq_inv_add_rem hm
  have hlog_step_upper : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ (m : ℝ)⁻¹ := by
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / (m : ℝ) by positivity)
    have hcalc : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = (m : ℝ)⁻¹ := by
      have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hm1]
      field_simp [hm0.ne']
      ring
    linarith
  have hlog_rhs : t / (m : ℝ) - |t| / (m : ℝ) ^ 2 ≤
      t * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    rcases le_or_gt 0 t with ht0 | ht0
    · have : t * ((m : ℝ)⁻¹ - ((m : ℝ) ^ 2)⁻¹) ≤ t * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_step ht0
      rw [abs_of_nonneg ht0]
      linarith [show t * ((m : ℝ)⁻¹ - ((m : ℝ) ^ 2)⁻¹) = t / (m : ℝ) - t / (m : ℝ) ^ 2 by ring]
    · have : t * (m : ℝ)⁻¹ ≤ t * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) :=
        mul_le_mul_of_nonpos_left hlog_step_upper ht0.le
      have hsub : 0 ≤ |t| / (m : ℝ) ^ 2 := by positivity
      linarith [show t * (m : ℝ)⁻¹ = t / (m : ℝ) by ring]
  have hlog_bound :
      Real.log (1 + t / (m : ℝ)) ≤
        t * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) + (|t| + t ^ 2) / (m : ℝ) ^ 2 := by
    have hsq : 0 ≤ t ^ 2 / (m : ℝ) ^ 2 := by positivity
    linarith [show (|t| + t ^ 2) / (m : ℝ) ^ 2 = |t| / (m : ℝ) ^ 2 + t ^ 2 / (m : ℝ) ^ 2 by ring]
  have hexp_bound := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log h1t, Real.exp_add] at hexp_bound
  rwa [Real.rpow_def_of_pos (by positivity), mul_comm (Real.log _)]

private lemma tail_inv_sq_summable : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  have h : Summable (fun j : ℕ ↦ (((j : ℝ) ^ 2)⁻¹)) := by
    simpa only [Real.rpow_two] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
  exact h.comp_injective Nat.succ_injective

private lemma sum_Ico_inv_sq_le_tsum (a b : ℕ) (ha : 0 < a) :
    ∑ i ∈ Finset.Ico a b, ((i : ℝ) ^ 2)⁻¹ ≤ ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  let f : ℕ → ℝ := fun j ↦ (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hf_sum : Summable f := tail_inv_sq_summable
  have hsub : ∑ i ∈ Finset.Ico a b, ((i : ℝ) ^ 2)⁻¹ =
      ∑ j ∈ (Finset.Ico a b).image (· - 1), f j := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      dsimp [f]
      congr 2
      have h1 : i - 1 + 1 = i := Nat.sub_add_cancel (lt_of_lt_of_le ha hi.1)
      exact_mod_cast h1.symm
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_coe, Finset.mem_Ico] at hi₁ hi₂
      have h1 : 1 ≤ i₁ := lt_of_lt_of_le ha hi₁.1
      have h2 : 1 ≤ i₂ := lt_of_lt_of_le ha hi₂.1
      have heq : i₁ - 1 = i₂ - 1 := h
      omega
  rw [hsub]
  exact hf_sum.sum_le_tsum _ fun _ _ ↦ by positivity

private lemma prod_Ico_head_le_of_le {f : ℕ → ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀) {B : ℝ} (hB : 1 ≤ B)
    (t : ℝ) (hf_nn : ∀ i, 0 < i → 0 ≤ f i) (hf_head : ∀ i ∈ Finset.Ico 1 N₀, f i ≤ B)
    {a m₀ : ℕ} (ha : 0 < a) (ham : a ≤ m₀) (hm_or : m₀ ≤ a ∨ m₀ ≤ N₀) :
    ∏ i ∈ Finset.Ico a m₀, f i ≤
      B ^ N₀ * ((N₀ : ℝ) ^ |t| * ((m₀ : ℝ) ^ t * (a : ℝ) ^ (-t))) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  rcases hm_or with hfull | hm_le_N
  · have hmeq : m₀ = a := le_antisymm hfull ham
    rw [hmeq, Finset.Ico_self, Finset.prod_empty]
    have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hcancel : (a : ℝ) ^ t * (a : ℝ) ^ (-t) = 1 := by
      rw [← Real.rpow_add ha0, add_neg_cancel, Real.rpow_zero]
    rw [hcancel, mul_one]
    have hpowB : 1 ≤ B ^ N₀ := one_le_pow₀ hB
    have hN1 : (1 : ℝ) ≤ (N₀ : ℝ) ^ |t| :=
      Real.one_le_rpow (by exact_mod_cast hN₀) (abs_nonneg _)
    nlinarith
  · have hm₀_pos : 0 < m₀ := lt_of_lt_of_le ha ham
    have hsub : Finset.Ico a m₀ ⊆ Finset.Ico 1 N₀ :=
      Finset.Ico_subset_Ico (by omega) hm_le_N
    have hprod_le : ∏ i ∈ Finset.Ico a m₀, f i ≤ B ^ N₀ := by
      calc
        ∏ i ∈ Finset.Ico a m₀, f i
          ≤ ∏ _ ∈ Finset.Ico a m₀, B :=
            Finset.prod_le_prod₀
              (fun i hi ↦ hf_nn i (lt_of_lt_of_le ha (Finset.mem_Ico.mp hi).1))
              fun i hi ↦ hf_head i (hsub hi)
        _ = B ^ (m₀ - a) := by simp
        _ ≤ B ^ N₀ := pow_le_pow_right₀ hB (by omega)
    have hpow_ge : 1 ≤ (N₀ : ℝ) ^ |t| * ((m₀ : ℝ) ^ t * (a : ℝ) ^ (-t)) := by
      have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
      have hm0 : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀_pos
      have hm_le_N' : (m₀ : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hm_le_N
      have ha_ge1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
      rcases le_or_gt 0 t with ht | ht
      · have hm_ge_a : (a : ℝ) ^ t ≤ (m₀ : ℝ) ^ t :=
          Real.rpow_le_rpow ha0.le (Nat.cast_le.mpr ham) ht
        have hmul : 1 ≤ (m₀ : ℝ) ^ t * (a : ℝ) ^ (-t) := by
          rw [Real.rpow_neg ha0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos ha0 _)]
          exact hm_ge_a
        have hN1 : (1 : ℝ) ≤ (N₀ : ℝ) ^ |t| :=
          Real.one_le_rpow (by exact_mod_cast hN₀) (abs_nonneg _)
        nlinarith [show 0 ≤ (m₀ : ℝ) ^ t * (a : ℝ) ^ (-t) by positivity]
      · have hneg : 0 < -t := neg_pos.mpr ht
        rw [abs_of_neg ht, show (m₀ : ℝ) ^ t = ((m₀ : ℝ) ^ (-t))⁻¹ by
          rw [← Real.rpow_neg hm0.le, neg_neg]]
        have ha1 : (1 : ℝ) ≤ (a : ℝ) ^ (-t) := Real.one_le_rpow ha_ge1 hneg.le
        have hmN : (m₀ : ℝ) ^ (-t) ≤ (N₀ : ℝ) ^ (-t) :=
          Real.rpow_le_rpow hm0.le hm_le_N' hneg.le
        have hinv : 1 ≤ (N₀ : ℝ) ^ (-t) * ((m₀ : ℝ) ^ (-t))⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hm0 _)]
          exact hmN
        simpa [mul_assoc] using one_le_mul_of_one_le_of_one_le hinv ha1
    calc
      ∏ i ∈ Finset.Ico a m₀, f i ≤ B ^ N₀ := hprod_le
      _ = B ^ N₀ * 1 := (mul_one _).symm
      _ ≤ B ^ N₀ * ((N₀ : ℝ) ^ |t| * ((m₀ : ℝ) ^ t * (a : ℝ) ^ (-t))) :=
          mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg hB0 _)

private lemma prod_Ico_le_of_tail_rpow_bound {f : ℕ → ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀)
    {B : ℝ} (hB : 1 ≤ B) (t : ℝ) {A : ℝ} (hA : 0 ≤ A) (hf_nn : ∀ i, 0 < i → 0 ≤ f i)
    (hf_head : ∀ i ∈ Finset.Ico 1 N₀, f i ≤ B)
    (hf_tail : ∀ i, N₀ ≤ i →
      f i ≤ (((i + 1 : ℕ) : ℝ) / (i : ℝ)) ^ t * Real.exp (A * ((i : ℝ) ^ 2)⁻¹)) :
    ∃ C ≥ 0, ∀ a b : ℕ, 0 < a → a ≤ b →
      ∏ i ∈ Finset.Ico a b, f i ≤ C * ((b : ℝ) ^ t * (a : ℝ) ^ (-t)) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  let S2 : ℝ := ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹
  let K : ℝ := B ^ N₀ * (N₀ : ℝ) ^ |t| * Real.exp (A * S2)
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨K, hK_nn, fun a b ha hab ↦ ?_⟩
  let m₀ : ℕ := min (max a N₀) b
  have ham : a ≤ m₀ := by dsimp [m₀]; omega
  have hmb : m₀ ≤ b := by dsimp [m₀]; omega
  have hm₀_pos : 0 < m₀ := lt_of_lt_of_le ha ham
  have hm_or : m₀ ≤ a ∨ m₀ ≤ N₀ := by dsimp [m₀]; omega
  rw [← Finset.prod_Ico_consecutive f ham hmb]
  have hhead_le := prod_Ico_head_le_of_le hN₀ hB t hf_nn hf_head ha ham hm_or
  have htail_le :
      ∏ i ∈ Finset.Ico m₀ b, f i ≤
        Real.exp (A * S2) * ((b : ℝ) ^ t * (m₀ : ℝ) ^ (-t)) := by
    calc
      ∏ i ∈ Finset.Ico m₀ b, f i
        ≤ ∏ i ∈ Finset.Ico m₀ b,
            ((((i + 1 : ℕ) : ℝ) / (i : ℝ)) ^ t * Real.exp (A * ((i : ℝ) ^ 2)⁻¹)) :=
          Finset.prod_le_prod₀
            (fun i hi ↦ hf_nn i (lt_of_lt_of_le hm₀_pos (Finset.mem_Ico.mp hi).1))
            fun i hi ↦ hf_tail i (by have hi' := Finset.mem_Ico.mp hi; dsimp [m₀] at hi'; omega)
      _ = (∏ i ∈ Finset.Ico m₀ b, (((i + 1 : ℕ) : ℝ) / (i : ℝ)) ^ t) *
            ∏ i ∈ Finset.Ico m₀ b, Real.exp (A * ((i : ℝ) ^ 2)⁻¹) :=
          Finset.prod_mul_distrib
      _ = ((b : ℝ) ^ t * (m₀ : ℝ) ^ (-t)) *
            Real.exp (A * ∑ i ∈ Finset.Ico m₀ b, ((i : ℝ) ^ 2)⁻¹) := by
          rw [← rpow_div_rpow_eq_prod_step hm₀_pos hmb t, Real.rpow_neg (Nat.cast_nonneg _),
            ← div_eq_mul_inv, ← Real.exp_sum, Finset.mul_sum]
      _ ≤ ((b : ℝ) ^ t * (m₀ : ℝ) ^ (-t)) * Real.exp (A * S2) := by
          gcongr
          exact sum_Ico_inv_sq_le_tsum m₀ b hm₀_pos
      _ = Real.exp (A * S2) * ((b : ℝ) ^ t * (m₀ : ℝ) ^ (-t)) := mul_comm _ _
  have hm0 : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀_pos
  have hcancel_m : (m₀ : ℝ) ^ t * (m₀ : ℝ) ^ (-t) = 1 := by
    rw [← Real.rpow_add hm0, add_neg_cancel, Real.rpow_zero]
  calc
    (∏ i ∈ Finset.Ico a m₀, f i) * (∏ i ∈ Finset.Ico m₀ b, f i)
      ≤ (B ^ N₀ * ((N₀ : ℝ) ^ |t| * ((m₀ : ℝ) ^ t * (a : ℝ) ^ (-t)))) *
          (Real.exp (A * S2) * ((b : ℝ) ^ t * (m₀ : ℝ) ^ (-t))) :=
        mul_le_mul hhead_le htail_le
          (Finset.prod_nonneg fun i hi ↦ hf_nn i (lt_of_lt_of_le hm₀_pos (Finset.mem_Ico.mp hi).1))
          (by positivity)
    _ = K * ((b : ℝ) ^ t * (a : ℝ) ^ (-t)) * ((m₀ : ℝ) ^ t * (m₀ : ℝ) ^ (-t)) := by
        dsimp [K]; ring
    _ = K * ((b : ℝ) ^ t * (a : ℝ) ^ (-t)) := by rw [hcancel_m, mul_one]

/-- Uniform upper bound for finite products $\prod_{i=a}^{b-1} |i + z| / i$. -/
theorem prod_Ico_norm_add_div_le (z : ℂ) :
    ∃ C ≥ 0, ∀ a b : ℕ, 0 < a → a ≤ b →
      ∏ i ∈ Finset.Ico a b, (‖((i : ℂ) + z)‖ / (i : ℝ)) ≤
        C * ((b : ℝ) ^ z.re * (a : ℝ) ^ (-z.re)) := by
  let N₀ : ℕ := Nat.ceil (2 * ‖z‖) + 2
  have hN₀ : 0 < N₀ := by positivity
  have hB : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  have hA : 0 ≤ |z.re| + z.re ^ 2 + 2 * ‖z‖ ^ 2 := by positivity
  refine prod_Ico_le_of_tail_rpow_bound hN₀ hB z.re hA (fun _ _ ↦ by positivity) ?_ ?_
  · intro i hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
    have hi0 : (0 : ℝ) < i := by positivity
    rw [div_le_iff₀ hi0]
    calc
      ‖((i : ℂ) + z)‖ ≤ ‖(i : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = (i : ℝ) + ‖z‖ := by rw [Complex.norm_natCast]
      _ ≤ (i : ℝ) + ‖z‖ * (i : ℝ) := by
          gcongr
          exact le_mul_of_one_le_right (norm_nonneg z) hi1
      _ = (1 + ‖z‖) * (i : ℝ) := by ring
  · intro i hiN
    have hi_pos : 0 < i := lt_of_lt_of_le hN₀ hiN
    have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr hi_pos
    have hceil : 2 * ‖z‖ ≤ (N₀ : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [N₀]; exact_mod_cast Nat.le_add_right _ 2)
    have h2z : ‖z‖ ≤ (i : ℝ) / 2 := by linarith [show (N₀ : ℝ) ≤ i from Nat.cast_le.mpr hiN]
    have hre_bound : |z.re| ≤ (i : ℝ) / 2 := (Complex.abs_re_le_norm z).trans h2z
    have hrew : ‖((i : ℂ) + z)‖ / (i : ℝ) = ‖((1 : ℂ) + z / (i : ℂ))‖ := by
      have hiC : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hi_pos.ne'
      have h1 : (i : ℂ) + z = (i : ℂ) * (1 + z / (i : ℂ)) := by field_simp [hiC]
      rw [h1, norm_mul, Complex.norm_natCast, mul_div_cancel_left₀ _ hi0.ne']
    rw [hrew]
    calc
      ‖((1 : ℂ) + z / (i : ℂ))‖
        ≤ ((1 : ℝ) + z.re / (i : ℝ)) * Real.exp ((2 * ‖z‖ ^ 2) / (i : ℝ) ^ 2) :=
          complex_norm_add_div_bound z h2z hi0
      _ ≤ ((((i + 1 : ℕ) : ℝ) / (i : ℝ)) ^ z.re *
            Real.exp ((|z.re| + z.re ^ 2) / (i : ℝ) ^ 2)) *
            Real.exp ((2 * ‖z‖ ^ 2) / (i : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (real_one_add_div_le_rpow_succ hi_pos hre_bound)
            (Real.exp_pos _).le
      _ = (((i + 1 : ℕ) : ℝ) / (i : ℝ)) ^ z.re *
            Real.exp ((|z.re| + z.re ^ 2 + 2 * ‖z‖ ^ 2) * ((i : ℝ) ^ 2)⁻¹) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Uniform upper bound for reciprocal finite products $\prod_{i=a}^{b-1} i / |i + z|$ when
$i + z \neq 0$ for all positive integers $i \ge 1$. -/
theorem prod_Ico_norm_div_add_le (z : ℂ) (hz : ∀ i : ℕ, 0 < i → (i : ℂ) + z ≠ 0) :
    ∃ C ≥ 0, ∀ a b : ℕ, 0 < a → a ≤ b →
      ∏ i ∈ Finset.Ico a b, ((i : ℝ) / ‖((i : ℂ) + z)‖) ≤
        C * ((b : ℝ) ^ (-z.re) * (a : ℝ) ^ z.re) := by
  let N₀ : ℕ := Nat.ceil (2 * ‖z‖) + 2
  have hN₀ : 0 < N₀ := by positivity
  have hne : (Finset.Ico 1 N₀).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by dsimp [N₀]; omega⟩⟩
  let δ : ℝ := (Finset.Ico 1 N₀).inf' hne fun i ↦ ‖((i : ℂ) + z)‖
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff _).mpr fun i hi ↦ norm_pos_iff.mpr (hz i (Finset.mem_Ico.mp hi).1)
  let B : ℝ := 1 + (N₀ : ℝ) / δ
  have hB : 1 ≤ B := le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hδ_pos.le)
  let A : ℝ := |-z.re| + (-z.re) ^ 2 + 2 * ‖z‖ ^ 2 + 4 * |z.re| ^ 2
  have hA : 0 ≤ A := by positivity
  have hhead : ∀ i ∈ Finset.Ico 1 N₀, (i : ℝ) / ‖((i : ℂ) + z)‖ ≤ B := by
    intro i hi
    have hi_le : (i : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hi).2.le
    have hδ_le : δ ≤ ‖((i : ℂ) + z)‖ := Finset.inf'_le _ hi
    calc
      (i : ℝ) / ‖((i : ℂ) + z)‖
        ≤ (i : ℝ) / δ := div_le_div_of_nonneg_left (Nat.cast_nonneg i) hδ_pos hδ_le
      _ ≤ (N₀ : ℝ) / δ := div_le_div_of_nonneg_right hi_le hδ_pos.le
      _ ≤ B := by dsimp [B]; linarith
  have htail : ∀ i, N₀ ≤ i →
      (i : ℝ) / ‖((i : ℂ) + z)‖ ≤
        (((i + 1 : ℕ) : ℝ) / (i : ℝ)) ^ (-z.re) * Real.exp (A * ((i : ℝ) ^ 2)⁻¹) := by
    intro i hiN
    have hi_pos : 0 < i := lt_of_lt_of_le hN₀ hiN
    have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr hi_pos
    have hceil : 2 * ‖z‖ ≤ (N₀ : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [N₀]; exact_mod_cast Nat.le_add_right _ 2)
    have h2z : ‖z‖ ≤ (i : ℝ) / 2 := by linarith [show (N₀ : ℝ) ≤ i from Nat.cast_le.mpr hiN]
    have hre_bound : |-z.re| ≤ (i : ℝ) / 2 := by
      rw [abs_neg]
      exact (Complex.abs_re_le_norm z).trans h2z
    have hrew : (i : ℝ) / ‖((i : ℂ) + z)‖ = (‖((1 : ℂ) + z / (i : ℂ))‖)⁻¹ := by
      have hiC : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hi_pos.ne'
      have h1 : (i : ℂ) + z = (i : ℂ) * (1 + z / (i : ℂ)) := by field_simp [hiC]
      rw [h1, norm_mul, Complex.norm_natCast, div_mul_cancel_left₀ hi0.ne']
    rw [hrew]
    calc
      (‖((1 : ℂ) + z / (i : ℂ))‖)⁻¹
        ≤ ((1 : ℝ) + (-z.re) / (i : ℝ)) *
            Real.exp ((2 * ‖z‖ ^ 2 + 4 * |z.re| ^ 2) / (i : ℝ) ^ 2) :=
          complex_inv_norm_add_div_bound z h2z hi0
      _ ≤ ((((i + 1 : ℕ) : ℝ) / (i : ℝ)) ^ (-z.re) *
            Real.exp ((|-z.re| + (-z.re) ^ 2) / (i : ℝ) ^ 2)) *
            Real.exp ((2 * ‖z‖ ^ 2 + 4 * |z.re| ^ 2) / (i : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (real_one_add_div_le_rpow_succ hi_pos hre_bound)
            (Real.exp_pos _).le
      _ = (((i + 1 : ℕ) : ℝ) / (i : ℝ)) ^ (-z.re) * Real.exp (A * ((i : ℝ) ^ 2)⁻¹) := by
          dsimp [A]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  obtain ⟨C, hC, hbound⟩ :=
    prod_Ico_le_of_tail_rpow_bound hN₀ hB (-z.re) hA (fun _ _ ↦ by positivity) hhead htail
  refine ⟨C, hC, fun a b ha hab ↦ ?_⟩
  simpa only [neg_neg] using hbound a b ha hab

private lemma cesaroPole_partialSum_eq_choose {S : ℕ → ℂ} {m : ℕ}
    (hrec : ∀ n : ℕ,
      ((m + 1 : ℕ) : ℂ)⁻¹ * (S (n + 1) - S n) - (((n + 2 : ℕ) : ℂ))⁻¹ * S (n + 1) = 0)
    (t : ℕ) :
    S (m + t) = (Nat.choose (m + t + 1) (m + 1) : ℂ) * S m := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := hrec (m + t)
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmt2 : ((m + t + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have ht1 : ((t + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
    have hsol : ((t + 1 : ℕ) : ℂ) * S (m + t + 1) = ((m + t + 2 : ℕ) : ℂ) * S (m + t) := by
      have h1 : (((m + 1 : ℕ) : ℂ)⁻¹ - (((m + t + 2 : ℕ) : ℂ))⁻¹) * S (m + t + 1) =
          ((m + 1 : ℕ) : ℂ)⁻¹ * S (m + t) := by
        linear_combination hstep
      have h2 : (((m + 1 : ℕ) : ℂ)⁻¹ - (((m + t + 2 : ℕ) : ℂ))⁻¹) =
          ((t + 1 : ℕ) : ℂ) / (((m + 1 : ℕ) : ℂ) * ((m + t + 2 : ℕ) : ℂ)) := by
        have hcm : ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
        have hcmt : ((m + t + 2 : ℕ) : ℂ) = (m : ℂ) + (t : ℂ) + 2 := by push_cast; ring
        have hct : ((t + 1 : ℕ) : ℂ) = (t : ℂ) + 1 := by push_cast; ring
        have hm1' : (m : ℂ) + 1 ≠ 0 := by rwa [← hcm]
        have hmt2' : (m : ℂ) + (t : ℂ) + 2 ≠ 0 := by rwa [← hcmt]
        rw [hcm, hcmt, hct]
        field_simp [hm1', hmt2']
        ring
      rw [h2] at h1
      field_simp [hm1, hmt2] at h1 ⊢
      linear_combination h1
    have hchoose : (t + 1) * Nat.choose (m + t + 2) (m + 1) =
        (m + t + 2) * Nat.choose (m + t + 1) (m + 1) := by
      have hc3 := Nat.add_one_mul_choose_eq (m + t + 1) t
      rw [show m + t + 1 + 1 = m + t + 2 by omega] at hc3
      have hsym1 : Nat.choose (m + t + 1) t = Nat.choose (m + t + 1) (m + 1) := by
        rw [← show m + t + 1 - t = m + 1 by omega]
        exact (Nat.choose_symm (by omega : t ≤ m + t + 1)).symm
      have hsym2 : Nat.choose (m + t + 2) (t + 1) = Nat.choose (m + t + 2) (m + 1) := by
        rw [← show m + t + 2 - (t + 1) = m + 1 by omega]
        exact (Nat.choose_symm (by omega : t + 1 ≤ m + t + 2)).symm
      rw [hsym1, hsym2] at hc3
      linarith [hc3]
    have hchooseC : ((t + 1 : ℕ) : ℂ) * (Nat.choose (m + t + 2) (m + 1) : ℂ) =
        ((m + t + 2 : ℕ) : ℂ) * (Nat.choose (m + t + 1) (m + 1) : ℂ) := by
      exact_mod_cast hchoose
    rw [show m + (t + 1) = m + t + 1 by omega]
    rw [ih] at hsol
    refine mul_left_cancel₀ ht1 ?_
    rw [hsol]
    linear_combination -(S m) * hchooseC

/-- Binomial growth of Cesàro partial sums and coordinates at the integer pole
$\mu = (m + 1)^{-1}$: if $S_n = \sum_{j=0}^n x_j$ vanishes for $n < m$ and satisfies
$(m + 1)^{-1} (S_{n+1} - S_n) - (n + 2)^{-1} S_{n+1} = 0$ for all $n \in \mathbb{N}$, then for
every $t \in \mathbb{N}$ one has $S_{m+t} = \binom{m+t+1}{m+1} S_m$ and $|S_m| \le |x_{m+t}|$. -/
theorem cesaroPole_partialSum_and_norm_le (x : ℕ → ℂ) (m : ℕ)
    (hbelow : ∀ n < m, ∑ j ∈ Finset.range (n + 1), x j = 0)
    (hrec : ∀ n : ℕ,
      ((m + 1 : ℕ) : ℂ)⁻¹ *
          ((∑ j ∈ Finset.range (n + 2), x j) - ∑ j ∈ Finset.range (n + 1), x j) -
        (((n + 2 : ℕ) : ℂ))⁻¹ * ∑ j ∈ Finset.range (n + 2), x j = 0)
    (t : ℕ) :
    ∑ j ∈ Finset.range (m + t + 1), x j =
        (Nat.choose (m + t + 1) (m + 1) : ℂ) * ∑ j ∈ Finset.range (m + 1), x j ∧
      ‖∑ j ∈ Finset.range (m + 1), x j‖ ≤ ‖x (m + t)‖ := by
  let S : ℕ → ℂ := fun n ↦ ∑ j ∈ Finset.range (n + 1), x j
  have hS_choose : ∀ s : ℕ, S (m + s) = (Nat.choose (m + s + 1) (m + 1) : ℂ) * S m :=
    cesaroPole_partialSum_eq_choose hrec
  refine ⟨hS_choose t, ?_⟩
  have hx_choose : x (m + t) = (Nat.choose (m + t) m : ℂ) * S m := by
    rcases t with _ | t
    · simp only [add_zero, Nat.choose_self, Nat.cast_one, one_mul]
      rcases m with _ | m
      · simp [S]
      · have hx_eq : x (m + 1) = S (m + 1) - S m := by
          dsimp [S]
          rw [Finset.sum_range_succ, add_sub_cancel_left]
        have hbm : S m = 0 := hbelow m (Nat.lt_succ_self m)
        rw [hx_eq, hbm, sub_zero]
    · have hx_eq : x (m + (t + 1)) = S (m + (t + 1)) - S (m + t) := by
        dsimp [S]
        rw [show m + (t + 1) + 1 = (m + t + 1) + 1 by omega, Finset.sum_range_succ,
          add_sub_cancel_left]
        rfl
      rw [hx_eq, hS_choose (t + 1), hS_choose t]
      have hpas : Nat.choose (m + (t + 1) + 1) (m + 1) =
          Nat.choose (m + t + 1) m + Nat.choose (m + t + 1) (m + 1) := by
        simpa [add_assoc] using Nat.choose_succ_succ (m + t + 1) m
      have hpasC : (Nat.choose (m + (t + 1) + 1) (m + 1) : ℂ) =
          (Nat.choose (m + (t + 1)) m : ℂ) + (Nat.choose (m + t + 1) (m + 1) : ℂ) := by
        exact_mod_cast hpas
      rw [hpasC]
      ring
  change ‖S m‖ ≤ ‖x (m + t)‖
  rw [hx_choose, norm_mul, Complex.norm_natCast]
  have hch : (1 : ℝ) ≤ (Nat.choose (m + t) m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ m + t)
  exact le_mul_of_one_le_left (norm_nonneg _) hch

end Papers.arxiv_2402_10170

end
