module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengchuan Chen, Yi Qu, Nikolaos Pappas,
   Chaowei Tang, Min Wang, Tony Q. S. Quek, "Analysis of Age of Information for A Discrete-Time
   hybrid Dual-Queue System", arXiv:2412.08277 (v1), https://arxiv.org/abs/2412.08277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08277.ContinuousConnection
public import Papers.arxiv_2412_08277.StateAnalysis
public import Papers.arxiv_2412_08277.StochasticBaselines

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Average AoI, Repaired Average PAoI, and Cesàro Convergence for `Geo-D`

Formalizes the main discrete-time `Geo-D` closed-form theorems (Theorem 1, Eqs. `\eqref{exaoi}`
and `\eqref{expaoi}` with simultaneous-arrival repair, boundary cases, and Cesàro convergence on
general i.i.d. Bernoulli probability spaces) in Section 3.2 of Chen, Qu, Pappas, Tang, Wang, and
Quek (`arXiv:2412.08277v1`), under standard Lean axioms.

## Main declarations

* `binom_sum_one`, `binom_sum_id`, `binom_sum_inv_add_one`, `binom_sum_inv_add_one_mul_add_two`:
  closed-form binomial summation identities over `Finset.Iic T`.
* `integral_blockArea_eq`, `integral_blockValidCount_eq`, `integral_blockPeakSum_eq`,
  `integral_blockPeakSum_div_validCount_eq`: exact two-block expectations of AoI area `Q / T`,
  valid update count `V`, peak AoI sum `A`, and ratio `E[A] / E[V] = geoDExactPAoIRateExpr p T`,
  together with `p = 0`, `p = 1`, and `T = 1` boundary evaluations.
* `geoD_period_expected_aoi_eq`, `geoD_period_expected_valid_eq`,
  `geoD_period_expected_peak_eq`, `geoD_period_paoi_ratio_eq`: exact period-`m` (`m ≥ 1`)
  expectations on any probability space `(Ω, P)` supporting i.i.d. `boolBernoulli p` completions.
* `geoD_cesaro_aoi_tendsto`, `geoD_cesaro_paoi_tendsto`: Cesàro convergence of time-averaged
  expected AoI to `geoDAoIRateExpr p T` and cumulative expected PAoI ratio to
  `geoDExactPAoIRateExpr p T`.

## Source correspondence

* Section 3.2 (`Theorem 1`, Eqs. `\eqref{exaoi}`, `\eqref{expaoi}`):
  `integral_blockArea_eq`, `integral_blockValidCount_eq`, `integral_blockPeakSum_eq`,
  `integral_blockPeakSum_div_validCount_eq`, `geoD_period_expected_aoi_eq`,
  `geoD_period_paoi_ratio_eq`, `geoD_cesaro_aoi_tendsto`, `geoD_cesaro_paoi_tendsto`.
* Section 2.2 & Section 5.1 (boundary cases `p = 0`, `p = 1`, `T = 1`):
  `integral_blockArea_zero`, `integral_blockArea_one`, `integral_blockArea_T_one`,
  `integral_blockValidCount_zero`, `integral_blockValidCount_one`,
  `integral_blockValidCount_T_one`, `integral_blockPeakSum_zero`, `integral_blockPeakSum_one`,
  `integral_blockPeakSum_T_one`.

## Formalization Notes

* **Simultaneous-arrival repair in Theorem 1 (`\eqref{expaoi}`)**: Because Sensor A and Sensor B
  updates arriving simultaneously in slot `T` share timestamp `T` in state `(k, 1)`, the exact
  per-period valid count and peak sum carry the correction terms
  `- (T - 1) * p ^ 2 * (1 - p) ^ (T - 1)` and
  `- (T - 1) * p * (1 - p) ^ (T - 1) * ((1 - (1 - p) ^ T) / 2 + T * p)`, giving
  `geoDExactPAoIRateExpr p T`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped BigOperators unitInterval Topology

namespace Papers.arxiv_2412_08277

/-! ### 1. Binomial Summation Identities -/

/-- Total binomial probability mass over `0 ≤ k ≤ T` equals `1`. -/
theorem binom_sum_one (T : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.Iic T, (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k) = 1 := by
  rw [← Nat.range_succ_eq_Iic]
  calc ∑ k ∈ Finset.range (T + 1), (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k)
      = ∑ k ∈ Finset.range (T + 1), p ^ k * (1 - p) ^ (T - k) * (T.choose k : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (p + (1 - p)) ^ T := (add_pow p (1 - p) T).symm
    _ = 1 := by simp

/-- First binomial moment over `0 ≤ k ≤ T` equals `T * p`. -/
theorem binom_sum_id (T : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.Iic T, (k : ℝ) * (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k) = (T : ℝ) * p := by
  cases T with
  | zero => rw [← Nat.range_succ_eq_Iic]; simp
  | succ T =>
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ k ∈ Finset.range (T + 1),
        ((k + 1 : ℕ) : ℝ) * ((T + 1).choose (k + 1) : ℝ) * p ^ (k + 1) *
            (1 - p) ^ (T + 1 - (k + 1)) =
          ((T + 1 : ℕ) : ℝ) * p * ((T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k)) := by
      intro k _
      have hch : ((k + 1 : ℕ) : ℝ) * ((T + 1).choose (k + 1) : ℝ) =
          ((T + 1 : ℕ) : ℝ) * (T.choose k : ℝ) := by
        have hnat : (k + 1) * (T + 1).choose (k + 1) = (T + 1) * T.choose k := by
          rw [mul_comm]; exact (Nat.add_one_mul_choose_eq T k).symm
        exact_mod_cast hnat
      rw [Nat.add_sub_add_right, pow_succ]
      calc ((k + 1 : ℕ) : ℝ) * ((T + 1).choose (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (T - k)
          = (((k + 1 : ℕ) : ℝ) * ((T + 1).choose (k + 1) : ℝ)) *
              (p ^ k * p * (1 - p) ^ (T - k)) := by ring
        _ = (((T + 1 : ℕ) : ℝ) * (T.choose k : ℝ)) *
              (p ^ k * p * (1 - p) ^ (T - k)) := by rw [hch]
        _ = ((T + 1 : ℕ) : ℝ) * p * ((T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.range_succ_eq_Iic, binom_sum_one, mul_one]

/-- Inverse-shifted binomial moment `E[1 / (K + 1)] = (1 - (1 - p) ^ (T + 1)) / ((T + 1) * p)`. -/
theorem binom_sum_inv_add_one (T : ℕ) {p : ℝ} (hp : p ≠ 0) :
    ∑ k ∈ Finset.Iic T, (T.choose k : ℝ) / ((k : ℝ) + 1) * p ^ k * (1 - p) ^ (T - k) =
      (1 - (1 - p) ^ (T + 1)) / (((T : ℝ) + 1) * p) := by
  have hden : ((T : ℝ) + 1) * p ≠ 0 := mul_ne_zero (by positivity) hp
  rw [eq_div_iff hden, Finset.sum_mul]
  have h1 := binom_sum_one (T + 1) p
  rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ'] at h1
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, one_mul] at h1
  have hsum : ∑ k ∈ Finset.Iic T,
        (T.choose k : ℝ) / ((k : ℝ) + 1) * p ^ k * (1 - p) ^ (T - k) * (((T : ℝ) + 1) * p) =
      ∑ k ∈ Finset.range (T + 1),
        ((T + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (T + 1 - (k + 1)) := by
    rw [← Nat.range_succ_eq_Iic]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have hch : ((T : ℝ) + 1) * (T.choose k : ℝ) =
        ((k : ℝ) + 1) * ((T + 1).choose (k + 1) : ℝ) := by
      have hnat : (T + 1) * T.choose k = (k + 1) * (T + 1).choose (k + 1) := by
        rw [Nat.add_one_mul_choose_eq T k, mul_comm]
      exact_mod_cast hnat
    rw [Nat.add_sub_add_right, pow_succ]
    calc (T.choose k : ℝ) / ((k : ℝ) + 1) * p ^ k * (1 - p) ^ (T - k) * (((T : ℝ) + 1) * p)
        = (((T : ℝ) + 1) * (T.choose k : ℝ)) / ((k : ℝ) + 1) *
            (p ^ k * p * (1 - p) ^ (T - k)) := by ring
      _ = (((k : ℝ) + 1) * ((T + 1).choose (k + 1) : ℝ)) / ((k : ℝ) + 1) *
            (p ^ k * p * (1 - p) ^ (T - k)) := by rw [hch]
      _ = ((T + 1).choose (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (T - k) := by
            rw [mul_div_cancel_left₀ _ hk]; ring
  rw [hsum]; linarith

/-- Second inverse-shifted binomial moment `E[1 / ((K + 1) * (K + 2))]`. -/
theorem binom_sum_inv_add_one_mul_add_two (T : ℕ) {p : ℝ} (hp : p ≠ 0) :
    ∑ k ∈ Finset.Iic T,
        (T.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) * p ^ k * (1 - p) ^ (T - k) =
      (1 - (1 - p) ^ (T + 2) - ((T : ℝ) + 2) * p * (1 - p) ^ (T + 1)) /
        (((T : ℝ) + 1) * ((T : ℝ) + 2) * p ^ 2) := by
  have hden : ((T : ℝ) + 1) * ((T : ℝ) + 2) * p ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff hden, Finset.sum_mul]
  have h2 := binom_sum_one (T + 2) p
  rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ', Finset.sum_range_succ'] at h2
  rw [show T + 2 - 1 = T + 1 by omega, Nat.sub_zero] at h2
  simp only [Nat.zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
    Nat.cast_add, Nat.cast_ofNat, pow_zero, pow_one, mul_one, one_mul,
    show ∀ n, n + 1 + 1 = n + 2 from fun _ ↦ rfl] at h2
  have hsum : ∑ k ∈ Finset.Iic T,
        (T.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) * p ^ k * (1 - p) ^ (T - k) *
          (((T : ℝ) + 1) * ((T : ℝ) + 2) * p ^ 2) =
      ∑ k ∈ Finset.range (T + 1),
        ((T + 2).choose (k + 2) : ℝ) * p ^ (k + 2) * (1 - p) ^ (T + 2 - (k + 2)) := by
    rw [← Nat.range_succ_eq_Iic]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hch1 : ((T : ℝ) + 1) * (T.choose k : ℝ) =
        ((k : ℝ) + 1) * ((T + 1).choose (k + 1) : ℝ) := by
      have hnat : (T + 1) * T.choose k = (k + 1) * (T + 1).choose (k + 1) := by
        rw [Nat.add_one_mul_choose_eq T k, mul_comm]
      exact_mod_cast hnat
    have hch2 : ((T : ℝ) + 2) * ((T + 1).choose (k + 1) : ℝ) =
        ((k : ℝ) + 2) * ((T + 2).choose (k + 2) : ℝ) := by
      have hnat : (T + 2) * (T + 1).choose (k + 1) = (k + 2) * (T + 2).choose (k + 2) := by
        rw [Nat.add_one_mul_choose_eq (T + 1) (k + 1), mul_comm]
      exact_mod_cast hnat
    have hch : ((T : ℝ) + 1) * ((T : ℝ) + 2) * (T.choose k : ℝ) =
        (((k : ℝ) + 1) * ((k : ℝ) + 2)) * ((T + 2).choose (k + 2) : ℝ) := by
      calc ((T : ℝ) + 1) * ((T : ℝ) + 2) * (T.choose k : ℝ)
          = ((T : ℝ) + 2) * (((T : ℝ) + 1) * (T.choose k : ℝ)) := by ring
        _ = ((T : ℝ) + 2) * (((k : ℝ) + 1) * ((T + 1).choose (k + 1) : ℝ)) := by rw [hch1]
        _ = ((k : ℝ) + 1) * (((T : ℝ) + 2) * ((T + 1).choose (k + 1) : ℝ)) := by ring
        _ = ((k : ℝ) + 1) * (((k : ℝ) + 2) * ((T + 2).choose (k + 2) : ℝ)) := by rw [hch2]
        _ = (((k : ℝ) + 1) * ((k : ℝ) + 2)) * ((T + 2).choose (k + 2) : ℝ) := by ring
    rw [Nat.add_sub_add_right, pow_add]
    calc (T.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) * p ^ k * (1 - p) ^ (T - k) *
            (((T : ℝ) + 1) * ((T : ℝ) + 2) * p ^ 2)
        = (((T : ℝ) + 1) * ((T : ℝ) + 2) * (T.choose k : ℝ)) /
            (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (p ^ k * p ^ 2 * (1 - p) ^ (T - k)) := by ring
      _ = ((((k : ℝ) + 1) * ((k : ℝ) + 2)) * ((T + 2).choose (k + 2) : ℝ)) /
            (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (p ^ k * p ^ 2 * (1 - p) ^ (T - k)) := by rw [hch]
      _ = ((T + 2).choose (k + 2) : ℝ) * (p ^ k * p ^ 2) * (1 - p) ^ (T - k) := by
            rw [mul_div_cancel_left₀ _ (mul_ne_zero hk1 hk2)]; ring
  rw [hsum]; linarith

private abbrev bTerm (T : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k)

private lemma bTerm_zero (T : ℕ) (p : ℝ) : bTerm T p 0 = (1 - p) ^ T := by simp [bTerm]

private lemma bTerm_one {T : ℕ} (_hT : 1 ≤ T) (p : ℝ) :
    bTerm T p 1 = (T : ℝ) * p * (1 - p) ^ (T - 1) := by
  simp [bTerm]

private lemma sum_Iic_split_one {T : ℕ} (hT : 1 ≤ T) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Iic T, f k = f 0 + ∑ k ∈ Finset.Icc 1 T, f k := by
  have hset : Finset.Iic T = insert 0 (Finset.Icc 1 T) := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]

private lemma sum_Iic_split_two {T : ℕ} (hT : 1 ≤ T) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Iic T, f n = f 0 + f 1 + ∑ n ∈ Finset.Icc 2 T, f n := by
  rw [sum_Iic_split_one hT]
  have hset : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hset, Finset.sum_insert (by simp), add_assoc]

private lemma sum_Icc1_bTerm {T : ℕ} (hT : 1 ≤ T) (p : ℝ) :
    ∑ k ∈ Finset.Icc 1 T, bTerm T p k = 1 - (1 - p) ^ T := by
  have h := binom_sum_one T p
  change ∑ k ∈ Finset.Iic T, bTerm T p k = 1 at h
  rw [sum_Iic_split_one hT, bTerm_zero] at h; linarith

private lemma sum_Icc1_id_bTerm {T : ℕ} (hT : 1 ≤ T) (p : ℝ) :
    ∑ k ∈ Finset.Icc 1 T, (k : ℝ) * bTerm T p k = (T : ℝ) * p := by
  have h := binom_sum_id T p
  have heq : ∑ k ∈ Finset.Iic T, (k : ℝ) * bTerm T p k = (T : ℝ) * p := by
    rw [← h]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [bTerm]; ring
  rw [sum_Iic_split_one hT] at heq; simpa using heq

private lemma sum_Icc1_inv_bTerm {T : ℕ} (hT : 1 ≤ T) {p : ℝ} (hp : p ≠ 0) :
    ∑ k ∈ Finset.Icc 1 T, bTerm T p k / ((k : ℝ) + 1) =
      (1 - (1 - p) ^ (T + 1)) / (((T : ℝ) + 1) * p) - (1 - p) ^ T := by
  have h := binom_sum_inv_add_one T hp
  have heq : ∑ k ∈ Finset.Iic T, bTerm T p k / ((k : ℝ) + 1) =
      (1 - (1 - p) ^ (T + 1)) / (((T : ℝ) + 1) * p) := by
    rw [← h]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [bTerm]; ring
  rw [sum_Iic_split_one hT, bTerm_zero] at heq; norm_num at heq; linarith

private lemma sum_Icc2_bTerm {T : ℕ} (hT : 1 ≤ T) (p : ℝ) :
    ∑ n ∈ Finset.Icc 2 T, bTerm T p n = 1 - (1 - p) ^ T - (T : ℝ) * p * (1 - p) ^ (T - 1) := by
  have h := binom_sum_one T p
  change ∑ n ∈ Finset.Iic T, bTerm T p n = 1 at h
  rw [sum_Iic_split_two hT, bTerm_zero, bTerm_one hT] at h; linarith

private lemma sum_Icc2_id_bTerm {T : ℕ} (hT : 1 ≤ T) (p : ℝ) :
    ∑ n ∈ Finset.Icc 2 T, (n : ℝ) * bTerm T p n =
      (T : ℝ) * p - (T : ℝ) * p * (1 - p) ^ (T - 1) := by
  have h := binom_sum_id T p
  have heq : ∑ n ∈ Finset.Iic T, (n : ℝ) * bTerm T p n = (T : ℝ) * p := by
    rw [← h]; exact Finset.sum_congr rfl fun n _ ↦ by dsimp [bTerm]; ring
  rw [sum_Iic_split_two hT, bTerm_one hT] at heq; simp only [Nat.cast_zero, zero_mul, Nat.cast_one,
    one_mul, zero_add] at heq; linarith

private lemma sum_Icc2_inv_bTerm {T : ℕ} (hT : 1 ≤ T) {p : ℝ} (hp : p ≠ 0) :
    ∑ n ∈ Finset.Icc 2 T, bTerm T p n / ((n : ℝ) + 1) =
      (1 - (1 - p) ^ (T + 1)) / (((T : ℝ) + 1) * p) - (1 - p) ^ T -
        (T : ℝ) * p * (1 - p) ^ (T - 1) / 2 := by
  have h := binom_sum_inv_add_one T hp
  have heq : ∑ n ∈ Finset.Iic T, bTerm T p n / ((n : ℝ) + 1) =
      (1 - (1 - p) ^ (T + 1)) / (((T : ℝ) + 1) * p) := by
    rw [← h]; exact Finset.sum_congr rfl fun n _ ↦ by dsimp [bTerm]; ring
  rw [sum_Iic_split_two hT, bTerm_zero, bTerm_one hT] at heq; norm_num at heq; linarith

private lemma sum_Icc2_inv2_bTerm {T : ℕ} (hT : 1 ≤ T) {p : ℝ} (hp : p ≠ 0) :
    ∑ n ∈ Finset.Icc 2 T, bTerm T p n / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      (1 - (1 - p) ^ (T + 2) - ((T : ℝ) + 2) * p * (1 - p) ^ (T + 1)) /
          (((T : ℝ) + 1) * ((T : ℝ) + 2) * p ^ 2) -
        (1 - p) ^ T / 2 - (T : ℝ) * p * (1 - p) ^ (T - 1) / 6 := by
  have h := binom_sum_inv_add_one_mul_add_two T hp
  have heq : ∑ n ∈ Finset.Iic T, bTerm T p n / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      (1 - (1 - p) ^ (T + 2) - ((T : ℝ) + 2) * p * (1 - p) ^ (T + 1)) /
        (((T : ℝ) + 1) * ((T : ℝ) + 2) * p ^ 2) := by
    rw [← h]; exact Finset.sum_congr rfl fun n _ ↦ by dsimp [bTerm]; ring
  rw [sum_Iic_split_two hT, bTerm_zero, bTerm_one hT] at heq; norm_num at heq; linarith

private lemma pow_q_identities {T : ℕ} (hT : 1 ≤ T) (q : ℝ) :
    q ^ T = q * q ^ (T - 1) ∧
    q ^ (T + 1) = q ^ 2 * q ^ (T - 1) ∧
    q ^ (T + 2) = q ^ 3 * q ^ (T - 1) ∧
    q ^ (2 * T - 1) = q * (q ^ (T - 1)) ^ 2 ∧
    q ^ (2 * T) = q ^ 2 * (q ^ (T - 1)) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨by rw [pow_succ'], by rw [pow_succ', pow_succ']; ring,
    by rw [pow_succ', pow_succ', pow_succ']; ring, ?_, ?_⟩
  · rw [show 2 * (m + 1) - 1 = 1 + (m + m) by omega, pow_add, pow_one, pow_add, sq]
  · rw [show 2 * (m + 1) = 2 + (m + m) by omega, pow_add, pow_add, sq]; ring

/-! ### 2. Closed-Form Two-Block Integrals and Boundary Cases -/

private lemma integral_prod_blockMeasure_six_regimes {T : ℕ} (hT : 1 ≤ T) (p : unitInterval)
    (F : (Fin T → Bool) → (Fin T → Bool) → ℝ) :
    ∫ z, F z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      (∫ z in stateEvent T 0 0, F z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))) +
      (∫ z in stateEvent T 0 1, F z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))) +
      (∑ n ∈ Finset.Icc 2 T,
        ∫ z in stateEvent T 0 n, F z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))) +
      (∑ k ∈ Finset.Icc 1 T,
        ∫ z in stateEvent T k 0, F z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))) +
      (∑ k ∈ Finset.Icc 1 T,
        ∫ z in stateEvent T k 1, F z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))) +
      (∑ k ∈ Finset.Icc 1 T, ∑ n ∈ Finset.Icc 2 T,
        ∫ z in stateEvent T k n, F z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))) := by
  rw [integral_prod_blockMeasure_eq_sum_stateEvent, sum_Iic_split_one hT]
  simp_rw [sum_Iic_split_two hT, Finset.sum_add_distrib]; ring

private lemma stateEvent_zero_measureReal {T k n : ℕ} (hkn : k ≠ 0 ∨ n ≠ 0) :
    ((blockMeasure T 0).prod (blockMeasure T 0)).real (stateEvent T k n) = 0 := by
  rw [stateEvent_measureReal_eq]; simp only [Set.Icc.coe_zero, sub_zero, one_pow, mul_one]
  rcases hkn with h | h <;> simp [zero_pow h]

private lemma integral_prod_blockMeasure_zero {T : ℕ} (hT : 1 ≤ T)
    (F : (Fin T → Bool) → (Fin T → Bool) → ℝ) :
    ∫ z, F z.1 z.2 ∂((blockMeasure T 0).prod (blockMeasure T 0)) =
      ∫ z in stateEvent T 0 0, F z.1 z.2 ∂((blockMeasure T 0).prod (blockMeasure T 0)) := by
  rw [integral_prod_blockMeasure_eq_sum_stateEvent, sum_Iic_split_one hT, sum_Iic_split_one hT]
  have hzero : ∀ k n, (k ≠ 0 ∨ n ≠ 0) →
      ∫ z in stateEvent T k n, F z.1 z.2 ∂((blockMeasure T 0).prod (blockMeasure T 0)) = 0 := by
    intro k n hkn
    have hμ : ((blockMeasure T 0).prod (blockMeasure T 0)) (stateEvent T k n) = 0 := by
      have hr := stateEvent_zero_measureReal (T := T) hkn
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr
      exact hr.resolve_right (measure_ne_top _ _)
    rw [Measure.restrict_eq_zero.mpr hμ, integral_zero_measure]
  rw [Finset.sum_eq_zero fun n hn ↦ hzero 0 n (Or.inr (by rw [Finset.mem_Icc] at hn; omega)),
    Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun n _ ↦
      hzero k n (Or.inl (by rw [Finset.mem_Icc] at hk; omega))]
  ring

/-- Exact two-block period-averaged AoI equals `geoDAoIRateExpr p T` for `1 ≤ T` and `0 < p`. -/
theorem integral_blockArea_eq {T : ℕ} (hT : 1 ≤ T) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    (∫ z, blockArea T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))) / (T : ℝ) =
      geoDAoIRateExpr (p : ℝ) (T : ℝ) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hTne : (T : ℝ) ≠ 0 := hTpos.ne'
  have hpne : (p : ℝ) ≠ 0 := hp.ne'
  rw [integral_prod_blockMeasure_six_regimes hT p (blockArea T)]
  rw [setIntegral_blockArea_zero_zero hT p, setIntegral_blockArea_zero_one hT p]
  have h0n : ∑ n ∈ Finset.Icc 2 T,
        ∫ z in stateEvent T 0 n, blockArea T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      bTerm T p 0 * (((T : ℝ) + 1) * (4 * (T : ℝ) + 2) *
          (∑ n ∈ Finset.Icc 2 T, bTerm T p n / ((n : ℝ) + 1)) -
        3 * ((T : ℝ) + 1) * ((T : ℝ) + 2) *
          (∑ n ∈ Finset.Icc 2 T, bTerm T p n / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [setIntegral_blockArea_zero_ge_two hn.1 hn.2 p, stateEvent_measureReal_eq]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    dsimp [bTerm]; field_simp [hn1, hn2]; ring
  have hk0 : ∑ k ∈ Finset.Icc 1 T,
        ∫ z in stateEvent T k 0, blockArea T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      bTerm T p 0 * (((T : ℝ) * ((T : ℝ) - 1) / 2) * (∑ k ∈ Finset.Icc 1 T, bTerm T p k) +
        2 * (T : ℝ) * ((T : ℝ) + 1) * (∑ k ∈ Finset.Icc 1 T, bTerm T p k / ((k : ℝ) + 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [setIntegral_blockArea_pos_zero hk.1 hk.2 p, stateEvent_measureReal_eq]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp [bTerm]; field_simp [hk1]; ring
  have hk1 : ∑ k ∈ Finset.Icc 1 T,
        ∫ z in stateEvent T k 1, blockArea T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      bTerm T p 1 * (((T : ℝ) * ((T : ℝ) - 1) / 2) * (∑ k ∈ Finset.Icc 1 T, bTerm T p k) +
        ((3 * (T : ℝ) ^ 2 + 4 * (T : ℝ) + 1) / 2) *
          (∑ k ∈ Finset.Icc 1 T, bTerm T p k / ((k : ℝ) + 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [setIntegral_blockArea_pos_one hk.1 hk.2 p, stateEvent_measureReal_eq]
    have hk1' : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp [bTerm]; field_simp [hk1']; ring
  have hkn : ∑ k ∈ Finset.Icc 1 T, ∑ n ∈ Finset.Icc 2 T,
        ∫ z in stateEvent T k n, blockArea T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      2 * (T : ℝ) * ((T : ℝ) + 1) * (∑ k ∈ Finset.Icc 1 T, bTerm T p k) *
          (∑ n ∈ Finset.Icc 2 T, bTerm T p n / ((n : ℝ) + 1)) -
        3 * ((T : ℝ) + 1) * ((T : ℝ) + 2) * (∑ k ∈ Finset.Icc 1 T, bTerm T p k) *
          (∑ n ∈ Finset.Icc 2 T, bTerm T p n / (((n : ℝ) + 1) * ((n : ℝ) + 2))) +
        3 * ((T : ℝ) + 1) ^ 2 * (∑ k ∈ Finset.Icc 1 T, bTerm T p k / ((k : ℝ) + 1)) *
          (∑ n ∈ Finset.Icc 2 T, bTerm T p n / ((n : ℝ) + 1)) := by
    have hinner : ∀ k ∈ Finset.Icc 1 T, ∑ n ∈ Finset.Icc 2 T,
          ∫ z in stateEvent T k n, blockArea T z.1 z.2
            ∂((blockMeasure T p).prod (blockMeasure T p)) =
        (2 * (T : ℝ) * ((T : ℝ) + 1) * bTerm T p k +
          3 * ((T : ℝ) + 1) ^ 2 * (bTerm T p k / ((k : ℝ) + 1))) *
            (∑ n ∈ Finset.Icc 2 T, bTerm T p n / ((n : ℝ) + 1)) -
          3 * ((T : ℝ) + 1) * ((T : ℝ) + 2) * bTerm T p k *
            (∑ n ∈ Finset.Icc 2 T, bTerm T p n / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
      intro k hk; rw [Finset.mem_Icc] at hk
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      rw [setIntegral_blockArea_pos_ge_two hk.1 hk.2 hn.1 hn.2 p, stateEvent_measureReal_eq]
      have hk1' : (k : ℝ) + 1 ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      dsimp [bTerm]; field_simp [hk1', hn1, hn2]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [h0n, hk0, hk1, hkn, stateEvent_measureReal_eq, stateEvent_measureReal_eq,
    sum_Icc1_bTerm hT, sum_Icc1_inv_bTerm hT hpne, sum_Icc2_inv_bTerm hT hpne,
    sum_Icc2_inv2_bTerm hT hpne, bTerm_zero, bTerm_one hT, geoDAoIRateExpr_natCast]
  rcases pow_q_identities hT (1 - (p : ℝ)) with ⟨hqT, hqT1, hqT2, _, hq2T⟩
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one,
    mul_one, one_mul, Nat.sub_zero]
  rw [hqT, hqT1, hqT2, hq2T]
  have hT1ne : (T : ℝ) + 1 ≠ 0 := by positivity
  have hT2ne : (T : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hTne, hpne, hT1ne, hT2ne]; ring

/-- Boundary case `p = 0`: two-block period-averaged AoI equals `(3 * T + 1) / 2`. -/
theorem integral_blockArea_zero {T : ℕ} (hT : 1 ≤ T) :
    (∫ z, blockArea T z.1 z.2 ∂((blockMeasure T 0).prod (blockMeasure T 0))) / (T : ℝ) =
      (3 * (T : ℝ) + 1) / 2 := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_prod_blockMeasure_zero hT, setIntegral_blockArea_zero_zero hT 0,
    stateEvent_measureReal_eq]
  simp; field_simp [hTne]

/-- Boundary case `p = 1`: two-block period-averaged AoI equals `2`. -/
theorem integral_blockArea_one {T : ℕ} (hT : 1 ≤ T) :
    (∫ z, blockArea T z.1 z.2 ∂((blockMeasure T 1).prod (blockMeasure T 1))) / (T : ℝ) = 2 := by
  rw [integral_blockArea_eq hT (by simp), geoDAoIRateExpr_natCast]
  simp [zero_pow (by omega : T ≠ 0), zero_pow (by omega : 2 * T ≠ 0)]

/-- Boundary case `T = 1`: two-block AoI area equals `2` for every `p : unitInterval`. -/
theorem integral_blockArea_T_one (p : unitInterval) :
    ∫ z, blockArea 1 z.1 z.2 ∂((blockMeasure 1 p).prod (blockMeasure 1 p)) = 2 := by
  have hconst : ∀ z : (Fin 1 → Bool) × (Fin 1 → Bool), blockArea 1 z.1 z.2 = 2 := fun z ↦ by
    rw [blockArea_def, Fin.sum_univ_one, blockTrajectory_def]
    dsimp only
    rw [geoDAoI_T_one _ le_rfl le_rfl (Nat.le_add_right 1 _)]
    norm_num
  simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]

/-- Pathwise lower bound `1 ≤ blockValidCount T bPrev bCur` for every `1 ≤ T`. -/
theorem one_le_blockValidCount {T : ℕ} (hT : 1 ≤ T) (bPrev bCur : Fin T → Bool) :
    1 ≤ blockValidCount T bPrev bCur := by
  rcases Nat.eq_zero_or_pos (blockCount bPrev) with hk0 | hkpos
  · rcases Nat.lt_trichotomy (blockCount bCur) 1 with hn0 | hn1 | hn2
    · rw [blockValidCount_zero_zero hT hk0 (by omega)]
    · rw [blockValidCount_zero_one hT hk0 hn1]
    · rw [blockValidCount_zero_ge_two (by omega) (blockCount_le bCur) hk0 rfl]
      have : (2 : ℝ) ≤ (blockCount bCur : ℝ) := by exact_mod_cast (by omega : 2 ≤ blockCount bCur)
      linarith
  · rcases Nat.lt_trichotomy (blockCount bCur) 1 with hn0 | hn1 | hn2
    · rw [blockValidCount_pos_zero hkpos (blockCount_le bPrev) rfl (by omega)]
    · rw [blockValidCount_pos_one hkpos (blockCount_le bPrev) rfl hn1]; split_ifs <;> norm_num
    · rw [blockValidCount_pos_ge_two hkpos (blockCount_le bPrev) (by omega)
        (blockCount_le bCur) rfl rfl]
      exact_mod_cast (by omega : 1 ≤ blockCount bCur)

/-- Exact two-block expected valid update count for every `1 ≤ T` and `p : unitInterval`. -/
theorem integral_blockValidCount_eq {T : ℕ} (hT : 1 ≤ T) (p : unitInterval) :
    ∫ z, blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      (1 - (p : ℝ)) ^ (2 * T - 1) + (1 - (p : ℝ)) ^ (T - 1) * ((T : ℝ) - 1) * (p : ℝ) +
        (T : ℝ) * (p : ℝ) - ((T : ℝ) - 1) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (T - 1) := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_prod_blockMeasure_six_regimes hT p (blockValidCount T)]
  rw [setIntegral_blockValidCount_zero_zero hT p, setIntegral_blockValidCount_zero_one hT p]
  have h0n : ∑ n ∈ Finset.Icc 2 T, ∫ z in stateEvent T 0 n,
        blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      bTerm T p 0 * ((∑ n ∈ Finset.Icc 2 T, (n : ℝ) * bTerm T p n) -
        ∑ n ∈ Finset.Icc 2 T, bTerm T p n) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [setIntegral_blockValidCount_zero_ge_two hn.1 hn.2 p, stateEvent_measureReal_eq]
    dsimp [bTerm]; ring
  have hk0 : ∑ k ∈ Finset.Icc 1 T, ∫ z in stateEvent T k 0,
        blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      bTerm T p 0 * ∑ k ∈ Finset.Icc 1 T, bTerm T p k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [setIntegral_blockValidCount_pos_zero hk.1 hk.2 p, stateEvent_measureReal_eq]
    dsimp [bTerm]; ring
  have hk1 : ∑ k ∈ Finset.Icc 1 T, ∫ z in stateEvent T k 1,
        blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      bTerm T p 1 * ((2 - 1 / (T : ℝ)) * (∑ k ∈ Finset.Icc 1 T, bTerm T p k) -
        (((T : ℝ) - 1) / (T : ℝ) ^ 2) * (∑ k ∈ Finset.Icc 1 T, (k : ℝ) * bTerm T p k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [setIntegral_blockValidCount_pos_one hk.1 hk.2 p, stateEvent_measureReal_eq]
    dsimp [bTerm]; field_simp [hTne]
  have hkn : ∑ k ∈ Finset.Icc 1 T, ∑ n ∈ Finset.Icc 2 T, ∫ z in stateEvent T k n,
        blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      (∑ k ∈ Finset.Icc 1 T, bTerm T p k) * (∑ n ∈ Finset.Icc 2 T, (n : ℝ) * bTerm T p n) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [setIntegral_blockValidCount_pos_ge_two hk.1 hk.2 hn.1 hn.2 p, stateEvent_measureReal_eq]
    dsimp [bTerm]; ring
  rw [h0n, hk0, hk1, hkn, stateEvent_measureReal_eq, stateEvent_measureReal_eq,
    sum_Icc1_bTerm hT, sum_Icc1_id_bTerm hT, sum_Icc2_bTerm hT, sum_Icc2_id_bTerm hT,
    bTerm_zero, bTerm_one hT]
  rcases pow_q_identities hT (1 - (p : ℝ)) with ⟨hqT, _, _, hq2Tm1, _⟩
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one,
    mul_one, one_mul, Nat.sub_zero]
  rw [hqT, hq2Tm1]; field_simp [hTne]; ring

/-- Expected valid update count per period is at least `1` for every `1 ≤ T` and `p`. -/
theorem one_le_integral_blockValidCount {T : ℕ} (hT : 1 ≤ T) (p : unitInterval) :
    1 ≤ ∫ z, blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) := by
  have h1 : (1 : ℝ) = ∫ _ : (Fin T → Bool) × (Fin T → Bool), (1 : ℝ)
      ∂((blockMeasure T p).prod (blockMeasure T p)) := by
    rw [integral_const, probReal_univ, one_smul]
  rw [h1]
  exact integral_mono Integrable.of_finite Integrable.of_finite fun z ↦
    one_le_blockValidCount hT z.1 z.2

/-- Exact two-block expected peak AoI sum for `1 ≤ T` and `0 < p`. -/
theorem integral_blockPeakSum_eq {T : ℕ} (hT : 1 ≤ T) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    ∫ z, blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      2 * (T : ℝ) + (1 - (p : ℝ)) ^ (2 * T - 1) *
          (2 / (p : ℝ) - ((p : ℝ) / 2 - 2) * ((T : ℝ) - 1)) +
        (1 - (p : ℝ)) ^ (T - 1) *
          (2 - 2 / (p : ℝ) - (p : ℝ) / 2 - (T : ℝ) * (p : ℝ) / 2 + (T : ℝ) ^ 2 * (p : ℝ)) -
        ((T : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ)) ^ (T - 1) *
          ((1 - (1 - (p : ℝ)) ^ T) / 2 + (T : ℝ) * (p : ℝ)) := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpne : (p : ℝ) ≠ 0 := hp.ne'
  rw [integral_prod_blockMeasure_six_regimes hT p (blockPeakSum T)]
  rw [setIntegral_blockPeakSum_zero_zero hT p, setIntegral_blockPeakSum_zero_one hT p]
  have h0n : ∑ n ∈ Finset.Icc 2 T, ∫ z in stateEvent T 0 n,
        blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      bTerm T p 0 * ((3 * (T : ℝ) + 2) * (∑ n ∈ Finset.Icc 2 T, bTerm T p n) -
        4 * ((T : ℝ) + 1) * (∑ n ∈ Finset.Icc 2 T, bTerm T p n / ((n : ℝ) + 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [setIntegral_blockPeakSum_zero_ge_two hn.1 hn.2 p, stateEvent_measureReal_eq]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp [bTerm]; field_simp [hn1]; ring
  have hk0 : ∑ k ∈ Finset.Icc 1 T, ∫ z in stateEvent T k 0,
        blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      bTerm T p 0 * (((T : ℝ) - 1) * (∑ k ∈ Finset.Icc 1 T, bTerm T p k) +
        2 * ((T : ℝ) + 1) * (∑ k ∈ Finset.Icc 1 T, bTerm T p k / ((k : ℝ) + 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [setIntegral_blockPeakSum_pos_zero hk.1 hk.2 p, stateEvent_measureReal_eq]
    have hk1' : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp [bTerm]; field_simp [hk1']; ring
  have hk1 : ∑ k ∈ Finset.Icc 1 T, ∫ z in stateEvent T k 1,
        blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      bTerm T p 1 * (((3 * (T : ℝ) - 2) * ((T : ℝ) - 1) / (2 * (T : ℝ))) *
          (∑ k ∈ Finset.Icc 1 T, bTerm T p k) +
        ((3 * (T : ℝ) - 1) * ((T : ℝ) + 1) / (T : ℝ)) *
          (∑ k ∈ Finset.Icc 1 T, bTerm T p k / ((k : ℝ) + 1)) -
        (((T : ℝ) - 1) / (T : ℝ)) * (∑ k ∈ Finset.Icc 1 T, (k : ℝ) * bTerm T p k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [setIntegral_blockPeakSum_pos_one hk.1 hk.2 p, stateEvent_measureReal_eq]
    have hk1' : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp [bTerm]; field_simp [hTne, hk1']; ring
  have hkn : ∑ k ∈ Finset.Icc 1 T, ∑ n ∈ Finset.Icc 2 T, ∫ z in stateEvent T k n,
        blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
      2 * (T : ℝ) * (∑ k ∈ Finset.Icc 1 T, bTerm T p k) * (∑ n ∈ Finset.Icc 2 T, bTerm T p n) +
        3 * ((T : ℝ) + 1) * (∑ k ∈ Finset.Icc 1 T, bTerm T p k / ((k : ℝ) + 1)) *
          (∑ n ∈ Finset.Icc 2 T, bTerm T p n) -
        3 * ((T : ℝ) + 1) * (∑ k ∈ Finset.Icc 1 T, bTerm T p k) *
          (∑ n ∈ Finset.Icc 2 T, bTerm T p n / ((n : ℝ) + 1)) := by
    have hinner : ∀ k ∈ Finset.Icc 1 T, ∑ n ∈ Finset.Icc 2 T, ∫ z in stateEvent T k n,
          blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) =
        (2 * (T : ℝ) * bTerm T p k + 3 * ((T : ℝ) + 1) * (bTerm T p k / ((k : ℝ) + 1))) *
            (∑ n ∈ Finset.Icc 2 T, bTerm T p n) -
          3 * ((T : ℝ) + 1) * bTerm T p k *
            (∑ n ∈ Finset.Icc 2 T, bTerm T p n / ((n : ℝ) + 1)) := by
      intro k hk; rw [Finset.mem_Icc] at hk
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      rw [setIntegral_blockPeakSum_pos_ge_two hk.1 hk.2 hn.1 hn.2 p, stateEvent_measureReal_eq]
      have hk1' : (k : ℝ) + 1 ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp [bTerm]; field_simp [hk1', hn1]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [h0n, hk0, hk1, hkn, stateEvent_measureReal_eq, stateEvent_measureReal_eq,
    sum_Icc1_bTerm hT, sum_Icc1_id_bTerm hT, sum_Icc1_inv_bTerm hT hpne, sum_Icc2_bTerm hT,
    sum_Icc2_inv_bTerm hT hpne, bTerm_zero, bTerm_one hT]
  rcases pow_q_identities hT (1 - (p : ℝ)) with ⟨hqT, hqT1, _, hq2Tm1, _⟩
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one,
    mul_one, one_mul, Nat.sub_zero]
  rw [hqT, hqT1, hq2Tm1]
  have hT1ne : (T : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hTne, hpne, hT1ne]; ring

/-- Exact two-block PAoI ratio `E[A] / E[V]` equals `geoDExactPAoIRateExpr p T` for `1 ≤ T`,
`0 < p`. -/
theorem integral_blockPeakSum_div_validCount_eq {T : ℕ} (hT : 1 ≤ T) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    (∫ z, blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))) /
        (∫ z, blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))) =
      geoDExactPAoIRateExpr (p : ℝ) (T : ℝ) := by
  rw [integral_blockPeakSum_eq hT hp, integral_blockValidCount_eq hT p,
    geoDExactPAoIRateExpr_natCast (p : ℝ) hT]

/-- Boundary case `p = 0`: two-block expected valid count equals `1`. -/
theorem integral_blockValidCount_zero {T : ℕ} (hT : 1 ≤ T) :
    ∫ z, blockValidCount T z.1 z.2 ∂((blockMeasure T 0).prod (blockMeasure T 0)) = 1 := by
  rw [integral_blockValidCount_eq hT 0]; simp

/-- Boundary case `p = 0`: two-block expected peak AoI sum equals `2 * T`. -/
theorem integral_blockPeakSum_zero {T : ℕ} (hT : 1 ≤ T) :
    ∫ z, blockPeakSum T z.1 z.2 ∂((blockMeasure T 0).prod (blockMeasure T 0)) = 2 * (T : ℝ) := by
  rw [integral_prod_blockMeasure_zero hT, setIntegral_blockPeakSum_zero_zero hT 0,
    stateEvent_measureReal_eq]
  simp

/-- Boundary case `p = 0`: two-block PAoI ratio equals `2 * T`. -/
theorem integral_blockPeakSum_div_validCount_zero {T : ℕ} (hT : 1 ≤ T) :
    (∫ z, blockPeakSum T z.1 z.2 ∂((blockMeasure T 0).prod (blockMeasure T 0))) /
        (∫ z, blockValidCount T z.1 z.2 ∂((blockMeasure T 0).prod (blockMeasure T 0))) =
      2 * (T : ℝ) := by
  rw [integral_blockPeakSum_zero hT, integral_blockValidCount_zero hT, div_one]

/-- Boundary case `p = 1`: two-block expected valid count equals `T`. -/
theorem integral_blockValidCount_one {T : ℕ} (hT : 1 ≤ T) :
    ∫ z, blockValidCount T z.1 z.2 ∂((blockMeasure T 1).prod (blockMeasure T 1)) = (T : ℝ) := by
  rw [integral_blockValidCount_eq hT 1]
  simp [zero_pow (by omega : 2 * T - 1 ≠ 0)]; ring

/-- Boundary case `p = 1`: two-block expected peak AoI sum equals `2 * T`. -/
theorem integral_blockPeakSum_one {T : ℕ} (hT : 1 ≤ T) :
    ∫ z, blockPeakSum T z.1 z.2 ∂((blockMeasure T 1).prod (blockMeasure T 1)) = 2 * (T : ℝ) := by
  rw [integral_blockPeakSum_eq hT (by simp)]
  simp only [Set.Icc.coe_one, sub_self, zero_pow (by omega : 2 * T - 1 ≠ 0),
    zero_pow (by omega : T ≠ 0), zero_mul, add_zero, div_one, mul_one, sub_zero]
  rcases eq_or_lt_of_le hT with rfl | hT2
  · norm_num
  · rw [zero_pow (by omega : T - 1 ≠ 0)]; ring

/-- Boundary case `p = 1`: two-block PAoI ratio equals `2`. -/
theorem integral_blockPeakSum_div_validCount_one {T : ℕ} (hT : 1 ≤ T) :
    (∫ z, blockPeakSum T z.1 z.2 ∂((blockMeasure T 1).prod (blockMeasure T 1))) /
        (∫ z, blockValidCount T z.1 z.2 ∂((blockMeasure T 1).prod (blockMeasure T 1))) = 2 := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_blockPeakSum_one hT, integral_blockValidCount_one hT, mul_div_cancel_right₀ 2 hTne]

/-- Boundary case `T = 1`: two-block expected valid count equals `1` for every `p`. -/
theorem integral_blockValidCount_T_one (p : unitInterval) :
    ∫ z, blockValidCount 1 z.1 z.2 ∂((blockMeasure 1 p).prod (blockMeasure 1 p)) = 1 := by
  rw [integral_blockValidCount_eq le_rfl p]; simp

/-- Boundary case `T = 1`: two-block expected peak AoI sum equals `2` for every `p`. -/
theorem integral_blockPeakSum_T_one (p : unitInterval) :
    ∫ z, blockPeakSum 1 z.1 z.2 ∂((blockMeasure 1 p).prod (blockMeasure 1 p)) = 2 := by
  have hconst : ∀ z : (Fin 1 → Bool) × (Fin 1 → Bool), blockPeakSum 1 z.1 z.2 = 2 := fun z ↦ by
    rw [blockPeakSum_def, Fin.sum_univ_one, blockTrajectory_def]
    dsimp only
    rw [geoDIsValid_T_one _ le_rfl le_rfl (Nat.le_add_right 1 _),
      geoDAoI_T_one _ le_rfl le_rfl (Nat.le_add_right 1 _)]
    norm_num
  simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]

/-- Boundary case `T = 1`: two-block PAoI ratio equals `2` for every `p`. -/
theorem integral_blockPeakSum_div_validCount_T_one (p : unitInterval) :
    (∫ z, blockPeakSum 1 z.1 z.2 ∂((blockMeasure 1 p).prod (blockMeasure 1 p))) /
        (∫ z, blockValidCount 1 z.1 z.2 ∂((blockMeasure 1 p).prod (blockMeasure 1 p))) = 2 := by
  rw [integral_blockPeakSum_T_one p, integral_blockValidCount_T_one p, div_one]

/-! ### 3. General Stochastic Period-`m` Expectations and Cesàro Convergence -/

private lemma blockMeasure_eq_pi_boolBernoulli (T : ℕ) (p : unitInterval) :
    Measure.pi (fun _ : Fin T ↦ boolBernoulli p) = blockMeasure T p := by
  rw [blockMeasure_def]; simp_rw [boolBernoulli_def]

private lemma aemeasurable_geoDState {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} {finishA : ℕ → Ω → Bool} (hmeas : ∀ k, AEMeasurable (finishA k) P)
    (st₀ : ℤ × ℤ) (n : ℕ) :
    AEMeasurable (fun ω ↦ geoDState T (fun k ↦ finishA k ω) st₀ n) P := by
  induction n with
  | zero => exact aemeasurable_const
  | succ n ih =>
    exact
      (Measurable.of_discrete (f := fun x : (ℤ × ℤ) × Bool ↦
        geoDStep T n x.1 x.2)).comp_aemeasurable (ih.prodMk (hmeas n))

private lemma geoDAoI_le_add_sub (T : ℕ) (f : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    geoDAoI T f st₀ n ≤ (n + 1 : ℤ) - st₀.1 := by
  have hmono : st₀.1 ≤ (geoDState T f st₀ n).1 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact le_trans ih (geoDState_fst_mono T f st₀ n)
  rw [geoDAoI_def]; omega

private lemma integrable_geoDAoI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ} {finishA : ℕ → Ω → Bool}
    (hmeas : ∀ k, AEMeasurable (finishA k) P) {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0)
    (n : ℕ) :
    Integrable (fun ω ↦ (geoDAoI T (fun k ↦ finishA k ω) st₀ n : ℝ)) P := by
  have heq : (fun ω ↦ (geoDAoI T (fun k ↦ finishA k ω) st₀ n : ℝ)) =
      fun ω ↦ (((n + 1 : ℤ) - (geoDState T (fun k ↦ finishA k ω) st₀ n).1 : ℤ) : ℝ) := by
    funext ω; rw [geoDAoI_def]
  rw [heq]
  refine Integrable.of_bound
    ((Measurable.of_discrete
      (f := fun st : ℤ × ℤ ↦ (((n + 1 : ℤ) - st.1 : ℤ) : ℝ))).comp_aemeasurable
      (aemeasurable_geoDState (T := T) hmeas st₀ n)).aestronglyMeasurable
    ((n + 1 : ℝ) - (st₀.1 : ℝ)) (ae_of_all P fun ω ↦ ?_)
  have hlo :
      (0 : ℝ) ≤ (((n + 1 : ℤ) - (geoDState T (fun k ↦ finishA k ω) st₀ n).1 : ℤ) : ℝ) := by
    rw [← geoDAoI_def]
    exact_mod_cast le_trans (by omega : (0 : ℤ) ≤ 1) (one_le_geoDAoI T _ h1 h2 n)
  have hhi : (((n + 1 : ℤ) - (geoDState T (fun k ↦ finishA k ω) st₀ n).1 : ℤ) : ℝ) ≤
      (n + 1 : ℝ) - (st₀.1 : ℝ) := by
    rw [← geoDAoI_def]
    exact_mod_cast geoDAoI_le_add_sub T _ st₀ n
  rw [Real.norm_eq_abs, abs_of_nonneg hlo]; exact hhi

private lemma integrable_geoDIsValid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ} {finishA : ℕ → Ω → Bool}
    (hmeas : ∀ k, AEMeasurable (finishA k) P) (st₀ : ℤ × ℤ) (n : ℕ) :
    Integrable (fun ω ↦ if geoDIsValid T (fun k ↦ finishA k ω) st₀ n then (1 : ℝ) else 0) P := by
  have hm : AEMeasurable
      (fun ω ↦ if geoDIsValid T (fun k ↦ finishA k ω) st₀ n then (1 : ℝ) else 0) P :=
    (Measurable.of_discrete (f := fun st : (ℤ × ℤ) × (ℤ × ℤ) ↦
      if decide (st.1.1 < st.2.1) then (1 : ℝ) else 0)).comp_aemeasurable
      ((aemeasurable_geoDState (T := T) hmeas st₀ n).prodMk
        (aemeasurable_geoDState (T := T) hmeas st₀ (n + 1)))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
  split_ifs <;> simp

private lemma integrable_geoDPeak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ} {finishA : ℕ → Ω → Bool}
    (hmeas : ∀ k, AEMeasurable (finishA k) P) {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0)
    (n : ℕ) :
    Integrable (fun ω ↦ (geoDPeak T (fun k ↦ finishA k ω) st₀ n : ℝ)) P := by
  have heq : (fun ω ↦ (geoDPeak T (fun k ↦ finishA k ω) st₀ n : ℝ)) =
      fun ω ↦ if decide ((geoDState T (fun k ↦ finishA k ω) st₀ n).1 <
          (geoDState T (fun k ↦ finishA k ω) st₀ (n + 1)).1) then
        (((n + 1 : ℤ) - (geoDState T (fun k ↦ finishA k ω) st₀ n).1 : ℤ) : ℝ)
      else 0 := by
    funext ω; rw [geoDPeak_def, geoDIsValid_def, geoDAoI_def]
    cases decide ((geoDState T (fun k ↦ finishA k ω) st₀ n).1 <
        (geoDState T (fun k ↦ finishA k ω) st₀ (n + 1)).1) <;> simp
  have hm : AEMeasurable (fun ω ↦ (geoDPeak T (fun k ↦ finishA k ω) st₀ n : ℝ)) P := by
    rw [heq]
    exact (Measurable.of_discrete (f := fun st : (ℤ × ℤ) × (ℤ × ℤ) ↦
      if decide (st.1.1 < st.2.1) then (((n + 1 : ℤ) - st.1.1 : ℤ) : ℝ) else 0)).comp_aemeasurable
      ((aemeasurable_geoDState (T := T) hmeas st₀ n).prodMk
        (aemeasurable_geoDState (T := T) hmeas st₀ (n + 1)))
  refine Integrable.of_bound hm.aestronglyMeasurable ((n + 1 : ℝ) - (st₀.1 : ℝ))
    (ae_of_all P fun ω ↦ ?_)
  rw [geoDPeak_def]; split_ifs
  · have hlo : (0 : ℝ) ≤ (geoDAoI T (fun k ↦ finishA k ω) st₀ n : ℝ) := by
      exact_mod_cast le_trans (by omega : (0 : ℤ) ≤ 1) (one_le_geoDAoI T _ h1 h2 n)
    have hhi : (geoDAoI T (fun k ↦ finishA k ω) st₀ n : ℝ) ≤ (n + 1 : ℝ) - (st₀.1 : ℝ) := by
      exact_mod_cast geoDAoI_le_add_sub T _ st₀ n
    rw [Real.norm_eq_abs, abs_of_nonneg hlo]; exact hhi
  · simp only [Int.cast_zero, norm_zero]
    have h1R : (st₀.1 : ℝ) ≤ 0 := by exact_mod_cast h1
    linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma period_sum_integral_eq_block {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {T : ℕ} (hT : 1 ≤ T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {m : ℕ} (hm : 1 ≤ m) (g : Fin T → Ω → ℝ) (F : (Fin T → Bool) → (Fin T → Bool) → ℝ)
    (hgint : ∀ s : Fin T, Integrable (g s) P)
    (hpt : ∀ ω, ∑ s : Fin T, g s ω =
      F (periodBlock T (fun k ↦ finishA k ω) (m - 1)) (periodBlock T (fun k ↦ finishA k ω) m)) :
    ∑ s : Fin T, ∫ ω, g s ω ∂P =
      ∫ z, F z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) := by
  have hpair := periodBlock_pair_hasLaw hT hindep hlaw hm
  rw [blockMeasure_eq_pi_boolBernoulli] at hpair
  rw [← integral_finsetSum Finset.univ (fun s _ ↦ hgint s)]
  simp_rw [hpt]
  have hmap := integral_map (μ := P) hpair.aemeasurable
    (Measurable.of_discrete (f := fun z : (Fin T → Bool) × (Fin T → Bool) ↦ F z.1 z.2)
      ).aestronglyMeasurable
  rw [hpair.map_eq] at hmap; exact hmap.symm

private lemma sum_integral_geoDAoI_period {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {T : ℕ} (hT : 1 ≤ T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∑ s : Fin T, ∫ ω, (geoDAoI T (fun k ↦ finishA k ω) st₀ (m * T + s.1) : ℝ) ∂P =
      ∫ z, blockArea T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) := by
  have := hindep.isProbabilityMeasure
  exact period_sum_integral_eq_block hT hindep hlaw hm _ (blockArea T)
    (fun s ↦ integrable_geoDAoI (fun k ↦ (hlaw k).aemeasurable) h1 h2 _)
    (fun ω ↦ geoDAoI_period_sum_eq_blockArea hT (fun k ↦ finishA k ω) h1 h2 hm)

private lemma sum_integral_geoDIsValid_period {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {T : ℕ} (hT : 1 ≤ T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∑ s : Fin T, ∫ ω,
        (if geoDIsValid T (fun k ↦ finishA k ω) st₀ (m * T + s.1) then (1 : ℝ) else 0) ∂P =
      ∫ z, blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) := by
  have := hindep.isProbabilityMeasure
  exact period_sum_integral_eq_block hT hindep hlaw hm _ (blockValidCount T)
    (fun s ↦ integrable_geoDIsValid (fun k ↦ (hlaw k).aemeasurable) st₀ _)
    (fun ω ↦ geoDIsValid_period_sum_eq_blockValidCount hT (fun k ↦ finishA k ω) h1 h2 hm)

private lemma sum_integral_geoDPeak_period {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {T : ℕ} (hT : 1 ≤ T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∑ s : Fin T, ∫ ω, (geoDPeak T (fun k ↦ finishA k ω) st₀ (m * T + s.1) : ℝ) ∂P =
      ∫ z, blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) := by
  have := hindep.isProbabilityMeasure
  exact period_sum_integral_eq_block hT hindep hlaw hm _ (blockPeakSum T)
    (fun s ↦ integrable_geoDPeak (fun k ↦ (hlaw k).aemeasurable) h1 h2 _)
    (fun ω ↦ geoDPeak_period_sum_eq_blockPeakSum hT (fun k ↦ finishA k ω) h1 h2 hm)

/-- Exact period-`m` (`m ≥ 1`) expected AoI rate equals `geoDAoIRateExpr p T` for `1 ≤ T`,
`0 < p`. -/
theorem geoD_period_expected_aoi_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {T : ℕ} (hT : 1 ≤ T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    (∑ s : Fin T, ∫ ω, (geoDAoI T (fun k ↦ finishA k ω) st₀ (m * T + s.1) : ℝ) ∂P) / (T : ℝ) =
      geoDAoIRateExpr (p : ℝ) (T : ℝ) := by
  rw [sum_integral_geoDAoI_period hT hindep hlaw h1 h2 hm, integral_blockArea_eq hT hp]

/-- Boundary case `p = 0`: period-`m` (`m ≥ 1`) expected AoI rate equals `(3 * T + 1) / 2`. -/
theorem geoD_period_expected_aoi_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} (hT : 1 ≤ T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli 0) P)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    (∑ s : Fin T, ∫ ω, (geoDAoI T (fun k ↦ finishA k ω) st₀ (m * T + s.1) : ℝ) ∂P) / (T : ℝ) =
      (3 * (T : ℝ) + 1) / 2 := by
  rw [sum_integral_geoDAoI_period hT hindep hlaw h1 h2 hm, integral_blockArea_zero hT]

/-- Boundary case `p = 1`: period-`m` (`m ≥ 1`) expected AoI rate equals `2`. -/
theorem geoD_period_expected_aoi_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} (hT : 1 ≤ T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli 1) P)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    (∑ s : Fin T, ∫ ω, (geoDAoI T (fun k ↦ finishA k ω) st₀ (m * T + s.1) : ℝ) ∂P) / (T : ℝ) =
      2 := by
  rw [sum_integral_geoDAoI_period hT hindep hlaw h1 h2 hm, integral_blockArea_one hT]

/-- Boundary case `T = 1`: period-`m` (`m ≥ 1`) expected AoI equals `2` for every `p`. -/
theorem geoD_period_expected_aoi_T_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    (∑ s : Fin 1, ∫ ω, (geoDAoI 1 (fun k ↦ finishA k ω) st₀ (m * 1 + s.1) : ℝ) ∂P) / (1 : ℝ) =
      2 := by
  rw [sum_integral_geoDAoI_period le_rfl hindep hlaw h1 h2 hm, integral_blockArea_T_one p, div_one]

/-- Exact period-`m` (`m ≥ 1`) expected valid update count for every `1 ≤ T` and `p`. -/
theorem geoD_period_expected_valid_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {T : ℕ} (hT : 1 ≤ T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∑ s : Fin T, ∫ ω,
        (if geoDIsValid T (fun k ↦ finishA k ω) st₀ (m * T + s.1) then (1 : ℝ) else 0) ∂P =
      (1 - (p : ℝ)) ^ (2 * T - 1) + (1 - (p : ℝ)) ^ (T - 1) * ((T : ℝ) - 1) * (p : ℝ) +
        (T : ℝ) * (p : ℝ) - ((T : ℝ) - 1) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (T - 1) := by
  rw [sum_integral_geoDIsValid_period hT hindep hlaw h1 h2 hm, integral_blockValidCount_eq hT p]

/-- Exact period-`m` (`m ≥ 1`) expected peak AoI sum for `1 ≤ T` and `0 < p`. -/
theorem geoD_period_expected_peak_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {T : ℕ} (hT : 1 ≤ T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∑ s : Fin T, ∫ ω, (geoDPeak T (fun k ↦ finishA k ω) st₀ (m * T + s.1) : ℝ) ∂P =
      2 * (T : ℝ) + (1 - (p : ℝ)) ^ (2 * T - 1) *
          (2 / (p : ℝ) - ((p : ℝ) / 2 - 2) * ((T : ℝ) - 1)) +
        (1 - (p : ℝ)) ^ (T - 1) *
          (2 - 2 / (p : ℝ) - (p : ℝ) / 2 - (T : ℝ) * (p : ℝ) / 2 + (T : ℝ) ^ 2 * (p : ℝ)) -
        ((T : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ)) ^ (T - 1) *
          ((1 - (1 - (p : ℝ)) ^ T) / 2 + (T : ℝ) * (p : ℝ)) := by
  rw [sum_integral_geoDPeak_period hT hindep hlaw h1 h2 hm, integral_blockPeakSum_eq hT hp]

/-- Exact period-`m` (`m ≥ 1`) PAoI ratio equals `geoDExactPAoIRateExpr p T` for `1 ≤ T`,
`0 < p`. -/
theorem geoD_period_paoi_ratio_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {T : ℕ} (hT : 1 ≤ T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    (∑ s : Fin T, ∫ ω, (geoDPeak T (fun k ↦ finishA k ω) st₀ (m * T + s.1) : ℝ) ∂P) /
        (∑ s : Fin T, ∫ ω,
          (if geoDIsValid T (fun k ↦ finishA k ω) st₀ (m * T + s.1) then (1 : ℝ) else 0) ∂P) =
      geoDExactPAoIRateExpr (p : ℝ) (T : ℝ) := by
  rw [sum_integral_geoDPeak_period hT hindep hlaw h1 h2 hm,
    sum_integral_geoDIsValid_period hT hindep hlaw h1 h2 hm,
    integral_blockPeakSum_div_validCount_eq hT hp]

private lemma sum_range_mul_blocks (T q : ℕ) (a : ℕ → ℝ) :
    ∑ t ∈ Finset.range (q * T), a t = ∑ m ∈ Finset.range q, ∑ s : Fin T, a (m * T + s.1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ,
      (Fin.sum_univ_eq_sum_range (fun x ↦ a (q * T + x)) T).symm]

private lemma tendsto_cesaro_of_periodic_block_sum {T : ℕ} (hT : 1 ≤ T) {a : ℕ → ℝ} {C : ℝ}
    (hnn : ∀ t, 0 ≤ a t) (hper : ∀ m, 1 ≤ m → ∑ s : Fin T, a (m * T + s.1) = C) :
    Tendsto (fun N : ℕ ↦ (∑ t ∈ Finset.range N, a t) / (N : ℝ)) atTop (nhds (C / (T : ℝ))) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hCnn : 0 ≤ C := by
    rw [← hper 1 le_rfl]; exact Finset.sum_nonneg fun s _ ↦ hnn _
  set S₀ : ℝ := ∑ s : Fin T, a (0 * T + s.1)
  have hlo : Tendsto (fun N : ℕ ↦ C / (T : ℝ) + (S₀ - 2 * C) / (N : ℝ)) atTop
      (nhds (C / (T : ℝ))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := C / (T : ℝ))).add
      ((tendsto_const_nhds (x := S₀ - 2 * C)).div_atTop tendsto_natCast_atTop_atTop)
  have hhi : Tendsto (fun N : ℕ ↦ C / (T : ℝ) + S₀ / (N : ℝ)) atTop (nhds (C / (T : ℝ))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := C / (T : ℝ))).add
      ((tendsto_const_nhds (x := S₀)).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop T] with N hNT
    have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le hT hNT
    set q := N / T; set r := N % T
    have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hT).mpr (by simpa using hNT)
    have hrT : r < T := Nat.mod_lt N hT
    have hN_eq : q * T + r = N := by rw [mul_comm]; exact Nat.div_add_mod N T
    have hsplit : ∑ t ∈ Finset.range N, a t =
        S₀ + ((q - 1 : ℕ) : ℝ) * C + ∑ s ∈ Finset.range r, a (q * T + s) := by
      rw [← hN_eq, Finset.sum_range_add, sum_range_mul_blocks]
      obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, (Nat.sub_add_cancel hq1).symm⟩
      rw [hk, Nat.add_sub_cancel, Finset.sum_range_succ']
      have hmid : ∑ m ∈ Finset.range k, ∑ s : Fin T, a ((m + 1) * T + s.1) = (k : ℝ) * C := by
        rw [Finset.sum_congr rfl fun m _ ↦ hper (m + 1) (by omega), Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      rw [hmid]; dsimp only [S₀]; ring
    have htail_nn : 0 ≤ ∑ s ∈ Finset.range r, a (q * T + s) := Finset.sum_nonneg fun _ _ ↦ hnn _
    have hqR : ((q - 1 : ℕ) : ℝ) * (T : ℝ) = (N : ℝ) - (r : ℝ) - (T : ℝ) := by
      have h1 : (q : ℝ) * (T : ℝ) + (r : ℝ) = (N : ℝ) := by exact_mod_cast hN_eq
      rw [Nat.cast_sub hq1, Nat.cast_one]; linarith
    have hrR : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast hrT.le
    rw [hsplit, le_div_iff₀ hNpos, add_mul, div_mul_cancel₀ _ hNpos.ne']
    have hmul : (C / (T : ℝ)) * (N : ℝ) - 2 * C ≤ ((q - 1 : ℕ) : ℝ) * C := by
      rw [← mul_le_mul_iff_of_pos_right hTpos]
      have h1 : ((q - 1 : ℕ) : ℝ) * C * (T : ℝ) = ((N : ℝ) - (r : ℝ) - (T : ℝ)) * C := by
        calc ((q - 1 : ℕ) : ℝ) * C * (T : ℝ) = ((q - 1 : ℕ) : ℝ) * (T : ℝ) * C := by ring
          _ = ((N : ℝ) - (r : ℝ) - (T : ℝ)) * C := by rw [hqR]
      have hNC : (C / (T : ℝ)) * (N : ℝ) * (T : ℝ) = (N : ℝ) * C := by
        field_simp [hTpos.ne']
      rw [h1, sub_mul, hNC]
      nlinarith
    linarith
  · filter_upwards [eventually_ge_atTop T] with N hNT
    have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le hT hNT
    set q := N / T; set r := N % T
    have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hT).mpr (by simpa using hNT)
    have hrT : r < T := Nat.mod_lt N hT
    have hN_eq : q * T + r = N := by rw [mul_comm]; exact Nat.div_add_mod N T
    have hsplit : ∑ t ∈ Finset.range N, a t =
        S₀ + ((q - 1 : ℕ) : ℝ) * C + ∑ s ∈ Finset.range r, a (q * T + s) := by
      rw [← hN_eq, Finset.sum_range_add, sum_range_mul_blocks]
      obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, (Nat.sub_add_cancel hq1).symm⟩
      rw [hk, Nat.add_sub_cancel, Finset.sum_range_succ']
      have hmid : ∑ m ∈ Finset.range k, ∑ s : Fin T, a ((m + 1) * T + s.1) = (k : ℝ) * C := by
        rw [Finset.sum_congr rfl fun m _ ↦ hper (m + 1) (by omega), Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      rw [hmid]; dsimp only [S₀]; ring
    have htail_le : ∑ s ∈ Finset.range r, a (q * T + s) ≤ C := by
      calc ∑ s ∈ Finset.range r, a (q * T + s)
          ≤ ∑ s ∈ Finset.range T, a (q * T + s) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrT.le) fun _ _ _ ↦ hnn _
        _ = ∑ s : Fin T, a (q * T + s.1) := (Fin.sum_univ_eq_sum_range _ T).symm
        _ = C := hper q hq1
    have hqR : ((q : ℝ)) * (T : ℝ) ≤ (N : ℝ) := by
      have h1 : (q : ℝ) * (T : ℝ) + (r : ℝ) = (N : ℝ) := by exact_mod_cast hN_eq
      linarith [Nat.cast_nonneg (α := ℝ) r]
    rw [hsplit, div_le_iff₀ hNpos, add_mul, div_mul_cancel₀ _ hNpos.ne']
    have hsub : ((q - 1 : ℕ) : ℝ) * C + C = (q : ℝ) * C := by
      rw [Nat.cast_sub hq1, Nat.cast_one]; ring
    have hmul : (q : ℝ) * C ≤ (C / (T : ℝ)) * (N : ℝ) := by
      have hNC : (C / (T : ℝ)) * (N : ℝ) * (T : ℝ) = (N : ℝ) * C := by
        field_simp [hTpos.ne']
      rw [← mul_le_mul_iff_of_pos_right hTpos, hNC]
      nlinarith
    linarith

/-- Cesàro convergence of time-averaged expected `Geo-D` AoI to `geoDAoIRateExpr p T` for `1 ≤ T`
and `0 < p`. -/
theorem geoD_cesaro_aoi_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {T : ℕ} (hT : 1 ≤ T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) :
    Tendsto (fun N : ℕ ↦
        (∑ t ∈ Finset.range N, ∫ ω, (geoDAoI T (fun k ↦ finishA k ω) st₀ t : ℝ) ∂P) / (N : ℝ))
      atTop (nhds (geoDAoIRateExpr (p : ℝ) (T : ℝ))) := by
  rw [← integral_blockArea_eq hT hp]
  exact tendsto_cesaro_of_periodic_block_sum hT
    (fun t ↦ integral_nonneg fun ω ↦
      show (0 : ℝ) ≤ (geoDAoI T (fun k ↦ finishA k ω) st₀ t : ℝ) from by
        exact_mod_cast le_trans (by omega : (0 : ℤ) ≤ 1) (one_le_geoDAoI T _ h1 h2 t))
    (fun m hm ↦ sum_integral_geoDAoI_period hT hindep hlaw h1 h2 hm)

/-- Cesàro convergence of the cumulative expected `Geo-D` PAoI ratio to `geoDExactPAoIRateExpr p T`
for `1 ≤ T` and `0 < p`. -/
theorem geoD_cesaro_paoi_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {T : ℕ} (hT : 1 ≤ T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) :
    Tendsto (fun N : ℕ ↦
        (∑ t ∈ Finset.range N, ∫ ω, (geoDPeak T (fun k ↦ finishA k ω) st₀ t : ℝ) ∂P) /
          (∑ t ∈ Finset.range N, ∫ ω,
            (if geoDIsValid T (fun k ↦ finishA k ω) st₀ t then (1 : ℝ) else 0) ∂P))
      atTop (nhds (geoDExactPAoIRateExpr (p : ℝ) (T : ℝ))) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hpeak : Tendsto (fun N : ℕ ↦
        (∑ t ∈ Finset.range N, ∫ ω, (geoDPeak T (fun k ↦ finishA k ω) st₀ t : ℝ) ∂P) / (N : ℝ))
      atTop
      (nhds ((∫ z, blockPeakSum T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))) /
        (T : ℝ))) :=
    tendsto_cesaro_of_periodic_block_sum hT
      (fun t ↦ integral_nonneg fun ω ↦
        show (0 : ℝ) ≤ (geoDPeak T (fun k ↦ finishA k ω) st₀ t : ℝ) from by
          rw [geoDPeak_def]; split_ifs
          · exact_mod_cast le_trans (by omega : (0 : ℤ) ≤ 1) (one_le_geoDAoI T _ h1 h2 t)
          · simp)
      (fun m hm ↦ sum_integral_geoDPeak_period hT hindep hlaw h1 h2 hm)
  have hvalid : Tendsto (fun N : ℕ ↦
        (∑ t ∈ Finset.range N, ∫ ω,
          (if geoDIsValid T (fun k ↦ finishA k ω) st₀ t then (1 : ℝ) else 0) ∂P) / (N : ℝ))
      atTop
      (nhds ((∫ z, blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))) /
        (T : ℝ))) :=
    tendsto_cesaro_of_periodic_block_sum hT
      (fun t ↦ integral_nonneg fun ω ↦ by split_ifs <;> norm_num)
      (fun m hm ↦ sum_integral_geoDIsValid_period hT hindep hlaw h1 h2 hm)
  have hval_pos :
      0 < (∫ z, blockValidCount T z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p))) /
        (T : ℝ) :=
    div_pos (lt_of_lt_of_le zero_lt_one (one_le_integral_blockValidCount hT p)) hTpos
  have hdiv := hpeak.div hvalid hval_pos.ne'
  rw [div_div_div_cancel_right₀ hTpos.ne', integral_blockPeakSum_div_validCount_eq hT hp] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact div_div_div_cancel_right₀ hNne _ _

end Papers.arxiv_2412_08277
