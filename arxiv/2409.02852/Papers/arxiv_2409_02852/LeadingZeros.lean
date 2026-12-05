module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Dickens, Eric Bax, Alexander
   Saydakov, "Key Compression Limits for $k$-Minimum Value Sketches", arXiv:2409.02852 (v1),
   https://arxiv.org/abs/2409.02852. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.UniformSpacings.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Bitwise
import TauCeti.Probability.Distributions.Beta.Cdf

/-!
# Leading Zeros in Initial Values and Successive Differences

Formalization of Section 5 (`leading_zero_sec`) of *Key Compression Limits for $k$-Minimum Value
Sketches* (`arXiv:2409.02852v1`), establishing high-probability bounds on the initial value and
successive differences of `n` independent standard uniform samples and deriving the resulting
leading-zero bit savings for `b`-bit hash-code differences.

## Main declarations

- `Papers.«arxiv-2409.02852».measureReal_orderStatistic_zero_gt_pi_uniformMeasure`,
  `Papers.«arxiv-2409.02852».measureReal_orderStatistic_zero_gt_of_iid_uniformMeasure`,
  `Papers.«arxiv-2409.02852».measureReal_orderStatistic_zero_gt_div_pred_of_iid`,
  `Papers.«arxiv-2409.02852».measureReal_orderStatistic_zero_gt_div_pred_le_exp_of_iid`,
  `Papers.«arxiv-2409.02852».measureReal_orderStatistic_zero_gt_div_of_iid`,
  `Papers.«arxiv-2409.02852».measureReal_orderStatistic_zero_gt_div_le_exp_of_iid`,
  `Papers.«arxiv-2409.02852».measureReal_orderStatistic_zero_gt_two_log_div_le_of_iid`,
  `Papers.«arxiv-2409.02852».measureReal_orderStatistic_zero_gt_two_log_div_pred_le_of_iid`:
  exact survival laws and exponential / `1 / n ^ 2` tail bounds for the minimum order statistic.
- `Papers.«arxiv-2409.02852».measureReal_maxUniformSpacing_ge_two_mul_div_pi`,
  `Papers.«arxiv-2409.02852».measureReal_maxUniformSpacing_ge_two_mul_div_of_iid`,
  `Papers.«arxiv-2409.02852».measureReal_maxUniformSpacing_ge_four_log_div_of_iid`,
  `Papers.«arxiv-2409.02852».ceil_div_two_mul_log_div_sq_le`,
  `Papers.«arxiv-2409.02852».inv_two_mul_log_add_inv_sq_lt_one_div_14000`,
  `Papers.«arxiv-2409.02852».measureReal_maxUniformSpacing_ge_four_log_div_lt_14000_of_iid`,
  `Papers.«arxiv-2409.02852».measureReal_initial_or_diff_gt_four_log_div_lt_14000_of_iid`
  (tail bound on initial value and all successive differences):
  union-bound upper tails for `ProbabilityTheory.maxUniformSpacing` and all initial / successive
  differences, including the `< 1 / 14000` regime for `1024 ≤ n`.
- `Papers.«arxiv-2409.02852».bitVec_ofNat_leading_zeros_of_lt_pow`,
  `Papers.«arxiv-2409.02852».nat_lt_two_pow_ceil_logb_of_lt_hash_bound`,
  `Papers.«arxiv-2409.02852».leading_zeros_saving_ge_logb`,
  `Papers.«arxiv-2409.02852».discretized_hash_diff_lt_bound`,
  `Papers.«arxiv-2409.02852».leading_zeros_two_pow_twenty_witness`,
  `Papers.«arxiv-2409.02852».leading_zeros_one_million_witness`:
  leading-zero bit bounds for `b`-bit hash differences and concrete `n = 2 ^ 20`, `n = 10 ^ 6`
  non-vacuity witnesses.

## Source correspondence

- `main.tex` Section 5 (`\label{leading_zero_sec}`, lines
  548--574), using standard Lean axioms only.
-/

public section

noncomputable section

open MeasureTheory PaperLib ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_02852

/-! ### Initial Value Tail Bounds -/

section InitialValue

private theorem orderStatistic_zero_eq_uniformSpacing_zero {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    TauCeti.orderStatistic 0 x = ProbabilityTheory.uniformSpacing x 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  subst hm
  exact (ProbabilityTheory.uniformSpacing_zero x).symm

private theorem exp_neg_two_mul_log {n : ℕ} (hn : (0 : ℝ) < (n : ℝ)) :
    Real.exp (-(2 * Real.log n)) = 1 / (n : ℝ) ^ 2 := by
  rw [Real.exp_neg, show (2 : ℝ) * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num,
    Real.exp_nat_mul, Real.exp_log hn, one_div]

/-- For any positive real `x`, `2 * Real.log x < x`. -/
theorem two_mul_log_lt_self {x : ℝ} (hx : 0 < x) : 2 * Real.log x < x := by
  have hhalf : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlog : Real.log x = Real.log (x / 2) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num : (2 : ℝ) ≠ 0)]
    ring_nf
  linarith [Real.log_two_lt_d9]

/-- Exact survival probability for the minimum of `n` independent standard uniform variables on
`[0, 1]`. -/
theorem measureReal_orderStatistic_zero_gt_pi_uniformMeasure (n : ℕ) [NeZero n] {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | t < TauCeti.orderStatistic 0 x} = (1 - t) ^ n := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  have hmap : μ.map (TauCeti.orderStatistic (0 : Fin n)) =
      ProbabilityTheory.betaMeasure 1 (n : ℝ) := by
    simpa using TauCeti.Probability.map_orderStatistic_pi_uniformMeasure (0 : Fin n)
  have hmeas : Measurable (TauCeti.orderStatistic (0 : Fin n) : (Fin n → ℝ) → ℝ) :=
    TauCeti.measurable_orderStatistic 0
  have hpre : {x : Fin n → ℝ | t < TauCeti.orderStatistic 0 x} =
      (TauCeti.orderStatistic (0 : Fin n)) ⁻¹' Ioi t := rfl
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hpush : μ.real ((TauCeti.orderStatistic (0 : Fin n)) ⁻¹' Ioi t) =
      (μ.map (TauCeti.orderStatistic (0 : Fin n))).real (Ioi t) := by
    simp only [measureReal_def, Measure.map_apply hmeas measurableSet_Ioi]
  rw [hpre, hpush, hmap,
    TauCeti.Probability.measureReal_Ioi_betaMeasure zero_lt_one hnpos,
    TauCeti.regularizedIncompleteBeta_one_left hnpos ht0 ht1, Real.rpow_natCast]
  ring

/-- Random-variable form of the exact survival probability for the minimum of `n` i.i.d. standard
uniform random variables. -/
theorem measureReal_orderStatistic_zero_gt_of_iid_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} [NeZero n] {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    P.real {ω | t < TauCeti.orderStatistic 0 (fun i ↦ U i ω)} = (1 - t) ^ n := by
  have hmeas : MeasurableSet {x : Fin n → ℝ | t < TauCeti.orderStatistic 0 x} :=
    TauCeti.measurable_orderStatistic 0 measurableSet_Ioi
  rw [(hindep.hasLaw_pi hlaw).measureReal_eq (p := fun x ↦ t < TauCeti.orderStatistic 0 x) hmeas]
  exact measureReal_orderStatistic_zero_gt_pi_uniformMeasure n ht0 ht1

/-- Exact survival probability at threshold `c / (n - 1)` for `2 ≤ n` and `0 ≤ c ≤ n - 1`. -/
theorem measureReal_orderStatistic_zero_gt_div_pred_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} [NeZero n] (hn : 2 ≤ n) {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ (n : ℝ) - 1) :
    P.real {ω | c / ((n : ℝ) - 1) < TauCeti.orderStatistic 0 (fun i ↦ U i ω)} =
      (1 - c / ((n : ℝ) - 1)) ^ n := by
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact measureReal_orderStatistic_zero_gt_of_iid_uniformMeasure hindep hlaw
    (div_nonneg hc0 hden.le) ((div_le_one hden).mpr hc1)

/-- Exponential upper bound `Real.exp (-c)` on the probability that the minimum exceeds
`c / (n - 1)` for `2 ≤ n` and `0 ≤ c ≤ n - 1`. -/
theorem measureReal_orderStatistic_zero_gt_div_pred_le_exp_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} [NeZero n] (hn : 2 ≤ n) {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ (n : ℝ) - 1) :
    P.real {ω | c / ((n : ℝ) - 1) < TauCeti.orderStatistic 0 (fun i ↦ U i ω)} ≤
      Real.exp (-c) := by
  rw [measureReal_orderStatistic_zero_gt_div_pred_of_iid hn hindep hlaw hc0 hc1]
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr hn1
  have ht0 : 0 ≤ 1 - c / ((n : ℝ) - 1) := sub_nonneg.mpr ((div_le_one hden).mpr hc1)
  have h1 : 1 - c / ((n : ℝ) - 1) ≤ Real.exp (-(c / ((n : ℝ) - 1))) := by
    linarith [Real.add_one_le_exp (-(c / ((n : ℝ) - 1)))]
  have hpow : (1 - c / ((n : ℝ) - 1)) ^ n ≤ Real.exp (-(c / ((n : ℝ) - 1))) ^ n :=
    pow_le_pow_left₀ ht0 h1 n
  have hexp_eq :
      Real.exp (-(c / ((n : ℝ) - 1))) ^ n = Real.exp (-((n : ℝ) * c / ((n : ℝ) - 1))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hdiv_ge : c ≤ (n : ℝ) * c / ((n : ℝ) - 1) := by
    rw [le_div_iff₀ hden]
    nlinarith
  exact hpow.trans (hexp_eq.le.trans (Real.exp_le_exp.mpr (neg_le_neg hdiv_ge)))

/-- Exact survival probability at threshold `c / n` for `1 ≤ n` and `0 ≤ c ≤ n`. -/
theorem measureReal_orderStatistic_zero_gt_div_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} [NeZero n] {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ (n : ℝ)) :
    P.real {ω | c / (n : ℝ) < TauCeti.orderStatistic 0 (fun i ↦ U i ω)} =
      (1 - c / (n : ℝ)) ^ n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  exact measureReal_orderStatistic_zero_gt_of_iid_uniformMeasure hindep hlaw
    (div_nonneg hc0 hnpos.le) ((div_le_one hnpos).mpr hc1)

/-- Exponential upper bound `Real.exp (-c)` on the probability that the minimum exceeds
`c / n` for `1 ≤ n` and `0 ≤ c ≤ n`. -/
theorem measureReal_orderStatistic_zero_gt_div_le_exp_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} [NeZero n] {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ (n : ℝ)) :
    P.real {ω | c / (n : ℝ) < TauCeti.orderStatistic 0 (fun i ↦ U i ω)} ≤ Real.exp (-c) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [measureReal_orderStatistic_zero_gt_div_of_iid hindep hlaw hc0 hc1]
  have ht0 : 0 ≤ 1 - c / (n : ℝ) := sub_nonneg.mpr ((div_le_one hnpos).mpr hc1)
  have h1 : 1 - c / (n : ℝ) ≤ Real.exp (-(c / (n : ℝ))) := by
    linarith [Real.add_one_le_exp (-(c / (n : ℝ)))]
  calc (1 - c / (n : ℝ)) ^ n
      ≤ Real.exp (-(c / (n : ℝ))) ^ n := pow_le_pow_left₀ ht0 h1 n
    _ = Real.exp (-c) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp [hnpos.ne']

/-- For `n ≥ 1`, the probability that the minimum of `n` i.i.d. standard uniform variables
exceeds `2 * Real.log n / n` is at most `1 / n ^ 2`. -/
theorem measureReal_orderStatistic_zero_gt_two_log_div_le_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} [NeZero n] {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | 2 * Real.log n / (n : ℝ) < TauCeti.orderStatistic 0 (fun i ↦ U i ω)} ≤
      1 / (n : ℝ) ^ 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hc0 : 0 ≤ 2 * Real.log n := mul_nonneg (by norm_num) (Real.log_nonneg hn1)
  have hc1 : 2 * Real.log n ≤ (n : ℝ) := (two_mul_log_lt_self hnpos).le
  exact (measureReal_orderStatistic_zero_gt_div_le_exp_of_iid hindep hlaw hc0 hc1).trans_eq
    (exp_neg_two_mul_log hnpos)

/-- For `n ≥ 2`, the probability that the minimum of `n` i.i.d. standard uniform variables
exceeds `2 * Real.log n / (n - 1)` is at most `1 / n ^ 2`. -/
theorem measureReal_orderStatistic_zero_gt_two_log_div_pred_le_of_iid {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} [NeZero n] (hn : 2 ≤ n) {U : Fin n → Ω → ℝ}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | 2 * Real.log n / ((n : ℝ) - 1) < TauCeti.orderStatistic 0 (fun i ↦ U i ω)} ≤
      1 / (n : ℝ) ^ 2 := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpred : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlog_nonneg : 0 ≤ 2 * Real.log n := mul_nonneg (by norm_num) (Real.log_nonneg hn1)
  have hdiv_le : 2 * Real.log n / (n : ℝ) ≤ 2 * Real.log n / ((n : ℝ) - 1) :=
    div_le_div_of_nonneg_left hlog_nonneg hpred (by linarith)
  have hsub : {ω | 2 * Real.log n / ((n : ℝ) - 1) < TauCeti.orderStatistic 0 (fun i ↦ U i ω)} ⊆
      {ω | 2 * Real.log n / (n : ℝ) < TauCeti.orderStatistic 0 (fun i ↦ U i ω)} :=
    fun _ hω ↦ lt_of_le_of_lt hdiv_le hω
  exact (measureReal_mono hsub).trans
    (measureReal_orderStatistic_zero_gt_two_log_div_le_of_iid hindep hlaw)

end InitialValue

/-! ### Maximum Uniform Spacing and Successive Difference Bounds -/

section MaxSpacing

/-- Specialization of `ProbabilityTheory.measureReal_maxUniformSpacing_ge_le_pi_uniformMeasure` at
`t = 2 * c / n` for `1 ≤ n` and `c > 0`. -/
theorem measureReal_maxUniformSpacing_ge_two_mul_div_pi {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : 0 < c) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {u | 2 * c / (n : ℝ) ≤ ProbabilityTheory.maxUniformSpacing u} ≤
      (Nat.ceil ((n : ℝ) / c) : ℝ) * Real.exp (-c) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htpos : 0 < 2 * c / (n : ℝ) := by positivity
  have htail := ProbabilityTheory.measureReal_maxUniformSpacing_ge_le_pi_uniformMeasure n htpos
  have h1 : 2 / (2 * c / (n : ℝ)) = (n : ℝ) / c := by field_simp [hnpos.ne', hc.ne']
  have h2 : -(n : ℝ) * (2 * c / (n : ℝ)) / 2 = -c := by field_simp [hnpos.ne']
  rwa [h1, h2] at htail

/-- Specialization of `measureReal_maxUniformSpacing_ge_le_of_iid_uniformMeasure` at
`t = 2 * c / n` for `1 ≤ n` and `c > 0`. -/
theorem measureReal_maxUniformSpacing_ge_two_mul_div_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) {c : ℝ} (hc : 0 < c) :
    P.real {ω | 2 * c / (n : ℝ) ≤ ProbabilityTheory.maxUniformSpacing (fun i ↦ U i ω)} ≤
      (Nat.ceil ((n : ℝ) / c) : ℝ) * Real.exp (-c) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htpos : 0 < 2 * c / (n : ℝ) := by positivity
  have htail := ProbabilityTheory.measureReal_maxUniformSpacing_ge_le_of_iid_uniformMeasure
    hindep hlaw htpos
  have h1 : 2 / (2 * c / (n : ℝ)) = (n : ℝ) / c := by field_simp [hnpos.ne', hc.ne']
  have h2 : -(n : ℝ) * (2 * c / (n : ℝ)) / 2 = -c := by field_simp [hnpos.ne']
  rwa [h1, h2] at htail

/-- Product-measure tail bound at `t = 4 * Real.log n / n` (`c = 2 * Real.log n`) for `2 ≤ n`. -/
theorem measureReal_maxUniformSpacing_ge_four_log_div_pi {n : ℕ} (hn : 2 ≤ n) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {u | 4 * Real.log n / (n : ℝ) ≤ ProbabilityTheory.maxUniformSpacing u} ≤
      (Nat.ceil ((n : ℝ) / (2 * Real.log n)) : ℝ) / (n : ℝ) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn2 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < 2 * Real.log n := mul_pos (by norm_num) (Real.log_pos hn2)
  have h := measureReal_maxUniformSpacing_ge_two_mul_div_pi hn1 hc
  have h4 : 2 * (2 * Real.log n) / (n : ℝ) = 4 * Real.log n / (n : ℝ) := by ring
  rw [h4, exp_neg_two_mul_log hnpos, mul_one_div] at h
  exact h

/-- Random-variable tail bound at `t = 4 * Real.log n / n` (`c = 2 * Real.log n`) for `2 ≤ n`. -/
theorem measureReal_maxUniformSpacing_ge_four_log_div_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | 4 * Real.log n / (n : ℝ) ≤ ProbabilityTheory.maxUniformSpacing (fun i ↦ U i ω)} ≤
      (Nat.ceil ((n : ℝ) / (2 * Real.log n)) : ℝ) / (n : ℝ) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn2 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < 2 * Real.log n := mul_pos (by norm_num) (Real.log_pos hn2)
  have h := measureReal_maxUniformSpacing_ge_two_mul_div_of_iid hn1 hindep hlaw hc
  have h4 : 2 * (2 * Real.log n) / (n : ℝ) = 4 * Real.log n / (n : ℝ) := by ring
  rw [h4, exp_neg_two_mul_log hnpos, mul_one_div] at h
  exact h

/-- Analytic upper bound separating the ceiling remainder from `1 / (2 * n * Real.log n)`. -/
theorem ceil_div_two_mul_log_div_sq_le {n : ℕ} (hn : 2 ≤ n) :
    (Nat.ceil ((n : ℝ) / (2 * Real.log n)) : ℝ) / (n : ℝ) ^ 2 ≤
      1 / (2 * (n : ℝ) * Real.log n) + 1 / (n : ℝ) ^ 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have harg : 0 ≤ (n : ℝ) / (2 * Real.log n) := by positivity
  have hceil : (Nat.ceil ((n : ℝ) / (2 * Real.log n)) : ℝ) ≤
      (n : ℝ) / (2 * Real.log n) + 1 := (Nat.ceil_lt_add_one harg).le
  calc (Nat.ceil ((n : ℝ) / (2 * Real.log n)) : ℝ) / (n : ℝ) ^ 2
      ≤ ((n : ℝ) / (2 * Real.log n) + 1) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hceil (by positivity)
    _ = 1 / (2 * (n : ℝ) * Real.log n) + 1 / (n : ℝ) ^ 2 := by
        field_simp [hnpos.ne', hlog.ne']

/-- Random-variable bound separating the leading asymptotic term `1 / (2 * n * Real.log n)` and
remainder `1 / n ^ 2`. -/
theorem measureReal_maxUniformSpacing_ge_four_log_div_le_add_of_iid {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {U : Fin n → Ω → ℝ}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | 4 * Real.log n / (n : ℝ) ≤ ProbabilityTheory.maxUniformSpacing (fun i ↦ U i ω)} ≤
      1 / (2 * (n : ℝ) * Real.log n) + 1 / (n : ℝ) ^ 2 :=
  (measureReal_maxUniformSpacing_ge_four_log_div_of_iid hn hindep hlaw).trans
    (ceil_div_two_mul_log_div_sq_le hn)

/-- For `1024 ≤ n`, `1 / (2 * n * Real.log n) + 1 / n ^ 2 < 1 / 14000`. -/
theorem inv_two_mul_log_add_inv_sq_lt_one_div_14000 {n : ℕ} (hn : 1024 ≤ n) :
    1 / (2 * (n : ℝ) * Real.log n) + 1 / (n : ℝ) ^ 2 < 1 / 14000 := by
  have hn1024 : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog1024 : Real.log (1024 : ℝ) ≤ Real.log n :=
    Real.log_le_log (by norm_num) hn1024
  have hlog_eq : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog_gt : (6.931471803 : ℝ) < Real.log n := by
    linarith [Real.log_two_gt_d9]
  have hlog_pos : 0 < Real.log n := by linarith
  have hmono : 1 / (2 * (n : ℝ) * Real.log n) + 1 / (n : ℝ) ^ 2 ≤
      1 / (2 * (n : ℝ) * 6.931471803) + 1 / (n : ℝ) ^ 2 := by
    gcongr
  refine hmono.trans_lt ?_
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- For `1024 ≤ n`, the union-bound coefficient `(Nat.ceil (n / (2 * log n))) / n ^ 2` is
strictly below `1 / 14000`. -/
theorem ceil_div_two_mul_log_div_sq_lt_one_div_14000 {n : ℕ} (hn : 1024 ≤ n) :
    (Nat.ceil ((n : ℝ) / (2 * Real.log n)) : ℝ) / (n : ℝ) ^ 2 < 1 / 14000 :=
  (ceil_div_two_mul_log_div_sq_le (by omega)).trans_lt
    (inv_two_mul_log_add_inv_sq_lt_one_div_14000 hn)

/-- For `1024 ≤ n`, the probability that the maximum uniform spacing of `n` i.i.d. standard
uniform variables is at least `4 * Real.log n / n` is strictly less than `1 / 14000`. -/
theorem measureReal_maxUniformSpacing_ge_four_log_div_lt_14000_of_iid {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 1024 ≤ n) {U : Fin n → Ω → ℝ}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | 4 * Real.log n / (n : ℝ) ≤ ProbabilityTheory.maxUniformSpacing (fun i ↦ U i ω)} <
      1 / 14000 :=
  (measureReal_maxUniformSpacing_ge_four_log_div_of_iid (by omega) hindep hlaw).trans_lt
    (ceil_div_two_mul_log_div_sq_lt_one_div_14000 hn)

/-- Both the initial value `TauCeti.orderStatistic 0 x` and every interior successive difference
`TauCeti.orderStatistic (k + 1) x - TauCeti.orderStatistic k x` are bounded above by
`ProbabilityTheory.maxUniformSpacing x`. -/
theorem initial_and_successiveDiff_le_maxUniformSpacing {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    TauCeti.orderStatistic 0 x ≤ ProbabilityTheory.maxUniformSpacing x ∧
      ∀ k : Fin (n - 1),
        TauCeti.orderStatistic ⟨k.1 + 1, by omega⟩ x -
          TauCeti.orderStatistic ⟨k.1, by omega⟩ x ≤
          ProbabilityTheory.maxUniformSpacing x := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [orderStatistic_zero_eq_uniformSpacing_zero x]
    exact ProbabilityTheory.le_maxUniformSpacing x 0
  · rw [← ProbabilityTheory.uniformSpacing_interior x (by omega)]
    exact ProbabilityTheory.le_maxUniformSpacing x ⟨k.1 + 1, by omega⟩

/-- For `1024 ≤ n`, the probability that the initial value or any internal successive difference
of `n` i.i.d. standard uniform samples exceeds `4 * Real.log n / n` is strictly less than
`1 / 14000`. -/
theorem measureReal_initial_or_diff_gt_four_log_div_lt_14000_of_iid {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} [NeZero n] (hn : 1024 ≤ n)
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | 4 * Real.log n / (n : ℝ) < TauCeti.orderStatistic 0 (fun i ↦ U i ω) ∨
        ∃ k : Fin (n - 1), 4 * Real.log n / (n : ℝ) <
          TauCeti.orderStatistic ⟨k.1 + 1, by omega⟩ (fun i ↦ U i ω) -
            TauCeti.orderStatistic ⟨k.1, by omega⟩ (fun i ↦ U i ω)} < 1 / 14000 := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  have hsub :
      {ω | 4 * Real.log n / (n : ℝ) < TauCeti.orderStatistic 0 (fun i ↦ U i ω) ∨
        ∃ k : Fin (n - 1), 4 * Real.log n / (n : ℝ) <
          TauCeti.orderStatistic ⟨k.1 + 1, by omega⟩ (fun i ↦ U i ω) -
            TauCeti.orderStatistic ⟨k.1, by omega⟩ (fun i ↦ U i ω)} ⊆
      {ω | 4 * Real.log n / (n : ℝ) ≤ ProbabilityTheory.maxUniformSpacing (fun i ↦ U i ω)} := by
    intro ω hω
    have hbd := initial_and_successiveDiff_le_maxUniformSpacing (fun i ↦ U i ω)
    rcases hω with h0 | ⟨k, hk⟩
    · exact h0.le.trans hbd.1
    · exact hk.le.trans (hbd.2 k)
  exact (measureReal_mono hsub).trans_lt
    (measureReal_maxUniformSpacing_ge_four_log_div_lt_14000_of_iid hn hindep hlaw)

end MaxSpacing

/-! ### Leading-Zero Bit Count Bounds and Non-Vacuity Witnesses -/

section LeadingZeroBits

/-- Any natural number `d < 2 ^ m` with `m ≤ b` has zero bits at all bit positions `idx` with
`m ≤ idx < b` (and `getMsbD j = false` for all `j < b - m`) in its `b`-bit representation. -/
theorem bitVec_ofNat_leading_zeros_of_lt_pow {b m d : ℕ} (hmb : m ≤ b) (hd : d < 2 ^ m) :
    (∀ idx : ℕ, m ≤ idx → idx < b → (BitVec.ofNat b d).getLsbD idx = false) ∧
      (∀ j : ℕ, j < b - m → (BitVec.ofNat b d).getMsbD j = false) := by
  have htest : ∀ idx : ℕ, m ≤ idx → (BitVec.ofNat b d).getLsbD idx = false := by
    intro idx hidx
    rw [BitVec.getLsbD_ofNat,
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) hidx)),
      Bool.and_false]
  refine ⟨fun idx hidx _ ↦ htest idx hidx, fun j hj ↦ ?_⟩
  rw [BitVec.getMsbD_eq_getLsbD]
  simp only [show j < b from by omega, decide_true, Bool.true_and]
  exact htest (b - 1 - j) (by omega)

/-- If a positive integer `d` satisfies `(d : ℝ) < 4 * 2 ^ b * Real.log n / n` with `2 ≤ n` and
`4 * Real.log n < n`, then `m = Nat.ceil (Real.logb 2 (4 * 2 ^ b * Real.log n / n))` satisfies
`m ≤ b`, `d < 2 ^ m`, and at least `b - m` leading zero bits in `BitVec.ofNat b d`. -/
theorem nat_lt_two_pow_ceil_logb_of_lt_hash_bound {n b d : ℕ} (hn : 2 ≤ n)
    (hlog : 4 * Real.log n < (n : ℝ)) (hd0 : 0 < d)
    (hd : (d : ℝ) < 4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ)) :
    let m : ℕ := Nat.ceil (Real.logb 2 (4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ)))
    m ≤ b ∧ d < 2 ^ m ∧
      (∀ idx : ℕ, m ≤ idx → idx < b → (BitVec.ofNat b d).getLsbD idx = false) ∧
      (∀ j : ℕ, j < b - m → (BitVec.ofNat b d).getMsbD j = false) := by
  intro m
  set X : ℝ := 4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h1le : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
  have hXgt1 : 1 < X := h1le.trans_lt hd
  have hXpos : 0 < X := zero_lt_one.trans hXgt1
  have hXlt2b : X < (2 : ℝ) ^ b := by
    have hfrac : 4 * Real.log n / (n : ℝ) < 1 := (div_lt_one hnpos).mpr hlog
    calc X = (2 ^ b : ℝ) * (4 * Real.log n / (n : ℝ)) := by simp only [X]; ring
      _ < (2 ^ b : ℝ) * 1 := mul_lt_mul_of_pos_left hfrac (by positivity)
      _ = (2 : ℝ) ^ b := by ring
  have hlogb_lt : Real.logb 2 X < (b : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hXpos]
    simpa [Real.rpow_natCast] using hXlt2b
  have hmb : m ≤ b := Nat.ceil_le.mpr hlogb_lt.le
  have hlogb_le : Real.logb 2 X ≤ (m : ℝ) := Nat.le_ceil (Real.logb 2 X)
  have hX_le : X ≤ (2 : ℝ) ^ m := by
    simpa [Real.rpow_natCast] using
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hXpos).mp hlogb_le
  have hd_lt : d < 2 ^ m := by
    have : (d : ℝ) < ((2 ^ m : ℕ) : ℝ) := by simpa using hd.trans_le hX_le
    exact_mod_cast this
  exact ⟨hmb, hd_lt, bitVec_ofNat_leading_zeros_of_lt_pow hmb hd_lt⟩

/-- Leading-zero bit savings lower bound: under `2 ≤ n`, `4 * Real.log n < n`, and
`1 ≤ 4 * 2 ^ b * Real.log n / n`, `m = Nat.ceil (Real.logb 2 (4 * 2 ^ b * Real.log n / n))`
satisfies `Real.logb 2 n - Real.logb 2 (Real.log n) - 3 ≤ (b - m : ℝ)`. -/
theorem leading_zeros_saving_ge_logb {n b : ℕ} (hn : 2 ≤ n) (hlog : 4 * Real.log n < (n : ℝ))
    (hX1 : 1 ≤ 4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ)) :
    let m : ℕ := Nat.ceil (Real.logb 2 (4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ)))
    Real.logb 2 n - Real.logb 2 (Real.log n) - 3 ≤ ((b - m : ℕ) : ℝ) := by
  intro m
  set X : ℝ := 4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hXlt2b : X < (2 : ℝ) ^ b := by
    have hfrac : 4 * Real.log n / (n : ℝ) < 1 := (div_lt_one hnpos).mpr hlog
    calc X = (2 ^ b : ℝ) * (4 * Real.log n / (n : ℝ)) := by simp only [X]; ring
      _ < (2 ^ b : ℝ) * 1 := mul_lt_mul_of_pos_left hfrac (by positivity)
      _ = (2 : ℝ) ^ b := by ring
  have hlogb_lt : Real.logb 2 X < (b : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hXpos]
    simpa [Real.rpow_natCast] using hXlt2b
  have hmb : m ≤ b := Nat.ceil_le.mpr hlogb_lt.le
  have hlogb_nonneg : 0 ≤ Real.logb 2 X :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hX1
  have hm_lt : (m : ℝ) < Real.logb 2 X + 1 := Nat.ceil_lt_add_one hlogb_nonneg
  have hlogb_2b : Real.logb 2 (2 ^ b : ℝ) = (b : ℝ) := by
    rw [show (2 ^ b : ℝ) = (2 : ℝ) ^ (b : ℝ) from (Real.rpow_natCast 2 b).symm,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hlogb_4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hlogb_X : Real.logb 2 X =
      (b : ℝ) + 2 + Real.logb 2 (Real.log n) - Real.logb 2 n := by
    have hXeq : X = (2 : ℝ) ^ b * (4 * Real.log n / (n : ℝ)) := by simp only [X]; ring
    rw [hXeq, Real.logb_mul (by positivity) (by positivity),
      Real.logb_div (by positivity) hnpos.ne',
      Real.logb_mul (by norm_num) hlog_pos.ne', hlogb_2b, hlogb_4]
    ring
  rw [Nat.cast_sub hmb]
  linarith

private theorem maxUniformSpacing_pos {n : ℕ} (x : Fin n → ℝ) :
    0 < ProbabilityTheory.maxUniformSpacing x := by
  have hsum : (1 : ℝ) ≤ ((n : ℝ) + 1) * ProbabilityTheory.maxUniformSpacing x := calc
    (1 : ℝ) = ∑ i : Fin (n + 1), ProbabilityTheory.uniformSpacing x i :=
        (ProbabilityTheory.sum_uniformSpacing x).symm
    _ ≤ ∑ _i : Fin (n + 1), ProbabilityTheory.maxUniformSpacing x :=
        Finset.sum_le_sum fun i _ ↦ ProbabilityTheory.le_maxUniformSpacing x i
    _ = ((n : ℝ) + 1) * ProbabilityTheory.maxUniformSpacing x := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  nlinarith

/-- Discretized `b`-bit hash-code bridge: if `x : Fin n → ℝ` satisfies
`maxUniformSpacing x < 4 * Real.log n / n`, then the quantized initial order statistic is
strictly below `4 * 2 ^ b * Real.log n / n`, and each quantized internal successive difference is
strictly below `4 * 2 ^ b * Real.log n / n + 1`. -/
theorem discretized_hash_diff_lt_bound {n b : ℕ} [NeZero n] (x : Fin n → ℝ)
    (hmax : ProbabilityTheory.maxUniformSpacing x < 4 * Real.log n / (n : ℝ)) :
    (Nat.floor ((2 ^ b : ℝ) * TauCeti.orderStatistic 0 x) : ℝ) <
        4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ) ∧
      ∀ k : Fin (n - 1),
        ((Nat.floor ((2 ^ b : ℝ) * TauCeti.orderStatistic ⟨k.1 + 1, by omega⟩ x) -
          Nat.floor ((2 ^ b : ℝ) * TauCeti.orderStatistic ⟨k.1, by omega⟩ x) : ℕ) : ℝ) <
          4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ) + 1 := by
  have hbd := initial_and_successiveDiff_le_maxUniformSpacing x
  have h2b : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hRpos : 0 < 4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ) := by
    have hlt : 0 < 4 * Real.log n / (n : ℝ) := (maxUniformSpacing_pos x).trans hmax
    calc (0 : ℝ) < (2 ^ b : ℝ) * (4 * Real.log n / (n : ℝ)) := mul_pos h2b hlt
      _ = 4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ) := by ring
  refine ⟨?_, fun k ↦ ?_⟩
  · have hfloor : (Nat.floor ((2 ^ b : ℝ) * TauCeti.orderStatistic 0 x) : ℝ) ≤
        max 0 ((2 ^ b : ℝ) * TauCeti.orderStatistic 0 x) := by
      by_cases h0 : 0 ≤ (2 ^ b : ℝ) * TauCeti.orderStatistic 0 x
      · exact (Nat.floor_le h0).trans (le_max_right _ _)
      · rw [Nat.floor_of_nonpos (lt_of_not_ge h0).le, Nat.cast_zero]
        exact le_max_left _ _
    have hmul : (2 ^ b : ℝ) * TauCeti.orderStatistic 0 x <
        4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ) := by
      have hmin0 : TauCeti.orderStatistic 0 x < 4 * Real.log n / (n : ℝ) :=
        hbd.1.trans_lt hmax
      calc (2 ^ b : ℝ) * TauCeti.orderStatistic 0 x
          < (2 ^ b : ℝ) * (4 * Real.log n / (n : ℝ)) := mul_lt_mul_of_pos_left hmin0 h2b
        _ = 4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ) := by ring
    exact hfloor.trans_lt (max_lt hRpos hmul)
  · set a := TauCeti.orderStatistic ⟨k.1, by omega⟩ x
    set c := TauCeti.orderStatistic ⟨k.1 + 1, by omega⟩ x
    have hca : c - a < 4 * Real.log n / (n : ℝ) := (hbd.2 k).trans_lt hmax
    have hmul : (2 ^ b : ℝ) * (c - a) < 4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ) := by
      calc (2 ^ b : ℝ) * (c - a) < (2 ^ b : ℝ) * (4 * Real.log n / (n : ℝ)) :=
            mul_lt_mul_of_pos_left hca h2b
        _ = 4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ) := by ring
    have hcast : ((Nat.floor ((2 ^ b : ℝ) * c) - Nat.floor ((2 ^ b : ℝ) * a) : ℕ) : ℝ) ≤
        max 0 ((Nat.floor ((2 ^ b : ℝ) * c) : ℝ) - (Nat.floor ((2 ^ b : ℝ) * a) : ℝ)) := by
      by_cases hle : Nat.floor ((2 ^ b : ℝ) * a) ≤ Nat.floor ((2 ^ b : ℝ) * c)
      · rw [Nat.cast_sub hle]
        exact le_max_right _ _
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
        exact le_max_left _ _
    refine hcast.trans_lt (max_lt (by linarith) ?_)
    by_cases ha0 : 0 ≤ (2 ^ b : ℝ) * a
    · have hac : a ≤ c := by
        dsimp only [a, c]
        rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
        exact Tuple.monotone_sort x (show (⟨k.1, by omega⟩ : Fin n) ≤ ⟨k.1 + 1, by omega⟩ from
          Nat.le_succ _)
      have hfc : (Nat.floor ((2 ^ b : ℝ) * c) : ℝ) ≤ (2 ^ b : ℝ) * c :=
        Nat.floor_le (by nlinarith)
      have hfa : (2 ^ b : ℝ) * a < (Nat.floor ((2 ^ b : ℝ) * a) : ℝ) + 1 :=
        Nat.lt_floor_add_one ((2 ^ b : ℝ) * a)
      linarith
    · have ha_neg : (2 ^ b : ℝ) * a < 0 := lt_of_not_ge ha0
      have hfc : (Nat.floor ((2 ^ b : ℝ) * c) : ℝ) ≤ max 0 ((2 ^ b : ℝ) * c) := by
        by_cases hc0 : 0 ≤ (2 ^ b : ℝ) * c
        · exact (Nat.floor_le hc0).trans (le_max_right _ _)
        · rw [Nat.floor_of_nonpos (lt_of_not_ge hc0).le, Nat.cast_zero]
          exact le_max_left _ _
      rw [Nat.floor_of_nonpos ha_neg.le, Nat.cast_zero, sub_zero]
      have h2bc_lt : (2 ^ b : ℝ) * c < 4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ) := by
        nlinarith [ha_neg]
      exact hfc.trans_lt (max_lt (by linarith) (by linarith))

/-- Non-vacuity witness at `n = 2 ^ 20`, `b = 64`: the `1 / 14000` tail regime holds, the
analytic leading-zero lower bound exceeds `13`, and at least `14` leading zero bits are saved. -/
theorem leading_zeros_two_pow_twenty_witness :
    let n : ℕ := 2 ^ 20
    let b : ℕ := 64
    let m : ℕ := Nat.ceil (Real.logb 2 (4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ)))
    (Nat.ceil ((n : ℝ) / (2 * Real.log n)) : ℝ) / (n : ℝ) ^ 2 < 1 / 14000 ∧
      13 < Real.logb 2 n - Real.logb 2 (Real.log n) - 3 ∧
      14 ≤ b - m := by
  intro n b m
  have h14000 : (Nat.ceil ((n : ℝ) / (2 * Real.log n)) : ℝ) / (n : ℝ) ^ 2 < 1 / 14000 :=
    ceil_div_two_mul_log_div_sq_lt_one_div_14000 (by norm_num [n])
  have hlog_eq : Real.log (n : ℝ) = 20 * Real.log 2 := by
    rw [show (n : ℝ) = (2 : ℝ) ^ (20 : ℕ) by norm_num [n], Real.log_pow]
    norm_num
  have hlog_lt16 : Real.log (n : ℝ) < 16 := by
    rw [hlog_eq]
    linarith [Real.log_two_lt_d9]
  have hlog_gt8 : 8 < Real.log (n : ℝ) := by
    rw [hlog_eq]
    linarith [Real.log_two_gt_d9]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogb_n : Real.logb 2 (n : ℝ) = 20 := by
    rw [show (n : ℝ) = (2 : ℝ) ^ (20 : ℝ) by norm_num [n],
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hlogb_log : Real.logb 2 (Real.log (n : ℝ)) < 4 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hlog_pos]
    rw [show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num [show (4 : ℝ) = (4 : ℕ) by rfl]]
    exact hlog_lt16
  have h13 : 13 < Real.logb 2 n - Real.logb 2 (Real.log n) - 3 := by linarith
  have h4log : 4 * Real.log (n : ℝ) < (n : ℝ) := by
    have : (n : ℝ) = 1048576 := by norm_num [n]
    linarith
  have hX1 : 1 ≤ 4 * (2 ^ b : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by norm_num [n]
    rw [le_div_iff₀ hnpos]
    have h2b : (2 ^ b : ℝ) = 18446744073709551616 := by norm_num [b]
    have hnval : (n : ℝ) = 1048576 := by norm_num [n]
    nlinarith
  have hsav := leading_zeros_saving_ge_logb (n := n) (b := b) (by norm_num [n]) h4log hX1
  have h13cast : (13 : ℝ) < ((b - m : ℕ) : ℝ) := h13.trans_le hsav
  have h13nat : 13 < b - m := by exact_mod_cast h13cast
  exact ⟨h14000, h13, by omega⟩

/-- Non-vacuity witness at `n = 10 ^ 6`, `b = 64`: at one million distinct values, the
`1 / 14000` tail regime holds, `Real.logb 2 n - Real.logb 2 (Real.log n) - 3 > 13`, and at
least `14` leading zero bits are saved (`b - m ≥ 14`). -/
theorem leading_zeros_one_million_witness :
    let n : ℕ := 10 ^ 6
    let b : ℕ := 64
    let m : ℕ := Nat.ceil (Real.logb 2 (4 * (2 ^ b : ℝ) * Real.log n / (n : ℝ)))
    (Nat.ceil ((n : ℝ) / (2 * Real.log n)) : ℝ) / (n : ℝ) ^ 2 < 1 / 14000 ∧
      13 < Real.logb 2 n - Real.logb 2 (Real.log n) - 3 ∧
      14 ≤ b - m := by
  intro n b m
  have h14000 : (Nat.ceil ((n : ℝ) / (2 * Real.log n)) : ℝ) / (n : ℝ) ^ 2 < 1 / 14000 :=
    ceil_div_two_mul_log_div_sq_lt_one_div_14000 (by norm_num [n])
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ (20 : ℕ) := by norm_num [n]
  have hnpos : (0 : ℝ) < (n : ℝ) := by norm_num [n]
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by norm_num [n])
  have hlog_lt : Real.log (n : ℝ) < 20 * Real.log 2 := by
    have h := Real.log_lt_log hnpos hn_lt
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlog_lt14 : Real.log (n : ℝ) < 14 := by linarith [Real.log_two_lt_d9]
  have hdiv_gt : (2 : ℝ) ^ (16 : ℕ) < (n : ℝ) / Real.log (n : ℝ) := by
    rw [lt_div_iff₀ hlog_pos]
    have h14mul : (2 : ℝ) ^ (16 : ℕ) * 14 < (n : ℝ) := by norm_num [n]
    nlinarith
  have hlogb_diff : 16 < Real.logb 2 (n : ℝ) - Real.logb 2 (Real.log (n : ℝ)) := by
    rw [← Real.logb_div hnpos.ne' hlog_pos.ne']
    have h16 : (16 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (16 : ℝ)) := by
      rw [Real.logb_rpow (by norm_num) (by norm_num)]
    rw [h16, Real.logb_lt_logb_iff (by norm_num) (by positivity) (div_pos hnpos hlog_pos)]
    simpa [Real.rpow_natCast] using hdiv_gt
  have hXle : 4 * (2 ^ b : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ) := by
    rw [div_le_iff₀ hnpos]
    have h2b : (2 ^ b : ℝ) = (2 : ℝ) ^ (14 : ℕ) * (2 : ℝ) ^ (50 : ℕ) := by norm_num [b]
    have hnval : (n : ℝ) = 1000000 := by norm_num [n]
    nlinarith [show 4 * (2 : ℝ) ^ (14 : ℕ) * 14 < 1000000 by norm_num]
  have hm_le : m ≤ 50 := by
    refine Nat.ceil_le.mpr ?_
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
    simpa [Real.rpow_natCast] using hXle
  exact ⟨h14000, by linarith, by omega⟩

/-- Concrete probability-space witness confirming all hypotheses of the i.i.d. initial-value and
successive-difference bounds are jointly satisfiable on the canonical `1024`-fold uniform product
space. -/
theorem leading_zeros_iid_nonvacuity_witness :
    let μ : Measure (Fin 1024 → ℝ) :=
      Measure.pi fun _ : Fin 1024 ↦ TauCeti.Probability.uniformMeasure 0 1
    let U : Fin 1024 → (Fin 1024 → ℝ) → ℝ := fun i u ↦ u i
    iIndepFun U μ ∧
      (∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) μ) ∧
      μ.real {u | 2 * Real.log 1024 / ((1024 : ℝ) - 1) < TauCeti.orderStatistic 0 u} ≤
        1 / (1024 : ℝ) ^ 2 ∧
      μ.real {u | 4 * Real.log 1024 / (1024 : ℝ) < TauCeti.orderStatistic 0 u ∨
        ∃ k : Fin (1024 - 1), 4 * Real.log 1024 / (1024 : ℝ) <
          TauCeti.orderStatistic ⟨k.1 + 1, by omega⟩ u -
            TauCeti.orderStatistic ⟨k.1, by omega⟩ u} < 1 / 14000 := by
  intro μ U
  have hindep : iIndepFun U μ :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin 1024 ↦ TauCeti.Probability.uniformMeasure 0 1) i).map_eq⟩
  exact ⟨hindep, hlaw,
    measureReal_orderStatistic_zero_gt_two_log_div_pred_le_of_iid (by norm_num) hindep hlaw,
    measureReal_initial_or_diff_gt_four_log_div_lt_14000_of_iid
      (by norm_num) hindep hlaw⟩

end LeadingZeroBits

end Papers.arxiv_2409_02852
