module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, Amira
   Alloum, Touraj Soleymani, "Optimal Denial-of-Service Attacks Against Partially-Observable
   Real-Time Monitoring Systems", arXiv:2409.16794 (v2), https://arxiv.org/abs/2409.16794.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16794.SystemModel
public import PaperLib.Probability.Control.AverageOptimality
public import Mathlib.Probability.Kernel.Invariance

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.Kernel.Invariance

/-!
# Threshold DTMC Stationary Distribution, Ergodicity, and Closed-Form Averages

This module analyzes the discrete-time Markov chain (DTMC) induced on EAoII indices `ℕ` by any
threshold jamming policy `thresholdPolicy n` (`n : ℕ∞`), derives its invariant probability
distribution and Cesàro ergodicity via an explicit bounded Poisson potential under standard Lean
axioms, and establishes the closed-form steady-state average EAoII and average active attacking
time (AAT).

## Main declarations

* `Papers.arxiv_2409_16794.thresholdKernel`, `Papers.arxiv_2409_16794.activeResetProb`:
  controlled EAoII transition kernel specialized to a threshold policy `n : ℕ∞` and statewise
  reset probability.
* `Papers.arxiv_2409_16794.stationaryNormalizer`, `Papers.arxiv_2409_16794.thresholdProb`,
  `Papers.arxiv_2409_16794.thresholdMeasure`,
  `Papers.arxiv_2409_16794.invariant_thresholdMeasure`: explicit stationary probability
  distribution, full balance equation, and `Kernel.Invariant` proof.
* `Papers.arxiv_2409_16794.tendsto_policyTransitionOp_cesaro_threshold`,
  `Papers.arxiv_2409_16794.avgEAoII`, `Papers.arxiv_2409_16794.avgActiveTime`,
  `Papers.arxiv_2409_16794.avgCausalReward_threshold_eq`: Cesàro average-gain convergence for
  bounded state functions via an explicit bounded Poisson potential and identification of the
  causal POMDP average reward.
* `Papers.arxiv_2409_16794.avgActiveTime_coe_eq`, `Papers.arxiv_2409_16794.avgEAoIIClosedForm`,
  `Papers.arxiv_2409_16794.avgEAoII_coe_eq`, `Papers.arxiv_2409_16794.avgEAoII_top_eq`:
  closed-form expressions for steady-state average AAT and EAoII and their `n → ∞` limits.

## Source correspondence

* `main.tex` (`arXiv:2409.16794v2`), Section 2.4:
  * `\label{fig:dtmc}`: `thresholdKernel`, `activeResetProb`.
  * `\label{prop:stationary_distribution}`, `\label{stationarydistribution}`:
    `stationaryNormalizer`, `thresholdProb`, `hasSum_thresholdProb_one`,
    `thresholdProb_balance`, `thresholdMeasure`, `invariant_thresholdMeasure`.
  * `\label{eq:average_age}`, `\label{eq:average_active_time}`: `avgEAoII`, `avgActiveTime`,
    `tendsto_avgEAoII_threshold`, `tendsto_avgActiveTime_threshold`, `avgCausalReward_threshold_eq`.
  * `\label{prop:average_active_time}`, `\label{eq:ss-AAT}`: `avgActiveTime_coe_eq`,
    `avgActiveTime_coe_strictAnti`, `tendsto_avgActiveTime_coe`.
  * `\label{prop:average_reward_expression}`, `\label{eq:ss-EAoII}`: `avgEAoIIClosedForm`,
    `avgEAoII_coe_eq`, `avgEAoII_top_eq`, `tendsto_avgEAoII_coe`.

## Formalization Notes

* In `\eqref{eq:ss-EAoII}`, the third bracketed term in
  the source text prints `(1 - x)` in the denominator where `x = (1 - p + p * q) * (1 - 2 * r)`
  and leaves `w = (1 - p + p * q) * (1 - r)` unused; exact summation yields `(1 - w)`.
* In the proof of `\label{prop:average_reward_expression}`, the source text writes
  `\overline{s}_n = \sum_{k=0}^\infty k u_n(s_k)` whereas the steady-state EAoII objective and
  `\eqref{eq:ss-EAoII}` sum `s_k u_n(s_k)` (`eaoii r k`).
* In the proof of `\label{prop:stationary_distribution}`, one recurrence line writes
  `p(1 - q)` instead of `1 - p(1 - q)` and `i - n` instead of `k - n`; the formula
  `\eqref{stationarydistribution}` itself uses `(p * q + 1 - p)^{i - n} = (1 - p(1 - q))^{i - n}`
  correctly.
-/

public section

namespace Papers.arxiv_2409_16794

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section ThresholdDTMC

/-- Controlled EAoII Markov transition kernel under a threshold jamming policy with parameter
`n : ℕ∞`. -/
noncomputable def thresholdKernel {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ∞) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun k ↦ jammingKernel hp₀ hp₁ hq₀ hq₁ (thresholdPolicy n k) k

/-- Definitional formula for `thresholdKernel`. -/
lemma thresholdKernel_def {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ∞) :
    thresholdKernel hp₀ hp₁ hq₀ hq₁ n =
      Kernel.ofFunOfCountable fun k ↦ jammingKernel hp₀ hp₁ hq₀ hq₁ (thresholdPolicy n k) k := by
  rfl

/-- Evaluation of `thresholdKernel` at state `k`. -/
@[simp, grind =]
lemma thresholdKernel_apply {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ∞) (k : ℕ) :
    thresholdKernel hp₀ hp₁ hq₀ hq₁ n k =
      jammingKernel hp₀ hp₁ hq₀ hq₁ (thresholdPolicy n k) k := by
  rfl

instance instIsMarkovKernelThresholdKernel {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ∞) : IsMarkovKernel (thresholdKernel hp₀ hp₁ hq₀ hq₁ n) := by
  refine ⟨fun k ↦ ?_⟩
  rw [thresholdKernel_apply]
  infer_instance

/-- Statewise reset probability to state `0` under the threshold policy `n` at lag `k`:
`p * (1 - q)` when active (`n ≤ k`), and `p` when passive (`k < n`). -/
def activeResetProb (p q : ℝ) (n : ℕ∞) (k : ℕ) : ℝ :=
  if thresholdPolicy n k then p * (1 - q) else p

/-- Definitional formula for `activeResetProb`. -/
lemma activeResetProb_def (p q : ℝ) (n : ℕ∞) :
    activeResetProb p q n = fun k ↦ if thresholdPolicy n k then p * (1 - q) else p := by
  rfl

/-- Pointwise evaluation of `activeResetProb`. -/
@[simp, grind =]
lemma activeResetProb_apply (p q : ℝ) (n : ℕ∞) (k : ℕ) :
    activeResetProb p q n k = if thresholdPolicy n k then p * (1 - q) else p := by
  rfl

/-- Under `n = ⊤` (never jam), the reset probability is identically `p`. -/
lemma activeResetProb_top (p q : ℝ) (k : ℕ) : activeResetProb p q ⊤ k = p := by
  simp [activeResetProb_apply]

/-- Below a finite threshold `k < n`, the reset probability is `p`. -/
lemma activeResetProb_coe_lt (p q : ℝ) {n k : ℕ} (h : k < n) :
    activeResetProb p q (n : ℕ∞) k = p := by
  simp [activeResetProb_apply, Nat.not_le.mpr h]

/-- At or above a finite threshold `n ≤ k`, the reset probability is `p * (1 - q)`. -/
lemma activeResetProb_coe_le (p q : ℝ) {n k : ℕ} (h : n ≤ k) :
    activeResetProb p q (n : ℕ∞) k = p * (1 - q) := by
  simp [activeResetProb_apply, h]

/-- Uniform lower bound `p * (1 - q) ≤ activeResetProb p q n k`. -/
lemma mul_one_sub_le_activeResetProb {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q) (n : ℕ∞) (k : ℕ) :
    p * (1 - q) ≤ activeResetProb p q n k := by
  rw [activeResetProb_apply]; split_ifs <;> nlinarith

/-- Uniform upper bound `activeResetProb p q n k ≤ p`. -/
lemma activeResetProb_le {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q) (n : ℕ∞) (k : ℕ) :
    activeResetProb p q n k ≤ p := by
  rw [activeResetProb_apply]; split_ifs <;> nlinarith

/-- Strict positivity of `activeResetProb`. -/
lemma activeResetProb_pos {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ∞) (k : ℕ) :
    0 < activeResetProb p q n k :=
  lt_of_lt_of_le (by nlinarith) (mul_one_sub_le_activeResetProb hp₀ hq₀ n k)

/-- Strict upper bound `activeResetProb p q n k < 1`. -/
lemma activeResetProb_lt_one {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (n : ℕ∞)
    (k : ℕ) : activeResetProb p q n k < 1 :=
  lt_of_le_of_lt (activeResetProb_le hp₀ hq₀ n k) hp₁

/-- Strict positivity of the step probability `1 - activeResetProb p q n k`. -/
lemma one_sub_activeResetProb_pos {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (n : ℕ∞)
    (k : ℕ) : 0 < 1 - activeResetProb p q n k :=
  sub_pos.mpr (activeResetProb_lt_one hp₀ hp₁ hq₀ n k)

/-- Uniform upper bound `1 - activeResetProb p q n k ≤ 1 - p * (1 - q)`. -/
lemma one_sub_activeResetProb_le {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q) (n : ℕ∞) (k : ℕ) :
    1 - activeResetProb p q n k ≤ 1 - p * (1 - q) :=
  sub_le_sub_left (mul_one_sub_le_activeResetProb hp₀ hq₀ n k) 1

/-- Reset transition probability from state `j` to `0` under `thresholdKernel`. -/
lemma thresholdKernel_apply_singleton_zero {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ∞) (j : ℕ) :
    (thresholdKernel hp₀ hp₁ hq₀ hq₁ n j) {0} = ENNReal.ofReal (activeResetProb p q n j) := by
  rw [thresholdKernel_apply, activeResetProb_apply]
  cases h : thresholdPolicy n j <;>
    simp [bernoulliMeasure_apply_of_mem_of_notMem, ← ENNReal.ofReal_coe_nnreal,
      unitInterval.coe_toNNReal]

/-- Forward step transition probability from `j` to `j + 1` under `thresholdKernel`. -/
lemma thresholdKernel_apply_singleton_succ {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ∞) (j : ℕ) :
    (thresholdKernel hp₀ hp₁ hq₀ hq₁ n j) {j + 1} =
      ENNReal.ofReal (1 - activeResetProb p q n j) := by
  rw [thresholdKernel_apply, activeResetProb_apply]
  cases h : thresholdPolicy n j <;>
    simp [bernoulliMeasure_apply_of_notMem_of_mem, ← ENNReal.ofReal_coe_nnreal,
      unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- Vanishing singleton transition mass when `k ≠ 0` and `k ≠ j + 1`. -/
lemma thresholdKernel_apply_singleton_of_ne {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ∞) (j k : ℕ) (hk0 : k ≠ 0) (hks : k ≠ j + 1) :
    (thresholdKernel hp₀ hp₁ hq₀ hq₁ n j) {k} = 0 := by
  rw [thresholdKernel_apply]
  have h0k : (0 : ℕ) ∉ ({k} : Set ℕ) := by simp [hk0.symm]
  have hjk : j + 1 ∉ ({k} : Set ℕ) := by simp [hks.symm]
  cases h : thresholdPolicy n j <;>
    simp [bernoulliMeasure_apply_of_notMem_of_notMem _ (measurableSet_singleton k) h0k hjk]

/-- Real-valued singleton transition probability from `j` to `0`. -/
lemma thresholdKernel_real_singleton_zero {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ∞) (j : ℕ) :
    (thresholdKernel hp₀ hp₁ hq₀ hq₁ n j).real {0} = activeResetProb p q n j := by
  rw [Measure.real, thresholdKernel_apply_singleton_zero,
    ENNReal.toReal_ofReal (activeResetProb_pos hp₀ hq₀ hq₁ n j).le]

/-- Real-valued singleton transition probability from `j` to `k + 1`. -/
lemma thresholdKernel_real_singleton_succ {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ∞) (j k : ℕ) :
    (thresholdKernel hp₀ hp₁ hq₀ hq₁ n j).real {k + 1} =
      if j = k then 1 - activeResetProb p q n k else 0 := by
  split_ifs with hjk
  · subst hjk
    rw [Measure.real, thresholdKernel_apply_singleton_succ,
      ENNReal.toReal_ofReal (one_sub_activeResetProb_pos hp₀ hp₁ hq₀ n j).le]
  · rw [Measure.real, thresholdKernel_apply_singleton_of_ne hp₀ hp₁ hq₀ hq₁ n j (k + 1)
      (Nat.succ_ne_zero k) (by omega), ENNReal.toReal_zero]

end ThresholdDTMC

section StationaryDistribution

/-- Normalizing probability `u_n(s_0)` at state `0` for the threshold DTMC (`⊤` gives `p`). -/
noncomputable def stationaryNormalizer (p q : ℝ) (n : ℕ∞) : ℝ :=
  match n with
  | ⊤ => p
  | (m : ℕ) => (1 - q) * p / (1 - q + q * (1 - p) ^ m)

/-- Stationary mass at state `0` under the never-jamming threshold `⊤`. -/
@[simp, grind =]
lemma stationaryNormalizer_top (p q : ℝ) : stationaryNormalizer p q ⊤ = p := by rfl

/-- Stationary mass at state `0` under a finite threshold `m : ℕ`. -/
@[simp, grind =]
lemma stationaryNormalizer_coe (p q : ℝ) (m : ℕ) :
    stationaryNormalizer p q (m : ℕ∞) = (1 - q) * p / (1 - q + q * (1 - p) ^ m) := by rfl

/-- Strict positivity of `stationaryNormalizer p q n`. -/
lemma stationaryNormalizer_pos {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ∞) : 0 < stationaryNormalizer p q n := by
  cases n with
  | top => simpa using hp₀
  | coe m =>
    rw [stationaryNormalizer_coe]
    have hpow : 0 ≤ (1 - p) ^ m := pow_nonneg (by linarith) m
    exact div_pos (by nlinarith) (by nlinarith)

/-- Stationary probability `u_n(s_i)` at EAoII state `i : ℕ` under threshold `n : ℕ∞`. -/
noncomputable def thresholdProb (p q : ℝ) (n : ℕ∞) (i : ℕ) : ℝ :=
  match n with
  | ⊤ => (1 - p) ^ i * p
  | (m : ℕ) =>
    if i ≤ m then (1 - p) ^ i * stationaryNormalizer p q (m : ℕ∞)
    else (1 - p) ^ m * (p * q + 1 - p) ^ (i - m) * stationaryNormalizer p q (m : ℕ∞)

/-- Stationary probability at state `i` under threshold `⊤`. -/
@[simp, grind =]
lemma thresholdProb_top (p q : ℝ) (i : ℕ) : thresholdProb p q ⊤ i = (1 - p) ^ i * p := by rfl

/-- Stationary probability at state `0` under a finite threshold `m : ℕ`. -/
lemma thresholdProb_coe_zero (p q : ℝ) (m : ℕ) :
    thresholdProb p q (m : ℕ∞) 0 = (1 - q) * p / (1 - q + q * (1 - p) ^ m) := by
  simp [thresholdProb]

/-- Stationary probability at state `i ≤ m` under a finite threshold `m : ℕ`. -/
lemma thresholdProb_coe_le (p q : ℝ) {m i : ℕ} (hi : i ≤ m) :
    thresholdProb p q (m : ℕ∞) i = (1 - p) ^ i * ((1 - q) * p / (1 - q + q * (1 - p) ^ m)) := by
  simp [thresholdProb, hi]

/-- Stationary probability at state `m < i` under a finite threshold `m : ℕ`. -/
lemma thresholdProb_coe_gt (p q : ℝ) {m i : ℕ} (hi : m < i) :
    thresholdProb p q (m : ℕ∞) i =
      (1 - p) ^ m * (p * q + 1 - p) ^ (i - m) * ((1 - q) * p / (1 - q + q * (1 - p) ^ m)) := by
  simp [thresholdProb, Nat.not_le.mpr hi]

/-- Strict positivity of `thresholdProb p q n i` for all `i : ℕ`. -/
lemma thresholdProb_pos {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ∞) (i : ℕ) : 0 < thresholdProb p q n i := by
  cases n with
  | top =>
    rw [thresholdProb_top]
    have h1p : 0 < 1 - p := by linarith
    positivity
  | coe m =>
    have hu : 0 < stationaryNormalizer p q (m : ℕ∞) :=
      stationaryNormalizer_pos hp₀ hp₁ hq₀ hq₁ (m : ℕ∞)
    have h1p : 0 < 1 - p := by linarith
    have hα : 0 < p * q + 1 - p := by nlinarith
    by_cases hi : i ≤ m
    · rw [thresholdProb_coe_le p q hi, ← stationaryNormalizer_coe]; positivity
    · rw [thresholdProb_coe_gt p q (Nat.lt_of_not_ge hi), ← stationaryNormalizer_coe]; positivity

/-- Nonnegativity of `thresholdProb p q n i`. -/
lemma thresholdProb_nonneg {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ∞) (i : ℕ) : 0 ≤ thresholdProb p q n i :=
  (thresholdProb_pos hp₀ hp₁ hq₀ hq₁ n i).le

/-- One-step recurrence `u_n(s_{k+1}) = (1 - activeResetProb p q n k) * u_n(s_k)`. -/
lemma thresholdProb_succ (p q : ℝ) (n : ℕ∞) (k : ℕ) :
    thresholdProb p q n (k + 1) = (1 - activeResetProb p q n k) * thresholdProb p q n k := by
  cases n with
  | top => rw [thresholdProb_top, thresholdProb_top, activeResetProb_top, pow_succ']; ring
  | coe m =>
    by_cases hk1 : k + 1 ≤ m
    · rw [thresholdProb_coe_le p q hk1, thresholdProb_coe_le p q (by omega),
        activeResetProb_coe_lt p q (by omega), pow_succ']
      ring
    · have hm_le : m ≤ k := by omega
      rw [thresholdProb_coe_gt p q (Nat.lt_of_not_ge hk1), activeResetProb_coe_le p q hm_le]
      rcases eq_or_lt_of_le hm_le with rfl | hmk
      · rw [thresholdProb_coe_le p q le_rfl]
        simp only [Nat.add_sub_cancel_left, pow_one]; ring
      · rw [thresholdProb_coe_gt p q hmk, show k + 1 - m = (k - m) + 1 by omega, pow_succ']; ring

private lemma thresholdProb_coe_add (p q : ℝ) (m k : ℕ) :
    thresholdProb p q (m : ℕ∞) (k + m) =
      ((1 - p) ^ m * stationaryNormalizer p q (m : ℕ∞)) * (p * q + 1 - p) ^ k := by
  cases k with
  | zero =>
    rw [zero_add, thresholdProb_coe_le p q le_rfl, stationaryNormalizer_coe, pow_zero, mul_one]
  | succ k =>
    rw [thresholdProb_coe_gt p q (by omega), stationaryNormalizer_coe,
      show k + 1 + m - m = k + 1 by omega]
    ring

/-- The stationary weights `thresholdProb p q n` sum to `1`. -/
theorem hasSum_thresholdProb_one {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ∞) : HasSum (thresholdProb p q n) 1 := by
  cases n with
  | top =>
    have hgeom : HasSum (fun i : ℕ ↦ (1 - p) ^ i) (1 - (1 - p))⁻¹ :=
      hasSum_geometric_of_lt_one (by linarith) (by linarith)
    have htop_fn : thresholdProb p q ⊤ = fun i : ℕ ↦ (1 - p) ^ i * p :=
      funext (thresholdProb_top p q)
    rw [htop_fn]
    convert hgeom.mul_right p using 1
    field_simp [hp₀.ne']; ring
  | coe m =>
    let u₀ := stationaryNormalizer p q (m : ℕ∞)
    let α := p * q + 1 - p
    have hα₀ : 0 ≤ α := by dsimp [α]; nlinarith
    have hα₁ : α < 1 := by dsimp [α]; nlinarith
    have htail' :
        HasSum (fun k : ℕ ↦ thresholdProb p q (m : ℕ∞) (k + m))
          (((1 - p) ^ m * u₀) * (1 - α)⁻¹) := by
      simpa only [thresholdProb_coe_add] using
        (hasSum_geometric_of_lt_one hα₀ hα₁).mul_left ((1 - p) ^ m * u₀)
    have hhead :
        ∑ i ∈ Finset.range m, thresholdProb p q (m : ℕ∞) i =
          ((1 - (1 - p) ^ m) / p) * u₀ := by
      have hterm : ∀ i ∈ Finset.range m,
          thresholdProb p q (m : ℕ∞) i = (1 - p) ^ i * u₀ := fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [thresholdProb_coe_le p q hi.le]; dsimp [u₀]; rw [stationaryNormalizer_coe]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, geom_sum_eq (by linarith)]
      field_simp [hp₀.ne']; ring
    have hden : 1 - q + q * (1 - p) ^ m ≠ 0 := by
      have hpow : 0 ≤ (1 - p) ^ m := pow_nonneg (by linarith) m
      nlinarith
    have hsum1 :
        1 - ∑ i ∈ Finset.range m, thresholdProb p q (m : ℕ∞) i =
          ((1 - p) ^ m * u₀) * (1 - α)⁻¹ := by
      rw [hhead]; dsimp only [u₀, α]; rw [stationaryNormalizer_coe,
        show 1 - (p * q + 1 - p) = p * (1 - q) by ring]
      field_simp [hp₀.ne', show 1 - q ≠ 0 by linarith, hden]; ring
    rw [← hasSum_nat_add_iff' m, hsum1]
    exact htail'

/-- Summability of `thresholdProb p q n`. -/
lemma summable_thresholdProb {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ∞) : Summable (thresholdProb p q n) :=
  (hasSum_thresholdProb_one hp₀ hp₁ hq₀ hq₁ n).summable

/-- Total probability mass of `thresholdProb p q n` equals `1`. -/
@[simp]
theorem tsum_thresholdProb_eq_one {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ∞) : ∑' i : ℕ, thresholdProb p q n i = 1 :=
  (hasSum_thresholdProb_one hp₀ hp₁ hq₀ hq₁ n).tsum_eq

/-- Full balance equation in `HasSum` form for `thresholdProb` and `thresholdKernel`. -/
theorem hasSum_thresholdProb_balance {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ∞) (k : ℕ) :
    HasSum (fun j : ℕ ↦ thresholdProb p q n j * (thresholdKernel hp₀ hp₁ hq₀ hq₁ n j).real {k})
      (thresholdProb p q n k) := by
  cases k with
  | zero =>
    have h1 : HasSum (thresholdProb p q n) 1 := hasSum_thresholdProb_one hp₀ hp₁ hq₀ hq₁ n
    have h2 : HasSum (fun j : ℕ ↦ thresholdProb p q n (j + 1)) (1 - thresholdProb p q n 0) := by
      simpa using (hasSum_nat_add_iff' 1 (f := thresholdProb p q n) (g := 1)).mpr h1
    have hsub := h1.sub h2
    rw [show 1 - (1 - thresholdProb p q n 0) = thresholdProb p q n 0 by ring] at hsub
    refine hsub.congr_fun fun j ↦ ?_
    rw [thresholdKernel_real_singleton_zero, thresholdProb_succ]; ring
  | succ k =>
    refine (hasSum_ite_eq k (thresholdProb p q n (k + 1))).congr_fun fun j ↦ ?_
    rw [thresholdKernel_real_singleton_succ]
    split_ifs with hjk
    · subst hjk; rw [thresholdProb_succ, mul_comm]
    · simp

/-- Full balance equation `∑' j, u_n(s_j) * P^n(s_j → s_k) = u_n(s_k)` for all `k : ℕ`. -/
theorem thresholdProb_balance {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ∞) (k : ℕ) :
    ∑' j : ℕ, thresholdProb p q n j * (thresholdKernel hp₀ hp₁ hq₀ hq₁ n j).real {k} =
      thresholdProb p q n k :=
  (hasSum_thresholdProb_balance hp₀ hp₁ hq₀ hq₁ n k).tsum_eq

/-- Stationary measure on `ℕ` induced by `thresholdProb p q n`. -/
noncomputable def thresholdMeasure {p q : ℝ} (_hp₀ : 0 < p) (_hp₁ : p < 1) (_hq₀ : 0 < q)
    (_hq₁ : q < 1) (n : ℕ∞) : Measure ℕ :=
  Measure.sum fun i ↦ ENNReal.ofReal (thresholdProb p q n i) • Measure.dirac i

/-- Definitional formula for `thresholdMeasure`. -/
lemma thresholdMeasure_def {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ∞) :
    thresholdMeasure hp₀ hp₁ hq₀ hq₁ n =
      Measure.sum fun i ↦ ENNReal.ofReal (thresholdProb p q n i) • Measure.dirac i := by rfl

/-- Singleton mass of `thresholdMeasure` at `k : ℕ`. -/
@[simp]
lemma thresholdMeasure_apply_singleton {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ∞) (k : ℕ) :
    thresholdMeasure hp₀ hp₁ hq₀ hq₁ n {k} = ENNReal.ofReal (thresholdProb p q n k) := by
  rw [thresholdMeasure_def, Measure.sum_apply _ (measurableSet_singleton k)]
  have hterm : ∀ i : ℕ, (ENNReal.ofReal (thresholdProb p q n i) • Measure.dirac i) {k} =
      if i = k then ENNReal.ofReal (thresholdProb p q n k) else 0 := fun i ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton k)]
    split_ifs with hik
    · subst hik; simp
    · simp [Ne.symm hik]
  simp_rw [hterm, tsum_ite_eq]

instance instIsProbabilityMeasureThresholdMeasure {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ∞) :
    IsProbabilityMeasure (thresholdMeasure hp₀ hp₁ hq₀ hq₁ n) := by
  refine ⟨?_⟩
  rw [thresholdMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n)
    (summable_thresholdProb hp₀ hp₁ hq₀ hq₁ n), tsum_thresholdProb_eq_one hp₀ hp₁ hq₀ hq₁ n,
    ENNReal.ofReal_one]

/-- Stationarity of `thresholdMeasure` under `thresholdKernel`. -/
theorem invariant_thresholdMeasure {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ∞) :
    Kernel.Invariant (thresholdKernel hp₀ hp₁ hq₀ hq₁ n) (thresholdMeasure hp₀ hp₁ hq₀ hq₁ n) := by
  rw [ProbabilityTheory.Kernel.invariant_iff_singleton]
  intro k
  have hterm : ∀ j : ℕ,
      thresholdMeasure hp₀ hp₁ hq₀ hq₁ n {j} * thresholdKernel hp₀ hp₁ hq₀ hq₁ n j {k} =
        ENNReal.ofReal
          (thresholdProb p q n j * (thresholdKernel hp₀ hp₁ hq₀ hq₁ n j).real {k}) := fun j ↦ by
    rw [thresholdMeasure_apply_singleton, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← Measure.real_def, ENNReal.ofReal_mul (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n j)]
  simp_rw [hterm]
  have hbal := hasSum_thresholdProb_balance hp₀ hp₁ hq₀ hq₁ n k
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n j)
    measureReal_nonneg) hbal.summable, hbal.tsum_eq, thresholdMeasure_apply_singleton]

end StationaryDistribution

section CesaroErgodicity

private lemma thresholdProb_le_pow_mul {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ∞) (k m : ℕ) :
    thresholdProb p q n (k + m) ≤ (1 - p * (1 - q)) ^ m * thresholdProb p q n k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hα : 0 ≤ 1 - p * (1 - q) := by nlinarith
    have hu : 0 ≤ thresholdProb p q n (k + m) := thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n (k + m)
    rw [← add_assoc, thresholdProb_succ, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_right (one_sub_activeResetProb_le hp₀ hq₀ n (k + m)) hu).trans
      (mul_le_mul_of_nonneg_left ih hα)

private lemma summable_thresholdProb_mul_of_bdd {p q B : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ∞) {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ B) :
    Summable (fun i : ℕ ↦ thresholdProb p q n i * f i) := by
  refine ((summable_thresholdProb hp₀ hp₁ hq₀ hq₁ n).mul_right B).of_norm_bounded fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n i)]
  exact mul_le_mul_of_nonneg_left (hf i) (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n i)

/-- Cesàro ergodicity of `policyTransitionOp (jammingExpOp ...) (thresholdPolicy n)` for every
bounded observable `f : ℕ → ℝ` and initial state `k₀ : ℕ`. -/
theorem tendsto_policyTransitionOp_cesaro_threshold {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ∞) (f : ℕ → ℝ) (hf_bdd : ∃ B : ℝ, ∀ k, |f k| ≤ B)
    (k₀ : ℕ) :
    Tendsto
      (fun T : ℕ ↦
        (1 / (T : ℝ)) *
          ∑ t ∈ Finset.range T,
            ((policyTransitionOp (jammingExpOp hp₀ hp₁ hq₀ hq₁) (thresholdPolicy n))^[t] f) k₀)
      atTop (𝓝 (∑' i : ℕ, thresholdProb p q n i * f i)) := by
  obtain ⟨B, hB⟩ := hf_bdd
  have hu_sum : Summable (thresholdProb p q n) := summable_thresholdProb hp₀ hp₁ hq₀ hq₁ n
  have huf_sum : Summable (fun i : ℕ ↦ thresholdProb p q n i * f i) :=
    summable_thresholdProb_mul_of_bdd hp₀ hp₁ hq₀ hq₁ n hB
  let g : ℝ := ∑' i : ℕ, thresholdProb p q n i * f i
  have hg_le : |g| ≤ B := by
    have hnorm := norm_tsum_le_tsum_norm huf_sum.norm
    have hle : ∑' i : ℕ, ‖thresholdProb p q n i * f i‖ ≤ ∑' i : ℕ, thresholdProb p q n i * B := by
      refine Summable.tsum_le_tsum (fun i ↦ ?_) huf_sum.norm (hu_sum.mul_right B)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n i)]
      exact mul_le_mul_of_nonneg_left (hB i) (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n i)
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans (hle.trans ?_)
    rw [tsum_mul_right, tsum_thresholdProb_eq_one hp₀ hp₁ hq₀ hq₁ n, one_mul]
  let α : ℝ := 1 - p * (1 - q)
  have hα₀ : 0 ≤ α := by dsimp [α]; nlinarith
  have hα₁ : α < 1 := by dsimp [α]; nlinarith
  have hterm_bdd : ∀ k m : ℕ,
      ‖thresholdProb p q n (k + m) * (f (k + m) - g)‖ ≤
        (2 * B * thresholdProb p q n k) * α ^ m := fun k m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n (k + m))]
    have hdiff : |f (k + m) - g| ≤ 2 * B := by
      have := (abs_sub (f (k + m)) g).trans (add_le_add (hB (k + m)) hg_le); linarith
    calc
      thresholdProb p q n (k + m) * |f (k + m) - g|
          ≤ (α ^ m * thresholdProb p q n k) * (2 * B) :=
        mul_le_mul (thresholdProb_le_pow_mul hp₀ hp₁ hq₀ hq₁ n k m) hdiff (abs_nonneg _)
          (mul_nonneg (pow_nonneg hα₀ m) (thresholdProb_nonneg hp₀ hp₁ hq₀ hq₁ n k))
      _ = (2 * B * thresholdProb p q n k) * α ^ m := by ring
  have htail_sum : ∀ k : ℕ,
      Summable (fun m : ℕ ↦ thresholdProb p q n (k + m) * (f (k + m) - g)) := fun k ↦
    ((summable_geometric_of_lt_one hα₀ hα₁).mul_left
      (2 * B * thresholdProb p q n k)).of_norm_bounded (hterm_bdd k)
  let h : ℕ → ℝ := fun k ↦
    (∑' m : ℕ, thresholdProb p q n (k + m) * (f (k + m) - g)) / thresholdProb p q n k
  have hh0 : h 0 = 0 := by
    dsimp only [h]
    have hrew : (fun m : ℕ ↦ thresholdProb p q n (0 + m) * (f (0 + m) - g)) =
        fun m : ℕ ↦ thresholdProb p q n m * f m - g * thresholdProb p q n m := by
      ext m; simp; ring
    rw [hrew, Summable.tsum_sub huf_sum (hu_sum.mul_left g), tsum_mul_left,
      tsum_thresholdProb_eq_one hp₀ hp₁ hq₀ hq₁ n, mul_one, sub_self, zero_div]
  have hh_bdd : ∀ k : ℕ, |h k| ≤ 2 * B / (p * (1 - q)) := fun k ↦ by
    have huk : 0 < thresholdProb p q n k := thresholdProb_pos hp₀ hp₁ hq₀ hq₁ n k
    dsimp only [h]
    rw [abs_div, abs_of_pos huk,
      show 2 * B / (p * (1 - q)) =
          (2 * B / (p * (1 - q)) * thresholdProb p q n k) / thresholdProb p q n k by
        field_simp [huk.ne']]
    refine div_le_div_of_nonneg_right ?_ huk.le
    have hdom : Summable (fun m : ℕ ↦ (2 * B * thresholdProb p q n k) * α ^ m) :=
      (summable_geometric_of_lt_one hα₀ hα₁).mul_left (2 * B * thresholdProb p q n k)
    have hnorm := norm_tsum_le_tsum_norm (htail_sum k).norm
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ((Summable.tsum_le_tsum (hterm_bdd k) (htail_sum k).norm hdom).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hα₀ hα₁,
      show 1 - α = p * (1 - q) by dsimp [α]; ring]
    ring
  have hPoiss : SatisfiesPolicyPoisson (fun x _ ↦ f x) (fun _ _ ↦ 0)
      (jammingExpOp hp₀ hp₁ hq₀ hq₁) 0 (thresholdPolicy n) g h := by
    intro k
    have huk : thresholdProb p q n k ≠ 0 := (thresholdProb_pos hp₀ hp₁ hq₀ hq₁ n k).ne'
    have h1r : 1 - activeResetProb p q n k ≠ 0 :=
      (one_sub_activeResetProb_pos hp₀ hp₁ hq₀ n k).ne'
    have hjam : jammingExpOp hp₀ hp₁ hq₀ hq₁ (thresholdPolicy n k) h k =
        (1 - activeResetProb p q n k) * h (k + 1) := by
      rw [activeResetProb_apply]
      cases hc : thresholdPolicy n k <;> simp [hh0]
    have hsplit : ∑' m : ℕ, thresholdProb p q n (k + m) * (f (k + m) - g) =
        thresholdProb p q n k * (f k - g) +
          ∑' m : ℕ, thresholdProb p q n (k + 1 + m) * (f (k + 1 + m) - g) := by
      rw [(htail_sum k).tsum_eq_zero_add]
      simp only [add_zero]
      congr 1
      exact tsum_congr fun m ↦ by simp only [add_assoc, add_comm 1 m]
    have hsucc : (1 - activeResetProb p q n k) * h (k + 1) =
        (∑' m : ℕ, thresholdProb p q n (k + 1 + m) * (f (k + 1 + m) - g)) /
          thresholdProb p q n k := by
      dsimp only [h]; rw [thresholdProb_succ]; field_simp [h1r, huk]
    simp only [averageQValue_apply, zero_mul, sub_zero]
    rw [hjam, hsucc]
    have hhk : h k = (f k - g) +
        (∑' m : ℕ, thresholdProb p q n (k + 1 + m) * (f (k + 1 + m) - g)) /
          thresholdProb p q n k := by
      dsimp only [h]; rw [hsplit, add_div]; congr 1; field_simp [huk]
    linarith
  refine (tendsto_cesaro_of_satisfiesPolicyPoisson (isMarkovExpectationOp_jammingExpOp
    hp₀ hp₁ hq₀ hq₁) hPoiss hh_bdd k₀).congr fun T ↦ ?_
  simp only [netReward_apply, zero_mul, sub_zero]; ring

/-- Steady-state average EAoII `s̄_n = ∑' i, u_n(s_i) * s_i` under threshold policy `n : ℕ∞`. -/
noncomputable def avgEAoII (p q r : ℝ) (n : ℕ∞) : ℝ :=
  ∑' i : ℕ, thresholdProb p q n i * eaoii r i

/-- Definitional formula for `avgEAoII`. -/
lemma avgEAoII_def (p q r : ℝ) (n : ℕ∞) :
    avgEAoII p q r n = ∑' i : ℕ, thresholdProb p q n i * eaoii r i := by rfl

/-- Steady-state average active attacking time (AAT) `d̄_n = ∑_{i ≥ n} u_n(s_i)` under threshold
policy `n : ℕ∞`. -/
noncomputable def avgActiveTime (p q : ℝ) (n : ℕ∞) : ℝ :=
  ∑' i : ℕ, thresholdProb p q n i * (if thresholdPolicy n i then (1 : ℝ) else 0)

/-- Definitional formula for `avgActiveTime`. -/
lemma avgActiveTime_def (p q : ℝ) (n : ℕ∞) :
    avgActiveTime p q n =
      ∑' i : ℕ, thresholdProb p q n i * (if thresholdPolicy n i then (1 : ℝ) else 0) := by rfl

private lemma abs_eaoii_le {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) :
    |eaoii r k| ≤ 1 / (2 * r) := by
  refine abs_le.mpr ⟨?_, eaoii_le hr₀ hr₁ k⟩
  have h0 : 0 ≤ eaoii r k := eaoii_nonneg hr₀ hr₁ k
  have h1 : (0 : ℝ) ≤ 1 / (2 * r) := by positivity
  linarith

/-- Convergence of the finite-horizon causal expected average EAoII under `thresholdPolicy n` to
`avgEAoII p q r n`. -/
theorem tendsto_avgEAoII_threshold {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (n : ℕ∞) (k₀ : ℕ) :
    Tendsto
      (fun T : ℕ ↦
        (1 / (T : ℝ)) *
          ∫ ω, (∑ t ∈ Finset.range T, eaoii r (ω t).1)
            ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ (stationaryCausalPolicy (thresholdPolicy n)) k₀))
      atTop (𝓝 (avgEAoII p q r n)) := by
  have hces := tendsto_policyTransitionOp_cesaro_threshold hp₀ hp₁ hq₀ hq₁ n (eaoii r)
    ⟨1 / (2 * r), abs_eaoii_le hr₀ hr₁⟩ k₀
  rw [← avgEAoII_def] at hces
  refine hces.congr fun T ↦ ?_
  exact (finiteHorizonCausal_stationary_sum hp₀ hp₁ hq₀ hq₁ (thresholdPolicy n) k₀ T
    (fun k _ ↦ eaoii r k) ⟨1 / (2 * r), fun k _ ↦ abs_eaoii_le hr₀ hr₁ k⟩).symm

/-- Convergence of the finite-horizon causal expected average active time under `thresholdPolicy n`
to `avgActiveTime p q n`. -/
theorem tendsto_avgActiveTime_threshold {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ∞) (k₀ : ℕ) :
    Tendsto
      (fun T : ℕ ↦
        (1 / (T : ℝ)) *
          ∫ ω, (∑ t ∈ Finset.range T, (if (ω t).2 then (1 : ℝ) else 0))
            ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ (stationaryCausalPolicy (thresholdPolicy n)) k₀))
      atTop (𝓝 (avgActiveTime p q n)) := by
  have hces := tendsto_policyTransitionOp_cesaro_threshold hp₀ hp₁ hq₀ hq₁ n
    (fun k ↦ if thresholdPolicy n k then (1 : ℝ) else 0)
    ⟨1, fun k ↦ by split_ifs <;> norm_num⟩ k₀
  rw [← avgActiveTime_def] at hces
  refine hces.congr fun T ↦ ?_
  exact (finiteHorizonCausal_stationary_sum hp₀ hp₁ hq₀ hq₁ (thresholdPolicy n) k₀ T
    (fun _ d ↦ if d then (1 : ℝ) else 0) ⟨1, fun _ d ↦ by split_ifs <;> norm_num⟩).symm

/-- Convergence of `finiteHorizonCausalAvg` under `thresholdPolicy n` to
`avgEAoII p q r n - lam * avgActiveTime p q n`. -/
theorem tendsto_finiteHorizonCausalAvg_threshold {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) (n : ℕ∞) (k₀ : ℕ) :
    Tendsto
      (finiteHorizonCausalAvg hp₀ hp₁ hq₀ hq₁ r lam
        (stationaryCausalPolicy (thresholdPolicy n)) k₀)
      atTop (𝓝 (avgEAoII p q r n - lam * avgActiveTime p q n)) := by
  have hces := tendsto_policyTransitionOp_cesaro_threshold hp₀ hp₁ hq₀ hq₁ n
    (fun k ↦ singleStepReward r lam k (thresholdPolicy n k))
    ⟨1 / (2 * r) + |lam|, fun k ↦ abs_singleStepReward_le hr₀ hr₁ lam k (thresholdPolicy n k)⟩ k₀
  have h1_sum := summable_thresholdProb_mul_of_bdd hp₀ hp₁ hq₀ hq₁ n (abs_eaoii_le hr₀ hr₁)
  have h2_sum := summable_thresholdProb_mul_of_bdd hp₀ hp₁ hq₀ hq₁ n
    (f := fun i ↦ if thresholdPolicy n i then (1 : ℝ) else 0) (B := 1)
    fun i ↦ by split_ifs <;> norm_num
  have hlim_eq :
      ∑' i : ℕ, thresholdProb p q n i * singleStepReward r lam i (thresholdPolicy n i) =
        avgEAoII p q r n - lam * avgActiveTime p q n := by
    have hfun :
        (fun i : ℕ ↦ thresholdProb p q n i * singleStepReward r lam i (thresholdPolicy n i)) =
          fun i ↦ thresholdProb p q n i * eaoii r i -
            lam * (thresholdProb p q n i * (if thresholdPolicy n i then (1 : ℝ) else 0)) := by
      ext i; rw [singleStepReward_apply]; ring
    rw [hfun, Summable.tsum_sub h1_sum (h2_sum.mul_left lam), tsum_mul_left, avgEAoII_def,
      avgActiveTime_def]
  rw [hlim_eq] at hces
  refine hces.congr fun T ↦ ?_
  exact (finiteHorizonCausalAvg_stationary hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
    (thresholdPolicy n) k₀ T).symm

/-- Exact steady-state formula for `avgCausalReward` of any threshold policy `thresholdPolicy n`,
independent of the initial state `k₀`. -/
theorem avgCausalReward_threshold_eq {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) (n : ℕ∞) (k₀ : ℕ) :
    avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam (stationaryCausalPolicy (thresholdPolicy n)) k₀ =
      avgEAoII p q r n - lam * avgActiveTime p q n := by
  rw [avgCausalReward_def]
  exact (tendsto_finiteHorizonCausalAvg_threshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam n k₀).liminf_eq

end CesaroErgodicity

section ClosedForms

/-- Under the never-jamming threshold `⊤`, the average active attacking time is `0`. -/
@[simp]
theorem avgActiveTime_top (p q : ℝ) : avgActiveTime p q ⊤ = 0 := by
  simp [avgActiveTime_def]

/-- Closed-form steady-state average active attacking time (AAT) under a finite threshold `n : ℕ`:
`d̄_n = (1 - p) ^ n / ((1 - q) + q * (1 - p) ^ n)`. -/
theorem avgActiveTime_coe_eq {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ) :
    avgActiveTime p q (n : ℕ∞) = (1 - p) ^ n / ((1 - q) + q * (1 - p) ^ n) := by
  let u₀ := stationaryNormalizer p q (n : ℕ∞)
  let α := p * q + 1 - p
  have hα₀ : 0 ≤ α := by dsimp [α]; nlinarith
  have hα₁ : α < 1 := by dsimp [α]; nlinarith
  have htail' :
      HasSum
        (fun k : ℕ ↦
          thresholdProb p q (n : ℕ∞) (k + n) *
            (if thresholdPolicy (n : ℕ∞) (k + n) then (1 : ℝ) else 0))
        (((1 - p) ^ n * u₀) * (1 - α)⁻¹) := by
    refine ((hasSum_geometric_of_lt_one hα₀ hα₁).mul_left ((1 - p) ^ n * u₀)).congr_fun fun k ↦ ?_
    simp [thresholdProb_coe_add, u₀, α]
  have hhead :
      ∑ i ∈ Finset.range n,
          thresholdProb p q (n : ℕ∞) i * (if thresholdPolicy (n : ℕ∞) i then (1 : ℝ) else 0) =
        0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; simp [Nat.not_le.mpr hi]
  have hfull :
      HasSum
        (fun i : ℕ ↦
          thresholdProb p q (n : ℕ∞) i * (if thresholdPolicy (n : ℕ∞) i then (1 : ℝ) else 0))
        (((1 - p) ^ n * u₀) * (1 - α)⁻¹) := by
    rw [← hasSum_nat_add_iff' n, hhead, sub_zero]; exact htail'
  rw [avgActiveTime_def, hfull.tsum_eq]
  dsimp only [u₀, α]
  rw [stationaryNormalizer_coe, show 1 - (p * q + 1 - p) = p * (1 - q) by ring]
  have hden : 1 - q + q * (1 - p) ^ n ≠ 0 := by
    have hpow : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
    nlinarith
  field_simp [hp₀.ne', show 1 - q ≠ 0 by linarith, hden]

/-- Strict positivity of `avgActiveTime p q (n : ℕ∞)` for every finite threshold `n : ℕ`. -/
lemma avgActiveTime_pos {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ) : 0 < avgActiveTime p q (n : ℕ∞) := by
  rw [avgActiveTime_coe_eq hp₀ hp₁ hq₀ hq₁ n]
  have hpow : 0 < (1 - p) ^ n := pow_pos (by linarith) n
  exact div_pos hpow (by nlinarith)

/-- Nonnegativity of `avgActiveTime p q n` for every `n : ℕ∞`. -/
lemma avgActiveTime_nonneg {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ∞) : 0 ≤ avgActiveTime p q n := by
  cases n with
  | top => simp
  | coe n => exact (avgActiveTime_pos hp₀ hp₁ hq₀ hq₁ n).le

/-- Upper bound `avgActiveTime p q n ≤ 1` for every `n : ℕ∞`. -/
lemma avgActiveTime_le_one {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ∞) : avgActiveTime p q n ≤ 1 := by
  cases n with
  | top => simp
  | coe n =>
    rw [avgActiveTime_coe_eq hp₀ hp₁ hq₀ hq₁ n]
    have hpow0 : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
    have hpow1 : (1 - p) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [div_le_one (by nlinarith)]
    nlinarith

/-- Strict monotonicity (decreasing) of `n ↦ avgActiveTime p q (n : ℕ∞)` on `ℕ`. -/
theorem avgActiveTime_coe_strictAnti {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) : StrictAnti (fun n : ℕ ↦ avgActiveTime p q (n : ℕ∞)) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [avgActiveTime_coe_eq hp₀ hp₁ hq₀ hq₁ (n + 1), avgActiveTime_coe_eq hp₀ hp₁ hq₀ hq₁ n,
    ← sub_pos]
  have hpow : 0 < (1 - p) ^ n := pow_pos (by linarith) n
  have hpow1 : 0 < (1 - p) ^ (n + 1) := pow_pos (by linarith) (n + 1)
  have hden0 : 0 < (1 - q) + q * (1 - p) ^ n := by nlinarith
  have hden1 : 0 < (1 - q) + q * (1 - p) ^ (n + 1) := by nlinarith
  have hdiff :
      (1 - p) ^ n / ((1 - q) + q * (1 - p) ^ n) -
          (1 - p) ^ (n + 1) / ((1 - q) + q * (1 - p) ^ (n + 1)) =
        (1 - q) * p * (1 - p) ^ n /
          (((1 - q) + q * (1 - p) ^ (n + 1)) * ((1 - q) + q * (1 - p) ^ n)) := by
    rw [pow_succ']; field_simp [hden0.ne', hden1.ne']; ring
  rw [hdiff]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hq₁) hp₀) hpow) (mul_pos hden1 hden0)

/-- Limit `avgActiveTime p q (n : ℕ∞) → 0` as `n → ∞`. -/
theorem tendsto_avgActiveTime_coe {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) :
    Tendsto (fun n : ℕ ↦ avgActiveTime p q (n : ℕ∞)) atTop (𝓝 0) := by
  have hlim_pow : Tendsto (fun n : ℕ ↦ (1 - p) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hden_lim : Tendsto (fun n : ℕ ↦ (1 - q) + q * (1 - p) ^ n) atTop (𝓝 (1 - q)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hlim_pow)
  have hdiv :
      Tendsto (fun n : ℕ ↦ (1 - p) ^ n / ((1 - q) + q * (1 - p) ^ n)) atTop (𝓝 (0 / (1 - q))) :=
    hlim_pow.div hden_lim (by linarith)
  rw [zero_div] at hdiv
  exact hdiv.congr fun n ↦ (avgActiveTime_coe_eq hp₀ hp₁ hq₀ hq₁ n).symm

/-- Closed-form expression for steady-state average EAoII under a finite threshold `n : ℕ`. -/
noncomputable def avgEAoIIClosedForm (p q r : ℝ) (n : ℕ) : ℝ :=
  let y := (1 - 2 * r) * (1 - p)
  let z := (1 - r) * (1 - p)
  let w := (1 - p + p * q) * (1 - r)
  let x := (1 - p + p * q) * (1 - 2 * r)
  ((1 - q) * p / (1 - q + q * (1 - p) ^ n)) *
    (r * (1 - p) / (p * (1 - y) * (1 - z)) +
      q * (1 - p) ^ n / (2 * p * r * (1 - q)) -
      p * q * (1 - p) ^ n * (1 - r) ^ (n + 2) / (r * (1 - z) * (1 - w)) +
      p * q * (1 - p) ^ n * (1 - 2 * r) ^ (n + 2) / (2 * r * (1 - y) * (1 - x)))

/-- Definitional formula for `avgEAoIIClosedForm`. -/
lemma avgEAoIIClosedForm_def (p q r : ℝ) (n : ℕ) :
    avgEAoIIClosedForm p q r n =
      let y := (1 - 2 * r) * (1 - p)
      let z := (1 - r) * (1 - p)
      let w := (1 - p + p * q) * (1 - r)
      let x := (1 - p + p * q) * (1 - 2 * r)
      ((1 - q) * p / (1 - q + q * (1 - p) ^ n)) *
        (r * (1 - p) / (p * (1 - y) * (1 - z)) +
          q * (1 - p) ^ n / (2 * p * r * (1 - q)) -
          p * q * (1 - p) ^ n * (1 - r) ^ (n + 2) / (r * (1 - z) * (1 - w)) +
          p * q * (1 - p) ^ n * (1 - 2 * r) ^ (n + 2) / (2 * r * (1 - y) * (1 - x))) := by rfl

private lemma one_sub_mul_ne_zero {a b : ℝ} (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b)
    (hb₁ : b < 1) : 1 - a * b ≠ 0 := by
  have hab : a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha₁ hb₀
  exact sub_ne_zero.mpr (by linarith)

private lemma eaoii_linear_comb {r : ℝ} (hr : r ≠ 0) (u : ℕ → ℝ) (i : ℕ) :
    u i * 1 ^ i * (1 / (2 * r)) + u i * (1 - 2 * r) ^ i * ((1 - 2 * r) / (2 * r)) -
      u i * (1 - r) ^ i * ((1 - r) / r) = u i * eaoii r i := by
  rw [eaoii_def, pow_succ', pow_succ']; field_simp [hr]; ring

private lemma hasSum_thresholdProb_mul_pow_coe {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    HasSum (fun i : ℕ ↦ thresholdProb p q (n : ℕ∞) i * a ^ i)
      (stationaryNormalizer p q (n : ℕ∞) *
        ((1 - ((1 - p) * a) ^ n) / (1 - (1 - p) * a) +
          (1 - p) ^ n * a ^ n / (1 - (p * q + 1 - p) * a))) := by
  let u₀ := stationaryNormalizer p q (n : ℕ∞)
  let β := (1 - p) * a
  let α := p * q + 1 - p
  let γ := α * a
  have hβ₀ : 0 ≤ β := mul_nonneg (by linarith) ha₀
  have hβ₁ : β < 1 := by
    have : (1 - p) * a ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left ha₁ (by linarith)
    dsimp [β]; linarith
  have hα₀ : 0 < α := by dsimp [α]; nlinarith
  have hα₁ : α < 1 := by dsimp [α]; nlinarith
  have hγ₀ : 0 ≤ γ := mul_nonneg hα₀.le ha₀
  have hγ₁ : γ < 1 := by
    have : α * a ≤ α * 1 := mul_le_mul_of_nonneg_left ha₁ hα₀.le
    dsimp [γ]; linarith
  have htail' :
      HasSum (fun k : ℕ ↦ thresholdProb p q (n : ℕ∞) (k + n) * a ^ (k + n))
        ((u₀ * ((1 - p) ^ n * a ^ n)) * (1 - γ)⁻¹) := by
    refine ((hasSum_geometric_of_lt_one hγ₀ hγ₁).mul_left
      (u₀ * ((1 - p) ^ n * a ^ n))).congr_fun fun k ↦ ?_
    rw [thresholdProb_coe_add, pow_add]; dsimp [u₀, α, γ]; rw [mul_pow]; ring
  have hhead :
      ∑ i ∈ Finset.range n, thresholdProb p q (n : ℕ∞) i * a ^ i =
        u₀ * ((1 - β ^ n) / (1 - β)) := by
    have hterm : ∀ i ∈ Finset.range n,
        thresholdProb p q (n : ℕ∞) i * a ^ i = u₀ * β ^ i := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      rw [thresholdProb_coe_le p q hi.le, ← stationaryNormalizer_coe]
      dsimp [u₀, β]; rw [mul_pow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_eq hβ₁.ne]
    congr 1
    field_simp [sub_ne_zero.mpr hβ₁.ne, sub_ne_zero.mpr hβ₁.ne']; ring
  rw [← hasSum_nat_add_iff' n, show u₀ * ((1 - β ^ n) / (1 - β) + (1 - p) ^ n * a ^ n / (1 - γ)) -
    ∑ i ∈ Finset.range n, thresholdProb p q (n : ℕ∞) i * a ^ i =
      (u₀ * ((1 - p) ^ n * a ^ n)) * (1 - γ)⁻¹ by rw [hhead]; ring]
  exact htail'

private lemma hasSum_thresholdProb_mul_pow_top {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {a : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    HasSum (fun i : ℕ ↦ thresholdProb p q ⊤ i * a ^ i) (p / (1 - (1 - p) * a)) := by
  have hβ₀ : 0 ≤ (1 - p) * a := mul_nonneg (by linarith) ha₀
  have hβ₁ : (1 - p) * a < 1 := by
    have : (1 - p) * a ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left ha₁ (by linarith)
    linarith
  have hfn : (fun i : ℕ ↦ thresholdProb p q ⊤ i * a ^ i) = fun i ↦ p * ((1 - p) * a) ^ i := by
    ext i; rw [thresholdProb_top, mul_pow]; ring
  rw [hfn, div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one hβ₀ hβ₁).mul_left p

/-- Closed-form steady-state average EAoII under a finite threshold `n : ℕ`. -/
theorem avgEAoII_coe_eq {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (n : ℕ) :
    avgEAoII p q r (n : ℕ∞) = avgEAoIIClosedForm p q r n := by
  have h1 := hasSum_thresholdProb_mul_pow_coe hp₀ hp₁ hq₀ hq₁ n (a := 1) zero_le_one le_rfl
  have h2 := hasSum_thresholdProb_mul_pow_coe hp₀ hp₁ hq₀ hq₁ n (a := 1 - 2 * r)
    (by linarith) (by linarith)
  have h3 := hasSum_thresholdProb_mul_pow_coe hp₀ hp₁ hq₀ hq₁ n (a := 1 - r)
    (by linarith) (by linarith)
  have hcomb := ((h1.mul_right (1 / (2 * r))).add
    (h2.mul_right ((1 - 2 * r) / (2 * r)))).sub (h3.mul_right ((1 - r) / r))
  rw [funext (eaoii_linear_comb hr₀.ne' (thresholdProb p q (n : ℕ∞)))] at hcomb
  rw [avgEAoII_def, hcomb.tsum_eq, avgEAoIIClosedForm_def]
  dsimp only
  rw [stationaryNormalizer_coe]
  set y := (1 - 2 * r) * (1 - p)
  set z := (1 - r) * (1 - p)
  set w := (1 - p + p * q) * (1 - r)
  set x := (1 - p + p * q) * (1 - 2 * r)
  have hy_ne : 1 - y ≠ 0 := one_sub_mul_ne_zero (by linarith) (by linarith) (by linarith)
  have hz_ne : 1 - z ≠ 0 := one_sub_mul_ne_zero (by linarith) (by linarith) (by linarith)
  have hw_ne : 1 - w ≠ 0 := one_sub_mul_ne_zero (by nlinarith) (by linarith) (by linarith)
  have hx_ne : 1 - x ≠ 0 := one_sub_mul_ne_zero (by nlinarith) (by linarith) (by linarith)
  have hden_q : 1 - q + q * (1 - p) ^ n ≠ 0 := by
    have hpow : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
    nlinarith
  rw [show 1 - (1 - p) * (1 - 2 * r) = 1 - y by dsimp [y]; ring,
    show 1 - (1 - p) * (1 - r) = 1 - z by dsimp [z]; ring,
    show 1 - (p * q + 1 - p) * (1 - r) = 1 - w by dsimp [w]; ring,
    show 1 - (p * q + 1 - p) * (1 - 2 * r) = 1 - x by dsimp [x]; ring,
    show 1 - (1 - p) * 1 = p by ring,
    show 1 - (p * q + 1 - p) * 1 = p * (1 - q) by ring,
    mul_pow, mul_pow, mul_pow]
  rw [one_pow, mul_one]
  rw [show n + 2 = n + 1 + 1 by omega, pow_succ', pow_succ', pow_succ', pow_succ']
  field_simp [hp₀.ne', hr₀.ne', show 1 - q ≠ 0 by linarith, hden_q, hy_ne, hz_ne, hw_ne, hx_ne]
  ring

/-- Closed-form steady-state average EAoII under the never-jamming threshold `⊤`. -/
theorem avgEAoII_top_eq {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    avgEAoII p q r ⊤ =
      r * (1 - p) / ((1 - (1 - 2 * r) * (1 - p)) * (1 - (1 - r) * (1 - p))) := by
  have h1 := hasSum_thresholdProb_mul_pow_top hp₀ hp₁ (q := q) (a := 1) zero_le_one le_rfl
  have h2 := hasSum_thresholdProb_mul_pow_top hp₀ hp₁ (q := q) (a := 1 - 2 * r)
    (by linarith) (by linarith)
  have h3 := hasSum_thresholdProb_mul_pow_top hp₀ hp₁ (q := q) (a := 1 - r)
    (by linarith) (by linarith)
  have hcomb := ((h1.mul_right (1 / (2 * r))).add
    (h2.mul_right ((1 - 2 * r) / (2 * r)))).sub (h3.mul_right ((1 - r) / r))
  rw [funext (eaoii_linear_comb hr₀.ne' (thresholdProb p q ⊤))] at hcomb
  rw [avgEAoII_def, hcomb.tsum_eq]
  set y := (1 - 2 * r) * (1 - p)
  set z := (1 - r) * (1 - p)
  have hy_ne : 1 - y ≠ 0 := one_sub_mul_ne_zero (by linarith) (by linarith) (by linarith)
  have hz_ne : 1 - z ≠ 0 := one_sub_mul_ne_zero (by linarith) (by linarith) (by linarith)
  rw [show 1 - (1 - p) * 1 = p by ring,
    show 1 - (1 - p) * (1 - 2 * r) = 1 - y by dsimp [y]; ring,
    show 1 - (1 - p) * (1 - r) = 1 - z by dsimp [z]; ring]
  field_simp [hp₀.ne', hr₀.ne', hy_ne, hz_ne]
  ring

/-- Limit `avgEAoII p q r (n : ℕ∞) → avgEAoII p q r ⊤` as `n → ∞`. -/
theorem tendsto_avgEAoII_coe {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    Tendsto (fun n : ℕ ↦ avgEAoII p q r (n : ℕ∞)) atTop (𝓝 (avgEAoII p q r ⊤)) := by
  let y := (1 - 2 * r) * (1 - p)
  let z := (1 - r) * (1 - p)
  let w := (1 - p + p * q) * (1 - r)
  let x := (1 - p + p * q) * (1 - 2 * r)
  have hlim_p : Tendsto (fun n : ℕ ↦ (1 - p) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hlim_r : Tendsto (fun n : ℕ ↦ (1 - r) ^ (n + 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (tendsto_add_atTop_nat 2)
  have hlim_2r : Tendsto (fun n : ℕ ↦ (1 - 2 * r) ^ (n + 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (tendsto_add_atTop_nat 2)
  have hfront :
      Tendsto (fun n : ℕ ↦ (1 - q) * p / (1 - q + q * (1 - p) ^ n)) atTop (𝓝 p) := by
    have hden : Tendsto (fun n : ℕ ↦ 1 - q + q * (1 - p) ^ n) atTop (𝓝 (1 - q)) := by
      simpa only [mul_zero, add_zero] using
        tendsto_const_nhds.add (tendsto_const_nhds.mul hlim_p)
    have hdiv :
        Tendsto (fun n : ℕ ↦ (1 - q) * p / (1 - q + q * (1 - p) ^ n)) atTop
          (𝓝 ((1 - q) * p / (1 - q))) :=
      tendsto_const_nhds.div hden (by linarith)
    simpa only [show (1 - q) * p / (1 - q) = p by field_simp [show 1 - q ≠ 0 by linarith]] using
      hdiv
  have ht2 : Tendsto (fun n : ℕ ↦ q * (1 - p) ^ n / (2 * p * r * (1 - q))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      (tendsto_const_nhds.mul hlim_p).div_const (2 * p * r * (1 - q))
  have ht3 : Tendsto (fun n : ℕ ↦
      p * q * (1 - p) ^ n * (1 - r) ^ (n + 2) / (r * (1 - z) * (1 - w))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      (((tendsto_const_nhds.mul hlim_p).mul hlim_r).div_const (r * (1 - z) * (1 - w)))
  have ht4 : Tendsto (fun n : ℕ ↦
      p * q * (1 - p) ^ n * (1 - 2 * r) ^ (n + 2) / (2 * r * (1 - y) * (1 - x))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      (((tendsto_const_nhds.mul hlim_p).mul hlim_2r).div_const (2 * r * (1 - y) * (1 - x)))
  have hc1 :
      Tendsto (fun _ : ℕ ↦ r * (1 - p) / (p * (1 - y) * (1 - z))) atTop
        (𝓝 (r * (1 - p) / (p * (1 - y) * (1 - z)))) :=
    tendsto_const_nhds
  have hprod := hfront.mul (by
    simpa only [add_zero, sub_zero] using ((hc1.add ht2).sub ht3).add ht4)
  rw [avgEAoII_top_eq hp₀ hp₁ hr₀ hr₁]
  have hy_ne : 1 - y ≠ 0 := one_sub_mul_ne_zero (by linarith) (by linarith) (by linarith)
  have hz_ne : 1 - z ≠ 0 := one_sub_mul_ne_zero (by linarith) (by linarith) (by linarith)
  rw [show p * (r * (1 - p) / (p * (1 - y) * (1 - z))) = r * (1 - p) / ((1 - y) * (1 - z)) by
    field_simp [hp₀.ne', hy_ne, hz_ne]] at hprod
  refine hprod.congr fun n ↦ ?_
  rw [avgEAoII_coe_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ n, avgEAoIIClosedForm_def]

end ClosedForms

end Papers.arxiv_2409_16794

end
