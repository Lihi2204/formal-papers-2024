module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Anton Yezhov, Kateryna
   Kuznetsova, Oleksandr Domin, "Probabilistic Analysis and Empirical Validation of Patricia
   Tries in Ethereum State Management", arXiv:2408.14217, https://arxiv.org/abs/2408.14217.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14217.PathLengthProb

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Path Lengths and Logarithmic Asymptotic Scaling (Sections 6.2 and 6.3)

This module formalizes Sections 6.2 and 6.3 of Kuznetsov, Yezhov, Kuznetsova, and Domin
(`arXiv:2408.14217`), proved unconditionally under standard Lean axioms.

## Main definitions

- `geomSurvivalSum`: geometric-survival series `∑' k, (1 - (1 - c * 16^{-k})^M)` unifying the
  paper's model (`c = 15/16`) and the exact i.i.d. model (`c = 1`).
- `mptExpectedAvgPathLength`: exact expected average path length of the canonical compressed
  Ethereum MPT (`buildKeyTrie`) over `N` i.i.d. uniform `L`-nibble keys.

## Main results

- `disproof_sec63_finite_asymptotic_tendsto_zero`, `disproof_sec63_finite_asymptotic`,
  `disproof_sec63_bounded_asymptotic`: refutation of the literal Section 6.3 claim
  `lim_{N → ∞} E[PL] / log_16(N) = 1` for the fixed-length finite sum `paperFiniteExpectedPL`
  (Sections 6.1 and 6.3) and for any bounded-key-length (`PL ≤ 41`) path length, where the ratio
  converges to `0`.
- `geomSurvivalSum_le`, `geomSurvivalSum_ge`: sharp additive `O(1)` bounds around `log_16(M)`.
- `paperInfiniteExpectedPL_eq_geomSurvivalSum`, `paperInfiniteExpectedPL_strictMono`,
  `tendsto_paperInfiniteExpectedPL_div_log16`: sharp repair of Section 6.3 for the unbounded-key
  series `paperInfiniteExpectedPL`, proving `lim_{N → ∞} E_∞[PL] / log_16(N) = 1`.
- `tendsto_exactExpectedLcpPlusOne_div_log16`, `tendsto_exactExpectedLcpPlusTwo_div_log16`:
  logarithmic scaling `lim_{N → ∞} E[LCP_N + 1] / log_16(N) = 1` and
  `lim_{N → ∞} E[LCP_N + 2] / log_16(N) = 1` in the exact i.i.d. model.
- `tendsto_mpt_expected_avg_pathLength_div_log16`: end-to-end logarithmic scaling
  `lim_{N → ∞} E[avg PL(buildKeyTrie)] / log_16(N) = 1` for the actual compressed Ethereum
  Patricia trie under collision-avoiding key length `L(N) = 3 * Nat.log 16 N + 4`.
- `sec62_n100_summation_offset`: quantitative verification of the `k = 1` term
  `paperPMF 100 1 ∈ (0.002385, 0.002387)` explaining the Section 6.2 numerical
  offset relative to `paperFiniteExpectedPL 100`.
-/

public section

namespace Papers.arxiv_2408_14217

open Filter Topology

/-! ### Part A: Disproof of Literal Section 6.3 Asymptotics for Fixed-Length Sums -/

/-- For every fixed `k : ℕ`, `paperPMF N k → 0` as `N → ∞`. -/
theorem tendsto_paperPMF_zero_atTop_N (k : ℕ) :
    Tendsto (fun N : ℕ ↦ paperPMF N k) atTop (𝓝 0) := by
  have hterm : ∀ j : ℕ,
      Tendsto (fun N : ℕ ↦ (1 - (1 / 16 : ℝ) ^ j * (15 / 16)) ^ N) atTop (𝓝 0) := by
    intro j
    refine tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_
    · have hle : (1 / 16 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    · have hpos : (0 : ℝ) < (1 / 16 : ℝ) ^ j * (15 / 16) := by positivity
      linarith
  have hsub := (hterm k).sub (hterm (k - 1))
  rw [sub_self] at hsub
  exact hsub

/-- The finite-sum expectation `paperFiniteExpectedPL N` (Section 6.1) converges to `0` as
`N → ∞`. -/
theorem tendsto_paperFiniteExpectedPL_zero :
    Tendsto paperFiniteExpectedPL atTop (𝓝 0) := by
  classical
  have hsum : ∀ s : Finset ℕ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ s, (k : ℝ) * paperPMF N k) atTop (𝓝 0) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a t ha ih
      have hterm : Tendsto (fun N : ℕ ↦ (a : ℝ) * paperPMF N a) atTop (𝓝 0) := by
        simpa using (tendsto_paperPMF_zero_atTop_N a).const_mul (a : ℝ)
      have hadd := hterm.add ih
      rw [add_zero] at hadd
      refine hadd.congr fun N ↦ ?_
      rw [Finset.sum_insert ha]
  exact hsum (Finset.Icc 2 41)

/-- `log_16(N) → +∞` as `N → ∞`. -/
theorem tendsto_logb16_atTop :
    Tendsto (fun N : ℕ ↦ Real.logb 16 (N : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpos : (0 : ℝ) < (Real.log 16)⁻¹ := inv_pos.mpr (Real.log_pos (by norm_num))
  have hmul : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) * (Real.log 16)⁻¹) atTop atTop :=
    hlog.atTop_mul_const hpos
  refine hmul.congr fun N ↦ ?_
  rw [Real.logb, div_eq_mul_inv]

/-- Disproof of the literal Section 6.3 limit for the finite-sum expectation of
Section 6.1: `paperFiniteExpectedPL N / log_16(N) → 0`. -/
theorem disproof_sec63_finite_asymptotic_tendsto_zero :
    Tendsto (fun N : ℕ ↦ paperFiniteExpectedPL N / Real.logb 16 (N : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ ↦ (Real.logb 16 (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_logb16_atTop
  have hmul : Tendsto (fun N : ℕ ↦ paperFiniteExpectedPL N * (Real.logb 16 (N : ℝ))⁻¹) atTop
      (𝓝 (0 * 0)) :=
    tendsto_paperFiniteExpectedPL_zero.mul hinv
  simpa [div_eq_mul_inv] using hmul

/-- Direct negation of Section 6.3 for `paperFiniteExpectedPL`: the ratio does
not converge to `1`. -/
theorem disproof_sec63_finite_asymptotic :
    ¬ Tendsto (fun N : ℕ ↦ paperFiniteExpectedPL N / Real.logb 16 (N : ℝ)) atTop (𝓝 1) := by
  intro h1
  have h01 : (0 : ℝ) = 1 :=
    tendsto_nhds_unique disproof_sec63_finite_asymptotic_tendsto_zero h1
  norm_num at h01

/-- General bounded-key-length obstruction: for ANY sequence `E : ℕ → ℝ` bounded in `[0, 41]`
(such as the expected path length of any 40-nibble Ethereum MPT), `E N / log_16(N) → 0 ≠ 1`. -/
theorem disproof_sec63_bounded_asymptotic {E : ℕ → ℝ} (hE0 : ∀ N, 0 ≤ E N) (hE41 : ∀ N, E N ≤ 41) :
    Tendsto (fun N : ℕ ↦ E N / Real.logb 16 (N : ℝ)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun N : ℕ ↦ E N / Real.logb 16 (N : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun N : ℕ ↦ (41 : ℝ) / Real.logb 16 (N : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_logb16_atTop).const_mul (41 : ℝ)
    simpa [div_eq_mul_inv] using h
  have hzero : Tendsto (fun N : ℕ ↦ E N / Real.logb 16 (N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hinv
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hlogpos : 0 < Real.logb 16 (N : ℝ) :=
        Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < N))
      exact div_nonneg (hE0 N) (le_of_lt hlogpos)
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hlogpos : 0 < Real.logb 16 (N : ℝ) :=
        Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < N))
      exact div_le_div_of_nonneg_right (hE41 N) (le_of_lt hlogpos)
  refine ⟨hzero, fun h1 ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hzero h1
  norm_num at h01

/-! ### Part B: General Geometric-Survival Series Engine -/

/-- General geometric-survival series `∑_{k=0}^∞ (1 - (1 - c * 16^{-k})^M)` unifying the
unbounded-key expectation for both `paperPMF` (`c = 15/16`) and `exactLcpPlusOnePMF` (`c = 1`). -/
@[expose] noncomputable def geomSurvivalSum (c : ℝ) (M : ℕ) : ℝ :=
  ∑' k : ℕ, (1 - (1 - c * (1 / 16 : ℝ) ^ k) ^ M)

private theorem one_sub_pow_le_mul_real {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (1 - x) ^ n ≤ (n : ℝ) * x
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_pow_le_mul_real hx0 hx1 n
    have hpow0 : 0 ≤ (1 - x) ^ n := pow_nonneg (by linarith) n
    have hpow1 : (1 - x) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

private theorem nat_succ_le_two_pow : ∀ k : ℕ, (k + 1 : ℝ) ≤ (2 : ℝ) ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := nat_succ_le_two_pow k
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    push_cast at ih ⊢
    linarith

private theorem summable_geomSurvivalTerm {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (M : ℕ) :
    Summable (fun k : ℕ ↦ 1 - (1 - c * (1 / 16 : ℝ) ^ k) ^ M) := by
  have hdom : Summable (fun k : ℕ ↦ ((M : ℝ) * c) * (1 / 16 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hdom
  · have hle1 : c * (1 / 16 : ℝ) ^ k ≤ 1 := by
      have hp : (1 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hbase : 1 - c * (1 / 16 : ℝ) ^ k ≤ 1 := by
      have hp : 0 ≤ c * (1 / 16 : ℝ) ^ k := by positivity
      linarith
    have hbase0 : 0 ≤ 1 - c * (1 / 16 : ℝ) ^ k := by linarith
    have hpow1 : (1 - c * (1 / 16 : ℝ) ^ k) ^ M ≤ 1 := pow_le_one₀ hbase0 hbase
    linarith
  · have hx0 : 0 ≤ c * (1 / 16 : ℝ) ^ k := by positivity
    have hx1 : c * (1 / 16 : ℝ) ^ k ≤ 1 := by
      have hp : (1 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have h := one_sub_pow_le_mul_real hx0 hx1 M
    linarith

/-- Abel-summation / tail-sum expectation identity for geometric-survival distributions. -/
theorem hasSum_mul_diff_eq_geomSurvivalSum {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (M : ℕ) :
    HasSum
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
        ((1 - c * (1 / 16 : ℝ) ^ (k + 1)) ^ M - (1 - c * (1 / 16 : ℝ) ^ k) ^ M))
      (geomSurvivalSum c M) := by
  let a (k : ℕ) : ℝ := (1 - c * (1 / 16 : ℝ) ^ k) ^ M
  have hnonneg : ∀ k : ℕ, 0 ≤ ((k + 1 : ℕ) : ℝ) * (a (k + 1) - a k) := by
    intro k
    have hp : (1 / 16 : ℝ) ^ (k + 1) ≤ (1 / 16 : ℝ) ^ k := by
      rw [pow_succ]
      have h0 : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ k := by positivity
      nlinarith
    have hle : 1 - c * (1 / 16 : ℝ) ^ k ≤ 1 - c * (1 / 16 : ℝ) ^ (k + 1) := by nlinarith
    have h0 : 0 ≤ 1 - c * (1 / 16 : ℝ) ^ k := by
      have hp1 : (1 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hpow : a k ≤ a (k + 1) := pow_le_pow_left₀ h0 hle M
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpart : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * (a (k + 1) - a k) =
        (∑ k ∈ Finset.range n, (1 - a k)) - (n : ℝ) * (1 - a n) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      push_cast
      ring
  simp_rw [hpart]
  have h1 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (1 - a k)) atTop
      (𝓝 (geomSurvivalSum c M)) :=
    (summable_geomSurvivalTerm hc0 hc1 M).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - a n)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ ((M : ℝ) * c) * (1 / 8 : ℝ) ^ n) atTop (𝓝 0) := by
      have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num)
        (by norm_num)
      simpa using hg.const_mul ((M : ℝ) * c)
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hdom
    · have hbase0 : 0 ≤ 1 - c * (1 / 16 : ℝ) ^ n := by
        have hp1 : (1 / 16 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have hbase1 : 1 - c * (1 / 16 : ℝ) ^ n ≤ 1 := by
        have hx0 : 0 ≤ c * (1 / 16 : ℝ) ^ n := by positivity
        linarith
      have ha1 : a n ≤ 1 := pow_le_one₀ hbase0 hbase1
      exact mul_nonneg (Nat.cast_nonneg n) (by linarith)
    · have hx0 : 0 ≤ c * (1 / 16 : ℝ) ^ n := by positivity
      have hx1 : c * (1 / 16 : ℝ) ^ n ≤ 1 := by
        have hp1 : (1 / 16 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have hb : 1 - a n ≤ (M : ℝ) * (c * (1 / 16 : ℝ) ^ n) :=
        one_sub_pow_le_mul_real hx0 hx1 M
      have h2pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        have h := nat_succ_le_two_pow n
        linarith
      have hpow_eq : (2 : ℝ) ^ n * (1 / 16 : ℝ) ^ n = (1 / 8 : ℝ) ^ n := by
        rw [← mul_pow]
        norm_num
      calc (n : ℝ) * (1 - a n)
          ≤ (n : ℝ) * ((M : ℝ) * (c * (1 / 16 : ℝ) ^ n)) :=
            mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)
        _ = ((M : ℝ) * c) * ((n : ℝ) * (1 / 16 : ℝ) ^ n) := by ring
        _ ≤ ((M : ℝ) * c) * ((2 : ℝ) ^ n * (1 / 16 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2pow (by positivity)) (by positivity)
        _ = ((M : ℝ) * c) * (1 / 8 : ℝ) ^ n := by rw [hpow_eq]
  simpa using h1.sub h2

/-- Upper bound `geomSurvivalSum c M ≤ log_16(M) + 31 / 15` for all `0 ≤ c ≤ 1` and `1 ≤ M`. -/
theorem geomSurvivalSum_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    geomSurvivalSum c M ≤ Real.logb 16 (M : ℝ) + 31 / 15 := by
  let m : ℕ := Nat.log 16 M
  let t (k : ℕ) : ℝ := 1 - (1 - c * (1 / 16 : ℝ) ^ k) ^ M
  have hsum : Summable t := summable_geomSurvivalTerm hc0 hc1 M
  have hsplit : geomSurvivalSum c M =
      (∑ k ∈ Finset.range (m + 1), t k) + ∑' j : ℕ, t (j + (m + 1)) :=
    (hsum.sum_add_tsum_nat_add (m + 1)).symm
  have hhead : ∑ k ∈ Finset.range (m + 1), t k ≤ (m : ℝ) + 1 := by
    have hle1 : ∀ k ∈ Finset.range (m + 1), t k ≤ 1 := by
      intro k _
      have hbase0 : 0 ≤ 1 - c * (1 / 16 : ℝ) ^ k := by
        have hp1 : (1 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have hpow0 : 0 ≤ (1 - c * (1 / 16 : ℝ) ^ k) ^ M := pow_nonneg hbase0 M
      simp only [t]
      linarith
    calc ∑ k ∈ Finset.range (m + 1), t k
        ≤ ∑ _k ∈ Finset.range (m + 1), (1 : ℝ) := Finset.sum_le_sum hle1
      _ = (m : ℝ) + 1 := by simp
  have hM_lt : (M : ℝ) < (16 : ℝ) ^ (m + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 16) M
  have htail_le : ∀ j : ℕ, t (j + (m + 1)) ≤ (1 / 16 : ℝ) ^ j := by
    intro j
    have hx0 : 0 ≤ c * (1 / 16 : ℝ) ^ (j + (m + 1)) := by positivity
    have hx1 : c * (1 / 16 : ℝ) ^ (j + (m + 1)) ≤ 1 := by
      have hp1 : (1 / 16 : ℝ) ^ (j + (m + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hb := one_sub_pow_le_mul_real hx0 hx1 M
    have hpow_split : (1 / 16 : ℝ) ^ (j + (m + 1)) =
        (1 / 16 : ℝ) ^ j * (1 / 16 : ℝ) ^ (m + 1) := pow_add _ j (m + 1)
    have hcancel : (16 : ℝ) ^ (m + 1) * (1 / 16 : ℝ) ^ (m + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    calc t (j + (m + 1))
        ≤ (M : ℝ) * (c * (1 / 16 : ℝ) ^ (j + (m + 1))) := hb
      _ ≤ (16 : ℝ) ^ (m + 1) * (1 * (1 / 16 : ℝ) ^ (j + (m + 1))) := by
          have hMc : (M : ℝ) * c ≤ (16 : ℝ) ^ (m + 1) * 1 := by
            have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
            nlinarith
          have hp0 : 0 ≤ (1 / 16 : ℝ) ^ (j + (m + 1)) := by positivity
          calc (M : ℝ) * (c * (1 / 16 : ℝ) ^ (j + (m + 1)))
              = ((M : ℝ) * c) * (1 / 16 : ℝ) ^ (j + (m + 1)) := by ring
            _ ≤ ((16 : ℝ) ^ (m + 1) * 1) * (1 / 16 : ℝ) ^ (j + (m + 1)) :=
                mul_le_mul_of_nonneg_right hMc hp0
            _ = (16 : ℝ) ^ (m + 1) * (1 * (1 / 16 : ℝ) ^ (j + (m + 1))) := by ring
      _ = ((16 : ℝ) ^ (m + 1) * (1 / 16 : ℝ) ^ (m + 1)) * (1 / 16 : ℝ) ^ j := by
          rw [one_mul, hpow_split]; ring
      _ = (1 / 16 : ℝ) ^ j := by rw [hcancel, one_mul]
  have htail : ∑' j : ℕ, t (j + (m + 1)) ≤ 16 / 15 := by
    have hgeom_sum : Summable (fun j : ℕ ↦ (1 / 16 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have htsum_le := (hsum.comp_injective (add_left_injective (m + 1))).tsum_le_tsum htail_le
      hgeom_sum
    have hval : ∑' j : ℕ, (1 / 16 : ℝ) ^ j = 16 / 15 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hm_le : (m : ℝ) ≤ Real.logb 16 (M : ℝ) := by
    have h16m : (16 : ℝ) ^ m ≤ (M : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 16 (by omega : M ≠ 0)
    have hlog16_pos : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
    have hlog_le : Real.log ((16 : ℝ) ^ m) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by positivity) h16m
    rw [Real.log_pow] at hlog_le
    rw [Real.logb, le_div_iff₀ hlog16_pos]
    exact hlog_le
  linarith

/-- Lower bound `log_16(M) - 1 - 1 / (15 * c) ≤ geomSurvivalSum c M` for all `0 < c ≤ 1` and
`1 ≤ M`. -/
theorem geomSurvivalSum_ge {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    Real.logb 16 (M : ℝ) - 1 - 1 / (15 * c) ≤ geomSurvivalSum c M := by
  let m : ℕ := Nat.log 16 M
  let t (k : ℕ) : ℝ := 1 - (1 - c * (1 / 16 : ℝ) ^ k) ^ M
  have hsum : Summable t := summable_geomSurvivalTerm (le_of_lt hc0) hc1 M
  have ht_nonneg : ∀ k : ℕ, 0 ≤ t k := by
    intro k
    have hx0 : 0 ≤ c * (1 / 16 : ℝ) ^ k := by positivity
    have hx1 : c * (1 / 16 : ℝ) ^ k ≤ 1 := by
      have hp1 : (1 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hpow1 : (1 - c * (1 / 16 : ℝ) ^ k) ^ M ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    simp only [t]
    linarith
  have hge_part : ∑ k ∈ Finset.range m, t k ≤ geomSurvivalSum c M :=
    hsum.sum_le_tsum (Finset.range m) (fun k _ ↦ ht_nonneg k)
  have h16m : (16 : ℝ) ^ m ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 16 (by omega : M ≠ 0)
  have hrem_term : ∀ k ∈ Finset.range m,
      (1 - c * (1 / 16 : ℝ) ^ k) ^ M ≤ c⁻¹ * (1 / 16 : ℝ) ^ (m - k) := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    have hbase0 : 0 ≤ 1 - c * (1 / 16 : ℝ) ^ k := by
      have hp1 : (1 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have h1 : 1 - c * (1 / 16 : ℝ) ^ k ≤ Real.exp (-(c * (1 / 16 : ℝ) ^ k)) := by
      have hexp := Real.add_one_le_exp (-(c * (1 / 16 : ℝ) ^ k))
      linarith
    have hpow_exp : (1 - c * (1 / 16 : ℝ) ^ k) ^ M ≤
        Real.exp (-((M : ℝ) * (c * (1 / 16 : ℝ) ^ k))) := by
      calc (1 - c * (1 / 16 : ℝ) ^ k) ^ M
          ≤ (Real.exp (-(c * (1 / 16 : ℝ) ^ k))) ^ M := pow_le_pow_left₀ hbase0 h1 M
        _ = Real.exp ((M : ℝ) * -(c * (1 / 16 : ℝ) ^ k)) := (Real.exp_nat_mul _ M).symm
        _ = Real.exp (-((M : ℝ) * (c * (1 / 16 : ℝ) ^ k))) := by congr 1; ring
    have h16mk : (16 : ℝ) ^ m * (1 / 16 : ℝ) ^ k = (16 : ℝ) ^ (m - k) := by
      have hsplit : (16 : ℝ) ^ m = (16 : ℝ) ^ (m - k) * (16 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hkm)]
      have hcancel : (16 : ℝ) ^ k * (1 / 16 : ℝ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      rw [hsplit, mul_assoc, hcancel, mul_one]
    have harg_le : c * (16 : ℝ) ^ (m - k) ≤ (M : ℝ) * (c * (1 / 16 : ℝ) ^ k) := by
      calc c * (16 : ℝ) ^ (m - k)
          = (16 : ℝ) ^ m * (c * (1 / 16 : ℝ) ^ k) := by
            rw [← h16mk]; ring
        _ ≤ (M : ℝ) * (c * (1 / 16 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_right h16m (by positivity)
    have hexp_inv : ∀ y : ℝ, 0 < y → Real.exp (-y) ≤ y⁻¹ := by
      intro y hy
      rw [Real.exp_neg]
      have hle : y ≤ Real.exp y := by
        have h := Real.add_one_le_exp y
        linarith
      exact (inv_le_inv₀ (Real.exp_pos y) hy).mpr hle
    have hy_pos : 0 < c * (16 : ℝ) ^ (m - k) := by positivity
    calc (1 - c * (1 / 16 : ℝ) ^ k) ^ M
        ≤ Real.exp (-((M : ℝ) * (c * (1 / 16 : ℝ) ^ k))) := hpow_exp
      _ ≤ Real.exp (-(c * (16 : ℝ) ^ (m - k))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ (c * (16 : ℝ) ^ (m - k))⁻¹ := hexp_inv _ hy_pos
      _ = c⁻¹ * (1 / 16 : ℝ) ^ (m - k) := by
          rw [mul_inv, one_div, inv_pow]
  have hrem_sum : ∑ k ∈ Finset.range m, (1 - c * (1 / 16 : ℝ) ^ k) ^ M ≤ 1 / (15 * c) := by
    have h1 : ∑ k ∈ Finset.range m, (1 - c * (1 / 16 : ℝ) ^ k) ^ M ≤
        ∑ k ∈ Finset.range m, c⁻¹ * (1 / 16 : ℝ) ^ (m - k) :=
      Finset.sum_le_sum hrem_term
    have h2 : ∑ k ∈ Finset.range m, (1 / 16 : ℝ) ^ (m - k) =
        (1 / 16 : ℝ) * ∑ j ∈ Finset.range m, (1 / 16 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ m - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_range] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        have hidx : m - k = (m - 1 - k) + 1 := by omega
        rw [hidx, pow_succ']
    have hgeom_part : ∑ j ∈ Finset.range m, (1 / 16 : ℝ) ^ j ≤ 16 / 15 := by
      have hg : Summable (fun j : ℕ ↦ (1 / 16 : ℝ) ^ j) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hle := hg.sum_le_tsum (Finset.range m) (fun _ _ ↦ by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
      linarith
    have h3 : ∑ k ∈ Finset.range m, c⁻¹ * (1 / 16 : ℝ) ^ (m - k) ≤ 1 / (15 * c) := by
      rw [← Finset.mul_sum, h2]
      have hbound : c⁻¹ * ((1 / 16 : ℝ) * ∑ j ∈ Finset.range m, (1 / 16 : ℝ) ^ j) ≤
          c⁻¹ * ((1 / 16 : ℝ) * (16 / 15)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgeom_part (by norm_num)) (by positivity)
      have hsimp : c⁻¹ * ((1 / 16 : ℝ) * (16 / 15)) = 1 / (15 * c) := by
        field_simp
      linarith
    exact le_trans h1 h3
  have hpart_eq : ∑ k ∈ Finset.range m, t k =
      (m : ℝ) - ∑ k ∈ Finset.range m, (1 - c * (1 / 16 : ℝ) ^ k) ^ M := by
    simp only [t, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  have hlog_lt : Real.logb 16 (M : ℝ) < (m : ℝ) + 1 := by
    have hM_lt : (M : ℝ) < (16 : ℝ) ^ (m + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 16) M
    have hlog16_pos : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hlt := Real.log_lt_log hM_pos hM_lt
    rw [Real.log_pow] at hlt
    rw [Real.logb, div_lt_iff₀ hlog16_pos]
    simpa [Nat.cast_add, Nat.cast_one] using hlt
  linarith

/-! ### Part C: Repaired Section 6.3 Asymptotic Theorems -/

/-- Exact tail-sum representation of `paperInfiniteExpectedPL`:
`∑_{k=1}^∞ k * paperPMF N k = geomSurvivalSum (15 / 16) N`. -/
theorem paperInfiniteExpectedPL_eq_geomSurvivalSum (N : ℕ) :
    paperInfiniteExpectedPL N = geomSurvivalSum (15 / 16) N := by
  have hhas := hasSum_mul_diff_eq_geomSurvivalSum (c := (15 / 16 : ℝ)) (by norm_num) (by norm_num) N
  have hcongr : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * paperPMF N (k + 1)) =
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
        ((1 - (15 / 16 : ℝ) * (1 / 16 : ℝ) ^ (k + 1)) ^ N -
         (1 - (15 / 16 : ℝ) * (1 / 16 : ℝ) ^ k) ^ N)) := by
    funext k
    rw [paperPMF_val, Nat.add_sub_cancel]
    ring
  rw [paperInfiniteExpectedPL_val, hcongr]
  exact hhas.tsum_eq

/-- Sharp `O(1)` additive bounds on `paperInfiniteExpectedPL N` around `log_16(N)` for `1 ≤ N`. -/
theorem paperInfiniteExpectedPL_bounds {N : ℕ} (hN : 1 ≤ N) :
    Real.logb 16 (N : ℝ) - 1 - 16 / 225 ≤ paperInfiniteExpectedPL N ∧
      paperInfiniteExpectedPL N ≤ Real.logb 16 (N : ℝ) + 31 / 15 := by
  rw [paperInfiniteExpectedPL_eq_geomSurvivalSum]
  refine ⟨?_, geomSurvivalSum_le (by norm_num) (by norm_num) hN⟩
  have hge := geomSurvivalSum_ge (c := (15 / 16 : ℝ)) (by norm_num) (by norm_num) hN
  have hconst : (1 : ℝ) / (15 * (15 / 16)) = 16 / 225 := by norm_num
  linarith

/-- Strict monotonicity of expected path length `paperInfiniteExpectedPL` in `N` (Section 5.3.3
item 1). -/
theorem paperInfiniteExpectedPL_strictMono :
    StrictMono paperInfiniteExpectedPL := by
  intro N₁ N₂ hlt
  rw [paperInfiniteExpectedPL_eq_geomSurvivalSum, paperInfiniteExpectedPL_eq_geomSurvivalSum]
  have hs1 := summable_geomSurvivalTerm (c := (15 / 16 : ℝ)) (by norm_num) (by norm_num) N₁
  have hs2 := summable_geomSurvivalTerm (c := (15 / 16 : ℝ)) (by norm_num) (by norm_num) N₂
  have hle : ∀ k : ℕ, 1 - (1 - (15 / 16 : ℝ) * (1 / 16 : ℝ) ^ k) ^ N₁ ≤
      1 - (1 - (15 / 16 : ℝ) * (1 / 16 : ℝ) ^ k) ^ N₂ := by
    intro k
    have h := paperCDF_strictMono_N k hlt
    dsimp only at h
    rw [paperCDF_val, paperCDF_val, mul_comm ((1 / 16 : ℝ) ^ k)] at h
    linarith
  have hlt0 : 1 - (1 - (15 / 16 : ℝ) * (1 / 16 : ℝ) ^ 0) ^ N₁ <
      1 - (1 - (15 / 16 : ℝ) * (1 / 16 : ℝ) ^ 0) ^ N₂ := by
    have h := paperCDF_strictMono_N 0 hlt
    dsimp only at h
    rw [paperCDF_val, paperCDF_val, mul_comm ((1 / 16 : ℝ) ^ 0)] at h
    linarith
  exact hs1.tsum_lt_tsum (i := 0) hle hlt0 hs2

/-- Sharp repair of Section 6.3 for the paper's model PMF (unbounded key length):
`lim_{N → ∞} paperInfiniteExpectedPL N / log_16(N) = 1`. -/
theorem tendsto_paperInfiniteExpectedPL_div_log16 :
    Tendsto (fun N : ℕ ↦ paperInfiniteExpectedPL N / Real.logb 16 (N : ℝ)) atTop (𝓝 1) := by
  have hlo : Tendsto (fun N : ℕ ↦ 1 - (1 + 16 / 225 : ℝ) / Real.logb 16 (N : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ (1 + 16 / 225 : ℝ) / Real.logb 16 (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_logb16_atTop).const_mul (1 + 16 / 225 : ℝ)
    simpa using tendsto_const_nhds.sub h0
  have hhi : Tendsto (fun N : ℕ ↦ 1 + (31 / 15 : ℝ) / Real.logb 16 (N : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ (31 / 15 : ℝ) / Real.logb 16 (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_logb16_atTop).const_mul (31 / 15 : ℝ)
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlogpos : 0 < Real.logb 16 (N : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < N))
    have hb := (paperInfiniteExpectedPL_bounds (by omega : 1 ≤ N)).1
    have hdiv := div_le_div_of_nonneg_right hb (le_of_lt hlogpos)
    have hsimp : (Real.logb 16 (N : ℝ) - 1 - 16 / 225) / Real.logb 16 (N : ℝ) =
        1 - (1 + 16 / 225 : ℝ) / Real.logb 16 (N : ℝ) := by
      field_simp [ne_of_gt hlogpos]
      ring
    linarith
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlogpos : 0 < Real.logb 16 (N : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < N))
    have hb := (paperInfiniteExpectedPL_bounds (by omega : 1 ≤ N)).2
    have hdiv := div_le_div_of_nonneg_right hb (le_of_lt hlogpos)
    have hsimp : (Real.logb 16 (N : ℝ) + 31 / 15) / Real.logb 16 (N : ℝ) =
        1 + (31 / 15 : ℝ) / Real.logb 16 (N : ℝ) := by
      field_simp [ne_of_gt hlogpos]
    linarith

/-- Exact tail-sum representation of `exactExpectedLcpPlusOne N`:
`E[LCP_N + 1] = geomSurvivalSum 1 (N - 1)`. -/
theorem exactExpectedLcpPlusOne_eq_geomSurvivalSum (N : ℕ) :
    exactExpectedLcpPlusOne N = geomSurvivalSum 1 (N - 1) := by
  have hhas := hasSum_mul_diff_eq_geomSurvivalSum (c := (1 : ℝ)) (by norm_num) (by norm_num) (N - 1)
  have hcongr : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * exactLcpPlusOnePMF N (k + 1)) =
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
        ((1 - (1 : ℝ) * (1 / 16 : ℝ) ^ (k + 1)) ^ (N - 1) -
         (1 - (1 : ℝ) * (1 / 16 : ℝ) ^ k) ^ (N - 1))) := by
    funext k
    rw [exactLcpPlusOnePMF_val, exactLcpCDF_val, exactLcpCDF_val, Nat.add_sub_cancel, one_mul,
      one_mul]
  rw [exactExpectedLcpPlusOne_val, hcongr]
  exact hhas.tsum_eq

/-- Exact relation `E[LCP_N + 2] = E[LCP_N + 1] + 1` for all `2 ≤ N`. -/
theorem exactExpectedLcpPlusTwo_eq_add_one {N : ℕ} (hN : 2 ≤ N) :
    exactExpectedLcpPlusTwo N = exactExpectedLcpPlusOne N + 1 := by
  have h1 : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * exactLcpPlusOnePMF N (k + 1))
      (exactExpectedLcpPlusOne N) := by
    have hhas := hasSum_mul_diff_eq_geomSurvivalSum (c := (1 : ℝ)) (by norm_num) (by norm_num)
      (N - 1)
    have hcongr : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * exactLcpPlusOnePMF N (k + 1)) =
        (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
          ((1 - (1 : ℝ) * (1 / 16 : ℝ) ^ (k + 1)) ^ (N - 1) -
           (1 - (1 : ℝ) * (1 / 16 : ℝ) ^ k) ^ (N - 1))) := by
      funext k
      rw [exactLcpPlusOnePMF_val, exactLcpCDF_val, exactLcpCDF_val, Nat.add_sub_cancel, one_mul,
        one_mul]
    rw [exactExpectedLcpPlusOne_eq_geomSurvivalSum, hcongr]
    exact hhas
  have h2 : HasSum (fun k : ℕ ↦ exactLcpPlusOnePMF N (k + 1)) 1 :=
    hasSum_exactLcpPlusOnePMF hN
  have hadd := h1.add h2
  have hfun : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * exactLcpPlusOnePMF N (k + 1)) =
      fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * exactLcpPlusOnePMF N (k + 1) +
        exactLcpPlusOnePMF N (k + 1) := by
    funext k
    push_cast
    ring
  rw [exactExpectedLcpPlusTwo_val, hfun]
  exact hadd.tsum_eq

private theorem tendsto_logb16_pred_div_logb16 :
    Tendsto (fun N : ℕ ↦ Real.logb 16 ((N - 1 : ℕ) : ℝ) / Real.logb 16 (N : ℝ)) atTop (𝓝 1) := by
  have hratio : Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (N : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hN, Nat.cast_one]
    field_simp [hN0]
  have hlog_ratio : Tendsto (fun N : ℕ ↦ Real.logb 16 (((N - 1 : ℕ) : ℝ) / (N : ℝ))) atTop
      (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ Real.logb 16 x) 1 := by
      have hlog : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
      exact hlog.div_const (Real.log 16)
    have h := hc.tendsto.comp hratio
    rw [Real.logb_one] at h
    exact h
  have hdiv0 : Tendsto (fun N : ℕ ↦
      Real.logb 16 (((N - 1 : ℕ) : ℝ) / (N : ℝ)) / Real.logb 16 (N : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (Real.logb 16 (N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_logb16_atTop
    simpa [div_eq_mul_inv] using hlog_ratio.mul hinv
  have hres : Tendsto (fun N : ℕ ↦
      1 + Real.logb 16 (((N - 1 : ℕ) : ℝ) / (N : ℝ)) / Real.logb 16 (N : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdiv0
  refine hres.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNm1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogpos : 0 < Real.logb 16 (N : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < N))
  rw [Real.logb_div (ne_of_gt hNm1) (ne_of_gt hNpos)]
  field_simp [ne_of_gt hlogpos]
  ring

/-- Logarithmic asymptotic scaling in the exact i.i.d. unbounded-key model:
`lim_{N → ∞} E[LCP_N + 1] / log_16(N) = 1`. -/
theorem tendsto_exactExpectedLcpPlusOne_div_log16 :
    Tendsto (fun N : ℕ ↦ exactExpectedLcpPlusOne N / Real.logb 16 (N : ℝ)) atTop (𝓝 1) := by
  have hlo : Tendsto (fun N : ℕ ↦
      Real.logb 16 ((N - 1 : ℕ) : ℝ) / Real.logb 16 (N : ℝ) -
        (16 / 15 : ℝ) / Real.logb 16 (N : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ (16 / 15 : ℝ) / Real.logb 16 (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_logb16_atTop).const_mul (16 / 15 : ℝ)
    simpa using tendsto_logb16_pred_div_logb16.sub h0
  have hhi : Tendsto (fun N : ℕ ↦
      Real.logb 16 ((N - 1 : ℕ) : ℝ) / Real.logb 16 (N : ℝ) +
        (31 / 15 : ℝ) / Real.logb 16 (N : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ (31 / 15 : ℝ) / Real.logb 16 (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_logb16_atTop).const_mul (31 / 15 : ℝ)
    simpa using tendsto_logb16_pred_div_logb16.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlogpos : 0 < Real.logb 16 (N : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < N))
    rw [exactExpectedLcpPlusOne_eq_geomSurvivalSum]
    have hge := geomSurvivalSum_ge (c := (1 : ℝ)) (by norm_num) (by norm_num) (by omega : 1 ≤ N - 1)
    have hge' : Real.logb 16 ((N - 1 : ℕ) : ℝ) - 16 / 15 ≤ geomSurvivalSum 1 (N - 1) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hge' (le_of_lt hlogpos)
    rw [sub_div] at hdiv
    exact hdiv
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlogpos : 0 < Real.logb 16 (N : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < N))
    rw [exactExpectedLcpPlusOne_eq_geomSurvivalSum]
    have hle := geomSurvivalSum_le (c := (1 : ℝ)) (by norm_num) (by norm_num) (by omega : 1 ≤ N - 1)
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hlogpos)
    rw [add_div] at hdiv
    exact hdiv

/-- Logarithmic asymptotic scaling of uncompressed 16-ary trie expected path length:
`lim_{N → ∞} E[LCP_N + 2] / log_16(N) = 1`. -/
theorem tendsto_exactExpectedLcpPlusTwo_div_log16 :
    Tendsto (fun N : ℕ ↦ exactExpectedLcpPlusTwo N / Real.logb 16 (N : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.logb 16 (N : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_logb16_atTop).congr fun N ↦ (one_div _).symm
  have hadd : Tendsto (fun N : ℕ ↦
      exactExpectedLcpPlusOne N / Real.logb 16 (N : ℝ) + 1 / Real.logb 16 (N : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_exactExpectedLcpPlusOne_div_log16.add hinv
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [exactExpectedLcpPlusTwo_eq_add_one hN, add_div]

/-! ### Part D: End-to-End Logarithmic Scaling of the Actual Compressed Ethereum MPT -/

/-- Exact expected average path length of the canonical compressed Ethereum MPT `buildKeyTrie`
constructed from `N` i.i.d. uniformly random `L`-nibble keys. -/
@[expose] noncomputable def mptExpectedAvgPathLength (N L : ℕ) : ℝ :=
  ∑ keys : Fin N → HexKey L,
    ((trieKeysPMF N L keys).toReal) *
      ((∑ k ∈ (buildKeyTrie (Finset.univ.image keys)).keys,
          ((buildKeyTrie (Finset.univ.image keys)).pathLengthNat k : ℝ)) /
        ((buildKeyTrie (Finset.univ.image keys)).keys.card : ℝ))

/-- Evaluation formula for `mptExpectedAvgPathLength`. -/
theorem mptExpectedAvgPathLength_val (N L : ℕ) :
    mptExpectedAvgPathLength N L =
      ∑ keys : Fin N → HexKey L,
        ((trieKeysPMF N L keys).toReal) *
          ((∑ k ∈ (buildKeyTrie (Finset.univ.image keys)).keys,
              ((buildKeyTrie (Finset.univ.image keys)).pathLengthNat k : ℝ)) /
            ((buildKeyTrie (Finset.univ.image keys)).keys.card : ℝ)) := by rfl

private theorem expected_lcpInFamily_eq_sum_survival {N L : ℕ} (hN : 2 ≤ N) (i₀ : Fin N) :
    ∑ keys : Fin N → HexKey L,
        ((trieKeysPMF N L keys).toReal) * (lcpInFamily keys i₀ : ℝ) =
      ∑ k ∈ Finset.Icc (1 : ℕ) L, exactLcpSurvival N k := by
  have hnat_sum : ∀ m : ℕ, m ≤ L →
      (m : ℝ) = ∑ k ∈ Finset.Icc (1 : ℕ) L, if k ≤ m then (1 : ℝ) else 0 := by
    intro m hm
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.Icc (1 : ℕ) L).filter (fun k ↦ k ≤ m) = Finset.Icc (1 : ℕ) m := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    simp
  have hrew : ∀ keys : Fin N → HexKey L,
      (lcpInFamily keys i₀ : ℝ) =
        ∑ k ∈ Finset.Icc (1 : ℕ) L, if k ≤ lcpInFamily keys i₀ then (1 : ℝ) else 0 := by
    intro keys
    refine hnat_sum (lcpInFamily keys i₀) ?_
    exact Finset.sup_le fun j _ ↦ lcpPair_le (keys i₀) (keys j)
  simp_rw [hrew, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2
  rw [← prob_prefixMatch_eq (by omega) i₀ hkL,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun keys _ ↦ ?_
  have hiff : k ≤ lcpInFamily keys i₀ ↔ keys ∈ eventE N L i₀ k :=
    le_lcpInFamily_iff hN keys i₀ hkL
  by_cases h : k ≤ lcpInFamily keys i₀
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

private theorem mptExpectedAvgPathLength_lower {N L : ℕ} (hN : 1 ≤ N) :
    (1 - (N : ℝ) ^ 2 / (2 * (16 : ℝ) ^ L)) * (Real.logb 16 (N : ℝ) + 1) ≤
      mptExpectedAvgPathLength N L := by
  classical
  have hcoll : ((trieKeysPMF N L).toOuterMeasure {keys | hasCollision keys}).toReal ≤
      (N : ℝ) ^ 2 / (2 * (16 : ℝ) ^ L) := by
    have h := prob_hasCollision_le_sq (HexKey L) N
    rw [card_hexKey, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have hno_coll : 1 - (N : ℝ) ^ 2 / (2 * (16 : ℝ) ^ L) ≤
      ((trieKeysPMF N L).toOuterMeasure {keys | Function.Injective keys}).toReal := by
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (trieKeysPMF N L)
      {keys | Function.Injective keys}
    have hcompl : ({keys : Fin N → HexKey L | hasCollision keys} : Set (Fin N → HexKey L)) =
        ({keys : Fin N → HexKey L | Function.Injective keys} : Set (Fin N → HexKey L))ᶜ := rfl
    rw [hcompl] at hcoll
    linarith
  have hlog_nonneg : 0 ≤ Real.logb 16 (N : ℝ) + 1 := by
    have hlog0 : 0 ≤ Real.logb 16 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)
    linarith
  calc (1 - (N : ℝ) ^ 2 / (2 * (16 : ℝ) ^ L)) * (Real.logb 16 (N : ℝ) + 1)
      ≤ ((trieKeysPMF N L).toOuterMeasure {keys | Function.Injective keys}).toReal *
          (Real.logb 16 (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hno_coll hlog_nonneg
    _ = ∑ keys : Fin N → HexKey L,
          (if Function.Injective keys then (trieKeysPMF N L keys).toReal else 0) *
            (Real.logb 16 (N : ℝ) + 1) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun keys _ ↦ ?_
        by_cases hinj : Function.Injective keys <;> simp [hinj]
    _ ≤ mptExpectedAvgPathLength N L := by
        rw [mptExpectedAvgPathLength]
        refine Finset.sum_le_sum fun keys _ ↦ ?_
        by_cases hinj : Function.Injective keys
        · simp only [hinj, ↓reduceIte]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hne : (buildKeyTrie (Finset.univ.image keys)).keys.Nonempty := by
            rw [keys_buildKeyTrie]
            exact ⟨List.ofFn (keys ⟨0, by omega⟩),
              Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
          have hcard : (buildKeyTrie (Finset.univ.image keys)).keys.card = N := by
            rw [keys_buildKeyTrie, Finset.card_image_of_injective _ List.ofFn_injective,
              Finset.card_image_of_injective _ hinj, Finset.card_fin]
          have hlb := log16_add_one_le_avg_pathLength (buildKeyTrie_isValid _) hne
          rw [hcard]
          rw [hcard] at hlb
          exact hlb
        · simp only [hinj, ↓reduceIte, zero_mul]
          refine mul_nonneg ENNReal.toReal_nonneg (div_nonneg ?_ (Nat.cast_nonneg _))
          exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

private theorem mptExpectedAvgPathLength_upper {N L : ℕ} (hN : 2 ≤ N) :
    mptExpectedAvgPathLength N L ≤
      Real.logb 16 ((N - 1 : ℕ) : ℝ) + 2 + 31 / 15 +
        ((L : ℝ) + 1) * ((N : ℝ) ^ 2 / (2 * (16 : ℝ) ^ L)) := by
  classical
  have hpointwise : ∀ keys : Fin N → HexKey L,
      ((∑ k ∈ (buildKeyTrie (Finset.univ.image keys)).keys,
          ((buildKeyTrie (Finset.univ.image keys)).pathLengthNat k : ℝ)) /
        ((buildKeyTrie (Finset.univ.image keys)).keys.card : ℝ)) ≤
      ((∑ i : Fin N, (lcpInFamily keys i : ℝ)) / (N : ℝ) + 2) +
        (if hasCollision keys then ((L : ℝ) + 1) else 0) := by
    intro keys
    by_cases hinj : Function.Injective keys
    · have hnc : ¬ hasCollision keys := fun hc ↦ hc hinj
      simp only [hnc, ↓reduceIte, add_zero]
      have hkeys : (buildKeyTrie (Finset.univ.image keys)).keys =
          (Finset.univ.image keys).image List.ofFn := keys_buildKeyTrie _
      have hcard : (buildKeyTrie (Finset.univ.image keys)).keys.card = N := by
        rw [hkeys, Finset.card_image_of_injective _ List.ofFn_injective,
          Finset.card_image_of_injective _ hinj, Finset.card_fin]
      rw [hcard]
      have hsum_eq :
          ∑ k ∈ (buildKeyTrie (Finset.univ.image keys)).keys,
              ((buildKeyTrie (Finset.univ.image keys)).pathLengthNat k : ℝ) =
            ∑ i : Fin N,
              ((buildKeyTrie (Finset.univ.image keys)).pathLengthNat (List.ofFn (keys i)) : ℝ) := by
        rw [hkeys, Finset.sum_image (fun _ _ _ _ h ↦ List.ofFn_injective h),
          Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      rw [hsum_eq]
      have hsum_le :
          ∑ i : Fin N,
              ((buildKeyTrie (Finset.univ.image keys)).pathLengthNat (List.ofFn (keys i)) : ℝ) ≤
            ∑ i : Fin N, ((lcpInFamily keys i : ℝ) + 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle := pathLength_ofFn_le_lcpInSet_add_two (buildKeyTrie_isValid _)
          (keys_buildKeyTrie _) (Finset.mem_image_of_mem keys (Finset.mem_univ i))
        rw [← lcpInFamily_eq_lcpInSet hinj i] at hle
        exact_mod_cast hle
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      calc (∑ i : Fin N,
              ((buildKeyTrie (Finset.univ.image keys)).pathLengthNat (List.ofFn (keys i)) : ℝ)) /
              (N : ℝ)
          ≤ (∑ i : Fin N, ((lcpInFamily keys i : ℝ) + 2)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hsum_le (le_of_lt hNpos)
        _ = (∑ i : Fin N, (lcpInFamily keys i : ℝ)) / (N : ℝ) + 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, add_div,
              mul_div_cancel_left₀ _ (ne_of_gt hNpos)]
    · have hc : hasCollision keys := hinj
      simp only [hc, ↓reduceIte]
      have havg_le :
          (∑ k ∈ (buildKeyTrie (Finset.univ.image keys)).keys,
              ((buildKeyTrie (Finset.univ.image keys)).pathLengthNat k : ℝ)) /
            ((buildKeyTrie (Finset.univ.image keys)).keys.card : ℝ) ≤ (L : ℝ) + 1 := by
        have hne : (buildKeyTrie (Finset.univ.image keys)).keys.Nonempty := by
          rw [keys_buildKeyTrie]
          exact ⟨List.ofFn (keys ⟨0, by omega⟩),
            Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
        have hcpos : (0 : ℝ) < ((buildKeyTrie (Finset.univ.image keys)).keys.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
        rw [div_le_iff₀ hcpos]
        calc ∑ k ∈ (buildKeyTrie (Finset.univ.image keys)).keys,
                ((buildKeyTrie (Finset.univ.image keys)).pathLengthNat k : ℝ)
            ≤ ∑ _k ∈ (buildKeyTrie (Finset.univ.image keys)).keys, ((L : ℝ) + 1) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              exact_mod_cast pathLength_le_keyLength_add_one (buildKeyTrie_isValid _) hk
          _ = ((L : ℝ) + 1) * ((buildKeyTrie (Finset.univ.image keys)).keys.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hnonneg : 0 ≤ (∑ i : Fin N, (lcpInFamily keys i : ℝ)) / (N : ℝ) + 2 := by
        positivity
      linarith
  have hsum_bound :
      mptExpectedAvgPathLength N L ≤
        (∑ keys : Fin N → HexKey L,
            ((trieKeysPMF N L keys).toReal) *
              ((∑ i : Fin N, (lcpInFamily keys i : ℝ)) / (N : ℝ) + 2)) +
        ((L : ℝ) + 1) * ((trieKeysPMF N L).toOuterMeasure {keys | hasCollision keys}).toReal := by
    rw [mptExpectedAvgPathLength, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun keys _ ↦ ?_
    have hp := mul_le_mul_of_nonneg_left (hpointwise keys)
      (ENNReal.toReal_nonneg (a := trieKeysPMF N L keys))
    have hite : ((trieKeysPMF N L keys).toReal) *
        (if hasCollision keys then (L : ℝ) + 1 else 0) =
        ((L : ℝ) + 1) *
          (if keys ∈ {k | hasCollision k} then (trieKeysPMF N L keys).toReal else 0) := by
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> ring
    linarith
  have hlcp_part :
      ∑ keys : Fin N → HexKey L,
          ((trieKeysPMF N L keys).toReal) *
            ((∑ i : Fin N, (lcpInFamily keys i : ℝ)) / (N : ℝ) + 2) ≤
        Real.logb 16 ((N - 1 : ℕ) : ℝ) + 2 + 31 / 15 := by
    have hpmf_sum : ∑ keys : Fin N → HexKey L, (trieKeysPMF N L keys).toReal = 1 :=
      Cslib.Probability.PMF.sum_toReal (trieKeysPMF N L)
    have hsplit_sum :
        ∑ keys : Fin N → HexKey L,
            ((trieKeysPMF N L keys).toReal) *
              ((∑ i : Fin N, (lcpInFamily keys i : ℝ)) / (N : ℝ) + 2) =
          (∑ i : Fin N, ∑ keys : Fin N → HexKey L,
              ((trieKeysPMF N L keys).toReal) * (lcpInFamily keys i : ℝ)) / (N : ℝ) + 2 := by
      have h1 : ∀ keys : Fin N → HexKey L,
          ((trieKeysPMF N L keys).toReal) *
            ((∑ i : Fin N, (lcpInFamily keys i : ℝ)) / (N : ℝ) + 2) =
          (∑ i : Fin N, ((trieKeysPMF N L keys).toReal) * (lcpInFamily keys i : ℝ)) / (N : ℝ) +
            ((trieKeysPMF N L keys).toReal) * 2 := by
        intro keys
        rw [← Finset.mul_sum]
        ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_comm, ← Finset.sum_mul, hpmf_sum,
        one_mul]
    rw [hsplit_sum]
    have hsurv_le : ∑ k ∈ Finset.Icc (1 : ℕ) L, exactLcpSurvival N k ≤
        geomSurvivalSum 1 (N - 1) := by
      have hs := summable_geomSurvivalTerm (c := (1 : ℝ)) (by norm_num) (by norm_num) (N - 1)
      have heq : ∑ k ∈ Finset.Icc (1 : ℕ) L, exactLcpSurvival N k =
          ∑ k ∈ Finset.Icc (1 : ℕ) L, (1 - (1 - (1 : ℝ) * (1 / 16 : ℝ) ^ k) ^ (N - 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [exactLcpSurvival_val, exactLcpCDF_val, one_mul]
      rw [heq]
      refine hs.sum_le_tsum (Finset.Icc (1 : ℕ) L) fun k _ ↦ ?_
      have hx0 : 0 ≤ (1 : ℝ) * (1 / 16 : ℝ) ^ k := by positivity
      have hx1 : (1 : ℝ) * (1 / 16 : ℝ) ^ k ≤ 1 := by
        have hp1 : (1 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hpow1 : (1 - (1 : ℝ) * (1 / 16 : ℝ) ^ k) ^ (N - 1) ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith)
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have havg : (∑ i : Fin N, ∑ keys : Fin N → HexKey L,
          ((trieKeysPMF N L keys).toReal) * (lcpInFamily keys i : ℝ)) / (N : ℝ) ≤
        geomSurvivalSum 1 (N - 1) := by
      simp_rw [expected_lcpInFamily_eq_sum_survival hN]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hNpos)]
      exact hsurv_le
    have hgs := geomSurvivalSum_le (c := (1 : ℝ)) (by norm_num) (by norm_num) (by omega : 1 ≤ N - 1)
    linarith
  have hcoll : ((trieKeysPMF N L).toOuterMeasure {keys | hasCollision keys}).toReal ≤
      (N : ℝ) ^ 2 / (2 * (16 : ℝ) ^ L) := by
    have h := prob_hasCollision_le_sq (HexKey L) N
    rw [card_hexKey, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have hcoll_mul : ((L : ℝ) + 1) *
      ((trieKeysPMF N L).toOuterMeasure {keys | hasCollision keys}).toReal ≤
      ((L : ℝ) + 1) * ((N : ℝ) ^ 2 / (2 * (16 : ℝ) ^ L)) :=
    mul_le_mul_of_nonneg_left hcoll (by positivity)
  linarith

/-- End-to-end logarithmic asymptotic scaling of the **actual compressed Ethereum MPT**
(`buildKeyTrie`) under collision-avoiding key length `L(N) = 3 * Nat.log 16 N + 4`:
`lim_{N → ∞} E[avg PL(buildKeyTrie)] / log_16(N) = 1`. -/
theorem tendsto_mpt_expected_avg_pathLength_div_log16 :
    Tendsto
      (fun N : ℕ ↦ mptExpectedAvgPathLength N (3 * Nat.log 16 N + 4) / Real.logb 16 (N : ℝ))
      atTop (𝓝 1) := by
  let L (N : ℕ) : ℕ := 3 * Nat.log 16 N + 4
  have hcoll_bound : ∀ N : ℕ, 2 ≤ N →
      (N : ℝ) ^ 2 / (2 * (16 : ℝ) ^ (L N)) ≤ (N : ℝ)⁻¹ := by
    intro N hN
    have hN_lt : (N : ℝ) < (16 : ℝ) ^ (Nat.log 16 N + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 16) N
    have hN3 : (N : ℝ) ^ 3 < (16 : ℝ) ^ (3 * (Nat.log 16 N + 1)) := by
      calc (N : ℝ) ^ 3
          < ((16 : ℝ) ^ (Nat.log 16 N + 1)) ^ 3 :=
            pow_lt_pow_left₀ hN_lt (Nat.cast_nonneg N) (by norm_num)
        _ = (16 : ℝ) ^ ((Nat.log 16 N + 1) * 3) := (pow_mul _ _ _).symm
        _ = (16 : ℝ) ^ (3 * (Nat.log 16 N + 1)) := by ring_nf
    have hpow_le : (16 : ℝ) ^ (3 * (Nat.log 16 N + 1)) ≤ (16 : ℝ) ^ (L N) :=
      pow_le_pow_right₀ (by norm_num) (by dsimp [L]; omega)
    have hN3_le : (N : ℝ) ^ 3 ≤ 2 * (16 : ℝ) ^ (L N) := by
      have h16pos : (0 : ℝ) < (16 : ℝ) ^ (L N) := by positivity
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hNpos]
    have hpow3 : (N : ℝ) ^ 2 * (N : ℝ) = (N : ℝ) ^ 3 := by ring
    linarith
  have hL_le : ∀ N : ℕ, 2 ≤ N →
      ((L N : ℝ) + 1) / Real.logb 16 (N : ℝ) ≤ 3 + 5 / Real.logb 16 (N : ℝ) := by
    intro N hN
    have hlogpos : 0 < Real.logb 16 (N : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < N))
    have hm_le : (Nat.log 16 N : ℝ) ≤ Real.logb 16 (N : ℝ) := by
      have h16m : (16 : ℝ) ^ (Nat.log 16 N) ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 16 (by omega : N ≠ 0)
      have hlog16_pos : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
      have hle := Real.log_le_log (by positivity) h16m
      rw [Real.log_pow] at hle
      rw [Real.logb, le_div_iff₀ hlog16_pos]
      exact hle
    have hL_bound : (L N : ℝ) + 1 ≤ 3 * Real.logb 16 (N : ℝ) + 5 := by
      dsimp [L]
      push_cast
      linarith
    have hdiv := div_le_div_of_nonneg_right hL_bound (le_of_lt hlogpos)
    have hsimp : (3 * Real.logb 16 (N : ℝ) + 5) / Real.logb 16 (N : ℝ) =
        3 + 5 / Real.logb 16 (N : ℝ) := by
      field_simp [ne_of_gt hlogpos]
    linarith
  have hinv_N : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun N : ℕ ↦ (Real.logb 16 (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_logb16_atTop
  have hlo : Tendsto (fun N : ℕ ↦ (1 - (N : ℝ)⁻¹) * (1 + (Real.logb 16 (N : ℝ))⁻¹)) atTop
      (𝓝 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hinv_N
    have h2 := tendsto_const_nhds (x := (1 : ℝ)).add hinv_log
    simpa using h1.mul h2
  have hhi : Tendsto (fun N : ℕ ↦
      Real.logb 16 ((N - 1 : ℕ) : ℝ) / Real.logb 16 (N : ℝ) +
        (2 + 31 / 15 : ℝ) / Real.logb 16 (N : ℝ) +
        (3 + 5 / Real.logb 16 (N : ℝ)) * (N : ℝ)⁻¹) atTop (𝓝 1) := by
    have hterm2 : Tendsto (fun N : ℕ ↦ (2 + 31 / 15 : ℝ) / Real.logb 16 (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv_log.const_mul (2 + 31 / 15 : ℝ)
    have hterm3 : Tendsto (fun N : ℕ ↦ (3 + 5 / Real.logb 16 (N : ℝ)) * (N : ℝ)⁻¹) atTop
        (𝓝 0) := by
      have ha : Tendsto (fun N : ℕ ↦ (3 : ℝ) + 5 / Real.logb 16 (N : ℝ)) atTop (𝓝 3) := by
        have h5 : Tendsto (fun N : ℕ ↦ (5 : ℝ) / Real.logb 16 (N : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using hinv_log.const_mul (5 : ℝ)
        simpa using tendsto_const_nhds.add h5
      simpa using ha.mul hinv_N
    have h12 := tendsto_logb16_pred_div_logb16.add hterm2
    simpa using h12.add hterm3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlogpos : 0 < Real.logb 16 (N : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < N))
    have hlb := mptExpectedAvgPathLength_lower (N := N) (L := L N) (by omega)
    have hcb := hcoll_bound N hN
    have h1 : (1 - (N : ℝ)⁻¹) * (Real.logb 16 (N : ℝ) + 1) ≤ mptExpectedAvgPathLength N (L N) := by
      have hlog1 : 0 ≤ Real.logb 16 (N : ℝ) + 1 := by linarith
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hlog1) hlb
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hlogpos)
    have hsimp : (1 - (N : ℝ)⁻¹) * (Real.logb 16 (N : ℝ) + 1) / Real.logb 16 (N : ℝ) =
        (1 - (N : ℝ)⁻¹) * (1 + (Real.logb 16 (N : ℝ))⁻¹) := by
      field_simp [ne_of_gt hlogpos]
    linarith
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlogpos : 0 < Real.logb 16 (N : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < N))
    have hub := mptExpectedAvgPathLength_upper (N := N) (L := L N) hN
    have hcb := hcoll_bound N hN
    have hL := hL_le N hN
    have hdiv := div_le_div_of_nonneg_right hub (le_of_lt hlogpos)
    have hterm_le :
        ((L N : ℝ) + 1) * ((N : ℝ) ^ 2 / (2 * (16 : ℝ) ^ (L N))) / Real.logb 16 (N : ℝ) ≤
          (3 + 5 / Real.logb 16 (N : ℝ)) * (N : ℝ)⁻¹ := by
      rw [mul_div_right_comm]
      have hL0 : 0 ≤ ((L N : ℝ) + 1) / Real.logb 16 (N : ℝ) := by positivity
      have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
      exact mul_le_mul hL hcb (by positivity) (le_trans hL0 hL)
    have hsplit :
        (Real.logb 16 ((N - 1 : ℕ) : ℝ) + 2 + 31 / 15 +
            ((L N : ℝ) + 1) * ((N : ℝ) ^ 2 / (2 * (16 : ℝ) ^ (L N)))) / Real.logb 16 (N : ℝ) =
          Real.logb 16 ((N - 1 : ℕ) : ℝ) / Real.logb 16 (N : ℝ) +
            (2 + 31 / 15 : ℝ) / Real.logb 16 (N : ℝ) +
            ((L N : ℝ) + 1) * ((N : ℝ) ^ 2 / (2 * (16 : ℝ) ^ (L N))) / Real.logb 16 (N : ℝ) := by
      ring
    linarith

/-! ### Part E: Quantitative Verification of the Section 5.3.2 / 6.2 `N = 100` Offset -/

/-- Exact verification of the `k = 1` term in Section 5.3.2 (`P(PL = 1) ≈ 0.002386`)
and its discrepancy with the `k = 2..41` sum in Section 6.1 vs Section 6.2
(`E[PL] ≈ 2.328879`): including `k = 1` shifts the `N = 100` expectation upward
by `paperPMF 100 1 ∈ (0.002385, 0.002387)`. -/
theorem sec62_n100_summation_offset :
    (∑ k ∈ Finset.Icc (1 : ℕ) 41, (k : ℝ) * paperPMF 100 k) - paperFiniteExpectedPL 100 =
      paperPMF 100 1 ∧
      (0.002385 : ℝ) < paperPMF 100 1 ∧ paperPMF 100 1 < (0.002387 : ℝ) := by
  have hIcc : Finset.Icc (1 : ℕ) 41 = insert 1 (Finset.Icc (2 : ℕ) 41) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc (2 : ℕ) 41 := by simp
  have hdiff :
      (∑ k ∈ Finset.Icc (1 : ℕ) 41, (k : ℝ) * paperPMF 100 k) - paperFiniteExpectedPL 100 =
        paperPMF 100 1 := by
    rw [paperFiniteExpectedPL_val, hIcc, Finset.sum_insert hnotmem]
    norm_num
  refine ⟨hdiff, ?_, ?_⟩
  · rw [paperPMF_val]
    norm_num
  · rw [paperPMF_val]
    norm_num

end Papers.arxiv_2408_14217
