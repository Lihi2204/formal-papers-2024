module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ramsey, "A Stackelberg Game based on
   the Secretary Problem: Optimal Response is History Dependent", arXiv:2409.04153 (v1),
   https://arxiv.org/abs/2409.04153. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2409_04153.EquilibriumTheory
public import Papers.arxiv_2409_04153.PermutationModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Monotonicity of Player 2's Value Function and Pre-Selection Comparison

This module formalizes Theorem 1 and Appendix A of Ramsey (`arXiv:2409.04153v1`):
1. **One-step continuation and boundary constancy**: `p2OneStepReward_sub`,
   `p2OneStepReward_mono_p`, `p2OneStepReward_strictMono_p`, and `p2Value_pred_self_eq`.
2. **Post-threshold belief monotonicity and pre-selection inequality**: `p2PreValue_step_after`,
   `p2Value_zero_step`, `p2Value_mono_p_of_le`, `p2Value_mono_p`, `p2Value_strictMono_p`,
   `p2Value_zero_succ_le`, `p2PreValue_lt_p2Value_zero_of_le`, and `p2PreValue_lt_p2Value_zero`.
3. **Cutoff bounds, survival identities, and artificial-decision analysis**:
   `p2Rank2OneStepReward_le_p1OneStepReward`, `oslaThreshold_le_half_of_two_mul_p1Threshold_le`,
   `nextAcceptCutoff_le_two_mul`, `p2TotalTrans_sub`, `appendixASurvival`, `appendixATildeS`,
   `appendixATildeQ`, `p2Value_eq_ap2`, `appendixACondSurv1_eq`, `appendixACondSurv2_eq`,
   `appendixATildeS_eq_bayes_ratio`, `hasDerivAt_appendixATildeS`, `appendixATildeS_strictMono`,
   `bayesUpdate_lt_appendixATildeQ`, and `appendixA_a3_literal_counterexample`.

## Source correspondence and errata

* `\label{thma}` (`sec_inc.tex`, lines 1025–1028): `p2Value_mono_p`, `p2PreValue_lt_p2Value_zero`.
* `\label{secA1}`, `\label{a3}` (`sec_inc.tex`, lines 1897–2053): remaining items.
* Appendix A (`sec_inc.tex`, lines 1899 & 1904) writes strict $v(n, p) > v(n, r)$ for all
  $n^\ast \le n < N$, whereas at $n = N - 1$ ($N \ge 3$), `p2Value N (N - 1) p = 1 / N` is
  constant (`p2Value_pred_self_eq`) and strict `<` holds for $n + 1 < N$ (`p2Value_strictMono_p`).
* Appendix A (`sec_inc.tex`, lines 1975–1977 & 1997–2013) assigns an unconditional artificial
  decision probability $t(r; n, k) - t(p; n, k)$, reversing Equation `(\ref{a3})` at
  $(N, n, r, p) = (15, 6, 0, 1 / 4)$ (`appendixA_a3_literal_counterexample`).
-/

public section

namespace Papers.arxiv_2409_04153

open Finset

private lemma sub_one_pos' {n : ℕ} (h : 1 < n) : (0 : ℝ) < (n : ℝ) - 1 := by
  linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast h]
private lemma sub_two_pos' {k : ℕ} (h : 2 < k) : (0 : ℝ) < (k : ℝ) - 2 := by
  linarith [show (3 : ℝ) ≤ (k : ℝ) by exact_mod_cast h]
private lemma p1CandidateTrans_nonneg' {n k : ℕ} (hk : 1 < k) : 0 ≤ p1CandidateTrans n k := by
  rw [p1CandidateTrans_apply]
  exact div_nonneg (by positivity) (mul_nonneg (sub_one_pos' hk).le (by positivity))
private lemma Icc_succ_eq_insert {n N : ℕ} (h : n < N) :
    Icc (n + 1) N = insert (n + 1) (Icc (n + 2) N) := by
  ext k; simp only [mem_Icc, mem_insert]; omega
private lemma p1CandidateTrans_succ_self {n : ℕ} (hn : 1 ≤ n) :
    p1CandidateTrans n (n + 1) = 1 / ((n : ℝ) + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [p1CandidateTrans_apply]; push_cast; rw [add_sub_cancel_right]; field_simp
private lemma p1CandidateTrans_eq_mul_succ {n k : ℕ} (hn : 1 ≤ n) (hk : n + 2 ≤ k) :
    p1CandidateTrans n k = ((n : ℝ) / ((n : ℝ) + 1)) * p1CandidateTrans (n + 1) k := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 := (sub_one_pos' (by omega : 1 < k)).ne'
  rw [p1CandidateTrans_apply, p1CandidateTrans_apply]; push_cast; field_simp

/-! ### Part 1: One-step continuation difference and terminal-boundary constancy -/

/-- Exact difference identity for $w(n, p) - w(n, r)$ when $1 \le N$ and $2 \le n$. -/
theorem p2OneStepReward_sub {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n) (p r : ℝ) :
    p2OneStepReward N n p - p2OneStepReward N n r = ((n : ℝ) * (p - r) / (N : ℝ)) *
      ∑ k ∈ Icc (n + 1) N, (((k : ℝ) - 2) - ((n : ℝ) - 1)) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [p2OneStepReward_def, p2OneStepReward_def, p1OneStepReward_def, p2Rank2OneStepReward_def,
    show p * (((n : ℝ) / (N : ℝ)) * harmTail N n) +
        (1 - p) * (((n : ℝ) / (N : ℝ)) * secondTail N n) -
      (r * (((n : ℝ) / (N : ℝ)) * harmTail N n) +
        (1 - r) * (((n : ℝ) / (N : ℝ)) * secondTail N n)) =
      ((n : ℝ) * (p - r) / (N : ℝ)) * (harmTail N n - secondTail N n) by field_simp; ring]
  congr 1; rw [harmTail_def, secondTail_def, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk ↦ ?_; rw [mem_Icc] at hk
  have hk1 := (sub_one_pos' (by omega : 1 < k)).ne'
  have hk2 := (sub_two_pos' (by omega : 2 < k)).ne'; field_simp

/-- Player 2's one-step continuation reward $w(n, p)$ is non-decreasing in $p$ for $2 \le n$. -/
theorem p2OneStepReward_mono_p {N n : ℕ} {r p : ℝ} (hn : 2 ≤ n) (hrp : r ≤ p) :
    p2OneStepReward N n r ≤ p2OneStepReward N n p := by
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
  · simp [p2OneStepReward_def, p1OneStepReward_def, p2Rank2OneStepReward_def]
  · have hsum : 0 ≤ ∑ k ∈ Icc (n + 1) N,
        (((k : ℝ) - 2) - ((n : ℝ) - 1)) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) :=
      sum_nonneg fun k hk ↦ by
        rw [mem_Icc] at hk
        exact div_nonneg (by linarith [show (n + 1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk.1])
          (mul_pos (sub_one_pos' (by omega)) (sub_two_pos' (by omega))).le
    linarith [p2OneStepReward_sub hN_pos hn p r, mul_nonneg (div_nonneg
      (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hrp)) (Nat.cast_nonneg N)) hsum]

/-- Strict monotonicity of $w(n, p)$ in $p$ for $2 \le n$ and $n + 1 < N$. -/
theorem p2OneStepReward_strictMono_p {N n : ℕ} {r p : ℝ} (hn : 2 ≤ n) (hnN : n + 1 < N)
    (hrp : r < p) : p2OneStepReward N n r < p2OneStepReward N n p := by
  have hsum : 0 < ∑ k ∈ Icc (n + 1) N,
      (((k : ℝ) - 2) - ((n : ℝ) - 1)) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
    refine sum_pos' (fun k hk ↦ ?_) ⟨n + 2, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    · rw [mem_Icc] at hk
      exact div_nonneg (by linarith [show (n + 1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk.1])
        (mul_pos (sub_one_pos' (by omega)) (sub_two_pos' (by omega))).le
    · rw [show (((n + 2 : ℕ) : ℝ) - 2) - ((n : ℝ) - 1) = 1 by push_cast; ring]
      exact div_pos one_pos (mul_pos (sub_one_pos' (by omega)) (sub_two_pos' (by omega)))
  linarith [p2OneStepReward_sub (by omega : 1 ≤ N) hn p r, mul_pos (div_pos
    (mul_pos (Nat.cast_pos.mpr (by omega : 0 < n)) (sub_pos.mpr hrp))
    (Nat.cast_pos.mpr (by omega : 0 < N))) hsum]

/-- At $n = N - 1$ ($N \ge 3$), `p2Value N (N - 1) p = 1 / N` for all $p \in [0, 1]$. -/
theorem p2Value_pred_self_eq {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    p2Value N (N - 1) p = 1 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 := (sub_one_pos' (by omega : 1 < N)).ne'
  have hN2 := (sub_two_pos' (by omega : 2 < N)).ne'
  rw [p2Value_of_lt (by omega : N - 1 < N) p, Nat.sub_add_cancel (by omega : 1 ≤ N), Icc_self,
    sum_singleton, p2Value_self, mul_div_cancel_left₀ _ hN0,
    max_eq_left (bayesUpdate_nonneg (by omega) (by omega) hp.1 hp.2),
    p2TotalTrans_mul_bayesUpdate (by omega) (by omega) hp.1 hp.2, p2Rank1JointTrans_apply,
    p1CandidateTrans_apply, p2Rank2Trans_apply, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  field_simp; ring

/-! ### Part 2: One-step Markov recursions and post-threshold value monotonicity -/

/-- One-step post-threshold recursion for `p2PreValue` ($n^\ast - 1 \le n$, $1 \le n < N$). -/
theorem p2PreValue_step_after {N n : ℕ} (hn_thr : p1Threshold N - 1 ≤ n) (hn : 1 ≤ n)
    (hnN : n < N) : p2PreValue N n = ((n : ℝ) / ((n : ℝ) + 1)) * p2PreValue N (n + 1) +
      (1 / ((n : ℝ) + 1)) * p2Value N (n + 1) 0 := by
  rw [p2PreValue_of_ge hn_thr, p2PreValue_of_ge (by omega : p1Threshold N - 1 ≤ n + 1),
    Icc_succ_eq_insert hnN, sum_insert (by simp), show n + 1 + 1 = n + 2 from rfl,
    p1CandidateTrans_succ_self hn, add_comm, mul_sum]
  congr 1; exact sum_congr rfl fun k hk ↦ by
    rw [p1CandidateTrans_eq_mul_succ hn (mem_Icc.mp hk).1, mul_assoc]

/-- One-step recursion for `p2Value N n 0` when $2 \le n < N$. -/
theorem p2Value_zero_step {N n : ℕ} (hn : 2 ≤ n) (hnN : n < N) :
    p2Value N n 0 = (((n : ℝ) - 1) / ((n : ℝ) + 1)) * p2Value N (n + 1) 0 +
      (2 / ((n : ℝ) + 1)) * max (((n : ℝ) + 1) / (2 * (N : ℝ))) (p2Value N (n + 1) (1 / 2)) := by
  rw [p2Value_of_lt hnN 0, Icc_succ_eq_insert hnN, sum_insert (by simp), add_comm]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_sub1 := (sub_one_pos' (by omega : 1 < n)).ne'
  have hn_add1 : (n : ℝ) + 1 ≠ 0 := by positivity
  congr 1
  · rcases eq_or_lt_of_le (show n + 1 ≤ N from hnN) with heq | hlt
    · rw [← heq, Icc_eq_empty (by omega), sum_empty, p2Value_self, mul_zero]
    · rw [p2Value_of_lt hlt 0, show n + 1 + 1 = n + 2 from rfl, mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_; rw [mem_Icc] at hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1 := (sub_one_pos' (by omega : 1 < k)).ne'
      have hk2 := (sub_two_pos' (by omega : 2 < k)).ne'
      rw [bayesUpdate_zero hn, bayesUpdate_zero (by omega : 2 ≤ n + 1), ← mul_assoc]; congr 1
      simp only [p2TotalTrans_apply, zero_mul, zero_add, sub_zero, one_mul, p2Rank2Trans_apply]
      push_cast; field_simp; ring
  · rw [bayesUpdate_zero hn, p2TotalTrans_apply, p2Rank2Trans_apply]; congr 1
    · simp only [zero_mul, zero_add, sub_zero, one_mul]
      push_cast; rw [add_sub_cancel_right, show (n : ℝ) + 1 - 2 = (n : ℝ) - 1 by ring]; field_simp
    · congr 1; push_cast; ring

private noncomputable def p2PolicyEval (N n : ℕ) (p r : ℝ) : ℝ :=
  if N ≤ n then 0
  else ∑ k ∈ Icc (n + 1) N, p2TotalTrans n k p *
    if oslaThreshold N k ≤ bayesUpdate n k r then ((k : ℝ) * bayesUpdate n k p) / (N : ℝ)
    else if n < k then p2PolicyEval N k (bayesUpdate n k p) (bayesUpdate n k r) else 0
termination_by N - n
private lemma p2PolicyEval_of_le {N n : ℕ} (h : N ≤ n) (p r : ℝ) :
    p2PolicyEval N n p r = 0 := by rw [p2PolicyEval]; simp [h]
private lemma p2PolicyEval_of_lt {N n : ℕ} (h : n < N) (p r : ℝ) :
    p2PolicyEval N n p r = ∑ k ∈ Icc (n + 1) N, p2TotalTrans n k p *
      if oslaThreshold N k ≤ bayesUpdate n k r then ((k : ℝ) * bayesUpdate n k p) / (N : ℝ)
      else p2PolicyEval N k (bayesUpdate n k p) (bayesUpdate n k r) := by
  rw [p2PolicyEval]; simp only [not_le.mpr h, ↓reduceIte]
  exact sum_congr rfl fun k hk ↦ by rw [mem_Icc] at hk; simp [show n < k by omega]
private lemma p2PolicyEval_le_p2Value {N n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (r : ℝ) : p2PolicyEval N n p r ≤ p2Value N n p := by
  by_cases hnN : N ≤ n
  · rw [p2PolicyEval_of_le hnN, p2Value_of_le hnN]
  · rw [p2PolicyEval_of_lt (not_le.mp hnN), p2Value_of_lt (not_le.mp hnN)]
    refine sum_le_sum fun k hk ↦ ?_; rw [mem_Icc] at hk; have hnk : n < k := by omega
    refine mul_le_mul_of_nonneg_left ?_ (p2TotalTrans_pos hn hnk hp0 hp1).le; split_ifs
    · exact le_max_left _ _
    · exact (p2PolicyEval_le_p2Value (n := k) (by omega) (bayesUpdate_nonneg hn hnk hp0 hp1)
        (bayesUpdate_le_one hn hnk hp0 hp1) (bayesUpdate n k r)).trans (le_max_right _ _)
termination_by N - n
private lemma p2PolicyEval_self {N n : ℕ} {r : ℝ} (hN : 1 ≤ N) (hn_thr : p1Threshold N ≤ n)
    (hn : 2 ≤ n) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : p2PolicyEval N n r r = p2Value N n r := by
  by_cases hnN : N ≤ n
  · rw [p2PolicyEval_of_le hnN, p2Value_of_le hnN]
  · rw [p2PolicyEval_of_lt (not_le.mp hnN), p2Value_of_lt (not_le.mp hnN)]
    refine sum_congr rfl fun k hk ↦ ?_; rw [mem_Icc] at hk; have hnk : n < k := by omega
    have hb0 := bayesUpdate_nonneg hn hnk hr0 hr1; have hb1 := bayesUpdate_le_one hn hnk hr0 hr1
    congr 1; split_ifs with hq
    · exact (max_eq_left ((p2Value_le_iff_oslaThreshold_le hN (by omega) hk.2 hb0 hb1).mpr
        hq)).symm
    · rw [p2PolicyEval_self (n := k) hN (by omega) (by omega) hb0 hb1]
      exact (max_eq_right (le_of_not_ge fun hle ↦
        hq ((p2Value_le_iff_oslaThreshold_le hN (by omega) hk.2 hb0 hb1).mp hle))).symm
termination_by N - n
private lemma p2PolicyEval_affine {N n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : ℝ) :
    p2PolicyEval N n p r = p * p2PolicyEval N n 1 r + (1 - p) * p2PolicyEval N n 0 r := by
  by_cases hnN : N ≤ n
  · simp [p2PolicyEval_of_le hnN]
  · rw [p2PolicyEval_of_lt (not_le.mp hnN), p2PolicyEval_of_lt (not_le.mp hnN),
      p2PolicyEval_of_lt (not_le.mp hnN), mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_; rw [mem_Icc] at hk; have hnk : n < k := by omega
    have hprod : p2TotalTrans n k p * bayesUpdate n k p =
        p * p1CandidateTrans n k + (1 - p) * (p2Rank2Trans n k / 2) := by
      rw [p2TotalTrans_mul_bayesUpdate hn hnk hp0 hp1, p2Rank1JointTrans_apply]
    rw [bayesUpdate_one (by omega : 3 ≤ k), bayesUpdate_zero hn,
      show p2TotalTrans n k 1 = p1CandidateTrans n k by simp [p2TotalTrans_apply],
      show p2TotalTrans n k 0 = p2Rank2Trans n k by simp [p2TotalTrans_apply]]
    split_ifs with hq
    · rw [show p2TotalTrans n k p * (((k : ℝ) * bayesUpdate n k p) / (N : ℝ)) =
        (p2TotalTrans n k p * bayesUpdate n k p) * ((k : ℝ) / (N : ℝ)) by ring, hprod]; ring
    · rw [p2PolicyEval_affine (n := k) (by omega) (bayesUpdate_nonneg hn hnk hp0 hp1)
          (bayesUpdate_le_one hn hnk hp0 hp1) (bayesUpdate n k r),
        p2PolicyEval_affine (n := k) (p := 1 / 2) (by omega) (by norm_num) (by norm_num)
          (bayesUpdate n k r)]
      linear_combination (p2PolicyEval N k 1 (bayesUpdate n k r) -
          p2PolicyEval N k 0 (bayesUpdate n k r)) * hprod +
        p2PolicyEval N k 0 (bayesUpdate n k r) * p2TotalTrans_apply n k p
termination_by N - n
private lemma p2PolicyEval_one_le_div {N n : ℕ} (hN : 1 ≤ N) (hn_thr : p1Threshold N ≤ n)
    (hn : 2 ≤ n) (r : ℝ) : p2PolicyEval N n 1 r ≤ (n : ℝ) / (N : ℝ) := by
  suffices h : p2PolicyEval N n 1 r ≤ p1OneStepReward N n from h.trans
    ((p1OneStepReward_le_iff_harmTail_le_one (by omega) (by omega)).mpr
      (harmTail_le_one_of_le hn_thr (harmTail_p1Threshold_le_one N)))
  by_cases hnN : N ≤ n
  · rw [p2PolicyEval_of_le hnN, p1OneStepReward_def, harmTail_eq_zero_of_le hnN, mul_zero]
  · rw [p2PolicyEval_of_lt (not_le.mp hnN), ← sum_p1CandidateTrans_mul_eq_p1OneStepReward]
    refine sum_le_sum fun k hk ↦ ?_; rw [mem_Icc] at hk; have hnk : n < k := by omega
    rw [show p2TotalTrans n k 1 = p1CandidateTrans n k by simp [p2TotalTrans_apply],
      bayesUpdate_one (by omega : 3 ≤ k), mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (p1CandidateTrans_nonneg' (by omega)); split_ifs
    · exact le_rfl
    · exact p2PolicyEval_one_le_div (n := k) hN (by omega) (by omega) (bayesUpdate n k r)
termination_by N - n
private lemma p2PolicyEval_one_mono_r {N n : ℕ} {r₁ r₂ : ℝ} (hN : 1 ≤ N)
    (hn_thr : p1Threshold N ≤ n) (hn : 2 ≤ n) (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ 1) :
    p2PolicyEval N n 1 r₁ ≤ p2PolicyEval N n 1 r₂ := by
  by_cases hnN : N ≤ n
  · rw [p2PolicyEval_of_le hnN, p2PolicyEval_of_le hnN]
  · rw [p2PolicyEval_of_lt (not_le.mp hnN), p2PolicyEval_of_lt (not_le.mp hnN)]
    refine sum_le_sum fun k hk ↦ ?_; rw [mem_Icc] at hk; have hnk : n < k := by omega
    have hmono_b := bayesUpdate_mono_p hn hnk ⟨hr₁, h12.trans hr₂⟩ ⟨hr₁.trans h12, hr₂⟩ h12
    rw [show p2TotalTrans n k 1 = p1CandidateTrans n k by simp [p2TotalTrans_apply],
      bayesUpdate_one (by omega : 3 ≤ k), mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (p1CandidateTrans_nonneg' (by omega))
    split_ifs with hq₁ hq₂ hq₂
    · exact le_rfl
    · exact absurd (hq₁.trans hmono_b) hq₂
    · exact p2PolicyEval_one_le_div (n := k) hN (by omega) (by omega) (bayesUpdate n k r₁)
    · exact p2PolicyEval_one_mono_r (n := k) hN (by omega) (by omega)
        (bayesUpdate_nonneg hn hnk hr₁ (h12.trans hr₂)) hmono_b
        (bayesUpdate_le_one hn hnk (hr₁.trans h12) hr₂)
termination_by N - n

private noncomputable def noArrivalUpdate (n : ℕ) (r : ℝ) : ℝ :=
  (r * (n : ℝ)) / (r * (n : ℝ) + (1 - r) * ((n : ℝ) - 1))
private lemma noArrivalUpdate_mem_Icc {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    noArrivalUpdate n r ∈ Set.Icc (0 : ℝ) 1 := by
  have hn1 := sub_one_pos' (by omega : 1 < n)
  have hden : 0 < r * (n : ℝ) + (1 - r) * ((n : ℝ) - 1) := by nlinarith
  exact ⟨div_nonneg (by positivity) hden.le, (div_le_one hden).mpr (by nlinarith)⟩
private lemma bayesUpdate_succ_noArrivalUpdate {n k : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr0 : 0 ≤ r) :
    bayesUpdate (n + 1) k (noArrivalUpdate n r) = bayesUpdate n k r := by
  let d := r * (n : ℝ) + (1 - r) * ((n : ℝ) - 1)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : d ≠ 0 := (show 0 < d by dsimp [d]; nlinarith [sub_one_pos' (by omega : 1 < n)]).ne'
  have h1 : 1 - noArrivalUpdate n r = ((1 - r) * ((n : ℝ) - 1)) / d := by
    rw [noArrivalUpdate, show r * (n : ℝ) + (1 - r) * ((n : ℝ) - 1) = d from rfl, one_sub_div hd]
    congr 1; dsimp [d]; ring
  rw [bayesUpdate_def, bayesUpdate_def, h1, noArrivalUpdate,
    show r * (n : ℝ) + (1 - r) * ((n : ℝ) - 1) = d from rfl, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right,
    show ((k : ℝ) - 2) * ((r * (n : ℝ)) / d) + (n : ℝ) * (((1 - r) * ((n : ℝ) - 1)) / d) =
      ((n : ℝ) / d) * (((k : ℝ) - 2) * r + ((n : ℝ) - 1) * (1 - r)) by ring,
    show ((k : ℝ) - 2) * ((r * (n : ℝ)) / d) + 2 * (n : ℝ) * (((1 - r) * ((n : ℝ) - 1)) / d) =
      ((n : ℝ) / d) * (((k : ℝ) - 2) * r + 2 * ((n : ℝ) - 1) * (1 - r)) by ring,
    mul_div_mul_left _ _ (div_ne_zero hn0 hd)]
private lemma bayesUpdate_succ_self {n : ℕ} {r : ℝ} (hn : 2 ≤ n) :
    bayesUpdate n (n + 1) r = 1 / (2 - r) := by
  rw [bayesUpdate_def]; push_cast
  rw [show ((n : ℝ) + 1 - 2) * r + ((n : ℝ) - 1) * (1 - r) = ((n : ℝ) - 1) * 1 by ring,
    show ((n : ℝ) + 1 - 2) * r + 2 * ((n : ℝ) - 1) * (1 - r) = ((n : ℝ) - 1) * (2 - r) by ring,
    mul_div_mul_left _ _ (sub_one_pos' (by omega : 1 < n)).ne']
private lemma p2PolicyEval_one_step {N n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hnN : n < N) (hr0 : 0 ≤ r) :
    ((n : ℝ) + 1) * p2PolicyEval N n 1 r =
      (if oslaThreshold N (n + 1) ≤ 1 / (2 - r) then ((n : ℝ) + 1) / (N : ℝ)
        else p2PolicyEval N (n + 1) 1 (1 / (2 - r))) +
        (n : ℝ) * p2PolicyEval N (n + 1) 1 (noArrivalUpdate n r) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [p2PolicyEval_of_lt hnN, Icc_succ_eq_insert hnN, sum_insert (by simp), mul_add]; congr 1
  · rw [show p2TotalTrans n (n + 1) 1 = p1CandidateTrans n (n + 1) by simp [p2TotalTrans_apply],
      p1CandidateTrans_succ_self (by omega), ← mul_assoc, mul_one_div_cancel hn1, one_mul,
      bayesUpdate_succ_self hn, bayesUpdate_one (by omega : 3 ≤ n + 1), mul_one, Nat.cast_add,
      Nat.cast_one]
  · rcases eq_or_lt_of_le (show n + 1 ≤ N from hnN) with heq | hlt
    · rw [← heq, Icc_eq_empty (by omega), sum_empty, p2PolicyEval_of_le le_rfl]; ring
    · rw [p2PolicyEval_of_lt hlt, show n + 1 + 1 = n + 2 from rfl, mul_sum, mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_; rw [mem_Icc] at hk
      rw [bayesUpdate_succ_noArrivalUpdate hn hr0, bayesUpdate_one (n := n) (by omega : 3 ≤ k),
        bayesUpdate_one (n := n + 1) (by omega : 3 ≤ k), ← mul_assoc, ← mul_assoc]
      congr 1; simp only [p2TotalTrans_apply, one_mul, sub_self, zero_mul, add_zero]
      rw [p1CandidateTrans_eq_mul_succ (by omega) hk.1, ← mul_assoc, mul_div_cancel₀ _ hn1]
private lemma p2PolicyEval_one_pred_self {N : ℕ} {q : ℝ} (hN : 3 ≤ N) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : p2PolicyEval N (N - 1) 1 q = 1 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 := bayesUpdate_nonneg (by omega : 2 ≤ N - 1) (by omega : N - 1 < N) hq0 hq1
  rw [p2PolicyEval_of_lt (by omega : N - 1 < N), Nat.sub_add_cancel (by omega : 1 ≤ N), Icc_self,
    sum_singleton, oslaThreshold_self, ite_eq_left_iff.mpr (fun hnot ↦ absurd hb0 hnot),
    bayesUpdate_one (by omega : 3 ≤ N), mul_one, div_self hN0, mul_one,
    show p2TotalTrans (N - 1) N 1 = p1CandidateTrans (N - 1) (N - 1 + 1) by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]; simp [p2TotalTrans_apply],
    p1CandidateTrans_succ_self (by omega), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
    sub_add_cancel]
private lemma oslaThreshold_pred_self {N : ℕ} (hN : 3 ≤ N) :
    oslaThreshold N (N - 1) = 1 / ((N : ℝ) - 1) := by
  have hN2 := (sub_two_pos' (by omega : 2 < N)).ne'
  rw [oslaThreshold_def, harmTail_def, secondTail_def, Nat.sub_add_cancel (by omega : 1 ≤ N),
    Icc_self, sum_singleton, sum_singleton, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
    show (N : ℝ) - 1 - 1 = (N : ℝ) - 2 by ring, div_mul_eq_div_div_swap, div_self hN2]; ring

private lemma p2Value_zero_lt_p2PolicyEval_one {N n : ℕ} {r : ℝ} (hN : 1 ≤ N)
    (hn_thr : p1Threshold N ≤ n) (hn : 2 ≤ n) (hnN : n + 1 < N) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    p2Value N n 0 < p2PolicyEval N n 1 r := by
  obtain ⟨hr'0, hr'1⟩ := noArrivalUpdate_mem_Icc hn hr0 hr1
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hstep_p := p2PolicyEval_one_step hn (by omega : n < N) hr0
  have hmul_z : ((n : ℝ) + 1) * p2Value N n 0 = ((n : ℝ) - 1) * p2Value N (n + 1) 0 +
      2 * max (((n : ℝ) + 1) / (2 * (N : ℝ))) (p2Value N (n + 1) (1 / 2)) := by
    rw [p2Value_zero_step hn (by omega : n < N)]; field_simp
  refine lt_of_mul_lt_mul_left ?_ hn1_pos.le
  rcases eq_or_lt_of_le (show n + 2 ≤ N by omega) with hbase | hstep
  · have hn1_eq : n + 1 = N - 1 := by omega
    have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_le : oslaThreshold N (n + 1) ≤ 1 / (2 - r) := by
      rw [hn1_eq, oslaThreshold_pred_self (by omega),
        div_le_div_iff₀ (sub_one_pos' (by omega : 1 < N)) (by linarith)]
      linarith [show (4 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 4 ≤ N)]
    have hmax_eq : max (((n : ℝ) + 1) / (2 * (N : ℝ))) (p2Value N (n + 1) (1 / 2)) =
        ((n : ℝ) + 1) / (2 * (N : ℝ)) := by
      rw [hn1_eq, p2Value_pred_self_eq (by omega) ⟨by norm_num, by norm_num⟩]
      exact max_eq_left ((div_le_div_iff₀ hN0 (by positivity)).mpr
        (by nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]))
    rw [hmul_z, hmax_eq, hstep_p, ite_eq_left_iff.mpr (fun hnot ↦ absurd hq_le hnot), hn1_eq,
      p2Value_pred_self_eq (by omega) ⟨le_rfl, zero_le_one⟩,
      p2PolicyEval_one_pred_self (by omega) hr'0 hr'1]
    exact (div_lt_div_iff_of_pos_right hN0).mp (by field_simp; linarith)
  · have hih_lt := p2Value_zero_lt_p2PolicyEval_one (n := n + 1) hN (by omega) (by omega)
      (by omega) hr'0 hr'1
    have hv0_nonneg : 0 ≤ p2Value N (n + 1) 0 := p2Value_nonneg N (n + 1) le_rfl zero_le_one
    have hv_half : 2 * p2Value N (n + 1) (1 / 2) =
        p2PolicyEval N (n + 1) 1 (1 / 2) + p2PolicyEval N (n + 1) 0 (1 / 2) := by
      rw [← p2PolicyEval_self (n := n + 1) hN (by omega) (by omega) (by norm_num) (by norm_num),
        p2PolicyEval_affine (n := n + 1) (by omega) (by norm_num) (by norm_num) (1 / 2)]; ring
    have hv0_le := (p2PolicyEval_le_p2Value (n := n + 1) (by omega) le_rfl zero_le_one
      (1 / 2)).trans hih_lt.le
    have hhalf_le : (1 : ℝ) / 2 ≤ 1 / (2 - r) :=
      (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
    have hmax : 2 * max (((n : ℝ) + 1) / (2 * (N : ℝ))) (p2Value N (n + 1) (1 / 2)) ≤
        (if oslaThreshold N (n + 1) ≤ 1 / (2 - r) then ((n : ℝ) + 1) / (N : ℝ)
          else p2PolicyEval N (n + 1) 1 (1 / (2 - r))) +
          p2PolicyEval N (n + 1) 1 (noArrivalUpdate n r) := by
      split_ifs with hq
      · rw [mul_max_of_nonneg _ _ (by positivity)]; refine max_le ?_ ?_
        · linarith [show 2 * (((n : ℝ) + 1) / (2 * (N : ℝ))) = ((n : ℝ) + 1) / (N : ℝ) by ring]
        · have h1_le := p2PolicyEval_one_le_div (n := n + 1) hN (by omega) (by omega) (1 / 2)
          rw [Nat.cast_add, Nat.cast_one] at h1_le; linarith
      · have hnot_v : ¬ (p2Value N (n + 1) (1 / 2) ≤ (((n + 1 : ℕ) : ℝ) * (1 / 2)) / (N : ℝ)) :=
          fun hle ↦ hq (((p2Value_le_iff_oslaThreshold_le hN (by omega) (by omega) (by norm_num)
            (by norm_num)).mp hle).trans hhalf_le)
        have hlt_v : ((n : ℝ) + 1) / (2 * (N : ℝ)) ≤ p2Value N (n + 1) (1 / 2) :=
          le_of_not_ge fun hge ↦ hnot_v (by convert hge using 1; push_cast; ring)
        rw [max_eq_right hlt_v]
        linarith [p2PolicyEval_one_mono_r (N := N) (n := n + 1) hN (by omega) (by omega)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf_le ((div_le_one (by linarith)).mpr (by linarith))]
    linarith [mul_lt_mul_of_pos_left hih_lt (sub_one_pos' (by omega : 1 < n))]
termination_by N - n
private lemma p2Value_zero_le_p2PolicyEval_one {N n : ℕ} {r : ℝ} (hN : 1 ≤ N)
    (hn_thr : p1Threshold N ≤ n) (hn : 2 ≤ n) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    p2Value N n 0 ≤ p2PolicyEval N n 1 r := by
  by_cases hnN : N ≤ n
  · rw [p2Value_of_le hnN, p2PolicyEval_of_le hnN]
  · rcases eq_or_lt_of_le (show n + 1 ≤ N by omega) with heq | hlt
    · rw [show n = N - 1 by omega, p2Value_pred_self_eq (by omega) ⟨le_rfl, zero_le_one⟩,
        p2PolicyEval_one_pred_self (by omega) hr0 hr1]
    · exact (p2Value_zero_lt_p2PolicyEval_one hN hn_thr hn hlt hr0 hr1).le

/-- Belief monotonicity of `p2Value` ($n^\ast \le n$, $2 \le n$, $0 \le r \le p \le 1$). -/
theorem p2Value_mono_p_of_le {N n : ℕ} {r p : ℝ} (hN : 1 ≤ N) (hn_thr : p1Threshold N ≤ n)
    (hn : 2 ≤ n) (hr0 : 0 ≤ r) (hrp : r ≤ p) (hp1 : p ≤ 1) :
    p2Value N n r ≤ p2Value N n p := by
  have hr1 : r ≤ 1 := hrp.trans hp1; have hp0 : 0 ≤ p := hr0.trans hrp
  have h0_le_1 := (p2PolicyEval_le_p2Value hn le_rfl zero_le_one r).trans
    (p2Value_zero_le_p2PolicyEval_one hN hn_thr hn hr0 hr1)
  have hpol_le : p2PolicyEval N n r r ≤ p2PolicyEval N n p r := by
    rw [p2PolicyEval_affine hn hr0 hr1 r, p2PolicyEval_affine hn hp0 hp1 r]; nlinarith
  exact (p2PolicyEval_self hN hn_thr hn hr0 hr1).symm.trans_le
    (hpol_le.trans (p2PolicyEval_le_p2Value hn hp0 hp1 r))

/-- Post-threshold belief monotonicity of `p2Value` ($n^\ast < n$, $0 \le r \le p \le 1$). -/
theorem p2Value_mono_p {N n : ℕ} {r p : ℝ} (hN : 1 ≤ N) (hn : p1Threshold N < n)
    (hr0 : 0 ≤ r) (hrp : r ≤ p) (hp1 : p ≤ 1) : p2Value N n r ≤ p2Value N n p := by
  have h1 := one_le_p1Threshold hN; exact p2Value_mono_p_of_le hN hn.le (by omega) hr0 hrp hp1

/-- Strict belief monotonicity of `p2Value` ($n^\ast \le n$, $2 \le n$, $n + 1 < N$, $r < p$). -/
theorem p2Value_strictMono_p {N n : ℕ} {r p : ℝ} (hN : 1 ≤ N) (hn_thr : p1Threshold N ≤ n)
    (hn : 2 ≤ n) (hnN : n + 1 < N) (hr0 : 0 ≤ r) (hrp : r < p) (hp1 : p ≤ 1) :
    p2Value N n r < p2Value N n p := by
  have hr1 : r ≤ 1 := hrp.le.trans hp1; have hp0 : 0 ≤ p := hr0.trans hrp.le
  have h0_lt_1 := (p2PolicyEval_le_p2Value hn le_rfl zero_le_one r).trans_lt
    (p2Value_zero_lt_p2PolicyEval_one hN hn_thr hn hnN hr0 hr1)
  have hpol_lt : p2PolicyEval N n r r < p2PolicyEval N n p r := by
    rw [p2PolicyEval_affine hn hr0 hr1 r, p2PolicyEval_affine hn hp0 hp1 r]; nlinarith
  exact ((p2PolicyEval_self hN hn_thr hn hr0 hr1).symm.trans_lt hpol_lt).trans_le
    (p2PolicyEval_le_p2Value hn hp0 hp1 r)

/-- Time monotonicity `p2Value N (n + 1) 0 ≤ p2Value N n 0` ($n^\ast \le n$, $n + 1 < N$). -/
theorem p2Value_zero_succ_le {N n : ℕ} (hN : 1 ≤ N) (hn_thr : p1Threshold N ≤ n) (hn : 2 ≤ n)
    (hnN : n + 1 < N) : p2Value N (n + 1) 0 ≤ p2Value N n 0 := by
  rw [p2Value_zero_step hn (by omega : n < N)]
  have hv_le_max := (p2Value_mono_p_of_le (N := N) (n := n + 1) hN (by omega) (by omega) le_rfl
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).trans
    (le_max_right (((n : ℝ) + 1) / (2 * (N : ℝ))) _)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum : (((n : ℝ) - 1) / ((n : ℝ) + 1)) * p2Value N (n + 1) 0 +
      (2 / ((n : ℝ) + 1)) * p2Value N (n + 1) 0 = p2Value N (n + 1) 0 := by field_simp; ring
  linarith [mul_le_mul_of_nonneg_left hv_le_max (by positivity : 0 ≤ 2 / ((n : ℝ) + 1))]

/-- Strict inequality `p2PreValue N n < p2Value N n 0` ($3 \le N$, $n^\ast \le n < N$). -/
theorem p2PreValue_lt_p2Value_zero_of_le {N n : ℕ} (hN : 3 ≤ N) (hn : p1Threshold N ≤ n)
    (hnN : n < N) : p2PreValue N n < p2Value N n 0 := by
  have hp_ge2 := two_le_p1Threshold_of_three_le hN
  induction hd : N - 1 - n generalizing n with
  | zero =>
    rw [show n = N - 1 by omega, p2PreValue_pred_self (by omega),
      p2Value_pred_self_eq hN ⟨le_rfl, zero_le_one⟩]; positivity
  | succ d ih =>
    have hn1_lt : n + 1 < N := by omega
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hih := ih (n := n + 1) (by omega) hn1_lt (by omega)
    have hlin : ((n : ℝ) / ((n : ℝ) + 1)) * p2Value N (n + 1) 0 +
        (1 / ((n : ℝ) + 1)) * p2Value N (n + 1) 0 = p2Value N (n + 1) 0 := by field_simp
    linarith [p2PreValue_step_after (by omega) (by omega) hnN,
      p2Value_zero_succ_le (by omega) hn (by omega) hn1_lt,
      mul_lt_mul_of_pos_left hih (div_pos (Nat.cast_pos.mpr (by omega : 0 < n)) hn1_pos)]

/-- Strict post-threshold inequality $v(n, -1) < v(n, 0)$ for $n^\ast < n < N$. -/
theorem p2PreValue_lt_p2Value_zero {N n : ℕ} (hn : p1Threshold N < n) (hnN : n < N) :
    p2PreValue N n < p2Value N n 0 := by
  have h1 := one_le_p1Threshold (by omega : 1 ≤ N)
  exact p2PreValue_lt_p2Value_zero_of_le (by omega : 3 ≤ N) hn.le hnN

/-! ### Part 3: Cutoff bounds, survival identities, and artificial-decision analysis -/

/-- Player 2's rank-2 one-step reward never exceeds Player 1's one-step reward for $1 \le n$. -/
theorem p2Rank2OneStepReward_le_p1OneStepReward {N n : ℕ} (hn : 1 ≤ n) :
    p2Rank2OneStepReward N n ≤ p1OneStepReward N n := by
  rw [p2Rank2OneStepReward_def, p1OneStepReward_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [secondTail_def, harmTail_def]; refine sum_le_sum fun k hk ↦ ?_
  rw [mem_Icc] at hk; by_cases hk2 : k = 2
  · subst hk2; rw [show n = 1 by omega]; norm_num
  · have hpos := mul_pos (sub_one_pos' (by omega : 1 < k)) (sub_two_pos' (by omega : 2 < k))
    have hk2_ne := (sub_two_pos' (by omega : 2 < k)).ne'
    have hle : (n : ℝ) - 1 ≤ (k : ℝ) - 2 := by
      linarith [show (n + 1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk.1]
    exact (div_le_div_of_nonneg_right hle hpos.le).trans_eq (by field_simp)

/-- For $2 n^\ast \le k$, Player 2's OSLA threshold satisfies `oslaThreshold N k ≤ 1 / 2`. -/
theorem oslaThreshold_le_half_of_two_mul_p1Threshold_le {N k : ℕ} (hN : 1 ≤ N)
    (hk : 2 * p1Threshold N ≤ k) : oslaThreshold N k ≤ 1 / 2 := by
  have h1 := one_le_p1Threshold hN
  rw [← p2OneStepReward_le_iff_oslaThreshold_le hN (by omega), p2OneStepReward_def]
  linarith [p2Rank2OneStepReward_le_p1OneStepReward (N := N) (by omega : 1 ≤ k),
    p1Value_eq_p1OneStepReward_of_ge (N := N) (n := k) (by omega) (by omega),
    p1Value_anti N (show p1Threshold N ≤ k by omega),
    (p1Value_le_div_iff h1 (p1Threshold_le N)).mpr le_rfl,
    div_le_div_of_nonneg_right (c := (N : ℝ)) (show (p1Threshold N : ℝ) ≤ (k : ℝ) * (1 / 2) by
      linarith [show (2 * p1Threshold N : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]) (by positivity)]

/-- Whenever `n + 1 < nextAcceptCutoff N n r`, `nextAcceptCutoff N n r ≤ 2 * n`. -/
theorem nextAcceptCutoff_le_two_mul {N n : ℕ} {r : ℝ} (hN : 1 ≤ N) (hn_thr : p1Threshold N ≤ n)
    (hn : 2 ≤ n) (hnN : n < N) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hlt : n + 1 < nextAcceptCutoff N n r) : nextAcceptCutoff N n r ≤ 2 * n := by
  set k := nextAcceptCutoff N n r - 1
  have hq_gt := bayesUpdate_lt_oslaThreshold_of_mem_Icc (p := r) hnN
    (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hb_ge_half : (1 : ℝ) / 2 ≤ bayesUpdate n k r := by
    rw [← bayesUpdate_zero hn (k := k)]
    exact bayesUpdate_mono_p hn (by omega : n < k) ⟨le_rfl, zero_le_one⟩ ⟨hr0, hr1⟩ hr0
  have hlt_2thr : k < 2 * p1Threshold N := by
    by_contra! hge; linarith [oslaThreshold_le_half_of_two_mul_p1Threshold_le hN hge]
  omega

/-- Exact difference identity for $t(r; n, k) - t(p; n, k)$ when $3 \le k$. -/
theorem p2TotalTrans_sub {n k : ℕ} (hk : 3 ≤ k) (r p : ℝ) :
    p2TotalTrans n k r - p2TotalTrans n k p =
      ((n : ℝ) * (p - r) * (2 * ((n : ℝ) - 1) - ((k : ℝ) - 2))) /
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 := (sub_one_pos' (by omega : 1 < k)).ne'
  have hk2 := (sub_two_pos' (by omega : 2 < k)).ne'
  rw [p2TotalTrans_apply, p2TotalTrans_apply, p1CandidateTrans_apply, p2Rank2Trans_apply]
  field_simp; ring

/-- For $3 \le k \le 2 n$ and $r \le p$, `p2TotalTrans n k p ≤ p2TotalTrans n k r`. -/
theorem p2TotalTrans_anti_of_le_two_mul {n k : ℕ} {r p : ℝ} (hk : 3 ≤ k) (hk2n : k ≤ 2 * n)
    (hrp : r ≤ p) : p2TotalTrans n k p ≤ p2TotalTrans n k r := by
  have h2n : (k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hk2n
  linarith [p2TotalTrans_sub (n := n) hk r p,
    show 0 ≤ ((n : ℝ) * (p - r) * (2 * ((n : ℝ) - 1) - ((k : ℝ) - 2))) /
      ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) from
      div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hrp)) (by linarith))
        (mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (sub_one_pos' (by omega)))
          (sub_two_pos' (by omega))).le]
private lemma one_sub_linear_sum_trans {n k₀ : ℕ} (hn : 2 ≤ n) (hk₀ : n + 1 ≤ k₀) {a b : ℝ}
    (hab : a + b = 1) :
    1 - (∑ k ∈ Icc (n + 1) (k₀ - 1), (a * p1CandidateTrans n k + b * p2Rank2Trans n k)) =
      a * ((n : ℝ) / ((k₀ : ℝ) - 1)) +
        b * (((n : ℝ) * ((n : ℝ) - 1)) / (((k₀ : ℝ) - 1) * ((k₀ : ℝ) - 2))) := by
  have hs1 := one_sub_sum_p1CandidateTrans (N := k₀ - 1) (n := n) (by omega) (by omega)
  have hs2 := one_sub_sum_p2Rank2Trans (N := k₀ - 1) (n := n) hn (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ k₀), Nat.cast_one] at hs1 hs2
  rw [show (k₀ : ℝ) - 1 - 1 = (k₀ : ℝ) - 2 by ring] at hs2
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linear_combination a * hs1 + b * hs2 - hab

/-- Survival probability $P(T > k_0 - 1)$ before moment `k₀` under reference belief `r`. -/
noncomputable def appendixASurvival (r : ℝ) (n k₀ : ℕ) : ℝ :=
  (r * (n : ℝ)) / ((k₀ : ℝ) - 1) +
    ((1 - r) * (n : ℝ) * ((n : ℝ) - 1)) / (((k₀ : ℝ) - 1) * ((k₀ : ℝ) - 2))
theorem appendixASurvival_def (r : ℝ) (n k₀ : ℕ) :
    appendixASurvival r n k₀ = (r * (n : ℝ)) / ((k₀ : ℝ) - 1) +
      ((1 - r) * (n : ℝ) * ((n : ℝ) - 1)) / (((k₀ : ℝ) - 1) * ((k₀ : ℝ) - 2)) := by rfl
@[simp, grind =] theorem appendixASurvival_apply (r : ℝ) (n k₀ : ℕ) :
    appendixASurvival r n k₀ = (r * (n : ℝ)) / ((k₀ : ℝ) - 1) +
      ((1 - r) * (n : ℝ) * ((n : ℝ) - 1)) / (((k₀ : ℝ) - 1) * ((k₀ : ℝ) - 2)) := by rfl

/-- Complement of total arrival probabilities over $\{n + 1, \dots, k_0 - 1\}$. -/
theorem one_sub_sum_p2TotalTrans {n k₀ : ℕ} (hn : 2 ≤ n) (hk₀ : n + 1 ≤ k₀) (r : ℝ) :
    1 - (∑ k ∈ Icc (n + 1) (k₀ - 1), p2TotalTrans n k r) = appendixASurvival r n k₀ := by
  simp only [p2TotalTrans_apply]
  rw [one_sub_linear_sum_trans hn hk₀ (by ring), appendixASurvival_apply]; ring

/-- Posterior survival belief $\tilde{s}[p; n, k_0]$ given no decision point before `k₀`. -/
noncomputable def appendixATildeS (r p : ℝ) (n k₀ : ℕ) : ℝ :=
  (p * ((1 - p + r) * ((k₀ : ℝ) - 2) + (p - r) * ((n : ℝ) - 1))) /
    (r * ((k₀ : ℝ) - 2) + (1 - r) * ((n : ℝ) - 1))
theorem appendixATildeS_def (r p : ℝ) (n k₀ : ℕ) :
    appendixATildeS r p n k₀ = (p * ((1 - p + r) * ((k₀ : ℝ) - 2) + (p - r) * ((n : ℝ) - 1))) /
      (r * ((k₀ : ℝ) - 2) + (1 - r) * ((n : ℝ) - 1)) := by rfl
@[simp, grind =] theorem appendixATildeS_apply (r p : ℝ) (n k₀ : ℕ) :
    appendixATildeS r p n k₀ = (p * ((1 - p + r) * ((k₀ : ℝ) - 2) + (p - r) * ((n : ℝ) - 1))) /
      (r * ((k₀ : ℝ) - 2) + (1 - r) * ((n : ℝ) - 1)) := by rfl

private lemma appendixASurvival_denom_pos {n k₀ : ℕ} {r : ℝ} (hn : 2 ≤ n) (hk₀ : n + 1 ≤ k₀)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 < r * ((k₀ : ℝ) - 2) + (1 - r) * ((n : ℝ) - 1) := by
  have hn1 := sub_one_pos' (by omega : 1 < n); have hk2 := sub_two_pos' (by omega : 2 < k₀)
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos; · linarith
  linarith [mul_pos hr_pos hk2, mul_nonneg (sub_nonneg.mpr hr1) hn1.le]
private lemma appendixASurvival_eq_mul_div {n k₀ : ℕ} (hk₀ : 3 ≤ k₀) (r : ℝ) :
    appendixASurvival r n k₀ = ((n : ℝ) / (((k₀ : ℝ) - 1) * ((k₀ : ℝ) - 2))) *
      (r * ((k₀ : ℝ) - 2) + (1 - r) * ((n : ℝ) - 1)) := by
  have hk1 := (sub_one_pos' (by omega : 1 < k₀)).ne'
  have hk2 := (sub_two_pos' (by omega : 2 < k₀)).ne'
  rw [appendixASurvival_apply]; field_simp

/-- Split representation of `p2Value N n r` via `appendixASurvival` and `appendixATildeS`. -/
theorem p2Value_eq_ap2 {N n : ℕ} {r : ℝ} (hN : 1 ≤ N) (hn_thr : p1Threshold N ≤ n) (hn : 2 ≤ n)
    (hnN : n < N) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    p2Value N n r = (∑ k ∈ Icc (n + 1) (nextAcceptCutoff N n r - 1),
        p2TotalTrans n k r * p2Value N k (bayesUpdate n k r)) +
      appendixASurvival r n (nextAcceptCutoff N n r) *
        p2OneStepReward N (nextAcceptCutoff N n r - 1)
          (appendixATildeS r r n (nextAcceptCutoff N n r)) := by
  rw [p2Value_eq_split_cutoff hN hn_thr hn hnN hr0 hr1]; congr 1
  set k₀ := nextAcceptCutoff N n r
  obtain ⟨hk₀_ge, _⟩ := mem_Icc.mp (nextAcceptCutoff_mem_Icc hn hnN hr0 hr1)
  let D : ℝ := r * ((k₀ : ℝ) - 2) + (1 - r) * ((n : ℝ) - 1)
  have hD : D ≠ 0 := (appendixASurvival_denom_pos hn hk₀_ge hr0 hr1).ne'
  have hk1 := (sub_one_pos' (by omega : 1 < k₀)).ne'
  have hk2 := (sub_two_pos' (by omega : 2 < k₀)).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsurv : appendixASurvival r n k₀ = ((n : ℝ) / (((k₀ : ℝ) - 1) * ((k₀ : ℝ) - 2))) * D :=
    appendixASurvival_eq_mul_div (by omega) r
  have hs_self : appendixATildeS r r n k₀ = (r * ((k₀ : ℝ) - 2)) / D := by
    rw [appendixATildeS_apply]; change _ / D = _; congr 1; ring
  have h1_sub : 1 - appendixATildeS r r n k₀ = ((1 - r) * ((n : ℝ) - 1)) / D := by
    rw [hs_self, one_sub_div hD]; congr 1; dsimp [D]; ring
  rw [p2OneStepReward_eq_sum, Nat.sub_add_cancel (by omega : 1 ≤ k₀),
    Nat.cast_sub (by omega : 1 ≤ k₀), Nat.cast_one, mul_add, ← mul_assoc,
    show appendixASurvival r n k₀ * ((((k₀ : ℝ) - 1) * appendixATildeS r r n k₀) / (N : ℝ)) =
      ((n : ℝ) * r) / (N : ℝ) by rw [hsurv, hs_self]; field_simp [hD], ← mul_assoc,
    show appendixASurvival r n k₀ *
      ((((1 - appendixATildeS r r n k₀) * ((k₀ : ℝ) - 1) * ((k₀ : ℝ) - 1 - 1))) / (N : ℝ)) =
      ((1 - r) * (n : ℝ) * ((n : ℝ) - 1)) / (N : ℝ) by
      rw [hsurv, h1_sub, show (k₀ : ℝ) - 1 - 1 = (k₀ : ℝ) - 2 by ring]; field_simp [hD],
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_; rw [mem_Icc] at hk
  have hk1' := (sub_one_pos' (by omega : 1 < k)).ne'
  have hk2' := (sub_two_pos' (by omega : 2 < k)).ne'; field_simp

/-- Conditional survival identity given $R_n = 1$ over $k \in \{n + 1, \dots, k_0 - 1\}$. -/
theorem appendixACondSurv1_eq {n k₀ : ℕ} (hn : 2 ≤ n) (hk₀ : n + 1 ≤ k₀) (r p : ℝ) :
    1 - (∑ k ∈ Icc (n + 1) (k₀ - 1), ((n : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) +
        ((n : ℝ) * (p - r) * (2 * ((n : ℝ) - 1) - ((k : ℝ) - 2))) /
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)))) =
      (((1 - p + r) * (n : ℝ)) / ((k₀ : ℝ) - 1)) +
        (((p - r) * (n : ℝ) * ((n : ℝ) - 1)) / (((k₀ : ℝ) - 1) * ((k₀ : ℝ) - 2))) := by
  rw [show (∑ k ∈ Icc (n + 1) (k₀ - 1), _) = ∑ k ∈ Icc (n + 1) (k₀ - 1),
        ((1 - p + r) * p1CandidateTrans n k + (p - r) * p2Rank2Trans n k) from
      sum_congr rfl fun k hk ↦ by
        rw [mem_Icc] at hk; rw [← p2TotalTrans_sub (by omega : 3 ≤ k) r p, p2TotalTrans_apply,
          p2TotalTrans_apply, p1CandidateTrans_apply]; ring,
    one_sub_linear_sum_trans hn hk₀ (by ring)]; ring

/-- Conditional survival identity given $R_n = 2$ over $k \in \{n + 1, \dots, k_0 - 1\}$. -/
theorem appendixACondSurv2_eq {n k₀ : ℕ} (hn : 2 ≤ n) (hk₀ : n + 1 ≤ k₀) (r p : ℝ) :
    1 - (∑ k ∈ Icc (n + 1) (k₀ - 1),
        ((2 * (n : ℝ) * ((n : ℝ) - 1)) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) +
          ((n : ℝ) * (p - r) * (2 * ((n : ℝ) - 1) - ((k : ℝ) - 2))) /
            ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)))) =
      (((1 + p - r) * (n : ℝ) * ((n : ℝ) - 1)) / (((k₀ : ℝ) - 1) * ((k₀ : ℝ) - 2))) -
        (((p - r) * (n : ℝ)) / ((k₀ : ℝ) - 1)) := by
  rw [show (∑ k ∈ Icc (n + 1) (k₀ - 1), _) = ∑ k ∈ Icc (n + 1) (k₀ - 1),
        ((r - p) * p1CandidateTrans n k + (1 + p - r) * p2Rank2Trans n k) from
      sum_congr rfl fun k hk ↦ by
        rw [mem_Icc] at hk; rw [← p2TotalTrans_sub (by omega : 3 ≤ k) r p, p2TotalTrans_apply,
          p2TotalTrans_apply, p2Rank2Trans_apply]; ring,
    one_sub_linear_sum_trans hn hk₀ (by ring)]; ring

/-- Bayes-ratio derivation of `appendixATildeS r p n k₀` from `appendixASurvival r n k₀`. -/
theorem appendixATildeS_eq_bayes_ratio {n k₀ : ℕ} {r : ℝ} (hn : 2 ≤ n) (hk₀ : n + 1 ≤ k₀)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (p : ℝ) :
    (((((1 - p + r) * (n : ℝ)) / ((k₀ : ℝ) - 1)) +
        (((p - r) * (n : ℝ) * ((n : ℝ) - 1)) / (((k₀ : ℝ) - 1) * ((k₀ : ℝ) - 2)))) * p) /
      appendixASurvival r n k₀ = appendixATildeS r p n k₀ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 := (sub_one_pos' (by omega : 1 < k₀)).ne'
  have hk2 := (sub_two_pos' (by omega : 2 < k₀)).ne'
  have hden := (appendixASurvival_denom_pos hn hk₀ hr0 hr1).ne'
  rw [appendixASurvival_eq_mul_div (by omega) r, appendixATildeS_apply,
    div_eq_div_iff (mul_ne_zero (div_ne_zero hn0 (mul_ne_zero hk1 hk2)) hden) hden]; field_simp

/-- Derivative of `appendixATildeS r · n k₀` with respect to $p$. -/
theorem hasDerivAt_appendixATildeS {n k₀ : ℕ} {r : ℝ} (hn : 2 ≤ n) (hk₀ : n + 1 ≤ k₀)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (p : ℝ) :
    HasDerivAt (fun x ↦ appendixATildeS r x n k₀)
      ((((k₀ : ℝ) - 2) + (2 * p - r) * (((n : ℝ) - 1) - ((k₀ : ℝ) - 2))) /
        (r * ((k₀ : ℝ) - 2) + (1 - r) * ((n : ℝ) - 1))) p := by
  let c₁ : ℝ := (1 + r) * ((k₀ : ℝ) - 2) - r * ((n : ℝ) - 1)
  let c₂ : ℝ := ((n : ℝ) - 1) - ((k₀ : ℝ) - 2)
  let d : ℝ := r * ((k₀ : ℝ) - 2) + (1 - r) * ((n : ℝ) - 1)
  have hd0 : d ≠ 0 := (appendixASurvival_denom_pos hn hk₀ hr0 hr1).ne'
  rw [show (fun x ↦ appendixATildeS r x n k₀) = fun x ↦ (c₁ * x + c₂ * (x * x)) / d by
    ext x; simp only [appendixATildeS_apply, c₁, c₂, d]; ring]
  refine ((((hasDerivAt_id p).const_mul c₁).add
    (((hasDerivAt_id p).mul (hasDerivAt_id p)).const_mul c₂)).div_const d).congr_deriv ?_
  exact (div_eq_div_iff hd0 hd0).mpr (by dsimp [c₁, c₂, d]; ring)

/-- Strict monotonicity of `appendixATildeS r · n k₀` on `Set.Icc r 1` when $k_0 \le 2 n$. -/
theorem appendixATildeS_strictMono {n k₀ : ℕ} {r : ℝ} (hn : 2 ≤ n) (hk₀ : n + 1 ≤ k₀)
    (hk₀_le : k₀ ≤ 2 * n) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    StrictMonoOn (fun p ↦ appendixATildeS r p n k₀) (Set.Icc r 1) := by
  intro p₁ hp₁ p₂ hp₂ hp; dsimp only
  have hn1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_ge : (n + 1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀
  have hk_le : (k₀ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hk₀_le
  have hfac : 0 < ((1 + r) * ((k₀ : ℝ) - 2) - r * ((n : ℝ) - 1)) -
      (p₁ + p₂) * (((k₀ : ℝ) - 2) - ((n : ℝ) - 1)) := by
    rcases eq_or_lt_of_le (show (n : ℝ) - 1 ≤ (k₀ : ℝ) - 2 by linarith) with heq | hlt
    · rw [← heq]; nlinarith
    · nlinarith [mul_lt_mul_of_pos_right (show p₁ + p₂ < 2 by linarith [hp₁.2, hp₂.2])
        (by linarith : 0 < ((k₀ : ℝ) - 2) - ((n : ℝ) - 1))]
  rw [← sub_pos, appendixATildeS_apply, appendixATildeS_apply, ← sub_div,
    show p₂ * ((1 - p₂ + r) * ((k₀ : ℝ) - 2) + (p₂ - r) * ((n : ℝ) - 1)) -
        p₁ * ((1 - p₁ + r) * ((k₀ : ℝ) - 2) + (p₁ - r) * ((n : ℝ) - 1)) =
      (p₂ - p₁) * (((1 + r) * ((k₀ : ℝ) - 2) - r * ((n : ℝ) - 1)) -
        (p₁ + p₂) * (((k₀ : ℝ) - 2) - ((n : ℝ) - 1))) by ring]
  exact div_pos (mul_pos (sub_pos.mpr hp) hfac) (appendixASurvival_denom_pos hn hk₀ hr0 hr1)

/-- Posterior rank-1 belief $\tilde{q}[p; n, k]$ under unconditional artificial decisions. -/
noncomputable def appendixATildeQ (r p : ℝ) (n k : ℕ) : ℝ :=
  (p * (p2TotalTrans n k r - p2TotalTrans n k p) + p2Rank1JointTrans n k p) / p2TotalTrans n k r
theorem appendixATildeQ_def (r p : ℝ) (n k : ℕ) : appendixATildeQ r p n k =
    (p * (p2TotalTrans n k r - p2TotalTrans n k p) + p2Rank1JointTrans n k p) /
      p2TotalTrans n k r := by rfl
@[simp, grind =] theorem appendixATildeQ_apply (r p : ℝ) (n k : ℕ) : appendixATildeQ r p n k =
    (p * (p2TotalTrans n k r - p2TotalTrans n k p) + p2Rank1JointTrans n k p) /
      p2TotalTrans n k r := by rfl

/-- Strict posterior dominance `bayesUpdate n k r < appendixATildeQ r p n k` ($k < 2 n$). -/
theorem bayesUpdate_lt_appendixATildeQ {n k : ℕ} {r p : ℝ} (hn : 2 ≤ n) (hnk : n < k)
    (hk2n : k < 2 * n) (hr0 : 0 ≤ r) (hrp : r < p) (hp1 : p ≤ 1) :
    bayesUpdate n k r < appendixATildeQ r p n k := by
  have htr_pos := p2TotalTrans_pos hn hnk hr0 (hrp.le.trans hp1)
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 := sub_one_pos' (by omega : 1 < k); have hk2 := sub_two_pos' (by omega : 2 < k)
  have hsub_pos : 0 < p * (p2TotalTrans n k r - p2TotalTrans n k p) := by
    rw [p2TotalTrans_sub (by omega : 3 ≤ k) r p]
    refine mul_pos (by linarith) (div_pos (mul_pos (mul_pos hn0 (sub_pos.mpr hrp)) ?_)
      (mul_pos (mul_pos hk0 hk1) hk2))
    linarith [show (k + 1 : ℝ) ≤ 2 * (n : ℝ) by exact_mod_cast hk2n]
  have htr_cmp : p2Rank2Trans n k / 2 ≤ p1CandidateTrans n k := by
    rw [p2Rank2Trans_apply, p1CandidateTrans_apply, div_div,
      div_le_div_iff₀ (mul_pos (mul_pos (mul_pos hk0 hk1) hk2) zero_lt_two) (mul_pos hk1 hk0)]
    have hnk' : (n + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
    linarith [mul_nonneg (mul_nonneg hn0.le (mul_pos hk0 hk1).le)
      (by linarith : 0 ≤ ((k : ℝ) - 2) - ((n : ℝ) - 1))]
  have hjoint_ge : p2TotalTrans n k r * bayesUpdate n k r ≤ p2Rank1JointTrans n k p := by
    rw [p2TotalTrans_mul_bayesUpdate hn hnk hr0 (hrp.le.trans hp1), p2Rank1JointTrans_apply,
      p2Rank1JointTrans_apply]; nlinarith
  rw [appendixATildeQ_apply, lt_div_iff₀ htr_pos]; linarith
private lemma p2Value_eq_p2OneStepReward_of_succ_accept {N n : ℕ} {p : ℝ} (hN : 1 ≤ N)
    (hn_thr : p1Threshold N ≤ n) (hn : 2 ≤ n) (hnN : n < N) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hacc : oslaThreshold N (n + 1) ≤ bayesUpdate n (n + 1) p) :
    p2Value N n p = p2OneStepReward N n p := by
  rw [p2Value_of_lt hnN p, ← sum_p2TotalTrans_mul_eq_p2OneStepReward hn hp0 hp1]
  refine sum_congr rfl fun k hk ↦ ?_; rw [mem_Icc] at hk; congr 1
  exact max_eq_left ((p2Value_le_iff_oslaThreshold_le hN (by omega) hk.2
    (bayesUpdate_nonneg hn (by omega) hp0 hp1) (bayesUpdate_le_one hn (by omega) hp0 hp1)).mpr
    ((oslaThreshold_anti hN (by omega) hk.1 hk.2).trans
      (hacc.trans (bayesUpdate_mono_k hn (by omega) hk.1 hp0 hp1))))

/-- Concrete genuine-carrier counterexample at $(N, n, r, p) = (15, 6, 0, 1 / 4)$ showing that
`p2Value 15 6 (1 / 4)` is strictly smaller than the split continuation formula evaluated at
`appendixATildeQ` and `appendixATildeS`. -/
theorem appendixA_a3_literal_counterexample :
    p1Threshold 15 = 6 ∧ nextAcceptCutoff 15 6 0 = 9 ∧
      p2Value 15 6 (1 / 4) <
        (∑ k ∈ Icc 7 8, p2TotalTrans 6 k 0 * p2Value 15 k (appendixATildeQ 0 (1 / 4) 6 k)) +
          appendixASurvival 0 6 9 * p2OneStepReward 15 8 (appendixATildeS 0 (1 / 4) 6 9) := by
  have hh8 : harmTail 15 8 = 237371 / 360360 := by
    rw [harmTail_def, show Icc 9 15 = {9, 10, 11, 12, 13, 14, 15} by decide]; norm_num
  have hsh (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 15) := harmTail_sub_succ (N := 15) h1 h2
  have hh7 : harmTail 15 7 = 288851 / 360360 := by linarith [hsh 7 (by decide) (by decide), hh8]
  have hh6 : harmTail 15 6 = 348911 / 360360 := by linarith [hsh 6 (by decide) (by decide), hh7]
  have hh9 : harmTail 15 9 = 192326 / 360360 := by linarith [hsh 8 (by decide) (by decide), hh8]
  have hst (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 15) := secondTail_eq_one_sub h1 h2
  have hs7 : secondTail 15 7 = 4 / 7 := by rw [hst 7 (by decide) (by decide)]; norm_num
  have hs8 : secondTail 15 8 = 1 / 2 := by rw [hst 8 (by decide) (by decide)]; norm_num
  have hq8 : oslaThreshold 15 8 = 180180 / 303169 := by rw [oslaThreshold_def, hh8, hs8]; norm_num
  have hq9 : oslaThreshold 15 9 = 154440 / 322474 := by
    rw [oslaThreshold_def, hh9, hst 9 (by decide) (by decide)]; norm_num
  have hp15 : p1Threshold 15 = 6 := (p1Threshold_eq_iff (by decide) (by decide)).mpr
    ⟨by rw [hh6]; norm_num, fun n _ hn6 ↦ by
      linarith [hsh 5 (by decide) (by decide), harmTail_anti 15 (show n ≤ 5 by omega), hh6]⟩
  have hk0_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h8 : bayesUpdate 6 8 p < oslaThreshold 15 8)
      (h9 : oslaThreshold 15 9 ≤ bayesUpdate 6 9 p) : nextAcceptCutoff 15 6 p = 9 :=
    have hgt8 : 8 < nextAcceptCutoff 15 6 p := not_le.mp fun hle8 ↦ h8.not_ge
      (oslaThreshold_le_bayesUpdate_of_mem_Icc (by decide) (by omega) (by decide) (by decide)
        hp0 hp1 (mem_Icc.mpr ⟨hle8, by decide⟩))
    have hle9 : nextAcceptCutoff 15 6 p ≤ 9 := not_lt.mp fun hgt9 ↦ h9.not_gt
      (bayesUpdate_lt_oslaThreshold_of_mem_Icc (by decide) (mem_Icc.mpr ⟨by decide, by omega⟩))
    by omega
  refine ⟨hp15, hk0_eq 0 le_rfl zero_le_one (by rw [bayesUpdate_zero (by decide), hq8]; norm_num)
    (by rw [bayesUpdate_zero (by decide), hq9]; norm_num), ?_⟩
  have hk0_q := hk0_eq (1 / 4) (by norm_num) (by norm_num)
    (by rw [bayesUpdate_def, hq8]; norm_num) (by rw [bayesUpdate_def, hq9]; norm_num)
  have hvk (k : ℕ) (p : ℝ)
      (h : 6 ≤ k ∧ k < 15 ∧ 0 ≤ p ∧ p ≤ 1 ∧ oslaThreshold 15 (k + 1) ≤ bayesUpdate k (k + 1) p) :=
    p2Value_eq_p2OneStepReward_of_succ_accept (by decide) (by omega) (by omega) h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2
  rw [p2Value_eq_ap2 (by decide) (by omega) (by decide) (by decide) (by norm_num) (by norm_num),
    hk0_q, show 9 - 1 = 8 from rfl, show Icc 7 8 = {7, 8} by decide, sum_insert (by decide),
    sum_singleton, sum_insert (by decide), sum_singleton,
    show bayesUpdate 6 7 (1 / 4) = 4 / 7 by rw [bayesUpdate_def]; norm_num,
    show bayesUpdate 6 8 (1 / 4) = 7 / 12 by rw [bayesUpdate_def]; norm_num,
    show appendixATildeQ 0 (1 / 4) 6 7 = 17 / 32 by
      simp [p2TotalTrans_apply, p2Rank1JointTrans_apply, p1CandidateTrans_apply,
        p2Rank2Trans_apply]; norm_num,
    show appendixATildeQ 0 (1 / 4) 6 8 = 11 / 20 by
      simp [p2TotalTrans_apply, p2Rank1JointTrans_apply, p1CandidateTrans_apply,
        p2Rank2Trans_apply]; norm_num,
    hvk 7 (4 / 7) (by rw [bayesUpdate_def, hq8]; norm_num),
    hvk 8 (7 / 12) (by rw [bayesUpdate_def, hq9]; norm_num),
    hvk 7 (17 / 32) (by rw [bayesUpdate_def, hq8]; norm_num),
    hvk 8 (11 / 20) (by rw [bayesUpdate_def, hq9]; norm_num)]
  simp only [p2TotalTrans_apply, p1CandidateTrans_apply, p2Rank2Trans_apply,
    appendixASurvival_apply, appendixATildeS_apply, p2OneStepReward_def, p1OneStepReward_def,
    p2Rank2OneStepReward_def, hh7, hh8, hs7, hs8]; norm_num

end Papers.arxiv_2409_04153
