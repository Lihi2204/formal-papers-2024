module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canh V. Pham, "Enhanced Deterministic
   Approximation Algorithm for Non-monotone Submodular Maximization under Knapsack Constraint
   with Linear Query Complexity", arXiv:2405.12252, https://arxiv.org/abs/2405.12252. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold Schedule and Iteration Bounds for Algorithm 1 (`\EDL`)

This module formalizes the geometric density-threshold schedule and iteration-count bounds of
Algorithm 1 (`\EDL`, `main.tex:220-227`) in Canh V. Pham, *Enhanced Deterministic Approximation
Algorithm for Non-monotone Submodular Maximization under Knapsack Constraint with Linear Query
Complexity* (`arXiv:2405.12252`).

## Main definitions

* `Papers.arxiv_2405_12252.epsPrime`: `\epsilon' = \epsilon / 14` (`main.tex:220`).
* `Papers.arxiv_2405_12252.edlLastIter`:
  `\lceil \log_{1/(1-\epsilon')}(19/\epsilon'^2) \rceil + 1` (`main.tex:225`).
* `Papers.arxiv_2405_12252.edlThreshold`: `\theta_i = 19 M (1 - \epsilon')^i / (5 \epsilon' B)`
  (`main.tex:227`).

## Main results

* `Papers.arxiv_2405_12252.edlThreshold_last_le`: final threshold upper bound
  `\theta_L \le \epsilon'(1 - \epsilon') M / (5 B)` (`main.tex:209,270`).
* `Papers.arxiv_2405_12252.exists_edlThreshold_window`: existence of an iteration `j ≤ L` with
  `(1 - \epsilon') \opt / (5 B) \le \theta_j < \opt / (5 B)` (`main.tex:430,463-466`).
* `Papers.arxiv_2405_12252.edlLastIter_real_bound`,
  `Papers.arxiv_2405_12252.edlLastIter_real_bound_half`: explicit `O(\log(1/\epsilon)/\epsilon)`
  bounds on the number of outer-loop passes.
-/

public section

namespace Papers.arxiv_2405_12252

/-- Scaled accuracy parameter `\epsilon' = \epsilon / 14` (`main.tex:220`). -/
noncomputable def epsPrime (ε : ℝ) : ℝ := ε / 14

/-- Final iteration index `L = \lceil \log_{1/(1-\epsilon')}(19/\epsilon'^2) \rceil + 1` of the
outer loop of Algorithm 1 (`main.tex:225`). -/
noncomputable def edlLastIter (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (19 / (epsPrime ε) ^ 2) / Real.log (1 / (1 - epsPrime ε))) + 1

/-- Density threshold `\theta_i = 19 M (1 - \epsilon')^i / (5 \epsilon' B)` at iteration `i`
(`main.tex:227`). -/
noncomputable def edlThreshold (M B ε : ℝ) (i : ℕ) : ℝ :=
  19 * M * (1 - epsPrime ε) ^ i / (5 * epsPrime ε * B)

/-- Scaling identity `14 * \epsilon' = \epsilon`. -/
theorem epsPrime_mul_14 (ε : ℝ) : 14 * epsPrime ε = ε := by
  unfold epsPrime; ring

/-- Positivity of `\epsilon'` when `0 < \epsilon`. -/
theorem epsPrime_pos {ε : ℝ} (hε : 0 < ε) : 0 < epsPrime ε := by
  unfold epsPrime; linarith

/-- Upper bound `\epsilon' < 1 / 14` when `\epsilon < 1`. -/
theorem epsPrime_lt_inv_14 {ε : ℝ} (hε : ε < 1) : epsPrime ε < 1 / 14 := by
  unfold epsPrime; linarith

/-- Positivity of `1 - \epsilon'` when `\epsilon < 1`. -/
theorem one_sub_epsPrime_pos {ε : ℝ} (hε : ε < 1) : 0 < 1 - epsPrime ε := by
  unfold epsPrime; linarith

/-- Upper bound `1 - \epsilon' < 1` when `0 < \epsilon`. -/
theorem one_sub_epsPrime_lt_one {ε : ℝ} (hε : 0 < ε) : 1 - epsPrime ε < 1 := by
  unfold epsPrime; linarith

/-- Non-negativity of `\theta_i`. -/
theorem edlThreshold_nonneg {M B ε : ℝ} (hM : 0 ≤ M) (hB : 0 < B)
    (hε0 : 0 < ε) (hε1 : ε < 1) (i : ℕ) :
    0 ≤ edlThreshold M B ε i := by
  unfold edlThreshold
  have h1 : 0 < epsPrime ε := epsPrime_pos hε0
  have h2 : 0 < 1 - epsPrime ε := one_sub_epsPrime_pos hε1
  positivity

/-- Initial threshold `\theta_0 = 19 M / (5 \epsilon' B)`. -/
theorem edlThreshold_zero (M B ε : ℝ) :
    edlThreshold M B ε 0 = 19 * M / (5 * epsPrime ε * B) := by
  simp [edlThreshold]

/-- Geometric decay relation `\theta_{i + 1} = (1 - \epsilon') \theta_i`. -/
theorem edlThreshold_succ (M B ε : ℝ) (i : ℕ) :
    edlThreshold M B ε (i + 1) = (1 - epsPrime ε) * edlThreshold M B ε i := by
  simp only [edlThreshold, pow_succ]
  ring

/-- The threshold sequence `\theta_i` is antitone in `i`. -/
theorem edlThreshold_antitone {M B ε : ℝ} (hM : 0 ≤ M) (hB : 0 < B)
    (hε0 : 0 < ε) (hε1 : ε < 1) {i j : ℕ} (hij : i ≤ j) :
    edlThreshold M B ε j ≤ edlThreshold M B ε i := by
  unfold edlThreshold
  have h1 : 0 < epsPrime ε := epsPrime_pos hε0
  have h2 : 0 ≤ 1 - epsPrime ε := (one_sub_epsPrime_pos hε1).le
  have h3 : 1 - epsPrime ε ≤ 1 := (one_sub_epsPrime_lt_one hε0).le
  have hpow : (1 - epsPrime ε) ^ j ≤ (1 - epsPrime ε) ^ i :=
    pow_le_pow_of_le_one h2 h3 hij
  have hden : 0 < 5 * epsPrime ε * B := by positivity
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by linarith)) hden.le

/-- Upper bound on the final threshold `\theta_{last}` (`main.tex:209,270`):
`\theta_L \le \epsilon'(1 - \epsilon') M / (5 B)`. -/
theorem edlThreshold_last_le {M B ε : ℝ} (hM : 0 ≤ M) (hB : 0 < B)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    edlThreshold M B ε (edlLastIter ε) ≤ epsPrime ε * (1 - epsPrime ε) * M / (5 * B) := by
  set ep := epsPrime ε
  have hep0 : 0 < ep := epsPrime_pos hε0
  have h1m0 : 0 < 1 - ep := one_sub_epsPrime_pos hε1
  have h1m1 : 1 - ep < 1 := one_sub_epsPrime_lt_one hε0
  have hr_gt1 : 1 < 1 / (1 - ep) := one_lt_one_div h1m0 h1m1
  have hlog_r_pos : 0 < Real.log (1 / (1 - ep)) := Real.log_pos hr_gt1
  have ha_pos : 0 < 19 / ep ^ 2 := by positivity
  set k := Nat.ceil (Real.log (19 / ep ^ 2) / Real.log (1 / (1 - ep)))
  have hk_ge : Real.log (19 / ep ^ 2) / Real.log (1 / (1 - ep)) ≤ (k : ℝ) := Nat.le_ceil _
  have hlog_le : Real.log (19 / ep ^ 2) ≤ Real.log ((1 / (1 - ep)) ^ k) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog_r_pos).mp hk_ge
  have ha_le_pow : 19 / ep ^ 2 ≤ (1 / (1 - ep)) ^ k := by
    have hrk_pos : 0 < (1 / (1 - ep)) ^ k := by positivity
    exact (Real.log_le_log_iff ha_pos hrk_pos).mp hlog_le
  have hpow_le : (1 - ep) ^ k ≤ ep ^ 2 / 19 := by
    rw [one_div_pow] at ha_le_pow
    have hpow_pos : 0 < (1 - ep) ^ k := by positivity
    have hmul : (19 / ep ^ 2) * (1 - ep) ^ k ≤ 1 := by
      calc (19 / ep ^ 2) * (1 - ep) ^ k
          ≤ (1 / (1 - ep) ^ k) * (1 - ep) ^ k :=
            mul_le_mul_of_nonneg_right ha_le_pow hpow_pos.le
        _ = 1 := one_div_mul_cancel hpow_pos.ne'
    calc (1 - ep) ^ k
        = (ep ^ 2 / 19) * ((19 / ep ^ 2) * (1 - ep) ^ k) := by field_simp [hep0.ne']
      _ ≤ (ep ^ 2 / 19) * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = ep ^ 2 / 19 := mul_one _
  have hpow_succ : (1 - ep) ^ (k + 1) ≤ (1 - ep) * (ep ^ 2 / 19) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hpow_le h1m0.le
  unfold edlThreshold edlLastIter
  change 19 * M * (1 - ep) ^ (k + 1) / (5 * ep * B) ≤ ep * (1 - ep) * M / (5 * B)
  have hden : 0 < 5 * ep * B := by positivity
  calc 19 * M * (1 - ep) ^ (k + 1) / (5 * ep * B)
      ≤ 19 * M * ((1 - ep) * (ep ^ 2 / 19)) / (5 * ep * B) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_succ (by linarith)) hden.le
    _ = ep * (1 - ep) * M / (5 * B) := by field_simp [hep0.ne', hB.ne']

/-- Existence of an iteration `j ≤ edlLastIter ε` with
`(1 - \epsilon') \opt / (5 B) \le \theta_j < \opt / (5 B)` (`main.tex:430,463-466`). -/
theorem exists_edlThreshold_window {M opt B ε : ℝ}
    (hopt : 0 < opt) (hM_le : M ≤ opt) (hopt_le : opt ≤ 19 * M)
    (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ j ≤ edlLastIter ε,
      (1 - epsPrime ε) * opt / (5 * B) ≤ edlThreshold M B ε j ∧
      edlThreshold M B ε j < opt / (5 * B) := by
  classical
  have hM0 : 0 ≤ M := by linarith
  have hep0 : 0 < epsPrime ε := epsPrime_pos hε0
  have hep1 : epsPrime ε < 1 := (epsPrime_lt_inv_14 hε1).trans (by norm_num)
  have h1m0 : 0 < 1 - epsPrime ε := one_sub_epsPrime_pos hε1
  have hlast : edlThreshold M B ε (edlLastIter ε) < opt / (5 * B) := by
    have h1 := edlThreshold_last_le hM0 hB hε0 hε1
    have h2 : epsPrime ε * (1 - epsPrime ε) * M < opt := by
      have hprod : epsPrime ε * (1 - epsPrime ε) < 1 := by nlinarith
      nlinarith
    have h3 : epsPrime ε * (1 - epsPrime ε) * M / (5 * B) < opt / (5 * B) :=
      div_lt_div_of_pos_right h2 (by positivity)
    exact h1.trans_lt h3
  have hex : ∃ j, edlThreshold M B ε j < opt / (5 * B) := ⟨edlLastIter ε, hlast⟩
  let j := Nat.find hex
  have hj_lt : edlThreshold M B ε j < opt / (5 * B) := Nat.find_spec hex
  have hj_le : j ≤ edlLastIter ε := Nat.find_min' hex hlast
  have h0_ge : opt / (5 * B) ≤ edlThreshold M B ε 0 := by
    rw [edlThreshold_zero]
    have h1 : opt / (5 * B) ≤ opt / (5 * epsPrime ε * B) := by
      have hden1 : 0 < 5 * epsPrime ε * B := by positivity
      have hden2 : 5 * epsPrime ε * B ≤ 5 * B := by nlinarith
      exact div_le_div_of_nonneg_left hopt.le hden1 hden2
    have h2 : opt / (5 * epsPrime ε * B) ≤ 19 * M / (5 * epsPrime ε * B) :=
      div_le_div_of_nonneg_right hopt_le (by positivity)
    exact h1.trans h2
  have hj_ne0 : j ≠ 0 := by
    intro h0
    rw [h0] at hj_lt
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne0
  have hk_not : ¬ edlThreshold M B ε k < opt / (5 * B) :=
    Nat.find_min hex (by omega)
  have hk_ge : opt / (5 * B) ≤ edlThreshold M B ε k := le_of_not_gt hk_not
  refine ⟨j, hj_le, ?_, hj_lt⟩
  rw [hk, edlThreshold_succ]
  have hmul : (1 - epsPrime ε) * (opt / (5 * B)) ≤ (1 - epsPrime ε) * edlThreshold M B ε k :=
    mul_le_mul_of_nonneg_left hk_ge h1m0.le
  linarith [show (1 - epsPrime ε) * (opt / (5 * B)) = (1 - epsPrime ε) * opt / (5 * B) by ring]

/-- Explicit real upper bound on `(2 * edlLastIter ε + 7)` for `ε ∈ (0, 1)`. -/
private theorem edlLastIter_real_tight {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((2 * edlLastIter ε + 7 : ℕ) : ℝ) ≤ (291 + 56 * Real.log (1 / ε)) / ε := by
  set ep := epsPrime ε
  have hep0 : 0 < ep := epsPrime_pos hε0
  have h1m0 : 0 < 1 - ep := one_sub_epsPrime_pos hε1
  have hlog_inv_ge : ep ≤ Real.log (1 / (1 - ep)) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos h1m0]
  have hlog_num_nonneg : 0 ≤ Real.log (19 / ep ^ 2) := by
    apply Real.log_nonneg
    have hep1 : ep < 1 := (epsPrime_lt_inv_14 hε1).trans (by norm_num)
    have hsq : ep ^ 2 < 1 := by nlinarith
    exact (one_le_div (by positivity)).mpr (by linarith)
  have hlog_3724 : Real.log 3724 ≤ 10 := by
    have hq : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
      have := Real.add_one_le_exp (1 / 4 : ℝ); linarith
    have hpow : (5 / 4 : ℝ) ^ 40 ≤ (Real.exp (1 / 4)) ^ 40 := by gcongr
    have hexp10 : (Real.exp (1 / 4 : ℝ)) ^ 40 = Real.exp 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hnum : (3724 : ℝ) ≤ (5 / 4 : ℝ) ^ 40 := by norm_num
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
  have hlog_num_le : Real.log (19 / ep ^ 2) ≤ 10 + 2 * Real.log (1 / ε) := by
    have heq : 19 / ep ^ 2 = 3724 * (1 / ε) ^ 2 := by
      unfold ep epsPrime; field_simp [hε0.ne']; norm_num
    rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith
  have hdiv_le : Real.log (19 / ep ^ 2) / Real.log (1 / (1 - ep)) ≤
      (10 + 2 * Real.log (1 / ε)) / ep :=
    (div_le_div_of_nonneg_left hlog_num_nonneg hep0 hlog_inv_ge).trans
      (div_le_div_of_nonneg_right hlog_num_le hep0.le)
  have hdiv_nonneg : 0 ≤ Real.log (19 / ep ^ 2) / Real.log (1 / (1 - ep)) :=
    div_nonneg hlog_num_nonneg (hep0.trans_le hlog_inv_ge).le
  have hceil_lt := Nat.ceil_lt_add_one hdiv_nonneg
  have hconv : (10 + 2 * Real.log (1 / ε)) / ep = (140 + 28 * Real.log (1 / ε)) / ε := by
    unfold ep epsPrime; field_simp [hε0.ne']; ring
  have hlast_le : (edlLastIter ε : ℝ) ≤ (140 + 28 * Real.log (1 / ε)) / ε + 2 := by
    unfold edlLastIter; push_cast; linarith
  have h11 : (11 : ℝ) ≤ 11 / ε := by rw [le_div_iff₀ hε0]; linarith
  push_cast
  have hcomb : 2 * ((140 + 28 * Real.log (1 / ε)) / ε + 2) + 7 =
      (280 + 56 * Real.log (1 / ε)) / ε + 11 := by ring
  have hcomb2 : (280 + 56 * Real.log (1 / ε)) / ε + 11 / ε =
      (291 + 56 * Real.log (1 / ε)) / ε := by ring
  linarith

/-- Explicit real upper bound on `(2 * edlLastIter ε + 7)` for `ε ∈ (0, 1)`. -/
theorem edlLastIter_real_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((2 * edlLastIter ε + 7 : ℕ) : ℝ) ≤ 300 * (1 + Real.log (1 / ε)) / ε := by
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1.le)
  refine (edlLastIter_real_tight hε0 hε1).trans (div_le_div_of_nonneg_right ?_ hε0.le)
  linarith

/-- For `ε ∈ (0, 1/2]`, `(2 * edlLastIter ε + 7)` is bounded by `650 * log (1 / ε) / ε`. -/
theorem edlLastIter_real_bound_half {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ((2 * edlLastIter ε + 7 : ℕ) : ℝ) ≤ 650 * Real.log (1 / ε) / ε := by
  have hε1 : ε < 1 := by linarith
  have h2le : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hhalf_le_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hneg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
    have hexp_le : Real.exp (1 / 2) ≤ 2 := by
      have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      nlinarith
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp_le
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 / ε) :=
    hhalf_le_log2.trans (Real.log_le_log (by norm_num) h2le)
  refine (edlLastIter_real_tight hε0 hε1).trans (div_le_div_of_nonneg_right ?_ hε0.le)
  linarith

end Papers.arxiv_2405_12252
