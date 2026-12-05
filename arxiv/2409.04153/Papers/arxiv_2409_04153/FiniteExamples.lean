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

public import Papers.arxiv_2409_04153.EquilibriumTheory
public import Papers.arxiv_2409_04153.PermutationModel

/-!
# Finite-Horizon Equilibrium Solutions, History Dependence at $N = 50$, and Non-Monotonicity

This module formalizes Section 3 of Ramsey (`arXiv:2409.04153v1`) under standard Lean axioms:
exact rational dynamic-programming mirrors with `@[simp]` cast bridges to `ℝ`, history-dependent
optimal responses and exact equilibrium values at $N = 50$, and finite-horizon equilibrium tables
and non-monotonicity across $N \in \{3, 4, 5, 6, 7, 8, 9, 10, 20\}$.

## Main declarations
* `Papers.arxiv_2409_04153.p2TotalTransRat`, `Papers.arxiv_2409_04153.p2OneStepRewardRat`,
  `Papers.arxiv_2409_04153.p2ValueRat`, `Papers.arxiv_2409_04153.p2PreValueRat`
* `Papers.arxiv_2409_04153.p1Threshold_50`, `Papers.arxiv_2409_04153.p2PreThreshold_50`,
  `Papers.arxiv_2409_04153.p2_second_cand_accept_50_iff`,
  `Papers.arxiv_2409_04153.optimal_response_history_dependent_50`,
  `Papers.arxiv_2409_04153.p2Value_50_21_two_thirds`,
  `Papers.arxiv_2409_04153.p2PreValue_50_zero_eq_rat`
* `Papers.arxiv_2409_04153.p1Threshold_small_N`,
  `Papers.arxiv_2409_04153.p2PreValue_small_N_zero`,
  `Papers.arxiv_2409_04153.p2PreValue_non_monotone_in_N`

## Source correspondence
* `\label{ex1}`, `\label{p}` (`sec_inc.tex`, lines 757–832): `p1Threshold_50`,
  `oslaThreshold_50_table_bounds`, `historyBelief_50_table_eq`,
  `p2_first_cand_accept_50_iff`–`p2_fourth_cand_accept_50`,
  `optimal_response_history_dependent_50`.
* `\label{exam1}`–`\label{exam7}` (`sec_inc.tex`, lines 834–925): `p2Value_50_eq_exam1`,
  `p2Value_50_21_two_thirds`, `ex1_exam2_literal_ne`, `p2PreThreshold_50`,
  `p2Value_50_eq_exam3`–`p2PreValue_50_eq_exam7`, `p2PreValue_50_zero_bounds`.
* `\label{tab2c}` (`sec_inc.tex`, lines 931–964): `p1Threshold_small_N`–`p2PreValue_small_N_zero`,
  `p2PreValue_4_zero_eq_expectedV2Pi1`, `p2PreValue_non_monotone_in_N`.

## Formalization Notes
* Equation `\label{exam2}` (`sec_inc.tex`, line 851) prints $\frac{7}{5}$ instead of
  $\frac{(1 - 2/3) \cdot 21 \cdot 20}{50} = \frac{14}{5}$ on the second sum in $v(21, 2/3)$; see
  `p2Value_50_21_two_thirds` and `ex1_exam2_literal_ne`.
-/

public section
namespace Papers.arxiv_2409_04153
open Finset

/-! ### Part 1: Exact rational dynamic-programming mirror and cast bridges -/

/-- Exact rational counterpart of `p2TotalTrans`. -/
def p2TotalTransRat (n k : ℕ) (p : ℚ) : ℚ :=
  p * ((n : ℚ) / (((k : ℚ) - 1) * (k : ℚ))) +
    (1 - p) * ((2 * (n : ℚ) * ((n : ℚ) - 1)) / ((k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2)))
theorem p2TotalTransRat_def (n k : ℕ) (p : ℚ) :
    p2TotalTransRat n k p = p * ((n : ℚ) / (((k : ℚ) - 1) * (k : ℚ))) +
      (1 - p) * ((2 * (n : ℚ) * ((n : ℚ) - 1)) / ((k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2))) := by
  rw [p2TotalTransRat]
/-- Exact rational counterpart of `p2OneStepReward`. -/
def p2OneStepRewardRat (N n : ℕ) (p : ℚ) : ℚ :=
  p * (((n : ℚ) / N) * harmTailRat N n) + (1 - p) * (((n : ℚ) / N) * secondTailRat N n)
theorem p2OneStepRewardRat_def (N n : ℕ) (p : ℚ) : p2OneStepRewardRat N n p =
    p * (((n : ℚ) / N) * harmTailRat N n) + (1 - p) * (((n : ℚ) / N) * secondTailRat N n) := by
  rw [p2OneStepRewardRat]
/-- Exact rational counterpart of Player 2's post-threshold DP value `p2Value`. -/
def p2ValueRat (N n : ℕ) (p : ℚ) : ℚ :=
  if N ≤ n then 0 else ∑ k ∈ Icc (n + 1) N, p2TotalTransRat n k p *
    if oslaThresholdRat N k ≤ bayesUpdateRat n k p then
      ((k : ℚ) * bayesUpdateRat n k p) / (N : ℚ)
    else if n < k then p2ValueRat N k (bayesUpdateRat n k p) else 0
termination_by N - n
theorem p2ValueRat_def (N n : ℕ) (p : ℚ) :
    p2ValueRat N n p = if N ≤ n then 0 else ∑ k ∈ Icc (n + 1) N, p2TotalTransRat n k p *
      if oslaThresholdRat N k ≤ bayesUpdateRat n k p then
        ((k : ℚ) * bayesUpdateRat n k p) / (N : ℚ)
      else if n < k then p2ValueRat N k (bayesUpdateRat n k p) else 0 := by rw [p2ValueRat]
/-- Exact rational counterpart of Player 2's pre-threshold value `p2PreValue`. -/
def p2PreValueRat (N n : ℕ) : ℚ :=
  if p1Threshold N - 1 ≤ n then
    ∑ k ∈ Icc (n + 1) N, ((n : ℚ) / (((k : ℚ) - 1) * (k : ℚ))) * p2ValueRat N k 0
  else (1 / ((n : ℚ) + 1)) * max (((n : ℚ) + 1) / (N : ℚ)) (p2PreValueRat N (n + 1)) +
    ((n : ℚ) / ((n : ℚ) + 1)) * p2PreValueRat N (n + 1)
termination_by N - n
decreasing_by have := p1Threshold_le N; omega
theorem p2PreValueRat_def (N n : ℕ) :
    p2PreValueRat N n = if p1Threshold N - 1 ≤ n then
        ∑ k ∈ Icc (n + 1) N, ((n : ℚ) / (((k : ℚ) - 1) * (k : ℚ))) * p2ValueRat N k 0
      else (1 / ((n : ℚ) + 1)) * max (((n : ℚ) + 1) / (N : ℚ)) (p2PreValueRat N (n + 1)) +
        ((n : ℚ) / ((n : ℚ) + 1)) * p2PreValueRat N (n + 1) := by rw [p2PreValueRat]
/-- Real cast bridge for `p2TotalTransRat`. -/
@[simp] theorem cast_p2TotalTransRat (n k : ℕ) (p : ℚ) :
    (p2TotalTransRat n k p : ℝ) = p2TotalTrans n k (p : ℝ) := by
  rw [p2TotalTransRat_def, p2TotalTrans_def, p1CandidateTrans_def, p2Rank2Trans_def]
  push_cast; rfl
/-- Real cast bridge for `p2OneStepRewardRat`. -/
@[simp] theorem cast_p2OneStepRewardRat (N n : ℕ) (p : ℚ) :
    (p2OneStepRewardRat N n p : ℝ) = p2OneStepReward N n (p : ℝ) := by
  rw [p2OneStepRewardRat_def, p2OneStepReward_def, p1OneStepReward_def, p2Rank2OneStepReward_def]
  push_cast; rw [cast_harmTailRat, cast_secondTailRat]
/-- Real cast bridge for `p2ValueRat` when `1 ≤ N`, `p1Threshold N ≤ n`, `2 ≤ n`, `0 ≤ p ≤ 1`. -/
@[simp] theorem cast_p2ValueRat {N n : ℕ} {p : ℚ} (hN : 1 ≤ N) (hn_thr : p1Threshold N ≤ n)
    (hn : 2 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (p2ValueRat N n p : ℝ) = p2Value N n (p : ℝ) := by
  by_cases hle : N ≤ n
  · rw [p2ValueRat_def, p2Value_of_le hle]; simp [hle]
  · have hp0R : (0 : ℝ) ≤ p := by exact_mod_cast hp0
    have hp1R : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
    rw [p2ValueRat_def]; simp only [hle, ↓reduceIte]
    rw [p2Value_of_lt (not_le.mp hle) (p : ℝ), Rat.cast_sum]; refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk; have hnk : n < k := by omega
    have hb0R := bayesUpdate_nonneg hn hnk hp0R hp1R
    have hb1R := bayesUpdate_le_one hn hnk hp0R hp1R
    have hb0 : 0 ≤ bayesUpdateRat n k p := by rw [← Rat.cast_nonneg (K := ℝ)]; simpa using hb0R
    have hb1 : bayesUpdateRat n k p ≤ 1 := by rw [← Rat.cast_le (K := ℝ)]; simpa using hb1R
    have ih := cast_p2ValueRat (N := N) (n := k) hN (by omega) (by omega) hb0 hb1
    have hq' : oslaThresholdRat N k ≤ bayesUpdateRat n k p ↔
        oslaThreshold N k ≤ bayesUpdate n k (p : ℝ) := by
      rw [← Rat.cast_le (K := ℝ), cast_oslaThresholdRat, cast_bayesUpdateRat]
    simp only [hnk, ↓reduceIte]; rw [Rat.cast_mul, cast_p2TotalTransRat]; congr 1
    split_ifs with hq
    · rw [max_eq_left ((p2Value_le_iff_oslaThreshold_le hN (by omega) hk.2 hb0R hb1R).mpr
        (hq'.mp hq))]; push_cast; rw [cast_bayesUpdateRat]
    · rw [ih, cast_bayesUpdateRat, max_eq_right (le_of_not_ge
        (mt (p2Value_le_iff_oslaThreshold_le hN (by omega) hk.2 hb0R hb1R).mp (mt hq'.mpr hq)))]
termination_by N - n
decreasing_by omega
/-- Real cast bridge for `p2PreValueRat` for every `N ≥ 3` and moment `n`. -/
@[simp] theorem cast_p2PreValueRat {N : ℕ} (hN : 3 ≤ N) (n : ℕ) :
    (p2PreValueRat N n : ℝ) = p2PreValue N n := by
  have hp2 : 2 ≤ p1Threshold N := two_le_p1Threshold_of_three_le hN
  rw [p2PreValueRat_def]; split_ifs with hge
  · rw [p2PreValue_of_ge hge, Rat.cast_sum]; refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk; rw [Rat.cast_mul, cast_p2ValueRat (by omega) (by omega) (by omega) le_rfl
      zero_le_one, p1CandidateTrans_def]; push_cast; rfl
  · rw [p2PreValue_of_lt (not_le.mp hge)]; push_cast; rw [cast_p2PreValueRat hN (n + 1)]
termination_by N - n
decreasing_by have := p1Threshold_le N; omega

/-! ### Internal structural helpers -/

private lemma harmTail_eq_add_succ {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    harmTail N n = 1 / (n : ℝ) + harmTail N (n + 1) := by linarith [harmTail_sub_succ hn hnN]
private lemma p1Threshold_eq_of_adjacent {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    (hle : harmTail N m ≤ 1) (hgt : 1 < harmTail N (m - 1)) : p1Threshold N = m :=
  (p1Threshold_eq_iff (by omega) hmN).mpr ⟨hle, fun _ _ _ ↦
    hgt.trans_le (harmTail_anti N (by omega))⟩
private lemma oslaThreshold_eq_closed {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    oslaThreshold N n = (1 - ((n : ℝ) - 1) / ((N : ℝ) - 1)) /
      (2 - ((n : ℝ) - 1) / ((N : ℝ) - 1) - harmTail N n) := by
  rw [oslaThreshold_def, secondTail_eq_one_sub hn hnN]; ring_nf
private lemma oslaThreshold_le_half_iff_of_adjacent {N n₁ n : ℕ} (hN : 1 ≤ N)
    (hn : p1Threshold N < n) (hnN : n ≤ N) (hn₁_gt : p1Threshold N < n₁) (hn₁_le : n₁ ≤ N)
    (hle : oslaThreshold N n₁ ≤ 1 / 2)
    (hgt : p1Threshold N + 1 < n₁ → 1 / 2 < oslaThreshold N (n₁ - 1)) :
    oslaThreshold N n ≤ 1 / 2 ↔ n₁ ≤ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ (oslaThreshold_anti hN hn₁_gt h hnN).trans hle⟩
  by_contra hlt
  linarith [oslaThreshold_anti hN hn (by omega : n ≤ n₁ - 1) (by omega), hgt (by omega)]
private lemma p2Value_eq_p2OneStepReward_of_next {N n : ℕ} {p : ℝ} (hN : 1 ≤ N)
    (hn_thr : p1Threshold N ≤ n) (hn : 2 ≤ n) (hnN : n ≤ N) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hnext : n < N → oslaThreshold N (n + 1) ≤ bayesUpdate n (n + 1) p) :
    p2Value N n p = p2OneStepReward N n p := by
  rcases eq_or_lt_of_le hnN with rfl | hlt
  · simp [p2OneStepReward_def, p1OneStepReward_def, p2Rank2OneStepReward_def]
  · rw [p2Value_of_lt hlt p, ← sum_p2TotalTrans_mul_eq_p2OneStepReward hn hp0 hp1]
    refine sum_congr rfl fun k hk ↦ ?_; rw [mem_Icc] at hk; have hnk : n < k := by omega
    have hqk := (oslaThreshold_anti hN (by omega) hk.1 hk.2).trans
      ((hnext hlt).trans (bayesUpdate_mono_k hn (by omega) hk.1 hp0 hp1))
    rw [max_eq_left ((p2Value_le_iff_oslaThreshold_le hN (by omega) hk.2
      (bayesUpdate_nonneg hn hnk hp0 hp1) (bayesUpdate_le_one hn hnk hp0 hp1)).mpr hqk)]
private lemma nextAcceptCutoff_eq_of_iff {N n c : ℕ} {p : ℝ} (hN : 1 ≤ N)
    (hn_thr : p1Threshold N ≤ n) (hn : 2 ≤ n) (hnN : n < N) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc_ge : n + 1 ≤ c) (hc_le : c ≤ N) (hge : oslaThreshold N c ≤ bayesUpdate n c p)
    (hlt : n + 1 < c → bayesUpdate n (c - 1) p < oslaThreshold N (c - 1)) :
    nextAcceptCutoff N n p = c := by
  have hmem := mem_Icc.mp (nextAcceptCutoff_mem_Icc hn hnN hp0 hp1); apply le_antisymm
  · by_contra! hg; linarith [bayesUpdate_lt_oslaThreshold_of_mem_Icc (k := c) (p := p) hnN
      (mem_Icc.mpr ⟨hc_ge, by omega⟩)]
  · by_contra! hs; linarith [oslaThreshold_le_bayesUpdate_of_mem_Icc (k := c - 1) (p := p) hN
      hn_thr hn hnN hp0 hp1 (mem_Icc.mpr ⟨by omega, by omega⟩), hlt (by omega)]
private lemma p2_accept_chain_iff {N : ℕ} {μ : List ℕ} (hN : 1 ≤ N) (hμ : μ ≠ [])
    (hchain : List.IsChain (· < ·) μ) (hge : ∀ x ∈ μ, 2 ≤ x)
    (hthr : p1Threshold N < μ.getLast hμ) (hle : μ.getLast hμ ≤ N) :
    (p2Value N (μ.getLast hμ) (historyBelief μ) ≤
        (μ.getLast hμ : ℝ) * historyBelief μ / (N : ℝ) ↔
      oslaThreshold N (μ.getLast hμ) ≤ historyBelief μ) ∧
      (μ.length : ℝ) / ((μ.length : ℝ) + 1) ≤ historyBelief μ :=
  ⟨p2Value_le_iff_oslaThreshold_le hN hthr hle
    (le_trans (by positivity) (div_succ_le_historyBelief hμ hchain hge))
    (historyBelief_lt_one hμ hchain hge).le, div_succ_le_historyBelief hμ hchain hge⟩
private lemma getLast_ge_of_chain : ∀ {x : ℕ} {tl : List ℕ},
    List.IsChain (· < ·) (x :: tl) → x + tl.length ≤ (x :: tl).getLast (by simp)
  | _, [], _ => by simp
  | _, _ :: _, h => by
    obtain ⟨_, htl⟩ := List.isChain_cons_cons.mp h
    have ih := getLast_ge_of_chain htl; simp at ih ⊢; omega
private lemma p2PreThreshold_eq_one_of_le {N : ℕ} (hN : 1 ≤ N)
    (hle : p2PreValue N 1 ≤ 1 / (N : ℝ)) : p2PreThreshold N = 1 := by
  have := (p2PreThreshold_bounds hN).1; by_contra hne
  linarith [div_lt_p2PreValue_of_lt_p2PreThreshold le_rfl (by omega : 1 < p2PreThreshold N)]
private lemma p2PreThreshold_eq_of_adjacent {N n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    (hlt_thr : n₀ < p1Threshold N) (hle : p2PreValue N n₀ ≤ (n₀ : ℝ) / (N : ℝ))
    (hgt : (((n₀ - 1 : ℕ) : ℝ) / (N : ℝ)) < p2PreValue N (n₀ - 1)) :
    p2PreThreshold N = n₀ := by
  refine le_antisymm (not_lt.mp fun h ↦ ?_) (not_lt.mp fun h ↦ ?_)
  · linarith [div_lt_p2PreValue_of_lt_p2PreThreshold (by omega) h]
  · linarith [p2PreValue_le_div_of_p2PreThreshold_le (N := N) (m := n₀ - 1) (by omega) (by omega)]
private lemma p2PreValue_zero_of_preThreshold {N n₀ ns : ℕ} (hns : p1Threshold N = ns)
    (hn₀ : p2PreThreshold N = n₀) (h2 : 2 ≤ n₀) (hlt : n₀ < ns) :
    p2PreValue N 0 = (((n₀ - 1 : ℕ) : ℝ) / (N : ℝ)) * (∑ k ∈ Icc n₀ (ns - 1), 1 / ((k : ℝ) - 1)) +
      (((n₀ - 1 : ℕ) : ℝ) / ((ns - 1 : ℕ) : ℝ)) * p2PreValue N (ns - 1) := by
  rw [p2PreValue_eq_of_lt_p2PreThreshold (by omega), hn₀,
    p2PreValue_eq_sum_of_p2PreThreshold_pred_le (by omega) (by omega) (by omega),
    show n₀ - 1 + 1 = n₀ by omega, hns]
private lemma p2Value_zero_split_of_n1 {N k n₁ : ℕ} (hN : 3 ≤ N) (hk_thr : p1Threshold N ≤ k)
    (hk2 : 2 ≤ k) (hkn₁ : k ≤ n₁ - 2) (hn₁_le : n₁ ≤ N)
    (hn₁_iff : ∀ m, p1Threshold N < m → m ≤ N → (oslaThreshold N m ≤ 1 / 2 ↔ n₁ ≤ m)) :
    p2Value N k 0 = 2 * (k : ℝ) * ((k : ℝ) - 1) * (∑ j ∈ Icc (k + 1) (n₁ - 1),
        p2Value N j (1 / 2) / ((j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2))) +
      (((k : ℝ) * ((k : ℝ) - 1)) / (N : ℝ)) * (1 / ((n₁ : ℝ) - 2) - 1 / ((N : ℝ) - 1)) := by
  have hcut : nextAcceptCutoff N k 0 = n₁ :=
    nextAcceptCutoff_eq_of_iff (c := n₁) (p := 0) (by omega) hk_thr hk2 (by omega) le_rfl
      zero_le_one (by omega) hn₁_le
      (by rw [bayesUpdate_zero hk2]; exact (hn₁_iff n₁ (by omega) hn₁_le).mpr le_rfl)
      (fun _ ↦ by rw [bayesUpdate_zero hk2]; linarith [mt (hn₁_iff (n₁ - 1) (by omega)
        (by omega)).mp (by omega)])
  rw [p2Value_eq_split_cutoff (by omega) hk_thr hk2 (by omega) le_rfl zero_le_one, hcut]; congr 1
  · rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
    rw [bayesUpdate_zero hk2, p2TotalTrans_apply, zero_mul, zero_add, sub_zero, one_mul,
      p2Rank2Trans_apply]; ring
  · have hsum := sum_inv_sub_one_mul_sub_two (N := N) (n := n₁ - 1) (by omega) (by omega)
    rw [show n₁ - 1 + 1 = n₁ by omega, Nat.cast_sub (by omega : 1 ≤ n₁)] at hsum
    push_cast at hsum; rw [show (n₁ : ℝ) - 1 - 1 = (n₁ : ℝ) - 2 by ring, ← hsum, mul_sum] at *
    exact sum_congr rfl fun _ _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring
private lemma p2PreValue_pred_split {N ns n₁ : ℕ} (hN : 3 ≤ N) (hns : p1Threshold N = ns)
    (hn₁_gt : ns < n₁) (hn₁_le : n₁ ≤ N)
    (hn₁_iff : ∀ k, p1Threshold N < k → k ≤ N → (oslaThreshold N k ≤ 1 / 2 ↔ n₁ ≤ k)) :
    p2PreValue N (ns - 1) = (∑ k ∈ Icc ns (n₁ - 2), p1CandidateTrans (ns - 1) k *
        (2 * (k : ℝ) * ((k : ℝ) - 1) * (∑ j ∈ Icc (k + 1) (n₁ - 1),
          p2Value N j (1 / 2) / ((j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2))) +
          (((k : ℝ) * ((k : ℝ) - 1)) / N) * (1 / ((n₁ : ℝ) - 2) - 1 / ((N : ℝ) - 1)))) +
      ∑ k ∈ Icc (n₁ - 1) N,
        p1CandidateTrans (ns - 1) k * (((k : ℝ) / N) * (1 - ((k : ℝ) - 1) / ((N : ℝ) - 1))) := by
  subst hns; have := two_le_p1Threshold_of_three_le hN
  have hu : Icc (p1Threshold N) N = Icc (p1Threshold N) (n₁ - 2) ∪ Icc (n₁ - 1) N := by
    ext; simp only [mem_Icc, mem_union]; omega
  rw [p2PreValue_of_ge le_rfl, show p1Threshold N - 1 + 1 = p1Threshold N by omega, hu,
    sum_union (disjoint_left.mpr fun _ h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega)]; congr 1
  · refine sum_congr rfl fun k hk ↦ ?_; rw [mem_Icc] at hk
    rw [p2Value_zero_split_of_n1 hN hk.1 (by omega) hk.2 hn₁_le hn₁_iff]
  · refine sum_congr rfl fun k hk ↦ ?_; rw [mem_Icc] at hk
    rw [p2Value_eq_p2OneStepReward_of_next (by omega) (by omega) (by omega) hk.2 le_rfl
      zero_le_one fun _ ↦ by rw [bayesUpdate_zero (by omega)]; exact
        (hn₁_iff (k + 1) (by omega) (by omega)).mpr (by omega),
      p2OneStepReward_def, zero_mul, zero_add, sub_zero, one_mul, p2Rank2OneStepReward_def,
      secondTail_eq_one_sub (by omega) hk.2]
private lemma p2Value_half_of_second_accept {N j : ℕ} (hN : 3 ≤ N) (hj : p1Threshold N < j)
    (hjN : j ≤ N) (hq2 : oslaThreshold N (p1Threshold N + 2) ≤ 2 / 3) :
    p2Value N j (1 / 2) = (1 / 2) * (((j : ℝ) / N) * harmTail N j) +
      (1 / 2) * (((j : ℝ) / N) * (1 - ((j : ℝ) - 1) / ((N : ℝ) - 1))) := by
  have hp2 := two_le_p1Threshold_of_three_le hN
  rw [p2Value_eq_p2OneStepReward_of_next (by omega) (by omega) (by omega) hjN (by norm_num)
    (by norm_num) fun _ ↦ ?_, p2OneStepReward_def, p1OneStepReward_def, p2Rank2OneStepReward_def,
    secondTail_eq_one_sub (by omega) hjN]; · ring
  have hb := bayesUpdate_succ_div_succ (n := j) (by omega) 1; norm_num at hb
  linarith [oslaThreshold_anti (by omega) (by omega : p1Threshold N < p1Threshold N + 2)
    (by omega : p1Threshold N + 2 ≤ j + 1) (by omega)]

/-! ### Part 2: Equilibrium analysis and history dependence for $N = 50$ -/

private theorem harmTail_50_table :
    harmTail 50 29 = 7603461607094982401 / 13773531129982207584 ∧
    harmTail 50 28 = 8095373433165775529 / 13773531129982207584 ∧
    harmTail 50 27 = 77449537941819382289 / 123961780169839868256 ∧
    harmTail 50 26 = 82217298717582454145 / 123961780169839868256 ∧
    harmTail 50 25 = 2179394248109401221881 / 3099044504245996706400 ∧
    harmTail 50 24 = 2308521102452984417981 / 3099044504245996706400 ∧
    harmTail 50 23 = 2443262167854984274781 / 3099044504245996706400 ∧
    harmTail 50 22 = 2584127827138893215981 / 3099044504245996706400 ∧
    harmTail 50 21 = 2731701374960131154381 / 3099044504245996706400 ∧
    harmTail 50 20 = 2886653600172430989701 / 3099044504245996706400 ∧
    harmTail 50 19 = 3049761205659062395301 / 3099044504245996706400 ∧
    harmTail 50 18 = 3221930344783839990101 / 3099044504245996706400 := by
  have go {P Q : Prop} (hp : P) (hq : P → Q) : P ∧ Q := ⟨hp, hq hp⟩
  have st {n : ℕ} := harmTail_eq_add_succ (N := 50) (n := n)
  refine go (by rw [harmTail_def]; norm_num only [sum_Icc_succ_top, Icc_eq_empty, sum_empty])
    fun h ↦ ?_
  repeat' refine go (by rw [st (by decide) (by decide), h]; norm_num) fun h ↦ ?_
  rw [st (by decide) (by decide), h]; norm_num
/-- At horizon $N = 50$, `1 < harmTail 50 18`. -/
theorem harmTail_50_18_gt_one : 1 < harmTail 50 18 := by
  rw [harmTail_50_table.2.2.2.2.2.2.2.2.2.2.2]; norm_num
/-- At horizon $N = 50$, `harmTail 50 19 < 1`. -/
theorem harmTail_50_19_lt_one : harmTail 50 19 < 1 := by
  rw [harmTail_50_table.2.2.2.2.2.2.2.2.2.2.1]; norm_num
/-- Player 1's optimal stopping threshold for $N = 50$ is $n^\ast = 19$. -/
@[simp] theorem p1Threshold_50 : p1Threshold 50 = 19 :=
  p1Threshold_eq_of_adjacent (by decide) (by decide) harmTail_50_19_lt_one.le
    harmTail_50_18_gt_one
/-- At horizon $N = 50$, Player 1's equilibrium payoff equals `p1OneStepReward 50 18`. -/
theorem p1Value_50_zero_eq : p1Value 50 0 = p1OneStepReward 50 18 := by
  simpa [p1Threshold_50] using
    p1Value_zero_eq_p1OneStepReward (N := 50) (by rw [p1Threshold_50]; decide)
/-- Six-decimal enclosure `0.374275 < p1Value 50 0 < 0.374276` for Player 1's game value. -/
theorem p1Value_50_zero_bounds :
    (0.374275 : ℝ) < p1Value 50 0 ∧ p1Value 50 0 < (0.374276 : ℝ) := by
  rw [p1Value_50_zero_eq, p1OneStepReward_def, harmTail_50_table.2.2.2.2.2.2.2.2.2.2.2]; norm_num
/-- Certified four-decimal enclosures for `oslaThreshold 50 n` ($20 \le n \le 29$). -/
theorem oslaThreshold_50_table_bounds :
    ((0.8993 : ℝ) < oslaThreshold 50 20 ∧ oslaThreshold 50 20 < (0.8994 : ℝ)) ∧
    ((0.8331 : ℝ) < oslaThreshold 50 21 ∧ oslaThreshold 50 21 < (0.8332 : ℝ)) ∧
    ((0.7747 : ℝ) < oslaThreshold 50 22 ∧ oslaThreshold 50 22 < (0.7748 : ℝ)) ∧
    ((0.7225 : ℝ) < oslaThreshold 50 23 ∧ oslaThreshold 50 23 < (0.7226 : ℝ)) ∧
    ((0.6753 : ℝ) < oslaThreshold 50 24 ∧ oslaThreshold 50 24 < (0.6754 : ℝ)) ∧
    ((0.6322 : ℝ) < oslaThreshold 50 25 ∧ oslaThreshold 50 25 < (0.6323 : ℝ)) ∧
    ((0.5925 : ℝ) < oslaThreshold 50 26 ∧ oslaThreshold 50 26 < (0.5926 : ℝ)) ∧
    ((0.5557 : ℝ) < oslaThreshold 50 27 ∧ oslaThreshold 50 27 < (0.5558 : ℝ)) ∧
    ((0.5213 : ℝ) < oslaThreshold 50 28 ∧ oslaThreshold 50 28 < (0.5214 : ℝ)) ∧
    ((0.4889 : ℝ) < oslaThreshold 50 29 ∧ oslaThreshold 50 29 < (0.4890 : ℝ)) := by
  obtain ⟨h29, h28, h27, h26, h25, h24, h23, h22, h21, h20, _, _⟩ := harmTail_50_table
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    { rw [oslaThreshold_eq_closed (by decide) (by decide)]
      simp only [h20, h21, h22, h23, h24, h25, h26, h27, h28, h29]; norm_num }
/-- At horizon $N = 50$, for $20 \le n \le 50$, `oslaThreshold 50 n ≤ 1 / 2 ↔ 29 ≤ n`. -/
theorem oslaThreshold_50_le_half_iff {n : ℕ} (hn20 : 20 ≤ n) (hn50 : n ≤ 50) :
    oslaThreshold 50 n ≤ 1 / 2 ↔ 29 ≤ n := by
  have hb := oslaThreshold_50_table_bounds
  exact oslaThreshold_le_half_iff_of_adjacent (by decide) (by rw [p1Threshold_50]; omega) hn50
    (by rw [p1Threshold_50]; decide) (by decide) (by linarith [hb.2.2.2.2.2.2.2.2.2.2])
    (fun _ ↦ by linarith [hb.2.2.2.2.2.2.2.2.1.1])
/-- Posterior rank-1 belief $p_A = 43 / 64$ at arrival history `[22, 24]`. -/
noncomputable def ex1PA : ℝ := 43 / 64
theorem ex1PA_def : ex1PA = 43 / 64 := by rw [ex1PA]
/-- Posterior rank-1 belief $p_B = 41 / 61$ at arrival history `[21, 23]`. -/
noncomputable def ex1PB : ℝ := 41 / 61
theorem ex1PB_def : ex1PB = 41 / 61 := by rw [ex1PB]
/-- Posterior rank-1 belief $p_C = 39 / 58$ at arrival history `[20, 22]`. -/
noncomputable def ex1PC : ℝ := 39 / 58
theorem ex1PC_def : ex1PC = 39 / 58 := by rw [ex1PC]
/-- Posterior rank-1 belief $p_D = 40 / 59$ at arrival history `[20, 23]`. -/
noncomputable def ex1PD : ℝ := 40 / 59
theorem ex1PD_def : ex1PD = 40 / 59 := by rw [ex1PD]
/-- Exact rational values of all ten beliefs `historyBelief [μ₁, μ₂]` on `[20, 24]`. -/
theorem historyBelief_50_table_eq :
    historyBelief [20, 21] = 2 / 3 ∧ historyBelief [20, 22] = ex1PC ∧
    historyBelief [20, 23] = ex1PD ∧ historyBelief [20, 24] = 41 / 60 ∧
    historyBelief [21, 22] = 2 / 3 ∧ historyBelief [21, 23] = ex1PB ∧
    historyBelief [21, 24] = 21 / 31 ∧ historyBelief [22, 23] = 2 / 3 ∧
    historyBelief [22, 24] = ex1PA ∧ historyBelief [23, 24] = 2 / 3 := by
  norm_num [historyBelief_pair, bayesUpdate_def, ex1PA_def, ex1PB_def, ex1PC_def, ex1PD_def]
/-- Four-decimal enclosures for the non-consecutive two-arrival beliefs in `[20, 24]`. -/
theorem historyBelief_50_table_bounds :
    ((0.6724 : ℝ) < ex1PC ∧ ex1PC < (0.6725 : ℝ)) ∧
    ((0.6779 : ℝ) < ex1PD ∧ ex1PD < (0.6780 : ℝ)) ∧
    ((0.6833 : ℝ) < historyBelief [20, 24] ∧ historyBelief [20, 24] < (0.6834 : ℝ)) ∧
    ((0.6721 : ℝ) < ex1PB ∧ ex1PB < (0.6722 : ℝ)) ∧
    ((0.6774 : ℝ) < historyBelief [21, 24] ∧ historyBelief [21, 24] < (0.6775 : ℝ)) ∧
    ((0.6718 : ℝ) < ex1PA ∧ ex1PA < (0.6719 : ℝ)) := by
  obtain ⟨_, _, _, h2024, _, _, h2124, _, _, _⟩ := historyBelief_50_table_eq
  rw [h2024, h2124, ex1PA_def, ex1PB_def, ex1PC_def, ex1PD_def]; norm_num
/-- First post-threshold candidate acceptance at $N = 50$ ($20 \le n \le 50$). -/
theorem p2_first_cand_accept_50_iff {n : ℕ} (hn20 : 20 ≤ n) (hn50 : n ≤ 50) :
    p2Value 50 n (historyBelief [n]) ≤ (n : ℝ) * historyBelief [n] / 50 ↔ 29 ≤ n := by
  have h := (p2_accept_chain_iff (N := 50) (μ := [n]) (by decide) (by simp) (by simp)
    (by simp; omega) (by simp [p1Threshold_50]; omega) (by simpa using hn50)).1
  simp only [List.getLast_singleton, historyBelief_singleton, Nat.cast_ofNat] at h
  exact h.trans (oslaThreshold_50_le_half_iff hn20 hn50)
/-- History-dependent acceptance for the second post-threshold candidate at $N = 50$. -/
theorem p2_second_cand_accept_50_iff {μ₁ μ₂ : ℕ} (hμ₁ : 20 ≤ μ₁) (h12 : μ₁ < μ₂)
    (hμ₂ : μ₂ ≤ 50) :
    p2Value 50 μ₂ (historyBelief [μ₁, μ₂]) ≤ (μ₂ : ℝ) * historyBelief [μ₁, μ₂] / 50 ↔
      25 ≤ μ₂ ∨ (μ₂ = 24 ∧ μ₁ < 22) := by
  obtain ⟨hiff, hlow⟩ := p2_accept_chain_iff (N := 50) (μ := [μ₁, μ₂]) (by decide) (by simp)
    (by simp [h12]) (by simp; omega) (by simp [p1Threshold_50]; omega) (by simpa using hμ₂)
  simp only [List.getLast_cons_cons, List.getLast_singleton, Nat.cast_ofNat] at hiff
  norm_num at hlow; rw [hiff]
  obtain ⟨_, _, _, hq23, hq24, hq25, _⟩ := oslaThreshold_50_table_bounds
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10⟩ := historyBelief_50_table_eq
  rw [ex1PA_def] at hp9; rw [ex1PB_def] at hp6; rw [ex1PC_def] at hp2; rw [ex1PD_def] at hp3
  by_cases h25 : 25 ≤ μ₂
  · have hq := oslaThreshold_anti (N := 50) (by decide) (by rw [p1Threshold_50]; decide) h25 hμ₂
    exact ⟨fun _ ↦ Or.inl h25, fun _ ↦ by linarith [historyBelief_pair μ₁ μ₂]⟩
  · by_cases h24 : μ₂ = 24
    · subst h24; interval_cases μ₁
      · rw [hp4]; exact ⟨fun _ ↦ Or.inr ⟨rfl, by decide⟩, fun _ ↦ by linarith⟩
      · rw [hp7]; exact ⟨fun _ ↦ Or.inr ⟨rfl, by decide⟩, fun _ ↦ by linarith⟩
      · rw [hp9]; exact ⟨fun _ ↦ by linarith, fun _ ↦ by omega⟩
      · rw [hp10]; exact ⟨fun _ ↦ by linarith, fun _ ↦ by omega⟩
    · have hq := oslaThreshold_anti (N := 50) (by decide) (by rw [p1Threshold_50]; omega)
        (by omega : μ₂ ≤ 23) (by decide)
      have hlt : historyBelief [μ₁, μ₂] < oslaThreshold 50 μ₂ := by
        interval_cases μ₂ <;> interval_cases μ₁ <;> linarith
      exact ⟨fun h ↦ absurd h (not_le.mpr hlt), fun _ ↦ by omega⟩
/-- History dependence at $N = 50$: Player 2 accepts `[20, 24]` but rejects `[22, 24]`. -/
theorem optimal_response_history_dependent_50 :
    p2Value 50 24 (historyBelief [20, 24]) ≤ 24 * historyBelief [20, 24] / 50 ∧
      (24 : ℝ) * historyBelief [22, 24] / 50 < p2Value 50 24 (historyBelief [22, 24]) := by
  refine ⟨?_, lt_of_not_ge fun h ↦ ?_⟩
  · simpa using (p2_second_cand_accept_50_iff (μ₁ := 20) (μ₂ := 24) (by decide) (by decide)
      (by decide)).mpr (Or.inr ⟨rfl, by decide⟩)
  · have h' : p2Value 50 24 (historyBelief [22, 24]) ≤
        ((24 : ℕ) : ℝ) * historyBelief [22, 24] / 50 := by simpa using h
    have := (p2_second_cand_accept_50_iff (by decide) (by decide) (by decide)).mp h'; omega
/-- Third post-threshold candidate acceptance at $N = 50$: accepted iff $23 \le \mu_3$. -/
theorem p2_third_cand_accept_50_iff {μ₁ μ₂ μ₃ : ℕ} (hμ₁ : 20 ≤ μ₁) (h12 : μ₁ < μ₂)
    (h23 : μ₂ < μ₃) (hμ₃ : μ₃ ≤ 50) :
    p2Value 50 μ₃ (historyBelief [μ₁, μ₂, μ₃]) ≤
      (μ₃ : ℝ) * historyBelief [μ₁, μ₂, μ₃] / 50 ↔ 23 ≤ μ₃ := by
  have hc : List.IsChain (· < ·) [μ₁, μ₂, μ₃] := by simp [h12, h23]
  have hg : ∀ x ∈ [μ₁, μ₂, μ₃], 2 ≤ x := by simp; omega
  obtain ⟨hiff, hlow⟩ := p2_accept_chain_iff (N := 50) (by decide) (by simp) hc hg
    (by simp [p1Threshold_50]; omega) (by simpa using hμ₃)
  simp only [List.getLast_cons_cons, List.getLast_singleton, Nat.cast_ofNat] at hiff
  norm_num at hlow; rw [hiff]
  obtain ⟨_, _, hq22, hq23, _⟩ := oslaThreshold_50_table_bounds
  by_cases h23_le : 23 ≤ μ₃
  · have := oslaThreshold_anti (N := 50) (by decide) (by rw [p1Threshold_50]; decide) h23_le hμ₃
    exact ⟨fun _ ↦ h23_le, fun _ ↦ by linarith⟩
  · obtain ⟨rfl, rfl, rfl⟩ : μ₁ = 20 ∧ μ₂ = 21 ∧ μ₃ = 22 := by omega
    have hb := (historyBelief_eq_div_succ_iff (μ := [20, 21, 22]) (by simp) hc hg).mpr (by decide)
    norm_num at hb; rw [hb]; exact ⟨fun _ ↦ by linarith, fun _ ↦ by omega⟩
/-- At $N = 50$, Player 2 always accepts the fourth (or later) post-threshold candidate. -/
theorem p2_fourth_cand_accept_50 {μ : List ℕ} (hμ : μ ≠ []) (hlen : 4 ≤ μ.length)
    (hchain : List.IsChain (· < ·) μ) (hge : ∀ x ∈ μ, 20 ≤ x) (hle : μ.getLast hμ ≤ 50) :
    p2Value 50 (μ.getLast hμ) (historyBelief μ) ≤ (μ.getLast hμ : ℝ) * historyBelief μ / 50 := by
  have hlast23 : 23 ≤ μ.getLast hμ := by
    rcases μ with _ | ⟨x, tl⟩; · contradiction
    have := hge x List.mem_cons_self; have := getLast_ge_of_chain hchain; simp at hlen ⊢; omega
  obtain ⟨hiff, hlow⟩ := p2_accept_chain_iff (N := 50) (by decide) hμ hchain
    (fun x hx ↦ le_trans (by decide) (hge x hx)) (by rw [p1Threshold_50]; omega) hle
  have hlenR : (4 : ℝ) ≤ (μ.length : ℝ) := by exact_mod_cast hlen
  have hlow45 : (4 : ℝ) / 5 ≤ historyBelief μ :=
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)).trans hlow
  norm_num at hiff; rw [hiff]
  linarith [oslaThreshold_anti (N := 50) (by decide) (by rw [p1Threshold_50]; decide) hlast23 hle,
    oslaThreshold_50_table_bounds.2.2.2.1.2]
/-- For $22 \le n \le 50$ and $2 / 3 \le p \le 1$, `p2Value 50 n p = p2OneStepReward 50 n p`. -/
theorem p2Value_50_eq_p2OneStepReward_of_two_thirds_le {n : ℕ} {p : ℝ} (hn22 : 22 ≤ n)
    (hn50 : n ≤ 50) (hp : 2 / 3 ≤ p) (hp1 : p ≤ 1) :
    p2Value 50 n p = p2OneStepReward 50 n p := by
  refine p2Value_eq_p2OneStepReward_of_next (by decide) (by rw [p1Threshold_50]; omega)
    (by omega) hn50 (by linarith) hp1 fun _ ↦ ?_
  have hstep := bayesUpdate_succ_div_succ (n := n) (by omega) 2; norm_num at hstep
  have hb : (3 : ℝ) / 4 ≤ bayesUpdate n (n + 1) p := hstep ▸ bayesUpdate_mono_p (by omega)
    (by omega) ⟨by norm_num, by norm_num⟩ ⟨by linarith, hp1⟩ hp
  linarith [oslaThreshold_anti (N := 50) (by decide) (by rw [p1Threshold_50]; decide)
    (by omega : 23 ≤ n + 1) (by omega), oslaThreshold_50_table_bounds.2.2.2.1.2]
/-- Series formula for `p2Value 50 n p` when $22 \le n \le 50$ and $2 / 3 \le p \le 1$. -/
theorem p2Value_50_eq_exam1 {n : ℕ} {p : ℝ} (hn22 : 22 ≤ n) (hn50 : n ≤ 50) (hp : 2 / 3 ≤ p)
    (hp1 : p ≤ 1) :
    p2Value 50 n p = (((n : ℝ) * p) / 50) * (∑ k ∈ Icc (n + 1) 50, 1 / ((k : ℝ) - 1)) +
      (((1 - p) * (n : ℝ) * ((n : ℝ) - 1)) / 50) *
        (∑ k ∈ Icc (n + 1) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  rw [p2Value_50_eq_p2OneStepReward_of_two_thirds_le hn22 hn50 hp hp1, p2OneStepReward_eq_sum]
  norm_num
/-- At $N = 50$, for $24 \le n \le 50$, `p2Value 50 n (1 / 2) = p2OneStepReward 50 n (1 / 2)`. -/
theorem p2Value_50_half_eq_p2OneStepReward {n : ℕ} (hn24 : 24 ≤ n) (hn50 : n ≤ 50) :
    p2Value 50 n (1 / 2) = p2OneStepReward 50 n (1 / 2) := by
  refine p2Value_eq_p2OneStepReward_of_next (by decide) (by rw [p1Threshold_50]; omega)
    (by omega) hn50 (by norm_num) (by norm_num) fun _ ↦ ?_
  have hb := bayesUpdate_succ_div_succ (n := n) (by omega) 1; norm_num at hb
  linarith [oslaThreshold_anti (N := 50) (by decide) (by rw [p1Threshold_50]; decide)
    (by omega : 25 ≤ n + 1) (by omega), oslaThreshold_50_table_bounds.2.2.2.2.2.1.2]
/-- At $N = 50$, for $28 \le n \le 50$, `p2Value 50 n 0 = p2OneStepReward 50 n 0`. -/
theorem p2Value_50_zero_eq_p2OneStepReward {n : ℕ} (hn28 : 28 ≤ n) (hn50 : n ≤ 50) :
    p2Value 50 n 0 = p2OneStepReward 50 n 0 := by
  refine p2Value_eq_p2OneStepReward_of_next (by decide) (by rw [p1Threshold_50]; omega)
    (by omega) hn50 le_rfl zero_le_one fun _ ↦ ?_
  rw [bayesUpdate_zero (by omega)]
  exact (oslaThreshold_50_le_half_iff (by omega) (by omega)).mpr (by omega)
/-- Sharp DP expansion of `p2Value 50 21 (2 / 3)` with true coefficient `14 / 5`. -/
theorem p2Value_50_21_two_thirds :
    p2Value 50 21 (2 / 3) = (2 / 33) * p2Value 50 22 (3 / 4) +
      (21 / 75) * (∑ k ∈ Icc (23 : ℕ) 50, 1 / ((k : ℝ) - 1)) +
      (14 / 5) * (∑ k ∈ Icc (23 : ℕ) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  have hb22 : bayesUpdate 21 22 (2 / 3) = 3 / 4 := by rw [bayesUpdate_def]; norm_num
  have hb23 : bayesUpdate 21 23 (2 / 3) = 62 / 82 := by rw [bayesUpdate_def]; norm_num
  obtain ⟨_, _, hq22, hq23, _⟩ := oslaThreshold_50_table_bounds
  have hcut : nextAcceptCutoff 50 21 (2 / 3) = 23 :=
    nextAcceptCutoff_eq_of_iff (c := 23) (p := 2 / 3) (by decide)
      (by rw [p1Threshold_50]; decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide) (by rw [hb23]; linarith) (fun _ ↦ by rw [hb22]; linarith)
  rw [p2Value_eq_split_cutoff (by decide) (by rw [p1Threshold_50]; decide) (by decide) (by decide)
    (by norm_num) (by norm_num), hcut, show Icc 22 22 = {22} by decide, sum_singleton, hb22]
  have htr : p2TotalTrans 21 22 (2 / 3) = 2 / 33 := by simp; norm_num
  rw [htr, add_assoc, mul_sum, mul_sum, ← sum_add_distrib]; congr 1
  exact sum_congr rfl fun _ _ ↦ by push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
/-- Disproof of the literal `7 / 5` coefficient in `p2Value 50 21 (2 / 3)`. -/
theorem ex1_exam2_literal_ne :
    p2Value 50 21 (2 / 3) ≠ (2 / 33) * p2Value 50 22 (3 / 4) +
      (21 / 75) * (∑ k ∈ Icc (23 : ℕ) 50, 1 / ((k : ℝ) - 1)) +
      (7 / 5) * (∑ k ∈ Icc (23 : ℕ) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  have hsum := sum_inv_sub_one_mul_sub_two (N := 50) (n := 22) (by decide) (by decide)
  have hval : (1 : ℝ) / ((22 : ℕ) - 1) - 1 / ((50 : ℕ) - 1) = 4 / 147 := by norm_num
  rw [p2Value_50_21_two_thirds]; rw [hval] at hsum; intro heq; rw [hsum] at heq; linarith
private lemma p2Value_50_half_split {n c : ℕ} (hn20 : 20 ≤ n) (hn_lt : n + 1 ≤ c) (hc50 : c ≤ 50)
    (hge : oslaThreshold 50 c ≤ bayesUpdate n c (1 / 2))
    (hlt : n + 1 < c → bayesUpdate n (c - 1) (1 / 2) < oslaThreshold 50 (c - 1)) :
    p2Value 50 n (1 / 2) = ((n : ℝ) / 2) * (∑ k ∈ Icc (n + 1) (c - 1),
        p2Value 50 k (historyBelief [n, k]) / ((k : ℝ) * ((k : ℝ) - 1))) +
      ((n : ℝ) * ((n : ℝ) - 1)) * (∑ k ∈ Icc (n + 1) (c - 1),
        p2Value 50 k (historyBelief [n, k]) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))) +
      ((n : ℝ) / 100) * (∑ k ∈ Icc c 50, 1 / ((k : ℝ) - 1)) +
      (((n : ℝ) * ((n : ℝ) - 1)) / 100) *
        (∑ k ∈ Icc c 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  have hcut : nextAcceptCutoff 50 n (1 / 2) = c :=
    nextAcceptCutoff_eq_of_iff (c := c) (p := 1 / 2) (by decide) (by rw [p1Threshold_50]; omega)
      (by omega) (by omega) (by norm_num) (by norm_num) hn_lt hc50 hge hlt
  rw [p2Value_eq_split_cutoff (by decide) (by rw [p1Threshold_50]; omega) (by omega) (by omega)
    (by norm_num) (by norm_num), hcut]
  conv_rhs => rw [add_assoc (_ + _), mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun _ _ ↦ ?_) (sum_congr rfl fun _ _ ↦ ?_)
  · rw [p2TotalTrans_apply, p1CandidateTrans_apply, p2Rank2Trans_apply, ← historyBelief_pair]
    ring
  · push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
/-- Dynamic-programming expansion of `p2Value 50 n (1 / 2)` for $n \in \{20, 21\}$. -/
theorem p2Value_50_eq_exam3 {n : ℕ} (hn : n ∈ ({20, 21} : Finset ℕ)) :
    p2Value 50 n (1 / 2) = ((n : ℝ) / 2) * (∑ k ∈ Icc (n + 1) 23,
        p2Value 50 k (historyBelief [n, k]) / ((k : ℝ) * ((k : ℝ) - 1))) +
      ((n : ℝ) * ((n : ℝ) - 1)) * (∑ k ∈ Icc (n + 1) 23,
        p2Value 50 k (historyBelief [n, k]) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))) +
      ((n : ℝ) / 100) * (∑ k ∈ Icc (24 : ℕ) 50, 1 / ((k : ℝ) - 1)) +
      (((n : ℝ) * ((n : ℝ) - 1)) / 100) *
        (∑ k ∈ Icc (24 : ℕ) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  simp only [mem_insert, mem_singleton] at hn
  obtain ⟨_, _, _, hq23, hq24, _⟩ := oslaThreshold_50_table_bounds
  exact p2Value_50_half_split (c := 24) (by omega) (by omega) (by decide)
    (by rcases hn with rfl | rfl <;> rw [bayesUpdate_def] <;> linarith)
    (fun _ ↦ by rcases hn with rfl | rfl <;> rw [bayesUpdate_def] <;> linarith)
/-- Dynamic-programming expansion of `p2Value 50 n (1 / 2)` for $n \in \{22, 23\}$. -/
theorem p2Value_50_eq_exam4 {n : ℕ} (hn : n ∈ ({22, 23} : Finset ℕ)) :
    p2Value 50 n (1 / 2) = ((n : ℝ) / 2) * (∑ k ∈ Icc (n + 1) 24,
        p2Value 50 k (historyBelief [n, k]) / ((k : ℝ) * ((k : ℝ) - 1))) +
      ((n : ℝ) * ((n : ℝ) - 1)) * (∑ k ∈ Icc (n + 1) 24,
        p2Value 50 k (historyBelief [n, k]) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))) +
      ((n : ℝ) / 100) * (∑ k ∈ Icc (25 : ℕ) 50, 1 / ((k : ℝ) - 1)) +
      (((n : ℝ) * ((n : ℝ) - 1)) / 100) *
        (∑ k ∈ Icc (25 : ℕ) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  simp only [mem_insert, mem_singleton] at hn
  obtain ⟨_, _, _, _, hq24, hq25, _⟩ := oslaThreshold_50_table_bounds
  exact p2Value_50_half_split (c := 25) (by omega) (by omega) (by decide)
    (by rcases hn with rfl | rfl <;> rw [bayesUpdate_def] <;> linarith)
    (fun _ ↦ by rcases hn with rfl | rfl <;> rw [bayesUpdate_def] <;> linarith)
/-- Dynamic-programming expansion of `p2Value 50 n 0` for $19 \le n \le 27$. -/
theorem p2Value_50_eq_exam5 {n : ℕ} (hn19 : 19 ≤ n) (hn27 : n ≤ 27) :
    p2Value 50 n 0 = 2 * (n : ℝ) * ((n : ℝ) - 1) * (∑ k ∈ Icc (n + 1) 28,
        p2Value 50 k (1 / 2) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))) +
      (((n : ℝ) * ((n : ℝ) - 1)) / 50) *
        (∑ k ∈ Icc (29 : ℕ) 50, 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
  rw [p2Value_zero_split_of_n1 (n₁ := 29) (by decide) (by rw [p1Threshold_50]; omega) (by omega)
    (by omega) (by decide)
    (fun m hm hm50 ↦ oslaThreshold_50_le_half_iff (by rw [p1Threshold_50] at hm; omega) hm50),
    sum_inv_sub_one_mul_sub_two (N := 50) (n := 28) (by decide) (by decide)]; norm_num
/-- For $18 \le n$, `p2PreValue 50 n` equals $\sum_{k=n+1}^{50} \frac{n v(k, 0)}{k(k - 1)}$. -/
theorem p2PreValue_50_eq_exam6 {n : ℕ} (hn : 18 ≤ n) : p2PreValue 50 n =
    ∑ k ∈ Icc (n + 1) 50, ((n : ℝ) * p2Value 50 k 0) / ((k : ℝ) * ((k : ℝ) - 1)) := by
  rw [p2PreValue_of_ge (by rw [p1Threshold_50]; omega)]
  exact sum_congr rfl fun _ _ ↦ by rw [p1CandidateTrans_apply]; ring
/-- Exact rational evaluation of `p2PreValue 50 18` ($v(18, -1)$). -/
theorem p2PreValue_50_18_eq_rat :
    p2PreValue 50 18 = 59324522358395289768051100243 / 406691019241156818377249040000 := by
  obtain ⟨_, h28, h27, h26, h25, h24, h23, h22, _, _, _, _⟩ := harmTail_50_table
  have hw (n : ℕ) (p : ℝ) (hn22 : 22 ≤ n := by decide) (hn50 : n ≤ 50 := by decide)
      (hp0 : 2 / 3 ≤ p := by norm_num) (hp1 : p ≤ 1 := by norm_num) :
      p2Value 50 n p = p * (((n : ℝ) / 50) * harmTail 50 n) +
        (1 - p) * (((n : ℝ) / 50) * (1 - ((n : ℝ) - 1) / 49)) := by
    rw [p2Value_50_eq_p2OneStepReward_of_two_thirds_le hn22 hn50 hp0 hp1, p2OneStepReward_def,
      p1OneStepReward_def, p2Rank2OneStepReward_def, secondTail_eq_one_sub (by omega) hn50]
    norm_num
  have hwh (n : ℕ) (hn24 : 24 ≤ n := by decide) (hn50 : n ≤ 50 := by decide) :
      p2Value 50 n (1 / 2) = (1 / 2) * (((n : ℝ) / 50) * harmTail 50 n) +
        (1 / 2) * (((n : ℝ) / 50) * (1 - ((n : ℝ) - 1) / 49)) := by
    rw [p2Value_50_half_eq_p2OneStepReward hn24 hn50, p2OneStepReward_def, p1OneStepReward_def,
      p2Rank2OneStepReward_def, secondTail_eq_one_sub (by omega) hn50]; ring
  have hs (m : ℕ) (h1 : 2 ≤ m := by decide) (h2 : m ≤ 50 := by decide) :=
    sum_inv_sub_one_mul_sub_two h1 h2
  have v21 : p2Value 50 21 (2 / 3) = 3410539694937825671021 / 10330148347486655688000 := by
    rw [p2Value_50_21_two_thirds, hw 22 (3 / 4), ← harmTail_def, h22, hs 22]; norm_num
  obtain ⟨hp1, hp2, hp3, _, hp5, hp6, _, hp8, hp9, hp10⟩ := historyBelief_50_table_eq
  rw [ex1PA_def] at hp9; rw [ex1PB_def] at hp6; rw [ex1PC_def] at hp2; rw [ex1PD_def] at hp3
  simp only [historyBelief_pair] at hp1 hp2 hp3 hp5 hp6 hp8 hp9 hp10
  have e3 {n : ℕ} (h : n ∈ ({20, 21} : Finset ℕ) := by decide) := p2Value_50_eq_exam3 h
  have e4 {n : ℕ} (h : n ∈ ({22, 23} : Finset ℕ) := by decide) := p2Value_50_eq_exam4 h
  have s1 := @sum_Icc_succ_top (M := ℝ); have s2 := @Icc_eq_empty (α := ℕ)
  have s3 := @sum_empty (ι := ℕ) (M := ℝ); have hp := @historyBelief_pair
  have hv23 : p2Value 50 23 (1 / 2) = 77986954836218441357 / 252983224836407894400 := by
    rw [e4, ← harmTail_def, h24, hs 24]; norm_num only [s1, s2, s3, hp, hp10, hw 24 (2 / 3), h24]
  have hv22 : p2Value 50 22 (1 / 2) = 26038642647032619202187 / 83856498350185793232000 := by
    rw [e4, ← harmTail_def, h24, hs 24]
    norm_num only [s1, s2, s3, hp, hp8, hp9, hw 23 (2 / 3), hw 24 (43 / 64), h23, h24]
  have hv21 : p2Value 50 21 (1 / 2) = 2132982089214106653823607 / 6817897909341192754080000 := by
    rw [e3, ← harmTail_def, h23, hs 23]
    norm_num only [s1, s2, s3, hp, hp5, hp6, hw 22 (2 / 3), hw 23 (41 / 61), h22, h23]
  have hv20 : p2Value 50 20 (1 / 2) = 403036075288638275825269 / 1278355858001473641390000 := by
    rw [e3, ← harmTail_def, h23, hs 23]
    norm_num only [s1, s2, s3, hp, hp1, hp2, hp3, v21, hw 22 (39 / 58), hw 23 (40 / 59), h22, h23]
  rw [p2PreValue_pred_split (n₁ := 29) (by decide) p1Threshold_50 (by decide) (by decide)
    (fun m hm hm50 ↦ oslaThreshold_50_le_half_iff (by rw [p1Threshold_50] at hm; omega) hm50)]
  norm_num only [s1, s2, s3, p1CandidateTrans_apply, hv20, hv21, hv22, hv23, hwh 24, hwh 25,
    hwh 26, hwh 27, hwh 28, h24, h25, h26, h27, h28]
/-- Six-decimal enclosure `0.145871 < p2PreValue 50 18 < 0.145872`. -/
theorem p2PreValue_50_18_bounds :
    (0.145871 : ℝ) < p2PreValue 50 18 ∧ p2PreValue 50 18 < (0.145872 : ℝ) := by
  rw [p2PreValue_50_18_eq_rat]; norm_num
/-- Pre-threshold stopping equivalence at $N = 50$ ($1 \le n \le 18$). -/
theorem p2PreValue_50_le_div_iff {n : ℕ} (hn1 : 1 ≤ n) (hn18 : n ≤ 18) :
    p2PreValue 50 n ≤ (n : ℝ) / 50 ↔ 11 ≤ n := by
  have hb := p2PreValue_50_18_bounds
  have h11 : p2PreValue 50 11 ≤ ((11 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) := by
    rw [p2PreValue_le_div_iff (by decide) (by rw [p1Threshold_50]; decide), p1Threshold_50]
    norm_num only [sum_Icc_succ_top, Icc_eq_empty, sum_empty]; linarith
  have h10 : ¬ (p2PreValue 50 10 ≤ ((10 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) := by
    rw [p2PreValue_le_div_iff (by decide) (by rw [p1Threshold_50]; decide), p1Threshold_50]
    norm_num only [sum_Icc_succ_top, Icc_eq_empty, sum_empty]; linarith
  refine ⟨fun h ↦ by_contra fun hlt ↦ h10 (p2PreValue_le_div_of_le (N := 50) (n := n) (m := 10)
    (by omega) (by rw [p1Threshold_50]; decide) (by simpa using h)), fun h ↦ ?_⟩
  simpa using p2PreValue_le_div_of_le (N := 50) (n := 11) (m := n) h
    (by rw [p1Threshold_50]; omega) h11
/-- Player 2's optimal pre-threshold preemption cutoff at $N = 50$ is $n_0 = 11$. -/
@[simp] theorem p2PreThreshold_50 : p2PreThreshold 50 = 11 := by
  refine p2PreThreshold_eq_of_adjacent (by decide) (by rw [p1Threshold_50]; decide) ?_ ?_
  · simpa using (p2PreValue_50_le_div_iff (by decide) (by decide)).mpr le_rfl
  · simpa using lt_of_not_ge (mt (p2PreValue_50_le_div_iff (n := 10) (by decide) (by decide)).mp
      (by decide))
/-- Pre-threshold continuation value formula at $N = 50$ for $10 \le n \le 18$. -/
theorem p2PreValue_50_eq_exam7 {n : ℕ} (hn10 : 10 ≤ n) (hn18 : n ≤ 18) :
    p2PreValue 50 n = ((n : ℝ) / 50) * (∑ k ∈ Icc (n + 1) 18, 1 / ((k : ℝ) - 1)) +
      ((n : ℝ) / 18) * p2PreValue 50 18 := by
  rcases eq_or_lt_of_le hn18 with rfl | hlt; · simp
  have h := p2PreValue_eq_sum_of_p2PreThreshold_pred_le (N := 50) (n := n) (by omega)
    (by rw [p2PreThreshold_50]; omega) (by rw [p1Threshold_50]; omega)
  rw [p1Threshold_50] at h; simpa using h
/-- At $N = 50$, Player 2's ex-ante equilibrium value equals `p2PreValue 50 10`. -/
theorem p2PreValue_50_zero_eq_10 : p2PreValue 50 0 = p2PreValue 50 10 := by
  simpa [p2PreThreshold_50] using
    p2PreValue_eq_of_lt_p2PreThreshold (N := 50) (n := 0) (by rw [p2PreThreshold_50]; decide)
/-- Exact rational evaluation of Player 2's game value `p2PreValue 50 0` ($v(0, -1)$). -/
theorem p2PreValue_50_zero_eq_rat :
    p2PreValue 50 0 = 148719412239648600786463849243 / 732043834634082273079048272000 := by
  rw [p2PreValue_50_zero_eq_10, p2PreValue_50_eq_exam7 (by decide) (by decide),
    p2PreValue_50_18_eq_rat]; norm_num only [sum_Icc_succ_top, Icc_eq_empty, sum_empty]
/-- Six-decimal enclosure `0.203156 < p2PreValue 50 0 < 0.203157` for Player 2's game value. -/
theorem p2PreValue_50_zero_bounds :
    (0.203156 : ℝ) < p2PreValue 50 0 ∧ p2PreValue 50 0 < (0.203157 : ℝ) := by
  rw [p2PreValue_50_zero_eq_rat]; norm_num

/-! ### Part 3: Finite-horizon equilibrium table and non-monotonicity -/

/-- Exact optimal thresholds `p1Threshold N` for $N \in \{3, 4, 5, 6, 7, 8, 9, 10, 20\}$. -/
theorem p1Threshold_small_N :
    p1Threshold 3 = 2 ∧ p1Threshold 4 = 2 ∧ p1Threshold 5 = 3 ∧ p1Threshold 6 = 3 ∧
    p1Threshold 7 = 3 ∧ p1Threshold 8 = 4 ∧ p1Threshold 9 = 4 ∧ p1Threshold 10 = 4 ∧
    p1Threshold 20 = 8 := by
  refine ⟨?_, p1Threshold_four, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine p1Threshold_eq_of_adjacent (by decide) (by decide) ?_ ?_ <;>
    { rw [harmTail_def]; norm_num only [sum_Icc_succ_top, Icc_eq_empty, sum_empty] }
/-- Exact game values `p1Value N 0` ($u_1$) for $N \in \{3, 4, 5, 6, 7, 8, 9, 10, 20\}$. -/
theorem p1Value_small_N_zero :
    p1Value 3 0 = 1 / 2 ∧ p1Value 4 0 = 11 / 24 ∧ p1Value 5 0 = 13 / 30 ∧
    p1Value 6 0 = 77 / 180 ∧ p1Value 7 0 = 29 / 70 ∧ p1Value 8 0 = 459 / 1120 ∧
    p1Value 9 0 = 341 / 840 ∧ p1Value 10 0 = 3349 / 8400 ∧
    p1Value 20 0 = 3407275 / 8868288 := by
  obtain ⟨h3, _, h5, h6, h7, h8, h9, h10, h20⟩ := p1Threshold_small_N
  refine ⟨?_, p1Value_four_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    { rw [p1Value_zero_eq_p1OneStepReward (two_le_p1Threshold_of_three_le (by decide))]
      simp only [h3, h5, h6, h7, h8, h9, h10, h20, p1OneStepReward_def, harmTail_def]
      norm_num only [sum_Icc_succ_top, Icc_eq_empty, sum_empty] }
/-- For every $N \in \{5, 6, 7, 8, 9, 10, 20\}$, `oslaThreshold N (p1Threshold N + 2) ≤ 2 / 3`. -/
theorem oslaThreshold_second_cand_le_two_thirds_small_N :
    oslaThreshold 5 (p1Threshold 5 + 2) ≤ 2 / 3 ∧ oslaThreshold 6 (p1Threshold 6 + 2) ≤ 2 / 3 ∧
    oslaThreshold 7 (p1Threshold 7 + 2) ≤ 2 / 3 ∧ oslaThreshold 8 (p1Threshold 8 + 2) ≤ 2 / 3 ∧
    oslaThreshold 9 (p1Threshold 9 + 2) ≤ 2 / 3 ∧ oslaThreshold 10 (p1Threshold 10 + 2) ≤ 2 / 3 ∧
    oslaThreshold 20 (p1Threshold 20 + 2) ≤ 2 / 3 := by
  obtain ⟨_, _, h5, h6, h7, h8, h9, h10, h20⟩ := p1Threshold_small_N
  simp only [h5, h6, h7, h8, h9, h10, h20]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    { rw [oslaThreshold_eq_closed (by decide) (by decide), harmTail_def]
      norm_num only [sum_Icc_succ_top, Icc_eq_empty, sum_empty] }
/-- Universal acceptance of the second post-threshold candidate for $N \in \{5..10, 20\}$. -/
theorem p2_second_cand_accept_small_N {N μ₁ μ₂ : ℕ}
    (hN : N ∈ ({5, 6, 7, 8, 9, 10, 20} : Finset ℕ)) (hμ₁ : p1Threshold N < μ₁) (h12 : μ₁ < μ₂)
    (hμ₂ : μ₂ ≤ N) :
    p2Value N μ₂ (historyBelief [μ₁, μ₂]) ≤ (μ₂ : ℝ) * historyBelief [μ₁, μ₂] / (N : ℝ) := by
  have hN3 : 3 ≤ N := by simp only [mem_insert, mem_singleton] at hN; omega
  have hp2 := two_le_p1Threshold_of_three_le hN3
  obtain ⟨hiff, hlow⟩ := p2_accept_chain_iff (N := N) (μ := [μ₁, μ₂]) (by omega) (by simp)
    (by simp [h12]) (by simp; omega) (by simp; omega) (by simpa using hμ₂)
  norm_num at hlow; rw [show [μ₁, μ₂].getLast _ = μ₂ from rfl] at hiff; rw [hiff]
  obtain ⟨q5, q6, q7, q8, q9, q10, q20⟩ := oslaThreshold_second_cand_le_two_thirds_small_N
  have hq_base : oslaThreshold N (p1Threshold N + 2) ≤ 2 / 3 := by
    simp only [mem_insert, mem_singleton] at hN
    rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  linarith [oslaThreshold_anti (by omega) (by omega : p1Threshold N < p1Threshold N + 2)
    (by omega : p1Threshold N + 2 ≤ μ₂) hμ₂, historyBelief_pair μ₁ μ₂]
/-- Exact first-candidate post-threshold acceptance cutoffs $n_1$ (`4, 4, 5, 5, 6, 6, 12`). -/
theorem oslaThreshold_small_N_le_half_iff :
    (∀ n, p1Threshold 5 < n → n ≤ 5 → (oslaThreshold 5 n ≤ 1 / 2 ↔ 4 ≤ n)) ∧
    (∀ n, p1Threshold 6 < n → n ≤ 6 → (oslaThreshold 6 n ≤ 1 / 2 ↔ 4 ≤ n)) ∧
    (∀ n, p1Threshold 7 < n → n ≤ 7 → (oslaThreshold 7 n ≤ 1 / 2 ↔ 5 ≤ n)) ∧
    (∀ n, p1Threshold 8 < n → n ≤ 8 → (oslaThreshold 8 n ≤ 1 / 2 ↔ 5 ≤ n)) ∧
    (∀ n, p1Threshold 9 < n → n ≤ 9 → (oslaThreshold 9 n ≤ 1 / 2 ↔ 6 ≤ n)) ∧
    (∀ n, p1Threshold 10 < n → n ≤ 10 → (oslaThreshold 10 n ≤ 1 / 2 ↔ 6 ≤ n)) ∧
    (∀ n, p1Threshold 20 < n → n ≤ 20 → (oslaThreshold 20 n ≤ 1 / 2 ↔ 12 ≤ n)) := by
  obtain ⟨_, _, h5, h6, h7, h8, h9, h10, h20⟩ := p1Threshold_small_N
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    { intro n hn hnN; refine oslaThreshold_le_half_iff_of_adjacent (by decide) hn hnN
        (by simp only [h5, h6, h7, h8, h9, h10, h20]; decide) (by decide) ?_ ?_
      · rw [oslaThreshold_eq_closed (by decide) (by decide), harmTail_def]
        norm_num only [sum_Icc_succ_top, Icc_eq_empty, sum_empty]
      · simp only [h5, h6, h7, h8, h9, h10, h20]; intro hlt; first | omega |
          { rw [oslaThreshold_eq_closed (by decide) (by decide), harmTail_def]
            norm_num only [sum_Icc_succ_top, Icc_eq_empty, sum_empty] } }
private theorem p2PreValue_small_N_pred_p1Threshold :
    p2PreValue 3 1 = 1 / 6 ∧ p2PreValue 4 1 = 5 / 24 ∧ p2PreValue 5 2 = 2 / 15 ∧
    p2PreValue 6 2 = 29 / 180 ∧ p2PreValue 7 2 = 229 / 1260 ∧ p2PreValue 8 3 = 159 / 1120 ∧
    p2PreValue 9 3 = 4829 / 30240 ∧ p2PreValue 10 3 = 5809 / 33600 ∧
    p2PreValue 20 7 = 252676101061 / 1676106432000 := by
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10, h20⟩ := p1Threshold_small_N
  obtain ⟨_, _, q7, _, q9, q10, q20⟩ := oslaThreshold_second_cand_le_two_thirds_small_N
  obtain ⟨c5, c6, c7, c8, c9, c10, c20⟩ := oslaThreshold_small_N_le_half_iff
  have a := @sum_Icc_succ_top (M := ℝ); have b := @Icc_eq_empty (α := ℕ)
  have c := @sum_empty (ι := ℕ) (M := ℝ); have d := @p1CandidateTrans_apply
  have hf (N j : ℕ) (hq : oslaThreshold N (p1Threshold N + 2) ≤ 2 / 3) (hN : 3 ≤ N := by decide)
      (hj : p1Threshold N < j := by simp only [h7, h9, h10, h20]; decide)
      (hjN : j ≤ N := by decide) := p2Value_half_of_second_accept hN hj hjN hq
  have c3 : ∀ m, p1Threshold 3 < m → m ≤ 3 → (oslaThreshold 3 m ≤ 1 / 2 ↔ 3 ≤ m) :=
    fun m hm _ ↦ by obtain rfl : m = 3 := by rw [h3] at hm; omega
                    simp [oslaThreshold_self]
  have c4 : ∀ m, p1Threshold 4 < m → m ≤ 4 → (oslaThreshold 4 m ≤ 1 / 2 ↔ 3 ≤ m) :=
    fun m hm hm4 ↦ oslaThreshold_le_half_iff_of_adjacent (by decide) hm hm4 (by rw [h4]; decide)
      (by decide) (by rw [oslaThreshold_eq_closed (by decide) (by decide), harmTail_def]
                      norm_num only [a, b, c]) (by rw [h4]; omega)
  have ev {N ns n₁ : ℕ} (hns : p1Threshold N = ns)
      (hc : ∀ k, p1Threshold N < k → k ≤ N → (oslaThreshold N k ≤ 1 / 2 ↔ n₁ ≤ k))
      (hN : 3 ≤ N := by decide) (hgt : ns < n₁ := by decide) (hle : n₁ ≤ N := by decide) :=
    p2PreValue_pred_split hN hns hgt hle hc
  exact ⟨by rw [ev h3 c3]; norm_num only [a, b, c, d],
    by rw [ev h4 c4]; norm_num only [a, b, c, d], by rw [ev h5 c5]; norm_num only [a, b, c, d],
    by rw [ev h6 c6]; norm_num only [a, b, c, d],
    by rw [ev h7 c7]; norm_num only [a, b, c, d, hf 7 4 q7, harmTail_def],
    by rw [ev h8 c8]; norm_num only [a, b, c, d],
    by rw [ev h9 c9]; norm_num only [a, b, c, d, hf 9 5 q9, harmTail_def],
    by rw [ev h10 c10]; norm_num only [a, b, c, d, hf 10 5 q10, harmTail_def],
    by rw [ev h20 c20]; norm_num only [a, b, c, d, hf 20 9 q20, hf 20 10 q20, hf 20 11 q20,
      harmTail_def]⟩
/-- Exact pre-threshold preemption cutoffs `p2PreThreshold N` ($1, 1, 2, 2, 2, 2, 2, 3, 5$). -/
theorem p2PreThreshold_small_N :
    p2PreThreshold 3 = 1 ∧ p2PreThreshold 4 = 1 ∧ p2PreThreshold 5 = 2 ∧
    p2PreThreshold 6 = 2 ∧ p2PreThreshold 7 = 2 ∧ p2PreThreshold 8 = 2 ∧
    p2PreThreshold 9 = 2 ∧ p2PreThreshold 10 = 3 ∧ p2PreThreshold 20 = 5 := by
  obtain ⟨_, _, h5, h6, h7, h8, h9, h10, h20⟩ := p1Threshold_small_N
  obtain ⟨v3, v4, v5, v6, v7, v8, v9, v10, v20⟩ := p2PreValue_small_N_pred_p1Threshold
  refine ⟨p2PreThreshold_eq_one_of_le (by decide) (by rw [v3]; norm_num),
    p2PreThreshold_eq_one_of_le (by decide) (by rw [v4]; norm_num),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    { refine p2PreThreshold_eq_of_adjacent (by decide)
        (by simp only [h5, h6, h7, h8, h9, h10, h20]; decide) ?_ ?_ <;>
      { (try rw [← not_le]); rw [p2PreValue_le_div_iff (by decide)
          (by simp only [h5, h6, h7, h8, h9, h10, h20]; decide)]
        simp only [h5, h6, h7, h8, h9, h10, h20, v5, v6, v7, v8, v9, v10, v20]
        norm_num only [sum_Icc_succ_top, Icc_eq_empty, sum_empty] } }
/-- Exact equilibrium payoffs `p2PreValue N 0` ($u_2$) across $N \in \{3..10, 20\}$. -/
theorem p2PreValue_small_N_zero :
    p2PreValue 3 0 = 1 / 3 ∧ p2PreValue 4 0 = 1 / 4 ∧ p2PreValue 5 0 = 4 / 15 ∧
    p2PreValue 6 0 = 89 / 360 ∧ p2PreValue 7 0 = 589 / 2520 ∧ p2PreValue 8 0 = 263 / 1120 ∧
    p2PreValue 9 0 = 19949 / 90720 ∧ p2PreValue 10 0 = 10849 / 50400 ∧
    p2PreValue 20 0 = 614435739301 / 2933186256000 := by
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10, h20⟩ := p1Threshold_small_N
  obtain ⟨_, _, n5, n6, n7, n8, n9, n10, n20⟩ := p2PreThreshold_small_N
  obtain ⟨v3, v4, v5, v6, v7, v8, v9, v10, v20⟩ := p2PreValue_small_N_pred_p1Threshold
  have hz {N n₀ ns : ℕ} {v r : ℝ} (hns : p1Threshold N = ns) (hn₀ : p2PreThreshold N = n₀)
      (hv : p2PreValue N (ns - 1) = v)
      (hr : (((n₀ - 1 : ℕ) : ℝ) / N) * (∑ k ∈ Icc n₀ (ns - 1), 1 / ((k : ℝ) - 1)) +
          (((n₀ - 1 : ℕ) : ℝ) / ((ns - 1 : ℕ) : ℝ)) * v = r := by
        norm_num only [sum_Icc_succ_top, Icc_eq_empty, sum_empty])
      (h2 : 2 ≤ n₀ := by decide) (hlt : n₀ < ns := by decide) : p2PreValue N 0 = r := by
    rw [p2PreValue_zero_of_preThreshold hns hn₀ h2 hlt, hv, hr]
  exact ⟨by rw [p2PreValue_of_lt (by rw [h3]; decide), v3]; norm_num,
    by rw [p2PreValue_of_lt (by rw [h4]; decide), v4]; norm_num, hz h5 n5 v5, hz h6 n6 v6,
    hz h7 n7 v7, hz h8 n8 v8, hz h9 n9 v9, hz h10 n10 v10, hz h20 n20 v20⟩
/-- Consistency between dynamic programming and exhaustive enumeration on `Equiv.Perm (Fin 4)`. -/
theorem p2PreValue_4_zero_eq_expectedV2Pi1 : p2PreValue 4 0 = (expectedV2Pi1 : ℝ) := by
  rw [p2PreValue_small_N_zero.2.1, expectedV2Pi1_eq]; norm_num
/-- Player 2's game value `p2PreValue N 0` is not monotonically decreasing in $N$. -/
theorem p2PreValue_non_monotone_in_N :
    p2PreValue 4 0 < p2PreValue 5 0 ∧ p2PreValue 7 0 < p2PreValue 8 0 := by
  obtain ⟨_, u4, u5, _, u7, u8, _⟩ := p2PreValue_small_N_zero; rw [u4, u5, u7, u8]; norm_num

end Papers.arxiv_2409_04153
