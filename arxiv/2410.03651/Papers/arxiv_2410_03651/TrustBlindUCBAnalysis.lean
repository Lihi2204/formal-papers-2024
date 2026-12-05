module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changxiao Cai and Jiacheng Zhang, "Minimax-optimal trust-aware multi-armed bandits",
arXiv:2410.03651 (v1), https://arxiv.org/abs/2410.03651. Original paper copyright (c) 2024
Changxiao Cai and Jiacheng Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_03651.TrustBlindUCB

/-!
# Stage 1 and Stage 2 Trust-Excess Analysis for Trust-Blind UCB

This module formalizes the Stage 1 and Stage 2 cumulative trust and recommendation-excess analysis
for Theorem 1 (`\label{thm:UCB-blind-fail}`, `analysis.tex:44–62`, `proof-lb.tex:71–268`) of
Changxiao Cai and Jiacheng Zhang, *"Minimax-optimal trust-aware multi-armed bandits"*
(`arXiv:2410.03651v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03651.trustSumExcessEvent`,
  `Papers.arxiv_2410_03651.stage2PmExcessEvent`: the cumulative trust excess event
  $\mathcal{H}_h$ (`\label{eq:event-H}`, `proof-lb.tex:72`) and the Stage 2 optimal-arm
  recommendation excess event $\mathcal{J}_i$ (`\label{eq:event-J-1}`, `proof-lb.tex:202`).
* `Papers.arxiv_2410_03651.trustSumExcessEvent_eq_empty_of_le_stage1End`,
  `Papers.arxiv_2410_03651.prob_trustSumExcessEvent_eq_zero_of_le_stage1End`: Stage 1
  deterministic vanishing of $\mathcal{H}_h$ (`\label{eq: trust-sum-ub-case1}`,
  `proof-lb.tex:143`).
* `Papers.arxiv_2410_03651.trajTrust_le_one_third_of_notMem_stage2PmExcessEvent`,
  `Papers.arxiv_2410_03651.notMem_trustSumExcessEvent_of_stage2`,
  `Papers.arxiv_2410_03651.prob_biUnion_stage2PmExcessEvent_clipped_le`,
  `Papers.arxiv_2410_03651.prob_biUnion_trustSumExcessEvent_stage2_clipped_le`,
  `Papers.arxiv_2410_03651.prob_biUnion_stage2PmExcessEvent_unclipped_le`: Stage 2 high
  probability recommendation and trust bounds (`\label{eq:Ji-union-2-prob}`,
  `proof-lb.tex:146–268`).

## Source correspondence

* Appendix A cumulative trust event $\mathcal{H}_h$ and Stage 1 vanishing
  (`\label{eq:event-H}`,
  `proof-lb.tex:71–144`):
  `Papers.arxiv_2410_03651.trustSumExcessEvent`,
  `Papers.arxiv_2410_03651.trustSumExcessEvent_eq_empty_of_le_stage1End`,
  `Papers.arxiv_2410_03651.prob_trustSumExcessEvent_eq_zero_of_le_stage1End`.
* Appendix A Stage 2 recommendation excess event $\mathcal{J}_i$ and high-probability trust
  bounds (`\label{eq:event-J-1}`, `proof-lb.tex:146–268`):
  `Papers.arxiv_2410_03651.stage2PmExcessEvent`,
  `Papers.arxiv_2410_03651.trajTrust_le_one_third_of_notMem_stage2PmExcessEvent`,
  `Papers.arxiv_2410_03651.notMem_trustSumExcessEvent_of_stage2`,
  `Papers.arxiv_2410_03651.prob_biUnion_stage2PmExcessEvent_clipped_le`,
  `Papers.arxiv_2410_03651.prob_biUnion_trustSumExcessEvent_stage2_clipped_le`,
  `Papers.arxiv_2410_03651.prob_biUnion_stage2PmExcessEvent_unclipped_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2410_03651

/-! ### Horizon growth and schedule helper inequalities -/

section GrowthHelpers

/-- For `2 ≤ H`, `1 / 2 ≤ Real.log H`. -/
theorem half_le_log_of_two_le {H : ℕ} (hH : 2 ≤ H) : (1 / 2 : ℝ) ≤ Real.log (H : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := div_two_le_log_one_add (x := 1) ⟨zero_le_one, le_rfl⟩
    norm_num at h
    exact h
  exact hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hH))

private lemma three_div_five_le_log_two : (3 / 5 : ℝ) ≤ Real.log 2 := by
  have h54 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  have h65 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 6 / 5)
  have h43 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  have hprod : (5 / 4 : ℝ) * (6 / 5 : ℝ) * (4 / 3 : ℝ) = 2 := by norm_num
  have hlog : Real.log 2 = Real.log (5 / 4) + Real.log (6 / 5) + Real.log (4 / 3) := by
    rw [← hprod, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  linarith

/-- Any asymptotic horizon `2 ^ 250 ≤ H` satisfies `3 ≤ H`. -/
theorem three_le_of_asymp {H : ℕ} (hH : 2 ^ 250 ≤ H) : 3 ≤ H :=
  calc 3 ≤ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ 250 := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ H := hH

/-- Any asymptotic horizon `2 ^ 250 ≤ H` satisfies `150 ≤ Real.log H`. -/
theorem log_ge_150_of_asymp {H : ℕ} (hH : 2 ^ 250 ≤ H) :
    (150 : ℝ) ≤ Real.log (H : ℝ) := by
  have hpow : (2 : ℝ) ^ 250 ≤ (H : ℝ) := by exact_mod_cast hH
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have h2 := three_div_five_le_log_two
  linarith

/-- Bernoulli-type exponential upper bound `(1 + y) ^ n ≤ exp (n * y)` for `0 ≤ y`. -/
theorem one_add_pow_le_exp_mul {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    (1 + y) ^ n ≤ Real.exp ((n : ℝ) * y) := by
  have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hn : (1 + y) ^ n ≤ (Real.exp y) ^ n := pow_le_pow_left₀ (by positivity) h1 n
  rwa [← Real.exp_nat_mul] at hn

private lemma sq_mul_12000_le_horizon {H : ℕ} (hH : 2 ^ 250 ≤ H) :
    12000 * (Real.log (H : ℝ)) ^ 2 ≤ (H : ℝ) := by
  have h3 := three_le_of_asymp hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  set L := Real.log (H : ℝ)
  have hL : (150 : ℝ) ≤ L := log_ge_150_of_asymp hH
  have hexp : (1 + L / 6) ^ 6 ≤ (H : ℝ) := by
    have h6 := one_add_pow_le_exp_mul (y := L / 6) (by positivity) 6
    have hmul : ((6 : ℕ) : ℝ) * (L / 6) = L := by push_cast; ring
    rwa [hmul, Real.exp_log hH_pos] at h6
  have hbase1 : (26 : ℝ) ≤ 1 + L / 6 := by linarith
  have hbase2 : L / 6 ≤ 1 + L / 6 := by linarith
  have hp4 : (26 : ℝ) ^ 4 ≤ (1 + L / 6) ^ 4 := pow_le_pow_left₀ (by positivity) hbase1 4
  have hp2 : (L / 6) ^ 2 ≤ (1 + L / 6) ^ 2 := pow_le_pow_left₀ (by positivity) hbase2 2
  have hprod : (26 : ℝ) ^ 4 * (L / 6) ^ 2 ≤ (1 + L / 6) ^ 4 * (1 + L / 6) ^ 2 :=
    mul_le_mul hp4 hp2 (by positivity) (by positivity)
  have hpow6 : (1 + L / 6) ^ 4 * (1 + L / 6) ^ 2 = (1 + L / 6) ^ 6 := by ring
  rw [hpow6] at hprod
  have hcoef : 12000 * L ^ 2 ≤ (26 : ℝ) ^ 4 * (L / 6) ^ 2 := by nlinarith
  exact hcoef.trans (hprod.trans hexp)

/-- For `2 ^ 250 ≤ H`, `250 * log H ≤ stage1End H`. -/
theorem stage1End_ge_250_mul_log {H : ℕ} (hH : 2 ^ 250 ≤ H) :
    250 * Real.log (H : ℝ) ≤ (stage1End H : ℝ) := by
  have hL := log_ge_150_of_asymp hH
  have hfl := Nat.sub_one_lt_floor (256 * Real.log (H : ℝ))
  rw [stage1End_def]
  linarith

/-- For `2 ^ 250 ≤ H`, `stage2End H ≤ H`. -/
theorem stage2End_le_horizon {H : ℕ} (hH : 2 ^ 250 ≤ H) : stage2End H ≤ H := by
  have hL := log_ge_150_of_asymp hH
  have hsq := sq_mul_12000_le_horizon hH
  have hfl : (stage2End H : ℝ) ≤ 1024 * Real.log (H : ℝ) := by
    rw [stage2End_def]; exact Nat.floor_le (by positivity)
  have hle : (stage2End H : ℝ) ≤ (H : ℝ) := by nlinarith
  exact_mod_cast hle

/-- For `2 ≤ H`, `4 ≤ stage2End H`. -/
theorem four_le_stage2End {H : ℕ} (hH : 2 ≤ H) : 4 ≤ stage2End H := by
  have hlog := half_le_log_of_two_le hH
  have hfl := Nat.sub_one_lt_floor (1024 * Real.log (H : ℝ))
  have hlt : (4 : ℝ) < (stage2End H : ℝ) := by rw [stage2End_def]; linarith
  exact_mod_cast hlt.le

/-- `trustSumBound H h` is nonnegative for all `H` and `h`. -/
theorem trustSumBound_nonneg (H h : ℕ) : 0 ≤ trustSumBound H h := by
  rw [trustSumBound_def]
  split_ifs with h1 h2
  · positivity
  · positivity
  · by_cases hs0 : stage2End H = 0
    · simp [hs0]
    · have hs_pos : (0 : ℝ) < (stage2End H : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
      have hgt : stage2End H < h := not_le.mp h2
      have hlog_nn : 0 ≤ Real.log ((h : ℝ) / (stage2End H : ℝ)) :=
        Real.log_nonneg ((one_le_div hs_pos).mpr (by exact_mod_cast hgt.le))
      positivity

/-- For `2 ^ 250 ≤ H`, `trustSumBound H H ≤ H / 12`. -/
theorem trustSumBound_top_le_twelfth_horizon {H : ℕ} (hH : 2 ^ 250 ≤ H) :
    trustSumBound H H ≤ (1 / 12 : ℝ) * (H : ℝ) := by
  have h3 := three_le_of_asymp hH
  have hL := log_ge_150_of_asymp hH
  have hsq := sq_mul_12000_le_horizon hH
  have hub := trustSumBound_lt_512_mul_log_mul_one_add_log h3 (stage2End_le_horizon hH) le_rfl
  nlinarith

private lemma stage2_unclipped_union_exp_le {L : ℝ} (hL : 150 ≤ L) :
    (2048 * L) * Real.exp (-(1 / 4 : ℝ) * L) ≤ Real.exp (-(1 / 20 : ℝ) * L) := by
  have hexp10 : (1 + L / 50) ^ 10 ≤ Real.exp ((1 / 5 : ℝ) * L) := by
    have h := one_add_pow_le_exp_mul (y := L / 50) (by positivity) 10
    have hmul : ((10 : ℕ) : ℝ) * (L / 50) = (1 / 5 : ℝ) * L := by push_cast; ring
    rwa [hmul] at h
  have hb1 : (4 : ℝ) ≤ 1 + L / 50 := by linarith
  have hb2 : L / 50 ≤ 1 + L / 50 := by linarith
  have hp9 : (4 : ℝ) ^ 9 ≤ (1 + L / 50) ^ 9 := pow_le_pow_left₀ (by positivity) hb1 9
  have hprod : (4 : ℝ) ^ 9 * (L / 50) ≤ (1 + L / 50) ^ 9 * (1 + L / 50) :=
    mul_le_mul hp9 hb2 (by positivity) (by positivity)
  have hp10 : (1 + L / 50) ^ 9 * (1 + L / 50) = (1 + L / 50) ^ 10 := by ring
  rw [hp10] at hprod
  have h2048 : 2048 * L ≤ Real.exp ((1 / 5 : ℝ) * L) :=
    (by linarith : 2048 * L ≤ (4 : ℝ) ^ 9 * (L / 50)).trans (hprod.trans hexp10)
  have hmul1 : (2048 * L) * Real.exp (-(1 / 5 : ℝ) * L) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right h2048 (Real.exp_pos (-(1 / 5 : ℝ) * L)).le
    rwa [← Real.exp_add, show (1 / 5 : ℝ) * L + -(1 / 5 : ℝ) * L = 0 by ring, Real.exp_zero] at hm
  have hsplit : Real.exp (-(1 / 4 : ℝ) * L) =
      Real.exp (-(1 / 5 : ℝ) * L) * Real.exp (-(1 / 20 : ℝ) * L) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (2048 * L) * Real.exp (-(1 / 4 : ℝ) * L)
      = ((2048 * L) * Real.exp (-(1 / 5 : ℝ) * L)) * Real.exp (-(1 / 20 : ℝ) * L) := by
        rw [hsplit]; ring
    _ ≤ 1 * Real.exp (-(1 / 20 : ℝ) * L) :=
        mul_le_mul_of_nonneg_right hmul1 (Real.exp_pos _).le
    _ = Real.exp (-(1 / 20 : ℝ) * L) := one_mul _

end GrowthHelpers

/-! ### Cumulative trust excess event $\mathcal{H}_h$ and Stage 1 -/

section Stage1

/-- Cumulative trust excess event
$\mathcal{H}_h \coloneqq \{\omega \mid \sum_{i=1}^h t_i(\omega) > s_h\}$ on `ucbHardEnv H` at
round `h`. -/
def trustSumExcessEvent (H h : ℕ) : Set (BanditHist 260 H) :=
  {ω | trustSumBound H h < ∑ i ∈ Finset.Icc 1 h, trajTrust (ucbHardEnv H) H i ω}

/-- Definitional unfolding of `trustSumExcessEvent`. -/
theorem trustSumExcessEvent_def (H h : ℕ) :
    trustSumExcessEvent H h =
      {ω | trustSumBound H h < ∑ i ∈ Finset.Icc 1 h, trajTrust (ucbHardEnv H) H i ω} := by rfl

/-- Membership in `trustSumExcessEvent`. -/
@[simp, grind =]
theorem mem_trustSumExcessEvent_iff {H h : ℕ} {ω : BanditHist 260 H} :
    ω ∈ trustSumExcessEvent H h ↔
      trustSumBound H h < ∑ i ∈ Finset.Icc 1 h, trajTrust (ucbHardEnv H) H i ω := Iff.rfl

/-- Deterministic upper bound $\sum_{i=1}^h t_i(\omega) \le h$ on cumulative trust. -/
theorem sum_trajTrust_le_nat (H h : ℕ) (ω : BanditHist 260 H) :
    ∑ i ∈ Finset.Icc 1 h, trajTrust (ucbHardEnv H) H i ω ≤ (h : ℝ) := by
  calc ∑ i ∈ Finset.Icc 1 h, trajTrust (ucbHardEnv H) H i ω
      ≤ ∑ _i ∈ Finset.Icc 1 h, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [trajTrust_def]
        exact trustLevel_le_one _ _ i
    _ = ((h + 1 - 1 : ℕ) : ℝ) := by simp [Nat.card_Icc]
    _ = (h : ℝ) := by simp

/-- In Stage 1 (`h ≤ stage1End H`), `trustSumExcessEvent H h` is deterministically empty because
every trust level is at most `1` and `trustSumBound H h = h`. -/
theorem trustSumExcessEvent_eq_empty_of_le_stage1End {H h : ℕ} (hh : h ≤ stage1End H) :
    trustSumExcessEvent H h = ∅ := by
  ext ω
  simp only [mem_trustSumExcessEvent_iff, Set.mem_empty_iff_false, iff_false, not_lt,
    trustSumBound_of_le_stage1End hh]
  exact sum_trajTrust_le_nat H h ω

/-- Under any admissible policy, `trustSumExcessEvent H h` has probability zero whenever
`h ≤ stage1End H`. -/
theorem prob_trustSumExcessEvent_eq_zero_of_le_stage1End (pol : AdmissiblePolicy 260) {H h : ℕ}
    (hh : h ≤ stage1End H) :
    (banditTrajMeasure (ucbHardEnv H) pol H).real (trustSumExcessEvent H h) = 0 := by
  rw [trustSumExcessEvent_eq_empty_of_le_stage1End hh, measureReal_empty]

end Stage1

/-! ### Stage 2 recommendation excess event $\mathcal{J}_i$ and trust decay bounds -/

section Stage2

/-- Stage 2 optimal-arm recommendation excess event
$\mathcal{J}_i \coloneqq \{\omega \mid \sum_{j=1}^i \mathds{1}\{a^{\mathsf{pm}}_j = K\} >
\frac{19}{60} i\}$ at step `i`. -/
def stage2PmExcessEvent (H i : ℕ) : Set (BanditHist 260 H) :=
  {ω | (19 / 60 : ℝ) * (i : ℝ) <
    ∑ j ∈ Finset.Icc 1 i, if trajPm H j ω = optArm260 then (1 : ℝ) else 0}

/-- Definitional unfolding of `stage2PmExcessEvent`. -/
theorem stage2PmExcessEvent_def (H i : ℕ) :
    stage2PmExcessEvent H i =
      {ω | (19 / 60 : ℝ) * (i : ℝ) <
        ∑ j ∈ Finset.Icc 1 i, if trajPm H j ω = optArm260 then (1 : ℝ) else 0} := by rfl

/-- Membership in `stage2PmExcessEvent`. -/
@[simp, grind =]
theorem mem_stage2PmExcessEvent_iff {H i : ℕ} {ω : BanditHist 260 H} :
    ω ∈ stage2PmExcessEvent H i ↔
      (19 / 60 : ℝ) * (i : ℝ) <
        ∑ j ∈ Finset.Icc 1 i, if trajPm H j ω = optArm260 then (1 : ℝ) else 0 := Iff.rfl

/-- If `20 ≤ stage1End H` and `ω ∉ stage2PmExcessEvent H (i - 1)`, then for every round `i` with
`stage1End H < i ≤ stage2End H + 1`, the trust level `trajTrust (ucbHardEnv H) H i ω` is at most
`1 / 3`. -/
theorem trajTrust_le_one_third_of_notMem_stage2PmExcessEvent {H i : ℕ}
    (hs1 : 20 ≤ stage1End H) (hi1 : stage1End H < i) (hi2 : i ≤ stage2End H + 1)
    {ω : BanditHist 260 H} (hnot : ω ∉ stage2PmExcessEvent H (i - 1)) :
    trajTrust (ucbHardEnv H) H i ω ≤ 1 / 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  simp only [Nat.add_sub_cancel] at hnot
  have hm20 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 20 ≤ m)
  have hle : ∑ j ∈ Finset.Icc 1 m, (if trajPm H j ω = optArm260 then (1 : ℝ) else 0) ≤
      (19 / 60 : ℝ) * (m : ℝ) := not_lt.mp hnot
  rw [trajTrust_def, trustLevel_eq_div _ _ (Nat.le_add_left 1 m)]
  have hset : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsum_eq :
      (∑ j ∈ Finset.Ico 1 (m + 1),
        if trajPm H j ω ∈ (ucbHardEnv H).trustSet then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.Icc 1 m, if trajPm H j ω = optArm260 then (1 : ℝ) else 0 := by
    rw [hset]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hp : trajPm H j ω = optArm260 <;> simp [hp]
  rw [hsum_eq, div_le_iff₀ (by positivity)]
  push_cast
  linarith

/-- If `20 ≤ stage1End H` and `ω ∉ stage2PmExcessEvent H m` for all
`m ∈ Finset.Icc (stage1End H) (stage2End H)`, then `ω ∉ trustSumExcessEvent H h` for every round
`h` in Stage 2 (`stage1End H < h ≤ stage2End H`). -/
theorem notMem_trustSumExcessEvent_of_stage2 {H h : ℕ} (hs1 : 20 ≤ stage1End H)
    (hh1 : stage1End H < h) (hh2 : h ≤ stage2End H) {ω : BanditHist 260 H}
    (hJ : ∀ m ∈ Finset.Icc (stage1End H) (stage2End H), ω ∉ stage2PmExcessEvent H m) :
    ω ∉ trustSumExcessEvent H h := by
  rw [mem_trustSumExcessEvent_iff, not_lt, trustSumBound_of_stage2 hh1 hh2]
  have hunion : Finset.Icc 1 h =
      Finset.Icc 1 (stage1End H) ∪ Finset.Icc (stage1End H + 1) h := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (stage1End H)) (Finset.Icc (stage1End H + 1) h) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      have := (Finset.mem_Icc.mp hj1).2; have := (Finset.mem_Icc.mp hj2).1; omega
  rw [hunion, Finset.sum_union hdisj]
  have hpart1 := sum_trajTrust_le_nat H (stage1End H) ω
  have hpart2 : ∑ i ∈ Finset.Icc (stage1End H + 1) h, trajTrust (ucbHardEnv H) H i ω ≤
      (1 / 3 : ℝ) * ((h : ℝ) - (stage1End H : ℝ)) := by
    calc ∑ i ∈ Finset.Icc (stage1End H + 1) h, trajTrust (ucbHardEnv H) H i ω
        ≤ ∑ _i ∈ Finset.Icc (stage1End H + 1) h, (1 / 3 : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ by
            have hi_mem := Finset.mem_Icc.mp hi
            exact trajTrust_le_one_third_of_notMem_stage2PmExcessEvent hs1
              (by omega) (by omega) (hJ (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      _ = ((h + 1 - (stage1End H + 1) : ℕ) : ℝ) * (1 / 3 : ℝ) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      _ = (1 / 3 : ℝ) * ((h : ℝ) - (stage1End H : ℝ)) := by
          have hsub : h + 1 - (stage1End H + 1) = h - stage1End H := by omega
          rw [hsub, Nat.cast_sub hh1.le]; ring
  linarith

/-- Almost every trajectory has nonnegative realized rewards across all rounds `1 ≤ j ≤ H`. -/
theorem ae_forall_trajReward_nonneg (E : TrustAwareBanditEnv 260)
    (pol : AdmissiblePolicy 260) (H : ℕ) :
    ∀ᵐ ω ∂(banditTrajMeasure E pol H), ∀ j ∈ Finset.Icc 1 H, 0 ≤ trajReward H j ω := by
  have hall : ∀ᵐ ω ∂(banditTrajMeasure E pol H),
      ∀ j ∈ Finset.Icc 1 H, trajReward H j ω ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ ae_trajReward_mem_Icc E pol H j
  filter_upwards [hall] with ω hω j hj using (hω j hj).1

private lemma measureReal_compl_zero_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Ω → Prop} (hP : ∀ᵐ ω ∂μ, P ω) :
    μ.real {ω | ¬ P ω} = 0 := by
  rw [measureReal_def, ae_iff.mp hP, ENNReal.toReal_zero]

private lemma prob_stage2PmExcessEvent_clipped_step {H i : ℕ} (hH : 2 ^ 250 ≤ H)
    (hi : i ∈ Finset.Icc (stage1End H) (stage2End H)) :
    (banditTrajMeasure (ucbHardEnv H) (trustBlindUCBClippedPolicy 260 H) H).real
        (stage2PmExcessEvent H i) ≤
      Real.exp (-(4 / 3 : ℝ) * Real.log (H : ℝ)) := by
  let pol := trustBlindUCBClippedPolicy 260 H
  let μ := banditTrajMeasure (ucbHardEnv H) pol H
  set L := Real.log (H : ℝ)
  have hL : (150 : ℝ) ≤ L := log_ge_150_of_asymp hH
  have h2 : 2 ≤ H := (by omega : 2 ≤ 3).trans (three_le_of_asymp hH)
  have hi_mem := Finset.mem_Icc.mp hi
  have hs1_ge : 250 * L ≤ (stage1End H : ℝ) := stage1End_ge_250_mul_log hH
  have hi_ge : 250 * L ≤ (i : ℝ) := hs1_ge.trans (by exact_mod_cast hi_mem.1)
  have hi1 : 1 ≤ i := by
    have : (1 : ℝ) ≤ (i : ℝ) := by linarith
    exact_mod_cast this
  have hiH : i ≤ H := hi_mem.2.trans (stage2End_le_horizon hH)
  let δ₁ : ℝ := Real.exp (-(4 / 3 : ℝ) * L)
  have hδ₁ : δ₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hlog_δ₁ : Real.log (1 / δ₁) = (4 / 3 : ℝ) * L := by
    dsimp only [δ₁]; rw [one_div, Real.log_inv, Real.log_exp]; ring
  let F_conc : Set (BanditHist 260 H) :=
    {ω | max (3 * Real.log (1 / δ₁)) (√(3 * ((i : ℝ) / 4) * Real.log (1 / δ₁))) <
      ∑ s ∈ Finset.range i,
        ((if trajPm H (s + 1) ω = optArm260 then (1 : ℝ) else 0) -
          trajCondProbPm pol H s optArm260 ω)}
  let F_rew : Set (BanditHist 260 H) := {ω | ¬ ∀ j ∈ Finset.Icc 1 H, 0 ≤ trajReward H j ω}
  have hsub : stage2PmExcessEvent H i ⊆ F_conc ∪ F_rew := by
    intro ω hω
    by_cases hrew : ∀ j ∈ Finset.Icc 1 H, 0 ≤ trajReward H j ω
    · refine Or.inl ?_
      change max _ _ < _
      have hcond_sum : ∑ s ∈ Finset.range i, trajCondProbPm pol H s optArm260 ω ≤
          (1 / 4 : ℝ) * (i : ℝ) := by
        calc ∑ s ∈ Finset.range i, trajCondProbPm pol H s optArm260 ω
            ≤ ∑ _s ∈ Finset.range i, (1 / 4 : ℝ) := Finset.sum_le_sum fun s hs ↦ by
              have hs_lt : s < i := Finset.mem_range.mp hs
              exact trajCondProbPm_trustBlindUCBClipped_le_quarter h2
                (lt_of_lt_of_le hs_lt hi_mem.2) (hs_lt.le.trans hiH) fun j hj ↦
                hrew j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
                  (Finset.mem_Icc.mp hj).2.trans (hs_lt.le.trans hiH)⟩)
          _ = (1 / 4 : ℝ) * (i : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hshift :
          (∑ s ∈ Finset.range i, if trajPm H (s + 1) ω = optArm260 then (1 : ℝ) else 0) =
            ∑ j ∈ Finset.Icc 1 i, if trajPm H j ω = optArm260 then (1 : ℝ) else 0 := by
        let g : ℕ → ℝ := fun j ↦ if trajPm H j ω = optArm260 then (1 : ℝ) else 0
        change ∑ s ∈ Finset.range i, g (s + 1) = ∑ j ∈ Finset.Icc 1 i, g j
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add' g 0 i 1, zero_add]; rfl
      have hmax_le :
          max (3 * Real.log (1 / δ₁)) (√(3 * ((i : ℝ) / 4) * Real.log (1 / δ₁))) ≤
            (1 / 15 : ℝ) * (i : ℝ) := by
        rw [hlog_δ₁]
        refine max_le (by linarith) ?_
        have hsq : 3 * ((i : ℝ) / 4) * ((4 / 3 : ℝ) * L) ≤ ((1 / 15 : ℝ) * (i : ℝ)) ^ 2 := by
          nlinarith
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      rw [Finset.sum_sub_distrib, hshift]
      have hω' : (19 / 60 : ℝ) * (i : ℝ) <
          ∑ j ∈ Finset.Icc 1 i, if trajPm H j ω = optArm260 then (1 : ℝ) else 0 := hω
      linarith
    · exact Or.inr hrew
  calc μ.real (stage2PmExcessEvent H i)
      ≤ μ.real (F_conc ∪ F_rew) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real F_conc + μ.real F_rew := measureReal_union_le _ _
    _ ≤ δ₁ + 0 := add_le_add
        (prob_sum_indicator_trajPm_sub_condProb_gt (ucbHardEnv H) pol hi1 hiH optArm260 hδ₁)
        (measureReal_compl_zero_of_ae
          (ae_forall_trajReward_nonneg (ucbHardEnv H) pol H)).le
    _ = δ₁ := add_zero δ₁

/-- High-probability bound on the union of Stage 2 recommendation excess events
`stage2PmExcessEvent H i` over `stage1End H ≤ i ≤ stage2End H` under `trustBlindUCBClippedPolicy`.
-/
theorem prob_biUnion_stage2PmExcessEvent_clipped_le {H : ℕ} (hH : 2 ^ 250 ≤ H) :
    (banditTrajMeasure (ucbHardEnv H) (trustBlindUCBClippedPolicy 260 H) H).real
        (⋃ i ∈ Finset.Icc (stage1End H) (stage2End H), stage2PmExcessEvent H i) ≤
      (H : ℝ) ^ (-(1 / 3 : ℝ)) := by
  let μ := banditTrajMeasure (ucbHardEnv H) (trustBlindUCBClippedPolicy 260 H) H
  have h3 := three_le_of_asymp hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  set L := Real.log (H : ℝ)
  have hL := log_ge_150_of_asymp hH
  have hs1_pos : 1 ≤ stage1End H := by
    have : (1 : ℝ) ≤ (stage1End H : ℝ) := by linarith [stage1End_ge_250_mul_log hH]
    exact_mod_cast this
  have hs2_le : stage2End H ≤ H := stage2End_le_horizon hH
  have hcard : ((Finset.Icc (stage1End H) (stage2End H)).card : ℝ) ≤ (H : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : stage2End H + 1 - stage1End H ≤ H)
  calc μ.real (⋃ i ∈ Finset.Icc (stage1End H) (stage2End H), stage2PmExcessEvent H i)
      ≤ ∑ i ∈ Finset.Icc (stage1End H) (stage2End H), μ.real (stage2PmExcessEvent H i) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.Icc (stage1End H) (stage2End H), Real.exp (-(4 / 3 : ℝ) * L) :=
        Finset.sum_le_sum fun i hi ↦ prob_stage2PmExcessEvent_clipped_step hH hi
    _ = ((Finset.Icc (stage1End H) (stage2End H)).card : ℝ) * Real.exp (-(4 / 3 : ℝ) * L) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H : ℝ) * Real.exp (-(4 / 3 : ℝ) * L) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = (H : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_def_of_pos hH_pos]
        conv_lhs => rw [← Real.exp_log hH_pos, ← Real.exp_add]
        congr 1; dsimp [L]; ring

/-- High-probability bound on the union of Stage 2 cumulative trust excess events
`trustSumExcessEvent H h` over `stage1End H < h ≤ stage2End H` under `trustBlindUCBClippedPolicy`.
-/
theorem prob_biUnion_trustSumExcessEvent_stage2_clipped_le {H : ℕ} (hH : 2 ^ 250 ≤ H) :
    (banditTrajMeasure (ucbHardEnv H) (trustBlindUCBClippedPolicy 260 H) H).real
        (⋃ h ∈ Finset.Icc (stage1End H + 1) (stage2End H), trustSumExcessEvent H h) ≤
      (H : ℝ) ^ (-(1 / 3 : ℝ)) := by
  let μ := banditTrajMeasure (ucbHardEnv H) (trustBlindUCBClippedPolicy 260 H) H
  have hs1_20 : 20 ≤ stage1End H := by
    have : (20 : ℝ) ≤ (stage1End H : ℝ) := by
      linarith [log_ge_150_of_asymp hH, stage1End_ge_250_mul_log hH]
    exact_mod_cast this
  have hsub :
      (⋃ h ∈ Finset.Icc (stage1End H + 1) (stage2End H), trustSumExcessEvent H h) ⊆
        ⋃ i ∈ Finset.Icc (stage1End H) (stage2End H), stage2PmExcessEvent H i := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, exists_prop] at hnot hω
    push Not at hnot
    rcases hω with ⟨h, hh, hh_ex⟩
    have hh_mem := Finset.mem_Icc.mp hh
    exact notMem_trustSumExcessEvent_of_stage2 hs1_20 (by omega) hh_mem.2 hnot hh_ex
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (prob_biUnion_stage2PmExcessEvent_clipped_le hH)

private lemma pullCountIco_optArm260_eq_sum_compliance_noncompliance {H s : ℕ}
    (ω : BanditHist 260 H) :
    (pullCountIco H 0 s optArm260 ω : ℝ) =
      (∑ h ∈ Finset.Icc 1 s, complianceBit (trajChi H h ω) *
          (if trajPm H h ω = optArm260 then (1 : ℝ) else 0)) +
        ∑ h ∈ Finset.Icc 1 s, (1 - complianceBit (trajChi H h ω)) *
          (if trajOwn H h ω = optArm260 then (1 : ℝ) else 0) := by
  rw [pullCountIco_def, Nat.cast_sum, ← Finset.sum_add_distrib]
  let g : ℕ → ℝ := fun h ↦
    complianceBit (trajChi H h ω) * (if trajPm H h ω = optArm260 then (1 : ℝ) else 0) +
      (1 - complianceBit (trajChi H h ω)) * (if trajOwn H h ω = optArm260 then (1 : ℝ) else 0)
  have hshift : ∑ j ∈ Finset.Ico 0 s, g (j + 1) = ∑ h ∈ Finset.Icc 1 s, g h := by
    rw [Finset.sum_Ico_add' g 0 s 1, zero_add]; rfl
  rw [← hshift]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, trajAc_def, indicator_executedArm_eq]

private lemma half_indicator_le_trust_mix {t I : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hI : I = 0 ∨ I = 1) :
    (1 / 2 : ℝ) * I ≤ t * I + (1 / 2 : ℝ) * (1 - t) := by
  rcases hI with rfl | rfl <;> linarith [ht.1, ht.2]

private lemma notMem_stage2PmExcessEvent_unclipped_of_good {H i : ℕ} (hH : 2 ^ 250 ≤ H)
    (hi : i ∈ Finset.Icc (stage1End H) (stage2End H)) {ω : BanditHist 260 H}
    (hrew : ∀ j ∈ Finset.Icc 1 H, 0 ≤ trajReward H j ω)
    (hdev : ∀ n ∈ Finset.Icc 0 H, rewardDevSum (ucbHardEnv H) H 0 n optArm260 ω ≤
      √(2 * (pullCountIco H 0 n optArm260 ω : ℝ) * Real.log (H : ℝ)))
    (hargmax : ∀ (s : ℕ) (hs : s < H), trajPm H (s + 1) ω ∈
      argmaxSet Finset.univ Finset.univ_nonempty
        (trustBlindUCBScore H s (obsPrefix (prefixProj H s hs.le ω))))
    (hlower : ∀ s ∈ Finset.Icc 1 (stage2End H),
      (1 / 2 : ℝ) * (∑ h ∈ Finset.Icc 1 s, if trajPm H h ω = optArm260 then (1 : ℝ) else 0) -
        2 * max ((3 / 4 : ℝ) * Real.log (H : ℝ))
          (√((3 / 4 : ℝ) * (s : ℝ) * Real.log (H : ℝ))) ≤
        (pullCountIco H 0 s optArm260 ω : ℝ)) :
    ω ∉ stage2PmExcessEvent H i := by
  intro hex
  rw [mem_stage2PmExcessEvent_iff] at hex
  set L := Real.log (H : ℝ)
  have hL : (150 : ℝ) ≤ L := log_ge_150_of_asymp hH
  have h2 : 2 ≤ H := (by omega : 2 ≤ 3).trans (three_le_of_asymp hH)
  have hi_mem := Finset.mem_Icc.mp hi
  have hi_ge_L : 250 * L ≤ (i : ℝ) :=
    (stage1End_ge_250_mul_log hH).trans (by exact_mod_cast hi_mem.1)
  have hi258 : 258 ≤ i := by
    have : (258 : ℝ) ≤ (i : ℝ) := by linarith
    exact_mod_cast this
  have hiH : i ≤ H := hi_mem.2.trans (stage2End_le_horizon hH)
  let S_opt := (Finset.Icc 1 i).filter fun j ↦ trajPm H j ω = optArm260
  have hsum_card :
      (∑ j ∈ Finset.Icc 1 i, if trajPm H j ω = optArm260 then (1 : ℝ) else 0) =
        (S_opt.card : ℝ) := by
    simp [S_opt, Finset.sum_boole]
  have hcard_gt : (19 / 60 : ℝ) * (i : ℝ) < (S_opt.card : ℝ) := hsum_card ▸ hex
  have hcard_ge2 : 2 ≤ S_opt.card := by
    have : (2 : ℝ) < (S_opt.card : ℝ) := by linarith
    exact_mod_cast this.le
  have hS_ne : S_opt.Nonempty := Finset.card_pos.mp (by omega)
  let j_last := S_opt.max' hS_ne
  have hj_mem : j_last ∈ S_opt := Finset.max'_mem S_opt hS_ne
  have hj_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1
  have hj_opt : trajPm H j_last ω = optArm260 := (Finset.mem_filter.mp hj_mem).2
  have hsub_j : S_opt ⊆ Finset.Icc 1 j_last := fun j hj ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1,
      Finset.le_max' S_opt j hj⟩
  have hj_ge2 : 2 ≤ j_last := by
    have hcle := Finset.card_le_card hsub_j
    rw [Nat.card_Icc] at hcle
    omega
  set s := j_last - 1
  have hs_succ : s + 1 = j_last := Nat.sub_add_cancel (by omega)
  have hs1 : 1 ≤ s := by omega
  have hsi : s < i := by omega
  have hsH : s < H := lt_of_lt_of_le hsi hiH
  have hsum_split :
      (∑ j ∈ Finset.Icc 1 i, if trajPm H j ω = optArm260 then (1 : ℝ) else 0) =
        (∑ j ∈ Finset.Icc 1 s, if trajPm H j ω = optArm260 then (1 : ℝ) else 0) + 1 := by
    have hunion : Finset.Icc 1 i =
        Finset.Icc 1 s ∪ insert (s + 1) (Finset.Icc (s + 2) i) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
    have hdisj : Disjoint (Finset.Icc 1 s) (insert (s + 1) (Finset.Icc (s + 2) i)) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        rcases Finset.mem_insert.mp hj2 with rfl | hj2'
        · have := (Finset.mem_Icc.mp hj1).2; omega
        · have := (Finset.mem_Icc.mp hj1).2; have := (Finset.mem_Icc.mp hj2').1; omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
    have htail : (∑ j ∈ Finset.Icc (s + 2) i,
        if trajPm H j ω = optArm260 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj' := Finset.mem_Icc.mp hj
        have hne : trajPm H j ω ≠ optArm260 := fun heq ↦ by
          have hmem : j ∈ S_opt :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩, heq⟩
          have hle_max := Finset.le_max' S_opt j hmem
          omega
        simp [hne]
    rw [htail, add_zero, hs_succ, hj_opt]; simp
  have hpm_s : (19 / 60 : ℝ) * (i : ℝ) - 1 <
      ∑ j ∈ Finset.Icc 1 s, if trajPm H j ω = optArm260 then (1 : ℝ) else 0 := by linarith
  have hmax_le :
      max ((3 / 4 : ℝ) * L) (√((3 / 4 : ℝ) * (s : ℝ) * L)) ≤ (1 / 18 : ℝ) * (i : ℝ) := by
    refine max_le (by linarith) ?_
    have hs_le_i : (s : ℝ) ≤ (i : ℝ) := by exact_mod_cast hsi.le
    have hsq : (3 / 4 : ℝ) * (s : ℝ) * L ≤ ((1 / 18 : ℝ) * (i : ℝ)) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hpull_ge := hlower s (Finset.mem_Icc.mpr ⟨hs1, hsi.le.trans hi_mem.2⟩)
  have hmax_arg : optArm260 ∈ argmaxSet Finset.univ Finset.univ_nonempty
      (trustBlindUCBScore H s (obsPrefix (prefixProj H s hsH.le ω))) := by
    have hm := hargmax s hsH
    rwa [hs_succ, hj_opt] at hm
  have hpull_lt := pullCountIco_optArm260_lt_of_argmax_stage2 h2 hs1 hsi hi258 hi_mem.2 hsH.le
    (fun j hj ↦ hrew j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans hsH.le⟩))
    (hdev s (Finset.mem_Icc.mpr ⟨Nat.zero_le s, hsH.le⟩)) hmax_arg
  have hi258_r : (258 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi258
  linarith

/-- High-probability bound on the union of Stage 2 recommendation excess events
`stage2PmExcessEvent H i` over `stage1End H ≤ i ≤ stage2End H` under the unclipped policy
`trustBlindUCBPolicy 260 H`. -/
theorem prob_biUnion_stage2PmExcessEvent_unclipped_le {H : ℕ} (hH : 2 ^ 250 ≤ H) :
    (banditTrajMeasure (ucbHardEnv H) (trustBlindUCBPolicy 260 H) H).real
        (⋃ i ∈ Finset.Icc (stage1End H) (stage2End H), stage2PmExcessEvent H i) ≤
      2 * (H : ℝ) ^ (-(1 / 20 : ℝ)) := by
  let pol := trustBlindUCBPolicy 260 H
  let μ := banditTrajMeasure (ucbHardEnv H) pol H
  have h3 := three_le_of_asymp hH
  have h2 : 2 ≤ H := by omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  set L := Real.log (H : ℝ)
  have hL : (150 : ℝ) ≤ L := log_ge_150_of_asymp hH
  have hs2_le : stage2End H ≤ H := stage2End_le_horizon hH
  let δ : ℝ := Real.exp (-(1 / 4 : ℝ) * L)
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hlog_δ : Real.log (1 / δ) = (1 / 4 : ℝ) * L := by
    dsimp only [δ]; rw [one_div, Real.log_inv, Real.log_exp]; ring
  let A_comp : ℕ → Set (BanditHist 260 H) := fun s ↦
    {ω | max (3 * Real.log (1 / δ)) (√(3 * (s : ℝ) * Real.log (1 / δ))) <
        ∑ h ∈ Finset.Icc (0 + 1) s,
          (trajTrust (ucbHardEnv H) H h ω - complianceBit (trajChi H h ω)) *
            (if trajPm H h ω = optArm260 then (1 : ℝ) else 0) ∧
      ∑ h ∈ Finset.Icc (0 + 1) s, (1 - trajTrust (ucbHardEnv H) H h ω) ≤ (s : ℝ)}
  let B_own : ℕ → Set (BanditHist 260 H) := fun s ↦
    {ω | max (3 * Real.log (1 / δ)) (√(3 * (s : ℝ) * Real.log (1 / δ))) <
      ∑ h ∈ Finset.Icc 1 s,
        (((ucbHardEnv H).ownPolicy h optArm260).toReal *
            (1 - trajTrust (ucbHardEnv H) H h ω) -
          (if trajOwn H h ω = optArm260 then (1 : ℝ) else 0) *
            (1 - complianceBit (trajChi H h ω)))}
  let R_dev : Set (BanditHist 260 H) :=
    {ω | ∃ n ∈ Finset.Icc 0 H,
      √(2 * (pullCountIco H 0 n optArm260 ω : ℝ) * L) <
        rewardDevSum (ucbHardEnv H) H 0 n optArm260 ω}
  let N_rew : Set (BanditHist 260 H) := {ω | ¬ ∀ j ∈ Finset.Icc 1 H, 0 ≤ trajReward H j ω}
  let N_arg : Set (BanditHist 260 H) :=
    {ω | ¬ ∀ (s : ℕ) (hs : s < H), trajPm H (s + 1) ω ∈
      argmaxSet Finset.univ Finset.univ_nonempty
        (trustBlindUCBScore H s (obsPrefix (prefixProj H s hs.le ω)))}
  have hsub :
      (⋃ i ∈ Finset.Icc (stage1End H) (stage2End H), stage2PmExcessEvent H i) ⊆
        (⋃ s ∈ Finset.Icc 1 (stage2End H), (A_comp s ∪ B_own s)) ∪ R_dev ∪ N_rew ∪ N_arg := by
    intro ω hω
    by_cases h_ab : ω ∈ ⋃ s ∈ Finset.Icc 1 (stage2End H), (A_comp s ∪ B_own s)
    · exact Or.inl (Or.inl (Or.inl h_ab))
    by_cases h_rd : ω ∈ R_dev
    · exact Or.inl (Or.inl (Or.inr h_rd))
    by_cases h_nr : ω ∈ N_rew
    · exact Or.inl (Or.inr h_nr)
    by_cases h_na : ω ∈ N_arg
    · exact Or.inr h_na
    exfalso
    have hrew : ∀ j ∈ Finset.Icc 1 H, 0 ≤ trajReward H j ω := not_not.mp h_nr
    have harg : ∀ (s : ℕ) (hs : s < H), trajPm H (s + 1) ω ∈
        argmaxSet Finset.univ Finset.univ_nonempty
          (trustBlindUCBScore H s (obsPrefix (prefixProj H s hs.le ω))) := not_not.mp h_na
    have hdev : ∀ n ∈ Finset.Icc 0 H, rewardDevSum (ucbHardEnv H) H 0 n optArm260 ω ≤
        √(2 * (pullCountIco H 0 n optArm260 ω : ℝ) * L) := fun n hn ↦
      not_lt.mp fun hgt ↦ h_rd ⟨n, hn, hgt⟩
    have hlower : ∀ s ∈ Finset.Icc 1 (stage2End H),
        (1 / 2 : ℝ) * (∑ h ∈ Finset.Icc 1 s, if trajPm H h ω = optArm260 then (1 : ℝ) else 0) -
          2 * max ((3 / 4 : ℝ) * L) (√((3 / 4 : ℝ) * (s : ℝ) * L)) ≤
          (pullCountIco H 0 s optArm260 ω : ℝ) := fun s hs ↦ by
      have hnot_s : ω ∉ A_comp s ∪ B_own s := fun hm ↦
        h_ab (Set.mem_iUnion₂.mpr ⟨s, hs, hm⟩)
      have hv_ok : ∑ h ∈ Finset.Icc (0 + 1) s, (1 - trajTrust (ucbHardEnv H) H h ω) ≤ (s : ℝ) := by
        calc ∑ h ∈ Finset.Icc 1 s, (1 - trajTrust (ucbHardEnv H) H h ω)
            ≤ ∑ _h ∈ Finset.Icc 1 s, (1 : ℝ) := Finset.sum_le_sum fun h _ ↦ by
              rw [trajTrust_def]; exact one_sub_trustLevel_le_one _ _ h
          _ = (s : ℝ) := by simp [Nat.card_Icc]
      have hA_le : ∑ h ∈ Finset.Icc 1 s,
          (trajTrust (ucbHardEnv H) H h ω - complianceBit (trajChi H h ω)) *
            (if trajPm H h ω = optArm260 then (1 : ℝ) else 0) ≤
          max ((3 / 4 : ℝ) * L) (√((3 / 4 : ℝ) * (s : ℝ) * L)) := by
        have h1 :
            ∑ h ∈ Finset.Icc (0 + 1) s,
              (trajTrust (ucbHardEnv H) H h ω - complianceBit (trajChi H h ω)) *
                (if trajPm H h ω = optArm260 then (1 : ℝ) else 0) ≤
              max (3 * Real.log (1 / δ)) (√(3 * (s : ℝ) * Real.log (1 / δ))) :=
          not_lt.mp fun hlt ↦ hnot_s (Or.inl ⟨hlt, hv_ok⟩)
        rw [zero_add] at h1
        rwa [hlog_δ, show 3 * ((1 / 4 : ℝ) * L) = (3 / 4 : ℝ) * L by ring,
          show 3 * (s : ℝ) * ((1 / 4 : ℝ) * L) = (3 / 4 : ℝ) * (s : ℝ) * L by ring] at h1
      have hB_le : ∑ h ∈ Finset.Icc 1 s,
          ((1 / 2 : ℝ) * (1 - trajTrust (ucbHardEnv H) H h ω) -
            (if trajOwn H h ω = optArm260 then (1 : ℝ) else 0) *
              (1 - complianceBit (trajChi H h ω))) ≤
          max ((3 / 4 : ℝ) * L) (√((3 / 4 : ℝ) * (s : ℝ) * L)) := by
        have hnB : ¬ max (3 * Real.log (1 / δ)) (√(3 * (s : ℝ) * Real.log (1 / δ))) < _ :=
          fun hc ↦ hnot_s (Or.inr hc)
        rw [not_lt, hlog_δ, show 3 * ((1 / 4 : ℝ) * L) = (3 / 4 : ℝ) * L by ring,
          show 3 * (s : ℝ) * ((1 / 4 : ℝ) * L) = (3 / 4 : ℝ) * (s : ℝ) * L by ring] at hnB
        refine (Finset.sum_congr rfl fun h _ ↦ ?_).symm.le.trans hnB
        have hp : ((ucbHardEnv H).ownPolicy h optArm260).toReal = 1 / 2 := by
          rw [ucbHardEnv_ownPolicy]; exact toReal_ucbHardOwnPolicy_optArm260 h
        rw [hp]
      simp_rw [sub_mul, Finset.sum_sub_distrib] at hA_le
      rw [Finset.sum_sub_distrib] at hB_le
      have hmix : (1 / 2 : ℝ) *
          (∑ h ∈ Finset.Icc 1 s, if trajPm H h ω = optArm260 then (1 : ℝ) else 0) ≤
          (∑ h ∈ Finset.Icc 1 s, trajTrust (ucbHardEnv H) H h ω *
              (if trajPm H h ω = optArm260 then (1 : ℝ) else 0)) +
            ∑ h ∈ Finset.Icc 1 s, (1 / 2 : ℝ) * (1 - trajTrust (ucbHardEnv H) H h ω) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun h _ ↦ half_indicator_le_trust_mix
          (by rw [trajTrust_def]; exact trustLevel_mem_Icc _ _ h)
          (by split_ifs <;> simp)
      rw [pullCountIco_optArm260_eq_sum_compliance_noncompliance]
      have hcomm :
          (∑ h ∈ Finset.Icc 1 s, (1 - complianceBit (trajChi H h ω)) *
            (if trajOwn H h ω = optArm260 then (1 : ℝ) else 0)) =
          ∑ h ∈ Finset.Icc 1 s,
            (if trajOwn H h ω = optArm260 then (1 : ℝ) else 0) *
              (1 - complianceBit (trajChi H h ω)) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm]
      linarith
    rcases Set.mem_iUnion₂.mp hω with ⟨i, hi, hi_ex⟩
    exact notMem_stage2PmExcessEvent_unclipped_of_good hH hi hrew hdev harg hlower hi_ex
  have hab_prob : μ.real (⋃ s ∈ Finset.Icc 1 (stage2End H), (A_comp s ∪ B_own s)) ≤
      Real.exp (-(1 / 20 : ℝ) * L) := by
    have hs2_ub : (stage2End H : ℝ) ≤ 1024 * L := by
      rw [stage2End_def]; exact Nat.floor_le (by positivity)
    calc μ.real (⋃ s ∈ Finset.Icc 1 (stage2End H), (A_comp s ∪ B_own s))
        ≤ ∑ s ∈ Finset.Icc 1 (stage2End H), μ.real (A_comp s ∪ B_own s) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _s ∈ Finset.Icc 1 (stage2End H), (2 * δ) := Finset.sum_le_sum fun s hs ↦ by
          have hs_mem := Finset.mem_Icc.mp hs
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_mem.1
          calc μ.real (A_comp s ∪ B_own s)
              ≤ μ.real (A_comp s) + μ.real (B_own s) := measureReal_union_le _ _
            _ ≤ δ + δ := add_le_add
                (prob_stage2_compliance_lower_tail (ucbHardEnv H) pol (hs_mem.2.trans hs2_le)
                  optArm260 hs_pos hδ)
                (prob_sum_ownPolicy_one_sub_trust_sub_noncompliance_gt (ucbHardEnv H) pol
                  hs_mem.1 (hs_mem.2.trans hs2_le) optArm260 hδ)
            _ = 2 * δ := by ring
      _ = (stage2End H : ℝ) * (2 * δ) := by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      _ ≤ (1024 * L) * (2 * δ) := mul_le_mul_of_nonneg_right hs2_ub (by positivity)
      _ = (2048 * L) * Real.exp (-(1 / 4 : ℝ) * L) := by dsimp [δ]; ring
      _ ≤ Real.exp (-(1 / 20 : ℝ) * L) := stage2_unclipped_union_exp_le hL
  have hrd_prob : μ.real R_dev ≤ Real.exp (-(1 / 20 : ℝ) * L) := by
    have h1 := prob_exists_rewardDevSum_gt_two_mul_log_le (ucbHardEnv H) pol h2 optArm260
    have hpow3 : 1 / (H : ℝ) ^ 3 = Real.exp (-3 * L) := by
      rw [one_div, ← Real.exp_log hH_pos, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; dsimp [L]; ring
    exact h1.trans ((le_of_eq hpow3).trans (Real.exp_le_exp.mpr (by linarith)))
  have hnr_prob : μ.real N_rew = 0 :=
    measureReal_compl_zero_of_ae (ae_forall_trajReward_nonneg (ucbHardEnv H) pol H)
  have hna_prob : μ.real N_arg = 0 :=
    measureReal_compl_zero_of_ae (ae_forall_trajPm_mem_argmaxSet_trustBlindUCB (ucbHardEnv H) H)
  calc μ.real (⋃ i ∈ Finset.Icc (stage1End H) (stage2End H), stage2PmExcessEvent H i)
      ≤ μ.real ((⋃ s ∈ Finset.Icc 1 (stage2End H), (A_comp s ∪ B_own s)) ∪
          R_dev ∪ N_rew ∪ N_arg) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real (⋃ s ∈ Finset.Icc 1 (stage2End H), (A_comp s ∪ B_own s)) +
          μ.real R_dev + μ.real N_rew + μ.real N_arg := by
        linarith [measureReal_union_le (μ := μ)
          ((⋃ s ∈ Finset.Icc 1 (stage2End H), (A_comp s ∪ B_own s)) ∪ R_dev ∪ N_rew) N_arg,
          measureReal_union_le (μ := μ)
            ((⋃ s ∈ Finset.Icc 1 (stage2End H), (A_comp s ∪ B_own s)) ∪ R_dev) N_rew,
          measureReal_union_le (μ := μ)
            (⋃ s ∈ Finset.Icc 1 (stage2End H), (A_comp s ∪ B_own s)) R_dev]
    _ ≤ Real.exp (-(1 / 20 : ℝ) * L) + Real.exp (-(1 / 20 : ℝ) * L) + 0 + 0 :=
        add_le_add (add_le_add (add_le_add hab_prob hrd_prob) hnr_prob.le) hna_prob.le
    _ = 2 * (H : ℝ) ^ (-(1 / 20 : ℝ)) := by
        rw [Real.rpow_def_of_pos hH_pos, show L * -(1 / 20 : ℝ) = -(1 / 20 : ℝ) * L by ring]; ring

end Stage2

end Papers.arxiv_2410_03651

end
