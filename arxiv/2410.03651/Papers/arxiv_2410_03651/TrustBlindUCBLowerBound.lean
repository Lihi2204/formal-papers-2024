module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changxiao Cai and Jiacheng Zhang, "Minimax-optimal trust-aware multi-armed bandits",
arXiv:2410.03651 (v1), https://arxiv.org/abs/2410.03651. Original paper copyright (c) 2024
Changxiao Cai and Jiacheng Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_03651.TrustBlindUCBAnalysis

/-!
# Expected Regret Lower Bound for Trust-Blind UCB

This module formalizes Stage 3 and the main expected regret lower bound of Theorem 1
(`\label{thm:UCB-blind-fail}`, `MAB-lb.tex:10–19`, `analysis.tex:26–68`,
`proof-lb.tex:41–443`) of Changxiao Cai and Jiacheng Zhang, *"Minimax-optimal trust-aware
multi-armed bandits"* (`arXiv:2410.03651v1`), under standard Lean axioms. On the $K = 260$
Bernoulli bandit instance `ucbHardEnv H` with trust set $\mathcal{T} = \{259\}$ and implementer
own policy $\pi^{\mathsf{own}}_h = \mathsf{Unif}(\{258, 259\})$, both the literal unclipped
trust-blind UCB policy `trustBlindUCBPolicy 260 H` (`proof-lb.tex:24`) and the `1 ∧ (...)`-clipped
trust-blind UCB policy `trustBlindUCBClippedPolicy 260 H` (`proof-lb.tex:165, 412, 418`) suffer
expected cumulative regret at least $c H / \sqrt{\log H}$ across all horizons $H \ge 2$ for an
explicit universal positive constant $c$ independent of $H$.

## Main declarations

* `Papers.arxiv_2410_03651.prob_biUnion_trustSumExcessEvent_clipped_le`,
  `Papers.arxiv_2410_03651.prob_biUnion_trustSumExcessEvent_unclipped_le`: full-horizon
  high-probability cumulative trust bounds (`\label{eq: trust-sum-ub}`, `proof-lb.tex:76, 270–443`).
* `Papers.arxiv_2410_03651.integral_sum_trajTrust_le_of_prob_excess`,
  `Papers.arxiv_2410_03651.one_step_le_expectedRegret_ucbHardEnv`,
  `Papers.arxiv_2410_03651.trustBlindUCBClipped_expectedRegret_asymp_lower_bound`,
  `Papers.arxiv_2410_03651.trustBlindUCB_expectedRegret_asymp_lower_bound`,
  `Papers.arxiv_2410_03651.trustBlindUCBLowerBoundConst`,
  `Papers.arxiv_2410_03651.trustBlindUCBLowerBoundConst_pos`,
  `Papers.arxiv_2410_03651.trustBlindUCB_expectedRegret_lower_bound`,
  `Papers.arxiv_2410_03651.trustBlindUCBClipped_expectedRegret_lower_bound`,
  `Papers.arxiv_2410_03651.exists_bandit_trustBlindUCB_expectedRegret_lower_bound`: expected
  regret lower bounds for Theorem 1 (`\label{thm:UCB-blind-fail}`, `MAB-lb.tex:10–19`).

## Source correspondence

* Theorem 1 (`\label{thm:UCB-blind-fail}`, `MAB-lb.tex:10–19`):
  `Papers.arxiv_2410_03651.trustBlindUCB_expectedRegret_lower_bound`,
  `Papers.arxiv_2410_03651.trustBlindUCBClipped_expectedRegret_lower_bound`,
  `Papers.arxiv_2410_03651.exists_bandit_trustBlindUCB_expectedRegret_lower_bound`.
* Appendix A cumulative trust high-probability bound Eq. (20) and Stage 3 induction
  (`\label{eq: trust-sum-ub}`,
  `proof-lb.tex:76–87, 270–443`):
  `Papers.arxiv_2410_03651.prob_biUnion_trustSumExcessEvent_clipped_le`,
  `Papers.arxiv_2410_03651.prob_biUnion_trustSumExcessEvent_unclipped_le`,
  `Papers.arxiv_2410_03651.integral_sum_trajTrust_le_of_prob_excess`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2410_03651

/-! ### Stage 3 induction and full-horizon bound Eq. (20) -/

section Stage3

private lemma measureReal_compl_zero_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Ω → Prop} (hP : ∀ᵐ ω ∂μ, P ω) :
    μ.real {ω | ¬ P ω} = 0 := by
  rw [measureReal_def, ae_iff.mp hP, ENNReal.toReal_zero]

private lemma ae_forall_trajOwn_ucbHardEnv (pol : AdmissiblePolicy 260) (H : ℕ) :
    ∀ᵐ ω ∂(banditTrajMeasure (ucbHardEnv H) pol H),
      ∀ j ∈ Finset.Icc 1 H, trajOwn H j ω = subArm260 ∨ trajOwn H j ω = optArm260 := by
  let μ := banditTrajMeasure (ucbHardEnv H) pol H
  have hstep : ∀ s ∈ Finset.range H, ∀ᵐ ω ∂μ,
      trajOwn H (s + 1) ω = subArm260 ∨ trajOwn H (s + 1) ω = optArm260 := fun s hs_mem ↦ by
    have hs : s < H := Finset.mem_range.mp hs_mem
    let f : BanditHist 260 H → ℝ := fun ω ↦
      if trajOwn H (s + 1) ω ∈ nonSupportArms260 then (1 : ℝ) else 0
    have hf_meas : Measurable f :=
      (measurable_of_finite (fun a : Fin 260 ↦
        if a ∈ nonSupportArms260 then (1 : ℝ) else 0)).comp (measurable_trajOwn H (s + 1))
    have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ by dsimp [f]; split_ifs <;> norm_num
    have hf_int : Integrable f μ := by
      refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn ω)]; dsimp [f]; split_ifs <;> norm_num
    have hfun_eq : (fun ω : BanditHist 260 H ↦ (1 : ℝ) * f ω * (1 : ℝ)) = f := by ext ω; ring
    have hprod := condExp_stepDisc_prod_ae_eq (ucbHardEnv H) pol hs
      (f_pm := fun _ _ ↦ (1 : ℝ))
      (f_own := fun _ a ↦ if a ∈ nonSupportArms260 then (1 : ℝ) else 0)
      (f_chi := fun _ _ ↦ (1 : ℝ))
      measurable_const
      ((measurable_of_finite (fun a : Fin 260 ↦
        if a ∈ nonSupportArms260 then (1 : ℝ) else 0)).comp measurable_snd)
      measurable_const (hfun_eq.symm ▸ hf_int)
    have hint0 : ∫ ω, f ω ∂μ = 0 := by
      rw [← hfun_eq, ← integral_condExp ((trajFiltration 260 H).le s)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hprod] with ω hω
      simp only [Pi.zero_apply]
      rw [hω]
      have hzero_own : (∑ a_own : Fin 260,
          ((ucbHardEnv H).ownPolicy (s + 1) a_own).toReal *
            (if a_own ∈ nonSupportArms260 then (1 : ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          by_cases ha : a ∈ nonSupportArms260
          · have h0 : ucbHardOwnPolicy (s + 1) a = 0 :=
              ucbHardOwnPolicy_eq_zero_of_mem_nonSupport (s + 1) ha
            simp [ha, h0]
          · simp [ha]
      rw [hzero_own, mul_zero, zero_mul]
    have hae0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hint0
    filter_upwards [hae0] with ω hω
    simp only [Pi.zero_apply] at hω
    have hnot : trajOwn H (s + 1) ω ∉ nonSupportArms260 := fun hm ↦ by
      have : f ω = 1 := by dsimp only [f]; split_ifs; rfl
      linarith
    rw [mem_nonSupportArms260_iff_ne] at hnot
    tauto
  have hall := (ae_ball_iff (Finset.countable_toSet _)).mpr hstep
  filter_upwards [hall] with ω hω j hj
  have hj_mem := Finset.mem_Icc.mp hj
  simpa [Nat.sub_add_cancel hj_mem.1] using hω (j - 1) (Finset.mem_range.mpr (by omega))

private def stage3CompBad (H i : ℕ) : Set (BanditHist 260 H) :=
  let δ₂ := Real.exp (-(7 / 3 : ℝ) * Real.log (H : ℝ))
  {ω | (∑ j ∈ Finset.Icc 1 i, trajTrust (ucbHardEnv H) H j ω) +
      max (3 * Real.log (1 / δ₂)) (√(3 * trustSumBound H i * Real.log (1 / δ₂))) <
        ∑ j ∈ Finset.Icc 1 i, complianceBit (trajChi H j ω) ∧
    ∑ j ∈ Finset.Icc 1 i, trajTrust (ucbHardEnv H) H j ω ≤ trustSumBound H i}

private def stage3OwnBad (H i : ℕ) : Set (BanditHist 260 H) :=
  let δ₂ := Real.exp (-(7 / 3 : ℝ) * Real.log (H : ℝ))
  {ω | max (3 * Real.log (1 / δ₂)) (√(3 * (i : ℝ) * Real.log (1 / δ₂))) <
    ∑ j ∈ Finset.Icc 1 i,
      (((ucbHardEnv H).ownPolicy j optArm260).toReal *
          (1 - trajTrust (ucbHardEnv H) H j ω) -
        (if trajOwn H j ω = optArm260 then (1 : ℝ) else 0) *
          (1 - complianceBit (trajChi H j ω)))}

private lemma stage3_trust_sum_step {H h : ℕ} (hH : 2 ^ 250 ≤ H) (hh_ge : stage2End H ≤ h)
    {ω : BanditHist 260 H}
    (hs1_20 : 20 ≤ stage1End H)
    (hS2 : ∀ m ∈ Finset.Icc (stage1End H) (stage2End H), ω ∉ stage2PmExcessEvent H m)
    (hsum_s2 : ω ∉ trustSumExcessEvent H (stage2End H))
    (ih_pm : ∀ j ∈ Finset.Icc (stage2End H + 1) h, trajPm H j ω ≠ optArm260) :
    ω ∉ trustSumExcessEvent H (h + 1) := by
  rw [mem_trustSumExcessEvent_iff, not_lt]
  have h2 : 2 ≤ H := (by omega : 2 ≤ 3).trans (three_le_of_asymp hH)
  have hs2_ge4 : 4 ≤ stage2End H := four_le_stage2End h2
  have hs1_lt_s2 : stage1End H < stage2End H := stage1End_lt_stage2End h2
  have ht_s2_succ : trajTrust (ucbHardEnv H) H (stage2End H + 1) ω ≤ 1 / 3 :=
    trajTrust_le_one_third_of_notMem_stage2PmExcessEvent hs1_20
      (by omega) le_rfl (hS2 (stage2End H) (Finset.mem_Icc.mpr ⟨hs1_lt_s2.le, le_rfl⟩))
  have hpart1 : ∑ j ∈ Finset.Icc 1 (stage2End H), trajTrust (ucbHardEnv H) H j ω ≤
      (stage2End H : ℝ) / 2 :=
    (not_lt.mp (mem_trustSumExcessEvent_iff.not.mp hsum_s2)).trans
      (trustSumBound_stage2End_le_half H)
  have ht_decay : ∀ j ∈ Finset.Icc (stage2End H + 1) (h + 1),
      trajTrust (ucbHardEnv H) H j ω ≤ ((stage2End H : ℝ) / 2) * (1 / (j : ℝ)) := fun j hj ↦ by
    have hj_mem := Finset.mem_Icc.mp hj
    have hnot_Ico : ∀ m ∈ Finset.Ico (stage2End H + 1) j,
        trajPm H m ω ∉ (ucbHardEnv H).trustSet := fun m hm ↦ by
      have hm' := Finset.mem_Ico.mp hm
      have hne := ih_pm m (Finset.mem_Icc.mpr ⟨hm'.1, by omega⟩)
      rw [ucbHardEnv_trustSet, mem_ucbHardTrustSet_iff]
      exact hne
    rw [trajTrust_def, trustLevel_eq_of_forall_notMem_Ico _ _ (by omega) hj_mem.1 hnot_Ico,
      ← trajTrust_def]
    have hmul_le : ((1 + ((stage2End H + 1 : ℕ) : ℝ)) / (1 + (j : ℝ))) *
          trajTrust (ucbHardEnv H) H (stage2End H + 1) ω ≤
        ((1 + ((stage2End H + 1 : ℕ) : ℝ)) / (1 + (j : ℝ))) * (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left ht_s2_succ (by positivity)
    refine hmul_le.trans ?_
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hs2_ge4' : (4 : ℝ) ≤ (stage2End H : ℝ) := by exact_mod_cast hs2_ge4
    rw [div_mul_div_comm, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hharm : ∑ j ∈ Finset.Icc (stage2End H + 1) (h + 1), (1 / (j : ℝ)) ≤
      Real.log (((h + 1 : ℕ) : ℝ) / (stage2End H : ℝ)) := by
    let g : ℕ → ℝ := fun m ↦ 1 / (m : ℝ)
    have hshift : ∑ m ∈ Finset.Ico (stage2End H) (h + 1), g (m + 1) =
        ∑ j ∈ Finset.Icc (stage2End H + 1) (h + 1), g j := by
      rw [Finset.sum_Ico_add' g (stage2End H) (h + 1) 1]
      have hset : Finset.Ico (stage2End H + 1) (h + 1 + 1) =
          Finset.Icc (stage2End H + 1) (h + 1) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hset]
    change ∑ j ∈ Finset.Icc (stage2End H + 1) (h + 1), g j ≤ _
    rw [← hshift]
    simpa [g, Nat.cast_add, Nat.cast_one] using
      sum_Ico_one_div_add_one_le_log_div (by omega : 1 ≤ stage2End H) (Nat.le_succ_of_le hh_ge)
  have hunion : Finset.Icc 1 (h + 1) =
      Finset.Icc 1 (stage2End H) ∪ Finset.Icc (stage2End H + 1) (h + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (stage2End H)) (Finset.Icc (stage2End H + 1) (h + 1)) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      have := (Finset.mem_Icc.mp hj1).2; have := (Finset.mem_Icc.mp hj2).1; omega
  rw [hunion, Finset.sum_union hdisj, trustSumBound_of_gt_stage2End (Nat.lt_succ_of_le hh_ge)]
  have hpart2 : ∑ j ∈ Finset.Icc (stage2End H + 1) (h + 1), trajTrust (ucbHardEnv H) H j ω ≤
      ((stage2End H : ℝ) / 2) * Real.log (((h + 1 : ℕ) : ℝ) / (stage2End H : ℝ)) := by
    calc ∑ j ∈ Finset.Icc (stage2End H + 1) (h + 1), trajTrust (ucbHardEnv H) H j ω
        ≤ ∑ j ∈ Finset.Icc (stage2End H + 1) (h + 1), ((stage2End H : ℝ) / 2) * (1 / (j : ℝ)) :=
          Finset.sum_le_sum ht_decay
      _ = ((stage2End H : ℝ) / 2) * ∑ j ∈ Finset.Icc (stage2End H + 1) (h + 1), (1 / (j : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((stage2End H : ℝ) / 2) * Real.log (((h + 1 : ℕ) : ℝ) / (stage2End H : ℝ)) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
  linarith

private lemma stage3_deterministic_induction {H : ℕ} (hH : 2 ^ 250 ≤ H)
    (score : ℕ → (s : ℕ) → (Fin s → ObsStep 260) → Fin 260 → ℝ)
    (hdom : ∀ (i : ℕ) (hi_gt : stage2End H < i) (hiH : i ≤ H) (ω : BanditHist 260 H),
      (∀ j ∈ Finset.Icc 1 (i - 1), 0 ≤ trajReward H j ω) →
      rewardDevSum (ucbHardEnv H) H 0 (i - 1) optArm260 ω ≤
        √(2 * (pullCountIco H 0 (i - 1) optArm260 ω : ℝ) * Real.log (H : ℝ)) →
      ∑ k ∈ nonSupportArms260, (pullCountIco H 0 (i - 1) k ω : ℝ) ≤
        (3 / 2 : ℝ) * trustSumBound H i →
      trustSumBound H i / 6 ≤ (pullCountIco H 0 (i - 1) optArm260 ω : ℝ) →
      ∃ k ∈ nonSupportArms260,
        score H (i - 1) (obsPrefix (prefixProj H (i - 1) (by omega) ω)) optArm260 <
          score H (i - 1) (obsPrefix (prefixProj H (i - 1) (by omega) ω)) k)
    {ω : BanditHist 260 H}
    (hrew : ∀ j ∈ Finset.Icc 1 H, 0 ≤ trajReward H j ω)
    (hown : ∀ j ∈ Finset.Icc 1 H, trajOwn H j ω = subArm260 ∨ trajOwn H j ω = optArm260)
    (hdev : ∀ n ∈ Finset.Icc 0 H, rewardDevSum (ucbHardEnv H) H 0 n optArm260 ω ≤
      √(2 * (pullCountIco H 0 n optArm260 ω : ℝ) * Real.log (H : ℝ)))
    (hargmax : ∀ (s : ℕ) (hs : s < H), trajPm H (s + 1) ω ∈
      argmaxSet Finset.univ Finset.univ_nonempty
        (score H s (obsPrefix (prefixProj H s hs.le ω))))
    (hS2 : ∀ m ∈ Finset.Icc (stage1End H) (stage2End H), ω ∉ stage2PmExcessEvent H m)
    (hK : ∀ i ∈ Finset.Icc (stage2End H + 1) H, ω ∉ stage3CompBad H i)
    (hL : ∀ i ∈ Finset.Icc (stage2End H + 1) H, ω ∉ stage3OwnBad H i) :
    ∀ j ∈ Finset.Icc 1 H, ω ∉ trustSumExcessEvent H j := by
  have h3 := three_le_of_asymp hH
  have h2 : 2 ≤ H := by omega
  set L := Real.log (H : ℝ)
  have hL150 : (150 : ℝ) ≤ L := log_ge_150_of_asymp hH
  have hs1_20 : 20 ≤ stage1End H := by
    have : (20 : ℝ) ≤ (stage1End H : ℝ) := by linarith [stage1End_ge_250_mul_log hH]
    exact_mod_cast this
  have hs2_le : stage2End H ≤ H := stage2End_le_horizon hH
  have hs2_ge4 : 4 ≤ stage2End H := four_le_stage2End h2
  have hlog_δ₂ :
      Real.log (1 / Real.exp (-(7 / 3 : ℝ) * L)) = (7 / 3 : ℝ) * L := by
    rw [one_div, Real.log_inv, Real.log_exp]; ring
  suffices hind : ∀ h, stage2End H ≤ h → h ≤ H →
      (∀ j ∈ Finset.Icc (stage2End H + 1) h, trajPm H j ω ≠ optArm260) ∧
        (∀ j ∈ Finset.Icc 1 h, ω ∉ trustSumExcessEvent H j) from (hind H hs2_le le_rfl).2
  intro h hh_ge
  induction h, hh_ge using Nat.le_induction with
  | base =>
    intro _
    refine ⟨fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega, fun j hj ↦ ?_⟩
    have hj_mem := Finset.mem_Icc.mp hj
    by_cases hj1 : j ≤ stage1End H
    · rw [trustSumExcessEvent_eq_empty_of_le_stage1End hj1]; exact Set.notMem_empty ω
    · exact notMem_trustSumExcessEvent_of_stage2 hs1_20 (not_le.mp hj1) hj_mem.2 hS2
  | succ h hh_ge ih =>
    intro hh1_le
    obtain ⟨ih_pm, ih_sum⟩ := ih (by omega)
    have hsum_s2 : ω ∉ trustSumExcessEvent H (stage2End H) :=
      ih_sum (stage2End H) (Finset.mem_Icc.mpr ⟨by omega, hh_ge⟩)
    have hsum_succ : ω ∉ trustSumExcessEvent H (h + 1) :=
      stage3_trust_sum_step hH hh_ge hs1_20 hS2 hsum_s2 ih_pm
    set i := h + 1
    have hi_mem : i ∈ Finset.Icc (stage2End H + 1) H := Finset.mem_Icc.mpr ⟨by omega, hh1_le⟩
    have hsi_sum : ∑ j ∈ Finset.Icc 1 i, trajTrust (ucbHardEnv H) H j ω ≤ trustSumBound H i :=
      not_lt.mp (mem_trustSumExcessEvent_iff.not.mp hsum_succ)
    set si := trustSumBound H i
    have hsi_511 : 511 * L ≤ si := trustSumBound_ge_511_mul_log h3 (by omega)
    have hsi_pos : 0 < si := by linarith
    have hsi_half : si ≤ (i : ℝ) / 2 := trustSumBound_le_half h2 (by omega)
    have hnonSupp : ∑ k ∈ nonSupportArms260, (pullCountIco H 0 (i - 1) k ω : ℝ) ≤
        (3 / 2 : ℝ) * si := by
      have h1 := sum_nonSupportArms260_pullCountIco_le_sum_complianceBit (i := i) ω fun j hj ↦
        hown j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
          (Finset.mem_Icc.mp hj).2.trans (by omega)⟩)
      have hnK := hK i hi_mem
      dsimp only [stage3CompBad] at hnK
      have hchi_le : ∑ j ∈ Finset.Icc 1 i, complianceBit (trajChi H j ω) ≤
          (∑ j ∈ Finset.Icc 1 i, trajTrust (ucbHardEnv H) H j ω) +
            max (3 * Real.log (1 / Real.exp (-(7 / 3 : ℝ) * Real.log (H : ℝ))))
              (√(3 * trustSumBound H i *
                Real.log (1 / Real.exp (-(7 / 3 : ℝ) * Real.log (H : ℝ))))) :=
        not_lt.mp fun hlt ↦ hnK ⟨hlt, hsi_sum⟩
      rw [hlog_δ₂] at hchi_le
      have hmax_le : max (3 * ((7 / 3 : ℝ) * L)) (√(3 * si * ((7 / 3 : ℝ) * L))) ≤
          (1 / 2 : ℝ) * si := by
        refine max_le (by linarith) ?_
        have hsq : 3 * si * ((7 / 3 : ℝ) * L) ≤ ((1 / 2 : ℝ) * si) ^ 2 := by nlinarith
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      linarith
    have hoptPull : si / 6 ≤ (pullCountIco H 0 (i - 1) optArm260 ω : ℝ) := by
      have h1 := pullCountIco_optArm260_ge_sum_noncompliance_sub_one (i := i) (by omega) ω
      have hnL := hL i hi_mem
      dsimp only [stage3OwnBad] at hnL
      rw [Set.mem_ofPred_eq, not_lt, hlog_δ₂] at hnL
      have hown_sum :
          (∑ j ∈ Finset.Icc 1 i,
            (((ucbHardEnv H).ownPolicy j optArm260).toReal *
                (1 - trajTrust (ucbHardEnv H) H j ω) -
              (if trajOwn H j ω = optArm260 then (1 : ℝ) else 0) *
                (1 - complianceBit (trajChi H j ω)))) =
          ((1 / 2 : ℝ) * ((i : ℝ) - ∑ j ∈ Finset.Icc 1 i, trajTrust (ucbHardEnv H) H j ω)) -
            ∑ j ∈ Finset.Icc 1 i,
              (if trajOwn H j ω = optArm260 then (1 : ℝ) else 0) *
                (1 - complianceBit (trajChi H j ω)) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        have hp : ∀ j, ((ucbHardEnv H).ownPolicy j optArm260).toReal = 1 / 2 := fun j ↦ by
          rw [ucbHardEnv_ownPolicy]; exact toReal_ucbHardOwnPolicy_optArm260 j
        simp_rw [hp, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      rw [hown_sum] at hnL
      have hmax_le : max (3 * ((7 / 3 : ℝ) * L)) (√(3 * (i : ℝ) * ((7 / 3 : ℝ) * L))) ≤
          (1 / 12 : ℝ) * (i : ℝ) := by
        refine max_le (by linarith) ?_
        have hi_pos : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hsq : 3 * (i : ℝ) * ((7 / 3 : ℝ) * L) ≤ ((1 / 12 : ℝ) * (i : ℝ)) ^ 2 := by
          nlinarith
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      linarith
    obtain ⟨k, _, hk_gt⟩ := hdom i (by omega) hh1_le ω
      (fun j hj ↦ hrew j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (by omega)⟩))
      (hdev (i - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩))
      hnonSupp hoptPull
    have hnot_max : optArm260 ∉ argmaxSet Finset.univ Finset.univ_nonempty
        (score H h (obsPrefix (prefixProj H h (by omega) ω))) :=
      notMem_argmaxSet_of_lt Finset.univ_nonempty (Finset.mem_univ k) (by simpa [i] using hk_gt)
    have hpm_ne : trajPm H (h + 1) ω ≠ optArm260 := fun heq ↦
      hnot_max (heq ▸ hargmax h (Nat.lt_of_succ_le hh1_le))
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).2 with rfl | hlt
      · exact hpm_ne
      · exact ih_pm j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.lt_succ_iff.mp hlt⟩)
    · rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).2 with rfl | hlt
      · exact hsum_succ
      · exact ih_sum j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.lt_succ_iff.mp hlt⟩)

private lemma prob_stage3_aux_bad_le {H : ℕ} (hH : 2 ^ 250 ≤ H) (pol : AdmissiblePolicy 260) :
    let μ := banditTrajMeasure (ucbHardEnv H) pol H
    let L := Real.log (H : ℝ)
    μ.real (⋃ i ∈ Finset.Icc (stage2End H + 1) H, (stage3CompBad H i ∪ stage3OwnBad H i)) +
      μ.real {ω | ∃ n ∈ Finset.Icc 0 H,
        √(2 * (pullCountIco H 0 n optArm260 ω : ℝ) * L) <
          rewardDevSum (ucbHardEnv H) H 0 n optArm260 ω} ≤
      2 * Real.exp (-(4 / 3 : ℝ) * Real.log (H : ℝ)) +
        Real.exp (-3 * Real.log (H : ℝ)) := by
  let μ := banditTrajMeasure (ucbHardEnv H) pol H
  have h3 := three_le_of_asymp hH
  have h2 : 2 ≤ H := by omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  set L := Real.log (H : ℝ)
  have hL : (150 : ℝ) ≤ L := log_ge_150_of_asymp hH
  let δ₂ : ℝ := Real.exp (-(7 / 3 : ℝ) * L)
  have hδ₂ : δ₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hcard : ((Finset.Icc (stage2End H + 1) H).card : ℝ) ≤ (H : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : H + 1 - (stage2End H + 1) ≤ H)
  have hKL_prob :
      μ.real (⋃ i ∈ Finset.Icc (stage2End H + 1) H, (stage3CompBad H i ∪ stage3OwnBad H i)) ≤
        2 * Real.exp (-(4 / 3 : ℝ) * L) := by
    calc μ.real (⋃ i ∈ Finset.Icc (stage2End H + 1) H, (stage3CompBad H i ∪ stage3OwnBad H i))
        ≤ ∑ i ∈ Finset.Icc (stage2End H + 1) H, μ.real (stage3CompBad H i ∪ stage3OwnBad H i) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ Finset.Icc (stage2End H + 1) H, (2 * δ₂) := Finset.sum_le_sum fun i hi ↦ by
          have hi_mem := Finset.mem_Icc.mp hi
          have hsi_pos : 0 < trustSumBound H i := by
            linarith [trustSumBound_ge_511_mul_log h3 (by omega : stage2End H ≤ i)]
          calc μ.real (stage3CompBad H i ∪ stage3OwnBad H i)
              ≤ μ.real (stage3CompBad H i) + μ.real (stage3OwnBad H i) := measureReal_union_le _ _
            _ ≤ δ₂ + δ₂ := add_le_add
                (prob_sum_complianceBit_sub_trust_gt_and_sum_trust_le (ucbHardEnv H) pol
                  (by omega) hi_mem.2 hsi_pos hδ₂)
                (prob_sum_ownPolicy_one_sub_trust_sub_noncompliance_gt (ucbHardEnv H) pol
                  (by omega) hi_mem.2 optArm260 hδ₂)
            _ = 2 * δ₂ := by ring
      _ = ((Finset.Icc (stage2End H + 1) H).card : ℝ) * (2 * δ₂) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (2 * δ₂) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * Real.exp (-(4 / 3 : ℝ) * L) := by
          dsimp [δ₂]
          conv_lhs => rw [← Real.exp_log hH_pos]
          rw [show Real.exp L * (2 * Real.exp (-(7 / 3 : ℝ) * L)) =
            2 * (Real.exp L * Real.exp (-(7 / 3 : ℝ) * L)) by ring, ← Real.exp_add]
          congr 2; ring
  have hrd_prob :
      μ.real {ω | ∃ n ∈ Finset.Icc 0 H,
        √(2 * (pullCountIco H 0 n optArm260 ω : ℝ) * L) <
          rewardDevSum (ucbHardEnv H) H 0 n optArm260 ω} ≤ Real.exp (-3 * L) := by
    refine (prob_exists_rewardDevSum_gt_two_mul_log_le (ucbHardEnv H) pol h2 optArm260).trans_eq ?_
    rw [one_div, ← Real.exp_log hH_pos, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; dsimp [L]; ring
  exact add_le_add hKL_prob hrd_prob

private lemma prob_biUnion_trustSumExcessEvent_of_policy {H : ℕ} (hH : 2 ^ 250 ≤ H)
    (pol : AdmissiblePolicy 260)
    (score : ℕ → (s : ℕ) → (Fin s → ObsStep 260) → Fin 260 → ℝ)
    (hae_arg : ∀ᵐ ω ∂(banditTrajMeasure (ucbHardEnv H) pol H),
      ∀ (s : ℕ) (hs : s < H), trajPm H (s + 1) ω ∈
        argmaxSet Finset.univ Finset.univ_nonempty
          (score H s (obsPrefix (prefixProj H s hs.le ω))))
    (hdom : ∀ (i : ℕ) (hi_gt : stage2End H < i) (hiH : i ≤ H) (ω : BanditHist 260 H),
      (∀ j ∈ Finset.Icc 1 (i - 1), 0 ≤ trajReward H j ω) →
      rewardDevSum (ucbHardEnv H) H 0 (i - 1) optArm260 ω ≤
        √(2 * (pullCountIco H 0 (i - 1) optArm260 ω : ℝ) * Real.log (H : ℝ)) →
      ∑ k ∈ nonSupportArms260, (pullCountIco H 0 (i - 1) k ω : ℝ) ≤
        (3 / 2 : ℝ) * trustSumBound H i →
      trustSumBound H i / 6 ≤ (pullCountIco H 0 (i - 1) optArm260 ω : ℝ) →
      ∃ k ∈ nonSupportArms260,
        score H (i - 1) (obsPrefix (prefixProj H (i - 1) (by omega) ω)) optArm260 <
          score H (i - 1) (obsPrefix (prefixProj H (i - 1) (by omega) ω)) k) :
    (banditTrajMeasure (ucbHardEnv H) pol H).real
        (⋃ j ∈ Finset.Icc 1 H, trustSumExcessEvent H j) ≤
      (banditTrajMeasure (ucbHardEnv H) pol H).real
          (⋃ i ∈ Finset.Icc (stage1End H) (stage2End H), stage2PmExcessEvent H i) +
        2 * Real.exp (-(4 / 3 : ℝ) * Real.log (H : ℝ)) +
        Real.exp (-3 * Real.log (H : ℝ)) := by
  let μ := banditTrajMeasure (ucbHardEnv H) pol H
  set L := Real.log (H : ℝ)
  let E_S2 := ⋃ i ∈ Finset.Icc (stage1End H) (stage2End H), stage2PmExcessEvent H i
  let E_S3 := ⋃ i ∈ Finset.Icc (stage2End H + 1) H, (stage3CompBad H i ∪ stage3OwnBad H i)
  let R_dev : Set (BanditHist 260 H) :=
    {ω | ∃ n ∈ Finset.Icc 0 H,
      √(2 * (pullCountIco H 0 n optArm260 ω : ℝ) * L) <
        rewardDevSum (ucbHardEnv H) H 0 n optArm260 ω}
  let N_rew : Set (BanditHist 260 H) := {ω | ¬ ∀ j ∈ Finset.Icc 1 H, 0 ≤ trajReward H j ω}
  let N_own : Set (BanditHist 260 H) :=
    {ω | ¬ ∀ j ∈ Finset.Icc 1 H, trajOwn H j ω = subArm260 ∨ trajOwn H j ω = optArm260}
  let N_arg : Set (BanditHist 260 H) :=
    {ω | ¬ ∀ (s : ℕ) (hs : s < H), trajPm H (s + 1) ω ∈
      argmaxSet Finset.univ Finset.univ_nonempty
        (score H s (obsPrefix (prefixProj H s hs.le ω)))}
  have hsub :
      (⋃ j ∈ Finset.Icc 1 H, trustSumExcessEvent H j) ⊆
        E_S2 ∪ E_S3 ∪ R_dev ∪ N_rew ∪ N_own ∪ N_arg := by
    intro ω hω
    by_cases h1 : ω ∈ E_S2
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    by_cases h2 : ω ∈ E_S3
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    by_cases h3 : ω ∈ R_dev
    · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
    by_cases h4 : ω ∈ N_rew
    · exact Or.inl (Or.inl (Or.inr h4))
    by_cases h5 : ω ∈ N_own
    · exact Or.inl (Or.inr h5)
    by_cases h6 : ω ∈ N_arg
    · exact Or.inr h6
    exfalso
    rcases Set.mem_iUnion₂.mp hω with ⟨j, hj, hj_ex⟩
    exact stage3_deterministic_induction hH score hdom (not_not.mp h4) (not_not.mp h5)
      (fun n hn ↦ not_lt.mp fun hgt ↦ h3 ⟨n, hn, hgt⟩) (not_not.mp h6)
      (fun m hm hm_ex ↦ h1 (Set.mem_iUnion₂.mpr ⟨m, hm, hm_ex⟩))
      (fun i hi hi_k ↦ h2 (Set.mem_iUnion₂.mpr ⟨i, hi, Or.inl hi_k⟩))
      (fun i hi hi_l ↦ h2 (Set.mem_iUnion₂.mpr ⟨i, hi, Or.inr hi_l⟩)) j hj hj_ex
  have hn_rew : μ.real N_rew = 0 :=
    measureReal_compl_zero_of_ae (ae_forall_trajReward_nonneg (ucbHardEnv H) pol H)
  have hn_own : μ.real N_own = 0 :=
    measureReal_compl_zero_of_ae (ae_forall_trajOwn_ucbHardEnv pol H)
  have hn_arg : μ.real N_arg = 0 := measureReal_compl_zero_of_ae hae_arg
  have hs3 := prob_stage3_aux_bad_le hH pol
  calc μ.real (⋃ j ∈ Finset.Icc 1 H, trustSumExcessEvent H j)
      ≤ μ.real (E_S2 ∪ E_S3 ∪ R_dev ∪ N_rew ∪ N_own ∪ N_arg) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real E_S2 + (μ.real E_S3 + μ.real R_dev) +
          μ.real N_rew + μ.real N_own + μ.real N_arg := by
        linarith [measureReal_union_le (μ := μ) (E_S2 ∪ E_S3 ∪ R_dev ∪ N_rew ∪ N_own) N_arg,
          measureReal_union_le (μ := μ) (E_S2 ∪ E_S3 ∪ R_dev ∪ N_rew) N_own,
          measureReal_union_le (μ := μ) (E_S2 ∪ E_S3 ∪ R_dev) N_rew,
          measureReal_union_le (μ := μ) (E_S2 ∪ E_S3) R_dev,
          measureReal_union_le (μ := μ) E_S2 E_S3]
    _ ≤ μ.real E_S2 + (2 * Real.exp (-(4 / 3 : ℝ) * L) + Real.exp (-3 * L)) + 0 + 0 + 0 :=
        add_le_add (add_le_add (add_le_add (add_le_add le_rfl hs3) hn_rew.le) hn_own.le) hn_arg.le
    _ = μ.real E_S2 + 2 * Real.exp (-(4 / 3 : ℝ) * L) + Real.exp (-3 * L) := by ring

/-- Full-horizon high-probability cumulative trust bound for `trustBlindUCBClippedPolicy 260 H` on
`ucbHardEnv H`: for all `2 ^ 250 ≤ H`, the union of `trustSumExcessEvent H j` over `1 ≤ j ≤ H` has
probability at most `4 * H ^ (-1 / 3)`. -/
theorem prob_biUnion_trustSumExcessEvent_clipped_le {H : ℕ} (hH : 2 ^ 250 ≤ H) :
    (banditTrajMeasure (ucbHardEnv H) (trustBlindUCBClippedPolicy 260 H) H).real
        (⋃ j ∈ Finset.Icc 1 H, trustSumExcessEvent H j) ≤
      4 * (H : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have h3 := three_le_of_asymp hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  set L := Real.log (H : ℝ)
  have hL : (150 : ℝ) ≤ L := log_ge_150_of_asymp hH
  have hmain := prob_biUnion_trustSumExcessEvent_of_policy hH (trustBlindUCBClippedPolicy 260 H)
    trustBlindUCBClippedScore
    (ae_forall_trajPm_mem_argmaxSet_trustBlindUCBClipped (ucbHardEnv H) H)
    fun i hi_gt hiH ω hrew hdev hnon hopt ↦ by
      obtain ⟨k, hk, _, hk_clip⟩ := exists_nonSupportArm_strict_gt_optArm260_stage3 h3 hi_gt hiH
        hrew hdev hnon hopt
      exact ⟨k, hk, hk_clip⟩
  have hs2 := prob_biUnion_stage2PmExcessEvent_clipped_le hH
  rw [Real.rpow_def_of_pos hH_pos, show L * -(1 / 3 : ℝ) = -(1 / 3 : ℝ) * L by ring] at hs2 ⊢
  have he1 : Real.exp (-(4 / 3 : ℝ) * L) ≤ Real.exp (-(1 / 3 : ℝ) * L) :=
    Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (-3 * L) ≤ Real.exp (-(1 / 3 : ℝ) * L) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Full-horizon high-probability cumulative trust bound for `trustBlindUCBPolicy 260 H` on
`ucbHardEnv H`: for all `2 ^ 250 ≤ H`, the union of `trustSumExcessEvent H j` over `1 ≤ j ≤ H` has
probability at most `5 * H ^ (-1 / 20)`. -/
theorem prob_biUnion_trustSumExcessEvent_unclipped_le {H : ℕ} (hH : 2 ^ 250 ≤ H) :
    (banditTrajMeasure (ucbHardEnv H) (trustBlindUCBPolicy 260 H) H).real
        (⋃ j ∈ Finset.Icc 1 H, trustSumExcessEvent H j) ≤
      5 * (H : ℝ) ^ (-(1 / 20 : ℝ)) := by
  have h3 := three_le_of_asymp hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  set L := Real.log (H : ℝ)
  have hL : (150 : ℝ) ≤ L := log_ge_150_of_asymp hH
  have hmain := prob_biUnion_trustSumExcessEvent_of_policy hH (trustBlindUCBPolicy 260 H)
    trustBlindUCBScore
    (ae_forall_trajPm_mem_argmaxSet_trustBlindUCB (ucbHardEnv H) H)
    fun i hi_gt hiH ω hrew hdev hnon hopt ↦ by
      obtain ⟨k, hk, hk_unclip, _⟩ := exists_nonSupportArm_strict_gt_optArm260_stage3 h3 hi_gt hiH
        hrew hdev hnon hopt
      exact ⟨k, hk, hk_unclip⟩
  have hs2 := prob_biUnion_stage2PmExcessEvent_unclipped_le hH
  rw [Real.rpow_def_of_pos hH_pos, show L * -(1 / 20 : ℝ) = -(1 / 20 : ℝ) * L by ring] at hs2 ⊢
  have he1 : Real.exp (-(4 / 3 : ℝ) * L) ≤ Real.exp (-(1 / 20 : ℝ) * L) :=
    Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (-3 * L) ≤ Real.exp (-(1 / 20 : ℝ) * L) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

end Stage3

/-! ### Expected cumulative trust and expected regret lower bounds -/

section RegretLowerBounds

/-- For any admissible policy `pol` and horizon `H`, the expected cumulative trust on
`ucbHardEnv H` is at most `trustSumBound H H + H * ℙ(trustSumExcessEvent H H)`. -/
theorem integral_sum_trajTrust_le_of_prob_excess (pol : AdmissiblePolicy 260) (H : ℕ) :
    ∫ ω, (∑ h ∈ Finset.Icc 1 H, trajTrust (ucbHardEnv H) H h ω)
        ∂(banditTrajMeasure (ucbHardEnv H) pol H) ≤
      trustSumBound H H +
        (H : ℝ) * (banditTrajMeasure (ucbHardEnv H) pol H).real (trustSumExcessEvent H H) := by
  let μ := banditTrajMeasure (ucbHardEnv H) pol H
  let S : BanditHist 260 H → ℝ := fun ω ↦ ∑ h ∈ Finset.Icc 1 H, trajTrust (ucbHardEnv H) H h ω
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun h _ ↦ measurable_trajTrust (ucbHardEnv H) H h
  have hA_meas : MeasurableSet (trustSumExcessEvent H H) := by
    rw [trustSumExcessEvent_def]
    exact measurableSet_lt measurable_const hS_meas
  have hS_int : Integrable S μ := by
    refine Integrable.of_bound hS_meas.aestronglyMeasurable H (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ S ω := Finset.sum_nonneg fun h _ ↦ by
      rw [trajTrust_def]; exact trustLevel_nonneg _ _ h
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact sum_trajTrust_le_nat H H ω
  have hind_int : Integrable (fun ω ↦ (trustSumExcessEvent H H).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  have hpt : ∀ ω,
      S ω ≤ trustSumBound H H +
        (H : ℝ) * (trustSumExcessEvent H H).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ trustSumExcessEvent H H
    · rw [Set.indicator_of_mem hω, mul_one]
      linarith [sum_trajTrust_le_nat H H ω, trustSumBound_nonneg H H]
    · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
      exact not_lt.mp (mem_trustSumExcessEvent_iff.not.mp hω)
  calc ∫ ω, S ω ∂μ
      ≤ ∫ ω, (trustSumBound H H +
          (H : ℝ) * (trustSumExcessEvent H H).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ :=
        integral_mono hS_int ((integrable_const _).add (hind_int.const_mul (H : ℝ))) hpt
    _ = trustSumBound H H +
          (H : ℝ) * ∫ ω, (trustSumExcessEvent H H).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
        rw [integral_add (integrable_const _) (hind_int.const_mul (H : ℝ)), integral_const,
          probReal_univ, one_smul, integral_const_mul]
    _ = trustSumBound H H + (H : ℝ) * μ.real (trustSumExcessEvent H H) := by
        rw [show (fun _ : BanditHist 260 H ↦ (1 : ℝ)) = 1 from rfl,
          integral_indicator_one hA_meas]

private lemma integrable_ownRegret {H : ℕ} (M : TrustAwareMAB 260) (μ : Measure (BanditHist 260 H))
    [IsProbabilityMeasure μ] :
    Integrable (fun ω : BanditHist 260 H ↦ ownRegret M (fun h ↦ trajPm H h ω) H) μ := by
  have hm : Measurable (fun ω : BanditHist 260 H ↦ ownRegret M (fun h ↦ trajPm H h ω) H) := by
    simp_rw [ownRegret_def]
    refine Finset.measurable_sum _ fun h _ ↦ ?_
    have ht : Measurable (fun ω : BanditHist 260 H ↦
        trustLevel M.trustSet (fun j ↦ trajPm H j ω) h) := by
      convert measurable_trajTrust M.bernoulliEnv H h using 1
      ext ω
      rw [trajTrust_def, TrustAwareMAB.bernoulliEnv_toTrustAwareMAB]
    exact (measurable_const.sub ht).mul_const _
  refine Integrable.of_bound hm.aestronglyMeasurable H (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ownRegret_nonneg M _ H)]
  exact (ownRegret_le_condExpectedRegret M _ H).trans (condExpectedRegret_mem_Icc M _ H).2

private lemma integrable_condExpectedRegret {H : ℕ} (M : TrustAwareMAB 260)
    (μ : Measure (BanditHist 260 H)) [IsProbabilityMeasure μ] :
    Integrable (fun ω : BanditHist 260 H ↦ condExpectedRegret M (fun h ↦ trajPm H h ω) H) μ := by
  have hm : Measurable (fun ω : BanditHist 260 H ↦
      condExpectedRegret M (fun h ↦ trajPm H h ω) H) := by
    simp_rw [condExpectedRegret_def]
    refine Finset.measurable_sum _ fun h _ ↦ ?_
    have ht : Measurable (fun ω : BanditHist 260 H ↦
        trustLevel M.trustSet (fun j ↦ trajPm H j ω) h) := by
      convert measurable_trajTrust M.bernoulliEnv H h using 1
      ext ω
      rw [trajTrust_def, TrustAwareMAB.bernoulliEnv_toTrustAwareMAB]
    exact (ht.mul ((measurable_of_finite M.suboptGap).comp (measurable_trajPm H h))).add
      ((measurable_const.sub ht).mul_const _)
  refine Integrable.of_bound hm.aestronglyMeasurable H (ae_of_all _ fun ω ↦ ?_)
  have hc := condExpectedRegret_mem_Icc M (fun h ↦ trajPm H h ω) H
  rw [Real.norm_eq_abs, abs_of_nonneg hc.1]
  exact hc.2

/-- Single-step expected regret lower bound valid for every admissible policy `pol` and every
positive horizon `1 ≤ H` on `ucbHardEnv H`, obtained from round `h = 1` where `t_1 = 1 / 2` and
`ownGap = 1 / (12 * √(log H + 1))`. -/
theorem one_step_le_expectedRegret_ucbHardEnv (pol : AdmissiblePolicy 260) {H : ℕ}
    (hH : 1 ≤ H) :
    1 / (24 * √(Real.log (H : ℝ) + 1)) ≤ expectedRegret (ucbHardEnv H) pol H := by
  let μ := banditTrajMeasure (ucbHardEnv H) pol H
  rw [expectedRegret_eq_integral_condExpectedRegret, ucbHardEnv_toTrustAwareMAB]
  have hpt : ∀ ω : BanditHist 260 H,
      1 / (24 * √(Real.log (H : ℝ) + 1)) ≤
        condExpectedRegret (ucbHardMAB H) (fun h ↦ trajPm H h ω) H := fun ω ↦ by
    refine le_trans ?_ (ownRegret_le_condExpectedRegret (ucbHardMAB H) _ H)
    rw [ownRegret_def]
    have h1 : (1 - trustLevel (ucbHardMAB H).trustSet (fun h ↦ trajPm H h ω) 1) *
          (ucbHardMAB H).ownGap 1 ≤
        ∑ h ∈ Finset.Icc 1 H,
          (1 - trustLevel (ucbHardMAB H).trustSet (fun j ↦ trajPm H j ω) h) *
            (ucbHardMAB H).ownGap h :=
      Finset.single_le_sum (fun h _ ↦ mul_nonneg (one_sub_trustLevel_nonneg _ _ h)
        ((ucbHardMAB H).ownGap_nonneg h)) (Finset.mem_Icc.mpr ⟨le_rfl, hH⟩)
    rw [trustLevel_one, ucbHardMAB_ownGap] at h1
    refine le_trans ?_ h1
    ring_nf; exact le_rfl
  calc 1 / (24 * √(Real.log (H : ℝ) + 1))
      = ∫ _ω, (1 / (24 * √(Real.log (H : ℝ) + 1))) ∂μ := by
        rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ ω, condExpectedRegret (ucbHardMAB H) (fun h ↦ trajPm H h ω) H ∂μ :=
        integral_mono (integrable_const _) (integrable_condExpectedRegret (ucbHardMAB H) μ) hpt

private lemma asymp_expectedRegret_lower_of_prob_excess (pol : AdmissiblePolicy 260) {H : ℕ}
    (hH : 2 ^ 250 ≤ H)
    (hprob : (banditTrajMeasure (ucbHardEnv H) pol H).real (trustSumExcessEvent H H) ≤ 1 / 12) :
    (1 / (15 * √2)) * (H : ℝ) / √(Real.log (H : ℝ)) ≤
      expectedRegret (ucbHardEnv H) pol H := by
  let μ := banditTrajMeasure (ucbHardEnv H) pol H
  set L := Real.log (H : ℝ)
  have hL : (150 : ℝ) ≤ L := log_ge_150_of_asymp hH
  have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hS_int : Integrable (fun ω ↦ ∑ h ∈ Finset.Icc 1 H, trajTrust (ucbHardEnv H) H h ω) μ := by
    refine Integrable.of_bound
      (Finset.measurable_sum _ fun h _ ↦
        measurable_trajTrust (ucbHardEnv H) H h).aestronglyMeasurable H (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ ∑ h ∈ Finset.Icc 1 H, trajTrust (ucbHardEnv H) H h ω :=
      Finset.sum_nonneg fun h _ ↦ by rw [trajTrust_def]; exact trustLevel_nonneg _ _ h
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact sum_trajTrust_le_nat H H ω
  have hE_trust :
      ∫ ω, (∑ h ∈ Finset.Icc 1 H, trajTrust (ucbHardEnv H) H h ω) ∂μ ≤ (1 / 5 : ℝ) * (H : ℝ) := by
    have h1 := integral_sum_trajTrust_le_of_prob_excess pol H
    have h2 := trustSumBound_top_le_twelfth_horizon hH
    have h3 : (H : ℝ) * μ.real (trustSumExcessEvent H H) ≤ (1 / 12 : ℝ) * (H : ℝ) := by
      nlinarith
    linarith
  rw [expectedRegret_eq_integral_condExpectedRegret, ucbHardEnv_toTrustAwareMAB]
  have hown_le : ∫ ω, ownRegret (ucbHardMAB H) (fun h ↦ trajPm H h ω) H ∂μ ≤
      ∫ ω, condExpectedRegret (ucbHardMAB H) (fun h ↦ trajPm H h ω) H ∂μ :=
    integral_mono (integrable_ownRegret (ucbHardMAB H) μ)
      (integrable_condExpectedRegret (ucbHardMAB H) μ)
      fun ω ↦ ownRegret_le_condExpectedRegret (ucbHardMAB H) _ H
  let Δ := 1 / (12 * √(L + 1))
  have hown_eq : ∫ ω, ownRegret (ucbHardMAB H) (fun h ↦ trajPm H h ω) H ∂μ =
      Δ * ((H : ℝ) - ∫ ω, (∑ h ∈ Finset.Icc 1 H, trajTrust (ucbHardEnv H) H h ω) ∂μ) := by
    have hpt : ∀ ω : BanditHist 260 H,
        ownRegret (ucbHardMAB H) (fun h ↦ trajPm H h ω) H =
          Δ * ((H : ℝ) - ∑ h ∈ Finset.Icc 1 H, trajTrust (ucbHardEnv H) H h ω) := fun ω ↦ by
      rw [ownRegret_eq_const_mul_sub_sum_trustLevel (ucbHardMAB H) _ H
        fun h _ ↦ ucbHardMAB_ownGap H h]
      simp_rw [trajTrust_def, ucbHardEnv_trustSet, ucbHardMAB_trustSet]
      rfl
    simp_rw [hpt, integral_const_mul]
    rw [integral_sub (integrable_const _) hS_int, integral_const, probReal_univ, one_smul]
  have hrt_le : √(L + 1) ≤ √2 * √L := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrt_pos : 0 < √L := Real.sqrt_pos.mpr (by linarith)
  have hrt1_pos : 0 < √(L + 1) := Real.sqrt_pos.mpr (by linarith)
  have hΔ_ge : 1 / (12 * (√2 * √L)) ≤ Δ :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hrt_le (by norm_num))
  calc (1 / (15 * √2)) * (H : ℝ) / √L
      = (1 / (12 * (√2 * √L))) * ((4 / 5 : ℝ) * (H : ℝ)) := by
        field_simp [hrt_pos.ne']; ring
    _ ≤ Δ * ((4 / 5 : ℝ) * (H : ℝ)) := mul_le_mul_of_nonneg_right hΔ_ge (by positivity)
    _ ≤ Δ * ((H : ℝ) - ∫ ω, (∑ h ∈ Finset.Icc 1 H, trajTrust (ucbHardEnv H) H h ω) ∂μ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by dsimp [Δ]; positivity)
    _ = ∫ ω, ownRegret (ucbHardMAB H) (fun h ↦ trajPm H h ω) H ∂μ := hown_eq.symm
    _ ≤ ∫ ω, condExpectedRegret (ucbHardMAB H) (fun h ↦ trajPm H h ω) H ∂μ := hown_le

/-- Asymptotic expected regret lower bound for `trustBlindUCBClippedPolicy 260 H` on `ucbHardEnv H`:
for all `2 ^ 250 ≤ H`, expected regret is at least `(1 / (15 * √2)) * H / √(log H)`. -/
theorem trustBlindUCBClipped_expectedRegret_asymp_lower_bound {H : ℕ} (hH : 2 ^ 250 ≤ H) :
    (1 / (15 * √2)) * (H : ℝ) / √(Real.log (H : ℝ)) ≤
      expectedRegret (ucbHardEnv H) (trustBlindUCBClippedPolicy 260 H) H := by
  let μ := banditTrajMeasure (ucbHardEnv H) (trustBlindUCBClippedPolicy 260 H) H
  have h3 := three_le_of_asymp hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  set L := Real.log (H : ℝ)
  have hL : (150 : ℝ) ≤ L := log_ge_150_of_asymp hH
  have hsub : trustSumExcessEvent H H ⊆ ⋃ j ∈ Finset.Icc 1 H, trustSumExcessEvent H j :=
    fun ω hω ↦ Set.mem_iUnion₂.mpr ⟨H, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hω⟩
  have hp1 := (measureReal_mono hsub (measure_ne_top μ _)).trans
    (prob_biUnion_trustSumExcessEvent_clipped_le hH)
  rw [Real.rpow_def_of_pos hH_pos, show L * -(1 / 3 : ℝ) = -(1 / 3 : ℝ) * L by ring] at hp1
  have hexp50 : (51 : ℝ) ≤ Real.exp ((1 / 3 : ℝ) * L) := by
    linarith [Real.add_one_le_exp ((1 / 3 : ℝ) * L)]
  have hp2 : 4 * Real.exp (-(1 / 3 : ℝ) * L) ≤ 1 / 12 := by
    have hm := mul_le_mul_of_nonneg_right hexp50 (Real.exp_pos (-(1 / 3 : ℝ) * L)).le
    rw [← Real.exp_add, show (1 / 3 : ℝ) * L + -(1 / 3 : ℝ) * L = 0 by ring, Real.exp_zero] at hm
    linarith [Real.exp_pos (-(1 / 3 : ℝ) * L)]
  exact asymp_expectedRegret_lower_of_prob_excess _ hH (hp1.trans hp2)

/-- Asymptotic expected regret lower bound for `trustBlindUCBPolicy 260 H` on `ucbHardEnv H`:
for all `2 ^ 250 ≤ H`, expected regret is at least `(1 / (15 * √2)) * H / √(log H)`. -/
theorem trustBlindUCB_expectedRegret_asymp_lower_bound {H : ℕ} (hH : 2 ^ 250 ≤ H) :
    (1 / (15 * √2)) * (H : ℝ) / √(Real.log (H : ℝ)) ≤
      expectedRegret (ucbHardEnv H) (trustBlindUCBPolicy 260 H) H := by
  let μ := banditTrajMeasure (ucbHardEnv H) (trustBlindUCBPolicy 260 H) H
  have h3 := three_le_of_asymp hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  set L := Real.log (H : ℝ)
  have hL : (150 : ℝ) ≤ L := log_ge_150_of_asymp hH
  have hsub : trustSumExcessEvent H H ⊆ ⋃ j ∈ Finset.Icc 1 H, trustSumExcessEvent H j :=
    fun ω hω ↦ Set.mem_iUnion₂.mpr ⟨H, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hω⟩
  have hp1 := (measureReal_mono hsub (measure_ne_top μ _)).trans
    (prob_biUnion_trustSumExcessEvent_unclipped_le hH)
  rw [Real.rpow_def_of_pos hH_pos, show L * -(1 / 20 : ℝ) = -(1 / 20 : ℝ) * L by ring] at hp1
  have hexp : (60 : ℝ) ≤ Real.exp ((1 / 20 : ℝ) * L) := by
    have h4 := one_add_pow_le_exp_mul (y := L / 80) (by positivity) 4
    have hm : ((4 : ℕ) : ℝ) * (L / 80) = (1 / 20 : ℝ) * L := by push_cast; ring
    rw [hm] at h4
    have hb : (23 / 8 : ℝ) ≤ 1 + L / 80 := by linarith
    have hp4 : (23 / 8 : ℝ) ^ 4 ≤ (1 + L / 80) ^ 4 := pow_le_pow_left₀ (by positivity) hb 4
    exact (by norm_num : (60 : ℝ) ≤ (23 / 8) ^ 4).trans (hp4.trans h4)
  have hp2 : 5 * Real.exp (-(1 / 20 : ℝ) * L) ≤ 1 / 12 := by
    have hm := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(1 / 20 : ℝ) * L)).le
    rw [← Real.exp_add, show (1 / 20 : ℝ) * L + -(1 / 20 : ℝ) * L = 0 by ring, Real.exp_zero] at hm
    linarith [Real.exp_pos (-(1 / 20 : ℝ) * L)]
  exact asymp_expectedRegret_lower_of_prob_excess _ hH (hp1.trans hp2)

/-- Explicit universal positive constant independent of `H` in the expected regret lower bound for
trust-blind UCB across all horizons `2 ≤ H`. -/
def trustBlindUCBLowerBoundConst : ℝ :=
  1 / (24 * √3 * (((2 : ℝ) ^ 10) ^ 5) ^ 5)

/-- Definitional unfolding of `trustBlindUCBLowerBoundConst`. -/
theorem trustBlindUCBLowerBoundConst_def :
    trustBlindUCBLowerBoundConst = 1 / (24 * √3 * (((2 : ℝ) ^ 10) ^ 5) ^ 5) := by rfl

/-- Closed-form identity `trustBlindUCBLowerBoundConst = 1 / (24 * √3 * 2 ^ 250)`. -/
theorem trustBlindUCBLowerBoundConst_eq :
    trustBlindUCBLowerBoundConst = 1 / (24 * √3 * (2 : ℝ) ^ 250) := by
  rw [trustBlindUCBLowerBoundConst_def]; norm_num

/-- `trustBlindUCBLowerBoundConst` is strictly positive. -/
theorem trustBlindUCBLowerBoundConst_pos : 0 < trustBlindUCBLowerBoundConst := by
  rw [trustBlindUCBLowerBoundConst_def]; positivity

private lemma small_horizon_expectedRegret_lower_bound (pol : AdmissiblePolicy 260) {H : ℕ}
    (hH2 : 2 ≤ H) (hH_lt : H < 2 ^ 250) :
    trustBlindUCBLowerBoundConst * (H : ℝ) / √(Real.log (H : ℝ)) ≤
      expectedRegret (ucbHardEnv H) pol H := by
  have h1 := one_step_le_expectedRegret_ucbHardEnv pol (Nat.one_le_of_lt hH2)
  set L := Real.log (H : ℝ)
  have hL : (1 / 2 : ℝ) ≤ L := half_le_log_of_two_le hH2
  have hrt_pos : 0 < √L := Real.sqrt_pos.mpr (by linarith)
  have hrt_le : √(L + 1) ≤ √3 * √L := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hH_le : (H : ℝ) ≤ (2 : ℝ) ^ 250 := by
    have hnat : (H : ℝ) ≤ ((2 ^ 250 : ℕ) : ℝ) := Nat.cast_le.mpr hH_lt.le
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnat
  have hratio : (H : ℝ) / (2 : ℝ) ^ 250 ≤ 1 := (div_le_one (by positivity)).mpr hH_le
  calc trustBlindUCBLowerBoundConst * (H : ℝ) / √L
      = ((H : ℝ) / (2 : ℝ) ^ 250) * (1 / (24 * (√3 * √L))) := by
        rw [trustBlindUCBLowerBoundConst_eq]; field_simp [hrt_pos.ne']
    _ ≤ 1 * (1 / (24 * (√3 * √L))) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
    _ ≤ 1 / (24 * √(L + 1)) := by
        rw [one_mul]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hrt_le (by norm_num))
    _ ≤ expectedRegret (ucbHardEnv H) pol H := h1

private lemma trustBlindUCBLowerBoundConst_le_asymp :
    trustBlindUCBLowerBoundConst ≤ 1 / (15 * √2) := by
  rw [trustBlindUCBLowerBoundConst_eq]
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ 250 := one_le_pow₀ (by norm_num)
  have hrt : √2 ≤ √3 := Real.sqrt_le_sqrt (by norm_num)
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.sqrt_nonneg 2])

/-- Expected regret lower bound for the literal unclipped trust-blind UCB policy
`trustBlindUCBPolicy 260 H` on `ucbHardEnv H` across all horizons `2 ≤ H`. -/
theorem trustBlindUCB_expectedRegret_lower_bound {H : ℕ} (hH : 2 ≤ H) :
    trustBlindUCBLowerBoundConst * (H : ℝ) / √(Real.log (H : ℝ)) ≤
      expectedRegret (ucbHardEnv H) (trustBlindUCBPolicy 260 H) H := by
  by_cases hlt : H < 2 ^ 250
  · exact small_horizon_expectedRegret_lower_bound _ hH hlt
  · have hge : 2 ^ 250 ≤ H := not_lt.mp hlt
    have hL : 0 < √(Real.log (H : ℝ)) := Real.sqrt_pos.mpr (by linarith [half_le_log_of_two_le hH])
    calc trustBlindUCBLowerBoundConst * (H : ℝ) / √(Real.log (H : ℝ))
        ≤ (1 / (15 * √2)) * (H : ℝ) / √(Real.log (H : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right trustBlindUCBLowerBoundConst_le_asymp (Nat.cast_nonneg H))
            hL.le
      _ ≤ expectedRegret (ucbHardEnv H) (trustBlindUCBPolicy 260 H) H :=
          trustBlindUCB_expectedRegret_asymp_lower_bound hge

/-- Expected regret lower bound for the clipped trust-blind UCB policy
`trustBlindUCBClippedPolicy 260 H` on `ucbHardEnv H` across all horizons `2 ≤ H`. -/
theorem trustBlindUCBClipped_expectedRegret_lower_bound {H : ℕ} (hH : 2 ≤ H) :
    trustBlindUCBLowerBoundConst * (H : ℝ) / √(Real.log (H : ℝ)) ≤
      expectedRegret (ucbHardEnv H) (trustBlindUCBClippedPolicy 260 H) H := by
  by_cases hlt : H < 2 ^ 250
  · exact small_horizon_expectedRegret_lower_bound _ hH hlt
  · have hge : 2 ^ 250 ≤ H := not_lt.mp hlt
    have hL : 0 < √(Real.log (H : ℝ)) := Real.sqrt_pos.mpr (by linarith [half_le_log_of_two_le hH])
    calc trustBlindUCBLowerBoundConst * (H : ℝ) / √(Real.log (H : ℝ))
        ≤ (1 / (15 * √2)) * (H : ℝ) / √(Real.log (H : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right trustBlindUCBLowerBoundConst_le_asymp (Nat.cast_nonneg H))
            hL.le
      _ ≤ expectedRegret (ucbHardEnv H) (trustBlindUCBClippedPolicy 260 H) H :=
          trustBlindUCBClipped_expectedRegret_asymp_lower_bound hge

/-- Existential regret lower bound for trust-blind UCB: there exist a fixed arm count `K`, a
trust set `T`, an implementer own policy `π_own`, and a universal constant `c > 0` independent of
`H` such that for every horizon `2 ≤ H`, an admissible trust-aware bandit environment `E` in
class `(T, π_own)` satisfies `c * H / √(log H) ≤ expectedRegret E pol H` for both
`trustBlindUCBPolicy K H` and `trustBlindUCBClippedPolicy K H`. -/
theorem exists_bandit_trustBlindUCB_expectedRegret_lower_bound :
    ∃ (K : ℕ) (_ : NeZero K) (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) (c : ℝ),
      0 < c ∧ ∀ ⦃H : ℕ⦄, 2 ≤ H →
        ∃ E : TrustAwareBanditEnv K, E.InClass T π_own ∧
          c * (H : ℝ) / √(Real.log (H : ℝ)) ≤
            expectedRegret E (trustBlindUCBPolicy K H) H ∧
          c * (H : ℝ) / √(Real.log (H : ℝ)) ≤
            expectedRegret E (trustBlindUCBClippedPolicy K H) H := by
  refine ⟨260, inferInstance, ucbHardTrustSet, ucbHardOwnPolicy, trustBlindUCBLowerBoundConst,
    trustBlindUCBLowerBoundConst_pos, fun {H} hH ↦
      ⟨ucbHardEnv H, ?_, trustBlindUCB_expectedRegret_lower_bound hH,
        trustBlindUCBClipped_expectedRegret_lower_bound hH⟩⟩
  rw [ucbHardEnv_toTrustAwareMAB]
  exact ucbHardMAB_inClass H

end RegretLowerBounds

end Papers.arxiv_2410_03651

end
