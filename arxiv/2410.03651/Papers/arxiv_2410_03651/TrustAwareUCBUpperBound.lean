module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changxiao Cai and Jiacheng Zhang, "Minimax-optimal trust-aware multi-armed bandits",
arXiv:2410.03651 (v1), https://arxiv.org/abs/2410.03651. Original paper copyright (c) 2024
Changxiao Cai and Jiacheng Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_03651.MinimaxLowerBound
public import Papers.arxiv_2410_03651.TrustAwareStage1

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stage 2 Exploration-Exploitation Analysis and Minimax Regret Upper Bound

This module formalizes the Stage 2 analysis and minimax-optimal regret upper bound for Algorithm 1
(Theorem 2, `MAB-ub.tex:98–106`, `analysis.tex:70–137`,
`proof-ub.tex:235–448`) of Changxiao Cai and Jiacheng Zhang, *"Minimax-optimal trust-aware
multi-armed bandits"* (`arXiv:2410.03651v1`), under standard Lean axioms:

1. **Stage 2 trust growth and own-policy regret (`\label{eq:trust_update_at}`,
   `proof-ub.tex:236–245, 403–413`)**:
   - On the Stage 1 identification event $\widehat{\mathcal{T}} = \mathcal{T}$ under Assumption 1
     (`HasOptimalTrustArm`), Algorithm 1 recommends only arms in $\mathcal{T}$ throughout Stage 2
     (`stage2_trajPm_mem_trustSet`), yielding the closed-form trust decay of $1 - t_h$
     (`stage2_one_sub_trajTrust_eq`, `stage2_one_sub_trajTrust_closed_eq`,
     `stage2_one_sub_trajTrust_le`), the logarithmic sum bound
     `sum_stage2_one_sub_trajTrust_le`, and the Stage 2 own-policy regret bound
     `stage2OwnRegret_le_mul_log`.
2. **Stage 2 UCB compliant pull bound and policy-maker regret (`\label{eq:N-dm-ub-1}`,
   `proof-ub.tex:299–401`)**:
   - On the simultaneous reward concentration event, any optimal arm in $\mathcal{T}$ maintains UCB
     score at least $r^\star$ (`optReward_le_stage2UCBScore_of_rewardMean_eq`), while any
     suboptimal arm $a$ with $N^{\mathsf{ac}}_{s+1}(a) \ge \lceil 16 \log(H) / \Delta(a)^2 \rceil$
     has UCB score strictly below $r^\star$ and cannot be recommended
     (`trajPm_ne_of_pullCountIco_ge`), establishing Eq. (38) (`sum_stage2_compliant_pull_le`).
   - Combining Eq. (38) with the Freedman Stage 2 compliance lower tail yields Eq. (39)
     (`stage2PmRegret_le_on_goodEvent`).
3. **Minimax regret upper bound (`\label{thm:UCB-ub}`, Eq. (9) `\label{eq:regret-ub}`,
   `MAB-ub.tex:98–106`, `proof-ub.tex:441–448`) and $H = 1$ sharpness**:
   - `Papers.arxiv_2410_03651.trustAwareUCB_expectedRegret_upper_bound`,
     `Papers.arxiv_2410_03651.trustAwareUCB_inClass_iSup_expectedRegret_upper_bound`, and
     `Papers.arxiv_2410_03651.trustAwareUCB_iSup_expectedRegret_upper_bound` establish Theorem 2
     for all $K \ge 2$ and $H \ge 2$ with explicit universal positive constants
     `trustAwareUCBConst1 = 17` and `trustAwareUCBConst2 = 200`, together with all-horizon
     (`1 ≤ H`) variants replacing $\log H$ by $\max(1, \log H)$.
   - `Papers.arxiv_2410_03651.no_horizon_one_trustAwareUCB_upper_bound` constructs a concrete
     Bernoulli environment satisfying Assumption 1 on which every admissible policy incurs expected
     regret at least $1 / 2 > 0$ at $H = 1$ while the literal $\log(1) = 0$ upper bound vanishes.

## Main declarations

* `Papers.arxiv_2410_03651.trustAwareUCBConst1`,
  `Papers.arxiv_2410_03651.trustAwareUCBConst2`: explicit universal positive constants in the
  regret upper bound of Algorithm 1.
* `Papers.arxiv_2410_03651.stage2_trajPm_mem_trustSet`,
  `Papers.arxiv_2410_03651.stage2_one_sub_trajTrust_eq`,
  `Papers.arxiv_2410_03651.stage2_one_sub_trajTrust_closed_eq`,
  `Papers.arxiv_2410_03651.stage2_one_sub_trajTrust_le`,
  `Papers.arxiv_2410_03651.sum_stage2_one_sub_trajTrust_le`,
  `Papers.arxiv_2410_03651.stage2OwnRegret_le_mul_log`: Stage 2 trust growth and own-policy
  regret bounds.
* `Papers.arxiv_2410_03651.optReward_le_stage2UCBScore_of_rewardMean_eq`,
  `Papers.arxiv_2410_03651.stage2UCBScore_lt_optReward_of_pullCountIco_ge`,
  `Papers.arxiv_2410_03651.trajPm_ne_of_pullCountIco_ge`,
  `Papers.arxiv_2410_03651.sum_stage2_compliant_pull_le`,
  `Papers.arxiv_2410_03651.stage2PmRegret_le_on_goodEvent`: Stage 2 UCB score, compliant
  recommendation count, and policy-maker regret bounds.
* `Papers.arxiv_2410_03651.nonempty_subtype_inClass_iff`,
  `Papers.arxiv_2410_03651.trustAwareUCB_expectedRegret_upper_bound`,
  `Papers.arxiv_2410_03651.trustAwareUCB_inClass_iSup_expectedRegret_upper_bound`,
  `Papers.arxiv_2410_03651.trustAwareUCB_iSup_expectedRegret_upper_bound`,
  `Papers.arxiv_2410_03651.trustAwareUCB_expectedRegret_upper_bound_max_log`,
  `Papers.arxiv_2410_03651.trustAwareUCB_inClass_iSup_expectedRegret_upper_bound_max_log`:
  minimax expected regret upper bounds for `trustAwareUCBPolicy K H`.
* `Papers.arxiv_2410_03651.horizonOneCounterexampleMAB`,
  `Papers.arxiv_2410_03651.horizonOneCounterexampleEnv`,
  `Papers.arxiv_2410_03651.no_horizon_one_trustAwareUCB_upper_bound`: genuine-carrier $H = 1$
  counterexample to the unguarded $\log H$ bound at $H = 1$.

## Source correspondence

* Theorem 2 (`\label{thm:UCB-ub}`, Eq. (9) `\label{eq:regret-ub}`,
  `MAB-ub.tex:98–106`):
  `Papers.arxiv_2410_03651.trustAwareUCBConst1`,
  `Papers.arxiv_2410_03651.trustAwareUCBConst2`,
  `Papers.arxiv_2410_03651.trustAwareUCB_expectedRegret_upper_bound`,
  `Papers.arxiv_2410_03651.trustAwareUCB_inClass_iSup_expectedRegret_upper_bound`,
  `Papers.arxiv_2410_03651.trustAwareUCB_iSup_expectedRegret_upper_bound`,
  `Papers.arxiv_2410_03651.trustAwareUCB_expectedRegret_upper_bound_max_log`.
* Section 4.2 & Appendix B Stage 2 regret analysis
  (`analysis.tex:92–137`,
  `proof-ub.tex:235–448`):
  - Eq. (34) (`\label{eq:trust_update_at}`, `proof-ub.tex:242`):
    `Papers.arxiv_2410_03651.stage2_one_sub_trajTrust_eq`,
    `Papers.arxiv_2410_03651.stage2_one_sub_trajTrust_closed_eq`,
    `Papers.arxiv_2410_03651.stage2_one_sub_trajTrust_le`.
  - Eq. (38) (`\label{eq:N-dm-ub-1}`, `proof-ub.tex:342`):
    `Papers.arxiv_2410_03651.sum_stage2_compliant_pull_le`.
  - Eq. (39) (`\label{eq:reg-ta-rc}`, `proof-ub.tex:400`):
    `Papers.arxiv_2410_03651.stage2PmRegret_le_on_goodEvent`.
  - Eq. (40) (`\label{eq:reg-ta-own}`, `proof-ub.tex:411`):
    `Papers.arxiv_2410_03651.stage2OwnRegret_le_mul_log`.

## Formalization Notes

* Theorem 2 (`\label{thm:UCB-ub}`, `MAB-ub.tex:100–105`) states that for any $K \ge 2$,
  $\sup_{\Pi(K, \mathcal{T}, \pi^{\mathsf{own}})} \mathbb{E}[\mathsf{reg}_H(\pi)] \le
  C_1 \sqrt{K H \log(H)} + C_2 K^4 \log^2(H)$ without explicitly writing $H \ge 2$. At $H = 1$,
  $\log(1) = 0$ makes the right-hand side equal to $0$ for every $C_1, C_2 \in \mathbb{R}$,
  whereas the Bernoulli environment `horizonOneCounterexampleEnv` ($r(1) = 1$, $r(0) = 0$,
  $\mathcal{T} = \{1\}$, $\pi^{\mathsf{own}}_1 = \delta_0$) satisfies Assumption 1 and incurs
  expected regret at least $(1 - t_1)(r^\star - r^{\mathsf{own}}_1) = 1 / 2 > 0$ under every
  admissible policy (`no_horizon_one_trustAwareUCB_upper_bound`). For all $H \ge 2$ (or for all
  $H \ge 1$ with $\log H$ replaced by $\max(1, \log H)$), the bound holds with universal constants
  $C_1 = 17$ and $C_2 = 200$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2410_03651

/-! ### Universal constants and algebraic bounds on Stage 1 parameters -/

section UniversalConstants

/-- Explicit universal positive constant $C_1 = 17$ on the $\sqrt{K H \log H}$ exploration term for
`trustAwareUCBPolicy`. -/
def trustAwareUCBConst1 : ℝ := 17

/-- Explicit universal positive constant $C_2 = 200$ on the $K^4 \log^2 H$ trust-identification
burn-in term for `trustAwareUCBPolicy`. -/
def trustAwareUCBConst2 : ℝ := 200

/-- Definitional unfolding of `trustAwareUCBConst1`. -/
theorem trustAwareUCBConst1_def : trustAwareUCBConst1 = 17 := by rfl

/-- Definitional unfolding of `trustAwareUCBConst2`. -/
theorem trustAwareUCBConst2_def : trustAwareUCBConst2 = 200 := by rfl

/-- `trustAwareUCBConst1` is strictly positive. -/
theorem trustAwareUCBConst1_pos : 0 < trustAwareUCBConst1 := by
  rw [trustAwareUCBConst1_def]; norm_num

/-- `trustAwareUCBConst2` is strictly positive. -/
theorem trustAwareUCBConst2_pos : 0 < trustAwareUCBConst2 := by
  rw [trustAwareUCBConst2_def]; norm_num

private lemma half_le_log_nat {H : ℕ} (hH : 2 ≤ H) :
    (1 / 2 : ℝ) ≤ Real.log (H : ℝ) := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
      div_two_le_log_one_add ⟨(zero_le_one : (0 : ℝ) ≤ 1), le_rfl⟩
  exact h2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hH))

private lemma one_le_stage1RoundLen_and_stage1Horizon {K H : ℕ} (hK : 1 ≤ K) (hH : 2 ≤ H) :
    1 ≤ stage1RoundLen K H ∧ 1 ≤ stage1Horizon K H := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log (H : ℝ) := half_le_log_nat hH
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := by
    simpa using pow_le_pow_left₀ zero_le_one hK1 3
  have hm_real : (1 : ℝ) ≤ (stage1RoundLen K H : ℝ) := by
    calc (1 : ℝ) ≤ 30 * (K : ℝ) ^ 3 * Real.log (H : ℝ) := by nlinarith
      _ ≤ (stage1RoundLen K H : ℝ) := le_cast_stage1RoundLen K H
  have hm1 : 1 ≤ stage1RoundLen K H := by exact_mod_cast hm_real
  refine ⟨hm1, ?_⟩
  rw [stage1Horizon_def]
  nlinarith

private lemma stage1Horizon_real_bounds {K H : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) :
    (stage1Horizon K H : ℝ) ≤ 62 * (K : ℝ) ^ 4 * Real.log (H : ℝ) ∧
      (stage1Horizon K H : ℝ) + 2 ≤ 63 * (K : ℝ) ^ 4 * Real.log (H : ℝ) ∧
      (stage1Horizon K H : ℝ) ≤ 124 * (K : ℝ) ^ 4 * (Real.log (H : ℝ)) ^ 2 := by
  set L : ℝ := Real.log (H : ℝ)
  have hL : (1 / 2 : ℝ) ≤ L := half_le_log_nat hH
  have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK3 : (8 : ℝ) ≤ (K : ℝ) ^ 3 := by
    simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK_real 3
  have hK4 : (16 : ℝ) ≤ (K : ℝ) ^ 4 := by
    simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK_real 4
  have hm_le : (stage1RoundLen K H : ℝ) ≤ 31 * (K : ℝ) ^ 3 * L := by
    have hceil := cast_stage1RoundLen_le (K := K) (by omega : 1 ≤ H)
    have h1 : (1 : ℝ) ≤ (K : ℝ) ^ 3 * L := by nlinarith
    linarith
  have hH₀_le : (stage1Horizon K H : ℝ) ≤ 62 * (K : ℝ) ^ 4 * L := by
    rw [stage1Horizon_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hmul := mul_le_mul_of_nonneg_right hm_le (Nat.cast_nonneg (α := ℝ) K)
    nlinarith [show (K : ℝ) ^ 3 * (K : ℝ) = (K : ℝ) ^ 4 by ring]
  have h2_le : (2 : ℝ) ≤ (K : ℝ) ^ 4 * L := by nlinarith
  have hL_le_sq : L ≤ 2 * L ^ 2 := by nlinarith
  have hH₀_sq : (stage1Horizon K H : ℝ) ≤ 124 * (K : ℝ) ^ 4 * L ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hL_le_sq
      (by positivity : (0 : ℝ) ≤ 62 * (K : ℝ) ^ 4)
    linarith
  exact ⟨hH₀_le, by linarith, hH₀_sq⟩

private lemma stage2_freedman_bonus_le {K H : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H) :
    max (3 * Real.log (H : ℝ))
      (√(3 * (((stage1Horizon K H : ℝ) + 2) * Real.log (H : ℝ)) * Real.log (H : ℝ))) ≤
        20 * (K : ℝ) ^ 2 * (Real.log (H : ℝ)) ^ 2 := by
  set L : ℝ := Real.log (H : ℝ)
  have hL : (1 / 2 : ℝ) ≤ L := half_le_log_nat hH
  have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK2 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  obtain ⟨_, hH₀2_le, _⟩ := stage1Horizon_real_bounds hK hH
  refine max_le ?_ ?_
  · have hKL : (2 : ℝ) ≤ (K : ℝ) ^ 2 * L := by nlinarith
    nlinarith
  · have hrad1 :
        3 * (((stage1Horizon K H : ℝ) + 2) * L) * L ≤ 189 * (K : ℝ) ^ 4 * L ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_right hH₀2_le (by positivity : 0 ≤ 3 * L ^ 2)
      linarith
    have hL3_le : L ^ 3 ≤ 2 * L ^ 4 := by
      have h1 : (1 : ℝ) ≤ 2 * L := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L ^ 3)
      linarith
    have hrad2 : 189 * (K : ℝ) ^ 4 * L ^ 3 ≤ (20 * (K : ℝ) ^ 2 * L ^ 2) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hL3_le
        (by positivity : (0 : ℝ) ≤ 189 * (K : ℝ) ^ 4)
      have h400 : 189 * (K : ℝ) ^ 4 * (2 * L ^ 4) ≤ 400 * (K : ℝ) ^ 4 * L ^ 4 := by
        nlinarith [show (0 : ℝ) ≤ (K : ℝ) ^ 4 * L ^ 4 by positivity]
      calc 189 * (K : ℝ) ^ 4 * L ^ 3
          ≤ 400 * (K : ℝ) ^ 4 * L ^ 4 := hmul.trans h400
        _ = (20 * (K : ℝ) ^ 2 * L ^ 2) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt (hrad1.trans hrad2)).trans_eq
      (Real.sqrt_sq (by positivity))

end UniversalConstants

/-! ### Stage 2 trust growth and own-policy regret (`proof-ub.tex:236–245, 403–413`) -/

section Stage2TrustAndOwnRegret

variable {K : ℕ} [NeZero K]

/-- Under `banditTrajMeasure E (trustAwareUCBPolicy K H) H`, at every step `s < H`, the
recommended arm `trajPm H (s + 1) ω` almost surely maximizes `stage2UCBScore` over
`trustAwareUCBCand H s`. -/
theorem ae_forall_trajPm_mem_argmaxSet_trustAwareUCB (E : TrustAwareBanditEnv K) (H : ℕ) :
    ∀ᵐ ω ∂(banditTrajMeasure E (trustAwareUCBPolicy K H) H),
      ∀ (s : ℕ) (hs : s < H),
        trajPm H (s + 1) ω ∈
          argmaxSet (trustAwareUCBCand H s (obsPrefix (prefixProj H s hs.le ω)))
            (trustAwareUCBCand_nonempty H s (obsPrefix (prefixProj H s hs.le ω)))
            (fun a ↦ stage2UCBScore H (stage1Horizon K H)
              (obsPrefix (prefixProj H s hs.le ω)) a) := by
  rw [trustAwareUCBPolicy_def]
  exact ae_forall_trajPm_mem_argmaxSet E
    (trustAwareUCBCand H) (trustAwareUCBCand_nonempty H)
    (measurableSet_trustAwareUCBCand_eq H)
    (fun _ obs a ↦ stage2UCBScore H (stage1Horizon K H) obs a)
    (fun s a ↦ measurable_stage2UCBScore K H (stage1Horizon K H) s a) H

/-- If `estTrustSet H` on the full trajectory equals `T`, then at every Stage 2 step
`stage1Horizon K H ≤ s ≤ H` the prefix estimate also equals `T`. -/
theorem estTrustSet_obsPrefix_eq_of_eq {H s : ℕ} (hH₀ : stage1Horizon K H ≤ s) (hs : s ≤ H)
    {ω : BanditHist K H} {T : Finset (Fin K)}
    (hest : estTrustSet H (obsPrefix (prefixProj H H le_rfl ω)) = T) :
    estTrustSet H (obsPrefix (prefixProj H s hs ω)) = T := by
  rw [estTrustSet_obsPrefix_prefixProj_eq hH₀ hs ω,
    ← estTrustSet_obsPrefix_prefixProj_eq (hH₀.trans hs) le_rfl ω, hest]

/-- On the Stage 1 identification event under `HasOptimalTrustArm`, the Stage 2 candidate arm set
`trustAwareUCBCand H s` equals `E.trustSet` at every step `stage1Horizon K H ≤ s ≤ H`. -/
theorem trustAwareUCBCand_eq_trustSet_of_estTrustSet_eq {E : TrustAwareBanditEnv K} {H s : ℕ}
    (hopt : E.HasOptimalTrustArm) (hH₀ : stage1Horizon K H ≤ s) (hs : s ≤ H)
    {ω : BanditHist K H}
    (hest : estTrustSet H (obsPrefix (prefixProj H H le_rfl ω)) = E.trustSet) :
    trustAwareUCBCand H s (obsPrefix (prefixProj H s hs ω)) = E.trustSet := by
  have hest_s := estTrustSet_obsPrefix_eq_of_eq hH₀ hs hest
  have hne : (E.trustSet).Nonempty := E.trustSet_nonempty_of_hasOptimalTrustArm hopt
  have hnot_lt : ¬ s < stage1Horizon K H := not_lt.mpr hH₀
  rw [trustAwareUCBCand_def]
  simp only [hnot_lt, ↓reduceIte, hest_s, hne]

/-- On the Stage 1 identification event under `HasOptimalTrustArm`, every Stage 2 recommended arm
`trajPm H h ω` for `h ∈ Finset.Icc (stage1Horizon K H + 1) H` lies in `E.trustSet`. -/
theorem stage2_trajPm_mem_trustSet {E : TrustAwareBanditEnv K} {H : ℕ}
    (hopt : E.HasOptimalTrustArm)
    {ω : BanditHist K H}
    (hest : estTrustSet H (obsPrefix (prefixProj H H le_rfl ω)) = E.trustSet)
    (hmax : ∀ (s : ℕ) (hs : s < H),
      trajPm H (s + 1) ω ∈
        argmaxSet (trustAwareUCBCand H s (obsPrefix (prefixProj H s hs.le ω)))
          (trustAwareUCBCand_nonempty H s (obsPrefix (prefixProj H s hs.le ω)))
          (fun a ↦ stage2UCBScore H (stage1Horizon K H)
            (obsPrefix (prefixProj H s hs.le ω)) a))
    {h : ℕ} (hh : h ∈ Finset.Icc (stage1Horizon K H + 1) H) :
    trajPm H h ω ∈ E.trustSet := by
  obtain ⟨hh1, hh2⟩ := Finset.mem_Icc.mp hh
  let s : ℕ := h - 1
  have hs_eq : s + 1 = h := by omega
  have hs_ge : stage1Horizon K H ≤ s := by omega
  have hs_lt : s < H := by omega
  have hmem := argmaxSet_subset _ _ _ (hmax s hs_lt)
  rw [trustAwareUCBCand_eq_trustSet_of_estTrustSet_eq hopt hs_ge hs_lt.le hest, hs_eq] at hmem
  exact hmem

/-- Stage 2 telescoping identity for $1 - t_h$ on the Stage 1 identification event: for every
`h ∈ Finset.Icc (stage1Horizon K H + 1) H`,
`1 - trajTrust E H h ω = (((stage1Horizon K H : ℝ) + 2) / ((h : ℝ) + 1)) *
(1 - trajTrust E H (stage1Horizon K H + 1) ω)`. -/
theorem stage2_one_sub_trajTrust_eq {E : TrustAwareBanditEnv K} {H : ℕ}
    (hopt : E.HasOptimalTrustArm)
    {ω : BanditHist K H}
    (hest : estTrustSet H (obsPrefix (prefixProj H H le_rfl ω)) = E.trustSet)
    (hmax : ∀ (s : ℕ) (hs : s < H),
      trajPm H (s + 1) ω ∈
        argmaxSet (trustAwareUCBCand H s (obsPrefix (prefixProj H s hs.le ω)))
          (trustAwareUCBCand_nonempty H s (obsPrefix (prefixProj H s hs.le ω)))
          (fun a ↦ stage2UCBScore H (stage1Horizon K H)
            (obsPrefix (prefixProj H s hs.le ω)) a))
    {h : ℕ} (hh : h ∈ Finset.Icc (stage1Horizon K H + 1) H) :
    1 - trajTrust E H h ω =
      (((stage1Horizon K H : ℝ) + 2) / ((h : ℝ) + 1)) *
        (1 - trajTrust E H (stage1Horizon K H + 1) ω) := by
  obtain ⟨hh1, hh2⟩ := Finset.mem_Icc.mp hh
  rw [trajTrust_def, trajTrust_def,
    one_sub_trustLevel_eq_of_forall_mem_Ico E.trustSet (fun j ↦ trajPm H j ω)
      (Nat.succ_pos _) hh1]
  · congr 2 <;> push_cast <;> ring
  · intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    exact stage2_trajPm_mem_trustSet hopt hest hmax (Finset.mem_Icc.mpr ⟨hj1, hj2.le.trans hh2⟩)

/-- Exact closed-form Stage 2 distrust formula when `2 ≤ H` and `stage1Horizon K H ≤ H`: for every
`h ∈ Finset.Icc (stage1Horizon K H + 1) H`,
`1 - trajTrust E H h ω = (1 + 2 * stage1RoundLen K H * (K - E.trustSet.card)) / (h + 1)`. -/
theorem stage2_one_sub_trajTrust_closed_eq {E : TrustAwareBanditEnv K} {H : ℕ}
    (hH : 2 ≤ H) (hH₀ : stage1Horizon K H ≤ H) (hopt : E.HasOptimalTrustArm)
    {ω : BanditHist K H}
    (hest : estTrustSet H (obsPrefix (prefixProj H H le_rfl ω)) = E.trustSet)
    (hmax : ∀ (s : ℕ) (hs : s < H),
      trajPm H (s + 1) ω ∈
        argmaxSet (trustAwareUCBCand H s (obsPrefix (prefixProj H s hs.le ω)))
          (trustAwareUCBCand_nonempty H s (obsPrefix (prefixProj H s hs.le ω)))
          (fun a ↦ stage2UCBScore H (stage1Horizon K H)
            (obsPrefix (prefixProj H s hs.le ω)) a))
    {h : ℕ} (hh : h ∈ Finset.Icc (stage1Horizon K H + 1) H) :
    1 - trajTrust E H h ω =
      (1 + 2 * (stage1RoundLen K H : ℝ) * ((K - E.trustSet.card : ℕ) : ℝ)) /
        ((h : ℝ) + 1) := by
  rw [stage2_one_sub_trajTrust_eq hopt hest hmax hh]
  obtain ⟨hm1, _⟩ := one_le_stage1RoundLen_and_stage1Horizon (NeZero.one_le : 1 ≤ K) hH
  have hsched : ∀ s < 2 * stage1RoundLen K H * K,
      trajPm H (s + 1) ω = stage1Arm (stage1RoundLen K H) s := fun s hs ↦ by
    have hs0 : s < stage1Horizon K H := (stage1Horizon_def K H).symm ▸ hs
    have hsH : s < H := hs0.trans_le hH₀
    have hsub := argmaxSet_subset _ _ _ (hmax s hsH)
    rw [trustAwareUCBCand_def] at hsub
    simp only [hs0, ↓reduceIte, Finset.mem_singleton] at hsub
    exact hsub
  have hend := stage1_end_one_sub_trustLevel_eq E.trustSet
    (a_pm := fun j ↦ trajPm H j ω) hm1 hsched
  rw [trajTrust_def, stage1Horizon_def, hend]
  have hden : (0 : ℝ) < 2 + 2 * (stage1RoundLen K H : ℝ) * (K : ℝ) := by positivity
  have hnum_eq : ((2 * stage1RoundLen K H * K : ℕ) : ℝ) + 2 =
      2 + 2 * (stage1RoundLen K H : ℝ) * (K : ℝ) := by push_cast; ring
  have hh_pos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  rw [hnum_eq]
  field_simp [hden.ne', hh_pos.ne']

/-- Stage 2 distrust upper bound on the Stage 1 identification event: for every
`h ∈ Finset.Icc (stage1Horizon K H + 1) H`,
`1 - trajTrust E H h ω ≤ ((stage1Horizon K H : ℝ) + 2) / ((h : ℝ) + 1)`. -/
theorem stage2_one_sub_trajTrust_le {E : TrustAwareBanditEnv K} {H : ℕ}
    (hopt : E.HasOptimalTrustArm)
    {ω : BanditHist K H}
    (hest : estTrustSet H (obsPrefix (prefixProj H H le_rfl ω)) = E.trustSet)
    (hmax : ∀ (s : ℕ) (hs : s < H),
      trajPm H (s + 1) ω ∈
        argmaxSet (trustAwareUCBCand H s (obsPrefix (prefixProj H s hs.le ω)))
          (trustAwareUCBCand_nonempty H s (obsPrefix (prefixProj H s hs.le ω)))
          (fun a ↦ stage2UCBScore H (stage1Horizon K H)
            (obsPrefix (prefixProj H s hs.le ω)) a))
    {h : ℕ} (hh : h ∈ Finset.Icc (stage1Horizon K H + 1) H) :
    1 - trajTrust E H h ω ≤ ((stage1Horizon K H : ℝ) + 2) / ((h : ℝ) + 1) := by
  rw [stage2_one_sub_trajTrust_eq hopt hest hmax hh]
  have hle1 : 1 - trajTrust E H (stage1Horizon K H + 1) ω ≤ 1 := by
    rw [trajTrust_def]
    exact one_sub_trustLevel_le_one _ _ _
  exact mul_le_of_le_one_right (by positivity) hle1

/-- Harmonic sum bound on cumulative Stage 2 distrust: for `2 ≤ H` and `stage1Horizon K H ≤ H`, on
the Stage 1 identification event under `HasOptimalTrustArm`,
`∑ h ∈ Finset.Icc (stage1Horizon K H + 1) H, (1 - trajTrust E H h ω) ≤
((stage1Horizon K H : ℝ) + 2) * Real.log (H : ℝ)`. -/
theorem sum_stage2_one_sub_trajTrust_le {E : TrustAwareBanditEnv K} {H : ℕ}
    (hH : 2 ≤ H) (hH₀ : stage1Horizon K H ≤ H) (hopt : E.HasOptimalTrustArm)
    {ω : BanditHist K H}
    (hest : estTrustSet H (obsPrefix (prefixProj H H le_rfl ω)) = E.trustSet)
    (hmax : ∀ (s : ℕ) (hs : s < H),
      trajPm H (s + 1) ω ∈
        argmaxSet (trustAwareUCBCand H s (obsPrefix (prefixProj H s hs.le ω)))
          (trustAwareUCBCand_nonempty H s (obsPrefix (prefixProj H s hs.le ω)))
          (fun a ↦ stage2UCBScore H (stage1Horizon K H)
            (obsPrefix (prefixProj H s hs.le ω)) a)) :
    ∑ h ∈ Finset.Icc (stage1Horizon K H + 1) H, (1 - trajTrust E H h ω) ≤
      ((stage1Horizon K H : ℝ) + 2) * Real.log (H : ℝ) := by
  set H₀ := stage1Horizon K H
  obtain ⟨_, hH₀_pos⟩ := one_le_stage1RoundLen_and_stage1Horizon (NeZero.one_le : 1 ≤ K) hH
  have hstep1 :
      ∑ h ∈ Finset.Icc (H₀ + 1) H, (1 - trajTrust E H h ω) ≤
        ((H₀ : ℝ) + 2) * ∑ h ∈ Finset.Icc (H₀ + 1) H, (1 / ((h : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh ↦ ?_
    simpa only [mul_one_div] using stage2_one_sub_trajTrust_le hopt hest hmax hh
  have hIcc_eq : Finset.Icc (H₀ + 1) H = Finset.Ico (H₀ + 1) (H + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hharm := sum_Ico_one_div_add_one_le_log_div (Nat.succ_pos H₀) (Nat.succ_le_succ hH₀)
  have hlog_le : Real.log (((H + 1 : ℕ) : ℝ) / ((H₀ + 1 : ℕ) : ℝ)) ≤ Real.log (H : ℝ) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
    have hH₀1 : (1 : ℝ) ≤ H₀ := by exact_mod_cast hH₀_pos
    push_cast
    nlinarith
  rw [hIcc_eq] at hstep1
  exact hstep1.trans (mul_le_mul_of_nonneg_left (hharm.trans hlog_le) (by positivity))

/-- Stage 2 own-policy regret bound on the Stage 1 identification event: for `2 ≤ H` and
`stage1Horizon K H ≤ H` under `HasOptimalTrustArm`,
`stage2OwnRegret E.toTrustAwareMAB (fun h ↦ trajPm H h ω) (stage1Horizon K H) H ≤
((stage1Horizon K H : ℝ) + 2) * Real.log (H : ℝ)`. -/
theorem stage2OwnRegret_le_mul_log {E : TrustAwareBanditEnv K} {H : ℕ}
    (hH : 2 ≤ H) (hH₀ : stage1Horizon K H ≤ H) (hopt : E.HasOptimalTrustArm)
    {ω : BanditHist K H}
    (hest : estTrustSet H (obsPrefix (prefixProj H H le_rfl ω)) = E.trustSet)
    (hmax : ∀ (s : ℕ) (hs : s < H),
      trajPm H (s + 1) ω ∈
        argmaxSet (trustAwareUCBCand H s (obsPrefix (prefixProj H s hs.le ω)))
          (trustAwareUCBCand_nonempty H s (obsPrefix (prefixProj H s hs.le ω)))
          (fun a ↦ stage2UCBScore H (stage1Horizon K H)
            (obsPrefix (prefixProj H s hs.le ω)) a)) :
    stage2OwnRegret E.toTrustAwareMAB (fun h ↦ trajPm H h ω) (stage1Horizon K H) H ≤
      ((stage1Horizon K H : ℝ) + 2) * Real.log (H : ℝ) := by
  rw [stage2OwnRegret_def]
  calc ∑ h ∈ Finset.Icc (stage1Horizon K H + 1) H,
          (1 - trustLevel E.trustSet (fun j ↦ trajPm H j ω) h) * E.ownGap h
      ≤ ∑ h ∈ Finset.Icc (stage1Horizon K H + 1) H, (1 - trajTrust E H h ω) := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        rw [trajTrust_def]
        exact mul_le_of_le_one_right
          (one_sub_trustLevel_nonneg E.trustSet _ h) (E.ownGap_le_one h)
    _ ≤ ((stage1Horizon K H : ℝ) + 2) * Real.log (H : ℝ) :=
        sum_stage2_one_sub_trajTrust_le hH hH₀ hopt hest hmax

end Stage2TrustAndOwnRegret

/-! ### Stage 2 UCB compliant pull bound and policy-maker regret (`proof-ub.tex:299–401`) -/

section Stage2UCBAndPmRegret

variable {K : ℕ} [NeZero K]

omit [NeZero K] in
private lemma sqrt_mul_div_self {n L : ℝ} (hn : 0 < n) (hL : 0 ≤ L) :
    √(n * L) / n = √(L / n) := by
  rw [div_eq_iff hn.ne']
  calc √(n * L) = √((L / n) * n ^ 2) := by congr 1; field_simp [hn.ne']
    _ = √(L / n) * √(n ^ 2) := Real.sqrt_mul (by positivity) _
    _ = √(L / n) * n := by rw [Real.sqrt_sq hn.le]

/-- On the Stage 2 reward concentration event (`2 ≤ H`), any arm `a_star` with
`E.rewardMean a_star = E.optReward` satisfies
`E.optReward ≤ stage2UCBScore H H₀ (obsPrefix (prefixProj H s hs ω)) a_star`. -/
theorem optReward_le_stage2UCBScore_of_rewardMean_eq {E : TrustAwareBanditEnv K} {H H₀ s : ℕ}
    (hH : 2 ≤ H) (hs : s ≤ H) {a_star : Fin K} (ha_star : E.rewardMean a_star = E.optReward)
    {ω : BanditHist K H}
    (hconc : ∀ n ∈ Finset.Icc H₀ H,
      |rewardDevSum E H H₀ n a_star ω| ≤ √((pullCountIco H H₀ n a_star ω : ℝ) * Real.log (H : ℝ))) :
    E.optReward ≤ stage2UCBScore H H₀ (obsPrefix (prefixProj H s hs ω)) a_star := by
  rw [stage2UCBScore_def]
  by_cases hs0 : s ≤ H₀
  · simp only [hs0, ↓reduceIte]
    exact E.optReward_le_one
  · simp only [hs0, ↓reduceIte]
    refine le_min E.optReward_le_one ?_
    rw [stage2PullCount_def, obsPullCount_obsPrefix_prefixProj hs H₀ a_star ω,
      obsRewardSum_obsPrefix_prefixProj E hs H₀ a_star ω]
    set n := pullCountIco H H₀ s a_star ω
    have hs_mem : s ∈ Finset.Icc H₀ H := Finset.mem_Icc.mpr ⟨by omega, hs⟩
    have hL_half : (1 / 2 : ℝ) ≤ Real.log (H : ℝ) := half_le_log_nat hH
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have hdev : |rewardDevSum E H H₀ s a_star ω| ≤ √((n : ℝ) * Real.log (H : ℝ)) :=
        hconc s hs_mem
      rw [hn0, Nat.cast_zero, zero_mul, Real.sqrt_zero, abs_nonpos_iff] at hdev
      simp only [hn0, max_eq_left (Nat.zero_le 1), Nat.cast_one, Nat.cast_zero, zero_mul, hdev,
        add_zero, div_one, zero_add]
      have hL_q : (1 / 4 : ℝ) ≤ Real.log (H : ℝ) := by linarith
      have hsq_half : (1 / 2 : ℝ) ≤ √(Real.log (H : ℝ)) := by
        have hsq := Real.sqrt_le_sqrt hL_q
        rwa [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)] at hsq
      linarith [E.optReward_le_one]
    · have hmax_eq : max 1 n = n := max_eq_right hn_pos
      have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hdev : -√((n : ℝ) * Real.log (H : ℝ)) ≤ rewardDevSum E H H₀ s a_star ω :=
        (abs_le.mp (hconc s hs_mem)).1
      have hdiv : -√(Real.log (H : ℝ) / (n : ℝ)) ≤ rewardDevSum E H H₀ s a_star ω / (n : ℝ) := by
        have h1 := div_le_div_of_nonneg_right hdev hn_real.le
        rwa [neg_div, sqrt_mul_div_self hn_real (by linarith)] at h1
      rw [hmax_eq, add_div, mul_div_cancel_left₀ _ hn_real.ne', ha_star]
      have hsqrt_nn : 0 ≤ √(Real.log (H : ℝ) / (n : ℝ)) := Real.sqrt_nonneg _
      linarith

/-- If a suboptimal arm `a` (`0 < E.suboptGap a`) has been pulled at least
`Nat.ceil (16 * Real.log (H : ℝ) / (E.suboptGap a) ^ 2)` times in Stage 2 before step `s + 1`
(`H₀ < s ≤ H`, `2 ≤ H`) and the reward deviation bound holds at `(s, a)`, then its Stage 2 UCB
score is strictly smaller than `E.optReward`. -/
theorem stage2UCBScore_lt_optReward_of_pullCountIco_ge {E : TrustAwareBanditEnv K} {H H₀ s : ℕ}
    (hH : 2 ≤ H) (hs0 : H₀ < s) (hs : s ≤ H) {a : Fin K} (hgap : 0 < E.suboptGap a)
    {ω : BanditHist K H}
    (hN : Nat.ceil (16 * Real.log (H : ℝ) / (E.suboptGap a) ^ 2) ≤ pullCountIco H H₀ s a ω)
    (hconc : |rewardDevSum E H H₀ s a ω| ≤
      √((pullCountIco H H₀ s a ω : ℝ) * Real.log (H : ℝ))) :
    stage2UCBScore H H₀ (obsPrefix (prefixProj H s hs ω)) a < E.optReward := by
  set L : ℝ := Real.log (H : ℝ)
  set Δ : ℝ := E.suboptGap a
  set n : ℕ := pullCountIco H H₀ s a ω
  have hL : (1 / 2 : ℝ) ≤ L := half_le_log_nat hH
  have hΔ1 : Δ ≤ 1 := E.suboptGap_le_one a
  have hΔ2_le : Δ ^ 2 ≤ 1 := by nlinarith
  have h8_le_quot : (8 : ℝ) ≤ 16 * L / Δ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hgap)]
    nlinarith
  have hn_ge : 16 * L / Δ ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  have hn_ge8 : (8 : ℝ) ≤ (n : ℝ) := h8_le_quot.trans hn_ge
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hn_real : (0 : ℝ) < n := by linarith
  have hnot_le : ¬ s ≤ H₀ := not_le.mpr hs0
  rw [stage2UCBScore_def]
  simp only [hnot_le, ↓reduceIte]
  refine (min_le_right _ _).trans_lt ?_
  rw [stage2PullCount_def, obsPullCount_obsPrefix_prefixProj hs H₀ a ω, max_eq_right hn1,
    obsRewardSum_obsPrefix_prefixProj E hs H₀ a ω, add_div,
    mul_div_cancel_left₀ _ hn_real.ne']
  have hdev := (abs_le.mp hconc).2
  have hdiv : rewardDevSum E H H₀ s a ω / (n : ℝ) ≤ √(L / (n : ℝ)) := by
    rw [← sqrt_mul_div_self hn_real (by linarith)]
    exact div_le_div_of_nonneg_right hdev hn_real.le
  have hrad_le : L / (n : ℝ) ≤ (Δ / 4) ^ 2 := by
    have hmul : 16 * L ≤ (n : ℝ) * Δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hgap)).mp hn_ge
    rw [div_le_iff₀ hn_real]
    nlinarith
  have hsqrt_le : √(L / (n : ℝ)) ≤ Δ / 4 :=
    (Real.sqrt_le_sqrt hrad_le).trans_eq (Real.sqrt_sq (by positivity))
  have hmean : E.rewardMean a = E.optReward - Δ := by
    dsimp only [Δ]
    rw [TrustAwareMAB.suboptGap_def]
    ring
  linarith

/-- On the Stage 1 identification and Stage 2 reward concentration events under
`HasOptimalTrustArm`, Algorithm 1 never recommends a suboptimal arm `a` (`0 < E.suboptGap a`) at
step `s + 1` (`stage1Horizon K H < s < H`, `2 ≤ H`) once `pullCountIco` reaches
`Nat.ceil (16 * Real.log (H : ℝ) / (E.suboptGap a) ^ 2)`. -/
theorem trajPm_ne_of_pullCountIco_ge {E : TrustAwareBanditEnv K} {H s : ℕ}
    (hH : 2 ≤ H) (hopt : E.HasOptimalTrustArm)
    {ω : BanditHist K H}
    (hest : estTrustSet H (obsPrefix (prefixProj H H le_rfl ω)) = E.trustSet)
    (hmax : ∀ (t : ℕ) (ht : t < H),
      trajPm H (t + 1) ω ∈
        argmaxSet (trustAwareUCBCand H t (obsPrefix (prefixProj H t ht.le ω)))
          (trustAwareUCBCand_nonempty H t (obsPrefix (prefixProj H t ht.le ω)))
          (fun b ↦ stage2UCBScore H (stage1Horizon K H)
            (obsPrefix (prefixProj H t ht.le ω)) b))
    (hconc : ∀ b : Fin K, ∀ n ∈ Finset.Icc (stage1Horizon K H) H,
      |rewardDevSum E H (stage1Horizon K H) n b ω| ≤
        √((pullCountIco H (stage1Horizon K H) n b ω : ℝ) * Real.log (H : ℝ)))
    (hs0 : stage1Horizon K H < s) (hs : s < H) {a : Fin K} (hgap : 0 < E.suboptGap a)
    (hN : Nat.ceil (16 * Real.log (H : ℝ) / (E.suboptGap a) ^ 2) ≤
      pullCountIco H (stage1Horizon K H) s a ω) :
    trajPm H (s + 1) ω ≠ a := by
  obtain ⟨a_star, ha_star_mem, ha_star_opt⟩ := (TrustAwareMAB.hasOptimalTrustArm_iff _).mp hopt
  let H₀ := stage1Horizon K H
  let obs := obsPrefix (prefixProj H s hs.le ω)
  have hscore_opt : E.optReward ≤ stage2UCBScore H H₀ obs a_star :=
    optReward_le_stage2UCBScore_of_rewardMean_eq hH hs.le ha_star_opt (hconc a_star)
  have hscore_sub : stage2UCBScore H H₀ obs a < E.optReward :=
    stage2UCBScore_lt_optReward_of_pullCountIco_ge hH hs0 hs.le hgap hN
      (hconc a s (Finset.mem_Icc.mpr ⟨hs0.le, hs.le⟩))
  have hcand : trustAwareUCBCand H s obs = E.trustSet :=
    trustAwareUCBCand_eq_trustSet_of_estTrustSet_eq hopt hs0.le hs.le hest
  have hnot_mem : a ∉ argmaxSet (trustAwareUCBCand H s obs)
      (trustAwareUCBCand_nonempty H s obs) (fun b ↦ stage2UCBScore H H₀ obs b) :=
    notMem_argmaxSet_of_lt (trustAwareUCBCand_nonempty H s obs)
      (hcand.symm ▸ ha_star_mem) (hscore_sub.trans_le hscore_opt)
  intro heq
  exact hnot_mem (heq ▸ hmax s hs)

/-- Upper bound on the cumulative number of compliant Stage 2 recommendations of any suboptimal arm
`a` (`0 < E.suboptGap a`) on the Stage 1 identification and Stage 2 reward concentration events
(`2 ≤ H`, `stage1Horizon K H ≤ H`). -/
theorem sum_stage2_compliant_pull_le {E : TrustAwareBanditEnv K} {H : ℕ}
    (hH : 2 ≤ H) (hH₀ : stage1Horizon K H ≤ H) (hopt : E.HasOptimalTrustArm)
    {ω : BanditHist K H}
    (hest : estTrustSet H (obsPrefix (prefixProj H H le_rfl ω)) = E.trustSet)
    (hmax : ∀ (s : ℕ) (hs : s < H),
      trajPm H (s + 1) ω ∈
        argmaxSet (trustAwareUCBCand H s (obsPrefix (prefixProj H s hs.le ω)))
          (trustAwareUCBCand_nonempty H s (obsPrefix (prefixProj H s hs.le ω)))
          (fun b ↦ stage2UCBScore H (stage1Horizon K H)
            (obsPrefix (prefixProj H s hs.le ω)) b))
    (hconc : ∀ b : Fin K, ∀ n ∈ Finset.Icc (stage1Horizon K H) H,
      |rewardDevSum E H (stage1Horizon K H) n b ω| ≤
        √((pullCountIco H (stage1Horizon K H) n b ω : ℝ) * Real.log (H : ℝ)))
    {a : Fin K} (hgap : 0 < E.suboptGap a) :
    ∑ h ∈ Finset.Icc (stage1Horizon K H + 1) H,
        complianceBit (trajChi H h ω) * (if trajPm H h ω = a then (1 : ℝ) else 0) ≤
      (Nat.ceil (16 * Real.log (H : ℝ) / (E.suboptGap a) ^ 2) : ℝ) := by
  set H₀ := stage1Horizon K H
  set M : ℕ := Nat.ceil (16 * Real.log (H : ℝ) / (E.suboptGap a) ^ 2)
  let C : ℕ → ℕ := fun n ↦
    ∑ h ∈ Finset.Icc (H₀ + 1) n,
      if trajChi H h ω = true ∧ trajPm H h ω = a then 1 else 0
  have hM_pos : 1 ≤ M := by
    have hL : (1 / 2 : ℝ) ≤ Real.log (H : ℝ) := half_le_log_nat hH
    have hΔ1 : E.suboptGap a ≤ 1 := E.suboptGap_le_one a
    have hΔ2 : (E.suboptGap a) ^ 2 ≤ 1 := by nlinarith
    have h8 : (8 : ℝ) ≤ 16 * Real.log (H : ℝ) / (E.suboptGap a) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hgap)]; nlinarith
    have hM_real : (1 : ℝ) ≤ (M : ℝ) := (by norm_num : (1 : ℝ) ≤ 8).trans (h8.trans (Nat.le_ceil _))
    exact_mod_cast hM_real
  have hC_le_pull : ∀ n : ℕ, C n ≤ pullCountIco H H₀ n a ω := fun n ↦ by
    rw [pullCountIco_def]
    have hbij :
        (∑ j ∈ Finset.Ico H₀ n, if trajAc H (j + 1) ω = a then 1 else 0) =
          ∑ h ∈ Finset.Icc (H₀ + 1) n, if trajAc H h ω = a then 1 else 0 := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, hj2⟩
      · intro j₁ _ j₂ _ h; omega
      · intro h hh
        obtain ⟨hh1, hh2⟩ := Finset.mem_Icc.mp hh
        exact ⟨h - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    by_cases hcond : trajChi H h ω = true ∧ trajPm H h ω = a
    · rcases hcond with ⟨hchi, hpm⟩
      have hac : trajAc H h ω = a := by
        rw [trajAc_def, hchi, hpm, executedArm_true]
      simp [hchi, hpm, hac]
    · simp only [hcond, ↓reduceIte]
      exact Nat.zero_le _
  have hC_zero : C H₀ = 0 := by
    dsimp only [C]
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hC_ind : ∀ n : ℕ, H₀ ≤ n → n ≤ H → C n ≤ M := by
    intro n hn0
    induction n, hn0 using Nat.le_induction with
    | base =>
      intro _
      rw [hC_zero]
      exact Nat.zero_le M
    | succ k hk0 ih =>
      intro hk1
      have hCk : C k ≤ M := ih (by omega)
      have hsucc : C (k + 1) = C k +
          (if trajChi H (k + 1) ω = true ∧ trajPm H (k + 1) ω = a then 1 else 0) :=
        Finset.sum_Icc_succ_top (by omega : H₀ + 1 ≤ k + 1) _
      rcases lt_or_eq_of_le hCk with hlt | heq
      · rw [hsucc]; split_ifs <;> omega
      · have hk_gt : H₀ < k := by
          by_contra hle
          have hk_eq : k = H₀ := by omega
          rw [hk_eq, hC_zero] at heq
          omega
        have hne : trajPm H (k + 1) ω ≠ a :=
          trajPm_ne_of_pullCountIco_ge hH hopt hest hmax hconc hk_gt (by omega) hgap
            (heq.symm.le.trans (hC_le_pull k))
        rw [hsucc, heq]
        simp [hne]
  have hcast :
      (∑ h ∈ Finset.Icc (H₀ + 1) H,
          complianceBit (trajChi H h ω) * (if trajPm H h ω = a then (1 : ℝ) else 0)) =
        (C H : ℝ) := by
    dsimp only [C]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    cases trajChi H h ω <;> by_cases hpm : trajPm H h ω = a <;> simp [hpm]
  rw [hcast]
  exact_mod_cast hC_ind H hH₀ le_rfl

/-- Stage 2 policy-maker regret bound on the joint identification, reward concentration, and
compliance concentration event (`2 ≤ K`, `2 ≤ H`, `stage1Horizon K H ≤ H`). -/
theorem stage2PmRegret_le_on_goodEvent {E : TrustAwareBanditEnv K} (hK : 2 ≤ K) {H : ℕ}
    (hH : 2 ≤ H) (hH₀ : stage1Horizon K H ≤ H) (hopt : E.HasOptimalTrustArm)
    {ω : BanditHist K H}
    (hest : estTrustSet H (obsPrefix (prefixProj H H le_rfl ω)) = E.trustSet)
    (hmax : ∀ (s : ℕ) (hs : s < H),
      trajPm H (s + 1) ω ∈
        argmaxSet (trustAwareUCBCand H s (obsPrefix (prefixProj H s hs.le ω)))
          (trustAwareUCBCand_nonempty H s (obsPrefix (prefixProj H s hs.le ω)))
          (fun b ↦ stage2UCBScore H (stage1Horizon K H)
            (obsPrefix (prefixProj H s hs.le ω)) b))
    (hconc : ∀ b : Fin K, ∀ n ∈ Finset.Icc (stage1Horizon K H) H,
      |rewardDevSum E H (stage1Horizon K H) n b ω| ≤
        √((pullCountIco H (stage1Horizon K H) n b ω : ℝ) * Real.log (H : ℝ)))
    (hcomp : ∀ b : Fin K,
      ∑ h ∈ Finset.Icc (stage1Horizon K H + 1) H,
          (trajTrust E H h ω - complianceBit (trajChi H h ω)) *
            (if trajPm H h ω = b then (1 : ℝ) else 0) ≤
        max (3 * Real.log (H : ℝ))
          (√(3 * (((stage1Horizon K H : ℝ) + 2) * Real.log (H : ℝ)) * Real.log (H : ℝ)))) :
    stage2PmRegret E.toTrustAwareMAB (fun h ↦ trajPm H h ω) (stage1Horizon K H) H ≤
      17 * √((K : ℝ) * (H : ℝ) * Real.log (H : ℝ)) +
        21 * (K : ℝ) ^ 3 * (Real.log (H : ℝ)) ^ 2 := by
  set H₀ := stage1Horizon K H
  set L : ℝ := Real.log (H : ℝ)
  have hL : (1 / 2 : ℝ) ≤ L := half_le_log_nat hH
  have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hK_pos : (0 : ℝ) < K := by linarith
  have hK2 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have h1_le_K2L2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 * L ^ 2 := by nlinarith
  have hbonus := stage2_freedman_bonus_le hK hH
  let T_pm : Fin K → ℝ := fun a ↦
    ∑ h ∈ Finset.Icc (H₀ + 1) H,
      trajTrust E H h ω * (if trajPm H h ω = a then (1 : ℝ) else 0)
  have hT_nn : ∀ a : Fin K, 0 ≤ T_pm a := fun a ↦
    Finset.sum_nonneg fun h _ ↦ by
      rw [trajTrust_def]
      refine mul_nonneg (trustLevel_nonneg E.trustSet _ h) ?_
      split_ifs <;> norm_num
  have hdecomp :
      stage2PmRegret E.toTrustAwareMAB (fun h ↦ trajPm H h ω) H₀ H =
        ∑ a : Fin K, E.suboptGap a * T_pm a := by
    rw [stage2PmRegret_def]
    simp_rw [T_pm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← trajTrust_def]
    have h1 :
        (∑ a : Fin K, E.suboptGap a *
            (trajTrust E H h ω * if trajPm H h ω = a then (1 : ℝ) else 0)) =
          ∑ a : Fin K, if trajPm H h ω = a then trajTrust E H h ω * E.suboptGap a else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
    rw [h1, Finset.sum_ite_eq]
    simp
  have hsum_T : ∑ a : Fin K, T_pm a ≤ (H : ℝ) := by
    dsimp only [T_pm]
    rw [Finset.sum_comm]
    calc ∑ h ∈ Finset.Icc (H₀ + 1) H,
            ∑ a : Fin K, trajTrust E H h ω * (if trajPm H h ω = a then (1 : ℝ) else 0)
        = ∑ h ∈ Finset.Icc (H₀ + 1) H, trajTrust E H h ω := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_ite_eq]
          simp
      _ ≤ ∑ _h ∈ Finset.Icc (H₀ + 1) H, (1 : ℝ) :=
          Finset.sum_le_sum fun h _ ↦ by
            rw [trajTrust_def]; exact trustLevel_le_one E.trustSet _ h
      _ = ((H - H₀ : ℕ) : ℝ) := by simp [Nat.card_Icc]
      _ ≤ (H : ℝ) := Nat.cast_le.mpr (Nat.sub_le H H₀)
  have hT_ub : ∀ a : Fin K, 0 < E.suboptGap a →
      T_pm a ≤ 16 * L / (E.suboptGap a) ^ 2 + 21 * (K : ℝ) ^ 2 * L ^ 2 := by
    intro a hgap
    have hchi_le := sum_stage2_compliant_pull_le hH hH₀ hopt hest hmax hconc hgap
    have hceil_le :
        (Nat.ceil (16 * L / (E.suboptGap a) ^ 2) : ℝ) ≤ 16 * L / (E.suboptGap a) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hdiff := hcomp a
    have hsplit :
        T_pm a - ∑ h ∈ Finset.Icc (H₀ + 1) H,
            complianceBit (trajChi H h ω) * (if trajPm H h ω = a then (1 : ℝ) else 0) =
          ∑ h ∈ Finset.Icc (H₀ + 1) H,
            (trajTrust E H h ω - complianceBit (trajChi H h ω)) *
              (if trajPm H h ω = a then (1 : ℝ) else 0) := by
      dsimp only [T_pm]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  set Δ : ℝ := √((K : ℝ) * L / (H : ℝ))
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have hterm : ∀ a : Fin K,
      E.suboptGap a * T_pm a ≤ Δ * T_pm a + (16 * L / Δ + 21 * (K : ℝ) ^ 2 * L ^ 2) := by
    intro a
    by_cases hle : E.suboptGap a ≤ Δ
    · have h1 : E.suboptGap a * T_pm a ≤ Δ * T_pm a :=
        mul_le_mul_of_nonneg_right hle (hT_nn a)
      have h2 : 0 ≤ 16 * L / Δ + 21 * (K : ℝ) ^ 2 * L ^ 2 := by positivity
      linarith
    · have hgt : Δ < E.suboptGap a := not_le.mp hle
      have hgap_pos : 0 < E.suboptGap a := hΔ_pos.trans hgt
      have hmul := mul_le_mul_of_nonneg_left (hT_ub a hgap_pos) hgap_pos.le
      have h1 : E.suboptGap a * (16 * L / (E.suboptGap a) ^ 2) = 16 * L / E.suboptGap a := by
        field_simp [hgap_pos.ne']
      have h2 : 16 * L / E.suboptGap a ≤ 16 * L / Δ :=
        div_le_div_of_nonneg_left (by positivity) hΔ_pos hgt.le
      have h3 : E.suboptGap a * (21 * (K : ℝ) ^ 2 * L ^ 2) ≤ 21 * (K : ℝ) ^ 2 * L ^ 2 :=
        mul_le_of_le_one_left (by positivity) (E.suboptGap_le_one a)
      have h4 : 0 ≤ Δ * T_pm a := mul_nonneg hΔ_pos.le (hT_nn a)
      linarith [show E.suboptGap a * (16 * L / (E.suboptGap a) ^ 2 + 21 * (K : ℝ) ^ 2 * L ^ 2) =
        E.suboptGap a * (16 * L / (E.suboptGap a) ^ 2) +
          E.suboptGap a * (21 * (K : ℝ) ^ 2 * L ^ 2) by ring]
  have hΔH : Δ * (H : ℝ) = √((K : ℝ) * (H : ℝ) * L) := by
    have hH_sq : (H : ℝ) = √((H : ℝ) ^ 2) := (Real.sqrt_sq hH_pos.le).symm
    conv_lhs => rw [hH_sq]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hH_pos.ne']
  have hKL_div_Δ : (K : ℝ) * L / Δ = √((K : ℝ) * (H : ℝ) * L) := by
    rw [div_eq_iff hΔ_pos.ne']
    dsimp only [Δ]
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : ((K : ℝ) * (H : ℝ) * L) * ((K : ℝ) * L / (H : ℝ)) = ((K : ℝ) * L) ^ 2 := by
      field_simp [hH_pos.ne']
    rw [hprod, Real.sqrt_sq (by positivity)]
  rw [hdecomp]
  calc ∑ a : Fin K, E.suboptGap a * T_pm a
      ≤ ∑ a : Fin K, (Δ * T_pm a + (16 * L / Δ + 21 * (K : ℝ) ^ 2 * L ^ 2)) :=
        Finset.sum_le_sum fun a _ ↦ hterm a
    _ = Δ * (∑ a : Fin K, T_pm a) + (K : ℝ) * (16 * L / Δ + 21 * (K : ℝ) ^ 2 * L ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ Δ * (H : ℝ) + (K : ℝ) * (16 * L / Δ + 21 * (K : ℝ) ^ 2 * L ^ 2) := by
        gcongr
    _ = Δ * (H : ℝ) + 16 * ((K : ℝ) * L / Δ) + 21 * (K : ℝ) ^ 3 * L ^ 2 := by ring
    _ = 17 * √((K : ℝ) * (H : ℝ) * L) + 21 * (K : ℝ) ^ 3 * L ^ 2 := by
        rw [hΔH, hKL_div_Δ]; ring

end Stage2UCBAndPmRegret

/-! ### Minimax regret upper bound and $H = 1$ counterexample -/

section RegretUpperBoundAndErrata

private lemma integral_le_add_mul_measureReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) {B M : ℝ} (hB : 0 ≤ B)
    (hM : ∀ ω, f ω ≤ M) (Bad : Set Ω) (hgood : ∀ ω, ω ∉ Bad → f ω ≤ B) :
    ∫ ω, f ω ∂μ ≤ B + M * μ.real Bad := by
  let S : Set Ω := toMeasurable μ Bad
  have hS_meas : MeasurableSet S := measurableSet_toMeasurable μ Bad
  have hpt : ∀ ω, f ω ≤ B + S.indicator (fun _ ↦ M) ω := fun ω ↦ by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      linarith [hM ω]
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact hgood ω fun hbad ↦ hω (subset_toMeasurable μ Bad hbad)
  have hint_rhs : Integrable (fun ω ↦ B + S.indicator (fun _ ↦ M) ω) μ :=
    (integrable_const B).add ((integrable_const M).indicator hS_meas)
  calc ∫ ω, f ω ∂μ
      ≤ ∫ ω, (B + S.indicator (fun _ ↦ M) ω) ∂μ := integral_mono hf hint_rhs hpt
    _ = (∫ _, B ∂μ) + ∫ ω, S.indicator (fun _ ↦ M) ω ∂μ :=
        integral_add (integrable_const B) ((integrable_const M).indicator hS_meas)
    _ = B + M * μ.real S := by
        rw [integral_const, probReal_univ, one_smul, integral_indicator hS_meas,
          setIntegral_const, smul_eq_mul, mul_comm]
    _ = B + M * μ.real Bad := by
        rw [measureReal_def, measureReal_def, measure_toMeasurable]

section UpperBounds

variable {K : ℕ} [NeZero K]

private lemma integrable_condExpectedRegret_trajPm (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) (H : ℕ) :
    Integrable (fun ω ↦ condExpectedRegret E.toTrustAwareMAB (fun h ↦ trajPm H h ω) H)
      (banditTrajMeasure E pol H) := by
  have hm : Measurable (fun ω : BanditHist K H ↦
      condExpectedRegret E.toTrustAwareMAB (fun h ↦ trajPm H h ω) H) := by
    simp_rw [condExpectedRegret_def, ← trajTrust_def E H]
    refine Finset.measurable_sum (Finset.Icc 1 H) fun h _ ↦ ?_
    exact ((measurable_trajTrust E H h).mul
      ((measurable_of_finite E.suboptGap).comp (measurable_trajPm H h))).add
      ((measurable_const.sub (measurable_trajTrust E H h)).mul_const _)
  refine Integrable.of_bound hm.aestronglyMeasurable H ?_
  filter_upwards with ω
  have hmem := condExpectedRegret_mem_Icc E.toTrustAwareMAB (fun h ↦ trajPm H h ω) H
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

/-- The problem class `{E : TrustAwareBanditEnv K // E.InClass T π_own}` is nonempty if and only if
the trust set `T` is nonempty. -/
theorem nonempty_subtype_inClass_iff (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) :
    Nonempty {E : TrustAwareBanditEnv K // E.InClass T π_own} ↔ T.Nonempty := by
  constructor
  · rintro ⟨E, hE⟩
    obtain ⟨rfl, _, hopt⟩ := (TrustAwareMAB.inClass_iff _ _ _).mp hE
    exact E.trustSet_nonempty_of_hasOptimalTrustArm hopt
  · rintro ⟨k₀, hk₀⟩
    let M : TrustAwareMAB K :=
      { rewardMean := fun _ ↦ 1
        rewardMean_nonneg := fun _ ↦ zero_le_one
        rewardMean_le_one := fun _ ↦ le_rfl
        trustSet := T
        ownPolicy := π_own }
    have hopt_eq : M.optReward = 1 :=
      le_antisymm M.optReward_le_one (M.rewardMean_le_optReward k₀)
    refine ⟨⟨M.bernoulliEnv, ?_⟩⟩
    rw [TrustAwareMAB.bernoulliEnv_toTrustAwareMAB, TrustAwareMAB.inClass_iff,
      TrustAwareMAB.hasOptimalTrustArm_iff]
    exact ⟨rfl, rfl, ⟨k₀, hk₀, hopt_eq.symm⟩⟩

/-- Expected regret upper bound for `trustAwareUCBPolicy K H`: for all `2 ≤ K`, `2 ≤ H`, and
every environment `E : TrustAwareBanditEnv K` satisfying `E.HasOptimalTrustArm`,
`expectedRegret E (trustAwareUCBPolicy K H) H ≤
trustAwareUCBConst1 * √((K : ℝ) * (H : ℝ) * Real.log (H : ℝ)) +
trustAwareUCBConst2 * (K : ℝ) ^ 4 * (Real.log (H : ℝ)) ^ 2`. -/
theorem trustAwareUCB_expectedRegret_upper_bound (hK : 2 ≤ K) {H : ℕ} (hH : 2 ≤ H)
    (E : TrustAwareBanditEnv K) (hopt : E.HasOptimalTrustArm) :
    expectedRegret E (trustAwareUCBPolicy K H) H ≤
      trustAwareUCBConst1 * √((K : ℝ) * (H : ℝ) * Real.log (H : ℝ)) +
        trustAwareUCBConst2 * (K : ℝ) ^ 4 * (Real.log (H : ℝ)) ^ 2 := by
  rw [trustAwareUCBConst1_def, trustAwareUCBConst2_def]
  set H₀ := stage1Horizon K H
  set L : ℝ := Real.log (H : ℝ)
  have hL : (1 / 2 : ℝ) ≤ L := half_le_log_nat hH
  have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨_, hH₀2_le, hH₀_sq⟩ := stage1Horizon_real_bounds hK hH
  by_cases hH₀ : H₀ ≤ H
  · let pol := trustAwareUCBPolicy K H
    let μ := banditTrajMeasure E pol H
    have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    set v : ℝ := ((H₀ : ℝ) + 2) * L
    have hv_pos : 0 < v := by dsimp [v]; positivity
    have hδ_mem : (1 / (H : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one hH_pos]
      exact_mod_cast (by omega : 1 < H)
    let Bad_argmax : Set (BanditHist K H) :=
      {ω | ¬ ∀ (s : ℕ) (hs : s < H),
        trajPm H (s + 1) ω ∈
          argmaxSet (trustAwareUCBCand H s (obsPrefix (prefixProj H s hs.le ω)))
            (trustAwareUCBCand_nonempty H s (obsPrefix (prefixProj H s hs.le ω)))
            (fun a ↦ stage2UCBScore H H₀ (obsPrefix (prefixProj H s hs.le ω)) a)}
    let Bad_ts : Set (BanditHist K H) :=
      {ω | estTrustSet H (obsPrefix (prefixProj H H le_rfl ω)) ≠ E.trustSet}
    let Bad_rew : Set (BanditHist K H) :=
      {ω | ∃ a : Fin K, ∃ n ∈ Finset.Icc H₀ H,
        √((pullCountIco H H₀ n a ω : ℝ) * L) < |rewardDevSum E H H₀ n a ω|}
    let Bad_comp : Set (BanditHist K H) :=
      ⋃ a : Fin K, {ω |
        max (3 * Real.log (1 / (1 / (H : ℝ)))) (√(3 * v * Real.log (1 / (1 / (H : ℝ))))) <
          ∑ h ∈ Finset.Icc (H₀ + 1) H,
            (trajTrust E H h ω - complianceBit (trajChi H h ω)) *
              (if trajPm H h ω = a then (1 : ℝ) else 0) ∧
        ∑ h ∈ Finset.Icc (H₀ + 1) H, (1 - trajTrust E H h ω) ≤ v}
    let Bad : Set (BanditHist K H) := Bad_argmax ∪ Bad_ts ∪ Bad_rew ∪ Bad_comp
    have hp_argmax : μ.real Bad_argmax = 0 := by
      have h0 : μ Bad_argmax = 0 := ae_iff.mp (ae_forall_trajPm_mem_argmaxSet_trustAwareUCB E H)
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    have hp_ts : μ.real Bad_ts ≤ (K : ℝ) / (H : ℝ) :=
      prob_estimatedTrustSet_ne_le E hK hH hH₀
    have hp_rew : μ.real Bad_rew ≤ 2 * (K : ℝ) / (H : ℝ) :=
      prob_exists_abs_rewardDevSum_gt_log_le E pol hH
    have hp_comp : μ.real Bad_comp ≤ (K : ℝ) / (H : ℝ) := by
      calc μ.real Bad_comp
          ≤ ∑ a : Fin K, μ.real {ω |
              max (3 * Real.log (1 / (1 / (H : ℝ))))
                (√(3 * v * Real.log (1 / (1 / (H : ℝ))))) <
                ∑ h ∈ Finset.Icc (H₀ + 1) H,
                  (trajTrust E H h ω - complianceBit (trajChi H h ω)) *
                    (if trajPm H h ω = a then (1 : ℝ) else 0) ∧
              ∑ h ∈ Finset.Icc (H₀ + 1) H, (1 - trajTrust E H h ω) ≤ v} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _a : Fin K, (1 / (H : ℝ)) :=
            Finset.sum_le_sum fun a _ ↦
              prob_stage2_compliance_lower_tail E pol le_rfl a hv_pos hδ_mem
        _ = (K : ℝ) / (H : ℝ) := by simp [div_eq_mul_inv]
    have hp_bad : μ.real Bad ≤ 4 * (K : ℝ) / (H : ℝ) := by
      have hu1 := measureReal_union_le (μ := μ) (Bad_argmax ∪ Bad_ts ∪ Bad_rew) Bad_comp
      have hu2 := measureReal_union_le (μ := μ) (Bad_argmax ∪ Bad_ts) Bad_rew
      have hu3 := measureReal_union_le (μ := μ) Bad_argmax Bad_ts
      have hsum4 :
          (K : ℝ) / (H : ℝ) + 2 * (K : ℝ) / (H : ℝ) + (K : ℝ) / (H : ℝ) =
            4 * (K : ℝ) / (H : ℝ) := by ring
      linarith
    set B_good : ℝ := 17 * √((K : ℝ) * (H : ℝ) * L) + 198 * (K : ℝ) ^ 4 * L ^ 2
    have hgood : ∀ ω, ω ∉ Bad →
        condExpectedRegret E.toTrustAwareMAB (fun h ↦ trajPm H h ω) H ≤ B_good := by
      intro ω hnot_bad
      have hmax : ∀ (s : ℕ) (hs : s < H),
          trajPm H (s + 1) ω ∈
            argmaxSet (trustAwareUCBCand H s (obsPrefix (prefixProj H s hs.le ω)))
              (trustAwareUCBCand_nonempty H s (obsPrefix (prefixProj H s hs.le ω)))
              (fun a ↦ stage2UCBScore H H₀ (obsPrefix (prefixProj H s hs.le ω)) a) := by
        by_contra hn
        exact hnot_bad (Or.inl (Or.inl (Or.inl hn)))
      have hest : estTrustSet H (obsPrefix (prefixProj H H le_rfl ω)) = E.trustSet := by
        by_contra hn
        exact hnot_bad (Or.inl (Or.inl (Or.inr hn)))
      have hconc : ∀ b : Fin K, ∀ n ∈ Finset.Icc H₀ H,
          |rewardDevSum E H H₀ n b ω| ≤ √((pullCountIco H H₀ n b ω : ℝ) * L) := by
        intro b n hn
        by_contra hgt
        exact hnot_bad (Or.inl (Or.inr ⟨b, n, hn, not_le.mp hgt⟩))
      have hv_sum : ∑ h ∈ Finset.Icc (H₀ + 1) H, (1 - trajTrust E H h ω) ≤ v :=
        sum_stage2_one_sub_trajTrust_le hH hH₀ hopt hest hmax
      have hcomp_ok : ∀ b : Fin K,
          ∑ h ∈ Finset.Icc (H₀ + 1) H,
              (trajTrust E H h ω - complianceBit (trajChi H h ω)) *
                (if trajPm H h ω = b then (1 : ℝ) else 0) ≤
            max (3 * L) (√(3 * (((H₀ : ℝ) + 2) * L) * L)) := by
        intro b
        by_contra hgt
        refine hnot_bad (Or.inr (Set.mem_iUnion.mpr ⟨b, ?_, hv_sum⟩))
        rw [one_div_one_div]
        exact not_le.mp hgt
      rw [condExpectedRegret_eq_stage1_add_stage2Pm_add_stage2Own E.toTrustAwareMAB _ hH₀]
      have hst1 : condExpectedRegret E.toTrustAwareMAB (fun h ↦ trajPm H h ω) H₀ ≤
          124 * (K : ℝ) ^ 4 * L ^ 2 :=
        (condExpectedRegret_stage1_le E.toTrustAwareMAB _ H₀).trans hH₀_sq
      have hst2_pm :
          stage2PmRegret E.toTrustAwareMAB (fun h ↦ trajPm H h ω) H₀ H ≤
            17 * √((K : ℝ) * (H : ℝ) * L) + 21 * (K : ℝ) ^ 3 * L ^ 2 :=
        stage2PmRegret_le_on_goodEvent hK hH hH₀ hopt hest hmax hconc hcomp_ok
      have hK3_le_K4 : 21 * (K : ℝ) ^ 3 * L ^ 2 ≤ 11 * (K : ℝ) ^ 4 * L ^ 2 := by
        have h2K3 : 2 * (K : ℝ) ^ 3 ≤ (K : ℝ) ^ 4 := by
          have hmul := mul_le_mul_of_nonneg_right hK_real (by positivity : 0 ≤ (K : ℝ) ^ 3)
          linarith [show (K : ℝ) * (K : ℝ) ^ 3 = (K : ℝ) ^ 4 by ring]
        nlinarith [show (0 : ℝ) ≤ (K : ℝ) ^ 3 * L ^ 2 by positivity]
      have hL_nn : 0 ≤ Real.log (H : ℝ) := by dsimp [L] at hL; linarith
      have hst2_own :
          stage2OwnRegret E.toTrustAwareMAB (fun h ↦ trajPm H h ω) H₀ H ≤
            63 * (K : ℝ) ^ 4 * L ^ 2 := by
        have hown := (stage2OwnRegret_le_mul_log hH hH₀ hopt hest hmax).trans
          (mul_le_mul_of_nonneg_right hH₀2_le hL_nn)
        exact hown.trans_eq (by dsimp [L]; ring)
      dsimp only [B_good]
      linarith
    rw [expectedRegret_eq_integral_condExpectedRegret]
    have hint := integral_le_add_mul_measureReal
      (integrable_condExpectedRegret_trajPm E pol H)
      (by dsimp only [B_good]; positivity)
      (fun ω ↦ (condExpectedRegret_mem_Icc E.toTrustAwareMAB _ H).2) Bad hgood
    have hfail_le : (H : ℝ) * μ.real Bad ≤ 4 * (K : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hp_bad hH_pos.le
      calc (H : ℝ) * μ.real Bad
          ≤ (H : ℝ) * (4 * (K : ℝ) / (H : ℝ)) := hmul
        _ = 4 * (K : ℝ) := by field_simp [hH_pos.ne']
    have h4K_le : 4 * (K : ℝ) ≤ 2 * (K : ℝ) ^ 4 * L ^ 2 := by
      have hK3 : (8 : ℝ) ≤ (K : ℝ) ^ 3 := by
        simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
          pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK_real 3
      have hK3L2 : (2 : ℝ) ≤ (K : ℝ) ^ 3 * L ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hK3L2 (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
      linarith [show 2 * (K : ℝ) * ((K : ℝ) ^ 3 * L ^ 2) = 2 * (K : ℝ) ^ 4 * L ^ 2 by ring]
    dsimp only [B_good] at hint
    linarith
  · have hH_le_H₀ : (H : ℝ) ≤ (H₀ : ℝ) := Nat.cast_le.mpr (by omega)
    have hreg := (expectedRegret_le_horizon E (trustAwareUCBPolicy K H) H).trans
      (hH_le_H₀.trans hH₀_sq)
    have hsqrt_nn : 0 ≤ 17 * √((K : ℝ) * (H : ℝ) * L) := by positivity
    have hK4L2_nn : 0 ≤ (K : ℝ) ^ 4 * L ^ 2 := by positivity
    linarith

/-- Supremum expected regret upper bound for `trustAwareUCBPolicy K H` over any nonempty problem
class `{E : TrustAwareBanditEnv K // E.InClass T π_own}` (`2 ≤ K`, `2 ≤ H`). -/
theorem trustAwareUCB_inClass_iSup_expectedRegret_upper_bound
    (hK : 2 ≤ K) {H : ℕ} (hH : 2 ≤ H) {T : Finset (Fin K)} (hT : T.Nonempty)
    (π_own : ℕ → PMF (Fin K)) :
    (⨆ E : {E : TrustAwareBanditEnv K // E.InClass T π_own},
        expectedRegret E.1 (trustAwareUCBPolicy K H) H) ≤
      trustAwareUCBConst1 * √((K : ℝ) * (H : ℝ) * Real.log (H : ℝ)) +
        trustAwareUCBConst2 * (K : ℝ) ^ 4 * (Real.log (H : ℝ)) ^ 2 := by
  have : Nonempty {E : TrustAwareBanditEnv K // E.InClass T π_own} :=
    (nonempty_subtype_inClass_iff T π_own).mpr hT
  exact ciSup_le fun E ↦
    trustAwareUCB_expectedRegret_upper_bound hK hH E.1
      ((TrustAwareMAB.inClass_iff _ _ _).mp E.2).2.2

/-- Uniform supremum expected regret upper bound for `trustAwareUCBPolicy K H` across all
environments satisfying `HasOptimalTrustArm` (`2 ≤ K`, `2 ≤ H`). -/
theorem trustAwareUCB_iSup_expectedRegret_upper_bound
    (hK : 2 ≤ K) {H : ℕ} (hH : 2 ≤ H) :
    (⨆ E : {E : TrustAwareBanditEnv K // E.HasOptimalTrustArm},
        expectedRegret E.1 (trustAwareUCBPolicy K H) H) ≤
      trustAwareUCBConst1 * √((K : ℝ) * (H : ℝ) * Real.log (H : ℝ)) +
        trustAwareUCBConst2 * (K : ℝ) ^ 4 * (Real.log (H : ℝ)) ^ 2 :=
  ciSup_le fun E ↦ trustAwareUCB_expectedRegret_upper_bound hK hH E.1 E.2

/-- All-horizon (`1 ≤ H`) expected regret upper bound for `trustAwareUCBPolicy K H`, replacing
`Real.log (H : ℝ)` by `max 1 (Real.log (H : ℝ))`. -/
theorem trustAwareUCB_expectedRegret_upper_bound_max_log
    (hK : 2 ≤ K) {H : ℕ} (hH : 1 ≤ H) (E : TrustAwareBanditEnv K)
    (hopt : E.HasOptimalTrustArm) :
    expectedRegret E (trustAwareUCBPolicy K H) H ≤
      trustAwareUCBConst1 * √((K : ℝ) * (H : ℝ) * max 1 (Real.log (H : ℝ))) +
        trustAwareUCBConst2 * (K : ℝ) ^ 4 * (max 1 (Real.log (H : ℝ))) ^ 2 := by
  rcases eq_or_lt_of_le hH with rfl | hH2
  · have hreg : expectedRegret E (trustAwareUCBPolicy K 1) 1 ≤ 1 := by
      simpa using expectedRegret_le_horizon E (trustAwareUCBPolicy K 1) 1
    have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hK4 : (16 : ℝ) ≤ (K : ℝ) ^ 4 := by
      simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK_real 4
    have hmax1 : max (1 : ℝ) (Real.log (1 : ℝ)) = 1 := by simp
    rw [trustAwareUCBConst1_def, trustAwareUCBConst2_def, Nat.cast_one, hmax1]
    have hsqrt_nn : 0 ≤ 17 * √((K : ℝ) * 1 * 1) := by positivity
    linarith
  · have hub := trustAwareUCB_expectedRegret_upper_bound hK hH2 E hopt
    have hlog_nn : 0 ≤ Real.log (H : ℝ) := by linarith [half_le_log_nat hH2]
    have hle_max : Real.log (H : ℝ) ≤ max 1 (Real.log (H : ℝ)) := le_max_right 1 _
    have h1 : trustAwareUCBConst1 * √((K : ℝ) * (H : ℝ) * Real.log (H : ℝ)) ≤
        trustAwareUCBConst1 * √((K : ℝ) * (H : ℝ) * max 1 (Real.log (H : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle_max (by positivity)))
        trustAwareUCBConst1_pos.le
    have h2 : trustAwareUCBConst2 * (K : ℝ) ^ 4 * (Real.log (H : ℝ)) ^ 2 ≤
        trustAwareUCBConst2 * (K : ℝ) ^ 4 * (max 1 (Real.log (H : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hle_max 2)
        (mul_nonneg trustAwareUCBConst2_pos.le (by positivity))
    linarith

/-- All-horizon (`1 ≤ H`) supremum expected regret upper bound over any nonempty problem class
`{E : TrustAwareBanditEnv K // E.InClass T π_own}`. -/
theorem trustAwareUCB_inClass_iSup_expectedRegret_upper_bound_max_log
    (hK : 2 ≤ K) {H : ℕ} (hH : 1 ≤ H) {T : Finset (Fin K)} (hT : T.Nonempty)
    (π_own : ℕ → PMF (Fin K)) :
    (⨆ E : {E : TrustAwareBanditEnv K // E.InClass T π_own},
        expectedRegret E.1 (trustAwareUCBPolicy K H) H) ≤
      trustAwareUCBConst1 * √((K : ℝ) * (H : ℝ) * max 1 (Real.log (H : ℝ))) +
        trustAwareUCBConst2 * (K : ℝ) ^ 4 * (max 1 (Real.log (H : ℝ))) ^ 2 := by
  have : Nonempty {E : TrustAwareBanditEnv K // E.InClass T π_own} :=
    (nonempty_subtype_inClass_iff T π_own).mpr hT
  exact ciSup_le fun E ↦
    trustAwareUCB_expectedRegret_upper_bound_max_log hK hH E.1
      ((TrustAwareMAB.inClass_iff _ _ _).mp E.2).2.2

/-- Counterexample trust-aware MAB instance for `H = 1` (`2 ≤ K`): arm `⟨1, hK⟩` has mean reward
`1` and forms the singleton trust set `{⟨1, hK⟩}`, all other arms have mean reward `0`, and the
implementer's own policy deterministically selects arm `0`. -/
def horizonOneCounterexampleMAB (hK : 2 ≤ K) : TrustAwareMAB K where
  rewardMean k := if k = ⟨1, hK⟩ then 1 else 0
  rewardMean_nonneg k := by split_ifs <;> norm_num
  rewardMean_le_one k := by split_ifs <;> norm_num
  trustSet := {⟨1, hK⟩}
  ownPolicy _ := PMF.pure 0

/-- Canonical Bernoulli bandit environment realizing `horizonOneCounterexampleMAB hK`. -/
def horizonOneCounterexampleEnv (hK : 2 ≤ K) : TrustAwareBanditEnv K :=
  (horizonOneCounterexampleMAB hK).bernoulliEnv

/-- Definitional unfolding of `horizonOneCounterexampleMAB`. -/
theorem horizonOneCounterexampleMAB_def (hK : 2 ≤ K) :
    horizonOneCounterexampleMAB hK =
      { rewardMean := fun k ↦ if k = ⟨1, hK⟩ then 1 else 0
        rewardMean_nonneg := fun k ↦ by split_ifs <;> norm_num
        rewardMean_le_one := fun k ↦ by split_ifs <;> norm_num
        trustSet := {⟨1, hK⟩}
        ownPolicy := fun _ ↦ PMF.pure 0 } := by rfl

/-- Definitional unfolding of `horizonOneCounterexampleEnv`. -/
theorem horizonOneCounterexampleEnv_def (hK : 2 ≤ K) :
    horizonOneCounterexampleEnv hK = (horizonOneCounterexampleMAB hK).bernoulliEnv := by rfl

/-- `horizonOneCounterexampleEnv hK` belongs to `InClass {⟨1, hK⟩} (fun _ ↦ PMF.pure 0)` and in
particular satisfies `HasOptimalTrustArm`. -/
theorem horizonOneCounterexampleEnv_inClass (hK : 2 ≤ K) :
    (horizonOneCounterexampleEnv hK).InClass {⟨1, hK⟩} (fun _ ↦ PMF.pure 0) := by
  rw [horizonOneCounterexampleEnv_def, TrustAwareMAB.bernoulliEnv_toTrustAwareMAB,
    TrustAwareMAB.inClass_iff, TrustAwareMAB.hasOptimalTrustArm_iff]
  have hopt : (horizonOneCounterexampleMAB hK).optReward = 1 :=
    le_antisymm (horizonOneCounterexampleMAB hK).optReward_le_one
      (by simpa [horizonOneCounterexampleMAB] using
        (horizonOneCounterexampleMAB hK).rewardMean_le_optReward ⟨1, hK⟩)
  refine ⟨rfl, rfl, ⟨⟨1, hK⟩, Finset.mem_singleton_self _, ?_⟩⟩
  rw [hopt]
  change (if (⟨1, hK⟩ : Fin K) = ⟨1, hK⟩ then (1 : ℝ) else 0) = 1
  simp

/-- Under `horizonOneCounterexampleEnv hK`, EVERY admissible causal policy `pol` incurs expected
regret at least `1 / 2` at horizon `H = 1`. -/
theorem half_le_expectedRegret_horizonOneCounterexampleEnv (hK : 2 ≤ K)
    (pol : AdmissiblePolicy K) :
    (1 / 2 : ℝ) ≤ expectedRegret (horizonOneCounterexampleEnv hK) pol 1 := by
  let M := horizonOneCounterexampleMAB hK
  let E := horizonOneCounterexampleEnv hK
  have hopt : M.optReward = 1 :=
    le_antisymm M.optReward_le_one
      (by simpa [M, horizonOneCounterexampleMAB] using M.rewardMean_le_optReward ⟨1, hK⟩)
  have h0_ne : (0 : Fin K) ≠ ⟨1, hK⟩ := by
    intro heq
    have hval := congrArg Fin.val heq
    simp at hval
  have hown_rew : M.ownExpectedReward 1 = 0 := by
    rw [TrustAwareMAB.ownExpectedReward_def]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    change (PMF.pure (0 : Fin K) a).toReal * (if a = ⟨1, hK⟩ then (1 : ℝ) else 0) = 0
    by_cases ha : a = 0
    · subst ha; simp [h0_ne]
    · simp [PMF.pure_apply, ha]
  have hown_gap : M.ownGap 1 = 1 := by
    rw [TrustAwareMAB.ownGap_def, hopt, hown_rew, sub_zero]
  have hpt : ∀ ω : BanditHist K 1,
      (1 / 2 : ℝ) ≤ condExpectedRegret M (fun h ↦ trajPm 1 h ω) 1 := fun ω ↦ by
    have hle := ownRegret_le_condExpectedRegret M (fun h ↦ trajPm 1 h ω) 1
    have hown1 : ownRegret M (fun h ↦ trajPm 1 h ω) 1 = 1 / 2 := by
      rw [ownRegret_def, Finset.Icc_self, Finset.sum_singleton, trustLevel_one, hown_gap]
      norm_num
    linarith
  rw [expectedRegret_eq_integral_condExpectedRegret]
  have htoM : E.toTrustAwareMAB = M := by
    dsimp [E, M]
    rw [horizonOneCounterexampleEnv_def, TrustAwareMAB.bernoulliEnv_toTrustAwareMAB]
  have hint_M : Integrable (fun ω ↦ condExpectedRegret M (fun h ↦ trajPm 1 h ω) 1)
      (banditTrajMeasure E pol 1) := by
    simpa only [htoM] using integrable_condExpectedRegret_trajPm E pol 1
  rw [htoM]
  calc (1 / 2 : ℝ)
      = ∫ _ω, (1 / 2 : ℝ) ∂(banditTrajMeasure E pol 1) := by simp
    _ ≤ ∫ ω, condExpectedRegret M (fun h ↦ trajPm 1 h ω) 1 ∂(banditTrajMeasure E pol 1) :=
        integral_mono (integrable_const _) hint_M hpt

/-- Genuine-carrier counterexample at horizon `H = 1`: for every `C₁ C₂ : ℝ` and every `2 ≤ K`,
there exists a Bernoulli environment `E : TrustAwareBanditEnv K` satisfying `E.HasOptimalTrustArm`
such that for EVERY admissible causal policy `pol : AdmissiblePolicy K` (and in particular for
`trustAwareUCBPolicy K 1`),
`C₁ * √((K : ℝ) * (1 : ℝ) * Real.log (1 : ℝ)) + C₂ * (K : ℝ) ^ 4 * (Real.log (1 : ℝ)) ^ 2 <
expectedRegret E pol 1`. -/
theorem no_horizon_one_trustAwareUCB_upper_bound (C₁ C₂ : ℝ) (hK : 2 ≤ K) :
    ∃ E : TrustAwareBanditEnv K,
      E.HasOptimalTrustArm ∧
        ∀ pol : AdmissiblePolicy K,
          C₁ * √((K : ℝ) * (1 : ℝ) * Real.log (1 : ℝ)) +
              C₂ * (K : ℝ) ^ 4 * (Real.log (1 : ℝ)) ^ 2 <
            expectedRegret E pol 1 := by
  refine ⟨horizonOneCounterexampleEnv hK,
    ((TrustAwareMAB.inClass_iff _ _ _).mp (horizonOneCounterexampleEnv_inClass hK)).2.2,
    fun pol ↦ ?_⟩
  have h0 :
      C₁ * √((K : ℝ) * (1 : ℝ) * Real.log (1 : ℝ)) +
        C₂ * (K : ℝ) ^ 4 * (Real.log (1 : ℝ)) ^ 2 = 0 := by
    simp
  have hhalf := half_le_expectedRegret_horizonOneCounterexampleEnv hK pol
  linarith

/-- Supremum-form horizon-`1` disproof for `trustAwareUCBPolicy K 1`: for every `C₁ C₂ : ℝ` and
`2 ≤ K`, the worst-case expected regret over `InClass {⟨1, hK⟩} (fun _ ↦ PMF.pure 0)` at `H = 1`
strictly exceeds `C₁ * √(K * 1 * log 1) + C₂ * K^4 * (log 1)^2`. -/
theorem no_horizon_one_trustAwareUCB_iSup_upper_bound (C₁ C₂ : ℝ) (hK : 2 ≤ K) :
    C₁ * √((K : ℝ) * (1 : ℝ) * Real.log (1 : ℝ)) +
        C₂ * (K : ℝ) ^ 4 * (Real.log (1 : ℝ)) ^ 2 <
      ⨆ E : {E : TrustAwareBanditEnv K // E.InClass {⟨1, hK⟩} (fun _ ↦ PMF.pure 0)},
        expectedRegret E.1 (trustAwareUCBPolicy K 1) 1 := by
  have h0 :
      C₁ * √((K : ℝ) * (1 : ℝ) * Real.log (1 : ℝ)) +
        C₂ * (K : ℝ) ^ 4 * (Real.log (1 : ℝ)) ^ 2 = 0 := by
    simp
  have hhalf := half_le_expectedRegret_horizonOneCounterexampleEnv hK (trustAwareUCBPolicy K 1)
  have hle_sup := le_ciSup
    (bddAbove_range_expectedRegret_inClass {⟨1, hK⟩} (fun _ ↦ PMF.pure 0)
      (trustAwareUCBPolicy K 1) 1)
    ⟨horizonOneCounterexampleEnv hK, horizonOneCounterexampleEnv_inClass hK⟩
  linarith

end UpperBounds

end RegretUpperBoundAndErrata

end Papers.arxiv_2410_03651

end
