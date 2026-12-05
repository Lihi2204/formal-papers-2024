module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changxiao Cai and Jiacheng Zhang, "Minimax-optimal trust-aware multi-armed bandits",
arXiv:2410.03651 (v1), https://arxiv.org/abs/2410.03651. Original paper copyright (c) 2024
Changxiao Cai and Jiacheng Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2410_03651.ConcentrationLemmas

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Problem Formulation and Regret Decomposition for Trust-Aware Multi-Armed Bandits

This module formalizes the problem formulation (Section 2, `problem.tex`) and the fundamental
regret decompositions (Section 4, `analysis.tex`, and Appendix B, `proof-ub.tex`) of Changxiao Cai
and Jiacheng Zhang, *"Minimax-optimal trust-aware multi-armed bandits"* (`arXiv:2410.03651v1`):

1. **Trust-aware multi-armed bandit instances (`problem.tex:10–93`)**:
   - `Papers.arxiv_2410_03651.TrustAwareMAB`: a $K$-armed bandit problem equipped with expected
     arm rewards $r : \mathrm{Fin}\,K \to [0, 1]$, an implementer trust set
     $\mathcal{T} \subseteq [K]$, and an implementer own policy
     $\pi^{\mathsf{own}}_h \in \Delta([K])$.
   - `Papers.arxiv_2410_03651.TrustAwareMAB.optReward`
     ($r^\star \coloneqq \max_{k \in [K]} r(k)$),
     `Papers.arxiv_2410_03651.TrustAwareMAB.suboptGap` ($\Delta(a) \coloneqq r^\star - r(a)$),
     `Papers.arxiv_2410_03651.TrustAwareMAB.ownExpectedReward`
     ($r^{\mathsf{own}}_h \coloneqq \mathbb{E}_{a \sim \pi^{\mathsf{own}}_h}[r(a)]$), and
     `Papers.arxiv_2410_03651.TrustAwareMAB.ownGap`
     ($\Delta^{\mathsf{own}}_h \coloneqq r^\star - r^{\mathsf{own}}_h$).
   - **Assumption 1 (`\label{asmp}`, `problem.tex:80–83`)**:
     `Papers.arxiv_2410_03651.TrustAwareMAB.HasOptimalTrustArm`
     ($\exists k \in \mathcal{T},\, r(k) = r^\star$) and the admissible problem class
     `Papers.arxiv_2410_03651.TrustAwareMAB.InClass` ($\Pi(K, \mathcal{T}, \pi^{\mathsf{own}})$,
     `problem.tex:92`).
2. **Decision implementation deviation (`\label{eq:dm-rc-relationship}`, `problem.tex:27–33`)**:
   - `Papers.arxiv_2410_03651.executedArm` and `Papers.arxiv_2410_03651.complianceBit`,
     modeling $a^{\mathsf{ac}}_h = a^{\mathsf{pm}}_h$ when $\chi_h = 1$ (`true`) and
     $a^{\mathsf{ac}}_h = a^{\mathsf{own}}_h$ when $\chi_h = 0$ (`false`).
3. **Dynamic trust update mechanism (`\label{eq:trust-update}`,
   `problem.tex:54–63`)**:
   - `Papers.arxiv_2410_03651.trustAlpha`, `Papers.arxiv_2410_03651.trustBeta`, and
     `Papers.arxiv_2410_03651.trustLevel` ($t_h = \alpha_h / (\alpha_h + \beta_h)$ with
     $\alpha_1 = \beta_1 = 1$), together with the closed-form identity Eq. (24)
     (`\label{eq:trust-update-rule}`, `proof-lb.tex:215`), the one-step recurrences Eq. (27)
     (`\label{eq:trust-expression-2}`, `proof-lb.tex:287`) and `proof-ub.tex:238`, and the
     telescoping trust-decay and trust-growth formulas (`proof-lb.tex:298`, `proof-ub.tex:242`).
4. **Regret decompositions (`\label{eq:regret-decomp}`, `analysis.tex:10–15, 72–77, 95–98`)**:
   - `Papers.arxiv_2410_03651.trajRegret`, `Papers.arxiv_2410_03651.pmRegret`,
     `Papers.arxiv_2410_03651.ownRegret`, `Papers.arxiv_2410_03651.condExpectedRegret`,
     `Papers.arxiv_2410_03651.stage1Regret`, `Papers.arxiv_2410_03651.stage2Regret`,
     `Papers.arxiv_2410_03651.stage2PmRegret`, and `Papers.arxiv_2410_03651.stage2OwnRegret`.

## Main declarations

* `Papers.arxiv_2410_03651.TrustAwareMAB`: canonical structure for a $K$-armed trust-aware
  bandit instance.
* `Papers.arxiv_2410_03651.TrustAwareMAB.optReward`,
  `Papers.arxiv_2410_03651.TrustAwareMAB.suboptGap`,
  `Papers.arxiv_2410_03651.TrustAwareMAB.ownExpectedReward`,
  `Papers.arxiv_2410_03651.TrustAwareMAB.ownGap`: optimal reward $r^\star$, arm suboptimality
  gaps $\Delta(a)$, own-policy expected rewards $r^{\mathsf{own}}_h$, and own-policy gaps
  $\Delta^{\mathsf{own}}_h$.
* `Papers.arxiv_2410_03651.TrustAwareMAB.HasOptimalTrustArm`,
  `Papers.arxiv_2410_03651.TrustAwareMAB.InClass`: Assumption 1 and the problem
  class $\Pi(K, \mathcal{T}, \pi^{\mathsf{own}})$.
* `Papers.arxiv_2410_03651.executedArm`, `Papers.arxiv_2410_03651.complianceBit`: decision
  implementation deviation Eq. (1).
* `Papers.arxiv_2410_03651.trustAlpha`, `Papers.arxiv_2410_03651.trustBeta`,
  `Papers.arxiv_2410_03651.trustLevel`: dynamic trust counts and trust level Eqs. (2)–(3).
* `Papers.arxiv_2410_03651.trustLevel_eq_div`,
  `Papers.arxiv_2410_03651.trustLevel_succ_rec`,
  `Papers.arxiv_2410_03651.one_sub_trustLevel_succ_rec`,
  `Papers.arxiv_2410_03651.trustLevel_eq_of_forall_notMem_Ico`,
  `Papers.arxiv_2410_03651.one_sub_trustLevel_eq_of_forall_mem_Ico`: closed-form and recurrence
  identities for the evolving trust level $t_h$.
* `Papers.arxiv_2410_03651.trajRegret`, `Papers.arxiv_2410_03651.pmRegret`,
  `Papers.arxiv_2410_03651.ownRegret`, `Papers.arxiv_2410_03651.condExpectedRegret`,
  `Papers.arxiv_2410_03651.condExpectedRegret_eq_pmRegret_add_ownRegret`,
  `Papers.arxiv_2410_03651.ownRegret_le_condExpectedRegret`: cumulative regret and Eq. (11).
* `Papers.arxiv_2410_03651.stage1Regret`, `Papers.arxiv_2410_03651.stage2Regret`,
  `Papers.arxiv_2410_03651.stage2PmRegret`, `Papers.arxiv_2410_03651.stage2OwnRegret`,
  `Papers.arxiv_2410_03651.trajRegret_eq_stage1Regret_add_stage2Regret`: two-stage regret
  splittings Eqs. (14) and (16).

## Source correspondence

* Section 2 (`\label{sec:problem}`, `problem.tex:10–104`):
  - Eq. (1) (`\label{eq:dm-rc-relationship}`, `problem.tex:27–33`):
    `Papers.arxiv_2410_03651.executedArm`, `Papers.arxiv_2410_03651.complianceBit`.
  - Eq. (2) (`\label{eq:trust-update}`, `problem.tex:54–56`):
    `Papers.arxiv_2410_03651.trustLevel`.
  - Eq. (3) (`\label{eq:alpha-beta}`, `problem.tex:59–63`):
    `Papers.arxiv_2410_03651.trustAlpha`, `Papers.arxiv_2410_03651.trustBeta`,
    `Papers.arxiv_2410_03651.trustAlpha_succ`, `Papers.arxiv_2410_03651.trustBeta_succ`.
  - Assumption 1 (`\label{asmp}`, `problem.tex:80–83`) and problem class
    $\Pi(K, \mathcal{T}, \pi^{\mathsf{own}})$ (`problem.tex:92`):
    `Papers.arxiv_2410_03651.TrustAwareMAB.HasOptimalTrustArm`,
    `Papers.arxiv_2410_03651.TrustAwareMAB.InClass`.
* Section 4 (`\label{sec:analysis}`, `analysis.tex`):
  - Eq. (11) (`\label{eq:regret-decomp}`, `analysis.tex:10–15`):
    `Papers.arxiv_2410_03651.condExpectedRegret_eq_pmRegret_add_ownRegret`.
  - Eq. (12) (`\label{eq:reg-lb-temp-UCB-fail}`, `analysis.tex:40–42`, and Eq. (19)
    `\label{eq: reg-lb-temp}`, `proof-lb.tex:54–56`):
    `Papers.arxiv_2410_03651.ownRegret_le_condExpectedRegret`.
  - Eq. (14) (`\label{equ:el+ta}`, `analysis.tex:72–77`):
    `Papers.arxiv_2410_03651.trajRegret_eq_stage1Regret_add_stage2Regret`.
  - Eq. (16) (`\label{eq:tarc+taown}`, `analysis.tex:95–98`):
    `Papers.arxiv_2410_03651.stage2CondExpectedRegret_eq_stage2PmRegret_add_stage2OwnRegret`.
* Appendix A & Appendix B trust identities (`proof-lb.tex:215, 287, 298`,
  `proof-ub.tex:238, 242`):
  `Papers.arxiv_2410_03651.trustLevel_eq_div`,
  `Papers.arxiv_2410_03651.trustLevel_succ_rec`,
  `Papers.arxiv_2410_03651.one_sub_trustLevel_succ_rec`,
  `Papers.arxiv_2410_03651.trustLevel_eq_of_forall_notMem_Ico`,
  `Papers.arxiv_2410_03651.one_sub_trustLevel_eq_of_forall_mem_Ico`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2410_03651

/-! ### Section 2: Trust-aware multi-armed bandit problem instances (`problem.tex:10–93`) -/

/-- A $K$-armed trust-aware multi-armed bandit instance (`problem.tex:10–93`), consisting of
expected arm rewards $r : \mathrm{Fin}\,K \to [0, 1]$, an implementer trust set
$\mathcal{T} \subseteq [K]$, and an implementer own policy $\pi^{\mathsf{own}}_h \in \Delta([K])$
at each step $h \in \mathbb{N}$. -/
@[ext]
structure TrustAwareMAB (K : ℕ) where
  /-- Expected reward $r(k) = \mathbb{E}[R_1(k)]$ of arm $k \in \mathrm{Fin}\,K$. -/
  rewardMean : Fin K → ℝ
  /-- Expected rewards are nonnegative: $0 \le r(k)$ for all $k \in \mathrm{Fin}\,K$. -/
  rewardMean_nonneg : ∀ k : Fin K, 0 ≤ rewardMean k
  /-- Expected rewards are bounded above by $1$: $r(k) \le 1$ for all $k \in \mathrm{Fin}\,K$. -/
  rewardMean_le_one : ∀ k : Fin K, rewardMean k ≤ 1
  /-- Implementer trust set $\mathcal{T} \subseteq \mathrm{Fin}\,K$ (`problem.tex:65`). -/
  trustSet : Finset (Fin K)
  /-- Implementer own policy $\pi^{\mathsf{own}}_h \in \Delta(\mathrm{Fin}\,K)$ at step $h$
  (`problem.tex:21`). -/
  ownPolicy : ℕ → PMF (Fin K)

namespace TrustAwareMAB

variable {K : ℕ}

/-- Every arm's expected reward lies in $[0, 1]$. -/
theorem rewardMean_mem_Icc (M : TrustAwareMAB K) (k : Fin K) :
    M.rewardMean k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨M.rewardMean_nonneg k, M.rewardMean_le_one k⟩

section NeZeroK

variable [NeZero K]

/-- Maximum expected reward $r^\star \coloneqq \max_{k \in [K]} r(k)$ (`problem.tex:12`). -/
def optReward (M : TrustAwareMAB K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty M.rewardMean

/-- Definitional unfolding of `optReward`. -/
theorem optReward_def (M : TrustAwareMAB K) :
    M.optReward = Finset.univ.sup' Finset.univ_nonempty M.rewardMean := by rfl

/-- The optimal expected reward $r^\star$ dominates the expected reward of every arm. -/
theorem rewardMean_le_optReward (M : TrustAwareMAB K) (k : Fin K) :
    M.rewardMean k ≤ M.optReward :=
  Finset.le_sup' M.rewardMean (Finset.mem_univ k)

/-- There exists an arm $a^\star \in \mathrm{Fin}\,K$ achieving $r(a^\star) = r^\star$. -/
theorem exists_rewardMean_eq_optReward (M : TrustAwareMAB K) :
    ∃ a : Fin K, M.rewardMean a = M.optReward := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty M.rewardMean
  exact ⟨a, ha.symm⟩

/-- The optimal expected reward $r^\star$ is nonnegative. -/
theorem optReward_nonneg (M : TrustAwareMAB K) : 0 ≤ M.optReward :=
  (M.rewardMean_nonneg 0).trans (M.rewardMean_le_optReward 0)

/-- The optimal expected reward $r^\star$ is at most $1$. -/
theorem optReward_le_one (M : TrustAwareMAB K) : M.optReward ≤ 1 :=
  Finset.sup'_le Finset.univ_nonempty M.rewardMean fun k _ ↦ M.rewardMean_le_one k

/-- The optimal expected reward $r^\star$ lies in $[0, 1]$. -/
theorem optReward_mem_Icc (M : TrustAwareMAB K) : M.optReward ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨M.optReward_nonneg, M.optReward_le_one⟩

/-- Suboptimality gap $\Delta(a) \coloneqq r^\star - r(a)$ of arm $a \in \mathrm{Fin}\,K$
(`proof-ub.tex:259`). -/
def suboptGap (M : TrustAwareMAB K) (a : Fin K) : ℝ :=
  M.optReward - M.rewardMean a

/-- Definitional unfolding of `suboptGap`. -/
theorem suboptGap_def (M : TrustAwareMAB K) (a : Fin K) :
    M.suboptGap a = M.optReward - M.rewardMean a := by rfl

/-- Every arm suboptimality gap $\Delta(a)$ is nonnegative. -/
theorem suboptGap_nonneg (M : TrustAwareMAB K) (a : Fin K) : 0 ≤ M.suboptGap a :=
  sub_nonneg.mpr (M.rewardMean_le_optReward a)

/-- Every arm suboptimality gap $\Delta(a)$ is at most $1$. -/
theorem suboptGap_le_one (M : TrustAwareMAB K) (a : Fin K) : M.suboptGap a ≤ 1 := by
  have h0 := M.rewardMean_nonneg a
  have h1 := M.optReward_le_one
  rw [suboptGap_def]
  linarith

/-- Every arm suboptimality gap $\Delta(a)$ lies in $[0, 1]$. -/
theorem suboptGap_mem_Icc (M : TrustAwareMAB K) (a : Fin K) :
    M.suboptGap a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨M.suboptGap_nonneg a, M.suboptGap_le_one a⟩

/-- An arm has zero suboptimality gap if and only if its expected reward equals $r^\star$. -/
@[simp, grind =]
theorem suboptGap_eq_zero_iff (M : TrustAwareMAB K) (a : Fin K) :
    M.suboptGap a = 0 ↔ M.rewardMean a = M.optReward := by
  rw [suboptGap_def, sub_eq_zero, eq_comm]

/-- An arm has strictly positive suboptimality gap if and only if $r(a) < r^\star$. -/
theorem suboptGap_pos_iff (M : TrustAwareMAB K) (a : Fin K) :
    0 < M.suboptGap a ↔ M.rewardMean a < M.optReward :=
  sub_pos

end NeZeroK

/-- Expected reward $r^{\mathsf{own}}_h \coloneqq \mathbb{E}_{a \sim \pi^{\mathsf{own}}_h}[r(a)]$ of
the implementer's own policy at step $h$ (`analysis.tex:16`). -/
def ownExpectedReward (M : TrustAwareMAB K) (h : ℕ) : ℝ :=
  ∑ a : Fin K, (M.ownPolicy h a).toReal * M.rewardMean a

/-- Definitional unfolding of `ownExpectedReward`. -/
theorem ownExpectedReward_def (M : TrustAwareMAB K) (h : ℕ) :
    M.ownExpectedReward h = ∑ a : Fin K, (M.ownPolicy h a).toReal * M.rewardMean a := by rfl

/-- The implementer's own-policy expected reward $r^{\mathsf{own}}_h$ is nonnegative. -/
theorem ownExpectedReward_nonneg (M : TrustAwareMAB K) (h : ℕ) :
    0 ≤ M.ownExpectedReward h :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (M.rewardMean_nonneg a)

/-- The implementer's own-policy expected reward $r^{\mathsf{own}}_h$ is at most $1$. -/
theorem ownExpectedReward_le_one (M : TrustAwareMAB K) (h : ℕ) :
    M.ownExpectedReward h ≤ 1 := by
  calc M.ownExpectedReward h
      ≤ ∑ a : Fin K, (M.ownPolicy h a).toReal * 1 :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (M.rewardMean_le_one a) ENNReal.toReal_nonneg
    _ = ∑ a : Fin K, (M.ownPolicy h a).toReal := by simp
    _ = 1 := (M.ownPolicy h).sum_toReal_eq_one

section OwnGap

variable [NeZero K]

/-- The optimal expected reward $r^\star$ dominates the own-policy expected reward
$r^{\mathsf{own}}_h$. -/
theorem ownExpectedReward_le_optReward (M : TrustAwareMAB K) (h : ℕ) :
    M.ownExpectedReward h ≤ M.optReward := by
  calc M.ownExpectedReward h
      ≤ ∑ a : Fin K, (M.ownPolicy h a).toReal * M.optReward :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (M.rewardMean_le_optReward a) ENNReal.toReal_nonneg
    _ = (∑ a : Fin K, (M.ownPolicy h a).toReal) * M.optReward := (Finset.sum_mul _ _ _).symm
    _ = M.optReward := by rw [(M.ownPolicy h).sum_toReal_eq_one, one_mul]

/-- Own-policy suboptimality gap $\Delta^{\mathsf{own}}_h \coloneqq r^\star - r^{\mathsf{own}}_h$
at step $h$ (`analysis.tex:36`, `proof-ub.tex:405`). -/
def ownGap (M : TrustAwareMAB K) (h : ℕ) : ℝ :=
  M.optReward - M.ownExpectedReward h

/-- Definitional unfolding of `ownGap`. -/
theorem ownGap_def (M : TrustAwareMAB K) (h : ℕ) :
    M.ownGap h = M.optReward - M.ownExpectedReward h := by rfl

/-- The own-policy gap $\Delta^{\mathsf{own}}_h$ equals the expectation of $\Delta(a)$ under
$a \sim \pi^{\mathsf{own}}_h$. -/
theorem ownGap_eq_sum_suboptGap (M : TrustAwareMAB K) (h : ℕ) :
    M.ownGap h = ∑ a : Fin K, (M.ownPolicy h a).toReal * M.suboptGap a := by
  simp_rw [suboptGap_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    (M.ownPolicy h).sum_toReal_eq_one, one_mul, ← ownExpectedReward_def, ownGap_def]

/-- The own-policy suboptimality gap $\Delta^{\mathsf{own}}_h$ is nonnegative. -/
theorem ownGap_nonneg (M : TrustAwareMAB K) (h : ℕ) : 0 ≤ M.ownGap h :=
  sub_nonneg.mpr (M.ownExpectedReward_le_optReward h)

/-- The own-policy suboptimality gap $\Delta^{\mathsf{own}}_h$ is at most $1$
(`proof-ub.tex:413`). -/
theorem ownGap_le_one (M : TrustAwareMAB K) (h : ℕ) : M.ownGap h ≤ 1 := by
  have h0 := M.ownExpectedReward_nonneg h
  have h1 := M.optReward_le_one
  rw [ownGap_def]
  linarith

/-- The own-policy suboptimality gap $\Delta^{\mathsf{own}}_h$ lies in $[0, 1]$. -/
theorem ownGap_mem_Icc (M : TrustAwareMAB K) (h : ℕ) :
    M.ownGap h ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨M.ownGap_nonneg h, M.ownGap_le_one h⟩

/-- **Assumption 1 (`\label{asmp}`, `problem.tex:80–83`)**: the trust set $\mathcal{T}$ includes at
least one optimal arm, i.e., $\exists k \in \mathcal{T}$ such that $r(k) = r^\star$. -/
def HasOptimalTrustArm (M : TrustAwareMAB K) : Prop :=
  ∃ k ∈ M.trustSet, M.rewardMean k = M.optReward

/-- Definitional equivalence for `HasOptimalTrustArm`. -/
@[simp, grind =]
theorem hasOptimalTrustArm_iff (M : TrustAwareMAB K) :
    M.HasOptimalTrustArm ↔ ∃ k ∈ M.trustSet, M.rewardMean k = M.optReward := Iff.rfl

/-- Under Assumption 1 (`HasOptimalTrustArm`), the trust set $\mathcal{T}$ is nonempty. -/
theorem trustSet_nonempty_of_hasOptimalTrustArm {M : TrustAwareMAB K}
    (hM : M.HasOptimalTrustArm) : M.trustSet.Nonempty := by
  rcases hM with ⟨k, hk, _⟩
  exact ⟨k, hk⟩

/-- Under Assumption 1 (`HasOptimalTrustArm`), $1 \le |\mathcal{T}| \le K$. -/
theorem one_le_card_trustSet_and_le {M : TrustAwareMAB K}
    (hM : M.HasOptimalTrustArm) : 1 ≤ M.trustSet.card ∧ M.trustSet.card ≤ K :=
  ⟨Finset.card_pos.mpr (M.trustSet_nonempty_of_hasOptimalTrustArm hM),
    (Finset.card_le_univ M.trustSet).trans_eq (Fintype.card_fin K)⟩

/-- Membership in the trust-aware MAB class $\Pi(K, \mathcal{T}, \pi^{\mathsf{own}})$
(`problem.tex:92`): the instance has trust set $\mathcal{T}$, own policy $\pi^{\mathsf{own}}$, and
satisfies Assumption 1 (`HasOptimalTrustArm`). -/
def InClass (M : TrustAwareMAB K) (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) : Prop :=
  M.trustSet = T ∧ M.ownPolicy = π_own ∧ M.HasOptimalTrustArm

/-- Definitional equivalence for `InClass`. -/
@[simp, grind =]
theorem inClass_iff (M : TrustAwareMAB K) (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) :
    M.InClass T π_own ↔ M.trustSet = T ∧ M.ownPolicy = π_own ∧ M.HasOptimalTrustArm := Iff.rfl

end OwnGap

end TrustAwareMAB

/-! ### Decision implementation deviation (`\label{eq:dm-rc-relationship}`, `problem.tex:27–33`) -/

section DecisionDeviation

variable {K : ℕ}

/-- Executed arm $a^{\mathsf{ac}}_h$ under the disuse trust behavior model (Eq. (1),
`problem.tex:27–33`): equals the recommended arm
$a^{\mathsf{pm}}_h$ if $\chi_h = \mathrm{true}$ ($\chi_h = 1$) and the implementer's own-policy arm
$a^{\mathsf{own}}_h$ if $\chi_h = \mathrm{false}$ ($\chi_h = 0$). -/
def executedArm (χ : Bool) (a_pm a_own : Fin K) : Fin K :=
  if χ then a_pm else a_own

/-- Definitional unfolding of `executedArm`. -/
theorem executedArm_def (χ : Bool) (a_pm a_own : Fin K) :
    executedArm χ a_pm a_own = if χ then a_pm else a_own := by rfl

@[simp, grind =]
theorem executedArm_true (a_pm a_own : Fin K) :
    executedArm true a_pm a_own = a_pm := by rfl

@[simp, grind =]
theorem executedArm_false (a_pm a_own : Fin K) :
    executedArm false a_pm a_own = a_own := by rfl

/-- Real $\{0, 1\}$-valued indicator of the compliance variable $\chi_h \in \mathrm{Bool}$. -/
def complianceBit (χ : Bool) : ℝ :=
  if χ then 1 else 0

/-- Definitional unfolding of `complianceBit`. -/
theorem complianceBit_def (χ : Bool) :
    complianceBit χ = if χ then 1 else 0 := by rfl

@[simp, grind =]
theorem complianceBit_true : complianceBit true = 1 := by rfl

@[simp, grind =]
theorem complianceBit_false : complianceBit false = 0 := by rfl

/-- `complianceBit χ` lies in $[0, 1]$. -/
theorem complianceBit_mem_Icc (χ : Bool) : complianceBit χ ∈ Set.Icc (0 : ℝ) 1 := by
  cases χ <;> simp [complianceBit]

/-- Indicator decomposition for the executed arm: for any target arm $a \in \mathrm{Fin}\,K$,
$\mathds{1}\{a^{\mathsf{ac}}_h = a\} = \chi_h \mathds{1}\{a^{\mathsf{pm}}_h = a\} +
(1 - \chi_h) \mathds{1}\{a^{\mathsf{own}}_h = a\}$ (`proof-ub.tex:351`). -/
theorem indicator_executedArm_eq (χ : Bool) (a_pm a_own a : Fin K) :
    (if executedArm χ a_pm a_own = a then (1 : ℝ) else 0) =
      complianceBit χ * (if a_pm = a then 1 else 0) +
        (1 - complianceBit χ) * (if a_own = a then 1 else 0) := by
  cases χ <;> simp

/-- Any function $f : \mathrm{Fin}\,K \to \mathbb{R}$ evaluated at `executedArm χ a_pm a_own`
decomposes as $\chi \cdot f(a^{\mathsf{pm}}) + (1 - \chi) \cdot f(a^{\mathsf{own}})$. -/
theorem apply_executedArm_eq (f : Fin K → ℝ) (χ : Bool) (a_pm a_own : Fin K) :
    f (executedArm χ a_pm a_own) =
      complianceBit χ * f a_pm + (1 - complianceBit χ) * f a_own := by
  cases χ <;> simp

/-- Suboptimality gap of `executedArm χ a_pm a_own` decomposes as
$\chi \cdot \Delta(a^{\mathsf{pm}}) + (1 - \chi) \cdot \Delta(a^{\mathsf{own}})$. -/
theorem suboptGap_executedArm_eq [NeZero K] (M : TrustAwareMAB K) (χ : Bool)
    (a_pm a_own : Fin K) :
    M.suboptGap (executedArm χ a_pm a_own) =
      complianceBit χ * M.suboptGap a_pm + (1 - complianceBit χ) * M.suboptGap a_own :=
  apply_executedArm_eq M.suboptGap χ a_pm a_own

end DecisionDeviation

/-! ### Dynamic trust update mechanism -/

section TrustDynamics

variable {K : ℕ}

/-- Cumulative trust count $\alpha_h$ at time step $h \ge 1$ (Eq. (3),
`problem.tex:60`), initialized at $\alpha_1 = 1$ and incremented whenever the recommended arm
$a^{\mathsf{pm}}_j$ belongs to the trust set $\mathcal{T}$ for $1 \le j < h$. -/
def trustAlpha (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.Ico 1 h, if a_pm j ∈ T then (1 : ℝ) else 0

/-- Cumulative distrust count $\beta_h$ at time step $h \ge 1$ (Eq. (3),
`problem.tex:60`), initialized at $\beta_1 = 1$ and incremented whenever the recommended arm
$a^{\mathsf{pm}}_j$ falls outside the trust set $\mathcal{T}$ for $1 \le j < h$. -/
def trustBeta (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.Ico 1 h, if a_pm j ∉ T then (1 : ℝ) else 0

/-- Implementer trust level $t_h \coloneqq \alpha_h / (\alpha_h + \beta_h)$ at time step $h \ge 1$
(Eq. (2), `problem.tex:55`). -/
def trustLevel (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) : ℝ :=
  trustAlpha T a_pm h / (trustAlpha T a_pm h + trustBeta T a_pm h)

/-- Definitional unfolding of `trustAlpha`. -/
theorem trustAlpha_def (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) :
    trustAlpha T a_pm h =
      1 + ∑ j ∈ Finset.Ico 1 h, if a_pm j ∈ T then (1 : ℝ) else 0 := by rfl

/-- Definitional unfolding of `trustBeta`. -/
theorem trustBeta_def (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) :
    trustBeta T a_pm h =
      1 + ∑ j ∈ Finset.Ico 1 h, if a_pm j ∉ T then (1 : ℝ) else 0 := by rfl

/-- Definitional unfolding of `trustLevel`. -/
theorem trustLevel_def (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) :
    trustLevel T a_pm h =
      trustAlpha T a_pm h / (trustAlpha T a_pm h + trustBeta T a_pm h) := by rfl

/-- Initial value $\alpha_1 = 1$ (`problem.tex:57`). -/
@[simp, grind =]
theorem trustAlpha_one (T : Finset (Fin K)) (a_pm : ℕ → Fin K) :
    trustAlpha T a_pm 1 = 1 := by simp [trustAlpha]

/-- Initial value $\beta_1 = 1$ (`problem.tex:57`). -/
@[simp, grind =]
theorem trustBeta_one (T : Finset (Fin K)) (a_pm : ℕ → Fin K) :
    trustBeta T a_pm 1 = 1 := by simp [trustBeta]

/-- Initial trust level $t_1 = 1 / 2$ (`problem.tex:55–57`). -/
@[simp, grind =]
theorem trustLevel_one (T : Finset (Fin K)) (a_pm : ℕ → Fin K) :
    trustLevel T a_pm 1 = 1 / 2 := by
  rw [trustLevel_def, trustAlpha_one, trustBeta_one]
  norm_num

/-- One-step recurrence for $\alpha_{h+1}$ (Eq. (3),
`problem.tex:60`): for every $h \ge 1$,
$\alpha_{h+1} = \alpha_h + \mathds{1}\{a^{\mathsf{pm}}_h \in \mathcal{T}\}$. -/
theorem trustAlpha_succ (T : Finset (Fin K)) (a_pm : ℕ → Fin K) {h : ℕ} (hh : 1 ≤ h) :
    trustAlpha T a_pm (h + 1) =
      trustAlpha T a_pm h + (if a_pm h ∈ T then 1 else 0) := by
  rw [trustAlpha_def, trustAlpha_def, Finset.sum_Ico_succ_top hh, add_assoc]

/-- One-step recurrence for $\beta_{h+1}$ (Eq. (3),
`problem.tex:60`): for every $h \ge 1$,
$\beta_{h+1} = \beta_h + \mathds{1}\{a^{\mathsf{pm}}_h \notin \mathcal{T}\}$. -/
theorem trustBeta_succ (T : Finset (Fin K)) (a_pm : ℕ → Fin K) {h : ℕ} (hh : 1 ≤ h) :
    trustBeta T a_pm (h + 1) =
      trustBeta T a_pm h + (if a_pm h ∉ T then 1 else 0) := by
  rw [trustBeta_def, trustBeta_def, Finset.sum_Ico_succ_top hh, add_assoc]

/-- At every step $h \ge 1$, $\alpha_h + \beta_h = 1 + h$. -/
theorem trustAlpha_add_trustBeta (T : Finset (Fin K)) (a_pm : ℕ → Fin K) {h : ℕ} (hh : 1 ≤ h) :
    trustAlpha T a_pm h + trustBeta T a_pm h = 1 + (h : ℝ) := by
  rw [trustAlpha_def, trustBeta_def]
  have hsum :
      (∑ j ∈ Finset.Ico 1 h, if a_pm j ∈ T then (1 : ℝ) else 0) +
        (∑ j ∈ Finset.Ico 1 h, if a_pm j ∉ T then (1 : ℝ) else 0) =
      (h : ℝ) - 1 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ j : ℕ,
        (if a_pm j ∈ T then (1 : ℝ) else 0) + (if a_pm j ∉ T then (1 : ℝ) else 0) = 1 := fun j ↦ by
      by_cases hj : a_pm j ∈ T <;> simp [hj]
    simp_rw [h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hh,
      Nat.cast_one]
  linarith

/-- Closed-form expression for the trust level $t_h$ at time step $h \ge 1$
(Eq. (24), `proof-lb.tex:215`):
$t_h = \frac{1 + \sum_{j=1}^{h-1} \mathds{1}\{a^{\mathsf{pm}}_j \in \mathcal{T}\}}{1 + h}$. -/
theorem trustLevel_eq_div (T : Finset (Fin K)) (a_pm : ℕ → Fin K) {h : ℕ} (hh : 1 ≤ h) :
    trustLevel T a_pm h =
      (1 + ∑ j ∈ Finset.Ico 1 h, if a_pm j ∈ T then (1 : ℝ) else 0) / (1 + (h : ℝ)) := by
  rw [trustLevel_def, trustAlpha_add_trustBeta T a_pm hh, trustAlpha_def]

/-- Split closed-form expression for $t_h$ matching Eq. (24) (`\label{eq:trust-update-rule}`,
`proof-lb.tex:215`):
$t_h = \frac{1}{1 + h} + \frac{1}{1 + h} \sum_{j=1}^{h-1}
\mathds{1}\{a^{\mathsf{pm}}_j \in \mathcal{T}\}$. -/
theorem trustLevel_eq_one_div_add (T : Finset (Fin K)) (a_pm : ℕ → Fin K) {h : ℕ} (hh : 1 ≤ h) :
    trustLevel T a_pm h =
      1 / (1 + (h : ℝ)) +
        1 / (1 + (h : ℝ)) * ∑ j ∈ Finset.Ico 1 h, if a_pm j ∈ T then (1 : ℝ) else 0 := by
  rw [trustLevel_eq_div T a_pm hh]
  ring

/-- Closed-form expression for $1 - t_h$ at time step $h \ge 1$:
$1 - t_h = \frac{\beta_h}{1 + h} =
\frac{1 + \sum_{j=1}^{h-1} \mathds{1}\{a^{\mathsf{pm}}_j \notin \mathcal{T}\}}{1 + h}$. -/
theorem one_sub_trustLevel_eq_div (T : Finset (Fin K)) (a_pm : ℕ → Fin K) {h : ℕ} (hh : 1 ≤ h) :
    1 - trustLevel T a_pm h =
      (1 + ∑ j ∈ Finset.Ico 1 h, if a_pm j ∉ T then (1 : ℝ) else 0) / (1 + (h : ℝ)) := by
  have hsum := trustAlpha_add_trustBeta T a_pm hh
  have hpos : (0 : ℝ) < 1 + (h : ℝ) := by positivity
  rw [trustLevel_def, hsum, ← trustBeta_def, one_sub_div hpos.ne']
  congr 1
  linarith

/-- For every $h \ge 1$, $\alpha_h \ge 1$. -/
theorem one_le_trustAlpha (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) :
    1 ≤ trustAlpha T a_pm h := by
  rw [trustAlpha_def]
  have hnn : 0 ≤ ∑ j ∈ Finset.Ico 1 h, if a_pm j ∈ T then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
  linarith

/-- For every $h \ge 1$, $\beta_h \ge 1$. -/
theorem one_le_trustBeta (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) :
    1 ≤ trustBeta T a_pm h := by
  rw [trustBeta_def]
  have hnn : 0 ≤ ∑ j ∈ Finset.Ico 1 h, if a_pm j ∉ T then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
  linarith

/-- At every step $h$, the trust level $t_h$ is strictly positive. -/
theorem trustLevel_pos (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) :
    0 < trustLevel T a_pm h := by
  rw [trustLevel_def]
  have hα := one_le_trustAlpha T a_pm h
  have hβ := one_le_trustBeta T a_pm h
  exact div_pos (by linarith) (by linarith)

/-- At every step $h$, the trust level $t_h$ is strictly less than $1$. -/
theorem trustLevel_lt_one (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) :
    trustLevel T a_pm h < 1 := by
  rw [trustLevel_def]
  have hα := one_le_trustAlpha T a_pm h
  have hβ := one_le_trustBeta T a_pm h
  rw [div_lt_one (by linarith)]
  linarith

/-- At every step $h$, $0 \le t_h$. -/
theorem trustLevel_nonneg (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) :
    0 ≤ trustLevel T a_pm h :=
  (trustLevel_pos T a_pm h).le

/-- At every step $h$, $t_h \le 1$. -/
theorem trustLevel_le_one (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) :
    trustLevel T a_pm h ≤ 1 :=
  (trustLevel_lt_one T a_pm h).le

/-- At every step $h$, $t_h \in [0, 1]$ (`problem.tex:43`). -/
theorem trustLevel_mem_Icc (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) :
    trustLevel T a_pm h ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨trustLevel_nonneg T a_pm h, trustLevel_le_one T a_pm h⟩

/-- The trust level $t_h$ viewed as an element of `unitInterval`. -/
def trustLevelUnit (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) : unitInterval :=
  ⟨trustLevel T a_pm h, trustLevel_mem_Icc T a_pm h⟩

/-- At every step $h$, $0 \le 1 - t_h$. -/
theorem one_sub_trustLevel_nonneg (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) :
    0 ≤ 1 - trustLevel T a_pm h :=
  sub_nonneg.mpr (trustLevel_le_one T a_pm h)

/-- At every step $h$, $1 - t_h \le 1$. -/
theorem one_sub_trustLevel_le_one (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) :
    1 - trustLevel T a_pm h ≤ 1 := by
  linarith [trustLevel_nonneg T a_pm h]

/-- Bernoulli variance upper bound $t_h (1 - t_h) \le 1 / 4$ (`proof-lb.tex:188`,
`proof-ub.tex:117`). -/
theorem trustLevel_mul_one_sub_le_quarter (T : Finset (Fin K)) (a_pm : ℕ → Fin K) (h : ℕ) :
    trustLevel T a_pm h * (1 - trustLevel T a_pm h) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (trustLevel T a_pm h - 1 / 2)]

/-- Weighted one-step recurrence for $t_h$: for every $h \ge 1$,
$(1 + (h + 1)) t_{h+1} = (1 + h) t_h + \mathds{1}\{a^{\mathsf{pm}}_h \in \mathcal{T}\}$. -/
theorem mul_trustLevel_succ (T : Finset (Fin K)) (a_pm : ℕ → Fin K) {h : ℕ} (hh : 1 ≤ h) :
    (1 + ((h + 1 : ℕ) : ℝ)) * trustLevel T a_pm (h + 1) =
      (1 + (h : ℝ)) * trustLevel T a_pm h + (if a_pm h ∈ T then 1 else 0) := by
  have hh1 : 1 ≤ h + 1 := Nat.le_succ_of_le hh
  have hpos : (1 + (h : ℝ)) ≠ 0 := by positivity
  have hpos1 : (1 + ((h + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [trustLevel_def, trustAlpha_add_trustBeta T a_pm hh1, mul_div_cancel₀ _ hpos1,
    trustLevel_def, trustAlpha_add_trustBeta T a_pm hh, mul_div_cancel₀ _ hpos,
    trustAlpha_succ T a_pm hh]

/-- **One-step recurrence for the trust level $t_{h+1}$** (Eq. (27), `proof-lb.tex:287`): for
every $h \ge 1$,
$t_{h+1} = \left(1 - \frac{1}{1 + (h + 1)}\right) t_h +
\frac{1}{1 + (h + 1)} \mathds{1}\{a^{\mathsf{pm}}_h \in \mathcal{T}\}$. -/
theorem trustLevel_succ_rec (T : Finset (Fin K)) (a_pm : ℕ → Fin K) {h : ℕ} (hh : 1 ≤ h) :
    trustLevel T a_pm (h + 1) =
      (1 - 1 / (1 + ((h + 1 : ℕ) : ℝ))) * trustLevel T a_pm h +
        1 / (1 + ((h + 1 : ℕ) : ℝ)) * (if a_pm h ∈ T then 1 else 0) := by
  have hrec := mul_trustLevel_succ T a_pm hh
  have hpos1 : (0 : ℝ) < 1 + ((h + 1 : ℕ) : ℝ) := by positivity
  have hcoeff : 1 - 1 / (1 + ((h + 1 : ℕ) : ℝ)) = (1 + (h : ℝ)) / (1 + ((h + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp
    ring
  rw [hcoeff, div_mul_eq_mul_div, one_div_mul_eq_div, ← add_div, ← hrec,
    mul_div_cancel_left₀ _ hpos1.ne']

/-- Weighted one-step recurrence for $1 - t_h$: for every $h \ge 1$,
$(1 + (h + 1))(1 - t_{h+1}) = (1 + h)(1 - t_h) +
\mathds{1}\{a^{\mathsf{pm}}_h \notin \mathcal{T}\}$. -/
theorem mul_one_sub_trustLevel_succ (T : Finset (Fin K)) (a_pm : ℕ → Fin K) {h : ℕ} (hh : 1 ≤ h) :
    (1 + ((h + 1 : ℕ) : ℝ)) * (1 - trustLevel T a_pm (h + 1)) =
      (1 + (h : ℝ)) * (1 - trustLevel T a_pm h) + (if a_pm h ∉ T then 1 else 0) := by
  have hrec := mul_trustLevel_succ T a_pm hh
  have hind :
      (if a_pm h ∈ T then (1 : ℝ) else 0) + (if a_pm h ∉ T then (1 : ℝ) else 0) = 1 := by
    by_cases hmem : a_pm h ∈ T <;> simp [hmem]
  push_cast at hrec ⊢
  linarith

/-- **One-step recurrence for $1 - t_{h+1}$** (`proof-ub.tex:238`): for every $h \ge 1$,
$1 - t_{h+1} = \left(1 - \frac{1}{1 + (h + 1)}\right)(1 - t_h) +
\frac{1}{1 + (h + 1)} \mathds{1}\{a^{\mathsf{pm}}_h \notin \mathcal{T}\}$. -/
theorem one_sub_trustLevel_succ_rec (T : Finset (Fin K)) (a_pm : ℕ → Fin K) {h : ℕ} (hh : 1 ≤ h) :
    1 - trustLevel T a_pm (h + 1) =
      (1 - 1 / (1 + ((h + 1 : ℕ) : ℝ))) * (1 - trustLevel T a_pm h) +
        1 / (1 + ((h + 1 : ℕ) : ℝ)) * (if a_pm h ∉ T then 1 else 0) := by
  have hrec := mul_one_sub_trustLevel_succ T a_pm hh
  have hpos1 : (0 : ℝ) < 1 + ((h + 1 : ℕ) : ℝ) := by positivity
  have hcoeff : 1 - 1 / (1 + ((h + 1 : ℕ) : ℝ)) = (1 + (h : ℝ)) / (1 + ((h + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp
    ring
  rw [hcoeff, div_mul_eq_mul_div, one_div_mul_eq_div, ← add_div, ← hrec,
    mul_div_cancel_left₀ _ hpos1.ne']

/-- **Telescoping trust decay when no recommended arm belongs to $\mathcal{T}$**
(`proof-lb.tex:298–303`): if $1 \le h_0 \le h$ and $a^{\mathsf{pm}}_j \notin \mathcal{T}$ for all
$j \in [h_0, h)$, then
$t_h = \frac{1 + h_0}{1 + h} t_{h_0}$. -/
theorem trustLevel_eq_of_forall_notMem_Ico (T : Finset (Fin K)) (a_pm : ℕ → Fin K)
    {h₀ h : ℕ} (hh₀ : 1 ≤ h₀) (hh : h₀ ≤ h)
    (hnot : ∀ j ∈ Finset.Ico h₀ h, a_pm j ∉ T) :
    trustLevel T a_pm h = ((1 + (h₀ : ℝ)) / (1 + (h : ℝ))) * trustLevel T a_pm h₀ := by
  have hmul : (1 + (h : ℝ)) * trustLevel T a_pm h = (1 + (h₀ : ℝ)) * trustLevel T a_pm h₀ := by
    induction h, hh using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hk1 : 1 ≤ k := hh₀.trans hk
      have hk_not : a_pm k ∉ T := hnot k (Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_self k⟩)
      have hite : (if a_pm k ∈ T then (1 : ℝ) else 0) = 0 := by simp [hk_not]
      rw [mul_trustLevel_succ T a_pm hk1, hite, add_zero,
        ih fun j hj ↦ hnot j (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hj).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2⟩)]
  have hpos : (0 : ℝ) < 1 + (h : ℝ) := by positivity
  rw [div_mul_eq_mul_div, ← hmul, mul_div_cancel_left₀ _ hpos.ne']

/-- **Telescoping trust growth when all recommended arms belong to $\mathcal{T}$**
(Eq. (34), `proof-ub.tex:242`): if $1 \le h_0 \le h$ and
$a^{\mathsf{pm}}_j \in \mathcal{T}$ for all $j \in [h_0, h)$, then
$1 - t_h = \frac{1 + h_0}{1 + h} (1 - t_{h_0})$. -/
theorem one_sub_trustLevel_eq_of_forall_mem_Ico (T : Finset (Fin K)) (a_pm : ℕ → Fin K)
    {h₀ h : ℕ} (hh₀ : 1 ≤ h₀) (hh : h₀ ≤ h)
    (hmem : ∀ j ∈ Finset.Ico h₀ h, a_pm j ∈ T) :
    1 - trustLevel T a_pm h =
      ((1 + (h₀ : ℝ)) / (1 + (h : ℝ))) * (1 - trustLevel T a_pm h₀) := by
  have hmul :
      (1 + (h : ℝ)) * (1 - trustLevel T a_pm h) =
        (1 + (h₀ : ℝ)) * (1 - trustLevel T a_pm h₀) := by
    induction h, hh using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hk1 : 1 ≤ k := hh₀.trans hk
      have hk_mem : a_pm k ∈ T := hmem k (Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_self k⟩)
      have hite : (if a_pm k ∉ T then (1 : ℝ) else 0) = 0 := by simp [hk_mem]
      rw [mul_one_sub_trustLevel_succ T a_pm hk1, hite, add_zero,
        ih fun j hj ↦ hmem j (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hj).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2⟩)]
  have hpos : (0 : ℝ) < 1 + (h : ℝ) := by positivity
  rw [div_mul_eq_mul_div, ← hmul, mul_div_cancel_left₀ _ hpos.ne']

/-- When all recommended arms in $[h_0, h)$ belong to $\mathcal{T}$, the trust level is
monotone increasing: $t_{h_0} \le t_h$ (`proof-ub.tex:244`). -/
theorem trustLevel_mono_of_forall_mem_Ico (T : Finset (Fin K)) (a_pm : ℕ → Fin K)
    {h₀ h : ℕ} (hh₀ : 1 ≤ h₀) (hh : h₀ ≤ h)
    (hmem : ∀ j ∈ Finset.Ico h₀ h, a_pm j ∈ T) :
    trustLevel T a_pm h₀ ≤ trustLevel T a_pm h := by
  have hsub := one_sub_trustLevel_eq_of_forall_mem_Ico T a_pm hh₀ hh hmem
  have hrat : (1 + (h₀ : ℝ)) / (1 + (h : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact add_le_add_right (Nat.cast_le.mpr hh) 1
  have h1sub_le : 1 - trustLevel T a_pm h ≤ 1 - trustLevel T a_pm h₀ := by
    rw [hsub]
    exact mul_le_of_le_one_left (one_sub_trustLevel_nonneg T a_pm h₀) hrat
  linarith

end TrustDynamics

/-! ### Cumulative regret and regret decompositions (`problem.tex:97`, `analysis.tex`) -/

section RegretDecompositions

variable {K : ℕ} [NeZero K]

/-- Realized $H$-step cumulative regret
$\mathsf{reg}_H \coloneqq \sum_{h=1}^H (r^\star - r(a^{\mathsf{ac}}_h))$ of an executed arm
sequence $a^{\mathsf{ac}} : \mathbb{N} \to \mathrm{Fin}\,K$ (`problem.tex:97`). -/
def trajRegret (M : TrustAwareMAB K) (a_ac : ℕ → Fin K) (H : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 H, M.suboptGap (a_ac h)

/-- Definitional unfolding of `trajRegret`. -/
theorem trajRegret_def (M : TrustAwareMAB K) (a_ac : ℕ → Fin K) (H : ℕ) :
    trajRegret M a_ac H = ∑ h ∈ Finset.Icc 1 H, M.suboptGap (a_ac h) := by rfl

/-- Cumulative regret `trajRegret` is always nonnegative. -/
theorem trajRegret_nonneg (M : TrustAwareMAB K) (a_ac : ℕ → Fin K) (H : ℕ) :
    0 ≤ trajRegret M a_ac H :=
  Finset.sum_nonneg fun h _ ↦ M.suboptGap_nonneg (a_ac h)

/-- Cumulative regret `trajRegret` over $H$ steps is at most $H$. -/
theorem trajRegret_le_horizon (M : TrustAwareMAB K) (a_ac : ℕ → Fin K) (H : ℕ) :
    trajRegret M a_ac H ≤ H := by
  calc trajRegret M a_ac H
      ≤ ∑ _h ∈ Finset.Icc 1 H, (1 : ℝ) :=
        Finset.sum_le_sum fun h _ ↦ M.suboptGap_le_one (a_ac h)
    _ = H := by simp [Nat.card_Icc]

/-- Policy-maker component of cumulative regret
$\mathsf{reg}^{\mathsf{pm}}_H \coloneqq \sum_{h=1}^H t_h (r^\star - r(a^{\mathsf{pm}}_h))$
(Eq. (11), `analysis.tex:13`). -/
def pmRegret (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 H, trustLevel M.trustSet a_pm h * M.suboptGap (a_pm h)

/-- Definitional unfolding of `pmRegret`. -/
theorem pmRegret_def (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H : ℕ) :
    pmRegret M a_pm H =
      ∑ h ∈ Finset.Icc 1 H, trustLevel M.trustSet a_pm h * M.suboptGap (a_pm h) := by rfl

/-- Own-policy component of cumulative regret
$\mathsf{reg}^{\mathsf{own}}_H \coloneqq \sum_{h=1}^H (1 - t_h)(r^\star - r^{\mathsf{own}}_h)$
(Eq. (11), `analysis.tex:14`). -/
def ownRegret (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 H, (1 - trustLevel M.trustSet a_pm h) * M.ownGap h

/-- Definitional unfolding of `ownRegret`. -/
theorem ownRegret_def (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H : ℕ) :
    ownRegret M a_pm H =
      ∑ h ∈ Finset.Icc 1 H, (1 - trustLevel M.trustSet a_pm h) * M.ownGap h := by rfl

/-- Conditionally expected cumulative regret over $H$ steps given the recommended arm sequence
$a^{\mathsf{pm}}$ (Eq. (11), `analysis.tex:11–15`): at each step $h$,
the implementer pulls $a^{\mathsf{pm}}_h$ with probability $t_h$ and pulls according to
$\pi^{\mathsf{own}}_h$ with probability $1 - t_h$. -/
def condExpectedRegret (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 H,
    (trustLevel M.trustSet a_pm h * M.suboptGap (a_pm h) +
      (1 - trustLevel M.trustSet a_pm h) * M.ownGap h)

/-- Definitional unfolding of `condExpectedRegret`. -/
theorem condExpectedRegret_def (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H : ℕ) :
    condExpectedRegret M a_pm H =
      ∑ h ∈ Finset.Icc 1 H,
        (trustLevel M.trustSet a_pm h * M.suboptGap (a_pm h) +
          (1 - trustLevel M.trustSet a_pm h) * M.ownGap h) := by rfl

/-- **Fundamental regret decomposition (Eq. (11),
`analysis.tex:10–15`)**:
$\mathsf{reg}_H = \mathsf{reg}^{\mathsf{pm}}_H + \mathsf{reg}^{\mathsf{own}}_H$. -/
theorem condExpectedRegret_eq_pmRegret_add_ownRegret (M : TrustAwareMAB K)
    (a_pm : ℕ → Fin K) (H : ℕ) :
    condExpectedRegret M a_pm H = pmRegret M a_pm H + ownRegret M a_pm H := by
  rw [condExpectedRegret_def, pmRegret_def, ownRegret_def, Finset.sum_add_distrib]

/-- Both `pmRegret` and `ownRegret` are nonnegative. -/
theorem pmRegret_nonneg (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H : ℕ) :
    0 ≤ pmRegret M a_pm H :=
  Finset.sum_nonneg fun h _ ↦
    mul_nonneg (trustLevel_nonneg M.trustSet a_pm h) (M.suboptGap_nonneg (a_pm h))

/-- `ownRegret` is nonnegative. -/
theorem ownRegret_nonneg (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H : ℕ) :
    0 ≤ ownRegret M a_pm H :=
  Finset.sum_nonneg fun h _ ↦
    mul_nonneg (one_sub_trustLevel_nonneg M.trustSet a_pm h) (M.ownGap_nonneg h)

/-- **Lower bound of cumulative regret by own-policy regret (Eq. (12), `analysis.tex:41`, and
Eq. (19), `proof-lb.tex:55`)**: since $r^\star \ge r(a^{\mathsf{pm}}_h)$ and $t_h \ge 0$ for all
$h$, $\mathsf{reg}_H \ge \mathsf{reg}^{\mathsf{own}}_H$. -/
theorem ownRegret_le_condExpectedRegret (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H : ℕ) :
    ownRegret M a_pm H ≤ condExpectedRegret M a_pm H := by
  rw [condExpectedRegret_eq_pmRegret_add_ownRegret]
  linarith [pmRegret_nonneg M a_pm H]

/-- When the implementer's own policy is time-homogeneous
($\Delta^{\mathsf{own}}_h \equiv \Delta^{\mathsf{own}}$),
$\mathsf{reg}^{\mathsf{own}}_H = \Delta^{\mathsf{own}} \sum_{h=1}^H (1 - t_h) =
\Delta^{\mathsf{own}} \left(H - \sum_{h=1}^H t_h\right)$ (`proof-lb.tex:55`). -/
theorem ownRegret_eq_const_mul_sub_sum_trustLevel (M : TrustAwareMAB K) (a_pm : ℕ → Fin K)
    (H : ℕ) {Δ_own : ℝ} (hΔ : ∀ h ∈ Finset.Icc 1 H, M.ownGap h = Δ_own) :
    ownRegret M a_pm H =
      Δ_own * ((H : ℝ) - ∑ h ∈ Finset.Icc 1 H, trustLevel M.trustSet a_pm h) := by
  rw [ownRegret_def]
  have hcongr :
      ∑ h ∈ Finset.Icc 1 H, (1 - trustLevel M.trustSet a_pm h) * M.ownGap h =
        ∑ h ∈ Finset.Icc 1 H, (1 - trustLevel M.trustSet a_pm h) * Δ_own :=
    Finset.sum_congr rfl fun h hh ↦ by rw [hΔ h hh]
  rw [hcongr, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one, mul_comm]

/-- `condExpectedRegret` over $H$ steps is nonnegative and at most $H$. -/
theorem condExpectedRegret_mem_Icc (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H : ℕ) :
    condExpectedRegret M a_pm H ∈ Set.Icc (0 : ℝ) H := by
  refine ⟨by
    rw [condExpectedRegret_eq_pmRegret_add_ownRegret]
    exact add_nonneg (pmRegret_nonneg M a_pm H) (ownRegret_nonneg M a_pm H), ?_⟩
  calc condExpectedRegret M a_pm H
      ≤ ∑ h ∈ Finset.Icc 1 H,
          (trustLevel M.trustSet a_pm h * 1 + (1 - trustLevel M.trustSet a_pm h) * 1) :=
        Finset.sum_le_sum fun h _ ↦ add_le_add
          (mul_le_mul_of_nonneg_left (M.suboptGap_le_one (a_pm h))
            (trustLevel_nonneg M.trustSet a_pm h))
          (mul_le_mul_of_nonneg_left (M.ownGap_le_one h)
            (one_sub_trustLevel_nonneg M.trustSet a_pm h))
    _ = ∑ _h ∈ Finset.Icc 1 H, (1 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = H := by simp [Nat.card_Icc]

/-! ### Two-stage regret splittings -/

/-- Stage 1 (trust set identification) realized regret
$\mathsf{reg}^{\mathsf{ts}}_H \coloneqq \sum_{h=1}^{H_0} (r^\star - r(a^{\mathsf{ac}}_h))$
(Eq. (14), `analysis.tex:75`, `proof-ub.tex:248`). -/
def stage1Regret (M : TrustAwareMAB K) (a_ac : ℕ → Fin K) (H₀ : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 H₀, M.suboptGap (a_ac h)

/-- Stage 2 (trust-aware exploration-exploitation) realized regret
$\mathsf{reg}^{\mathsf{ta}}_H \coloneqq \sum_{h=H_0+1}^H (r^\star - r(a^{\mathsf{ac}}_h))$
(Eq. (14), `analysis.tex:76`). -/
def stage2Regret (M : TrustAwareMAB K) (a_ac : ℕ → Fin K) (H₀ H : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc (H₀ + 1) H, M.suboptGap (a_ac h)

/-- Stage 2 policy-maker regret component
$\mathsf{reg}^{\mathsf{ta}\text{-}\mathsf{pm}}_H \coloneqq
\sum_{h=H_0+1}^H t_h (r^\star - r(a^{\mathsf{pm}}_h))$
(Eq. (16), `analysis.tex:96`, `proof-ub.tex:249`). -/
def stage2PmRegret (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H₀ H : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc (H₀ + 1) H, trustLevel M.trustSet a_pm h * M.suboptGap (a_pm h)

/-- Stage 2 own-policy regret component
$\mathsf{reg}^{\mathsf{ta}\text{-}\mathsf{own}}_H \coloneqq
\sum_{h=H_0+1}^H (1 - t_h)(r^\star - r^{\mathsf{own}}_h)$
(Eq. (16), `analysis.tex:97`, `proof-ub.tex:250`). -/
def stage2OwnRegret (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H₀ H : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc (H₀ + 1) H, (1 - trustLevel M.trustSet a_pm h) * M.ownGap h

/-- Stage 2 conditionally expected regret over steps $h \in [H_0 + 1, H]$. -/
def stage2CondExpectedRegret (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H₀ H : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc (H₀ + 1) H,
    (trustLevel M.trustSet a_pm h * M.suboptGap (a_pm h) +
      (1 - trustLevel M.trustSet a_pm h) * M.ownGap h)

/-- Definitional unfolding of `stage1Regret`. -/
theorem stage1Regret_def (M : TrustAwareMAB K) (a_ac : ℕ → Fin K) (H₀ : ℕ) :
    stage1Regret M a_ac H₀ = ∑ h ∈ Finset.Icc 1 H₀, M.suboptGap (a_ac h) := by rfl

/-- Definitional unfolding of `stage2Regret`. -/
theorem stage2Regret_def (M : TrustAwareMAB K) (a_ac : ℕ → Fin K) (H₀ H : ℕ) :
    stage2Regret M a_ac H₀ H = ∑ h ∈ Finset.Icc (H₀ + 1) H, M.suboptGap (a_ac h) := by rfl

/-- Definitional unfolding of `stage2PmRegret`. -/
theorem stage2PmRegret_def (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H₀ H : ℕ) :
    stage2PmRegret M a_pm H₀ H =
      ∑ h ∈ Finset.Icc (H₀ + 1) H, trustLevel M.trustSet a_pm h * M.suboptGap (a_pm h) := by rfl

/-- Definitional unfolding of `stage2OwnRegret`. -/
theorem stage2OwnRegret_def (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H₀ H : ℕ) :
    stage2OwnRegret M a_pm H₀ H =
      ∑ h ∈ Finset.Icc (H₀ + 1) H, (1 - trustLevel M.trustSet a_pm h) * M.ownGap h := by rfl

/-- Definitional unfolding of `stage2CondExpectedRegret`. -/
theorem stage2CondExpectedRegret_def (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H₀ H : ℕ) :
    stage2CondExpectedRegret M a_pm H₀ H =
      ∑ h ∈ Finset.Icc (H₀ + 1) H,
        (trustLevel M.trustSet a_pm h * M.suboptGap (a_pm h) +
          (1 - trustLevel M.trustSet a_pm h) * M.ownGap h) := by rfl

private lemma Icc_one_union_Icc_succ {H₀ H : ℕ} (hH₀ : H₀ ≤ H) :
    Finset.Icc 1 H₀ ∪ Finset.Icc (H₀ + 1) H = Finset.Icc 1 H ∧
      Disjoint (Finset.Icc 1 H₀) (Finset.Icc (H₀ + 1) H) := by
  refine ⟨?_, Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have h1 := (Finset.mem_Icc.mp hx1).2
    have h2 := (Finset.mem_Icc.mp hx2).1
    omega⟩
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

/-- **Two-stage regret splitting (Eq. (14), `analysis.tex:72–77`)**: for
$H_0 \le H$, $\mathsf{reg}_H = \mathsf{reg}^{\mathsf{ts}}_H + \mathsf{reg}^{\mathsf{ta}}_H$. -/
theorem trajRegret_eq_stage1Regret_add_stage2Regret (M : TrustAwareMAB K) (a_ac : ℕ → Fin K)
    {H₀ H : ℕ} (hH₀ : H₀ ≤ H) :
    trajRegret M a_ac H = stage1Regret M a_ac H₀ + stage2Regret M a_ac H₀ H := by
  obtain ⟨hunion, hdisj⟩ := Icc_one_union_Icc_succ hH₀
  rw [trajRegret_def, stage1Regret_def, stage2Regret_def, ← hunion,
    Finset.sum_union hdisj]

/-- **Stage 2 regret decomposition (Eq. (16), `analysis.tex:95–98`)**:
$\mathsf{reg}^{\mathsf{ta}}_H = \mathsf{reg}^{\mathsf{ta}\text{-}\mathsf{pm}}_H +
\mathsf{reg}^{\mathsf{ta}\text{-}\mathsf{own}}_H$. -/
theorem stage2CondExpectedRegret_eq_stage2PmRegret_add_stage2OwnRegret (M : TrustAwareMAB K)
    (a_pm : ℕ → Fin K) (H₀ H : ℕ) :
    stage2CondExpectedRegret M a_pm H₀ H =
      stage2PmRegret M a_pm H₀ H + stage2OwnRegret M a_pm H₀ H := by
  rw [stage2CondExpectedRegret_def, stage2PmRegret_def, stage2OwnRegret_def,
    Finset.sum_add_distrib]

/-- **Combined two-stage regret decomposition (`proof-ub.tex:248–251`)**: for $H_0 \le H$,
$\mathsf{reg}_H = \mathsf{reg}^{\mathsf{ts}}_H + \mathsf{reg}^{\mathsf{ta}\text{-}\mathsf{pm}}_H +
\mathsf{reg}^{\mathsf{ta}\text{-}\mathsf{own}}_H$. -/
theorem condExpectedRegret_eq_stage1_add_stage2Pm_add_stage2Own (M : TrustAwareMAB K)
    (a_pm : ℕ → Fin K) {H₀ H : ℕ} (hH₀ : H₀ ≤ H) :
    condExpectedRegret M a_pm H =
      condExpectedRegret M a_pm H₀ + stage2PmRegret M a_pm H₀ H + stage2OwnRegret M a_pm H₀ H := by
  obtain ⟨hunion, hdisj⟩ := Icc_one_union_Icc_succ hH₀
  rw [condExpectedRegret_def, ← hunion, Finset.sum_union hdisj, ← condExpectedRegret_def,
    ← stage2CondExpectedRegret_def,
    stage2CondExpectedRegret_eq_stage2PmRegret_add_stage2OwnRegret, add_assoc]

/-- **Stage 1 regret upper bound (Eq. (15), `analysis.tex:89`, and
Eq. (35), `proof-ub.tex:256`)**: $\mathsf{reg}^{\mathsf{ts}}_H \le H_0$. -/
theorem stage1Regret_le (M : TrustAwareMAB K) (a_ac : ℕ → Fin K) (H₀ : ℕ) :
    stage1Regret M a_ac H₀ ≤ H₀ :=
  trajRegret_le_horizon M a_ac H₀

/-- Stage 1 conditionally expected regret is at most $H_0$ (`analysis.tex:89`). -/
theorem condExpectedRegret_stage1_le (M : TrustAwareMAB K) (a_pm : ℕ → Fin K) (H₀ : ℕ) :
    condExpectedRegret M a_pm H₀ ≤ H₀ :=
  (condExpectedRegret_mem_Icc M a_pm H₀).2

end RegretDecompositions

end Papers.arxiv_2410_03651

end
