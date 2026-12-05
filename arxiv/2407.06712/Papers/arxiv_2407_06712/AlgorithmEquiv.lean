module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsenii Mustafin, Aleksei Pakharev, Alex
   Olshevsky, Ioannis Ch. Paschalidis, "MDP Geometry, Normalization and Reward Balancing
   Solvers", arXiv:2407.06712 (v1), https://arxiv.org/abs/2407.06712. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06712.DeterministicConvergence

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Policy Iteration, Exact Reward Balancing, Modified-MDP VI, and Stochastic Separations

Algorithmic equivalences and separations between Reward Balancing solvers and Policy Iteration,
Value Iteration, Stochastic Value Iteration, and Synchronous Q-Learning in *MDP Geometry,
Normalization and Reward Balancing Solvers* (`arXiv:2407.06712v1`), under standard Lean axioms.

## Main declarations

* `policyIterationStep`, `policyIterationSeq`, `exactRbsStep`, `exactRbsSeq`, `exactRbsPolicy`,
  `exactRbsPolicy_eq_policyIterationSeq`, `exactRbs_stopping_iff_isOptimalPolicy`: Policy
  Iteration, affine invariance under $\mathcal{L}^\Delta$, Exact Reward Balancing, and its
  trajectory equivalence with Policy Iteration.
* `selfLoopFreeActionVec`, `selfLoopFreeActionVal`, `selfLoopFreeContractionRate`,
  `diagFreeRbsStep`, `diagFreeRbsSeq`, `viSeq`, `selfLoopFreeBellmanOp`,
  `rbsCumDelta_and_greedy_eq_vi_of_selfLoop_zero`,
  `iterate_selfLoopFreeBellmanOp_zero_eq_neg_rbsCumDelta`: diagonal-free RB-S equivalence with
  Value Iteration and self-loop-removed modified-MDP Bellman contraction.
* `stochViSeq`, `sampledRbsReward`, `syncQLearningSeq`, `exists_stochVi_ne_sampledRbs`,
  `not_exists_schedule_syncQLearning_eq_sampledRbs`: stochastic separations of RB-S from
  Stochastic Value Iteration and Synchronous Q-Learning.
* `qBellmanOp`, `qOpt`, `qBellmanOp_eq_self_iff`, `diagFreeRbsStep_eq_self_iff`,
  `rbsStep_eq_self_iff`, `infinite_nonpos_fixedPoints_diagFreeRbsStep_and_rbsStep`: unique
  stationary point of Q-learning versus the infinite stationary set of RB-S.

## Source correspondence

* Section 4 (`main.tex`, line 355), Appendix A.2 (line 604),
  Appendix A.3 (lines 620–631), and Appendix C.1 (Algorithm 3 `alg:pi_analog`, lines 1010–1040):
  Policy Iteration, affine invariance, and Exact Reward Balancing (`policyIterationStep`,
  `policyIterationSeq`, `policyIterationSeq_transformReward`, `exactRbsStep`, `exactRbsSeq`,
  `exactRbsPolicy`, `exactRbsPolicy_eq_policyIterationSeq`,
  `exactRbs_stopping_iff_isOptimalPolicy`).
* Appendix C.4 (`ssec:diag_free_sim`, lines 1123–1159): diagonal-free RB-S, Value Iteration, and
  the self-loop-removed modified MDP (`diagFreeRbsStep`, `diagFreeRbsSeq`, `viSeq`,
  `rbsCumDelta_and_greedy_eq_vi_of_selfLoop_zero`, `selfLoopFreeActionVec`,
  `selfLoopFreeBellmanOp`, `norm_selfLoopFreeBellmanOp_sub_le`,
  `iterate_selfLoopFreeBellmanOp_zero_eq_neg_rbsCumDelta`).
* Appendix C.5 (`ssec:rbs_vi_stoch_diff`, lines 1160–1221): stochastic separations (`stochViSeq`,
  `sampledRbsReward`, `tendsto_sampledRbsStepTerm_zero`, `exists_stochVi_ne_sampledRbs`,
  `syncQLearningSeq`, `not_exists_schedule_syncQLearning_eq_sampledRbs`) and stationary-point
  comparisons (`qBellmanOp`, `qOpt`, `qBellmanOp_eq_self_iff`,
  `infinite_nonpos_fixedPoints_diagFreeRbsStep_and_rbsStep`).
-/

public section

namespace Papers.arxiv_2407_06712

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

private lemma norm_stateMaxReward_sub_le {S A : Type*} [Fintype S] [Fintype A] (st : A → S)
    (hst : Function.Surjective st) (Q₁ Q₂ : A → ℝ) :
    ‖stateMaxReward st hst Q₁ - stateMaxReward st hst Q₂‖ ≤ ‖Q₁ - Q₂‖ := by
  have hle : ∀ (f g : A → ℝ) (s : S),
      stateMaxReward st hst f s - stateMaxReward st hst g s ≤ ‖f - g‖ := fun f g s ↦ by
    obtain ⟨a, hsa, ha⟩ := exists_action_stateMaxReward_eq hst f s
    have hn := norm_le_pi_norm (f - g) a; rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at hn
    linarith [hsa ▸ le_stateMaxReward hst g a]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (Q₁ - Q₂))).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hle Q₂ Q₁ s, norm_sub_rev Q₁ Q₂], hle Q₁ Q₂ s⟩
private lemma abs_sum_toReal_mul_le {S : Type*} [Fintype S] (μ : PMF S) (x : S → ℝ) :
    |∑ s' : S, (μ s').toReal * x s'| ≤ ‖x‖ := by
  calc |∑ s' : S, (μ s').toReal * x s'|
      ≤ ∑ s' : S, (μ s').toReal * ‖x‖ := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun s' _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x s')
            ENNReal.toReal_nonneg)
    _ = ‖x‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-! ### 1. Policy Iteration, Affine Invariance, and Exact Reward Balancing -/

section PolicyIterationAndExactRBS

private lemma greedyPolicy_eq_of_isGreedy_iff {S A : Type*} [Fintype S] [Fintype A] (st : A → S)
    (P : A → PMF S) (hst : Function.Surjective st) (r₁ r₂ : A → ℝ) (γ : ℝ) (v₁ v₂ : S → ℝ)
    (h : ∀ a : A, bellmanActionVal P r₁ γ v₁ a = optBellmanOp st P r₁ hst γ v₁ (st a) ↔
      bellmanActionVal P r₂ γ v₂ a = optBellmanOp st P r₂ hst γ v₂ (st a)) :
    greedyPolicy st P r₁ hst γ v₁ = greedyPolicy st P r₂ hst γ v₂ := by
  ext s; change (exists_action_optBellmanOp_eq st P r₁ hst γ v₁ s).choose =
    (exists_action_optBellmanOp_eq st P r₂ hst γ v₂ s).choose
  have hpq : (fun a ↦ st a = s ∧ bellmanActionVal P r₁ γ v₁ a = optBellmanOp st P r₁ hst γ v₁ s) =
      (fun a ↦ st a = s ∧ bellmanActionVal P r₂ γ v₂ a = optBellmanOp st P r₂ hst γ v₂ s) :=
    funext fun a ↦ propext ⟨fun ⟨hsa, ha⟩ ↦ ⟨hsa, hsa ▸ (h a).mp (hsa.symm ▸ ha)⟩,
      fun ⟨hsa, ha⟩ ↦ ⟨hsa, hsa ▸ (h a).mpr (hsa.symm ▸ ha)⟩⟩
  congr!
lemma optBellmanOp_zero_eq_stateMaxReward {S A : Type*} [Fintype S] [Fintype A] (st : A → S) (P :
    A → PMF S) (r : A → ℝ) (hst : Function.Surjective st) (γ : ℝ) : optBellmanOp st P r hst γ 0 =
    stateMaxReward st hst r := by
  refine le_antisymm ((optBellmanOp_le_iff st P r hst γ 0 _).mpr fun a ↦ by
    simpa [bellmanActionVal_def] using le_stateMaxReward hst r a) fun s ↦
    (stateMaxReward_le_iff hst r s _).mpr fun a hsa ↦ ?_
  have hle := hsa ▸ bellmanActionVal_le_optBellmanOp st P r hst γ 0 a
  simpa [bellmanActionVal_def] using hle
lemma greedyPolicy_zero_reward_eq {S A : Type*} [Fintype S] [Fintype A] (st : A → S) (P : A → PMF
    S) (r : A → ℝ) (hst : Function.Surjective st) (γ : ℝ) (s : S) : r (greedyPolicy st P r hst γ
    0 s) = stateMaxReward st hst r s := by
  have h := bellmanActionVal_greedyPolicy st P r hst γ 0 s
  rw [optBellmanOp_zero_eq_stateMaxReward, bellmanActionVal_def] at h; simpa using h

/-- Transforming rewards by $\mathcal{L}^{-V^\pi}$ sets the value function of $\pi$ to zero. -/
@[simp, grind =] theorem policyVal_transformReward_neg_policyVal {S A : Type*} [Fintype S] {st :
    A → S} (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) :
    policyVal P (transformReward st P γ (-policyVal P r hγ₀ hγ₁ π) r) hγ₀ hγ₁ π = 0 := by
  rw [policyVal_transformReward, add_neg_cancel]

/-- Matrix-vector linear system and inverse formula for the shift $-V^\pi$ in Exact Reward
Balancing. -/
theorem exactRbs_delta_matrix_eq {S A : Type*} [Fintype S] [DecidableEq S] {st : A → S} (P : A →
    PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) : (1 - γ •
    policyTransitionMatrix P π) *ᵥ (-policyVal P r hγ₀ hγ₁ π) = -policyReward r π ∧ -policyVal P
    r hγ₀ hγ₁ π = -((1 - γ • policyTransitionMatrix P π)⁻¹ *ᵥ policyReward r π) :=
  ⟨by rw [Matrix.mulVec_neg, one_sub_smul_policyTransitionMatrix_mulVec_policyVal],
    by rw [policyVal_eq_inv_mulVec P r hγ₀ hγ₁ π]⟩

/-- Transforming rewards by $\mathcal{L}^{-V^\pi}$ replaces each action's reward with its
advantage `advantage P r st hγ₀ hγ₁ a π`. -/
theorem transformReward_neg_policyVal_apply {S A : Type*} [Fintype S] {st : A → S} (P : A → PMF
    S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) (a : A) : transformReward
    st P γ (-policyVal P r hγ₀ hγ₁ π) r a = advantage P r st hγ₀ hγ₁ a π := by
  simp only [transformReward_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
    advantage_def, advantageVal_def]; ring

variable {S A : Type*} [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)

/-- One step of Policy Iteration: evaluate $V^\pi$ and improve via `greedyPolicy`. -/
noncomputable def policyIterationStep (r : A → ℝ) (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0
    ≤ γ) (hγ₁ : γ < 1) (π : Policy st) : Policy st :=
  greedyPolicy st P r hst γ (policyVal P r hγ₀ hγ₁ π)
lemma policyIterationStep_def (r : A → ℝ) (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) : policyIterationStep st P r hst hγ₀ hγ₁ = fun π ↦ greedyPolicy st P r hst γ
    (policyVal P r hγ₀ hγ₁ π) := by rfl
@[simp, grind =] lemma policyIterationStep_apply (r : A → ℝ) (hst : Function.Surjective st) {γ :
    ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) : policyIterationStep st P r hst hγ₀ hγ₁ π =
    greedyPolicy st P r hst γ (policyVal P r hγ₀ hγ₁ π) := by rfl

/-- Iterated Policy Iteration sequence starting from $\pi_0$. -/
noncomputable def policyIterationSeq (r : A → ℝ) (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0
    ≤ γ) (hγ₁ : γ < 1) (π₀ : Policy st) (t : ℕ) : Policy st :=
  (policyIterationStep st P r hst hγ₀ hγ₁)^[t] π₀
lemma policyIterationSeq_def (r : A → ℝ) (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π₀ : Policy st) (t : ℕ) : policyIterationSeq st P r hst hγ₀ hγ₁ π₀ t =
    (policyIterationStep st P r hst hγ₀ hγ₁)^[t] π₀ := by rfl
@[simp, grind =] lemma policyIterationSeq_zero (r : A → ℝ) (hst : Function.Surjective st) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : Policy st) : policyIterationSeq st P r hst hγ₀ hγ₁ π₀ 0 =
    π₀ := by rfl
@[simp, grind =] lemma policyIterationSeq_succ (r : A → ℝ) (hst : Function.Surjective st) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : Policy st) (t : ℕ) : policyIterationSeq st P r hst hγ₀ hγ₁
    π₀ (t + 1) = policyIterationStep st P r hst hγ₀ hγ₁ (policyIterationSeq st P r hst hγ₀ hγ₁ π₀
    t) := Function.iterate_succ_apply' _ t π₀
private lemma policyVal_le_policyBellman_step (r : A → ℝ) (hst : Function.Surjective st) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) : policyVal P r hγ₀ hγ₁ π ≤ policyBellman P r γ
      (policyIterationStep st P r hst hγ₀ hγ₁ π) (policyVal P r hγ₀ hγ₁ π) := fun s ↦ by
  rw [policyIterationStep_apply, policyBellman_greedyPolicy, policyVal_eq_bellman P r hγ₀ hγ₁ π s,
    ← bellmanActionVal_def]
  simpa [π.apply_st s] using bellmanActionVal_le_optBellmanOp st P r hst γ (policyVal P r hγ₀ hγ₁
    π) (π s)

/-- One Policy Iteration step pointwise dominates the value function of the current policy. -/
theorem policyVal_le_policyIterationStep (r : A → ℝ) (hst : Function.Surjective st) {γ : ℝ} (hγ₀
    : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) : policyVal P r hγ₀ hγ₁ π ≤ policyVal P r hγ₀ hγ₁
    (policyIterationStep st P r hst hγ₀ hγ₁ π) :=
  policyVal_le_of_le_policyBellman P r hγ₀ hγ₁
    (policyVal_le_policyBellman_step st P r hst hγ₀ hγ₁ π)

/-- The value functions along a Policy Iteration trajectory form a monotone sequence. -/
theorem policyVal_policyIterationSeq_mono (r : A → ℝ) (hst : Function.Surjective st) {γ : ℝ} (hγ₀
    : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : Policy st) : Monotone (fun t : ℕ ↦ policyVal P r hγ₀ hγ₁
    (policyIterationSeq st P r hst hγ₀ hγ₁ π₀ t)) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [policyIterationSeq_succ]; exact policyVal_le_policyIterationStep st P r hst hγ₀ hγ₁ _

/-- If $\pi$ is not optimal, one step of Policy Iteration strictly improves $V^\pi$ at some
state. -/
theorem exists_policyVal_lt_policyIterationStep_of_not_isOptimalPolicy (r : A → ℝ) (hst :
    Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : Policy st} (hnot : ¬
    IsOptimalPolicy P r hγ₀ hγ₁ π) : ∃ s : S, policyVal P r hγ₀ hγ₁ π s < policyVal P r hγ₀ hγ₁
    (policyIterationStep st P r hst hγ₀ hγ₁ π) s := by
  rw [isOptimalPolicy_iff_forall_advantage_nonpos, not_forall] at hnot
  obtain ⟨a, ha⟩ := hnot; push Not at ha
  refine ⟨st a, policyVal_lt_of_le_of_lt_policyBellman P r hγ₀ hγ₁
    (policyVal_le_policyBellman_step st P r hst hγ₀ hγ₁ π) ?_⟩
  rw [policyIterationStep_apply, policyBellman_greedyPolicy]
  have hle := bellmanActionVal_le_optBellmanOp st P r hst γ (policyVal P r hγ₀ hγ₁ π) a
  rw [advantage_def, advantageVal_def] at ha; rw [bellmanActionVal_def] at hle; linarith

/-- Policy Iteration leaves the value function $V^\pi$ unchanged if and only if $\pi$ is
optimal. -/
theorem policyVal_policyIterationStep_eq_iff_isOptimalPolicy (r : A → ℝ) (hst :
    Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) : policyVal P r
    hγ₀ hγ₁ (policyIterationStep st P r hst hγ₀ hγ₁ π) = policyVal P r hγ₀ hγ₁ π ↔
    IsOptimalPolicy P r hγ₀ hγ₁ π :=
  ⟨fun heq ↦ Classical.byContradiction fun hnot ↦ by
    obtain ⟨s, hlt⟩ := exists_policyVal_lt_policyIterationStep_of_not_isOptimalPolicy st P r hst
      hγ₀ hγ₁ hnot; exact lt_irrefl _ (heq ▸ hlt), fun hopt ↦
    le_antisymm (fun s ↦ hopt _ s) (policyVal_le_policyIterationStep st P r hst hγ₀ hγ₁ π)⟩

/-- Policy Iteration reaches an optimal policy in at most `Fintype.card (Policy st)` steps. -/
theorem exists_le_card_isOptimalPolicy_policyIterationSeq (r : A → ℝ) (hst : Function.Surjective
    st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : Policy st) : ∃ T ≤ Fintype.card (Policy st),
    IsOptimalPolicy P r hγ₀ hγ₁ (policyIterationSeq st P r hst hγ₀ hγ₁ π₀ T) := by
  let f : Fin (Fintype.card (Policy st) + 1) → Policy st :=
    fun i ↦ policyIterationSeq st P r hst hγ₀ hγ₁ π₀ i.1
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hmono := policyVal_policyIterationSeq_mono st P r hst hγ₀ hγ₁ π₀
  have hstep : ∀ {a b : Fin (Fintype.card (Policy st) + 1)}, a < b → f a = f b →
      IsOptimalPolicy P r hγ₀ hγ₁ (f a) := fun {a b} hab heq ↦ by
    rw [← policyVal_policyIterationStep_eq_iff_isOptimalPolicy st P r hst hγ₀ hγ₁,
      ← policyIterationSeq_succ]
    exact le_antisymm ((hmono (Nat.succ_le_of_lt hab)).trans_eq
      (congrArg (policyVal P r hγ₀ hγ₁) heq.symm)) (hmono (Nat.le_succ a.1))
  rcases hij.lt_or_gt with hlt | hgt
  · exact ⟨i.1, Nat.le_of_lt_succ i.2, hstep hlt hfij⟩
  · exact ⟨j.1, Nat.le_of_lt_succ j.2, hstep hgt hfij.symm⟩

/-- Greedy policy selection at $v + \Delta$ under $\mathcal{L}^\Delta$ coincides with greedy
selection at $v$ under $r$. -/
theorem greedyPolicy_transformReward (hst : Function.Surjective st) (γ : ℝ) (Δ : S → ℝ) (r : A →
    ℝ) (v : S → ℝ) : greedyPolicy st P (transformReward st P γ Δ r) hst γ (v + Δ) = greedyPolicy
    st P r hst γ v :=
  greedyPolicy_eq_of_isGreedy_iff st P hst (transformReward st P γ Δ r) r γ (v + Δ) v
    (isGreedyAction_transformReward_iff hst Δ r v)

/-- A single Policy Iteration step is invariant under the reward transformation
$\mathcal{L}^\Delta$. -/
theorem policyIterationStep_transformReward (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (Δ : S → ℝ) (r : A → ℝ) (π : Policy st) : policyIterationStep st P
    (transformReward st P γ Δ r) hst hγ₀ hγ₁ π = policyIterationStep st P r hst hγ₀ hγ₁ π := by
  rw [policyIterationStep_apply, policyIterationStep_apply, policyVal_transformReward,
    greedyPolicy_transformReward]

/-- The entire Policy Iteration trajectory is invariant under the reward transformation
$\mathcal{L}^\Delta$. -/
theorem policyIterationSeq_transformReward (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (Δ : S → ℝ) (r : A → ℝ) (π₀ : Policy st) (t : ℕ) : policyIterationSeq st P
    (transformReward st P γ Δ r) hst hγ₀ hγ₁ π₀ t = policyIterationSeq st P r hst hγ₀ hγ₁ π₀ t :=
    by
  induction t with | zero => simp | succ t ih =>
    rw [policyIterationSeq_succ, policyIterationSeq_succ, ih, policyIterationStep_transformReward]

/-- Policy Iteration on `normalizeRewards` produces the identical policy sequence and optimality
predicates as on the original rewards. -/
theorem policyIterationSeq_normalizeRewards (r : A → ℝ) (hst : Function.Surjective st) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : Policy st) (t : ℕ) : policyIterationSeq st P
    (normalizeRewards st P r hst hγ₀ hγ₁) hst hγ₀ hγ₁ π₀ t = policyIterationSeq st P r hst hγ₀
    hγ₁ π₀ t ∧ (IsOptimalPolicy P (normalizeRewards st P r hst hγ₀ hγ₁) hγ₀ hγ₁
    (policyIterationSeq st P (normalizeRewards st P r hst hγ₀ hγ₁) hst hγ₀ hγ₁ π₀ t) ↔
    IsOptimalPolicy P r hγ₀ hγ₁ (policyIterationSeq st P r hst hγ₀ hγ₁ π₀ t)) := by
  refine ⟨by rw [normalizeRewards_def, policyIterationSeq_transformReward], ?_⟩
  rw [show policyIterationSeq st P (normalizeRewards st P r hst hγ₀ hγ₁) hst hγ₀ hγ₁ π₀ t =
    policyIterationSeq st P r hst hγ₀ hγ₁ π₀ t by
      rw [normalizeRewards_def, policyIterationSeq_transformReward]]
  exact isOptimalPolicy_congr_affineEquivalent (affineEquivalent_normalizeRewards st P hst hγ₀ hγ₁
    r) _

/-- One update of Exact Reward Balancing via $\pi = \arg\max_a r^a$ and $\Delta = -V^\pi$. -/
noncomputable def exactRbsStep (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : A → ℝ) : A → ℝ :=
  transformReward st P γ (-policyVal P r hγ₀ hγ₁ (greedyPolicy st P r hst γ 0)) r
lemma exactRbsStep_def (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : A
    → ℝ) : exactRbsStep st P hst hγ₀ hγ₁ r = transformReward st P γ (-policyVal P r hγ₀ hγ₁
    (greedyPolicy st P r hst γ 0)) r := by rfl

/-- Iterated reward sequence of Exact Reward Balancing starting from $r_0$. -/
noncomputable def exactRbsSeq (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : A → ℝ) (t : ℕ) : A → ℝ := (exactRbsStep st P hst hγ₀ hγ₁)^[t] r₀
lemma exactRbsSeq_def (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A
    → ℝ) (t : ℕ) : exactRbsSeq st P hst hγ₀ hγ₁ r₀ t = (exactRbsStep st P hst hγ₀ hγ₁)^[t] r₀ :=
    by rfl
@[simp, grind =] lemma exactRbsSeq_zero (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁
    : γ < 1) (r₀ : A → ℝ) : exactRbsSeq st P hst hγ₀ hγ₁ r₀ 0 = r₀ := by rfl
@[simp, grind =] lemma exactRbsSeq_succ (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁
    : γ < 1) (r₀ : A → ℝ) (t : ℕ) : exactRbsSeq st P hst hγ₀ hγ₁ r₀ (t + 1) = exactRbsStep st P
    hst hγ₀ hγ₁ (exactRbsSeq st P hst hγ₀ hγ₁ r₀ t) := Function.iterate_succ_apply' _ t r₀

/-- Policy $\pi_t = \arg\max_a r_t^a$ selected at step $t$ of Exact Reward Balancing. -/
noncomputable def exactRbsPolicy (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ <
    1) (r₀ : A → ℝ) (t : ℕ) : Policy st :=
  greedyPolicy st P (exactRbsSeq st P hst hγ₀ hγ₁ r₀ t) hst γ 0
lemma exactRbsPolicy_def (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ :
    A → ℝ) (t : ℕ) : exactRbsPolicy st P hst hγ₀ hγ₁ r₀ t = greedyPolicy st P (exactRbsSeq st P
    hst hγ₀ hγ₁ r₀ t) hst γ 0 := by rfl
@[simp, grind =] lemma exactRbsPolicy_zero (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r₀ : A → ℝ) : exactRbsPolicy st P hst hγ₀ hγ₁ r₀ 0 = greedyPolicy st P r₀ hst
    γ 0 := by rfl

/-- Every reward iterate of Exact Reward Balancing is affine equivalent to the initial reward
function $r_0$. -/
theorem affineEquivalent_exactRbsSeq (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ :
    γ < 1) (r₀ : A → ℝ) (t : ℕ) : AffineEquivalent st P γ r₀ (exactRbsSeq st P hst hγ₀ hγ₁ r₀ t)
    := by
  induction t with | zero => exact (equivalence_affineEquivalent st P γ).refl r₀ | succ t ih =>
    exact (equivalence_affineEquivalent st P γ).trans ih
      ⟨_, by rw [exactRbsSeq_succ, exactRbsStep_def]⟩

/-- At step $t + 1$ of Exact Reward Balancing, each action reward equals its advantage under
$r_0$ with respect to `exactRbsPolicy` at step $t$. -/
theorem exactRbsSeq_succ_apply_eq_advantage (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r₀ : A → ℝ) (t : ℕ) (a : A) : exactRbsSeq st P hst hγ₀ hγ₁ r₀ (t + 1) a =
    advantage P r₀ st hγ₀ hγ₁ a (exactRbsPolicy st P hst hγ₀ hγ₁ r₀ t) := by
  rw [exactRbsSeq_succ, exactRbsStep_def, ← exactRbsPolicy_def,
    transformReward_neg_policyVal_apply]
  exact advantage_congr_affineEquivalent (affineEquivalent_exactRbsSeq st P hst hγ₀ hγ₁ r₀ t) a _

/-- Successive greedy policies of Exact Reward Balancing evolve by `policyIterationStep` on the
original reward function $r_0$. -/
theorem exactRbsPolicy_succ_eq_policyIterationStep (hst : Function.Surjective st) {γ : ℝ} (hγ₀ :
    0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ) (t : ℕ) : exactRbsPolicy st P hst hγ₀ hγ₁ r₀ (t + 1) =
    policyIterationStep st P r₀ hst hγ₀ hγ₁ (exactRbsPolicy st P hst hγ₀ hγ₁ r₀ t) := by
  let r_t := exactRbsSeq st P hst hγ₀ hγ₁ r₀ t; let π_t := exactRbsPolicy st P hst hγ₀ hγ₁ r₀ t
  rw [exactRbsPolicy_def, exactRbsSeq_succ, exactRbsStep_def]
  change greedyPolicy st P (transformReward st P γ (-policyVal P r_t hγ₀ hγ₁ π_t) r_t) hst γ 0 =
    policyIterationStep st P r₀ hst hγ₀ hγ₁ π_t
  rw [show (0 : S → ℝ) = policyVal P r_t hγ₀ hγ₁ π_t + (-policyVal P r_t hγ₀ hγ₁ π_t) from
    (add_neg_cancel _).symm, greedyPolicy_transformReward, ← policyIterationStep_apply]
  obtain ⟨Δ, hΔ⟩ := affineEquivalent_exactRbsSeq st P hst hγ₀ hγ₁ r₀ t
  change policyIterationStep st P (exactRbsSeq st P hst hγ₀ hγ₁ r₀ t) hst hγ₀ hγ₁ π_t = _
  rw [hΔ, policyIterationStep_transformReward]

/-- The policy sequence of Exact Reward Balancing coincides with Policy Iteration started at the
initial reward-maximizing policy. -/
theorem exactRbsPolicy_eq_policyIterationSeq (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r₀ : A → ℝ) (t : ℕ) : exactRbsPolicy st P hst hγ₀ hγ₁ r₀ t =
    policyIterationSeq st P r₀ hst hγ₀ hγ₁ (greedyPolicy st P r₀ hst γ 0) t := by
  induction t with | zero => simp | succ t ih =>
    rw [exactRbsPolicy_succ_eq_policyIterationStep, policyIterationSeq_succ, ih]

/-- Vanishing of all selected rewards (or state-wise maximum rewards) at step $t + 1$ of Exact
Reward Balancing characterizes optimality of $\pi_t$, which persists to $\pi_{t+1}$. -/
theorem exactRbs_stopping_iff_isOptimalPolicy (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤
    γ) (hγ₁ : γ < 1) (r₀ : A → ℝ) (t : ℕ) : ((∀ s : S, exactRbsSeq st P hst hγ₀ hγ₁ r₀ (t + 1)
    (exactRbsPolicy st P hst hγ₀ hγ₁ r₀ (t + 1) s) = 0) ↔ IsOptimalPolicy P r₀ hγ₀ hγ₁
    (exactRbsPolicy st P hst hγ₀ hγ₁ r₀ t)) ∧ ((∀ s : S, stateMaxReward st hst (exactRbsSeq st P
    hst hγ₀ hγ₁ r₀ (t + 1)) s = 0) ↔ IsOptimalPolicy P r₀ hγ₀ hγ₁ (exactRbsPolicy st P hst hγ₀
    hγ₁ r₀ t)) ∧ (IsOptimalPolicy P r₀ hγ₀ hγ₁ (exactRbsPolicy st P hst hγ₀ hγ₁ r₀ t) →
    IsOptimalPolicy P r₀ hγ₀ hγ₁ (exactRbsPolicy st P hst hγ₀ hγ₁ r₀ (t + 1))) := by
  have hrew : ∀ s : S, exactRbsSeq st P hst hγ₀ hγ₁ r₀ (t + 1)
      (exactRbsPolicy st P hst hγ₀ hγ₁ r₀ (t + 1) s) =
      stateMaxReward st hst (exactRbsSeq st P hst hγ₀ hγ₁ r₀ (t + 1)) s :=
    fun s ↦ by rw [exactRbsPolicy_def]; exact greedyPolicy_zero_reward_eq st P _ hst γ s
  have hiff : (∀ s : S, stateMaxReward st hst (exactRbsSeq st P hst hγ₀ hγ₁ r₀ (t + 1)) s = 0) ↔
      IsOptimalPolicy P r₀ hγ₀ hγ₁ (exactRbsPolicy st P hst hγ₀ hγ₁ r₀ t) := by
    rw [isOptimalPolicy_iff_forall_advantage_nonpos]
    refine ⟨fun hz a ↦ (exactRbsSeq_succ_apply_eq_advantage st P hst hγ₀ hγ₁ r₀ t a).symm.trans_le
      ((le_stateMaxReward hst _ a).trans_eq (hz (st a))), fun hle s ↦ le_antisymm
        ((stateMaxReward_le_iff hst _ s 0).mpr fun a _ ↦
          (exactRbsSeq_succ_apply_eq_advantage st P hst hγ₀ hγ₁ r₀ t a).trans_le (hle a)) ?_⟩
    have hge := le_stateMaxReward hst (exactRbsSeq st P hst hγ₀ hγ₁ r₀ (t + 1))
      (exactRbsPolicy st P hst hγ₀ hγ₁ r₀ t s)
    rwa [(exactRbsPolicy st P hst hγ₀ hγ₁ r₀ t).apply_st s,
      exactRbsSeq_succ_apply_eq_advantage, advantage_apply_self] at hge
  refine ⟨by simp only [hrew, hiff], hiff, fun hopt π' s ↦ ?_⟩
  rw [exactRbsPolicy_eq_policyIterationSeq] at hopt ⊢
  exact (hopt π' s).trans
    (policyVal_policyIterationSeq_mono st P r₀ hst hγ₀ hγ₁ _ (Nat.le_succ t) s)

end PolicyIterationAndExactRBS

/-! ### 2. Diagonal-Free RB-S, Value Iteration, and Self-Loop-Removed Modified MDP -/

section DiagonalFreeAndModifiedMDP

/-- Self-loop-removed action vector $(1 - \gamma P(\mathrm{st}(a) \mid a))^{-1} a^+$. -/
noncomputable def selfLoopFreeActionVec {S A : Type*} (st : A → S) (P : A → PMF S) (r : A → ℝ) (γ
    : ℝ) (a : A) : Option S → ℝ := (1 - γ * (P a (st a)).toReal)⁻¹ • actionVec st P r γ a
lemma selfLoopFreeActionVec_def {S A : Type*} (st : A → S) (P : A → PMF S) (r : A → ℝ) (γ : ℝ) (a
    : A) : selfLoopFreeActionVec st P r γ a = (1 - γ * (P a (st a)).toReal)⁻¹ • actionVec st P r
    γ a := by rfl
@[simp, grind =] lemma selfLoopFreeActionVec_none {S A : Type*} (st : A → S) (P : A → PMF S) (r :
    A → ℝ) (γ : ℝ) (a : A) : selfLoopFreeActionVec st P r γ a none = r a / (1 - γ * (P a (st
    a)).toReal) := by
  rw [selfLoopFreeActionVec_def, Pi.smul_apply, actionVec_none, smul_eq_mul, inv_mul_eq_div]
@[simp, grind =] lemma selfLoopFreeActionVec_some_self {S A : Type*} (st : A → S) (P : A → PMF S)
    (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {a : A} {s : S} (h : st a = s) :
    selfLoopFreeActionVec st P r γ a (some s) = -1 := by
  subst h; have hden := (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a (st a)).ne'
  rw [selfLoopFreeActionVec_def, Pi.smul_apply, actionVec_some_self st P r γ rfl, smul_eq_mul]
  field_simp [hden]; ring
@[simp, grind =] lemma selfLoopFreeActionVec_some_ne {S A : Type*} (st : A → S) (P : A → PMF S)
    (r : A → ℝ) (γ : ℝ) {a : A} {s : S} (h : st a ≠ s) : selfLoopFreeActionVec st P r γ a (some
    s) = (γ * (P a s).toReal) / (1 - γ * (P a (st a)).toReal) := by
  rw [selfLoopFreeActionVec_def, Pi.smul_apply, actionVec_some_ne st P r γ h, smul_eq_mul,
    inv_mul_eq_div]
private lemma sum_erase_toReal {S : Type*} [Fintype S] [DecidableEq S] (μ : PMF S) (s : S) : ∑ s'
    ∈ Finset.univ.erase s, (μ s').toReal = 1 - (μ s).toReal := by
  linarith [(Finset.add_sum_erase Finset.univ (fun s' ↦ (μ s').toReal) (Finset.mem_univ s)).trans
    (PMF.sum_toReal_eq_one μ)]

/-- Self-loop-removed action value $(r(a) + \gamma \sum_{s' \neq \mathrm{st}(a)} P(s' \mid a)
v(s')) / (1 - \gamma P(\mathrm{st}(a) \mid a))$. -/
noncomputable def selfLoopFreeActionVal {S A : Type*} [Fintype S] (st : A → S) (P : A → PMF S) (r
    : A → ℝ) (γ : ℝ) (v : S → ℝ) (a : A) : ℝ := by
  classical
  exact (r a + γ * ∑ s' ∈ Finset.univ.erase (st a), (P a s').toReal * v s') /
    (1 - γ * (P a (st a)).toReal)
lemma selfLoopFreeActionVal_apply {S A : Type*} [Fintype S] [DecidableEq S] (st : A → S) (P : A →
    PMF S) (r : A → ℝ) (γ : ℝ) (v : S → ℝ) (a : A) : selfLoopFreeActionVal st P r γ v a = (r a +
    γ * ∑ s' ∈ Finset.univ.erase (st a), (P a s').toReal * v s') / (1 - γ * (P a (st a)).toReal)
    := by
  classical
  rw [selfLoopFreeActionVal]; congr 3; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext s'; simp
private lemma advantageVal_eq_mul_selfLoopFreeActionVal_sub {S A : Type*} [Fintype S] (st : A →
    S) (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v : S → ℝ) (a : A) :
    advantageVal P r st γ a v = (1 - γ * (P a (st a)).toReal) * (selfLoopFreeActionVal st P r γ v
    a - v (st a)) := by
  classical
  have hden := (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a (st a)).ne'
  rw [advantageVal_def, selfLoopFreeActionVal_apply,
    ← Finset.add_sum_erase Finset.univ (fun s' ↦ (P a s').toReal * v s')
      (Finset.mem_univ (st a))]
  field_simp [hden]; ring
/-- For $0 \le \gamma < 1$, orthogonality of `selfLoopFreeActionVec` to `policyVec v` is
equivalent to orthogonality of `actionVec` to `policyVec v`. -/
theorem selfLoopFreeActionVec_dotProduct_policyVec_eq_zero_iff {S A : Type*} [Fintype S] (st : A
    → S) (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (a : A) (v : S → ℝ) :
    selfLoopFreeActionVec st P r γ a ⬝ᵥ policyVec v = 0 ↔ actionVec st P r γ a ⬝ᵥ policyVec v = 0
    := by
  rw [selfLoopFreeActionVec_def, smul_dotProduct, smul_eq_mul,
    mul_eq_zero_iff_left (inv_ne_zero (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a (st a)).ne')]
/-- When $P(\mathrm{st}(a) \mid a) < 1$, off-diagonal transitions normalize to $1$ and decompose
`selfLoopFreeActionVec` dot products with action-dependent discount factor. -/
theorem selfLoopFreeActionVec_varDiscount_decomposition {S A : Type*} [Fintype S] [DecidableEq S]
    (st : A → S) (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {a : A} (hp : (P
    a (st a)).toReal < 1) (v : S → ℝ) : (∑ s' ∈ Finset.univ.erase (st a), (P a s').toReal / (1 -
    (P a (st a)).toReal) = 1) ∧ selfLoopFreeActionVec st P r γ a ⬝ᵥ policyVec v = r a / (1 - γ *
    (P a (st a)).toReal) - v (st a) + (γ * (1 - (P a (st a)).toReal) / (1 - γ * (P a (st
    a)).toReal)) * ∑ s' ∈ Finset.univ.erase (st a), ((P a s').toReal / (1 - (P a (st a)).toReal))
    * v s' := by
  have hp_ne : 1 - (P a (st a)).toReal ≠ 0 := (sub_pos.mpr hp).ne'
  have hden_ne := (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a (st a)).ne'
  refine ⟨by rw [← Finset.sum_div, sum_erase_toReal, div_self hp_ne], ?_⟩
  rw [selfLoopFreeActionVec_def, smul_dotProduct, smul_eq_mul, actionVec_dotProduct_policyVec,
    advantageVal_eq_mul_selfLoopFreeActionVal_sub st P r hγ₀ hγ₁ v a,
    inv_mul_cancel_left₀ hden_ne, selfLoopFreeActionVal_apply, show ∑ s' ∈ Finset.univ.erase
      (st a), ((P a s').toReal / (1 - (P a (st a)).toReal)) * v s' =
      (∑ s' ∈ Finset.univ.erase (st a), (P a s').toReal * v s') / (1 - (P a (st a)).toReal) by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ div_mul_eq_mul_div _ _ _]
  field_simp [hp_ne, hden_ne]; ring

/-- Worst-case variable-discount contraction factor for the self-loop-removed modified MDP. -/
noncomputable def selfLoopFreeContractionRate {S A : Type*} [Fintype A] [Nonempty A] (st : A → S)
    (P : A → PMF S) (γ : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun a : A ↦
    (γ - γ * (P a (st a)).toReal) / (1 - γ * (P a (st a)).toReal)
lemma selfLoopFreeContractionRate_def {S A : Type*} [Fintype A] [Nonempty A] (st : A → S) (P : A
    → PMF S) (γ : ℝ) : selfLoopFreeContractionRate st P γ = Finset.univ.sup' Finset.univ_nonempty
    fun a : A ↦ (γ - γ * (P a (st a)).toReal) / (1 - γ * (P a (st a)).toReal) := by rfl
/-- When $0 \le \gamma < 1$, `selfLoopFreeContractionRate` lies in $[0, \gamma]$ and is strictly
less than $1$. -/
theorem selfLoopFreeContractionRate_bounds {S A : Type*} [Fintype A] [Nonempty A] (st : A → S) (P
    : A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : 0 ≤ selfLoopFreeContractionRate st P γ ∧
    selfLoopFreeContractionRate st P γ ≤ γ ∧ selfLoopFreeContractionRate st P γ < 1 := by
  rw [selfLoopFreeContractionRate_def]
  let g : A → ℝ := fun a ↦ (γ - γ * (P a (st a)).toReal) / (1 - γ * (P a (st a)).toReal)
  have hterm : ∀ a : A, 0 ≤ g a ∧ g a ≤ γ := fun a ↦ by
    have hp0 : 0 ≤ (P a (st a)).toReal := ENNReal.toReal_nonneg
    have hp1 : (P a (st a)).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (P a) (st a))
    have hden := one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a (st a)
    exact ⟨div_nonneg (by nlinarith) hden.le, (div_le_iff₀ hden).mpr
      (by nlinarith [show 0 ≤ γ * (1 - γ) * (P a (st a)).toReal by positivity])⟩
  have hle : Finset.univ.sup' Finset.univ_nonempty g ≤ γ :=
    Finset.sup'_le _ _ fun a _ ↦ (hterm a).2
  exact ⟨(hterm (Classical.arbitrary A)).1.trans
    (Finset.le_sup' g (Finset.mem_univ (Classical.arbitrary A))), hle, hle.trans_lt hγ₁⟩
/-- When all self-loop probabilities vanish, the RB-S shift `rbsDelta` equals
`-stateMaxReward st hst r`. -/
theorem rbsDelta_eq_neg_stateMaxReward_of_selfLoop_zero {S A : Type*} [Fintype A] {st : A → S} {P
    : A → PMF S} (hst : Function.Surjective st) (hloop : ∀ a : A, (P a (st a)).toReal = 0) (γ :
    ℝ) (r : A → ℝ) : rbsDelta st P hst γ r = -stateMaxReward st hst r := by
  ext s; rw [Pi.neg_apply, eq_neg_iff_add_eq_zero]; apply le_antisymm
  · have hle : stateMaxReward st hst r s ≤ -rbsDelta st P hst γ r s :=
      (stateMaxReward_le_iff hst r s _).mpr fun a hsa ↦ by
        have hdiv := div_le_neg_rbsDelta st P hst γ r hsa
        rwa [← hsa, hloop a, mul_zero, sub_zero, div_one, hsa] at hdiv
    linarith
  · obtain ⟨a, hsa, ha_eq⟩ := exists_action_rbsDelta_eq st P hst γ r s
    rw [← hsa, hloop a, mul_zero, sub_zero, div_one, hsa] at ha_eq
    linarith [hsa ▸ le_stateMaxReward hst r a]

variable {S A : Type*} [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)

/-- Diagonal-free RB-S reward update $r_{t+1} = \mathcal{L}^{-R_t} r_t$. -/
noncomputable def diagFreeRbsStep (hst : Function.Surjective st) (γ : ℝ) (r : A → ℝ) : A → ℝ :=
  transformReward st P γ (-stateMaxReward st hst r) r
lemma diagFreeRbsStep_def (hst : Function.Surjective st) (γ : ℝ) (r : A → ℝ) : diagFreeRbsStep st
    P hst γ r = transformReward st P γ (-stateMaxReward st hst r) r := by rfl
@[simp, grind =] lemma diagFreeRbsStep_apply (hst : Function.Surjective st) (γ : ℝ) (r : A → ℝ)
    (a : A) : diagFreeRbsStep st P hst γ r a = r a - stateMaxReward st hst r (st a) + γ * ∑ s' :
    S, (P a s').toReal * stateMaxReward st hst r s' := by
  simp only [diagFreeRbsStep_def, transformReward_apply, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib]; ring

/-- Iterated diagonal-free RB-S reward sequence starting from $r_0$. -/
noncomputable def diagFreeRbsSeq (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) :
    A → ℝ := (diagFreeRbsStep st P hst γ)^[t] r₀
lemma diagFreeRbsSeq_def (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) :
    diagFreeRbsSeq st P hst γ r₀ t = (diagFreeRbsStep st P hst γ)^[t] r₀ := by rfl
@[simp, grind =] lemma diagFreeRbsSeq_zero (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) :
    diagFreeRbsSeq st P hst γ r₀ 0 = r₀ := by rfl
@[simp, grind =] lemma diagFreeRbsSeq_succ (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (t
    : ℕ) : diagFreeRbsSeq st P hst γ r₀ (t + 1) = diagFreeRbsStep st P hst γ (diagFreeRbsSeq st P
    hst γ r₀ t) := Function.iterate_succ_apply' _ t r₀
/-- When all self-loop probabilities vanish, `rbsStep` coincides with `diagFreeRbsStep`. -/
theorem rbsStep_eq_diagFreeRbsStep_of_selfLoop_zero {st : A → S} {P : A → PMF S} (hst :
    Function.Surjective st) (hloop : ∀ a : A, (P a (st a)).toReal = 0) (γ : ℝ) (r : A → ℝ) :
    rbsStep st P hst γ r = diagFreeRbsStep st P hst γ r := by
  rw [rbsStep_def, diagFreeRbsStep_def, rbsDelta_eq_neg_stateMaxReward_of_selfLoop_zero hst hloop]
/-- When all self-loop probabilities vanish, the RB-S reward sequence coincides with
`diagFreeRbsSeq` at every step. -/
theorem rbsSeq_eq_diagFreeRbsSeq_of_selfLoop_zero {st : A → S} {P : A → PMF S} (hst :
    Function.Surjective st) (hloop : ∀ a : A, (P a (st a)).toReal = 0) (γ : ℝ) (r₀ : A → ℝ) (t :
    ℕ) : rbsSeq st P hst γ r₀ t = diagFreeRbsSeq st P hst γ r₀ t := by
  induction t with | zero => simp | succ t ih =>
    rw [rbsSeq_succ, diagFreeRbsSeq_succ, ih,
      rbsStep_eq_diagFreeRbsStep_of_selfLoop_zero hst hloop]

/-- Value Iteration sequence $V_t = (T^*)^t(0)$ initialized at $V_0 = 0$. -/
noncomputable def viSeq (r₀ : A → ℝ) (hst : Function.Surjective st) (γ : ℝ) (t : ℕ) : S → ℝ :=
  (optBellmanOp st P r₀ hst γ)^[t] 0
lemma viSeq_def (r₀ : A → ℝ) (hst : Function.Surjective st) (γ : ℝ) (t : ℕ) : viSeq st P r₀ hst γ
    t = (optBellmanOp st P r₀ hst γ)^[t] 0 := by rfl
@[simp, grind =] lemma viSeq_zero (r₀ : A → ℝ) (hst : Function.Surjective st) (γ : ℝ) : viSeq st
    P r₀ hst γ 0 = 0 := by rfl
@[simp, grind =] lemma viSeq_succ (r₀ : A → ℝ) (hst : Function.Surjective st) (γ : ℝ) (t : ℕ) :
    viSeq st P r₀ hst γ (t + 1) = optBellmanOp st P r₀ hst γ (viSeq st P r₀ hst γ t) :=
  Function.iterate_succ_apply' _ t 0
private lemma stateMaxReward_transformReward_neg (hst : Function.Surjective st) (γ : ℝ) (r₀ : A →
    ℝ) (v : S → ℝ) : stateMaxReward st hst (transformReward st P γ (-v) r₀) = optBellmanOp st P
    r₀ hst γ v - v := by
  rw [← optBellmanOp_zero_eq_stateMaxReward st P _ hst γ,
    show (0 : S → ℝ) = v + (-v) from (add_neg_cancel v).symm, optBellmanOp_transformReward,
    sub_eq_add_neg]
/-- At step $t$, `diagFreeRbsSeq` equals the initial reward function $r_0$ transformed by
$\mathcal{L}^{-V_t}$ along the Value Iteration sequence `viSeq`. -/
theorem diagFreeRbsSeq_eq_transformReward_neg_vi (hst : Function.Surjective st) (γ : ℝ) (r₀ : A →
    ℝ) (t : ℕ) : diagFreeRbsSeq st P hst γ r₀ t = transformReward st P γ (-viSeq st P r₀ hst γ t)
    r₀ := by
  induction t with | zero => simp | succ t ih =>
    rw [diagFreeRbsSeq_succ, diagFreeRbsStep_def, ih, stateMaxReward_transformReward_neg,
      transformReward_add, viSeq_succ]
    congr 1; ext s; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
/-- Each action reward in `diagFreeRbsSeq` at step $t$ equals its advantage relative to the
Value Iteration iterate `viSeq` at step $t$. -/
theorem diagFreeRbsSeq_apply_eq_advantageVal (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ)
    (t : ℕ) (a : A) : diagFreeRbsSeq st P hst γ r₀ t a = advantageVal P r₀ st γ a (viSeq st P r₀
    hst γ t) := by
  rw [diagFreeRbsSeq_eq_transformReward_neg_vi, transformReward_apply, advantageVal_def]
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring
/-- The state-wise maximum reward of `diagFreeRbsSeq` at step $t$ equals the Value Iteration
increment $V_{t+1}(s) - V_t(s)$. -/
theorem stateMaxReward_diagFreeRbsSeq_eq_vi_sub (hst : Function.Surjective st) (γ : ℝ) (r₀ : A →
    ℝ) (t : ℕ) (s : S) : stateMaxReward st hst (diagFreeRbsSeq st P hst γ r₀ t) s = viSeq st P r₀
    hst γ (t + 1) s - viSeq st P r₀ hst γ t s := by
  rw [diagFreeRbsSeq_eq_transformReward_neg_vi, stateMaxReward_transformReward_neg,
    Pi.sub_apply, viSeq_succ]
/-- Summing the state-wise maximum rewards of `diagFreeRbsSeq` over $0 \le k < t$ recovers the
Value Iteration iterate `viSeq` at step $t$. -/
theorem sum_stateMaxReward_diagFreeRbsSeq_eq_vi (hst : Function.Surjective st) (γ : ℝ) (r₀ : A →
    ℝ) (t : ℕ) : ∑ k ∈ Finset.range t, stateMaxReward st hst (diagFreeRbsSeq st P hst γ r₀ k) =
    viSeq st P r₀ hst γ t := by
  induction t with | zero => simp | succ t ih =>
    rw [Finset.sum_range_succ, ih]; ext s
    rw [Pi.add_apply, stateMaxReward_diagFreeRbsSeq_eq_vi_sub]; ring
/-- Without self-loops, the cumulative RB-S shift equals $-V_t$ and reward-maximizing actions
coincide with greedy Value Iteration actions. -/
theorem rbsCumDelta_and_greedy_eq_vi_of_selfLoop_zero {st : A → S} {P : A → PMF S} (hst :
    Function.Surjective st) (hloop : ∀ a : A, (P a (st a)).toReal = 0) (γ : ℝ) (r₀ : A → ℝ) (t :
    ℕ) : rbsCumDelta st P hst γ r₀ t = -viSeq st P r₀ hst γ t ∧ (∀ a : A, rbsSeq st P hst γ r₀ t
    a = stateMaxReward st hst (rbsSeq st P hst γ r₀ t) (st a) ↔ bellmanActionVal P r₀ γ (viSeq st
    P r₀ hst γ t) a = optBellmanOp st P r₀ hst γ (viSeq st P r₀ hst γ t) (st a)) := by
  refine ⟨?_, fun a ↦ ?_⟩
  · rw [rbsCumDelta_def, ← sum_stateMaxReward_diagFreeRbsSeq_eq_vi st P hst γ r₀ t,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [rbsSeq_eq_diagFreeRbsSeq_of_selfLoop_zero hst hloop,
        rbsDelta_eq_neg_stateMaxReward_of_selfLoop_zero hst hloop]
  · rw [rbsSeq_eq_diagFreeRbsSeq_of_selfLoop_zero hst hloop,
      stateMaxReward_diagFreeRbsSeq_eq_vi_sub, diagFreeRbsSeq_apply_eq_advantageVal,
      viSeq_succ, advantageVal_def, bellmanActionVal_def]
    constructor <;> intro h <;> linarith

/-- Bellman operator of the self-loop-removed modified MDP. -/
noncomputable def selfLoopFreeBellmanOp (r : A → ℝ) (hst : Function.Surjective st) (γ : ℝ) (v : S
    → ℝ) : S → ℝ := stateMaxReward st hst (selfLoopFreeActionVal st P r γ v)
lemma selfLoopFreeBellmanOp_def (r : A → ℝ) (hst : Function.Surjective st) (γ : ℝ) (v : S → ℝ) :
    selfLoopFreeBellmanOp st P r hst γ v = stateMaxReward st hst (selfLoopFreeActionVal st P r γ
    v) := by rfl
private lemma selfLoopFreeBellmanOp_eq_sub_rbsDelta (r : A → ℝ) (hst : Function.Surjective st) {γ
    : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v : S → ℝ) : selfLoopFreeBellmanOp st P r hst γ v = v -
    rbsDelta st P hst γ (transformReward st P γ (-v) r) := by
  let r' := transformReward st P γ (-v) r
  have hratio : ∀ a : A, r' a / (1 - γ * (P a (st a)).toReal) =
      selfLoopFreeActionVal st P r γ v a - v (st a) := fun a ↦ by
    have hadv : r' a = advantageVal P r st γ a v := by
      simp only [r', transformReward_apply, advantageVal_def, Pi.neg_apply, mul_neg,
        Finset.sum_neg_distrib]; ring
    rw [hadv, advantageVal_eq_mul_selfLoopFreeActionVal_sub st P r hγ₀ hγ₁ v a,
      mul_div_cancel_left₀ _ (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a (st a)).ne']
  rw [selfLoopFreeBellmanOp_def]; ext s; rw [Pi.sub_apply]; apply le_antisymm
  · refine (stateMaxReward_le_iff hst _ s _).mpr fun a hsa ↦ ?_
    have hdiv := div_le_neg_rbsDelta st P hst γ r' hsa; rw [← hsa, hratio a, hsa] at hdiv
    change selfLoopFreeActionVal st P r γ v a ≤ v s - rbsDelta st P hst γ r' s; linarith
  · obtain ⟨a, hsa, ha_eq⟩ := exists_action_rbsDelta_eq st P hst γ r' s
    have hle := hsa ▸ le_stateMaxReward hst (selfLoopFreeActionVal st P r γ v) a
    have hr := hratio a; rw [hsa] at hr; rw [hr] at ha_eq; linarith
/-- The optimal value function $V^*$ is a fixed point of `selfLoopFreeBellmanOp`. -/
@[simp, grind =] theorem selfLoopFreeBellmanOp_optVal (r : A → ℝ) (hst : Function.Surjective st)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : selfLoopFreeBellmanOp st P r hst γ (optVal st P r hst
    hγ₀ hγ₁) = optVal st P r hst hγ₀ hγ₁ := by
  let r_n := normalizeRewards st P r hst hγ₀ hγ₁
  rw [selfLoopFreeBellmanOp_eq_sub_rbsDelta st P r hst hγ₀ hγ₁, ← normalizeRewards_def]
  obtain ⟨hr, hz⟩ := (isNormalMDP_iff_forall_nonpos_and_exists_zero st P r_n hst hγ₀ hγ₁).mp
    (isNormalMDP_normalizeRewards st P r hst hγ₀ hγ₁)
  have hmax : ∀ s : S, stateMaxReward st hst r_n s = 0 := fun s ↦
    le_antisymm ((stateMaxReward_le_iff hst r_n s 0).mpr fun a _ ↦ hr a) (by
      obtain ⟨a, hsa, ha0⟩ := hz s; have h := le_stateMaxReward hst r_n a; rwa [hsa, ha0] at h)
  rw [show rbsDelta st P hst γ r_n = 0 from funext fun s ↦
    rbsDelta_eq_zero_of_stateMaxReward_eq_zero st P hst hγ₀ hγ₁ hr (hmax s), sub_zero]
/-- The modified Bellman operator `selfLoopFreeBellmanOp` is Lipschitz with constant
`selfLoopFreeContractionRate st P γ`. -/
theorem norm_selfLoopFreeBellmanOp_sub_le [Nonempty A] (r : A → ℝ) (hst : Function.Surjective st)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v w : S → ℝ) : ‖selfLoopFreeBellmanOp st P r hst γ v -
    selfLoopFreeBellmanOp st P r hst γ w‖ ≤ selfLoopFreeContractionRate st P γ * ‖v - w‖ := by
  classical
  have hbds := selfLoopFreeContractionRate_bounds st P hγ₀ hγ₁
  rw [selfLoopFreeBellmanOp_def, selfLoopFreeBellmanOp_def]
  refine (norm_stateMaxReward_sub_le st hst _ _).trans
    ((pi_norm_le_iff_of_nonneg (mul_nonneg hbds.1 (norm_nonneg (v - w)))).mpr fun a ↦ ?_)
  have hden := one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a (st a)
  rw [Pi.sub_apply, Real.norm_eq_abs, selfLoopFreeActionVal_apply, selfLoopFreeActionVal_apply,
    ← sub_div, show r a + γ * ∑ s' ∈ Finset.univ.erase (st a), (P a s').toReal * v s' -
      (r a + γ * ∑ s' ∈ Finset.univ.erase (st a), (P a s').toReal * w s') =
      γ * ∑ s' ∈ Finset.univ.erase (st a), (P a s').toReal * (v s' - w s') by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring, abs_div, abs_of_pos hden]
  have hnum : |γ * ∑ s' ∈ Finset.univ.erase (st a), (P a s').toReal * (v s' - w s')| ≤
      (γ - γ * (P a (st a)).toReal) * ‖v - w‖ := by
    rw [abs_mul, abs_of_nonneg hγ₀]
    calc γ * |∑ s' ∈ Finset.univ.erase (st a), (P a s').toReal * (v s' - w s')|
        ≤ γ * ∑ s' ∈ Finset.univ.erase (st a), (P a s').toReal * ‖v - w‖ :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun s' _ ↦ by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left
                (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - w) s')
                ENNReal.toReal_nonneg)) hγ₀
      _ = (γ - γ * (P a (st a)).toReal) * ‖v - w‖ := by
          rw [← Finset.sum_mul, sum_erase_toReal]; ring
  rw [selfLoopFreeContractionRate_def]
  refine (div_le_div_of_nonneg_right hnum hden.le).trans ((mul_div_right_comm _ _ _).trans_le ?_)
  exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun b : A ↦
    (γ - γ * (P b (st b)).toReal) / (1 - γ * (P b (st b)).toReal)) (mem_univ a)) (norm_nonneg _)
/-- Iterates of `selfLoopFreeBellmanOp` starting from $0$ equal the negated cumulative RB-S
shift `-rbsCumDelta` at every step $t$. -/
theorem iterate_selfLoopFreeBellmanOp_zero_eq_neg_rbsCumDelta (r₀ : A → ℝ) (hst :
    Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (t : ℕ) : (selfLoopFreeBellmanOp
    st P r₀ hst γ)^[t] 0 = -rbsCumDelta st P hst γ r₀ t := by
  induction t with | zero => simp | succ t ih =>
    rw [Function.iterate_succ_apply', ih, selfLoopFreeBellmanOp_eq_sub_rbsDelta st P r₀ hst hγ₀
      hγ₁, neg_neg, ← rbsSeq_eq_transformReward_rbsCumDelta, rbsCumDelta_succ]
    ext s; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; ring
end DiagonalFreeAndModifiedMDP

/-! ### 3. Stochastic RB-S vs. Stochastic VI and Synchronous Q-Learning -/

section StochasticComparisons
private lemma stateMaxReward_sub_state {S A : Type*} [Fintype A] (st : A → S) (hst :
    Function.Surjective st) (r : A → ℝ) (w : S → ℝ) (s : S) : stateMaxReward st hst (fun a ↦ r a
    - w (st a)) s = stateMaxReward st hst r s - w s := by
  refine le_antisymm ((stateMaxReward_le_iff hst _ s _).mpr fun a hsa ↦ ?_) ?_
  · linarith [hsa ▸ le_stateMaxReward hst r a, show w (st a) = w s from congrArg w hsa]
  · obtain ⟨a, hsa, ha_eq⟩ := exists_action_stateMaxReward_eq hst r s
    have hle : r a - w (st a) ≤ stateMaxReward st hst (fun b ↦ r b - w (st b)) s :=
      hsa ▸ le_stateMaxReward hst (fun b ↦ r b - w (st b)) a
    rw [hsa, ha_eq] at hle; linarith
private lemma eq_zero_of_transformReward_eq_self {S A : Type*} [Fintype S] {st : A → S} (P : A →
    PMF S) (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Δ : S → ℝ} {r : A
    → ℝ} (h : transformReward st P γ Δ r = r) : Δ = 0 := by
  have hnorm : ‖Δ‖ ≤ γ * ‖Δ‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg Δ))).mpr fun s ↦ ?_
    obtain ⟨a, hsa⟩ := hst s; have ha := congr_fun h a; rw [transformReward_apply, hsa] at ha
    rw [Real.norm_eq_abs, show Δ s = γ * ∑ s' : S, (P a s').toReal * Δ s' by linarith,
      abs_mul, abs_of_nonneg hγ₀]
    exact mul_le_mul_of_nonneg_left (abs_sum_toReal_mul_le (P a) Δ) hγ₀
  exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg Δ]) (norm_nonneg Δ))
private lemma stateMaxReward_id_eq {X : Type*} [Fintype X] (f : X → ℝ) : stateMaxReward (id : X →
    X) Function.surjective_id f = f :=
  funext fun x ↦ le_antisymm
    ((stateMaxReward_le_iff Function.surjective_id f x (f x)).mpr fun a ha ↦ by
      rw [id] at ha; rw [ha]) (le_stateMaxReward Function.surjective_id f x)
private lemma le_mulVec_of_isStochasticMatrix {S A : Type*} [Fintype S] {M : Matrix A S ℝ} (hM :
    IsStochasticMatrix M) {v : S → ℝ} {lo : ℝ} (hlo : ∀ s : S, lo ≤ v s) (a : A) : lo ≤ (M *ᵥ v)
    a := by
  rw [Matrix.mulVec, dotProduct]
  calc lo = ∑ s' : S, M a s' * lo := by rw [← Finset.sum_mul, hM.row_sum a, one_mul]
    _ ≤ ∑ s' : S, M a s' * v s' :=
      Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hlo s') (hM.nonneg a s')
private lemma mulVec_nonpos_of_isStochasticMatrix {S A : Type*} [Fintype S] {M : Matrix A S ℝ}
    (hM : IsStochasticMatrix M) {v : S → ℝ} (hhi : ∀ s : S, v s ≤ 0) (a : A) : (M *ᵥ v) a ≤ 0 :=
  Finset.sum_nonpos fun s' _ ↦ mul_nonpos_of_nonneg_of_nonpos (hM.nonneg a s') (hhi s')

variable {S A : Type*} [Fintype S] [Fintype A] (st : A → S) (hst : Function.Surjective st)

/-- Stochastic Value Iteration sequence $V_0 = 0$, $V_{t+1} = \max_a (r_0 + \gamma P_t V_t)$. -/
noncomputable def stochViSeq (γ : ℝ) (r₀ : A → ℝ) (Pseq : ℕ → Matrix A S ℝ) : ℕ → S → ℝ
  | 0 => 0
  | t + 1 => stateMaxReward st hst (fun a ↦ r₀ a + γ * (Pseq t *ᵥ stochViSeq γ r₀ Pseq t) a)
@[simp, grind =] lemma stochViSeq_zero (γ : ℝ) (r₀ : A → ℝ) (Pseq : ℕ → Matrix A S ℝ) :
    stochViSeq st hst γ r₀ Pseq 0 = 0 := by rfl
@[simp, grind =] lemma stochViSeq_succ (γ : ℝ) (r₀ : A → ℝ) (Pseq : ℕ → Matrix A S ℝ) (t : ℕ) :
    stochViSeq st hst γ r₀ Pseq (t + 1) = stateMaxReward st hst (fun a ↦ r₀ a + γ * (Pseq t *ᵥ
    stochViSeq st hst γ r₀ Pseq t) a) := by rfl
/-- Telescoping representation of consecutive Stochastic Value Iteration increments
$V_{t+1}(s) - V_t(s)$ under the sampled matrix $P_t$. -/
theorem stochViSeq_succ_sub_eq (γ : ℝ) (r₀ : A → ℝ) (Pseq : ℕ → Matrix A S ℝ) (t : ℕ) (s : S) :
    stochViSeq st hst γ r₀ Pseq (t + 1) s - stochViSeq st hst γ r₀ Pseq t s = stateMaxReward st
    hst (fun a ↦ r₀ a + γ * (Pseq t *ᵥ ∑ i ∈ Finset.range t, (stochViSeq st hst γ r₀ Pseq (i + 1)
    - stochViSeq st hst γ r₀ Pseq i)) a - (∑ i ∈ Finset.range t, (stochViSeq st hst γ r₀ Pseq (i
    + 1) - stochViSeq st hst γ r₀ Pseq i)) (st a)) s := by
  have htel : ∑ i ∈ Finset.range t,
      (stochViSeq st hst γ r₀ Pseq (i + 1) - stochViSeq st hst γ r₀ Pseq i) =
      stochViSeq st hst γ r₀ Pseq t := by
    induction t with | zero => simp | succ t ih => rw [Finset.sum_range_succ, ih, add_sub_cancel]
  rw [htel, stateMaxReward_sub_state, stochViSeq_succ]

/-- Sampled matrix RB-S reward sequence $r_0 = r_0$, $r_{t+1} = r_t - R_t + \gamma P_t R_t$. -/
noncomputable def sampledRbsReward (γ : ℝ) (r₀ : A → ℝ) (Pseq : ℕ → Matrix A S ℝ) : ℕ → A → ℝ
  | 0 => r₀
  | t + 1 => fun a ↦ sampledRbsReward γ r₀ Pseq t a -
      stateMaxReward st hst (sampledRbsReward γ r₀ Pseq t) (st a) +
      γ * (Pseq t *ᵥ stateMaxReward st hst (sampledRbsReward γ r₀ Pseq t)) a
@[simp, grind =] lemma sampledRbsReward_zero (γ : ℝ) (r₀ : A → ℝ) (Pseq : ℕ → Matrix A S ℝ) :
    sampledRbsReward st hst γ r₀ Pseq 0 = r₀ := by rfl
@[simp, grind =] lemma sampledRbsReward_succ_apply (γ : ℝ) (r₀ : A → ℝ) (Pseq : ℕ → Matrix A S ℝ)
    (t : ℕ) (a : A) : sampledRbsReward st hst γ r₀ Pseq (t + 1) a = sampledRbsReward st hst γ r₀
    Pseq t a - stateMaxReward st hst (sampledRbsReward st hst γ r₀ Pseq t) (st a) + γ * (Pseq t
    *ᵥ stateMaxReward st hst (sampledRbsReward st hst γ r₀ Pseq t)) a := by rfl
/-- Cumulative sum representation of the sampled RB-S reward vector `sampledRbsReward` at step
$t$. -/
theorem sampledRbsReward_eq_add_sum_range (γ : ℝ) (r₀ : A → ℝ) (Pseq : ℕ → Matrix A S ℝ) (t : ℕ)
    (a : A) : sampledRbsReward st hst γ r₀ Pseq t a = r₀ a + ∑ i ∈ Finset.range t, (γ * (Pseq i
    *ᵥ stateMaxReward st hst (sampledRbsReward st hst γ r₀ Pseq i)) a - stateMaxReward st hst
    (sampledRbsReward st hst γ r₀ Pseq i) (st a)) := by
  induction t with | zero => simp | succ t ih =>
    rw [sampledRbsReward_succ_apply, ih, Finset.sum_range_succ]; ring
/-- State-wise maximum of `sampledRbsReward` via cumulative per-step reward adjustments
$(\gamma P_i - I) R_i$. -/
theorem stateMaxReward_sampledRbsReward_eq (γ : ℝ) (r₀ : A → ℝ) (Pseq : ℕ → Matrix A S ℝ) (t : ℕ)
    (s : S) : stateMaxReward st hst (sampledRbsReward st hst γ r₀ Pseq t) s = stateMaxReward st
    hst (fun a ↦ r₀ a + ∑ i ∈ Finset.range t, (γ * (Pseq i *ᵥ stateMaxReward st hst
    (sampledRbsReward st hst γ r₀ Pseq i)) a - stateMaxReward st hst (sampledRbsReward st hst γ
    r₀ Pseq i) (st a))) s := by
  congr 2; ext a; exact sampledRbsReward_eq_add_sum_range st hst γ r₀ Pseq t a
/-- Nonpositivity of action rewards is preserved at every step of `sampledRbsReward` for any
sequence of row-stochastic matrices. -/
theorem sampledRbsReward_nonpos {st : A → S} (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {Pseq : ℕ → Matrix A S ℝ}
    (hP : ∀ i : ℕ, IsStochasticMatrix (Pseq i)) (t : ℕ) (a : A) :
    sampledRbsReward st hst γ r₀ Pseq t a ≤ 0 := by
  induction t generalizing a with | zero => exact hr₀ a | succ t ih =>
    rw [sampledRbsReward_succ_apply]
    have hdiff := sub_nonpos.mpr (le_stateMaxReward hst (sampledRbsReward st hst γ r₀ Pseq t) a)
    have hR : ∀ s' : S, stateMaxReward st hst (sampledRbsReward st hst γ r₀ Pseq t) s' ≤ 0 :=
      fun s' ↦ (stateMaxReward_le_iff hst _ s' 0).mpr fun b _ ↦ ih b
    linarith [mul_nonpos_of_nonneg_of_nonpos hγ₀
      (mulVec_nonpos_of_isStochasticMatrix (hP t) hR a)]
/-- Under row-stochastic transition samples, the state-wise maximum reward of `sampledRbsReward`
at step $t$ is bounded below by $-r_{\max} \gamma^t$. -/
theorem neg_rMax_mul_pow_le_stateMaxReward_sampledRbsReward [Nonempty S] {st : A → S} (hst :
    Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (r₀ : A → ℝ) (Pseq : ℕ → Matrix A S ℝ) (hP : ∀
    i : ℕ, IsStochasticMatrix (Pseq i)) (t : ℕ) (s : S) : -rMax st hst r₀ * γ ^ t ≤
    stateMaxReward st hst (sampledRbsReward st hst γ r₀ Pseq t) s := by
  induction t generalizing s with
  | zero => simpa using neg_rMax_le_stateMaxReward hst r₀ s
  | succ t ih =>
    obtain ⟨a, hsa, ha⟩ := exists_action_stateMaxReward_eq hst (sampledRbsReward st hst γ r₀ Pseq
      t) s
    have hle := hsa ▸ le_stateMaxReward hst (sampledRbsReward st hst γ r₀ Pseq (t + 1)) a
    rw [sampledRbsReward_succ_apply, hsa, ha, sub_self, zero_add] at hle
    exact ((show -rMax st hst r₀ * γ ^ (t + 1) = γ * (-rMax st hst r₀ * γ ^ t) by
      rw [pow_succ]; ring).trans_le (mul_le_mul_of_nonneg_left
        (le_mulVec_of_isStochasticMatrix (hP t) ih a) hγ₀)).trans hle
/-- Under nonpositive initial rewards and row-stochastic samples, the $t$-th sampled RB-S
increment is bounded in absolute value by $(1 + \gamma) r_{\max} \gamma^t$. -/
theorem abs_sampledRbsStepTerm_le [Nonempty S] {st : A → S} (hst : Function.Surjective st)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {Pseq : ℕ → Matrix A S ℝ}
    (hP : ∀ i : ℕ, IsStochasticMatrix (Pseq i)) (t : ℕ) (a : A) : |γ * (Pseq t *ᵥ stateMaxReward
    st hst (sampledRbsReward st hst γ r₀ Pseq t)) a - stateMaxReward st hst (sampledRbsReward st
    hst γ r₀ Pseq t) (st a)| ≤ (1 + γ) * rMax st hst r₀ * γ ^ t := by
  let R := stateMaxReward st hst (sampledRbsReward st hst γ r₀ Pseq t)
  have hR_le : ∀ s' : S, R s' ≤ 0 := fun s' ↦
    (stateMaxReward_le_iff hst _ s' 0).mpr fun b _ ↦ sampledRbsReward_nonpos hst hγ₀ hr₀ hP t b
  have hR_ge := neg_rMax_mul_pow_le_stateMaxReward_sampledRbsReward hst hγ₀ r₀ Pseq hP t
  have hM := mul_nonneg (rMax_nonneg_of_nonpos hst hr₀) (pow_nonneg hγ₀ t)
  rw [abs_le]; refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (le_mulVec_of_isStochasticMatrix (hP t) hR_ge a) hγ₀
    have h2 : 0 ≤ -R (st a) := neg_nonneg.mpr (hR_le (st a))
    change -((1 + γ) * rMax st hst r₀ * γ ^ t) ≤ γ * (Pseq t *ᵥ R) a - R (st a); nlinarith
  · have h1 := mul_nonpos_of_nonneg_of_nonpos hγ₀ (mulVec_nonpos_of_isStochasticMatrix (hP t)
      hR_le a); have h2 := hR_ge (st a)
    change γ * (Pseq t *ᵥ R) a - R (st a) ≤ (1 + γ) * rMax st hst r₀ * γ ^ t; nlinarith
/-- For $0 \le \gamma < 1$, nonpositive initial rewards, and row-stochastic samples, each
per-step sampled RB-S adjustment converges to $0$ as $t \to \infty$. -/
theorem tendsto_sampledRbsStepTerm_zero [Nonempty S] {st : A → S} (hst : Function.Surjective st)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {Pseq : ℕ → Matrix
    A S ℝ} (hP : ∀ i : ℕ, IsStochasticMatrix (Pseq i)) (a : A) : Tendsto (fun t : ℕ ↦ γ * (Pseq t
    *ᵥ stateMaxReward st hst (sampledRbsReward st hst γ r₀ Pseq t)) a - stateMaxReward st hst
    (sampledRbsReward st hst γ r₀ Pseq t) (st a)) atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ (Real.norm_eq_abs _).trans_le (abs_sampledRbsStepTerm_le hst hγ₀ hr₀ hP t a)) <| by
      simpa [mul_assoc] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).const_mul ((1 + γ) * rMax st hst r₀)
/-- Explicit deterministic sample sequence on `Fin 2` separating the Stochastic Value Iteration
increment $V_2 - V_1$ from the sampled RB-S maximum vector $R_1$. -/
theorem exists_stochVi_ne_sampledRbs : ∃ Pseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ, (∀ t : ℕ, (∃ ϕ :
    Fin 2 → Fin 2, Pseq t = detKernel (R := ℝ) ϕ) ∧ IsStochasticMatrix (Pseq t)) ∧ stochViSeq id
    Function.surjective_id (1 / 2) ![0, -1] Pseq 2 - stochViSeq id Function.surjective_id (1 / 2)
    ![0, -1] Pseq 1 ≠ stateMaxReward id Function.surjective_id (sampledRbsReward id
    Function.surjective_id (1 / 2) ![0, -1] Pseq 1) := by
  let Pseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ if t = 0 then detKernel (R := ℝ) id else detKernel (R := ℝ) ![1, 0]
  refine ⟨Pseq, fun t ↦ ?_, fun heq ↦ ?_⟩
  · by_cases ht : t = 0 <;> simp only [Pseq, ht, ite_true, ite_false] <;>
      [exact ⟨⟨id, rfl⟩, isStochasticMatrix_detKernel id⟩;
       exact ⟨⟨![1, 0], rfl⟩, isStochasticMatrix_detKernel ![1, 0]⟩]
  · have h0 := congr_fun heq 0
    norm_num [stochViSeq, sampledRbsReward, stateMaxReward_id_eq, Pseq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, detKernel_apply] at h0

/-- Synchronous Q-Learning sequence $Q_0 = 0$ under learning-rate schedule $\alpha$. -/
noncomputable def syncQLearningSeq (γ : ℝ) (r₀ : A → ℝ) (Pseq : ℕ → Matrix A S ℝ)
    (α : ℕ → ℝ) : ℕ → A → ℝ
  | 0 => 0
  | t + 1 => fun a ↦ (1 - α t) * syncQLearningSeq γ r₀ Pseq α t a +
      α t * (r₀ a + γ * (Pseq t *ᵥ stateMaxReward st hst (syncQLearningSeq γ r₀ Pseq α t)) a)
@[simp, grind =] lemma syncQLearningSeq_zero (γ : ℝ) (r₀ : A → ℝ) (Pseq : ℕ → Matrix A S ℝ) (α :
    ℕ → ℝ) : syncQLearningSeq st hst γ r₀ Pseq α 0 = 0 := by rfl
@[simp, grind =] lemma syncQLearningSeq_succ_apply (γ : ℝ) (r₀ : A → ℝ) (Pseq : ℕ → Matrix A S ℝ)
    (α : ℕ → ℝ) (t : ℕ) (a : A) : syncQLearningSeq st hst γ r₀ Pseq α (t + 1) a = (1 - α t) *
    syncQLearningSeq st hst γ r₀ Pseq α t a + α t * (r₀ a + γ * (Pseq t *ᵥ stateMaxReward st hst
    (syncQLearningSeq st hst γ r₀ Pseq α t)) a) := by rfl
/-- Explicit formulas for the first three Synchronous Q-Learning iterates from $Q_0 = 0$ and the
difference $Q_3^m - Q_2^m$ when $\alpha_1 = 1$. -/
theorem syncQLearningSeq_early_steps (γ : ℝ) (r₀ : A → ℝ) (Pseq : ℕ → Matrix A S ℝ) (α : ℕ → ℝ) :
    stateMaxReward st hst (syncQLearningSeq st hst γ r₀ Pseq α 0) = 0 ∧ syncQLearningSeq st hst γ
    r₀ Pseq α 1 = (fun a ↦ α 0 * r₀ a) ∧ (∀ a : A, syncQLearningSeq st hst γ r₀ Pseq α 2 a = (1 -
    α 1) * syncQLearningSeq st hst γ r₀ Pseq α 1 a + α 1 * (r₀ a + γ * (Pseq 1 *ᵥ stateMaxReward
    st hst (syncQLearningSeq st hst γ r₀ Pseq α 1)) a)) ∧ (∀ a : A, syncQLearningSeq st hst γ r₀
    Pseq α 3 a = (1 - α 2) * syncQLearningSeq st hst γ r₀ Pseq α 2 a + α 2 * (r₀ a + γ * (Pseq 2
    *ᵥ stateMaxReward st hst (syncQLearningSeq st hst γ r₀ Pseq α 2)) a)) ∧ (α 1 = 1 → ∀ s : S,
    stateMaxReward st hst (syncQLearningSeq st hst γ r₀ Pseq α 3) s - stateMaxReward st hst
    (syncQLearningSeq st hst γ r₀ Pseq α 2) s = stateMaxReward st hst (fun a ↦ r₀ a -
    stateMaxReward st hst (syncQLearningSeq st hst γ r₀ Pseq α 2) (st a) + γ * (1 - α 2) * (Pseq
    1 *ᵥ stateMaxReward st hst (syncQLearningSeq st hst γ r₀ Pseq α 1)) a + γ * α 2 * (Pseq 2 *ᵥ
    stateMaxReward st hst (syncQLearningSeq st hst γ r₀ Pseq α 2)) a) s) := by
  have hQ0m : stateMaxReward st hst (syncQLearningSeq st hst γ r₀ Pseq α 0) = 0 := by
    ext s; rw [syncQLearningSeq_zero, Pi.zero_apply]
    refine le_antisymm ((stateMaxReward_le_iff hst _ s 0).mpr fun _ _ ↦ le_rfl) ?_
    obtain ⟨a, hsa⟩ := hst s; simpa using hsa ▸ le_stateMaxReward hst (0 : A → ℝ) a
  have hQ1 : syncQLearningSeq st hst γ r₀ Pseq α 1 = fun a ↦ α 0 * r₀ a := funext fun a ↦ by
    rw [syncQLearningSeq_succ_apply, hQ0m, syncQLearningSeq_zero]; simp [Matrix.mulVec_zero]
  refine ⟨hQ0m, hQ1, fun a ↦ syncQLearningSeq_succ_apply st hst γ r₀ Pseq α 1 a,
    fun a ↦ syncQLearningSeq_succ_apply st hst γ r₀ Pseq α 2 a, fun hα1 s ↦ ?_⟩
  rw [← stateMaxReward_sub_state]; congr 2; ext a
  rw [syncQLearningSeq_succ_apply, syncQLearningSeq_succ_apply, hα1]; ring
/-- Two deterministic sample sequences on `Fin 2` show that no learning-rate schedule $\alpha$
equates Synchronous Q-Learning increments $Q_{t+1}^m - Q_t^m$ with sampled RB-S. -/
theorem not_exists_schedule_syncQLearning_eq_sampledRbs : ∃ Pseq₁ Pseq₂ : ℕ → Matrix (Fin 2)
    (Fin 2) ℝ, (∀ t : ℕ, (∃ ϕ : Fin 2 → Fin 2, Pseq₁ t = detKernel (R := ℝ) ϕ) ∧
    IsStochasticMatrix (Pseq₁ t)) ∧ (∀ t : ℕ, (∃ ϕ : Fin 2 → Fin 2, Pseq₂ t = detKernel (R := ℝ)
    ϕ) ∧ IsStochasticMatrix (Pseq₂ t)) ∧ ¬ ∃ α : ℕ → ℝ, ∀ Pseq, (Pseq = Pseq₁ ∨ Pseq = Pseq₂) →
    ∀ t ∈ ({0, 1, 2} : Finset ℕ), stateMaxReward id Function.surjective_id (syncQLearningSeq id
    Function.surjective_id (1 / 2) ![0, -1] Pseq α (t + 1)) - stateMaxReward id
    Function.surjective_id (syncQLearningSeq id Function.surjective_id (1 / 2) ![0, -1] Pseq α t)
    = stateMaxReward id Function.surjective_id (sampledRbsReward id Function.surjective_id (1 / 2)
    ![0, -1] Pseq t) := by
  let Pseq₁ : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ if t ≤ 1 then detKernel (R := ℝ) id else detKernel (R := ℝ) ![1, 0]
  refine ⟨Pseq₁, fun _ ↦ detKernel (R := ℝ) id, fun t ↦ ?_,
    fun _ ↦ ⟨⟨id, rfl⟩, isStochasticMatrix_detKernel id⟩, fun ⟨α, hα⟩ ↦ ?_⟩
  · by_cases ht : t ≤ 1 <;> simp only [Pseq₁, ht, ite_true, ite_false] <;>
      [exact ⟨⟨id, rfl⟩, isStochasticMatrix_detKernel id⟩;
       exact ⟨⟨![1, 0], rfl⟩, isStochasticMatrix_detKernel ![1, 0]⟩]
  · have h0 := congr_fun (hα Pseq₁ (Or.inl rfl) 0 (by simp)) 1
    have h1 := congr_fun (hα Pseq₁ (Or.inl rfl) 1 (by simp)) 1
    have h20 := congr_fun (hα Pseq₁ (Or.inl rfl) 2 (by simp)) 0
    have h21 := congr_fun (hα Pseq₁ (Or.inl rfl) 2 (by simp)) 1
    norm_num [syncQLearningSeq, sampledRbsReward, stateMaxReward_id_eq, Pseq₁, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, detKernel_apply, Matrix.one_apply, Matrix.cons_val_zero]
      at h0 h1 h20 h21
    have hα1 : α 1 = 1 := by norm_num [h0] at h1; linarith
    norm_num [h0, hα1] at h20 h21; linarith

/-- Deterministic Q-Bellman operator $Q \mapsto r + \gamma P Q^m$. -/
noncomputable def qBellmanOp (P : A → PMF S) (r : A → ℝ) (γ : ℝ) (Q : A → ℝ) (a : A) : ℝ :=
  r a + γ * ∑ s' : S, (P a s').toReal * stateMaxReward st hst Q s'
lemma qBellmanOp_def (P : A → PMF S) (r : A → ℝ) (γ : ℝ) (Q : A → ℝ) : qBellmanOp st hst P r γ Q
    = fun a ↦ r a + γ * ∑ s' : S, (P a s').toReal * stateMaxReward st hst Q s' := by rfl
@[simp, grind =] lemma qBellmanOp_apply (P : A → PMF S) (r : A → ℝ) (γ : ℝ) (Q : A → ℝ) (a : A) :
    qBellmanOp st hst P r γ Q a = r a + γ * ∑ s' : S, (P a s').toReal * stateMaxReward st hst Q
    s' := by rfl
/-- The Q-Bellman operator `qBellmanOp` is $\gamma$-Lipschitz in the supremum norm. -/
theorem norm_qBellmanOp_sub_le (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : A → ℝ)
    : ‖qBellmanOp st hst P r γ Q₁ - qBellmanOp st hst P r γ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q₁ - Q₂)))).mpr fun a ↦ ?_
  rw [Pi.sub_apply, qBellmanOp_apply, qBellmanOp_apply, Real.norm_eq_abs,
    show (r a + γ * ∑ s' : S, (P a s').toReal * stateMaxReward st hst Q₁ s') -
      (r a + γ * ∑ s' : S, (P a s').toReal * stateMaxReward st hst Q₂ s') =
      γ * ∑ s' : S, (P a s').toReal *
        (stateMaxReward st hst Q₁ s' - stateMaxReward st hst Q₂ s') by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring, abs_mul, abs_of_nonneg hγ₀]
  exact (mul_le_mul_of_nonneg_left
    (abs_sum_toReal_mul_le (P a) (stateMaxReward st hst Q₁ - stateMaxReward st hst Q₂)) hγ₀).trans
    (mul_le_mul_of_nonneg_left (norm_stateMaxReward_sub_le st hst Q₁ Q₂) hγ₀)
/-- When $0 \le \gamma < 1$, `qBellmanOp` is a $\gamma$-contraction on `A → ℝ`. -/
theorem contractingWith_qBellmanOp (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ <
    1) : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (qBellmanOp st hst P r γ) :=
  ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ by
    change dist (qBellmanOp st hst P r γ Q₁) (qBellmanOp st hst P r γ Q₂) ≤ γ * dist Q₁ Q₂
    simpa only [dist_eq_norm] using norm_qBellmanOp_sub_le st hst P r hγ₀ Q₁ Q₂⟩

/-- Unique optimal action-value fixed point $Q^*$ of `qBellmanOp`. -/
noncomputable def qOpt (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : A → ℝ :=
  (contractingWith_qBellmanOp st hst P r hγ₀ hγ₁).fixedPoint (qBellmanOp st hst P r γ)
lemma qOpt_def (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : qOpt st hst P r
    hγ₀ hγ₁ = (contractingWith_qBellmanOp st hst P r hγ₀ hγ₁).fixedPoint (qBellmanOp st hst P r
    γ) := by rfl
/-- The optimal action-value function `qOpt` is a fixed point of `qBellmanOp`. -/
@[simp, grind =] theorem qBellmanOp_qOpt (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ :
    γ < 1) : qBellmanOp st hst P r γ (qOpt st hst P r hγ₀ hγ₁) = qOpt st hst P r hγ₀ hγ₁ :=
  (contractingWith_qBellmanOp st hst P r hγ₀ hγ₁).fixedPoint_isFixedPt
/-- When $0 \le \gamma < 1$, `qOpt` is the unique fixed point of `qBellmanOp`. -/
theorem qBellmanOp_eq_self_iff (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Q
    : A → ℝ) : qBellmanOp st hst P r γ Q = Q ↔ Q = qOpt st hst P r hγ₀ hγ₁ :=
  ⟨(contractingWith_qBellmanOp st hst P r hγ₀ hγ₁).fixedPoint_unique,
    fun h ↦ h ▸ qBellmanOp_qOpt st hst P r hγ₀ hγ₁⟩
/-- The optimal action-value fixed point `qOpt` equals `bellmanActionVal` evaluated at the
optimal state-value function `optVal`. -/
theorem qOpt_eq_bellmanActionVal_optVal (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ :
    γ < 1) : qOpt st hst P r hγ₀ hγ₁ = bellmanActionVal P r γ (optVal st P r hst hγ₀ hγ₁) := by
  let v := optVal st P r hst hγ₀ hγ₁; symm; rw [← qBellmanOp_eq_self_iff st hst P r hγ₀ hγ₁]
  have hfix : optBellmanOp st P r hst γ v = v := optBellmanOp_optVal st P r hst hγ₀ hγ₁
  have hmax : stateMaxReward st hst (bellmanActionVal P r γ v) = v := funext fun s ↦ by
    rw [← congr_fun hfix s]; refine le_antisymm ((stateMaxReward_le_iff hst _ s _).mpr fun a hsa ↦
      hsa ▸ bellmanActionVal_le_optBellmanOp st P r hst γ v a) ?_
    obtain ⟨a, hsa, ha⟩ := exists_action_optBellmanOp_eq st P r hst γ v s
    have hle := le_stateMaxReward hst (bellmanActionVal P r γ v) a; rwa [hsa, ha] at hle
  ext a; rw [qBellmanOp_apply, hmax, bellmanActionVal_def]
/-- For $0 \le \gamma < 1$, a reward vector is a fixed point of `diagFreeRbsStep` if and only if
its state-wise maximum reward vanishes at every state. -/
theorem diagFreeRbsStep_eq_self_iff (P : A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : A →
    ℝ) : diagFreeRbsStep st P hst γ r = r ↔ ∀ s : S, stateMaxReward st hst r s = 0 := by
  rw [diagFreeRbsStep_def]; refine ⟨fun h s ↦ ?_, fun h ↦ ?_⟩
  · simpa using congr_fun (eq_zero_of_transformReward_eq_self P hst hγ₀ hγ₁ h) s
  · rw [show -stateMaxReward st hst r = 0 from funext fun s ↦ by simp [h s], transformReward_zero]
/-- For $0 \le \gamma < 1$, a reward vector is a fixed point of `rbsStep` if and only if its
state-wise maximum reward vanishes at every state. -/
theorem rbsStep_eq_self_iff (P : A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : A → ℝ) :
    rbsStep st P hst γ r = r ↔ ∀ s : S, stateMaxReward st hst r s = 0 := by
  rw [rbsStep_def]; refine ⟨fun h s ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congr_fun (eq_zero_of_transformReward_eq_self P hst hγ₀ hγ₁ h) s
    rw [Pi.zero_apply] at h0; apply le_antisymm
    · refine (stateMaxReward_le_iff hst r s 0).mpr fun a hsa ↦ ?_
      have hdiv := div_le_neg_rbsDelta st P hst γ r hsa; rw [h0, neg_zero] at hdiv
      exact ((div_nonpos_iff.mp hdiv).resolve_left fun hpos ↦
        hpos.2.not_gt (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a s)).1
    · obtain ⟨a, hsa, ha⟩ := exists_action_rbsDelta_eq st P hst γ r s
      rw [h0, neg_zero, div_eq_zero_iff] at ha
      have hra := ha.resolve_right (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a s).ne'
      have hle := le_stateMaxReward hst r a; rwa [hsa, hra] at hle
  · have hr : ∀ a : A, r a ≤ 0 := fun a ↦ (le_stateMaxReward hst r a).trans_eq (h (st a))
    rw [show rbsDelta st P hst γ r = 0 from funext fun s ↦
      rbsDelta_eq_zero_of_stateMaxReward_eq_zero st P hst hγ₀ hγ₁ hr (h s), transformReward_zero]
/-- Whenever $|S| < |A|$ and $0 \le \gamma < 1$, there are infinitely many nonpositive reward
vectors that are simultaneous fixed points of `diagFreeRbsStep` and `rbsStep`. -/
theorem infinite_nonpos_fixedPoints_diagFreeRbsStep_and_rbsStep (P : A → PMF S) {γ : ℝ} (hγ₀ : 0
    ≤ γ) (hγ₁ : γ < 1) (hcard : Fintype.card S < Fintype.card A) : Set.Infinite {r : A → ℝ | (∀ a
    : A, r a ≤ 0) ∧ diagFreeRbsStep st P hst γ r = r ∧ rbsStep st P hst γ r = r} := by
  classical
  obtain ⟨π⟩ := nonempty_policy_of_surjective hst
  have hlt : (Finset.univ.image π.toFun).card < (Finset.univ : Finset A).card :=
    Finset.card_image_le.trans_lt (by simpa using hcard)
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have ha₀_ne : ∀ s : S, π s ≠ a₀ := fun s heq ↦ ha₀ (Finset.mem_image.mpr ⟨s, mem_univ s, heq⟩)
  let fam : ℝ≥0 → A → ℝ := fun c a ↦ if a = a₀ then -(c : ℝ) else 0
  refine Set.infinite_of_injective_forall_mem
    (f := fam) (fun c₁ c₂ heq ↦ by simpa [fam] using congr_fun heq a₀) fun c ↦ ?_
  have hnonpos : ∀ a : A, fam c a ≤ 0 := fun a ↦ by simp only [fam]; split_ifs <;> simp
  have hmax : ∀ s : S, stateMaxReward st hst (fam c) s = 0 := fun s ↦
    le_antisymm ((stateMaxReward_le_iff hst (fam c) s 0).mpr fun a _ ↦ hnonpos a) (by
      have hle := le_stateMaxReward hst (fam c) (π s)
      rwa [π.apply_st s, show fam c (π s) = 0 by simp [fam, ha₀_ne s]] at hle)
  exact ⟨hnonpos, (diagFreeRbsStep_eq_self_iff st hst P hγ₀ hγ₁ (fam c)).mpr hmax,
    (rbsStep_eq_self_iff st hst P hγ₀ hγ₁ (fam c)).mpr hmax⟩
end StochasticComparisons
end Papers.arxiv_2407_06712
