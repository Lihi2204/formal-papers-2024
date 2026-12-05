module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krame Kadurha, "Topological
   Foundations of Reinforcement Learning", arXiv:2410.03706 (v1),
   https://arxiv.org/abs/2410.03706. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2410_03706.MdpDefs
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Overview on Reinforcement Learning: Markov Decision Processes, Trajectory Laws, and Bellman Theory

Formalization of Sections 3.1–3.2 of Chapter 3 ("Overview on Reinforcement Learning",
`chapter2.tex`, compiled as Chapter 3 in
`main.tex` since `introduction.tex` is Chapter 1) of David Krame Kadurha, *Topological
Foundations of Reinforcement Learning*, `arXiv:2410.03706v1`, under standard Lean axioms, built on
`Papers.arxiv_2410_03706.MdpDefs`, `TauCeti.Probability.Process.MarkovChain`, and
`PaperLib.Probability.Decision.MarkovDecisionProcess.Basic`.

## Main declarations

- **Infinite-horizon discounted returns (`chapter2.tex:91–100`)**: `discountedReturn`,
  `summable_discountedReturn`, `abs_discountedReturn_le`, `not_summable_discountedReturn_one`,
  `discountedReturn_const`, `discountedReturn_eq_add_mul`, `discountedReturn_eq_add_mul_of_bdd`.
- **Bellman consistency & uniqueness (`chapter2.tex:102–143`)**:
  `stateValueFn_eq_sum_actionValueFn`, `stateValueFn_eq_sum_actionValueFn_mul_policyProb`,
  `bellman_state_consistency`, `stateValueFn_unique`, `stateValueFn_envModel_eq`,
  `bellman_action_consistency`, `actionValueFn_unique`.
- **Expected discounted-return series**: `policyMarkovKernel`,
  `markovTransitionProb_policyMarkovKernel`, `policyImmediateReward`, `markovStepExpectation`,
  `norm_markovStepExpectation_le`, `stateStepExpectedReward`, `stateExpectedRewardSeq`,
  `summable_stateStepExpectedReward`, `stateValueFn_eq_tsum`, `stateValueFn_eq_discountedReturn`,
  `actionStepExpectedReward`, `actionExpectedRewardSeq`, `summable_actionStepExpectedReward`,
  `actionValueFn_eq_tsum`, `actionValueFn_eq_discountedReturn`.
- **Trajectory probability laws (`TauCeti.Probability.Process.MarkovChain`)**:
  `markovChainKernelToKernel`, `markovChainLaw_dirac_map_prefix_singleton`,
  `markovChainLaw_cond_succ`, `integral_toMeasure_pmf`, `integral_markovChainLaw_eval`,
  `integral_markovChainLaw_policyImmediateReward`,
  `stateValueFn_eq_integral_markovChainLaw_tsum`.
- **Section 3.2 — Optimal policies & Bellman optimality (`chapter2.tex:146–183`)**:
  `stateValueFn_le_optimalStateValueFn`, `actionValueFn_le_optimalActionValueFn`,
  `exists_optimal_policy`, `optimalStateValueFn_eq_sup_optimalActionValueFn`,
  `bellman_optimality_state`, `bellman_optimality_state_envModel`, `bellman_optimality_action`,
  `bellman_optimality_action_envModel`, `optimalStateValueFn_unique`,
  `optimalActionValueFn_unique`, `exists_unbounded_bellman_opt_nonunique_nat`.

## Source correspondence

Corresponds to the theorems and trajectory characterizations of Sections 3.1–3.2 in
`chapter2.tex:91–183` (complementing the core definitions in
`Papers/arxiv_2410_03706/MdpDefs.lean`):
- Section 3.1 item 4 (`chapter2.tex:91–100`, Eq. `equation : return-def`): `discountedReturn`,
  `summable_discountedReturn`, `abs_discountedReturn_le`, `not_summable_discountedReturn_one`,
  `discountedReturn_const`, `discountedReturn_eq_add_mul`, `discountedReturn_eq_add_mul_of_bdd`.
- Section 3.1 item 5 (`chapter2.tex:102–143`, Eqs. `equation : state-value-function`,
  `equation : action-value-function`, `equation : relation-action-and-state-value-function`,
  `in-equation : explanation-in-value-func`, `equation : Bellman-for-state-consistency`,
  `eq:QvalueGen`): `stateValueFn_eq_sum_actionValueFn`,
  `stateValueFn_eq_sum_actionValueFn_mul_policyProb`, `bellman_state_consistency`,
  `stateValueFn_unique`, `stateValueFn_envModel_eq`, `bellman_action_consistency`,
  `actionValueFn_unique`, `policyMarkovKernel`, `markovStepExpectation`,
  `stateStepExpectedReward`, `stateValueFn_eq_tsum`, `stateValueFn_eq_discountedReturn`,
  `actionValueFn_eq_tsum`, `actionValueFn_eq_discountedReturn`, plus genuine trajectory law
  characterizations via `TauCeti.Probability.markovChainLaw`
  (`stateValueFn_eq_integral_markovChainLaw_tsum`).
- Section 3.2 (`\label{sec:OptimalPol}`, `chapter2.tex:146–183`, Eqs.
  `equation : Bell-Optim-state-val-func`, `equation : Bell-Optim-action-val-func`):
  `stateValueFn_le_optimalStateValueFn`, `actionValueFn_le_optimalActionValueFn`,
  `exists_optimal_policy`, `optimalStateValueFn_eq_sup_optimalActionValueFn`,
  `bellman_optimality_state`, `bellman_optimality_state_envModel`, `bellman_optimality_action`,
  `bellman_optimality_action_envModel`, `optimalStateValueFn_unique`,
  `optimalActionValueFn_unique`, and `exists_unbounded_bellman_opt_nonunique_nat`
  (`chapter2.tex:180`).

## Formalization Notes

- **Section 3.2 (`chapter2.tex:180`)**: On countably infinite state spaces ($S = \mathbb{N}$),
  without boundedness of the candidate value function, the Bellman optimality equation admits
  distinct unbounded solutions (`exists_unbounded_bellman_opt_nonunique_nat`), whereas bounded
  solutions remain unique even on infinite state spaces (proved in
  `Papers/arxiv_2410_03706/BellmanContractionOperators.lean`). See
  `README.md#formalization-notes`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_03706

/-! ### Section 3.1 (Item 4): Goals, Rewards, and Infinite-Horizon Discounted Returns -/

section DiscountedReturns

/-- Infinite-horizon discounted cumulative return at time step $t$:
$G_t = \sum_{k=0}^\infty \gamma^k R_{t+k+1}$. -/
def discountedReturn (γ : ℝ) (R : ℕ → ℝ) (t : ℕ) : ℝ := ∑' k : ℕ, γ ^ k * R (t + k + 1)

lemma discountedReturn_def (γ : ℝ) (R : ℕ → ℝ) (t : ℕ) :
    discountedReturn γ R t = ∑' k : ℕ, γ ^ k * R (t + k + 1) := (rfl)

@[simp, grind =]
lemma discountedReturn_zero_discount (R : ℕ → ℝ) (t : ℕ) :
    discountedReturn 0 R t = R (t + 1) := by
  rw [discountedReturn_def, tsum_eq_single 0] <;> simp +contextual [zero_pow]

@[simp, grind =]
lemma discountedReturn_zero_reward (γ : ℝ) (t : ℕ) : discountedReturn γ (fun _ ↦ 0) t = 0 := by
  simp [discountedReturn]

/-- For $\gamma \in [0, 1)$ and any uniformly bounded reward sequence $|R_m| \le M$, the discounted
return series $\sum_{k=0}^\infty \gamma^k R_{t+k+1}$ is absolutely summable. -/
theorem summable_discountedReturn {γ M : ℝ} {R : ℕ → ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hR : ∀ m : ℕ, |R m| ≤ M) (t : ℕ) : Summable (fun k : ℕ ↦ γ ^ k * R (t + k + 1)) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
  exact mul_le_mul_of_nonneg_left (hR (t + k + 1)) (pow_nonneg hγ₀ k)

/-- For $\gamma \in [0, 1)$ and $|R_m| \le M$, the discounted return is bounded by
$|G_t| \le \frac{M}{1 - \gamma}$. -/
theorem abs_discountedReturn_le {γ M : ℝ} {R : ℕ → ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hR : ∀ m : ℕ, |R m| ≤ M) (t : ℕ) : |discountedReturn γ R t| ≤ M / (1 - γ) := by
  rw [discountedReturn_def, ← Real.norm_eq_abs]
  calc
    ‖∑' k : ℕ, γ ^ k * R (t + k + 1)‖
      ≤ ∑' k : ℕ, ‖γ ^ k * R (t + k + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_discountedReturn hγ₀ hγ₁ hR t).norm
    _ ≤ ∑' k : ℕ, γ ^ k * M := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_)
          (summable_discountedReturn hγ₀ hγ₁ hR t).norm
          ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
        exact mul_le_mul_of_nonneg_left (hR (t + k + 1)) (pow_nonneg hγ₀ k)
    _ = M / (1 - γ) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, mul_comm, div_eq_mul_inv]

/-- When $\gamma = 1$, the return series $\sum_{k=0}^\infty 1^k \cdot c$ diverges for any nonzero
constant reward $c \ne 0$. -/
theorem not_summable_discountedReturn_one {c : ℝ} (hc : c ≠ 0) :
    ¬ Summable (fun k : ℕ ↦ (1 : ℝ) ^ k * c) := by
  simp only [one_pow, one_mul]
  exact mt Summable.tendsto_atTop_zero (by simp [hc])

/-- Closed-form discounted return for a constant reward sequence $R_m = c$ when $\gamma \in [0, 1)$:
$G_t = \frac{c}{1 - \gamma}$. -/
theorem discountedReturn_const {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : ℝ) (t : ℕ) :
    discountedReturn γ (fun _ ↦ c) t = c / (1 - γ) := by
  rw [discountedReturn_def, tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, mul_comm,
    div_eq_mul_inv]

/-- One-step recursive decomposition of the discounted return:
$G_t = R_{t+1} + \gamma G_{t+1}$ whenever the tail return series at $t + 1$ is summable. -/
theorem discountedReturn_eq_add_mul {γ : ℝ} {R : ℕ → ℝ} {t : ℕ}
    (hsum : Summable (fun k : ℕ ↦ γ ^ k * R (t + 1 + k + 1))) :
    discountedReturn γ R t = R (t + 1) + γ * discountedReturn γ R (t + 1) := by
  have hshift : (fun k : ℕ ↦ γ ^ (k + 1) * R (t + (k + 1) + 1)) =
      fun k : ℕ ↦ γ * (γ ^ k * R (t + 1 + k + 1)) := by
    ext k; rw [show t + (k + 1) + 1 = t + 1 + k + 1 by omega, pow_succ', mul_assoc]
  have hsum_shift : Summable (fun k : ℕ ↦ γ ^ (k + 1) * R (t + (k + 1) + 1)) :=
    hshift ▸ hsum.mul_left γ
  rw [discountedReturn_def, discountedReturn_def, tsum_eq_zero_add' hsum_shift]
  simp only [pow_zero, one_mul, Nat.add_zero, hshift, tsum_mul_left]

/-- For $\gamma \in [0, 1)$ and any uniformly bounded reward sequence $|R_m| \le M$, the discounted
return satisfies the recursive identity $G_t = R_{t+1} + \gamma G_{t+1}$. -/
theorem discountedReturn_eq_add_mul_of_bdd {γ M : ℝ} {R : ℕ → ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hR : ∀ m : ℕ, |R m| ≤ M) (t : ℕ) :
    discountedReturn γ R t = R (t + 1) + γ * discountedReturn γ R (t + 1) :=
  discountedReturn_eq_add_mul (summable_discountedReturn hγ₀ hγ₁ hR (t + 1))

end DiscountedReturns

/-! ### Section 3.1 (Item 5): Bellman Consistency and Uniqueness -/

section ValueFunctionsAndBellmanConsistency

variable {S A R : Type*} [Fintype S] [Fintype A]

/-- Relation between the state-value function $v_\pi$ and the action-value function $q_\pi$:
$v_\pi(s) = \sum_{a \in \mathcal{A}} \pi(a \mid s)\,q_\pi(s, a)$. -/
theorem stateValueFn_eq_sum_actionValueFn (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    stateValueFn P r hγ₀ hγ₁ π s =
      ∑ a : A, policyProb π s a * actionValueFn P r hγ₀ hγ₁ π s a := by
  rw [stateValueFn_def, ← ProbabilityTheory.randPolicyBellmanOp_randPolicyValue P r hγ₀ hγ₁ π,
    ProbabilityTheory.randPolicyBellmanOp_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← policyProb_def, actionValueFn_def, stateValueFn_def]

/-- Commuted product form of the state-action value relation:
$v_\pi(s) = \sum_{a \in \mathcal{A}} q_\pi(s, a)\,\pi(a \mid s)$. -/
theorem stateValueFn_eq_sum_actionValueFn_mul_policyProb (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    stateValueFn P r hγ₀ hγ₁ π s =
      ∑ a : A, actionValueFn P r hγ₀ hγ₁ π s a * policyProb π s a := by
  rw [stateValueFn_eq_sum_actionValueFn]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Bellman consistency equation for the state-value function $v_\pi$:
$v_\pi(s) = \sum_{a \in \mathcal{A}} \pi(a \mid s)\left(r(s, a) + \gamma \sum_{s' \in \mathcal{S}}
p(s' \mid s, a)\,v_\pi(s')\right)$. -/
theorem bellman_state_consistency (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    stateValueFn P r hγ₀ hγ₁ π s =
      ∑ a : A, policyProb π s a *
        (r s a + γ * ∑ s' : S, (P s a s').toReal * stateValueFn P r hγ₀ hγ₁ π s') := by
  rw [stateValueFn_eq_sum_actionValueFn]; simp_rw [actionValueFn_eq]

/-- Uniqueness of the solution to the Bellman state-value consistency equation on a finite MDP. -/
theorem stateValueFn_unique (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) {v : S → ℝ}
    (hv : ∀ s : S, v s = ∑ a : A, policyProb π s a *
      (r s a + γ * ∑ s' : S, (P s a s').toReal * v s')) :
    v = stateValueFn P r hγ₀ hγ₁ π := by
  rw [stateValueFn_def]
  refine ProbabilityTheory.randPolicyValue_unique P r hγ₀ hγ₁ π (funext fun s ↦ ?_)
  rw [ProbabilityTheory.randPolicyBellmanOp_apply]
  simp_rw [ProbabilityTheory.bellmanActionVal_def, ← policyProb_def π]
  exact (hv s).symm

/-- Environment-model expansion of the state-value function $v_\pi(s)$ in terms of the joint
transition-reward probabilities $p(s', r_0 \mid s, a)$:
$v_\pi(s) = \sum_{a \in \mathcal{A}} \pi(a \mid s) \sum_{s' \in \mathcal{S}}
\sum_{r_0 \in \mathcal{R}} p(s', r_0 \mid s, a)\left(\mathrm{valR}(r_0) + \gamma v_\pi(s')\right)$.
-/
theorem stateValueFn_envModel_eq [Fintype R] (envP : S → A → PMF (S × R)) (valR : R → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    stateValueFn (envMarginalKernel envP) (envExpectedReward envP valR) hγ₀ hγ₁ π s =
      ∑ a : A, policyProb π s a *
        ∑ s' : S, ∑ r₀ : R, envJointProb envP s a s' r₀ *
          (valR r₀ +
            γ * stateValueFn (envMarginalKernel envP) (envExpectedReward envP valR) hγ₀ hγ₁ π s') :=
  by
  simp_rw [sum_envJointProb_reward_add_discount, ← actionValueFn_def]
  exact stateValueFn_eq_sum_actionValueFn (envMarginalKernel envP) (envExpectedReward envP valR)
    hγ₀ hγ₁ π s

/-- Bellman consistency equation for the action-value function $q_\pi$:
$q_\pi(s, a) = r(s, a) + \gamma \sum_{s' \in \mathcal{S}} p(s' \mid s, a)
\left(\sum_{a' \in \mathcal{A}} \pi(a' \mid s')\,q_\pi(s', a')\right)$. -/
theorem bellman_action_consistency (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    actionValueFn P r hγ₀ hγ₁ π s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal *
        ∑ a' : A, policyProb π s' a' * actionValueFn P r hγ₀ hγ₁ π s' a' := by
  simp_rw [← stateValueFn_eq_sum_actionValueFn P r hγ₀ hγ₁ π]
  exact actionValueFn_eq P r hγ₀ hγ₁ π s a

/-- Uniqueness of the action-value function $q_\pi$ as the solution to the action-value Bellman
consistency equation on a finite MDP. -/
theorem actionValueFn_unique (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) {q : S → A → ℝ}
    (hq : ∀ s a, q s a = r s a + γ * ∑ s' : S, (P s a s').toReal *
      ∑ a' : A, policyProb π s' a' * q s' a') :
    q = actionValueFn P r hγ₀ hγ₁ π := by
  let vq : S → ℝ := fun s ↦ ∑ a' : A, policyProb π s a' * q s a'
  have hvq : vq = stateValueFn P r hγ₀ hγ₁ π :=
    stateValueFn_unique P r hγ₀ hγ₁ π fun s ↦ Finset.sum_congr rfl fun a _ ↦ by rw [← hq s a]
  ext s a; rw [hq s a, actionValueFn_eq]
  change r s a + γ * ∑ s' : S, (P s a s').toReal * vq s' = _; rw [hvq]

end ValueFunctionsAndBellmanConsistency

section ExpectedDiscountedReturnSeries

variable {S A : Type*}

/-- Policy-induced state Markov chain kernel $P_\pi : \mathcal{S} \to \Delta(\mathcal{S})$ defined
by $P_\pi(s) = (\pi(s)).\mathrm{bind}(P(s))$. -/
def policyMarkovKernel (P : S → A → PMF S) (π : S → PMF A) : MarkovChainKernel S :=
  fun s ↦ (π s).bind (P s)

lemma policyMarkovKernel_def (P : S → A → PMF S) (π : S → PMF A) :
    policyMarkovKernel P π = fun s ↦ (π s).bind (P s) := (rfl)

/-- Transition probability $p_\pi(s' \mid s) = \sum_{a \in \mathcal{A}} \pi(a \mid s)\,
p(s' \mid s, a)$ of the policy-induced Markov chain `policyMarkovKernel P π`. -/
@[simp]
theorem markovTransitionProb_policyMarkovKernel [Fintype A] (P : S → A → PMF S) (π : S → PMF A)
    (s s' : S) :
    markovTransitionProb (policyMarkovKernel P π) s s' =
      ∑ a : A, policyProb π s a * (P s a s').toReal := by
  rw [markovTransitionProb_def, policyMarkovKernel_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦
      ENNReal.mul_ne_top ((π s).apply_ne_top a) ((P s a).apply_ne_top s')]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [ENNReal.toReal_mul, ← policyProb_def]

/-- Policy-averaged immediate reward $r_\pi(s) = \sum_{a \in \mathcal{A}} \pi(a \mid s)\,r(s, a)$.
-/
def policyImmediateReward [Fintype A] (r : S → A → ℝ) (π : S → PMF A) (s : S) : ℝ :=
  ∑ a : A, policyProb π s a * r s a

lemma policyImmediateReward_def [Fintype A] (r : S → A → ℝ) (π : S → PMF A) (s : S) :
    policyImmediateReward r π s = ∑ a : A, policyProb π s a * r s a := (rfl)

variable [Fintype S]

/-- One-step expectation operator $(K f)(s) = \sum_{s' \in \mathcal{S}} p(s' \mid s)\,f(s')$ of a
discrete-time Markov chain kernel `K : MarkovChainKernel S`. -/
def markovStepExpectation (K : MarkovChainKernel S) (f : S → ℝ) : S → ℝ :=
  fun s ↦ ∑ s' : S, markovTransitionProb K s s' * f s'

lemma markovStepExpectation_def (K : MarkovChainKernel S) (f : S → ℝ) :
    markovStepExpectation K f = fun s ↦ ∑ s' : S, markovTransitionProb K s s' * f s' := (rfl)

@[simp]
lemma markovStepExpectation_apply (K : MarkovChainKernel S) (f : S → ℝ) (s : S) :
    markovStepExpectation K f s = ∑ s' : S, markovTransitionProb K s s' * f s' := (rfl)

/-- Supremum-norm non-expansiveness $\|K f\|_\infty \le \|f\|_\infty$ of `markovStepExpectation`. -/
lemma norm_markovStepExpectation_le (K : MarkovChainKernel S) (f : S → ℝ) :
    ‖markovStepExpectation K f‖ ≤ ‖f‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun s ↦ ?_
  rw [Real.norm_eq_abs, markovStepExpectation_apply]
  calc
    |∑ s' : S, markovTransitionProb K s s' * f s'|
      ≤ ∑ s' : S, |markovTransitionProb K s s' * f s'| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s' : S, markovTransitionProb K s s' * |f s'| :=
      Finset.sum_congr rfl fun s' _ ↦ by
        rw [abs_mul, abs_of_nonneg (markovTransitionProb_nonneg K s s')]
    _ ≤ ∑ s' : S, markovTransitionProb K s s' * ‖f‖ :=
      Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm f s')
        (markovTransitionProb_nonneg K s s')
    _ = ‖f‖ := by rw [← Finset.sum_mul, sum_markovTransitionProb_eq_one, one_mul]

private lemma norm_iterate_markovStepExpectation_le (K : MarkovChainKernel S) (f : S → ℝ)
    (k : ℕ) : ‖(markovStepExpectation K)^[k] f‖ ≤ ‖f‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (norm_markovStepExpectation_le K _).trans ih

variable [Fintype A]

/-- Expected step-$(k + 1)$ reward $\mathbb{E}_\pi[R_{t+k+1} \mid S_t = s] = ((P_\pi)^k r_\pi)(s)$
starting from state $s$ under policy $\pi$. -/
def stateStepExpectedReward (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (s : S) (k : ℕ) :
    ℝ :=
  ((markovStepExpectation (policyMarkovKernel P π))^[k] (policyImmediateReward r π)) s

lemma stateStepExpectedReward_def (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (s : S)
    (k : ℕ) :
    stateStepExpectedReward P r π s k =
      ((markovStepExpectation (policyMarkovKernel P π))^[k] (policyImmediateReward r π)) s := (rfl)

/-- Trajectory-indexed expected reward sequence $m \mapsto \mathbb{E}_\pi[R_m \mid S_t = s]$
starting at time step $t$ in state $s$. -/
def stateExpectedRewardSeq (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (s : S) (t m : ℕ) :
    ℝ :=
  stateStepExpectedReward P r π s (m - (t + 1))

lemma stateExpectedRewardSeq_def (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (s : S)
    (t m : ℕ) :
    stateExpectedRewardSeq P r π s t m = stateStepExpectedReward P r π s (m - (t + 1)) := (rfl)

private lemma abs_stateStepExpectedReward_le (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A)
    (s : S) (k : ℕ) :
    |stateStepExpectedReward P r π s k| ≤ ‖policyImmediateReward r π‖ := by
  have h1 : ‖((markovStepExpectation (policyMarkovKernel P π))^[k] (policyImmediateReward r π)) s‖ ≤
      ‖(markovStepExpectation (policyMarkovKernel P π))^[k] (policyImmediateReward r π)‖ :=
    norm_le_pi_norm _ s
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (norm_iterate_markovStepExpectation_le _ _ k)

/-- Summability of the discounted expected state-reward series
$\sum_{k=0}^\infty \gamma^k \mathbb{E}_\pi[R_{t+k+1} \mid S_t = s]$ for $\gamma \in [0, 1)$. -/
theorem summable_stateStepExpectedReward (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    Summable (fun k : ℕ ↦ γ ^ k * stateStepExpectedReward P r π s k) := by
  have h := summable_discountedReturn hγ₀ hγ₁ (M := ‖policyImmediateReward r π‖)
    (R := stateExpectedRewardSeq P r π s 0)
    (fun m ↦ abs_stateStepExpectedReward_le P r π s _) 0
  simpa only [stateExpectedRewardSeq_def, zero_add, Nat.add_sub_cancel] using h

private lemma policy_sum_eq_markovStepExpectation (P : S → A → PMF S) (π : S → PMF A)
    (v : S → ℝ) (s : S) :
    (∑ a : A, policyProb π s a * ∑ s' : S, (P s a s').toReal * v s') =
      markovStepExpectation (policyMarkovKernel P π) v s := by
  rw [markovStepExpectation_apply]
  simp_rw [markovTransitionProb_policyMarkovKernel, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ (mul_assoc _ _ _).symm

/-- Infinite-horizon expected discounted-return series characterization of $v_\pi(s)$:
$v_\pi(s) = \sum_{k=0}^\infty \gamma^k \mathbb{E}_\pi[R_{t+k+1} \mid S_t = s]$. -/
theorem stateValueFn_eq_tsum (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    stateValueFn P r hγ₀ hγ₁ π s =
      ∑' k : ℕ, γ ^ k * stateStepExpectedReward P r π s k := by
  let u : S → ℝ := fun s₀ ↦ ∑' k : ℕ, γ ^ k * stateStepExpectedReward P r π s₀ k
  suffices hu : u = stateValueFn P r hγ₀ hγ₁ π by exact congr_fun hu.symm s
  refine stateValueFn_unique P r hγ₀ hγ₁ π fun s₀ ↦ ?_
  have hstep : markovStepExpectation (policyMarkovKernel P π) u s₀ =
      ∑' k : ℕ, γ ^ k * stateStepExpectedReward P r π s₀ (k + 1) := by
    rw [markovStepExpectation_apply]
    simp_rw [u, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun s' _ ↦
      (summable_stateStepExpectedReward P r hγ₀ hγ₁ π s').mul_left _]
    refine tsum_congr fun k ↦ ?_
    simp_rw [← mul_assoc, mul_comm (markovTransitionProb (policyMarkovKernel P π) s₀ _) (γ ^ k),
      mul_assoc, ← Finset.mul_sum]
    rw [stateStepExpectedReward_def, Function.iterate_succ_apply', markovStepExpectation_apply]
    rfl
  have hsplit : u s₀ = stateStepExpectedReward P r π s₀ 0 +
      ∑' k : ℕ, γ ^ (k + 1) * stateStepExpectedReward P r π s₀ (k + 1) := by
    simpa [Finset.sum_range_one, add_comm] using
      (Summable.sum_add_tsum_nat_add 1 (summable_stateStepExpectedReward P r hγ₀ hγ₁ π s₀)).symm
  have htail : (∑' k : ℕ, γ ^ (k + 1) * stateStepExpectedReward P r π s₀ (k + 1)) =
      γ * markovStepExpectation (policyMarkovKernel P π) u s₀ := by
    rw [hstep, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [pow_succ', mul_assoc]
  have hrhs : (∑ a : A, policyProb π s₀ a * (r s₀ a + γ * ∑ s' : S, (P s₀ a s').toReal * u s')) =
      policyImmediateReward r π s₀ +
        γ * markovStepExpectation (policyMarkovKernel P π) u s₀ := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [← policyImmediateReward_def, ← policy_sum_eq_markovStepExpectation, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsplit, htail, hrhs]; rfl

/-- Characterization of $v_\pi(s)$ via `discountedReturn` at any time step $t \in \mathbb{N}$:
$v_\pi(s) = G_t(\mathbb{E}_\pi[R_\bullet \mid S_t = s])$. -/
theorem stateValueFn_eq_discountedReturn (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (t : ℕ) :
    stateValueFn P r hγ₀ hγ₁ π s =
      discountedReturn γ (stateExpectedRewardSeq P r π s t) t := by
  rw [stateValueFn_eq_tsum P r hγ₀ hγ₁ π s, discountedReturn_def]
  refine tsum_congr fun k ↦ ?_
  have hidx : t + k + 1 - (t + 1) = k := by omega
  rw [stateExpectedRewardSeq_def, hidx]

/-- Expected step-$(k + 1)$ reward $\mathbb{E}_\pi[R_{t+k+1} \mid S_t = s, A_t = a]$ starting from
state-action pair $(s, a)$ under policy $\pi$. -/
def actionStepExpectedReward (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (s : S) (a : A) :
    ℕ → ℝ
  | 0 => r s a
  | k + 1 => ∑ s' : S, (P s a s').toReal * stateStepExpectedReward P r π s' k

@[simp]
lemma actionStepExpectedReward_zero (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (s : S)
    (a : A) : actionStepExpectedReward P r π s a 0 = r s a := (rfl)

@[simp]
lemma actionStepExpectedReward_succ (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (s : S)
    (a : A) (k : ℕ) :
    actionStepExpectedReward P r π s a (k + 1) =
      ∑ s' : S, (P s a s').toReal * stateStepExpectedReward P r π s' k := (rfl)

/-- Trajectory-indexed expected reward sequence $m \mapsto \mathbb{E}_\pi[R_m \mid S_t = s,
A_t = a]$ starting at time step $t$ from $(s, a)$. -/
def actionExpectedRewardSeq (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (s : S) (a : A)
    (t m : ℕ) : ℝ :=
  actionStepExpectedReward P r π s a (m - (t + 1))

lemma actionExpectedRewardSeq_def (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (s : S)
    (a : A) (t m : ℕ) :
    actionExpectedRewardSeq P r π s a t m = actionStepExpectedReward P r π s a (m - (t + 1)) :=
  (rfl)

/-- Summability of the discounted expected state-action reward series
$\sum_{k=0}^\infty \gamma^k \mathbb{E}_\pi[R_{t+k+1} \mid S_t = s, A_t = a]$ for
$\gamma \in [0, 1)$. -/
theorem summable_actionStepExpectedReward (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    Summable (fun k : ℕ ↦ γ ^ k * actionStepExpectedReward P r π s a k) := by
  refine (summable_nat_add_iff 1).mp ?_
  have hsum : Summable (fun k : ℕ ↦
      ∑ s' : S, (γ * (P s a s').toReal) * (γ ^ k * stateStepExpectedReward P r π s' k)) :=
    summable_sum fun s' _ ↦ (summable_stateStepExpectedReward P r hγ₀ hγ₁ π s').mul_left _
  refine hsum.congr fun k ↦ ?_
  rw [actionStepExpectedReward_succ, Finset.mul_sum, pow_succ']
  exact Finset.sum_congr rfl fun s' _ ↦ by ring

/-- Infinite-horizon expected discounted-return series characterization of $q_\pi(s, a)$:
$q_\pi(s, a) = \sum_{k=0}^\infty \gamma^k \mathbb{E}_\pi[R_{t+k+1} \mid S_t = s, A_t = a]$. -/
theorem actionValueFn_eq_tsum (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    actionValueFn P r hγ₀ hγ₁ π s a =
      ∑' k : ℕ, γ ^ k * actionStepExpectedReward P r π s a k := by
  have hsplit : (∑' k : ℕ, γ ^ k * actionStepExpectedReward P r π s a k) =
      r s a + ∑' k : ℕ, γ ^ (k + 1) * actionStepExpectedReward P r π s a (k + 1) := by
    simpa [Finset.sum_range_one, add_comm] using
      (Summable.sum_add_tsum_nat_add 1
        (summable_actionStepExpectedReward P r hγ₀ hγ₁ π s a)).symm
  rw [hsplit, actionValueFn_eq]
  congr 1
  simp_rw [stateValueFn_eq_tsum P r hγ₀ hγ₁ π, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun s' _ ↦
    (summable_stateStepExpectedReward P r hγ₀ hγ₁ π s').mul_left _, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [actionStepExpectedReward_succ, pow_succ']
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s' _ ↦ by ring

/-- Characterization of $q_\pi(s, a)$ via `discountedReturn` at any time step $t \in \mathbb{N}$:
$q_\pi(s, a) = G_t(\mathbb{E}_\pi[R_\bullet \mid S_t = s, A_t = a])$. -/
theorem actionValueFn_eq_discountedReturn (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) (t : ℕ) :
    actionValueFn P r hγ₀ hγ₁ π s a =
      discountedReturn γ (actionExpectedRewardSeq P r π s a t) t := by
  rw [actionValueFn_eq_tsum P r hγ₀ hγ₁ π s a, discountedReturn_def]
  refine tsum_congr fun k ↦ ?_
  have hidx : t + k + 1 - (t + 1) = k := by omega
  rw [actionExpectedRewardSeq_def, hidx]

end ExpectedDiscountedReturnSeries

/-! ### Trajectory Probability Laws via `TauCeti.Probability.Process.MarkovChain` -/

section PolicyTrajectoryLaws

open MeasureTheory ProbabilityTheory TauCeti.Probability

/-- Lift a discrete `MarkovChainKernel S` (`S → PMF S`) on a countable discrete measurable space
to a genuine Mathlib `ProbabilityTheory.Kernel S S`. -/
def markovChainKernelToKernel {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (K : MarkovChainKernel S) : Kernel S S :=
  Kernel.ofFunOfCountable (fun s ↦ (K s).toMeasure)

lemma markovChainKernelToKernel_def {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (K : MarkovChainKernel S) :
    markovChainKernelToKernel K = Kernel.ofFunOfCountable (fun s ↦ (K s).toMeasure) := (rfl)

@[simp, grind =]
lemma markovChainKernelToKernel_apply {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (K : MarkovChainKernel S) (s : S) :
    markovChainKernelToKernel K s = (K s).toMeasure := by
  rw [markovChainKernelToKernel_def, ProbabilityTheory.Kernel.ofFunOfCountable]; rfl

/-- `markovChainKernelToKernel K` is a Markov kernel. -/
theorem isMarkovKernel_markovChainKernelToKernel {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (K : MarkovChainKernel S) :
    IsMarkovKernel (markovChainKernelToKernel K) :=
  ⟨fun s ↦ by rw [markovChainKernelToKernel_apply]; infer_instance⟩

instance instIsMarkovKernel_markovChainKernelToKernel {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (K : MarkovChainKernel S) :
    IsMarkovKernel (markovChainKernelToKernel K) :=
  isMarkovKernel_markovChainKernelToKernel K

/-- Exact finite-prefix cylinder probability law of a discrete Markov chain starting at $s_0$:
$\Pr(S_0 = w_0, \dots, S_n = w_n) = \mathbf{1}_{w_0 = s_0} \prod_{i=0}^{n-1} K(w_i, w_{i+1})$. -/
theorem markovChainLaw_dirac_map_prefix_singleton {S : Type*} [Countable S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (K : MarkovChainKernel S) (s₀ : S) (n : ℕ)
    (w : Fin (n + 1) → S) :
    ((markovChainLaw (Measure.dirac s₀) (markovChainKernelToKernel K)).map
      (fun x (i : Fin (n + 1)) ↦ x i.1)) {w} =
      Measure.dirac s₀ {w 0} * ∏ i : Fin n, K (w i.castSucc) (w i.succ) := by
  rw [markovChainLaw_map_prefix_apply_singleton]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [markovChainKernelToKernel_apply,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]

/-- One-step Markov transition law of consecutive trajectory coordinates $(S_n, S_{n+1})$ under
`markovChainLaw`. -/
theorem markovChainLaw_cond_succ {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ν : Measure S) [SFinite ν] (K : MarkovChainKernel S) (n : ℕ) :
    (markovChainLaw ν (markovChainKernelToKernel K)).map (fun x ↦ (x n, x (n + 1))) =
      ((markovChainLaw ν (markovChainKernelToKernel K)).map fun x ↦ x n) ⊗ₘ
        markovChainKernelToKernel K :=
  markovChainLaw_map_pair_succ ν (markovChainKernelToKernel K) n

/-- Finite-state Bochner integral against a `PMF` measure equals the probability-weighted sum. -/
theorem integral_toMeasure_pmf {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (p : PMF S) (f : S → ℝ) :
    ∫ s', f s' ∂p.toMeasure = ∑ s' : S, (p s').toReal * f s' := by
  have hint : Integrable f p.toMeasure :=
    Integrable.of_finite
  rw [integral_fintype hint]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), smul_eq_mul]

/-- The expectation of $f(S_k)$ under the `TauCeti` trajectory law `markovChainLaw` starting at
$s_0$ equals $((K_{\mathrm{step}})^k f)(s_0)$. -/
theorem integral_markovChainLaw_eval {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (K : MarkovChainKernel S) (s₀ : S) (f : S → ℝ) (k : ℕ) :
    ∫ x, f (x k) ∂(markovChainLaw (Measure.dirac s₀) (markovChainKernelToKernel K)) =
      ((markovStepExpectation K)^[k] f) s₀ := by
  let μ : ℕ → Measure S := fun j ↦
    (markovChainLaw (Measure.dirac s₀) (markovChainKernelToKernel K)).map fun x ↦ x j
  have hstep : ∀ j : ℕ, ∫ s, f s ∂μ j = ((markovStepExpectation K)^[j] f) s₀ := by
    intro j
    induction j generalizing f with
    | zero =>
      have hμ₀ : μ 0 = Measure.dirac s₀ :=
        markovChainLaw_map_eval_zero (Measure.dirac s₀) (markovChainKernelToKernel K)
      rw [hμ₀, integral_dirac f s₀, Function.iterate_zero_apply]
    | succ j ih =>
      have hμs : μ (j + 1) = (markovChainKernelToKernel K) ∘ₘ μ j :=
        markovChainLaw_map_eval_succ (Measure.dirac s₀) (markovChainKernelToKernel K) j
      have hint : Integrable f ((markovChainKernelToKernel K) ∘ₘ μ j) := Integrable.of_finite
      rw [hμs, integral_fintype hint]
      have hcomp : ∀ s' : S, ((markovChainKernelToKernel K) ∘ₘ μ j).real {s'} =
          ∑ s : S, (μ j).real {s} * markovTransitionProb K s s' := fun s' ↦ by
        rw [Measure.real_def,
          Measure.bind_apply (MeasurableSet.singleton s')
            (markovChainKernelToKernel K).aemeasurable,
          lintegral_fintype]
        simp_rw [markovChainKernelToKernel_apply,
          PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
        rw [ENNReal.toReal_sum fun s _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top (K s) s')
          (measure_ne_top (μ j) {s})]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [ENNReal.toReal_mul, mul_comm, Measure.real_def, markovTransitionProb_def]
      calc
        ∑ s' : S, ((markovChainKernelToKernel K) ∘ₘ μ j).real {s'} • f s'
          = ∑ s' : S, (∑ s : S, (μ j).real {s} * markovTransitionProb K s s') * f s' := by
            refine Finset.sum_congr rfl fun s' _ ↦ by rw [smul_eq_mul, hcomp s']
        _ = ∑ s : S, (μ j).real {s} * ∑ s' : S, markovTransitionProb K s s' * f s' := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum]
        _ = ∫ s, markovStepExpectation K f s ∂μ j := by
            rw [integral_fintype Integrable.of_finite]
            refine Finset.sum_congr rfl fun s _ ↦ by rw [smul_eq_mul, markovStepExpectation_apply]
        _ = ((markovStepExpectation K)^[j] (markovStepExpectation K f)) s₀ :=
            ih (markovStepExpectation K f)
        _ = ((markovStepExpectation K)^[j + 1] f) s₀ := by
            rw [← Function.iterate_succ_apply]
  have heval := hstep k
  have hm : AEStronglyMeasurable f (μ k) := (Measurable.of_discrete (f := f)).aestronglyMeasurable
  rw [← integral_map (measurable_pi_apply k).aemeasurable hm]
  exact heval

/-- The expectation of the immediate policy reward $r_\pi(S_k)$ along trajectories drawn from
`markovChainLaw` starting at $s_0$ equals `stateStepExpectedReward P r π s₀ k`. -/
theorem integral_markovChainLaw_policyImmediateReward {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (P : S → A → PMF S) (r : S → A → ℝ)
    (π : S → PMF A) (s₀ : S) (k : ℕ) :
    ∫ x, policyImmediateReward r π (x k) ∂(markovChainLaw (Measure.dirac s₀)
      (markovChainKernelToKernel (policyMarkovKernel P π))) =
      stateStepExpectedReward P r π s₀ k :=
  integral_markovChainLaw_eval (policyMarkovKernel P π) s₀ (policyImmediateReward r π) k

/-- Trajectory expectation characterization of $v_\pi(s_0)$:
$v_\pi(s_0) = \mathbb{E}_{\tau \sim \mathrm{markovChainLaw}(\delta_{s_0}, P_\pi)}\!\left[
\sum_{k=0}^\infty \gamma^k r_\pi(\tau_k)\right]$. -/
theorem stateValueFn_eq_integral_markovChainLaw_tsum {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s₀ : S) :
    stateValueFn P r hγ₀ hγ₁ π s₀ =
      ∫ x, (∑' k : ℕ, γ ^ k * policyImmediateReward r π (x k)) ∂(markovChainLaw (Measure.dirac s₀)
        (markovChainKernelToKernel (policyMarkovKernel P π))) := by
  let μ := markovChainLaw (Measure.dirac s₀) (markovChainKernelToKernel (policyMarkovKernel P π))
  let F : ℕ → (ℕ → S) → ℝ := fun k x ↦ γ ^ k * policyImmediateReward r π (x k)
  have hF_meas : ∀ k : ℕ, Measurable (F k) := fun k ↦
    ((Measurable.of_discrete (f := policyImmediateReward r π)).comp
      (measurable_pi_apply k)).const_mul (γ ^ k)
  have hF_bound : ∀ k (x : ℕ → S), ‖F k x‖ ≤ γ ^ k * ‖policyImmediateReward r π‖ := fun k x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (policyImmediateReward r π) (x k))
      (pow_nonneg hγ₀ k)
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦
    Integrable.of_bound (hF_meas k).aestronglyMeasurable
      (γ ^ k * ‖policyImmediateReward r π‖) (ae_of_all μ (hF_bound k))
  have hF_sum : Summable fun k : ℕ ↦ ∫ x, ‖F k x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun x ↦ norm_nonneg (F k x))
      (fun k ↦ ?_) ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right ‖policyImmediateReward r π‖)
    calc
      ∫ x, ‖F k x‖ ∂μ ≤ ∫ _ : ℕ → S, (γ ^ k * ‖policyImmediateReward r π‖) ∂μ :=
        integral_mono (hF_int k).norm (integrable_const _) (hF_bound k)
      _ = γ ^ k * ‖policyImmediateReward r π‖ := by simp
  have htsum := integral_tsum_of_summable_integral_norm hF_int hF_sum
  rw [stateValueFn_eq_tsum P r hγ₀ hγ₁ π s₀, ← htsum]
  refine tsum_congr fun k ↦ ?_
  have hk := congr_arg (γ ^ k * ·) (integral_markovChainLaw_policyImmediateReward P r π s₀ k)
  simpa [F, ← integral_const_mul] using hk.symm

end PolicyTrajectoryLaws

/-! ### Section 3.2: Optimal Policies, Optimal Value Functions, and Bellman Optimality -/

section OptimalPoliciesAndBellmanOptimality

variable {S A R : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Every policy $\pi$ has state-value function bounded above by $v_*$:
$v_\pi(s) \le v_*(s)$ for all $s \in \mathcal{S}$. -/
theorem stateValueFn_le_optimalStateValueFn (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    stateValueFn P r hγ₀ hγ₁ π s ≤ optimalStateValueFn P r hγ₀ hγ₁ s := by
  rw [stateValueFn_def, optimalStateValueFn_def]
  exact ProbabilityTheory.randPolicyValue_le_optValue P r hγ₀ hγ₁ π s

/-- Every policy $\pi$ has action-value function bounded above by $q_*$:
$q_\pi(s, a) \le q_*(s, a)$ for all $(s, a) \in \mathcal{S} \times \mathcal{A}$. -/
theorem actionValueFn_le_optimalActionValueFn (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    actionValueFn P r hγ₀ hγ₁ π s a ≤ optimalActionValueFn P r hγ₀ hγ₁ s a := by
  rw [actionValueFn_def, optimalActionValueFn_def, stateValueFn_def, optimalStateValueFn_def]
  exact ProbabilityTheory.bellmanActionVal_mono P r hγ₀
    (ProbabilityTheory.randPolicyValue_le_optValue P r hγ₀ hγ₁ π) s a

/-- Existence of an optimal policy $\pi^*$ simultaneously attaining $v_{\pi^*} = v_*$ and
$q_{\pi^*} = q_*$ and dominating every stationary policy $\pi$ under `PolicyLe`. -/
theorem exists_optimal_policy (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) :
    ∃ πStar : S → PMF A,
      stateValueFn P r hγ₀ hγ₁ πStar = optimalStateValueFn P r hγ₀ hγ₁ ∧
      actionValueFn P r hγ₀ hγ₁ πStar = optimalActionValueFn P r hγ₀ hγ₁ ∧
      ∀ π : S → PMF A, PolicyLe P r hγ₀ hγ₁ π πStar := by
  refine ⟨optimalPolicy P r hγ₀ hγ₁, stateValueFn_optimalPolicy P r hγ₀ hγ₁,
    actionValueFn_optimalPolicy P r hγ₀ hγ₁, fun π ↦ (policyLe_iff P r hγ₀ hγ₁).mpr fun s ↦ ?_⟩
  rw [stateValueFn_optimalPolicy]; exact stateValueFn_le_optimalStateValueFn P r hγ₀ hγ₁ π s

/-- The optimal state-value function $v_*(s)$ is the maximum of the optimal action-value function
$q_*(s, a)$ over all actions $a \in \mathcal{A}$:
$v_*(s) = \max_{a \in \mathcal{A}} q_*(s, a)$. -/
theorem optimalStateValueFn_eq_sup_optimalActionValueFn (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    optimalStateValueFn P r hγ₀ hγ₁ s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ optimalActionValueFn P r hγ₀ hγ₁ s a) := by
  rw [optimalStateValueFn_def, ← ProbabilityTheory.optBellmanOp_optValue P r hγ₀ hγ₁,
    ProbabilityTheory.optBellmanOp_apply]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun a _ ↦ ?_
  rw [optimalActionValueFn_def, optimalStateValueFn_def]

/-- Bellman optimality equation for the state-value function $v_*$:
$v_*(s) = \max_{a \in \mathcal{A}}\left[r(s, a) + \gamma \sum_{s' \in \mathcal{S}} p(s' \mid s, a)\,
v_*(s')\right]$. -/
theorem bellman_optimality_state (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (s : S) :
    optimalStateValueFn P r hγ₀ hγ₁ s =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ r s a + γ * ∑ s' : S, (P s a s').toReal * optimalStateValueFn P r hγ₀ hγ₁ s') :=
  by rw [optimalStateValueFn_eq_sup_optimalActionValueFn]; simp_rw [optimalActionValueFn_eq]

/-- Joint-distribution Bellman optimality equation for $v_*$ in an environment model `envP`:
$v_*(s) = \max_{a \in \mathcal{A}} \sum_{s' \in \mathcal{S}} \sum_{r_0 \in \mathcal{R}}
p(s', r_0 \mid s, a)\left[\mathrm{valR}(r_0) + \gamma v_*(s')\right]$. -/
theorem bellman_optimality_state_envModel [Fintype R] (envP : S → A → PMF (S × R)) (valR : R → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    optimalStateValueFn (envMarginalKernel envP) (envExpectedReward envP valR) hγ₀ hγ₁ s =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ ∑ s' : S, ∑ r₀ : R, envJointProb envP s a s' r₀ *
          (valR r₀ + γ * optimalStateValueFn (envMarginalKernel envP)
            (envExpectedReward envP valR) hγ₀ hγ₁ s')) := by
  simp_rw [sum_envJointProb_reward_add_discount, ← optimalActionValueFn_def]
  exact optimalStateValueFn_eq_sup_optimalActionValueFn (envMarginalKernel envP)
    (envExpectedReward envP valR) hγ₀ hγ₁ s

/-- Bellman optimality equation for the action-value function $q_*$:
$q_*(s, a) = r(s, a) + \gamma \sum_{s' \in \mathcal{S}} p(s' \mid s, a)
\max_{a' \in \mathcal{A}} q_*(s', a')$. -/
theorem bellman_optimality_action (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (s : S) (a : A) :
    optimalActionValueFn P r hγ₀ hγ₁ s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ optimalActionValueFn P r hγ₀ hγ₁ s' a') :=
  by
  simp_rw [← optimalStateValueFn_eq_sup_optimalActionValueFn P r hγ₀ hγ₁]
  exact optimalActionValueFn_eq P r hγ₀ hγ₁ s a

/-- Joint-distribution Bellman optimality equation for $q_*$ in an environment model `envP`:
$q_*(s, a) = \sum_{s' \in \mathcal{S}} \sum_{r_0 \in \mathcal{R}} p(s', r_0 \mid s, a)
\left[\mathrm{valR}(r_0) + \gamma \max_{a' \in \mathcal{A}} q_*(s', a')\right]$. -/
theorem bellman_optimality_action_envModel [Fintype R] (envP : S → A → PMF (S × R)) (valR : R → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optimalActionValueFn (envMarginalKernel envP) (envExpectedReward envP valR) hγ₀ hγ₁ s a =
      ∑ s' : S, ∑ r₀ : R, envJointProb envP s a s' r₀ *
        (valR r₀ + γ * Finset.univ.sup' Finset.univ_nonempty
          (fun a' ↦ optimalActionValueFn (envMarginalKernel envP) (envExpectedReward envP valR)
            hγ₀ hγ₁ s' a')) := by
  simp_rw [← optimalStateValueFn_eq_sup_optimalActionValueFn (envMarginalKernel envP)
    (envExpectedReward envP valR) hγ₀ hγ₁]
  rw [optimalActionValueFn_def]
  exact (sum_envJointProb_reward_add_discount envP valR γ
    (optimalStateValueFn (envMarginalKernel envP) (envExpectedReward envP valR) hγ₀ hγ₁) s a).symm

/-- Uniqueness of the solution to the Bellman state-value optimality equation on a finite MDP. -/
theorem optimalStateValueFn_unique (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {v : S → ℝ}
    (hv : ∀ s : S, v s = Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ r s a + γ * ∑ s' : S, (P s a s').toReal * v s')) :
    v = optimalStateValueFn P r hγ₀ hγ₁ := by
  rw [optimalStateValueFn_def]
  refine ProbabilityTheory.optValue_unique P r hγ₀ hγ₁ (funext fun s ↦ ?_)
  rw [ProbabilityTheory.optBellmanOp_apply]
  simp_rw [ProbabilityTheory.bellmanActionVal_def]
  exact (hv s).symm

/-- Uniqueness of the solution to the Bellman action-value optimality equation on a finite MDP. -/
theorem optimalActionValueFn_unique (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {q : S → A → ℝ}
    (hq : ∀ s a, q s a = r s a + γ * ∑ s' : S, (P s a s').toReal *
      Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q s' a')) :
    q = optimalActionValueFn P r hγ₀ hγ₁ := by
  let vq : S → ℝ := fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q s a')
  have hvq : vq = optimalStateValueFn P r hγ₀ hγ₁ :=
    optimalStateValueFn_unique P r hγ₀ hγ₁ fun s ↦
      Finset.sup'_congr Finset.univ_nonempty rfl fun a _ ↦ hq s a
  ext s a; rw [hq s a, optimalActionValueFn_eq]
  change r s a + γ * ∑ s' : S, (P s a s').toReal * vq s' = _; rw [hvq]

end OptimalPoliciesAndBellmanOptimality

/-! ### Countably Infinite Unbounded Bellman Non-Uniqueness (`chapter2.tex:180`) -/

section InfiniteStateNonUniqueness

/-- On countably infinite state space $S = \mathbb{N}$ (deterministic shift $s \mapsto s + 1$,
zero reward, discount $\gamma = 1/2$), the Bellman optimality equation admits multiple distinct
unbounded solutions ($v_1 \equiv 0$ and $v_2(n) = 2^n$). -/
theorem exists_unbounded_bellman_opt_nonunique_nat :
    ∃ (P : ℕ → Unit → PMF ℕ) (r : ℕ → Unit → ℝ) (γ : ℝ),
      0 ≤ γ ∧ γ < 1 ∧ ∃ v₁ v₂ : ℕ → ℝ, v₁ ≠ v₂ ∧
        (∀ s : ℕ, v₁ s = Finset.univ.sup' Finset.univ_nonempty
          (fun a : Unit ↦ r s a + γ * ∑' s' : ℕ, (P s a s').toReal * v₁ s')) ∧
        (∀ s : ℕ, v₂ s = Finset.univ.sup' Finset.univ_nonempty
          (fun a : Unit ↦ r s a + γ * ∑' s' : ℕ, (P s a s').toReal * v₂ s')) := by
  let P : ℕ → Unit → PMF ℕ := fun s _ ↦ PMF.pure (s + 1)
  let r : ℕ → Unit → ℝ := fun _ _ ↦ 0
  let v₁ : ℕ → ℝ := fun _ ↦ 0
  let v₂ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  refine ⟨P, r, 1 / 2, by norm_num, by norm_num, v₁, v₂, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    simp [v₁, v₂] at h0
  · intro s
    simp [v₁, r]
  · intro s
    have htsum : (∑' s' : ℕ, (P s () s').toReal * v₂ s') = v₂ (s + 1) := by
      rw [tsum_eq_single (s + 1)]
      · simp [P, PMF.pure_apply]
      · intro s' hs'
        simp [P, PMF.pure_apply, hs']
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun a : Unit ↦ r s a + (1 / 2 : ℝ) * ∑' s' : ℕ, (P s a s').toReal * v₂ s') =
        (1 / 2 : ℝ) * v₂ (s + 1) := by
      simp [r, htsum]
    rw [hsup]
    dsimp [v₂]
    rw [pow_succ']
    ring

end InfiniteStateNonUniqueness

end Papers.arxiv_2410_03706

end
end
