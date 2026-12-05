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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Markov Decision Process, Environment Model, and Value-Function Definitions

Core definitions and `@[simp]` / `_def` / `_apply` API lemmas for Sections 3.1–3.2 of Chapter 3
("Overview on Reinforcement Learning", `chapter2.tex`, compiled as Chapter 3 in `main.tex`) of
David Krame Kadurha, *Topological
Foundations of Reinforcement Learning*, `arXiv:2410.03706v1`, under standard Lean axioms, built on
canonical `Mathlib`, `TauCeti`, and `PaperLib.Probability.Decision.MarkovDecisionProcess.Basic`
carriers.

## Main declarations

- **Markov chains, MDPs, and policies**: `MarkovChainKernel`, `markovTransitionProb`, `MDP`,
  `MDP.transitionProb`, `MDP.reward`, `canonicalTwoStateMDP`, `DeterministicPolicy`,
  `StochasticPolicy`, `NonStationaryPolicy`, `deterministicToStochastic`, `IsStationaryPolicy`,
  `policyProb`.
- **Environment models**: `envJointProb`, `envStateTransitionProb`, `envMarginalKernel`,
  `envExpectedReward`, `envNextStateReward`, `envNextStateReward_of_pos`,
  `envStateTransitionProb_mul_envNextStateReward`,
  `sum_envStateTransitionProb_mul_envNextStateReward`, `envToMDP`,
  `sum_envJointProb_reward_add_discount`.
- **Value functions, policy ordering, and optimal values/policy**: `stateValueFn`,
  `actionValueFn`, `actionValueFn_eq`, `PolicyLe`, `optimalStateValueFn`, `optimalActionValueFn`,
  `optimalActionValueFn_eq`, `optimalPolicy`, `stateValueFn_optimalPolicy`,
  `actionValueFn_optimalPolicy`.

## Source correspondence

Corresponds to the core definitions of Sections 3.1–3.2 (`chapter2.tex:5–183`):
- Def. 3.1.1 (`chapter2.tex:5–14`, Eqs. (3.1.1)–(3.1.2)): `MarkovChainKernel`,
  `markovTransitionProb`, `markovTransitionProb_nonneg`, `sum_markovTransitionProb_eq_one`,
  `markovTransitionProb_le_one`.
- Def. 3.1.2 (`chapter2.tex:16–33`, Eq. (3.1.3)): `MDP`, `MDP.transitionProb`, `MDP.reward`,
  `canonicalTwoStateMDP`.
- Def. 3.1.3 & Eq. `equation : policy-definition` (`chapter2.tex:35–42, 106–108`):
  `DeterministicPolicy`, `StochasticPolicy`, `NonStationaryPolicy`, `deterministicToStochastic`,
  `IsStationaryPolicy`, `policyProb`, `policyProb_nonneg`, `sum_policyProb_eq_one`.
- Section 3.1 items 2–3 (`\label{section : model_of_env}`, `chapter2.tex:64–90`): `envJointProb`,
  `envStateTransitionProb`, `envMarginalKernel`, `envExpectedReward`, `envNextStateReward`,
  `envToMDP`, `sum_envJointProb_reward_add_discount`.
- Sections 3.1 item 5 & 3.2 (`chapter2.tex:102–183`): `stateValueFn`, `actionValueFn`,
  `PolicyLe`, `optimalStateValueFn`, `optimalActionValueFn`, `optimalPolicy`,
  `stateValueFn_optimalPolicy`, `actionValueFn_optimalPolicy`.

## Formalization Notes

None in the core definitions; see `Papers/arxiv_2410_03706/MarkovDecisionProcess.lean` and
`README.md#formalization-notes` for countably-infinite uniqueness errata in Section 3.2.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_03706

/-! ### Section 3.1: Markov Chains, MDPs, and Policies -/

section MarkovChainsAndMDPs

/-- Discrete-time Markov chain transition kernel $K : \mathcal{S} \to \Delta(\mathcal{S})$ on a
state space $\mathcal{S}$. -/
abbrev MarkovChainKernel (S : Type*) : Type _ := S → PMF S

/-- Markov chain transition probability $p(s' \mid s) = \Pr(S_{t+1} = s' \mid S_t = s)$. -/
def markovTransitionProb {S : Type*} (K : S → PMF S) (s s' : S) : ℝ := (K s s').toReal

lemma markovTransitionProb_def {S : Type*} (K : S → PMF S) (s s' : S) :
    markovTransitionProb K s s' = (K s s').toReal := (rfl)

/-- Every Markov chain transition probability $p(s' \mid s)$ is nonnegative. -/
lemma markovTransitionProb_nonneg {S : Type*} (K : S → PMF S) (s s' : S) :
    0 ≤ markovTransitionProb K s s' := ENNReal.toReal_nonneg

/-- On a finite state space $\mathcal{S}$, the outgoing transition probabilities from any state
$s \in \mathcal{S}$ sum to $1$: $\sum_{s' \in \mathcal{S}} p(s' \mid s) = 1$. -/
@[simp]
theorem sum_markovTransitionProb_eq_one {S : Type*} [Fintype S] (K : S → PMF S) (s : S) :
    ∑ s' : S, markovTransitionProb K s s' = 1 := PMF.sum_toReal_eq_one (K s)

/-- Every Markov chain transition probability satisfies $p(s' \mid s) \le 1$. -/
lemma markovTransitionProb_le_one {S : Type*} (K : S → PMF S) (s s' : S) :
    markovTransitionProb K s s' ≤ 1 := by
  rw [markovTransitionProb_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top ((K s).coe_le_one s')

/-- A 5-tuple Markov Decision Process $\mathcal{M} = \langle \mathcal{S}, \mathcal{A}, p, r,
\gamma \rangle$ consisting of a state space `S`, an action space `A`, a transition probability
kernel `P : S → A → PMF S`, a transition-dependent reward function `rTrans : S → A → S → ℝ`, and a
discount factor `γ ∈ [0, 1)`. -/
@[ext]
structure MDP (S A : Type*) where
  /-- Environment transition probability kernel $p(\cdot \mid s, a)$. -/
  P : S → A → PMF S
  /-- Transition-dependent reward function $r : \mathcal{S} \times \mathcal{A} \times \mathcal{S}
  \to \mathbb{R}$. -/
  rTrans : S → A → S → ℝ
  /-- Discount factor $\gamma \in [0, 1)$. -/
  γ : ℝ
  /-- Nonnegativity of the discount factor: $0 \le \gamma$. -/
  γ_nonneg : 0 ≤ γ
  /-- Strict sub-unity of the discount factor: $\gamma < 1$. -/
  γ_lt_one : γ < 1

/-- Transition probability $p(s, a, s') \equiv p(s' \mid s, a)$ of an MDP $\mathcal{M}$. -/
def MDP.transitionProb {S A : Type*} (M : MDP S A) (s : S) (a : A) (s' : S) : ℝ :=
  (M.P s a s').toReal

lemma MDP.transitionProb_def {S A : Type*} (M : MDP S A) (s : S) (a : A) (s' : S) :
    M.transitionProb s a s' = (M.P s a s').toReal := (rfl)

/-- Every MDP transition probability $p(s' \mid s, a)$ is nonnegative. -/
lemma MDP.transitionProb_nonneg {S A : Type*} (M : MDP S A) (s : S) (a : A) (s' : S) :
    0 ≤ M.transitionProb s a s' := ENNReal.toReal_nonneg

/-- On a finite state space, outgoing MDP transition probabilities from any $(s, a)$ sum to $1$. -/
@[simp]
theorem MDP.sum_transitionProb_eq_one {S A : Type*} [Fintype S] (M : MDP S A) (s : S) (a : A) :
    ∑ s' : S, M.transitionProb s a s' = 1 := PMF.sum_toReal_eq_one (M.P s a)

/-- Expected immediate state-action reward $r(s, a) = \sum_{s' \in \mathcal{S}} p(s' \mid s, a)\,
r(s, a, s')$ induced by an MDP $\mathcal{M}$ on a finite state space. -/
def MDP.reward {S A : Type*} (M : MDP S A) [Fintype S] (s : S) (a : A) : ℝ :=
  ∑ s' : S, (M.P s a s').toReal * M.rTrans s a s'

lemma MDP.reward_def {S A : Type*} (M : MDP S A) [Fintype S] (s : S) (a : A) :
    M.reward s a = ∑ s' : S, (M.P s a s').toReal * M.rTrans s a s' := (rfl)

/-- When the transition reward $r(s, a, s') = r_0(s, a)$ is independent of the next state $s'$,
`MDP.reward` recovers $r_0(s, a)$. -/
@[simp]
lemma MDP.reward_of_nextState_indep {S A : Type*} (M : MDP S A) [Fintype S] (r₀ : S → A → ℝ)
    (hr : ∀ s a s', M.rTrans s a s' = r₀ s a) (s : S) (a : A) : M.reward s a = r₀ s a := by
  simp only [MDP.reward, hr, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Concrete non-degenerate two-state, two-action MDP benchmark instance with $\gamma = 1/2$. -/
def canonicalTwoStateMDP : MDP (Fin 2) (Fin 2) where
  P := fun _ a ↦ PMF.pure a
  rTrans := fun s a s' ↦ if s = s' ∧ a = 1 then 1 else 0
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

/-- `canonicalTwoStateMDP` witnesses nonemptiness of `MDP (Fin 2) (Fin 2)`. -/
instance instInhabitedMDPFinTwo : Inhabited (MDP (Fin 2) (Fin 2)) := ⟨canonicalTwoStateMDP⟩

/-- Deterministic stationary decision rule $d : \mathcal{S} \to \mathcal{A}$. -/
abbrev DeterministicPolicy (S A : Type*) : Type _ := S → A

/-- Stochastic stationary policy $\pi : \mathcal{S} \to \Delta(\mathcal{A})$. -/
abbrev StochasticPolicy (S A : Type*) : Type _ := S → PMF A

/-- Time-indexed (non-stationary) policy $\pi : \mathbb{N} \to \mathcal{S} \to
\Delta(\mathcal{A})$. -/
abbrev NonStationaryPolicy (S A : Type*) : Type _ := ℕ → S → PMF A

/-- Embedding of a deterministic policy $d : \mathcal{S} \to \mathcal{A}$ into a stochastic
stationary policy via point masses $s \mapsto \delta_{d(s)}$. -/
def deterministicToStochastic {S A : Type*} (d : S → A) : S → PMF A := fun s ↦ PMF.pure (d s)

lemma deterministicToStochastic_def {S A : Type*} (d : S → A) :
    deterministicToStochastic d = fun s ↦ PMF.pure (d s) := (rfl)

@[simp, grind =]
lemma deterministicToStochastic_apply {S A : Type*} (d : S → A) (s : S) :
    deterministicToStochastic d s = PMF.pure (d s) := (rfl)

/-- The point-mass embedding `deterministicToStochastic` is injective. -/
theorem deterministicToStochastic_injective {S A : Type*} :
    Function.Injective (@deterministicToStochastic S A) := fun _ _ h ↦
  funext fun s ↦ Set.singleton_injective (by simpa using congr_arg PMF.support (congr_fun h s))

/-- A time-indexed policy $\pi : \mathbb{N} \to \mathcal{S} \to \Delta(\mathcal{A})$ is stationary
if it is constant across all time steps. -/
def IsStationaryPolicy {S A : Type*} (π : ℕ → S → PMF A) : Prop := ∀ t₁ t₂ : ℕ, π t₁ = π t₂

lemma isStationaryPolicy_def {S A : Type*} (π : ℕ → S → PMF A) :
    IsStationaryPolicy π = (∀ t₁ t₂ : ℕ, π t₁ = π t₂) := (rfl)

@[simp]
lemma isStationaryPolicy_iff {S A : Type*} {π : ℕ → S → PMF A} :
    IsStationaryPolicy π ↔ ∀ t₁ t₂ : ℕ, π t₁ = π t₂ := Iff.rfl

lemma isStationaryPolicy_const {S A : Type*} (π₀ : S → PMF A) :
    IsStationaryPolicy (fun _ : ℕ ↦ π₀) := fun _ _ ↦ rfl

/-- A non-stationary policy is stationary if and only if it equals a fixed stationary policy at
every time step. -/
theorem isStationaryPolicy_iff_exists_const {S A : Type*} {π : ℕ → S → PMF A} :
    IsStationaryPolicy π ↔ ∃ π₀ : S → PMF A, ∀ t : ℕ, π t = π₀ :=
  ⟨fun h ↦ ⟨π 0, fun t ↦ h t 0⟩, fun ⟨_, h⟩ t₁ t₂ ↦ (h t₁).trans (h t₂).symm⟩

/-- Conditional probability $\pi(a \mid s) = \Pr(A_t = a \mid S_t = s)$ of selecting action $a$ in
state $s$ under a stochastic policy $\pi$. -/
def policyProb {S A : Type*} (π : S → PMF A) (s : S) (a : A) : ℝ := (π s a).toReal

lemma policyProb_def {S A : Type*} (π : S → PMF A) (s : S) (a : A) :
    policyProb π s a = (π s a).toReal := (rfl)

/-- Every policy probability $\pi(a \mid s)$ is nonnegative. -/
lemma policyProb_nonneg {S A : Type*} (π : S → PMF A) (s : S) (a : A) :
    0 ≤ policyProb π s a := ENNReal.toReal_nonneg

/-- On a finite action space $\mathcal{A}$, the action probabilities $\pi(a \mid s)$ at any state
$s$ sum to $1$. -/
@[simp]
theorem sum_policyProb_eq_one {S A : Type*} [Fintype A] (π : S → PMF A) (s : S) :
    ∑ a : A, policyProb π s a = 1 := PMF.sum_toReal_eq_one (π s)

/-- Every action probability satisfies $\pi(a \mid s) \le 1$. -/
lemma policyProb_le_one {S A : Type*} (π : S → PMF A) (s : S) (a : A) :
    policyProb π s a ≤ 1 := by
  rw [policyProb_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top ((π s).coe_le_one a)

/-- Under a deterministic policy $d : \mathcal{S} \to \mathcal{A}$, the action probability
$\pi(a \mid s)$ is $1$ if $a = d(s)$ and $0$ otherwise. -/
lemma policyProb_deterministicToStochastic {S A : Type*} [DecidableEq A] (d : S → A) (s : S)
    (a : A) : policyProb (deterministicToStochastic d) s a = if a = d s then 1 else 0 := by
  simp [policyProb, deterministicToStochastic, PMF.pure_apply, apply_ite ENNReal.toReal]

end MarkovChainsAndMDPs

/-! ### Section 3.1 (Items 2–3): Model of the Environment and Transition/Reward Reductions -/

section EnvironmentModel

variable {S A R : Type*}

/-- Joint transition-reward probability $p(s', r \mid s, a) = \Pr(S_t = s', R_t = r \mid
S_{t-1} = s, A_{t-1} = a)$ from a general environment model `envP : S → A → PMF (S × R)`. -/
def envJointProb (envP : S → A → PMF (S × R)) (s : S) (a : A) (s' : S) (r : R) : ℝ :=
  (envP s a (s', r)).toReal

lemma envJointProb_def (envP : S → A → PMF (S × R)) (s : S) (a : A) (s' : S) (r : R) :
    envJointProb envP s a s' r = (envP s a (s', r)).toReal := (rfl)

/-- Every joint environment probability $p(s', r \mid s, a)$ is nonnegative. -/
lemma envJointProb_nonneg (envP : S → A → PMF (S × R)) (s : S) (a : A) (s' : S) (r : R) :
    0 ≤ envJointProb envP s a s' r := ENNReal.toReal_nonneg

/-- On finite state and reward spaces, the joint environment probabilities sum to $1$:
$\sum_{s' \in \mathcal{S}} \sum_{r \in \mathcal{R}} p(s', r \mid s, a) = 1$. -/
@[simp]
theorem sum_envJointProb_eq_one [Fintype S] [Fintype R] (envP : S → A → PMF (S × R))
    (s : S) (a : A) : ∑ s' : S, ∑ r : R, envJointProb envP s a s' r = 1 := by
  simp_rw [envJointProb_def]
  rw [← Fintype.sum_prod_type fun x : S × R ↦ (envP s a x).toReal]
  exact PMF.sum_toReal_eq_one (envP s a)

/-- Marginal state transition probability $p(s' \mid s, a) = \sum_{r \in \mathcal{R}}
p(s', r \mid s, a)$ obtained by marginalizing out the reward from the environment model. -/
def envStateTransitionProb [Fintype R] (envP : S → A → PMF (S × R)) (s : S) (a : A) (s' : S) : ℝ :=
  ∑ r : R, envJointProb envP s a s' r

lemma envStateTransitionProb_def [Fintype R] (envP : S → A → PMF (S × R)) (s : S) (a : A)
    (s' : S) : envStateTransitionProb envP s a s' = ∑ r : R, envJointProb envP s a s' r := (rfl)

/-- Every marginal state transition probability $p(s' \mid s, a)$ is nonnegative. -/
lemma envStateTransitionProb_nonneg [Fintype R] (envP : S → A → PMF (S × R)) (s : S) (a : A)
    (s' : S) : 0 ≤ envStateTransitionProb envP s a s' :=
  Finset.sum_nonneg fun r _ ↦ envJointProb_nonneg envP s a s' r

lemma envJointProb_le_envStateTransitionProb [Fintype R] (envP : S → A → PMF (S × R)) (s : S)
    (a : A) (s' : S) (r : R) : envJointProb envP s a s' r ≤ envStateTransitionProb envP s a s' :=
  Finset.single_le_sum (fun r₀ _ ↦ envJointProb_nonneg envP s a s' r₀) (Finset.mem_univ r)

lemma envJointProb_eq_zero_of_envStateTransitionProb_eq_zero [Fintype R]
    (envP : S → A → PMF (S × R)) (s : S) (a : A) (s' : S)
    (h0 : envStateTransitionProb envP s a s' = 0) (r : R) : envJointProb envP s a s' r = 0 :=
  le_antisymm ((envJointProb_le_envStateTransitionProb envP s a s' r).trans_eq h0)
    (envJointProb_nonneg envP s a s' r)

/-- Canonical marginal state-transition `PMF` kernel $(s, a) \mapsto \mathrm{fst}_* p(\cdot \mid
s, a)$ induced by a joint environment model. -/
def envMarginalKernel (envP : S → A → PMF (S × R)) (s : S) (a : A) : PMF S :=
  (envP s a).map Prod.fst

lemma envMarginalKernel_def (envP : S → A → PMF (S × R)) (s : S) (a : A) :
    envMarginalKernel envP s a = (envP s a).map Prod.fst := (rfl)

/-- The real transition probability of `envMarginalKernel` agrees with the reward-marginalized
sum `envStateTransitionProb`. -/
@[simp, grind =]
theorem envMarginalKernel_toReal [Fintype R] (envP : S → A → PMF (S × R)) (s : S) (a : A)
    (s' : S) : (envMarginalKernel envP s a s').toReal = envStateTransitionProb envP s a s' := by
  rw [envMarginalKernel_def, PMF.map_fst_apply_fintype, envStateTransitionProb_def]
  exact ENNReal.toReal_sum fun r _ ↦ (envP s a).apply_ne_top (s', r)

/-- On finite state and reward spaces, the marginal state transition probabilities sum to $1$:
$\sum_{s' \in \mathcal{S}} p(s' \mid s, a) = 1$. -/
@[simp]
theorem sum_envStateTransitionProb_eq_one [Fintype S] [Fintype R] (envP : S → A → PMF (S × R))
    (s : S) (a : A) : ∑ s' : S, envStateTransitionProb envP s a s' = 1 := by
  simp_rw [← envMarginalKernel_toReal]
  exact PMF.sum_toReal_eq_one (envMarginalKernel envP s a)

/-- Expected two-argument state-action reward
$r(s, a) = \mathbb{E}[R_t \mid S_{t-1} = s, A_{t-1} = a] = \sum_{r \in \mathcal{R}} r \sum_{s' \in
\mathcal{S}} p(s', r \mid s, a)$ derived from a joint environment model with reward valuation
`valR : R → ℝ`. -/
def envExpectedReward [Fintype S] [Fintype R] (envP : S → A → PMF (S × R)) (valR : R → ℝ)
    (s : S) (a : A) : ℝ :=
  ∑ r : R, valR r * ∑ s' : S, envJointProb envP s a s' r

lemma envExpectedReward_def [Fintype S] [Fintype R] (envP : S → A → PMF (S × R)) (valR : R → ℝ)
    (s : S) (a : A) :
    envExpectedReward envP valR s a = ∑ r : R, valR r * ∑ s' : S, envJointProb envP s a s' r :=
  (rfl)

lemma envExpectedReward_eq_sum_state_reward [Fintype S] [Fintype R] (envP : S → A → PMF (S × R))
    (valR : R → ℝ) (s : S) (a : A) :
    envExpectedReward envP valR s a =
      ∑ s' : S, ∑ r : R, envJointProb envP s a s' r * valR r := by
  rw [envExpectedReward_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Expected three-argument state-action-next-state reward
$r(s, a, s') = \sum_{r \in \mathcal{R}} r \frac{p(s', r \mid s, a)}{p(s' \mid s, a)}$. When
$p(s' \mid s, a) > 0$, this is the conditional expectation $\mathbb{E}[R_t \mid S_{t-1} = s,
A_{t-1} = a, S_t = s']$ (`envNextStateReward_of_pos`); when $p(s' \mid s, a) = 0$, real division
evaluates to $0$ and the product identity `envStateTransitionProb_mul_envNextStateReward` holds
unconditionally. -/
def envNextStateReward [Fintype R] (envP : S → A → PMF (S × R)) (valR : R → ℝ)
    (s : S) (a : A) (s' : S) : ℝ :=
  ∑ r : R, valR r * (envJointProb envP s a s' r / envStateTransitionProb envP s a s')

lemma envNextStateReward_def [Fintype R] (envP : S → A → PMF (S × R)) (valR : R → ℝ)
    (s : S) (a : A) (s' : S) : envNextStateReward envP valR s a s' =
      ∑ r : R, valR r * (envJointProb envP s a s' r / envStateTransitionProb envP s a s') := (rfl)

/-- When $p(s' \mid s, a) > 0$, the conditional reward weights
$\frac{p(s', r \mid s, a)}{p(s' \mid s, a)}$ sum to $1$ and `envNextStateReward` equals
$\frac{1}{p(s' \mid s, a)} \sum_{r \in \mathcal{R}} r\,p(s', r \mid s, a)$ with nonzero
denominator. -/
theorem envNextStateReward_of_pos [Fintype R] (envP : S → A → PMF (S × R)) (valR : R → ℝ)
    (s : S) (a : A) (s' : S) (hp : 0 < envStateTransitionProb envP s a s') :
    (∑ r : R, envJointProb envP s a s' r / envStateTransitionProb envP s a s' = 1) ∧
      envNextStateReward envP valR s a s' =
        (∑ r : R, valR r * envJointProb envP s a s' r) / envStateTransitionProb envP s a s' := by
  refine ⟨by rw [← Finset.sum_div, ← envStateTransitionProb_def, div_self hp.ne'], ?_⟩
  rw [envNextStateReward_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ ↦ (mul_div_assoc (valR r) _ _).symm

/-- Multiplying the conditional next-state reward $r(s, a, s')$ by the marginal state transition
probability $p(s' \mid s, a)$ recovers $\sum_{r \in \mathcal{R}} r\,p(s', r \mid s, a)$
unconditionally (even when $p(s' \mid s, a) = 0$). -/
theorem envStateTransitionProb_mul_envNextStateReward [Fintype R] (envP : S → A → PMF (S × R))
    (valR : R → ℝ) (s : S) (a : A) (s' : S) :
    envStateTransitionProb envP s a s' * envNextStateReward envP valR s a s' =
      ∑ r : R, valR r * envJointProb envP s a s' r := by
  by_cases h0 : envStateTransitionProb envP s a s' = 0
  · rw [h0, zero_mul]; symm
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [envJointProb_eq_zero_of_envStateTransitionProb_eq_zero envP s a s' h0 r, mul_zero]
  · rw [envNextStateReward_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← mul_assoc, mul_comm (envStateTransitionProb envP s a s') (valR r), mul_assoc,
      mul_div_cancel₀ _ h0]

/-- Exact consistency between the two-argument reward $r(s, a)$, the marginal state transition
probability $p(s' \mid s, a)$, and the three-argument next-state reward $r(s, a, s')$:
$\sum_{s' \in \mathcal{S}} p(s' \mid s, a)\,r(s, a, s') = r(s, a)$. -/
theorem sum_envStateTransitionProb_mul_envNextStateReward [Fintype S] [Fintype R]
    (envP : S → A → PMF (S × R)) (valR : R → ℝ) (s : S) (a : A) :
    ∑ s' : S, envStateTransitionProb envP s a s' * envNextStateReward envP valR s a s' =
      envExpectedReward envP valR s a := by
  simp_rw [envStateTransitionProb_mul_envNextStateReward, envExpectedReward_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Canonical 5-tuple `MDP` induced by a joint environment model `envP : S → A → PMF (S × R)` and
reward valuation `valR : R → ℝ`. -/
def envToMDP [Fintype R] (envP : S → A → PMF (S × R)) (valR : R → ℝ) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : MDP S A where
  P := envMarginalKernel envP
  rTrans := envNextStateReward envP valR
  γ := γ
  γ_nonneg := hγ₀
  γ_lt_one := hγ₁

/-- The expected state-action reward of `envToMDP` coincides with `envExpectedReward`. -/
@[simp, grind =]
theorem envToMDP_reward [Fintype S] [Fintype R] (envP : S → A → PMF (S × R)) (valR : R → ℝ)
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    (envToMDP envP valR γ hγ₀ hγ₁).reward s a = envExpectedReward envP valR s a := by
  simp only [MDP.reward, envToMDP, envMarginalKernel_toReal]
  exact sum_envStateTransitionProb_mul_envNextStateReward envP valR s a

/-- Joint-distribution Bellman identity for an environment model `envP : S → A → PMF (S × R)`:
$\sum_{s' \in \mathcal{S}} \sum_{r_0 \in \mathcal{R}} p(s', r_0 \mid s, a)
\left(\mathrm{valR}(r_0) + \gamma v(s')\right) = r(s, a) + \gamma \sum_{s' \in \mathcal{S}}
p(s' \mid s, a)\,v(s')$. -/
theorem sum_envJointProb_reward_add_discount [Fintype S] [Fintype R]
    (envP : S → A → PMF (S × R)) (valR : R → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) (a : A) :
    (∑ s' : S, ∑ r₀ : R, envJointProb envP s a s' r₀ * (valR r₀ + γ * v s')) =
      ProbabilityTheory.bellmanActionVal (envMarginalKernel envP) (envExpectedReward envP valR)
        γ v s a := by
  rw [ProbabilityTheory.bellmanActionVal_def]
  simp_rw [envMarginalKernel_toReal, mul_add, Finset.sum_add_distrib]
  congr 1
  · exact (envExpectedReward_eq_sum_state_reward envP valR s a).symm
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [envStateTransitionProb_def, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r₀ _ ↦ by ring

end EnvironmentModel

/-! ### Value Functions, Policy Ordering, and Optimal Policy Definitions -/

section CoreValueDefinitions

variable {S A : Type*} [Fintype S] [Fintype A]

/-- State-value function $v_\pi : \mathcal{S} \to \mathbb{R}$ of a stochastic stationary policy
$\pi$ in a finite discounted MDP with transition kernel $P$, expected state-action reward $r$, and
discount factor $\gamma \in [0, 1)$. -/
def stateValueFn (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) : S → ℝ :=
  ProbabilityTheory.randPolicyValue P r hγ₀ hγ₁ π

lemma stateValueFn_def (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) :
    stateValueFn P r hγ₀ hγ₁ π = ProbabilityTheory.randPolicyValue P r hγ₀ hγ₁ π := (rfl)

/-- For a deterministic policy $d : \mathcal{S} \to \mathcal{A}$ embedded via
`deterministicToStochastic`, `stateValueFn` agrees with `ProbabilityTheory.policyValue`. -/
@[simp, grind =]
theorem stateValueFn_deterministicToStochastic (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) :
    stateValueFn P r hγ₀ hγ₁ (deterministicToStochastic d) =
      ProbabilityTheory.policyValue P r hγ₀ hγ₁ d :=
  ProbabilityTheory.randPolicyValue_pure P r hγ₀ hγ₁ d

/-- Action-value function ($Q$-value) $q_\pi : \mathcal{S} \to \mathcal{A} \to \mathbb{R}$ of a
stochastic stationary policy $\pi$:
$q_\pi(s, a) = r(s, a) + \gamma \sum_{s' \in \mathcal{S}} p(s' \mid s, a)\,v_\pi(s')$. -/
def actionValueFn (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) (a : A) : ℝ :=
  ProbabilityTheory.bellmanActionVal P r γ (stateValueFn P r hγ₀ hγ₁ π) s a

lemma actionValueFn_def (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) (a : A) : actionValueFn P r hγ₀ hγ₁ π s a =
      ProbabilityTheory.bellmanActionVal P r γ (stateValueFn P r hγ₀ hγ₁ π) s a := (rfl)

/-- Explicit expansion of the action-value function $q_\pi(s, a)$ in terms of $v_\pi$:
$q_\pi(s, a) = r(s, a) + \gamma \sum_{s' \in \mathcal{S}} p(s' \mid s, a)\,v_\pi(s')$. -/
theorem actionValueFn_eq (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) (a : A) :
    actionValueFn P r hγ₀ hγ₁ π s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal * stateValueFn P r hγ₀ hγ₁ π s' :=
  ProbabilityTheory.bellmanActionVal_def P r γ (stateValueFn P r hγ₀ hγ₁ π) s a

/-- Partial ordering on stochastic stationary policies induced by pointwise dominance of their
state-value functions: $\pi' \le \pi \iff \forall s \in \mathcal{S},\; v_{\pi'}(s) \le v_\pi(s)$.
-/
def PolicyLe (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π' π : S → PMF A) : Prop :=
  ∀ s : S, stateValueFn P r hγ₀ hγ₁ π' s ≤ stateValueFn P r hγ₀ hγ₁ π s

lemma policyLe_def (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π' π : S → PMF A) : PolicyLe P r hγ₀ hγ₁ π' π =
      (∀ s : S, stateValueFn P r hγ₀ hγ₁ π' s ≤ stateValueFn P r hγ₀ hγ₁ π s) := (rfl)

@[simp]
lemma policyLe_iff (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π' π : S → PMF A} : PolicyLe P r hγ₀ hγ₁ π' π ↔
      ∀ s : S, stateValueFn P r hγ₀ hγ₁ π' s ≤ stateValueFn P r hγ₀ hγ₁ π s := Iff.rfl

/-- Reflexivity of the policy ordering `PolicyLe`. -/
@[refl]
lemma policyLe_refl (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) : PolicyLe P r hγ₀ hγ₁ π π := fun _ ↦ le_rfl

/-- Transitivity of the policy ordering `PolicyLe`. -/
lemma policyLe_trans (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π₁ π₂ π₃ : S → PMF A} (h₁₂ : PolicyLe P r hγ₀ hγ₁ π₁ π₂)
    (h₂₃ : PolicyLe P r hγ₀ hγ₁ π₂ π₃) : PolicyLe P r hγ₀ hγ₁ π₁ π₃ :=
  fun s ↦ (h₁₂ s).trans (h₂₃ s)

/-- Antisymmetry of `PolicyLe` on state-value functions: mutually dominating policies have
identical state-value functions. -/
lemma stateValueFn_eq_of_policyLe_of_policyLe (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₁ π₂ : S → PMF A}
    (h₁₂ : PolicyLe P r hγ₀ hγ₁ π₁ π₂) (h₂₁ : PolicyLe P r hγ₀ hγ₁ π₂ π₁) :
    stateValueFn P r hγ₀ hγ₁ π₁ = stateValueFn P r hγ₀ hγ₁ π₂ :=
  funext fun s ↦ le_antisymm (h₁₂ s) (h₂₁ s)

variable [Nonempty A]

/-- Optimal state-value function $v_* : \mathcal{S} \to \mathbb{R}$ of a finite discounted MDP. -/
def optimalStateValueFn (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    S → ℝ := ProbabilityTheory.optValue P r hγ₀ hγ₁

lemma optimalStateValueFn_def (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) : optimalStateValueFn P r hγ₀ hγ₁ = ProbabilityTheory.optValue P r hγ₀ hγ₁ :=
  (rfl)

/-- Optimal action-value function $q_* : \mathcal{S} \to \mathcal{A} \to \mathbb{R}$ defined by
$q_*(s, a) = r(s, a) + \gamma \sum_{s' \in \mathcal{S}} p(s' \mid s, a)\,v_*(s')$. -/
def optimalActionValueFn (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : A) : ℝ :=
  ProbabilityTheory.bellmanActionVal P r γ (optimalStateValueFn P r hγ₀ hγ₁) s a

lemma optimalActionValueFn_def (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (s : S) (a : A) : optimalActionValueFn P r hγ₀ hγ₁ s a =
      ProbabilityTheory.bellmanActionVal P r γ (optimalStateValueFn P r hγ₀ hγ₁) s a := (rfl)

/-- Explicit expansion of $q_*(s, a)$ in terms of $v_*$:
$q_*(s, a) = r(s, a) + \gamma \sum_{s' \in \mathcal{S}} p(s' \mid s, a)\,v_*(s')$. -/
theorem optimalActionValueFn_eq (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (s : S) (a : A) :
    optimalActionValueFn P r hγ₀ hγ₁ s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal * optimalStateValueFn P r hγ₀ hγ₁ s' :=
  ProbabilityTheory.bellmanActionVal_def P r γ (optimalStateValueFn P r hγ₀ hγ₁) s a

/-- Canonical optimal stationary policy $\pi^*$ obtained by embedding the greedy deterministic
policy with respect to $v_*$. -/
def optimalPolicy (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    S → PMF A :=
  deterministicToStochastic (ProbabilityTheory.greedyPolicy P r γ (optimalStateValueFn P r hγ₀ hγ₁))

lemma optimalPolicy_def (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optimalPolicy P r hγ₀ hγ₁ =
      deterministicToStochastic
        (ProbabilityTheory.greedyPolicy P r γ (optimalStateValueFn P r hγ₀ hγ₁)) := (rfl)

/-- The canonical optimal policy $\pi^*$ attains the optimal state-value function $v_*$. -/
@[simp, grind =]
theorem stateValueFn_optimalPolicy (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) :
    stateValueFn P r hγ₀ hγ₁ (optimalPolicy P r hγ₀ hγ₁) = optimalStateValueFn P r hγ₀ hγ₁ := by
  rw [optimalPolicy_def, stateValueFn_deterministicToStochastic, optimalStateValueFn_def]
  exact ProbabilityTheory.policyValue_eq_optValue_of_isGreedyPolicy P r hγ₀ hγ₁
    (ProbabilityTheory.isGreedyPolicy_greedyPolicy P r γ (ProbabilityTheory.optValue P r hγ₀ hγ₁))

/-- The canonical optimal policy $\pi^*$ attains the optimal action-value function $q_*$. -/
@[simp, grind =]
theorem actionValueFn_optimalPolicy (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) :
    actionValueFn P r hγ₀ hγ₁ (optimalPolicy P r hγ₀ hγ₁) = optimalActionValueFn P r hγ₀ hγ₁ := by
  ext s a; simp only [actionValueFn_def, optimalActionValueFn_def, stateValueFn_optimalPolicy]

end CoreValueDefinitions

end Papers.arxiv_2410_03706

end
end
