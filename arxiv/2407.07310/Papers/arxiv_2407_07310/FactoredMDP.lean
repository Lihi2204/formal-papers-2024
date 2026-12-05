module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram, "Optimal Sensor and Actuator Selection for
   Factored Markov Decision Processes: Complexity, Approximability and Algorithms", arXiv:2407.07310
   (v3), https://arxiv.org/abs/2407.07310. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Papers.arxiv_2407_07310.BellmanDecoder
public import Papers.arxiv_2407_07310.ProductDistributions

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Factored MDPs, POMDPs, and Design-Time Sensor Selection (`Section 2.1`, `Remark 1`, `Problem 1`)

Formalizes the foundational models and sensor selection problem of Jayanth Bhargav, Mahsa Ghasemi,
and Shreyas Sundaram, *Optimal Sensor and Actuator Selection for Factored Markov Decision Processes:
Complexity, Approximability and Algorithms* (`arXiv:2407.07310v3`):

1. **General Factored MDPs (`Section 2`)**: `FactoredMDP` over factored state space
   $\mathcal{S} = \prod_{i=1}^n \mathcal{S}_i$ and factored action space
   $\mathcal{A} = \prod_{j=1}^m \mathcal{A}_j$.
2. **POMDPs, Belief Rewards, Bayesian Filtering, and Remark 1**:
   `POMDP`, `POMDP.beliefReward`, `POMDP.beliefUpdate`, value-iteration convergence, and
   bidirectional equivalence between partially observable fMDPs and POMDPs
   (`SensorSelectionProblem.toPOMDP`, `POMDP.toSensorSelection`,
   `POMDP.optReturn_eq_toSensorSelection`).
3. **Budgeted Sensor Selection (`Problem \ref{prob:momdpss}`, `fMDP-SS`)**:
   `SensorSelectionProblem`, induced observation kernels `obsKernel`, feasibility `IsFeasible`,
   optimal return `optReturn`, subset monotonicity `optReturn_mono`, and decision predicate
   `IsSensorSelectionYes`, together with `POMDPSensorProblem` for general POMDP sensor selection.

## Main declarations

* `Papers.arxiv_2407_07310.FactoredMDP`
* `Papers.arxiv_2407_07310.POMDP`
* `Papers.arxiv_2407_07310.POMDP.beliefReward`
* `Papers.arxiv_2407_07310.POMDP.beliefUpdate`
* `Papers.arxiv_2407_07310.SensorSelectionProblem`
* `Papers.arxiv_2407_07310.SensorSelectionProblem.toPOMDP`
* `Papers.arxiv_2407_07310.POMDP.toSensorSelection`
* `Papers.arxiv_2407_07310.POMDP.optReturn_eq_toSensorSelection`
* `Papers.arxiv_2407_07310.SensorSelectionProblem.IsSensorSelectionYes`
* `Papers.arxiv_2407_07310.POMDPSensorProblem`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Sections 2 and 2.1):
  tuple $\mathcal{M} = (\mathcal{S}, \mathcal{A}, \mathcal{T}, \mathcal{R}, \gamma)$,
  `Remark \ref{remark:pomdp}`, and `Problem \ref{prob:momdpss}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory

private lemma pmf_map_eq_bind_fmdp {α β : Type*} (p : PMF α) (f : α → β) :
    p.map f = p.bind (fun a ↦ PMF.pure (f a)) := rfl

/-! ### Section 1: General Factored MDPs and POMDPs -/

/-- General factored Markov decision process
$\mathcal{M} = (\mathcal{S}_1 \times \cdots \times \mathcal{S}_n,
\mathcal{A}_1 \times \cdots \times \mathcal{A}_m, \mathcal{T}, \mathcal{R}, \gamma)$. -/
structure FactoredMDP where
  /-- Number of state variables `n`. -/
  numStateVars : ℕ
  /-- Local finite state space $\mathcal{S}_i$ of each state variable. -/
  StateVar : Fin numStateVars → Type
  /-- Fintype instance on each state variable. -/
  instFintypeStateVar : ∀ i, Fintype (StateVar i)
  /-- Nonemptiness instance on each state variable. -/
  instNonemptyStateVar : ∀ i, Nonempty (StateVar i)
  /-- Number of action variables `m`. -/
  numActionVars : ℕ
  /-- Local finite action space $\mathcal{A}_j$ of each action variable. -/
  ActionVar : Fin numActionVars → Type
  /-- Fintype instance on each action variable. -/
  instFintypeActionVar : ∀ j, Fintype (ActionVar j)
  /-- Nonemptiness instance on each action variable. -/
  instNonemptyActionVar : ∀ j, Nonempty (ActionVar j)
  /-- Probabilistic state transition kernel $\mathcal{T}(s' \mid s, a)$. -/
  transition : (∀ i, StateVar i) → (∀ j, ActionVar j) → PMF (∀ i, StateVar i)
  /-- Immediate scalar reward function $\mathcal{R}(s, a)$. -/
  reward : (∀ i, StateVar i) → (∀ j, ActionVar j) → ℝ
  /-- Discount factor $\gamma$. -/
  discount : ℝ
  /-- Nonnegativity of discount factor $\gamma \ge 0$. -/
  discount_nonneg : 0 ≤ discount
  /-- Strict sub-unit discount factor $\gamma < 1$. -/
  discount_lt_one : discount < 1
  /-- Initial belief distribution $b_0 \in \mathcal{B}$ over joint states. -/
  initialBelief : PMF (∀ i, StateVar i)

namespace FactoredMDP

instance instFintypeStateVarOf (M : FactoredMDP) (i : Fin M.numStateVars) :
    Fintype (M.StateVar i) :=
  M.instFintypeStateVar i

instance instNonemptyStateVarOf (M : FactoredMDP) (i : Fin M.numStateVars) :
    Nonempty (M.StateVar i) :=
  M.instNonemptyStateVar i

instance instFintypeActionVarOf (M : FactoredMDP) (j : Fin M.numActionVars) :
    Fintype (M.ActionVar j) :=
  M.instFintypeActionVar j

instance instNonemptyActionVarOf (M : FactoredMDP) (j : Fin M.numActionVars) :
    Nonempty (M.ActionVar j) :=
  M.instNonemptyActionVar j

/-- Factored joint state space $\mathcal{S} = \prod_{i=1}^n \mathcal{S}_i$. -/
abbrev StateSpace (M : FactoredMDP) : Type := ∀ i : Fin M.numStateVars, M.StateVar i

/-- Factored joint action space $\mathcal{A} = \prod_{j=1}^m \mathcal{A}_j$. -/
abbrev ActionSpace (M : FactoredMDP) : Type := ∀ j : Fin M.numActionVars, M.ActionVar j

/-- Full-observability optimal state-value function $V^*(s)$ of a factored MDP. -/
noncomputable def optValue (M : FactoredMDP) : M.StateSpace → ℝ :=
  ProbabilityTheory.optValue M.transition M.reward M.discount_nonneg M.discount_lt_one

lemma optValue_def (M : FactoredMDP) :
    M.optValue =
      ProbabilityTheory.optValue M.transition M.reward M.discount_nonneg M.discount_lt_one :=
  rfl

/-- Full-observability expected discounted return $\sum_s b_0(s) V^*(s)$. -/
noncomputable def expectedOptValue (M : FactoredMDP) : ℝ :=
  ∑ s : M.StateSpace, (M.initialBelief s).toReal * M.optValue s

lemma expectedOptValue_def (M : FactoredMDP) :
    M.expectedOptValue = ∑ s : M.StateSpace, (M.initialBelief s).toReal * M.optValue s := rfl

end FactoredMDP

/-- Partially Observable Markov Decision Process (POMDP). -/
structure POMDP where
  /-- Underlying state space $\mathcal{S}$. -/
  State : Type
  /-- Fintype instance on `State`. -/
  instFintypeState : Fintype State
  /-- Nonemptiness instance on `State`. -/
  instNonemptyState : Nonempty State
  /-- Action space $\mathcal{A}$. -/
  Action : Type
  /-- Fintype instance on `Action`. -/
  instFintypeAction : Fintype Action
  /-- Nonemptiness instance on `Action`. -/
  instNonemptyAction : Nonempty Action
  /-- Observation space $\mathcal{O}$. -/
  Obs : Type
  /-- Fintype instance on `Obs`. -/
  instFintypeObs : Fintype Obs
  /-- Nonemptiness instance on `Obs`. -/
  instNonemptyObs : Nonempty Obs
  /-- Transition probability kernel $P(s' \mid s, a)$. -/
  transition : State → Action → PMF State
  /-- Scalar reward function $r(s, a)$. -/
  reward : State → Action → ℝ
  /-- Observation likelihood kernel $Z(o \mid s)$. -/
  obsKernel : State → PMF Obs
  /-- Discount factor $\gamma$. -/
  discount : ℝ
  /-- Nonnegativity $\gamma \ge 0$. -/
  discount_nonneg : 0 ≤ discount
  /-- Strict sub-unit bound $\gamma < 1$. -/
  discount_lt_one : discount < 1
  /-- Initial belief distribution $b_0$. -/
  initialBelief : PMF State

namespace POMDP

instance instFintypeStateOf (P : POMDP) : Fintype P.State := P.instFintypeState
instance instNonemptyStateOf (P : POMDP) : Nonempty P.State := P.instNonemptyState
instance instFintypeActionOf (P : POMDP) : Fintype P.Action := P.instFintypeAction
instance instNonemptyActionOf (P : POMDP) : Nonempty P.Action := P.instNonemptyAction
instance instFintypeObsOf (P : POMDP) : Fintype P.Obs := P.instFintypeObs
instance instNonemptyObsOf (P : POMDP) : Nonempty P.Obs := P.instNonemptyObs

/-- Belief-based immediate expected reward $\rho(b, a) = \sum_{s \in \mathcal{S}} b(s)\,r(s, a)$. -/
noncomputable def beliefReward (P : POMDP) (b : PMF P.State) (a : P.Action) : ℝ :=
  ∑ s : P.State, (b s).toReal * P.reward s a

@[simp, grind =]
lemma beliefReward_def (P : POMDP) (b : PMF P.State) (a : P.Action) :
    P.beliefReward b a = ∑ s : P.State, (b s).toReal * P.reward s a := rfl

/-- Prior predictive distribution over `(s', o')` after taking action `a` from belief `b`. -/
noncomputable def predictivePairPMF (P : POMDP) (b : PMF P.State) (a : P.Action) :
    PMF (P.State × P.Obs) :=
  b.bind fun s ↦ (P.transition s a).bind fun s' ↦ (P.obsKernel s').map fun o ↦ (s', o)

/-- Unnormalized marginal probability of observing `o` after taking action `a` from belief `b`. -/
noncomputable def obsMarginal (P : POMDP) (b : PMF P.State) (a : P.Action) (o : P.Obs) : ℝ≥0∞ :=
  (P.predictivePairPMF b a).map Prod.snd o

/-- Exact Bayesian belief update $\tau(b, a, o)$ conditioned on observation `o`, defaulting to the
predicted state distribution when `obsMarginal b a o = 0`. -/
noncomputable def beliefUpdate (P : POMDP) (b : PMF P.State) (a : P.Action) (o : P.Obs) :
    PMF P.State := by
  classical
  exact if h0 : P.obsMarginal b a o = 0 then
    b.bind fun s ↦ P.transition s a
  else
    ⟨fun s' ↦ P.predictivePairPMF b a (s', o) / P.obsMarginal b a o, by
      have hne : P.obsMarginal b a o ≠ 0 := h0
      have hntop : P.obsMarginal b a o ≠ ⊤ := PMF.apply_ne_top _ o
      have hsum_eq :
          (∑ s' : P.State, P.predictivePairPMF b a (s', o)) = P.obsMarginal b a o := by
        rw [obsMarginal, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [Finset.sum_ite_eq]
        simp
      have hdiv :
          (∑ s' : P.State, P.predictivePairPMF b a (s', o) / P.obsMarginal b a o) = 1 := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, hsum_eq, ENNReal.mul_inv_cancel hne hntop]
      simpa [← hdiv] using
        hasSum_fintype (fun s' : P.State ↦ P.predictivePairPMF b a (s', o) / P.obsMarginal b a o)⟩

/-- Infinite-horizon discounted return $V^\pi(b_0)$ of a POMDP policy. -/
noncomputable def policyReturn (P : POMDP) (π : RandHistoryPolicy P.Action P.Obs) : ℝ :=
  Papers.arxiv_2407_07310.policyReturn P.initialBelief P.transition P.reward P.obsKernel
    P.discount π

lemma policyReturn_def (P : POMDP) (π : RandHistoryPolicy P.Action P.Obs) :
    P.policyReturn π =
      Papers.arxiv_2407_07310.policyReturn P.initialBelief P.transition P.reward P.obsKernel
        P.discount π :=
  rfl

/-- Optimal infinite-horizon discounted return $V^*(b_0)$ of a POMDP. -/
noncomputable def optReturn (P : POMDP) : ℝ :=
  optPolicyReturn P.initialBelief P.transition P.reward P.obsKernel P.discount

lemma optReturn_def (P : POMDP) :
    P.optReturn =
      optPolicyReturn P.initialBelief P.transition P.reward P.obsKernel P.discount := rfl

/-- Value-iteration convergence for a POMDP: $V^\pi_n(b_0) \to V^\pi(b_0)$ as $n \to \infty$. -/
theorem truncatedReturn_tendsto (P : POMDP) (π : RandHistoryPolicy P.Action P.Obs) :
    Tendsto (truncatedReturn P.initialBelief P.transition P.reward P.obsKernel P.discount π)
      atTop (𝓝 (P.policyReturn π)) :=
  truncatedReturn_tendsto_policyReturn P.initialBelief P.transition P.reward P.obsKernel
    P.discount_nonneg P.discount_lt_one π

/-- Full-observability upper bound on POMDP optimal return. -/
theorem optReturn_le_expectedOptValue (P : POMDP) :
    P.optReturn ≤ ∑ s : P.State, (P.initialBelief s).toReal *
      ProbabilityTheory.optValue P.transition P.reward P.discount_nonneg P.discount_lt_one s := by
  rw [optReturn_def, optPolicyReturn_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨π, rfl⟩
  exact policyReturn_le_optValue P.initialBelief P.transition P.reward P.obsKernel
    P.discount_nonneg P.discount_lt_one π

end POMDP

/-! ### Section 2: Budgeted Sensor Selection (`fMDP-SS`, `Problem 1`) and `Remark 1` -/

/-- Specification of the Design-Time Sensor Selection problem (`fMDP-SS`) for a factored MDP. -/
structure SensorSelectionProblem where
  /-- Underlying factored MDP $\mathcal{M}$. -/
  mdp : FactoredMDP
  /-- Number of available sensors `|\Omega|`. -/
  numSensors : ℕ
  /-- Observation alphabet $\mathcal{O}_i$ of each candidate sensor $\omega_i$. -/
  SensorObs : Fin numSensors → Type
  /-- Fintype instance on each sensor observation space. -/
  instFintypeSensorObs : ∀ k, Fintype (SensorObs k)
  /-- Nonemptiness instance on each sensor observation space. -/
  instNonemptySensorObs : ∀ k, Nonempty (SensorObs k)
  /-- State-conditioned observation distribution $Z_i(o_i \mid s)$ for sensor $\omega_i$. -/
  sensorKernel : ∀ k : Fin numSensors, mdp.StateSpace → PMF (SensorObs k)
  /-- Installation cost $c_i \ge 0$ of sensor $\omega_i$. -/
  sensorCost : Fin numSensors → ℝ
  /-- Nonnegativity of every sensor cost. -/
  sensorCost_nonneg : ∀ k, 0 ≤ sensorCost k
  /-- Total sensor selection budget $C > 0$. -/
  budget : ℝ
  /-- Positivity of sensor budget $C > 0$. -/
  budget_pos : 0 < budget

namespace SensorSelectionProblem

instance instFintypeSensorObsOf (S : SensorSelectionProblem) (k : Fin S.numSensors) :
    Fintype (S.SensorObs k) :=
  S.instFintypeSensorObs k

instance instNonemptySensorObsOf (S : SensorSelectionProblem) (k : Fin S.numSensors) :
    Nonempty (S.SensorObs k) :=
  S.instNonemptySensorObs k

/-- Joint observation space $Y_\Gamma = \prod_{\omega_i \in \Gamma} \mathcal{O}_i$ induced by
selecting sensor subset $\Gamma \subseteq \Omega$. -/
abbrev ObsSpace (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors)) : Type :=
  ∀ k : Γ, S.SensorObs k.1

/-- Joint conditional observation distribution $Z_\Gamma(\cdot \mid s) = \bigotimes_{k \in \Gamma}
Z_k(\cdot \mid s)$ induced by sensor subset $\Gamma$. -/
noncomputable def obsKernel (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors)) :
    S.mdp.StateSpace → PMF (S.ObsSpace Γ) :=
  fun s ↦ piPMF fun k : Γ ↦ S.sensorKernel k.1 s

lemma obsKernel_def (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors)) :
    S.obsKernel Γ = fun s ↦ piPMF fun k : Γ ↦ S.sensorKernel k.1 s := rfl

@[simp, grind =]
lemma obsKernel_apply (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors))
    (s : S.mdp.StateSpace) (o : S.ObsSpace Γ) :
    S.obsKernel Γ s o = ∏ k : Γ, S.sensorKernel k.1 s (o k) := by
  rw [obsKernel_def, piPMF_apply]

/-- Remark 1 (`\label{remark:pomdp}`, forward direction): any factored MDP with a selected subset of
sensors $\Gamma$ defines an equivalent POMDP on state space $\mathcal{S}$ and observation space
$\mathcal{O}_\Gamma$. -/
noncomputable def toPOMDP (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors)) : POMDP where
  State := S.mdp.StateSpace
  instFintypeState := inferInstance
  instNonemptyState := inferInstance
  Action := S.mdp.ActionSpace
  instFintypeAction := inferInstance
  instNonemptyAction := inferInstance
  Obs := S.ObsSpace Γ
  instFintypeObs := inferInstance
  instNonemptyObs := inferInstance
  transition := S.mdp.transition
  reward := S.mdp.reward
  obsKernel := S.obsKernel Γ
  discount := S.mdp.discount
  discount_nonneg := S.mdp.discount_nonneg
  discount_lt_one := S.mdp.discount_lt_one
  initialBelief := S.mdp.initialBelief

/-- Total cost $\sum_{\omega_i \in \Gamma} c_i$ of selected sensors $\Gamma$. -/
def selectedCost (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors)) : ℝ :=
  ∑ k ∈ Γ, S.sensorCost k

@[simp, grind =]
lemma selectedCost_def (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors)) :
    S.selectedCost Γ = ∑ k ∈ Γ, S.sensorCost k := rfl

lemma selectedCost_nonneg (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors)) :
    0 ≤ S.selectedCost Γ :=
  Finset.sum_nonneg fun k _ ↦ S.sensorCost_nonneg k

/-- Budget feasibility predicate $\sum_{\omega_i \in \Gamma} c_i \le C$ for a sensor subset. -/
def IsFeasible (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors)) : Prop :=
  S.selectedCost Γ ≤ S.budget

@[simp, grind =]
lemma isFeasible_iff (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors)) :
    S.IsFeasible Γ ↔ S.selectedCost Γ ≤ S.budget := Iff.rfl

/-- Infinite-horizon discounted return $V^\pi_\Gamma(b_0)$ under sensor subset $\Gamma$. -/
noncomputable def policyReturn (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors))
    (π : RandHistoryPolicy S.mdp.ActionSpace (S.ObsSpace Γ)) : ℝ :=
  Papers.arxiv_2407_07310.policyReturn S.mdp.initialBelief S.mdp.transition S.mdp.reward
    (S.obsKernel Γ) S.mdp.discount π

lemma policyReturn_def (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors))
    (π : RandHistoryPolicy S.mdp.ActionSpace (S.ObsSpace Γ)) :
    S.policyReturn Γ π =
      Papers.arxiv_2407_07310.policyReturn S.mdp.initialBelief S.mdp.transition S.mdp.reward
        (S.obsKernel Γ) S.mdp.discount π := rfl

/-- Optimal infinite-horizon discounted return $V^*_\Gamma$ over $\Pi_\Gamma$. -/
noncomputable def optReturn (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors)) : ℝ :=
  optPolicyReturn S.mdp.initialBelief S.mdp.transition S.mdp.reward
    (S.obsKernel Γ) S.mdp.discount

lemma optReturn_def (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors)) :
    S.optReturn Γ =
      optPolicyReturn S.mdp.initialBelief S.mdp.transition S.mdp.reward
        (S.obsKernel Γ) S.mdp.discount := rfl

@[simp, grind =]
lemma optReturn_eq_toPOMDP (S : SensorSelectionProblem) (Γ : Finset (Fin S.numSensors)) :
    S.optReturn Γ = (S.toPOMDP Γ).optReturn := rfl

/-- Optimal budgeted objective value $\max_{\Gamma : \mathrm{IsFeasible}(\Gamma)} V^*_\Gamma$. -/
noncomputable def optBudgetedReturn (S : SensorSelectionProblem) : ℝ :=
  sSup {v : ℝ | ∃ Γ : Finset (Fin S.numSensors), S.IsFeasible Γ ∧ S.optReturn Γ = v}

lemma optBudgetedReturn_def (S : SensorSelectionProblem) :
    S.optBudgetedReturn =
      sSup {v : ℝ | ∃ Γ : Finset (Fin S.numSensors), S.IsFeasible Γ ∧ S.optReturn Γ = v} := rfl

lemma isFeasible_empty (S : SensorSelectionProblem) : S.IsFeasible ∅ := by
  simp [S.budget_pos.le]

lemma optReturn_le_optBudgetedReturn (S : SensorSelectionProblem)
    {Γ : Finset (Fin S.numSensors)} (hΓ : S.IsFeasible Γ) :
    S.optReturn Γ ≤ S.optBudgetedReturn := by
  rw [optBudgetedReturn_def]
  have hfin : {v : ℝ | ∃ Δ : Finset (Fin S.numSensors),
      S.IsFeasible Δ ∧ S.optReturn Δ = v}.Finite :=
    (Set.finite_range S.optReturn).subset fun _ ⟨Δ, _, h⟩ ↦ ⟨Δ, h⟩
  exact le_csSup hfin.bddAbove ⟨Γ, hΓ, rfl⟩

lemma optBudgetedReturn_le_iff (S : SensorSelectionProblem) (B : ℝ) :
    S.optBudgetedReturn ≤ B ↔ ∀ Γ, S.IsFeasible Γ → S.optReturn Γ ≤ B := by
  constructor
  · intro h Γ hΓ
    exact (S.optReturn_le_optBudgetedReturn hΓ).trans h
  · intro h
    rw [optBudgetedReturn_def]
    refine csSup_le ⟨S.optReturn ∅, ∅, S.isFeasible_empty, rfl⟩ ?_
    rintro _ ⟨Γ, hΓ, rfl⟩
    exact h Γ hΓ

theorem exists_isFeasible_optReturn_eq_optBudgetedReturn (S : SensorSelectionProblem) :
    ∃ Γ : Finset (Fin S.numSensors), S.IsFeasible Γ ∧ S.optReturn Γ = S.optBudgetedReturn := by
  classical
  let feas : Finset (Finset (Fin S.numSensors)) :=
    Finset.univ.filter fun Γ ↦ S.selectedCost Γ ≤ S.budget
  have hne : feas.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.isFeasible_empty⟩⟩
  obtain ⟨Γ₀, hΓ₀, hmax⟩ := feas.exists_max_image S.optReturn hne
  have hfeas₀ : S.IsFeasible Γ₀ := (Finset.mem_filter.mp hΓ₀).2
  refine ⟨Γ₀, hfeas₀, le_antisymm (S.optReturn_le_optBudgetedReturn hfeas₀) ?_⟩
  rw [S.optBudgetedReturn_le_iff]
  intro Γ hΓ
  exact hmax Γ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΓ⟩)

/-- Marginalizing observations from `Γ₂` to a subset `Γ₁ ⊆ Γ₂` recovers `obsKernel Γ₁`. -/
lemma obsKernel_map_restrict (S : SensorSelectionProblem)
    {Γ₁ Γ₂ : Finset (Fin S.numSensors)} (hsub : Γ₁ ⊆ Γ₂) (s : S.mdp.StateSpace) :
    S.obsKernel Γ₁ s =
      (S.obsKernel Γ₂ s).map (fun o (k : Γ₁) ↦ o ⟨k.1, hsub k.2⟩) := by
  classical
  let proj : S.ObsSpace Γ₂ → S.ObsSpace Γ₁ := fun o k ↦ o ⟨k.1, hsub k.2⟩
  let q := (S.obsKernel Γ₂ s).map proj
  suffices h : q = S.obsKernel Γ₁ s from h.symm
  ext y
  rw [obsKernel_def, piPMF_apply]
  simp only [q, PMF.map_apply, tsum_fintype]
  have hsum_split :
      (∑ x : S.ObsSpace Γ₂, if y = proj x then S.obsKernel Γ₂ s x else 0) =
        ∑ x : S.ObsSpace Γ₂, ∏ k : Γ₂,
          if h : k.1 ∈ Γ₁ then
            if x k = y ⟨k.1, h⟩ then S.sensorKernel k.1 s (x k) else 0
          else S.sensorKernel k.1 s (x k) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hy : y = proj x
    · subst hy
      simp [obsKernel_def, piPMF_apply, proj]
    · simp only [hy, ↓reduceIte]
      have hex : ∃ k : Γ₁, y k ≠ proj x k := by
        by_contra hforall
        push Not at hforall
        exact hy (funext hforall)
      rcases hex with ⟨k, hk⟩
      refine (Finset.prod_eq_zero (Finset.mem_univ (⟨k.1, hsub k.2⟩ : Γ₂)) ?_).symm
      have hne : x ⟨k.1, hsub k.2⟩ ≠ y k := Ne.symm hk
      simp [k.2, hne]
  trans (∑ x : S.ObsSpace Γ₂, ∏ k : Γ₂,
      if h : k.1 ∈ Γ₁ then
        if x k = y ⟨k.1, h⟩ then S.sensorKernel k.1 s (x k) else 0
      else S.sensorKernel k.1 s (x k))
  · convert hsum_split
  rw [(Fintype.prod_sum fun (k : Γ₂) (o_k : S.SensorObs k.1) ↦
      if h : k.1 ∈ Γ₁ then
        if o_k = y ⟨k.1, h⟩ then S.sensorKernel k.1 s o_k else 0
      else S.sensorKernel k.1 s o_k).symm]
  let incl : Γ₁ ↪ Γ₂ := ⟨fun k ↦ ⟨k.1, hsub k.2⟩, fun a b hab ↦
    Subtype.ext (Subtype.mk.inj hab)⟩
  have hsub_map :
      Finset.univ.map incl ⊆ (Finset.univ : Finset Γ₂) := Finset.subset_univ _
  rw [← Finset.prod_sdiff hsub_map, Finset.prod_map]
  have hone :
      (∏ k ∈ (Finset.univ : Finset Γ₂) \ Finset.univ.map incl,
        ∑ o_k : S.SensorObs k.1,
          if h : k.1 ∈ Γ₁ then
            if o_k = y ⟨k.1, h⟩ then S.sensorKernel k.1 s o_k else 0
          else S.sensorKernel k.1 s o_k) = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hk_not : k.1 ∉ Γ₁ := fun hk1 ↦
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_map.mpr ⟨⟨k.1, hk1⟩, Finset.mem_univ _, rfl⟩)
    have hsum_one :
        (∑ o_k : S.SensorObs k.1,
          if h : k.1 ∈ Γ₁ then
            if o_k = y ⟨k.1, h⟩ then S.sensorKernel k.1 s o_k else 0
          else S.sensorKernel k.1 s o_k) =
        ∑ o_k : S.SensorObs k.1, S.sensorKernel k.1 s o_k := by
      refine Finset.sum_congr rfl fun o_k _ ↦ ?_
      simp only [hk_not, ↓reduceDIte]
    rw [hsum_one]
    exact (tsum_fintype (fun o_k ↦ S.sensorKernel k.1 s o_k)).symm.trans
      (S.sensorKernel k.1 s).tsum_coe
  rw [hone, one_mul]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk_mem : (incl k).1 ∈ Γ₁ := k.2
  have hsum_eq :
      (∑ o_k : S.SensorObs (incl k).1,
        if h : (incl k).1 ∈ Γ₁ then
          if o_k = y ⟨(incl k).1, h⟩ then S.sensorKernel (incl k).1 s o_k else 0
        else S.sensorKernel (incl k).1 s o_k) =
      ∑ o_k : S.SensorObs k.1,
        if o_k = y k then S.sensorKernel k.1 s o_k else 0 := by
    refine Finset.sum_congr rfl fun o_k _ ↦ ?_
    simp only [hk_mem, ↓reduceDIte]
    rfl
  rw [hsum_eq, Finset.sum_eq_single (y k)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hb
    exact absurd (Finset.mem_univ (y k)) hb

/-- Information monotonicity of optimal sensor selection: adding sensors (`Γ₁ ⊆ Γ₂`) can only
increase optimal return (`V*_{Γ₁} ≤ V*_{Γ₂}`). -/
theorem optReturn_mono (S : SensorSelectionProblem)
    {Γ₁ Γ₂ : Finset (Fin S.numSensors)} (hsub : Γ₁ ⊆ Γ₂) :
    S.optReturn Γ₁ ≤ S.optReturn Γ₂ :=
  optPolicyReturn_le_of_map S.mdp.initialBelief S.mdp.transition S.mdp.reward
    (S.obsKernel Γ₁) (S.obsKernel Γ₂) (fun o (k : Γ₁) ↦ o ⟨k.1, hsub k.2⟩)
    (S.obsKernel_map_restrict hsub) S.mdp.discount_nonneg S.mdp.discount_lt_one

/-- Decision version of the Factored MDP Sensor Selection problem (`Problem \ref{prob:momdpss}`):
does there exist a sensor subset $\Gamma \subseteq \Omega$ of cost at most `budget` with
$V^*_\Gamma \ge V$? -/
def IsSensorSelectionYes (S : SensorSelectionProblem) (V : ℝ) : Prop :=
  ∃ Γ : Finset (Fin S.numSensors), S.IsFeasible Γ ∧ V ≤ S.optReturn Γ

@[simp, grind =]
lemma isSensorSelectionYes_iff (S : SensorSelectionProblem) (V : ℝ) :
    S.IsSensorSelectionYes V ↔
      (∃ Γ : Finset (Fin S.numSensors), S.IsFeasible Γ ∧ V ≤ S.optReturn Γ) := Iff.rfl

end SensorSelectionProblem

namespace POMDP

/-- Remark 1 (`\label{remark:pomdp}`, converse direction): any POMDP `P` embeds as a single-state-
variable, single-action-variable, single-sensor instance of `SensorSelectionProblem` with cost `1`
and budget `1`. -/
noncomputable def toSensorSelection (P : POMDP) : SensorSelectionProblem where
  mdp :=
    { numStateVars := 1
      StateVar := fun _ ↦ P.State
      instFintypeStateVar := fun _ ↦ inferInstance
      instNonemptyStateVar := fun _ ↦ inferInstance
      numActionVars := 1
      ActionVar := fun _ ↦ P.Action
      instFintypeActionVar := fun _ ↦ inferInstance
      instNonemptyActionVar := fun _ ↦ inferInstance
      transition := fun s a ↦ (P.transition (s ⟨0, Nat.zero_lt_one⟩)
        (a ⟨0, Nat.zero_lt_one⟩)).map fun s' _ ↦ s'
      reward := fun s a ↦ P.reward (s ⟨0, Nat.zero_lt_one⟩) (a ⟨0, Nat.zero_lt_one⟩)
      discount := P.discount
      discount_nonneg := P.discount_nonneg
      discount_lt_one := P.discount_lt_one
      initialBelief := P.initialBelief.map fun s _ ↦ s }
  numSensors := 1
  SensorObs := fun _ ↦ P.Obs
  instFintypeSensorObs := fun _ ↦ inferInstance
  instNonemptySensorObs := fun _ ↦ inferInstance
  sensorKernel := fun _ s ↦ P.obsKernel (s ⟨0, Nat.zero_lt_one⟩)
  sensorCost := fun _ ↦ 1
  sensorCost_nonneg := fun _ ↦ zero_le_one
  budget := 1
  budget_pos := zero_lt_one

/-- Exact return preservation under the converse POMDP-to-fMDP-SS embedding of
`Remark \ref{remark:pomdp}`: `P.optReturn = P.toSensorSelection.optReturn {0}`. -/
theorem optReturn_eq_toSensorSelection (P : POMDP) :
    P.optReturn = P.toSensorSelection.optReturn {⟨0, Nat.zero_lt_one⟩} := by
  classical
  let z₀ : Fin P.toSensorSelection.numSensors := ⟨0, Nat.zero_lt_one⟩
  let eS : P.State ≃ P.toSensorSelection.mdp.StateSpace :=
    { toFun := fun s _ ↦ s
      invFun := fun s ↦ s ⟨0, Nat.zero_lt_one⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun s ↦ funext fun i ↦ by
        rcases i with ⟨i, hi⟩
        obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        rfl }
  let eA : P.Action ≃ P.toSensorSelection.mdp.ActionSpace :=
    { toFun := fun a _ ↦ a
      invFun := fun a ↦ a ⟨0, Nat.zero_lt_one⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun a ↦ funext fun j ↦ by
        rcases j with ⟨j, hj⟩
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        rfl }
  let eO : P.Obs ≃ P.toSensorSelection.ObsSpace {z₀} :=
    { toFun := fun o _ ↦ o
      invFun := fun o ↦ o ⟨z₀, Finset.mem_singleton_self z₀⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun o ↦ funext fun k ↦ by
        rcases k with ⟨k, hk⟩
        obtain rfl : k = z₀ := Finset.mem_singleton.mp hk
        rfl }
  rw [POMDP.optReturn_def, SensorSelectionProblem.optReturn_def]
  refine (optPolicyReturn_congr_equiv eS eA eO P.initialBelief P.transition P.reward P.obsKernel
    P.toSensorSelection.mdp.transition P.toSensorSelection.mdp.reward
    (P.toSensorSelection.obsKernel ({z₀} : Finset (Fin P.toSensorSelection.numSensors)))
    ?_ ?_ ?_ P.discount).symm
  · intro s a
    rfl
  · intro s a
    rfl
  · intro s
    ext o
    rw [SensorSelectionProblem.obsKernel_apply, Fintype.prod_subsingleton _
      ⟨z₀, Finset.mem_singleton_self z₀⟩, PMF.map_apply, tsum_eq_single (eO.symm o)]
    · rw [eO.apply_symm_apply]
      simp only [↓reduceIte]
      rfl
    · intro s' hs'
      have hne : o ≠ eO s' := fun h ↦ hs' (by rw [h]; exact eO.left_inv s')
      simp only [hne, ↓reduceIte]

end POMDP

/-- General POMDP Sensor Selection problem (`Corollary 1`): given an underlying state space,
action space, transition kernel, reward function, initial belief, and `numSensors` candidate
observation channels with costs and budget, select a subset of sensors maximizing infinite-horizon
discounted return. -/
structure POMDPSensorProblem where
  /-- Underlying state space $\mathcal{S}$. -/
  State : Type
  /-- Fintype instance on `State`. -/
  instFintypeState : Fintype State
  /-- Nonemptiness instance on `State`. -/
  instNonemptyState : Nonempty State
  /-- Action space $\mathcal{A}$. -/
  Action : Type
  /-- Fintype instance on `Action`. -/
  instFintypeAction : Fintype Action
  /-- Nonemptiness instance on `Action`. -/
  instNonemptyAction : Nonempty Action
  /-- Transition kernel $P(s' \mid s, a)$. -/
  transition : State → Action → PMF State
  /-- Immediate reward function $r(s, a)$. -/
  reward : State → Action → ℝ
  /-- Discount factor $\gamma \in [0, 1)$. -/
  discount : ℝ
  /-- Nonnegativity $\gamma \ge 0$. -/
  discount_nonneg : 0 ≤ discount
  /-- Sub-unit bound $\gamma < 1$. -/
  discount_lt_one : discount < 1
  /-- Initial belief $b_0$. -/
  initialBelief : PMF State
  /-- Number of candidate sensors. -/
  numSensors : ℕ
  /-- Observation space $\mathcal{O}_k$ of sensor $k$. -/
  SensorObs : Fin numSensors → Type
  /-- Fintype instance on each sensor observation space. -/
  instFintypeSensorObs : ∀ k, Fintype (SensorObs k)
  /-- Nonemptiness instance on each sensor observation space. -/
  instNonemptySensorObs : ∀ k, Nonempty (SensorObs k)
  /-- State-conditioned observation kernel $Z_k(\cdot \mid s)$. -/
  sensorKernel : ∀ k : Fin numSensors, State → PMF (SensorObs k)
  /-- Selection cost $c_k \ge 0$ of sensor $k$. -/
  sensorCost : Fin numSensors → ℝ
  /-- Nonnegativity of sensor costs. -/
  sensorCost_nonneg : ∀ k, 0 ≤ sensorCost k
  /-- Budget $C > 0$. -/
  budget : ℝ
  /-- Positivity of budget. -/
  budget_pos : 0 < budget

namespace POMDPSensorProblem

instance instFintypeStateOf (P : POMDPSensorProblem) : Fintype P.State := P.instFintypeState
instance instNonemptyStateOf (P : POMDPSensorProblem) : Nonempty P.State := P.instNonemptyState
instance instFintypeActionOf (P : POMDPSensorProblem) : Fintype P.Action := P.instFintypeAction
instance instNonemptyActionOf (P : POMDPSensorProblem) : Nonempty P.Action := P.instNonemptyAction
instance instFintypeSensorObsOf (P : POMDPSensorProblem) (k : Fin P.numSensors) :
    Fintype (P.SensorObs k) :=
  P.instFintypeSensorObs k
instance instNonemptySensorObsOf (P : POMDPSensorProblem) (k : Fin P.numSensors) :
    Nonempty (P.SensorObs k) :=
  P.instNonemptySensorObs k

/-- Joint observation space for sensor subset `Γ`. -/
abbrev ObsSpace (P : POMDPSensorProblem) (Γ : Finset (Fin P.numSensors)) : Type :=
  ∀ k : Γ, P.SensorObs k.1

/-- Joint observation kernel for sensor subset `Γ`. -/
noncomputable def obsKernel (P : POMDPSensorProblem) (Γ : Finset (Fin P.numSensors)) :
    P.State → PMF (P.ObsSpace Γ) :=
  fun s ↦ piPMF fun k : Γ ↦ P.sensorKernel k.1 s

/-- Induced `POMDP` for a selected sensor subset `Γ`. -/
noncomputable def toPOMDP (P : POMDPSensorProblem) (Γ : Finset (Fin P.numSensors)) : POMDP where
  State := P.State; instFintypeState := inferInstance; instNonemptyState := inferInstance
  Action := P.Action; instFintypeAction := inferInstance; instNonemptyAction := inferInstance
  Obs := P.ObsSpace Γ; instFintypeObs := inferInstance; instNonemptyObs := inferInstance
  transition := P.transition; reward := P.reward; obsKernel := P.obsKernel Γ
  discount := P.discount; discount_nonneg := P.discount_nonneg; discount_lt_one := P.discount_lt_one
  initialBelief := P.initialBelief

/-- Total cost of selected sensors `Γ`. -/
def selectedCost (P : POMDPSensorProblem) (Γ : Finset (Fin P.numSensors)) : ℝ :=
  ∑ k ∈ Γ, P.sensorCost k

@[simp, grind =]
lemma selectedCost_def (P : POMDPSensorProblem) (Γ : Finset (Fin P.numSensors)) :
    P.selectedCost Γ = ∑ k ∈ Γ, P.sensorCost k := rfl

/-- Budget feasibility predicate for `POMDPSensorProblem`. -/
def IsFeasible (P : POMDPSensorProblem) (Γ : Finset (Fin P.numSensors)) : Prop :=
  P.selectedCost Γ ≤ P.budget

@[simp, grind =]
lemma isFeasible_iff (P : POMDPSensorProblem) (Γ : Finset (Fin P.numSensors)) :
    P.IsFeasible Γ ↔ P.selectedCost Γ ≤ P.budget := Iff.rfl

lemma isFeasible_empty (P : POMDPSensorProblem) : P.IsFeasible ∅ := by
  simp [P.budget_pos.le]

/-- Optimal return `(P.toPOMDP Γ).optReturn` under sensor subset `Γ`. -/
noncomputable def optReturn (P : POMDPSensorProblem) (Γ : Finset (Fin P.numSensors)) : ℝ :=
  (P.toPOMDP Γ).optReturn

lemma optReturn_def (P : POMDPSensorProblem) (Γ : Finset (Fin P.numSensors)) :
    P.optReturn Γ = (P.toPOMDP Γ).optReturn := rfl

/-- Optimal budgeted objective value over feasible sensor subsets. -/
noncomputable def optBudgetedReturn (P : POMDPSensorProblem) : ℝ :=
  sSup {v : ℝ | ∃ Γ : Finset (Fin P.numSensors), P.IsFeasible Γ ∧ P.optReturn Γ = v}

lemma optBudgetedReturn_def (P : POMDPSensorProblem) :
    P.optBudgetedReturn =
      sSup {v : ℝ | ∃ Γ : Finset (Fin P.numSensors), P.IsFeasible Γ ∧ P.optReturn Γ = v} := rfl

lemma optReturn_le_optBudgetedReturn (P : POMDPSensorProblem)
    {Γ : Finset (Fin P.numSensors)} (hΓ : P.IsFeasible Γ) :
    P.optReturn Γ ≤ P.optBudgetedReturn := by
  rw [optBudgetedReturn_def]
  have hfin : {v : ℝ | ∃ Δ : Finset (Fin P.numSensors),
      P.IsFeasible Δ ∧ P.optReturn Δ = v}.Finite :=
    (Set.finite_range P.optReturn).subset fun _ ⟨Δ, _, h⟩ ↦ ⟨Δ, h⟩
  exact le_csSup hfin.bddAbove ⟨Γ, hΓ, rfl⟩

lemma optBudgetedReturn_le_iff (P : POMDPSensorProblem) (B : ℝ) :
    P.optBudgetedReturn ≤ B ↔ ∀ Γ, P.IsFeasible Γ → P.optReturn Γ ≤ B := by
  constructor
  · intro h Γ hΓ
    exact (P.optReturn_le_optBudgetedReturn hΓ).trans h
  · intro h
    rw [optBudgetedReturn_def]
    refine csSup_le ⟨P.optReturn ∅, ∅, P.isFeasible_empty, rfl⟩ ?_
    rintro _ ⟨Γ, hΓ, rfl⟩
    exact h Γ hΓ

theorem exists_isFeasible_optReturn_eq_optBudgetedReturn (P : POMDPSensorProblem) :
    ∃ Γ : Finset (Fin P.numSensors), P.IsFeasible Γ ∧ P.optReturn Γ = P.optBudgetedReturn := by
  classical
  let feas : Finset (Finset (Fin P.numSensors)) :=
    Finset.univ.filter fun Γ ↦ P.selectedCost Γ ≤ P.budget
  have hne : feas.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.isFeasible_empty⟩⟩
  obtain ⟨Γ₀, hΓ₀, hmax⟩ := feas.exists_max_image P.optReturn hne
  have hfeas₀ : P.IsFeasible Γ₀ := (Finset.mem_filter.mp hΓ₀).2
  refine ⟨Γ₀, hfeas₀, le_antisymm (P.optReturn_le_optBudgetedReturn hfeas₀) ?_⟩
  rw [P.optBudgetedReturn_le_iff]
  intro Γ hΓ
  exact hmax Γ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΓ⟩)

/-- Decision predicate for POMDP sensor selection. -/
def IsPOMDPSensorYes (P : POMDPSensorProblem) (V : ℝ) : Prop :=
  ∃ Γ : Finset (Fin P.numSensors), P.IsFeasible Γ ∧ V ≤ P.optReturn Γ

@[simp, grind =]
lemma isPOMDPSensorYes_iff (P : POMDPSensorProblem) (V : ℝ) :
    P.IsPOMDPSensorYes V ↔
      (∃ Γ : Finset (Fin P.numSensors), P.IsFeasible Γ ∧ V ≤ P.optReturn Γ) := Iff.rfl

end POMDPSensorProblem

/-- Views any `SensorSelectionProblem` directly as a `POMDPSensorProblem` with identical
feasibility and `optReturn`. -/
def SensorSelectionProblem.toPOMDPSensorProblem (S : SensorSelectionProblem) :
    POMDPSensorProblem where
  State := S.mdp.StateSpace
  instFintypeState := inferInstance; instNonemptyState := inferInstance
  Action := S.mdp.ActionSpace
  instFintypeAction := inferInstance; instNonemptyAction := inferInstance
  transition := S.mdp.transition; reward := S.mdp.reward
  discount := S.mdp.discount
  discount_nonneg := S.mdp.discount_nonneg; discount_lt_one := S.mdp.discount_lt_one
  initialBelief := S.mdp.initialBelief; numSensors := S.numSensors
  SensorObs := S.SensorObs
  instFintypeSensorObs := S.instFintypeSensorObs
  instNonemptySensorObs := S.instNonemptySensorObs
  sensorKernel := S.sensorKernel; sensorCost := S.sensorCost
  sensorCost_nonneg := S.sensorCost_nonneg
  budget := S.budget; budget_pos := S.budget_pos

@[simp, grind =]
lemma SensorSelectionProblem.optReturn_toPOMDPSensorProblem (S : SensorSelectionProblem)
    (Γ : Finset (Fin S.numSensors)) :
    S.toPOMDPSensorProblem.optReturn Γ = S.optReturn Γ := rfl

@[simp, grind =]
lemma SensorSelectionProblem.isFeasible_toPOMDPSensorProblem_iff (S : SensorSelectionProblem)
    (Γ : Finset (Fin S.numSensors)) :
    S.toPOMDPSensorProblem.IsFeasible Γ ↔ S.IsFeasible Γ := Iff.rfl

@[simp, grind =]
lemma SensorSelectionProblem.optBudgetedReturn_toPOMDPSensorProblem (S : SensorSelectionProblem) :
    S.toPOMDPSensorProblem.optBudgetedReturn = S.optBudgetedReturn := rfl

end Papers.arxiv_2407_07310
