module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Mahsa Ghasemi, Shreyas
   Sundaram, "Optimal Sensor and Actuator Selection for Factored Markov Decision Processes:
   Complexity, Approximability and Algorithms", arXiv:2407.07310 (v3),
   https://arxiv.org/abs/2407.07310. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_07310.FactoredMDP

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Design-Time Actuator Selection (`Problem 2`)

Formalizes the design-time actuator selection problem (`fMDP-AS`, `Problem \ref{prob:momdpas}`) of
`arXiv:2407.07310v3` (`Section 2.2`, `lines 214–227`):

* `ActuatorSelectionProblem`, self-loop default predicate `IsSelfLoopDefault`, induced action space
  `ActionSpace ϒ` ($\prod_{\phi_j \in \Upsilon} \mathcal{A}_j$), default-action embedding
  `embedAction`, induced transition/reward kernels, full-observability Bellman characterizations
  `optReturn_eq_expectedOptValue` and `optReturn_eq_optValue`, subset monotonicity `optReturn_mono`,
  uniform reward range bounds `actuatorSelection_bounds_of_reward_range`, and decision predicate
  `IsActuatorSelectionYes`.

## Main declarations

* `Papers.arxiv_2407_07310.ActuatorSelectionProblem`
* `Papers.arxiv_2407_07310.IsSelfLoopDefault`
* `Papers.arxiv_2407_07310.ActuatorSelectionProblem.optReturn_eq_expectedOptValue`
* `Papers.arxiv_2407_07310.ActuatorSelectionProblem.optReturn_eq_optValue`
* `Papers.arxiv_2407_07310.ActuatorSelectionProblem.optReturn_mono`
* `Papers.arxiv_2407_07310.ActuatorSelectionProblem.IsActuatorSelectionYes`
* `Papers.arxiv_2407_07310.actuatorSelection_bounds_of_reward_range`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 2.2, lines 214–227):
  `Problem \ref{prob:momdpas}` (`fMDP-AS`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory

/-! ### Budgeted Actuator Selection (`fMDP-AS`, `Problem 2`) -/

/-- Specification of the Design-Time Actuator Selection problem (`fMDP-AS`) for a factored MDP.
Each action variable `j : Fin mdp.numActionVars` corresponds to a candidate actuator $\phi_j$
with action set `mdp.ActionVar j`, default passive action `defaultAction j` when not installed,
and installation cost `actuatorCost j ≥ 0`. -/
structure ActuatorSelectionProblem where
  /-- Underlying factored MDP $\mathcal{M}$ with full state observability. -/
  mdp : FactoredMDP
  /-- Deterministic initial state $s_0 \in \mathcal{S}$ (`Section 2.2`, `main.tex:217`). -/
  initState : mdp.StateSpace
  /-- Initial belief of `mdp` agrees with the deterministic point mass at `initState`. -/
  initialBelief_eq : mdp.initialBelief = PMF.pure initState
  /-- Default action $a_d$ available at actuator slot `j` when actuator $\phi_j$ is not selected. -/
  defaultAction : mdp.ActionSpace
  /-- Installation cost $k_j \ge 0$ of actuator $\phi_j$. -/
  actuatorCost : Fin mdp.numActionVars → ℝ
  /-- Nonnegativity of every actuator cost. -/
  actuatorCost_nonneg : ∀ j, 0 ≤ actuatorCost j
  /-- Total actuator budget $K > 0$. -/
  budget : ℝ
  /-- Positivity of actuator budget $K > 0$. -/
  budget_pos : 0 < budget

/-- Self-loop condition on the default no-actuator action $a_d$: when no actuators are installed,
taking $a_d$ leaves the state unchanged with probability 1 (`\mathcal{T}(s \mid s, a_d) = 1`). -/
@[expose] def IsSelfLoopDefault (A : ActuatorSelectionProblem) : Prop :=
  ∀ s : A.mdp.StateSpace, A.mdp.transition s A.defaultAction = PMF.pure s

@[grind =]
lemma isSelfLoopDefault_iff (A : ActuatorSelectionProblem) :
    IsSelfLoopDefault A ↔
      (∀ s : A.mdp.StateSpace, A.mdp.transition s A.defaultAction = PMF.pure s) := Iff.rfl

namespace ActuatorSelectionProblem

/-- Joint action space $\mathcal{A}_\Upsilon = \prod_{\phi_j \in \Upsilon} \mathcal{A}_j$ induced
by selecting actuator subset $\Upsilon$. -/
abbrev ActionSpace (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars)) : Type :=
  ∀ j : ϒ, A.mdp.ActionVar j.1

instance instFintypeActionSpace (A : ActuatorSelectionProblem)
    (ϒ : Finset (Fin A.mdp.numActionVars)) :
    Fintype (A.ActionSpace ϒ) :=
  inferInstanceAs (Fintype (∀ j : ϒ, A.mdp.ActionVar j.1))

instance instNonemptyActionSpace (A : ActuatorSelectionProblem)
    (ϒ : Finset (Fin A.mdp.numActionVars)) :
    Nonempty (A.ActionSpace ϒ) :=
  inferInstanceAs (Nonempty (∀ j : ϒ, A.mdp.ActionVar j.1))

/-- Embeds a selected actuator joint action $a \in \mathcal{A}_\Upsilon$ into the full action
space $\mathcal{A}$ by filling unselected slots with `defaultAction`. -/
@[expose] def embedAction (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars))
    (a : A.ActionSpace ϒ) : A.mdp.ActionSpace := by
  classical
  exact fun j ↦ if hj : j ∈ ϒ then a ⟨j, hj⟩ else A.defaultAction j

@[simp, grind =]
lemma embedAction_apply_mem (A : ActuatorSelectionProblem) {ϒ : Finset (Fin A.mdp.numActionVars)}
    (a : A.ActionSpace ϒ) {j : Fin A.mdp.numActionVars} (hj : j ∈ ϒ) :
    A.embedAction ϒ a j = a ⟨j, hj⟩ := by
  classical
  simp [embedAction, hj]

@[simp, grind =]
lemma embedAction_apply_not_mem (A : ActuatorSelectionProblem)
    {ϒ : Finset (Fin A.mdp.numActionVars)}
    (a : A.ActionSpace ϒ) {j : Fin A.mdp.numActionVars} (hj : j ∉ ϒ) :
    A.embedAction ϒ a j = A.defaultAction j := by
  classical
  simp [embedAction, hj]

/-- Transition kernel induced by actuator subset $\Upsilon$. -/
@[expose] noncomputable def transition (A : ActuatorSelectionProblem)
    (ϒ : Finset (Fin A.mdp.numActionVars)) :
    A.mdp.StateSpace → A.ActionSpace ϒ → PMF A.mdp.StateSpace :=
  fun s a ↦ A.mdp.transition s (A.embedAction ϒ a)

lemma transition_def (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars)) :
    A.transition ϒ = fun s a ↦ A.mdp.transition s (A.embedAction ϒ a) := rfl

@[grind =]
lemma transition_apply (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars))
    (s : A.mdp.StateSpace) (a : A.ActionSpace ϒ) :
    A.transition ϒ s a = A.mdp.transition s (A.embedAction ϒ a) := rfl

/-- Scalar reward function induced by actuator subset $\Upsilon$. -/
@[expose] def reward (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars)) :
    A.mdp.StateSpace → A.ActionSpace ϒ → ℝ :=
  fun s a ↦ A.mdp.reward s (A.embedAction ϒ a)

lemma reward_def (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars)) :
    A.reward ϒ = fun s a ↦ A.mdp.reward s (A.embedAction ϒ a) := rfl

@[grind =]
lemma reward_apply (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars))
    (s : A.mdp.StateSpace) (a : A.ActionSpace ϒ) :
    A.reward ϒ s a = A.mdp.reward s (A.embedAction ϒ a) := rfl

/-- Total cost $\sum_{\phi_j \in \Upsilon} k_j$ of selected actuators $\Upsilon$. -/
@[expose] def selectedCost (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars)) :
    ℝ :=
  ∑ j ∈ ϒ, A.actuatorCost j

lemma selectedCost_def (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars)) :
    A.selectedCost ϒ = ∑ j ∈ ϒ, A.actuatorCost j := rfl

@[simp]
lemma selectedCost_empty (A : ActuatorSelectionProblem) : A.selectedCost ∅ = 0 := by
  simp [selectedCost]

lemma selectedCost_nonneg (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars)) :
    0 ≤ A.selectedCost ϒ :=
  Finset.sum_nonneg fun j _ ↦ A.actuatorCost_nonneg j

/-- Budget feasibility predicate $\sum_{\phi_j \in \Upsilon} k_j \le K$ for an actuator subset. -/
@[expose] def IsFeasible (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars)) :
    Prop :=
  A.selectedCost ϒ ≤ A.budget

@[simp, grind =]
lemma isFeasible_iff (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars)) :
    A.IsFeasible ϒ ↔ A.selectedCost ϒ ≤ A.budget := Iff.rfl

/-- Infinite-horizon discounted return $V^\pi_\Upsilon$ under actuator subset $\Upsilon$ with full
state observability. -/
@[expose] noncomputable def policyReturn (A : ActuatorSelectionProblem)
    (ϒ : Finset (Fin A.mdp.numActionVars))
    (π : RandHistoryPolicy (A.ActionSpace ϒ) A.mdp.StateSpace) : ℝ :=
  Papers.arxiv_2407_07310.policyReturn A.mdp.initialBelief (A.transition ϒ) (A.reward ϒ)
    PMF.pure A.mdp.discount π

lemma policyReturn_def (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars))
    (π : RandHistoryPolicy (A.ActionSpace ϒ) A.mdp.StateSpace) :
    A.policyReturn ϒ π =
      Papers.arxiv_2407_07310.policyReturn A.mdp.initialBelief (A.transition ϒ) (A.reward ϒ)
        PMF.pure A.mdp.discount π := rfl

/-- Optimal infinite-horizon discounted return $V^*_\Upsilon$ under actuator subset $\Upsilon$. -/
@[expose] noncomputable def optReturn (A : ActuatorSelectionProblem)
    (ϒ : Finset (Fin A.mdp.numActionVars)) : ℝ :=
  optPolicyReturn A.mdp.initialBelief (A.transition ϒ) (A.reward ϒ) PMF.pure A.mdp.discount

lemma optReturn_def (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars)) :
    A.optReturn ϒ =
      optPolicyReturn A.mdp.initialBelief (A.transition ϒ) (A.reward ϒ) PMF.pure A.mdp.discount :=
  rfl

/-- Optimal budgeted objective value $\max_{\Upsilon : \mathrm{IsFeasible}(\Upsilon)} V^*_\Upsilon$.
-/
@[expose] noncomputable def optBudgetedReturn (A : ActuatorSelectionProblem) : ℝ :=
  sSup {v : ℝ | ∃ ϒ : Finset (Fin A.mdp.numActionVars), A.IsFeasible ϒ ∧ A.optReturn ϒ = v}

lemma optBudgetedReturn_def (A : ActuatorSelectionProblem) :
    A.optBudgetedReturn =
      sSup {v : ℝ | ∃ ϒ : Finset (Fin A.mdp.numActionVars), A.IsFeasible ϒ ∧ A.optReturn ϒ = v} :=
  rfl

lemma isFeasible_empty (A : ActuatorSelectionProblem) : A.IsFeasible ∅ := by
  simp [A.budget_pos.le]

lemma optReturn_le_optBudgetedReturn (A : ActuatorSelectionProblem)
    {ϒ : Finset (Fin A.mdp.numActionVars)} (hϒ : A.IsFeasible ϒ) :
    A.optReturn ϒ ≤ A.optBudgetedReturn := by
  rw [optBudgetedReturn_def]
  have hfin : {v : ℝ | ∃ Δ : Finset (Fin A.mdp.numActionVars),
      A.IsFeasible Δ ∧ A.optReturn Δ = v}.Finite :=
    (Set.finite_range A.optReturn).subset fun _ ⟨Δ, _, h⟩ ↦ ⟨Δ, h⟩
  exact le_csSup hfin.bddAbove ⟨ϒ, hϒ, rfl⟩

lemma optBudgetedReturn_le_iff (A : ActuatorSelectionProblem) (B : ℝ) :
    A.optBudgetedReturn ≤ B ↔ ∀ ϒ, A.IsFeasible ϒ → A.optReturn ϒ ≤ B := by
  constructor
  · intro h ϒ hϒ
    exact (A.optReturn_le_optBudgetedReturn hϒ).trans h
  · intro h
    rw [optBudgetedReturn_def]
    refine csSup_le ⟨A.optReturn ∅, ∅, A.isFeasible_empty, rfl⟩ ?_
    rintro _ ⟨ϒ, hϒ, rfl⟩
    exact h ϒ hϒ

theorem exists_isFeasible_optReturn_eq_optBudgetedReturn (A : ActuatorSelectionProblem) :
    ∃ ϒ : Finset (Fin A.mdp.numActionVars),
      A.IsFeasible ϒ ∧ A.optReturn ϒ = A.optBudgetedReturn := by
  classical
  let feas : Finset (Finset (Fin A.mdp.numActionVars)) :=
    Finset.univ.filter fun ϒ ↦ A.selectedCost ϒ ≤ A.budget
  have hne : feas.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.isFeasible_empty⟩⟩
  obtain ⟨ϒ₀, hϒ₀, hmax⟩ := feas.exists_max_image A.optReturn hne
  have hfeas₀ : A.IsFeasible ϒ₀ := (Finset.mem_filter.mp hϒ₀).2
  refine ⟨ϒ₀, hfeas₀, le_antisymm (A.optReturn_le_optBudgetedReturn hfeas₀) ?_⟩
  rw [A.optBudgetedReturn_le_iff]
  intro ϒ hϒ
  exact hmax ϒ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hϒ⟩)

/-- Exact full-observability Bellman characterization of `ActuatorSelectionProblem.optReturn`:
under full state observability, $V^*_\Upsilon = \sum_s b_0(s)\,V^*_\Upsilon(s)$. -/
theorem optReturn_eq_expectedOptValue (A : ActuatorSelectionProblem)
    (ϒ : Finset (Fin A.mdp.numActionVars)) :
    A.optReturn ϒ =
      ∑ s : A.mdp.StateSpace, (A.mdp.initialBelief s).toReal *
        ProbabilityTheory.optValue (A.transition ϒ) (A.reward ϒ)
          A.mdp.discount_nonneg A.mdp.discount_lt_one s := by
  rw [optReturn_def]
  refine optPolicyReturn_eq_optValue_of_decoder A.mdp.initialBelief (A.transition ϒ)
    (A.reward ϒ) PMF.pure A.mdp.discount_nonneg A.mdp.discount_lt_one id ?_
  intro s o ho
  simpa using (PMF.mem_support_pure_iff s o).mp ho

/-- Exact full-observability Bellman characterization at deterministic initial state
`A.initState`: $V^*_\Upsilon = V^*_\Upsilon(s_0)$ (`Section 2.2`, `main.tex:217`). -/
theorem optReturn_eq_optValue (A : ActuatorSelectionProblem)
    (ϒ : Finset (Fin A.mdp.numActionVars)) :
    A.optReturn ϒ =
      ProbabilityTheory.optValue (A.transition ϒ) (A.reward ϒ)
        A.mdp.discount_nonneg A.mdp.discount_lt_one A.initState := by
  rw [A.optReturn_eq_expectedOptValue ϒ, A.initialBelief_eq]
  rw [Finset.sum_eq_single A.initState]
  · simp
  · intro s _ hs; simp [PMF.pure_apply, hs]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Monotonicity of optimal actuator selection return: adding actuators (`ϒ₁ ⊆ ϒ₂`) enlarges
the available action set and therefore cannot decrease optimal return (`V*_{ϒ₁} ≤ V*_{ϒ₂}`). -/
theorem optReturn_mono (A : ActuatorSelectionProblem)
    {ϒ₁ ϒ₂ : Finset (Fin A.mdp.numActionVars)} (hsub : ϒ₁ ⊆ ϒ₂) :
    A.optReturn ϒ₁ ≤ A.optReturn ϒ₂ := by
  classical
  rw [A.optReturn_eq_expectedOptValue ϒ₁, A.optReturn_eq_expectedOptValue ϒ₂]
  obtain ⟨d₁, hd₁⟩ := exists_policyValue_eq_optValue (A.transition ϒ₁) (A.reward ϒ₁)
    A.mdp.discount_nonneg A.mdp.discount_lt_one
  let liftAct : A.ActionSpace ϒ₁ → A.ActionSpace ϒ₂ := fun a j ↦
    if hj1 : j.1 ∈ ϒ₁ then a ⟨j.1, hj1⟩ else A.defaultAction j.1
  have hembed : ∀ a : A.ActionSpace ϒ₁, A.embedAction ϒ₂ (liftAct a) = A.embedAction ϒ₁ a := by
    intro a
    ext j
    by_cases hj1 : j ∈ ϒ₁
    · have hj2 : j ∈ ϒ₂ := hsub hj1
      simp [embedAction, liftAct, hj1, hj2]
    · by_cases hj2 : j ∈ ϒ₂
      · simp [embedAction, liftAct, hj1, hj2]
      · simp [embedAction, hj1, hj2]
  let d₂ : A.mdp.StateSpace → A.ActionSpace ϒ₂ := fun s ↦ liftAct (d₁ s)
  have hpol_eq :
      policyValue (A.transition ϒ₁) (A.reward ϒ₁) A.mdp.discount_nonneg A.mdp.discount_lt_one d₁ =
        policyValue (A.transition ϒ₂) (A.reward ϒ₂)
          A.mdp.discount_nonneg A.mdp.discount_lt_one d₂ := by
    refine policyValue_unique (A.transition ϒ₂) (A.reward ϒ₂)
      A.mdp.discount_nonneg A.mdp.discount_lt_one d₂ ?_
    ext s
    have hfp := congr_fun
      (policyBellmanOp_policyValue (A.transition ϒ₁) (A.reward ϒ₁)
        A.mdp.discount_nonneg A.mdp.discount_lt_one d₁) s
    simpa [policyBellmanOp_apply, bellmanActionVal_def, transition_apply, reward_apply, d₂,
      hembed] using hfp
  have hle_d₂ :
      policyValue (A.transition ϒ₂) (A.reward ϒ₂) A.mdp.discount_nonneg A.mdp.discount_lt_one d₂ ≤
        ProbabilityTheory.optValue (A.transition ϒ₂) (A.reward ϒ₂)
          A.mdp.discount_nonneg A.mdp.discount_lt_one :=
    policyValue_le_optValue (A.transition ϒ₂) (A.reward ϒ₂)
      A.mdp.discount_nonneg A.mdp.discount_lt_one d₂
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [← congr_fun hd₁ s, congr_fun hpol_eq s]
  exact hle_d₂ s

/-- Decision version of the Factored MDP Actuator Selection problem (`Problem \ref{prob:momdpas}`):
does there exist an actuator subset $\Upsilon \subseteq \Phi$ of cost at most `budget` with
$V^*_\Upsilon \ge V$? -/
@[expose] def IsActuatorSelectionYes (A : ActuatorSelectionProblem) (V : ℝ) : Prop :=
  ∃ ϒ : Finset (Fin A.mdp.numActionVars), A.IsFeasible ϒ ∧ V ≤ A.optReturn ϒ

@[grind =]
lemma isActuatorSelectionYes_iff (A : ActuatorSelectionProblem) (V : ℝ) :
    A.IsActuatorSelectionYes V ↔
      (∃ ϒ : Finset (Fin A.mdp.numActionVars), A.IsFeasible ϒ ∧ V ≤ A.optReturn ϒ) := Iff.rfl

end ActuatorSelectionProblem

/-- If immediate rewards of an `ActuatorSelectionProblem` lie in `[0, M]`, then every actuator
subset `ϒ` has optimal discounted return in `[0, M / (1 - γ)]`. -/
lemma actuatorSelection_bounds_of_reward_range
    (A : ActuatorSelectionProblem) (ϒ : Finset (Fin A.mdp.numActionVars)) {M : ℝ}
    (h0 : ∀ s a, 0 ≤ A.mdp.reward s a) (hM : ∀ s a, A.mdp.reward s a ≤ M) :
    0 ≤ A.optReturn ϒ ∧ A.optReturn ϒ ≤ M / (1 - A.mdp.discount) := by
  rw [A.optReturn_eq_expectedOptValue ϒ]
  let P := A.transition ϒ
  let r := A.reward ϒ
  let a₀ : A.ActionSpace ϒ := Classical.arbitrary (A.ActionSpace ϒ)
  have hval_nonneg : ∀ s : A.mdp.StateSpace,
      0 ≤ ProbabilityTheory.optValue P r A.mdp.discount_nonneg A.mdp.discount_lt_one s := by
    intro s
    refine le_optValue_of_le_optBellmanOp P r A.mdp.discount_nonneg A.mdp.discount_lt_one
      (v := (0 : A.mdp.StateSpace → ℝ)) (fun s' ↦ ?_) s
    refine le_trans ?_ (bellmanActionVal_le_optBellmanOp P r A.mdp.discount 0 s' a₀)
    rw [bellmanActionVal_def]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    exact h0 s' (A.embedAction ϒ a₀)
  have hval_le : ∀ s : A.mdp.StateSpace,
      ProbabilityTheory.optValue P r A.mdp.discount_nonneg A.mdp.discount_lt_one s ≤
        M / (1 - A.mdp.discount) := by
    intro s
    refine optValue_le_of_optBellmanOp_le P r A.mdp.discount_nonneg A.mdp.discount_lt_one
      (v := fun _ : A.mdp.StateSpace ↦ M / (1 - A.mdp.discount)) ?_ s
    rw [optBellmanOp_le_iff]
    intro u a
    rw [bellmanActionVal_def]
    have hsum_le :
        (∑ u' : A.mdp.StateSpace, (P u a u').toReal * (M / (1 - A.mdp.discount))) =
          M / (1 - A.mdp.discount) := by
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hsum_le]
    have hr_le : r u a ≤ M := hM u (A.embedAction ϒ a)
    have hne : 1 - A.mdp.discount ≠ 0 := sub_ne_zero.mpr A.mdp.discount_lt_one.ne'
    calc
      r u a + A.mdp.discount * (M / (1 - A.mdp.discount))
        ≤ M + A.mdp.discount * (M / (1 - A.mdp.discount)) := add_le_add hr_le le_rfl
      _ = M / (1 - A.mdp.discount) := by field_simp; ring
  refine ⟨?_, ?_⟩
  · exact Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (hval_nonneg s)
  · calc
      (∑ s : A.mdp.StateSpace, (A.mdp.initialBelief s).toReal *
          ProbabilityTheory.optValue P r A.mdp.discount_nonneg A.mdp.discount_lt_one s)
        ≤ ∑ s : A.mdp.StateSpace, (A.mdp.initialBelief s).toReal * (M / (1 - A.mdp.discount)) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hval_le s) ENNReal.toReal_nonneg
      _ = M / (1 - A.mdp.discount) := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

end Papers.arxiv_2407_07310
