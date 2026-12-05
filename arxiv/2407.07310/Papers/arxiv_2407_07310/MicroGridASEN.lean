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

public import Papers.arxiv_2407_07310.ActuatorSelection

import Mathlib.Tactic.FinCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Actuator Selection in Electric Networks (ASEN, `Section 4.1`)

Formalizes the Actuator Selection in Electric Networks (ASEN) independent-cascade micro-grid model
from `Section 4.1` of `arXiv:2407.07310v3`:

* `MicroGridNodeStatus`, `MicroGridActuatorAction`: binary operational node status (`healthy` /
  `faulty`) and islanding-switch actions (`na` / `island`).
* `faultSpreadProb` and `microGridTransition`: independent-cascade fault percolation kernel where
  un-islanded faulty neighbors infect healthy nodes with probability $p_{ji}$, while faulty nodes
  remain absorbing.
* `asenFactoredMDP` and `asenActuatorProblem`: canonical `FactoredMDP` and
  `ActuatorSelectionProblem` formulation maximizing the expected discounted number of healthy nodes.
* `asenActuatorProblem_bounds`: general `[0, n / (1 - γ)]` return bounds for arbitrary `n`-node
  networks.
* `asenActuatorProblem_twoNode_witness`: concrete 2-node witness proving feasibility, strict
  improvement, and exact optimal return when installing an islanding switch at an initially faulty
  node.

## Main declarations

* `Papers.arxiv_2407_07310.MicroGridNodeStatus`
* `Papers.arxiv_2407_07310.MicroGridActuatorAction`
* `Papers.arxiv_2407_07310.faultSpreadProb`
* `Papers.arxiv_2407_07310.microGridTransition`
* `Papers.arxiv_2407_07310.asenFactoredMDP`
* `Papers.arxiv_2407_07310.asenActuatorProblem`
* `Papers.arxiv_2407_07310.asenActuatorProblem_bounds`
* `Papers.arxiv_2407_07310.asenActuatorProblem_twoNode_witness`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 4.1):
  Actuator Selection in Electric Networks (ASEN) independent-cascade active-islanding model.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory

/-- Operational status of each node (micro-grid) in the Actuator Selection in Electric Networks
(ASEN) problem (`Section 4.1`): `healthy` or `faulty`. -/
inductive MicroGridNodeStatus
  | healthy
  | faulty
  deriving DecidableEq, Repr, Inhabited

instance : Fintype MicroGridNodeStatus :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .healthy else .faulty
      invFun := fun s ↦ match s with | .healthy => true | .faulty => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

/-- Actuator action at each micro-grid node (`Section 4.1`): `na` (do nothing / default) or
`island` (disconnect node from the network). -/
inductive MicroGridActuatorAction
  | na
  | island
  deriving DecidableEq, Repr, Inhabited

instance : Fintype MicroGridActuatorAction :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .na else .island
      invFun := fun a ↦ match a with | .na => true | .island => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun a ↦ by cases a <;> rfl }

/-- Two-point Bernoulli distribution over `MicroGridNodeStatus`: `healthy` with probability
`1 - p` and `faulty` with probability `p` for `p ∈ [0, 1]`. -/
@[expose] noncomputable def bernoulliNodeStatus (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    PMF MicroGridNodeStatus :=
  ⟨fun s ↦ match s with
    | .healthy => ENNReal.ofReal (1 - p)
    | .faulty => ENNReal.ofReal p, by
    have hsum : (∑ s : MicroGridNodeStatus,
        match s with
        | .healthy => ENNReal.ofReal (1 - p)
        | .faulty => ENNReal.ofReal p) = 1 := by
      have huniv : (Finset.univ : Finset MicroGridNodeStatus) =
          {.healthy, .faulty} := by
        ext s
        cases s <;> simp
      rw [huniv, Finset.sum_pair (by decide)]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp₁) hp₀]
      simp
    exact hsum ▸ hasSum_fintype (fun s : MicroGridNodeStatus ↦
      match s with
      | .healthy => ENNReal.ofReal (1 - p)
      | .faulty => ENNReal.ofReal p)⟩

lemma bernoulliNodeStatus_apply_healthy {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    bernoulliNodeStatus p hp₀ hp₁ .healthy = ENNReal.ofReal (1 - p) := rfl

lemma bernoulliNodeStatus_apply_faulty {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    bernoulliNodeStatus p hp₀ hp₁ .faulty = ENNReal.ofReal p := rfl

lemma bernoulliNodeStatus_zero_faulty (hp₀ : 0 ≤ (0 : ℝ)) (hp₁ : (0 : ℝ) ≤ 1) :
    bernoulliNodeStatus 0 hp₀ hp₁ .faulty = 0 := by
  simp [bernoulliNodeStatus_apply_faulty]

lemma bernoulliNodeStatus_one_healthy (hp₀ : 0 ≤ (1 : ℝ)) (hp₁ : (1 : ℝ) ≤ 1) :
    bernoulliNodeStatus 1 hp₀ hp₁ .healthy = 0 := by
  simp [bernoulliNodeStatus_apply_healthy]

/-- Independent-cascade probability that node `i` transitions from `healthy` to `faulty` given
current joint state `s` and joint islanding action `a` (`Section 4.1`). -/
@[expose] noncomputable def faultSpreadProb {n : ℕ} (prob : Fin n → Fin n → ℝ)
    (s : Fin n → MicroGridNodeStatus) (a : Fin n → MicroGridActuatorAction) (i : Fin n) : ℝ :=
  1 - ∏ j : Fin n,
    if j ≠ i ∧ s j = .faulty ∧ a i ≠ .island ∧ a j ≠ .island then 1 - prob j i else 1

lemma faultSpreadProb_nonneg {n : ℕ} (prob : Fin n → Fin n → ℝ)
    (hp₀ : ∀ i j, 0 ≤ prob i j) (hp₁ : ∀ i j, prob i j ≤ 1)
    (s : Fin n → MicroGridNodeStatus) (a : Fin n → MicroGridActuatorAction) (i : Fin n) :
    0 ≤ faultSpreadProb prob s a i := by
  rw [faultSpreadProb, sub_nonneg]
  refine Finset.prod_le_one₀ ?_ ?_
  · intro j _
    split_ifs
    · exact sub_nonneg.mpr (hp₁ j i)
    · exact zero_le_one
  · intro j _
    split_ifs
    · exact sub_le_self 1 (hp₀ j i)
    · exact le_rfl

lemma faultSpreadProb_le_one {n : ℕ} (prob : Fin n → Fin n → ℝ)
    (hp₁ : ∀ i j, prob i j ≤ 1)
    (s : Fin n → MicroGridNodeStatus) (a : Fin n → MicroGridActuatorAction) (i : Fin n) :
    faultSpreadProb prob s a i ≤ 1 := by
  rw [faultSpreadProb, sub_le_self_iff]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs
  · exact sub_nonneg.mpr (hp₁ j i)
  · exact zero_le_one

/-- Factored independent-cascade transition kernel for the ASEN distributed micro-grid network
(`Section 4.1`): a `faulty` node remains `faulty`, while a `healthy` node `i` becomes `faulty`
with independent-cascade probability `faultSpreadProb prob s a i`. -/
@[expose] noncomputable def microGridTransition {n : ℕ} (prob : Fin n → Fin n → ℝ)
    (hp₀ : ∀ i j, 0 ≤ prob i j) (hp₁ : ∀ i j, prob i j ≤ 1)
    (s : Fin n → MicroGridNodeStatus) (a : Fin n → MicroGridActuatorAction) :
    PMF (Fin n → MicroGridNodeStatus) :=
  piPMF fun i ↦
    match s i with
    | .faulty => PMF.pure .faulty
    | .healthy =>
      bernoulliNodeStatus (faultSpreadProb prob s a i)
        (faultSpreadProb_nonneg prob hp₀ hp₁ s a i)
        (faultSpreadProb_le_one prob hp₁ s a i)

/-- Underlying `FactoredMDP` of the ASEN independent-cascade active-islanding network. -/
@[expose] noncomputable def asenFactoredMDP (n : ℕ) (prob : Fin n → Fin n → ℝ)
    (hp₀ : ∀ i j, 0 ≤ prob i j) (hp₁ : ∀ i j, prob i j ≤ 1)
    (initialFaulty : Finset (Fin n)) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : FactoredMDP where
  numStateVars := n
  StateVar := fun _ ↦ MicroGridNodeStatus
  instFintypeStateVar := fun _ ↦ inferInstance
  instNonemptyStateVar := fun _ ↦ inferInstance
  numActionVars := n
  ActionVar := fun _ ↦ MicroGridActuatorAction
  instFintypeActionVar := fun _ ↦ inferInstance
  instNonemptyActionVar := fun _ ↦ inferInstance
  transition := microGridTransition prob hp₀ hp₁
  reward := fun s _ ↦ ∑ i : Fin n, if s i = .healthy then (1 : ℝ) else 0
  discount := γ
  discount_nonneg := hγ₀
  discount_lt_one := hγ₁
  initialBelief := PMF.pure fun i ↦ if i ∈ initialFaulty then .faulty else .healthy

/-- Canonical `ActuatorSelectionProblem` formulation of the Actuator Selection in Electric Networks
(ASEN) problem (`Section 4.1`) on an `n`-node network with pairwise fault-spread probabilities
`prob : Fin n → Fin n → ℝ` (`prob = 0.3` in Section 4.1), uniform islanding-switch costs `1`,
budget `budget > 0`, and discount factor `γ ∈ [0, 1)` (`γ = 0.95` in Section 4.1). -/
@[expose] noncomputable def asenActuatorProblem (n : ℕ) (prob : Fin n → Fin n → ℝ)
    (hp₀ : ∀ i j, 0 ≤ prob i j) (hp₁ : ∀ i j, prob i j ≤ 1)
    (initialFaulty : Finset (Fin n)) (γ budget : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbudget : 0 < budget) : ActuatorSelectionProblem where
  mdp := asenFactoredMDP n prob hp₀ hp₁ initialFaulty γ hγ₀ hγ₁
  initState := fun (i : Fin n) ↦ if i ∈ initialFaulty then .faulty else .healthy
  initialBelief_eq := rfl
  defaultAction := fun _ ↦ .na
  actuatorCost := fun _ ↦ 1
  actuatorCost_nonneg := fun _ ↦ zero_le_one
  budget := budget
  budget_pos := hbudget

private lemma asenActuatorProblem_reward_apply (n : ℕ) (prob : Fin n → Fin n → ℝ)
    (hp₀ : ∀ i j, 0 ≤ prob i j) (hp₁ : ∀ i j, prob i j ≤ 1)
    (initialFaulty : Finset (Fin n)) (γ budget : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbudget : 0 < budget)
    (s : Fin n → MicroGridNodeStatus) (a : Fin n → MicroGridActuatorAction) :
    (asenActuatorProblem n prob hp₀ hp₁ initialFaulty γ budget hγ₀ hγ₁ hbudget).mdp.reward s a =
      ∑ i : Fin n, if s i = .healthy then (1 : ℝ) else 0 := rfl

private lemma asenActuatorProblem_isFeasible_singleton0
    (prob : Fin 2 → Fin 2 → ℝ) (hp₀ : ∀ i j, 0 ≤ prob i j) (hp₁ : ∀ i j, prob i j ≤ 1)
    (initialFaulty : Finset (Fin 2)) (γ budget : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hbudget : (1 : ℝ) ≤ budget) :
    let inst := asenActuatorProblem 2 prob hp₀ hp₁ initialFaulty γ budget hγ₀ hγ₁
      (zero_lt_one.trans_le hbudget)
    inst.IsFeasible ({(0 : Fin 2)} : Finset (Fin 2)) := by
  intro inst
  have hsum : (∑ j ∈ ({(0 : Fin 2)} : Finset (Fin inst.mdp.numActionVars)),
      inst.actuatorCost j) = 1 := by
    change (∑ j ∈ ({(0 : Fin 2)} : Finset (Fin 2)), (1 : ℝ)) = 1
    simp
  change inst.selectedCost ({(0 : Fin 2)} : Finset (Fin inst.mdp.numActionVars)) ≤ inst.budget
  rw [ActuatorSelectionProblem.selectedCost_def, hsum]
  exact hbudget

private noncomputable def asenEmbedAction {n : ℕ} (ϒ : Finset (Fin n))
    (a : ∀ _ : ϒ, MicroGridActuatorAction) : Fin n → MicroGridActuatorAction :=
  fun j ↦ if hj : j ∈ ϒ then a ⟨j, hj⟩ else .na

private noncomputable def asenConTransition {n : ℕ} (prob : Fin n → Fin n → ℝ)
    (hp₀ : ∀ i j, 0 ≤ prob i j) (hp₁ : ∀ i j, prob i j ≤ 1) (ϒ : Finset (Fin n))
    (s : Fin n → MicroGridNodeStatus) (a : ∀ _ : ϒ, MicroGridActuatorAction) :
    PMF (Fin n → MicroGridNodeStatus) :=
  microGridTransition prob hp₀ hp₁ s (asenEmbedAction ϒ a)

private def asenConReward {n : ℕ} (_ϒ : Finset (Fin n))
    (s : Fin n → MicroGridNodeStatus) (_a : ∀ _ : _ϒ, MicroGridActuatorAction) : ℝ :=
  ∑ i : Fin n, if s i = .healthy then (1 : ℝ) else 0

private lemma asenActuatorProblem_optReturn_eq (n : ℕ) (prob : Fin n → Fin n → ℝ)
    (hp₀ : ∀ i j, 0 ≤ prob i j) (hp₁ : ∀ i j, prob i j ≤ 1)
    (initialFaulty : Finset (Fin n)) (γ budget : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbudget : 0 < budget)
    (ϒ : Finset (Fin n)) :
    (asenActuatorProblem n prob hp₀ hp₁ initialFaulty γ budget hγ₀ hγ₁ hbudget).optReturn ϒ =
      ProbabilityTheory.optValue (asenConTransition prob hp₀ hp₁ ϒ) (asenConReward ϒ)
        hγ₀ hγ₁ (fun i ↦ if i ∈ initialFaulty then .faulty else .healthy) := by
  let A := asenActuatorProblem n prob hp₀ hp₁ initialFaulty γ budget hγ₀ hγ₁ hbudget
  refine (ActuatorSelectionProblem.optReturn_eq_expectedOptValue A ϒ).trans ?_
  let : Fintype (A.ActionSpace ϒ) := ActuatorSelectionProblem.instFintypeActionSpace A ϒ
  have hval :
      ProbabilityTheory.optValue (A.transition ϒ) (A.reward ϒ)
        A.mdp.discount_nonneg A.mdp.discount_lt_one =
      ProbabilityTheory.optValue (asenConTransition prob hp₀ hp₁ ϒ) (asenConReward ϒ)
        hγ₀ hγ₁ := by
    refine optValue_unique (A.transition ϒ) (A.reward ϒ)
      A.mdp.discount_nonneg A.mdp.discount_lt_one ?_
    ext (s : Fin n → MicroGridNodeStatus)
    have hfp := congrFun
      (optBellmanOp_optValue (asenConTransition prob hp₀ hp₁ ϒ) (asenConReward ϒ) hγ₀ hγ₁) s
    rw [optBellmanOp_apply] at hfp
    refine (optBellmanOp_apply (A.transition ϒ) (A.reward ϒ) A.mdp.discount
      (ProbabilityTheory.optValue (asenConTransition prob hp₀ hp₁ ϒ) (asenConReward ϒ)
        hγ₀ hγ₁) s).trans (Eq.trans ?_ hfp)
    congr 1
  rw [hval]
  let s₀ : Fin n → MicroGridNodeStatus :=
    fun i ↦ if i ∈ initialFaulty then .faulty else .healthy
  change (∑ s : Fin n → MicroGridNodeStatus,
      ((PMF.pure s₀) s).toReal *
        ProbabilityTheory.optValue (asenConTransition prob hp₀ hp₁ ϒ) (asenConReward ϒ)
          hγ₀ hγ₁ s) = _
  rw [Finset.sum_eq_single s₀]
  · simp [s₀]
  · intro s _ hs
    simp [PMF.pure_apply, hs]
  · intro hs
    exact absurd (Finset.mem_univ s₀) hs

/-- In any ASEN micro-grid network, every node contributes at most `+1` per step, so for every
selected islanding-switch subset `ϒ`, the optimal infinite-horizon return is bounded between `0`
and `n / (1 - γ)`. -/
theorem asenActuatorProblem_bounds (n : ℕ) (prob : Fin n → Fin n → ℝ)
    (hp₀ : ∀ i j, 0 ≤ prob i j) (hp₁ : ∀ i j, prob i j ≤ 1)
    (initialFaulty : Finset (Fin n)) (γ budget : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbudget : 0 < budget)
    (ϒ : Finset (Fin n)) :
    let inst := asenActuatorProblem n prob hp₀ hp₁ initialFaulty γ budget hγ₀ hγ₁ hbudget
    0 ≤ inst.optReturn ϒ ∧ inst.optReturn ϒ ≤ (n : ℝ) / (1 - γ) := by
  dsimp only
  refine actuatorSelection_bounds_of_reward_range
    (asenActuatorProblem n prob hp₀ hp₁ initialFaulty γ budget hγ₀ hγ₁ hbudget) ϒ
    (fun s a ↦ ?_) (fun s a ↦ ?_)
  · let s' : Fin n → MicroGridNodeStatus := s
    change 0 ≤ ∑ i : Fin n, if s' i = .healthy then (1 : ℝ) else 0
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases h : s' i = .healthy
    · simp [h]
    · simp [h]
  · let s' : Fin n → MicroGridNodeStatus := s
    change (∑ i : Fin n, if s' i = .healthy then (1 : ℝ) else 0) ≤ (n : ℝ)
    calc
      (∑ i : Fin n, if s' i = .healthy then (1 : ℝ) else 0)
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases h : s' i = .healthy
          · simp [h]
          · simp [h]
      _ = (n : ℝ) := by simp

private lemma twoNodeASEN_witness_helper :
    let prob : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let inst := asenActuatorProblem 2 prob (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
      {(0 : Fin 2)} (1 / 2) 1 (by norm_num) (by norm_num) zero_lt_one
    inst.IsFeasible ({(0 : Fin 2)} : Finset (Fin 2)) ∧
      inst.optReturn ∅ < inst.optReturn {(0 : Fin 2)} ∧ inst.optReturn {(0 : Fin 2)} = 2 := by
  dsimp only
  let prob : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  have hp₀ : ∀ i j : Fin 2, 0 ≤ prob i j := fun _ _ ↦ zero_le_one
  have hp₁ : ∀ i j : Fin 2, prob i j ≤ 1 := fun _ _ ↦ le_rfl
  let γ : ℝ := 1 / 2
  have hγ₀ : (0 : ℝ) ≤ γ := by norm_num
  have hγ₁ : γ < 1 := by norm_num
  let inst := asenActuatorProblem 2 prob hp₀ hp₁ {(0 : Fin 2)} γ 1 hγ₀ hγ₁ zero_lt_one
  let ϒ₁ : Finset (Fin 2) := {(0 : Fin 2)}
  let emp : Finset (Fin 2) := ∅
  let twoNodeInitState : Fin 2 → MicroGridNodeStatus := fun i ↦ if i = 0 then .faulty else .healthy
  have hinit_eq : (fun i : Fin 2 ↦ if i ∈ ({(0 : Fin 2)} : Finset (Fin 2)) then
      MicroGridNodeStatus.faulty else .healthy) = twoNodeInitState := by
    ext i; fin_cases i <;> rfl
  have hfeas : inst.IsFeasible ϒ₁ :=
    asenActuatorProblem_isFeasible_singleton0 prob hp₀ hp₁ {(0 : Fin 2)} γ 1 hγ₀ hγ₁ le_rfl
  have hopt_congr : ∀ ϒ : Finset (Fin 2),
      inst.optReturn ϒ =
        ProbabilityTheory.optValue (asenConTransition prob hp₀ hp₁ ϒ) (asenConReward ϒ)
          hγ₀ hγ₁ twoNodeInitState := fun ϒ ↦ by
    rw [asenActuatorProblem_optReturn_eq, hinit_eq]
  have hfault0 : ∀ {ϒ : Finset (Fin 2)} (u s' : Fin 2 → MicroGridNodeStatus)
      (a : ∀ _ : ϒ, MicroGridActuatorAction),
      u 0 = .faulty → s' 0 = .healthy → asenConTransition prob hp₀ hp₁ ϒ u a s' = 0 := by
    intro ϒ u s' a hu0 hs'0
    dsimp only [asenConTransition]
    rw [microGridTransition, piPMF_apply, Fin.prod_univ_two, hu0]
    simp [PMF.pure_apply, hs'0]
  have hfault1 : ∀ {ϒ : Finset (Fin 2)} (u s' : Fin 2 → MicroGridNodeStatus)
      (a : ∀ _ : ϒ, MicroGridActuatorAction),
      u 1 = .faulty → s' 1 = .healthy → asenConTransition prob hp₀ hp₁ ϒ u a s' = 0 := by
    intro ϒ u s' a hu1 hs'1
    dsimp only [asenConTransition]
    rw [microGridTransition, piPMF_apply, Fin.prod_univ_two, hu1]
    simp [PMF.pure_apply, hs'1]
  let ind (s : Fin 2 → MicroGridNodeStatus) (i : Fin 2) : ℝ := if s i = .healthy then 1 else 0
  have hind_cases : ∀ s i, ind s i = 1 ∨ ind s i = 0 := fun s i ↦ by
    cases h : s i <;> simp [ind, h]
  have hrew_eq : ∀ (ϒ : Finset (Fin 2)) (s : Fin 2 → MicroGridNodeStatus)
      (a : ∀ _ : ϒ, MicroGridActuatorAction),
      asenConReward ϒ s a = ind s 0 + ind s 1 := fun ϒ s a ↦ by
    change (∑ i : Fin 2, ind s i) = _
    rw [Fin.sum_univ_two]
  have hsing : inst.optReturn ϒ₁ = 2 := by
    rw [hopt_congr ϒ₁]
    let v2 : (Fin 2 → MicroGridNodeStatus) → ℝ := fun s ↦ 2 * ind s 0 + 2 * ind s 1
    have hle2 : ProbabilityTheory.optValue (asenConTransition prob hp₀ hp₁ ϒ₁)
        (asenConReward ϒ₁) hγ₀ hγ₁ ≤ v2 := by
      refine optValue_le_of_optBellmanOp_le (asenConTransition prob hp₀ hp₁ ϒ₁)
        (asenConReward ϒ₁) hγ₀ hγ₁ (v := v2) ?_
      rw [optBellmanOp_le_iff]
      intro u a
      rw [bellmanActionVal_def, hrew_eq ϒ₁ u a]
      have hnext : (∑ s' : Fin 2 → MicroGridNodeStatus,
          (asenConTransition prob hp₀ hp₁ ϒ₁ u a s').toReal * v2 s') ≤
          2 * ind u 0 + 2 * ind u 1 := by
        have hterm : ∀ s', (asenConTransition prob hp₀ hp₁ ϒ₁ u a s').toReal * v2 s' ≤
            (asenConTransition prob hp₀ hp₁ ϒ₁ u a s').toReal * (2 * ind u 0 + 2 * ind u 1) := by
          intro s'
          by_cases hz : asenConTransition prob hp₀ hp₁ ϒ₁ u a s' = 0
          · simp [hz]
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            dsimp only [v2]
            have h0 : ind s' 0 ≤ ind u 0 := by
              by_cases hs'0 : s' 0 = .healthy
              · by_cases hu0 : u 0 = .healthy
                · simp [ind, hs'0, hu0]
                · have hu0f : u 0 = .faulty := by cases h : u 0 <;> simp_all
                  exact absurd (hfault0 u s' a hu0f hs'0) hz
              · have hs'0_val : ind s' 0 = 0 := by simp [ind, hs'0]
                rw [hs'0_val]
                rcases hind_cases u 0 with hu0 | hu0 <;> linarith
            have h1 : ind s' 1 ≤ ind u 1 := by
              by_cases hs'1 : s' 1 = .healthy
              · by_cases hu1 : u 1 = .healthy
                · simp [ind, hs'1, hu1]
                · have hu1f : u 1 = .faulty := by cases h : u 1 <;> simp_all
                  exact absurd (hfault1 u s' a hu1f hs'1) hz
              · have hs'1_val : ind s' 1 = 0 := by simp [ind, hs'1]
                rw [hs'1_val]
                rcases hind_cases u 1 with hu1 | hu1 <;> linarith
            linarith
        exact (Finset.sum_le_sum fun s' _ ↦ hterm s').trans_eq
          (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
      have hnext' : (1 / 2 : ℝ) *
          (∑ s' : Fin 2 → MicroGridNodeStatus,
            (asenConTransition prob hp₀ hp₁ ϒ₁ u a s').toReal * v2 s') ≤
          (1 / 2 : ℝ) * (2 * ind u 0 + 2 * ind u 1) := mul_le_mul_of_nonneg_left hnext (by norm_num)
      change (ind u 0 + ind u 1) +
        (1 / 2 : ℝ) * (∑ s' : Fin 2 → MicroGridNodeStatus,
          (asenConTransition prob hp₀ hp₁ ϒ₁ u a s').toReal * v2 s') ≤
        2 * ind u 0 + 2 * ind u 1
      linarith
    have hge2 : (2 : ℝ) ≤ ProbabilityTheory.optValue (asenConTransition prob hp₀ hp₁ ϒ₁)
        (asenConReward ϒ₁) hγ₀ hγ₁ twoNodeInitState := by
      let v1 : (Fin 2 → MicroGridNodeStatus) → ℝ := fun s ↦ 2 * ind s 1
      have hv1_init : v1 twoNodeInitState = 2 := by
        simp [v1, ind, twoNodeInitState]
      let d : (Fin 2 → MicroGridNodeStatus) → (∀ _ : ϒ₁, MicroGridActuatorAction) :=
        fun _ _ ↦ .island
      refine le_trans hv1_init.ge (le_trans ?_
        (policyValue_le_optValue (asenConTransition prob hp₀ hp₁ ϒ₁)
          (asenConReward ϒ₁) hγ₀ hγ₁ d twoNodeInitState))
      have hfixed : v1 ≤ policyBellmanOp (asenConTransition prob hp₀ hp₁ ϒ₁)
          (asenConReward ϒ₁) γ d v1 := by
        intro s
        rw [policyBellmanOp_apply, bellmanActionVal_def, hrew_eq ϒ₁ s (d s)]
        by_cases hs1 : s 1 = .healthy
        · have hemb0 : asenEmbedAction ϒ₁ (d s) 0 = .island := by
            have hmem : (0 : Fin 2) ∈ ϒ₁ := by simp [ϒ₁]
            simp [asenEmbedAction, hmem, d]
          have hspread1 : faultSpreadProb prob s (asenEmbedAction ϒ₁ (d s)) 1 = 0 := by
            rw [faultSpreadProb, Fin.prod_univ_two]
            simp [hemb0]
          have hfalse : (∑ s' : Fin 2 → MicroGridNodeStatus,
              (asenConTransition prob hp₀ hp₁ ϒ₁ s (d s) s').toReal *
                (if s' 1 = .faulty then (2 : ℝ) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun s' _ ↦ ?_
            by_cases hs'1 : s' 1 = .faulty
            · have hz : asenConTransition prob hp₀ hp₁ ϒ₁ s (d s) s' = 0 := by
                dsimp only [asenConTransition]
                rw [microGridTransition, piPMF_apply, Fin.prod_univ_two, hs1]
                have h1 :
                    bernoulliNodeStatus (faultSpreadProb prob s (asenEmbedAction ϒ₁ (d s)) 1)
                      (faultSpreadProb_nonneg prob hp₀ hp₁ s (asenEmbedAction ϒ₁ (d s)) 1)
                      (faultSpreadProb_le_one prob hp₁ s (asenEmbedAction ϒ₁ (d s)) 1)
                      (s' 1) = 0 := by
                  simp only [hs'1, hspread1, bernoulliNodeStatus_apply_faulty, ENNReal.ofReal_zero]
                rw [h1, mul_zero]
              rw [hz, ENNReal.toReal_zero, zero_mul]
            · simp [hs'1]
          have hpart : (∑ s' : Fin 2 → MicroGridNodeStatus,
              (asenConTransition prob hp₀ hp₁ ϒ₁ s (d s) s').toReal * v1 s') +
              (∑ s' : Fin 2 → MicroGridNodeStatus,
                (asenConTransition prob hp₀ hp₁ ϒ₁ s (d s) s').toReal *
                  (if s' 1 = .faulty then (2 : ℝ) else 0)) = 2 := by
            rw [← Finset.sum_add_distrib]
            have hpt : ∀ s', (asenConTransition prob hp₀ hp₁ ϒ₁ s (d s) s').toReal * v1 s' +
                (asenConTransition prob hp₀ hp₁ ϒ₁ s (d s) s').toReal *
                  (if s' 1 = .faulty then (2 : ℝ) else 0) =
                (asenConTransition prob hp₀ hp₁ ϒ₁ s (d s) s').toReal * 2 := fun s' ↦ by
              dsimp only [v1]
              cases h : s' 1 <;> simp [ind, h]
            simp_rw [hpt, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
          have hnext :
              (∑ s', (asenConTransition prob hp₀ hp₁ ϒ₁ s (d s) s').toReal * v1 s') = 2 := by
            linarith
          have hind1 : ind s 1 = 1 := by simp [ind, hs1]
          dsimp only [v1, γ]
          rw [hind1, hnext]
          rcases hind_cases s 0 with h0 | h0 <;> linarith
        · have hind1 : ind s 1 = 0 := by
            cases h : s 1 <;> simp [ind, h] at hs1 ⊢
          dsimp only [v1]
          rw [hind1, mul_zero]
          refine add_nonneg ?_ (mul_nonneg hγ₀ (Finset.sum_nonneg fun s' _ ↦
            mul_nonneg ENNReal.toReal_nonneg ?_))
          · rcases hind_cases s 0 with h0 | h0 <;> linarith
          · rcases hind_cases s' 1 with h1 | h1 <;> linarith
      have hiter : ∀ n : ℕ, v1 ≤ (policyBellmanOp (asenConTransition prob hp₀ hp₁ ϒ₁)
          (asenConReward ϒ₁) γ d)^[n] v1 := fun n ↦ by
        induction n with
        | zero => exact le_rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact hfixed.trans (policyBellmanOp_mono (asenConTransition prob hp₀ hp₁ ϒ₁)
            (asenConReward ϒ₁) hγ₀ d ih)
      have htend : Tendsto (fun n ↦ (policyBellmanOp (asenConTransition prob hp₀ hp₁ ϒ₁)
          (asenConReward ϒ₁) γ d)^[n] v1)
          atTop (𝓝 (policyValue (asenConTransition prob hp₀ hp₁ ϒ₁)
            (asenConReward ϒ₁) hγ₀ hγ₁ d)) := by
        rw [policyValue_def]
        exact (contractingWith_policyBellmanOp (asenConTransition prob hp₀ hp₁ ϒ₁)
          (asenConReward ϒ₁) hγ₀ hγ₁ d).tendsto_iterate_fixedPoint v1
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds
        ((continuous_apply twoNodeInitState).tendsto _ |>.comp htend)
        fun n ↦ hiter n twoNodeInitState
    have hle_init : ProbabilityTheory.optValue (asenConTransition prob hp₀ hp₁ ϒ₁)
        (asenConReward ϒ₁) hγ₀ hγ₁ twoNodeInitState ≤ 2 := by
      have h := hle2 twoNodeInitState
      have h0 : ind twoNodeInitState 0 = 0 := by simp [ind, twoNodeInitState]
      have h1 : ind twoNodeInitState 1 = 1 := by simp [ind, twoNodeInitState]
      dsimp only [v2] at h
      linarith
    exact le_antisymm hle_init hge2
  have hemp : inst.optReturn emp < 2 := by
    rw [hopt_congr emp]
    let v_emp : (Fin 2 → MicroGridNodeStatus) → ℝ :=
      fun s ↦ if s 0 = .healthy ∧ s 1 = .healthy then 4 else ind s 0 + ind s 1
    have hle1 : ProbabilityTheory.optValue (asenConTransition prob hp₀ hp₁ emp)
        (asenConReward emp) hγ₀ hγ₁ ≤ v_emp := by
      refine optValue_le_of_optBellmanOp_le (asenConTransition prob hp₀ hp₁ emp)
        (asenConReward emp) hγ₀ hγ₁ (v := v_emp) ?_
      rw [optBellmanOp_le_iff]
      intro u a
      rw [bellmanActionVal_def, hrew_eq emp u a]
      have hemb0 : asenEmbedAction emp a 0 = .na := by
        have hnot : (0 : Fin 2) ∉ emp := Finset.notMem_empty _
        simp [asenEmbedAction, hnot]
      have hemb1 : asenEmbedAction emp a 1 = .na := by
        have hnot : (1 : Fin 2) ∉ emp := Finset.notMem_empty _
        simp [asenEmbedAction, hnot]
      by_cases huboth : u 0 = .healthy ∧ u 1 = .healthy
      · have hnext :
            (∑ s', (asenConTransition prob hp₀ hp₁ emp u a s').toReal * v_emp s') ≤ 4 := by
          have hterm : ∀ s', (asenConTransition prob hp₀ hp₁ emp u a s').toReal * v_emp s' ≤
              (asenConTransition prob hp₀ hp₁ emp u a s').toReal * 4 := fun s' ↦ by
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            dsimp only [v_emp]
            split_ifs
            · exact le_rfl
            · rcases hind_cases s' 0 with h0 | h0 <;>
                rcases hind_cases s' 1 with h1 | h1 <;> linarith
          exact (Finset.sum_le_sum fun s' _ ↦ hterm s').trans_eq
            (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
        have h0 : ind u 0 = 1 := by simp [ind, huboth.1]
        have h1 : ind u 1 = 1 := by simp [ind, huboth.2]
        have hv : v_emp u = 4 := by simp [v_emp, huboth]
        have hnext' : (1 / 2 : ℝ) *
            (∑ s', (asenConTransition prob hp₀ hp₁ emp u a s').toReal * v_emp s') ≤
            (1 / 2 : ℝ) * 4 := mul_le_mul_of_nonneg_left hnext (by norm_num)
        change (ind u 0 + ind u 1) +
          (1 / 2 : ℝ) * (∑ s', (asenConTransition prob hp₀ hp₁ emp u a s').toReal * v_emp s') ≤
          v_emp u
        linarith
      · have hzero : ∀ s', asenConTransition prob hp₀ hp₁ emp u a s' ≠ 0 →
            s' 0 = .faulty ∧ s' 1 = .faulty := by
          intro s' hz
          by_cases hu0 : u 0 = .faulty
          · have hs'0 : s' 0 = .faulty := by
              cases h : s' 0
              · exact absurd (hfault0 u s' a hu0 h) hz
              · rfl
            have hs'1 : s' 1 = .faulty := by
              cases h1 : s' 1
              · exfalso
                apply hz
                dsimp only [asenConTransition]
                rw [microGridTransition, piPMF_apply, Fin.prod_univ_two]
                cases hu1 : u 1 with
                | faulty => simp [PMF.pure_apply, h1]
                | healthy =>
                  have hsp : faultSpreadProb prob u (asenEmbedAction emp a) 1 = 1 := by
                    rw [faultSpreadProb, Fin.prod_univ_two]
                    simp [prob, hemb0, hemb1, hu0]
                  have hbern :
                      bernoulliNodeStatus (faultSpreadProb prob u (asenEmbedAction emp a) 1)
                        (faultSpreadProb_nonneg prob hp₀ hp₁ u (asenEmbedAction emp a) 1)
                        (faultSpreadProb_le_one prob hp₁ u (asenEmbedAction emp a) 1)
                        (s' 1) = 0 := by
                    simp only [h1, hsp, bernoulliNodeStatus_apply_healthy, sub_self,
                      ENNReal.ofReal_zero]
                  rw [hbern, mul_zero]
              · rfl
            exact ⟨hs'0, hs'1⟩
          · have hu0h : u 0 = .healthy := by cases h : u 0 <;> simp_all
            have hu1f : u 1 = .faulty := by cases h : u 1 <;> simp_all
            have hs'0 : s' 0 = .faulty := by
              cases h0 : s' 0
              · exfalso
                apply hz
                dsimp only [asenConTransition]
                rw [microGridTransition, piPMF_apply, Fin.prod_univ_two, hu0h]
                have hsp : faultSpreadProb prob u (asenEmbedAction emp a) 0 = 1 := by
                  rw [faultSpreadProb, Fin.prod_univ_two]
                  simp [prob, hemb0, hemb1, hu1f]
                have hbern :
                    bernoulliNodeStatus (faultSpreadProb prob u (asenEmbedAction emp a) 0)
                      (faultSpreadProb_nonneg prob hp₀ hp₁ u (asenEmbedAction emp a) 0)
                      (faultSpreadProb_le_one prob hp₁ u (asenEmbedAction emp a) 0)
                      (s' 0) = 0 := by
                  simp only [h0, hsp, bernoulliNodeStatus_apply_healthy, sub_self,
                    ENNReal.ofReal_zero]
                rw [hbern, zero_mul]
              · rfl
            have hs'1 : s' 1 = .faulty := by
              cases h1 : s' 1
              · exact absurd (hfault1 u s' a hu1f h1) hz
              · rfl
            exact ⟨hs'0, hs'1⟩
        have hnext :
            (∑ s', (asenConTransition prob hp₀ hp₁ emp u a s').toReal * v_emp s') = 0 := by
          refine Finset.sum_eq_zero fun s' _ ↦ ?_
          by_cases hz : asenConTransition prob hp₀ hp₁ emp u a s' = 0
          · simp [hz]
          · obtain ⟨hs'0, hs'1⟩ := hzero s' hz
            have hv0 : v_emp s' = 0 := by simp [v_emp, ind, hs'0, hs'1]
            rw [hv0, mul_zero]
        have hv : v_emp u = ind u 0 + ind u 1 := by simp [v_emp, huboth]
        change (ind u 0 + ind u 1) +
          (1 / 2 : ℝ) * (∑ s', (asenConTransition prob hp₀ hp₁ emp u a s').toReal * v_emp s') ≤
          v_emp u
        rw [hnext, hv]
        linarith
    have hs1_le : ProbabilityTheory.optValue (asenConTransition prob hp₀ hp₁ emp)
        (asenConReward emp) hγ₀ hγ₁ twoNodeInitState ≤ 1 := by
      have h := hle1 twoNodeInitState
      have hv_init : v_emp twoNodeInitState = 1 := by simp [v_emp, ind, twoNodeInitState]
      linarith
    linarith
  exact ⟨hfeas, hemp.trans_eq hsing.symm, hsing⟩

/-- Concrete 2-node ASEN micro-grid instance (`n = 2`, node `0` initially faulty, node `1`
initially healthy, budget `1`, discount `1/2`, fault spread probability `1`): installing an
islanding switch on node `0` (`ϒ = {0}`) strictly improves optimal discounted return over installing
no actuators (`ϒ = ∅`), witnessing non-vacuity and strict monotonicity on a multi-variable
factored MDP. -/
theorem asenActuatorProblem_twoNode_witness :
    let prob : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let inst := asenActuatorProblem 2 prob (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
      {(0 : Fin 2)} (1 / 2) 1 (by norm_num) (by norm_num) zero_lt_one
    inst.IsFeasible ({(0 : Fin 2)} : Finset (Fin 2)) ∧
      inst.optReturn ∅ < inst.optReturn {(0 : Fin 2)} ∧ inst.optReturn {(0 : Fin 2)} = 2 :=
  twoNodeASEN_witness_helper

end Papers.arxiv_2407_07310
