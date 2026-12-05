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
public import Papers.arxiv_2407_07310.GreedySensorFailure
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.Prod
import Mathlib.Tactic.FinCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Failure of Greedy Actuator Selection and Non-Submodularity (`Example 4`, `Prop. 2`, `Remark 3`)

Formalizes Appendix C.2 (`lines 671–693`) of `arXiv:2407.07310v3`:

* **Four-Variable Synergy fMDP-AS (`Example 4`)**: `example4ActuatorProblem` (repaired `Eq. (6)`
  including `R₃`), `example4ActuatorProblemLiteral` (literal `Eq. (6)` omitting `R₃`),
  `greedyCandidateActuators`, `greedyRatioActuator`, and exact closed-form Bellman optimal returns
  `example4_optReturn_eq_of_subset` and `example4Literal_optReturn_eq_of_subset` (holding without
  any `γ * R₄ ≤ δ * R₃` condition because unselected coordinates are restricted to `0`).
* **`Proposition \ref{prop:2}` (Repaired and Literal)**: `example4_feasible_optReturns`,
  `example4_greedySelect_eq`, `example4_optBudgetedReturn_eq`, `example4_greedyRatioActuator_eq`,
  `proposition2_greedy_actuator_ratio_tendsto_zero`, and their literal `Eq. (6)` counterparts
  (`example4Literal_*`, `proposition2_literal_greedy_actuator_ratio_tendsto_zero`), proving that
  `lim_{h → ∞, c → 0⁺} r_gre(ϒ) = 0` holds literally even without `R₃`.
* **`Remark 3` (Non-Submodularity)**: `example4_not_isSubmodular` and
  `example4Literal_not_isSubmodular` (`¬ TauCeti.IsSubmodular ...optReturn`).

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Appendix C.2, lines 671–693).

## Formalization notes

* `Example 4` inherits `Eq. (6)` (`eq:greedy_value`, `main.tex:638–640`, omitting `R₃(s₃, a₃)`).
  Unlike `Example 3` (sensor selection), actuator selection restricts unselected slots to default
  action `0`, so `Proposition \ref{prop:2}` and `Remark 3` hold literally even on
  `example4ActuatorProblemLiteral`.
-/

public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory

/-! ### Part 1: Four-Variable Synergy fMDP-AS (`Example 4`) and Candidate Actuators -/

/-- Repaired 4-variable `ActuatorSelectionProblem` (`Example 4` / `Eq. (6)` with `R₃` included),
default action `fun _ ↦ 0`, costs `![1, 1, 1, 3]`, budget `2`, deterministic initial state
`s₀ = fun _ ↦ .A` (`Example 2`, `main.tex:586`), and initial belief `PMF.pure (fun _ ↦ .A)`. -/
noncomputable abbrev example4ActuatorProblem (R₁ R₂ R₃ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : ActuatorSelectionProblem where
  mdp := { example3FactoredMDP R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁ with
    initialBelief := PMF.pure (fun _ ↦ .A) }
  initState := fun _ ↦ .A
  initialBelief_eq := rfl
  defaultAction := fun _ ↦ 0
  actuatorCost := example3Cost
  actuatorCost_nonneg := example3Cost_nonneg
  budget := 2
  budget_pos := by norm_num

/-- Literal 3-term `ActuatorSelectionProblem` (`Example 4` / `Eq. (6)` omitting `R₃`), defined as
`example4ActuatorProblem R₁ R₂ 0 R₄ δ γ hγ₀ hγ₁`. -/
noncomputable abbrev example4ActuatorProblemLiteral (R₁ R₂ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : ActuatorSelectionProblem :=
  example4ActuatorProblem R₁ R₂ 0 R₄ δ γ hγ₀ hγ₁

lemma example4ActuatorProblemLiteral_def (R₁ R₂ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    example4ActuatorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁ =
      example4ActuatorProblem R₁ R₂ 0 R₄ δ γ hγ₀ hγ₁ := rfl

/-- Candidate actuator set `{i | actuatorCost i ≤ budget}` of individually affordable actuators. -/
@[expose] noncomputable def greedyCandidateActuators (A : ActuatorSelectionProblem) :
    Finset (Fin A.mdp.numActionVars) := by
  classical exact Finset.univ.filter fun i ↦ A.actuatorCost i ≤ A.budget

@[simp]
lemma mem_greedyCandidateActuators (A : ActuatorSelectionProblem) (i : Fin A.mdp.numActionVars) :
    i ∈ greedyCandidateActuators A ↔ A.actuatorCost i ≤ A.budget := by
  classical simp [greedyCandidateActuators]

/-- Ratio `V_gre / V_opt` between greedy-selected actuator return and `optBudgetedReturn`. -/
@[expose] noncomputable def greedyRatioActuator (A : ActuatorSelectionProblem) : ℝ :=
  A.optReturn (greedySelect A.optReturn (greedyCandidateActuators A) ⌊A.budget⌋₊) /
    A.optBudgetedReturn

lemma greedyRatioActuator_def (A : ActuatorSelectionProblem) :
    greedyRatioActuator A =
      A.optReturn (greedySelect A.optReturn (greedyCandidateActuators A) ⌊A.budget⌋₊) /
        A.optBudgetedReturn := rfl

@[simp]
lemma greedyCandidateActuators_example4 (R₁ R₂ R₃ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    greedyCandidateActuators (example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁) = {0, 1, 2} := by
  classical
  ext k; simp only [greedyCandidateActuators, Finset.mem_filter, Finset.mem_univ, true_and]
  change example3Cost k ≤ 2 ↔ k ∈ ({0, 1, 2} : Finset (Fin 4))
  fin_cases k <;> simp; norm_num

lemma greedyCandidateActuators_example4Literal (R₁ R₂ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    greedyCandidateActuators (example4ActuatorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁) =
      {0, 1, 2} :=
  greedyCandidateActuators_example4 R₁ R₂ 0 R₄ δ γ hγ₀ hγ₁

lemma greedyRatioActuator_example4 (R₁ R₂ R₃ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    greedyRatioActuator (example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁) =
      (example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optReturn
        (greedySelect (example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optReturn {0, 1, 2} 2) /
        (example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optBudgetedReturn := by
  rw [greedyRatioActuator_def, greedyCandidateActuators_example4, floor_two_real]

lemma greedyRatioActuator_example4Literal (R₁ R₂ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    greedyRatioActuator (example4ActuatorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁) =
      (example4ActuatorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁).optReturn
        (greedySelect (example4ActuatorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁).optReturn
          {0, 1, 2} 2) /
        (example4ActuatorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁).optBudgetedReturn :=
  greedyRatioActuator_example4 R₁ R₂ 0 R₄ δ γ hγ₀ hγ₁

lemma example4ActuatorProblem_isFeasible_iff (R₁ R₂ R₃ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ϒ : Finset (Fin 4)) :
    (example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).IsFeasible ϒ ↔
      (ϒ ⊆ {0, 1, 2} ∧ ϒ.card ≤ 2) := sum_example3Cost_le_two_iff ϒ

lemma example4ActuatorProblemLiteral_isFeasible_iff (R₁ R₂ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ϒ : Finset (Fin 4)) :
    (example4ActuatorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁).IsFeasible ϒ ↔
      (ϒ ⊆ {0, 1, 2} ∧ ϒ.card ≤ 2) := sum_example3Cost_le_two_iff ϒ

/-! ### Part 2: Closed-Form Bellman Solution for `Example 4` -/

private lemma gadget_bellmanActionVal_le_if {R δ γ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (inst : Bool) (u : GadgetVertex) (a : Fin 3) (ha : inst = false → a = 0) :
    gadgetReward R δ u a +
      γ * ∑ u' : GadgetVertex, (gadgetTransition u a u').toReal *
        (if inst then gadgetOptValue R δ γ u' else gadgetPassiveValue R δ γ u') ≤
      if inst then gadgetOptValue R δ γ u else gadgetPassiveValue R δ γ u := by
  cases inst
  · obtain rfl := ha rfl; exact (bellman_zero_passive R δ γ hγ₁ u).le
  · have hv : gadgetOptValue R δ γ =
        ProbabilityTheory.optValue gadgetTransition (gadgetReward R δ) hγ₀ hγ₁ :=
      (optValue_gadgetTransition hR hδ hγ₀ hγ₁).symm
    have hle := bellmanActionVal_le_optBellmanOp gadgetTransition (gadgetReward R δ) γ
      (gadgetOptValue R δ γ) u a
    rw [bellmanActionVal_def] at hle; rw [hv, optBellmanOp_optValue, ← hv] at hle; exact hle

private lemma gadget_bellman_eq_if {R δ γ : ℝ} (hγ₁ : γ < 1)
    {ϒ : Finset (Fin 4)} (i : Fin 4) (u : GadgetVertex) :
    let a : Fin 3 := if i ∈ ϒ then optGadgetAct u else 0
    gadgetReward R δ u a +
      γ * ∑ u' : GadgetVertex, (gadgetTransition u a u').toReal *
        (if i ∈ ϒ then gadgetOptValue R δ γ u' else gadgetPassiveValue R δ γ u') =
      if i ∈ ϒ then gadgetOptValue R δ γ u else gadgetPassiveValue R δ γ u := by
  intro a; by_cases hi : i ∈ ϒ
  · simp only [a, hi, ↓reduceIte]; exact bellman_optGadgetAct R δ γ hγ₁ u
  · simp only [a, hi, ↓reduceIte]; exact bellman_zero_passive R δ γ hγ₁ u

private lemma sum_gadgetTransition_indC_and_reachC_bounds
    (inst : Bool) (u : GadgetVertex) (a : Fin 3) (ha : inst = false → a = 0) :
    (0 ≤ ∑ u' : GadgetVertex, (gadgetTransition u a u').toReal * gadgetIndC u' ∧
      (∑ u' : GadgetVertex, (gadgetTransition u a u').toReal * gadgetIndC u') ≤
        gadgetReachC inst u) ∧
    (0 ≤ ∑ u' : GadgetVertex, (gadgetTransition u a u').toReal * gadgetReachC inst u' ∧
      (∑ u' : GadgetVertex, (gadgetTransition u a u').toReal * gadgetReachC inst u') ≤
        gadgetReachC inst u) := by
  cases inst
  · have ha0 : a = if false = true then optGadgetAct u else 0 := ha rfl
    rw [ha0, sum_gadgetTransition_indC_eq false u, sum_gadgetTransition_reachC_eq false u]
    cases u <;> simp
  · constructor <;> rw [univ_gadgetVertex] <;> cases u <;> fin_cases a <;> simp <;> norm_num

private noncomputable def example4OptVal (R₁ R₂ R₃ R₄ δ γ : ℝ)
    (ϒ : Finset (Fin 4)) (s : Fin 4 → GadgetVertex) : ℝ :=
  (if (0 : Fin 4) ∈ ϒ then gadgetOptValue R₁ δ γ (s 0) else gadgetPassiveValue R₁ δ γ (s 0)) +
    (if (1 : Fin 4) ∈ ϒ then gadgetOptValue R₂ δ γ (s 1) else gadgetPassiveValue R₂ δ γ (s 1)) +
    (if (2 : Fin 4) ∈ ϒ then gadgetOptValue R₃ δ γ (s 2) else gadgetPassiveValue R₃ δ γ (s 2)) +
    R₄ * (gadgetIndC (s 1) * gadgetIndC (s 2) +
      (γ / (1 - γ)) * gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) (s 1) *
        gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) (s 2))

private lemma sum_toReal_piPMF_example4OptVal (R₁ R₂ R₃ R₄ δ γ : ℝ) (ϒ : Finset (Fin 4))
    (p : Fin 4 → PMF GadgetVertex) :
    (∑ s' : Fin 4 → GadgetVertex, (piPMF p s').toReal * example4OptVal R₁ R₂ R₃ R₄ δ γ ϒ s') =
      (∑ u, (p 0 u).toReal *
        (if (0 : Fin 4) ∈ ϒ then gadgetOptValue R₁ δ γ u else gadgetPassiveValue R₁ δ γ u)) +
      (∑ u, (p 1 u).toReal *
        (if (1 : Fin 4) ∈ ϒ then gadgetOptValue R₂ δ γ u else gadgetPassiveValue R₂ δ γ u)) +
      (∑ u, (p 2 u).toReal *
        (if (2 : Fin 4) ∈ ϒ then gadgetOptValue R₃ δ γ u else gadgetPassiveValue R₃ δ γ u)) +
      R₄ * ((∑ u, (p 1 u).toReal * gadgetIndC u) * (∑ v, (p 2 v).toReal * gadgetIndC v) +
        (γ / (1 - γ)) *
          ((∑ u, (p 1 u).toReal * gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) u) *
            (∑ v, (p 2 v).toReal * gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) v))) := by
  simp only [example4OptVal, mul_add, Finset.sum_add_distrib]
  rw [sum_toReal_piPMF_coord p 0 (fun u ↦
        if (0 : Fin 4) ∈ ϒ then gadgetOptValue R₁ δ γ u else gadgetPassiveValue R₁ δ γ u),
      sum_toReal_piPMF_coord p 1 (fun u ↦
        if (1 : Fin 4) ∈ ϒ then gadgetOptValue R₂ δ γ u else gadgetPassiveValue R₂ δ γ u),
      sum_toReal_piPMF_coord p 2 (fun u ↦
        if (2 : Fin 4) ∈ ϒ then gadgetOptValue R₃ δ γ u else gadgetPassiveValue R₃ δ γ u)]
  have h1 : (∑ s' : Fin 4 → GadgetVertex,
      (piPMF p s').toReal * (R₄ * (gadgetIndC (s' 1) * gadgetIndC (s' 2)))) =
      R₄ * ((∑ u, (p 1 u).toReal * gadgetIndC u) * (∑ v, (p 2 v).toReal * gadgetIndC v)) := by
    simp_rw [← mul_assoc, mul_comm _ R₄, mul_assoc, ← Finset.mul_sum]
    rw [sum_toReal_piPMF_pair_fin4]
  have h2 : (∑ s' : Fin 4 → GadgetVertex, (piPMF p s').toReal *
      (R₄ * ((γ / (1 - γ)) * gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) (s' 1) *
        gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) (s' 2)))) =
      R₄ * ((γ / (1 - γ)) *
        ((∑ u, (p 1 u).toReal * gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) u) *
          (∑ v, (p 2 v).toReal * gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) v))) := by
    have hrw : ∀ s' : Fin 4 → GadgetVertex, (piPMF p s').toReal *
        (R₄ * ((γ / (1 - γ)) * gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) (s' 1) *
          gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) (s' 2))) =
        (R₄ * (γ / (1 - γ))) * ((piPMF p s').toReal *
          (gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) (s' 1) *
            gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) (s' 2))) := fun _ ↦ by ring
    simp_rw [hrw, ← Finset.mul_sum, sum_toReal_piPMF_pair_fin4, mul_assoc]
  rw [h1, h2]

private lemma example4_optValue_eq {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ϒ : Finset (Fin 4)) :
    let A := example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁
    ProbabilityTheory.optValue (A.transition ϒ) (A.reward ϒ) hγ₀ hγ₁ =
      example4OptVal R₁ R₂ R₃ R₄ δ γ ϒ := by
  intro A
  refine (optValue_unique (A.transition ϒ) (A.reward ϒ) hγ₀ hγ₁ ?_).symm
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hdist : ∀ a b c d : ℝ,
      γ * (a + b + c + d) = γ * a + γ * b + γ * c + γ * d := fun _ _ _ _ ↦ by ring
  refine le_antisymm ?_ ?_
  · rw [optBellmanOp_le_iff]; intro s a; rw [bellmanActionVal_def]
    let act := A.embedAction ϒ a
    let p : Fin 4 → PMF GadgetVertex := fun i ↦ gadgetTransition (s i) (act i)
    change (gadgetReward R₁ δ (s 0) (act 0) + gadgetReward R₂ δ (s 1) (act 1) +
        gadgetReward R₃ δ (s 2) (act 2) + example3R4 R₄ s) +
        γ * ∑ s', (piPMF p s').toReal * example4OptVal R₁ R₂ R₃ R₄ δ γ ϒ s' ≤
      example4OptVal R₁ R₂ R₃ R₄ δ γ ϒ s
    rw [sum_toReal_piPMF_example4OptVal, example3R4_eq_mul_indC, hdist]
    have ha_not : ∀ i : Fin 4, decide (i ∈ ϒ) = false → act i = 0 := fun i hi ↦
      A.embedAction_apply_not_mem a (decide_eq_false_iff_not.mp hi)
    have hc0 := gadget_bellmanActionVal_le_if hR₁ hδ hγ₀ hγ₁
      (decide ((0 : Fin 4) ∈ ϒ)) (s 0) (act 0) (ha_not 0)
    have hc1 := gadget_bellmanActionVal_le_if hR₂ hδ hγ₀ hγ₁
      (decide ((1 : Fin 4) ∈ ϒ)) (s 1) (act 1) (ha_not 1)
    have hc2 := gadget_bellmanActionVal_le_if hR₃ hδ hγ₀ hγ₁
      (decide ((2 : Fin 4) ∈ ϒ)) (s 2) (act 2) (ha_not 2)
    simp only [decide_eq_true_eq] at hc0 hc1 hc2
    obtain ⟨⟨hI1_nn, hI1_le⟩, ⟨hK1_nn, hK1_le⟩⟩ :=
      sum_gadgetTransition_indC_and_reachC_bounds (decide ((1 : Fin 4) ∈ ϒ)) (s 1) (act 1)
        (ha_not 1)
    obtain ⟨⟨hI2_nn, hI2_le⟩, ⟨hK2_nn, hK2_le⟩⟩ :=
      sum_gadgetTransition_indC_and_reachC_bounds (decide ((2 : Fin 4) ∈ ϒ)) (s 2) (act 2)
        (ha_not 2)
    have hI_prod := mul_le_mul hI1_le hI2_le hI2_nn (hI1_nn.trans hI1_le)
    have hK_prod := mul_le_mul hK1_le hK2_le hK2_nn (hK1_nn.trans hK1_le)
    have hγdiv_nn : 0 ≤ γ / (1 - γ) := div_nonneg hγ₀ (sub_pos.mpr hγ₁).le
    have hinner :
        (∑ u, (p 1 u).toReal * gadgetIndC u) * (∑ v, (p 2 v).toReal * gadgetIndC v) +
          (γ / (1 - γ)) *
            ((∑ u, (p 1 u).toReal * gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) u) *
              (∑ v, (p 2 v).toReal * gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) v)) ≤
        (1 + γ / (1 - γ)) *
          (gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) (s 1) *
            gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) (s 2)) := by nlinarith
    have hR4_le :
        γ * (R₄ * ((∑ u, (p 1 u).toReal * gadgetIndC u) * (∑ v, (p 2 v).toReal * gadgetIndC v) +
          (γ / (1 - γ)) *
            ((∑ u, (p 1 u).toReal * gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) u) *
              (∑ v, (p 2 v).toReal * gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) v)))) ≤
        R₄ * ((γ / (1 - γ)) * gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) (s 1) *
          gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) (s 2)) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner hR₄) hγ₀).trans_eq ?_
      field_simp; ring
    dsimp only [example4OptVal, p] at *; simp only [mul_add] at *; linarith
  · let d : (Fin 4 → GadgetVertex) → A.ActionSpace ϒ := fun s j ↦ optGadgetAct (s j.1)
    refine le_trans ?_ (policyBellmanOp_le_optBellmanOp (A.transition ϒ) (A.reward ϒ) γ d _)
    intro s; rw [policyBellmanOp_apply, bellmanActionVal_def]
    let act := A.embedAction ϒ (d s)
    let p : Fin 4 → PMF GadgetVertex := fun i ↦ gadgetTransition (s i) (act i)
    change example4OptVal R₁ R₂ R₃ R₄ δ γ ϒ s ≤
      (gadgetReward R₁ δ (s 0) (act 0) + gadgetReward R₂ δ (s 1) (act 1) +
        gadgetReward R₃ δ (s 2) (act 2) + example3R4 R₄ s) +
        γ * ∑ s', (piPMF p s').toReal * example4OptVal R₁ R₂ R₃ R₄ δ γ ϒ s'
    rw [sum_toReal_piPMF_example4OptVal, example3R4_eq_mul_indC, hdist]
    have hact_mem : ∀ i : Fin 4, act i = if i ∈ ϒ then optGadgetAct (s i) else 0 := fun i ↦ by
      by_cases hi : i ∈ ϒ
      · simp [act, d, hi]
      · simp [act, hi]; rfl
    have hact_dec : ∀ i : Fin 4,
        act i = if decide (i ∈ ϒ) then optGadgetAct (s i) else 0 := fun i ↦ by
      simpa using hact_mem i
    have hc0 := (hact_mem 0) ▸ gadget_bellman_eq_if (R := R₁) (δ := δ) hγ₁ 0 (s 0)
    have hc1 := (hact_mem 1) ▸ gadget_bellman_eq_if (R := R₂) (δ := δ) hγ₁ 1 (s 1)
    have hc2 := (hact_mem 2) ▸ gadget_bellman_eq_if (R := R₃) (δ := δ) hγ₁ 2 (s 2)
    have hi1 : (∑ u, (p 1 u).toReal * gadgetIndC u) =
        gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) (s 1) := by
      dsimp only [p]; rw [hact_dec 1]; exact sum_gadgetTransition_indC_eq _ _
    have hi2 : (∑ v, (p 2 v).toReal * gadgetIndC v) =
        gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) (s 2) := by
      dsimp only [p]; rw [hact_dec 2]; exact sum_gadgetTransition_indC_eq _ _
    have hr1 : (∑ u, (p 1 u).toReal * gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) u) =
        gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) (s 1) := by
      dsimp only [p]; rw [hact_dec 1]; exact sum_gadgetTransition_reachC_eq _ _
    have hr2 : (∑ v, (p 2 v).toReal * gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) v) =
        gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) (s 2) := by
      dsimp only [p]; rw [hact_dec 2]; exact sum_gadgetTransition_reachC_eq _ _
    rw [hi1, hi2, hr1, hr2]
    have hR4_eq : R₄ * (gadgetIndC (s 1) * gadgetIndC (s 2)) +
        γ * (R₄ * (gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) (s 1) *
          gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) (s 2) +
          (γ / (1 - γ)) * (gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) (s 1) *
            gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) (s 2)))) =
        R₄ * (gadgetIndC (s 1) * gadgetIndC (s 2) +
          (γ / (1 - γ)) * gadgetReachC (decide ((1 : Fin 4) ∈ ϒ)) (s 1) *
            gadgetReachC (decide ((2 : Fin 4) ∈ ϒ)) (s 2)) := by field_simp; ring
    dsimp only [example4OptVal, p] at *; simp only [mul_add] at *; linarith

/-- Closed-form optimal return of `example4ActuatorProblem` for every actuator subset `ϒ` under
`0 ≤ R₁, R₂, R₃, R₄, δ` and `0 ≤ γ < 1` (requiring no `γ * R₄ ≤ δ * R₃` condition). -/
theorem example4_optReturn_eq_of_subset {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ϒ : Finset (Fin 4)} :
    (example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optReturn ϒ =
      ((if (0 : Fin 4) ∈ ϒ then R₁ else 0) + (if (1 : Fin 4) ∈ ϒ then R₂ else 0) +
        (if (2 : Fin 4) ∈ ϒ then R₃ else 0) +
        (if (1 : Fin 4) ∈ ϒ ∧ (2 : Fin 4) ∈ ϒ then γ * R₄ else 0)) / (1 - γ) := by
  let A := example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁
  change A.optReturn ϒ = _
  rw [A.optReturn_eq_optValue ϒ,
    example4_optValue_eq hR₁ hR₂ hR₃ hR₄ hδ hγ₀ hγ₁ ϒ]
  change example4OptVal R₁ R₂ R₃ R₄ δ γ ϒ (fun _ ↦ .A) = _
  dsimp only [example4OptVal]
  by_cases h0 : (0 : Fin 4) ∈ ϒ <;> by_cases h1 : (1 : Fin 4) ∈ ϒ <;>
    by_cases h2 : (2 : Fin 4) ∈ ϒ <;>
    simp [h0, h1, h2] <;> ring

/-- Closed-form optimal return of `example4ActuatorProblemLiteral` (`Eq. (6)` omitting `R₃`) for
every actuator subset `ϒ` under `0 ≤ R₁, R₂, R₄, δ` and `0 ≤ γ < 1`. -/
theorem example4Literal_optReturn_eq_of_subset {R₁ R₂ R₄ δ γ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ϒ : Finset (Fin 4)} :
    (example4ActuatorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁).optReturn ϒ =
      ((if (0 : Fin 4) ∈ ϒ then R₁ else 0) + (if (1 : Fin 4) ∈ ϒ then R₂ else 0) +
        (if (1 : Fin 4) ∈ ϒ ∧ (2 : Fin 4) ∈ ϒ then γ * R₄ else 0)) / (1 - γ) := by
  simpa [example4ActuatorProblemLiteral] using
    example4_optReturn_eq_of_subset hR₁ hR₂ le_rfl hR₄ hδ hγ₀ hγ₁ (ϒ := ϒ)

/-! ### Part 3: `Proposition \ref{prop:2}` and `Remark 3` (Repaired and Literal) -/

/-- Exact optimal returns for all seven feasible actuator subsets of `example4ActuatorProblem`. -/
theorem example4_feasible_optReturns {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    let A := example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁
    A.optReturn ∅ = 0 ∧ A.optReturn {0} = R₁ / (1 - γ) ∧ A.optReturn {1} = R₂ / (1 - γ) ∧
      A.optReturn {2} = R₃ / (1 - γ) ∧ A.optReturn {0, 1} = (R₁ + R₂) / (1 - γ) ∧
      A.optReturn {0, 2} = (R₁ + R₃) / (1 - γ) ∧
      A.optReturn {1, 2} = (R₂ + R₃ + γ * R₄) / (1 - γ) := by
  have h := fun ϒ ↦ example4_optReturn_eq_of_subset hR₁ hR₂ hR₃ hR₄ hδ hγ₀ hγ₁ (ϒ := ϒ)
  exact ⟨(h ∅).trans (by simp), (h {0}).trans (by simp), (h {1}).trans (by simp),
    (h {2}).trans (by simp), (h {0, 1}).trans (by simp),
    (h {0, 2}).trans (by simp), (h {1, 2}).trans (by simp)⟩

/-- Exact optimal returns for all seven feasible actuator subsets of
`example4ActuatorProblemLiteral`. -/
theorem example4Literal_feasible_optReturns {R₁ R₂ R₄ δ γ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    let A := example4ActuatorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁
    A.optReturn ∅ = 0 ∧ A.optReturn {0} = R₁ / (1 - γ) ∧ A.optReturn {1} = R₂ / (1 - γ) ∧
      A.optReturn {2} = 0 ∧ A.optReturn {0, 1} = (R₁ + R₂) / (1 - γ) ∧
      A.optReturn {0, 2} = R₁ / (1 - γ) ∧
      A.optReturn {1, 2} = (R₂ + γ * R₄) / (1 - γ) := by
  obtain ⟨he, h0, h1, h2, h01, h02, h12⟩ :=
    example4_feasible_optReturns hR₁ hR₂ le_rfl hR₄ hδ hγ₀ hγ₁
  refine ⟨he, h0, h1, ?_, h01, ?_, ?_⟩
  · simpa [example4ActuatorProblemLiteral] using h2
  · simpa [example4ActuatorProblemLiteral] using h02
  · simpa [example4ActuatorProblemLiteral] using h12

private lemma example4_greedySelect_eq_of_nonneg {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₃ : 0 ≤ R₃) (hR₃₂ : R₃ < R₂) (hR₂₁ : R₂ < R₁) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    greedySelect (example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optReturn {0, 1, 2} 2 =
      {0, 1} := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  obtain ⟨_, h0, h1, h2, h01, h02, _⟩ :=
    example4_feasible_optReturns (hR₃.trans (hR₃₂.trans hR₂₁).le) (hR₃.trans hR₃₂.le)
      hR₃ hR₄ hδ hγ₀ hγ₁
  refine greedySelect_fin4_two_eq_zero_one _ ?_ ?_ ?_
  · rw [h1, h0]; exact div_lt_div_of_pos_right hR₂₁ h1γ
  · rw [h2, h0]; exact div_lt_div_of_pos_right (hR₃₂.trans hR₂₁) h1γ
  · rw [h02, h01]; exact div_lt_div_of_pos_right (by linarith) h1γ

/-- Myopic greedy actuator selection over `{0, 1, 2}` with budget `2` selects `{0, 1}` on
`example4ActuatorProblem`. -/
theorem example4_greedySelect_eq {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₃ : 0 < R₃) (hR₃₂ : R₃ < R₂) (hR₂₁ : R₂ < R₁) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    greedySelect (example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optReturn {0, 1, 2} 2 =
      {0, 1} :=
  example4_greedySelect_eq_of_nonneg hR₃.le hR₃₂ hR₂₁ hR₄ hδ hγ₀ hγ₁

/-- Myopic greedy actuator selection over `{0, 1, 2}` with budget `2` selects `{0, 1}` on
`example4ActuatorProblemLiteral`. -/
theorem example4Literal_greedySelect_eq {R₁ R₂ R₄ δ γ : ℝ}
    (hR₂ : 0 < R₂) (hR₂₁ : R₂ < R₁) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    greedySelect (example4ActuatorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁).optReturn {0, 1, 2} 2 =
      {0, 1} :=
  example4_greedySelect_eq_of_nonneg le_rfl hR₂ hR₂₁ hR₄ hδ hγ₀ hγ₁

private lemma example4_optBudgetedReturn_eq_of_nonneg {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₃ : 0 ≤ R₃) (hR₃₂ : R₃ < R₂) (hR₂₁ : R₂ < R₁) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hopt : R₁ ≤ R₃ + γ * R₄) :
    (example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optBudgetedReturn =
      (R₂ + R₃ + γ * R₄) / (1 - γ) := by
  let A := example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  obtain ⟨he, h0, h1, h2, h01, h02, h12⟩ :=
    example4_feasible_optReturns (hR₃.trans (hR₃₂.trans hR₂₁).le) (hR₃.trans hR₃₂.le)
      hR₃ hR₄ hδ hγ₀ hγ₁
  refine le_antisymm ((A.optBudgetedReturn_le_iff _).mpr fun ϒ hϒ ↦ ?_)
    (h12 ▸ A.optReturn_le_optBudgetedReturn
      (by
        rw [example4ActuatorProblem_isFeasible_iff]
        exact ⟨(by decide : ({1, 2} : Finset (Fin 4)) ⊆ {0, 1, 2}),
          (by decide : ({1, 2} : Finset (Fin 4)).card ≤ 2)⟩))
  rw [example4ActuatorProblem_isFeasible_iff, subset_zero_one_two_card_le_two_iff] at hϒ
  have hγR₄ : 0 ≤ γ * R₄ := mul_nonneg hγ₀ hR₄
  rcases hϒ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [he]; exact div_nonneg (by linarith) h1γ.le
  · rw [h0, div_le_div_iff_of_pos_right h1γ]; linarith
  · rw [h1, div_le_div_iff_of_pos_right h1γ]; linarith
  · rw [h2, div_le_div_iff_of_pos_right h1γ]; linarith
  · rw [h01, div_le_div_iff_of_pos_right h1γ]; linarith
  · rw [h02, div_le_div_iff_of_pos_right h1γ]; linarith
  · rw [h12]

/-- When `R₁ ≤ R₃ + γ * R₄`, `optBudgetedReturn` of `example4ActuatorProblem` equals
`(R₂ + R₃ + γ * R₄) / (1 - γ)`. -/
theorem example4_optBudgetedReturn_eq {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₃ : 0 < R₃) (hR₃₂ : R₃ < R₂) (hR₂₁ : R₂ < R₁) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hopt : R₁ ≤ R₃ + γ * R₄) :
    (example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optBudgetedReturn =
      (R₂ + R₃ + γ * R₄) / (1 - γ) :=
  example4_optBudgetedReturn_eq_of_nonneg hR₃.le hR₃₂ hR₂₁ hR₄ hδ hγ₀ hγ₁ hopt

/-- When `R₁ ≤ γ * R₄`, `optBudgetedReturn` of `example4ActuatorProblemLiteral` equals
`(R₂ + γ * R₄) / (1 - γ)`. -/
theorem example4Literal_optBudgetedReturn_eq {R₁ R₂ R₄ δ γ : ℝ}
    (hR₂ : 0 < R₂) (hR₂₁ : R₂ < R₁) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hopt : R₁ ≤ γ * R₄) :
    (example4ActuatorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁).optBudgetedReturn =
      (R₂ + γ * R₄) / (1 - γ) := by
  simpa [example4ActuatorProblemLiteral] using
    example4_optBudgetedReturn_eq_of_nonneg le_rfl hR₂ hR₂₁ hR₄ hδ hγ₀ hγ₁ (by simpa using hopt)

private lemma example4_greedyRatioActuator_eq_of_nonneg {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₃ : 0 ≤ R₃) (hR₃₂ : R₃ < R₂) (hR₂₁ : R₂ < R₁) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hopt : R₁ ≤ R₃ + γ * R₄) :
    greedyRatioActuator (example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁) =
      (R₁ + R₂) / (R₂ + R₃ + γ * R₄) := by
  obtain ⟨_, _, _, _, h01, _, _⟩ :=
    example4_feasible_optReturns (hR₃.trans (hR₃₂.trans hR₂₁).le) (hR₃.trans hR₃₂.le)
      hR₃ hR₄ hδ hγ₀ hγ₁
  rw [greedyRatioActuator_example4,
    example4_greedySelect_eq_of_nonneg hR₃ hR₃₂ hR₂₁ hR₄ hδ hγ₀ hγ₁,
    example4_optBudgetedReturn_eq_of_nonneg hR₃ hR₃₂ hR₂₁ hR₄ hδ hγ₀ hγ₁ hopt, h01,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr hγ₁.ne')]

/-- Exact formula `(R₁ + R₂) / (R₂ + R₃ + γ * R₄)` for `greedyRatioActuator` on
`example4ActuatorProblem`. -/
theorem example4_greedyRatioActuator_eq {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₃ : 0 < R₃) (hR₃₂ : R₃ < R₂) (hR₂₁ : R₂ < R₁) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hopt : R₁ ≤ R₃ + γ * R₄) :
    greedyRatioActuator (example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁) =
      (R₁ + R₂) / (R₂ + R₃ + γ * R₄) :=
  example4_greedyRatioActuator_eq_of_nonneg hR₃.le hR₃₂ hR₂₁ hR₄ hδ hγ₀ hγ₁ hopt

/-- Exact formula `(R₁ + R₂) / (R₂ + γ * R₄)` for `greedyRatioActuator` on
`example4ActuatorProblemLiteral`. -/
theorem example4Literal_greedyRatioActuator_eq {R₁ R₂ R₄ δ γ : ℝ}
    (hR₂ : 0 < R₂) (hR₂₁ : R₂ < R₁) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hopt : R₁ ≤ γ * R₄) :
    greedyRatioActuator (example4ActuatorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁) =
      (R₁ + R₂) / (R₂ + γ * R₄) := by
  simpa [example4ActuatorProblemLiteral] using
    example4_greedyRatioActuator_eq_of_nonneg le_rfl hR₂ hR₂₁ hR₄ hδ hγ₀ hγ₁ (by simpa using hopt)

private lemma proposition2_greedy_actuator_ratio_tendsto_zero_of_nonneg {R₂ R₃ δ γ : ℝ}
    (hR₃ : 0 ≤ R₃) (hR₃₂ : R₃ < R₂) (hδ : 0 ≤ δ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    Tendsto
      (fun p : ℝ × ℝ ↦ greedyRatioActuator
        (example4ActuatorProblem (R₂ + p.2) R₂ R₃ (p.1 * R₂) δ γ hγ₀.le hγ₁))
      (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hR₂ : 0 < R₂ := hR₃.trans_lt hR₃₂
  have hγR₂ : 0 < γ * R₂ := mul_pos hγ₀ hR₂
  have htend_num :
      Tendsto (fun p : ℝ × ℝ ↦ 2 * R₂ + p.2) (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (2 * R₂)) := by
    have h := (tendsto_const_nhds (x := 2 * R₂)).add
      ((tendsto_snd (f := (atTop : Filter ℝ)) (g := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds)
    rw [add_zero] at h
    exact h
  have htend_mul : Tendsto (fun h : ℝ ↦ γ * (h * R₂)) atTop atTop :=
    (Filter.Tendsto.atTop_mul_const hγR₂ tendsto_id).congr fun _ ↦ by dsimp; ring
  have htend_den_atTop : Tendsto (fun h : ℝ ↦ R₂ + R₃ + γ * (h * R₂)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (R₂ + R₃) htend_mul
  have htend_alg :
      Tendsto (fun p : ℝ × ℝ ↦ (2 * R₂ + p.2) / (R₂ + R₃ + γ * (p.1 * R₂)))
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [div_eq_mul_inv] using
      htend_num.mul ((tendsto_inv_atTop_zero.comp htend_den_atTop).comp tendsto_fst)
  refine htend_alg.congr' ?_
  filter_upwards [Filter.prod_mem_prod (Filter.Ici_mem_atTop (max 2 ((2 * R₂) / (γ * R₂))))
    (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hR₂)))] with
    ⟨h, c⟩ ⟨hh, hc0, hcR₂⟩
  dsimp only at hh hc0 hcR₂ ⊢
  rw [Set.mem_Ici] at hh; rw [Set.mem_Ioi] at hc0; rw [Set.mem_Iio] at hcR₂
  have hh2 : 2 ≤ h := (le_max_left _ _).trans hh
  have hR₄_nn : 0 ≤ h * R₂ := mul_nonneg (by linarith) hR₂.le
  have hopt : R₂ + c ≤ R₃ + γ * (h * R₂) := by
    have hmul := (div_le_iff₀ hγR₂).mp ((le_max_right _ _).trans hh); nlinarith
  rw [example4_greedyRatioActuator_eq_of_nonneg hR₃ hR₃₂ (by linarith) hR₄_nn hδ
    hγ₀.le hγ₁ hopt]
  ring

/-- `Proposition \ref{prop:2}` (`arXiv:2407.07310v3`, Appendix C.2, lines 682–686):
for `example4ActuatorProblem`, the greedy approximation ratio `r_gre(ϒ) = V^gre_ϒ / V^opt_ϒ`
satisfies `lim_{h → ∞, c → 0⁺} r_gre(ϒ) = 0`, where `h = R₄ / R₂` and `R₁ = R₂ + c`. -/
theorem proposition2_greedy_actuator_ratio_tendsto_zero {R₂ R₃ δ γ : ℝ}
    (hR₃ : 0 < R₃) (hR₃₂ : R₃ < R₂) (hδ : 0 ≤ δ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    Tendsto
      (fun p : ℝ × ℝ ↦ greedyRatioActuator
        (example4ActuatorProblem (R₂ + p.2) R₂ R₃ (p.1 * R₂) δ γ hγ₀.le hγ₁))
      (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
  proposition2_greedy_actuator_ratio_tendsto_zero_of_nonneg hR₃.le hR₃₂ hδ hγ₀ hγ₁

/-- Literal `Proposition \ref{prop:2}` on `example4ActuatorProblemLiteral` (`Eq. (6)` omitting
`R₃`): unlike sensor selection (`Example 3`), actuator selection prevents gambling on unselected
coordinates, so `lim_{h → ∞, c → 0⁺} r_gre(ϒ) = 0` holds literally even when `R₃ = 0`. -/
theorem proposition2_literal_greedy_actuator_ratio_tendsto_zero {R₂ δ γ : ℝ}
    (hR₂ : 0 < R₂) (hδ : 0 ≤ δ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    Tendsto
      (fun p : ℝ × ℝ ↦ greedyRatioActuator
        (example4ActuatorProblemLiteral (R₂ + p.2) R₂ (p.1 * R₂) δ γ hγ₀.le hγ₁))
      (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
  proposition2_greedy_actuator_ratio_tendsto_zero_of_nonneg le_rfl hR₂ hδ hγ₀ hγ₁

/-- `Remark 3` (`arXiv:2407.07310v3`, Appendix C.2, lines 691–693):
the optimal actuator selection value function `ϒ ↦ V*_ϒ` on `example4ActuatorProblem` is not
submodular (witnessed by `{1}` and `{2}`). -/
theorem example4_not_isSubmodular {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) (hR₄ : 0 < R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ¬ TauCeti.IsSubmodular (example4ActuatorProblem R₁ R₂ R₃ R₄ δ γ hγ₀.le hγ₁).optReturn := by
  intro hsub
  obtain ⟨he, _, h1, h2, _, _, h12⟩ :=
    example4_feasible_optReturns hR₁ hR₂ hR₃ hR₄.le hδ hγ₀.le hγ₁
  have hineq := hsub.apply ({1} : Finset (Fin 4)) ({2} : Finset (Fin 4))
  rw [show (({1} : Finset (Fin 4)) ⊔ {2}) = {1, 2} by decide,
    show (({1} : Finset (Fin 4)) ⊓ {2}) = ∅ by decide, h12, he, h1, h2] at hineq
  have hpos : 0 < γ * R₄ / (1 - γ) := div_pos (mul_pos hγ₀ hR₄) (sub_pos.mpr hγ₁)
  linarith [show R₂ / (1 - γ) + R₃ / (1 - γ) + γ * R₄ / (1 - γ) =
    (R₂ + R₃ + γ * R₄) / (1 - γ) by ring]

/-- Literal `Remark 3` on `example4ActuatorProblemLiteral` (`Eq. (6)` omitting `R₃`):
the optimal actuator selection value function is not submodular even when `R₃ = 0`. -/
theorem example4Literal_not_isSubmodular {R₁ R₂ R₄ δ γ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₄ : 0 < R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ¬ TauCeti.IsSubmodular (example4ActuatorProblemLiteral R₁ R₂ R₄ δ γ hγ₀.le hγ₁).optReturn :=
  example4_not_isSubmodular hR₁ hR₂ le_rfl hR₄ hδ hγ₀ hγ₁

end Papers.arxiv_2407_07310
