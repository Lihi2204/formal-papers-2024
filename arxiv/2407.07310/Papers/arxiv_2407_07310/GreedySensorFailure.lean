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

public import Papers.arxiv_2407_07310.Example1SensorLemma
public import Papers.arxiv_2407_07310.UnobservedSlackBounds
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.Prod
import Mathlib.Tactic.FinCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Myopic Greedy Selection and Failure of Greedy Sensor Selection (`Algorithm 1`, `Prop. 1`)

Formalizes Section 4 and Appendix C.1 (`lines 413–432 and 617–670`) of `arXiv:2407.07310v3`:

* **Myopic Greedy Selection (`Algorithm \ref{alg:1}`)**: `greedyStep`, `greedySelect` (`M` steps,
  `while k < M`), `greedyLoopLiteral` (`M + 1` steps, `while k ≤ M` from `k = 0`), and
  Formalization Note 3 theorem `greedyLoopLiteral_exceeds_budget`.
* **Four-Variable Synergy fMDP (`Example 3`) & Formalization Note 4**: `example3R4`,
  `example3SensorProblem` (4-term reward), `example3SensorProblemLiteral` (literal `Eq. (6)`
  omitting `R₃`), and counterexamples `example3_literal_ratio_ge_half` /
  `example3_literal_counterexample`.
* **`Proposition \ref{prop:1}` & `Remark 2`**: `example3_feasible_optReturns`,
  `example3_greedySelect_eq`, `proposition1_greedy_sensor_ratio_tendsto_zero`, and
  `example3_not_isSubmodular`.

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 4 and Appendix C.1,
  lines 413–432 and 617–670).

## Formalization notes

* `Algorithm \ref{alg:1}` (`main.tex:421–429`) loops `while k ≤ M` from `k = 0` (`M + 1` steps),
  violating uniform-cost budget `M` when `M < |X|` (`greedyLoopLiteral_exceeds_budget`).
* `Example 3` `Eq. (6)` (`eq:greedy_value`, `main.tex:638–640`) omits `R₃(s₃, a₃)`, allowing
  penalty-free gambling on `s₃` with `r_gre ≥ 1 / 2` (`example3_literal_counterexample`,
  `example3_literal_ratio_ge_half`).
-/

@[expose] public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory

/-! ### Part 1: Myopic Greedy Selection (`Algorithm 1`) -/

/-- One myopic greedy step over candidate set `X` from selection `Y`: inserts the least element of
`X \ Y` maximizing `f (insert i Y)` when `X \ Y` is nonempty, and returns `Y` otherwise. -/
noncomputable def greedyStep {α : Type*} [LinearOrder α] (f : Finset α → ℝ)
    (X Y : Finset α) : Finset α := by
  classical
  exact if h : (X \ Y).Nonempty then
    let Mval : ℝ := (X \ Y).sup' h fun i ↦ f (insert i Y)
    let maximizers : Finset α := (X \ Y).filter fun i ↦ f (insert i Y) = Mval
    have hmax : maximizers.Nonempty := by
      obtain ⟨i₀, hi₀, hi₀_eq⟩ := (X \ Y).exists_mem_eq_sup' h fun i ↦ f (insert i Y)
      exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hi₀_eq.symm⟩⟩
    insert (maximizers.min' hmax) Y
  else Y

lemma greedyStep_of_sdiff_not_nonempty {α : Type*} [LinearOrder α] (f : Finset α → ℝ)
    {X Y : Finset α} (h : ¬ (X \ Y).Nonempty) : greedyStep f X Y = Y := by
  classical simp [greedyStep, h]

/-- When `X \ Y` is nonempty, `greedyStep` inserts the least maximizer of `f (insert i Y)`. -/
theorem exists_mem_sdiff_greedyStep_eq_insert {α : Type*} [LinearOrder α] (f : Finset α → ℝ)
    {X Y : Finset α} (h : (X \ Y).Nonempty) :
    ∃ j ∈ X \ Y, greedyStep f X Y = insert j Y ∧
      (∀ i ∈ X \ Y, f (insert i Y) ≤ f (insert j Y)) ∧
      (∀ i ∈ X \ Y, f (insert j Y) ≤ f (insert i Y) → j ≤ i) := by
  classical
  let Mval : ℝ := (X \ Y).sup' h fun i ↦ f (insert i Y)
  let maximizers : Finset α := (X \ Y).filter fun i ↦ f (insert i Y) = Mval
  have hmax : maximizers.Nonempty := by
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := (X \ Y).exists_mem_eq_sup' h fun i ↦ f (insert i Y)
    exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hi₀_eq.symm⟩⟩
  let j := maximizers.min' hmax
  obtain ⟨hj_sdiff, hj_val⟩ := Finset.mem_filter.mp (Finset.min'_mem maximizers hmax)
  refine ⟨j, hj_sdiff, by simp [greedyStep, h, Mval, maximizers, j], fun i hi ↦ ?_,
    fun i hi hle ↦ ?_⟩
  · rw [hj_val]; exact Finset.le_sup' (fun k ↦ f (insert k Y)) hi
  · exact Finset.min'_le maximizers i (Finset.mem_filter.mpr ⟨hi,
      le_antisymm (Finset.le_sup' (fun k ↦ f (insert k Y)) hi) (hj_val ▸ hle)⟩)

/-- Tie-breaking independence when `j ∈ X \ Y` strictly dominates all other candidates. -/
theorem greedyStep_eq_insert_of_unique_max {α : Type*} [LinearOrder α] (f : Finset α → ℝ)
    {X Y : Finset α} {j : α} (hj : j ∈ X \ Y)
    (hdom : ∀ i ∈ X \ Y, i ≠ j → f (insert i Y) < f (insert j Y)) :
    greedyStep f X Y = insert j Y := by
  obtain ⟨k, hk_mem, hk_eq, hk_max, _⟩ := exists_mem_sdiff_greedyStep_eq_insert f ⟨j, hj⟩
  have hkj : k = j := by by_contra hne; exact (hdom k hk_mem hne).not_ge (hk_max j hj)
  rw [hk_eq, hkj]

/-- Repaired `M`-step myopic greedy selection (`while k < M` from `k = 0`, `Y = ∅`). -/
noncomputable def greedySelect {α : Type*} [LinearOrder α] (f : Finset α → ℝ)
    (X : Finset α) (M : ℕ) : Finset α := (greedyStep f X)^[M] ∅

lemma greedySelect_def {α : Type*} [LinearOrder α] (f : Finset α → ℝ)
    (X : Finset α) (M : ℕ) : greedySelect f X M = (greedyStep f X)^[M] ∅ := rfl

@[simp, grind =]
lemma greedySelect_zero {α : Type*} [LinearOrder α] (f : Finset α → ℝ) (X : Finset α) :
    greedySelect f X 0 = ∅ := rfl

lemma greedySelect_succ {α : Type*} [LinearOrder α] (f : Finset α → ℝ)
    (X : Finset α) (M : ℕ) :
    greedySelect f X (M + 1) = greedyStep f X (greedySelect f X M) :=
  Function.iterate_succ_apply' (greedyStep f X) M ∅

/-- Literal `(M + 1)`-step greedy loop (`while k ≤ M` from `k = 0`, `Y = ∅`). -/
noncomputable def greedyLoopLiteral {α : Type*} [LinearOrder α] (f : Finset α → ℝ)
    (X : Finset α) (M : ℕ) : Finset α := (greedyStep f X)^[M + 1] ∅

lemma greedyLoopLiteral_def {α : Type*} [LinearOrder α] (f : Finset α → ℝ)
    (X : Finset α) (M : ℕ) : greedyLoopLiteral f X M = (greedyStep f X)^[M + 1] ∅ := rfl

private lemma greedyStep_iterate_subset_and_card {α : Type*} [LinearOrder α]
    (f : Finset α → ℝ) (X : Finset α) :
    ∀ k : ℕ, (greedyStep f X)^[k] ∅ ⊆ X ∧ ((greedyStep f X)^[k] ∅).card = min k X.card
  | 0 => ⟨Finset.empty_subset X, by simp⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hsub, hcard⟩ := greedyStep_iterate_subset_and_card f X k
    set Y := (greedyStep f X)^[k] ∅
    by_cases hk : k < X.card
    · obtain ⟨j, hj, hstep, _, _⟩ := exists_mem_sdiff_greedyStep_eq_insert f
        (Finset.sdiff_nonempty.mpr fun hXY ↦ (by omega : Y.card < X.card).not_ge
          (Finset.card_le_card hXY))
      obtain ⟨hjX, hjY⟩ := Finset.mem_sdiff.mp hj
      rw [hstep]
      exact ⟨Finset.insert_subset_iff.mpr ⟨hjX, hsub⟩,
        by rw [Finset.card_insert_of_notMem hjY]; omega⟩
    · have hY_eq : Y = X := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [greedyStep_of_sdiff_not_nonempty f (by simp [hY_eq]), hY_eq]
      exact ⟨Finset.Subset.rfl, by omega⟩

/-- Every `greedySelect` output is a subset of `X`. -/
theorem greedySelect_subset {α : Type*} [LinearOrder α] (f : Finset α → ℝ)
    (X : Finset α) (M : ℕ) : greedySelect f X M ⊆ X :=
  (greedyStep_iterate_subset_and_card f X M).1

/-- Exact cardinality `min M X.card` of `greedySelect f X M`. -/
@[simp]
theorem greedySelect_card {α : Type*} [LinearOrder α] (f : Finset α → ℝ)
    (X : Finset α) (M : ℕ) : (greedySelect f X M).card = min M X.card :=
  (greedyStep_iterate_subset_and_card f X M).2

/-- Budget bound `(greedySelect f X M).card ≤ M`. -/
theorem greedySelect_card_le {α : Type*} [LinearOrder α] (f : Finset α → ℝ)
    (X : Finset α) (M : ℕ) : (greedySelect f X M).card ≤ M := by
  rw [greedySelect_card]; exact Nat.min_le_left M X.card

/-- When `M < X.card`, `greedyLoopLiteral` selects `M + 1 > M` elements. -/
theorem greedyLoopLiteral_exceeds_budget {α : Type*} [LinearOrder α] (f : Finset α → ℝ)
    (X : Finset α) {M : ℕ} (hM : M < X.card) :
    (greedyLoopLiteral f X M).card = M + 1 ∧ M < (greedyLoopLiteral f X M).card := by
  rw [greedyLoopLiteral_def, (greedyStep_iterate_subset_and_card f X (M + 1)).2,
    Nat.min_eq_left (Nat.succ_le_of_lt hM)]
  exact ⟨rfl, Nat.lt_succ_self M⟩

/-- Two-step greedy selection over `{0, 1, 2} ⊆ Fin 4` yields `{0, 1}` when `{0}` dominates `{1}`,
`{2}` and `{0, 1}` dominates `{0, 2}`. -/
theorem greedySelect_fin4_two_eq_zero_one (f : Finset (Fin 4) → ℝ)
    (h10 : f {1} < f {0}) (h20 : f {2} < f {0}) (h02 : f {0, 2} < f {0, 1}) :
    greedySelect f {0, 1, 2} 2 = {0, 1} := by
  rw [greedySelect_succ, greedySelect_succ, greedySelect_zero]
  have h1 : greedyStep f {0, 1, 2} ∅ = {0} := by
    refine greedyStep_eq_insert_of_unique_max f (j := 0)
      (by decide : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) \ ∅) fun i hi hne ↦ ?_
    fin_cases i <;> [exact absurd rfl hne; simpa using h10; simpa using h20; simp at hi]
  have h2 : greedyStep f {0, 1, 2} {0} = insert 1 {0} := by
    refine greedyStep_eq_insert_of_unique_max f (j := 1)
      (by decide : (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) \ {0}) fun i hi hne ↦ ?_
    have hi2 : i = 2 := by fin_cases i <;> [simp at hi; exact absurd rfl hne; rfl; simp at hi]
    subst hi2
    rwa [show (insert (2 : Fin 4) {0} : Finset (Fin 4)) = {0, 2} by decide,
      show (insert (1 : Fin 4) {0} : Finset (Fin 4)) = {0, 1} by decide]
  rw [h1, h2]; decide

/-! ### Part 2: Four-Variable Synergy fMDP (`Example 3`) and Cost Feasibility -/

/-- Bitwise Boolean AND of two 4-bit state encodings equals `fourBitC` iff both states are `.C`. -/
@[simp]
theorem bitVec_and_eq_fourBitC_iff (u v : GadgetVertex) :
    (fun b ↦ u.bitVec b && v.bitVec b) = fourBitC ↔ (u = .C ∧ v = .C) := by
  rw [funext_iff]; revert u v; decide

/-- Synergy reward on coordinates `1` and `2` paying `R₄` iff `s 1 = .C ∧ s 2 = .C`. -/
def example3R4 (R₄ : ℝ) (s : Fin 4 → GadgetVertex) : ℝ :=
  if (fun b ↦ (s 1).bitVec b && (s 2).bitVec b) = fourBitC then R₄ else 0

lemma example3R4_def (R₄ : ℝ) (s : Fin 4 → GadgetVertex) :
    example3R4 R₄ s =
      if (fun b ↦ (s 1).bitVec b && (s 2).bitVec b) = fourBitC then R₄ else 0 := rfl

@[simp, grind =]
theorem example3R4_apply (R₄ : ℝ) (s : Fin 4 → GadgetVertex) :
    example3R4 R₄ s = if s 1 = .C ∧ s 2 = .C then R₄ else 0 := by
  simp only [example3R4_def, bitVec_and_eq_fourBitC_iff]

/-- Four-slot cost vector `![1, 1, 1, 3]` used with budget `2`. -/
def example3Cost : Fin 4 → ℝ := ![1, 1, 1, 3]

@[simp, grind =] lemma example3Cost_zero : example3Cost 0 = 1 := rfl
@[simp, grind =] lemma example3Cost_one : example3Cost 1 = 1 := rfl
@[simp, grind =] lemma example3Cost_two : example3Cost 2 = 1 := rfl
@[simp, grind =] lemma example3Cost_three : example3Cost 3 = 3 := rfl

lemma example3Cost_nonneg (k : Fin 4) : 0 ≤ example3Cost k := by
  fin_cases k <;> simp

/-- `∑ k ∈ Γ, example3Cost k ≤ 2` holds iff `Γ ⊆ {0, 1, 2}` and `Γ.card ≤ 2`. -/
theorem sum_example3Cost_le_two_iff (Γ : Finset (Fin 4)) :
    (∑ k ∈ Γ, example3Cost k ≤ 2) ↔ (Γ ⊆ {0, 1, 2} ∧ Γ.card ≤ 2) := by
  constructor
  · intro hle
    have hnot3 : (3 : Fin 4) ∉ Γ := fun h3 ↦ by
      have hs := Finset.single_le_sum (fun k _ ↦ example3Cost_nonneg k) h3
      rw [example3Cost_three] at hs; linarith
    have hsub : Γ ⊆ {0, 1, 2} := fun k hk ↦ by
      fin_cases k <;> [decide; decide; decide; exact absurd hk hnot3]
    have h1 : ∀ k ∈ Γ, example3Cost k = 1 := fun k hk ↦ by
      have hk' := hsub hk; fin_cases k <;> simp at hk' ⊢
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one] at hle
    exact ⟨hsub, by exact_mod_cast hle⟩
  · rintro ⟨hsub, hcard⟩
    have h1 : ∀ k ∈ Γ, example3Cost k = 1 := fun k hk ↦ by
      have hk' := hsub hk; fin_cases k <;> simp at hk' ⊢
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard

lemma subset_zero_one_two_card_le_two_iff (Γ : Finset (Fin 4)) :
    (Γ ⊆ {0, 1, 2} ∧ Γ.card ≤ 2) ↔
      Γ = ∅ ∨ Γ = {0} ∨ Γ = {1} ∨ Γ = {2} ∨ Γ = {0, 1} ∨ Γ = {0, 2} ∨ Γ = {1, 2} := by
  revert Γ; decide

lemma floor_two_real : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num

/-- Four-variable factored MDP on `Fin 4 → GadgetVertex` and `Fin 4 → Fin 3` with independent
`gadgetTransition` coordinates, initial belief `piPMF (fun _ ↦ halfAB)`, and custom reward. -/
noncomputable abbrev example3FactoredMDPWithReward
    (rew : (Fin 4 → GadgetVertex) → (Fin 4 → Fin 3) → ℝ)
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : FactoredMDP where
  numStateVars := 4; StateVar := fun _ ↦ GadgetVertex
  instFintypeStateVar := fun _ ↦ inferInstance; instNonemptyStateVar := fun _ ↦ inferInstance
  numActionVars := 4; ActionVar := fun _ ↦ Fin 3
  instFintypeActionVar := fun _ ↦ inferInstance; instNonemptyActionVar := fun _ ↦ inferInstance
  transition := fun s a ↦ piPMF fun i : Fin 4 ↦ gadgetTransition (s i) (a i)
  reward := rew; discount := γ; discount_nonneg := hγ₀; discount_lt_one := hγ₁
  initialBelief := piPMF fun _ : Fin 4 ↦ halfAB

/-- Underlying 4-variable factored MDP with 4-term reward `R₁ + R₂ + R₃ + R₄`. -/
noncomputable abbrev example3FactoredMDP (R₁ R₂ R₃ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : FactoredMDP :=
  example3FactoredMDPWithReward (fun s a ↦ gadgetReward R₁ δ (s 0) (a 0) +
    gadgetReward R₂ δ (s 1) (a 1) + gadgetReward R₃ δ (s 2) (a 2) + example3R4 R₄ s) γ hγ₀ hγ₁

/-- Literal 3-term `SensorSelectionProblem` omitting `R₃`, with costs `![1, 1, 1, 3]` and
budget `2`. -/
noncomputable abbrev example3SensorProblemLiteral (R₁ R₂ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : SensorSelectionProblem where
  mdp := example3FactoredMDPWithReward (fun s a ↦ gadgetReward R₁ δ (s 0) (a 0) +
    gadgetReward R₂ δ (s 1) (a 1) + example3R4 R₄ s) γ hγ₀ hγ₁
  numSensors := 4; SensorObs := fun _ ↦ GadgetVertex
  instFintypeSensorObs := fun _ ↦ inferInstance; instNonemptySensorObs := fun _ ↦ inferInstance
  sensorKernel := fun k s ↦ PMF.pure (s k); sensorCost := example3Cost
  sensorCost_nonneg := example3Cost_nonneg; budget := 2; budget_pos := by norm_num

/-- Repaired 4-term `SensorSelectionProblem` including `gadgetReward R₃ δ (s 2) (a 2)`. -/
noncomputable abbrev example3SensorProblem (R₁ R₂ R₃ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : SensorSelectionProblem where
  mdp := example3FactoredMDP R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁
  numSensors := 4; SensorObs := fun _ ↦ GadgetVertex
  instFintypeSensorObs := fun _ ↦ inferInstance; instNonemptySensorObs := fun _ ↦ inferInstance
  sensorKernel := fun k s ↦ PMF.pure (s k); sensorCost := example3Cost
  sensorCost_nonneg := example3Cost_nonneg; budget := 2; budget_pos := by norm_num

/-- Candidate sensor set `{k | sensorCost k ≤ budget}` of individually affordable sensors. -/
noncomputable def greedyCandidateSensors (S : SensorSelectionProblem) :
    Finset (Fin S.numSensors) := by
  classical exact Finset.univ.filter fun k ↦ S.sensorCost k ≤ S.budget

/-- Ratio `V_gre / V_opt` between greedy-selected sensor return and `optBudgetedReturn`. -/
noncomputable def greedyRatioSensor (S : SensorSelectionProblem) : ℝ :=
  S.optReturn (greedySelect S.optReturn (greedyCandidateSensors S) ⌊S.budget⌋₊) /
    S.optBudgetedReturn

lemma greedyRatioSensor_def (S : SensorSelectionProblem) :
    greedyRatioSensor S =
      S.optReturn (greedySelect S.optReturn (greedyCandidateSensors S) ⌊S.budget⌋₊) /
        S.optBudgetedReturn := rfl

@[simp]
lemma greedyCandidateSensors_example3 (R₁ R₂ R₃ R₄ δ γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    greedyCandidateSensors (example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁) = {0, 1, 2} := by
  classical
  ext k; simp only [greedyCandidateSensors, Finset.mem_filter, Finset.mem_univ, true_and]
  change example3Cost k ≤ 2 ↔ k ∈ ({0, 1, 2} : Finset (Fin 4))
  fin_cases k <;> simp; norm_num

@[simp]
lemma greedyCandidateSensors_example3Literal (R₁ R₂ R₄ δ γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    greedyCandidateSensors (example3SensorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁) = {0, 1, 2} := by
  classical
  ext k; simp only [greedyCandidateSensors, Finset.mem_filter, Finset.mem_univ, true_and]
  change example3Cost k ≤ 2 ↔ k ∈ ({0, 1, 2} : Finset (Fin 4))
  fin_cases k <;> simp; norm_num

lemma greedyRatioSensor_example3 (R₁ R₂ R₃ R₄ δ γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    greedyRatioSensor (example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁) =
      (example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optReturn
        (greedySelect (example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optReturn {0, 1, 2} 2) /
        (example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optBudgetedReturn := by
  rw [greedyRatioSensor_def, greedyCandidateSensors_example3, floor_two_real]

lemma greedyRatioSensor_example3Literal (R₁ R₂ R₄ δ γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    greedyRatioSensor (example3SensorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁) =
      (example3SensorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁).optReturn
        (greedySelect (example3SensorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁).optReturn {0, 1, 2} 2) /
        (example3SensorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁).optBudgetedReturn := by
  rw [greedyRatioSensor_def, greedyCandidateSensors_example3Literal, floor_two_real]

lemma example3SensorProblemLiteral_optReturn_eq (R₁ R₂ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Γ : Finset (Fin 4)) :
    (example3SensorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁).optReturn Γ =
      (example3SensorProblem R₁ R₂ 0 R₄ δ γ hγ₀ hγ₁).optReturn Γ := by
  have hr0 : ∀ (u : GadgetVertex) (a : Fin 3), gadgetReward 0 δ u a = 0 := fun u a ↦ by
    cases u <;> fin_cases a <;> simp
  rw [SensorSelectionProblem.optReturn_def, SensorSelectionProblem.optReturn_def]
  congr 1; funext s a
  dsimp only [example3SensorProblemLiteral, example3SensorProblem, example3FactoredMDP,
    example3FactoredMDPWithReward]
  rw [hr0, add_zero]

lemma example3SensorProblem_isFeasible_iff (R₁ R₂ R₃ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Γ : Finset (Fin 4)) :
    (example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).IsFeasible Γ ↔
      (Γ ⊆ {0, 1, 2} ∧ Γ.card ≤ 2) := sum_example3Cost_le_two_iff Γ

lemma example3SensorProblemLiteral_isFeasible_iff (R₁ R₂ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Γ : Finset (Fin 4)) :
    (example3SensorProblemLiteral R₁ R₂ R₄ δ γ hγ₀ hγ₁).IsFeasible Γ ↔
      (Γ ⊆ {0, 1, 2} ∧ Γ.card ≤ 2) := sum_example3Cost_le_two_iff Γ

/-! ### Part 3: Factored Bellman Helpers and Policy Lower Bounds -/

/-- Optimal action on `GadgetVertex`: `1` at `A`, `2` at `B`, and `0` at `C, D`. -/
def optGadgetAct : GadgetVertex → Fin 3
  | .A => 1 | .B => 2 | .C => 0 | .D => 0

@[simp] lemma optGadgetAct_A : optGadgetAct .A = 1 := rfl
@[simp] lemma optGadgetAct_B : optGadgetAct .B = 2 := rfl
@[simp] lemma optGadgetAct_C : optGadgetAct .C = 0 := rfl
@[simp] lemma optGadgetAct_D : optGadgetAct .D = 0 := rfl

/-- Passive state value vector on `GadgetVertex` under default action `0`. -/
noncomputable def gadgetPassiveValue (R δ γ : ℝ) : GadgetVertex → ℝ
  | .A => 0 | .B => 0 | .C => R / (1 - γ) | .D => -((1 + δ) * R) / (1 - γ)

@[simp] lemma gadgetPassiveValue_A (R δ γ : ℝ) : gadgetPassiveValue R δ γ .A = 0 := rfl
@[simp] lemma gadgetPassiveValue_B (R δ γ : ℝ) : gadgetPassiveValue R δ γ .B = 0 := rfl
@[simp] lemma gadgetPassiveValue_C (R δ γ : ℝ) : gadgetPassiveValue R δ γ .C = R / (1 - γ) := rfl
@[simp]
lemma gadgetPassiveValue_D (R δ γ : ℝ) :
    gadgetPassiveValue R δ γ .D = -((1 + δ) * R) / (1 - γ) := rfl

/-- Indicator `1` at `GadgetVertex.C` and `0` elsewhere. -/
def gadgetIndC : GadgetVertex → ℝ
  | .C => 1 | _ => 0

@[simp] lemma gadgetIndC_A : gadgetIndC .A = 0 := rfl
@[simp] lemma gadgetIndC_B : gadgetIndC .B = 0 := rfl
@[simp] lemma gadgetIndC_C : gadgetIndC .C = 1 := rfl
@[simp] lemma gadgetIndC_D : gadgetIndC .D = 0 := rfl

/-- One-step `C`-reachability indicator under active (`inst = true`) vs passive (`false`) action. -/
def gadgetReachC (inst : Bool) : GadgetVertex → ℝ
  | .A => if inst then 1 else 0 | .B => if inst then 1 else 0 | .C => 1 | .D => 0

@[simp] lemma gadgetReachC_A (inst : Bool) : gadgetReachC inst .A = if inst then 1 else 0 := rfl
@[simp] lemma gadgetReachC_B (inst : Bool) : gadgetReachC inst .B = if inst then 1 else 0 := rfl
@[simp] lemma gadgetReachC_C (inst : Bool) : gadgetReachC inst .C = 1 := rfl
@[simp] lemma gadgetReachC_D (inst : Bool) : gadgetReachC inst .D = 0 := rfl

lemma bellman_optGadgetAct (R δ γ : ℝ) (hγ₁ : γ < 1) (u : GadgetVertex) :
    gadgetReward R δ u (optGadgetAct u) +
      γ * ∑ u' : GadgetVertex, (gadgetTransition u (optGadgetAct u) u').toReal *
        gadgetOptValue R δ γ u' = gadgetOptValue R δ γ u := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [univ_gadgetVertex]; cases u <;> simp <;> field_simp <;> ring

lemma bellman_zero_passive (R δ γ : ℝ) (hγ₁ : γ < 1) (u : GadgetVertex) :
    gadgetReward R δ u 0 +
      γ * ∑ u' : GadgetVertex, (gadgetTransition u 0 u').toReal *
        gadgetPassiveValue R δ γ u' = gadgetPassiveValue R δ γ u := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [univ_gadgetVertex]; cases u <;> simp <;> field_simp <;> ring

lemma sum_gadgetTransition_indC_eq (inst : Bool) (u : GadgetVertex) :
    (∑ u' : GadgetVertex,
      (gadgetTransition u (if inst then optGadgetAct u else 0) u').toReal * gadgetIndC u') =
      gadgetReachC inst u := by
  rw [univ_gadgetVertex]; cases inst <;> cases u <;> simp

lemma sum_gadgetTransition_reachC_eq (inst : Bool) (u : GadgetVertex) :
    (∑ u' : GadgetVertex,
      (gadgetTransition u (if inst then optGadgetAct u else 0) u').toReal *
        gadgetReachC inst u') = gadgetReachC inst u := by
  rw [univ_gadgetVertex]; cases inst <;> cases u <;> simp

lemma sum_halfAB_gadgetOptValue (R δ γ : ℝ) :
    (∑ u : GadgetVertex, (halfAB u).toReal * gadgetOptValue R δ γ u) = R / (1 - γ) := by
  rw [univ_gadgetVertex]; simp; ring

lemma sum_halfAB_gadgetPassiveValue (R δ γ : ℝ) :
    (∑ u : GadgetVertex, (halfAB u).toReal * gadgetPassiveValue R δ γ u) = 0 := by
  rw [univ_gadgetVertex]; simp

lemma sum_halfAB_gadgetIndC :
    (∑ u : GadgetVertex, (halfAB u).toReal * gadgetIndC u) = 0 := by
  rw [univ_gadgetVertex]; simp

lemma sum_halfAB_gadgetReachC (inst : Bool) :
    (∑ u : GadgetVertex, (halfAB u).toReal * gadgetReachC inst u) = if inst then 1 else 0 := by
  rw [univ_gadgetVertex]; cases inst; · simp
  · simp; norm_num

lemma sum_toReal_piPMF_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (i₀ : ι) (g : α i₀ → ℝ) :
    (∑ x : ∀ i, α i, (piPMF p x).toReal * g (x i₀)) = ∑ u : α i₀, (p i₀ u).toReal * g u := by
  let f : ∀ i, α i → ℝ := fun i u ↦ if h : i = i₀ then g (h ▸ u) else 1
  have hprod : ∀ x : ∀ i, α i, g (x i₀) = ∏ i : ι, f i (x i) := fun x ↦ by
    rw [Finset.prod_eq_single i₀]
    · simp [f]
    · intro i _ hi; simp [f, hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  simp_rw [hprod]; rw [sum_toReal_piPMF_mul_prod p f, Finset.prod_eq_single i₀]
  · simp [f]
  · intro i _ hi; simp [f, hi, PMF.sum_toReal_eq_one]
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

lemma sum_toReal_piPMF_pair_fin4 (p : Fin 4 → PMF GadgetVertex) (g₁ g₂ : GadgetVertex → ℝ) :
    (∑ x : Fin 4 → GadgetVertex, (piPMF p x).toReal * (g₁ (x 1) * g₂ (x 2))) =
      (∑ u, (p 1 u).toReal * g₁ u) * (∑ v, (p 2 v).toReal * g₂ v) := by
  let f : Fin 4 → GadgetVertex → ℝ := fun i u ↦
    match i with | 0 => 1 | 1 => g₁ u | 2 => g₂ u | 3 => 1
  have hprod : ∀ x : Fin 4 → GadgetVertex, g₁ (x 1) * g₂ (x 2) = ∏ i : Fin 4, f i (x i) :=
    fun x ↦ by rw [Fin.prod_univ_four]; dsimp only [f]; ring
  simp_rw [hprod]; rw [sum_toReal_piPMF_mul_prod p f, Fin.prod_univ_four]
  dsimp only [f]; simp only [mul_one, PMF.sum_toReal_eq_one, one_mul]

lemma example3R4_eq_mul_indC (R₄ : ℝ) (s : Fin 4 → GadgetVertex) :
    example3R4 R₄ s = R₄ * (gadgetIndC (s 1) * gadgetIndC (s 2)) := by
  rw [example3R4_apply]; cases s 1 <;> cases s 2 <;> simp

private lemma tendsto_finset_sum_gsf {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma obsKernel_example3_eq_pure (R₁ R₂ R₃ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Γ : Finset (Fin 4)) (s : Fin 4 → GadgetVertex) :
    (example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).obsKernel Γ s =
      PMF.pure (fun k : Γ ↦ s k.1) := by
  ext o; rw [SensorSelectionProblem.obsKernel_apply, PMF.pure_apply]
  split_ifs with ho
  · subst ho; exact Finset.prod_eq_one fun k _ ↦ by simp
  · obtain ⟨k, hk⟩ : ∃ k : Γ, o k ≠ s k.1 := by
      by_contra hall; push Not at hall; exact ho (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma policyReturn_pure_obs_eq_policyValue {S A O : Type*}
    [Fintype S] [Fintype A] [Finite O] (b₀ : PMF S) (P : S → A → PMF S) (r : S → A → ℝ)
    (proj : S → O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : O → A) :
    policyReturn b₀ P r (fun s ↦ PMF.pure (proj s)) γ (liftPolicy id d) =
      ∑ s : S, (b₀ s).toReal * policyValue P r hγ₀ hγ₁ (fun s ↦ d (proj s)) s := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  have htrunc : ∀ (n : ℕ) (b : PMF S),
      truncatedReturn b P r (fun s ↦ PMF.pure (proj s)) γ (liftPolicy id d) n =
        ∑ s : S, (b s).toReal * ((policyBellmanOp P r γ (fun s ↦ d (proj s)))^[n] 0 s) := by
    intro n; induction n with
    | zero => intro b; simp
    | succ n ih =>
      intro b; rw [truncatedReturn_succ, Function.iterate_succ_apply']
      refine Finset.sum_congr rfl fun s _ ↦ congrArg ((b s).toReal * ·) ?_
      rw [Finset.sum_eq_single (proj s)]
      · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul,
          tailPolicy_liftPolicy, ih, policyBellmanOp_apply, bellmanActionVal_def]
        rw [Finset.sum_eq_single (d (proj s))]
        · simp [liftPolicy_apply]
        · intro a _ ha; simp [liftPolicy_apply, PMF.pure_apply, ha]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · intro o _ ho; simp [PMF.pure_apply, ho]
      · intro ho; exact absurd (Finset.mem_univ _) ho
  have htend_lhs :=
    truncatedReturn_tendsto_policyReturn b₀ P r (fun s ↦ PMF.pure (proj s)) hγ₀ hγ₁
      (liftPolicy id d)
  have htend_iter : Tendsto (fun n ↦ (policyBellmanOp P r γ (fun s ↦ d (proj s)))^[n] 0) atTop
      (𝓝 (policyValue P r hγ₀ hγ₁ (fun s ↦ d (proj s)))) := by
    rw [policyValue_def]
    exact (contractingWith_policyBellmanOp P r hγ₀ hγ₁ _).tendsto_iterate_fixedPoint 0
  have htend_rhs := tendsto_finset_sum_gsf Finset.univ fun s _ ↦
    ((continuous_apply s).tendsto _ |>.comp htend_iter).const_mul (b₀ s).toReal
  rw [funext fun n ↦ htrunc n b₀] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

private def coord2Reach (in2 blind2 : Bool) : GadgetVertex → ℝ
  | .A => if in2 || blind2 then 1 else 0 | .B => if in2 then 1 else 0 | .C => 1 | .D => 0

private lemma sum_coord2Reach_step (in2 blind2 : Bool) (u : GadgetVertex) :
    let a := if in2 then optGadgetAct u else if blind2 then 1 else 0
    (∑ u', (gadgetTransition u a u').toReal * gadgetIndC u') = coord2Reach in2 blind2 u ∧
      (∑ u', (gadgetTransition u a u').toReal * coord2Reach in2 blind2 u') =
        coord2Reach in2 blind2 u := by
  intro a; constructor <;> rw [univ_gadgetVertex] <;>
    cases in2 <;> cases blind2 <;> cases u <;> simp [a, coord2Reach]

private lemma sum_halfAB_coord2Reach (in2 blind2 : Bool) :
    (∑ u, (halfAB u).toReal * coord2Reach in2 blind2 u) =
      if in2 then 1 else if blind2 then 1 / 2 else 0 := by
  rw [univ_gadgetVertex]; cases in2
  · cases blind2 <;> simp [coord2Reach]
  · simp [coord2Reach]; norm_num

private lemma example3_optReturn_ge_gen (R₁ R₂ R₃ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Γ : Finset (Fin 4)) (blind2 : Bool)
    (hblind : blind2 = true → R₃ = 0) :
    ((if (0 : Fin 4) ∈ Γ then R₁ else 0) + (if (1 : Fin 4) ∈ Γ then R₂ else 0) +
      (if (2 : Fin 4) ∈ Γ then R₃ else 0) +
      (if (1 : Fin 4) ∈ Γ then
        (if (2 : Fin 4) ∈ Γ then 1 else if blind2 then (1 / 2 : ℝ) else 0) * (γ * R₄)
      else 0)) / (1 - γ) ≤
      (example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optReturn Γ := by
  let S := example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁
  let d : S.ObsSpace Γ → Fin 4 → Fin 3 := fun o j ↦
    if hj : j ∈ Γ then optGadgetAct (o ⟨j, hj⟩) else if j = 2 && blind2 then 1 else 0
  let b1 := decide ((1 : Fin 4) ∈ Γ); let b2 := decide ((2 : Fin 4) ∈ Γ)
  let cVal := fun R (i : Fin 4) u ↦
    if i ∈ Γ then gadgetOptValue R δ γ u else gadgetPassiveValue R δ γ u
  let vGen : (Fin 4 → GadgetVertex) → ℝ := fun s ↦
    cVal R₁ 0 (s 0) + cVal R₂ 1 (s 1) + cVal R₃ 2 (s 2) +
      ((γ * R₄ / (1 - γ)) * (gadgetReachC b1 (s 1) * coord2Reach b2 blind2 (s 2)) +
        R₄ * (gadgetIndC (s 1) * gadgetIndC (s 2)))
  have hZ : S.obsKernel Γ = fun s ↦ PMF.pure (fun k : Γ ↦ s k.1) :=
    funext (obsKernel_example3_eq_pure R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁ Γ)
  rw [SensorSelectionProblem.optReturn_def, hZ, optPolicyReturn_def]
  refine le_csSup ⟨∑ s, (S.mdp.initialBelief s).toReal *
      ProbabilityTheory.optValue S.mdp.transition S.mdp.reward hγ₀ hγ₁ s,
    by rintro _ ⟨π, rfl⟩; exact policyReturn_le_optValue _ _ _ _ hγ₀ hγ₁ π⟩ ⟨liftPolicy id d, ?_⟩
  dsimp only
  rw [policyReturn_pure_obs_eq_policyValue S.mdp.initialBelief S.mdp.transition
    S.mdp.reward (fun s (k : Γ) ↦ s k.1) hγ₀ hγ₁ d]
  have hpol : policyValue S.mdp.transition S.mdp.reward hγ₀ hγ₁
      (fun s ↦ d (fun k : Γ ↦ s k.1)) = vGen := by
    refine (policyValue_unique S.mdp.transition S.mdp.reward hγ₀ hγ₁ _ ?_).symm
    ext s; rw [policyBellmanOp_apply, bellmanActionVal_def]
    let act := d (fun k : Γ ↦ s k.1)
    let p : Fin 4 → PMF GadgetVertex := fun i ↦ gadgetTransition (s i) (act i)
    have hsum : (∑ s' : Fin 4 → GadgetVertex, (piPMF p s').toReal * vGen s') =
        (∑ u, (p 0 u).toReal * cVal R₁ 0 u) + (∑ u, (p 1 u).toReal * cVal R₂ 1 u) +
          (∑ u, (p 2 u).toReal * cVal R₃ 2 u) +
          ((γ * R₄ / (1 - γ)) * ((∑ u, (p 1 u).toReal * gadgetReachC b1 u) *
              (∑ v, (p 2 v).toReal * coord2Reach b2 blind2 v)) +
            R₄ * ((∑ u, (p 1 u).toReal * gadgetIndC u) *
              (∑ v, (p 2 v).toReal * gadgetIndC v))) := by
      simp only [vGen, mul_add, Finset.sum_add_distrib]
      rw [sum_toReal_piPMF_coord p 0, sum_toReal_piPMF_coord p 1, sum_toReal_piPMF_coord p 2]
      congr 1; congr 1
      · simp_rw [← mul_assoc, mul_comm _ (γ * R₄ / (1 - γ)), mul_assoc, ← Finset.mul_sum]
        rw [sum_toReal_piPMF_pair_fin4]
      · simp_rw [← mul_assoc, mul_comm _ R₄, mul_assoc, ← Finset.mul_sum]
        rw [sum_toReal_piPMF_pair_fin4]
    change (gadgetReward R₁ δ (s 0) (act 0) + gadgetReward R₂ δ (s 1) (act 1) +
        gadgetReward R₃ δ (s 2) (act 2) + example3R4 R₄ s) +
        γ * (∑ s', (piPMF p s').toReal * vGen s') = vGen s
    rw [hsum, example3R4_eq_mul_indC]
    have hc0 : gadgetReward R₁ δ (s 0) (act 0) + γ * ∑ u, (p 0 u).toReal * cVal R₁ 0 u =
        cVal R₁ 0 (s 0) := by
      dsimp only [p, act, d, cVal]; by_cases h0 : (0 : Fin 4) ∈ Γ <;> simp only [h0, ↓reduceDIte]
      · simp only [↓reduceIte]; exact bellman_optGadgetAct R₁ δ γ hγ₁ (s 0)
      · simp [bellman_zero_passive R₁ δ γ hγ₁ (s 0)]
    have hc1 : gadgetReward R₂ δ (s 1) (act 1) + γ * ∑ u, (p 1 u).toReal * cVal R₂ 1 u =
        cVal R₂ 1 (s 1) := by
      dsimp only [p, act, d, cVal]; by_cases h1 : (1 : Fin 4) ∈ Γ <;> simp only [h1, ↓reduceDIte]
      · simp only [↓reduceIte]; exact bellman_optGadgetAct R₂ δ γ hγ₁ (s 1)
      · simp [bellman_zero_passive R₂ δ γ hγ₁ (s 1)]
    have hc2 : gadgetReward R₃ δ (s 2) (act 2) + γ * ∑ u, (p 2 u).toReal * cVal R₃ 2 u =
        cVal R₃ 2 (s 2) := by
      dsimp only [p, act, d, cVal]; by_cases h2 : (2 : Fin 4) ∈ Γ <;> simp only [h2, ↓reduceDIte]
      · simp only [↓reduceIte]; exact bellman_optGadgetAct R₃ δ γ hγ₁ (s 2)
      · cases hbl : blind2
        · simp [bellman_zero_passive R₃ δ γ hγ₁ (s 2)]
        · rw [hblind hbl]; simp only [↓reduceIte]
          have hr0 : ∀ u a, gadgetReward 0 δ u a = 0 := fun u a ↦ by
            cases u <;> fin_cases a <;> simp
          have hv0 : ∀ u, gadgetPassiveValue 0 δ γ u = 0 := fun u ↦ by cases u <;> simp
          simp [hr0, hv0]
    have ha1 : act 1 = if b1 then optGadgetAct (s 1) else 0 := by
      dsimp only [act, d, b1]; by_cases h1 : (1 : Fin 4) ∈ Γ <;> simp [h1]
    have ha2 : act 2 = if b2 then optGadgetAct (s 2) else if blind2 then 1 else 0 := by
      dsimp only [act, d, b2]; by_cases h2 : (2 : Fin 4) ∈ Γ <;> simp [h2]
    have hr1 : (∑ u, (p 1 u).toReal * gadgetReachC b1 u) = gadgetReachC b1 (s 1) := by
      dsimp only [p]; rw [ha1]; exact sum_gadgetTransition_reachC_eq _ _
    have hi1 : (∑ u, (p 1 u).toReal * gadgetIndC u) = gadgetReachC b1 (s 1) := by
      dsimp only [p]; rw [ha1]; exact sum_gadgetTransition_indC_eq _ _
    obtain ⟨hi2, hr2⟩ := sum_coord2Reach_step b2 blind2 (s 2)
    have hi2' : (∑ v, (p 2 v).toReal * gadgetIndC v) = coord2Reach b2 blind2 (s 2) := by
      dsimp only [p]; rwa [ha2]
    have hr2' : (∑ v, (p 2 v).toReal * coord2Reach b2 blind2 v) = coord2Reach b2 blind2 (s 2) := by
      dsimp only [p]; rwa [ha2]
    rw [hr1, hi1, hr2', hi2']
    have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
    have hsyn : R₄ * (gadgetIndC (s 1) * gadgetIndC (s 2)) +
        γ * ((γ * R₄ / (1 - γ)) * (gadgetReachC b1 (s 1) * coord2Reach b2 blind2 (s 2)) +
          R₄ * (gadgetReachC b1 (s 1) * coord2Reach b2 blind2 (s 2))) =
        (γ * R₄ / (1 - γ)) * (gadgetReachC b1 (s 1) * coord2Reach b2 blind2 (s 2)) +
          R₄ * (gadgetIndC (s 1) * gadgetIndC (s 2)) := by field_simp; ring
    dsimp only [vGen]; linarith
  rw [hpol]
  let b : Fin 4 → PMF GadgetVertex := fun _ ↦ halfAB
  change (∑ s, (piPMF b s).toReal * vGen s) = _
  simp only [vGen, mul_add, Finset.sum_add_distrib]
  rw [sum_toReal_piPMF_coord b 0, sum_toReal_piPMF_coord b 1, sum_toReal_piPMF_coord b 2]
  have hs1 : (∑ s, (piPMF b s).toReal *
      ((γ * R₄ / (1 - γ)) * (gadgetReachC b1 (s 1) * coord2Reach b2 blind2 (s 2)))) =
      (γ * R₄ / (1 - γ)) * ((if b1 then 1 else 0) *
        (if b2 then 1 else if blind2 then 1 / 2 else 0)) := by
    simp_rw [← mul_assoc, mul_comm _ (γ * R₄ / (1 - γ)), mul_assoc, ← Finset.mul_sum]
    rw [sum_toReal_piPMF_pair_fin4, sum_halfAB_gadgetReachC, sum_halfAB_coord2Reach]
  have hs2 : (∑ s, (piPMF b s).toReal * (R₄ * (gadgetIndC (s 1) * gadgetIndC (s 2)))) = 0 := by
    simp_rw [← mul_assoc, mul_comm _ R₄, mul_assoc, ← Finset.mul_sum]
    rw [sum_toReal_piPMF_pair_fin4, sum_halfAB_gadgetIndC, zero_mul, mul_zero]
  rw [hs1, hs2, add_zero]
  cases blind2 <;> by_cases h0 : (0 : Fin 4) ∈ Γ <;> by_cases h1 : (1 : Fin 4) ∈ Γ <;>
    by_cases h2 : (2 : Fin 4) ∈ Γ <;>
    simp [b, cVal, b1, b2, h0, h1, h2, sum_halfAB_gadgetOptValue,
      sum_halfAB_gadgetPassiveValue] <;> ring

/-! ### Part 4: Coordinate-Splitting Upper Bounds -/

private lemma mapActObsHistory_id_prepend {A₁ A₂ O : Type*} (fA : A₁ → A₂)
    (o₀ : O) (a₀ : A₁) (r₀ : ℝ) :
    ∀ {t : ℕ} (h : ObsHistory A₁ O t),
      mapActObsHistory fA id (prependObsHistory o₀ a₀ r₀ h) =
        prependObsHistory o₀ (fA a₀) r₀ (mapActObsHistory fA id h)
  | 0, _ => rfl
  | _ + 1, (h, a, rw, o) => by
    change mapActObsHistory fA id (stepObsHistory (prependObsHistory o₀ a₀ r₀ h) a rw o) =
      stepObsHistory (prependObsHistory o₀ (fA a₀) r₀ (mapActObsHistory fA id h)) (fA a) rw o
    rw [mapActObsHistory_stepObsHistory, mapActObsHistory_id_prepend fA o₀ a₀ r₀ h]; rfl

private lemma evalPolicyReturn_map_equiv_obs_refl {S₁ S₂ A₁ A₂ O : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂] [Finite O]
    (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂) (b₀ : PMF S₁) (P₁ : S₁ → A₁ → PMF S₁)
    (rHist₁ rEval₁ : S₁ → A₁ → ℝ) (Z₁ : S₁ → PMF O) (P₂ : S₂ → A₂ → PMF S₂)
    (rHist₂ rEval₂ : S₂ → A₂ → ℝ) (Z₂ : S₂ → PMF O)
    (hP : ∀ s a, P₂ (eS s) (eA a) = (P₁ s a).map eS)
    (hrH : ∀ s a, rHist₂ (eS s) (eA a) = rHist₁ s a)
    (hrE : ∀ s a, rEval₂ (eS s) (eA a) = rEval₁ s a) (hZ : ∀ s, Z₂ (eS s) = Z₁ s)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RandHistoryPolicy A₁ O) :
    evalPolicyReturn (b₀.map eS) P₂ rHist₂ rEval₂ Z₂ γ (mapHistoryPolicy eA (Equiv.refl O) π) =
      evalPolicyReturn b₀ P₁ rHist₁ rEval₁ Z₁ γ π := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  have htrunc : ∀ (n : ℕ) (b : PMF S₁) (π' : RandHistoryPolicy A₁ O),
      evalTruncatedReturn (b.map eS) P₂ rHist₂ rEval₂ Z₂ γ
        (mapHistoryPolicy eA (Equiv.refl O) π') n =
      evalTruncatedReturn b P₁ rHist₁ rEval₁ Z₁ γ π' n := by
    intro n; induction n with
    | zero => intro b π'; simp
    | succ n ih =>
      intro b π'; rw [evalTruncatedReturn_succ, evalTruncatedReturn_succ]
      refine (Fintype.sum_equiv eS _ _ fun s ↦ ?_).symm
      have hb_app : (b.map eS) (eS s) = b s := by
        rw [PMF.map_apply, tsum_eq_single s]
        · simp
        · intro y hy; simp [eS.injective.ne hy.symm]
      rw [hb_app, hZ s]
      refine congrArg ((b s).toReal * ·) (Finset.sum_congr rfl fun o _ ↦
        congrArg ((Z₁ s o).toReal * ·) (Fintype.sum_equiv eA _ _ fun a ↦ ?_))
      have hπ_app : mapHistoryPolicy eA (Equiv.refl O) π' 0 (initObs o) (eA a) =
          π' 0 (initObs o) a := by
        rw [mapHistoryPolicy_apply, PMF.map_apply, tsum_eq_single a]
        · simp
        · intro y hy; simp [eA.injective.ne hy.symm]
      have htail : tailPolicy o (eA a) (rHist₁ s a) (mapHistoryPolicy eA (Equiv.refl O) π') =
          mapHistoryPolicy eA (Equiv.refl O) (tailPolicy o a (rHist₁ s a) π') := by
        ext t h a₂
        rw [tailPolicy_apply, mapHistoryPolicy_apply, mapHistoryPolicy_apply, tailPolicy_apply]
        change (π' (t + 1) (mapActObsHistory eA.symm id (prependObsHistory o (eA a) _ h))).map
          eA a₂ = _
        rw [mapActObsHistory_id_prepend, eA.symm_apply_apply]; rfl
      rw [hπ_app, hrE s a, hrH s a, hP s a, htail, ih (P₁ s a)]
  exact tendsto_nhds_unique
    (by
      have ht := evalTruncatedReturn_tendsto (b₀.map eS) P₂ rHist₂ rEval₂ Z₂ hγ₀ hγ₁
        (mapHistoryPolicy eA (Equiv.refl O) π)
      rwa [funext fun n ↦ htrunc n b₀ π] at ht)
    (evalTruncatedReturn_tendsto b₀ P₁ rHist₁ rEval₁ Z₁ hγ₀ hγ₁ π)

private def fin4SplitEquiv (α : Type*) (i₀ : Fin 4) :
    (Fin 4 → α) ≃ α × ({j : Fin 4 // j ≠ i₀} → α) where
  toFun x := (x i₀, fun j ↦ x j.1)
  invFun p k := if hk : k = i₀ then p.1 else p.2 ⟨k, hk⟩
  left_inv x := by ext k; by_cases hk : k = i₀ <;> [subst hk; skip] <;> simp [*]
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj])

private lemma piPMF_map_fin4SplitEquiv {α : Type*} [Fintype α]
    (p : Fin 4 → PMF α) (i₀ : Fin 4) :
    (piPMF p).map (fin4SplitEquiv α i₀) =
      prodPMF (p i₀) (piPMF fun j : {j : Fin 4 // j ≠ i₀} ↦ p j.1) := by
  classical
  ext ⟨u, g⟩
  rw [PMF.map_apply, tsum_eq_single ((fin4SplitEquiv α i₀).symm (u, g))]
  · simp only [(fin4SplitEquiv α i₀).apply_symm_apply, ↓reduceIte, prodPMF_apply, piPMF_apply]
    have huniv : (Finset.univ : Finset (Fin 4)) =
        insert i₀ (Finset.univ.image fun j : {j : Fin 4 // j ≠ i₀} ↦ j.1) := by
      ext k; by_cases hk : k = i₀ <;> simp [hk]
    rw [huniv, Finset.prod_insert (by simp),
      Finset.prod_image (fun _ _ _ _ h ↦ Subtype.val_injective h)]
    simp only [fin4SplitEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte]
    exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by simp [j.2])
  · intro y hy
    have hne : (u, g) ≠ fin4SplitEquiv α i₀ y := fun h ↦
      hy (by rw [h, (fin4SplitEquiv α i₀).symm_apply_apply])
    simp [hne]

private lemma example3_rHist_safe_congr (R₁ R₂ R₃ R₄ δ : ℝ) (i₀ : Fin 4)
    (s₁ s₁' : GadgetVertex) (s₂ : {j : Fin 4 // j ≠ i₀} → GadgetVertex)
    (a₂ : {j : Fin 4 // j ≠ i₀} → Fin 3) (hs₁ : s₁.IsSafe) (hs₁' : s₁'.IsSafe) :
    let rH := fun (s : Fin 4 → GadgetVertex) (a : Fin 4 → Fin 3) ↦
      gadgetReward R₁ δ (s 0) (a 0) + gadgetReward R₂ δ (s 1) (a 1) +
        gadgetReward R₃ δ (s 2) (a 2) + example3R4 R₄ s
    rH ((fin4SplitEquiv GadgetVertex i₀).symm (s₁, s₂))
        ((fin4SplitEquiv (Fin 3) i₀).symm (0, a₂)) =
      rH ((fin4SplitEquiv GadgetVertex i₀).symm (s₁', s₂))
        ((fin4SplitEquiv (Fin 3) i₀).symm (0, a₂)) := by
  intro rH
  have hs1C : s₁ ≠ .C := ((GadgetVertex.isSafe_iff_ne_CD s₁).mp hs₁).1
  have hs1'C : s₁' ≠ .C := ((GadgetVertex.isSafe_iff_ne_CD s₁').mp hs₁').1
  fin_cases i₀ <;>
    simp [rH, fin4SplitEquiv, gadgetReward_safe_zero _ _ hs₁,
      gadgetReward_safe_zero _ _ hs₁', hs1C, hs1'C]

private lemma unobserved_coord_eval_nonpos (R₁ R₂ R₃ R₄ δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Γ : Finset (Fin 4)} {i₀ : Fin 4} (hi₀ : i₀ ∉ Γ)
    (rEval : (Fin 4 → GadgetVertex) → (Fin 4 → Fin 3) → ℝ)
    {Ri W : ℝ} (hRi : 0 ≤ Ri) (hW : 0 ≤ W) (hδ : 0 ≤ δ) (hbal : γ * W ≤ δ * Ri)
    (hrSafe : ∀ s a, (s i₀).IsSafe → a i₀ = 0 → rEval s a = 0)
    (hrGood : ∀ s a, s i₀ = .C → rEval s a ≤ Ri + W)
    (hrBad : ∀ s a, s i₀ = .D → rEval s a ≤ -(1 + δ) * Ri)
    (hrGam : ∀ s a, (s i₀).IsSafe → a i₀ ≠ 0 → rEval s a ≤ gadgetReward Ri δ (s i₀) (a i₀))
    (π : RandHistoryPolicy (Fin 4 → Fin 3)
      ((example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).ObsSpace Γ)) :
    let S := example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁
    evalPolicyReturn S.mdp.initialBelief S.mdp.transition S.mdp.reward rEval
      (S.obsKernel Γ) γ π ≤ 0 := by
  intro S
  let eS := fin4SplitEquiv GadgetVertex i₀; let eA := fin4SplitEquiv (Fin 3) i₀
  let P₂ : ({j : Fin 4 // j ≠ i₀} → GadgetVertex) → ({j : Fin 4 // j ≠ i₀} → Fin 3) →
      PMF ({j : Fin 4 // j ≠ i₀} → GadgetVertex) :=
    fun s₂ a₂ ↦ piPMF fun j ↦ gadgetTransition (s₂ j) (a₂ j)
  let Z₂ : ({j : Fin 4 // j ≠ i₀} → GadgetVertex) → PMF (S.ObsSpace Γ) :=
    fun s₂ ↦ PMF.pure fun k : Γ ↦ s₂ ⟨k.1, fun h ↦ hi₀ (h ▸ k.2)⟩
  have heq := evalPolicyReturn_map_equiv_obs_refl eS eA S.mdp.initialBelief S.mdp.transition
    S.mdp.reward rEval (S.obsKernel Γ)
    (fun p a ↦ prodPMF (gadgetTransition p.1 a.1) (P₂ p.2 a.2))
    (fun p a ↦ S.mdp.reward (eS.symm p) (eA.symm a))
    (fun p a ↦ rEval (eS.symm p) (eA.symm a)) (fun p ↦ Z₂ p.2)
    (fun s a ↦ (piPMF_map_fin4SplitEquiv (fun i ↦ gadgetTransition (s i) (a i)) i₀).symm)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun s ↦ by rw [obsKernel_example3_eq_pure]; rfl) hγ₀ hγ₁ π
  have hb : S.mdp.initialBelief.map eS = prodPMF halfAB (piPMF fun _ ↦ halfAB) :=
    piPMF_map_fin4SplitEquiv (fun _ : Fin 4 ↦ halfAB) i₀
  rw [hb] at heq; rw [← heq]
  have hV0 : ProbabilityTheory.optValue P₂ (fun _ _ ↦ (0 : ℝ)) hγ₀ hγ₁ = 0 := by
    refine (optValue_unique P₂ (fun _ _ ↦ 0) hγ₀ hγ₁ ?_).symm
    refine le_antisymm ((optBellmanOp_le_iff _ _ _ _ _).mpr fun u a ↦ by
      rw [bellmanActionVal_def]; simp) fun s₂ ↦
      (by rw [bellmanActionVal_def]; simp : (0 : ℝ) ≤ _).trans
        (bellmanActionVal_le_optBellmanOp P₂ _ γ 0 s₂ default)
  have hle := evalPolicyReturn_le_of_unobserved halfAB (piPMF fun _ ↦ halfAB) gadgetTransition P₂
    (fun p a ↦ S.mdp.reward (eS.symm p) (eA.symm a)) (fun p a ↦ rEval (eS.symm p) (eA.symm a))
    (fun _ _ ↦ 0) Z₂ hγ₀ hγ₁ 0 GadgetVertex.IsSafe (· = .C) (· = .D)
    (fun s₁ s₁' s₂ a₂ hs₁ hs₁' ↦ example3_rHist_safe_congr R₁ R₂ R₃ R₄ δ i₀ s₁ s₁' s₂ a₂ hs₁ hs₁')
    (fun s₁ s₂ a₂ hs₁ ↦ hrSafe _ _ (by simp [eS, fin4SplitEquiv, hs₁])
      (by simp [eA, fin4SplitEquiv]))
    (fun u a u' hu hu' ↦ by subst hu; simpa [gadgetTransition_C_closed a] using hu')
    (fun u a u' hu hu' ↦ by subst hu; simpa [gadgetTransition_D_closed a] using hu')
    hRi hW hδ hbal
    (fun _ _ _ _ hs₁ ↦ by
      rw [zero_add]; exact hrGood _ _ (by simp [eS, fin4SplitEquiv, hs₁]))
    (fun _ _ _ _ hs₁ ↦
      (hrBad _ _ (by simp [eS, fin4SplitEquiv, hs₁])).trans_eq (by ring))
    (fun u hu ↦ (mem_support_halfAB_iff u).mp hu) halfAB_bind_gadgetTransition_zero
    (fun a₁ ha₁ ↦ by
      have hgam_inst : ∀ (u : GadgetVertex) (s₂ : {j : Fin 4 // j ≠ i₀} → GadgetVertex)
          (a₂ : {j : Fin 4 // j ≠ i₀} → Fin 3), u.IsSafe →
          rEval ((fin4SplitEquiv GadgetVertex i₀).symm (u, s₂))
            ((fin4SplitEquiv (Fin 3) i₀).symm (a₁, a₂)) ≤ gadgetReward Ri δ u a₁ := by
        intro u s₂ a₂ hu
        have h := hrGam ((fin4SplitEquiv GadgetVertex i₀).symm (u, s₂))
          ((fin4SplitEquiv (Fin 3) i₀).symm (a₁, a₂))
        simp only [fin4SplitEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte] at h
        exact h hu ha₁
      fin_cases a₁
      · exact absurd rfl ha₁
      · refine ⟨{.A}, {.B}, by decide, fun u hu ↦ by cases u <;> simp at hu ⊢,
          by simp, by simp, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · obtain rfl := Finset.mem_singleton.mp hu
          refine ⟨fun u' hu' ↦ by simpa using hu', fun s₂ a₂ ↦ ?_⟩
          have h1 : _ ≤ gadgetReward Ri δ .A 1 := hgam_inst .A s₂ a₂ (by simp)
          rw [gadgetReward_A_one] at h1
          exact h1.trans_eq (by ring)
        · obtain rfl := Finset.mem_singleton.mp hu
          refine ⟨fun u' hu' ↦ by simpa using hu', fun s₂ a₂ ↦ ?_⟩
          have h1 : _ ≤ gadgetReward Ri δ .B 1 := hgam_inst .B s₂ a₂ (by simp)
          rw [gadgetReward_B_one] at h1
          exact h1.trans_eq (by ring)
      · refine ⟨{.B}, {.A}, by decide, fun u hu ↦ by cases u <;> simp at hu ⊢,
          by simp, by simp, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · obtain rfl := Finset.mem_singleton.mp hu
          refine ⟨fun u' hu' ↦ by simpa using hu', fun s₂ a₂ ↦ ?_⟩
          have h1 : _ ≤ gadgetReward Ri δ .B 2 := hgam_inst .B s₂ a₂ (by simp)
          rw [gadgetReward_B_two] at h1
          exact h1.trans_eq (by ring)
        · obtain rfl := Finset.mem_singleton.mp hu
          refine ⟨fun u' hu' ↦ by simpa using hu', fun s₂ a₂ ↦ ?_⟩
          have h1 : _ ≤ gadgetReward Ri δ .A 2 := hgam_inst .A s₂ a₂ (by simp)
          rw [gadgetReward_A_two] at h1
          exact h1.trans_eq (by ring))
    (mapHistoryPolicy eA (Equiv.refl _) π)
  rw [hV0] at hle
  exact hle.trans (by simp)

private lemma example3_optReturn_upper_bounds {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Γ : Finset (Fin 4)) :
    let S := example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁
    (S.optReturn Γ ≤ ((if (0 : Fin 4) ∈ Γ then R₁ else 0) +
        (if (1 : Fin 4) ∈ Γ then R₂ else 0) +
        (if (2 : Fin 4) ∈ Γ then R₃ else 0) + γ * R₄) / (1 - γ)) ∧
    ((1 : Fin 4) ∉ Γ → γ * R₄ ≤ δ * R₂ → S.optReturn Γ ≤
        ((if (0 : Fin 4) ∈ Γ then R₁ else 0) + (if (2 : Fin 4) ∈ Γ then R₃ else 0)) / (1 - γ)) ∧
    ((2 : Fin 4) ∉ Γ → γ * R₄ ≤ δ * R₃ → S.optReturn Γ ≤
        ((if (0 : Fin 4) ∈ Γ then R₁ else 0) + (if (1 : Fin 4) ∈ Γ then R₂ else 0)) / (1 - γ)) := by
  intro S
  have hle_R : ∀ {R : ℝ}, 0 ≤ R → ∀ u a, gadgetReward R δ u a ≤ R := fun hR u a ↦ by
    cases u <;> fin_cases a <;> simp <;> nlinarith
  have hcoord : ∀ (i₀ : Fin 4) (Ri : ℝ), 0 ≤ Ri → ∀ π,
      evalPolicyReturn S.mdp.initialBelief S.mdp.transition S.mdp.reward
        (fun s a ↦ gadgetReward Ri δ (s i₀) (a i₀)) (S.obsKernel Γ) γ π ≤
        (if i₀ ∈ Γ then Ri else 0) / (1 - γ) := fun i₀ Ri hRi π ↦ by
    by_cases hi : i₀ ∈ Γ
    · simp only [hi, ↓reduceIte]
      exact evalPolicyReturn_le_const_div _ _ _ _ _ hγ₀ hγ₁ π fun _ _ ↦ hle_R hRi _ _
    · simp only [hi, ↓reduceIte, zero_div]
      exact unobserved_coord_eval_nonpos R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁ hi _ hRi le_rfl hδ
        (by nlinarith) (fun _ _ hs ha ↦ by rw [ha]; exact gadgetReward_safe_zero Ri δ hs)
        (fun _ _ hs ↦ by rw [hs, gadgetReward_C]; linarith)
        (fun _ _ hs ↦ by rw [hs, gadgetReward_D]) (fun _ _ _ _ ↦ le_rfl) π
  have hsplit4 : ∀ π, evalPolicyReturn S.mdp.initialBelief S.mdp.transition S.mdp.reward
      S.mdp.reward (S.obsKernel Γ) γ π =
      evalPolicyReturn S.mdp.initialBelief S.mdp.transition S.mdp.reward
          (fun s a ↦ gadgetReward R₁ δ (s 0) (a 0)) (S.obsKernel Γ) γ π +
        evalPolicyReturn S.mdp.initialBelief S.mdp.transition S.mdp.reward
          (fun s a ↦ gadgetReward R₂ δ (s 1) (a 1)) (S.obsKernel Γ) γ π +
        evalPolicyReturn S.mdp.initialBelief S.mdp.transition S.mdp.reward
          (fun s a ↦ gadgetReward R₃ δ (s 2) (a 2)) (S.obsKernel Γ) γ π +
        evalPolicyReturn S.mdp.initialBelief S.mdp.transition S.mdp.reward
          (fun s _ ↦ example3R4 R₄ s) (S.obsKernel Γ) γ π := fun π ↦ by
    change evalPolicyReturn _ _ _ (fun s a ↦ ((gadgetReward R₁ δ (s 0) (a 0) +
      gadgetReward R₂ δ (s 1) (a 1)) + gadgetReward R₃ δ (s 2) (a 2)) + example3R4 R₄ s) _ γ π = _
    rw [evalPolicyReturn_add _ _ _ _ _ _ hγ₀ hγ₁, evalPolicyReturn_add _ _ _ _ _ _ hγ₀ hγ₁,
      evalPolicyReturn_add _ _ _ _ _ _ hγ₀ hγ₁]
  refine ⟨?_, fun h1 hbal ↦ ?_, fun h2 hbal ↦ ?_⟩
  · rw [SensorSelectionProblem.optReturn_def, optPolicyReturn_def]
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨π, rfl⟩; dsimp only
    rw [← evalPolicyReturn_self, hsplit4 π]
    have b4 : evalPolicyReturn S.mdp.initialBelief S.mdp.transition S.mdp.reward
        (fun s _ ↦ example3R4 R₄ s) (S.obsKernel Γ) γ π ≤ γ * R₄ / (1 - γ) :=
      evalPolicyReturn_le_gamma_mul_const_div _ _ _ _ _ hγ₀ hγ₁ π
        (fun s hs _ ↦ by
          have hs1 := (mem_support_halfAB_iff (s 1)).mp ((mem_support_piPMF_iff _ s).mp hs 1)
          simp [((GadgetVertex.isSafe_iff_ne_CD (s 1)).mp hs1).1])
        (fun s _ ↦ by rw [example3R4_apply]; split_ifs <;> linarith)
    linarith [hcoord 0 R₁ hR₁ π, hcoord 1 R₂ hR₂ π, hcoord 2 R₃ hR₃ π,
      show (if (0 : Fin 4) ∈ Γ then R₁ else 0) / (1 - γ) +
        (if (1 : Fin 4) ∈ Γ then R₂ else 0) / (1 - γ) +
        (if (2 : Fin 4) ∈ Γ then R₃ else 0) / (1 - γ) + γ * R₄ / (1 - γ) =
      ((if (0 : Fin 4) ∈ Γ then R₁ else 0) + (if (1 : Fin 4) ∈ Γ then R₂ else 0) +
        (if (2 : Fin 4) ∈ Γ then R₃ else 0) + γ * R₄) / (1 - γ) by ring]
  · rw [SensorSelectionProblem.optReturn_def, optPolicyReturn_def]
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨π, rfl⟩; dsimp only
    rw [← evalPolicyReturn_self, hsplit4 π]
    have hadd14 := evalPolicyReturn_add S.mdp.initialBelief S.mdp.transition S.mdp.reward
      (fun s a ↦ gadgetReward R₂ δ (s 1) (a 1)) (fun s _ ↦ example3R4 R₄ s)
      (S.obsKernel Γ) hγ₀ hγ₁ π
    have b14 : evalPolicyReturn S.mdp.initialBelief S.mdp.transition S.mdp.reward
        (fun s a ↦ gadgetReward R₂ δ (s 1) (a 1) + example3R4 R₄ s) (S.obsKernel Γ) γ π ≤ 0 :=
      unobserved_coord_eval_nonpos R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁ h1 _ hR₂ hR₄ hδ hbal
        (fun s _ hs ha ↦ by
          rw [ha, gadgetReward_safe_zero R₂ δ hs]
          simp [((GadgetVertex.isSafe_iff_ne_CD (s 1)).mp hs).1])
        (fun s _ hs ↦ by rw [hs, gadgetReward_C, example3R4_apply]; split_ifs <;> linarith)
        (fun s _ hs ↦ by simp [example3R4_apply, hs, gadgetReward_D])
        (fun s _ hs _ ↦ by simp [((GadgetVertex.isSafe_iff_ne_CD (s 1)).mp hs).1]) π
    linarith [hcoord 0 R₁ hR₁ π, hcoord 2 R₃ hR₃ π, hadd14, b14,
      show (if (0 : Fin 4) ∈ Γ then R₁ else 0) / (1 - γ) +
        (if (2 : Fin 4) ∈ Γ then R₃ else 0) / (1 - γ) =
      ((if (0 : Fin 4) ∈ Γ then R₁ else 0) + (if (2 : Fin 4) ∈ Γ then R₃ else 0)) / (1 - γ) by ring]
  · rw [SensorSelectionProblem.optReturn_def, optPolicyReturn_def]
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨π, rfl⟩; dsimp only
    rw [← evalPolicyReturn_self, hsplit4 π]
    have hadd24 := evalPolicyReturn_add S.mdp.initialBelief S.mdp.transition S.mdp.reward
      (fun s a ↦ gadgetReward R₃ δ (s 2) (a 2)) (fun s _ ↦ example3R4 R₄ s)
      (S.obsKernel Γ) hγ₀ hγ₁ π
    have b24 : evalPolicyReturn S.mdp.initialBelief S.mdp.transition S.mdp.reward
        (fun s a ↦ gadgetReward R₃ δ (s 2) (a 2) + example3R4 R₄ s) (S.obsKernel Γ) γ π ≤ 0 :=
      unobserved_coord_eval_nonpos R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁ h2 _ hR₃ hR₄ hδ hbal
        (fun s _ hs ha ↦ by
          rw [ha, gadgetReward_safe_zero R₃ δ hs]
          simp [((GadgetVertex.isSafe_iff_ne_CD (s 2)).mp hs).1])
        (fun s _ hs ↦ by rw [hs, gadgetReward_C, example3R4_apply]; split_ifs <;> linarith)
        (fun s _ hs ↦ by simp [example3R4_apply, hs, gadgetReward_D])
        (fun s _ hs _ ↦ by simp [((GadgetVertex.isSafe_iff_ne_CD (s 2)).mp hs).1]) π
    linarith [hcoord 0 R₁ hR₁ π, hcoord 1 R₂ hR₂ π, hadd24, b24,
      show (if (0 : Fin 4) ∈ Γ then R₁ else 0) / (1 - γ) +
        (if (1 : Fin 4) ∈ Γ then R₂ else 0) / (1 - γ) =
      ((if (0 : Fin 4) ∈ Γ then R₁ else 0) + (if (1 : Fin 4) ∈ Γ then R₂ else 0)) / (1 - γ) by ring]

/-! ### Part 5: Formalization Note 4 — Counterexamples on Literal Eq. (6)
  (`example3SensorProblemLiteral`) -/

/-- On `example3SensorProblemLiteral`, omitting `R₃` yields `optReturn {0, 1} ≥
(R₁ + R₂ + (1 / 2) * γ * R₄) / (1 - γ)` and keeps `optReturn {0, 1} / optBudgetedReturn ≥ 1 / 2`. -/
theorem example3_literal_ratio_ge_half {R₁ R₂ R₄ δ γ : ℝ}
    (hR₂ : 0 < R₂) (hR₁₂ : R₂ < R₁) (hR₄ : 0 < R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    let S := example3SensorProblemLiteral R₁ R₂ R₄ δ γ hγ₀.le hγ₁
    (R₁ + R₂ + (1 / 2) * γ * R₄) / (1 - γ) ≤ S.optReturn {0, 1} ∧
      S.optBudgetedReturn ≤ (R₁ + R₂ + γ * R₄) / (1 - γ) ∧
      1 / 2 ≤ S.optReturn {0, 1} / S.optBudgetedReturn ∧
      ((R₁ ≤ R₂ + γ * R₄ ∨ γ * R₄ ≤ δ * R₂) → 1 / 2 ≤ greedyRatioSensor S) := by
  intro S
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hR₁ : 0 ≤ R₁ := by linarith
  have hpair_ge : (R₁ + R₂ + (1 / 2) * γ * R₄) / (1 - γ) ≤ S.optReturn {0, 1} := by
    dsimp only [S]; rw [example3SensorProblemLiteral_optReturn_eq]
    exact (by simp; ring : (R₁ + R₂ + (1 / 2) * γ * R₄) / (1 - γ) = _).le.trans
      (example3_optReturn_ge_gen R₁ R₂ 0 R₄ δ γ hγ₀.le hγ₁ {0, 1} true (fun _ ↦ rfl))
  have hbud_le : S.optBudgetedReturn ≤ (R₁ + R₂ + γ * R₄) / (1 - γ) := by
    rw [S.optBudgetedReturn_le_iff]; intro Γ _
    dsimp only [S]; rw [example3SensorProblemLiteral_optReturn_eq]
    refine ((example3_optReturn_upper_bounds hR₁ hR₂.le le_rfl hR₄.le hδ hγ₀.le hγ₁ Γ).1).trans
      (div_le_div_of_nonneg_right ?_ h1γ.le)
    by_cases h0 : (0 : Fin 4) ∈ Γ <;> by_cases h1 : (1 : Fin 4) ∈ Γ <;> simp [h0, h1] <;> linarith
  have hfeas01 : S.IsFeasible {0, 1} := by
    dsimp only [S]; rw [example3SensorProblemLiteral_isFeasible_iff]
    exact ⟨(by decide : ({0, 1} : Finset (Fin 4)) ⊆ {0, 1, 2}),
      (by decide : ({0, 1} : Finset (Fin 4)).card ≤ 2)⟩
  have hbud_pos : 0 < S.optBudgetedReturn :=
    lt_of_lt_of_le (div_pos (by nlinarith) h1γ)
      (hpair_ge.trans (S.optReturn_le_optBudgetedReturn hfeas01))
  have hnum_half : (1 / 2) * ((R₁ + R₂ + γ * R₄) / (1 - γ)) ≤
      (R₁ + R₂ + (1 / 2) * γ * R₄) / (1 - γ) := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right h1γ]; linarith
  refine ⟨hpair_ge, hbud_le, (le_div_iff₀ hbud_pos).mpr (by linarith), fun hcond ↦ ?_⟩
  dsimp only [S]; rw [greedyRatioSensor_example3Literal]
  change 1 / 2 ≤ S.optReturn (greedySelect S.optReturn {0, 1, 2} 2) / S.optBudgetedReturn
  rw [le_div_iff₀ hbud_pos, greedySelect_succ, greedySelect_succ, greedySelect_zero]
  have hne0 : (({0, 1, 2} : Finset (Fin 4)) \ ∅).Nonempty := by decide
  obtain ⟨i₁, hi₁, hstep1, hmax1, _⟩ := exists_mem_sdiff_greedyStep_eq_insert S.optReturn hne0
  rw [hstep1]
  have hi₁_cases : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 := by simpa using hi₁
  rcases hi₁_cases with rfl | rfl | rfl
  · have hne1 : (({0, 1, 2} : Finset (Fin 4)) \ insert 0 ∅).Nonempty := by decide
    obtain ⟨_, _, hstep2, hmax2, _⟩ := exists_mem_sdiff_greedyStep_eq_insert S.optReturn hne1
    rw [hstep2]
    have hge2 := hmax2 1 (by decide : (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) \ insert 0 ∅)
    rw [show (insert (1 : Fin 4) (insert 0 ∅) : Finset (Fin 4)) = {0, 1} by decide] at hge2
    linarith
  · have hne1 : (({0, 1, 2} : Finset (Fin 4)) \ insert 1 ∅).Nonempty := by decide
    obtain ⟨_, _, hstep2, hmax2, _⟩ := exists_mem_sdiff_greedyStep_eq_insert S.optReturn hne1
    rw [hstep2]
    have hge2 := hmax2 0 (by decide : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) \ insert 1 ∅)
    rw [show (insert (0 : Fin 4) (insert 1 ∅) : Finset (Fin 4)) = {0, 1} by decide] at hge2
    linarith
  · rcases hcond with hR_le | hbal2
    · have hne1 : (({0, 1, 2} : Finset (Fin 4)) \ insert 2 ∅).Nonempty := by decide
      obtain ⟨_, _, hstep2, hmax2, _⟩ := exists_mem_sdiff_greedyStep_eq_insert S.optReturn hne1
      rw [hstep2]
      have hge2 := hmax2 1 (by decide : (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) \ insert 2 ∅)
      rw [show (insert (1 : Fin 4) (insert 2 ∅) : Finset (Fin 4)) = {1, 2} by decide] at hge2
      have h12_ge : (R₂ + γ * R₄) / (1 - γ) ≤ S.optReturn {1, 2} := by
        dsimp only [S]; rw [example3SensorProblemLiteral_optReturn_eq]
        exact (by simp : (R₂ + γ * R₄) / (1 - γ) = _).le.trans
          (example3_optReturn_ge_gen R₁ R₂ 0 R₄ δ γ hγ₀.le hγ₁ {1, 2} false (by simp))
      have hnum12 : (1 / 2) * ((R₁ + R₂ + γ * R₄) / (1 - γ)) ≤ (R₂ + γ * R₄) / (1 - γ) := by
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right h1γ]; linarith
      linarith
    · exfalso
      have h0_ge : R₁ / (1 - γ) ≤ S.optReturn (insert 0 ∅) := by
        dsimp only [S]; rw [example3SensorProblemLiteral_optReturn_eq]
        exact (by simp : R₁ / (1 - γ) = _).le.trans
          (example3_optReturn_ge_gen R₁ R₂ 0 R₄ δ γ hγ₀.le hγ₁ (insert 0 ∅) false (by simp))
      have h2_le0 : S.optReturn (insert 2 ∅) ≤ 0 := by
        dsimp only [S]; rw [example3SensorProblemLiteral_optReturn_eq]
        exact ((example3_optReturn_upper_bounds hR₁ hR₂.le le_rfl hR₄.le hδ hγ₀.le hγ₁
          (insert 2 ∅)).2.1 (by decide : (1 : Fin 4) ∉ (insert 2 ∅ : Finset (Fin 4))) hbal2).trans
          (by simp)
      linarith [hmax1 0 (by decide : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) \ ∅),
        div_pos (by linarith : 0 < R₁) h1γ]

/-- Concrete counterexample on `example3SensorProblemLiteral 3 2 10 10 (1 / 2)` (`R₃ = 1` omitted):
`15 ≤ optReturn {0, 1}`, `optReturn {1, 2} = 14`, `optBudgetedReturn = optReturn {0, 1}`, and
`greedyRatioSensor = 1 ≠ 0`. -/
theorem example3_literal_counterexample :
    let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
    let S_lit := example3SensorProblemLiteral 3 2 10 10 (1 / 2) hγ₀ hγ₁
    15 ≤ S_lit.optReturn {0, 1} ∧ S_lit.optReturn {1, 2} = 14 ∧
      S_lit.optBudgetedReturn = S_lit.optReturn {0, 1} ∧ greedyRatioSensor S_lit = 1 := by
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let S_lit := example3SensorProblemLiteral 3 2 10 10 (1 / 2) hγ₀ hγ₁
  have hopt_eq := fun Γ ↦ example3SensorProblemLiteral_optReturn_eq 3 2 10 10 (1 / 2) hγ₀ hγ₁ Γ
  have hub := fun Γ ↦ example3_optReturn_upper_bounds (R₁ := 3) (R₂ := 2) (R₃ := 0) (R₄ := 10)
    (δ := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ₀ hγ₁ Γ
  have h01 : 15 ≤ S_lit.optReturn {0, 1} := by
    rw [hopt_eq]
    exact (by simp; norm_num : (15 : ℝ) ≤ _).trans
      (example3_optReturn_ge_gen 3 2 0 10 10 (1 / 2) hγ₀ hγ₁ {0, 1} true (fun _ ↦ rfl))
  have h12 : S_lit.optReturn {1, 2} = 14 := le_antisymm
    (by rw [hopt_eq]; exact (hub {1, 2}).1.trans (by simp; norm_num))
    (by
      rw [hopt_eq]
      exact (by simp; norm_num : (14 : ℝ) ≤ _).trans
        (example3_optReturn_ge_gen 3 2 0 10 10 (1 / 2) hγ₀ hγ₁ {1, 2} false (by simp)))
  have h02_le : S_lit.optReturn {0, 2} ≤ 6 := by
    rw [hopt_eq]
    exact ((hub {0, 2}).2.1 (by decide : (1 : Fin 4) ∉ ({0, 2} : Finset (Fin 4)))
      (by norm_num)).trans (by simp; norm_num)
  have hbud : S_lit.optBudgetedReturn = S_lit.optReturn {0, 1} := by
    refine le_antisymm ((S_lit.optBudgetedReturn_le_iff _).mpr fun Γ hΓ ↦ ?_)
      (S_lit.optReturn_le_optBudgetedReturn
        (by
          rw [example3SensorProblemLiteral_isFeasible_iff]
          exact ⟨(by decide : ({0, 1} : Finset (Fin 4)) ⊆ {0, 1, 2}),
            (by decide : ({0, 1} : Finset (Fin 4)).card ≤ 2)⟩))
    rw [example3SensorProblemLiteral_isFeasible_iff, subset_zero_one_two_card_le_two_iff] at hΓ
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact S_lit.optReturn_mono (Finset.empty_subset {0, 1})
    · exact S_lit.optReturn_mono (by decide : ({0} : Finset (Fin 4)) ⊆ {0, 1})
    · exact S_lit.optReturn_mono (by decide : ({1} : Finset (Fin 4)) ⊆ {0, 1})
    · exact (S_lit.optReturn_mono (by decide : ({2} : Finset (Fin 4)) ⊆ {1, 2})).trans (by linarith)
    · exact le_rfl
    · linarith
    · linarith
  have hgre : greedySelect S_lit.optReturn {0, 1, 2} 2 = {0, 1} := by
    have h1_ge : (9 : ℝ) ≤ S_lit.optReturn {1} := by
      rw [hopt_eq]
      exact (by simp; norm_num : (9 : ℝ) ≤ _).trans
        (example3_optReturn_ge_gen 3 2 0 10 10 (1 / 2) hγ₀ hγ₁ {1} true (fun _ ↦ rfl))
    have h0_le : S_lit.optReturn {0} ≤ 6 :=
      (S_lit.optReturn_mono (by decide : ({0} : Finset (Fin 4)) ⊆ {0, 2})).trans h02_le
    have h2_le : S_lit.optReturn {2} ≤ 6 :=
      (S_lit.optReturn_mono (by decide : ({2} : Finset (Fin 4)) ⊆ {0, 2})).trans h02_le
    rw [greedySelect_succ, greedySelect_succ, greedySelect_zero]
    have hs1 : greedyStep S_lit.optReturn {0, 1, 2} ∅ = {1} := by
      refine greedyStep_eq_insert_of_unique_max S_lit.optReturn (j := 1)
        (by decide : (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) \ ∅) fun i hi hne ↦ ?_
      have hi_cases : i = 0 ∨ i = 2 := by simp at hi; tauto
      rcases hi_cases with rfl | rfl <;> rw [Finset.insert_empty, Finset.insert_empty] <;> linarith
    have hs2 : greedyStep S_lit.optReturn {0, 1, 2} {1} = insert 0 {1} := by
      refine greedyStep_eq_insert_of_unique_max S_lit.optReturn (j := 0)
        (by decide : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) \ {1}) fun i hi hne ↦ ?_
      have hi2 : i = 2 := by simp at hi; tauto
      subst hi2
      rw [show (insert (2 : Fin 4) {1} : Finset (Fin 4)) = {1, 2} by decide,
        show (insert (0 : Fin 4) {1} : Finset (Fin 4)) = {0, 1} by decide]
      linarith
    rw [hs1, hs2]
  refine ⟨h01, h12, hbud, ?_⟩
  rw [greedyRatioSensor_example3Literal]
  change S_lit.optReturn (greedySelect S_lit.optReturn {0, 1, 2} 2) / S_lit.optBudgetedReturn = 1
  rw [hgre, hbud, div_self (by linarith)]

/-! ### Part 6: Repaired `Proposition 1` and `Remark 2` on `example3SensorProblem` -/

/-- Closed-form optimal return of `example3SensorProblem` for every sensor subset `Γ` under
`0 ≤ R₃ ≤ R₂`, `0 ≤ R₁, R₄, δ`, and `γ * R₄ ≤ δ * R₃`. -/
theorem example3_optReturn_eq_of_subset {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₃ : 0 ≤ R₃) (hR₃₂ : R₃ ≤ R₂) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbal : γ * R₄ ≤ δ * R₃) {Γ : Finset (Fin 4)} :
    (example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optReturn Γ =
      ((if (0 : Fin 4) ∈ Γ then R₁ else 0) + (if (1 : Fin 4) ∈ Γ then R₂ else 0) +
        (if (2 : Fin 4) ∈ Γ then R₃ else 0) +
        (if (1 : Fin 4) ∈ Γ ∧ (2 : Fin 4) ∈ Γ then γ * R₄ else 0)) / (1 - γ) := by
  have hR₂ : 0 ≤ R₂ := hR₃.trans hR₃₂
  have hbal2 : γ * R₄ ≤ δ * R₂ := hbal.trans (mul_le_mul_of_nonneg_left hR₃₂ hδ)
  refine le_antisymm ?_ ?_
  · obtain ⟨hub_all, hub1, hub2⟩ :=
      example3_optReturn_upper_bounds hR₁ hR₂ hR₃ hR₄ hδ hγ₀ hγ₁ Γ
    by_cases h2 : (2 : Fin 4) ∈ Γ
    · by_cases h1 : (1 : Fin 4) ∈ Γ
      · simp only [h1, h2, and_self, ↓reduceIte] at hub_all ⊢; exact hub_all
      · have h := hub1 h1 hbal2
        simp only [h1, h2, false_and, ↓reduceIte, add_zero] at h ⊢; exact h
    · have h := hub2 h2 hbal
      simp only [h2, and_false, ↓reduceIte, add_zero] at h ⊢; exact h
  · refine le_trans ?_ (example3_optReturn_ge_gen R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁ Γ false (by simp))
    by_cases h1 : (1 : Fin 4) ∈ Γ <;> by_cases h2 : (2 : Fin 4) ∈ Γ <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, Bool.false_eq_true,
        one_mul, zero_mul] <;> exact le_rfl

/-- Exact optimal returns for all seven feasible sensor subsets of `example3SensorProblem`. -/
theorem example3_feasible_optReturns {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₃ : 0 ≤ R₃) (hR₃₂ : R₃ ≤ R₂) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbal : γ * R₄ ≤ δ * R₃) :
    let S := example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁
    S.optReturn ∅ = 0 ∧ S.optReturn {0} = R₁ / (1 - γ) ∧ S.optReturn {1} = R₂ / (1 - γ) ∧
      S.optReturn {2} = R₃ / (1 - γ) ∧ S.optReturn {0, 1} = (R₁ + R₂) / (1 - γ) ∧
      S.optReturn {0, 2} = (R₁ + R₃) / (1 - γ) ∧
      S.optReturn {1, 2} = (R₂ + R₃ + γ * R₄) / (1 - γ) := by
  have h := fun Γ ↦ example3_optReturn_eq_of_subset hR₁ hR₃ hR₃₂ hR₄ hδ hγ₀ hγ₁ hbal (Γ := Γ)
  exact ⟨(h ∅).trans (by simp), (h {0}).trans (by simp), (h {1}).trans (by simp),
    (h {2}).trans (by simp), (h {0, 1}).trans (by simp),
    (h {0, 2}).trans (by simp), (h {1, 2}).trans (by simp)⟩

/-- Myopic greedy sensor selection over `{0, 1, 2}` with budget `2` selects `{0, 1}`. -/
theorem example3_greedySelect_eq {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₃ : 0 < R₃) (hR₃₂ : R₃ < R₂) (hR₂₁ : R₂ < R₁) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbal : γ * R₄ ≤ δ * R₃) :
    greedySelect (example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optReturn {0, 1, 2} 2 =
      {0, 1} := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  obtain ⟨_, h0, h1, h2, h01, h02, _⟩ :=
    example3_feasible_optReturns (hR₃.trans (hR₃₂.trans hR₂₁)).le hR₃.le hR₃₂.le hR₄ hδ hγ₀ hγ₁ hbal
  refine greedySelect_fin4_two_eq_zero_one _ ?_ ?_ ?_
  · rw [h1, h0]; exact div_lt_div_of_pos_right hR₂₁ h1γ
  · rw [h2, h0]; exact div_lt_div_of_pos_right (hR₃₂.trans hR₂₁) h1γ
  · rw [h02, h01]; exact div_lt_div_of_pos_right (by linarith) h1γ

/-- When `R₁ ≤ R₃ + γ * R₄`, `optBudgetedReturn` equals `(R₂ + R₃ + γ * R₄) / (1 - γ)`. -/
theorem example3_optBudgetedReturn_eq {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₃ : 0 < R₃) (hR₃₂ : R₃ < R₂) (hR₂₁ : R₂ < R₁) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbal : γ * R₄ ≤ δ * R₃) (hopt : R₁ ≤ R₃ + γ * R₄) :
    (example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁).optBudgetedReturn =
      (R₂ + R₃ + γ * R₄) / (1 - γ) := by
  let S := example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  obtain ⟨he, h0, h1, h2, h01, h02, h12⟩ :=
    example3_feasible_optReturns (hR₃.trans (hR₃₂.trans hR₂₁)).le hR₃.le hR₃₂.le hR₄ hδ hγ₀ hγ₁ hbal
  refine le_antisymm ((S.optBudgetedReturn_le_iff _).mpr fun Γ hΓ ↦ ?_)
    (h12 ▸ S.optReturn_le_optBudgetedReturn
      (by
        rw [example3SensorProblem_isFeasible_iff]
        exact ⟨(by decide : ({1, 2} : Finset (Fin 4)) ⊆ {0, 1, 2}),
          (by decide : ({1, 2} : Finset (Fin 4)).card ≤ 2)⟩))
  rw [example3SensorProblem_isFeasible_iff, subset_zero_one_two_card_le_two_iff] at hΓ
  have hγR₄ : 0 ≤ γ * R₄ := mul_nonneg hγ₀ hR₄
  rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [he]; exact div_nonneg (by linarith) h1γ.le
  · rw [h0, div_le_div_iff_of_pos_right h1γ]; linarith
  · rw [h1, div_le_div_iff_of_pos_right h1γ]; linarith
  · rw [h2, div_le_div_iff_of_pos_right h1γ]; linarith
  · rw [h01, div_le_div_iff_of_pos_right h1γ]; linarith
  · rw [h02, div_le_div_iff_of_pos_right h1γ]; linarith
  · rw [h12]

/-- Exact formula `(R₁ + R₂) / (R₂ + R₃ + γ * R₄)` for `greedyRatioSensor` on
`example3SensorProblem`. -/
theorem example3_greedyRatioSensor_eq {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₃ : 0 < R₃) (hR₃₂ : R₃ < R₂) (hR₂₁ : R₂ < R₁) (hR₄ : 0 ≤ R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbal : γ * R₄ ≤ δ * R₃) (hopt : R₁ ≤ R₃ + γ * R₄) :
    greedyRatioSensor (example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀ hγ₁) =
      (R₁ + R₂) / (R₂ + R₃ + γ * R₄) := by
  obtain ⟨_, _, _, _, h01, _, _⟩ :=
    example3_feasible_optReturns (hR₃.trans (hR₃₂.trans hR₂₁)).le hR₃.le hR₃₂.le hR₄ hδ hγ₀ hγ₁ hbal
  rw [greedyRatioSensor_example3,
    example3_greedySelect_eq hR₃ hR₃₂ hR₂₁ hR₄ hδ hγ₀ hγ₁ hbal,
    example3_optBudgetedReturn_eq hR₃ hR₃₂ hR₂₁ hR₄ hδ hγ₀ hγ₁ hbal hopt, h01,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr hγ₁.ne')]

/-- Arbitrarily poor performance of myopic greedy sensor selection as `h → ∞` and `c → 0⁺`
(`Proposition \ref{prop:1}`, `main.tex:635, 646–666`), holding for any penalty schedule `δ`
satisfying $\delta > R_4 / R_3 - 1$ (`p.1 * R₂ / R₃ - 1 < δ p`). -/
theorem proposition1_greedy_sensor_ratio_tendsto_zero {R₂ R₃ γ : ℝ}
    (hR₃ : 0 < R₃) (hR₃₂ : R₃ < R₂) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (δ : ℝ × ℝ → ℝ)
    (hδ : ∀ᶠ p in atTop ×ˢ 𝓝[>] (0 : ℝ), p.1 * R₂ / R₃ - 1 < δ p) :
    Tendsto
      (fun p : ℝ × ℝ ↦ greedyRatioSensor
        (example3SensorProblem (R₂ + p.2) R₂ R₃ (p.1 * R₂) (δ p) γ hγ₀.le hγ₁))
      (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hR₂ : 0 < R₂ := hR₃.trans hR₃₂
  have hγR₂ : 0 < γ * R₂ := mul_pos hγ₀ hR₂
  have h1γR₂ : 0 < (1 - γ) * R₂ := mul_pos (sub_pos.mpr hγ₁) hR₂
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
  filter_upwards [hδ,
    Filter.prod_mem_prod
      (Filter.Ici_mem_atTop (max 2 (max ((2 * R₂) / (γ * R₂)) (R₃ / ((1 - γ) * R₂)))))
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hR₂)))] with
    ⟨h, c⟩ hδp ⟨hh, hc0, hcR₂⟩
  dsimp only at hδp hh hc0 hcR₂ ⊢
  rw [Set.mem_Ici] at hh; rw [Set.mem_Ioi] at hc0; rw [Set.mem_Iio] at hcR₂
  have hh2 : 2 ≤ h := (le_max_left _ _).trans hh
  have hh_opt : (2 * R₂) / (γ * R₂) ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hh
  have hh_bal : R₃ / ((1 - γ) * R₂) ≤ h := ((le_max_right _ _).trans (le_max_right _ _)).trans hh
  have hR₄_nn : 0 ≤ h * R₂ := mul_nonneg (by linarith) hR₂.le
  have hδ_mul : h * R₂ - R₃ < δ (h, c) * R₃ := by
    have hlt := mul_lt_mul_of_pos_right hδp hR₃
    rw [sub_mul, div_mul_cancel₀ _ hR₃.ne', one_mul] at hlt
    exact hlt
  have hδ_nn : 0 ≤ δ (h, c) := by
    have h1 : R₃ < h * R₂ := by nlinarith
    have hpos : 0 < δ (h, c) * R₃ := by linarith
    exact (pos_of_mul_pos_left hpos hR₃.le).le
  have hbal : γ * (h * R₂) ≤ δ (h, c) * R₃ := by
    have hmul := (div_le_iff₀ h1γR₂).mp hh_bal
    nlinarith
  have hopt : R₂ + c ≤ R₃ + γ * (h * R₂) := by
    have hmul := (div_le_iff₀ hγR₂).mp hh_opt; nlinarith
  rw [example3_greedyRatioSensor_eq hR₃ hR₃₂ (by linarith) hR₄_nn hδ_nn
    hγ₀.le hγ₁ hbal hopt]
  ring

/-- Non-submodularity of `optReturn` on `example3SensorProblem` (witnessed by `{1}` and `{2}`). -/
theorem example3_not_isSubmodular {R₁ R₂ R₃ R₄ δ γ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₃ : 0 ≤ R₃) (hR₃₂ : R₃ ≤ R₂) (hR₄ : 0 < R₄) (hδ : 0 ≤ δ)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hbal : γ * R₄ ≤ δ * R₃) :
    ¬ TauCeti.IsSubmodular (example3SensorProblem R₁ R₂ R₃ R₄ δ γ hγ₀.le hγ₁).optReturn := by
  intro hsub
  obtain ⟨he, _, h1, h2, _, _, h12⟩ :=
    example3_feasible_optReturns hR₁ hR₃ hR₃₂ hR₄.le hδ hγ₀.le hγ₁ hbal
  have hineq := hsub.apply ({1} : Finset (Fin 4)) ({2} : Finset (Fin 4))
  rw [show (({1} : Finset (Fin 4)) ⊔ {2}) = {1, 2} by decide,
    show (({1} : Finset (Fin 4)) ⊓ {2}) = ∅ by decide, h12, he, h1, h2] at hineq
  have hpos : 0 < γ * R₄ / (1 - γ) := div_pos (mul_pos hγ₀ hR₄) (sub_pos.mpr hγ₁)
  linarith [show R₂ / (1 - γ) + R₃ / (1 - γ) + γ * R₄ / (1 - γ) =
    (R₂ + R₃ + γ * R₄) / (1 - γ) by ring]

end Papers.arxiv_2407_07310
