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

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.SetCover
public import Papers.arxiv_2407_07310.ActuatorSelection

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Complexity-Theoretic Framework, Set Cover, and Compact Factored MDP Encodings

Formalizes the complexity and approximability framework, weighted and uniform Set Cover, and
finite-alphabet DBN + additive-clause encodings of factored MDPs, sensor selection (`fMDP-SS`,
`POMDP-SS`), and actuator selection (`fMDP-AS`) for `arXiv:2407.07310v3`.

## Main declarations

* `Papers.arxiv_2407_07310.MaxOptimizationProblem`, `MinOptimizationProblem`,
  `IsPolyTimeMaxApproxAlg`, `decodeBoolSubset`, `isNPHard_of_setCover_reducible`
* `Papers.arxiv_2407_07310.WeightedSetCoverInstance`, `CompactFactoredDynamics`,
  `CompactFactoredMDP`, `CompactSensorInstance`, `CompactActuatorInstance`
* `Papers.arxiv_2407_07310.compactSensorDecisionLanguage`,
  `compactPOMDPSensorDecisionLanguage`, `compactActuatorDecisionLanguage`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 3.1 & Appendix A,
  lines 237–247, 527–559): `Definitions 1–5` (Appendix A), weighted Set Cover (`line 238`),
  and `Problem 3` (`\textsc{SetCover} Problem`, `lines 244–246`).

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2407_07310
open scoped BigOperators ENNReal NNReal
open Computability

/-! ### Section 1: Complexity & Approximability Review -/
universe u v

/-- Abstract constrained maximization problem (`Computability.ComputableInPolyTime`,
`Computability.InP`, and `Computability.InNP` represent polynomial-time algorithms and P/NP). -/
structure MaxOptimizationProblem where
  /-- Problem instance carrier. -/
  Instance : Type u
  /-- Candidate solution carrier for an instance `I`. -/
  Solution : Instance → Type v
  /-- Feasibility constraint set on candidate solutions. -/
  feasibleSet : ∀ I : Instance, Set (Solution I)
  /-- Real-valued objective function to maximize over feasible solutions. -/
  objective : ∀ I : Instance, Solution I → ℝ
/-- Feasibility predicate `x ∈ P.feasibleSet I`. -/
@[expose] def MaxOptimizationProblem.IsFeasible (P : MaxOptimizationProblem) (I : P.Instance)
    (x : P.Solution I) : Prop :=
  x ∈ P.feasibleSet I
/-- Optimal objective value $\sup \{ f(I, x) \mid x \in \mathrm{feasibleSet}(I) \}$. -/
@[expose]
noncomputable def MaxOptimizationProblem.optValue (P : MaxOptimizationProblem) (I : P.Instance) :
    ℝ := sSup {y : ℝ | ∃ x : P.Solution I, P.IsFeasible I x ∧ P.objective I x = y}
lemma MaxOptimizationProblem.optValue_def (P : MaxOptimizationProblem) (I : P.Instance) :
    P.optValue I = sSup {y : ℝ | ∃ x : P.Solution I, P.IsFeasible I x ∧ P.objective I x = y} := rfl

/-- Abstract constrained minimization problem. -/
structure MinOptimizationProblem where
  /-- Problem instance carrier. -/
  Instance : Type u
  /-- Candidate solution carrier for an instance `I`. -/
  Solution : Instance → Type v
  /-- Feasibility constraint set on candidate solutions. -/
  feasibleSet : ∀ I : Instance, Set (Solution I)
  /-- Real-valued objective function to minimize over feasible solutions. -/
  objective : ∀ I : Instance, Solution I → ℝ
/-- Feasibility predicate `x ∈ P.feasibleSet I`. -/
@[expose] def MinOptimizationProblem.IsFeasible (P : MinOptimizationProblem) (I : P.Instance)
    (x : P.Solution I) : Prop :=
  x ∈ P.feasibleSet I
/-- Optimal objective value $\inf \{ f(I, x) \mid x \in \mathrm{feasibleSet}(I) \}$. -/
@[expose]
noncomputable def MinOptimizationProblem.optValue (P : MinOptimizationProblem) (I : P.Instance) :
    ℝ := sInf {y : ℝ | ∃ x : P.Solution I, P.IsFeasible I x ∧ P.objective I x = y}
lemma MinOptimizationProblem.optValue_def (P : MinOptimizationProblem) (I : P.Instance) :
    P.optValue I = sInf {y : ℝ | ∃ x : P.Solution I, P.IsFeasible I x ∧ P.objective I x = y} := rfl

/-- Canonical `MaxOptimizationProblem` for `fMDP-SS` (`SensorSelectionProblem`). -/
@[expose] noncomputable def sensorSelectionMaxProblem : MaxOptimizationProblem where
  Instance := SensorSelectionProblem; Solution := fun S ↦ Finset (Fin S.numSensors)
  feasibleSet := fun S ↦ {Γ | S.IsFeasible Γ}; objective := SensorSelectionProblem.optReturn
@[simp, grind =] lemma sensorSelectionMaxProblem_optValue (S : SensorSelectionProblem) :
    sensorSelectionMaxProblem.optValue S = S.optBudgetedReturn := rfl
/-- Canonical `MaxOptimizationProblem` for `POMDP-SS` (`POMDPSensorProblem`). -/
@[expose] noncomputable def pomdpSensorMaxProblem : MaxOptimizationProblem where
  Instance := POMDPSensorProblem; Solution := fun P ↦ Finset (Fin P.numSensors)
  feasibleSet := fun P ↦ {Γ | P.IsFeasible Γ}; objective := POMDPSensorProblem.optReturn
@[simp, grind =] lemma pomdpSensorMaxProblem_optValue (P : POMDPSensorProblem) :
    pomdpSensorMaxProblem.optValue P = P.optBudgetedReturn := rfl
/-- Canonical `MaxOptimizationProblem` for `fMDP-AS` (`ActuatorSelectionProblem`). -/
@[expose] noncomputable def actuatorSelectionMaxProblem : MaxOptimizationProblem where
  Instance := ActuatorSelectionProblem; Solution := fun A ↦ Finset (Fin A.mdp.numActionVars)
  feasibleSet := fun A ↦ {ϒ | A.IsFeasible ϒ}; objective := ActuatorSelectionProblem.optReturn
@[simp, grind =] lemma actuatorSelectionMaxProblem_optValue (A : ActuatorSelectionProblem) :
    actuatorSelectionMaxProblem.optValue A = A.optBudgetedReturn := rfl

theorem isNPHard_of_setCover_reducible {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} {L : Set β}
    (hRed : PolyTimeManyOneReducible encodeSetCoverDecision eb setCoverLanguage L) :
    IsNPHard eb L :=
  IsNPHard.of_threeSAT_reducible (polyTimeManyOneReducible_threeSAT_setCover.trans hRed)
theorem isNPComplete_of_setCover_reducible {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} {L : Set β}
    (hNP : InNP eb L)
    (hRed : PolyTimeManyOneReducible encodeSetCoverDecision eb setCoverLanguage L) :
    IsNPComplete eb L :=
  IsNPComplete.of_threeSAT_reducible hNP (polyTimeManyOneReducible_threeSAT_setCover.trans hRed)
@[expose] def PEqNP : Prop :=
  {S : Set ThreeSATInstance | InP encodeThreeSAT S} =
    {S : Set ThreeSATInstance | InNP encodeThreeSAT S}
theorem pEqNP_of_setCover_reducible_inP {β βΓ : Type} {eb : β → List βΓ} {L : Set β}
    (hRed : PolyTimeManyOneReducible encodeSetCoverDecision eb setCoverLanguage L)
    (hInP : InP eb L) : PEqNP :=
  inP_threeSATLanguage_iff_eq.mp
    (InP.of_manyOneReducible (polyTimeManyOneReducible_threeSAT_setCover.trans hRed) hInP)
theorem pEqNP_iff_inP_of_setCover_reducible {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ}
    {L : Set β} (hNP : InNP eb L)
    (hRed : PolyTimeManyOneReducible encodeSetCoverDecision eb setCoverLanguage L) :
    PEqNP ↔ InP eb L :=
  ⟨fun hEq ↦ InP.of_manyOneReducible (polyTimeManyOneReducible_of_inNP_threeSAT hNP)
    (inP_threeSATLanguage_iff_eq.mpr hEq),
   fun hInP ↦ pEqNP_of_setCover_reducible_inP hRed hInP⟩

section ApproxAlg
variable {Inst Sol αΓ βΓ : Type}
/-- Polynomial-time `ratio`-approximation algorithm for a finite-subset maximization problem
over instances with `0 ≤ optVal I`. -/
@[expose]
def IsPolyTimeMaxApproxAlg (ea : Inst → List αΓ) (es : Sol → List βΓ) (numItems : Inst → ℕ)
    (decode : ∀ I : Inst, Sol → Finset (Fin (numItems I)))
    (IsFeasible : ∀ I : Inst, Finset (Fin (numItems I)) → Prop)
    (eval : ∀ I : Inst, Finset (Fin (numItems I)) → ℝ) (optVal ratio : Inst → ℝ)
    (alg : Inst → Sol) : Prop :=
  ComputableInPolyTime ea es alg ∧
    ∀ I : Inst, 0 ≤ optVal I →
      IsFeasible I (decode I (alg I)) ∧ ratio I * optVal I ≤ eval I (decode I (alg I))
lemma isPolyTimeMaxApproxAlg_def (ea : Inst → List αΓ) (es : Sol → List βΓ) (numItems : Inst → ℕ)
    (decode : ∀ I : Inst, Sol → Finset (Fin (numItems I)))
    (IsFeasible : ∀ I : Inst, Finset (Fin (numItems I)) → Prop)
    (eval : ∀ I : Inst, Finset (Fin (numItems I)) → ℝ) (optVal ratio : Inst → ℝ)
    (alg : Inst → Sol) :
    IsPolyTimeMaxApproxAlg ea es numItems decode IsFeasible eval optVal ratio alg =
      (ComputableInPolyTime ea es alg ∧ ∀ I : Inst, 0 ≤ optVal I →
        IsFeasible I (decode I (alg I)) ∧ ratio I * optVal I ≤ eval I (decode I (alg I))) := rfl
lemma isPolyTimeMaxApproxAlg_iff {ea : Inst → List αΓ} {es : Sol → List βΓ}
    {numItems : Inst → ℕ} {decode : ∀ I : Inst, Sol → Finset (Fin (numItems I))}
    {IsFeasible : ∀ I : Inst, Finset (Fin (numItems I)) → Prop}
    {eval : ∀ I : Inst, Finset (Fin (numItems I)) → ℝ} {optVal ratio : Inst → ℝ}
    {alg : Inst → Sol} :
    IsPolyTimeMaxApproxAlg ea es numItems decode IsFeasible eval optVal ratio alg ↔
      ComputableInPolyTime ea es alg ∧ ∀ I : Inst, 0 ≤ optVal I →
        IsFeasible I (decode I (alg I)) ∧ ratio I * optVal I ≤ eval I (decode I (alg I)) := Iff.rfl
end ApproxAlg

/-- Decodes a Boolean indicator list `bits : List Bool` into a subset of `Fin n`. -/
@[expose] def decodeBoolSubset (n : ℕ) (bits : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ bits.getD i.1 false = true
lemma decodeBoolSubset_def (n : ℕ) (bits : List Bool) :
    decodeBoolSubset n bits = Finset.univ.filter fun i : Fin n ↦ bits.getD i.1 false = true := rfl
@[simp, grind =] lemma mem_decodeBoolSubset_iff {n : ℕ} {bits : List Bool} {i : Fin n} :
    i ∈ decodeBoolSubset n bits ↔ bits.getD i.1 false = true := by simp [decodeBoolSubset]

/-! ### Section 2: Weighted and Uniform Set Cover -/
/-- Weighted Set Cover instance extending `Computability.SetCoverInstance` with subset costs. -/
structure WeightedSetCoverInstance extends SetCoverInstance where
  /-- Cost $c(S_j) \in \mathbb{R}_{\ge 0}$ of selecting subset $S_j$. -/
  cost : Fin numSets → ℝ
  /-- Nonnegativity $c(S_j) \ge 0$ of every subset cost. -/
  cost_nonneg : ∀ j, 0 ≤ cost j
namespace WeightedSetCoverInstance
/-- Total cost $\sum_{j \in C} c(S_j)$ of a selected collection `C`. -/
@[expose]
def coverCost (W : WeightedSetCoverInstance) (C : Finset (Fin W.numSets)) : ℝ := ∑ j ∈ C, W.cost j
@[grind =] lemma coverCost_def (W : WeightedSetCoverInstance) (C : Finset (Fin W.numSets)) :
    W.coverCost C = ∑ j ∈ C, W.cost j := rfl
lemma coverCost_nonneg (W : WeightedSetCoverInstance) (C : Finset (Fin W.numSets)) :
    0 ≤ W.coverCost C := Finset.sum_nonneg fun j _ ↦ W.cost_nonneg j
/-- Minimum weighted set cover objective (taking value `0` if uncoverable). -/
@[expose] noncomputable def minWeightedCoverCost (W : WeightedSetCoverInstance) : ℝ :=
  sInf {y : ℝ | ∃ C : Finset (Fin W.numSets), W.IsCover C ∧ W.coverCost C = y}
lemma minWeightedCoverCost_def (W : WeightedSetCoverInstance) : W.minWeightedCoverCost =
    sInf {y : ℝ | ∃ C : Finset (Fin W.numSets), W.IsCover C ∧ W.coverCost C = y} := rfl
theorem minWeightedCoverCost_le_coverCost {W : WeightedSetCoverInstance}
    {C : Finset (Fin W.numSets)} (hC : W.IsCover C) : W.minWeightedCoverCost ≤ W.coverCost C :=
  csInf_le ⟨0, fun _ ⟨D, _, hD⟩ ↦ hD ▸ W.coverCost_nonneg D⟩ ⟨C, hC, rfl⟩
theorem exists_isCover_coverCost_eq_minWeightedCoverCost {W : WeightedSetCoverInstance}
    (hcov : W.IsCoverable) :
    ∃ C : Finset (Fin W.numSets), W.IsCover C ∧ W.coverCost C = W.minWeightedCoverCost := by
  classical
  let covers := (Finset.univ : Finset (Finset (Fin W.numSets))).filter W.IsCover
  obtain ⟨C₀, hC₀⟩ := hcov
  obtain ⟨C, hCmem, hmin⟩ := covers.exists_min_image W.coverCost
    ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC₀⟩⟩
  have hC : W.IsCover C := (Finset.mem_filter.mp hCmem).2
  refine ⟨C, hC, le_antisymm ?_ (W.minWeightedCoverCost_le_coverCost hC)⟩
  exact le_csInf ⟨W.coverCost C, C, hC, rfl⟩ fun _ ⟨D, hD, heq⟩ ↦
    heq ▸ hmin D (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩)
theorem minWeightedCoverCost_eq_minCoverSize_of_unit_cost (W : WeightedSetCoverInstance)
    (hunit : ∀ j, W.cost j = 1) : W.minWeightedCoverCost = (W.minCoverSize : ℝ) := by
  have hcost : ∀ C : Finset (Fin W.numSets), W.coverCost C = (C.card : ℝ) := fun C ↦ by
    simp [coverCost_def, hunit]
  by_cases hcov : W.IsCoverable
  · obtain ⟨C₁, hC₁, heq₁⟩ := W.exists_isCover_coverCost_eq_minWeightedCoverCost hcov
    obtain ⟨C₂, hC₂, heq₂⟩ := W.exists_isCover_card_eq_minCoverSize hcov
    exact le_antisymm
      ((W.minWeightedCoverCost_le_coverCost hC₂).trans_eq (by rw [hcost C₂, heq₂]))
      (by rw [← heq₁, hcost C₁]; exact_mod_cast W.minCoverSize_le_card hC₁)
  · have hemp : {y : ℝ | ∃ C : Finset (Fin W.numSets), W.IsCover C ∧ W.coverCost C = y} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨C, hC, _⟩; exact hcov ⟨C, hC⟩
    rw [minWeightedCoverCost_def, hemp, Real.sInf_empty,
      W.minCoverSize_eq_zero_of_not_isCoverable hcov, Nat.cast_zero]
theorem unitCost_exists_cover_iff_mem_setCoverLanguage (W : WeightedSetCoverInstance)
    (hunit : ∀ j, W.cost j = 1) (k : ℕ) :
    (∃ C : Finset (Fin W.numSets), W.IsCover C ∧ W.coverCost C ≤ (k : ℝ)) ↔
      (W.toSetCoverInstance, k) ∈ setCoverLanguage := by
  rw [mem_setCoverLanguage_iff]
  exact exists_congr fun C ↦ and_congr_right fun _ ↦ by simp [coverCost_def, hunit]
end WeightedSetCoverInstance
/-- Canonical instantiation of `MinOptimizationProblem` for weighted Set Cover. -/
@[expose] noncomputable def weightedSetCoverMinProblem : MinOptimizationProblem where
  Instance := WeightedSetCoverInstance; Solution := fun W ↦ Finset (Fin W.numSets)
  feasibleSet := fun W ↦ {C | W.IsCover C}; objective := WeightedSetCoverInstance.coverCost
@[simp, grind =] lemma weightedSetCoverMinProblem_optValue (W : WeightedSetCoverInstance) :
    weightedSetCoverMinProblem.optValue W = W.minWeightedCoverCost := rfl
theorem setCoverDecision_isNPComplete : IsNPComplete encodeSetCoverDecision setCoverLanguage :=
  setCoverLanguage_isNPComplete

/-! ### Section 3: Genuine Compact Factored MDP, Sensor, and Actuator Representations -/

/-- Normalizes finite natural-number weights `w : Fin (c + 1) → ℕ` into a `PMF`, defaulting to
`PMF.pure fallback` when all weights are zero. -/
@[expose] noncomputable def finiteWeightPMF {c : ℕ} (w : Fin (c + 1) → ℕ)
    (fallback : Fin (c + 1)) : PMF (Fin (c + 1)) :=
  if h0 : (∑ x : Fin (c + 1), w x) = 0 then PMF.pure fallback
  else ⟨fun x ↦ (w x : ℝ≥0∞) / ((∑ y : Fin (c + 1), w y : ℕ) : ℝ≥0∞), by
    set tot : ℕ := ∑ y : Fin (c + 1), w y
    have hsum : (∑ x : Fin (c + 1), (w x : ℝ≥0∞)) = (tot : ℝ≥0∞) := by dsimp [tot]; norm_cast
    have hdiv : (∑ x : Fin (c + 1), (w x : ℝ≥0∞) / (tot : ℝ≥0∞)) = 1 := by
      simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, hsum,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h0) (ENNReal.natCast_ne_top tot)]
    simpa [← hdiv] using hasSum_fintype (fun x : Fin (c + 1) ↦ (w x : ℝ≥0∞) / (tot : ℝ≥0∞))⟩
lemma finiteWeightPMF_apply_of_ne_zero {c : ℕ} (w : Fin (c + 1) → ℕ) (fallback : Fin (c + 1))
    (htot : (∑ x : Fin (c + 1), w x) ≠ 0) (x : Fin (c + 1)) :
    finiteWeightPMF w fallback x = (w x : ℝ≥0∞) / ((∑ y : Fin (c + 1), w y : ℕ) : ℝ≥0∞) := by
  simp only [finiteWeightPMF, htot, ↓reduceDIte]; rfl
@[simp] lemma finiteWeightPMF_of_eq_zero {c : ℕ} (w : Fin (c + 1) → ℕ) (fallback : Fin (c + 1))
    (htot : (∑ x : Fin (c + 1), w x) = 0) : finiteWeightPMF w fallback = PMF.pure fallback := by
  simp only [finiteWeightPMF, htot, ↓reduceDIte]

/-- Pure finite-data compact DBN and additive-clause representation of factored MDP dynamics and
rewards (without an initial distribution or initial state). -/
structure CompactFactoredDynamics where
  /-- Number of state variables `n`. -/
  numStateVars : ℕ
  /-- Local state cardinalities minus one (`stateCard i = stateCardMinusOne.getD i 0 + 1`). -/
  stateCardMinusOne : List ℕ
  /-- Number of action variables `m`. -/
  numActionVars : ℕ
  /-- Local action cardinalities minus one (`actionCard j = actionCardMinusOne.getD j 0 + 1`). -/
  actionCardMinusOne : List ℕ
  /-- Action-variable parent index for each state variable `i` (defaults to `i`). -/
  actParent : List ℕ
  /-- Flat row-major unnormalized transition weights for `(i, s_i, a_{parent(i)}, s'_i)`. -/
  transWeights : List ℕ
  /-- Common positive reward denominator minus one (`D_r = rewardDenMinusOne + 1`). -/
  rewardDenMinusOne : ℕ
  /-- Flat row-major positive local state-action reward numerators. -/
  localRewardPos : List ℕ
  /-- Flat row-major negative local state-action reward numerators. -/
  localRewardNeg : List ℕ
  /-- Additive conjunctive-disjunctive state-clause rewards `(weightNum, disjs)`. -/
  clauseRewards : List (ℕ × List (List (ℕ × ℕ)))
  /-- Discount numerator (`γ = discountNum / (discountNum + discountDenExtra + 1)`). -/
  discountNum : ℕ
  /-- Extra discount denominator offset ensuring `0 ≤ γ < 1`. -/
  discountDenExtra : ℕ

namespace CompactFactoredDynamics
variable (M : CompactFactoredDynamics)
/-- Local state cardinality `≥ 1` at coordinate `i`. -/
@[expose] def stateCard (i : ℕ) : ℕ := M.stateCardMinusOne.getD i 0 + 1
lemma stateCard_def (i : ℕ) : M.stateCard i = M.stateCardMinusOne.getD i 0 + 1 := rfl
lemma stateCard_pos (i : ℕ) : 0 < M.stateCard i := Nat.succ_pos _
/-- Local action cardinality `≥ 1` at action variable `j`. -/
@[expose] def actionCard (j : ℕ) : ℕ := M.actionCardMinusOne.getD j 0 + 1
lemma actionCard_def (j : ℕ) : M.actionCard j = M.actionCardMinusOne.getD j 0 + 1 := rfl
lemma actionCard_pos (j : ℕ) : 0 < M.actionCard j := Nat.succ_pos _
/-- Action variable index governing state coordinate `i` (`actParent.getD i i`). -/
@[expose] def parentActIdx (i : ℕ) : ℕ := M.actParent.getD i i
lemma parentActIdx_def (i : ℕ) : M.parentActIdx i = M.actParent.getD i i := rfl
/-- Effective action cardinality for state coordinate `i`. -/
@[expose] def parentActCard (i : ℕ) : ℕ :=
  if M.parentActIdx i < M.numActionVars then M.actionCard (M.parentActIdx i) else 1
lemma parentActCard_def (i : ℕ) : M.parentActCard i =
    if M.parentActIdx i < M.numActionVars then M.actionCard (M.parentActIdx i) else 1 := rfl
/-- Extracts the local action integer governing state coordinate `i` from a joint action `a`. -/
@[expose] def localActVal (a : ∀ j : Fin M.numActionVars, Fin (M.actionCard j.1))
    (i : Fin M.numStateVars) : ℕ :=
  if h : M.parentActIdx i.1 < M.numActionVars then (a ⟨M.parentActIdx i.1, h⟩).1 else 0
lemma localActVal_def (a : ∀ j : Fin M.numActionVars, Fin (M.actionCard j.1))
    (i : Fin M.numStateVars) : M.localActVal a i =
      if h : M.parentActIdx i.1 < M.numActionVars then (a ⟨M.parentActIdx i.1, h⟩).1 else 0 := rfl

/-- Local coordinate transition `PMF` at state variable `i`. -/
@[expose]
noncomputable def localTransition (i : Fin M.numStateVars) (si : Fin (M.stateCard i.1))
    (ai : ℕ) : PMF (Fin (M.stateCard i.1)) :=
  let off := ∑ k ∈ Finset.range i.1, M.stateCard k * M.parentActCard k * M.stateCard k
  finiteWeightPMF (fun s' : Fin (M.stateCard i.1) ↦
    M.transWeights.getD (off + (si.1 * M.parentActCard i.1 + ai) * M.stateCard i.1 + s'.1) 0) si
lemma localTransition_def (i : Fin M.numStateVars) (si : Fin (M.stateCard i.1)) (ai : ℕ) :
    M.localTransition i si ai = finiteWeightPMF (fun s' : Fin (M.stateCard i.1) ↦
      M.transWeights.getD ((∑ k ∈ Finset.range i.1,
        M.stateCard k * M.parentActCard k * M.stateCard k) +
          (si.1 * M.parentActCard i.1 + ai) * M.stateCard i.1 + s'.1) 0) si := rfl
/-- Common positive reward denominator `(M.rewardDenMinusOne + 1 : ℝ)`. -/
@[expose] def rewardDenom : ℝ := (M.rewardDenMinusOne : ℝ) + 1
lemma rewardDenom_def : M.rewardDenom = (M.rewardDenMinusOne : ℝ) + 1 := rfl
lemma rewardDenom_pos : 0 < M.rewardDenom := by dsimp only [rewardDenom]; positivity
/-- Evaluates whether a conjunctive-disjunctive state clause `disjs` holds on joint state `s`. -/
@[expose] def evalStateClause (s : ∀ i : Fin M.numStateVars, Fin (M.stateCard i.1))
    (disjs : List (List (ℕ × ℕ))) : Bool :=
  disjs.all fun disj ↦ disj.any fun p ↦ decide (∃ h : p.1 < M.numStateVars, (s ⟨p.1, h⟩).1 = p.2)
lemma evalStateClause_def (s : ∀ i : Fin M.numStateVars, Fin (M.stateCard i.1))
    (disjs : List (List (ℕ × ℕ))) : M.evalStateClause s disjs = (disjs.all fun disj ↦
      disj.any fun p ↦ decide (∃ h : p.1 < M.numStateVars, (s ⟨p.1, h⟩).1 = p.2)) := rfl
/-- Evaluates the total immediate reward of `M` at `(s, a)`. -/
@[expose] noncomputable def evalReward (s : ∀ i : Fin M.numStateVars, Fin (M.stateCard i.1))
    (a : ∀ j : Fin M.numActionVars, Fin (M.actionCard j.1)) : ℝ :=
  (∑ i : Fin M.numStateVars,
    let idx := (∑ k ∈ Finset.range i.1, M.stateCard k * M.parentActCard k) +
      (s i).1 * M.parentActCard i.1 + M.localActVal a i
    ((M.localRewardPos.getD idx 0 : ℝ) - (M.localRewardNeg.getD idx 0 : ℝ)) / M.rewardDenom) +
  ((M.clauseRewards.map fun c ↦
    if M.evalStateClause s c.2 then (c.1 : ℝ) / M.rewardDenom else 0).sum)
lemma evalReward_def (s : ∀ i : Fin M.numStateVars, Fin (M.stateCard i.1))
    (a : ∀ j : Fin M.numActionVars, Fin (M.actionCard j.1)) :
    M.evalReward s a = (∑ i : Fin M.numStateVars,
      let idx := (∑ k ∈ Finset.range i.1, M.stateCard k * M.parentActCard k) +
        (s i).1 * M.parentActCard i.1 + M.localActVal a i
      ((M.localRewardPos.getD idx 0 : ℝ) - (M.localRewardNeg.getD idx 0 : ℝ)) / M.rewardDenom) +
      ((M.clauseRewards.map fun c ↦
        if M.evalStateClause s c.2 then (c.1 : ℝ) / M.rewardDenom else 0).sum) := rfl
/-- Rational discount factor $\gamma \in [0, 1)$. -/
@[expose] noncomputable def discountVal : ℝ :=
  (M.discountNum : ℝ) / ((M.discountNum : ℝ) + (M.discountDenExtra : ℝ) + 1)
lemma discountVal_def :
    M.discountVal = (M.discountNum : ℝ) / ((M.discountNum : ℝ) + (M.discountDenExtra : ℝ) + 1) :=
  rfl
lemma discountVal_nonneg : 0 ≤ M.discountVal := by dsimp only [discountVal]; positivity
lemma discountVal_lt_one : M.discountVal < 1 := by
  dsimp only [discountVal]; rw [div_lt_one (by positivity)]; linarith
/-- Semantic interpretation of `CompactFactoredDynamics` with a given initial belief `initBelief`
as a `FactoredMDP`. -/
@[expose] noncomputable def toFactoredMDPWithInit
    (initBelief : PMF (∀ i : Fin M.numStateVars, Fin (M.stateCard i.1))) : FactoredMDP where
  numStateVars := M.numStateVars; StateVar := fun i ↦ Fin (M.stateCard i.1)
  instFintypeStateVar := fun _ ↦ inferInstance
  instNonemptyStateVar := fun i ↦ ⟨⟨0, M.stateCard_pos i.1⟩⟩
  numActionVars := M.numActionVars; ActionVar := fun j ↦ Fin (M.actionCard j.1)
  instFintypeActionVar := fun _ ↦ inferInstance
  instNonemptyActionVar := fun j ↦ ⟨⟨0, M.actionCard_pos j.1⟩⟩
  transition := fun s a ↦ piPMF fun i ↦ M.localTransition i (s i) (M.localActVal a i)
  reward := M.evalReward; discount := M.discountVal
  discount_nonneg := M.discountVal_nonneg; discount_lt_one := M.discountVal_lt_one
  initialBelief := initBelief
@[simp] lemma toFactoredMDPWithInit_numStateVars
    (initBelief : PMF (∀ i : Fin M.numStateVars, Fin (M.stateCard i.1))) :
    (M.toFactoredMDPWithInit initBelief).numStateVars = M.numStateVars := rfl
@[simp] lemma toFactoredMDPWithInit_numActionVars
    (initBelief : PMF (∀ i : Fin M.numStateVars, Fin (M.stateCard i.1))) :
    (M.toFactoredMDPWithInit initBelief).numActionVars = M.numActionVars := rfl
@[simp] lemma toFactoredMDPWithInit_discount
    (initBelief : PMF (∀ i : Fin M.numStateVars, Fin (M.stateCard i.1))) :
    (M.toFactoredMDPWithInit initBelief).discount = M.discountVal := rfl
lemma toFactoredMDPWithInit_transition
    (initBelief : PMF (∀ i : Fin M.numStateVars, Fin (M.stateCard i.1)))
    (s : (M.toFactoredMDPWithInit initBelief).StateSpace)
    (a : (M.toFactoredMDPWithInit initBelief).ActionSpace) :
    (M.toFactoredMDPWithInit initBelief).transition s a =
      piPMF fun i ↦ M.localTransition i (s i) (M.localActVal a i) := rfl
lemma toFactoredMDPWithInit_reward
    (initBelief : PMF (∀ i : Fin M.numStateVars, Fin (M.stateCard i.1)))
    (s : (M.toFactoredMDPWithInit initBelief).StateSpace)
    (a : (M.toFactoredMDPWithInit initBelief).ActionSpace) :
    (M.toFactoredMDPWithInit initBelief).reward s a = M.evalReward s a := rfl
@[simp] lemma toFactoredMDPWithInit_initialBelief
    (initBelief : PMF (∀ i : Fin M.numStateVars, Fin (M.stateCard i.1))) :
    (M.toFactoredMDPWithInit initBelief).initialBelief = initBelief := rfl
end CompactFactoredDynamics

/-- Pure finite-data compact DBN and additive-clause representation of a factored MDP together
with unnormalized local initial belief weights. -/
structure CompactFactoredMDP extends CompactFactoredDynamics where
  /-- Flat row-major unnormalized initial belief weights for `(i, s_i)`. -/
  initWeights : List ℕ

namespace CompactFactoredMDP
variable (M : CompactFactoredMDP)
lemma stateCard_def (i : ℕ) : M.stateCard i = M.stateCardMinusOne.getD i 0 + 1 := rfl
lemma actionCard_def (j : ℕ) : M.actionCard j = M.actionCardMinusOne.getD j 0 + 1 := rfl
lemma parentActIdx_def (i : ℕ) : M.parentActIdx i = M.actParent.getD i i := rfl
lemma parentActCard_def (i : ℕ) : M.parentActCard i =
    if M.parentActIdx i < M.numActionVars then M.actionCard (M.parentActIdx i) else 1 := rfl
lemma localActVal_def (a : ∀ j : Fin M.numActionVars, Fin (M.actionCard j.1))
    (i : Fin M.numStateVars) : M.localActVal a i =
      if h : M.parentActIdx i.1 < M.numActionVars then (a ⟨M.parentActIdx i.1, h⟩).1 else 0 := rfl
lemma localTransition_def (i : Fin M.numStateVars) (si : Fin (M.stateCard i.1)) (ai : ℕ) :
    M.localTransition i si ai = finiteWeightPMF (fun s' : Fin (M.stateCard i.1) ↦
      M.transWeights.getD ((∑ k ∈ Finset.range i.1,
        M.stateCard k * M.parentActCard k * M.stateCard k) +
          (si.1 * M.parentActCard i.1 + ai) * M.stateCard i.1 + s'.1) 0) si := rfl
/-- Local coordinate initial belief `PMF` at state variable `i`. -/
@[expose]
noncomputable def localInitBelief (i : Fin M.numStateVars) : PMF (Fin (M.stateCard i.1)) :=
  finiteWeightPMF (fun s : Fin (M.stateCard i.1) ↦
    M.initWeights.getD ((∑ k ∈ Finset.range i.1, M.stateCard k) + s.1) 0) ⟨0, M.stateCard_pos i.1⟩
lemma localInitBelief_def (i : Fin M.numStateVars) : M.localInitBelief i = finiteWeightPMF
    (fun s : Fin (M.stateCard i.1) ↦
      M.initWeights.getD ((∑ k ∈ Finset.range i.1, M.stateCard k) + s.1) 0)
    ⟨0, M.stateCard_pos i.1⟩ := rfl
lemma rewardDenom_def : M.rewardDenom = (M.rewardDenMinusOne : ℝ) + 1 := rfl
lemma evalStateClause_def (s : ∀ i : Fin M.numStateVars, Fin (M.stateCard i.1))
    (disjs : List (List (ℕ × ℕ))) : M.evalStateClause s disjs = (disjs.all fun disj ↦
      disj.any fun p ↦ decide (∃ h : p.1 < M.numStateVars, (s ⟨p.1, h⟩).1 = p.2)) := rfl
lemma evalReward_def (s : ∀ i : Fin M.numStateVars, Fin (M.stateCard i.1))
    (a : ∀ j : Fin M.numActionVars, Fin (M.actionCard j.1)) :
    M.evalReward s a = (∑ i : Fin M.numStateVars,
      let idx := (∑ k ∈ Finset.range i.1, M.stateCard k * M.parentActCard k) +
        (s i).1 * M.parentActCard i.1 + M.localActVal a i
      ((M.localRewardPos.getD idx 0 : ℝ) - (M.localRewardNeg.getD idx 0 : ℝ)) / M.rewardDenom) +
      ((M.clauseRewards.map fun c ↦
        if M.evalStateClause s c.2 then (c.1 : ℝ) / M.rewardDenom else 0).sum) := rfl
lemma discountVal_def :
    M.discountVal = (M.discountNum : ℝ) / ((M.discountNum : ℝ) + (M.discountDenExtra : ℝ) + 1) :=
  rfl
/-- Semantic interpretation of a `CompactFactoredMDP` as a `FactoredMDP`. -/
@[expose] noncomputable def toFactoredMDP : FactoredMDP :=
  M.toCompactFactoredDynamics.toFactoredMDPWithInit (piPMF M.localInitBelief)
lemma toFactoredMDP_def :
    M.toFactoredMDP = M.toCompactFactoredDynamics.toFactoredMDPWithInit (piPMF M.localInitBelief) :=
  rfl
@[simp] lemma toFactoredMDP_numStateVars : M.toFactoredMDP.numStateVars = M.numStateVars := rfl
@[simp] lemma toFactoredMDP_numActionVars : M.toFactoredMDP.numActionVars = M.numActionVars := rfl
@[simp] lemma toFactoredMDP_discount : M.toFactoredMDP.discount = M.discountVal := rfl
lemma toFactoredMDP_transition (s : M.toFactoredMDP.StateSpace) (a : M.toFactoredMDP.ActionSpace) :
    M.toFactoredMDP.transition s a =
      piPMF fun i ↦ M.localTransition i (s i) (M.localActVal a i) := rfl
lemma toFactoredMDP_reward (s : M.toFactoredMDP.StateSpace) (a : M.toFactoredMDP.ActionSpace) :
    M.toFactoredMDP.reward s a = M.evalReward s a := rfl
lemma toFactoredMDP_initialBelief : M.toFactoredMDP.initialBelief = piPMF M.localInitBelief := rfl
end CompactFactoredMDP

/-- Compact finite-data instance of Design-Time Sensor Selection (`fMDP-SS`). -/
structure CompactSensorInstance where
  /-- Underlying compactly encoded factored MDP. -/
  mdp : CompactFactoredMDP
  /-- Number of candidate sensors `|Ω|`. -/
  numSensors : ℕ
  /-- State variable index noiselessly measured by sensor `k` (defaults to `k.1`). -/
  sensorTargetVar : List ℕ
  /-- Numerators of sensor selection costs (defaults to `1`). -/
  sensorCostNums : List ℕ
  /-- Common cost and budget denominator minus one (`D_c = costDenMinusOne + 1`). -/
  costDenMinusOne : ℕ
  /-- Sensor budget numerator minus one (`(budgetNumMinusOne + 1) / (costDenMinusOne + 1)`). -/
  budgetNumMinusOne : ℕ

namespace CompactSensorInstance
variable (I : CompactSensorInstance)
/-- Target state variable index measured by sensor `k`. -/
@[expose] def targetIdx (k : Fin I.numSensors) : ℕ := I.sensorTargetVar.getD k.1 k.1
lemma targetIdx_def (k : Fin I.numSensors) : I.targetIdx k = I.sensorTargetVar.getD k.1 k.1 := rfl
/-- Observation alphabet of sensor `k` in `I`. -/
@[expose] def SensorObsType (k : Fin I.numSensors) : Type :=
  if I.targetIdx k < I.mdp.numStateVars then Fin (I.mdp.stateCard (I.targetIdx k)) else Fin 1
instance instFintypeSensorObsType (k : Fin I.numSensors) : Fintype (I.SensorObsType k) := by
  dsimp only [SensorObsType]; split_ifs <;> infer_instance
instance instNonemptySensorObsType (k : Fin I.numSensors) : Nonempty (I.SensorObsType k) := by
  dsimp only [SensorObsType]; split_ifs
  · exact ⟨⟨0, I.mdp.stateCard_pos _⟩⟩
  · exact ⟨0⟩
/-- Equivalence identifying `I.SensorObsType k` when `I.targetIdx k < I.mdp.numStateVars`. -/
@[expose]
def sensorObsEquivOfLt (k : Fin I.numSensors) (h : I.targetIdx k < I.mdp.numStateVars) :
    I.SensorObsType k ≃ Fin (I.mdp.stateCard (I.targetIdx k)) :=
  Equiv.cast (by simp only [SensorObsType, h, ↓reduceIte])
/-- Noiseless coordinate observation kernel of sensor `k` in `I`. -/
@[expose]
noncomputable def sensorObsKernel (k : Fin I.numSensors) (s : I.mdp.toFactoredMDP.StateSpace) :
    PMF (I.SensorObsType k) :=
  if h : I.targetIdx k < I.mdp.numStateVars then
    (PMF.pure (s ⟨I.targetIdx k, h⟩)).map (I.sensorObsEquivOfLt k h).symm
  else (PMF.pure (0 : Fin 1)).map (Equiv.cast (by simp only [SensorObsType, h, ↓reduceIte])).symm
lemma sensorObsKernel_of_lt (k : Fin I.numSensors) (h : I.targetIdx k < I.mdp.numStateVars)
    (s : I.mdp.toFactoredMDP.StateSpace) : I.sensorObsKernel k s =
      (PMF.pure (s ⟨I.targetIdx k, h⟩)).map (I.sensorObsEquivOfLt k h).symm := by
  simp only [sensorObsKernel, h, ↓reduceDIte]

/-- Semantic interpretation of `I : CompactSensorInstance` as a `SensorSelectionProblem`. -/
@[expose] noncomputable def toSensorSelectionProblem : SensorSelectionProblem where
  mdp := I.mdp.toFactoredMDP; numSensors := I.numSensors; SensorObs := I.SensorObsType
  instFintypeSensorObs := I.instFintypeSensorObsType
  instNonemptySensorObs := I.instNonemptySensorObsType; sensorKernel := I.sensorObsKernel
  sensorCost := fun k ↦ (I.sensorCostNums.getD k.1 1 : ℝ) / ((I.costDenMinusOne : ℝ) + 1)
  sensorCost_nonneg := fun _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)
  budget := ((I.budgetNumMinusOne : ℝ) + 1) / ((I.costDenMinusOne : ℝ) + 1)
  budget_pos := div_pos (by positivity) (by positivity)
@[simp] lemma toSensorSelectionProblem_mdp : I.toSensorSelectionProblem.mdp = I.mdp.toFactoredMDP :=
  rfl
@[simp] lemma toSensorSelectionProblem_numSensors :
    I.toSensorSelectionProblem.numSensors = I.numSensors := rfl
lemma toSensorSelectionProblem_sensorKernel (k : Fin I.numSensors)
    (s : I.mdp.toFactoredMDP.StateSpace) :
    I.toSensorSelectionProblem.sensorKernel k s = I.sensorObsKernel k s := rfl
lemma toSensorSelectionProblem_sensorCost (k : Fin I.numSensors) :
    I.toSensorSelectionProblem.sensorCost k =
      (I.sensorCostNums.getD k.1 1 : ℝ) / ((I.costDenMinusOne : ℝ) + 1) := rfl
lemma toSensorSelectionProblem_budget : I.toSensorSelectionProblem.budget =
    ((I.budgetNumMinusOne : ℝ) + 1) / ((I.costDenMinusOne : ℝ) + 1) := rfl

/-- Semantic interpretation of `I : CompactSensorInstance` as a `POMDPSensorProblem`. -/
@[expose] noncomputable def toPOMDPSensorProblem : POMDPSensorProblem :=
  I.toSensorSelectionProblem.toPOMDPSensorProblem
lemma toPOMDPSensorProblem_def :
    I.toPOMDPSensorProblem = I.toSensorSelectionProblem.toPOMDPSensorProblem := rfl
/-- Predicate asserting that all candidate sensors in `I` have identical installation cost. -/
@[expose] def HasUniformSensorCosts : Prop :=
  ∀ k₁ k₂ : Fin I.numSensors,
    I.toSensorSelectionProblem.sensorCost k₁ = I.toSensorSelectionProblem.sensorCost k₂
@[grind =] lemma hasUniformSensorCosts_iff : I.HasUniformSensorCosts ↔
    ∀ k₁ k₂ : Fin I.numSensors,
      I.toSensorSelectionProblem.sensorCost k₁ = I.toSensorSelectionProblem.sensorCost k₂ := Iff.rfl
end CompactSensorInstance

/-- Compact finite-data instance of Design-Time Actuator Selection (`fMDP-AS`). -/
structure CompactActuatorInstance where
  /-- Underlying compactly encoded factored MDP dynamics and rewards. -/
  mdp : CompactFactoredDynamics
  /-- Initial state variable values (taken modulo `stateCard i`). -/
  initStateVals : List ℕ
  /-- Unselected default local action indices (taken modulo `actionCard j`). -/
  defaultActionVals : List ℕ
  /-- Numerators of actuator selection costs (defaults to `1`). -/
  actuatorCostNums : List ℕ
  /-- Common cost and budget denominator minus one (`D_c = costDenMinusOne + 1`). -/
  costDenMinusOne : ℕ
  /-- Actuator budget numerator minus one (`(budgetNumMinusOne + 1) / (costDenMinusOne + 1)`). -/
  budgetNumMinusOne : ℕ

namespace CompactActuatorInstance
variable (I : CompactActuatorInstance)
/-- Deterministic initial state $s_0$ decoded from `initStateVals`. -/
@[expose] def initState : ∀ i : Fin I.mdp.numStateVars, Fin (I.mdp.stateCard i.1) :=
  fun i ↦ ⟨I.initStateVals.getD i.1 0 % I.mdp.stateCard i.1,
    Nat.mod_lt _ (I.mdp.stateCard_pos i.1)⟩
lemma initState_apply (i : Fin I.mdp.numStateVars) :
    (I.initState i).1 = I.initStateVals.getD i.1 0 % I.mdp.stateCard i.1 := rfl
/-- Semantic factored MDP with deterministic initial state `I.initState`. -/
@[expose] noncomputable def toFactoredMDP : FactoredMDP :=
  I.mdp.toFactoredMDPWithInit (PMF.pure I.initState)
lemma toFactoredMDP_def :
    I.toFactoredMDP = I.mdp.toFactoredMDPWithInit (PMF.pure I.initState) := rfl
@[simp] lemma toFactoredMDP_numStateVars :
    I.toFactoredMDP.numStateVars = I.mdp.numStateVars := rfl
@[simp] lemma toFactoredMDP_numActionVars :
    I.toFactoredMDP.numActionVars = I.mdp.numActionVars := rfl
@[simp] lemma toFactoredMDP_discount :
    I.toFactoredMDP.discount = I.mdp.discountVal := rfl
lemma toFactoredMDP_transition (s : I.toFactoredMDP.StateSpace)
    (a : I.toFactoredMDP.ActionSpace) :
    I.toFactoredMDP.transition s a =
      piPMF fun i ↦ I.mdp.localTransition i (s i) (I.mdp.localActVal a i) := rfl
lemma toFactoredMDP_reward (s : I.toFactoredMDP.StateSpace) (a : I.toFactoredMDP.ActionSpace) :
    I.toFactoredMDP.reward s a = I.mdp.evalReward s a := rfl
@[simp] lemma toFactoredMDP_initialBelief :
    I.toFactoredMDP.initialBelief = PMF.pure I.initState := rfl
/-- Semantic interpretation of `I : CompactActuatorInstance` as an `ActuatorSelectionProblem`. -/
@[expose] noncomputable def toActuatorSelectionProblem : ActuatorSelectionProblem where
  mdp := I.toFactoredMDP
  initState := I.initState
  initialBelief_eq := rfl
  defaultAction := fun j ↦ ⟨(I.defaultActionVals.getD j.1 0) % I.mdp.actionCard j.1,
    Nat.mod_lt _ (I.mdp.actionCard_pos j.1)⟩
  actuatorCost := fun j ↦ (I.actuatorCostNums.getD j.1 1 : ℝ) / ((I.costDenMinusOne : ℝ) + 1)
  actuatorCost_nonneg := fun _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)
  budget := ((I.budgetNumMinusOne : ℝ) + 1) / ((I.costDenMinusOne : ℝ) + 1)
  budget_pos := div_pos (by positivity) (by positivity)
@[simp] lemma toActuatorSelectionProblem_mdp :
    I.toActuatorSelectionProblem.mdp = I.toFactoredMDP := rfl
@[simp] lemma toActuatorSelectionProblem_initState :
    I.toActuatorSelectionProblem.initState = I.initState := rfl
lemma toActuatorSelectionProblem_defaultAction (j : Fin I.mdp.numActionVars) :
    (I.toActuatorSelectionProblem.defaultAction j).1 =
      (I.defaultActionVals.getD j.1 0) % I.mdp.actionCard j.1 := rfl
lemma toActuatorSelectionProblem_actuatorCost (j : Fin I.mdp.numActionVars) :
    I.toActuatorSelectionProblem.actuatorCost j =
      (I.actuatorCostNums.getD j.1 1 : ℝ) / ((I.costDenMinusOne : ℝ) + 1) := rfl
lemma toActuatorSelectionProblem_budget : I.toActuatorSelectionProblem.budget =
    ((I.budgetNumMinusOne : ℝ) + 1) / ((I.costDenMinusOne : ℝ) + 1) := rfl
/-- Predicate asserting that all candidate actuators in `I` have identical installation cost. -/
@[expose] def HasUniformActuatorCosts : Prop :=
  ∀ j₁ j₂ : Fin I.mdp.numActionVars,
    I.toActuatorSelectionProblem.actuatorCost j₁ = I.toActuatorSelectionProblem.actuatorCost j₂
@[grind =] lemma hasUniformActuatorCosts_iff : I.HasUniformActuatorCosts ↔
    ∀ j₁ j₂ : Fin I.mdp.numActionVars, I.toActuatorSelectionProblem.actuatorCost j₁ =
      I.toActuatorSelectionProblem.actuatorCost j₂ := Iff.rfl
end CompactActuatorInstance

/-! ### Section 4: Injective Binary Encodings, Decision Languages, and Poly-Time Builders -/

/-- Prefix-free 2-bit delimiter escaping on `List Bool`. -/
@[expose]
def escapeBoolList (bs : List Bool) : List Bool := bs.flatMap (fun b ↦ [true, b]) ++ [false, false]
lemma escapeBoolList_def (bs : List Bool) :
    escapeBoolList bs = bs.flatMap (fun b ↦ [true, b]) ++ [false, false] := rfl
lemma escapeBoolList_ne_nil (bs : List Bool) : escapeBoolList bs ≠ [] := fun h ↦ by
  have hlen := congrArg List.length h; simp [escapeBoolList] at hlen
/-- Prefix-free encoding of `List ℕ` via `encodeUnaryNat` and `escapeBoolList`. -/
@[expose] def encodeNatList (xs : List ℕ) : List Bool := escapeBoolList (xs.flatMap encodeUnaryNat)
lemma encodeNatList_def (xs : List ℕ) :
    encodeNatList xs = escapeBoolList (xs.flatMap encodeUnaryNat) := rfl
/-- Prefix-free encoding of an atomic state-value literal `(idx, val)`. -/
@[expose] def encodeClauseLit (p : ℕ × ℕ) : List Bool := encodeUnaryNat p.1 ++ encodeUnaryNat p.2
lemma encodeClauseLit_def (p : ℕ × ℕ) :
    encodeClauseLit p = encodeUnaryNat p.1 ++ encodeUnaryNat p.2 := rfl
/-- Prefix-free encoding of a disjunction of state-value literals. -/
@[expose] def encodeClauseDisj (disj : List (ℕ × ℕ)) : List Bool :=
  escapeBoolList (disj.flatMap encodeClauseLit)
lemma encodeClauseDisj_def (disj : List (ℕ × ℕ)) :
    encodeClauseDisj disj = escapeBoolList (disj.flatMap encodeClauseLit) := rfl
/-- Prefix-free encoding of a conjunction of disjunctions. -/
@[expose] def encodeClauseDisjList (disjs : List (List (ℕ × ℕ))) : List Bool :=
  escapeBoolList (disjs.flatMap encodeClauseDisj)
lemma encodeClauseDisjList_def (disjs : List (List (ℕ × ℕ))) :
    encodeClauseDisjList disjs = escapeBoolList (disjs.flatMap encodeClauseDisj) := rfl
/-- Prefix-free encoding of a weighted conjunctive-disjunctive reward clause. -/
@[expose] def encodeSingleClause (c : ℕ × List (List (ℕ × ℕ))) : List Bool :=
  encodeUnaryNat c.1 ++ encodeClauseDisjList c.2
lemma encodeSingleClause_def (c : ℕ × List (List (ℕ × ℕ))) :
    encodeSingleClause c = encodeUnaryNat c.1 ++ encodeClauseDisjList c.2 := rfl
/-- Prefix-free encoding of a list of weighted reward clauses. -/
@[expose] def encodeClauseRewards (cs : List (ℕ × List (List (ℕ × ℕ)))) : List Bool :=
  escapeBoolList (cs.flatMap encodeSingleClause)
lemma encodeClauseRewards_def (cs : List (ℕ × List (List (ℕ × ℕ)))) :
    encodeClauseRewards cs = escapeBoolList (cs.flatMap encodeSingleClause) := rfl

/-- Canonical prefix-free `List Bool` encoding of `CompactFactoredDynamics`. -/
@[expose] def encodeCompactFactoredDynamics (M : CompactFactoredDynamics) : List Bool :=
  encodeUnaryNat M.numStateVars ++ encodeNatList M.stateCardMinusOne ++
  encodeUnaryNat M.numActionVars ++ encodeNatList M.actionCardMinusOne ++
  encodeNatList M.actParent ++ encodeNatList M.transWeights ++
  encodeUnaryNat M.rewardDenMinusOne ++ encodeNatList M.localRewardPos ++
  encodeNatList M.localRewardNeg ++ encodeClauseRewards M.clauseRewards ++
  encodeUnaryNat M.discountNum ++ encodeUnaryNat M.discountDenExtra
/-- Canonical prefix-free `List Bool` encoding of `CompactFactoredMDP`. -/
@[expose] def encodeCompactFactoredMDP (M : CompactFactoredMDP) : List Bool :=
  encodeCompactFactoredDynamics M.toCompactFactoredDynamics ++ encodeNatList M.initWeights
/-- Canonical prefix-free `List Bool` encoding of `CompactSensorInstance`. -/
@[expose] def encodeCompactSensor (I : CompactSensorInstance) : List Bool :=
  encodeCompactFactoredMDP I.mdp ++ encodeUnaryNat I.numSensors ++
  encodeNatList I.sensorTargetVar ++ encodeNatList I.sensorCostNums ++
  encodeUnaryNat I.costDenMinusOne ++ encodeUnaryNat I.budgetNumMinusOne
/-- Canonical prefix-free `List Bool` encoding of `CompactActuatorInstance`. -/
@[expose] def encodeCompactActuator (I : CompactActuatorInstance) : List Bool :=
  encodeCompactFactoredDynamics I.mdp ++ encodeNatList I.initStateVals ++
  encodeNatList I.defaultActionVals ++ encodeNatList I.actuatorCostNums ++
  encodeUnaryNat I.costDenMinusOne ++ encodeUnaryNat I.budgetNumMinusOne

/-- Decision carrier pairing a `CompactSensorInstance` with threshold `(num, den - 1)`. -/
abbrev CompactSensorDecisionInstance : Type := CompactSensorInstance × (ℕ × ℕ)
/-- Decision carrier pairing a `CompactActuatorInstance` with threshold `(num, den - 1)`. -/
abbrev CompactActuatorDecisionInstance : Type := CompactActuatorInstance × (ℕ × ℕ)
/-- Rational return threshold `(q.1 : ℝ) / (q.2 + 1)`. -/
@[expose] noncomputable def compactThresholdVal (q : ℕ × ℕ) : ℝ := (q.1 : ℝ) / ((q.2 : ℝ) + 1)
@[grind =] lemma compactThresholdVal_def (q : ℕ × ℕ) :
    compactThresholdVal q = (q.1 : ℝ) / ((q.2 : ℝ) + 1) := rfl
/-- Canonical `List Bool` encoding of `CompactSensorDecisionInstance`. -/
@[expose] def encodeCompactSensorDecision (p : CompactSensorDecisionInstance) : List Bool :=
  encodeCompactSensor p.1 ++ encodeUnaryNat p.2.1 ++ encodeUnaryNat p.2.2
/-- Canonical `List Bool` encoding of `CompactActuatorDecisionInstance`. -/
@[expose] def encodeCompactActuatorDecision (p : CompactActuatorDecisionInstance) : List Bool :=
  encodeCompactActuator p.1 ++ encodeUnaryNat p.2.1 ++ encodeUnaryNat p.2.2

/-- Decision language for `fMDP-SS` on `CompactSensorDecisionInstance`. -/
@[expose] def compactSensorDecisionLanguage : Set CompactSensorDecisionInstance :=
  {p | p.1.toSensorSelectionProblem.IsSensorSelectionYes (compactThresholdVal p.2)}
@[simp, grind =] lemma mem_compactSensorDecisionLanguage_iff {p : CompactSensorDecisionInstance} :
    p ∈ compactSensorDecisionLanguage ↔
      p.1.toSensorSelectionProblem.IsSensorSelectionYes (compactThresholdVal p.2) := Iff.rfl
/-- Decision language for `POMDP-SS` on `CompactSensorDecisionInstance`. -/
@[expose] def compactPOMDPSensorDecisionLanguage : Set CompactSensorDecisionInstance :=
  {p | p.1.toPOMDPSensorProblem.IsPOMDPSensorYes (compactThresholdVal p.2)}
@[simp, grind =] lemma mem_compactPOMDPSensorDecisionLanguage_iff
    {p : CompactSensorDecisionInstance} : p ∈ compactPOMDPSensorDecisionLanguage ↔
      p.1.toPOMDPSensorProblem.IsPOMDPSensorYes (compactThresholdVal p.2) := Iff.rfl
theorem compactPOMDPSensorDecisionLanguage_eq :
    compactPOMDPSensorDecisionLanguage = compactSensorDecisionLanguage := by
  ext p; rw [mem_compactPOMDPSensorDecisionLanguage_iff, mem_compactSensorDecisionLanguage_iff,
    CompactSensorInstance.toPOMDPSensorProblem_def, POMDPSensorProblem.isPOMDPSensorYes_iff,
    SensorSelectionProblem.isSensorSelectionYes_iff]
  let S := p.1.toSensorSelectionProblem
  exact exists_congr fun (Γ : Finset (Fin S.numSensors)) ↦ and_congr
    (S.isFeasible_toPOMDPSensorProblem_iff Γ) (by rw [S.optReturn_toPOMDPSensorProblem Γ])
/-- Decision language for `fMDP-AS` on `CompactActuatorDecisionInstance`. -/
@[expose] def compactActuatorDecisionLanguage : Set CompactActuatorDecisionInstance :=
  {p | p.1.toActuatorSelectionProblem.IsActuatorSelectionYes (compactThresholdVal p.2)}
@[simp, grind =] lemma mem_compactActuatorDecisionLanguage_iff
    {p : CompactActuatorDecisionInstance} : p ∈ compactActuatorDecisionLanguage ↔
      p.1.toActuatorSelectionProblem.IsActuatorSelectionYes (compactThresholdVal p.2) := Iff.rfl

section EncodingInjectivity
private def IsPrefixFreeBool {α : Type*} (e : α → List Bool) : Prop :=
  ∀ ⦃x₁ x₂ : α⦄ ⦃r₁ r₂ : List Bool⦄, e x₁ ++ r₁ = e x₂ ++ r₂ → x₁ = x₂ ∧ r₁ = r₂
private lemma IsPrefixFreeBool.injective {α : Type*} {e : α → List Bool}
    (he : IsPrefixFreeBool e) : Function.Injective e := fun x₁ x₂ h ↦
  (he (r₁ := []) (r₂ := []) (by rw [List.append_nil, List.append_nil, h])).1
private lemma IsPrefixFreeBool.prod {α β : Type*} {e₁ : α → List Bool} {e₂ : β → List Bool}
    (h₁ : IsPrefixFreeBool e₁) (h₂ : IsPrefixFreeBool e₂) :
    IsPrefixFreeBool (fun p : α × β ↦ e₁ p.1 ++ e₂ p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ r₁ r₂ h; rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨ha, h'⟩ := h₁ h; obtain ⟨hb, hr⟩ := h₂ h'; exact ⟨Prod.ext ha hb, hr⟩
private lemma IsPrefixFreeBool.comp_injective {α β : Type*} {e : β → List Bool} {f : α → β}
    (he : IsPrefixFreeBool e) (hf : Function.Injective f) : IsPrefixFreeBool (fun x ↦ e (f x)) :=
  fun _ _ _ _ h ↦ let ⟨heq, hr⟩ := he h; ⟨hf heq, hr⟩
private lemma isPrefixFreeBool_encodeUnaryNat : IsPrefixFreeBool encodeUnaryNat := by
  intro x₁ x₂ r₁ r₂ h; have hd := congrArg decodeUnaryNat h
  rw [decodeUnaryNat_encodeUnaryNat_append, decodeUnaryNat_encodeUnaryNat_append] at hd
  injection hd with hp; exact Prod.mk.inj hp
private lemma isPrefixFreeBool_escapeBoolList : IsPrefixFreeBool escapeBoolList := by
  intro bs₁; induction bs₁ with
  | nil => intro bs₂ r₁ r₂ h; cases bs₂ with
    | nil => exact ⟨rfl, by simpa [escapeBoolList] using h⟩
    | cons _ _ => simp [escapeBoolList] at h
  | cons b₁ bs₁ ih => intro bs₂ r₁ r₂ h; cases bs₂ with
    | nil => simp [escapeBoolList] at h
    | cons b₂ bs₂ =>
      simp only [escapeBoolList, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨rfl, ht⟩ := h; obtain ⟨hbs, hr⟩ := ih ht; exact ⟨congrArg (b₁ :: ·) hbs, hr⟩
private lemma isPrefixFreeBool_escape_flatMap {α : Type*} {e : α → List Bool}
    (he : IsPrefixFreeBool e) (hne : ∀ x, e x ≠ []) :
    IsPrefixFreeBool (fun xs : List α ↦ escapeBoolList (xs.flatMap e)) := by
  refine isPrefixFreeBool_escapeBoolList.comp_injective fun xs₁ ↦ ?_
  induction xs₁ with
  | nil => intro xs₂ h; cases xs₂ with
    | nil => rfl
    | cons y _ => simp only [List.flatMap_nil, List.flatMap_cons] at h
                  exact absurd (List.append_eq_nil_iff.mp h.symm).1 (hne y)
  | cons x xs ih => intro xs₂ h; cases xs₂ with
    | nil => simp only [List.flatMap_cons, List.flatMap_nil] at h
             exact absurd (List.append_eq_nil_iff.mp h).1 (hne x)
    | cons _ _ => simp only [List.flatMap_cons] at h; obtain ⟨rfl, hrest⟩ := he h
                  exact congrArg (x :: ·) (ih hrest)
private lemma isPrefixFreeBool_encodeNatList : IsPrefixFreeBool encodeNatList :=
  isPrefixFreeBool_escape_flatMap isPrefixFreeBool_encodeUnaryNat encodeUnaryNat_ne_nil
private lemma isPrefixFreeBool_encodeClauseRewards : IsPrefixFreeBool encodeClauseRewards := by
  have hLit := isPrefixFreeBool_encodeUnaryNat.prod isPrefixFreeBool_encodeUnaryNat
  have hDisj := isPrefixFreeBool_escape_flatMap (e := encodeClauseLit) hLit fun p hp ↦
    encodeUnaryNat_ne_nil p.1 (List.append_eq_nil_iff.mp hp).1
  have hDisjList := isPrefixFreeBool_escape_flatMap (e := encodeClauseDisj) hDisj fun _ ↦
    escapeBoolList_ne_nil _
  exact isPrefixFreeBool_escape_flatMap
    (e := encodeSingleClause) (isPrefixFreeBool_encodeUnaryNat.prod hDisjList) fun c hp ↦
      encodeUnaryNat_ne_nil c.1 (List.append_eq_nil_iff.mp hp).1
private lemma isPrefixFreeBool_encodeCompactFactoredDynamics :
    IsPrefixFreeBool encodeCompactFactoredDynamics := by
  have u := isPrefixFreeBool_encodeUnaryNat; have nl := isPrefixFreeBool_encodeNatList
  refine (((((((((((u.prod nl).prod u).prod nl).prod nl).prod nl).prod u).prod nl).prod
    nl).prod isPrefixFreeBool_encodeClauseRewards).prod u).prod u).comp_injective
      (f := fun M : CompactFactoredDynamics ↦
        (((((((((((M.numStateVars, M.stateCardMinusOne), M.numActionVars), M.actionCardMinusOne),
          M.actParent), M.transWeights), M.rewardDenMinusOne), M.localRewardPos),
          M.localRewardNeg), M.clauseRewards), M.discountNum), M.discountDenExtra)) ?_
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ h
  simp only [Prod.mk.injEq] at h; rcases h with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
private lemma isPrefixFreeBool_encodeCompactFactoredMDP :
    IsPrefixFreeBool encodeCompactFactoredMDP := by
  refine (isPrefixFreeBool_encodeCompactFactoredDynamics.prod
    isPrefixFreeBool_encodeNatList).comp_injective
      (f := fun M : CompactFactoredMDP ↦ (M.toCompactFactoredDynamics, M.initWeights)) ?_
  rintro ⟨_, _⟩ ⟨_, _⟩ h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
private lemma isPrefixFreeBool_encodeCompactSensor : IsPrefixFreeBool encodeCompactSensor := by
  have u := isPrefixFreeBool_encodeUnaryNat; have nl := isPrefixFreeBool_encodeNatList
  refine (((((isPrefixFreeBool_encodeCompactFactoredMDP.prod u).prod nl).prod nl).prod u).prod
    u).comp_injective (f := fun I : CompactSensorInstance ↦
      (((((I.mdp, I.numSensors), I.sensorTargetVar), I.sensorCostNums), I.costDenMinusOne),
        I.budgetNumMinusOne)) fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h ↦ by
    simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
private lemma isPrefixFreeBool_encodeCompactActuator : IsPrefixFreeBool encodeCompactActuator := by
  have u := isPrefixFreeBool_encodeUnaryNat; have nl := isPrefixFreeBool_encodeNatList
  refine (((((isPrefixFreeBool_encodeCompactFactoredDynamics.prod nl).prod nl).prod nl).prod
    u).prod u).comp_injective (f := fun I : CompactActuatorInstance ↦
      (((((I.mdp, I.initStateVals), I.defaultActionVals), I.actuatorCostNums),
        I.costDenMinusOne), I.budgetNumMinusOne)) fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h ↦
    by simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
theorem encodeCompactFactoredDynamics_injective :
    Function.Injective encodeCompactFactoredDynamics :=
  isPrefixFreeBool_encodeCompactFactoredDynamics.injective
theorem encodeCompactFactoredMDP_injective : Function.Injective encodeCompactFactoredMDP :=
  isPrefixFreeBool_encodeCompactFactoredMDP.injective
theorem encodeCompactSensor_injective : Function.Injective encodeCompactSensor :=
  isPrefixFreeBool_encodeCompactSensor.injective
theorem encodeCompactActuator_injective : Function.Injective encodeCompactActuator :=
  isPrefixFreeBool_encodeCompactActuator.injective
theorem encodeCompactSensorDecision_injective : Function.Injective encodeCompactSensorDecision :=
  (((isPrefixFreeBool_encodeCompactSensor.prod isPrefixFreeBool_encodeUnaryNat).prod
    isPrefixFreeBool_encodeUnaryNat).comp_injective
      (f := fun p : CompactSensorDecisionInstance ↦ ((p.1, p.2.1), p.2.2))
      fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl).injective
theorem encodeCompactActuatorDecision_injective :
    Function.Injective encodeCompactActuatorDecision :=
  (((isPrefixFreeBool_encodeCompactActuator.prod isPrefixFreeBool_encodeUnaryNat).prod
    isPrefixFreeBool_encodeUnaryNat).comp_injective
      (f := fun p : CompactActuatorDecisionInstance ↦ ((p.1, p.2.1), p.2.2))
      fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl).injective
end EncodingInjectivity

section PolyTimeEncodingCombinators
variable {α β αΓ : Type} {ea : α → List αΓ}
theorem computableInPolyTime_of_bool_encode {eb : β → List Bool} {f : α → β} {g : α → List Bool}
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) (heq : ∀ x, eb (f x) = g x) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun x ↦ by simpa [heq x] using M.outputsFun x }⟩
theorem computableInPolyTime_to_bool_encode {eb : β → List Bool} {f : α → β}
    (hf : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ eb (f x)) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun x ↦ M.outputsFun x }⟩
theorem computableInPolyTime_append_bool {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
theorem computableInPolyTime_escapeBoolList :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      escapeBoolList := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hlen := computableInPolyTime_length (id : List Bool → List Bool)
  have hpair : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : List Bool × ℕ ↦ [true, p.1.getD p.2 false]) :=
    ((computableInPolyTime_const enc encodeBool true).prodMk
      (computableInPolyTime_list_getD.comp computableInPolyTime_list_encodeBool_to_list)).comp
      computableInPolyTime_list_cons
  refine (((hlen.build_flatMap_bool hpair).prodMk
    (computableInPolyTime_const id id [false, false])).comp computableInPolyTime_list_append).of_eq
      fun bs ↦ ?_
  dsimp only [Function.comp_apply, id_eq, escapeBoolList]; congr 1
  have hrange : List.range bs.length = (List.finRange bs.length).map Fin.val :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have hself : bs = (List.finRange bs.length).map (fun i ↦ bs[i.1]'i.2) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  conv_rhs => rw [hself, List.flatMap_map]
  rw [hrange, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ by simp [List.getD_eq_getElem?_getD, i.2]
theorem computableInPolyTime_encodeNatList_map_range {len : α → ℕ} {entry : α × ℕ → ℕ}
    (hlen : ComputableInPolyTime ea unaryUnit len)
    (hentry : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit entry) :
    ComputableInPolyTime ea id
      (fun x ↦ encodeNatList ((List.range (len x)).map fun i ↦ entry (x, i))) :=
  ((hlen.build_flatMap_bool (hentry.comp computableInPolyTime_encodeUnaryNat)).comp
    computableInPolyTime_escapeBoolList).of_eq fun _ ↦ by simp [encodeNatList, List.flatMap_map]
theorem computableInPolyTime_mk_compactSensorDecision {f : α → CompactSensorInstance}
    {vNum vDen : α → ℕ} (hf : ComputableInPolyTime ea encodeCompactSensor f)
    (hNum : ComputableInPolyTime ea unaryUnit vNum)
    (hDen : ComputableInPolyTime ea unaryUnit vDen) :
    ComputableInPolyTime ea encodeCompactSensorDecision (fun x ↦ (f x, (vNum x, vDen x))) :=
  computableInPolyTime_of_bool_encode
    (computableInPolyTime_append_bool (computableInPolyTime_append_bool
      (computableInPolyTime_to_bool_encode hf) (hNum.comp computableInPolyTime_encodeUnaryNat))
      (hDen.comp computableInPolyTime_encodeUnaryNat)) fun _ ↦ rfl
theorem computableInPolyTime_mk_compactActuatorDecision {f : α → CompactActuatorInstance}
    {vNum vDen : α → ℕ} (hf : ComputableInPolyTime ea encodeCompactActuator f)
    (hNum : ComputableInPolyTime ea unaryUnit vNum)
    (hDen : ComputableInPolyTime ea unaryUnit vDen) :
    ComputableInPolyTime ea encodeCompactActuatorDecision (fun x ↦ (f x, (vNum x, vDen x))) :=
  computableInPolyTime_of_bool_encode
    (computableInPolyTime_append_bool (computableInPolyTime_append_bool
      (computableInPolyTime_to_bool_encode hf) (hNum.comp computableInPolyTime_encodeUnaryNat))
      (hDen.comp computableInPolyTime_encodeUnaryNat)) fun _ ↦ rfl
end PolyTimeEncodingCombinators

end Papers.arxiv_2407_07310
