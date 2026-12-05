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

public import Papers.arxiv_2407_07310.ReductionConstruction

/-!
# Reduction Semantic Equivalence and YES-Instance Completeness Bounds

Formalizes exact feasibility and optimal-return preservation between the compact DBN encodings
(`mkReductionCompactSensor`, `mkReductionCompactActuator`) and the semantic 3-layer factored MDP
selection problems (`reductionSensorProblem`, `reductionActuatorProblem`), together with the
YES-instance completeness lower bounds for `arXiv:2407.07310v3` (using uniform `halfAB` initial
belief for `fMDP-SS` and deterministic initial state $s_0 = A$ for `fMDP-AS`):

1. **Compact-to-Semantic Equivalence**: exact `IsFeasible`, `optReturn`, `optBudgetedReturn`, and
   uniform-cost preservation for both 3-layer ($L_3 = 2(k+n+1)n^d$) and scaled ($N = m + n + 1$)
   reductions.
2. **YES-Instance Completeness Lower Bounds**: explicit memoryless-in-observation policy witness
   achieving discounted return at least $((|C| R + \gamma (n R + L_3 w_3)) / (1 - \gamma))$ from any
   set cover $C$, yielding the `setCoverLanguage` membership lower bounds on `optBudgetedReturn`.

## Main declarations

* `Papers.arxiv_2407_07310.mkReductionCompactSensor_isFeasible_iff`,
  `mkReductionCompactSensor_optReturn_eq`, `mkReductionCompactSensor_optBudgetedReturn_eq`
* `Papers.arxiv_2407_07310.mkReductionCompactActuator_isFeasible_iff`,
  `mkReductionCompactActuator_optReturn_eq`, `mkReductionCompactActuator_optBudgetedReturn_eq`
* `Papers.arxiv_2407_07310.reductionSensor_optReturn_ge_of_isCover`,
  `Papers.arxiv_2407_07310.reductionActuator_optReturn_ge_of_isCover`
* `Papers.arxiv_2407_07310.setCoverToCompactSensor3Layer_optBudgetedReturn_ge_of_mem`,
  `Papers.arxiv_2407_07310.setCoverToCompactSensor3LayerUniform_optBudgetedReturn_ge_of_mem`,
  `Papers.arxiv_2407_07310.setCoverToCompactActuator3Layer_optBudgetedReturn_ge_of_mem`,
  `Papers.arxiv_2407_07310.setCoverToCompactActuator3LayerUniform_optBudgetedReturn_ge_of_mem`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 3.1 and Appendix B.2,
  lines 366–368 and 605–609), with deterministic initial state $s_0 = A$ (`Example 2`, line 586)
  for `fMDP-AS`.

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2407_07310
open scoped BigOperators ENNReal NNReal
open Computability

/-! ### Section 1: Compact-to-Semantic Equivalence for Sensor and Actuator Reductions -/

private lemma compactReduction_budget_eq (k : ℕ) :
    (((2 * k - 1 : ℕ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 1) = reductionBudget k := by
  rw [reductionBudget_def]
  cases k with
  | zero => norm_num
  | succ k =>
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub]; simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast; ring

private lemma compactReduction_cost_eq (H : SetCoverInstance) (k L₃ : ℕ) (uniform : Bool)
    (i : Fin (reductionNumVars H L₃)) :
    ((((List.range (reductionNumVars H L₃)).map fun idx ↦
      if uniform || decide (idx < H.numSets) then 2 else 2 * k + 2).getD i.1 1 : ℕ) : ℝ) /
      (((1 : ℕ) : ℝ) + 1) = if uniform then 1 else reductionLayerCost H L₃ k i := by
  have hget : ((List.range (reductionNumVars H L₃)).map fun idx ↦
      if uniform || decide (idx < H.numSets) then 2 else 2 * k + 2).getD i.1 1 =
      if uniform || decide (i.1 < H.numSets) then 2 else 2 * k + 2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2]; rfl
  rw [hget]; cases uniform
  · rw [reductionLayerCost_def]
    by_cases h : i.1 < H.numSets
    · simp only [Bool.false_or, decide_eq_true_eq, h, ↓reduceIte]; norm_num
    · simp only [Bool.false_or, decide_eq_true_eq, h, ↓reduceIte]; push_cast; ring
  · simp only [Bool.true_or, ↓reduceIte]; norm_num

/-- Exact feasibility equivalence for `mkReductionCompactSensor` (`uniform = false` layered costs,
`uniform = true` uniform unit costs). -/
theorem mkReductionCompactSensor_isFeasible_iff (H : SetCoverInstance) (k L₃ w₃Nat δNat : ℕ)
    (uniform : Bool) (Γ : Finset (Fin (reductionNumVars H L₃))) :
    (mkReductionCompactSensor H k L₃ w₃Nat δNat uniform).toSensorSelectionProblem.IsFeasible Γ ↔
      (if uniform then
        (reductionUniformSensorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
          (w₃Nat : ℝ) k).IsFeasible Γ
       else
        (reductionSensorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
          (w₃Nat : ℝ) k).IsFeasible Γ) := by
  have hbud := compactReduction_budget_eq k; have hcost := compactReduction_cost_eq H k L₃ uniform
  have hsum : (∑ i ∈ Γ,
    (mkReductionCompactSensor H k L₃ w₃Nat δNat uniform).toSensorSelectionProblem.sensorCost i) =
      ∑ i ∈ Γ, if uniform then (1 : ℝ) else reductionLayerCost H L₃ k i :=
    Finset.sum_congr rfl fun i _ ↦ hcost i
  cases uniform
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsum ⊢
    let S₀ := reductionSensorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
      (w₃Nat : ℝ) k
    have hsum₀ : (mkReductionCompactSensor H k L₃ w₃Nat δNat
        false).toSensorSelectionProblem.selectedCost Γ =
        ∑ i ∈ Γ, reductionLayerCost H L₃ k i := hsum
    have hbud₀ : (mkReductionCompactSensor H k L₃ w₃Nat δNat
        false).toSensorSelectionProblem.budget = reductionBudget k := hbud
    have hsumS : S₀.selectedCost Γ = ∑ i ∈ Γ, reductionLayerCost H L₃ k i := rfl
    have hbudS : S₀.budget = reductionBudget k := rfl
    refine (SensorSelectionProblem.isFeasible_iff _ _).trans ?_
    rw [hsum₀, hbud₀, ← hsumS, ← hbudS]
    exact (SensorSelectionProblem.isFeasible_iff S₀ Γ).symm
  · simp only [↓reduceIte] at hsum ⊢
    let S₁ := reductionUniformSensorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
      (w₃Nat : ℝ) k
    have hsum₁ : (mkReductionCompactSensor H k L₃ w₃Nat δNat
        true).toSensorSelectionProblem.selectedCost Γ = ∑ _i ∈ Γ, (1 : ℝ) := hsum
    have hbud₁ : (mkReductionCompactSensor H k L₃ w₃Nat δNat
        true).toSensorSelectionProblem.budget = reductionBudget k := hbud
    have hsumS : S₁.selectedCost Γ = ∑ _i ∈ Γ, (1 : ℝ) := rfl
    have hbudS : S₁.budget = reductionBudget k := rfl
    refine (SensorSelectionProblem.isFeasible_iff _ _).trans ?_
    rw [hsum₁, hbud₁, ← hsumS, ← hbudS]
    exact (SensorSelectionProblem.isFeasible_iff S₁ Γ).symm

/-- Exact optimal return preservation for `mkReductionCompactSensor`. -/
theorem mkReductionCompactSensor_optReturn_eq (H : SetCoverInstance) (k L₃ w₃Nat δNat : ℕ)
    (uniform : Bool) (Γ : Finset (Fin (reductionNumVars H L₃))) :
    (mkReductionCompactSensor H k L₃ w₃Nat δNat uniform).toSensorSelectionProblem.optReturn Γ =
      (reductionSensorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
        (w₃Nat : ℝ) k).optReturn Γ := by
  let I := mkReductionCompactSensor H k L₃ w₃Nat δNat uniform
  let M := mkReductionCompactMDP H L₃ w₃Nat δNat
  let S := reductionSensorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
    (w₃Nat : ℝ) k
  let ΓI : Finset (Fin I.toSensorSelectionProblem.numSensors) := Γ
  let ΓS : Finset (Fin S.numSensors) := Γ
  obtain ⟨hdisc, hinit, htrans, hrew⟩ := mkReductionCompactMDP_equiv H L₃ w₃Nat δNat
  let eS := mkCompactStateEquiv H L₃ w₃Nat δNat; let eA := mkCompactActionEquiv H L₃ w₃Nat δNat
  have htgt : ∀ j : Fin I.numSensors, I.targetIdx j < I.mdp.numStateVars := fun j ↦ j.2
  have hcard : ∀ j : Fin I.numSensors, I.mdp.stateCard (I.targetIdx j) = 4 :=
    fun j ↦ (mkReductionCompactMDP_cards j.2).1
  let eO : I.toSensorSelectionProblem.ObsSpace ΓI ≃ S.ObsSpace ΓS :=
    Equiv.piCongrRight fun j : ΓI ↦
      (I.sensorObsEquivOfLt j.1 (htgt j.1)).trans
        ((finCongr (hcard j.1)).trans fin4EquivGadget)
  have hZ : ∀ s : M.toFactoredMDP.StateSpace,
      S.obsKernel ΓS (eS s) = (I.toSensorSelectionProblem.obsKernel ΓI s).map eO := fun s ↦ by
    let _ : ∀ j : ΓI, Fintype (I.SensorObsType j.1) :=
      fun j ↦ I.instFintypeSensorObsType j.1
    have hkerI : I.toSensorSelectionProblem.obsKernel ΓI s =
        piPMF fun j : ΓI ↦ I.sensorObsKernel j.1 s := rfl
    have hkerS : S.obsKernel ΓS (eS s) = piPMF fun j : ΓS ↦ PMF.pure (eS s j.1) := rfl
    rw [hkerI, hkerS]
    refine piPMF_map_piCongrRight _ (fun j : ΓI ↦ I.sensorObsKernel j.1 s)
      (fun j : ΓS ↦ PMF.pure (eS s j.1)) fun j ↦ ?_
    rw [CompactSensorInstance.sensorObsKernel_of_lt I j.1 (htgt j.1) s]
    have hmap1 : PMF.map (⇑(I.sensorObsEquivOfLt j.1 (htgt j.1)).symm)
        (PMF.pure (s ⟨I.targetIdx j.1, htgt j.1⟩)) =
        PMF.pure ((I.sensorObsEquivOfLt j.1 (htgt j.1)).symm
          (s ⟨I.targetIdx j.1, htgt j.1⟩)) := PMF.pure_map _ _
    have hmap2 : PMF.map (⇑((I.sensorObsEquivOfLt j.1 (htgt j.1)).trans
        ((finCongr (hcard j.1)).trans fin4EquivGadget)))
        (PMF.pure ((I.sensorObsEquivOfLt j.1 (htgt j.1)).symm
          (s ⟨I.targetIdx j.1, htgt j.1⟩))) =
        PMF.pure (fin4EquivGadget (finCongr (hcard j.1)
          ((I.sensorObsEquivOfLt j.1 (htgt j.1))
            ((I.sensorObsEquivOfLt j.1 (htgt j.1)).symm
              (s ⟨I.targetIdx j.1, htgt j.1⟩))))) := PMF.pure_map _ _
    refine Eq.trans ?_ ((congrArg (PMF.map _) hmap1).trans hmap2).symm
    congr 1
    refine Eq.trans ?_ (congrArg (fun x ↦ fin4EquivGadget (finCongr (hcard j.1) x))
      (Equiv.apply_symm_apply _ _)).symm
    rfl
  have hoptI : (mkReductionCompactSensor H k L₃ w₃Nat δNat
      uniform).toSensorSelectionProblem.optReturn Γ =
      optPolicyReturn M.toFactoredMDP.initialBelief M.toFactoredMDP.transition
        M.toFactoredMDP.reward (I.toSensorSelectionProblem.obsKernel ΓI)
        M.toFactoredMDP.discount := rfl
  have hoptS : (reductionSensorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
      (w₃Nat : ℝ) k).optReturn Γ =
      optPolicyReturn (piPMF fun _ ↦ halfAB)
        (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i))
        (reductionReward H L₃ 1 (δNat : ℝ) (w₃Nat : ℝ)) (S.obsKernel ΓS) (1 / 2 : ℝ) := rfl
  rw [hoptI, hoptS, hdisc, hinit]
  exact (optPolicyReturn_congr_equiv eS eA eO M.toFactoredMDP.initialBelief
    M.toFactoredMDP.transition M.toFactoredMDP.reward
    (I.toSensorSelectionProblem.obsKernel ΓI)
    (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i))
    (reductionReward H L₃ 1 (δNat : ℝ) (w₃Nat : ℝ)) (S.obsKernel ΓS)
    htrans hrew hZ (1 / 2 : ℝ)).symm

/-- Exact budgeted optimal return preservation for `mkReductionCompactSensor`. -/
theorem mkReductionCompactSensor_optBudgetedReturn_eq (H : SetCoverInstance)
    (k L₃ w₃Nat δNat : ℕ) (uniform : Bool) :
    (mkReductionCompactSensor H k L₃ w₃Nat δNat uniform).toSensorSelectionProblem.optBudgetedReturn
      = if uniform then
          (reductionUniformSensorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
            (w₃Nat : ℝ) k).optBudgetedReturn
        else
          (reductionSensorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
            (w₃Nat : ℝ) k).optBudgetedReturn := by
  have hret := mkReductionCompactSensor_optReturn_eq H k L₃ w₃Nat δNat uniform
  cases uniform
  · have hf := mkReductionCompactSensor_isFeasible_iff H k L₃ w₃Nat δNat false
    simp only [Bool.false_eq_true, ↓reduceIte] at hf ⊢
    rw [SensorSelectionProblem.optBudgetedReturn_def, SensorSelectionProblem.optBudgetedReturn_def]
    congr 1; ext v; exact ⟨fun ⟨Γ, h1, h2⟩ ↦ ⟨Γ, (hf Γ).mp h1, (hret Γ).symm.trans h2⟩,
      fun ⟨Γ, h1, h2⟩ ↦ ⟨Γ, (hf Γ).mpr h1, (hret Γ).trans h2⟩⟩
  · have hf := mkReductionCompactSensor_isFeasible_iff H k L₃ w₃Nat δNat true
    simp only [↓reduceIte] at hf ⊢
    rw [SensorSelectionProblem.optBudgetedReturn_def, SensorSelectionProblem.optBudgetedReturn_def]
    congr 1; ext v; exact ⟨fun ⟨Γ, h1, h2⟩ ↦ ⟨Γ, (hf Γ).mp h1, (hret Γ).symm.trans h2⟩,
      fun ⟨Γ, h1, h2⟩ ↦ ⟨Γ, (hf Γ).mpr h1, (hret Γ).trans h2⟩⟩

/-- When `uniform = true`, `mkReductionCompactSensor` has uniform unit sensor costs. -/
theorem mkReductionCompactSensor_hasUniformSensorCosts (H : SetCoverInstance)
    (k L₃ w₃Nat δNat : ℕ) :
    (mkReductionCompactSensor H k L₃ w₃Nat δNat true).HasUniformSensorCosts := fun k₁ k₂ ↦ by
  have h1 := compactReduction_cost_eq H k L₃ true k₁
  have h2 := compactReduction_cost_eq H k L₃ true k₂
  simp only [↓reduceIte] at h1 h2; exact h1.trans h2.symm

/-- Exact feasibility equivalence for `mkReductionCompactActuator`. -/
theorem mkReductionCompactActuator_isFeasible_iff (H : SetCoverInstance) (k L₃ w₃Nat δNat : ℕ)
    (uniform : Bool) (ϒ : Finset (Fin (reductionNumVars H L₃))) :
    (mkReductionCompactActuator H k L₃ w₃Nat δNat uniform).toActuatorSelectionProblem.IsFeasible ϒ ↔
      (if uniform then
        (reductionUniformActuatorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
          (w₃Nat : ℝ) k).IsFeasible ϒ
       else
        (reductionActuatorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
          (w₃Nat : ℝ) k).IsFeasible ϒ) := by
  have hbud := compactReduction_budget_eq k; have hcost := compactReduction_cost_eq H k L₃ uniform
  have hsum : (∑ i ∈ ϒ, (mkReductionCompactActuator H k L₃ w₃Nat δNat
      uniform).toActuatorSelectionProblem.actuatorCost i) =
      ∑ i ∈ ϒ, if uniform then (1 : ℝ) else reductionLayerCost H L₃ k i :=
    Finset.sum_congr rfl fun i _ ↦ hcost i
  cases uniform
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsum ⊢
    let A₀ := reductionActuatorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
      (w₃Nat : ℝ) k
    have hsum₀ : (mkReductionCompactActuator H k L₃ w₃Nat δNat
        false).toActuatorSelectionProblem.selectedCost ϒ =
        ∑ i ∈ ϒ, reductionLayerCost H L₃ k i := hsum
    have hbud₀ : (mkReductionCompactActuator H k L₃ w₃Nat δNat
        false).toActuatorSelectionProblem.budget = reductionBudget k := hbud
    have hsumA : A₀.selectedCost ϒ = ∑ i ∈ ϒ, reductionLayerCost H L₃ k i := rfl
    have hbudA : A₀.budget = reductionBudget k := rfl
    refine (ActuatorSelectionProblem.isFeasible_iff _ _).trans ?_
    rw [hsum₀, hbud₀, ← hsumA, ← hbudA]
    exact (ActuatorSelectionProblem.isFeasible_iff A₀ ϒ).symm
  · simp only [↓reduceIte] at hsum ⊢
    let A₁ := reductionUniformActuatorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
      (w₃Nat : ℝ) k
    have hsum₁ : (mkReductionCompactActuator H k L₃ w₃Nat δNat
        true).toActuatorSelectionProblem.selectedCost ϒ = ∑ _i ∈ ϒ, (1 : ℝ) := hsum
    have hbud₁ : (mkReductionCompactActuator H k L₃ w₃Nat δNat
        true).toActuatorSelectionProblem.budget = reductionBudget k := hbud
    have hsumA : A₁.selectedCost ϒ = ∑ _i ∈ ϒ, (1 : ℝ) := rfl
    have hbudA : A₁.budget = reductionBudget k := rfl
    refine (ActuatorSelectionProblem.isFeasible_iff _ _).trans ?_
    rw [hsum₁, hbud₁, ← hsumA, ← hbudA]
    exact (ActuatorSelectionProblem.isFeasible_iff A₁ ϒ).symm

/-- Exact optimal return preservation for `mkReductionCompactActuator`. -/
theorem mkReductionCompactActuator_optReturn_eq (H : SetCoverInstance) (k L₃ w₃Nat δNat : ℕ)
    (uniform : Bool) (ϒ : Finset (Fin (reductionNumVars H L₃))) :
    (mkReductionCompactActuator H k L₃ w₃Nat δNat uniform).toActuatorSelectionProblem.optReturn ϒ =
      (reductionActuatorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
        (w₃Nat : ℝ) k).optReturn ϒ := by
  let I := mkReductionCompactActuator H k L₃ w₃Nat δNat uniform
  let A := reductionActuatorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
    (w₃Nat : ℝ) k
  let ϒI : Finset (Fin I.toActuatorSelectionProblem.mdp.numActionVars) := ϒ
  let ϒA : Finset (Fin A.mdp.numActionVars) := ϒ
  obtain ⟨hdisc, hinit, htrans, hrew⟩ :=
    mkReductionCompactActuator_equiv H k L₃ w₃Nat δNat uniform
  let eS := mkCompactStateEquiv H L₃ w₃Nat δNat; let eA := mkCompactActionEquiv H L₃ w₃Nat δNat
  let eAϒ : I.toActuatorSelectionProblem.ActionSpace ϒI ≃ A.ActionSpace ϒA :=
    Equiv.piCongrRight fun j : ϒI ↦ finCongr (mkReductionCompactMDP_cards j.1.2).2.1
  have hembed : ∀ a : I.toActuatorSelectionProblem.ActionSpace ϒI,
      eA (I.toActuatorSelectionProblem.embedAction ϒI a) = A.embedAction ϒA (eAϒ a) := by
    intro a; funext j; by_cases hj : j ∈ ϒ
    · have hjI : j ∈ ϒI := hj; have hjA : j ∈ ϒA := hj
      change finCongr (mkReductionCompactMDP_cards j.2).2.1
        (I.toActuatorSelectionProblem.embedAction ϒI a j) = A.embedAction ϒA (eAϒ a) j
      rw [I.toActuatorSelectionProblem.embedAction_apply_mem a hjI,
        A.embedAction_apply_mem (eAϒ a) hjA]; rfl
    · have hjI : j ∉ ϒI := hj; have hjA : j ∉ ϒA := hj
      change finCongr (mkReductionCompactMDP_cards j.2).2.1
        (I.toActuatorSelectionProblem.embedAction ϒI a j) = A.embedAction ϒA (eAϒ a) j
      rw [I.toActuatorSelectionProblem.embedAction_apply_not_mem a hjI,
        A.embedAction_apply_not_mem (eAϒ a) hjA]
      exact Fin.ext (Nat.zero_mod _)
  let P₁ : I.toFactoredMDP.StateSpace → I.toActuatorSelectionProblem.ActionSpace ϒI →
      PMF I.toFactoredMDP.StateSpace :=
    fun s a ↦ I.toFactoredMDP.transition s (I.toActuatorSelectionProblem.embedAction ϒI a)
  let r₁ : I.toFactoredMDP.StateSpace → I.toActuatorSelectionProblem.ActionSpace ϒI → ℝ :=
    fun s a ↦ I.toFactoredMDP.reward s (I.toActuatorSelectionProblem.embedAction ϒI a)
  let P₂ : (Fin (reductionNumVars H L₃) → GadgetVertex) → A.ActionSpace ϒA →
      PMF (Fin (reductionNumVars H L₃) → GadgetVertex) :=
    fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (A.embedAction ϒA a i)
  let r₂ : (Fin (reductionNumVars H L₃) → GadgetVertex) → A.ActionSpace ϒA → ℝ :=
    fun s a ↦ reductionReward H L₃ 1 (δNat : ℝ) (w₃Nat : ℝ) s (A.embedAction ϒA a)
  have hPϒ : ∀ s a, P₂ (eS s) (eAϒ a) = (P₁ s a).map eS := fun s a ↦ by
    dsimp only [P₁, P₂]; rw [← hembed a]
    exact htrans s (I.toActuatorSelectionProblem.embedAction ϒI a)
  have hrϒ : ∀ s a, r₂ (eS s) (eAϒ a) = r₁ s a := fun s a ↦ by
    dsimp only [r₁, r₂]; rw [← hembed a]
    exact hrew s (I.toActuatorSelectionProblem.embedAction ϒI a)
  have hZ : ∀ s : I.toFactoredMDP.StateSpace, PMF.pure (eS s) = (PMF.pure s).map eS :=
    fun s ↦ (PMF.pure_bind s fun x ↦ PMF.pure (eS x)).symm
  change optPolicyReturn I.toFactoredMDP.initialBelief P₁ r₁ PMF.pure I.toFactoredMDP.discount =
    optPolicyReturn (PMF.pure fun _ ↦ GadgetVertex.A) P₂ r₂ PMF.pure (1 / 2 : ℝ)
  rw [hdisc, hinit]
  exact (optPolicyReturn_congr_equiv eS eAϒ eS I.toFactoredMDP.initialBelief P₁ r₁ PMF.pure
    P₂ r₂ PMF.pure hPϒ hrϒ hZ (1 / 2 : ℝ)).symm

/-- Exact budgeted optimal return preservation for `mkReductionCompactActuator`. -/
theorem mkReductionCompactActuator_optBudgetedReturn_eq (H : SetCoverInstance)
    (k L₃ w₃Nat δNat : ℕ) (uniform : Bool) :
    (mkReductionCompactActuator H k L₃ w₃Nat δNat
        uniform).toActuatorSelectionProblem.optBudgetedReturn =
      if uniform then
        (reductionUniformActuatorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
          (w₃Nat : ℝ) k).optBudgetedReturn
      else
        (reductionActuatorProblem H 1 (δNat : ℝ) (1 / 2) (by norm_num) (by norm_num) L₃
          (w₃Nat : ℝ) k).optBudgetedReturn := by
  have hret := mkReductionCompactActuator_optReturn_eq H k L₃ w₃Nat δNat uniform
  cases uniform
  · have hf := mkReductionCompactActuator_isFeasible_iff H k L₃ w₃Nat δNat false
    simp only [Bool.false_eq_true, ↓reduceIte] at hf ⊢
    rw [ActuatorSelectionProblem.optBudgetedReturn_def,
      ActuatorSelectionProblem.optBudgetedReturn_def]
    congr 1; ext v; exact ⟨fun ⟨ϒ, h1, h2⟩ ↦ ⟨ϒ, (hf ϒ).mp h1, (hret ϒ).symm.trans h2⟩,
      fun ⟨ϒ, h1, h2⟩ ↦ ⟨ϒ, (hf ϒ).mpr h1, (hret ϒ).trans h2⟩⟩
  · have hf := mkReductionCompactActuator_isFeasible_iff H k L₃ w₃Nat δNat true
    simp only [↓reduceIte] at hf ⊢
    rw [ActuatorSelectionProblem.optBudgetedReturn_def,
      ActuatorSelectionProblem.optBudgetedReturn_def]
    congr 1; ext v; exact ⟨fun ⟨ϒ, h1, h2⟩ ↦ ⟨ϒ, (hf ϒ).mp h1, (hret ϒ).symm.trans h2⟩,
      fun ⟨ϒ, h1, h2⟩ ↦ ⟨ϒ, (hf ϒ).mpr h1, (hret ϒ).trans h2⟩⟩

/-- When `uniform = true`, `mkReductionCompactActuator` has uniform unit actuator costs. -/
theorem mkReductionCompactActuator_hasUniformActuatorCosts (H : SetCoverInstance)
    (k L₃ w₃Nat δNat : ℕ) :
    (mkReductionCompactActuator H k L₃ w₃Nat δNat true).HasUniformActuatorCosts := fun j₁ j₂ ↦ by
  have h1 := compactReduction_cost_eq H k L₃ true j₁
  have h2 := compactReduction_cost_eq H k L₃ true j₂
  simp only [↓reduceIte] at h1 h2; exact h1.trans h2.symm

theorem setCoverToCompactSensor3LayerUniform_hasUniformSensorCosts (d : ℕ)
    (I : SetCoverDecisionInstance) :
    (setCoverToCompactSensor3LayerUniform d I).HasUniformSensorCosts :=
  mkReductionCompactSensor_hasUniformSensorCosts _ _ _ _ _

theorem setCoverToCompactSensorScaled_hasUniformSensorCosts (d : ℕ)
    (I : SetCoverDecisionInstance) :
    (setCoverToCompactSensorScaled d I).HasUniformSensorCosts :=
  mkReductionCompactSensor_hasUniformSensorCosts _ _ _ _ _

theorem setCoverToCompactActuator3LayerUniform_hasUniformActuatorCosts (d : ℕ)
    (I : SetCoverDecisionInstance) :
    (setCoverToCompactActuator3LayerUniform d I).HasUniformActuatorCosts :=
  mkReductionCompactActuator_hasUniformActuatorCosts _ _ _ _ _

theorem setCoverToCompactActuatorScaled_hasUniformActuatorCosts (d : ℕ)
    (I : SetCoverDecisionInstance) :
    (setCoverToCompactActuatorScaled d I).HasUniformActuatorCosts :=
  mkReductionCompactActuator_hasUniformActuatorCosts _ _ _ _ _

theorem setCoverToCompactSensor3Layer_optBudgetedReturn_eq (d : ℕ)
    (I : SetCoverDecisionInstance) :
    (setCoverToCompactSensor3Layer d I).toSensorSelectionProblem.optBudgetedReturn =
      (reductionSensorProblem I.1 1 (2 * reductionNumVars I.1 (reductionL3Count d I)) (1 / 2)
        (by norm_num) (by norm_num) (reductionL3Count d I) 1 I.2).optBudgetedReturn := by
  rw [setCoverToCompactSensor3Layer_def,
    mkReductionCompactSensor_optBudgetedReturn_eq I.1 I.2 (reductionL3Count d I) 1
      (2 * reductionNumVars I.1 (reductionL3Count d I)) false]
  simp

theorem setCoverToCompactSensor3LayerUniform_optBudgetedReturn_eq (d : ℕ)
    (I : SetCoverDecisionInstance) :
    (setCoverToCompactSensor3LayerUniform d I).toSensorSelectionProblem.optBudgetedReturn =
      (reductionUniformSensorProblem I.1 1 (2 * reductionNumVars I.1 (reductionL3Count d I))
        (1 / 2) (by norm_num) (by norm_num) (reductionL3Count d I) 1 I.2).optBudgetedReturn := by
  rw [setCoverToCompactSensor3LayerUniform_def,
    mkReductionCompactSensor_optBudgetedReturn_eq I.1 I.2 (reductionL3Count d I) 1
      (2 * reductionNumVars I.1 (reductionL3Count d I)) true]
  simp

theorem setCoverToCompactSensorScaled_optBudgetedReturn_eq (d : ℕ)
    (I : SetCoverDecisionInstance) :
    (setCoverToCompactSensorScaled d I).toSensorSelectionProblem.optBudgetedReturn =
      (reductionUniformSensorProblem I.1 1
        (2 * (I.1.numSets + I.1.numElems + reductionScaledWeight d I)) (1 / 2) (by norm_num)
        (by norm_num) 1 (reductionScaledWeight d I) I.2).optBudgetedReturn := by
  rw [setCoverToCompactSensorScaled_def,
    mkReductionCompactSensor_optBudgetedReturn_eq I.1 I.2 1 (reductionScaledWeight d I)
      (2 * (I.1.numSets + I.1.numElems + reductionScaledWeight d I)) true]
  simp

theorem setCoverToCompactActuator3Layer_optBudgetedReturn_eq (d : ℕ)
    (I : SetCoverDecisionInstance) :
    (setCoverToCompactActuator3Layer d I).toActuatorSelectionProblem.optBudgetedReturn =
      (reductionActuatorProblem I.1 1 (2 * reductionNumVars I.1 (reductionL3Count d I)) (1 / 2)
        (by norm_num) (by norm_num) (reductionL3Count d I) 1 I.2).optBudgetedReturn := by
  rw [setCoverToCompactActuator3Layer_def,
    mkReductionCompactActuator_optBudgetedReturn_eq I.1 I.2 (reductionL3Count d I) 1
      (2 * reductionNumVars I.1 (reductionL3Count d I)) false]
  simp

theorem setCoverToCompactActuator3LayerUniform_optBudgetedReturn_eq (d : ℕ)
    (I : SetCoverDecisionInstance) :
    (setCoverToCompactActuator3LayerUniform d I).toActuatorSelectionProblem.optBudgetedReturn =
      (reductionUniformActuatorProblem I.1 1 (2 * reductionNumVars I.1 (reductionL3Count d I))
        (1 / 2) (by norm_num) (by norm_num) (reductionL3Count d I) 1 I.2).optBudgetedReturn := by
  rw [setCoverToCompactActuator3LayerUniform_def,
    mkReductionCompactActuator_optBudgetedReturn_eq I.1 I.2 (reductionL3Count d I) 1
      (2 * reductionNumVars I.1 (reductionL3Count d I)) true]
  simp

theorem setCoverToCompactActuatorScaled_optBudgetedReturn_eq (d : ℕ)
    (I : SetCoverDecisionInstance) :
    (setCoverToCompactActuatorScaled d I).toActuatorSelectionProblem.optBudgetedReturn =
      (reductionUniformActuatorProblem I.1 1
        (2 * (I.1.numSets + I.1.numElems + reductionScaledWeight d I)) (1 / 2) (by norm_num)
        (by norm_num) 1 (reductionScaledWeight d I) I.2).optBudgetedReturn := by
  rw [setCoverToCompactActuatorScaled_def,
    mkReductionCompactActuator_optBudgetedReturn_eq I.1 I.2 1 (reductionScaledWeight d I)
      (2 * (I.1.numSets + I.1.numElems + reductionScaledWeight d I)) true]
  simp

/-! ### Section 2: YES-Instance Completeness Lower Bounds -/

section YesCompleteness
open Filter ProbabilityTheory
open scoped Topology

private def yesOptAct : GadgetVertex → Fin 3
  | .A => 1 | .B => 2 | .C => 0 | .D => 0

private noncomputable def yesStateVal (R δ γ : ℝ) (inst : Bool) (u : GadgetVertex) : ℝ :=
  if inst then
    match u with
    | .A => R / (1 - γ) | .B => R / (1 - γ) | .C => R / (1 - γ) | .D => -((1 + δ) * R) / (1 - γ)
  else
    match u with
    | .A => 0 | .B => 0 | .C => R / (1 - γ) | .D => -((1 + δ) * R) / (1 - γ)

private def yesIndC : GadgetVertex → ℝ
  | .C => 1 | _ => 0

private def yesReachC (inst : Bool) : GadgetVertex → ℝ
  | .A => if inst then 1 else 0 | .B => if inst then 1 else 0 | .C => 1 | .D => 0

private lemma sum_toReal_pmf_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    (∑ x : α, (p x).toReal) = 1 := by
  have h := p.tsum_coe; rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), h, ENNReal.toReal_one]

private lemma bellman_yesStateVal (R δ γ : ℝ) (hγ₁ : γ < 1) (inst : Bool) (u : GadgetVertex) :
    gadgetReward R δ u (if inst then yesOptAct u else 0) +
      γ * ∑ u' : GadgetVertex,
        (gadgetTransition u (if inst then yesOptAct u else 0) u').toReal *
          yesStateVal R δ γ inst u' = yesStateVal R δ γ inst u := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [univ_gadgetVertex]; cases inst <;> cases u <;> simp [yesOptAct, yesStateVal] <;>
    field_simp <;> ring

private lemma sum_gadgetTransition_yes (inst : Bool) (u : GadgetVertex) :
    ((∑ u' : GadgetVertex,
      (gadgetTransition u (if inst then yesOptAct u else 0) u').toReal * yesIndC u') =
      yesReachC inst u) ∧
    ((∑ u' : GadgetVertex,
      (gadgetTransition u (if inst then yesOptAct u else 0) u').toReal * yesReachC inst u') =
      yesReachC inst u) := by
  constructor <;>
    (rw [univ_gadgetVertex]; cases inst <;> cases u <;> simp [yesOptAct, yesIndC, yesReachC])

private lemma sum_toReal_piPMF_coord_yes {ι : Type*} [Fintype ι] [DecidableEq ι]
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
  · intro i _ hi; simp [f, hi, sum_toReal_pmf_eq_one]
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

private lemma prod_yesIndC_cases {H : SetCoverInstance} {L₃ : ℕ} (C : Finset (Fin H.numSets))
    (s : Fin (reductionNumVars H L₃) → GadgetVertex) :
    ((∀ j ∈ C, s (layer1Idx H L₃ j) = .C) →
      (∏ j : C, yesIndC (s (layer1Idx H L₃ j.1))) = 1) ∧
    ((¬ ∀ j ∈ C, s (layer1Idx H L₃ j) = .C) →
      (∏ j : C, yesIndC (s (layer1Idx H L₃ j.1))) = 0) := by
  refine ⟨fun hs ↦ Finset.prod_eq_one fun j _ ↦ by rw [hs j.1 j.2]; rfl, fun hns ↦ ?_⟩
  push Not at hns; obtain ⟨j, hjC, hjne⟩ := hns
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨j, hjC⟩ : C)) ?_
  cases hval : s (layer1Idx H L₃ j) <;> simp [yesIndC, hval] at hjne ⊢

private lemma sum_toReal_piPMF_subprod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → PMF GadgetVertex) (C : Finset ι) (g : GadgetVertex → ℝ) :
    (∑ s : ι → GadgetVertex, (piPMF p s).toReal * ∏ j : C, g (s j.1)) =
      ∏ j : C, ∑ u : GadgetVertex, (p j.1 u).toReal * g u := by
  classical
  let f : ι → GadgetVertex → ℝ := fun i u ↦ if i ∈ C then g u else 1
  have hprod : ∀ s : ι → GadgetVertex, (∏ j : C, g (s j.1)) = ∏ i : ι, f i (s i) := fun s ↦ by
    rw [Finset.univ_eq_attach, Finset.prod_attach C (fun i ↦ g (s i)),
      ← Finset.prod_sdiff (Finset.subset_univ C),
      Finset.prod_eq_one (f := fun x ↦ f x (s x)) fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hx).2,
      one_mul, Finset.prod_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  simp_rw [hprod]; rw [sum_toReal_piPMF_mul_prod p f, ← Finset.prod_sdiff (Finset.subset_univ C)]
  have h1 : (∏ x ∈ Finset.univ \ C, ∑ u : GadgetVertex, (p x u).toReal * f x u) = 1 :=
    Finset.prod_eq_one fun x hx ↦ by
      simp_rw [show ∀ u, f x u = 1 from fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h
        (Finset.mem_sdiff.mp hx).2, mul_one, sum_toReal_pmf_eq_one]
  have h2 : (∏ x ∈ C, ∑ u : GadgetVertex, (p x u).toReal * f x u) =
      ∏ x ∈ C, ∑ u : GadgetVertex, (p x u).toReal * g u :=
    Finset.prod_congr rfl fun x hx ↦ Finset.sum_congr rfl fun u _ ↦ by simp [f, hx]
  rw [h1, one_mul, h2]; symm; rw [Finset.univ_eq_attach]
  exact Finset.prod_attach C (fun x ↦ ∑ u : GadgetVertex, (p x u).toReal * g u)

private noncomputable def layer1SubEquiv (H : SetCoverInstance) (L₃ : ℕ)
    (C : Finset (Fin H.numSets)) : C ≃ C.map (layer1Emb H L₃) where
  toFun j := ⟨layer1Idx H L₃ j.1, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
  invFun i := ⟨(Finset.mem_map.mp i.2).choose, (Finset.mem_map.mp i.2).choose_spec.1⟩
  left_inv j := Subtype.ext ((layer1Emb H L₃).injective
    (Finset.mem_map.mp (Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩)).choose_spec.2)
  right_inv i := Subtype.ext (Finset.mem_map.mp i.2).choose_spec.2

private lemma sum_toReal_piPMF_layer1Prod {H : SetCoverInstance} {L₃ : ℕ}
    (p : Fin (reductionNumVars H L₃) → PMF GadgetVertex)
    (C : Finset (Fin H.numSets)) (g : GadgetVertex → ℝ) :
    (∑ s : Fin (reductionNumVars H L₃) → GadgetVertex,
      (piPMF p s).toReal * ∏ j : C, g (s (layer1Idx H L₃ j.1))) =
      ∏ j : C, ∑ u : GadgetVertex, (p (layer1Idx H L₃ j.1) u).toReal * g u := by
  let eC := layer1SubEquiv H L₃ C
  have h1 : ∀ s : Fin (reductionNumVars H L₃) → GadgetVertex,
      (∏ j : C, g (s (layer1Idx H L₃ j.1))) = ∏ i : C.map (layer1Emb H L₃), g (s i.1) :=
    fun s ↦ Fintype.prod_equiv eC _ _ fun _ ↦ rfl
  simp_rw [h1]; rw [sum_toReal_piPMF_subprod p (C.map (layer1Emb H L₃)) g]
  exact (Fintype.prod_equiv eC _ _ fun _ ↦ rfl).symm

private noncomputable def yesAct {H : SetCoverInstance} {L₃ : ℕ} (C : Finset (Fin H.numSets))
    (s : Fin (reductionNumVars H L₃) → GadgetVertex) (i : Fin (reductionNumVars H L₃)) : Fin 3 :=
  if i ∈ C.map (layer1Emb H L₃) then yesOptAct (s i) else 0

private noncomputable def yesRSurr {H : SetCoverInstance} (L₃ : ℕ) (R δ w₃ : ℝ)
    (C : Finset (Fin H.numSets)) (s : Fin (reductionNumVars H L₃) → GadgetVertex)
    (a : Fin (reductionNumVars H L₃) → Fin 3) : ℝ :=
  (∑ j : Fin H.numSets, gadgetReward R δ (s (layer1Idx H L₃ j)) (a (layer1Idx H L₃ j))) +
    ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃) * (∏ j : C, yesIndC (s (layer1Idx H L₃ j.1)))

private lemma yesPolicyValue_eq {H : SetCoverInstance} {R δ γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {L₃ : ℕ} {w₃ : ℝ} (C : Finset (Fin H.numSets)) :
    policyValue (fun (s : Fin (reductionNumVars H L₃) → GadgetVertex) a ↦
      piPMF fun i ↦ gadgetTransition (s i) (a i)) (yesRSurr L₃ R δ w₃ C) hγ₀ hγ₁ (yesAct C) =
      fun s ↦ (∑ j : Fin H.numSets,
        yesStateVal R δ γ (layer1Idx H L₃ j ∈ C.map (layer1Emb H L₃)) (s (layer1Idx H L₃ j))) +
        ((γ * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃) / (1 - γ)) *
          (∏ j : C, yesReachC true (s (layer1Idx H L₃ j.1))) +
          ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃) *
            (∏ j : C, yesIndC (s (layer1Idx H L₃ j.1)))) := by
  let Γ := C.map (layer1Emb H L₃); let W : ℝ := (H.numElems : ℝ) * R + (L₃ : ℝ) * w₃
  refine (policyValue_unique _ (yesRSurr L₃ R δ w₃ C) hγ₀ hγ₁ (yesAct C) ?_).symm; ext s
  rw [policyBellmanOp_apply, bellmanActionVal_def]
  let p : Fin (reductionNumVars H L₃) → PMF GadgetVertex :=
    fun i ↦ gadgetTransition (s i) (yesAct C s i)
  have hsum : (∑ s' : Fin (reductionNumVars H L₃) → GadgetVertex, (piPMF p s').toReal *
      ((∑ j : Fin H.numSets, yesStateVal R δ γ (layer1Idx H L₃ j ∈ Γ) (s' (layer1Idx H L₃ j))) +
        ((γ * W / (1 - γ)) * (∏ j : C, yesReachC true (s' (layer1Idx H L₃ j.1))) +
          W * (∏ j : C, yesIndC (s' (layer1Idx H L₃ j.1)))))) =
      (∑ j : Fin H.numSets, ∑ u : GadgetVertex,
        (p (layer1Idx H L₃ j) u).toReal * yesStateVal R δ γ (layer1Idx H L₃ j ∈ Γ) u) +
      ((γ * W / (1 - γ)) *
          (∏ j : C, ∑ u : GadgetVertex, (p (layer1Idx H L₃ j.1) u).toReal * yesReachC true u) +
        W * (∏ j : C, ∑ u : GadgetVertex, (p (layer1Idx H L₃ j.1) u).toReal * yesIndC u)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦
        sum_toReal_piPMF_coord_yes p (layer1Idx H L₃ j) (yesStateVal R δ γ (layer1Idx H L₃ j ∈ Γ))
    · congr 1
      · simp_rw [← mul_assoc, mul_comm _ (γ * W / (1 - γ)), mul_assoc, ← Finset.mul_sum]
        rw [sum_toReal_piPMF_layer1Prod p C (yesReachC true)]
      · simp_rw [← mul_assoc, mul_comm _ W, mul_assoc, ← Finset.mul_sum]
        rw [sum_toReal_piPMF_layer1Prod p C yesIndC]
  change yesRSurr L₃ R δ w₃ C s (yesAct C s) + γ * (∑ s', (piPMF p s').toReal * _) = _
  rw [hsum]
  have hlayer1 : (∑ j : Fin H.numSets,
      gadgetReward R δ (s (layer1Idx H L₃ j)) (yesAct C s (layer1Idx H L₃ j))) +
      γ * (∑ j : Fin H.numSets, ∑ u : GadgetVertex,
        (p (layer1Idx H L₃ j) u).toReal * yesStateVal R δ γ (layer1Idx H L₃ j ∈ Γ) u) =
      ∑ j : Fin H.numSets, yesStateVal R δ γ (layer1Idx H L₃ j ∈ Γ) (s (layer1Idx H L₃ j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hactj : yesAct C s (layer1Idx H L₃ j) =
        if decide (layer1Idx H L₃ j ∈ Γ) then yesOptAct (s (layer1Idx H L₃ j)) else 0 := by
      dsimp only [yesAct]; by_cases h : layer1Idx H L₃ j ∈ Γ
      · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd h nh),
        ite_eq_left_iff.mpr (fun nh ↦ absurd (decide_eq_true h) nh)]
      · rw [ite_eq_right_iff.mpr (fun mh ↦ absurd mh h),
        ite_eq_right_iff.mpr (fun mh ↦ absurd (of_decide_eq_true mh) h)]
    dsimp only [p]; rw [hactj]
    exact bellman_yesStateVal R δ γ hγ₁ (decide (layer1Idx H L₃ j ∈ Γ)) (s (layer1Idx H L₃ j))
  have hactC : ∀ j : C, yesAct C s (layer1Idx H L₃ j.1) =
      if true then yesOptAct (s (layer1Idx H L₃ j.1)) else 0 := fun j ↦ by
    have hjΓ : layer1Idx H L₃ j.1 ∈ C.map (layer1Emb H L₃) := Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩
    dsimp only [yesAct]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjΓ h)]; rfl
  have hreach : (∏ j : C, ∑ u : GadgetVertex,
      (p (layer1Idx H L₃ j.1) u).toReal * yesReachC true u) =
      ∏ j : C, yesReachC true (s (layer1Idx H L₃ j.1)) :=
    Finset.prod_congr rfl fun j _ ↦ by
      dsimp only [p]; rw [hactC j]; exact (sum_gadgetTransition_yes true _).2
  have hind : (∏ j : C, ∑ u : GadgetVertex,
      (p (layer1Idx H L₃ j.1) u).toReal * yesIndC u) =
      ∏ j : C, yesReachC true (s (layer1Idx H L₃ j.1)) :=
    Finset.prod_congr rfl fun j _ ↦ by
      dsimp only [p]; rw [hactC j]; exact (sum_gadgetTransition_yes true _).1
  rw [hreach, hind]; have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hW : W * (∏ j : C, yesIndC (s (layer1Idx H L₃ j.1))) +
      γ * ((γ * W / (1 - γ)) * (∏ j : C, yesReachC true (s (layer1Idx H L₃ j.1))) +
        W * (∏ j : C, yesReachC true (s (layer1Idx H L₃ j.1)))) =
      (γ * W / (1 - γ)) * (∏ j : C, yesReachC true (s (layer1Idx H L₃ j.1))) +
        W * (∏ j : C, yesIndC (s (layer1Idx H L₃ j.1))) := by field_simp; ring
  dsimp only [yesRSurr]; linarith

private lemma rSurr_le_reductionReward {H : SetCoverInstance} (L₃ : ℕ) (R δ w₃ : ℝ)
    (hR : 0 ≤ R) (hw₃ : 0 ≤ w₃) {C : Finset (Fin H.numSets)} (hC : H.IsCover C)
    (s : Fin (reductionNumVars H L₃) → GadgetVertex) (a : Fin (reductionNumVars H L₃) → Fin 3) :
    yesRSurr L₃ R δ w₃ C s a ≤ reductionReward H L₃ R δ w₃ s a := by
  rw [yesRSurr, reductionReward_def, add_assoc]; refine add_le_add_right ?_ _
  have h2 : (H.numElems : ℝ) * R * (∏ j : C, yesIndC (s (layer1Idx H L₃ j.1))) ≤
      ∑ v : Fin H.numElems, reductionLayer2Reward H L₃ R s v := by
    rw [← show (∑ _v : Fin H.numElems, R * (∏ j : C, yesIndC (s (layer1Idx H L₃ j.1)))) =
      (H.numElems : ℝ) * R * (∏ j : C, yesIndC (s (layer1Idx H L₃ j.1))) by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hs : ∀ j ∈ C, s (layer1Idx H L₃ j) = .C
    · rw [(prod_yesIndC_cases C s).1 hs, mul_one, reductionLayer2Reward_eq_ite]
      obtain ⟨j, hjC, hjv⟩ := hC v
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨j, hjv, hs j hjC⟩ h)]
    · rw [(prod_yesIndC_cases C s).2 hs, mul_zero, reductionLayer2Reward_eq_ite]
      split_ifs <;> [exact hR; exact le_rfl]
  have h3 : (L₃ : ℝ) * w₃ * (∏ j : C, yesIndC (s (layer1Idx H L₃ j.1))) ≤
      (L₃ : ℝ) * reductionLayer3Reward H L₃ w₃ s := by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg L₃)
    by_cases hs : ∀ j ∈ C, s (layer1Idx H L₃ j) = .C
    · rw [(prod_yesIndC_cases C s).1 hs, mul_one, reductionLayer3Reward_eq_ite]
      have hall : ∀ v : Fin H.numElems, ∃ j, v ∈ H.sets j ∧ s (layer1Idx H L₃ j) = .C := fun v ↦
        let ⟨j, hjC, hjv⟩ := hC v; ⟨j, hjv, hs j hjC⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hall h)]
    · rw [(prod_yesIndC_cases C s).2 hs, mul_zero, reductionLayer3Reward_eq_ite]
      split_ifs <;> [exact hw₃; exact le_rfl]
  linarith

private lemma expected_yesPolicyValue_ge {H : SetCoverInstance} {R δ γ : ℝ} (hR : 0 ≤ R)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {L₃ : ℕ} {w₃ : ℝ} (hw₃ : 0 ≤ w₃)
    (C : Finset (Fin H.numSets)) (b₀ : PMF (Fin (reductionNumVars H L₃) → GadgetVertex))
    (hb₀ : ∀ s ∈ b₀.support, ∀ j : Fin H.numSets,
      s (layer1Idx H L₃ j) = .A ∨ s (layer1Idx H L₃ j) = .B) :
    ((C.card : ℝ) * R + γ * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃)) / (1 - γ) ≤
      ∑ s : Fin (reductionNumVars H L₃) → GadgetVertex,
        (b₀ s).toReal *
          policyValue (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i))
            (yesRSurr L₃ R δ w₃ C) hγ₀ hγ₁ (yesAct C) s := by
  let Γ := C.map (layer1Emb H L₃); let W : ℝ := (H.numElems : ℝ) * R + (L₃ : ℝ) * w₃
  let c₀ : ℝ := (C.card : ℝ) * (R / (1 - γ)) + γ * W / (1 - γ)
  have hc₀ : ((C.card : ℝ) * R + γ * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃)) / (1 - γ) = c₀ := by
    dsimp only [c₀, W]; ring
  have hpoint : ∀ s : Fin (reductionNumVars H L₃) → GadgetVertex,
      (b₀ s).toReal * c₀ ≤
        (b₀ s).toReal * policyValue (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i))
          (yesRSurr L₃ R δ w₃ C) hγ₀ hγ₁ (yesAct C) s := by
    intro s
    by_cases hs : s ∈ b₀.support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [yesPolicyValue_eq hγ₀ hγ₁ C]
      have h1 : (∑ j : Fin H.numSets,
          yesStateVal R δ γ (layer1Idx H L₃ j ∈ Γ) (s (layer1Idx H L₃ j))) =
          (C.card : ℝ) * (R / (1 - γ)) := by
        have hterm : ∀ j : Fin H.numSets,
            yesStateVal R δ γ (layer1Idx H L₃ j ∈ Γ) (s (layer1Idx H L₃ j)) =
              if j ∈ C then R / (1 - γ) else 0 := fun j ↦ by
          by_cases hjC : j ∈ C
          · have hjΓ : layer1Idx H L₃ j ∈ Γ := Finset.mem_map.mpr ⟨j, hjC, rfl⟩
            rcases hb₀ s hs j with h | h <;>
              simp only [yesStateVal, h, hjC, hjΓ, decide_eq_true, ↓reduceIte]
          · have hjΓ : layer1Idx H L₃ j ∉ Γ :=
              fun hmem ↦ hjC ((Finset.mem_map' (layer1Emb H L₃)).mp hmem)
            rcases hb₀ s hs j with h | h <;>
              simp only [yesStateVal, h, hjC, hjΓ, decide_eq_true_eq, ↓reduceIte]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
      have hreach : (∏ j : C, yesReachC true (s (layer1Idx H L₃ j.1))) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by
          rcases hb₀ s hs j.1 with h | h <;> simp [yesReachC, h]
      have hind : 0 ≤ W * (∏ j : C, yesIndC (s (layer1Idx H L₃ j.1))) :=
        mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ by
          cases s (layer1Idx H L₃ j.1) <;> simp [yesIndC])
      dsimp only [c₀]; rw [h1, hreach, mul_one]; linarith
    · have hb0 : b₀ s = 0 := by_contra fun hne ↦ hs ((PMF.mem_support_iff b₀ s).mpr hne)
      rw [hb0, ENNReal.toReal_zero, zero_mul, zero_mul]
  calc ((C.card : ℝ) * R + γ * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃)) / (1 - γ)
      = c₀ := hc₀
    _ = (∑ s : Fin (reductionNumVars H L₃) → GadgetVertex, (b₀ s).toReal) * c₀ := by
          rw [sum_toReal_pmf_eq_one b₀, one_mul]
    _ = ∑ s : Fin (reductionNumVars H L₃) → GadgetVertex, (b₀ s).toReal * c₀ :=
          Finset.sum_mul _ _ _
    _ ≤ ∑ s : Fin (reductionNumVars H L₃) → GadgetVertex,
          (b₀ s).toReal * policyValue (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i))
            (yesRSurr L₃ R δ w₃ C) hγ₀ hγ₁ (yesAct C) s :=
          Finset.sum_le_sum fun s _ ↦ hpoint s

private lemma tendsto_finset_sum_yes {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma policyReturn_liftPolicy_eq_policyValue_yes {S A O : Type*}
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
  have htend_lhs := truncatedReturn_tendsto_policyReturn b₀ P r (fun s ↦ PMF.pure (proj s))
    hγ₀ hγ₁ (liftPolicy id d)
  have htend_iter : Tendsto (fun n ↦ (policyBellmanOp P r γ (fun s ↦ d (proj s)))^[n] 0) atTop
      (𝓝 (policyValue P r hγ₀ hγ₁ (fun s ↦ d (proj s)))) := by
    rw [policyValue_def]
    exact (contractingWith_policyBellmanOp P r hγ₀ hγ₁ _).tendsto_iterate_fixedPoint 0
  have htend_rhs := tendsto_finset_sum_yes Finset.univ fun s _ ↦
    ((continuous_apply s).tendsto _ |>.comp htend_iter).const_mul (b₀ s).toReal
  rw [funext fun n ↦ htrunc n b₀] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

private lemma yesCompleteness_core {H : SetCoverInstance} {R δ γ : ℝ} (hR : 0 ≤ R)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {L₃ : ℕ} {w₃ : ℝ} (hw₃ : 0 ≤ w₃)
    {C : Finset (Fin H.numSets)} (hC : H.IsCover C)
    (b₀ : PMF (Fin (reductionNumVars H L₃) → GadgetVertex))
    (hb₀ : ∀ s ∈ b₀.support, ∀ j : Fin H.numSets,
      s (layer1Idx H L₃ j) = .A ∨ s (layer1Idx H L₃ j) = .B)
    {O A : Type*} [Finite O] [Fintype A] [Nonempty A]
    (P : (Fin (reductionNumVars H L₃) → GadgetVertex) → A →
      PMF (Fin (reductionNumVars H L₃) → GadgetVertex))
    (r : (Fin (reductionNumVars H L₃) → GadgetVertex) → A → ℝ)
    (proj : (Fin (reductionNumVars H L₃) → GadgetVertex) → O) (d : O → A)
    (hval : policyValue P r hγ₀ hγ₁ (fun s ↦ d (proj s)) =
      policyValue (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i))
        (reductionReward H L₃ R δ w₃) hγ₀ hγ₁ (yesAct C)) :
    ((C.card : ℝ) * R + γ * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃)) / (1 - γ) ≤
      optPolicyReturn b₀ P r (fun s ↦ PMF.pure (proj s)) γ := by
  refine le_trans (expected_yesPolicyValue_ge (δ := δ) hR hγ₀ hγ₁ hw₃ C b₀ hb₀)
    (le_trans (b := ∑ s, (b₀ s).toReal *
      policyValue (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i))
        (reductionReward H L₃ R δ w₃) hγ₀ hγ₁ (yesAct C) s) ?_ ?_)
  · refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact (le_policyValue_of_le_policyBellmanOp
      (P := fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i))
      (r := reductionReward H L₃ R δ w₃) hγ₀ hγ₁ (yesAct C)
      (v := policyValue (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i))
        (yesRSurr L₃ R δ w₃ C) hγ₀ hγ₁ (yesAct C)) fun s' ↦ by
      conv_lhs =>
        rw [← policyBellmanOp_policyValue
          (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i))
          (yesRSurr L₃ R δ w₃ C) hγ₀ hγ₁ (yesAct C)]
      rw [policyBellmanOp_apply, policyBellmanOp_apply, bellmanActionVal_def, bellmanActionVal_def]
      exact add_le_add_left (rSurr_le_reductionReward L₃ R δ w₃ hR hw₃ hC s' (yesAct C s')) _) s
  · rw [← hval, ← policyReturn_liftPolicy_eq_policyValue_yes b₀ P r proj hγ₀ hγ₁ d]
    rw [optPolicyReturn_def]
    refine le_csSup ⟨∑ s, (b₀ s).toReal * optValue P r hγ₀ hγ₁ s, ?_⟩
      ⟨liftPolicy id d, rfl⟩
    rintro _ ⟨π, rfl⟩; exact policyReturn_le_optValue b₀ P r _ hγ₀ hγ₁ π

/-- YES-instance completeness lower bound for `reductionSensorProblem`:
if `C` is a cover of `H`, then selecting `Γ = C.map (layer1Emb H L₃)` achieves optimal return
at least `((C.card : ℝ) * R + γ * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃)) / (1 - γ)`. -/
theorem reductionSensor_optReturn_ge_of_isCover (H : SetCoverInstance) {R δ γ : ℝ}
    (hR : 0 ≤ R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) {w₃ : ℝ} (hw₃ : 0 ≤ w₃) (k : ℕ)
    {C : Finset (Fin H.numSets)} (hC : H.IsCover C) :
    ((C.card : ℝ) * R + γ * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃)) / (1 - γ) ≤
      (reductionSensorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optReturn (C.map (layer1Emb H L₃)) := by
  let Γ : Finset (Fin (reductionNumVars H L₃)) := C.map (layer1Emb H L₃)
  let proj : (Fin (reductionNumVars H L₃) → GadgetVertex) → (∀ _ : Γ, GadgetVertex) :=
    fun s i ↦ s i.1
  let d : (∀ _ : Γ, GadgetVertex) → (Fin (reductionNumVars H L₃) → Fin 3) := fun o i ↦
    if hi : i ∈ C.map (layer1Emb H L₃) then yesOptAct (o ⟨i, hi⟩) else 0
  have hd_eq : (fun s ↦ d (proj s)) = yesAct C := funext fun s ↦ funext fun i ↦ by
    dsimp only [d, proj, yesAct]; split_ifs <;> rfl
  have hobs : (fun s : Fin (reductionNumVars H L₃) → GadgetVertex ↦
      piPMF fun i : Γ ↦ PMF.pure (s i.1)) = fun s ↦ PMF.pure (proj s) := by
    ext s o
    by_cases ho : o = proj s
    · subst ho
      rw [piPMF_apply, PMF.pure_apply_self]
      exact Finset.prod_eq_one fun i _ ↦ PMF.pure_apply_self _
    · simp only [piPMF_apply, PMF.pure_apply, ho, ↓reduceIte]
      obtain ⟨j, hj⟩ : ∃ j : Γ, o j ≠ s j.1 := by
        by_contra hall; push Not at hall; exact ho (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [hj, ↓reduceIte]
  have hb₀ : ∀ s ∈ (piPMF fun _ : Fin (reductionNumVars H L₃) ↦ halfAB).support,
      ∀ j : Fin H.numSets, s (layer1Idx H L₃ j) = .A ∨ s (layer1Idx H L₃ j) = .B := by
    intro s hs j
    have hsj : s (layer1Idx H L₃ j) ∈ halfAB.support :=
      (mem_support_piPMF_iff _ s).mp hs (layer1Idx H L₃ j)
    rw [mem_support_halfAB_iff] at hsj
    cases hval : s (layer1Idx H L₃ j) <;> simp [hval] at hsj ⊢
  refine (yesCompleteness_core hR hγ₀ hγ₁ hw₃ hC (piPMF fun _ ↦ halfAB) hb₀
    (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i)) (reductionReward H L₃ R δ w₃)
    proj d (by rw [hd_eq])).trans_eq ?_
  rw [SensorSelectionProblem.optReturn_def]
  congr 1
  exact hobs.symm

/-- YES-instance completeness lower bound for `reductionUniformSensorProblem`. -/
theorem reductionUniformSensor_optReturn_ge_of_isCover (H : SetCoverInstance) {R δ γ : ℝ}
    (hR : 0 ≤ R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) {w₃ : ℝ} (hw₃ : 0 ≤ w₃) (k : ℕ)
    {C : Finset (Fin H.numSets)} (hC : H.IsCover C) :
    ((C.card : ℝ) * R + γ * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃)) / (1 - γ) ≤
      (reductionUniformSensorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optReturn
        (C.map (layer1Emb H L₃)) :=
  reductionSensor_optReturn_ge_of_isCover H hR hγ₀ hγ₁ L₃ hw₃ k hC

/-- YES-instance completeness lower bound for `reductionActuatorProblem`:
if `C` is a cover of `H`, then installing actuators `ϒ = C.map (layer1Emb H L₃)` achieves optimal
return at least `((C.card : ℝ) * R + γ * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃)) / (1 - γ)`. -/
theorem reductionActuator_optReturn_ge_of_isCover (H : SetCoverInstance) {R δ γ : ℝ}
    (hR : 0 ≤ R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) {w₃ : ℝ} (hw₃ : 0 ≤ w₃) (k : ℕ)
    {C : Finset (Fin H.numSets)} (hC : H.IsCover C) :
    ((C.card : ℝ) * R + γ * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃)) / (1 - γ) ≤
      (reductionActuatorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optReturn (C.map (layer1Emb H L₃)) := by
  let ϒ : Finset (Fin (reductionNumVars H L₃)) := C.map (layer1Emb H L₃)
  let d : (Fin (reductionNumVars H L₃) → GadgetVertex) → (∀ _ : ϒ, Fin 3) :=
    fun s i ↦ yesOptAct (s i.1)
  have hembed : ∀ s : Fin (reductionNumVars H L₃) → GadgetVertex,
      (fun i : Fin (reductionNumVars H L₃) ↦
        if hi : i ∈ ϒ then d s ⟨i, hi⟩ else (0 : Fin 3)) = yesAct C s := fun s ↦ by
    ext i; dsimp only [d, yesAct]; split_ifs <;> rfl
  let Pϒ : (Fin (reductionNumVars H L₃) → GadgetVertex) → (∀ _ : ϒ, Fin 3) →
      PMF (Fin (reductionNumVars H L₃) → GadgetVertex) :=
    fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (if hi : i ∈ ϒ then a ⟨i, hi⟩ else 0)
  let rϒ : (Fin (reductionNumVars H L₃) → GadgetVertex) → (∀ _ : ϒ, Fin 3) → ℝ :=
    fun s a ↦ reductionReward H L₃ R δ w₃ s (fun i ↦ if hi : i ∈ ϒ then a ⟨i, hi⟩ else 0)
  have hval : policyValue Pϒ rϒ hγ₀ hγ₁ (fun s ↦ d (id s)) =
      policyValue (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i))
        (reductionReward H L₃ R δ w₃) hγ₀ hγ₁ (yesAct C) := by
    refine (policyValue_unique Pϒ rϒ hγ₀ hγ₁ (fun s ↦ d (id s)) ?_).symm
    ext s
    have hP : Pϒ s (d s) = piPMF fun i ↦ gadgetTransition (s i) (yesAct C s i) := by
      change piPMF (fun i ↦ gadgetTransition (s i)
        ((fun i ↦ if hi : i ∈ ϒ then d s ⟨i, hi⟩ else (0 : Fin 3)) i)) = _
      rw [hembed s]
    have hr : rϒ s (d s) = reductionReward H L₃ R δ w₃ s (yesAct C s) := by
      dsimp only [rϒ]; rw [hembed s]
    rw [policyBellmanOp_apply, bellmanActionVal_def]
    change rϒ s (d s) + γ * ∑ s', (Pϒ s (d s) s').toReal * _ = _
    rw [hP, hr]
    conv_rhs =>
      rw [← policyBellmanOp_policyValue
        (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i))
        (reductionReward H L₃ R δ w₃) hγ₀ hγ₁ (yesAct C)]
    rw [policyBellmanOp_apply, bellmanActionVal_def]
  have hb₀ : ∀ s ∈ (PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A).support,
      ∀ j : Fin H.numSets, s (layer1Idx H L₃ j) = .A ∨ s (layer1Idx H L₃ j) = .B := by
    intro s hs j
    rw [PMF.support_pure, Set.mem_singleton_iff] at hs
    left; exact congrFun hs (layer1Idx H L₃ j)
  refine (yesCompleteness_core hR hγ₀ hγ₁ hw₃ hC
    (PMF.pure fun _ ↦ GadgetVertex.A) hb₀ Pϒ rϒ id d hval).trans_eq ?_
  rw [ActuatorSelectionProblem.optReturn_def]
  rfl

/-- YES-instance completeness lower bound for `reductionUniformActuatorProblem`. -/
theorem reductionUniformActuator_optReturn_ge_of_isCover (H : SetCoverInstance) {R δ γ : ℝ}
    (hR : 0 ≤ R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) {w₃ : ℝ} (hw₃ : 0 ≤ w₃) (k : ℕ)
    {C : Finset (Fin H.numSets)} (hC : H.IsCover C) :
    ((C.card : ℝ) * R + γ * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃)) / (1 - γ) ≤
      (reductionUniformActuatorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optReturn
        (C.map (layer1Emb H L₃)) :=
  reductionActuator_optReturn_ge_of_isCover H hR hγ₀ hγ₁ L₃ hw₃ k hC

private lemma exists_cover_card_eq_of_mem {I : SetCoverDecisionInstance}
    (hk : I.2 ≤ I.1.numSets) (hYes : I ∈ setCoverLanguage) :
    ∃ C : Finset (Fin I.1.numSets), I.1.IsCover C ∧ C.card = I.2 := by
  rw [mem_setCoverLanguage_iff] at hYes
  obtain ⟨C₀, hC₀, hcard₀⟩ := hYes
  obtain ⟨C, hsub, hcard⟩ := Finset.exists_superset_card_eq hcard₀ (by simpa using hk)
  exact ⟨C, fun v ↦ let ⟨j, hj, hv⟩ := hC₀ v; ⟨j, hsub hj, hv⟩, hcard⟩

private lemma sensor_optReturn_le_optBudgetedReturn (S : SensorSelectionProblem)
    {Γ : Finset (Fin S.numSensors)} (hΓ : S.IsFeasible Γ) :
    S.optReturn Γ ≤ S.optBudgetedReturn := by
  rw [SensorSelectionProblem.optBudgetedReturn_def]
  refine le_csSup ?_ ⟨Γ, hΓ, rfl⟩
  refine ⟨Finset.max' (Finset.univ.image S.optReturn)
    (Finset.univ_nonempty.image _), fun v hv ↦ ?_⟩
  rcases hv with ⟨Γ', _, rfl⟩
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ Γ'))

private lemma actuator_optReturn_le_optBudgetedReturn (A : ActuatorSelectionProblem)
    {ϒ : Finset (Fin A.mdp.numActionVars)} (hϒ : A.IsFeasible ϒ) :
    A.optReturn ϒ ≤ A.optBudgetedReturn := by
  rw [ActuatorSelectionProblem.optBudgetedReturn_def]
  refine le_csSup ?_ ⟨ϒ, hϒ, rfl⟩
  refine ⟨Finset.max' (Finset.univ.image A.optReturn)
    (Finset.univ_nonempty.image _), fun v hv ↦ ?_⟩
  rcases hv with ⟨ϒ', _, rfl⟩
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ ϒ'))

/-- YES-instance completeness lower bound on `optBudgetedReturn` for
`setCoverToCompactSensor3Layer`. -/
theorem setCoverToCompactSensor3Layer_optBudgetedReturn_ge_of_mem (d : ℕ)
    (I : SetCoverDecisionInstance) (hk : I.2 ≤ I.1.numSets) (hYes : I ∈ setCoverLanguage) :
    ((I.2 : ℝ) * 1 + (1 / 2 : ℝ) * ((I.1.numElems : ℝ) * 1 + (reductionL3Count d I : ℝ) * 1)) /
      (1 - 1 / 2) ≤
      (setCoverToCompactSensor3Layer d I).toSensorSelectionProblem.optBudgetedReturn := by
  obtain ⟨C, hC, hcard⟩ := exists_cover_card_eq_of_mem hk hYes
  let L₃ := reductionL3Count d I
  let Γ : Finset (Fin (reductionNumVars I.1 L₃)) := C.map (layer1Emb I.1 L₃)
  have hfeas : (reductionSensorProblem I.1 1 (2 * reductionNumVars I.1 L₃) (1 / 2)
      (by norm_num) (by norm_num) L₃ 1 I.2).IsFeasible Γ :=
    (reductionSensor_isFeasible_iff _ _ _ _ _ _ _ _ _ _).mpr
      ⟨fun i hi ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi; exact j.2,
        by dsimp only [Γ]; rw [Finset.card_map, hcard]⟩
  have hle : ((I.2 : ℝ) * 1 + (1 / 2 : ℝ) * ((I.1.numElems : ℝ) * 1 + (L₃ : ℝ) * 1)) /
      (1 - 1 / 2) ≤ (reductionSensorProblem I.1 1 (2 * reductionNumVars I.1 L₃) (1 / 2)
        (by norm_num) (by norm_num) L₃ 1 I.2).optReturn Γ := by
    rw [← hcard]
    exact reductionSensor_optReturn_ge_of_isCover I.1 zero_le_one (by norm_num) (by norm_num)
      L₃ zero_le_one I.2 hC
  rw [setCoverToCompactSensor3Layer_optBudgetedReturn_eq]
  exact hle.trans (sensor_optReturn_le_optBudgetedReturn _ hfeas)

/-- YES-instance completeness lower bound on `optBudgetedReturn` for
`setCoverToCompactSensor3LayerUniform`. -/
theorem setCoverToCompactSensor3LayerUniform_optBudgetedReturn_ge_of_mem (d : ℕ)
    (I : SetCoverDecisionInstance) (hk : I.2 ≤ I.1.numSets) (hYes : I ∈ setCoverLanguage) :
    ((I.2 : ℝ) * 1 + (1 / 2 : ℝ) * ((I.1.numElems : ℝ) * 1 + (reductionL3Count d I : ℝ) * 1)) /
      (1 - 1 / 2) ≤
      (setCoverToCompactSensor3LayerUniform d I).toSensorSelectionProblem.optBudgetedReturn := by
  obtain ⟨C, hC, hcard⟩ := exists_cover_card_eq_of_mem hk hYes
  let L₃ := reductionL3Count d I
  let Γ : Finset (Fin (reductionNumVars I.1 L₃)) := C.map (layer1Emb I.1 L₃)
  have hfeas : (reductionUniformSensorProblem I.1 1 (2 * reductionNumVars I.1 L₃) (1 / 2)
      (by norm_num) (by norm_num) L₃ 1 I.2).IsFeasible Γ :=
    (reductionUniformSensor_isFeasible_iff _ _ _ _ _ _ _ _ _ _).mpr
      (by dsimp only [Γ]; rw [Finset.card_map, hcard])
  have hle : ((I.2 : ℝ) * 1 + (1 / 2 : ℝ) * ((I.1.numElems : ℝ) * 1 + (L₃ : ℝ) * 1)) /
      (1 - 1 / 2) ≤ (reductionUniformSensorProblem I.1 1 (2 * reductionNumVars I.1 L₃) (1 / 2)
        (by norm_num) (by norm_num) L₃ 1 I.2).optReturn Γ := by
    rw [← hcard]
    exact reductionUniformSensor_optReturn_ge_of_isCover I.1 zero_le_one (by norm_num)
      (by norm_num) L₃ zero_le_one I.2 hC
  rw [setCoverToCompactSensor3LayerUniform_optBudgetedReturn_eq]
  exact hle.trans (sensor_optReturn_le_optBudgetedReturn _ hfeas)

/-- YES-instance completeness lower bound on `optBudgetedReturn` for
`setCoverToCompactActuator3Layer`. -/
theorem setCoverToCompactActuator3Layer_optBudgetedReturn_ge_of_mem (d : ℕ)
    (I : SetCoverDecisionInstance) (hk : I.2 ≤ I.1.numSets) (hYes : I ∈ setCoverLanguage) :
    ((I.2 : ℝ) * 1 + (1 / 2 : ℝ) * ((I.1.numElems : ℝ) * 1 + (reductionL3Count d I : ℝ) * 1)) /
      (1 - 1 / 2) ≤
      (setCoverToCompactActuator3Layer d I).toActuatorSelectionProblem.optBudgetedReturn := by
  obtain ⟨C, hC, hcard⟩ := exists_cover_card_eq_of_mem hk hYes
  let L₃ := reductionL3Count d I
  let ϒ : Finset (Fin (reductionNumVars I.1 L₃)) := C.map (layer1Emb I.1 L₃)
  have hfeas : (reductionActuatorProblem I.1 1 (2 * reductionNumVars I.1 L₃) (1 / 2)
      (by norm_num) (by norm_num) L₃ 1 I.2).IsFeasible ϒ :=
    (reductionActuator_isFeasible_iff _ _ _ _ _ _ _ _ _ _).mpr
      ⟨fun i hi ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi; exact j.2,
        by dsimp only [ϒ]; rw [Finset.card_map, hcard]⟩
  have hle : ((I.2 : ℝ) * 1 + (1 / 2 : ℝ) * ((I.1.numElems : ℝ) * 1 + (L₃ : ℝ) * 1)) /
      (1 - 1 / 2) ≤ (reductionActuatorProblem I.1 1 (2 * reductionNumVars I.1 L₃) (1 / 2)
        (by norm_num) (by norm_num) L₃ 1 I.2).optReturn ϒ := by
    rw [← hcard]
    exact reductionActuator_optReturn_ge_of_isCover I.1 zero_le_one (by norm_num) (by norm_num)
      L₃ zero_le_one I.2 hC
  rw [setCoverToCompactActuator3Layer_optBudgetedReturn_eq]
  exact hle.trans (actuator_optReturn_le_optBudgetedReturn _ hfeas)

/-- YES-instance completeness lower bound on `optBudgetedReturn` for
`setCoverToCompactActuator3LayerUniform`. -/
theorem setCoverToCompactActuator3LayerUniform_optBudgetedReturn_ge_of_mem (d : ℕ)
    (I : SetCoverDecisionInstance) (hk : I.2 ≤ I.1.numSets) (hYes : I ∈ setCoverLanguage) :
    ((I.2 : ℝ) * 1 + (1 / 2 : ℝ) * ((I.1.numElems : ℝ) * 1 + (reductionL3Count d I : ℝ) * 1)) /
      (1 - 1 / 2) ≤
      (setCoverToCompactActuator3LayerUniform d
        I).toActuatorSelectionProblem.optBudgetedReturn := by
  obtain ⟨C, hC, hcard⟩ := exists_cover_card_eq_of_mem hk hYes
  let L₃ := reductionL3Count d I
  let ϒ : Finset (Fin (reductionNumVars I.1 L₃)) := C.map (layer1Emb I.1 L₃)
  have hfeas : (reductionUniformActuatorProblem I.1 1 (2 * reductionNumVars I.1 L₃) (1 / 2)
      (by norm_num) (by norm_num) L₃ 1 I.2).IsFeasible ϒ :=
    (reductionUniformActuator_isFeasible_iff _ _ _ _ _ _ _ _ _ _).mpr
      (by dsimp only [ϒ]; rw [Finset.card_map, hcard])
  have hle : ((I.2 : ℝ) * 1 + (1 / 2 : ℝ) * ((I.1.numElems : ℝ) * 1 + (L₃ : ℝ) * 1)) /
      (1 - 1 / 2) ≤ (reductionUniformActuatorProblem I.1 1 (2 * reductionNumVars I.1 L₃) (1 / 2)
        (by norm_num) (by norm_num) L₃ 1 I.2).optReturn ϒ := by
    rw [← hcard]
    exact reductionUniformActuator_optReturn_ge_of_isCover I.1 zero_le_one (by norm_num)
      (by norm_num) L₃ zero_le_one I.2 hC
  rw [setCoverToCompactActuator3LayerUniform_optBudgetedReturn_eq]
  exact hle.trans (actuator_optReturn_le_optBudgetedReturn _ hfeas)
end YesCompleteness
end Papers.arxiv_2407_07310
