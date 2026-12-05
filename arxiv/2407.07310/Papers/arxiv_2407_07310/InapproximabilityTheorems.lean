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

import Papers.arxiv_2407_07310.ReductionCompleteness
import Papers.arxiv_2407_07310.ReductionSoundness
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Decision NP-Hardness and $N^{1-c}$ Inapproximability Theorems (`Theorems 1–2`, `Corollary 1`)

Formalizes the main computational complexity and inapproximability results of `arXiv:2407.07310v3`
under standard Lean axioms:

1. **Decision NP-Hardness (`Problems 1–2`, `Corollary 1`)**: genuine polynomial-time many-one
   reductions (`PolyTimeManyOneReducible`) from `setCoverLanguage` establishing `IsNPHard` for
   `compactSensorDecisionLanguage`, `compactPOMDPSensorDecisionLanguage`, and
   `compactActuatorDecisionLanguage` (both general and uniform-cost restrictions).
2. **Polynomial-Time Set-Cover Verifier (`checkSetCoverBits`)**: extracts and verifies a valid
   `SetCover` solution from the Boolean indicator output of any polynomial-time approximation
   algorithm.
3. **Strong Inapproximability (`Theorem 1`, `Corollary 1`, `Theorem 2`)**: unless $P = NP$, no
   polynomial-time algorithm can approximate `fMDP-SS`, `POMDP-SS`, or `fMDP-AS` (even with
   uniform unit costs) to within a factor of $N^{1-c}$ for any real $c > 1$, where $N$ is the
   number of state variables.
4. **Exact 3-Layer Ratio Analysis & Counterexample (`Equation (4)` / `eq:badratio`,
   `main.tex:372–374`)**: exact YES/NO ratio formula `literalApproxRatio`, concrete counterexample
   `eq_badratio_counterexample` showing the literal $n^c$-copy construction can exceed $n^{1-c}$
   and strictly exceeds $N^{1-c}$ for $N = m + n + n^c$, and the strict $N^{1-c}$ gap bound for
   the scaled-weight reduction.
5. **Unconditional Non-Degenerate Witnesses & Oracle Satisfiability (`intended_domain_nonvacuity`,
   `approxRatio_satisfiable_without_polyTime`)**: concrete uniform-cost YES and NO instances with
   at least 4 state variables, 4 sensors/actuators, and positive budget, together with
   noncomputable realization of the $N^{1-c}$ approximation ratio without `ComputableInPolyTime`.

## Main declarations

* `Papers.arxiv_2407_07310.fmdp_ss_decision_isNPHard`,
  `Papers.arxiv_2407_07310.pomdp_ss_decision_isNPHard`,
  `Papers.arxiv_2407_07310.fmdp_as_decision_isNPHard`
* `Papers.arxiv_2407_07310.checkSetCoverBits`,
  `Papers.arxiv_2407_07310.computableInPolyTime_setCoverVerifier`
* `Papers.arxiv_2407_07310.theorem1_fmdp_ss_inapproximable`,
  `Papers.arxiv_2407_07310.theorem1_fmdp_ss_uniform_inapproximable`,
  `Papers.arxiv_2407_07310.corollary1_pomdp_ss_inapproximable`,
  `Papers.arxiv_2407_07310.corollary1_pomdp_ss_uniform_inapproximable`,
  `Papers.arxiv_2407_07310.theorem2_fmdp_as_inapproximable`,
  `Papers.arxiv_2407_07310.theorem2_fmdp_as_uniform_inapproximable`
* `Papers.arxiv_2407_07310.literalApproxRatio`,
  `Papers.arxiv_2407_07310.eq_badratio_counterexample`,
  `Papers.arxiv_2407_07310.intended_domain_nonvacuity`,
  `Papers.arxiv_2407_07310.approxRatio_satisfiable_without_polyTime`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 2, Section 3.1, and
  Appendix B.2, lines 208–211, 224–227, 244–246, 321–394, 603–609): `Problems 1–2`,
  `\textsc{SetCover}` (`Problem 3`), `Theorem 1`, `Equation (4)` (`eq:badratio`), `Corollary 1`,
  and `Theorem 2`.
-/

public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators
open Computability

/-! ### Section 1: Scaled-Reduction Completeness, Soundness, and Concrete Witnesses -/

private lemma exists_cover_card_eq_of_mem_sc {I : SetCoverDecisionInstance}
    (hk : I.2 ≤ I.1.numSets) (hYes : I ∈ setCoverLanguage) :
    ∃ C : Finset (Fin I.1.numSets), I.1.IsCover C ∧ C.card = I.2 := by
  rw [mem_setCoverLanguage_iff] at hYes
  obtain ⟨C₀, hC₀, hcard₀⟩ := hYes
  obtain ⟨C, hsub, hcard⟩ := Finset.exists_superset_card_eq hcard₀ (by simpa using hk)
  exact ⟨C, hC₀.mono hsub, hcard⟩

private lemma scaled_slack_bound_cast (d : ℕ) (I : SetCoverDecisionInstance) :
    2 * ((I.1.numElems : ℝ) * 1 + ((1 : ℕ) : ℝ) * (reductionScaledWeight d I : ℝ)) ≤
      (1 + ((2 * (I.1.numSets + I.1.numElems + reductionScaledWeight d I) : ℕ) : ℝ)) * 1 := by
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) I.1.numSets]

private lemma scaled_slack_bound_real (d : ℕ) (I : SetCoverDecisionInstance) :
    2 * ((I.1.numElems : ℝ) * 1 + ((1 : ℕ) : ℝ) * (reductionScaledWeight d I : ℝ)) ≤
      (1 + 2 * ((I.1.numSets : ℝ) + (I.1.numElems : ℝ) + (reductionScaledWeight d I : ℝ))) * 1 := by
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) I.1.numSets]

/-- YES-instance completeness lower bound on `optBudgetedReturn` for
`setCoverToCompactSensorScaled`. -/
theorem setCoverToCompactSensorScaled_optBudgetedReturn_ge_of_mem (d : ℕ)
    (I : SetCoverDecisionInstance) (hk : I.2 ≤ I.1.numSets) (hYes : I ∈ setCoverLanguage) :
    2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (reductionScaledWeight d I : ℝ) ≤
      (setCoverToCompactSensorScaled d I).toSensorSelectionProblem.optBudgetedReturn := by
  obtain ⟨C, hC, hcard⟩ := exists_cover_card_eq_of_mem_sc hk hYes
  let W₃ := reductionScaledWeight d I
  let δR : ℝ := 2 * ((I.1.numSets : ℝ) + (I.1.numElems : ℝ) + (W₃ : ℝ))
  let Γ : Finset (Fin (reductionNumVars I.1 1)) := C.map (layer1Emb I.1 1)
  have hfeas : (reductionUniformSensorProblem I.1 1 δR (1 / 2)
      (by norm_num) (by norm_num) 1 (W₃ : ℝ) I.2).IsFeasible Γ :=
    (reductionUniformSensor_isFeasible_iff _ _ _ _ _ _ _ _ _ _).mpr
      (by dsimp only [Γ]; rw [Finset.card_map, hcard])
  have hle : ((C.card : ℝ) * 1 + (1 / 2 : ℝ) * ((I.1.numElems : ℝ) * 1 + ((1 : ℕ) : ℝ) * (W₃ : ℝ)))
      / (1 - 1 / 2) ≤ (reductionUniformSensorProblem I.1 1 δR (1 / 2)
        (by norm_num) (by norm_num) 1 (W₃ : ℝ) I.2).optReturn Γ :=
    reductionUniformSensor_optReturn_ge_of_isCover I.1 zero_le_one (by norm_num) (by norm_num)
      1 (Nat.cast_nonneg W₃) I.2 hC
  have halg : 2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (W₃ : ℝ) =
      ((C.card : ℝ) * 1 + (1 / 2 : ℝ) * ((I.1.numElems : ℝ) * 1 + ((1 : ℕ) : ℝ) * (W₃ : ℝ))) /
        (1 - 1 / 2) := by
    rw [hcard]; push_cast; ring
  rw [setCoverToCompactSensorScaled_optBudgetedReturn_eq, halg]
  exact hle.trans (SensorSelectionProblem.optReturn_le_optBudgetedReturn _ hfeas)

/-- NO-instance soundness upper bound on `optBudgetedReturn` for
`setCoverToCompactSensorScaled`. -/
theorem setCoverToCompactSensorScaled_optBudgetedReturn_le_of_not_mem (d : ℕ)
    (I : SetCoverDecisionInstance) (hNo : I ∉ setCoverLanguage) :
    (setCoverToCompactSensorScaled d I).toSensorSelectionProblem.optBudgetedReturn ≤
      2 * (I.2 : ℝ) + ((I.1.numElems - 1 : ℕ) : ℝ) := by
  have hNoCover : ¬ ∃ C : Finset (Fin I.1.numSets), I.1.IsCover C ∧ C.card ≤ I.2 := by
    simpa [mem_setCoverLanguage_iff] using hNo
  rw [setCoverToCompactSensorScaled_optBudgetedReturn_eq]
  refine (reductionUniformSensor_optBudgetedReturn_le_of_not_cover I.1 zero_lt_one (by norm_num)
    (by norm_num) 1 (Nat.cast_nonneg _) I.2 hNoCover (scaled_slack_bound_real d I)).trans_eq ?_
  ring

/-- YES-instance completeness lower bound on `optBudgetedReturn` for
`setCoverToCompactActuatorScaled`. -/
theorem setCoverToCompactActuatorScaled_optBudgetedReturn_ge_of_mem (d : ℕ)
    (I : SetCoverDecisionInstance) (hk : I.2 ≤ I.1.numSets) (hYes : I ∈ setCoverLanguage) :
    2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (reductionScaledWeight d I : ℝ) ≤
      (setCoverToCompactActuatorScaled d I).toActuatorSelectionProblem.optBudgetedReturn := by
  obtain ⟨C, hC, hcard⟩ := exists_cover_card_eq_of_mem_sc hk hYes
  let W₃ := reductionScaledWeight d I
  let δR : ℝ := 2 * ((I.1.numSets : ℝ) + (I.1.numElems : ℝ) + (W₃ : ℝ))
  let ϒ : Finset (Fin (reductionNumVars I.1 1)) := C.map (layer1Emb I.1 1)
  have hfeas : (reductionUniformActuatorProblem I.1 1 δR (1 / 2)
      (by norm_num) (by norm_num) 1 (W₃ : ℝ) I.2).IsFeasible ϒ :=
    (reductionUniformActuator_isFeasible_iff _ _ _ _ _ _ _ _ _ _).mpr
      (by dsimp only [ϒ]; rw [Finset.card_map, hcard])
  have hle : ((C.card : ℝ) * 1 + (1 / 2 : ℝ) * ((I.1.numElems : ℝ) * 1 + ((1 : ℕ) : ℝ) * (W₃ : ℝ)))
      / (1 - 1 / 2) ≤ (reductionUniformActuatorProblem I.1 1 δR (1 / 2)
        (by norm_num) (by norm_num) 1 (W₃ : ℝ) I.2).optReturn ϒ :=
    reductionUniformActuator_optReturn_ge_of_isCover I.1 zero_le_one (by norm_num) (by norm_num)
      1 (Nat.cast_nonneg W₃) I.2 hC
  have halg : 2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (W₃ : ℝ) =
      ((C.card : ℝ) * 1 + (1 / 2 : ℝ) * ((I.1.numElems : ℝ) * 1 + ((1 : ℕ) : ℝ) * (W₃ : ℝ))) /
        (1 - 1 / 2) := by
    rw [hcard]; push_cast; ring
  rw [setCoverToCompactActuatorScaled_optBudgetedReturn_eq, halg]
  exact hle.trans (ActuatorSelectionProblem.optReturn_le_optBudgetedReturn _ hfeas)

/-- NO-instance soundness upper bound on `optBudgetedReturn` for
`setCoverToCompactActuatorScaled`. -/
theorem setCoverToCompactActuatorScaled_optBudgetedReturn_le_of_not_mem (d : ℕ)
    (I : SetCoverDecisionInstance) (hNo : I ∉ setCoverLanguage) :
    (setCoverToCompactActuatorScaled d I).toActuatorSelectionProblem.optBudgetedReturn ≤
      2 * (I.2 : ℝ) + ((I.1.numElems - 1 : ℕ) : ℝ) := by
  have hNoCover : ¬ ∃ C : Finset (Fin I.1.numSets), I.1.IsCover C ∧ C.card ≤ I.2 := by
    simpa [mem_setCoverLanguage_iff] using hNo
  rw [setCoverToCompactActuatorScaled_optBudgetedReturn_eq]
  refine (reductionUniformActuator_optBudgetedReturn_le_of_not_cover I.1 zero_lt_one
    (by positivity) (by norm_num) (by norm_num) 1 (Nat.cast_nonneg _) I.2 hNoCover).trans_eq ?_
  ring

private lemma reductionScaledWeight_pos (d : ℕ) (I : SetCoverDecisionInstance) :
    2 ≤ reductionScaledWeight d I := by
  have hpow : 1 ≤ (I.1.numSets + I.1.numElems + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have hfac : 2 ≤ 2 * (I.2 + I.1.numElems + 1) := by omega
  calc
    2 ≤ 2 * (I.2 + I.1.numElems + 1) * 1 := by omega
    _ ≤ 2 * (I.2 + I.1.numElems + 1) * (I.1.numSets + I.1.numElems + 1) ^ d :=
      Nat.mul_le_mul_left _ hpow

/-- Concrete 2-element, 2-singleton-set `SetCoverInstance` (`S₀ = {0}`, `S₁ = {1}`) used for
concrete YES/NO decision witnesses and non-vacuity. -/
def twoElemDisjointSetCover : SetCoverInstance where
  numElems := 2
  numSets := 2
  sets := fun j ↦ {j}

lemma twoElemDisjointSetCover_yes_mem : (twoElemDisjointSetCover, 2) ∈ setCoverLanguage := by
  rw [mem_setCoverLanguage_iff]
  refine ⟨Finset.univ, fun v ↦ ⟨v, Finset.mem_univ v, Finset.mem_singleton_self v⟩, ?_⟩
  rw [Finset.card_fin]
  exact le_rfl

lemma twoElemDisjointSetCover_no_not_mem : (twoElemDisjointSetCover, 1) ∉ setCoverLanguage := by
  rw [mem_setCoverLanguage_iff]
  rintro ⟨C, hCov, hCard⟩
  obtain ⟨j₀, hj₀C, hj₀⟩ := hCov (0 : Fin 2)
  obtain ⟨j₁, hj₁C, hj₁⟩ := hCov (1 : Fin 2)
  have h0 : j₀ = (0 : Fin 2) := (Finset.mem_singleton.mp hj₀).symm
  have h1 : j₁ = (1 : Fin 2) := (Finset.mem_singleton.mp hj₁).symm
  subst h0; subst h1
  have hsub : ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)) ⊆ C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hj₀C
    · exact (Finset.mem_singleton.mp hx') ▸ hj₁C
  have h2le : 2 ≤ C.card := by
    have hpair : ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)).card = 2 := by decide
    exact hpair ▸ Finset.card_le_card hsub
  omega

private lemma sensorDecision_mem_of_scaled (d : ℕ) (I : SetCoverDecisionInstance)
    (hk : I.2 ≤ I.1.numSets) :
    I ∈ setCoverLanguage ↔
      (setCoverToCompactSensorScaled d I,
        (2 * I.2 + I.1.numElems + reductionScaledWeight d I, 0)) ∈
        compactSensorDecisionLanguage := by
  rw [mem_compactSensorDecisionLanguage_iff, SensorSelectionProblem.isSensorSelectionYes_iff,
    compactThresholdVal_def]
  dsimp only
  have hthr : ((2 * I.2 + I.1.numElems + reductionScaledWeight d I : ℕ) : ℝ) / ((0 : ℝ) + 1) =
      2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (reductionScaledWeight d I : ℝ) := by
    push_cast; ring
  rw [Nat.cast_zero, hthr]
  constructor
  · intro hYes
    let S := (setCoverToCompactSensorScaled d I).toSensorSelectionProblem
    obtain ⟨Γ, hfeas, hopt⟩ := S.exists_isFeasible_optReturn_eq_optBudgetedReturn
    exact ⟨Γ, hfeas, (setCoverToCompactSensorScaled_optBudgetedReturn_ge_of_mem d I hk hYes).trans
      hopt.symm.le⟩
  · intro ⟨Γ, hfeas, hge⟩
    by_contra hNo
    have hle := (SensorSelectionProblem.optReturn_le_optBudgetedReturn _ hfeas).trans
      (setCoverToCompactSensorScaled_optBudgetedReturn_le_of_not_mem d I hNo)
    have hsub : ((I.1.numElems - 1 : ℕ) : ℝ) ≤ (I.1.numElems : ℝ) := by
      exact_mod_cast Nat.sub_le I.1.numElems 1
    have hW : (2 : ℝ) ≤ (reductionScaledWeight d I : ℝ) := by
      exact_mod_cast reductionScaledWeight_pos d I
    linarith

private lemma actuatorDecision_mem_of_scaled (d : ℕ) (I : SetCoverDecisionInstance)
    (hk : I.2 ≤ I.1.numSets) :
    I ∈ setCoverLanguage ↔
      (setCoverToCompactActuatorScaled d I,
        (2 * I.2 + I.1.numElems + reductionScaledWeight d I, 0)) ∈
        compactActuatorDecisionLanguage := by
  rw [mem_compactActuatorDecisionLanguage_iff, ActuatorSelectionProblem.isActuatorSelectionYes_iff,
    compactThresholdVal_def]
  dsimp only
  have hthr : ((2 * I.2 + I.1.numElems + reductionScaledWeight d I : ℕ) : ℝ) / ((0 : ℝ) + 1) =
      2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (reductionScaledWeight d I : ℝ) := by
    push_cast; ring
  rw [Nat.cast_zero, hthr]
  constructor
  · intro hYes
    let A := (setCoverToCompactActuatorScaled d I).toActuatorSelectionProblem
    obtain ⟨ϒ, hfeas, hopt⟩ := A.exists_isFeasible_optReturn_eq_optBudgetedReturn
    exact ⟨ϒ, hfeas,
      (setCoverToCompactActuatorScaled_optBudgetedReturn_ge_of_mem d I hk hYes).trans hopt.symm.le⟩
  · intro ⟨ϒ, hfeas, hge⟩
    by_contra hNo
    have hle := (ActuatorSelectionProblem.optReturn_le_optBudgetedReturn _ hfeas).trans
      (setCoverToCompactActuatorScaled_optBudgetedReturn_le_of_not_mem d I hNo)
    have hsub : ((I.1.numElems - 1 : ℕ) : ℝ) ≤ (I.1.numElems : ℝ) := by
      exact_mod_cast Nat.sub_le I.1.numElems 1
    have hW : (2 : ℝ) ≤ (reductionScaledWeight d I : ℝ) := by
      exact_mod_cast reductionScaledWeight_pos d I
    linarith

/-- Concrete uniform-cost YES decision instance of `fMDP-SS` (`numStateVars = 5`, `budget = 2`). -/
def concreteYesSensorDecision : CompactSensorDecisionInstance :=
  (setCoverToCompactSensorScaled 0 (twoElemDisjointSetCover, 2), (16, 0))

/-- Concrete uniform-cost NO decision instance of `fMDP-SS` (`numStateVars = 5`, `budget = 1`). -/
def concreteNoSensorDecision : CompactSensorDecisionInstance :=
  (setCoverToCompactSensorScaled 0 (twoElemDisjointSetCover, 1), (12, 0))

/-- Concrete uniform-cost YES decision instance of `fMDP-AS` (`numStateVars = 5`, `budget = 2`). -/
def concreteYesActuatorDecision : CompactActuatorDecisionInstance :=
  (setCoverToCompactActuatorScaled 0 (twoElemDisjointSetCover, 2), (16, 0))

/-- Concrete uniform-cost NO decision instance of `fMDP-AS` (`numStateVars = 5`, `budget = 1`). -/
def concreteNoActuatorDecision : CompactActuatorDecisionInstance :=
  (setCoverToCompactActuatorScaled 0 (twoElemDisjointSetCover, 1), (12, 0))

private lemma concreteYesSensorDecision_mem :
    concreteYesSensorDecision ∈ compactSensorDecisionLanguage :=
  (sensorDecision_mem_of_scaled 0 (twoElemDisjointSetCover, 2) (by decide)).mp
    twoElemDisjointSetCover_yes_mem

private lemma concreteNoSensorDecision_not_mem :
    concreteNoSensorDecision ∉ compactSensorDecisionLanguage := by
  intro h
  exact twoElemDisjointSetCover_no_not_mem
    ((sensorDecision_mem_of_scaled 0 (twoElemDisjointSetCover, 1) (by decide)).mpr h)

private lemma concreteYesActuatorDecision_mem :
    concreteYesActuatorDecision ∈ compactActuatorDecisionLanguage :=
  (actuatorDecision_mem_of_scaled 0 (twoElemDisjointSetCover, 2) (by decide)).mp
    twoElemDisjointSetCover_yes_mem

private lemma concreteNoActuatorDecision_not_mem :
    concreteNoActuatorDecision ∉ compactActuatorDecisionLanguage := by
  intro h
  exact twoElemDisjointSetCover_no_not_mem
    ((actuatorDecision_mem_of_scaled 0 (twoElemDisjointSetCover, 1) (by decide)).mpr h)

/-! ### Section 2: Polynomial-Time Combinators & Decision NP-Hardness (`Problems 1–2`) -/

private lemma polyAddU {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma polyMulConstU {α αΓ : Type} {ea : α → List αΓ} [Finite αΓ] (c : ℕ) {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ c * f x) :=
  ((computableInPolyTime_const ea unaryUnit c).prodMk hf).comp computableInPolyTime_mul_unary

private lemma poly_isCover_univ :
    ComputableInPolyTime encodeSetCover encodeBool (fun H ↦ decide (H.IsCover Finset.univ)) := by
  let enc1 := encodeProdList encodeSetCover unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hH2 := (computableInPolyTime_fst enc1 unaryUnit).comp
    (computableInPolyTime_fst encodeSetCover unaryUnit)
  have hv2 := (computableInPolyTime_fst enc1 unaryUnit).comp
    (computableInPolyTime_snd encodeSetCover unaryUnit)
  have hj2 := computableInPolyTime_snd enc1 unaryUnit
  have hMem : ComputableInPolyTime enc2 encodeBool
      (fun q : (SetCoverInstance × ℕ) × ℕ ↦
        (setCoverBits q.1.1).getD (q.2 * q.1.1.numElems + q.1.2) false) :=
    ((hH2.comp computableInPolyTime_bits_setCover).prodMk
      (polyAddU ((hj2.prodMk (hH2.comp computableInPolyTime_numElems_setCover)).comp
        computableInPolyTime_mul_unary) hv2)).comp computableInPolyTime_list_getD
  have hExists :=
    ((computableInPolyTime_fst encodeSetCover unaryUnit).comp
      computableInPolyTime_numSets_setCover).exists_lt hMem
  refine (computableInPolyTime_numElems_setCover.forall_lt hExists).of_eq fun H ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    SetCoverInstance.isCover_iff, Finset.mem_univ, true_and]
  constructor
  · intro hall v
    obtain ⟨j, hj, hbit⟩ := hall v.1 v.2
    rw [setCoverBits_getD_entry H ⟨j, hj⟩ v] at hbit
    exact ⟨⟨j, hj⟩, of_decide_eq_true hbit⟩
  · intro hall v hv
    obtain ⟨j, hjv⟩ := hall ⟨v, hv⟩
    refine ⟨j.1, j.2, ?_⟩
    rw [setCoverBits_getD_entry H j ⟨v, hv⟩]
    exact decide_eq_true hjv

/-- Uniform-cost decision language for `fMDP-SS`. -/
def compactUniformSensorDecisionLanguage : Set CompactSensorDecisionInstance :=
  {p | p.1.HasUniformSensorCosts ∧ p ∈ compactSensorDecisionLanguage}

lemma compactUniformSensorDecisionLanguage_def :
    compactUniformSensorDecisionLanguage =
      {p | p.1.HasUniformSensorCosts ∧ p ∈ compactSensorDecisionLanguage} := by rfl

@[grind =]
lemma mem_compactUniformSensorDecisionLanguage_iff {p : CompactSensorDecisionInstance} :
    p ∈ compactUniformSensorDecisionLanguage ↔
      p.1.HasUniformSensorCosts ∧ p ∈ compactSensorDecisionLanguage := Iff.rfl

/-- Uniform-cost decision language for `POMDP-SS`. -/
def compactUniformPOMDPSensorDecisionLanguage : Set CompactSensorDecisionInstance :=
  {p | p.1.HasUniformSensorCosts ∧ p ∈ compactPOMDPSensorDecisionLanguage}

lemma compactUniformPOMDPSensorDecisionLanguage_def :
    compactUniformPOMDPSensorDecisionLanguage =
      {p | p.1.HasUniformSensorCosts ∧ p ∈ compactPOMDPSensorDecisionLanguage} := by rfl

@[grind =]
lemma mem_compactUniformPOMDPSensorDecisionLanguage_iff {p : CompactSensorDecisionInstance} :
    p ∈ compactUniformPOMDPSensorDecisionLanguage ↔
      p.1.HasUniformSensorCosts ∧ p ∈ compactPOMDPSensorDecisionLanguage := Iff.rfl

/-- Uniform-cost decision language for `fMDP-AS`. -/
def compactUniformActuatorDecisionLanguage : Set CompactActuatorDecisionInstance :=
  {p | p.1.HasUniformActuatorCosts ∧ p ∈ compactActuatorDecisionLanguage}

lemma compactUniformActuatorDecisionLanguage_def :
    compactUniformActuatorDecisionLanguage =
      {p | p.1.HasUniformActuatorCosts ∧ p ∈ compactActuatorDecisionLanguage} := by rfl

@[grind =]
lemma mem_compactUniformActuatorDecisionLanguage_iff {p : CompactActuatorDecisionInstance} :
    p ∈ compactUniformActuatorDecisionLanguage ↔
      p.1.HasUniformActuatorCosts ∧ p ∈ compactActuatorDecisionLanguage := Iff.rfl

/-- Polynomial-time many-one reduction from `setCoverLanguage` to `compactSensorDecisionLanguage`
(with uniform unit sensor costs on every output). -/
def setCoverToSensorDecision (I : SetCoverDecisionInstance) : CompactSensorDecisionInstance :=
  if decide (I.2 ≤ I.1.numSets) then
    (setCoverToCompactSensorScaled 0 I,
      (2 * I.2 + I.1.numElems + reductionScaledWeight 0 I, 0))
  else if decide (I.1.IsCover Finset.univ) then
    concreteYesSensorDecision
  else
    concreteNoSensorDecision

lemma setCoverToSensorDecision_def (I : SetCoverDecisionInstance) :
    setCoverToSensorDecision I =
      if decide (I.2 ≤ I.1.numSets) then
        (setCoverToCompactSensorScaled 0 I,
          (2 * I.2 + I.1.numElems + reductionScaledWeight 0 I, 0))
      else if decide (I.1.IsCover Finset.univ) then
        concreteYesSensorDecision
      else
        concreteNoSensorDecision := by rfl

/-- Polynomial-time many-one reduction from `setCoverLanguage` to `compactActuatorDecisionLanguage`
(with uniform unit actuator costs on every output). -/
def setCoverToActuatorDecision (I : SetCoverDecisionInstance) : CompactActuatorDecisionInstance :=
  if decide (I.2 ≤ I.1.numSets) then
    (setCoverToCompactActuatorScaled 0 I,
      (2 * I.2 + I.1.numElems + reductionScaledWeight 0 I, 0))
  else if decide (I.1.IsCover Finset.univ) then
    concreteYesActuatorDecision
  else
    concreteNoActuatorDecision

lemma setCoverToActuatorDecision_def (I : SetCoverDecisionInstance) :
    setCoverToActuatorDecision I =
      if decide (I.2 ≤ I.1.numSets) then
        (setCoverToCompactActuatorScaled 0 I,
          (2 * I.2 + I.1.numElems + reductionScaledWeight 0 I, 0))
      else if decide (I.1.IsCover Finset.univ) then
        concreteYesActuatorDecision
      else
        concreteNoActuatorDecision := by rfl

private lemma poly_scaledThreshold0 :
    ComputableInPolyTime encodeSetCoverDecision unaryUnit
      (fun I ↦ 2 * I.2 + I.1.numElems + reductionScaledWeight 0 I) := by
  have hk := computableInPolyTime_snd encodeSetCover unaryUnit
  have hn := (computableInPolyTime_fst encodeSetCover unaryUnit).comp
    computableInPolyTime_numElems_setCover
  have hW0 : ComputableInPolyTime encodeSetCoverDecision unaryUnit (reductionScaledWeight 0) :=
    (polyMulConstU 2 ((polyAddU hk hn).comp computableInPolyTime_succ_unary)).of_eq fun I ↦ by
      change 2 * (I.2 + I.1.numElems + 1) =
        2 * (I.2 + I.1.numElems + 1) * (I.1.numSets + I.1.numElems + 1) ^ 0
      simp
  exact polyAddU (polyAddU (polyMulConstU 2 hk) hn) hW0

theorem computableInPolyTime_setCoverToSensorDecision :
    ComputableInPolyTime encodeSetCoverDecision encodeCompactSensorDecision
      setCoverToSensorDecision := by
  have hH := computableInPolyTime_fst encodeSetCover unaryUnit
  have hk := computableInPolyTime_snd encodeSetCover unaryUnit
  have hm := hH.comp computableInPolyTime_numSets_setCover
  have hcond1 := (hk.prodMk hm).comp computableInPolyTime_le_unary
  have hcond2 := hH.comp poly_isCover_univ
  have hmain := computableInPolyTime_mk_compactSensorDecision
    (computableInPolyTime_setCoverToCompactSensorScaled 0) poly_scaledThreshold0
    (computableInPolyTime_const encodeSetCoverDecision unaryUnit 0)
  exact ComputableInPolyTime.ite hcond1 hmain
    (ComputableInPolyTime.ite hcond2
      (computableInPolyTime_const _ encodeCompactSensorDecision concreteYesSensorDecision)
      (computableInPolyTime_const _ encodeCompactSensorDecision concreteNoSensorDecision))

theorem computableInPolyTime_setCoverToActuatorDecision :
    ComputableInPolyTime encodeSetCoverDecision encodeCompactActuatorDecision
      setCoverToActuatorDecision := by
  have hH := computableInPolyTime_fst encodeSetCover unaryUnit
  have hk := computableInPolyTime_snd encodeSetCover unaryUnit
  have hm := hH.comp computableInPolyTime_numSets_setCover
  have hcond1 := (hk.prodMk hm).comp computableInPolyTime_le_unary
  have hcond2 := hH.comp poly_isCover_univ
  have hmain := computableInPolyTime_mk_compactActuatorDecision
    (computableInPolyTime_setCoverToCompactActuatorScaled 0) poly_scaledThreshold0
    (computableInPolyTime_const encodeSetCoverDecision unaryUnit 0)
  exact ComputableInPolyTime.ite hcond1 hmain
    (ComputableInPolyTime.ite hcond2
      (computableInPolyTime_const _ encodeCompactActuatorDecision concreteYesActuatorDecision)
      (computableInPolyTime_const _ encodeCompactActuatorDecision concreteNoActuatorDecision))

private lemma setCoverToSensorDecision_hasUniformCosts (I : SetCoverDecisionInstance) :
    (setCoverToSensorDecision I).1.HasUniformSensorCosts := by
  rw [setCoverToSensorDecision_def]
  split_ifs
  · exact setCoverToCompactSensorScaled_hasUniformSensorCosts 0 I
  · exact setCoverToCompactSensorScaled_hasUniformSensorCosts 0 (twoElemDisjointSetCover, 2)
  · exact setCoverToCompactSensorScaled_hasUniformSensorCosts 0 (twoElemDisjointSetCover, 1)

private lemma setCoverToActuatorDecision_hasUniformCosts (I : SetCoverDecisionInstance) :
    (setCoverToActuatorDecision I).1.HasUniformActuatorCosts := by
  rw [setCoverToActuatorDecision_def]
  split_ifs
  · exact setCoverToCompactActuatorScaled_hasUniformActuatorCosts 0 I
  · exact setCoverToCompactActuatorScaled_hasUniformActuatorCosts 0 (twoElemDisjointSetCover, 2)
  · exact setCoverToCompactActuatorScaled_hasUniformActuatorCosts 0 (twoElemDisjointSetCover, 1)

private lemma mem_setCoverLanguage_iff_isCover_univ_of_gt {I : SetCoverDecisionInstance}
    (hgt : ¬ I.2 ≤ I.1.numSets) :
    I ∈ setCoverLanguage ↔ I.1.IsCover Finset.univ := by
  rw [mem_setCoverLanguage_iff]
  constructor
  · rintro ⟨C, hC, _⟩
    exact hC.mono (Finset.subset_univ C)
  · intro hCov
    refine ⟨Finset.univ, hCov, ?_⟩
    rw [Finset.card_fin]
    omega

theorem setCoverToSensorDecision_mem_iff (I : SetCoverDecisionInstance) :
    I ∈ setCoverLanguage ↔ setCoverToSensorDecision I ∈ compactSensorDecisionLanguage := by
  rw [setCoverToSensorDecision_def]
  by_cases hk : I.2 ≤ I.1.numSets
  · simp only [hk, decide_true, ↓reduceIte]
    exact sensorDecision_mem_of_scaled 0 I hk
  · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [mem_setCoverLanguage_iff_isCover_univ_of_gt hk]
    by_cases hCov : I.1.IsCover Finset.univ
    · simp only [hCov, decide_true, ↓reduceIte, true_iff]
      exact concreteYesSensorDecision_mem
    · simp only [hCov, decide_false, Bool.false_eq_true, ↓reduceIte, false_iff]
      exact concreteNoSensorDecision_not_mem

theorem setCoverToActuatorDecision_mem_iff (I : SetCoverDecisionInstance) :
    I ∈ setCoverLanguage ↔ setCoverToActuatorDecision I ∈ compactActuatorDecisionLanguage := by
  rw [setCoverToActuatorDecision_def]
  by_cases hk : I.2 ≤ I.1.numSets
  · simp only [hk, decide_true, ↓reduceIte]
    exact actuatorDecision_mem_of_scaled 0 I hk
  · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [mem_setCoverLanguage_iff_isCover_univ_of_gt hk]
    by_cases hCov : I.1.IsCover Finset.univ
    · simp only [hCov, decide_true, ↓reduceIte, true_iff]
      exact concreteYesActuatorDecision_mem
    · simp only [hCov, decide_false, Bool.false_eq_true, ↓reduceIte, false_iff]
      exact concreteNoActuatorDecision_not_mem

/-- `fMDP-SS` decision problem (`Problem 1`, `Section 2`, `main.tex:208–211`) is NP-hard via
polynomial-time many-one reduction from `SetCover` (`Section 3.1`, `main.tex:244–246`). -/
theorem fmdp_ss_decision_isNPHard :
    IsNPHard encodeCompactSensorDecision compactSensorDecisionLanguage :=
  isNPHard_of_setCover_reducible <| polyTimeManyOneReducible_iff.mpr
    ⟨setCoverToSensorDecision, computableInPolyTime_setCoverToSensorDecision,
      setCoverToSensorDecision_mem_iff⟩

/-- Uniform-cost `fMDP-SS` decision problem is NP-hard. -/
theorem fmdp_ss_uniform_decision_isNPHard :
    IsNPHard encodeCompactSensorDecision compactUniformSensorDecisionLanguage :=
  isNPHard_of_setCover_reducible <| polyTimeManyOneReducible_iff.mpr
    ⟨setCoverToSensorDecision, computableInPolyTime_setCoverToSensorDecision, fun I ↦ by
      rw [mem_compactUniformSensorDecisionLanguage_iff,
        and_iff_right (setCoverToSensorDecision_hasUniformCosts I)]
      exact setCoverToSensorDecision_mem_iff I⟩

/-- `POMDP-SS` decision problem (`Corollary 1`, `Section 3.1`, `main.tex:386–388`) is NP-hard. -/
theorem pomdp_ss_decision_isNPHard :
    IsNPHard encodeCompactSensorDecision compactPOMDPSensorDecisionLanguage := by
  rw [compactPOMDPSensorDecisionLanguage_eq]
  exact fmdp_ss_decision_isNPHard

/-- Uniform-cost `POMDP-SS` decision problem is NP-hard. -/
theorem pomdp_ss_uniform_decision_isNPHard :
    IsNPHard encodeCompactSensorDecision compactUniformPOMDPSensorDecisionLanguage := by
  have heq : compactUniformPOMDPSensorDecisionLanguage = compactUniformSensorDecisionLanguage := by
    ext p
    rw [mem_compactUniformPOMDPSensorDecisionLanguage_iff,
      mem_compactUniformSensorDecisionLanguage_iff, compactPOMDPSensorDecisionLanguage_eq]
  rw [heq]
  exact fmdp_ss_uniform_decision_isNPHard

/-- `fMDP-AS` decision problem (`Problem 2`, `Section 2`, `main.tex:224–227`) is NP-hard via
polynomial-time many-one reduction from `SetCover` (`Section 3.1`, `main.tex:244–246`). -/
theorem fmdp_as_decision_isNPHard :
    IsNPHard encodeCompactActuatorDecision compactActuatorDecisionLanguage :=
  isNPHard_of_setCover_reducible <| polyTimeManyOneReducible_iff.mpr
    ⟨setCoverToActuatorDecision, computableInPolyTime_setCoverToActuatorDecision,
      setCoverToActuatorDecision_mem_iff⟩

/-- Uniform-cost `fMDP-AS` decision problem is NP-hard. -/
theorem fmdp_as_uniform_decision_isNPHard :
    IsNPHard encodeCompactActuatorDecision compactUniformActuatorDecisionLanguage :=
  isNPHard_of_setCover_reducible <| polyTimeManyOneReducible_iff.mpr
    ⟨setCoverToActuatorDecision, computableInPolyTime_setCoverToActuatorDecision, fun I ↦ by
      rw [mem_compactUniformActuatorDecisionLanguage_iff,
        and_iff_right (setCoverToActuatorDecision_hasUniformCosts I)]
      exact setCoverToActuatorDecision_mem_iff I⟩

/-! ### Section 3: Polynomial-Time Set-Cover Verifier (`checkSetCoverBits`) -/

/-- Polynomial-time verifier checking whether a Boolean indicator list `bits` (or a trivial edge
case) certifies membership of `I : SetCoverDecisionInstance` in `setCoverLanguage`. -/
def checkSetCoverBits (I : SetCoverDecisionInstance) (bits : List Bool) : Bool :=
  decide (I.1.numElems = 0) ||
    (decide (I.1.numSets < I.2) && decide (I.1.IsCover Finset.univ)) ||
    (decide (I.2 ≤ I.1.numSets) &&
      let C := decodeBoolSubset I.1.numSets bits
      decide (C.card ≤ I.2 ∧ I.1.IsCover C))

lemma checkSetCoverBits_def (I : SetCoverDecisionInstance) (bits : List Bool) :
    checkSetCoverBits I bits =
      (decide (I.1.numElems = 0) ||
        (decide (I.1.numSets < I.2) && decide (I.1.IsCover Finset.univ)) ||
        (decide (I.2 ≤ I.1.numSets) &&
          let C := decodeBoolSubset I.1.numSets bits
          decide (C.card ≤ I.2 ∧ I.1.IsCover C))) := by rfl

private lemma card_decodeBoolSubset_eq_length_filter (m : ℕ) (bits : List Bool) :
    (decodeBoolSubset m bits).card =
      ((List.range m).filter (fun j ↦ bits.getD j false)).length := by
  have hnodup : ((List.range m).filter (fun j ↦ bits.getD j false)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun (j : Fin m) _ ↦ j.1) ?_ ?_ ?_
  · intro j hj
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨j.2, mem_decodeBoolSubset_iff.mp hj⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro n hn
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hn
    exact ⟨⟨n, hn.1⟩, mem_decodeBoolSubset_iff.mpr hn.2, rfl⟩

/-- `checkSetCoverBits` is computable in polynomial time. -/
theorem computableInPolyTime_setCoverVerifier :
    ComputableInPolyTime (encodeProdList encodeSetCoverDecision (id : List Bool → List Bool))
      encodeBool (fun p ↦ checkSetCoverBits p.1 p.2) := by
  let enc := encodeProdList encodeSetCoverDecision (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hI := computableInPolyTime_fst encodeSetCoverDecision (id : List Bool → List Bool)
  have hBits := computableInPolyTime_snd encodeSetCoverDecision (id : List Bool → List Bool)
  have hH := hI.comp (computableInPolyTime_fst encodeSetCover unaryUnit)
  have hk := hI.comp (computableInPolyTime_snd encodeSetCover unaryUnit)
  have hm := hH.comp computableInPolyTime_numSets_setCover
  have hn := hH.comp computableInPolyTime_numElems_setCover
  have h0 := (hn.prodMk (computableInPolyTime_const enc unaryUnit 0)).comp
    computableInPolyTime_eq_unary
  have hlt := (hm.prodMk hk).comp computableInPolyTime_lt_unary
  have hle := (hk.prodMk hm).comp computableInPolyTime_le_unary
  have hUniv := hH.comp poly_isCover_univ
  have hBitAt1 : ComputableInPolyTime enc1 encodeBool
      (fun q : (SetCoverDecisionInstance × List Bool) × ℕ ↦ q.1.2.getD q.2 false) :=
    (((computableInPolyTime_fst enc unaryUnit).comp hBits).prodMk
      (computableInPolyTime_snd enc unaryUnit)).comp computableInPolyTime_list_getD
  have hCard : ComputableInPolyTime enc unaryUnit
      (fun p ↦ (decodeBoolSubset p.1.1.numSets p.2).card) :=
    (hm.count_lt hBitAt1).of_eq fun p ↦
      (card_decodeBoolSubset_eq_length_filter p.1.1.numSets p.2).symm
  have hCardLe : ComputableInPolyTime enc encodeBool
      (fun p ↦ decide ((decodeBoolSubset p.1.1.numSets p.2).card ≤ p.1.2)) :=
    (hCard.prodMk hk).comp computableInPolyTime_le_unary
  have hP2 := (computableInPolyTime_fst enc1 unaryUnit).comp
    (computableInPolyTime_fst enc unaryUnit)
  have hH2 := hP2.comp hH
  have hBits2 := hP2.comp hBits
  have hv2 := (computableInPolyTime_fst enc1 unaryUnit).comp
    (computableInPolyTime_snd enc unaryUnit)
  have hj2 := computableInPolyTime_snd enc1 unaryUnit
  have hBit2 : ComputableInPolyTime enc2 encodeBool
      (fun q : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦ q.1.1.2.getD q.2 false) :=
    (hBits2.prodMk hj2).comp computableInPolyTime_list_getD
  have hMem2 : ComputableInPolyTime enc2 encodeBool
      (fun q : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦
        (setCoverBits q.1.1.1.1).getD (q.2 * q.1.1.1.1.numElems + q.1.2) false) :=
    ((hH2.comp computableInPolyTime_bits_setCover).prodMk
      (polyAddU ((hj2.prodMk (hH2.comp computableInPolyTime_numElems_setCover)).comp
        computableInPolyTime_mul_unary) hv2)).comp computableInPolyTime_list_getD
  have hCovElem := ((computableInPolyTime_fst enc unaryUnit).comp hm).exists_lt (hBit2.and hMem2)
  have hIsCov : ComputableInPolyTime enc encodeBool
      (fun p ↦ decide (p.1.1.IsCover (decodeBoolSubset p.1.1.numSets p.2))) := by
    refine (hn.forall_lt hCovElem).of_eq fun p ↦ ?_
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, SetCoverInstance.isCover_iff, mem_decodeBoolSubset_iff]
    constructor
    · intro hall v
      obtain ⟨j, hj, hbit, hmem⟩ := hall v.1 v.2
      rw [setCoverBits_getD_entry p.1.1 ⟨j, hj⟩ v] at hmem
      exact ⟨⟨j, hj⟩, hbit, of_decide_eq_true hmem⟩
    · intro hall v hv
      obtain ⟨j, hbit, hjv⟩ := hall ⟨v, hv⟩
      refine ⟨j.1, j.2, hbit, ?_⟩
      rw [setCoverBits_getD_entry p.1.1 j ⟨v, hv⟩]
      exact decide_eq_true hjv
  refine ((h0.or (hlt.and hUniv)).or (hle.and (hCardLe.and hIsCov))).of_eq fun p ↦ ?_
  rw [checkSetCoverBits_def]
  simp only [Function.comp_apply, Bool.decide_and]

/-- Soundness of `checkSetCoverBits`: returning `true` guarantees `I ∈ setCoverLanguage`. -/
theorem mem_setCoverLanguage_of_checkSetCoverBits {I : SetCoverDecisionInstance}
    {bits : List Bool} (h : checkSetCoverBits I bits = true) :
    I ∈ setCoverLanguage := by
  rw [checkSetCoverBits_def] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h0 | ⟨hlt, hUniv⟩) | ⟨_, hcard, hCov⟩
  · rw [mem_setCoverLanguage_iff]
    refine ⟨∅, fun v ↦ False.elim (by have := v.2; omega), by simp⟩
  · rw [mem_setCoverLanguage_iff]
    exact ⟨Finset.univ, hUniv, by rw [Finset.card_fin]; omega⟩
  · exact mem_setCoverLanguage_iff.mpr ⟨decodeBoolSubset I.1.numSets bits, hCov, hcard⟩

/-- Completeness of `checkSetCoverBits`: on a YES instance, `checkSetCoverBits I bits = true`
whenever `bits` encodes a valid cover of size at most `I.2` on normal instances (`I.2 ≤ numSets`).
-/
theorem checkSetCoverBits_eq_true_of_mem {I : SetCoverDecisionInstance} {bits : List Bool}
    (hYes : I ∈ setCoverLanguage)
    (hnorm : I.2 ≤ I.1.numSets →
      (decodeBoolSubset I.1.numSets bits).card ≤ I.2 ∧
        I.1.IsCover (decodeBoolSubset I.1.numSets bits)) :
    checkSetCoverBits I bits = true := by
  rw [checkSetCoverBits_def]
  by_cases h0 : I.1.numElems = 0
  · simp only [h0, decide_true, Bool.true_or]
  · by_cases hk : I.2 ≤ I.1.numSets
    · obtain ⟨hcard, hCov⟩ := hnorm hk
      simp only [hk, hcard, hCov, and_self, decide_true, Bool.and_true, Bool.or_true]
    · have hlt : I.1.numSets < I.2 := by omega
      have hUniv : I.1.IsCover Finset.univ :=
        (mem_setCoverLanguage_iff_isCover_univ_of_gt hk).mp hYes
      simp only [hlt, hUniv, decide_true, Bool.and_true, Bool.or_true, Bool.true_or]

/-! ### Section 4: Main Inapproximability Theorems (`Theorem 1`, `Corollary 1`, `Theorem 2`) -/

private lemma scaled_rpow_gap (c : ℝ) (I : SetCoverDecisionInstance) :
    let d : ℕ := Nat.ceil (c - 1)
    let N : ℕ := I.1.numSets + I.1.numElems + 1
    2 * (I.2 : ℝ) + ((I.1.numElems - 1 : ℕ) : ℝ) <
      (N : ℝ) ^ (1 - c) *
        (2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (reductionScaledWeight d I : ℝ)) := by
  intro d N
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hexp : -(d : ℝ) ≤ 1 - c := by
    have hceil : c - 1 ≤ (d : ℝ) := Nat.le_ceil (c - 1)
    linarith
  have hrpow_le : (N : ℝ) ^ (-(d : ℝ)) ≤ (N : ℝ) ^ (1 - c) :=
    Real.rpow_le_rpow_of_exponent_le hN1 hexp
  have hrpow_nonneg : 0 ≤ (N : ℝ) ^ (1 - c) := Real.rpow_nonneg hNpos.le _
  have hW_eq : (reductionScaledWeight d I : ℝ) =
      2 * ((I.2 : ℝ) + (I.1.numElems : ℝ) + 1) * (N : ℝ) ^ d := by
    change ((2 * (I.2 + I.1.numElems + 1) * N ^ d : ℕ) : ℝ) = _
    push_cast; ring
  have hW_nonneg : 0 ≤ (reductionScaledWeight d I : ℝ) := Nat.cast_nonneg _
  have hcancel : (N : ℝ) ^ (-(d : ℝ)) * (N : ℝ) ^ d = 1 := by
    rw [Real.rpow_neg hNpos.le, Real.rpow_natCast]
    exact inv_mul_cancel₀ (pow_ne_zero d hNpos.ne')
  have hsub : ((I.1.numElems - 1 : ℕ) : ℝ) ≤ (I.1.numElems : ℝ) := by
    exact_mod_cast Nat.sub_le I.1.numElems 1
  have hstrict : 2 * (I.2 : ℝ) + ((I.1.numElems - 1 : ℕ) : ℝ) <
      2 * ((I.2 : ℝ) + (I.1.numElems : ℝ) + 1) := by
    linarith [Nat.cast_nonneg (α := ℝ) I.1.numElems]
  have hstep1 : 2 * ((I.2 : ℝ) + (I.1.numElems : ℝ) + 1) =
      (N : ℝ) ^ (-(d : ℝ)) * (reductionScaledWeight d I : ℝ) := by
    rw [hW_eq]
    calc
      2 * ((I.2 : ℝ) + (I.1.numElems : ℝ) + 1)
        = 2 * ((I.2 : ℝ) + (I.1.numElems : ℝ) + 1) * ((N : ℝ) ^ (-(d : ℝ)) * (N : ℝ) ^ d) := by
          rw [hcancel, mul_one]
      _ = (N : ℝ) ^ (-(d : ℝ)) * (2 * ((I.2 : ℝ) + (I.1.numElems : ℝ) + 1) * (N : ℝ) ^ d) := by
          ring
  have hstep2 : (N : ℝ) ^ (-(d : ℝ)) * (reductionScaledWeight d I : ℝ) ≤
      (N : ℝ) ^ (1 - c) * (reductionScaledWeight d I : ℝ) :=
    mul_le_mul_of_nonneg_right hrpow_le hW_nonneg
  have hstep3 : (N : ℝ) ^ (1 - c) * (reductionScaledWeight d I : ℝ) ≤
      (N : ℝ) ^ (1 - c) *
        (2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (reductionScaledWeight d I : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (by linarith [Nat.cast_nonneg (α := ℝ) I.2, Nat.cast_nonneg (α := ℝ) I.1.numElems])
      hrpow_nonneg
  linarith

private lemma observedLayer1Sets_decodeBoolSubset (H : SetCoverInstance) (L₃ : ℕ)
    (bits : List Bool) :
    observedLayer1Sets H L₃ (decodeBoolSubset (reductionNumVars H L₃) bits) =
      decodeBoolSubset H.numSets bits := by
  ext j
  simp only [mem_observedLayer1Sets_iff, mem_decodeBoolSubset_iff, layer1Idx_val]

/-- Uniform-cost strengthening of `Theorem 1` (`Section 3.1`, `main.tex:242, 321–376`): unless
$P = NP$, no polynomial-time algorithm can approximate `fMDP-SS` within factor $N^{1-c}$ (for any
$c > 1$), even when guaranteed only on instances with uniform sensor costs and nonnegative
optimal value. -/
theorem theorem1_fmdp_ss_uniform_inapproximable {c : ℝ} : 1 < c → ¬ PEqNP →
    ¬ ∃ alg : CompactSensorInstance → List Bool,
      ComputableInPolyTime encodeCompactSensor id alg ∧
      ∀ I : CompactSensorInstance, I.HasUniformSensorCosts →
        0 ≤ I.toSensorSelectionProblem.optBudgetedReturn →
        I.toSensorSelectionProblem.IsFeasible (decodeBoolSubset I.numSensors (alg I)) ∧
        (I.mdp.numStateVars : ℝ) ^ (1 - c) * I.toSensorSelectionProblem.optBudgetedReturn ≤
          I.toSensorSelectionProblem.optReturn (decodeBoolSubset I.numSensors (alg I)) := by
  rintro _ hPNeNP ⟨alg, hAlgPoly, hAlgApprox⟩
  let d : ℕ := Nat.ceil (c - 1)
  let decider : SetCoverDecisionInstance → Bool :=
    fun I ↦ checkSetCoverBits I (alg (setCoverToCompactSensorScaled d I))
  have hDecPoly : ComputableInPolyTime encodeSetCoverDecision encodeBool decider :=
    ((computableInPolyTime_id encodeSetCoverDecision).prodMk
      ((computableInPolyTime_setCoverToCompactSensorScaled d).comp hAlgPoly)).comp
        computableInPolyTime_setCoverVerifier
  have hDecCorrect : ∀ I : SetCoverDecisionInstance, I ∈ setCoverLanguage ↔ decider I = true := by
    intro I
    constructor
    · intro hYes
      refine checkSetCoverBits_eq_true_of_mem hYes fun hk ↦ ?_
      let I' := setCoverToCompactSensorScaled d I
      let W₃ := reductionScaledWeight d I
      let δNat := 2 * (I.1.numSets + I.1.numElems + W₃)
      have hOptGe := setCoverToCompactSensorScaled_optBudgetedReturn_ge_of_mem d I hk hYes
      obtain ⟨hFeas, hApprox⟩ :=
        hAlgApprox I' (setCoverToCompactSensorScaled_hasUniformSensorCosts d I)
          (le_trans (by positivity) hOptGe)
      let Γ : Finset (Fin (reductionNumVars I.1 1)) :=
        decodeBoolSubset (reductionNumVars I.1 1) (alg I')
      have hΓcard : Γ.card ≤ I.2 := by
        have hiff := mkReductionCompactSensor_isFeasible_iff I.1 I.2 1 W₃ δNat true Γ
        simp only [↓reduceIte] at hiff
        exact (reductionUniformSensor_isFeasible_iff _ _ _ _ _ _ _ _ _ _).mp (hiff.mp hFeas)
      have hCcard : (decodeBoolSubset I.1.numSets (alg I')).card ≤ I.2 := by
        rw [← observedLayer1Sets_decodeBoolSubset I.1 1 (alg I')]
        exact (observedLayer1Sets_card_le I.1 1 Γ).trans hΓcard
      refine ⟨hCcard, ?_⟩
      by_contra hNotCov
      have hNotCovObs : ¬ I.1.IsCover (observedLayer1Sets I.1 1 Γ) := by
        rwa [observedLayer1Sets_decodeBoolSubset I.1 1 (alg I')]
      have hRetEq := mkReductionCompactSensor_optReturn_eq I.1 I.2 1 W₃ δNat true Γ
      have hRetLe : I'.toSensorSelectionProblem.optReturn Γ ≤
          2 * (I.2 : ℝ) + ((I.1.numElems - 1 : ℕ) : ℝ) := by
        change (mkReductionCompactSensor I.1 I.2 1 W₃ δNat true).toSensorSelectionProblem.optReturn
          Γ ≤ _
        rw [hRetEq]
        refine (reductionSensor_optReturn_le_of_not_isCover I.1 zero_lt_one (by norm_num)
          (by norm_num) 1 (Nat.cast_nonneg W₃) I.2 (scaled_slack_bound_cast d I) hΓcard
          hNotCovObs).trans_eq ?_
        ring
      have hNpos : (0 : ℝ) ≤ (I'.mdp.numStateVars : ℝ) ^ (1 - c) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hLow : (I'.mdp.numStateVars : ℝ) ^ (1 - c) *
          (2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (W₃ : ℝ)) ≤
          I'.toSensorSelectionProblem.optReturn Γ :=
        (mul_le_mul_of_nonneg_left hOptGe hNpos).trans hApprox
      have hGap := scaled_rpow_gap c I
      change 2 * (I.2 : ℝ) + ((I.1.numElems - 1 : ℕ) : ℝ) <
        (I'.mdp.numStateVars : ℝ) ^ (1 - c) *
          (2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (W₃ : ℝ)) at hGap
      linarith
    · exact mem_setCoverLanguage_of_checkSetCoverBits
  have hInP : InP encodeSetCoverDecision setCoverLanguage :=
    inP_iff.mpr ⟨decider, hDecCorrect, hDecPoly⟩
  exact hPNeNP (pEqNP_of_setCover_reducible_inP
    (PolyTimeManyOneReducible.refl encodeSetCoverDecision setCoverLanguage) hInP)

/-- `Theorem 1` (`Section 3.1`, `main.tex:321–376`): unless $P = NP$, there is no polynomial-time
algorithm approximating `fMDP-SS` within factor $N^{1-c}$ for any real $c > 1$, where $N$ is the
number of state variables. -/
theorem theorem1_fmdp_ss_inapproximable {c : ℝ} : 1 < c → ¬ PEqNP →
    ¬ ∃ alg : CompactSensorInstance → List Bool,
      IsPolyTimeMaxApproxAlg encodeCompactSensor id CompactSensorInstance.numSensors
        (fun I bits ↦ decodeBoolSubset I.numSensors bits)
        (fun I Γ ↦ I.toSensorSelectionProblem.IsFeasible Γ)
        (fun I Γ ↦ I.toSensorSelectionProblem.optReturn Γ)
        (fun I ↦ I.toSensorSelectionProblem.optBudgetedReturn)
        (fun I ↦ (I.mdp.numStateVars : ℝ) ^ (1 - c)) alg := by
  rintro hc hPNeNP ⟨alg, hAlgPoly, hAlgApprox⟩
  exact theorem1_fmdp_ss_uniform_inapproximable hc hPNeNP
    ⟨alg, hAlgPoly, fun I _ ↦ hAlgApprox I⟩

/-- Uniform-cost strengthening of `Corollary 1` (`Section 3.1`, `main.tex:386–388`): unless
$P = NP$, no polynomial-time algorithm can approximate `POMDP-SS` within factor $N^{1-c}$ for any
$c > 1$, even when restricted to uniform sensor costs and nonnegative optimal value. -/
theorem corollary1_pomdp_ss_uniform_inapproximable {c : ℝ} : 1 < c → ¬ PEqNP →
    ¬ ∃ alg : CompactSensorInstance → List Bool,
      ComputableInPolyTime encodeCompactSensor id alg ∧
      ∀ I : CompactSensorInstance, I.HasUniformSensorCosts →
        0 ≤ I.toPOMDPSensorProblem.optBudgetedReturn →
        I.toPOMDPSensorProblem.IsFeasible (decodeBoolSubset I.numSensors (alg I)) ∧
        (I.mdp.numStateVars : ℝ) ^ (1 - c) * I.toPOMDPSensorProblem.optBudgetedReturn ≤
          I.toPOMDPSensorProblem.optReturn (decodeBoolSubset I.numSensors (alg I)) := by
  rintro hc hPNeNP ⟨alg, hAlgPoly, hAlgApprox⟩
  exact theorem1_fmdp_ss_uniform_inapproximable hc hPNeNP
    ⟨alg, hAlgPoly, fun I hUnif hOpt ↦ hAlgApprox I hUnif (by
      rw [CompactSensorInstance.toPOMDPSensorProblem_def,
        SensorSelectionProblem.optBudgetedReturn_toPOMDPSensorProblem]
      exact hOpt)⟩

/-- `Corollary 1` (`Section 3.1`, `main.tex:386–388`): unless $P = NP$, there is no polynomial-time
algorithm approximating `POMDP-SS` within factor $N^{1-c}$ for any real $c > 1$. -/
theorem corollary1_pomdp_ss_inapproximable {c : ℝ} : 1 < c → ¬ PEqNP →
    ¬ ∃ alg : CompactSensorInstance → List Bool,
      IsPolyTimeMaxApproxAlg encodeCompactSensor id CompactSensorInstance.numSensors
        (fun I bits ↦ decodeBoolSubset I.numSensors bits)
        (fun I Γ ↦ I.toPOMDPSensorProblem.IsFeasible Γ)
        (fun I Γ ↦ I.toPOMDPSensorProblem.optReturn Γ)
        (fun I ↦ I.toPOMDPSensorProblem.optBudgetedReturn)
        (fun I ↦ (I.mdp.numStateVars : ℝ) ^ (1 - c)) alg := by
  rintro hc hPNeNP ⟨alg, hAlgPoly, hAlgApprox⟩
  exact corollary1_pomdp_ss_uniform_inapproximable hc hPNeNP
    ⟨alg, hAlgPoly, fun I _ ↦ hAlgApprox I⟩

/-- Uniform-cost strengthening of `Theorem 2` (`Section 3.1` and `Appendix B.2`,
`main.tex:393–394, 603–609`): unless $P = NP$, no polynomial-time algorithm can approximate
`fMDP-AS` within factor $N^{1-c}$ (for any $c > 1$), even when guaranteed only on instances with
uniform actuator costs and nonnegative optimal value. -/
theorem theorem2_fmdp_as_uniform_inapproximable {c : ℝ} : 1 < c → ¬ PEqNP →
    ¬ ∃ alg : CompactActuatorInstance → List Bool,
      ComputableInPolyTime encodeCompactActuator id alg ∧
      ∀ I : CompactActuatorInstance, I.HasUniformActuatorCosts →
        0 ≤ I.toActuatorSelectionProblem.optBudgetedReturn →
        I.toActuatorSelectionProblem.IsFeasible
          (decodeBoolSubset I.mdp.numActionVars (alg I)) ∧
        (I.mdp.numStateVars : ℝ) ^ (1 - c) * I.toActuatorSelectionProblem.optBudgetedReturn ≤
          I.toActuatorSelectionProblem.optReturn
            (decodeBoolSubset I.mdp.numActionVars (alg I)) := by
  rintro _ hPNeNP ⟨alg, hAlgPoly, hAlgApprox⟩
  let d : ℕ := Nat.ceil (c - 1)
  let decider : SetCoverDecisionInstance → Bool :=
    fun I ↦ checkSetCoverBits I (alg (setCoverToCompactActuatorScaled d I))
  have hDecPoly : ComputableInPolyTime encodeSetCoverDecision encodeBool decider :=
    ((computableInPolyTime_id encodeSetCoverDecision).prodMk
      ((computableInPolyTime_setCoverToCompactActuatorScaled d).comp hAlgPoly)).comp
        computableInPolyTime_setCoverVerifier
  have hDecCorrect : ∀ I : SetCoverDecisionInstance, I ∈ setCoverLanguage ↔ decider I = true := by
    intro I
    constructor
    · intro hYes
      refine checkSetCoverBits_eq_true_of_mem hYes fun hk ↦ ?_
      let I' := setCoverToCompactActuatorScaled d I
      let W₃ := reductionScaledWeight d I
      let δNat := 2 * (I.1.numSets + I.1.numElems + W₃)
      have hOptGe := setCoverToCompactActuatorScaled_optBudgetedReturn_ge_of_mem d I hk hYes
      obtain ⟨hFeas, hApprox⟩ :=
        hAlgApprox I' (setCoverToCompactActuatorScaled_hasUniformActuatorCosts d I)
          (le_trans (by positivity) hOptGe)
      let ϒ : Finset (Fin (reductionNumVars I.1 1)) :=
        decodeBoolSubset (reductionNumVars I.1 1) (alg I')
      have hϒcard : ϒ.card ≤ I.2 := by
        have hiff := mkReductionCompactActuator_isFeasible_iff I.1 I.2 1 W₃ δNat true ϒ
        simp only [↓reduceIte] at hiff
        exact (reductionUniformActuator_isFeasible_iff _ _ _ _ _ _ _ _ _ _).mp (hiff.mp hFeas)
      have hCcard : (decodeBoolSubset I.1.numSets (alg I')).card ≤ I.2 := by
        rw [← observedLayer1Sets_decodeBoolSubset I.1 1 (alg I')]
        exact (observedLayer1Sets_card_le I.1 1 ϒ).trans hϒcard
      refine ⟨hCcard, ?_⟩
      by_contra hNotCov
      have hNotCovObs : ¬ I.1.IsCover (observedLayer1Sets I.1 1 ϒ) := by
        rwa [observedLayer1Sets_decodeBoolSubset I.1 1 (alg I')]
      have hRetEq := mkReductionCompactActuator_optReturn_eq I.1 I.2 1 W₃ δNat true ϒ
      have hRetLe : I'.toActuatorSelectionProblem.optReturn ϒ ≤
          2 * (I.2 : ℝ) + ((I.1.numElems - 1 : ℕ) : ℝ) := by
        change (mkReductionCompactActuator I.1 I.2 1 W₃ δNat
          true).toActuatorSelectionProblem.optReturn ϒ ≤ _
        rw [hRetEq]
        refine (reductionActuator_optReturn_le_of_not_isCover I.1 zero_lt_one (Nat.cast_nonneg δNat)
          (by norm_num) (by norm_num) 1 (Nat.cast_nonneg W₃) I.2 hϒcard hNotCovObs).trans_eq ?_
        ring
      have hNpos : (0 : ℝ) ≤ (I'.mdp.numStateVars : ℝ) ^ (1 - c) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hLow : (I'.mdp.numStateVars : ℝ) ^ (1 - c) *
          (2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (W₃ : ℝ)) ≤
          I'.toActuatorSelectionProblem.optReturn ϒ :=
        (mul_le_mul_of_nonneg_left hOptGe hNpos).trans hApprox
      have hGap := scaled_rpow_gap c I
      change 2 * (I.2 : ℝ) + ((I.1.numElems - 1 : ℕ) : ℝ) <
        (I'.mdp.numStateVars : ℝ) ^ (1 - c) *
          (2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (W₃ : ℝ)) at hGap
      linarith
    · exact mem_setCoverLanguage_of_checkSetCoverBits
  have hInP : InP encodeSetCoverDecision setCoverLanguage :=
    inP_iff.mpr ⟨decider, hDecCorrect, hDecPoly⟩
  exact hPNeNP (pEqNP_of_setCover_reducible_inP
    (PolyTimeManyOneReducible.refl encodeSetCoverDecision setCoverLanguage) hInP)

/-- `Theorem 2` (`Section 3.1` and `Appendix B.2`, `main.tex:393–394, 603–609`): unless $P = NP$,
there is no polynomial-time algorithm approximating `fMDP-AS` within factor $N^{1-c}$ for any real
$c > 1$, where $N$ is the number of state variables. -/
theorem theorem2_fmdp_as_inapproximable {c : ℝ} : 1 < c → ¬ PEqNP →
    ¬ ∃ alg : CompactActuatorInstance → List Bool,
      IsPolyTimeMaxApproxAlg encodeCompactActuator id (fun I ↦ I.mdp.numActionVars)
        (fun I bits ↦ decodeBoolSubset I.mdp.numActionVars bits)
        (fun I ϒ ↦ I.toActuatorSelectionProblem.IsFeasible ϒ)
        (fun I ϒ ↦ I.toActuatorSelectionProblem.optReturn ϒ)
        (fun I ↦ I.toActuatorSelectionProblem.optBudgetedReturn)
        (fun I ↦ (I.mdp.numStateVars : ℝ) ^ (1 - c)) alg := by
  rintro hc hPNeNP ⟨alg, hAlgPoly, hAlgApprox⟩
  exact theorem2_fmdp_as_uniform_inapproximable hc hPNeNP
    ⟨alg, hAlgPoly, fun I _ ↦ hAlgApprox I⟩

/-! ### Section 5: Exact 3-Layer Ratio (`Equation (4)` / `eq:badratio`) and Counterexample -/

/-- Exact YES/NO return ratio $r_{\mathrm{approx}} = (k + \gamma (n - 1)) / (k + \gamma n +
\gamma n^c)$ of the literal 3-layer construction (`Equation (4)` / `eq:badratio`,
`main.tex:372–374`). -/
noncomputable def literalApproxRatio (k n : ℕ) (γ c : ℝ) : ℝ :=
  ((k : ℝ) + γ * ((n : ℝ) - 1)) / ((k : ℝ) + γ * (n : ℝ) + γ * (n : ℝ) ^ c)

lemma literalApproxRatio_def (k n : ℕ) (γ c : ℝ) :
    literalApproxRatio k n γ c =
      ((k : ℝ) + γ * ((n : ℝ) - 1)) / ((k : ℝ) + γ * (n : ℝ) + γ * (n : ℝ) ^ c) := by rfl

/-- Exact equality between the quotient $V^{*(2)} / V^{*(1)}$ of the 3-layer NO upper bound and YES
lower bound (`L₃ = n^d`) and `literalApproxRatio k n γ d`. -/
theorem threeLayer_returnRatio_eq_literalApproxRatio (k n d : ℕ) (hn : 1 ≤ n)
    {R γ : ℝ} (hR : 0 < R) (hγ₁ : γ < 1) :
    (((k : ℝ) * R + γ * ((n - 1 : ℕ) : ℝ) * R) / (1 - γ)) /
      (((k : ℝ) * R + γ * ((n : ℝ) * R + ((n ^ d : ℕ) : ℝ) * R)) / (1 - γ)) =
      literalApproxRatio k n γ (d : ℝ) := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hRne : R ≠ 0 := hR.ne'
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [literalApproxRatio_def, hsub, Real.rpow_natCast]
  push_cast
  have hnum : ((k : ℝ) * R + γ * ((n : ℝ) - 1) * R) / (1 - γ) =
      ((k : ℝ) + γ * ((n : ℝ) - 1)) * (R / (1 - γ)) := by ring
  have hden : ((k : ℝ) * R + γ * ((n : ℝ) * R + (n : ℝ) ^ d * R)) / (1 - γ) =
      ((k : ℝ) + γ * (n : ℝ) + γ * (n : ℝ) ^ d) * (R / (1 - γ)) := by ring
  rw [hnum, hden, mul_div_mul_right _ _ (div_ne_zero hRne h1γ)]

/-- Concrete counterexample to the literal `Equation (4)` (`eq:badratio`, `main.tex:372–374`)
claim with $N = m + n + n^c$ Layer-3 copies:
1. At $m = 2, n = 2, k = 2, \gamma = 1/2, c = 2$, $r_{\mathrm{approx}} = 1/2 = n^{1-c}$ (not
   strictly below $n^{1-c}$), and in terms of total state variables $N = m + n + n^c = 8$,
   $N^{1-c} = 1/8 < 1/2 = r_{\mathrm{approx}}$;
2. At $k = 3, n = 2, \gamma = 1/2, c = 2$, $r_{\mathrm{approx}} = 7/12 > 1/2 = n^{1-c}$. -/
theorem eq_badratio_counterexample :
    literalApproxRatio 2 2 (1 / 2) 2 = (2 : ℝ) ^ (1 - (2 : ℝ)) ∧
      ((2 + 2 + 2 ^ 2 : ℕ) : ℝ) ^ (1 - (2 : ℝ)) < literalApproxRatio 2 2 (1 / 2) 2 ∧
      (2 : ℝ) ^ (1 - (2 : ℝ)) < literalApproxRatio 3 2 (1 / 2) 2 := by
  have h2pow : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h2neg : (2 : ℝ) ^ (1 - (2 : ℝ)) = 1 / 2 := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have h8neg : ((2 + 2 + 2 ^ 2 : ℕ) : ℝ) ^ (1 - (2 : ℝ)) = 1 / 8 := by
    rw [show (2 + 2 + 2 ^ 2 : ℕ) = 8 by decide, show (1 : ℝ) - 2 = -1 by norm_num,
      Real.rpow_neg_one]
    norm_num
  have hr2 : literalApproxRatio 2 2 (1 / 2) 2 = 1 / 2 := by
    rw [literalApproxRatio_def]; push_cast; rw [h2pow]; norm_num
  have hr3 : literalApproxRatio 3 2 (1 / 2) 2 = 7 / 12 := by
    rw [literalApproxRatio_def]; push_cast; rw [h2pow]; norm_num
  rw [hr2, hr3, h2neg, h8neg]
  norm_num

/-- Contrast theorem: for the scaled-weight reduction with $N = m + n + 1$ state variables and
$W_3 = 2(k + n + 1)N^{\lceil c - 1 \rceil}$, the NO/YES return ratio is strictly smaller than
$N^{1 - c}$ for every $c > 1$ and every `SetCoverDecisionInstance`. -/
theorem scaledReduction_ratio_lt_numStateVars_rpow {c : ℝ} : 1 < c →
    ∀ I : SetCoverDecisionInstance,
      let d : ℕ := Nat.ceil (c - 1)
      let I' := setCoverToCompactSensorScaled d I
      (2 * (I.2 : ℝ) + ((I.1.numElems - 1 : ℕ) : ℝ)) /
        (2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (reductionScaledWeight d I : ℝ)) <
        (I'.mdp.numStateVars : ℝ) ^ (1 - c) := by
  intro _ I d I'
  have hden : 0 < 2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (reductionScaledWeight d I : ℝ) := by
    have hW : (2 : ℝ) ≤ (reductionScaledWeight d I : ℝ) := by
      exact_mod_cast reductionScaledWeight_pos d I
    linarith [Nat.cast_nonneg (α := ℝ) I.2, Nat.cast_nonneg (α := ℝ) I.1.numElems]
  rw [div_lt_iff₀ hden]
  have hGap := scaled_rpow_gap c I
  change 2 * (I.2 : ℝ) + ((I.1.numElems - 1 : ℕ) : ℝ) <
    (I'.mdp.numStateVars : ℝ) ^ (1 - c) *
      (2 * (I.2 : ℝ) + (I.1.numElems : ℝ) + (reductionScaledWeight d I : ℝ)) at hGap
  linarith

/-! ### Section 6: Unconditional Non-Degenerate Witnesses and Oracle Satisfiability -/

/-- Unconditional non-degenerate intended-domain witness theorem exhibiting concrete uniform-cost
YES and NO instances of `CompactSensorInstance` and `CompactActuatorInstance` (each with `5 ≥ 4`
state variables, `5 ≥ 4` sensors/actuators, and positive budget) verifying membership and
non-membership in `compactSensorDecisionLanguage`, `compactPOMDPSensorDecisionLanguage`, and
`compactActuatorDecisionLanguage`. -/
theorem intended_domain_nonvacuity :
    ∃ (S_yes S_no : CompactSensorDecisionInstance) (A_yes A_no : CompactActuatorDecisionInstance),
      4 ≤ S_yes.1.mdp.numStateVars ∧ 4 ≤ S_yes.1.numSensors ∧
        0 < S_yes.1.toSensorSelectionProblem.budget ∧ S_yes.1.HasUniformSensorCosts ∧
        S_yes ∈ compactSensorDecisionLanguage ∧ S_yes ∈ compactPOMDPSensorDecisionLanguage ∧
      4 ≤ S_no.1.mdp.numStateVars ∧ 4 ≤ S_no.1.numSensors ∧
        0 < S_no.1.toSensorSelectionProblem.budget ∧ S_no.1.HasUniformSensorCosts ∧
        S_no ∉ compactSensorDecisionLanguage ∧ S_no ∉ compactPOMDPSensorDecisionLanguage ∧
      4 ≤ A_yes.1.mdp.numStateVars ∧ 4 ≤ A_yes.1.mdp.numActionVars ∧
        0 < A_yes.1.toActuatorSelectionProblem.budget ∧ A_yes.1.HasUniformActuatorCosts ∧
        A_yes ∈ compactActuatorDecisionLanguage ∧
      4 ≤ A_no.1.mdp.numStateVars ∧ 4 ≤ A_no.1.mdp.numActionVars ∧
        0 < A_no.1.toActuatorSelectionProblem.budget ∧ A_no.1.HasUniformActuatorCosts ∧
        A_no ∉ compactActuatorDecisionLanguage := by
  refine ⟨concreteYesSensorDecision, concreteNoSensorDecision,
    concreteYesActuatorDecision, concreteNoActuatorDecision, ?_⟩
  refine ⟨by decide, by decide,
    concreteYesSensorDecision.1.toSensorSelectionProblem.budget_pos,
    setCoverToCompactSensorScaled_hasUniformSensorCosts 0 (twoElemDisjointSetCover, 2),
    concreteYesSensorDecision_mem,
    compactPOMDPSensorDecisionLanguage_eq.symm ▸ concreteYesSensorDecision_mem,
    by decide, by decide,
    concreteNoSensorDecision.1.toSensorSelectionProblem.budget_pos,
    setCoverToCompactSensorScaled_hasUniformSensorCosts 0 (twoElemDisjointSetCover, 1),
    concreteNoSensorDecision_not_mem,
    compactPOMDPSensorDecisionLanguage_eq.symm ▸ concreteNoSensorDecision_not_mem,
    by decide, by decide,
    concreteYesActuatorDecision.1.toActuatorSelectionProblem.budget_pos,
    setCoverToCompactActuatorScaled_hasUniformActuatorCosts 0 (twoElemDisjointSetCover, 2),
    concreteYesActuatorDecision_mem,
    by decide, by decide,
    concreteNoActuatorDecision.1.toActuatorSelectionProblem.budget_pos,
    setCoverToCompactActuatorScaled_hasUniformActuatorCosts 0 (twoElemDisjointSetCover, 1),
    concreteNoActuatorDecision_not_mem⟩

private lemma decodeBoolSubset_indicator {n : ℕ} (S : Finset (Fin n)) (p : Fin n → Bool)
    (hp : ∀ i : Fin n, p i = true ↔ i ∈ S) :
    decodeBoolSubset n
      ((List.range n).map fun i ↦ if h : i < n then p ⟨i, h⟩ else false) = S := by
  ext i
  rw [mem_decodeBoolSubset_iff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp), List.getElem_map, List.getElem_range]
  simp only [Option.getD_some, i.2, ↓reduceDIte, hp i]

/-- Non-vacuity without `ComputableInPolyTime`: for every $c > 1$, dropping the polynomial-time
computability requirement permits (noncomputable) oracle functions `algS` and `algA` achieving the
exact $N^{1 - c}$ approximation guarantee on all instances with nonnegative optimal value. This
shows `theorem1_fmdp_ss_inapproximable`, `corollary1_pomdp_ss_inapproximable`, and
`theorem2_fmdp_as_inapproximable` genuinely rely on `ComputableInPolyTime` and `¬ PEqNP`. -/
theorem approxRatio_satisfiable_without_polyTime {c : ℝ} : 1 < c →
    (∃ algS : CompactSensorInstance → List Bool,
      ∀ I : CompactSensorInstance,
        0 ≤ I.toSensorSelectionProblem.optBudgetedReturn →
        I.toSensorSelectionProblem.IsFeasible (decodeBoolSubset I.numSensors (algS I)) ∧
        (I.mdp.numStateVars : ℝ) ^ (1 - c) * I.toSensorSelectionProblem.optBudgetedReturn ≤
          I.toSensorSelectionProblem.optReturn (decodeBoolSubset I.numSensors (algS I))) ∧
    (∃ algA : CompactActuatorInstance → List Bool,
      ∀ I : CompactActuatorInstance,
        0 ≤ I.toActuatorSelectionProblem.optBudgetedReturn →
        I.toActuatorSelectionProblem.IsFeasible
          (decodeBoolSubset I.mdp.numActionVars (algA I)) ∧
        (I.mdp.numStateVars : ℝ) ^ (1 - c) * I.toActuatorSelectionProblem.optBudgetedReturn ≤
          I.toActuatorSelectionProblem.optReturn
            (decodeBoolSubset I.mdp.numActionVars (algA I))) := by
  intro hc
  classical
  have hpow_le_one : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ (1 - c) ≤ 1 := fun N hN ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
  have hpow_zero : ((0 : ℕ) : ℝ) ^ (1 - c) = 0 := by
    rw [Nat.cast_zero, Real.zero_rpow (sub_ne_zero.mpr (by linarith))]
  have hratio_le : ∀ (N : ℕ) {opt : ℝ}, 0 ≤ opt → (N : ℝ) ^ (1 - c) * opt ≤ opt := by
    intro N opt hopt
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [hpow_zero, zero_mul]; exact hopt
    · calc
        (N : ℝ) ^ (1 - c) * opt ≤ 1 * opt :=
          mul_le_mul_of_nonneg_right (hpow_le_one N hN) hopt
        _ = opt := one_mul opt
  refine ⟨?_, ?_⟩
  · have hExS (I : CompactSensorInstance) : ∃ Γ : Finset (Fin I.numSensors),
        I.toSensorSelectionProblem.IsFeasible Γ ∧
        I.toSensorSelectionProblem.optReturn Γ =
          I.toSensorSelectionProblem.optBudgetedReturn :=
      I.toSensorSelectionProblem.exists_isFeasible_optReturn_eq_optBudgetedReturn
    let algS (I : CompactSensorInstance) : List Bool :=
      (List.range I.numSensors).map fun i ↦
        if h : i < I.numSensors then decide (⟨i, h⟩ ∈ (hExS I).choose) else false
    refine ⟨algS, fun I hOpt ↦ ?_⟩
    have hSpec := (hExS I).choose_spec
    have hDec : decodeBoolSubset I.numSensors (algS I) = (hExS I).choose :=
      decodeBoolSubset_indicator (hExS I).choose (fun i ↦ decide (i ∈ (hExS I).choose))
        (fun _ ↦ decide_eq_true_eq.to_iff)
    rw [hDec]
    refine ⟨hSpec.1, ?_⟩
    rw [hSpec.2]
    exact hratio_le I.mdp.numStateVars hOpt
  · have hExA (I : CompactActuatorInstance) : ∃ ϒ : Finset (Fin I.mdp.numActionVars),
        I.toActuatorSelectionProblem.IsFeasible ϒ ∧
        I.toActuatorSelectionProblem.optReturn ϒ =
          I.toActuatorSelectionProblem.optBudgetedReturn :=
      I.toActuatorSelectionProblem.exists_isFeasible_optReturn_eq_optBudgetedReturn
    let algA (I : CompactActuatorInstance) : List Bool :=
      (List.range I.mdp.numActionVars).map fun i ↦
        if h : i < I.mdp.numActionVars then decide (⟨i, h⟩ ∈ (hExA I).choose) else false
    refine ⟨algA, fun I hOpt ↦ ?_⟩
    have hSpec := (hExA I).choose_spec
    have hDec : decodeBoolSubset I.mdp.numActionVars (algA I) = (hExA I).choose :=
      decodeBoolSubset_indicator (hExA I).choose (fun i ↦ decide (i ∈ (hExA I).choose))
        (fun _ ↦ decide_eq_true_eq.to_iff)
    rw [hDec]
    refine ⟨hSpec.1, ?_⟩
    rw [hSpec.2]
    exact hratio_le I.mdp.numStateVars hOpt

end Papers.arxiv_2407_07310
