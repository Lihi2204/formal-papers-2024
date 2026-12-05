module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Halser, Elisabeth Finhold, Neele
   Leithäuser, Tobias Seidel, Karl-Heinz Küfer, "Multicriteria Adjustable Regret Robust
   Optimization for Building Energy Supply Design", arXiv:2407.17833,
   https://arxiv.org/abs/2407.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17833.EnergyPlant

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Multi-Converter Building Energy Supply Sample Instance

Constructive joint non-vacuity instantiation of `BuildingEnergyPlant` (`caseStudySamplePlant`)
with active heating and cooling loads, positive thermal storage capacities, reversible heat pump
complementarity, weighted PV/ST roof-area constraint, adsorption chiller coupling, relatively
complete recourse, and case-study polyhedral box price uncertainty set from Section 4 and
Appendix A of `arXiv:2407.17833` under standard Lean axioms.

## Main declarations

- `caseStudySamplePlant`, `caseStudySampleDesign`, `caseStudySampleControl`,
  `caseStudySample_joint_nonvacuity`.

## Source correspondence

Instantiates the building energy supply design formulation of Appendix A
and case-study box price uncertainty set of Section 4.2 (Table 2,
`paper.tex`, lines 365–383 and 552–649) on a concrete 2-converter, 2-step,
2-day configuration.
-/

@[expose] public section

namespace Papers.arxiv_2407_17833

open scoped Matrix BigOperators

section SamplePlantCheck

/-- Concrete 2-converter, 2-step (`3` time steps of `12` hours, `4` storage states), 2-day
building energy supply plant with active heating and cooling loads, positive storage capacities,
a reversible heat pump pair with COP complementarity, weighted PV/ST roof-area cap, and
adsorption chiller coupling. -/
noncomputable def caseStudySamplePlant : BuildingEnergyPlant 2 2 2 where
  f := 12; dayWeight := ![180, 185]; elecInCo2 := 4 / 10; elecOutCo2 := 3 / 10
  woodCo2 := 2 / 100; gasCo2 := 2 / 10; dhCo2 := 15 / 100; convInvCost := ![120, 140]
  convInvCo2 := ![5, 6]; heatStorageInvCost := 2; coldStorageInvCost := 3
  heatStorageInvCo2 := 1 / 10; coldStorageInvCo2 := 1 / 10
  elecIn | .inl _, _, _ => 1 | .inr _, _, _ => 0
  heatIn _ _ _ := 0; woodIn _ _ _ := 0; gasIn _ _ _ := 0; dhIn _ _ _ := 0; elecOut _ _ _ := 0
  heatOut | .inl 0, t, _ => ![0, 3, 3] t | .inr 0, _, _ => 1 | _, _, _ => 0
  coldOut | .inl 1, t, _ => ![3, 0, 0] t | .inr 1, _, _ => 1 | _, _, _ => 0
  dummyCost := 10000; dummySize := 100; heatLoad _ _ := 10; coldLoad _ _ := 6
  nRevHP := 1; revHPHeat _ := 0; revHPCold _ := 1; revHPRatio _ := 1; nRoof := 2
  roofConv := ![0, 1]; roofWeight := ![2975 / 1000, 1]; roofAreaCap := 50; nAdChiller := 1
  adChillerIdx _ := 1; adDhIdx _ := 0; adCuIdx _ := 1

theorem caseStudySamplePlant_def : caseStudySamplePlant = {
    f := 12, dayWeight := ![180, 185], elecInCo2 := 4 / 10, elecOutCo2 := 3 / 10,
    woodCo2 := 2 / 100, gasCo2 := 2 / 10, dhCo2 := 15 / 100, convInvCost := ![120, 140],
    convInvCo2 := ![5, 6], heatStorageInvCost := 2, coldStorageInvCost := 3,
    heatStorageInvCo2 := 1 / 10, coldStorageInvCo2 := 1 / 10,
    elecIn := fun | .inl _, _, _ => 1 | .inr _, _, _ => 0, heatIn := fun _ _ _ ↦ 0,
    woodIn := fun _ _ _ ↦ 0, gasIn := fun _ _ _ ↦ 0, dhIn := fun _ _ _ ↦ 0,
    elecOut := fun _ _ _ ↦ 0,
    heatOut := fun | .inl 0, t, _ => ![0, 3, 3] t | .inr 0, _, _ => 1 | _, _, _ => 0,
    coldOut := fun | .inl 1, t, _ => ![3, 0, 0] t | .inr 1, _, _ => 1 | _, _, _ => 0,
    dummyCost := 10000, dummySize := 100, heatLoad := fun _ _ ↦ 10, coldLoad := fun _ _ ↦ 6,
    nRevHP := 1, revHPHeat := fun _ ↦ 0, revHPCold := fun _ ↦ 1, revHPRatio := fun _ ↦ 1,
    nRoof := 2, roofConv := ![0, 1], roofWeight := ![2975 / 1000, 1], roofAreaCap := 50,
    nAdChiller := 1, adChillerIdx := fun _ ↦ 1, adDhIdx := fun _ ↦ 0, adCuIdx := fun _ ↦ 1 } := rfl

/-- Non-degenerate design witness for `caseStudySamplePlant`: positive heat storage (`20` kWh),
positive cold storage (`12` kWh), active converters (`10` kW each), and dummy size `100` kW. -/
noncomputable def caseStudySampleDesign : EnergyDesign 2 := ⟨20, 12, ![10, 10], ![100, 100]⟩

theorem caseStudySampleDesign_def :
    caseStudySampleDesign = ⟨20, 12, ![10, 10], ![100, 100]⟩ := rfl

/-- Non-degenerate operating control witness for `caseStudySamplePlant` and
`caseStudySampleDesign`: operates real converters and charges/discharges both heat and cold
storages without invoking dummy generators. -/
noncomputable def caseStudySampleControl : EnergyControl 2 2 2 :=
  ⟨fun i t _ ↦ if i = 0 then ![0, 5, 5] t else ![6, 0, 0] t,
   fun _ _ _ ↦ 0, fun t _ ↦ ![0, 12, 6, 0] t, fun t _ ↦ ![20, 10, 15, 20] t⟩

theorem caseStudySampleControl_def : caseStudySampleControl =
    ⟨fun i t _ ↦ if i = 0 then ![0, 5, 5] t else ![6, 0, 0] t,
     fun _ _ _ ↦ 0, fun t _ ↦ ![0, 12, 6, 0] t, fun t _ ↦ ![20, 10, 15, 20] t⟩ := rfl

/-- Joint non-vacuity theorem on `caseStudySamplePlant`: establishes COP complementarity,
strictly positive heating/cooling loads and storage capacities, `IsDesignFeasible`,
`IsControlFeasible`, `HasPlantRecourse`, and nonempty `caseStudyUncertaintySet (1 / 2)` matching
its polyhedron. -/
theorem caseStudySample_joint_nonvacuity :
    caseStudySamplePlant.HasRevHPComplementarity ∧
    (0 < caseStudySampleDesign.heatStorage ∧ 0 < caseStudySampleDesign.coldStorage) ∧
    (∀ t k, 0 < caseStudySamplePlant.heatLoad t k ∧ 0 < caseStudySamplePlant.coldLoad t k) ∧
    caseStudySamplePlant.IsDesignFeasible caseStudySampleDesign ∧
    caseStudySamplePlant.IsControlFeasible caseStudySampleDesign caseStudySampleControl ∧
    caseStudySamplePlant.HasPlantRecourse
      (caseStudySamplePlant.invCo2 caseStudySampleDesign) ∧
    (caseStudyNominalPrices ∈ caseStudyUncertaintySet (1 / 2) ∧
      caseStudyUncertaintySet (1 / 2) = {p : Fin 5 → ℝ | 0 ≤ p ∧
        boxUncertaintyMatrix 5 *ᵥ p ≥ boxUncertaintyRhs caseStudyNominalPrices (1 / 2)}) := by
  refine ⟨fun r t k ↦ by fin_cases r; fin_cases t <;> fin_cases k <;> simp [caseStudySamplePlant],
    by simp [caseStudySampleDesign], fun t k ↦ by simp [caseStudySamplePlant], ?_, ?_, ?_, ?_⟩
  · rw [isDesignFeasible_iff]
    refine ⟨by simp [caseStudySampleDesign], by simp [caseStudySampleDesign],
      fun i ↦ by fin_cases i <;> simp [caseStudySampleDesign],
      fun j ↦ by fin_cases j <;> simp [caseStudySampleDesign],
      fun j ↦ by fin_cases j <;> simp [caseStudySampleDesign, caseStudySamplePlant],
      fun r ↦ by fin_cases r; simp [caseStudySampleDesign, caseStudySamplePlant], ?_,
      fun a ↦ by fin_cases a; simp [caseStudySampleDesign, caseStudySamplePlant]⟩
    rw [show (∑ j : Fin caseStudySamplePlant.nRoof, caseStudySamplePlant.roofWeight j *
        caseStudySampleDesign.convDim (caseStudySamplePlant.roofConv j)) =
        ∑ j : Fin 2, ![2975 / 1000, 1] j * ![10, 10] (![0, 1] j) from rfl, Fin.sum_univ_two]
    dsimp [caseStudySamplePlant]; norm_num
  · rw [isControlFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun k ↦ by simp [caseStudySampleControl], fun k ↦ by simp [caseStudySampleControl],
      fun k ↦ by simp [caseStudySampleControl, caseStudySampleDesign],
      fun k ↦ by simp [caseStudySampleControl, caseStudySampleDesign]⟩
    all_goals first
    | (intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [caseStudySampleControl, caseStudySampleDesign] <;> norm_num)
    | (intro a b; fin_cases a <;> fin_cases b <;>
        simp [Fintype.sum_sum_type, caseStudySampleControl, caseStudySampleDesign,
          caseStudySamplePlant] <;> norm_num)
  · exact energyPlant_relativelyCompleteRecourse caseStudySamplePlant
      (fun t k ↦ by simp [caseStudySamplePlant]) (fun t k ↦ by simp [caseStudySamplePlant])
      (fun t k ↦ by simp [caseStudySamplePlant]; norm_num)
      (fun t k ↦ by simp [caseStudySamplePlant]; norm_num)
      (caseStudySamplePlant.invCo2 caseStudySampleDesign)
  · exact ⟨caseStudyNominalPrices_mem_caseStudyUncertaintySet (by norm_num),
      caseStudyUncertaintySet_eq_polyhedron (by norm_num)⟩

end SamplePlantCheck

end Papers.arxiv_2407_17833
