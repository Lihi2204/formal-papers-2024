module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Jingze Li, Mathieu Dahan,
   Benoit Montreuil, "Multi-Period Stochastic Logistic Hub Capacity Planning for Relay
   Transportation", arXiv:2406.16010 (v1), https://arxiv.org/abs/2406.16010. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16010.Defs

import Mathlib.Tactic.FinCases

/-!
# Non-Degenerate Multi-Season, Multi-Scenario Relay Hub Witness

Constructs a concrete five-node Southeast-inspired relay transportation network and multi-season,
multi-scenario two-stage stochastic program `southeastToyRelayProgram` under standard Lean axioms
for `arXiv:2406.16010v1` (*Multi-Period Stochastic Logistic Hub Capacity Planning for Relay
Transportation* by Xiaoyue Liu, Jingze Li, Mathieu Dahan, and Benoit Montreuil), verifying joint
non-vacuity of all structural, driving-hour, probability, feasibility, and dynamic-vs.-static cost
savings properties.

## Source correspondence

Corresponds to `final_version.tex` (`arXiv:2406.16010v1`):
`\label{Sec:model}` (`\label{eq:1}`--`\label{eq:9}`) and `\label{Sec:er}` (`5.5`-hour relay
compliance and dynamic vs. static multi-season planning).
-/

@[expose] public section

namespace Papers.arxiv_2406_16010

/-! ### Non-degenerate multi-season, multi-scenario relay hub witness -/

section MultiSeasonWitness

/-- Five-node Southeast-inspired relay network on `Fin 5`:
- Origin `0`, destinations `{4}`, logistic hubs `{1, 2, 3}`, single OD pair `(0, 4)`;
- Primary two-hub corridor `0 → 1 → 2 → 4` and secondary single-hub backup corridor `0 → 3 → 4`. -/
def southeastToyNet : RelayNetwork (Fin 5) where
  origins := {0}
  destinations := {4}
  hubs := {1, 2, 3}
  odPairs := {(0, 4)}
  arcs := {(0, 1), (1, 2), (2, 4), (0, 3), (3, 4)}

/-- Endpoint roles hold on `southeastToyNet`. -/
theorem southeastToyNet_hasEndpointRoles : southeastToyNet.HasEndpointRoles := by
  rw [RelayNetwork.hasEndpointRoles_iff]
  intro p hp
  have hp_eq : p = (0, 4) := Finset.mem_singleton.mp hp
  subst hp_eq; decide

/-- Positive directed reachability along both corridors (`0 → 1 → 2 → 4` and `0 → 3 → 4`) in
`southeastToyNet`. -/
theorem southeastToyNet_hasDirectedPath_0_4 : southeastToyNet.HasDirectedPath 0 4 :=
  (RelayNetwork.hasDirectedPath_single_of_mem_arcs
      (by decide : (0, 3) ∈ southeastToyNet.arcs)).trans
    (RelayNetwork.hasDirectedPath_single_of_mem_arcs
      (by decide : (3, 4) ∈ southeastToyNet.arcs))

/-- Base arc travel times (hours) on `southeastToyNet`, each strictly between `4` and `5.5`
hours so every leg complies with the `5.5`-hour half-shift relay limit (`11`-hour round trip). -/
def southeastToyBaseTime : Fin 5 × Fin 5 → ℝ
  | (0, 1) => 4
  | (1, 2) => 5
  | (2, 4) => 5.5
  | (0, 3) => 4.5
  | (3, 4) => 5
  | _ => 1

/-- Single-leg driving-hour compliance at `5.5` hours holds for `southeastToyBaseTime`. -/
theorem southeastToyNet_isRelayCompliant :
    southeastToyNet.IsRelayCompliant 5.5 southeastToyBaseTime := by
  rw [RelayNetwork.isRelayCompliant_iff]
  intro a ha
  rcases a with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp_all [southeastToyNet, southeastToyBaseTime] <;> norm_num

/-- Multi-season, multi-period, multi-scenario relay hub capacity program on `southeastToyNet`:
- `K = 1` (`2` planning seasons `t ∈ {0, 1}`), `L = 2` (`3` levels `0 < 2 < 4` units/day),
- `2` operational periods and `2` stochastic scenarios (`3/5` and `2/5`) per season,
- `7` operational days per period, positive flow unit cost `2`, and extra-capacity penalties. -/
noncomputable def southeastToyRelayProgram :
    HubCapacityProgram (Fin 5) 1 2 (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  net := southeastToyNet
  demand t φ ω o d :=
    if o = 0 ∧ d = 4 then
      match t.1, φ.1, ω.1 with
      | 0, 0, 0 => 7
      | 0, 1, 0 => 7
      | 0, 0, 1 => 14
      | 0, 1, 1 => 7
      | 1, 0, 0 => 14
      | 1, 1, 0 => 21
      | 1, 0, 1 => 28
      | _, _, _ => 14
    else 0
  travelTime _ _ ω a :=
    disruptedTravelTime southeastToyBaseTime 1.5 (if ω.1 = 1 then {1} else ∅) a
  hubCost h l₁ l₂ :=
    (if h = 3 then (120 : ℝ) else 60) * (l₂.1 : ℝ) + (if l₁ = l₂ then 0 else 20)
  flowUnitCost := 2
  extraCapPenalty h := if h = 3 then 50 else 40
  hubCap _ l := 2 * (l.1 : ℝ)
  periodDays := 7
  prob _ ω := if ω.1 = 0 then (3 : ℝ) / 5 else (2 : ℝ) / 5

/-- Season probability weights of `southeastToyRelayProgram` satisfy `HasSeasonProbWeights`. -/
theorem southeastToyRelayProgram_hasSeasonProbWeights :
    southeastToyRelayProgram.HasSeasonProbWeights := by
  intro t
  rw [Optimization.isProbWeights_iff]
  refine ⟨fun ω ↦ ?_, ?_⟩
  · fin_cases ω <;> simp [southeastToyRelayProgram] <;> norm_num
  · rw [Fin.sum_univ_two]; simp [southeastToyRelayProgram]; norm_num

/-- Dynamic first-stage capacity trajectory: in season `0`, contract level `1` at hubs `1, 2`
(`14` units/period) and level `0` at hub `3`; in season `1`, expand hubs `1, 2` to level `2` and
open hub `3` at level `1` to absorb peak and disrupted demand without overbuilding in season `0`. -/
def southeastToyDynTraj (h : Fin 5) (t : Fin 2) : Fin 3 :=
  if h = 1 ∨ h = 2 then if t = 0 then 1 else 2 else if h = 3 then if t = 0 then 0 else 1 else 0

/-- Dynamic binary first-stage transition schedule induced by `southeastToyDynTraj`. -/
def southeastToyDynamicSchedule (h : Fin 5) (l₁ l₂ : Fin 3) (t : Fin 2) : ℝ :=
  if h ∈ southeastToyNet.hubs ∧
      l₁ = (if t = 0 then 0 else southeastToyDynTraj h 0) ∧
      l₂ = southeastToyDynTraj h t then 1 else 0

/-- Second-stage recourse plan routing all demand along `0 → 1 → 2 → 4` except in season `1`,
period `0`, disrupted scenario `1`, where `14` units split onto backup corridor `0 → 3 → 4`. -/
noncomputable def southeastToyRecourse :
    RecoursePlan (Fin 5) 1 (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  flow t φ ω o d a :=
    if o = 0 ∧ d = 4 then
      let q := southeastToyRelayProgram.demand t φ ω 0 4
      if t.1 = 1 ∧ φ.1 = 0 ∧ ω.1 = 1 then
        if a = (0, 1) ∨ a = (1, 2) ∨ a = (2, 4) then 14
        else if a = (0, 3) ∨ a = (3, 4) then 14 else 0
      else if a = (0, 1) ∨ a = (1, 2) ∨ a = (2, 4) then q else 0
    else 0
  extraCap _ _ _ _ := 0

/-- Static benchmark schedule keeping all hubs at fixed level `2` (`28` units/period) in both
seasons (`IsStaticFirstStage`). -/
def southeastToyStaticSchedule (h : Fin 5) (l₁ l₂ : Fin 3) (t : Fin 2) : ℝ :=
  if h ∈ southeastToyNet.hubs ∧
      l₁ = (if t = 0 then (0 : Fin 3) else 2) ∧ l₂ = (2 : Fin 3) then 1 else 0

private lemma southeastToy_inArcs_val (u : Fin 5) :
    southeastToyNet.inArcs u = southeastToyNet.arcs.filter fun a ↦ a.2 = u := rfl

private lemma southeastToy_outArcs_val (u : Fin 5) :
    southeastToyNet.outArcs u = southeastToyNet.arcs.filter fun a ↦ a.1 = u := rfl

private lemma southeastToy_hub_mem {h : Fin 5} (hh : h ∈ southeastToyRelayProgram.net.hubs) :
    h = 1 ∨ h = 2 ∨ h = 3 := by
  change h ∈ ({1, 2, 3} : Finset (Fin 5)) at hh
  simpa using hh

private lemma southeastToy_flow_split (q : ℝ) :
    (∀ u : Fin 5, netNodeFlow southeastToyNet
      (fun a ↦ if a = (0, 1) ∨ a = (1, 2) ∨ a = (2, 4) then q else 0) u =
      nodeSupply q 0 4 u) ∧
    (netNodeFlow southeastToyNet
      (fun a ↦ if a = (0, 1) ∨ a = (1, 2) ∨ a = (2, 4) then 14
        else if a = (0, 3) ∨ a = (3, 4) then 14 else 0) =
      fun u ↦ nodeSupply 28 0 4 u) := by
  constructor
  · intro u
    rw [netNodeFlow_apply, nodeSupply_apply, southeastToy_outArcs_val, southeastToy_inArcs_val]
    fin_cases u <;> simp [Finset.sum_filter, southeastToyNet]
  · funext u
    rw [netNodeFlow_apply, nodeSupply_apply, southeastToy_outArcs_val, southeastToy_inArcs_val]
    fin_cases u <;> simp [Finset.sum_filter, southeastToyNet] <;> norm_num

/-- Verification that `(southeastToyDynamicSchedule, southeastToyRecourse)` is a genuine
`IsMSHCRPFeasible` solution of `southeastToyRelayProgram`. -/
theorem southeastToy_isMSHCRPFeasible :
    IsMSHCRPFeasible southeastToyRelayProgram southeastToyDynamicSchedule southeastToyRecourse := by
  rw [isMSHCRPFeasible_iff, isFirstStageFeasible_iff, isInitialCapEmpty_iff,
    isSingleStrategyPerSeason_iff, isConsecutiveCapTransition_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun t φ ω ↦ ?_⟩
  · intro h _ l₁ l₂ t; dsimp only [southeastToyDynamicSchedule]
    split_ifs <;> first | exact IsBinaryVal.one | exact IsBinaryVal.zero
  · intro h hh
    change ∑ l : Fin 3, southeastToyDynamicSchedule h 0 l 0 = 1
    rw [Fin.sum_univ_three]
    rcases southeastToy_hub_mem hh with rfl | rfl | rfl <;>
      simp [southeastToyNet, southeastToyDynamicSchedule, southeastToyDynTraj]
  · intro h hh t
    change ∑ l₁ : Fin 3, ∑ l₂ : Fin 3, southeastToyDynamicSchedule h l₁ l₂ t = 1
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    rcases southeastToy_hub_mem hh with rfl | rfl | rfl <;> fin_cases t <;>
      simp [southeastToyNet, southeastToyDynamicSchedule, southeastToyDynTraj]
  · intro l h hh s
    fin_cases s
    change ∑ l₁ : Fin 3, southeastToyDynamicSchedule h l₁ l 0 =
      ∑ l₂ : Fin 3, southeastToyDynamicSchedule h l l₂ 1
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    rcases southeastToy_hub_mem hh with rfl | rfl | rfl <;> fin_cases l <;>
      simp [southeastToyNet, southeastToyDynamicSchedule, southeastToyDynTraj]
  · rw [isPeriodProperFeasible_iff, isProperFlowConserved_iff, isHubCapSatisfied_iff,
      isPeriodRecourseNonneg_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp u
      have hp_eq : p = (0, 4) := Finset.mem_singleton.mp hp
      subst hp_eq
      change netNodeFlow southeastToyNet ((southeastToyRecourse.atPeriod t φ ω).flow 0 4) u =
        nodeSupply (southeastToyRelayProgram.demand t φ ω 0 4) 0 4 u
      fin_cases t <;> fin_cases φ <;> fin_cases ω
      · exact (southeastToy_flow_split 7).1 u
      · exact (southeastToy_flow_split 14).1 u
      · exact (southeastToy_flow_split 7).1 u
      · exact (southeastToy_flow_split 7).1 u
      · exact (southeastToy_flow_split 14).1 u
      · exact congrFun (southeastToy_flow_split 28).2 u
      · exact (southeastToy_flow_split 21).1 u
      · exact (southeastToy_flow_split 14).1 u
    · intro h hh
      rw [hubInflowVolume_def, contractedHubCap_def]
      change (∑ p ∈ ({(0, 4)} : Finset (Fin 5 × Fin 5)),
          ∑ a ∈ southeastToyNet.inArcs h, southeastToyRecourse.flow t φ ω p.1 p.2 a) ≤
        7 * (∑ l₁ : Fin 3, ∑ l₂ : Fin 3,
          southeastToyRelayProgram.hubCap h l₂ * southeastToyDynamicSchedule h l₁ l₂ t + 0)
      rw [Finset.sum_singleton, Fin.sum_univ_three, Fin.sum_univ_three,
        Fin.sum_univ_three, Fin.sum_univ_three, southeastToy_inArcs_val]
      rcases southeastToy_hub_mem hh with rfl | rfl | rfl <;>
        fin_cases t <;> fin_cases φ <;> fin_cases ω <;>
        simp [Finset.sum_filter, southeastToyRelayProgram, southeastToyNet, southeastToyRecourse,
          southeastToyDynamicSchedule, southeastToyDynTraj] <;> norm_num
    · intro p hp a _
      have hp_eq : p = (0, 4) := Finset.mem_singleton.mp hp
      subst hp_eq
      change 0 ≤ southeastToyRecourse.flow t φ ω 0 4 a
      dsimp only [southeastToyRecourse]
      split_ifs
      all_goals
        (fin_cases t <;> fin_cases φ <;> fin_cases ω <;> simp [southeastToyRelayProgram])
    · intro _ _; simp [southeastToyRecourse]

/-- Verification that `(southeastToyStaticSchedule, southeastToyRecourse)` is a genuine
`IsStaticMSHCRPFeasible` solution of `southeastToyRelayProgram`. -/
theorem southeastToyStatic_isStaticMSHCRPFeasible :
    IsStaticMSHCRPFeasible southeastToyRelayProgram southeastToyStaticSchedule
      southeastToyRecourse := by
  rw [isStaticMSHCRPFeasible_iff, isStaticFirstStage_iff, isFirstStageFeasible_iff,
    isInitialCapEmpty_iff, isSingleStrategyPerSeason_iff, isConsecutiveCapTransition_iff]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, fun t φ ω ↦ ?_⟩
  · intro h _ l₁ l₂ t; dsimp only [southeastToyStaticSchedule]
    split_ifs <;> first | exact IsBinaryVal.one | exact IsBinaryVal.zero
  · intro h hh
    change ∑ l : Fin 3, southeastToyStaticSchedule h 0 l 0 = 1
    rw [Fin.sum_univ_three]
    rcases southeastToy_hub_mem hh with rfl | rfl | rfl <;>
      simp [southeastToyNet, southeastToyStaticSchedule]
  · intro h hh t
    change ∑ l₁ : Fin 3, ∑ l₂ : Fin 3, southeastToyStaticSchedule h l₁ l₂ t = 1
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    rcases southeastToy_hub_mem hh with rfl | rfl | rfl <;> fin_cases t <;>
      simp [southeastToyNet, southeastToyStaticSchedule]
  · intro l h hh s
    fin_cases s
    change ∑ l₁ : Fin 3, southeastToyStaticSchedule h l₁ l 0 =
      ∑ l₂ : Fin 3, southeastToyStaticSchedule h l l₂ 1
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    rcases southeastToy_hub_mem hh with rfl | rfl | rfl <;> fin_cases l <;>
      simp [southeastToyNet, southeastToyStaticSchedule]
  · intro h hh s l₁ l₂ hne
    fin_cases s
    change southeastToyStaticSchedule h l₁ l₂ 1 = 0
    rcases southeastToy_hub_mem hh with rfl | rfl | rfl <;>
      fin_cases l₁ <;> fin_cases l₂ <;>
      first | exact absurd rfl hne | simp [southeastToyNet, southeastToyStaticSchedule]
  · have hprop := (isMSHCRPFeasible_iff.mp southeastToy_isMSHCRPFeasible).2 t φ ω
    rw [isPeriodProperFeasible_iff] at hprop ⊢
    refine ⟨hprop.1, ?_, hprop.2.2⟩
    intro h hh
    rw [hubInflowVolume_def, contractedHubCap_def]
    change (∑ p ∈ ({(0, 4)} : Finset (Fin 5 × Fin 5)),
        ∑ a ∈ southeastToyNet.inArcs h, southeastToyRecourse.flow t φ ω p.1 p.2 a) ≤
      7 * (∑ l₁ : Fin 3, ∑ l₂ : Fin 3,
        southeastToyRelayProgram.hubCap h l₂ * southeastToyStaticSchedule h l₁ l₂ t + 0)
    rw [Finset.sum_singleton, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three, southeastToy_inArcs_val]
    rcases southeastToy_hub_mem hh with rfl | rfl | rfl <;>
      fin_cases t <;> fin_cases φ <;> fin_cases ω <;>
      simp [Finset.sum_filter, southeastToyRelayProgram, southeastToyNet, southeastToyRecourse,
        southeastToyStaticSchedule] <;> norm_num

/-- Dynamic capacity planning yields strictly lower first-stage hub cost and strictly lower total
expected two-stage cost than the static level-`2` benchmark on `southeastToyRelayProgram`. -/
theorem southeastToy_dynamic_strictly_beats_static :
    firstStageHubCost southeastToyRelayProgram southeastToyDynamicSchedule <
      firstStageHubCost southeastToyRelayProgram southeastToyStaticSchedule ∧
    totalObjective southeastToyRelayProgram southeastToyDynamicSchedule southeastToyRecourse <
      totalObjective southeastToyRelayProgram southeastToyStaticSchedule southeastToyRecourse := by
  have hfirst : firstStageHubCost southeastToyRelayProgram southeastToyDynamicSchedule <
      firstStageHubCost southeastToyRelayProgram southeastToyStaticSchedule := by
    rw [firstStageHubCost_def, firstStageHubCost_def]
    simp only [southeastToyRelayProgram, southeastToyNet, southeastToyDynamicSchedule,
      southeastToyDynTraj, southeastToyStaticSchedule]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Fin.sum_univ_three]
    norm_num
  refine ⟨hfirst, ?_⟩
  rw [totalObjective_def, totalObjective_def]
  linarith

/-- Joint intended-domain non-vacuity theorem simultaneously inhabiting endpoint roles, `5.5`-hour
relay compliance, valid season probabilities, positive demand, directed OD reachability, positive
contracted capacity, and genuine dynamic two-stage feasibility on `southeastToyRelayProgram`. -/
theorem southeastToy_joint_nonvacuity :
    southeastToyNet.HasEndpointRoles ∧
    southeastToyNet.IsRelayCompliant 5.5 southeastToyBaseTime ∧
    southeastToyRelayProgram.HasSeasonProbWeights ∧
    southeastToyNet.HasDirectedPath 0 4 ∧
    (0 < southeastToyRelayProgram.demand 1 1 1 0 4) ∧
    (0 < totalContractedCap southeastToyRelayProgram southeastToyDynamicSchedule) ∧
    IsMSHCRPFeasible southeastToyRelayProgram southeastToyDynamicSchedule southeastToyRecourse := by
  refine ⟨southeastToyNet_hasEndpointRoles, southeastToyNet_isRelayCompliant,
    southeastToyRelayProgram_hasSeasonProbWeights, southeastToyNet_hasDirectedPath_0_4, ?_, ?_,
    southeastToy_isMSHCRPFeasible⟩
  · simp [southeastToyRelayProgram]
  · rw [totalContractedCap_def]
    simp only [southeastToyRelayProgram, southeastToyNet, contractedHubCap_def,
      southeastToyDynamicSchedule, southeastToyDynTraj]
    rw [Fin.sum_univ_two]
    simp [Fin.sum_univ_three]
    norm_num

end MultiSeasonWitness

end Papers.arxiv_2406_16010
