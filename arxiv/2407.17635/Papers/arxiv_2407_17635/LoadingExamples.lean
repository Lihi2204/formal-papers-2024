module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio-Mario Daza-Escorcia and
   David Álvarez-Martínez, "A Matheuristic Multi-Start Algorithm for a Novel Static
   Repositioning Problem in Public Bike-Sharing Systems", arXiv:2407.17635 (v1),
   https://arxiv.org/abs/2407.17635v1 (DOI: 10.1007/978-3-031-62922-8_13).
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17635.LoadingModel

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Phase II Witnesses and Counterexamples (`arXiv:2407.17635v1`)

Concrete benchmark witnesses on `Papers.arxiv_2407_17635.sampleInstance` (3 stations in surplus,
deficit, and
balanced-damaged states, heterogeneous 2-vehicle fleet, positive depot stock) accompanying
`Papers.arxiv_2407_17635.LoadingModel`:

1. **Fractional depot-split witness**: a closed, time-feasible tour
   `sampleTourRoute` on `sampleInstance` admitting a literally feasible `LoadingPlan` with
   fractional depot movements `1 / 2` and `-(1 / 2)` while all station movements are `0`.
2. **Optimal two-vehicle repaired loading plan (`sampleOptimalPlan`)**: eliminates all operative
   imbalance across `sampleInstance` and collects 4 of 5 damaged bikes (`loadingObjective = 1`),
   lifts to a fully feasible `SSBRPSolution`, and strictly improves `weightedObjective` from `1`
   (`trivial`) to `67 / 120`.

## Main declarations

- `Papers.arxiv_2407_17635.LoadingPlan.sampleTourRoute`,
  `Papers.arxiv_2407_17635.LoadingPlan.sampleTourRoute_isClosed_and_within_time`,
  `Papers.arxiv_2407_17635.LoadingPlan.sampleFracRoutes`,
  `Papers.arxiv_2407_17635.LoadingPlan.exists_fractional_depot_isLiteralFeasible_sampleInstance`.
- `Papers.arxiv_2407_17635.LoadingPlan.sampleFleetRoutes`,
  `Papers.arxiv_2407_17635.LoadingPlan.sampleFleetRoutes_feasible`,
  `Papers.arxiv_2407_17635.LoadingPlan.sampleOptimalPlan`,
  `Papers.arxiv_2407_17635.LoadingPlan.sampleOptimalPlan_isRepairedFeasible`,
  `Papers.arxiv_2407_17635.LoadingPlan.sampleOptimalPlan_beats_trivial`.
- `Papers.arxiv_2407_17635.LoadingPlan.finalOper_add_finalDam_le_stationCap_of_target_add_dam_le`,
  `Papers.arxiv_2407_17635.LoadingPlan.exists_stationCap_violation_of_isRepairedFeasible`.

## Source correspondence

Corresponds to `MIC2024-JMD.tex` (`arXiv:2407.17635v1`),
Sections `\label{sec:Problem_Description}` and `\label{sec:Optimal_Loading_Instructions}`.

## Formalization Notes

Provides the compiling `sampleInstance` witness for constraint `\label{eq:R22}`
(`exists_fractional_depot_isLiteralFeasible_sampleInstance`), non-vacuity inhabitation of the
repaired Phase II model (`sampleOptimalPlan_isRepairedFeasible`,
`sampleOptimalPlan_beats_trivial`), and the station-capacity independence witness + sufficiency
condition (`exists_stationCap_violation_of_isRepairedFeasible`,
`finalOper_add_finalDam_le_stationCap_of_target_add_dam_le`).
-/

@[expose] public section

namespace Papers.arxiv_2407_17635

namespace LoadingPlan

/-! ### Fractional Depot-Split Witness for Literal `\label{eq:R22}` -/

/-- Witness route on `sampleInstance` visiting depot and all three stations `0, 1, 2`, plus an
intermediate depot visit (`[none, some 0, none, some 1, some 2, none]`), closed and within
`maxTime = 20`. -/
def sampleTourRoute : VehicleRoute (Fin 3) where
  stops := [none, some 0, none, some 1, some 2, none]

/-- `sampleTourRoute` is closed and satisfies the route time limit on `sampleInstance`. -/
theorem sampleTourRoute_isClosed_and_within_time :
    sampleTourRoute.IsClosed ∧
      sampleTourRoute.travelTime sampleInstance ≤ sampleInstance.maxTime := by
  refine ⟨⟨by simp [sampleTourRoute], rfl, rfl⟩, ?_⟩
  simp only [VehicleRoute.travelTime_def, sampleTourRoute, listTravelTime_cons_cons,
    listTravelTime_singleton, sampleInstance_travelTime, sampleInstance_maxTime,
    sampleTravelTime_none_zero, sampleTravelTime_zero_none, sampleTravelTime_none_one,
    sampleTravelTime_one_two, sampleTravelTime_two_none]
  norm_num

/-- Two-vehicle route family pairing `sampleTourRoute` on vehicle `0` with `[none, none]` on
vehicle `1`. -/
def sampleFracRoutes : Fin 2 → VehicleRoute (Fin 3)
  | ⟨0, _⟩ => sampleTourRoute
  | ⟨1, _⟩ => ⟨[none, none]⟩

private noncomputable def fracOper0 : Fin 6 → ℝ
  | ⟨0, _⟩ => 1 / 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => - (1 / 2)
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 0

private noncomputable def sampleFracPlan :
    LoadingPlan sampleInstance Finset.univ sampleFracRoutes where
  depotReserved := fun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
  operMove := fun
    | ⟨0, _⟩ => fracOper0
    | ⟨1, _⟩ => fun _ ↦ 0
  damMove := fun _ _ ↦ 0

private lemma sampleFracRoutes0_visit_depot :
    (sampleFracRoutes 0).visitIndices none =
      {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩} := by
  ext ⟨i, hi⟩
  rw [VehicleRoute.mem_visitIndices_iff]
  have hi6 : i < 6 := hi
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  interval_cases i <;> simp [sampleFracRoutes, sampleTourRoute]

private lemma sampleFracPlan_oper_station_zero (u : Fin 3)
    (i : Fin (sampleFracRoutes 0).stops.length)
    (hi : i ∈ (sampleFracRoutes 0).visitIndices (some u)) :
    sampleFracPlan.operMove 0 i = 0 := by
  rcases i with ⟨i, hi_lt⟩
  rw [VehicleRoute.mem_visitIndices_iff] at hi
  have hi6 : i < 6 := hi_lt
  interval_cases i <;> simp [sampleFracPlan, fracOper0, sampleFracRoutes, sampleTourRoute] at hi ⊢

private lemma fin6_Iic_cases :
    Finset.Iic (0 : Fin 6) = {0} ∧
    Finset.Iic (1 : Fin 6) = {0, 1} ∧
    Finset.Iic (2 : Fin 6) = {0, 1, 2} ∧
    Finset.Iic (3 : Fin 6) = {0, 1, 2, 3} ∧
    Finset.Iic (4 : Fin 6) = {0, 1, 2, 3, 4} ∧
    Finset.Iic (5 : Fin 6) = {0, 1, 2, 3, 4, 5} := by
  decide

/-- Fractional depot-split counterexample on `sampleInstance`: even with closed time-feasible
routes and all station movements integral (`0`), `IsLiteralFeasible` permits fractional depot
movements `1 / 2` and `-(1 / 2)`. -/
theorem exists_fractional_depot_isLiteralFeasible_sampleInstance :
    ∃ P : LoadingPlan sampleInstance Finset.univ sampleFracRoutes,
      P.IsLiteralFeasible ∧
      P.operMove 0 ⟨0, by decide⟩ = 1 / 2 ∧
      ¬ ∃ z : ℤ, P.operMove 0 ⟨0, by decide⟩ = z := by
  refine ⟨sampleFracPlan, ?_, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l _
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · refine ⟨fun ⟨j, hj_lt⟩ _ ↦ ?_, fun _ ↦ ?_⟩
        · have hj6 : j < 6 := hj_lt
          rw [leavingOperLoad_def, leavingDamLoad_def]
          have hd0 : (∑ i ∈ Finset.Iic (⟨j, hj_lt⟩ : Fin (sampleFracRoutes 0).stops.length),
              sampleFracPlan.damMove 0 i) = 0 := by simp [sampleFracPlan]
          rw [hd0, Int.cast_zero, add_zero]
          change (∑ i ∈ Finset.Iic (⟨j, hj6⟩ : Fin 6), fracOper0 i) ≤ 5 ∧
            0 ≤ ∑ i ∈ Finset.Iic (⟨j, hj6⟩ : Fin 6), fracOper0 i
          interval_cases j
          · change (∑ i ∈ Finset.Iic (0 : Fin 6), fracOper0 i) ≤ 5 ∧
              0 ≤ ∑ i ∈ Finset.Iic (0 : Fin 6), fracOper0 i
            rw [fin6_Iic_cases.1]; norm_num [fracOper0]
          · change (∑ i ∈ Finset.Iic (1 : Fin 6), fracOper0 i) ≤ 5 ∧
              0 ≤ ∑ i ∈ Finset.Iic (1 : Fin 6), fracOper0 i
            rw [fin6_Iic_cases.2.1]; norm_num [fracOper0]
          · change (∑ i ∈ Finset.Iic (2 : Fin 6), fracOper0 i) ≤ 5 ∧
              0 ≤ ∑ i ∈ Finset.Iic (2 : Fin 6), fracOper0 i
            rw [fin6_Iic_cases.2.2.1]; norm_num [fracOper0]
          · change (∑ i ∈ Finset.Iic (3 : Fin 6), fracOper0 i) ≤ 5 ∧
              0 ≤ ∑ i ∈ Finset.Iic (3 : Fin 6), fracOper0 i
            rw [fin6_Iic_cases.2.2.2.1]; norm_num [fracOper0]
          · change (∑ i ∈ Finset.Iic (4 : Fin 6), fracOper0 i) ≤ 5 ∧
              0 ≤ ∑ i ∈ Finset.Iic (4 : Fin 6), fracOper0 i
            rw [fin6_Iic_cases.2.2.2.2.1]; norm_num [fracOper0]
          · change (∑ i ∈ Finset.Iic (5 : Fin 6), fracOper0 i) ≤ 5 ∧
              0 ≤ ∑ i ∈ Finset.Iic (5 : Fin 6), fracOper0 i
            rw [fin6_Iic_cases.2.2.2.2.2]; norm_num [fracOper0]
        · change fracOper0 ⟨5, by decide⟩ =
            - ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ i.1 < 5), fracOper0 i
          rw [show Finset.univ.filter (fun i : Fin 6 ↦ i.1 < 5) = {0, 1, 2, 3, 4} by decide]
          norm_num [fracOper0]
      · refine ⟨fun _ _ ↦ ?_, fun _ ↦ by simp [sampleFracPlan]⟩
        simp [leavingOperLoad_def, leavingDamLoad_def, sampleFracPlan]
    · intro l _ j _
      simp [leavingDamLoad_def, sampleFracPlan]
    · have h0 : ∀ u : Fin 3, sampleFracPlan.nodeOperMove (some u) = 0 := by
        intro u
        rw [nodeOperMove_def, Fin.sum_univ_two]
        have h1 : (∑ i ∈ (sampleFracRoutes 0).visitIndices (some u),
            sampleFracPlan.operMove 0 i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ sampleFracPlan_oper_station_zero u i hi
        have h2 : (∑ i ∈ (sampleFracRoutes 1).visitIndices (some u),
            sampleFracPlan.operMove 1 i) = 0 := by simp [sampleFracPlan]
        linarith
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun v _ ↦ by simp [nodeDamMove_def, sampleFracPlan]⟩
      · rw [h0 v]; rw [SSBRPInstance.mem_surplusStations_iff] at hv; exact_mod_cast hv.le
      · rw [h0 v]; rw [SSBRPInstance.mem_deficitStations_iff] at hv; exact_mod_cast hv.le
    · refine ⟨by simp [sampleFracPlan], ?_⟩
      intro l _ ⟨j, hj_lt⟩ hj
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [sampleFracRoutes0_visit_depot] at hj ⊢
        have hj6 : j < 6 := hj_lt
        interval_cases j
        · have hf : (({⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩} :
              Finset (Fin (sampleFracRoutes 0).stops.length)).filter fun i ↦ i.1 < 0) = ∅ := by
            ext i; simp
          rw [hf]; norm_num [sampleFracPlan, fracOper0]
        · simp [Fin.ext_iff] at hj
        · have hf : (({⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩} :
              Finset (Fin (sampleFracRoutes 0).stops.length)).filter fun i ↦ i.1 < 2) =
              {⟨0, by decide⟩} := by
            ext ⟨i, _⟩
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [hf, Finset.sum_singleton]; norm_num [sampleFracPlan, fracOper0]
        · simp [Fin.ext_iff] at hj
        · simp [Fin.ext_iff] at hj
        · have hf : (({⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩} :
              Finset (Fin (sampleFracRoutes 0).stops.length)).filter fun i ↦ i.1 < 5) =
              {⟨0, by decide⟩, ⟨2, by decide⟩} := by
            ext ⟨i, _⟩
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [hf, Finset.sum_pair (by decide)]
          norm_num [sampleFracPlan, fracOper0]
      · simp [sampleFracPlan]
    · refine ⟨?_, fun _ _ _ _ _ _ ↦ rfl⟩
      intro l _ v _ i hi
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · exact sampleFracPlan_oper_station_zero v i hi
      · rfl
    · refine ⟨?_, ?_, fun _ _ _ _ _ _ ↦ by simp [sampleFracPlan],
        fun _ _ _ _ ↦ by simp [sampleFracPlan]⟩
      · intro l _ v _ i hi
        rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
        · exact ⟨0, by simpa using sampleFracPlan_oper_station_zero v i hi⟩
        · exact ⟨0, by simp [sampleFracPlan]⟩
      · intro l _ v _ i hi
        rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
        · exact ⟨0, by simpa using sampleFracPlan_oper_station_zero v i hi⟩
        · exact ⟨0, by simp [sampleFracPlan]⟩
  · rintro ⟨z, hz⟩
    have hz1 : (1 : ℝ) / 2 = (z : ℝ) := by simpa [sampleFracPlan, fracOper0] using hz
    have h2 : (1 : ℝ) = 2 * (z : ℝ) := by linarith
    have hz' : (1 : ℤ) = 2 * z := by exact_mod_cast h2
    omega

/-! ### Concrete Optimal Solution Witness on `sampleInstance` -/

/-- Two-vehicle route profile on `sampleInstance`:
- vehicle `0` (capacity `5`) visits depot -> station `0` -> station `1` -> depot (`t = 9 ≤ 20`);
- vehicle `1` (capacity `3`) visits depot -> station `2` -> depot (`t = 10 ≤ 20`). -/
def sampleFleetRoutes : Fin 2 → VehicleRoute (Fin 3)
  | ⟨0, _⟩ => ⟨[none, some 0, some 1, none]⟩
  | ⟨1, _⟩ => ⟨[none, some 2, none]⟩

/-- Both routes in `sampleFleetRoutes` are closed and strictly within `sampleInstance.maxTime`. -/
theorem sampleFleetRoutes_feasible :
    ∀ l : Fin 2, (sampleFleetRoutes l).IsClosed ∧
      (sampleFleetRoutes l).travelTime sampleInstance ≤ sampleInstance.maxTime := by
  intro l
  rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
  · refine ⟨⟨by simp [sampleFleetRoutes], rfl, rfl⟩, ?_⟩
    simp only [VehicleRoute.travelTime_def, sampleFleetRoutes, listTravelTime_cons_cons,
      listTravelTime_singleton, sampleInstance_travelTime, sampleInstance_maxTime,
      sampleTravelTime_none_zero, sampleTravelTime_zero_one, sampleTravelTime_one_none]
    norm_num
  · refine ⟨⟨by simp [sampleFleetRoutes], rfl, rfl⟩, ?_⟩
    simp only [VehicleRoute.travelTime_def, sampleFleetRoutes, listTravelTime_cons_cons,
      listTravelTime_singleton, sampleInstance_travelTime, sampleInstance_maxTime,
      sampleTravelTime_none_two, sampleTravelTime_two_none]
    norm_num

/-- Operative movement schedule on vehicle `0` for `sampleOptimalPlan`. -/
def sampleOptOper0 : Fin 4 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => -4
  | ⟨3, _⟩ => 0

/-- Damaged movement schedule on vehicle `0` for `sampleOptimalPlan`. -/
def sampleOptDam0 : Fin 4 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -2

/-- Damaged movement schedule on vehicle `1` for `sampleOptimalPlan`. -/
def sampleOptDam1 : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => -2

/-- Optimal repaired loading plan along `sampleFleetRoutes` on `sampleInstance`:
- vehicle `0` leaves depot with `1` operative bike (`w_0^0 = 1`), collects `3` operative and `1`
  damaged bike at station `0` (load `(4, 1)`, capacity `5`), delivers `4` operative bikes and
  collects `1` damaged bike at station `1` (load `(0, 2)`), and unloads `2` damaged bikes at depot;
- vehicle `1` collects `2` damaged bikes at station `2` (capacity `3`) and unloads them at depot. -/
def sampleOptimalPlan : LoadingPlan sampleInstance Finset.univ sampleFleetRoutes where
  depotReserved := fun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
  operMove := fun
    | ⟨0, _⟩ => sampleOptOper0
    | ⟨1, _⟩ => fun _ ↦ 0
  damMove := fun
    | ⟨0, _⟩ => sampleOptDam0
    | ⟨1, _⟩ => sampleOptDam1

private lemma sampleFleetRoutes0_visits :
    (sampleFleetRoutes 0).visitIndices none = {⟨0, by decide⟩, ⟨3, by decide⟩} ∧
    (sampleFleetRoutes 0).visitIndices (some 0) = {⟨1, by decide⟩} ∧
    (sampleFleetRoutes 0).visitIndices (some 1) = {⟨2, by decide⟩} ∧
    (sampleFleetRoutes 0).visitIndices (some 2) = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨i, hi⟩; rw [VehicleRoute.mem_visitIndices_iff]
    have : i < 4 := hi; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    interval_cases i <;> simp [sampleFleetRoutes]
  · ext ⟨i, hi⟩; rw [VehicleRoute.mem_visitIndices_iff]
    have : i < 4 := hi; simp only [Finset.mem_singleton, Fin.ext_iff]
    interval_cases i <;> simp [sampleFleetRoutes]
  · ext ⟨i, hi⟩; rw [VehicleRoute.mem_visitIndices_iff]
    have : i < 4 := hi; simp only [Finset.mem_singleton, Fin.ext_iff]
    interval_cases i <;> simp [sampleFleetRoutes]
  · ext ⟨i, hi⟩; rw [VehicleRoute.mem_visitIndices_iff]
    have : i < 4 := hi; simp only [Finset.notMem_empty, iff_false]
    interval_cases i <;> simp [sampleFleetRoutes]

private lemma sampleFleetRoutes1_visits :
    (sampleFleetRoutes 1).visitIndices none = {⟨0, by decide⟩, ⟨2, by decide⟩} ∧
    (sampleFleetRoutes 1).visitIndices (some 0) = ∅ ∧
    (sampleFleetRoutes 1).visitIndices (some 1) = ∅ ∧
    (sampleFleetRoutes 1).visitIndices (some 2) = {⟨1, by decide⟩} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨i, hi⟩; rw [VehicleRoute.mem_visitIndices_iff]
    have : i < 3 := hi; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    interval_cases i <;> simp [sampleFleetRoutes]
  · ext ⟨i, hi⟩; rw [VehicleRoute.mem_visitIndices_iff]
    have : i < 3 := hi; simp only [Finset.notMem_empty, iff_false]
    interval_cases i <;> simp [sampleFleetRoutes]
  · ext ⟨i, hi⟩; rw [VehicleRoute.mem_visitIndices_iff]
    have : i < 3 := hi; simp only [Finset.notMem_empty, iff_false]
    interval_cases i <;> simp [sampleFleetRoutes]
  · ext ⟨i, hi⟩; rw [VehicleRoute.mem_visitIndices_iff]
    have : i < 3 := hi; simp only [Finset.mem_singleton, Fin.ext_iff]
    interval_cases i <;> simp [sampleFleetRoutes]

private lemma sampleOptimalPlan_nodeOper :
    sampleOptimalPlan.nodeOperMove (some 0) = 3 ∧
    sampleOptimalPlan.nodeOperMove (some 1) = -4 ∧
    sampleOptimalPlan.nodeOperMove (some 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nodeOperMove_def, Fin.sum_univ_two, sampleFleetRoutes0_visits.2.1,
      sampleFleetRoutes1_visits.2.1, Finset.sum_singleton, Finset.sum_empty]
    simp [sampleOptimalPlan, sampleOptOper0]
  · rw [nodeOperMove_def, Fin.sum_univ_two, sampleFleetRoutes0_visits.2.2.1,
      sampleFleetRoutes1_visits.2.2.1, Finset.sum_singleton, Finset.sum_empty]
    simp [sampleOptimalPlan, sampleOptOper0]
  · rw [nodeOperMove_def, Fin.sum_univ_two, sampleFleetRoutes0_visits.2.2.2, Finset.sum_empty]
    simp [sampleOptimalPlan]

private lemma sampleOptimalPlan_nodeDam :
    sampleOptimalPlan.nodeDamMove (some 0) = 1 ∧
    sampleOptimalPlan.nodeDamMove (some 1) = 1 ∧
    sampleOptimalPlan.nodeDamMove (some 2) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nodeDamMove_def, Fin.sum_univ_two, sampleFleetRoutes0_visits.2.1,
      sampleFleetRoutes1_visits.2.1, Finset.sum_singleton, Finset.sum_empty]
    simp [sampleOptimalPlan, sampleOptDam0]
  · rw [nodeDamMove_def, Fin.sum_univ_two, sampleFleetRoutes0_visits.2.2.1,
      sampleFleetRoutes1_visits.2.2.1, Finset.sum_singleton, Finset.sum_empty]
    simp [sampleOptimalPlan, sampleOptDam0]
  · rw [nodeDamMove_def, Fin.sum_univ_two, sampleFleetRoutes0_visits.2.2.2,
      sampleFleetRoutes1_visits.2.2.2, Finset.sum_empty, Finset.sum_singleton]
    simp [sampleOptimalPlan, sampleOptDam1]

private lemma fin4_Iic_cases :
    Finset.Iic (0 : Fin 4) = {0} ∧
    Finset.Iic (1 : Fin 4) = {0, 1} ∧
    Finset.Iic (2 : Fin 4) = {0, 1, 2} ∧
    Finset.Iic (3 : Fin 4) = {0, 1, 2, 3} := by
  decide

private lemma fin3_Iic_cases :
    Finset.Iic (0 : Fin 3) = {0} ∧
    Finset.Iic (1 : Fin 3) = {0, 1} ∧
    Finset.Iic (2 : Fin 3) = {0, 1, 2} := by
  decide

private lemma sampleOptimalPlan_isVehicleBounded : sampleOptimalPlan.IsVehicleBounded := by
  intro l _
  rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
  · refine ⟨fun ⟨j, hj_lt⟩ _ ↦ ?_, fun _ ↦ ?_⟩
    · have hj4 : j < 4 := hj_lt
      rw [leavingOperLoad_def, leavingDamLoad_def]
      change (∑ i ∈ Finset.Iic (⟨j, hj4⟩ : Fin 4), sampleOptOper0 i) +
          ((∑ i ∈ Finset.Iic (⟨j, hj4⟩ : Fin 4), sampleOptDam0 i : ℤ) : ℝ) ≤ 5 ∧
        0 ≤ ∑ i ∈ Finset.Iic (⟨j, hj4⟩ : Fin 4), sampleOptOper0 i
      interval_cases j
      · change (∑ i ∈ Finset.Iic (0 : Fin 4), sampleOptOper0 i) +
            ((∑ i ∈ Finset.Iic (0 : Fin 4), sampleOptDam0 i : ℤ) : ℝ) ≤ 5 ∧
          0 ≤ ∑ i ∈ Finset.Iic (0 : Fin 4), sampleOptOper0 i
        rw [fin4_Iic_cases.1]; norm_num [sampleOptOper0, sampleOptDam0]
      · change (∑ i ∈ Finset.Iic (1 : Fin 4), sampleOptOper0 i) +
            ((∑ i ∈ Finset.Iic (1 : Fin 4), sampleOptDam0 i : ℤ) : ℝ) ≤ 5 ∧
          0 ≤ ∑ i ∈ Finset.Iic (1 : Fin 4), sampleOptOper0 i
        rw [fin4_Iic_cases.2.1]; norm_num [sampleOptOper0, sampleOptDam0]
      · change (∑ i ∈ Finset.Iic (2 : Fin 4), sampleOptOper0 i) +
            ((∑ i ∈ Finset.Iic (2 : Fin 4), sampleOptDam0 i : ℤ) : ℝ) ≤ 5 ∧
          0 ≤ ∑ i ∈ Finset.Iic (2 : Fin 4), sampleOptOper0 i
        rw [fin4_Iic_cases.2.2.1]; norm_num [sampleOptOper0, sampleOptDam0]
      · change (∑ i ∈ Finset.Iic (3 : Fin 4), sampleOptOper0 i) +
            ((∑ i ∈ Finset.Iic (3 : Fin 4), sampleOptDam0 i : ℤ) : ℝ) ≤ 5 ∧
          0 ≤ ∑ i ∈ Finset.Iic (3 : Fin 4), sampleOptOper0 i
        rw [fin4_Iic_cases.2.2.2]; norm_num [sampleOptOper0, sampleOptDam0]
    · change sampleOptOper0 ⟨3, by decide⟩ =
        - ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ i.1 < 3), sampleOptOper0 i
      rw [show Finset.univ.filter (fun i : Fin 4 ↦ i.1 < 3) = {0, 1, 2} by decide]
      norm_num [sampleOptOper0]
  · refine ⟨fun ⟨j, hj_lt⟩ _ ↦ ?_, fun _ ↦ by simp [sampleOptimalPlan]⟩
    have hj3 : j < 3 := hj_lt
    rw [leavingOperLoad_def, leavingDamLoad_def]
    have hop0 : (∑ i ∈ Finset.Iic (⟨j, hj_lt⟩ : Fin (sampleFleetRoutes 1).stops.length),
        sampleOptimalPlan.operMove 1 i) = 0 := by simp [sampleOptimalPlan]
    rw [hop0, zero_add]
    refine ⟨?_, le_rfl⟩
    change ((∑ i ∈ Finset.Iic (⟨j, hj3⟩ : Fin 3), sampleOptDam1 i : ℤ) : ℝ) ≤ 3
    interval_cases j
    · change ((∑ i ∈ Finset.Iic (0 : Fin 3), sampleOptDam1 i : ℤ) : ℝ) ≤ 3
      rw [fin3_Iic_cases.1]; norm_num [sampleOptDam1]
    · change ((∑ i ∈ Finset.Iic (1 : Fin 3), sampleOptDam1 i : ℤ) : ℝ) ≤ 3
      rw [fin3_Iic_cases.2.1]; norm_num [sampleOptDam1]
    · change ((∑ i ∈ Finset.Iic (2 : Fin 3), sampleOptDam1 i : ℤ) : ℝ) ≤ 3
      rw [fin3_Iic_cases.2.2]; norm_num [sampleOptDam1]

private lemma sampleOptimalPlan_isDamagedZeroAtDepot : sampleOptimalPlan.IsDamagedZeroAtDepot := by
  intro l _ ⟨j, hj_lt⟩ hj
  rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
  · rw [sampleFleetRoutes0_visits.1] at hj
    have hj4 : j < 4 := hj_lt
    rw [leavingDamLoad_def]
    change (∑ i ∈ Finset.Iic (⟨j, hj4⟩ : Fin 4), sampleOptDam0 i) = 0
    interval_cases j
    · change (∑ i ∈ Finset.Iic (0 : Fin 4), sampleOptDam0 i) = 0
      rw [fin4_Iic_cases.1]; simp [sampleOptDam0]
    · simp [Fin.ext_iff] at hj
    · simp [Fin.ext_iff] at hj
    · change (∑ i ∈ Finset.Iic (3 : Fin 4), sampleOptDam0 i) = 0
      rw [fin4_Iic_cases.2.2.2]; simp [sampleOptDam0]
  · rw [sampleFleetRoutes1_visits.1] at hj
    have hj3 : j < 3 := hj_lt
    rw [leavingDamLoad_def]
    change (∑ i ∈ Finset.Iic (⟨j, hj3⟩ : Fin 3), sampleOptDam1 i) = 0
    interval_cases j
    · change (∑ i ∈ Finset.Iic (0 : Fin 3), sampleOptDam1 i) = 0
      rw [fin3_Iic_cases.1]; simp [sampleOptDam1]
    · simp [Fin.ext_iff] at hj
    · change (∑ i ∈ Finset.Iic (2 : Fin 3), sampleOptDam1 i) = 0
      rw [fin3_Iic_cases.2.2]; simp [sampleOptDam1]

private lemma sampleOptimalPlan_isRepairedDomain : sampleOptimalPlan.IsRepairedDomain := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l _ v hv i hi
    rw [sampleInstance_stationClasses_eq.1, Finset.mem_singleton] at hv
    subst hv
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
    · change i ∈ (sampleFleetRoutes 0).visitIndices (some 0) at hi
      rw [sampleFleetRoutes0_visits.2.1, Finset.mem_singleton] at hi
      rw [hi]
      exact ⟨3, by norm_num [sampleOptimalPlan, sampleOptOper0]⟩
    · exact ⟨0, by simp [sampleOptimalPlan]⟩
  · intro l _ v hv i hi
    rw [sampleInstance_stationClasses_eq.2.1, Finset.mem_singleton] at hv
    subst hv
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
    · change i ∈ (sampleFleetRoutes 0).visitIndices (some 1) at hi
      rw [sampleFleetRoutes0_visits.2.2.1, Finset.mem_singleton] at hi
      rw [hi]
      exact ⟨4, by norm_num [sampleOptimalPlan, sampleOptOper0]⟩
    · exact ⟨0, by simp [sampleOptimalPlan]⟩
  · intro l _ _ _ ⟨i, hi_lt⟩ hi
    rw [VehicleRoute.mem_visitIndices_iff] at hi
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
    · have : i < 4 := hi_lt
      interval_cases i <;> simp [sampleOptimalPlan, sampleOptDam0, sampleFleetRoutes] at hi ⊢
    · have : i < 3 := hi_lt
      interval_cases i <;> simp [sampleOptimalPlan, sampleOptDam1, sampleFleetRoutes] at hi ⊢
  · intro l _ ⟨i, hi_lt⟩ hi
    rw [VehicleRoute.mem_visitIndices_iff] at hi
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
    · have : i < 4 := hi_lt
      interval_cases i <;> simp [sampleOptimalPlan, sampleOptDam0, sampleFleetRoutes] at hi ⊢
    · have : i < 3 := hi_lt
      interval_cases i <;> simp [sampleOptimalPlan, sampleOptDam1, sampleFleetRoutes] at hi ⊢
  · intro l _ ⟨i, hi_lt⟩ _
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
    · have : i < 4 := hi_lt
      interval_cases i
      · exact ⟨1, by norm_num [sampleOptimalPlan, sampleOptOper0]⟩
      · exact ⟨3, by norm_num [sampleOptimalPlan, sampleOptOper0]⟩
      · exact ⟨-4, by norm_num [sampleOptimalPlan, sampleOptOper0]⟩
      · exact ⟨0, by norm_num [sampleOptimalPlan, sampleOptOper0]⟩
    · exact ⟨0, by simp [sampleOptimalPlan]⟩

/-- `sampleOptimalPlan` satisfies `IsRepairedFeasible` on `sampleInstance`. -/
theorem sampleOptimalPlan_isRepairedFeasible : sampleOptimalPlan.IsRepairedFeasible := by
  refine ⟨sampleOptimalPlan_isVehicleBounded, sampleOptimalPlan_isDamagedZeroAtDepot,
    ?_, ?_, ?_, sampleOptimalPlan_isRepairedDomain⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rw [sampleInstance_stationClasses_eq.1, Finset.mem_singleton] at hv
      subst hv
      rw [sampleOptimalPlan_nodeOper.1, SSBRPInstance.initImbalance_def]
      norm_num
    · intro v hv
      rw [sampleInstance_stationClasses_eq.2.1, Finset.mem_singleton] at hv
      subst hv
      rw [sampleOptimalPlan_nodeOper.2.1, SSBRPInstance.initImbalance_def]
      norm_num
    · rintro ⟨v, hv_lt⟩ _
      interval_cases v
      · change sampleOptimalPlan.nodeDamMove (some 0) ≤ sampleInstance.stationInitDam 0
        rw [sampleOptimalPlan_nodeDam.1]; simp
      · change sampleOptimalPlan.nodeDamMove (some 1) ≤ sampleInstance.stationInitDam 1
        rw [sampleOptimalPlan_nodeDam.2.1]; simp
      · change sampleOptimalPlan.nodeDamMove (some 2) ≤ sampleInstance.stationInitDam 2
        rw [sampleOptimalPlan_nodeDam.2.2]; simp
  · refine ⟨by simp [sampleOptimalPlan], ?_⟩
    intro l _ ⟨j, hj_lt⟩ hj
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
    · rw [sampleFleetRoutes0_visits.1] at hj ⊢
      have hj4 : j < 4 := hj_lt
      interval_cases j
      · have hf : (({⟨0, by decide⟩, ⟨3, by decide⟩} :
            Finset (Fin (sampleFleetRoutes 0).stops.length)).filter fun i ↦ i.1 < 0) = ∅ := by
          ext i; simp
        rw [hf]; norm_num [sampleOptimalPlan, sampleOptOper0]
      · simp [Fin.ext_iff] at hj
      · simp [Fin.ext_iff] at hj
      · have hf : (({⟨0, by decide⟩, ⟨3, by decide⟩} :
            Finset (Fin (sampleFleetRoutes 0).stops.length)).filter fun i ↦ i.1 < 3) =
            {⟨0, by decide⟩} := by
          ext ⟨i, _⟩
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hf, Finset.sum_singleton]; norm_num [sampleOptimalPlan, sampleOptOper0]
    · simp [sampleOptimalPlan]
  · refine ⟨?_, ?_⟩
    · intro l _ v hv i hi
      rw [sampleInstance_stationClasses_eq.2.2.1, Finset.mem_singleton] at hv
      subst hv
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · change i ∈ (sampleFleetRoutes 0).visitIndices (some 2) at hi
        rw [sampleFleetRoutes0_visits.2.2.2] at hi
        simp at hi
      · rfl
    · intro _ _ v hv _ _
      exfalso
      rw [sampleInstance_stationClasses_eq.2.2.2] at hv
      rcases v with ⟨v, hv_lt⟩
      interval_cases v <;> simp at hv

/-- `sampleOptimalPlan` achieves Phase II objective value `1` (eliminating all operative station
imbalance and removing 4 of 5 damaged bikes), yields a fully feasible `SSBRPSolution`, and
strictly beats `SSBRPSolution.trivial sampleInstance` (`weightedObjective` drops from `1` to
`1 / 12 + 19 / 40 = 67 / 120 < 1`). -/
theorem sampleOptimalPlan_beats_trivial :
    sampleOptimalPlan.loadingObjective = 1 ∧
    sampleOptimalPlan.toSSBRPSolution.IsFeasible ∧
    sampleOptimalPlan.toSSBRPSolution.weightedObjective <
      (SSBRPSolution.trivial sampleInstance).weightedObjective := by
  have hcls := sampleInstance_stationClasses_eq
  have hobj : sampleOptimalPlan.loadingObjective = 1 := by
    rw [loadingObjective_def, hcls.1, hcls.2.1, hcls.2.2.2]
    have hs1 : (∑ v ∈ ({0} : Finset (Fin 3)),
        ((sampleInstance.initImbalance v : ℝ) - sampleOptimalPlan.nodeOperMove (some v))) = 0 := by
      rw [Finset.sum_singleton, sampleOptimalPlan_nodeOper.1, SSBRPInstance.initImbalance_def]
      norm_num
    have hs2 : (∑ v ∈ ({1} : Finset (Fin 3)),
        ((sampleInstance.initImbalance v : ℝ) - sampleOptimalPlan.nodeOperMove (some v))) = 0 := by
      rw [Finset.sum_singleton, sampleOptimalPlan_nodeOper.2.1, SSBRPInstance.initImbalance_def]
      norm_num
    have hs3 : (∑ v ∈ ({0, 1, 2} : Finset (Fin 3)),
        ((sampleInstance.stationInitDam v : ℝ) - sampleOptimalPlan.nodeDamMove (some v))) = 1 := by
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        sampleOptimalPlan_nodeDam.1, sampleOptimalPlan_nodeDam.2.1, sampleOptimalPlan_nodeDam.2.2]
      norm_num
    linarith
  have hcap : ∀ v : Fin 3,
      sampleOptimalPlan.toSSBRPSolution.finalOper v +
        sampleOptimalPlan.toSSBRPSolution.finalDam v ≤ sampleInstance.stationCap v := by
    rintro ⟨v, hv_lt⟩
    have hop_real : (sampleOptimalPlan.toSSBRPSolution.finalOper ⟨v, hv_lt⟩ : ℝ) =
        (sampleInstance.stationInitOper ⟨v, hv_lt⟩ : ℝ) -
          sampleOptimalPlan.nodeOperMove (some ⟨v, hv_lt⟩) := by
      rw [SSBRPSolution.finalOper_def, Int.cast_sub, Int.cast_natCast,
        toSSBRPSolution_sum_totalNodeOper sampleOptimalPlan_isRepairedFeasible (some ⟨v, hv_lt⟩)]
    have hdam_int : sampleOptimalPlan.toSSBRPSolution.finalDam ⟨v, hv_lt⟩ =
        (sampleInstance.stationInitDam ⟨v, hv_lt⟩ : ℤ) -
          sampleOptimalPlan.nodeDamMove (some ⟨v, hv_lt⟩) := by
      rw [SSBRPSolution.finalDam_def,
        toSSBRPSolution_sum_totalNodeDam (P := sampleOptimalPlan) (some ⟨v, hv_lt⟩)]
    have hsum_real : ((sampleOptimalPlan.toSSBRPSolution.finalOper ⟨v, hv_lt⟩ +
        sampleOptimalPlan.toSSBRPSolution.finalDam ⟨v, hv_lt⟩ : ℤ) : ℝ) ≤
          sampleInstance.stationCap ⟨v, hv_lt⟩ := by
      push_cast
      rw [hop_real, hdam_int]
      interval_cases v
      · change (sampleInstance.stationInitOper 0 : ℝ) - sampleOptimalPlan.nodeOperMove (some 0) +
            ((sampleInstance.stationInitDam 0 : ℤ) - sampleOptimalPlan.nodeDamMove (some 0) : ℤ) ≤
            sampleInstance.stationCap 0
        rw [sampleOptimalPlan_nodeOper.1, sampleOptimalPlan_nodeDam.1]
        norm_num
      · change (sampleInstance.stationInitOper 1 : ℝ) - sampleOptimalPlan.nodeOperMove (some 1) +
            ((sampleInstance.stationInitDam 1 : ℤ) - sampleOptimalPlan.nodeDamMove (some 1) : ℤ) ≤
            sampleInstance.stationCap 1
        rw [sampleOptimalPlan_nodeOper.2.1, sampleOptimalPlan_nodeDam.2.1]
        norm_num
      · change (sampleInstance.stationInitOper 2 : ℝ) - sampleOptimalPlan.nodeOperMove (some 2) +
            ((sampleInstance.stationInitDam 2 : ℤ) - sampleOptimalPlan.nodeDamMove (some 2) : ℤ) ≤
            sampleInstance.stationCap 2
        rw [sampleOptimalPlan_nodeOper.2.2, sampleOptimalPlan_nodeDam.2.2]
        norm_num
    exact_mod_cast hsum_real
  have hfeas : sampleOptimalPlan.toSSBRPSolution.IsFeasible :=
    toSSBRPSolution_isFeasible sampleInstance_isWellPosed sampleOptimalPlan_isRepairedFeasible
      (fun l _ ↦ sampleFleetRoutes_feasible l) hcap
  have hw_eq := weightedObjective_toSSBRPSolution_eq_affine
    sampleOptimalPlan_isRepairedFeasible (w0 := 1) (g0 := 1) (fun _ ↦ rfl) rfl rfl
  have htime : sampleOptimalPlan.toSSBRPSolution.timeTerm = 19 / 40 := by
    have hrt0 : (sampleOptimalPlan.toSSBRPSolution.route 0).travelTime sampleInstance = 9 := by
      rw [toSSBRPSolution_route_univ]
      simp only [VehicleRoute.travelTime_def, sampleFleetRoutes, listTravelTime_cons_cons,
        listTravelTime_singleton, sampleInstance_travelTime, sampleTravelTime_none_zero,
        sampleTravelTime_zero_one, sampleTravelTime_one_none]
      norm_num
    have hrt1 : (sampleOptimalPlan.toSSBRPSolution.route 1).travelTime sampleInstance = 10 := by
      rw [toSSBRPSolution_route_univ]
      simp only [VehicleRoute.travelTime_def, sampleFleetRoutes, listTravelTime_cons_cons,
        listTravelTime_singleton, sampleInstance_travelTime, sampleTravelTime_none_two,
        sampleTravelTime_two_none]
      norm_num
    rw [SSBRPSolution.timeTerm_def, Fin.sum_univ_two, hrt0, hrt1]
    norm_num
  have htriv : (SSBRPSolution.trivial sampleInstance).weightedObjective = 1 :=
    SSBRPSolution.weightedObjective_trivial_eq_one sampleInstance_isWellPosed
      sampleInstance_weightedNormDenom_pos rfl rfl
  refine ⟨hobj, hfeas, ?_⟩
  rw [hw_eq, hobj, htime, sampleInstance_weightedNormDenom_eq, htriv]
  norm_num

/-! ### Station-Capacity Sufficiency and Independence for Phase II Lifting -/

/-- Whenever a well-posed instance satisfies `stationTarget v + stationInitDam v ≤ stationCap v` at
every station `v`, every `IsRepairedFeasible` loading plan automatically satisfies the post-visit
station-capacity bound `finalOper v + finalDam v ≤ stationCap v`. -/
theorem finalOper_add_finalDam_le_stationCap_of_target_add_dam_le
    {V L : Type*} [Fintype V] [Fintype L] {I : SSBRPInstance V L} (hI : I.IsWellPosed)
    {activeFleet : Finset L} {route : L → VehicleRoute V}
    {P : LoadingPlan I activeFleet route} (hP : P.IsRepairedFeasible)
    (htarg : ∀ v : V, I.stationTarget v + I.stationInitDam v ≤ I.stationCap v) (v : V) :
    P.toSSBRPSolution.finalOper v + P.toSSBRPSolution.finalDam v ≤ I.stationCap v := by
  have hop_real : (P.toSSBRPSolution.finalOper v : ℝ) =
      (I.stationInitOper v : ℝ) - P.nodeOperMove (some v) := by
    rw [SSBRPSolution.finalOper_def, Int.cast_sub, Int.cast_natCast,
      toSSBRPSolution_sum_totalNodeOper hP (some v)]
  have hdam_int : P.toSSBRPSolution.finalDam v =
      (I.stationInitDam v : ℤ) - P.nodeDamMove (some v) := by
    rw [SSBRPSolution.finalDam_def, toSSBRPSolution_sum_totalNodeDam (P := P) (some v)]
  rw [isRepairedFeasible_iff] at hP
  have hst := (isStationBounded_iff P).mp hP.2.2.1
  have hzero := (isZeroOnBalancedAndUndamaged_iff P).mp hP.2.2.2.2.1
  have hdom := (isRepairedDomain_iff P).mp hP.2.2.2.2.2
  have hdam_nn : 0 ≤ P.nodeDamMove (some v) := by
    rw [nodeDamMove_def]
    refine Finset.sum_nonneg fun l hl ↦ Finset.sum_nonneg fun i hi ↦ ?_
    by_cases hv : v ∈ I.damagedStations
    · exact hdom.2.2.1 l hl v hv i hi
    · exact le_of_eq (hzero.2 l hl v hv i hi).symm
  have hdam_le : P.toSSBRPSolution.finalDam v ≤ I.stationInitDam v := by omega
  rcases lt_trichotomy (I.initImbalance v) 0 with hd | hd | hd
  · have hv_def : v ∈ I.deficitStations := (SSBRPInstance.mem_deficitStations_iff _ _).mpr hd
    have hb := hst.2.1 v hv_def
    rw [SSBRPInstance.initImbalance_def] at hb
    have hop_le_r : (P.toSSBRPSolution.finalOper v : ℝ) ≤ I.stationTarget v := by
      push_cast at hb; linarith
    have hop_le : P.toSSBRPSolution.finalOper v ≤ I.stationTarget v := by exact_mod_cast hop_le_r
    have ht := htarg v
    omega
  · have hv_bal : v ∈ I.balancedStations := (SSBRPInstance.mem_balancedStations_iff _ _).mpr hd
    have hop0 : P.nodeOperMove (some v) = 0 := by
      rw [nodeOperMove_def]
      exact Finset.sum_eq_zero fun l hl ↦
        Finset.sum_eq_zero fun i hi ↦ hzero.1 l hl v hv_bal i hi
    have hop_eq_r : (P.toSSBRPSolution.finalOper v : ℝ) = I.stationInitOper v := by linarith
    have hop_eq : P.toSSBRPSolution.finalOper v = I.stationInitOper v := by exact_mod_cast hop_eq_r
    have hi_cap := hI.stationInit_le_cap v
    omega
  · have hv_sur : v ∈ I.surplusStations := (SSBRPInstance.mem_surplusStations_iff _ _).mpr hd
    have hop_nn : 0 ≤ P.nodeOperMove (some v) := by
      rw [nodeOperMove_def]
      refine Finset.sum_nonneg fun l hl ↦ Finset.sum_nonneg fun i hi ↦ ?_
      obtain ⟨n, hn⟩ := hdom.1 l hl v hv_sur i hi
      rw [hn]; exact Nat.cast_nonneg n
    have hop_le_r : (P.toSSBRPSolution.finalOper v : ℝ) ≤ I.stationInitOper v := by linarith
    have hop_le : P.toSSBRPSolution.finalOper v ≤ I.stationInitOper v := by exact_mod_cast hop_le_r
    have hi_cap := hI.stationInit_le_cap v
    omega

/-- Under `∀ v, I.stationTarget v + I.stationInitDam v ≤ I.stationCap v` on a well-posed instance,
`IsCapRepairedFeasible` and `IsRepairedFeasible` are equivalent. -/
theorem isCapRepairedFeasible_iff_isRepairedFeasible_of_target_add_dam_le
    {V L : Type*} [Fintype V] {I : SSBRPInstance V L} (hI : I.IsWellPosed)
    {activeFleet : Finset L} {route : L → VehicleRoute V}
    {P : LoadingPlan I activeFleet route}
    (htarg : ∀ v : V, I.stationTarget v + I.stationInitDam v ≤ I.stationCap v) :
    P.IsCapRepairedFeasible ↔ P.IsRepairedFeasible := by
  rw [isCapRepairedFeasible_iff]
  refine ⟨fun h ↦ h.1, fun hP ↦ ⟨hP, (isStationCapSafe_iff P).mpr fun v ↦ ?_⟩⟩
  rw [isRepairedFeasible_iff] at hP
  have hst := (isStationBounded_iff P).mp hP.2.2.1
  have hzero := (isZeroOnBalancedAndUndamaged_iff P).mp hP.2.2.2.2.1
  have hdom := (isRepairedDomain_iff P).mp hP.2.2.2.2.2
  have hdam_nn : 0 ≤ P.nodeDamMove (some v) := by
    rw [nodeDamMove_def]
    refine Finset.sum_nonneg fun l hl ↦ Finset.sum_nonneg fun i hi ↦ ?_
    by_cases hv : v ∈ I.damagedStations
    · exact hdom.2.2.1 l hl v hv i hi
    · exact le_of_eq (hzero.2 l hl v hv i hi).symm
  have hdam_le : (I.stationInitDam v : ℝ) - P.nodeDamMove (some v) ≤ I.stationInitDam v := by
    have : (0 : ℝ) ≤ P.nodeDamMove (some v) := by exact_mod_cast hdam_nn
    linarith
  rcases lt_trichotomy (I.initImbalance v) 0 with hd | hd | hd
  · have hv_def : v ∈ I.deficitStations := (SSBRPInstance.mem_deficitStations_iff _ _).mpr hd
    have hb := hst.2.1 v hv_def
    rw [SSBRPInstance.initImbalance_def] at hb
    push_cast at hb
    have ht : (I.stationTarget v : ℝ) + I.stationInitDam v ≤ I.stationCap v := by
      exact_mod_cast htarg v
    linarith
  · have hv_bal : v ∈ I.balancedStations := (SSBRPInstance.mem_balancedStations_iff _ _).mpr hd
    have hop0 : P.nodeOperMove (some v) = 0 := by
      rw [nodeOperMove_def]
      exact Finset.sum_eq_zero fun l hl ↦
        Finset.sum_eq_zero fun i hi ↦ hzero.1 l hl v hv_bal i hi
    have hi_cap : (I.stationInitOper v : ℝ) + I.stationInitDam v ≤ I.stationCap v := by
      exact_mod_cast hI.stationInit_le_cap v
    linarith
  · have hv_sur : v ∈ I.surplusStations := (SSBRPInstance.mem_surplusStations_iff _ _).mpr hd
    have hop_nn : 0 ≤ P.nodeOperMove (some v) := by
      rw [nodeOperMove_def]
      refine Finset.sum_nonneg fun l hl ↦ Finset.sum_nonneg fun i hi ↦ ?_
      obtain ⟨n, hn⟩ := hdom.1 l hl v hv_sur i hi
      rw [hn]; exact Nat.cast_nonneg n
    have hi_cap : (I.stationInitOper v : ℝ) + I.stationInitDam v ≤ I.stationCap v := by
      exact_mod_cast hI.stationInit_le_cap v
    linarith

private def capViolationInstance : SSBRPInstance (Fin 3) (Fin 2) where
  travelTime := sampleTravelTime
  depotCap := 30
  depotInitOper := 6
  stationCap := fun
    | ⟨0, _⟩ => 12
    | ⟨1, _⟩ => 10
    | ⟨2, _⟩ => 12
  stationInitOper := fun
    | ⟨0, _⟩ => 8
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 2
  stationInitDam := fun
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 5
    | ⟨2, _⟩ => 0
  stationTarget := fun
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 8
    | ⟨2, _⟩ => 8
  stationWeight := fun _ ↦ 1
  vehicleCap := fun
    | ⟨0, _⟩ => 6
    | ⟨1, _⟩ => 3
  maxTime := 20
  weightImbalance := 1
  weightDamaged := 1
  weightTime := 1

private def capViolationRoutes : Fin 2 → VehicleRoute (Fin 3)
  | ⟨0, _⟩ => ⟨[none, some 1, some 0, some 2, none]⟩
  | ⟨1, _⟩ => ⟨[none, none]⟩

private def capViolationOper0 : Fin 5 → ℝ
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => -6
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => -6
  | ⟨4, _⟩ => 0

private def capViolationPlan :
    LoadingPlan capViolationInstance Finset.univ capViolationRoutes where
  depotReserved := fun
    | ⟨0, _⟩ => 6
    | ⟨1, _⟩ => 0
  operMove := fun
    | ⟨0, _⟩ => capViolationOper0
    | ⟨1, _⟩ => fun _ ↦ 0
  damMove := fun _ _ ↦ 0

private lemma fin5_Iic_cases :
    Finset.Iic (0 : Fin 5) = {0} ∧
    Finset.Iic (1 : Fin 5) = {0, 1} ∧
    Finset.Iic (2 : Fin 5) = {0, 1, 2} ∧
    Finset.Iic (3 : Fin 5) = {0, 1, 2, 3} ∧
    Finset.Iic (4 : Fin 5) = {0, 1, 2, 3, 4} := by
  decide

private lemma capViolationInstance_classes :
    capViolationInstance.surplusStations = {0} ∧
    capViolationInstance.deficitStations = {1, 2} ∧
    capViolationInstance.balancedStations = ∅ ∧
    capViolationInstance.damagedStations = {1} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨v, hv⟩; rw [SSBRPInstance.mem_surplusStations_iff, Finset.mem_singleton, Fin.ext_iff]
    interval_cases v <;> simp [capViolationInstance, SSBRPInstance.initImbalance_def]
  · ext ⟨v, hv⟩
    rw [SSBRPInstance.mem_deficitStations_iff, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.ext_iff]
    interval_cases v <;> simp [capViolationInstance, SSBRPInstance.initImbalance_def]
  · ext ⟨v, hv⟩; rw [SSBRPInstance.mem_balancedStations_iff]
    interval_cases v <;> simp [capViolationInstance, SSBRPInstance.initImbalance_def]
  · ext ⟨v, hv⟩; rw [SSBRPInstance.mem_damagedStations_iff, Finset.mem_singleton, Fin.ext_iff]
    interval_cases v <;> simp [capViolationInstance]

private lemma capViolationRoutes0_visits :
    (capViolationRoutes 0).visitIndices none = {⟨0, by decide⟩, ⟨4, by decide⟩} ∧
    (capViolationRoutes 0).visitIndices (some 0) = {⟨2, by decide⟩} ∧
    (capViolationRoutes 0).visitIndices (some 1) = {⟨1, by decide⟩} ∧
    (capViolationRoutes 0).visitIndices (some 2) = {⟨3, by decide⟩} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨i, hi⟩; rw [VehicleRoute.mem_visitIndices_iff]
    have : i < 5 := hi; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    interval_cases i <;> simp [capViolationRoutes]
  · ext ⟨i, hi⟩; rw [VehicleRoute.mem_visitIndices_iff]
    have : i < 5 := hi; simp only [Finset.mem_singleton, Fin.ext_iff]
    interval_cases i <;> simp [capViolationRoutes]
  · ext ⟨i, hi⟩; rw [VehicleRoute.mem_visitIndices_iff]
    have : i < 5 := hi; simp only [Finset.mem_singleton, Fin.ext_iff]
    interval_cases i <;> simp [capViolationRoutes]
  · ext ⟨i, hi⟩; rw [VehicleRoute.mem_visitIndices_iff]
    have : i < 5 := hi; simp only [Finset.mem_singleton, Fin.ext_iff]
    interval_cases i <;> simp [capViolationRoutes]

private lemma capViolationRoutes1_visits (v : Fin 3) :
    (capViolationRoutes 1).visitIndices (some v) = ∅ := by
  ext ⟨i, hi⟩; rw [VehicleRoute.mem_visitIndices_iff]
  have : i < 2 := hi; simp only [Finset.notMem_empty, iff_false]
  interval_cases i <;> simp [capViolationRoutes]

private lemma capViolationPlan_isRepairedFeasible : capViolationPlan.IsRepairedFeasible := by
  rw [isRepairedFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isVehicleBounded_iff]
    intro l _
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
    · refine ⟨fun ⟨j, hj⟩ _ ↦ ?_, fun _ ↦ ?_⟩
      · have hj5 : j < 5 := hj
        rw [leavingOperLoad_def, leavingDamLoad_def]
        have hd0 : (∑ i ∈ Finset.Iic (⟨j, hj⟩ : Fin (capViolationRoutes 0).stops.length),
            capViolationPlan.damMove 0 i) = 0 := by simp [capViolationPlan]
        rw [hd0, Int.cast_zero, add_zero]
        change (∑ i ∈ Finset.Iic (⟨j, hj5⟩ : Fin 5), capViolationOper0 i) ≤ 6 ∧
          0 ≤ ∑ i ∈ Finset.Iic (⟨j, hj5⟩ : Fin 5), capViolationOper0 i
        interval_cases j
        · change (∑ i ∈ Finset.Iic (0 : Fin 5), capViolationOper0 i) ≤ 6 ∧
            0 ≤ ∑ i ∈ Finset.Iic (0 : Fin 5), capViolationOper0 i
          rw [fin5_Iic_cases.1]; norm_num [capViolationOper0]
        · change (∑ i ∈ Finset.Iic (1 : Fin 5), capViolationOper0 i) ≤ 6 ∧
            0 ≤ ∑ i ∈ Finset.Iic (1 : Fin 5), capViolationOper0 i
          rw [fin5_Iic_cases.2.1]; norm_num [capViolationOper0]
        · change (∑ i ∈ Finset.Iic (2 : Fin 5), capViolationOper0 i) ≤ 6 ∧
            0 ≤ ∑ i ∈ Finset.Iic (2 : Fin 5), capViolationOper0 i
          rw [fin5_Iic_cases.2.2.1]; norm_num [capViolationOper0]
        · change (∑ i ∈ Finset.Iic (3 : Fin 5), capViolationOper0 i) ≤ 6 ∧
            0 ≤ ∑ i ∈ Finset.Iic (3 : Fin 5), capViolationOper0 i
          rw [fin5_Iic_cases.2.2.2.1]; norm_num [capViolationOper0]
        · change (∑ i ∈ Finset.Iic (4 : Fin 5), capViolationOper0 i) ≤ 6 ∧
            0 ≤ ∑ i ∈ Finset.Iic (4 : Fin 5), capViolationOper0 i
          rw [fin5_Iic_cases.2.2.2.2]; norm_num [capViolationOper0]
      · change capViolationOper0 ⟨4, by decide⟩ =
          - ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ i.1 < 4), capViolationOper0 i
        rw [show Finset.univ.filter (fun i : Fin 5 ↦ i.1 < 4) = {0, 1, 2, 3} by decide]
        norm_num [capViolationOper0]
    · refine ⟨fun _ _ ↦ ?_, fun _ ↦ by simp [capViolationPlan]⟩
      simp only [leavingOperLoad_def, leavingDamLoad_def, capViolationPlan, Finset.sum_const_zero,
        Int.cast_zero, add_zero]
      exact ⟨by norm_num [capViolationInstance], le_rfl⟩
  · rw [isDamagedZeroAtDepot_iff]; intro _ _ _ _; simp [leavingDamLoad_def, capViolationPlan]
  · rw [isStationBounded_iff]
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_,
      fun _ _ ↦ by simp [nodeDamMove_def, capViolationPlan, capViolationInstance]⟩
    · rw [capViolationInstance_classes.1, Finset.mem_singleton] at hv; subst hv
      rw [nodeOperMove_def, Fin.sum_univ_two, capViolationRoutes0_visits.2.1,
        capViolationRoutes1_visits 0, Finset.sum_singleton, Finset.sum_empty]
      norm_num [capViolationPlan, capViolationOper0, capViolationInstance,
        SSBRPInstance.initImbalance_def]
    · rw [capViolationInstance_classes.2.1, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · rw [nodeOperMove_def, Fin.sum_univ_two, capViolationRoutes0_visits.2.2.1,
          capViolationRoutes1_visits 1, Finset.sum_singleton, Finset.sum_empty]
        norm_num [capViolationPlan, capViolationOper0, capViolationInstance,
          SSBRPInstance.initImbalance_def]
      · rw [nodeOperMove_def, Fin.sum_univ_two, capViolationRoutes0_visits.2.2.2,
          capViolationRoutes1_visits 2, Finset.sum_singleton, Finset.sum_empty]
        norm_num [capViolationPlan, capViolationOper0, capViolationInstance,
          SSBRPInstance.initImbalance_def]
  · rw [isDepotBounded_iff]
    refine ⟨by decide, fun l _ ⟨j, hj_lt⟩ hj ↦ ?_⟩
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
    · rw [capViolationRoutes0_visits.1] at hj ⊢
      have : j < 5 := hj_lt
      interval_cases j
      · have hf : (({⟨0, by decide⟩, ⟨4, by decide⟩} :
            Finset (Fin (capViolationRoutes 0).stops.length)).filter fun i ↦ i.1 < 0) = ∅ := by
          ext i; simp
        rw [hf]; norm_num [capViolationPlan, capViolationOper0]
      · simp [Fin.ext_iff] at hj
      · simp [Fin.ext_iff] at hj
      · simp [Fin.ext_iff] at hj
      · have hf : (({⟨0, by decide⟩, ⟨4, by decide⟩} :
            Finset (Fin (capViolationRoutes 0).stops.length)).filter fun i ↦ i.1 < 4) =
            {⟨0, by decide⟩} := by
          ext ⟨i, _⟩
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hf, Finset.sum_singleton]; norm_num [capViolationPlan, capViolationOper0]
    · simp [capViolationPlan]
  · rw [isZeroOnBalancedAndUndamaged_iff]
    refine ⟨fun _ _ v hv _ _ ↦ ?_, fun _ _ _ _ _ _ ↦ rfl⟩
    rw [capViolationInstance_classes.2.2.1] at hv; simp at hv
  · rw [isRepairedDomain_iff]
    refine ⟨fun l _ v hv i hi ↦ ?_, fun l _ v hv i hi ↦ ?_,
      fun _ _ _ _ _ _ ↦ by simp [capViolationPlan],
      fun _ _ _ _ ↦ by simp [capViolationPlan],
      fun l _ ⟨i, hi_lt⟩ _ ↦ ?_⟩
    · rw [capViolationInstance_classes.1, Finset.mem_singleton] at hv; subst hv
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [capViolationRoutes0_visits.2.1, Finset.mem_singleton] at hi; rw [hi]
        exact ⟨6, by norm_num [capViolationPlan, capViolationOper0]⟩
      · rw [capViolationRoutes1_visits 0] at hi; simp at hi
    · rw [capViolationInstance_classes.2.1, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rcases hv with rfl | rfl
        · rw [capViolationRoutes0_visits.2.2.1, Finset.mem_singleton] at hi; rw [hi]
          exact ⟨6, by norm_num [capViolationPlan, capViolationOper0]⟩
        · rw [capViolationRoutes0_visits.2.2.2, Finset.mem_singleton] at hi; rw [hi]
          exact ⟨6, by norm_num [capViolationPlan, capViolationOper0]⟩
      · rw [capViolationRoutes1_visits v] at hi; simp at hi
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · have : i < 5 := hi_lt
        interval_cases i
        · exact ⟨6, by norm_num [capViolationPlan, capViolationOper0]⟩
        · exact ⟨-6, by norm_num [capViolationPlan, capViolationOper0]⟩
        · exact ⟨6, by norm_num [capViolationPlan, capViolationOper0]⟩
        · exact ⟨-6, by norm_num [capViolationPlan, capViolationOper0]⟩
        · exact ⟨0, by norm_num [capViolationPlan, capViolationOper0]⟩
      · exact ⟨0, by simp [capViolationPlan]⟩

private lemma capViolationPlan_obj_and_global_min :
    capViolationPlan.loadingObjective = 5 ∧
    ∀ Q : LoadingPlan capViolationInstance Finset.univ capViolationRoutes,
      Q.IsRepairedFeasible → capViolationPlan.loadingObjective ≤ Q.loadingObjective := by
  have hcls := capViolationInstance_classes
  let idx0 : Fin (capViolationRoutes 0).stops.length := ⟨0, by decide⟩
  let idx1 : Fin (capViolationRoutes 0).stops.length := ⟨1, by decide⟩
  let idx2 : Fin (capViolationRoutes 0).stops.length := ⟨2, by decide⟩
  let idx3 : Fin (capViolationRoutes 0).stops.length := ⟨3, by decide⟩
  have heval : ∀ Q : LoadingPlan capViolationInstance Finset.univ capViolationRoutes,
      Q.loadingObjective = 23 + Q.operMove 0 idx1 - Q.operMove 0 idx2 +
        Q.operMove 0 idx3 - (Q.damMove 0 idx1 : ℝ) := by
    intro Q
    have h0 : Q.nodeOperMove (some 0) = Q.operMove 0 idx2 := by
      rw [nodeOperMove_def, Fin.sum_univ_two, capViolationRoutes0_visits.2.1,
        capViolationRoutes1_visits 0, Finset.sum_singleton, Finset.sum_empty, add_zero]
    have h1 : Q.nodeOperMove (some 1) = Q.operMove 0 idx1 := by
      rw [nodeOperMove_def, Fin.sum_univ_two, capViolationRoutes0_visits.2.2.1,
        capViolationRoutes1_visits 1, Finset.sum_singleton, Finset.sum_empty, add_zero]
    have h2 : Q.nodeOperMove (some 2) = Q.operMove 0 idx3 := by
      rw [nodeOperMove_def, Fin.sum_univ_two, capViolationRoutes0_visits.2.2.2,
        capViolationRoutes1_visits 2, Finset.sum_singleton, Finset.sum_empty, add_zero]
    have hd1 : Q.nodeDamMove (some 1) = Q.damMove 0 idx1 := by
      rw [nodeDamMove_def, Fin.sum_univ_two, capViolationRoutes0_visits.2.2.1,
        capViolationRoutes1_visits 1, Finset.sum_singleton, Finset.sum_empty, add_zero]
    rw [loadingObjective_def, hcls.1, hcls.2.1, hcls.2.2.2,
      Finset.sum_singleton, Finset.sum_pair (by decide), Finset.sum_singleton, h0, h1, h2, hd1]
    have hd_vals : (capViolationInstance.initImbalance 0 : ℝ) = 6 ∧
        (capViolationInstance.initImbalance 1 : ℝ) = -6 ∧
        (capViolationInstance.initImbalance 2 : ℝ) = -6 ∧
        (capViolationInstance.stationInitDam 1 : ℝ) = 5 := by
      norm_num [capViolationInstance, SSBRPInstance.initImbalance_def]
    linarith [hd_vals.1, hd_vals.2.1, hd_vals.2.2.1, hd_vals.2.2.2]
  have hP_obj : capViolationPlan.loadingObjective = 5 := by
    rw [heval]; norm_num [capViolationPlan, capViolationOper0, idx1, idx2, idx3]
  refine ⟨hP_obj, fun Q hQ ↦ ?_⟩
  rw [hP_obj, heval Q]
  rw [isRepairedFeasible_iff] at hQ
  have hvb := (isVehicleBounded_iff Q).mp hQ.1 0 (Finset.mem_univ 0)
  have hdam0 := (isDamagedZeroAtDepot_iff Q).mp hQ.2.1 0 (Finset.mem_univ 0)
  have hdep := (isDepotBounded_iff Q).mp hQ.2.2.2.1
  have hzero := (isZeroOnBalancedAndUndamaged_iff Q).mp hQ.2.2.2.2.1
  have hx0_le : Q.operMove 0 idx0 ≤ 6 := by
    have hb := hdep.2 0 (Finset.mem_univ 0) idx0
      (by rw [capViolationRoutes0_visits.1]; simp [idx0])
    have hf : ((capViolationRoutes 0).visitIndices none |>.filter fun i ↦ i.1 < idx0.1) = ∅ := by
      ext i; simp [idx0]
    rw [hf, Finset.sum_empty, sub_zero] at hb
    have hres : (Q.depotReserved 0 : ℝ) ≤ 6 := by
      have hsum := hdep.1
      rw [Fin.sum_univ_two] at hsum
      have : Q.depotReserved 0 ≤ 6 := by dsimp [capViolationInstance] at hsum; omega
      exact_mod_cast this
    linarith
  have hj1 := (hvb.1 idx1 (by decide : idx1.1 < 4)).2
  have hj2 := (hvb.1 idx2 (by decide : idx2.1 < 4)).1
  have hj3 := (hvb.1 idx3 (by decide : idx3.1 < 4)).2
  have hIic0 : Finset.Iic idx0 = {idx0} := by
    ext ⟨i, _⟩; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, idx0]
    omega
  have hIic1 : Finset.Iic idx1 = {idx0, idx1} := by
    ext ⟨i, _⟩; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton,
      Fin.le_def, Fin.ext_iff, idx0, idx1]; omega
  have hIic2 : Finset.Iic idx2 = {idx0, idx1, idx2} := by
    ext ⟨i, _⟩; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton,
      Fin.le_def, Fin.ext_iff, idx0, idx1, idx2]; omega
  have hIic3 : Finset.Iic idx3 = {idx0, idx1, idx2, idx3} := by
    ext ⟨i, _⟩; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton,
      Fin.le_def, Fin.ext_iff, idx0, idx1, idx2, idx3]; omega
  have hy0 : Q.damMove 0 idx0 = 0 := by
    have hd := hdam0 idx0 (by rw [capViolationRoutes0_visits.1]; simp [idx0])
    rwa [leavingDamLoad_def, hIic0, Finset.sum_singleton] at hd
  have hy2 : Q.damMove 0 idx2 = 0 := by
    apply hzero.2 0 (Finset.mem_univ 0) 0 (by rw [hcls.2.2.2]; decide)
    rw [capViolationRoutes0_visits.2.1]; simp [idx2]
  rw [leavingOperLoad_def, hIic1, Finset.sum_pair (by decide)] at hj1
  rw [leavingOperLoad_def, leavingDamLoad_def, hIic2,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), hy0, hy2] at hj2
  rw [leavingOperLoad_def, hIic3,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at hj3
  have hst := (isStationBounded_iff Q).mp hQ.2.2.1
  have hx3_ge : -6 ≤ Q.operMove 0 idx3 := by
    have hb := hst.2.1 2 (by rw [hcls.2.1]; decide)
    have h2 : Q.nodeOperMove (some 2) = Q.operMove 0 idx3 := by
      rw [nodeOperMove_def, Fin.sum_univ_two, capViolationRoutes0_visits.2.2.2,
        capViolationRoutes1_visits 2, Finset.sum_singleton, Finset.sum_empty, add_zero]
    rw [h2] at hb
    have hd2 : (capViolationInstance.initImbalance 2 : ℝ) = -6 := by
      norm_num [capViolationInstance, SSBRPInstance.initImbalance_def]
    linarith
  have hj2' : Q.operMove 0 idx0 + (Q.operMove 0 idx1 + Q.operMove 0 idx2) +
      (Q.damMove 0 idx1 : ℝ) ≤ 6 := by
    simpa [capViolationInstance] using hj2
  linarith

/-- Global-minimizer dock-capacity counterexample for `IsRepairedFeasible`: on a well-posed
3-station, heterogeneous 2-vehicle instance (`Fin 3`, `Fin 2`, capacities `6` and `3`, strictly
positive off-diagonal travel times `sampleTravelTime`) and closed time-feasible routes, there
exists an `IsRepairedFeasible` plan `P` that **globally minimizes** `loadingObjective` over all
`IsRepairedFeasible` plans along `route`, yet violates post-repositioning dock capacity at station
`1` (`finalOper 1 + finalDam 1 = 13 > 10 = stationCap 1`). -/
theorem exists_stationCap_violation_of_isRepairedFeasible :
    ∃ (I : SSBRPInstance (Fin 3) (Fin 2)) (route : Fin 2 → VehicleRoute (Fin 3))
      (P : LoadingPlan I Finset.univ route),
      I.IsWellPosed ∧
      (∀ u w : Option (Fin 3), u ≠ w → 0 < I.travelTime u w) ∧
      I.vehicleCap 0 ≠ I.vehicleCap 1 ∧
      (∀ l : Fin 2, (route l).IsClosed ∧ (route l).travelTime I ≤ I.maxTime) ∧
      P.IsRepairedFeasible ∧
      (∀ Q : LoadingPlan I Finset.univ route,
        Q.IsRepairedFeasible → P.loadingObjective ≤ Q.loadingObjective) ∧
      (I.stationCap 1 : ℤ) < P.toSSBRPSolution.finalOper 1 + P.toSSBRPSolution.finalDam 1 := by
  have hwp := sampleInstance_isWellPosed
  have hI : capViolationInstance.IsWellPosed := by
    refine ⟨hwp.1, hwp.2.1, by decide, ?_, ?_, ?_, fun _ ↦ by norm_num [capViolationInstance],
      ?_, by norm_num [capViolationInstance], by norm_num [capViolationInstance],
      by norm_num [capViolationInstance], by norm_num [capViolationInstance]⟩
    · rintro ⟨v, hv⟩; interval_cases v <;> norm_num [capViolationInstance]
    · rintro ⟨v, hv⟩; interval_cases v <;> norm_num [capViolationInstance]
    · rintro ⟨v, hv⟩; interval_cases v <;> norm_num [capViolationInstance]
    · rintro ⟨l, hl⟩; interval_cases l <;> norm_num [capViolationInstance]
  have hrt : ∀ l : Fin 2,
      (capViolationRoutes l).IsClosed ∧
        (capViolationRoutes l).travelTime capViolationInstance ≤ capViolationInstance.maxTime := by
    rintro ⟨l, hl⟩
    interval_cases l
    · refine ⟨⟨by simp [capViolationRoutes], rfl, rfl⟩, ?_⟩
      change (capViolationRoutes 0).travelTime capViolationInstance ≤ capViolationInstance.maxTime
      simp only [VehicleRoute.travelTime_def, capViolationRoutes, listTravelTime_cons_cons,
        listTravelTime_singleton, capViolationInstance, sampleTravelTime_none_one,
        sampleTravelTime_one_zero, sampleTravelTime_zero_two, sampleTravelTime_two_none]
      norm_num
    · refine ⟨⟨by simp [capViolationRoutes], rfl, rfl⟩, ?_⟩
      change (capViolationRoutes 1).travelTime capViolationInstance ≤ capViolationInstance.maxTime
      simp only [VehicleRoute.travelTime_def, capViolationRoutes, listTravelTime_cons_cons,
        listTravelTime_singleton, capViolationInstance, sampleTravelTime_none_none]
      norm_num
  refine ⟨capViolationInstance, capViolationRoutes, capViolationPlan, hI,
    fun u w h ↦ sampleInstance_travelTime_pos h, by decide, hrt,
    capViolationPlan_isRepairedFeasible, capViolationPlan_obj_and_global_min.2, ?_⟩
  have hnod1 : capViolationPlan.nodeOperMove (some 1) = -6 := by
    rw [nodeOperMove_def, Fin.sum_univ_two, capViolationRoutes0_visits.2.2.1,
      capViolationRoutes1_visits 1, Finset.sum_singleton, Finset.sum_empty]
    norm_num [capViolationPlan, capViolationOper0]
  have hop_r : (capViolationPlan.toSSBRPSolution.finalOper 1 : ℝ) = 8 := by
    rw [SSBRPSolution.finalOper_def, Int.cast_sub, Int.cast_natCast,
      toSSBRPSolution_sum_totalNodeOper capViolationPlan_isRepairedFeasible (some 1), hnod1]
    norm_num [capViolationInstance]
  have hop_z : capViolationPlan.toSSBRPSolution.finalOper 1 = 8 := by exact_mod_cast hop_r
  have hdam_z : capViolationPlan.toSSBRPSolution.finalDam 1 = 5 := by
    rw [SSBRPSolution.finalDam_def, toSSBRPSolution_sum_totalNodeDam (P := capViolationPlan)
      (some 1)]
    simp [nodeDamMove_def, capViolationPlan, capViolationInstance]
  rw [hop_z, hdam_z]
  decide

end LoadingPlan

end Papers.arxiv_2407_17635
