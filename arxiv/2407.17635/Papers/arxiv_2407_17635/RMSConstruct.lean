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

public import Papers.arxiv_2407_17635.LoadingExamples
public import Papers.arxiv_2407_17635.RMSLoop

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fleet-Level Phase I RMS Construction (`arXiv:2407.17635v1`)

Formalization of the outer `FOR ALL l ∈ L` sequential fleet loop of Algorithm 2 in Section
`\label{sec:Randomized_Multi-Start_Algorithm}` of Julio-Mario Daza-Escorcia and David
Álvarez-Martínez (`arXiv:2407.17635v1`, `MIC2024-JMD.tex`), lifting the per-vehicle inner loop
`RMSState.rmsVehicleLoop` (`RMSLoop.lean`) to complete fleet route profiles
`rmsRoutes`, repaired Phase II loading plans `rmsLoadingPlan`, and globally feasible
`SSBRPSolution`s `rmsConstruct`:

1. **Sequential outer fleet fold (`FOR ALL l ∈ L`, Algorithm `\label{alg.RMS}`)**:
   folds `RMSState.rmsVehicleLoop` sequentially across the fleet while threading updated station
   imbalances `\bar{d}_v`, station damaged counts `\bar{a}_v`, and remaining depot operative stock
   `\bar{p}^l_0` from vehicle to vehicle (`rmsFleetFold`, `rmsFleetFold_nil`, `rmsFleetFold_cons`).
2. **Unconditional route and repaired-loading feasibility**:
   for every well-posed instance `I.IsWellPosed`, `rmsRoutes` consists of closed, time-feasible
   tours (`rmsRoutes_feasible`, `rmsConstruct_isRouteFeasible`), `rmsLoadingPlan` satisfies
   `LoadingPlan.IsRepairedFeasible` (`rmsLoadingPlan_isRepairedFeasible`), and its Phase II
   objective equals the terminal residual station $\ell^1$ imbalance plus unremoved damaged bikes
   (`rmsLoadingPlan_loadingObjective_eq`).
3. **Global `SSBRPSolution` feasibility**:
   under the dock-capacity condition `∀ v, I.stationTarget v + I.stationInitDam v ≤ I.stationCap v`
   (matching `README.md#formalization-notes` Item 3), `rmsLoadingPlan` satisfies
   `LoadingPlan.IsCapRepairedFeasible`
   (`rmsLoadingPlan_isCapRepairedFeasible`) and `rmsConstruct` satisfies `SSBRPSolution.IsFeasible`
   (`rmsConstruct_isFeasible`). Concrete verification on `sampleInstance` is in
   `Papers.arxiv_2407_17635.RMSExamples`.

## Main declarations

- **Sequential fleet fold & Phase I constructors**:
  `Papers.arxiv_2407_17635.rmsFleetFold`, `Papers.arxiv_2407_17635.rmsFleetFold_nil`,
  `Papers.arxiv_2407_17635.rmsFleetFold_cons`,
  `Papers.arxiv_2407_17635.rmsVehicleStates`, `Papers.arxiv_2407_17635.rmsRoutes`,
  `Papers.arxiv_2407_17635.rmsLoadingPlan`,
  `Papers.arxiv_2407_17635.rmsConstruct`, `Papers.arxiv_2407_17635.rmsConstruct_route`.
- **Route, loading-plan, and global solution feasibility**:
  `Papers.arxiv_2407_17635.rmsRoutes_feasible`,
  `Papers.arxiv_2407_17635.rmsConstruct_isRouteFeasible`,
  `Papers.arxiv_2407_17635.rmsLoadingPlan_isRepairedFeasible`,
  `Papers.arxiv_2407_17635.rmsLoadingPlan_loadingObjective_eq`,
  `Papers.arxiv_2407_17635.rmsLoadingPlan_isCapRepairedFeasible`,
  `Papers.arxiv_2407_17635.rmsConstruct_isFeasible`.

## Source correspondence

Corresponds to `MIC2024-JMD.tex` (`arXiv:2407.17635v1`),
Section `\label{sec:Randomized_Multi-Start_Algorithm}`, Algorithm `\label{alg.RMS}`:
outer `FOR ALL l ∈ L` loop, sequential residual threading across vehicles, route closing, and
Phase I solution output $\mathcal{S}'$.

## Formalization Notes

See `README.md#formalization-notes` Item 3 for the post-repositioning station dock-capacity
condition `∀ v, I.stationTarget v + I.stationInitDam v ≤ I.stationCap v` in
`rmsLoadingPlan_isCapRepairedFeasible` and `rmsConstruct_isFeasible`.
-/

@[expose] public section

namespace Papers.arxiv_2407_17635

section CloseRouteIdentities

private lemma closeRoute_stops_getElem_lt {V L : Type*} {I : SSBRPInstance V L}
    (s : RMSState I) (i : Fin s.closeRoute.stops.length) (hi : i.1 < s.partialStops.length) :
    s.closeRoute.stops[i] = s.partialStops[i.1]'hi := by
  have h1 : s.closeRoute.stops[i] = (s.partialStops ++ [none])[i.1] := rfl
  rw [h1, List.getElem_append_left hi]

private lemma closeRoute_stops_getElem_last {V L : Type*} {I : SSBRPInstance V L}
    (s : RMSState I) (i : Fin s.closeRoute.stops.length) (hi : i.1 = s.partialStops.length) :
    s.closeRoute.stops[i] = none := by
  have h1 : s.closeRoute.stops[i] = (s.partialStops ++ [none])[i.1] := rfl
  rw [h1, List.getElem_append_right (by omega)]
  simp [hi]

private lemma closeRoute_mem_visitIndices_some {V L : Type*} {I : SSBRPInstance V L}
    (s : RMSState I) {v : V} {i : Fin s.closeRoute.stops.length}
    (hi : i ∈ s.closeRoute.visitIndices (some v)) :
    i.1 < s.partialStops.length ∧ s.partialStops[i.1]? = some (some v) := by
  rw [VehicleRoute.mem_visitIndices_iff] at hi
  have hin : i.1 < s.partialStops.length := by
    by_contra hge
    have hi_eq : i.1 = s.partialStops.length := by
      have hi_lt : i.1 < s.partialStops.length + 1 := by simpa using i.isLt
      omega
    have hnone : s.closeRoute.stops[i] = none := closeRoute_stops_getElem_last s i hi_eq
    rw [hnone] at hi; cases hi
  refine ⟨hin, ?_⟩
  rw [List.getElem?_eq_getElem hin]
  have hi' : (s.partialStops ++ [none])[i.1]'(by simp; omega) = some v := hi
  rw [List.getElem_append_left hin] at hi'
  exact congrArg some hi'

private lemma closeRoute_visitIndices_sum_oper {V L : Type*} {I : SSBRPInstance V L}
    (s : RMSState I) (hlen : s.partialOper.length = s.partialStops.length) (v : V) :
    (∑ i ∈ s.closeRoute.visitIndices (some v),
        ((s.partialOper ++ [-(s.vehOper : ℤ)]).getD i.1 0 : ℝ)) =
      (RMSState.listNodeSum s.partialStops s.partialOper (some v) : ℝ) := by
  classical
  let n := s.partialStops.length
  have hlen_c : s.closeRoute.stops.length = n + 1 := by simp [n]
  rw [RMSState.listNodeSum_def]
  push_cast
  have hsub : s.closeRoute.visitIndices (some v) =
      Finset.univ.filter (fun i : Fin s.closeRoute.stops.length ↦
        i.1 < n ∧ s.closeRoute.stops[i] = some v) := by
    ext i
    simp only [VehicleRoute.mem_visitIndices_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hst ↦ ⟨?_, hst⟩, fun h ↦ h.2⟩
    by_contra hge
    have hi_eq : i.1 = n := by have := i.isLt; omega
    have hnone : s.closeRoute.stops[i] = none := closeRoute_stops_getElem_last s i hi_eq
    rw [hnone] at hst
    cases hst
  rw [hsub]
  have hf : (∑ i : Fin n,
      if s.partialStops[i] = some v then (s.partialOper.getD i.1 0 : ℝ) else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s.partialStops[i] = some v),
        (s.partialOper.getD i.1 0 : ℝ) := (Finset.sum_filter _ _).symm
  rw [hf]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_ ?_
  · intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hin, hst⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (closeRoute_stops_getElem_lt s i hin).symm.trans hst
  · intro i _ j _ hij
    exact Fin.ext (by simpa [Fin.ext_iff] using hij)
  · intro b hb
    have hst := (Finset.mem_filter.mp hb).2
    refine ⟨⟨b.1, by have := b.isLt; omega⟩, ?_, by ext; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨b.isLt, (closeRoute_stops_getElem_lt s ⟨b.1, by have := b.isLt; omega⟩ b.isLt).trans hst⟩
  · intro i hi
    have hin := (Finset.mem_filter.mp hi).2.1
    have hin_op : i.1 < s.partialOper.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hin_op]

private lemma closeRoute_visitIndices_sum_dam {V L : Type*} {I : SSBRPInstance V L}
    (s : RMSState I) (hlen : s.partialDam.length = s.partialStops.length) (v : V) :
    (∑ i ∈ s.closeRoute.visitIndices (some v),
        (s.partialDam ++ [-(s.vehDam : ℤ)]).getD i.1 0) =
      RMSState.listNodeSum s.partialStops s.partialDam (some v) := by
  classical
  let n := s.partialStops.length
  have hlen_c : s.closeRoute.stops.length = n + 1 := by simp [n]
  rw [RMSState.listNodeSum_def]
  have hsub : s.closeRoute.visitIndices (some v) =
      Finset.univ.filter (fun i : Fin s.closeRoute.stops.length ↦
        i.1 < n ∧ s.closeRoute.stops[i] = some v) := by
    ext i
    simp only [VehicleRoute.mem_visitIndices_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hst ↦ ⟨?_, hst⟩, fun h ↦ h.2⟩
    by_contra hge
    have hi_eq : i.1 = n := by have := i.isLt; omega
    have hnone : s.closeRoute.stops[i] = none := closeRoute_stops_getElem_last s i hi_eq
    rw [hnone] at hst
    cases hst
  rw [hsub]
  have hf : (∑ i : Fin n,
      if s.partialStops[i] = some v then s.partialDam.getD i.1 0 else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s.partialStops[i] = some v),
        s.partialDam.getD i.1 0 := (Finset.sum_filter _ _).symm
  rw [hf]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_ ?_
  · intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hin, hst⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (closeRoute_stops_getElem_lt s i hin).symm.trans hst
  · intro i _ j _ hij
    exact Fin.ext (by simpa [Fin.ext_iff] using hij)
  · intro b hb
    have hst := (Finset.mem_filter.mp hb).2
    refine ⟨⟨b.1, by have := b.isLt; omega⟩, ?_, by ext; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨b.isLt, (closeRoute_stops_getElem_lt s ⟨b.1, by have := b.isLt; omega⟩ b.isLt).trans hst⟩
  · intro i hi
    have hin := (Finset.mem_filter.mp hi).2.1
    have hin_dm : i.1 < s.partialDam.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hin_dm]

private lemma closeRoute_depot_prefix_sum {V L : Type*} {I : SSBRPInstance V L}
    (s : RMSState I) (hlen : s.partialOper.length = s.partialStops.length)
    {m : ℕ} (hm : m ≤ s.partialStops.length) :
    (∑ i ∈ (s.closeRoute.visitIndices none).filter (fun i ↦ i.1 < m),
        ((s.partialOper ++ [-(s.vehOper : ℤ)]).getD i.1 0 : ℝ)) =
      (RMSState.depotPrefixSum s.partialStops s.partialOper m : ℝ) := by
  let n := s.partialStops.length
  have hlen_c : s.closeRoute.stops.length = n + 1 := by simp [n]
  rw [RMSState.depotPrefixSum_def]
  push_cast
  have hf : (∑ i : Fin n,
      if i.1 < m ∧ s.partialStops[i] = none then (s.partialOper.getD i.1 0 : ℝ) else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m ∧ s.partialStops[i] = none),
        (s.partialOper.getD i.1 0 : ℝ) := (Finset.sum_filter _ _).symm
  rw [hf]
  refine Finset.sum_bij
    (fun i hi ↦ ⟨i.1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hm⟩) ?_ ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hvis, him⟩
    have hin : i.1 < n := lt_of_lt_of_le him hm
    rw [VehicleRoute.mem_visitIndices_iff] at hvis
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨him, (closeRoute_stops_getElem_lt s i hin).symm.trans hvis⟩
  · intro i _ j _ hij
    exact Fin.ext (by simpa [Fin.ext_iff] using hij)
  · intro b hb
    rcases (Finset.mem_filter.mp hb).2 with ⟨hbm, hst⟩
    have hlt_c : b.1 < s.closeRoute.stops.length := by have := b.isLt; omega
    refine ⟨⟨b.1, hlt_c⟩, ?_, by ext; simp⟩
    simp only [Finset.mem_filter, VehicleRoute.mem_visitIndices_iff]
    exact ⟨(closeRoute_stops_getElem_lt s ⟨b.1, hlt_c⟩ b.isLt).trans hst, hbm⟩
  · intro i hi
    have hin : i.1 < s.partialOper.length := by
      have := (Finset.mem_filter.mp hi).2; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hin]

private lemma list_take_sum_eq_sum_range_getD (xs : List ℤ) :
    ∀ k ≤ xs.length, (xs.take k).sum = ∑ i ∈ Finset.range k, xs.getD i 0 := by
  intro k hk
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons a tail =>
      simp only [List.take_succ_cons, List.sum_cons, Finset.sum_range_succ']
      rw [ih tail (by simpa using hk)]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      ring

private lemma sum_Iic_getD_eq_take_sum {xs : List ℤ} {m : ℕ} (hlen : xs.length = m)
    (j : Fin m) :
    (∑ i ∈ Finset.Iic j, xs.getD i.1 0) = (xs.take (j.1 + 1)).sum := by
  have hj := j.isLt
  rw [list_take_sum_eq_sum_range_getD xs (j.1 + 1) (by omega)]
  refine Finset.sum_bij (fun i _ ↦ i.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hi)))
  · intro b hb
    have hb_lt : b < m := lt_of_lt_of_le (Finset.mem_range.mp hb) (by omega)
    exact ⟨⟨b, hb_lt⟩,
      Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hb))), rfl⟩

private lemma init_station_bounds {V L : Type*} {I : SSBRPInstance V L} :
    ∀ v : V,
      (0 < I.initImbalance v → 0 ≤ I.initImbalance v ∧ I.initImbalance v ≤ I.initImbalance v) ∧
      (I.initImbalance v = 0 → I.initImbalance v = 0) ∧
      (I.initImbalance v < 0 → I.initImbalance v ≤ I.initImbalance v ∧ I.initImbalance v ≤ 0) ∧
      I.stationInitDam v ≤ I.stationInitDam v ∧
      0 ≤ I.initImbalance v + (I.stationTarget v : ℤ) := by
  intro v
  refine ⟨fun h ↦ ⟨h.le, le_rfl⟩, id, fun h ↦ ⟨le_rfl, h.le⟩, le_rfl, ?_⟩
  rw [SSBRPInstance.initImbalance_def]
  omega

end CloseRouteIdentities

/-! ### Sequential Outer `FOR ALL l ∈ L` Loop of Algorithm 2 -/

section FleetFold

variable {V L : Type*} [Fintype V]

/-- Sequential fold over an explicit vehicle list `vehs : List L`: runs `RMSState.rmsVehicleLoop`
for each vehicle `l` from current residuals `(curImb, curDam, curDepot)`, records the terminal
`RMSState I` for `l`, and passes the updated residuals to the remaining vehicles. -/
noncomputable def rmsFleetFold (I : SSBRPInstance V L) (theta mu : ℝ) (eps : L → ℕ → ℝ)
    (choices : L → ℕ → Option V) :
    List L → (V → ℤ) → (V → ℕ) → ℕ → (L → RMSState I) × (V → ℤ) × (V → ℕ) × ℕ
  | [], curImb, curDam, curDepot =>
      (fun l ↦ RMSState.init I l curImb curDam curDepot, curImb, curDam, curDepot)
  | l :: rest, curImb, curDam, curDepot =>
      let sEnd := RMSState.rmsVehicleLoop theta mu (eps l) (choices l) 0
        (RMSState.init I l curImb curDam curDepot)
      let res := rmsFleetFold I theta mu eps choices rest
        sEnd.remImbalance sEnd.remDamaged sEnd.remDepotOper
      (fun l' ↦ by classical exact if l' = l then sEnd else res.1 l', res.2)

/-- Base equation for `rmsFleetFold` on `[]`. -/
@[simp, grind =]
theorem rmsFleetFold_nil (I : SSBRPInstance V L) (theta mu : ℝ) (eps : L → ℕ → ℝ)
    (choices : L → ℕ → Option V) (curImb : V → ℤ) (curDam : V → ℕ) (curDepot : ℕ) :
    rmsFleetFold I theta mu eps choices [] curImb curDam curDepot =
      (fun l ↦ RMSState.init I l curImb curDam curDepot, curImb, curDam, curDepot) := rfl

/-- Step equation for `rmsFleetFold` on `l :: rest`. -/
theorem rmsFleetFold_cons [DecidableEq L] (I : SSBRPInstance V L) (theta mu : ℝ)
    (eps : L → ℕ → ℝ) (choices : L → ℕ → Option V) (l : L) (rest : List L)
    (curImb : V → ℤ) (curDam : V → ℕ) (curDepot : ℕ) :
    rmsFleetFold I theta mu eps choices (l :: rest) curImb curDam curDepot =
      let sEnd := RMSState.rmsVehicleLoop theta mu (eps l) (choices l) 0
        (RMSState.init I l curImb curDam curDepot)
      let res := rmsFleetFold I theta mu eps choices rest
        sEnd.remImbalance sEnd.remDamaged sEnd.remDepotOper
      (fun l' ↦ if l' = l then sEnd else res.1 l', res.2) := by
  simp only [rmsFleetFold]
  exact Prod.ext (funext fun l' ↦ by dsimp only; split_ifs <;> rfl) rfl

private lemma rmsFleetFold_invariant [DecidableEq L] {I : SSBRPInstance V L} (hI : I.IsWellPosed)
    (theta mu : ℝ) (eps : L → ℕ → ℝ) (choices : L → ℕ → Option V) :
    ∀ (vehs : List L), vehs.Nodup →
      ∀ (curImb : V → ℤ) (curDam : V → ℕ) (curDepot : ℕ),
      (∀ v : V,
        (0 < I.initImbalance v → 0 ≤ curImb v ∧ curImb v ≤ I.initImbalance v) ∧
        (I.initImbalance v = 0 → curImb v = 0) ∧
        (I.initImbalance v < 0 → I.initImbalance v ≤ curImb v ∧ curImb v ≤ 0) ∧
        curDam v ≤ I.stationInitDam v ∧
        0 ≤ curImb v + (I.stationTarget v : ℤ)) →
      let out := rmsFleetFold I theta mu eps choices vehs curImb curDam curDepot
      (∀ l : L,
        (out.1 l).vehicle = l ∧
        ∃ im dm dp, RMSState.IsConsistentLoading im dm dp (out.1 l)) ∧
      (∀ l : L, l ∉ vehs →
        (out.1 l).depotUsed = 0 ∧
        (∀ v : V,
          RMSState.listNodeSum (out.1 l).partialStops (out.1 l).partialOper (some v) = 0 ∧
          RMSState.listNodeSum (out.1 l).partialStops (out.1 l).partialDam (some v) = 0)) ∧
      (∑ l ∈ vehs.toFinset, (out.1 l).depotUsed) + out.2.2.2 = curDepot ∧
      (∀ v : V,
        out.2.1 v = curImb v -
          ∑ l ∈ vehs.toFinset,
            RMSState.listNodeSum (out.1 l).partialStops (out.1 l).partialOper (some v) ∧
        (out.2.2.1 v : ℤ) = (curDam v : ℤ) -
          ∑ l ∈ vehs.toFinset,
            RMSState.listNodeSum (out.1 l).partialStops (out.1 l).partialDam (some v)) ∧
      (∀ v : V,
        (0 < I.initImbalance v → 0 ≤ out.2.1 v ∧ out.2.1 v ≤ I.initImbalance v) ∧
        (I.initImbalance v = 0 → out.2.1 v = 0) ∧
        (I.initImbalance v < 0 → I.initImbalance v ≤ out.2.1 v ∧ out.2.1 v ≤ 0) ∧
        out.2.2.1 v ≤ I.stationInitDam v ∧
        0 ≤ out.2.1 v + (I.stationTarget v : ℤ))
  | [], _, curImb, curDam, curDepot, hstat => by
    dsimp only
    rw [rmsFleetFold_nil]
    dsimp only
    refine ⟨fun l ↦ ⟨by rw [RMSState.init_def], curImb, curDam, curDepot,
        RMSState.isConsistentLoading_init hI l curImb curDam curDepot hstat⟩,
      fun l _ ↦ ⟨by rw [RMSState.init_def], fun v ↦ ⟨?_, ?_⟩⟩,
      by simp, fun _ ↦ ⟨by simp, by simp⟩, hstat⟩
    · classical rw [RMSState.init_def, RMSState.listNodeSum_def]; simp
    · classical rw [RMSState.init_def, RMSState.listNodeSum_def]; simp
  | l :: rest, hnodup, curImb, curDam, curDepot, hstat => by
    rcases List.nodup_cons.mp hnodup with ⟨hl_not_mem, hnodup_rest⟩
    let sInit := RMSState.init I l curImb curDam curDepot
    have hsInit : RMSState.IsConsistentLoading curImb curDam curDepot sInit :=
      RMSState.isConsistentLoading_init hI l curImb curDam curDepot hstat
    let sEnd := RMSState.rmsVehicleLoop theta mu (eps l) (choices l) 0 sInit
    obtain ⟨hveh_l, hsEnd, _⟩ :=
      RMSState.rmsVehicleLoop_isConsistentLoading hI theta mu (eps l) (choices l) 0 hsInit
    have hveh_init : sInit.vehicle = l := by dsimp [sInit]; rw [RMSState.init_def]
    rw [hveh_init] at hveh_l
    have hstat_end := (RMSState.isConsistentLoading_iff _ _ _ sEnd).mp hsEnd
      |>.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hdep_end := (RMSState.isConsistentLoading_iff _ _ _ sEnd).mp hsEnd
      |>.2.2.2.2.2.2.2.2.2.2.1
    have hrem_end := (RMSState.isConsistentLoading_iff _ _ _ sEnd).mp hsEnd
      |>.2.2.2.2.2.2.2.2.2.2.2.1
    have ih := rmsFleetFold_invariant hI theta mu eps choices rest hnodup_rest
      sEnd.remImbalance sEnd.remDamaged sEnd.remDepotOper hstat_end
    rcases ih with ⟨hveh_rest, hout_not, hdep_rest, hrem_rest, hstat_out⟩
    dsimp only
    rw [rmsFleetFold_cons]
    dsimp only
    have hl_notin_fs : l ∉ rest.toFinset := by simpa using hl_not_mem
    refine ⟨?_, ?_, ?_, ?_, hstat_out⟩
    · intro l'
      by_cases heq : l' = l
      · subst heq
        simp only [↓reduceIte]
        exact ⟨hveh_l, curImb, curDam, curDepot, hsEnd⟩
      · simp only [heq, ↓reduceIte]
        exact hveh_rest l'
    · intro l' hl'
      have hne : l' ≠ l := fun h ↦ hl' (by simp [h])
      have hnot_rest : l' ∉ rest := fun h ↦ hl' (by simp [h])
      simp only [hne, ↓reduceIte]
      exact hout_not l' hnot_rest
    · rw [List.toFinset_cons, Finset.sum_insert hl_notin_fs]
      simp only [↓reduceIte]
      have hsum_eq : (∑ x ∈ rest.toFinset,
          (if x = l then sEnd else
            (rmsFleetFold I theta mu eps choices rest
              sEnd.remImbalance sEnd.remDamaged sEnd.remDepotOper).1 x).depotUsed) =
          ∑ x ∈ rest.toFinset,
            ((rmsFleetFold I theta mu eps choices rest
              sEnd.remImbalance sEnd.remDamaged sEnd.remDepotOper).1 x).depotUsed :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hne : x ≠ l := fun h ↦ hl_notin_fs (h ▸ hx)
          simp [hne]
      rw [hsum_eq, add_assoc, hdep_rest]
      exact hdep_end
    · intro v
      rw [List.toFinset_cons, Finset.sum_insert hl_notin_fs, Finset.sum_insert hl_notin_fs]
      simp only [↓reduceIte]
      have hsum_op : (∑ x ∈ rest.toFinset,
          RMSState.listNodeSum
            (if x = l then sEnd else
              (rmsFleetFold I theta mu eps choices rest
                sEnd.remImbalance sEnd.remDamaged sEnd.remDepotOper).1 x).partialStops
            (if x = l then sEnd else
              (rmsFleetFold I theta mu eps choices rest
                sEnd.remImbalance sEnd.remDamaged sEnd.remDepotOper).1 x).partialOper (some v)) =
          ∑ x ∈ rest.toFinset,
            RMSState.listNodeSum
              ((rmsFleetFold I theta mu eps choices rest
                sEnd.remImbalance sEnd.remDamaged sEnd.remDepotOper).1 x).partialStops
              ((rmsFleetFold I theta mu eps choices rest
                sEnd.remImbalance sEnd.remDamaged sEnd.remDepotOper).1 x).partialOper (some v) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hne : x ≠ l := fun h ↦ hl_notin_fs (h ▸ hx)
          simp [hne]
      have hsum_dm : (∑ x ∈ rest.toFinset,
          RMSState.listNodeSum
            (if x = l then sEnd else
              (rmsFleetFold I theta mu eps choices rest
                sEnd.remImbalance sEnd.remDamaged sEnd.remDepotOper).1 x).partialStops
            (if x = l then sEnd else
              (rmsFleetFold I theta mu eps choices rest
                sEnd.remImbalance sEnd.remDamaged sEnd.remDepotOper).1 x).partialDam (some v)) =
          ∑ x ∈ rest.toFinset,
            RMSState.listNodeSum
              ((rmsFleetFold I theta mu eps choices rest
                sEnd.remImbalance sEnd.remDamaged sEnd.remDepotOper).1 x).partialStops
              ((rmsFleetFold I theta mu eps choices rest
                sEnd.remImbalance sEnd.remDamaged sEnd.remDepotOper).1 x).partialDam (some v) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hne : x ≠ l := fun h ↦ hl_notin_fs (h ▸ hx)
          simp [hne]
      rw [hsum_op, hsum_dm, (hrem_rest v).1, (hrem_rest v).2]
      have h1 := (hrem_end v).1
      have h2 := (hrem_end v).2
      change _ ∧ _
      dsimp only [sEnd, sInit] at h1 h2
      rw [h1, h2]
      exact ⟨by ring, by ring⟩

end FleetFold

section FleetConstruction

variable {V L : Type*} [Fintype V] [Fintype L]

/-- Terminal `RMSState I` per vehicle produced by Algorithm 2's outer `FOR ALL l ∈ L` loop over
`(Finset.univ : Finset L).toList`. -/
noncomputable def rmsVehicleStates (I : SSBRPInstance V L) (theta mu : ℝ)
    (eps : L → ℕ → ℝ) (choices : L → ℕ → Option V) : L → RMSState I :=
  (rmsFleetFold I theta mu eps choices (Finset.univ : Finset L).toList
    I.initImbalance I.stationInitDam I.depotInitOper).1

/-- Fleet route profile `L → VehicleRoute V` constructed by Phase I (`Algorithm 2`). -/
noncomputable def rmsRoutes (I : SSBRPInstance V L) (theta mu : ℝ)
    (eps : L → ℕ → ℝ) (choices : L → ℕ → Option V) (l : L) : VehicleRoute V :=
  (rmsVehicleStates I theta mu eps choices l).closeRoute

/-- Phase II `LoadingPlan` induced directly by Algorithm 2's closed loading instructions and
per-vehicle reserved depot withdrawals `depotUsed`. -/
noncomputable def rmsLoadingPlan (I : SSBRPInstance V L) (theta mu : ℝ)
    (eps : L → ℕ → ℝ) (choices : L → ℕ → Option V) :
    LoadingPlan I Finset.univ (rmsRoutes I theta mu eps choices) where
  depotReserved l := (rmsVehicleStates I theta mu eps choices l).depotUsed
  operMove l i := ((rmsVehicleStates I theta mu eps choices l).closeLoading.oper i : ℝ)
  damMove l i := (rmsVehicleStates I theta mu eps choices l).closeLoading.dam i

/-- Full `SSBRPSolution I` output $\mathcal{S}'$ of Algorithm 2. -/
noncomputable def rmsConstruct (I : SSBRPInstance V L) (theta mu : ℝ)
    (eps : L → ℕ → ℝ) (choices : L → ℕ → Option V) : SSBRPSolution I :=
  (rmsLoadingPlan I theta mu eps choices).toSSBRPSolution

/-- `rmsConstruct` has route profile `rmsRoutes`. -/
@[simp, grind =]
theorem rmsConstruct_route (I : SSBRPInstance V L) (theta mu : ℝ)
    (eps : L → ℕ → ℝ) (choices : L → ℕ → Option V) :
    (rmsConstruct I theta mu eps choices).route = rmsRoutes I theta mu eps choices :=
  LoadingPlan.toSSBRPSolution_route_univ _

/-- Every vehicle route produced by `rmsRoutes` on a well-posed instance is closed and satisfies
the travel-time limit `I.maxTime`. -/
theorem rmsRoutes_feasible {I : SSBRPInstance V L} (hI : I.IsWellPosed)
    (theta mu : ℝ) (eps : L → ℕ → ℝ) (choices : L → ℕ → Option V) (l : L) :
    (rmsRoutes I theta mu eps choices l).IsClosed ∧
    (rmsRoutes I theta mu eps choices l).travelTime I ≤ I.maxTime := by
  classical
  have hinv := rmsFleetFold_invariant hI theta mu eps choices
    (Finset.univ : Finset L).toList (Finset.nodup_toList _)
    I.initImbalance I.stationInitDam I.depotInitOper init_station_bounds
  obtain ⟨_, _, _, _, hs⟩ := hinv.1 l
  exact RMSState.closeRoute_isClosed_and_feasible hs.1

/-- `rmsConstruct` is unconditionally route-feasible (`IsRouteFeasible`) on every well-posed
instance. -/
theorem rmsConstruct_isRouteFeasible {I : SSBRPInstance V L} (hI : I.IsWellPosed)
    (theta mu : ℝ) (eps : L → ℕ → ℝ) (choices : L → ℕ → Option V) :
    (rmsConstruct I theta mu eps choices).IsRouteFeasible := by
  rw [SSBRPSolution.isRouteFeasible_iff, rmsConstruct_route]
  exact rmsRoutes_feasible hI theta mu eps choices

private lemma rmsLoadingPlan_nodeMove_eq {I : SSBRPInstance V L} (hI : I.IsWellPosed)
    (theta mu : ℝ) (eps : L → ℕ → ℝ) (choices : L → ℕ → Option V) (v : V) :
    let out := rmsFleetFold I theta mu eps choices (Finset.univ : Finset L).toList
      I.initImbalance I.stationInitDam I.depotInitOper
    (rmsLoadingPlan I theta mu eps choices).nodeOperMove (some v) =
      ((I.initImbalance v - out.2.1 v : ℤ) : ℝ) ∧
    (rmsLoadingPlan I theta mu eps choices).nodeDamMove (some v) =
      (I.stationInitDam v : ℤ) - (out.2.2.1 v : ℤ) := by
  classical
  let out := rmsFleetFold I theta mu eps choices (Finset.univ : Finset L).toList
    I.initImbalance I.stationInitDam I.depotInitOper
  have hinv := rmsFleetFold_invariant hI theta mu eps choices
    (Finset.univ : Finset L).toList (Finset.nodup_toList _)
    I.initImbalance I.stationInitDam I.depotInitOper init_station_bounds
  rcases hinv with ⟨hveh, _, _, hrem_tot, _⟩
  have htoFin : (Finset.univ : Finset L).toList.toFinset = Finset.univ := Finset.toList_toFinset _
  rw [htoFin] at hrem_tot
  let P := rmsLoadingPlan I theta mu eps choices
  refine ⟨?_, ?_⟩
  · rw [LoadingPlan.nodeOperMove_def]
    have hsum : (∑ l ∈ (Finset.univ : Finset L),
        ∑ i ∈ (rmsRoutes I theta mu eps choices l).visitIndices (some v), P.operMove l i) =
        ∑ l ∈ (Finset.univ : Finset L),
          (RMSState.listNodeSum (out.1 l).partialStops (out.1 l).partialOper (some v) : ℝ) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      obtain ⟨_, _, _, _, hs⟩ := hveh l
      exact closeRoute_visitIndices_sum_oper (out.1 l) hs.2.1 v
    rw [hsum, (hrem_tot v).1]
    push_cast; ring
  · rw [LoadingPlan.nodeDamMove_def]
    have hsum : (∑ l ∈ (Finset.univ : Finset L),
        ∑ i ∈ (rmsRoutes I theta mu eps choices l).visitIndices (some v), P.damMove l i) =
        ∑ l ∈ (Finset.univ : Finset L),
          RMSState.listNodeSum (out.1 l).partialStops (out.1 l).partialDam (some v) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      obtain ⟨_, _, _, _, hs⟩ := hveh l
      exact closeRoute_visitIndices_sum_dam (out.1 l) hs.2.2.1 v
    rw [hsum, (hrem_tot v).2]
    ring

/-- `rmsLoadingPlan` unconditionally satisfies `LoadingPlan.IsRepairedFeasible` on every well-posed
instance. -/
theorem rmsLoadingPlan_isRepairedFeasible {I : SSBRPInstance V L} (hI : I.IsWellPosed)
    (theta mu : ℝ) (eps : L → ℕ → ℝ) (choices : L → ℕ → Option V) :
    (rmsLoadingPlan I theta mu eps choices).IsRepairedFeasible := by
  classical
  let out := rmsFleetFold I theta mu eps choices (Finset.univ : Finset L).toList
    I.initImbalance I.stationInitDam I.depotInitOper
  have hinv := rmsFleetFold_invariant hI theta mu eps choices
    (Finset.univ : Finset L).toList (Finset.nodup_toList _)
    I.initImbalance I.stationInitDam I.depotInitOper init_station_bounds
  rcases hinv with ⟨hveh, _, hdep_tot, hrem_tot, hstat_out⟩
  have htoFin : (Finset.univ : Finset L).toList.toFinset = Finset.univ := Finset.toList_toFinset _
  rw [htoFin] at hdep_tot hrem_tot
  let P := rmsLoadingPlan I theta mu eps choices
  rw [LoadingPlan.isRepairedFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsVehicleBounded
    rw [LoadingPlan.isVehicleBounded_iff]
    intro l _
    let s := out.1 l
    have hrt : rmsRoutes I theta mu eps choices l = s.closeRoute := rfl
    obtain ⟨hvl, _, _, _, hs⟩ := hveh l
    change s.vehicle = l at hvl
    rcases (RMSState.isConsistentLoading_iff _ _ _ s).mp hs with
      ⟨hval, hlen_op, hlen_dm, _, _, hpref, _, _, hsum_op, _, _, _, _, _⟩
    let n := s.partialStops.length
    have hlen_c : (rmsRoutes I theta mu eps choices l).stops.length = n + 1 := by
      rw [hrt]; simp [n]
    have hlen_op' : (s.partialOper ++ [-(s.vehOper : ℤ)]).length =
        (rmsRoutes I theta mu eps choices l).stops.length := by
      rw [hrt]; simp [hlen_op]
    have hlen_dm' : (s.partialDam ++ [-(s.vehDam : ℤ)]).length =
        (rmsRoutes I theta mu eps choices l).stops.length := by
      rw [hrt]; simp [hlen_dm]
    refine ⟨fun j hj ↦ ?_, fun hpos ↦ ?_⟩
    · have hjn : j.1 < n := by omega
      have hp := hpref j.1 hjn
      have hop_eq : P.leavingOperLoad l j = ((s.partialOper.take (j.1 + 1)).sum : ℝ) := by
        rw [LoadingPlan.leavingOperLoad_def]
        have h1 : (∑ i ∈ Finset.Iic j, P.operMove l i) =
            ((∑ i ∈ Finset.Iic j, (s.partialOper ++ [-(s.vehOper : ℤ)]).getD i.1 0 : ℤ) : ℝ) := by
          push_cast; rfl
        rw [h1, sum_Iic_getD_eq_take_sum hlen_op' j,
          List.take_append_of_le_length (by omega : j.1 + 1 ≤ s.partialOper.length)]
      have hdm_eq : P.leavingDamLoad l j = (s.partialDam.take (j.1 + 1)).sum := by
        rw [LoadingPlan.leavingDamLoad_def]
        exact (sum_Iic_getD_eq_take_sum hlen_dm' j).trans
          (by rw [List.take_append_of_le_length (by omega : j.1 + 1 ≤ s.partialDam.length)])
      rw [hop_eq, hdm_eq]
      have hcap_z : (s.partialOper.take (j.1 + 1)).sum + (s.partialDam.take (j.1 + 1)).sum ≤
          I.vehicleCap l := by simpa [hvl] using hp.2.2.1
      exact ⟨by exact_mod_cast hcap_z, by exact_mod_cast hp.1⟩
    · have hlast_eq : P.operMove l ⟨(rmsRoutes I theta mu eps choices l).stops.length - 1,
          Nat.sub_lt hpos zero_lt_one⟩ = -(s.vehOper : ℝ) := by
        change (((s.partialOper ++ [-(s.vehOper : ℤ)]).getD
          ((rmsRoutes I theta mu eps choices l).stops.length - 1) 0 : ℤ) : ℝ) = _
        have hidx : (rmsRoutes I theta mu eps choices l).stops.length - 1 =
            s.partialOper.length := by omega
        rw [hidx]
        simp [List.getD_eq_getElem?_getD]
      have hn_pos : 0 < n := by
        rcases (RMSState.isValidState_iff s).mp hval with ⟨hhead, _⟩
        exact List.length_pos_of_ne_nil (fun h ↦ by rw [h] at hhead; simp at hhead)
      have hpref_sum : (∑ i ∈ Finset.univ.filter
          (fun i : Fin (rmsRoutes I theta mu eps choices l).stops.length ↦
            i.1 < (rmsRoutes I theta mu eps choices l).stops.length - 1), P.operMove l i) =
          (s.vehOper : ℝ) := by
        have hsub : Finset.univ.filter
            (fun i : Fin (rmsRoutes I theta mu eps choices l).stops.length ↦
              i.1 < (rmsRoutes I theta mu eps choices l).stops.length - 1) =
            Finset.Iic ⟨n - 1, by omega⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
          omega
        rw [hsub]
        have h1 : (∑ i ∈ Finset.Iic (⟨n - 1, by omega⟩ :
              Fin (rmsRoutes I theta mu eps choices l).stops.length), P.operMove l i) =
            ((∑ i ∈ Finset.Iic (⟨n - 1, by omega⟩ :
              Fin (rmsRoutes I theta mu eps choices l).stops.length),
              (s.partialOper ++ [-(s.vehOper : ℤ)]).getD i.1 0 : ℤ) : ℝ) := by
          push_cast; rfl
        rw [h1, sum_Iic_getD_eq_take_sum hlen_op',
          show n - 1 + 1 = s.partialOper.length by omega,
          List.take_append_of_le_length le_rfl, List.take_length, hsum_op]
        simp
      rw [hlast_eq, hpref_sum]
  · -- IsDamagedZeroAtDepot
    rw [LoadingPlan.isDamagedZeroAtDepot_iff]
    intro l _ j hj
    let s := out.1 l
    let n := s.partialStops.length
    have hrt : rmsRoutes I theta mu eps choices l = s.closeRoute := rfl
    have hrt_len : (rmsRoutes I theta mu eps choices l).stops.length = n + 1 := by
      have := congrArg (fun r : VehicleRoute V ↦ r.stops.length) hrt
      simpa [n] using this
    obtain ⟨_, _, _, _, hs⟩ := hveh l
    rcases (RMSState.isConsistentLoading_iff _ _ _ s).mp hs with
      ⟨_, _, hlen_dm, _, _, hpref, _, _, _, hsum_dm, _, _, _, _⟩
    have hlen_dm' : (s.partialDam ++ [-(s.vehDam : ℤ)]).length =
        (rmsRoutes I theta mu eps choices l).stops.length := by
      rw [hrt]; simp [hlen_dm]
    rw [LoadingPlan.leavingDamLoad_def]
    change (∑ i ∈ Finset.Iic j, (s.partialDam ++ [-(s.vehDam : ℤ)]).getD i.1 0) = 0
    rw [sum_Iic_getD_eq_take_sum hlen_dm' j]
    by_cases hjn : j.1 < n
    · rw [List.take_append_of_le_length (by omega : j.1 + 1 ≤ s.partialDam.length)]
      rw [VehicleRoute.mem_visitIndices_iff] at hj
      have hst : s.partialStops[j.1]? = some none := by
        rw [List.getElem?_eq_getElem hjn]
        have hj' : (s.partialStops ++ [none])[j.1]'(by simp; omega) = none := by
          simpa [hrt] using hj
        rw [List.getElem_append_left hjn] at hj'
        exact congrArg some hj'
      exact ((hpref j.1 hjn).2.2.2.2 hst).1
    · have hjeq : j.1 = n := by
        have hj_lt : j.1 < n + 1 := hrt_len ▸ j.isLt
        omega
      rw [hjeq, List.take_of_length_le (by simp [hlen_dm, n]), List.sum_append,
        List.sum_singleton, hsum_dm, add_neg_cancel]
  · -- IsStationBounded
    rw [LoadingPlan.isStationBounded_iff]
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun v _ ↦ ?_⟩
    · rw [SSBRPInstance.mem_surplusStations_iff] at hv
      rw [(rmsLoadingPlan_nodeMove_eq hI theta mu eps choices v).1]; push_cast
      have h0 : (0 : ℝ) ≤ out.2.1 v := by exact_mod_cast ((hstat_out v).1 hv).1
      linarith
    · rw [SSBRPInstance.mem_deficitStations_iff] at hv
      rw [(rmsLoadingPlan_nodeMove_eq hI theta mu eps choices v).1]; push_cast
      have h0 : (out.2.1 v : ℝ) ≤ 0 := by exact_mod_cast ((hstat_out v).2.2.1 hv).2
      linarith
    · rw [(rmsLoadingPlan_nodeMove_eq hI theta mu eps choices v).2]; omega
  · -- IsDepotBounded
    rw [LoadingPlan.isDepotBounded_iff]
    refine ⟨?_, fun l _ j hj ↦ ?_⟩
    · change ∑ l ∈ Finset.univ, (out.1 l).depotUsed ≤ _
      have hdep_tot' : (∑ l ∈ Finset.univ, (out.1 l).depotUsed) + out.2.2.2 =
          I.depotInitOper := hdep_tot
      omega
    · let s := out.1 l
      have hrt : rmsRoutes I theta mu eps choices l = s.closeRoute := rfl
      have hrt_len : (rmsRoutes I theta mu eps choices l).stops.length =
          s.partialStops.length + 1 := by
        have := congrArg (fun r : VehicleRoute V ↦ r.stops.length) hrt
        simpa using this
      obtain ⟨_, _, _, _, hs⟩ := hveh l
      rcases (RMSState.isConsistentLoading_iff _ _ _ s).mp hs with
        ⟨_, hlen_op, _, hlast_lt, hlast_st, hpref, hdep_last, hno_after, _, _, _, _, _, _⟩
      let n := s.partialStops.length
      by_cases hjn : j.1 < n
      · have hp_eq : (∑ i ∈ ((rmsRoutes I theta mu eps choices l).visitIndices none).filter
              (fun i ↦ i.1 < j.1), P.operMove l i) =
            (RMSState.depotPrefixSum s.partialStops s.partialOper j.1 : ℝ) := by
          exact closeRoute_depot_prefix_sum s hlen_op (le_of_lt hjn)
        rw [VehicleRoute.mem_visitIndices_iff] at hj
        have hst : s.partialStops[j.1]? = some none := by
          rw [List.getElem?_eq_getElem hjn]
          have hj' : (s.partialStops ++ [none])[j.1]'(by simp; omega) = none := by
            simpa [hrt] using hj
          rw [List.getElem_append_left hjn] at hj'
          exact congrArg some hj'
        have hdep_j := ((hpref j.1 hjn).2.2.2.2 hst).2.2
        have hget : P.operMove l j = (s.partialOper.getD j.1 0 : ℝ) := by
          change (((s.partialOper ++ [-(s.vehOper : ℤ)]).getD j.1 0 : ℤ) : ℝ) = _
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : j.1 < s.partialOper.length)]
        rw [hp_eq, hget]
        have hreal : (RMSState.depotPrefixSum s.partialStops s.partialOper j.1 : ℝ) +
            (s.partialOper.getD j.1 0 : ℝ) ≤ (s.depotUsed : ℝ) := by exact_mod_cast hdep_j
        change _ ≤ (s.depotUsed : ℝ) - _; linarith
      · have hjeq : j.1 = n := by
          have hj_lt : j.1 < n + 1 := hrt_len ▸ j.isLt
          omega
        have hp_eq : (∑ i ∈ ((rmsRoutes I theta mu eps choices l).visitIndices none).filter
              (fun i ↦ i.1 < j.1), P.operMove l i) =
            (RMSState.depotPrefixSum s.partialStops s.partialOper n : ℝ) := by
          have hf : ((rmsRoutes I theta mu eps choices l).visitIndices none).filter
              (fun i ↦ i.1 < j.1) =
              ((rmsRoutes I theta mu eps choices l).visitIndices none).filter
                (fun i ↦ i.1 < n) := by
            ext i; simp [hjeq]
          rw [hf]
          exact closeRoute_depot_prefix_sum s hlen_op le_rfl
        have htot_eq :
            RMSState.depotPrefixSum s.partialStops s.partialOper n = (s.depotUsed : ℤ) := by
          rw [RMSState.depotPrefixSum_eq_sum_upto s.partialStops s.partialOper
            hlast_lt hlast_st hno_after]
          exact hdep_last
        have hget : P.operMove l j = -(s.vehOper : ℝ) := by
          change (((s.partialOper ++ [-(s.vehOper : ℤ)]).getD j.1 0 : ℤ) : ℝ) = _
          rw [hjeq, show n = s.partialOper.length from hlen_op.symm]
          simp [List.getD_eq_getElem?_getD]
        rw [hp_eq, htot_eq, hget]
        change -(s.vehOper : ℝ) ≤ (s.depotUsed : ℝ) - ((s.depotUsed : ℤ) : ℝ)
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) s.vehOper]
  · -- IsZeroOnBalancedAndUndamaged
    rw [LoadingPlan.isZeroOnBalancedAndUndamaged_iff]
    refine ⟨fun l _ v hv i hi ↦ ?_, fun l _ v hv i hi ↦ ?_⟩
    · let s := out.1 l
      obtain ⟨_, _, _, _, hs⟩ := hveh l
      rcases (RMSState.isConsistentLoading_iff _ _ _ s).mp hs with
        ⟨_, hlen_op, _, _, _, _, _, _, _, _, _, _, hsigns, _⟩
      obtain ⟨hin, hst⟩ := closeRoute_mem_visitIndices_some s hi
      have hz := (hsigns i.1 v hin hst).2.1 ((SSBRPInstance.mem_balancedStations_iff _ _).mp hv)
      change (((s.partialOper ++ [-(s.vehOper : ℤ)]).getD i.1 0 : ℤ) : ℝ) = 0
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : i.1 < s.partialOper.length),
        show s.partialOper[i.1]?.getD 0 = 0 by simpa [List.getD_eq_getElem?_getD] using hz]
    · let s := out.1 l
      obtain ⟨_, _, _, _, hs⟩ := hveh l
      rcases (RMSState.isConsistentLoading_iff _ _ _ s).mp hs with
        ⟨_, _, hlen_dm, _, _, _, _, _, _, _, _, _, hsigns, _⟩
      obtain ⟨hin, hst⟩ := closeRoute_mem_visitIndices_some s hi
      have ha0 : I.stationInitDam v = 0 := by
        rw [SSBRPInstance.mem_damagedStations_iff] at hv; omega
      have hz := (hsigns i.1 v hin hst).2.2.2.2 ha0
      change (s.partialDam ++ [-(s.vehDam : ℤ)]).getD i.1 0 = 0
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : i.1 < s.partialDam.length),
        show s.partialDam[i.1]?.getD 0 = 0 by simpa [List.getD_eq_getElem?_getD] using hz]
  · -- IsRepairedDomain
    rw [LoadingPlan.isRepairedDomain_iff]
    refine ⟨fun l _ v hv i hi ↦ ?_, fun l _ v hv i hi ↦ ?_,
      fun l _ v hv i hi ↦ ?_, fun l _ i hi ↦ ?_, fun l _ i _ ↦ ?_⟩
    · let s := out.1 l
      obtain ⟨_, _, _, _, hs⟩ := hveh l
      rcases (RMSState.isConsistentLoading_iff _ _ _ s).mp hs with
        ⟨_, hlen_op, _, _, _, _, _, _, _, _, _, _, hsigns, _⟩
      obtain ⟨hin, hst⟩ := closeRoute_mem_visitIndices_some s hi
      have hnn := (hsigns i.1 v hin hst).1 ((SSBRPInstance.mem_surplusStations_iff _ _).mp hv)
      refine ⟨(s.partialOper.getD i.1 0).toNat, ?_⟩
      have hget : P.operMove l i = (s.partialOper.getD i.1 0 : ℝ) := by
        change (((s.partialOper ++ [-(s.vehOper : ℤ)]).getD i.1 0 : ℤ) : ℝ) = _
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : i.1 < s.partialOper.length)]
      rw [hget]
      have hz : ((s.partialOper.getD i.1 0).toNat : ℤ) = s.partialOper.getD i.1 0 :=
        Int.toNat_of_nonneg hnn
      exact_mod_cast hz.symm
    · let s := out.1 l
      obtain ⟨_, _, _, _, hs⟩ := hveh l
      rcases (RMSState.isConsistentLoading_iff _ _ _ s).mp hs with
        ⟨_, hlen_op, _, _, _, _, _, _, _, _, _, _, hsigns, _⟩
      obtain ⟨hin, hst⟩ := closeRoute_mem_visitIndices_some s hi
      have hnp := (hsigns i.1 v hin hst).2.2.1 ((SSBRPInstance.mem_deficitStations_iff _ _).mp hv)
      refine ⟨(-s.partialOper.getD i.1 0).toNat, ?_⟩
      have hget : P.operMove l i = (s.partialOper.getD i.1 0 : ℝ) := by
        change (((s.partialOper ++ [-(s.vehOper : ℤ)]).getD i.1 0 : ℤ) : ℝ) = _
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : i.1 < s.partialOper.length)]
      rw [hget]
      have hz : ((-s.partialOper.getD i.1 0).toNat : ℤ) = -s.partialOper.getD i.1 0 :=
        Int.toNat_of_nonneg (by omega)
      have hzr : (((-s.partialOper.getD i.1 0).toNat : ℤ) : ℝ) =
          -(s.partialOper.getD i.1 0 : ℝ) := by exact_mod_cast hz
      push_cast at hzr
      linarith
    · let s := out.1 l
      obtain ⟨_, _, _, _, hs⟩ := hveh l
      rcases (RMSState.isConsistentLoading_iff _ _ _ s).mp hs with
        ⟨_, _, hlen_dm, _, _, _, _, _, _, _, _, _, hsigns, _⟩
      obtain ⟨hin, hst⟩ := closeRoute_mem_visitIndices_some s hi
      have hnn := (hsigns i.1 v hin hst).2.2.2.1 ((SSBRPInstance.mem_damagedStations_iff _ _).mp hv)
      change 0 ≤ (s.partialDam ++ [-(s.vehDam : ℤ)]).getD i.1 0
      have hget : (s.partialDam ++ [-(s.vehDam : ℤ)]).getD i.1 0 = s.partialDam.getD i.1 0 := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : i.1 < s.partialDam.length)]
      rwa [hget]
    · let s := out.1 l
      have hrt : rmsRoutes I theta mu eps choices l = s.closeRoute := rfl
      have hrt_len : (rmsRoutes I theta mu eps choices l).stops.length =
          s.partialStops.length + 1 := by
        have := congrArg (fun r : VehicleRoute V ↦ r.stops.length) hrt
        simpa using this
      obtain ⟨_, _, _, _, hs⟩ := hveh l
      rcases (RMSState.isConsistentLoading_iff _ _ _ s).mp hs with
        ⟨_, _, hlen_dm, _, _, hpref, _, _, _, _, _, _, _, _⟩
      let n := s.partialStops.length
      change (s.partialDam ++ [-(s.vehDam : ℤ)]).getD i.1 0 ≤ 0
      by_cases hin : i.1 < n
      · rw [VehicleRoute.mem_visitIndices_iff] at hi
        have hst : s.partialStops[i.1]? = some none := by
          rw [List.getElem?_eq_getElem hin]
          have hi' : (s.partialStops ++ [none])[i.1]'(by simp; omega) = none := by
            simpa [hrt] using hi
          rw [List.getElem_append_left hin] at hi'
          exact congrArg some hi'
        have hnp := ((hpref i.1 hin).2.2.2.2 hst).2.1
        have hget : (s.partialDam ++ [-(s.vehDam : ℤ)]).getD i.1 0 = s.partialDam.getD i.1 0 := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : i.1 < s.partialDam.length)]
        rwa [hget]
      · have hieq : i.1 = s.partialDam.length := by
          have hi_lt : i.1 < n + 1 := hrt_len ▸ i.isLt
          omega
        rw [hieq]
        simp [List.getD_eq_getElem?_getD]
    · exact ⟨(rmsVehicleStates I theta mu eps choices l).closeLoading.oper i, rfl⟩

/-- Exact formula for the Phase II `loadingObjective` of `rmsLoadingPlan` in terms of the terminal
station residuals produced by `rmsFleetFold`. -/
theorem rmsLoadingPlan_loadingObjective_eq {I : SSBRPInstance V L} (hI : I.IsWellPosed)
    (theta mu : ℝ) (eps : L → ℕ → ℝ) (choices : L → ℕ → Option V) :
    let out := rmsFleetFold I theta mu eps choices (Finset.univ : Finset L).toList
      I.initImbalance I.stationInitDam I.depotInitOper
    (rmsLoadingPlan I theta mu eps choices).loadingObjective =
      ∑ v : V, (((out.2.1 v).natAbs + out.2.2.1 v : ℕ) : ℝ) := by
  intro out
  let P := rmsLoadingPlan I theta mu eps choices
  have hP := rmsLoadingPlan_isRepairedFeasible hI theta mu eps choices
  rw [LoadingPlan.loadingObjective_eq_final_l1 hP, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  obtain ⟨hnode_op, hnode_dm⟩ := rmsLoadingPlan_nodeMove_eq hI theta mu eps choices v
  have hop : (P.toSSBRPSolution.finalOper v : ℝ) =
      ((I.stationTarget v : ℤ) + out.2.1 v : ℤ) := by
    rw [SSBRPSolution.finalOper_def, Int.cast_sub, Int.cast_natCast,
      LoadingPlan.toSSBRPSolution_sum_totalNodeOper hP (some v), hnode_op,
      SSBRPInstance.initImbalance_def]
    push_cast; ring
  have hdm : P.toSSBRPSolution.finalDam v = (out.2.2.1 v : ℤ) := by
    rw [SSBRPSolution.finalDam_def,
      LoadingPlan.toSSBRPSolution_sum_totalNodeDam (P := P) (some v), hnode_dm]
    dsimp only [out]; ring
  rw [hop, hdm]
  have hsub : (I.stationTarget v : ℝ) - (((I.stationTarget v : ℤ) + out.2.1 v : ℤ) : ℝ) =
      -(out.2.1 v : ℝ) := by push_cast; ring
  rw [hsub, abs_neg, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  push_cast; ring

/-- Under `hI : I.IsWellPosed` and the dock-capacity condition
`∀ v, I.stationTarget v + I.stationInitDam v ≤ I.stationCap v` (`README.md#formalization-notes` Item
3),
`rmsLoadingPlan` satisfies `LoadingPlan.IsCapRepairedFeasible`. -/
theorem rmsLoadingPlan_isCapRepairedFeasible {I : SSBRPInstance V L} (hI : I.IsWellPosed)
    (htarg : ∀ v : V, I.stationTarget v + I.stationInitDam v ≤ I.stationCap v)
    (theta mu : ℝ) (eps : L → ℕ → ℝ) (choices : L → ℕ → Option V) :
    (rmsLoadingPlan I theta mu eps choices).IsCapRepairedFeasible :=
  (LoadingPlan.isCapRepairedFeasible_iff_isRepairedFeasible_of_target_add_dam_le hI htarg).mpr
    (rmsLoadingPlan_isRepairedFeasible hI theta mu eps choices)

/-- Under `hI : I.IsWellPosed` and `∀ v, I.stationTarget v + I.stationInitDam v ≤ I.stationCap v`,
`rmsConstruct` produces a globally feasible `SSBRPSolution` (`IsFeasible`). -/
theorem rmsConstruct_isFeasible {I : SSBRPInstance V L} (hI : I.IsWellPosed)
    (htarg : ∀ v : V, I.stationTarget v + I.stationInitDam v ≤ I.stationCap v)
    (theta mu : ℝ) (eps : L → ℕ → ℝ) (choices : L → ℕ → Option V) :
    (rmsConstruct I theta mu eps choices).IsFeasible :=
  LoadingPlan.toSSBRPSolution_isFeasible_of_isCapRepairedFeasible hI
    (rmsLoadingPlan_isCapRepairedFeasible hI htarg theta mu eps choices)
    (fun l _ ↦ rmsRoutes_feasible hI theta mu eps choices l)

end FleetConstruction

end Papers.arxiv_2407_17635
