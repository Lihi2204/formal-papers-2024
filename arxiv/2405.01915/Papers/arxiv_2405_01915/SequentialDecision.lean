module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markó Horváth, Tamás Kis, Péter Györgyi, "A
   cost function approximation method for dynamic vehicle routing with docking and LIFO
   constraints", arXiv:2405.01915, https://arxiv.org/abs/2405.01915, DOI:
   https://doi.org/10.1016/j.multra.2025.100194. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01915.SdpModel
public import Papers.arxiv_2405_01915.CfaObjective
public import Papers.arxiv_2405_01915.StateTransitions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sequential Decision Process Hub and Section 3.2 Worked Example

Umbrella export of the sequential decision process model (`SdpModel`), CFA objective functions
(`CfaObjective`), and state transitions (`StateTransitions`), together with the complete
seven-factory, four-order, single-vehicle worked trace example from
Markó Horváth, Tamás Kis, and Péter Györgyi, *A cost function approximation method for dynamic
vehicle routing with docking and LIFO constraints* (`arXiv:2405.01915v1`,
`dpdp_arxiv.tex`).

## Main declarations

- **Worked example**: `Papers.arxiv_2405_01915.exInst`,
  `Papers.arxiv_2405_01915.exStateK`, `Papers.arxiv_2405_01915.exActionK`,
  `Papers.arxiv_2405_01915.exWaitingK`, `Papers.arxiv_2405_01915.exStateNext`,
  `Papers.arxiv_2405_01915.exStates_trace_verified`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Section 3.1, Section 4.1, and Appendix C: re-exported via `SdpModel`, `CfaObjective`, and
  `StateTransitions`.
- Section 3.2 (lines 645–825): 7-factory, 4-order, 1-vehicle trace at
  `\tau_4 = 40` and `\tau_5 = 50` (`exInst`, `exStateK`, `exActionK`, `exWaitingK`,
  `exStateNext`, `exStates_trace_verified`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section Section32WorkedExample

/-- Problem instance for the Section 3.2 worked example. -/
noncomputable def exInst : RoutingInstance (Fin 7) (Fin 4) (Fin 1) where
  dist f₁ f₂ := if f₁ = f₂ then 0 else 11
  travel f₁ f₂ := if f₁ = f₂ then 0 else 11
  order | 0 => ⟨1, 2, 5, 100, 1, 1, 1⟩ | 1 => ⟨1, 3, 5, 100, 1, 1, 1⟩
        | 2 => ⟨4, 5, 25, 100, 1, 1, 1⟩ | 3 => ⟨6, 5, 35, 100, 1, 1, 1⟩
  capacity := 10
  dockingTime := 2
  portCount _ := 1
  initialFactory _ := 0

/-- State `s_k` at `\tau_4 = 40` in Section 3.2. -/
noncomputable def exStateK : SDPState (Fin 7) (Fin 4) (Fin 1) where
  epoch := 4
  time := 40
  vehicles _ :=
    ⟨none, [1], [⟨3, 50, 53, [1], []⟩, ⟨4, 64, 67, [], [2]⟩, ⟨5, 78, 81, [2], []⟩]⟩
  unprocessed := {2, 3}

/-- Action `x_k` at `\tau_4 = 40` in Section 3.2. -/
noncomputable def exActionK : Action (Fin 7) (Fin 4) (Fin 1)
  | 0 => [⟨3, 50, 53, [1], []⟩, ⟨6, 64, 67, [], [3]⟩,
          ⟨4, 78, 81, [], [2]⟩, ⟨5, 92, 96, [2, 3], []⟩]

/-- Zero waiting times across the four visits of `exActionK`. -/
noncomputable def exWaitingK : Fin 1 → List ℝ
  | 0 => [0, 0, 0, 0]

/-- State `s_{k+1}` at `\tau_5 = 50` in Section 3.2. -/
noncomputable def exStateNext : SDPState (Fin 7) (Fin 4) (Fin 1) where
  epoch := 5
  time := 50
  vehicles _ :=
    ⟨some (3, 53), [], [⟨6, 64, 67, [], [3]⟩, ⟨4, 78, 81, [], [2]⟩, ⟨5, 92, 96, [2, 3], []⟩]⟩
  unprocessed := {2, 3}

private lemma exInst_wellPosed : exInst.WellPosed := by
  rw [RoutingInstance.wellPosed_iff]
  refine ⟨by norm_num [exInst], by norm_num [exInst], fun _ ↦ by norm_num [exInst],
    fun f₁ f₂ ↦ by fin_cases f₁ <;> fin_cases f₂ <;> norm_num [exInst],
    fun f ↦ by fin_cases f <;> norm_num [exInst],
    fun f₁ f₂ ↦ by fin_cases f₁ <;> fin_cases f₂ <;> norm_num [exInst],
    fun f ↦ by fin_cases f <;> norm_num [exInst],
    fun o ↦ by fin_cases o <;> norm_num [exInst],
    fun o ↦ by fin_cases o <;> norm_num [exInst],
    fun o ↦ by fin_cases o <;> norm_num [exInst]⟩

/-- Verification of the Section 3.2 worked trace: `exInst` is
well-posed, `epochRealization` at epochs `4` and `5` matches `\omega_4 = \{o_4\}` and
`\omega_5 = \emptyset`, `exActionK` is a feasible action in `exStateK`, `classifyTransition`
gives Case 4 (`arrivedAtDest`), `transitionState` produces `exStateNext`, and the resulting
status in `exStateNext` remains state-feasible with zero idle vehicles. -/
theorem exStates_trace_verified :
    exInst.WellPosed ∧ epochRealization exInst 10 4 = {3} ∧ epochRealization exInst 10 5 = ∅ ∧
      IsFeasibleAction exInst exStateK exActionK exWaitingK ∧
      RoutePlan.MatchesOrderFactories exInst (exActionK 0) ∧
      classifyTransition (exStateK.vehicles 0) 50 (exActionK 0) = .arrivedAtDest ∧
      transitionState exInst 10 exStateK exActionK = exStateNext ∧
      RoutePlan.IsFeasibleInState exInst (exStateNext.vehicles 0).curr
        (exStateNext.vehicles 0).carried exStateNext.unprocessed
        (exStateNext.vehicles 0).plan [0, 0, 0] ∧
      idleVehicleCount exStateK 10 exActionK = 0 := by
  have hω4 : epochRealization exInst 10 4 = {3} := by
    ext o; simp only [mem_epochRealization_succ, Finset.mem_singleton]
    fin_cases o <;> norm_num [exInst, epochTime_def]
  have hω5 : epochRealization exInst 10 5 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro o ho; rw [mem_epochRealization_succ] at ho
    fin_cases o <;> norm_num [exInst, epochTime_def] at ho
  have hWF : RoutePlan.IsWellFormedOrders (exStateK.vehicles 0).carried (exActionK 0) := by
    rw [RoutePlan.isWellFormedOrders_iff]
    refine ⟨by decide, by simp [exActionK], by simp [exActionK], by simp [exStateK, exActionK],
      fun o ↦ by fin_cases o <;> simp [exStateK, exActionK], fun j₁ hj₁ o ho ↦ ?_⟩
    rcases j₁ with _ | _ | _ | _ | j₁'
    · simp [exActionK] at ho
    · simp only [exActionK, List.getElem_cons_succ, List.getElem_cons_zero,
        List.mem_singleton] at ho
      exact ⟨3, by simp [exActionK], by omega, by subst ho; simp [exActionK]⟩
    · simp only [exActionK, List.getElem_cons_succ, List.getElem_cons_zero,
        List.mem_singleton] at ho
      exact ⟨3, by simp [exActionK], by omega, by subst ho; simp [exActionK]⟩
    · simp [exActionK] at ho
    · simp [exActionK] at hj₁; omega
  have hStack :
      runLifoStack (exStateK.vehicles 0).carried.reverse (RoutePlan.eventsOf (exActionK 0)) =
        some [] := by simp [exStateK, exActionK]
  have hfeasK : IsFeasibleAction exInst exStateK exActionK exWaitingK := by
    rw [isFeasibleAction_iff]
    refine ⟨fun v ↦ ?_, fun v w hne ↦ by fin_cases v; fin_cases w; exact absurd rfl hne,
      fun v ↦ ?_⟩
    · fin_cases v; rw [RoutePlan.isFeasibleInState_iff]
      refine ⟨hWF, fun o ho ↦ ?_, (RoutePlan.isLifoPosition_iff_runLifoStack hWF).mpr hStack,
        ?_, ?_⟩
      · simp only [exActionK, RoutePlan.pickupOrderList_cons, RoutePlan.pickupOrderList_nil,
          List.nil_append, List.append_nil, List.mem_append, List.mem_singleton] at ho
        rcases ho with rfl | rfl <;> simp [exStateK]
      · rw [RoutePlan.satisfiesCapacity_iff]
        refine ⟨by norm_num [exStateK, exInst], fun ℓ hℓ ↦ ?_⟩
        rcases ℓ with _ | _ | _ | _ | _ | ℓ' <;>
          simp [RoutePlan.prefixLoad_def, exStateK, exActionK, exInst] at hℓ ⊢; norm_num
      · rw [RoutePlan.satisfiesRoutingConstraints_iff]; refine ⟨?_, ?_⟩
        · rw [RoutePlan.satisfiesTravelTimes_iff]; refine ⟨by simp [exStateK], fun j hj ↦ ?_⟩
          rcases j with _ | _ | _ | j'
          · simp [exActionK, exInst]; norm_num
          · simp [exActionK, exInst]; norm_num
          · simp [exActionK, exInst]; norm_num
          · simp [exActionK] at hj; omega
        · rw [RoutePlan.satisfiesServiceBounds_iff]
          refine ⟨by simp [exActionK, exWaitingK], fun j hj hw ↦ ?_⟩
          rcases j with _ | _ | _ | _ | j'
          · simp [exActionK, exWaitingK, exInst, visitServiceTime_def]; norm_num
          · simp [exActionK, exWaitingK, exInst, visitServiceTime_def]; norm_num
          · simp [exActionK, exWaitingK, exInst, visitServiceTime_def]; norm_num
          · simp [exActionK, exWaitingK, exInst, visitServiceTime_def]; norm_num
          · simp [exActionK] at hj; omega
    · fin_cases v; rw [isFirstVisitCommitted_iff]
      exact ⟨⟨3, 50, 53, [1], []⟩,
        [⟨6, 64, 67, [], [3]⟩, ⟨4, 78, 81, [], [2]⟩, ⟨5, 92, 96, [2, 3], []⟩],
        rfl, rfl, rfl, rfl⟩
  have hmatch : RoutePlan.MatchesOrderFactories exInst (exActionK 0) := by
    simp [RoutePlan.matchesOrderFactories_iff, exActionK, exInst]
  have hcls : classifyTransition (exStateK.vehicles 0) 50 (exActionK 0) = .arrivedAtDest :=
    classifyTransition_arrivedAtDest (by simp [exStateK]) ⟨3, 50, 53, [1], []⟩
      [⟨6, 64, 67, [], [3]⟩, ⟨4, 78, 81, [], [2]⟩, ⟨5, 92, 96, [2, 3], []⟩] (by norm_num)
  have htv : transitionVehicle (exStateK.vehicles 0) 50 (exActionK 0) = exStateNext.vehicles 0 := by
    dsimp only [exActionK]
    rw [transitionVehicle_arrivedAtDest (by simp [exStateK]) ⟨3, 50, 53, [1], []⟩
      [⟨6, 64, 67, [], [3]⟩, ⟨4, 78, 81, [], [2]⟩, ⟨5, 92, 96, [2, 3], []⟩] (by norm_num)]
    simp [exStateK, exStateNext]
  have htrans : transitionState exInst 10 exStateK exActionK = exStateNext := by
    refine SDPState.ext rfl (by norm_num [exStateK, exStateNext]) (funext fun v ↦ ?_) ?_
    · fin_cases v; dsimp only
      rw [transitionState_vehicles, show exStateK.time + 10 = 50 by norm_num [exStateK]]
      exact htv
    · rw [transitionState_unprocessed]
      have hpu : (Finset.univ.biUnion fun v ↦
            vehiclePickedUpAtTransition (exStateK.vehicles v) (exStateK.time + 10)
              (exActionK v)) = (∅ : Finset (Fin 4)) := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro o ho; rw [Finset.mem_biUnion] at ho
        rcases ho with ⟨v, _, hv⟩; fin_cases v
        change o ∈ vehiclePickedUpAtTransition (exStateK.vehicles 0) (exStateK.time + 10)
          (exActionK 0) at hv
        rw [show exStateK.time + 10 = 50 by norm_num [exStateK]] at hv
        have hpu0 : vehiclePickedUpAtTransition (exStateK.vehicles 0) 50 (exActionK 0) = ∅ := by
          dsimp only [exActionK]
          rw [vehiclePickedUpAtTransition_arrivedAtDest (by simp [exStateK])
            ⟨3, 50, 53, [1], []⟩ _ (by norm_num)]
          simp
        rw [hpu0] at hv; exact Finset.notMem_empty o hv
      rw [hpu, Finset.sdiff_empty, show exStateK.epoch + 1 = 5 from rfl, hω5, Finset.union_empty]
      rfl
  have hfeasNext :
      RoutePlan.IsFeasibleInState exInst (exStateNext.vehicles 0).curr
        (exStateNext.vehicles 0).carried exStateNext.unprocessed
        (exStateNext.vehicles 0).plan [0, 0, 0] := by
    have hWF' := htv ▸
      transitionVehicle_isWellFormedOrders (exStateK.vehicles 0) 50 (exActionK 0) hWF
    have hlifo' := htv ▸ transitionVehicle_isLifoPosition (exStateK.vehicles 0) 50 (exActionK 0) hWF
      ((RoutePlan.isLifoPosition_iff_runLifoStack hWF).mpr hStack)
    have hcap' := htv ▸ transitionVehicle_satisfiesCapacity exInst (exStateK.vehicles 0) 50
      (exActionK 0) hWF hStack (hfeasK.feasibleInState 0).satisfiesCapacity
    rw [RoutePlan.isFeasibleInState_iff]
    refine ⟨hWF', fun o ho ↦ ?_, hlifo', hcap', ?_⟩
    · simp only [exStateNext, RoutePlan.pickupOrderList_cons, RoutePlan.pickupOrderList_nil,
        List.append_nil, List.mem_append, List.mem_singleton] at ho
      rcases ho with rfl | rfl <;> simp [exStateNext]
    · rw [RoutePlan.satisfiesRoutingConstraints_iff]; refine ⟨?_, ?_⟩
      · rw [RoutePlan.satisfiesTravelTimes_iff]
        refine ⟨by simp [exStateNext, exInst]; norm_num, fun j hj ↦ ?_⟩
        rcases j with _ | _ | j'
        · simp [exStateNext, exInst]; norm_num
        · simp [exStateNext, exInst]; norm_num
        · simp [exStateNext] at hj; omega
      · rw [RoutePlan.satisfiesServiceBounds_iff]
        refine ⟨by simp [exStateNext], fun j hj hw ↦ ?_⟩
        rcases j with _ | _ | _ | j'
        · simp [exStateNext, exInst, visitServiceTime_def]; norm_num
        · simp [exStateNext, exInst, visitServiceTime_def]; norm_num
        · simp [exStateNext, exInst, visitServiceTime_def]; norm_num
        · simp [exStateNext] at hj; omega
  exact ⟨exInst_wellPosed, hω4, hω5, hfeasK, hmatch, hcls, htrans, hfeasNext,
    idleVehicleCount_eq_zero_of_forall_ne_nil exStateK 10 exActionK
      fun v ↦ by fin_cases v; simp [exActionK]⟩

end Section32WorkedExample

end Papers.arxiv_2405_01915
