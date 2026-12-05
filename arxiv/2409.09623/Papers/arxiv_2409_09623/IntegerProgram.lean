module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Multi-Slot Tag Assignment Problem in Billboard Advertisement", arXiv:2409.09623,
   https://arxiv.org/abs/2409.09623. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2409_09623.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Integer Linear Programming Formulation of MSTA (`main.tex:177-197`)

This module formalizes the Integer Program `(IP)` from Section 2
(`main.tex:177-197`, `arXiv:2409.09623`):

- `LiteralIPSolution`: the literal display (`main.tex:182-192`), where constraint (2) aggregates
  influence across all tags and zones and leaves the indicator variables `y_j` uncoupled from
  constraints (1)-(3).
- `literal_ip_not_equiv_msta`: a concrete non-degenerate 2-tag, 2-zone, 2-slot MSTA instance
  with `optHandledCount = 1` that admits a `LiteralIPSolution` of objective value `2`, showing
  that the literal display does not match the intended MSTA problem.
- `RepairedIPSolution`: the per-tag, per-zone integer program matching the prose specification
  (`main.tex:197`), proved exactly equivalent to `MSTAAllocation`
  (`repairedIP_opt_eq_optHandledCount`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_09623

section IntegerProgramBasics

variable {Slot Tag Zone Traj : Type*}

/-- Slots assigned to tag `t` by a binary assignment matrix `x : Slot → Tag → Bool`. -/
def ipAssignedSlots (inst : MSTAInstance Slot Tag Zone Traj)
    (x : Slot → Tag → Bool) (t : Tag) : Finset Slot :=
  inst.slots.filter fun s ↦ x s t = true

/-- Total allocation cost of a binary assignment matrix `x`. -/
def ipTotalCost (inst : MSTAInstance Slot Tag Zone Traj) (x : Slot → Tag → Bool) : ℝ :=
  ∑ s ∈ inst.slots, ∑ t ∈ inst.tags, if x s t = true then inst.cost s t else 0

/-- Objective value `∑_{j=1}^k y_j` of an integer-program indicator vector `y`. -/
def ipObjective (inst : MSTAInstance Slot Tag Zone Traj) (y : Tag → Bool) : ℕ :=
  (inst.tags.filter fun t ↦ y t = true).card

/-- Rewriting `ipTotalCost` by swapping the slot and tag sums. -/
theorem ipTotalCost_eq_sum_allocCost (inst : MSTAInstance Slot Tag Zone Traj)
    (x : Slot → Tag → Bool) :
    ipTotalCost inst x = ∑ t ∈ inst.tags, inst.allocCost t (ipAssignedSlots inst x t) := by
  rw [ipTotalCost, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ipAssignedSlots, inst.allocCost_filter]

end IntegerProgramBasics

section IntegerProgram

variable {Slot Tag Zone Traj : Type*} [DecidableEq Slot] [DecidableEq Tag] [DecidableEq Zone]

/-- The literal Integer Program `(IP)` displayed in `main.tex:182-192`. Constraint (2) compares
aggregated influence across all tags and zones against aggregated demand, without coupling `y_j`
to per-tag or per-zone satisfaction. -/
@[ext]
structure LiteralIPSolution (inst : MSTAInstance Slot Tag Zone Traj) where
  /-- Binary slot-tag assignment variables `x_{ij} ∈ {0, 1}`. -/
  x : Slot → Tag → Bool
  /-- Binary handled-tag indicator variables `y_j ∈ {0, 1}`. -/
  y : Tag → Bool
  /-- Constraint (1): total allocation cost is at most `B` (`main.tex:184`). -/
  budget_le : ipTotalCost inst x ≤ inst.budget
  /-- Constraint (2): aggregated influence is at least aggregated demand (`main.tex:185`). -/
  agg_influence_ge :
    ∑ t ∈ inst.tags, ∑ z ∈ inst.zones, inst.demand t z ≤
      ∑ t ∈ inst.tags, ∑ z ∈ inst.zones, inst.zonalInfluence z (ipAssignedSlots inst x t)
  /-- Constraint (3): at most one tag is assigned to each slot (`main.tex:189`). -/
  slot_at_most_one : ∀ s ∈ inst.slots, (inst.tags.filter fun t ↦ x s t = true).card ≤ 1

/-- The repaired Integer Program enforcing per-tag, per-zone influence demand whenever `y_j = 1`,
matching the prose intent of `main.tex:197`. -/
@[ext]
structure RepairedIPSolution (inst : MSTAInstance Slot Tag Zone Traj) where
  /-- Binary slot-tag assignment variables `x_{ij} ∈ {0, 1}`. -/
  x : Slot → Tag → Bool
  /-- Binary handled-tag indicator variables `y_j ∈ {0, 1}`. -/
  y : Tag → Bool
  /-- Constraint (1): total allocation cost is at most `B`. -/
  budget_le : ipTotalCost inst x ≤ inst.budget
  /-- Repaired Constraint (2): every handled tag satisfies its demand in every zone. -/
  zonal_demand_ge :
    ∀ t ∈ inst.tags, y t = true →
      ∀ z ∈ inst.zones, inst.demand t z ≤ inst.zonalInfluence z (ipAssignedSlots inst x t)
  /-- Constraint (3): at most one tag is assigned to each slot. -/
  slot_at_most_one : ∀ s ∈ inst.slots, (inst.tags.filter fun t ↦ x s t = true).card ≤ 1

/-- Every `RepairedIPSolution` induces a feasible `MSTAAllocation` handling the same number of
tags. -/
def RepairedIPSolution.toAllocation {inst : MSTAInstance Slot Tag Zone Traj}
    (sol : RepairedIPSolution inst) : MSTAAllocation inst where
  handled := inst.tags.filter fun t ↦ sol.y t = true
  assigned := fun t ↦ if t ∈ inst.tags ∧ sol.y t = true then ipAssignedSlots inst sol.x t else ∅
  handled_subset := Finset.filter_subset _ _
  assigned_subset := by
    intro t ht
    rw [Finset.mem_filter] at ht
    simp only [ht.1, ht.2, and_self, ↓reduceIte]
    exact Finset.filter_subset _ _
  assigned_empty_of_not_mem := by
    intro t ht
    rw [Finset.mem_filter] at ht
    simp only [ht, ↓reduceIte]
  pairwise_disjoint := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [ht₁.1, ht₁.2, ht₂.1, ht₂.2, and_self, ↓reduceIte] at hs₁ hs₂
    rw [ipAssignedSlots, Finset.mem_filter] at hs₁ hs₂
    have hcard := sol.slot_at_most_one s hs₁.1
    have hpair : ({t₁, t₂} : Finset Tag) ⊆ inst.tags.filter (fun t ↦ sol.x s t = true) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ht₁.1, hs₁.2⟩
      · exact Finset.mem_filter.mpr ⟨ht₂.1, hs₂.2⟩
    have htwo : 2 ≤ (inst.tags.filter fun t ↦ sol.x s t = true).card := by
      calc
        2 = ({t₁, t₂} : Finset Tag).card := (Finset.card_pair hne).symm
        _ ≤ (inst.tags.filter fun t ↦ sol.x s t = true).card := Finset.card_le_card hpair
    omega
  zonal_satisfied := by
    intro t ht z hz
    rw [Finset.mem_filter] at ht
    simp only [ht.1, ht.2, and_self, ↓reduceIte]
    exact sol.zonal_demand_ge t ht.1 ht.2 z hz
  budget_satisfied := by
    have hle :
        ∑ t ∈ inst.tags.filter (fun t ↦ sol.y t = true),
            inst.allocCost t
              (if t ∈ inst.tags ∧ sol.y t = true then ipAssignedSlots inst sol.x t else ∅) ≤
          ∑ t ∈ inst.tags, inst.allocCost t (ipAssignedSlots inst sol.x t) := by
      calc
        ∑ t ∈ inst.tags.filter (fun t ↦ sol.y t = true),
            inst.allocCost t
              (if t ∈ inst.tags ∧ sol.y t = true then ipAssignedSlots inst sol.x t else ∅)
            = ∑ t ∈ inst.tags.filter (fun t ↦ sol.y t = true),
                inst.allocCost t (ipAssignedSlots inst sol.x t) := by
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              rw [Finset.mem_filter] at ht
              simp [ht.1, ht.2]
        _ ≤ ∑ t ∈ inst.tags, inst.allocCost t (ipAssignedSlots inst sol.x t) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun t _ _ ↦ inst.allocCost_nonneg t _
    exact hle.trans (by rw [← ipTotalCost_eq_sum_allocCost]; exact sol.budget_le)

/-- `RepairedIPSolution.toAllocation` preserves the handled-tag objective exactly. -/
theorem RepairedIPSolution.card_toAllocation_eq {inst : MSTAInstance Slot Tag Zone Traj}
    (sol : RepairedIPSolution inst) :
    sol.toAllocation.handled.card = ipObjective inst sol.y := by
  simp [RepairedIPSolution.toAllocation, ipObjective]

/-- Every feasible `MSTAAllocation` induces a `RepairedIPSolution` with the same objective. -/
def MSTAAllocation.toRepairedIP {inst : MSTAInstance Slot Tag Zone Traj}
    (A : MSTAAllocation inst) : RepairedIPSolution inst where
  x := fun s t ↦ decide (t ∈ A.handled ∧ s ∈ A.assigned t)
  y := fun t ↦ decide (t ∈ A.handled)
  budget_le := by
    rw [ipTotalCost_eq_sum_allocCost]
    have hslots : ∀ t ∈ inst.tags,
        ipAssignedSlots inst (fun s t ↦ decide (t ∈ A.handled ∧ s ∈ A.assigned t)) t =
          A.assigned t := by
      intro t _
      ext s
      simp only [ipAssignedSlots, Finset.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨_, _, hs⟩; exact hs
      · intro hs
        have htH : t ∈ A.handled := by
          by_contra hnot
          rw [A.assigned_empty_of_not_mem t hnot] at hs
          exact Finset.notMem_empty s hs
        exact ⟨A.assigned_subset t htH hs, htH, hs⟩
    have hsum :
        ∑ t ∈ inst.tags,
            inst.allocCost t
              (ipAssignedSlots inst (fun s t ↦ decide (t ∈ A.handled ∧ s ∈ A.assigned t)) t) =
          ∑ t ∈ A.handled, inst.allocCost t (A.assigned t) := by
      calc
        ∑ t ∈ inst.tags,
            inst.allocCost t
              (ipAssignedSlots inst (fun s t ↦ decide (t ∈ A.handled ∧ s ∈ A.assigned t)) t)
            = ∑ t ∈ inst.tags, inst.allocCost t (A.assigned t) :=
              Finset.sum_congr rfl fun t ht ↦ by rw [hslots t ht]
        _ = ∑ t ∈ A.handled, inst.allocCost t (A.assigned t) := by
              symm
              refine Finset.sum_subset A.handled_subset fun t _ htH ↦ ?_
              rw [A.assigned_empty_of_not_mem t htH, inst.allocCost_empty]
    rw [hsum]
    exact A.budget_satisfied
  zonal_demand_ge := by
    intro t ht hy z hz
    simp only [decide_eq_true_eq] at hy
    have hslots :
        ipAssignedSlots inst (fun s t ↦ decide (t ∈ A.handled ∧ s ∈ A.assigned t)) t =
          A.assigned t := by
      ext s
      simp only [ipAssignedSlots, Finset.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨_, _, hs⟩; exact hs
      · intro hs; exact ⟨A.assigned_subset t hy hs, hy, hs⟩
    rw [hslots]
    exact A.zonal_satisfied t hy z hz
  slot_at_most_one := by
    intro s _
    refine Finset.card_le_one.mpr ?_
    intro t₁ ht₁ t₂ ht₂
    rw [Finset.mem_filter] at ht₁ ht₂
    simp only [decide_eq_true_eq] at ht₁ ht₂
    by_contra hne
    have hdisj := A.pairwise_disjoint ht₁.2.1 ht₂.2.1 hne
    exact Finset.disjoint_left.mp hdisj ht₁.2.2 ht₂.2.2

/-- `MSTAAllocation.toRepairedIP` preserves the handled-tag objective exactly. -/
theorem MSTAAllocation.objective_toRepairedIP_eq {inst : MSTAInstance Slot Tag Zone Traj}
    (A : MSTAAllocation inst) :
    ipObjective inst A.toRepairedIP.y = A.handled.card := by
  have hfilt : (inst.tags.filter fun t ↦ decide (t ∈ A.handled) = true) = A.handled := by
    ext t
    simp only [Finset.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun ht ↦ A.handled_subset ht
  exact congrArg Finset.card hfilt

end IntegerProgram

/-- Exact optimality equivalence between the repaired Integer Program (`main.tex:197`) and MSTA. -/
theorem repairedIP_opt_eq_optHandledCount {Slot Tag Zone Traj : Type*}
    [DecidableEq Slot] [DecidableEq Zone] (inst : MSTAInstance Slot Tag Zone Traj) :
    sSup { n : ℕ | ∃ sol : RepairedIPSolution inst, ipObjective inst sol.y = n } =
      optHandledCount inst := by
  classical
  have hne : { n : ℕ | ∃ sol : RepairedIPSolution inst, ipObjective inst sol.y = n }.Nonempty :=
    ⟨(emptyAllocation inst).handled.card, (emptyAllocation inst).toRepairedIP,
      (emptyAllocation inst).objective_toRepairedIP_eq⟩
  have hbdd :
      BddAbove { n : ℕ | ∃ sol : RepairedIPSolution inst, ipObjective inst sol.y = n } := by
    refine ⟨inst.tags.card, ?_⟩
    rintro n ⟨sol, rfl⟩
    rw [← sol.card_toAllocation_eq]
    exact sol.toAllocation.card_handled_le_tags
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro n ⟨sol, rfl⟩
    rw [← sol.card_toAllocation_eq]
    exact card_le_optHandledCount sol.toAllocation
  · obtain ⟨A, hA⟩ := exists_optAllocation inst
    rw [← hA]
    exact le_csSup hbdd ⟨A.toRepairedIP, A.objective_toRepairedIP_eq⟩

/-! ### Counterexample to Literal Integer Program Equivalence (`main.tex:182-192`) -/

/-- A concrete non-degenerate 2-slot, 2-tag, 2-zone, 3-trajectory MSTA instance showing that the
literal Integer Program display (`main.tex:182-192`) is not equivalent to MSTA:
- Slots `{0, 1}` lie in zones `0` and `1` respectively;
- Zone `0` has trajectories `{0, 1}` with `Pr(0, 0) = Pr(0, 1) = 1` (max zone-0 influence `2`);
- Zone `1` has trajectory `{2}` with `Pr(1, 2) = 1/2` (max zone-1 influence `1/2`);
- Tag `0` demands `(1/2, 1)` (unsatisfiable in zone `1`), while Tag `1` demands `(1/2, 0)`;
- All costs are `1` and budget is `2`. -/
noncomputable def ipCounterexampleInstance : MSTAInstance ℕ ℕ ℕ ℕ where
  slots := {0, 1}
  tags := {0, 1}
  zones := {0, 1}
  zoneOf := fun s ↦ s
  zoneTrajs := fun z ↦ if z = 0 then {0, 1} else {2}
  prob := fun s τ ↦
    if s = 0 ∧ (τ = 0 ∨ τ = 1) then 1
    else if s = 1 ∧ τ = 2 then 1 / 2
    else 0
  cost := fun _ _ ↦ 1
  demand := fun t z ↦
    if t = 0 ∧ z = 0 then 1 / 2
    else if t = 0 ∧ z = 1 then 1
    else if t = 1 ∧ z = 0 then 1 / 2
    else 0
  budget := 2
  slot_zone_mem := fun _ hs ↦ hs
  prob_nonneg := by
    intro s τ
    split_ifs <;> norm_num
  prob_le_one := by
    intro s τ
    split_ifs <;> norm_num
  cost_nonneg := fun _ _ ↦ by norm_num
  demand_nonneg := by
    intro t z
    split_ifs <;> norm_num
  budget_nonneg := by norm_num

private lemma ipCounterexample_zoneSlots_zero :
    ipCounterexampleInstance.zoneSlots 0 = {0} := by
  ext s
  rw [MSTAInstance.mem_zoneSlots]
  simp only [ipCounterexampleInstance, Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma ipCounterexample_zoneSlots_one :
    ipCounterexampleInstance.zoneSlots 1 = {1} := by
  ext s
  rw [MSTAInstance.mem_zoneSlots]
  simp only [ipCounterexampleInstance, Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma ipCounterexample_inf_zero_zero :
    ipCounterexampleInstance.zonalInfluence 0 {0} = 2 := by
  have hmem : (0 : ℕ) ∈ ipCounterexampleInstance.zoneSlots 0 := by
    rw [ipCounterexample_zoneSlots_zero]; exact Finset.mem_singleton_self 0
  rw [ipCounterexampleInstance.zonalInfluence_singleton_of_mem hmem]
  simp only [ipCounterexampleInstance]
  norm_num

private lemma ipCounterexample_inf_one_one :
    ipCounterexampleInstance.zonalInfluence 1 {1} = 1 / 2 := by
  have hmem : (1 : ℕ) ∈ ipCounterexampleInstance.zoneSlots 1 := by
    rw [ipCounterexample_zoneSlots_one]; exact Finset.mem_singleton_self 1
  rw [ipCounterexampleInstance.zonalInfluence_singleton_of_mem hmem]
  simp only [ipCounterexampleInstance]
  norm_num

private lemma ipCounterexample_zone1_inf_le (S : Finset ℕ) :
    ipCounterexampleInstance.zonalInfluence 1 S ≤ 1 / 2 := by
  have hsub : S ∩ ipCounterexampleInstance.zoneSlots 1 ⊆ {1} := by
    rw [ipCounterexample_zoneSlots_one]
    exact Finset.inter_subset_right
  have hmono := ipCounterexampleInstance.zonalInfluence_monotone 1
  calc
    ipCounterexampleInstance.zonalInfluence 1 S
        = ipCounterexampleInstance.zonalInfluence 1 (S ∩ ipCounterexampleInstance.zoneSlots 1) :=
          (ipCounterexampleInstance.zonalInfluence_inter_zoneSlots 1 S).symm
    _ ≤ ipCounterexampleInstance.zonalInfluence 1 {1} := hmono hsub
    _ = 1 / 2 := ipCounterexample_inf_one_one

/-- On `ipCounterexampleInstance`, the true MSTA optimal handled-tag count is `1`. -/
theorem optHandledCount_ipCounterexampleInstance :
    optHandledCount ipCounterexampleInstance = 1 := by
  apply le_antisymm
  · rw [optHandledCount_le_iff]
    intro A
    have h0not : (0 : ℕ) ∉ A.handled := by
      intro h0
      have hsat := A.zonal_satisfied 0 h0 1 (by decide)
      have hdem : ipCounterexampleInstance.demand 0 1 = 1 := by
        simp [ipCounterexampleInstance]
      have hle := ipCounterexample_zone1_inf_le (A.assigned 0)
      linarith
    have hsub : A.handled ⊆ ({1} : Finset ℕ) := by
      intro t ht
      have htT := A.handled_subset ht
      simp only [ipCounterexampleInstance, Finset.mem_insert, Finset.mem_singleton] at htT
      rcases htT with rfl | rfl
      · exact False.elim (h0not ht)
      · exact Finset.mem_singleton_self 1
    exact (Finset.card_le_card hsub).trans (by decide)
  · rw [le_optHandledCount_iff]
    refine ⟨{
      handled := {1}
      assigned := fun t ↦ if t = 1 then {0} else ∅
      handled_subset := by decide
      assigned_subset := by
        intro t ht
        rw [Finset.mem_singleton] at ht
        subst ht
        decide
      assigned_empty_of_not_mem := by
        intro t ht
        rw [Finset.mem_singleton] at ht
        simp [ht]
      pairwise_disjoint := by simp
      zonal_satisfied := by
        intro t ht z hz
        rw [Finset.mem_singleton] at ht
        subst ht
        simp only [ipCounterexampleInstance, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp only [↓reduceIte, ipCounterexample_inf_zero_zero]
          simp only [ipCounterexampleInstance]
          norm_num
        · have hdem : ipCounterexampleInstance.demand 1 1 = 0 := by
            simp [ipCounterexampleInstance]
          rw [hdem]
          exact ipCounterexampleInstance.zonalInfluence_nonneg 1 _
      budget_satisfied := by
        simp only [Finset.sum_singleton, ↓reduceIte, MSTAInstance.allocCost_singleton]
        simp only [ipCounterexampleInstance]
        norm_num
    }, by decide⟩

/-- Disproof of literal Integer Program equivalence (`main.tex:182-192`): `ipCounterexampleInstance`
has `optHandledCount = 1`, yet admits a `LiteralIPSolution` achieving objective `2 > 1`. -/
theorem literal_ip_not_equiv_msta :
    ∃ sol : LiteralIPSolution ipCounterexampleInstance,
      optHandledCount ipCounterexampleInstance < ipObjective ipCounterexampleInstance sol.y := by
  have hslot0 :
      ipAssignedSlots ipCounterexampleInstance (fun s t ↦ decide (s = t)) 0 = {0} := by
    decide
  have hslot1 :
      ipAssignedSlots ipCounterexampleInstance (fun s t ↦ decide (s = t)) 1 = {1} := by
    decide
  have hinf01 : ipCounterexampleInstance.zonalInfluence 1 {0} = 0 := by
    apply ipCounterexampleInstance.zonalInfluence_eq_zero_of_disjoint
    rw [ipCounterexample_zoneSlots_one]
    decide
  have hinf10 : ipCounterexampleInstance.zonalInfluence 0 {1} = 0 := by
    apply ipCounterexampleInstance.zonalInfluence_eq_zero_of_disjoint
    rw [ipCounterexample_zoneSlots_zero]
    decide
  refine ⟨{
    x := fun s t ↦ decide (s = t)
    y := fun _ ↦ true
    budget_le := by
      simp only [ipTotalCost, ipCounterexampleInstance]
      norm_num
    agg_influence_ge := by
      have htags : ipCounterexampleInstance.tags = {0, 1} := rfl
      have hzones : ipCounterexampleInstance.zones = {0, 1} := rfl
      rw [htags, hzones]
      simp only [Finset.sum_pair (show (0 : ℕ) ≠ 1 by decide), hslot0, hslot1,
        ipCounterexample_inf_zero_zero, hinf01, hinf10, ipCounterexample_inf_one_one]
      simp only [ipCounterexampleInstance]
      norm_num
    slot_at_most_one := by
      intro s hs
      simp only [ipCounterexampleInstance, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> decide
  }, ?_⟩
  rw [optHandledCount_ipCounterexampleInstance]
  change 1 < ipObjective ipCounterexampleInstance (fun _ ↦ true)
  have hobj : ipObjective ipCounterexampleInstance (fun _ ↦ true) = 2 := by
    decide
  omega

end Papers.arxiv_2409_09623
