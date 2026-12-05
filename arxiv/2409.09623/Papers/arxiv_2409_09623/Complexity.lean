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

public import Papers.arxiv_2409_09623.GreedyAlgorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Complexity Analysis, Space Bounds, and Uniform-Influence Regime (`Th:Complexity`, `TH2`)

This module formalizes the complexity analysis of Algorithm 1 (`Th:Complexity`,
`main.tex:281-285`) and the polynomial-time implementability claim
of Theorem 2 (`TH2`, `main.tex:290-294`) for `arXiv:2409.09623`:

- **Counterexamples to the general-MSTA cheapest-slots heuristic (`main.tex:294`)**:
  - `cheapest_slots_fail_general_msta`: selecting the cheapest `p` slots can fail to satisfy
    zonal influence demand on heterogeneous-probability MSTA instances.
  - `cost_sorted_greedy_unbounded_ratio`: for every `n ≥ 1`, an MSTA instance with `OPT = n`
    where selecting cheapest-cost prefixes per zone handles `0` tags within budget.
- **Space complexity (`Th:Complexity`, `main.tex:282-285`)**:
  - Positive bounds: `ceg_output_pairs_le_tags` (`|Y| ≤ k`), `ceg_total_stored_slots_le_slots`
    (`∑ |S_j| ≤ m`), and `ceg_total_stored_slots_le_mul` (`∑ |S_j| ≤ P* · k`).
  - Unconditional refutation of `O(k)` total slot storage and `O(1)` buffer `R`:
    `space_not_O_k_total_slots` exhibits for every `C : ℕ` a `1`-tag instance whose unique CEG
    output stores `C + 1 > C · k` slot references.
- **Oracle / scan time complexity (`Th:Complexity`, `main.tex:282-285`)**:
  - `cegZoneOracleCalls_le`: total `(round, tag, zone)` calls across all `while` iterations is at
    most `k · (k + 1) / 2 · ℓ ≤ k^2 · ℓ`, giving the repaired `O(k^2 · ℓ · m · t)` bound when
    each zone call performs `O(m · t)` work (`ceg_oracle_work_bound`).
- **Uniform-influence / cardinality-demand regime (`TH2` Part 1 repair, `main.tex:294`)**:
  - `IsUniformZoneInfluence`: regime where zonal feasibility reduces to a slot-count threshold
    `p t z ≤ |S ∩ S_z|` (proved to hold whenever all slots in zone `z` share a common influence
    probability `q_z ∈ (0, 1]` on `zoneTrajs z`, `isUniformZoneInfluence_of_constant_prob`).
  - `cheapestK_minimizes_sum`: taking the `p` cheapest slots in sorted order exactly minimizes
    allocation cost among all subsets of size `≥ p`.
  - `uniformCEG`: explicit sorting-based CEG algorithm proved to satisfy `IsCEGOutput`
    (`uniformCEG_isCEGOutput`), achieve the exact `(max_{t} P_t + 1)`-approximation guarantee
    (`uniformCEG_approx_guarantee`), and run within an explicit polynomial operation count
    (`uniformCEG_work_bound`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_09623

/-! ### Counterexamples to the General-MSTA Cheapest-Slots Justification (`main.tex:294`) -/

/-- Counterexample to the proof step in `main.tex:294` asserting that minimum-cost tag allocation
only requires selecting the cheapest `p_i` slots: on a 2-slot, 1-trajectory, 1-zone, 1-tag MSTA
instance, the cheapest single slot `{0}` (cost `1`, influence `1/5`) is infeasible for demand
`1/2`, whereas the second-cheapest slot `{1}` (cost `2`, influence `4/5`) is the unique
minimum-cost feasible subset. -/
theorem cheapest_slots_fail_general_msta :
    ∃ inst : MSTAInstance ℕ ℕ ℕ ℕ,
      (0 : ℕ) ∈ inst.tags ∧
      (0 : ℕ) ∈ inst.slots ∧ (1 : ℕ) ∈ inst.slots ∧
      inst.cost 0 0 < inst.cost 1 0 ∧
      ¬ TagFeasible inst inst.slots 0 {0} ∧
      TagFeasible inst inst.slots 0 {1} ∧
      ∀ S, TagFeasible inst inst.slots 0 S → inst.allocCost 0 {1} ≤ inst.allocCost 0 S := by
  let inst : MSTAInstance ℕ ℕ ℕ ℕ := {
    slots := {0, 1}
    tags := {0}
    zones := {0}
    zoneOf := fun _ ↦ 0
    zoneTrajs := fun _ ↦ {0}
    prob := fun s _ ↦ if s = 0 then 1 / 5 else 4 / 5
    cost := fun s _ ↦ if s = 0 then 1 else 2
    demand := fun _ _ ↦ 1 / 2
    budget := 2
    slot_zone_mem := fun _ _ ↦ Finset.mem_singleton_self 0
    prob_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
    prob_le_one := fun _ _ ↦ by split_ifs <;> norm_num
    cost_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
    demand_nonneg := fun _ _ ↦ by norm_num
    budget_nonneg := by norm_num
  }
  have hz0 : inst.zoneSlots 0 = {0, 1} := by
    ext s; rw [MSTAInstance.mem_zoneSlots]; simp [inst]
  have hinf0 : inst.zonalInfluence 0 {0} = 1 / 5 := by
    have hm : (0 : ℕ) ∈ inst.zoneSlots 0 := by rw [hz0]; decide
    rw [inst.zonalInfluence_singleton_of_mem hm]; simp [inst]
  have hinf1 : inst.zonalInfluence 0 {1} = 4 / 5 := by
    have hm : (1 : ℕ) ∈ inst.zoneSlots 0 := by rw [hz0]; decide
    rw [inst.zonalInfluence_singleton_of_mem hm]; simp [inst]
  refine ⟨inst, by decide, by decide, by decide, by simp [inst], ?_, ?_, ?_⟩
  · intro hfeas
    have hsat := hfeas.zonal_ge (Finset.mem_singleton_self 0)
    rw [hinf0] at hsat
    simp only [inst] at hsat
    norm_num at hsat
  · rw [tagFeasible_iff]
    refine ⟨by decide, fun z hz ↦ ?_⟩
    have hz' : z = 0 := Finset.mem_singleton.mp hz
    subst hz'
    rw [hinf1]; simp only [inst]; norm_num
  · intro S hS
    have h1mem : (1 : ℕ) ∈ S := by
      by_contra h1not
      have hsub : S ⊆ {0} := by
        intro s hs
        have hs01 := hS.subset hs
        simp only [inst, Finset.mem_insert, Finset.mem_singleton] at hs01
        rcases hs01 with rfl | rfl
        · exact Finset.mem_singleton_self 0
        · exact False.elim (h1not hs)
      have hsat := hS.zonal_ge (Finset.mem_singleton_self 0)
      have hmono := inst.zonalInfluence_monotone 0 hsub
      rw [hinf0] at hmono
      simp only [inst] at hsat
      linarith
    exact inst.allocCost_mono 0 (Finset.singleton_subset_iff.mpr h1mem)

/-- Unbounded failure of cost-sorted prefix selection on general MSTA: for every `n ≥ 1`, there
exists an MSTA instance with `n` tags, `n` zones, and budget `n` such that `optHandledCount = n`
(each tag uses `1` slot of cost `1`), yet any cost-sorted prefix in any zone `z` that meets tag
`z`'s demand must include all `2n` zero-influence decoy slots of cost `1/2` plus the good slot of
cost `1`, incurring cost `n + 1 > budget` (hence handling `0` tags). -/
theorem cost_sorted_greedy_unbounded_ratio {n : ℕ} (hn : 1 ≤ n) :
    ∃ inst : MSTAInstance (ℕ × ℕ) ℕ ℕ ℕ,
      inst.tags.card = n ∧
      optHandledCount inst = n ∧
      ∀ t ∈ inst.tags, ∀ S ⊆ inst.zoneSlots t,
        (∀ a ∈ inst.zoneSlots t, ∀ b ∈ S, inst.cost a t < inst.cost b t → a ∈ S) →
        inst.demand t t ≤ inst.zonalInfluence t S →
        inst.budget < inst.allocCost t S := by
  -- For each zone `z < n`, slots `(z, 0), ..., (z, 2n - 1)` are cheap decoys (cost `1/2`, prob `0`)
  -- and slot `(z, 2n)` is the good slot (cost `1`, prob `1`).
  let slotSet : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range (2 * n + 1)
  let inst : MSTAInstance (ℕ × ℕ) ℕ ℕ ℕ := {
    slots := slotSet
    tags := Finset.range n
    zones := Finset.range n
    zoneOf := Prod.fst
    zoneTrajs := fun z ↦ {z}
    prob := fun s τ ↦ if s.1 = τ ∧ s.2 = 2 * n then 1 else 0
    cost := fun s _ ↦ if s.2 = 2 * n then 1 else 1 / 2
    demand := fun t z ↦ if t = z then 1 else 0
    budget := (n : ℝ)
    slot_zone_mem := fun s hs ↦ (Finset.mem_product.mp hs).1
    prob_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
    prob_le_one := fun _ _ ↦ by split_ifs <;> norm_num
    cost_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
    demand_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
    budget_nonneg := by positivity
  }
  have hzoneSlots : ∀ z < n,
      inst.zoneSlots z = ({z} : Finset ℕ) ×ˢ Finset.range (2 * n + 1) := by
    intro z hz
    ext ⟨a, b⟩
    simp only [MSTAInstance.mem_zoneSlots, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_range, inst, slotSet]
    constructor
    · rintro ⟨⟨_, hb⟩, rfl⟩; exact ⟨rfl, hb⟩
    · rintro ⟨rfl, hb⟩; exact ⟨⟨hz, hb⟩, rfl⟩
  have hinf_good : ∀ z < n, inst.zonalInfluence z {(z, 2 * n)} = 1 := by
    intro z hz
    have hm : (z, 2 * n) ∈ inst.zoneSlots z := by
      rw [hzoneSlots z hz, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
      exact ⟨rfl, Nat.lt_succ_self _⟩
    rw [inst.zonalInfluence_singleton_of_mem hm]
    simp [inst]
  refine ⟨inst, Finset.card_range n, ?_, ?_⟩
  · apply le_antisymm
    · exact (optHandledCount_le_tags inst).trans (by simp [inst])
    · rw [le_optHandledCount_iff]
      refine ⟨{
        handled := Finset.range n
        assigned := fun t ↦ if t < n then {(t, 2 * n)} else ∅
        handled_subset := Finset.Subset.refl _
        assigned_subset := by
          intro t ht
          have hlt : t < n := Finset.mem_range.mp ht
          simp only [hlt, ↓reduceIte, Finset.singleton_subset_iff]
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt,
            Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
        assigned_empty_of_not_mem := by
          intro t ht
          have hge : ¬ t < n := by simpa [Finset.mem_range] using ht
          simp [hge]
        pairwise_disjoint := by
          intro t₁ ht₁ t₂ ht₂ hne
          have h₁ : t₁ < n := Finset.mem_range.mp ht₁
          have h₂ : t₂ < n := Finset.mem_range.mp ht₂
          rw [Function.onFun]
          simp only [h₁, h₂, ↓reduceIte, Finset.disjoint_singleton]
          intro heq
          exact hne (congrArg Prod.fst heq)
        zonal_satisfied := by
          intro t ht z hz
          have hlt : t < n := Finset.mem_range.mp ht
          simp only [hlt, ↓reduceIte]
          by_cases htz : t = z
          · subst htz
            rw [hinf_good t hlt]
            simp [inst]
          · simp only [inst, htz, ↓reduceIte]
            exact inst.zonalInfluence_nonneg z _
        budget_satisfied := by
          have hsum :
              ∑ t ∈ Finset.range n, inst.allocCost t (if t < n then {(t, 2 * n)} else ∅) =
                ∑ _t ∈ Finset.range n, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hlt : t < n := Finset.mem_range.mp ht
            simp only [hlt, ↓reduceIte, MSTAInstance.allocCost_singleton]
            simp [inst]
          rw [hsum]
          simp [inst]
      }, by simp⟩
  · intro t ht S hS hprefix hinf
    have hlt : t < n := Finset.mem_range.mp ht
    -- `(t, 2 * n)` must belong to `S`, otherwise all slots in `S` have `prob = 0`.
    have hgoodMem : (t, 2 * n) ∈ S := by
      by_contra hnot
      have hzero : inst.zonalInfluence t S = 0 := by
        rw [inst.zonalInfluence_eq_influence_of_subset hS]
        have hzo : ∀ s τ, inst.prob s τ = 0 ∨ inst.prob s τ = 1 := by
          intro s τ; simp only [inst]; split_ifs <;> simp
        rw [influence_eq_card_covered_of_zero_one hzo]
        have hemp : ((inst.zoneTrajs t).filter fun τ ↦ ∃ s ∈ S, inst.prob s τ = 1) = ∅ := by
          ext τ
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_exists]
          intro hτ s hsS hprob
          simp only [inst, Finset.mem_singleton] at hτ hprob
          rw [hτ] at hprob
          by_cases hc : s.1 = t ∧ s.2 = 2 * n
          · have hseq : s = (t, 2 * n) := Prod.ext hc.1 hc.2
            exact hnot (hseq ▸ hsS)
          · simp [hc] at hprob
        rw [hemp]; simp
      rw [hzero] at hinf
      simp only [inst, ↓reduceIte] at hinf
      norm_num at hinf
    -- By prefix-closure under strictly smaller cost, all `2 * n` decoy slots `(t, j)` (`j < 2n`)
    -- also belong to `S`.
    have hdecoys : (({t} : Finset ℕ) ×ˢ Finset.range (2 * n)) ⊆ S := by
      intro ⟨a, b⟩ hab
      rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hab
      obtain ⟨ha, hb⟩ := hab
      dsimp only at ha hb
      rw [ha]
      have haMem : (t, b) ∈ inst.zoneSlots t := by
        rw [hzoneSlots t hlt, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
        exact ⟨rfl, by omega⟩
      have hcostLt : inst.cost (t, b) t < inst.cost (t, 2 * n) t := by
        have hne : b ≠ 2 * n := by omega
        simp only [inst, hne, ↓reduceIte]
        norm_num
      exact hprefix (t, b) haMem (t, 2 * n) hgoodMem hcostLt
    have hdisj : Disjoint (({t} : Finset ℕ) ×ˢ Finset.range (2 * n)) {(t, 2 * n)} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_range]
      omega
    have hsubAll : (({t} : Finset ℕ) ×ˢ Finset.range (2 * n)) ∪ {(t, 2 * n)} ⊆ S :=
      Finset.union_subset hdecoys (Finset.singleton_subset_iff.mpr hgoodMem)
    have hcost_decoys :
        inst.allocCost t (({t} : Finset ℕ) ×ˢ Finset.range (2 * n)) = (n : ℝ) := by
      have h1 : inst.allocCost t (({t} : Finset ℕ) ×ˢ Finset.range (2 * n)) =
          inst.allocCost t ((({t} : Finset ℕ) ×ˢ Finset.range (2 * n)).filter fun _ ↦ True) := by
        simp
      rw [h1, inst.allocCost_filter]
      have hsum :
          (∑ s ∈ ({t} : Finset ℕ) ×ˢ Finset.range (2 * n),
              if True then inst.cost s t else 0) =
            ∑ _s ∈ ({t} : Finset ℕ) ×ˢ Finset.range (2 * n), (1 / 2 : ℝ) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hb : s.2 < 2 * n := Finset.mem_range.mp (Finset.mem_product.mp hs).2
        have hne : s.2 ≠ 2 * n := by omega
        simp [inst, hne]
      rw [hsum, Finset.sum_const, Finset.card_product, Finset.card_singleton, Finset.card_range,
        one_mul, nsmul_eq_mul]
      push_cast
      ring
    have hcost_good : inst.allocCost t {(t, 2 * n)} = 1 := by
      rw [inst.allocCost_singleton]; simp [inst]
    have hcost_le := inst.allocCost_mono t hsubAll
    rw [inst.allocCost_union_disjoint t hdisj, hcost_decoys, hcost_good] at hcost_le
    have hbud : inst.budget = (n : ℝ) := rfl
    rw [hbud]
    linarith

/-! ### Space Complexity Bounds and Disproof of Literal `O(k)` Slot Storage (`Th:Complexity`) -/

section SpaceBounds

variable {Slot Tag Zone Traj : Type*} [DecidableEq Slot] [DecidableEq Tag] [DecidableEq Zone]

/-- Total number of slot references stored across all pairs in a CEG output `Y`. -/
def totalStoredSlots (Y : List (Tag × Finset Slot)) : ℕ :=
  (Y.map fun p ↦ p.2.card).sum

/-- The number of `(tag, slot-set)` pairs in a CEG output `Y` is at most `k = |inst.tags|`
(`main.tex:282-284`). -/
theorem ceg_output_pairs_le_tags {inst : MSTAInstance Slot Tag Zone Traj}
    {Y : List (Tag × Finset Slot)} (hY : IsCEGOutput inst Y) :
    Y.length ≤ inst.tags.card :=
  hY.length_le_tags

/-- Total slot references stored in any CEG output `Y` is at most `m = |inst.slots|`. -/
theorem ceg_total_stored_slots_le_slots {inst : MSTAInstance Slot Tag Zone Traj}
    {Y : List (Tag × Finset Slot)} (hY : IsCEGOutput inst Y) :
    totalStoredSlots Y ≤ inst.slots.card := by
  have hsum_eq : totalStoredSlots Y = ∑ j : Fin Y.length, Y[j].2.card := by
    rw [totalStoredSlots, Fin.sum_univ_def]
    congr 1
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp
  have hdisj : ((Finset.univ : Finset (Fin Y.length)) : Set (Fin Y.length)).PairwiseDisjoint
      (fun j ↦ Y[j].2) := by
    intro i _ j _ hne
    exact hY.pairwise_disjoint_slots i.2 j.2 (Fin.val_ne_of_ne hne)
  have hsub : (Finset.univ.biUnion fun j : Fin Y.length ↦ Y[j].2) ⊆ inst.slots := by
    refine Finset.biUnion_subset.mpr fun j _ ↦ ?_
    exact (hY.step_feasible j.1 j.2).subset.trans Finset.sdiff_subset
  rw [hsum_eq, ← Finset.card_biUnion hdisj]
  exact Finset.card_le_card hsub

/-- Total slot references stored in `Y` is at most `maxAllocatedSlots Y * |inst.tags|`. -/
theorem ceg_total_stored_slots_le_mul {inst : MSTAInstance Slot Tag Zone Traj}
    {Y : List (Tag × Finset Slot)} (hY : IsCEGOutput inst Y) :
    totalStoredSlots Y ≤ maxAllocatedSlots Y * inst.tags.card := by
  have hle_len : totalStoredSlots Y ≤ maxAllocatedSlots Y * Y.length := by
    have hsum_eq : totalStoredSlots Y = ∑ j : Fin Y.length, Y[j].2.card := by
      rw [totalStoredSlots, Fin.sum_univ_def]
      congr 1
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp
    rw [hsum_eq]
    calc
      ∑ j : Fin Y.length, Y[j].2.card ≤ ∑ _j : Fin Y.length, maxAllocatedSlots Y :=
        Finset.sum_le_sum fun j _ ↦ card_le_maxAllocatedSlots (List.getElem_mem j.2)
      _ = Y.length * maxAllocatedSlots Y := by simp
      _ = maxAllocatedSlots Y * Y.length := Nat.mul_comm _ _
  exact hle_len.trans (Nat.mul_le_mul_left _ hY.length_le_tags)

/-- Every single round's assigned slot set (working set `R`) has size at most `m = |inst.slots|`.
-/
theorem ceg_working_set_card_le_slots {inst : MSTAInstance Slot Tag Zone Traj}
    {Y : List (Tag × Finset Slot)} (hY : IsCEGOutput inst Y)
    {j : ℕ} (hj : j < Y.length) :
    Y[j].2.card ≤ inst.slots.card :=
  Finset.card_le_card ((hY.step_feasible j hj).subset.trans Finset.sdiff_subset)

end SpaceBounds

/-- Unconditional disproof of literal `O(k)` total slot storage in `Y` and `O(1)` working space
for `R` (`Th:Complexity`, `main.tex:282-285`): for every constant `C : ℕ`, there exists a
`1`-tag (`k = 1`), `(C + 1)`-slot (`m = C + 1`) MSTA instance such that every valid CEG output
`Y` stores `C + 1 > C · k` slot references in `Y` (and allocates a single working set of size
`C + 1 > C`). -/
theorem space_not_O_k_total_slots (C : ℕ) :
    ∃ inst : MSTAInstance ℕ ℕ ℕ ℕ,
      inst.tags.card = 1 ∧
      inst.slots.card = C + 1 ∧
      ∀ Y : List (ℕ × Finset ℕ), IsCEGOutput inst Y →
        C * inst.tags.card < totalStoredSlots Y ∧ ∃ p ∈ Y, C < p.2.card := by
  let inst : MSTAInstance ℕ ℕ ℕ ℕ := {
    slots := Finset.range (C + 1)
    tags := {0}
    zones := {0}
    zoneOf := fun _ ↦ 0
    zoneTrajs := fun _ ↦ Finset.range (C + 1)
    prob := fun s τ ↦ if s = τ then 1 else 0
    cost := fun _ _ ↦ 1
    demand := fun _ _ ↦ ((C + 1 : ℕ) : ℝ)
    budget := ((C + 1 : ℕ) : ℝ)
    slot_zone_mem := fun _ _ ↦ Finset.mem_singleton_self 0
    prob_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
    prob_le_one := fun _ _ ↦ by split_ifs <;> norm_num
    cost_nonneg := fun _ _ ↦ by norm_num
    demand_nonneg := fun _ _ ↦ by positivity
    budget_nonneg := by positivity
  }
  have hz0 : inst.zoneSlots 0 = Finset.range (C + 1) := by
    ext s; rw [MSTAInstance.mem_zoneSlots]; simp [inst]
  have hinf_eq : ∀ S ⊆ Finset.range (C + 1), inst.zonalInfluence 0 S = (S.card : ℝ) := by
    intro S hS
    have hsub : S ⊆ inst.zoneSlots 0 := by rwa [hz0]
    rw [inst.zonalInfluence_eq_influence_of_subset hsub]
    have hzo : ∀ s τ, inst.prob s τ = 0 ∨ inst.prob s τ = 1 := by
      intro s τ; simp only [inst]; split_ifs <;> simp
    rw [influence_eq_card_covered_of_zero_one hzo]
    have hfilt : ((inst.zoneTrajs 0).filter fun τ ↦ ∃ s ∈ S, inst.prob s τ = 1) = S := by
      ext τ
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, s, hsS, h1⟩
        simp only [inst] at h1
        by_cases hst : s = τ
        · exact hst ▸ hsS
        · simp [hst] at h1
      · intro hτ
        exact ⟨hS hτ, τ, hτ, by simp [inst]⟩
    rw [hfilt]
  have hcost_all : inst.allocCost 0 (Finset.range (C + 1)) = ((C + 1 : ℕ) : ℝ) := by
    have h1 : inst.allocCost 0 (Finset.range (C + 1)) =
        inst.allocCost 0 ((Finset.range (C + 1)).filter fun _ ↦ True) := by simp
    rw [h1, inst.allocCost_filter]
    simp [inst]
  refine ⟨inst, Finset.card_singleton 0, Finset.card_range (C + 1), fun Y hY ↦ ?_⟩
  have hYlen : Y.length = 1 := by
    apply le_antisymm
    · exact hY.length_le_tags.trans (by simp [inst])
    · by_contra hlt
      have hlen0 : Y.length = 0 := by omega
      have hnil : Y = [] := List.eq_nil_of_length_eq_zero hlen0
      subst hnil
      have hstop := hY.stopping 0 (by simp [inst]) (Finset.range (C + 1)) ?_
      · rw [List.length_nil, prefixSpent_zero, zero_add, hcost_all] at hstop
        exact lt_irrefl _ hstop
      · rw [List.length_nil, prefixUsedSlots_zero, Finset.sdiff_empty, tagFeasible_iff]
        refine ⟨Finset.Subset.refl _, fun z hz ↦ ?_⟩
        have hz' : z = 0 := Finset.mem_singleton.mp hz
        subst hz'
        rw [hinf_eq (Finset.range (C + 1)) (Finset.Subset.refl _), Finset.card_range]
  have hY0feas := hY.step_feasible 0 (by omega)
  have hY0sub : Y[0].2 ⊆ Finset.range (C + 1) := hY0feas.subset.trans Finset.sdiff_subset
  have hY0inf := hY0feas.zonal_ge (Finset.mem_singleton_self 0)
  rw [hinf_eq Y[0].2 hY0sub] at hY0inf
  simp only [inst] at hY0inf
  have hcardGe : C + 1 ≤ Y[0].2.card := by exact_mod_cast hY0inf
  have htotal : totalStoredSlots Y = Y[0].2.card := by
    cases Y with
    | nil => simp at hYlen
    | cons a tl =>
      cases tl with
      | nil => simp [totalStoredSlots]
      | cons b _ => simp at hYlen
  refine ⟨?_, Y[0], List.getElem_mem (by omega), by omega⟩
  rw [htotal]
  simp only [inst, Finset.card_singleton, mul_one]
  omega

/-! ### Loop / Oracle Operation-Count Complexity (`Th:Complexity`, `main.tex:282-285`) -/

/-- Exact number of inner `(round, remaining-tag, zone)` evaluations executed across `rounds`
iterations of Algorithm 1's `while` loop starting with `k` tags and `ℓ` zones. -/
def cegZoneOracleCalls (k ℓ rounds : ℕ) : ℕ :=
  ∑ r ∈ Finset.range rounds, (k - r) * ℓ

/-- Across at most `k` `while`-loop iterations (covering all accepted rounds and any final
terminating check), Algorithm 1 executes at most `k * (k + 1) / 2 * ℓ ≤ k ^ 2 * ℓ` zone calls. -/
theorem cegZoneOracleCalls_le (k ℓ rounds : ℕ) (hrounds : rounds ≤ k) :
    cegZoneOracleCalls k ℓ rounds ≤ k ^ 2 * ℓ := by
  calc
    cegZoneOracleCalls k ℓ rounds
        = ∑ r ∈ Finset.range rounds, (k - r) * ℓ := rfl
    _ ≤ ∑ _r ∈ Finset.range rounds, k * ℓ :=
          Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_right ℓ (Nat.sub_le k r)
    _ = rounds * (k * ℓ) := by simp
    _ ≤ k * (k * ℓ) := Nat.mul_le_mul_right (k * ℓ) hrounds
    _ = k ^ 2 * ℓ := by ring

/-- **Repaired Theorem 1 (`Th:Complexity`, `main.tex:282-285`)**: When each per-zone subroutine call
performs at most `c₁ * m * t + c₂ * m` elementary operations (scanning `≤ m` slots and evaluating
influence over `t` trajectories), the total operation count of Algorithm 1 (initialization `k`,
zone loop `cegZoneOracleCalls k ℓ rounds * (c₁ * m * t + c₂ * m)`, tag argmin `k ^ 2`, and budget
updates `k * m`) is `O(k ^ 2 * ℓ * m * t)` with explicit constant `c₁ + c₂ + 3`. -/
theorem ceg_oracle_work_bound {k ℓ m t rounds c₁ c₂ : ℕ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (ht : 1 ≤ t) (hrounds : rounds ≤ k) :
    k + cegZoneOracleCalls k ℓ rounds * (c₁ * m * t + c₂ * m) + k ^ 2 + k * m ≤
      (c₁ + c₂ + 3) * (k ^ 2 * ℓ * m * t) := by
  have hcalls := cegZoneOracleCalls_le k ℓ rounds hrounds
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have h1 : k ≤ k ^ 2 * ℓ * m * t := by
    calc
      k ≤ k ^ 2 := hk2
      _ ≤ k ^ 2 * ℓ := Nat.le_mul_of_pos_right _ hℓ
      _ ≤ k ^ 2 * ℓ * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ k ^ 2 * ℓ * m * t := Nat.le_mul_of_pos_right _ ht
  have h2 : k ^ 2 ≤ k ^ 2 * ℓ * m * t := by
    calc
      k ^ 2 ≤ k ^ 2 * ℓ := Nat.le_mul_of_pos_right _ hℓ
      _ ≤ k ^ 2 * ℓ * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ k ^ 2 * ℓ * m * t := Nat.le_mul_of_pos_right _ ht
  have h3 : k * m ≤ k ^ 2 * ℓ * m * t := by
    calc
      k * m ≤ k ^ 2 * m := Nat.mul_le_mul_right m hk2
      _ ≤ (k ^ 2 * ℓ) * m := Nat.mul_le_mul_right m (Nat.le_mul_of_pos_right _ hℓ)
      _ ≤ k ^ 2 * ℓ * m * t := Nat.le_mul_of_pos_right _ ht
  have h4 : cegZoneOracleCalls k ℓ rounds * (c₁ * m * t + c₂ * m) ≤
      (c₁ + c₂) * (k ^ 2 * ℓ * m * t) := by
    calc
      cegZoneOracleCalls k ℓ rounds * (c₁ * m * t + c₂ * m)
          ≤ (k ^ 2 * ℓ) * (c₁ * m * t + c₂ * m) := Nat.mul_le_mul_right _ hcalls
      _ ≤ (k ^ 2 * ℓ) * (c₁ * m * t + c₂ * m * t) := by
            refine Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)
            have hmt : m ≤ m * t := Nat.le_mul_of_pos_right m ht
            have hcm : c₂ * m ≤ c₂ * (m * t) := Nat.mul_le_mul_left c₂ hmt
            simpa [Nat.mul_assoc] using hcm
      _ = (c₁ + c₂) * (k ^ 2 * ℓ * m * t) := by ring
  linarith

/-! ### Uniform-Influence / Cardinality-Demand Polynomial-Time Regime (`TH2` Part 1 Repair) -/

section UniformBasics

variable {Slot Tag Zone Traj : Type*} [DecidableEq Slot] [DecidableEq Zone]

/-- An MSTA instance has *uniform zonal influence* with slot-count thresholds `req : Tag → Zone → ℕ`
when, within every zone `z`, a subset `S ⊆ inst.zoneSlots z` meets tag `t`'s demand if and only if
`req t z ≤ S.card`. This is the exact cardinality-demand regime assumed in `main.tex:294`
("only needs the minimum `p_i` costs between tags and all the slots"). -/
def IsUniformZoneInfluence (inst : MSTAInstance Slot Tag Zone Traj)
    (req : Tag → Zone → ℕ) : Prop :=
  ∀ t ∈ inst.tags, ∀ z ∈ inst.zones, ∀ S ⊆ inst.zoneSlots z,
    inst.demand t z ≤ inst.zonalInfluence z S ↔ req t z ≤ S.card

/-- Closed-form zonal influence when every slot in zone `z` has identical influence probability `q`
on every trajectory in `inst.zoneTrajs z`. -/
theorem zonalInfluence_eq_of_constant_prob (inst : MSTAInstance Slot Tag Zone Traj)
    {z : Zone} {q : ℝ} (hq : ∀ s ∈ inst.zoneSlots z, ∀ τ ∈ inst.zoneTrajs z, inst.prob s τ = q)
    {S : Finset Slot} (hS : S ⊆ inst.zoneSlots z) :
    inst.zonalInfluence z S = ((inst.zoneTrajs z).card : ℝ) * (1 - (1 - q) ^ S.card) := by
  rw [inst.zonalInfluence_eq_influence_of_subset hS]
  exact influence_const_prob fun s hs τ hτ ↦ hq s (hS hs) τ hτ

/-- Whenever every slot in each zone `z` shares a common influence probability `q z ∈ [0, 1]`
across `inst.zoneTrajs z`, the instance satisfies `IsUniformZoneInfluence` for an explicit
slot-count threshold `req t z`. -/
theorem isUniformZoneInfluence_of_constant_prob (inst : MSTAInstance Slot Tag Zone Traj)
    (q : Zone → ℝ)
    (hq0 : ∀ z ∈ inst.zones, 0 ≤ q z) (hq1 : ∀ z ∈ inst.zones, q z ≤ 1)
    (hq : ∀ z ∈ inst.zones, ∀ s ∈ inst.zoneSlots z, ∀ τ ∈ inst.zoneTrajs z,
      inst.prob s τ = q z) :
    ∃ req : Tag → Zone → ℕ, IsUniformZoneInfluence inst req := by
  classical
  let f (z : Zone) (c : ℕ) : ℝ := ((inst.zoneTrajs z).card : ℝ) * (1 - (1 - q z) ^ c)
  have hf_mono : ∀ z ∈ inst.zones, Monotone (f z) := by
    intro z hz a b hab
    have h0 : 0 ≤ 1 - q z := sub_nonneg.mpr (hq1 z hz)
    have h1 : 1 - q z ≤ 1 := sub_le_self 1 (hq0 z hz)
    have hpow : (1 - q z) ^ b ≤ (1 - q z) ^ a := pow_le_pow_of_le_one h0 h1 hab
    have hsub : 1 - (1 - q z) ^ a ≤ 1 - (1 - q z) ^ b := by linarith
    exact mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
  let req : Tag → Zone → ℕ := fun t z ↦
    if h : ∃ c ≤ (inst.zoneSlots z).card, inst.demand t z ≤ f z c then Nat.find h
    else (inst.zoneSlots z).card + 1
  refine ⟨req, fun t _ z hz S hS ↦ ?_⟩
  rw [zonalInfluence_eq_of_constant_prob inst (hq z hz) hS]
  change inst.demand t z ≤ f z S.card ↔ req t z ≤ S.card
  have hcardLe : S.card ≤ (inst.zoneSlots z).card := Finset.card_le_card hS
  by_cases hex : ∃ c ≤ (inst.zoneSlots z).card, inst.demand t z ≤ f z c
  · simp only [req, hex, ↓reduceDIte]
    constructor
    · intro hle
      exact Nat.find_min' hex ⟨hcardLe, hle⟩
    · intro hge
      have hspec := (Nat.find_spec hex).2
      exact hspec.trans (hf_mono z hz hge)
  · simp only [req, hex, ↓reduceDIte]
    constructor
    · intro hle
      exact False.elim (hex ⟨S.card, hcardLe, hle⟩)
    · intro hge
      omega

end UniformBasics

section UniformRegime

variable {Slot Tag Zone Traj : Type*} [DecidableEq Slot] [DecidableEq Zone]

/-- Core optimality lemma for uniform-influence zones: given a duplicate-free list `L` sorted in
nondecreasing order of non-negative cost `c`, the prefix of length `p ≤ L.length` achieves minimum
total cost among all subsets `S ⊆ L.toFinset` of cardinality at least `p`. -/
theorem cheapestK_minimizes_sum {α : Type*} [DecidableEq α] {c : α → ℝ}
    {L : List α} (hnodup : L.Nodup) (hsorted : L.Pairwise fun a b ↦ c a ≤ c b)
    (hc0 : ∀ a ∈ L, 0 ≤ c a) {p : ℕ} (hp : p ≤ L.length) {S : Finset α}
    (hSL : S ⊆ L.toFinset) (hSp : p ≤ S.card) :
    ∑ a ∈ (L.take p).toFinset, c a ≤ ∑ a ∈ S, c a := by
  classical
  let T : Finset α := (L.take p).toFinset
  have hTcard : T.card = p := by
    rw [List.toFinset_card_of_nodup (hnodup.take), List.length_take, Nat.min_eq_left hp]
  have hTsub : T ⊆ L.toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp ha))
  -- Every `a ∈ T \ S` precedes every `b ∈ S \ T` in `L`, so `c a ≤ c b`.
  have hle_cross : ∀ a ∈ T \ S, ∀ b ∈ S \ T, c a ≤ c b := by
    intro a ha b hb
    have haT : a ∈ L.take p := List.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1
    have hbL : b ∈ L := List.mem_toFinset.mp (hSL (Finset.mem_sdiff.mp hb).1)
    have hbNotT : b ∉ L.take p := by
      intro hm; exact (Finset.mem_sdiff.mp hb).2 (List.mem_toFinset.mpr hm)
    have hsplit : L = L.take p ++ L.drop p := (List.take_append_drop p L).symm
    have hbDrop : b ∈ L.drop p := by
      rw [hsplit, List.mem_append] at hbL
      exact hbL.resolve_left hbNotT
    have hpw : (L.take p ++ L.drop p).Pairwise (fun x y ↦ c x ≤ c y) := hsplit ▸ hsorted
    exact (List.pairwise_append.mp hpw).2.2 a haT b hbDrop
  have hcard_diff : (T \ S).card ≤ (S \ T).card := by
    have h1 : (T \ S).card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
    have h2 : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
    have hinter : (T ∩ S).card = (S ∩ T).card := by rw [Finset.inter_comm]
    omega
  have hdiff_sum : ∑ a ∈ T \ S, c a ≤ ∑ b ∈ S \ T, c b := by
    by_cases hne : (T \ S).Nonempty
    · obtain ⟨a₀, ha₀Mem, ha₀Max⟩ := Finset.exists_max_image (T \ S) c hne
      have hc_a₀ : 0 ≤ c a₀ :=
        hc0 a₀ (List.mem_toFinset.mp (hTsub (Finset.mem_sdiff.mp ha₀Mem).1))
      have hcardR : ((T \ S).card : ℝ) ≤ ((S \ T).card : ℝ) := by exact_mod_cast hcard_diff
      calc
        ∑ a ∈ T \ S, c a ≤ ∑ _a ∈ T \ S, c a₀ := Finset.sum_le_sum fun a ha ↦ ha₀Max a ha
        _ = ((T \ S).card : ℝ) * c a₀ := by simp
        _ ≤ ((S \ T).card : ℝ) * c a₀ := mul_le_mul_of_nonneg_right hcardR hc_a₀
        _ = ∑ _b ∈ S \ T, c a₀ := by simp
        _ ≤ ∑ b ∈ S \ T, c b := Finset.sum_le_sum fun b hb ↦ hle_cross a₀ ha₀Mem b hb
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]
      exact Finset.sum_nonneg fun b hb ↦
        hc0 b (List.mem_toFinset.mp (hSL (Finset.mem_sdiff.mp hb).1))
  have hTsplit : ∑ a ∈ T, c a = (∑ a ∈ T \ S, c a) + ∑ a ∈ T ∩ S, c a := by
    have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := T) (s₂ := S)) (f := c)
    rw [Finset.sdiff_inter_self_left] at h
    exact h.symm
  have hSsplit : ∑ b ∈ S, c b = (∑ b ∈ S \ T, c b) + ∑ b ∈ S ∩ T, c b := by
    have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := T)) (f := c)
    rw [Finset.sdiff_inter_self_left] at h
    exact h.symm
  rw [hTsplit, hSsplit, Finset.inter_comm S T]
  linarith

/-- Sorting-based per-zone cheapest-`p` slot selector: returns `some S` with the `p` cheapest
available slots in zone `z` when at least `p` slots remain, and `none` otherwise. -/
noncomputable def selectCheapestZoneSlots (inst : MSTAInstance Slot Tag Zone Traj)
    (avail : List Slot) (t : Tag) (z : Zone) (p : ℕ) : Option (Finset Slot) :=
  let zoneList := avail.filter fun s ↦ decide (inst.zoneOf s = z)
  if p ≤ zoneList.length then
    let sorted := zoneList.mergeSort
      (fun a b ↦ @decide (inst.cost a t ≤ inst.cost b t) (Classical.propDecidable _))
    some (sorted.take p).toFinset
  else none

/-- Per-tag cheapest feasible slot selector across all zones `zonesList` (exact polynomial-time
implementation of Lines 5-11 of Algorithm 1 in the uniform-influence regime). -/
noncomputable def selectCheapestTagSlots (inst : MSTAInstance Slot Tag Zone Traj)
    (req : Tag → Zone → ℕ) (zonesList : List Zone) (avail : List Slot) (t : Tag) :
    Option (Finset Slot) :=
  zonesList.foldr (fun z acc ↦
    match acc, selectCheapestZoneSlots inst avail t z (req t z) with
    | some Sacc, some Sz => some (Sz ∪ Sacc)
    | _, _ => none) (some ∅)

omit [DecidableEq Slot] [DecidableEq Zone] in
private lemma allocCost_eq_sum_helper (inst : MSTAInstance Slot Tag Zone Traj)
    (t : Tag) (S : Finset Slot) :
    inst.allocCost t S = ∑ s ∈ S, inst.cost s t := by
  have h1 : inst.allocCost t S = inst.allocCost t (S.filter fun _ ↦ True) := by simp
  rw [h1, inst.allocCost_filter]
  simp

private lemma selectCheapestZoneSlots_spec {inst : MSTAInstance Slot Tag Zone Traj}
    {req : Tag → Zone → ℕ} (hunif : IsUniformZoneInfluence inst req)
    {avail : List Slot} (hnodup : avail.Nodup) (havail : avail.toFinset ⊆ inst.slots)
    {t : Tag} (ht : t ∈ inst.tags) {z : Zone} (hz : z ∈ inst.zones) :
    (∀ R, selectCheapestZoneSlots inst avail t z (req t z) = some R →
      ZoneFeasible inst avail.toFinset t z R ∧ R.card = req t z ∧
      ∀ S', ZoneFeasible inst avail.toFinset t z S' →
        inst.allocCost t R ≤ inst.allocCost t S') ∧
    (selectCheapestZoneSlots inst avail t z (req t z) = none →
      ∀ S', ¬ ZoneFeasible inst avail.toFinset t z S') := by
  classical
  let zoneList := avail.filter fun s ↦ decide (inst.zoneOf s = z)
  have hzoneList_nodup : zoneList.Nodup := hnodup.filter _
  have hzoneList_toFinset : zoneList.toFinset = avail.toFinset ∩ inst.zoneSlots z := by
    ext s
    simp only [zoneList, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_inter,
      MSTAInstance.mem_zoneSlots]
    constructor
    · rintro ⟨hs, hsz⟩; exact ⟨hs, havail (List.mem_toFinset.mpr hs), hsz⟩
    · rintro ⟨hs, _, hsz⟩; exact ⟨hs, hsz⟩
  have hle_iff : ∀ S' : Finset Slot,
      ZoneFeasible inst avail.toFinset t z S' ↔
        S' ⊆ zoneList.toFinset ∧ req t z ≤ S'.card := by
    intro S'
    rw [zoneFeasible_iff, hzoneList_toFinset]
    constructor
    · rintro ⟨hsub, hinf⟩
      have hsubZ : S' ⊆ inst.zoneSlots z := hsub.trans Finset.inter_subset_right
      exact ⟨hsub, (hunif t ht z hz S' hsubZ).mp hinf⟩
    · rintro ⟨hsub, hcard⟩
      have hsubZ : S' ⊆ inst.zoneSlots z := hsub.trans Finset.inter_subset_right
      exact ⟨hsub, (hunif t ht z hz S' hsubZ).mpr hcard⟩
  by_cases hp : req t z ≤ zoneList.length
  · let leCost : Slot → Slot → Bool := fun a b ↦ decide (inst.cost a t ≤ inst.cost b t)
    let sorted := zoneList.mergeSort leCost
    have hperm : sorted.Perm zoneList := List.mergeSort_perm zoneList leCost
    have hsorted_nodup : sorted.Nodup := hperm.nodup_iff.mpr hzoneList_nodup
    have hsorted_toFinset : sorted.toFinset = zoneList.toFinset := by
      ext s; simp only [List.mem_toFinset]; exact hperm.mem_iff
    have hsorted_len : sorted.length = zoneList.length := hperm.length_eq
    have hpw_bool : sorted.Pairwise (fun a b ↦ leCost a b = true) := by
      refine List.pairwise_mergeSort ?_ ?_ zoneList
      · intro a b c hab hbc
        simp only [leCost, decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc
      · intro a b
        simp only [leCost]
        rcases le_total (inst.cost a t) (inst.cost b t) with h | h
        · simp [h]
        · simp [h]
    have hpw : sorted.Pairwise (fun a b ↦ inst.cost a t ≤ inst.cost b t) :=
      hpw_bool.imp fun h ↦ of_decide_eq_true (p := inst.cost _ t ≤ inst.cost _ t) h
    have hsel : selectCheapestZoneSlots inst avail t z (req t z) =
        some (sorted.take (req t z)).toFinset := by
      unfold selectCheapestZoneSlots
      dsimp only
      simp only [zoneList, hp, ↓reduceIte, sorted, leCost]
    rw [hsel]
    refine ⟨?_, by simp⟩
    intro R hR
    injection hR with hReq
    subst hReq
    have hcardR : (sorted.take (req t z)).toFinset.card = req t z := by
      rw [List.toFinset_card_of_nodup hsorted_nodup.take, List.length_take,
        Nat.min_eq_left (hsorted_len ▸ hp)]
    have hsubR : (sorted.take (req t z)).toFinset ⊆ zoneList.toFinset := by
      rw [← hsorted_toFinset]
      intro s hs
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hs))
    refine ⟨(hle_iff _).mpr ⟨hsubR, hcardR.ge⟩, hcardR, fun S' hS' ↦ ?_⟩
    obtain ⟨hS'sub, hS'card⟩ := (hle_iff S').mp hS'
    rw [allocCost_eq_sum_helper, allocCost_eq_sum_helper]
    exact cheapestK_minimizes_sum hsorted_nodup hpw
      (fun a _ ↦ inst.cost_nonneg a t) (hsorted_len ▸ hp)
      (hsorted_toFinset ▸ hS'sub) hS'card
  · have hsel : selectCheapestZoneSlots inst avail t z (req t z) = none := by
      unfold selectCheapestZoneSlots
      dsimp only
      simp only [zoneList, hp, ↓reduceIte]
    rw [hsel]
    refine ⟨by simp, fun _ S' hS' ↦ ?_⟩
    obtain ⟨hS'sub, hS'card⟩ := (hle_iff S').mp hS'
    have hle := Finset.card_le_card hS'sub
    rw [List.toFinset_card_of_nodup hzoneList_nodup] at hle
    omega

private lemma selectCheapestTagSlots_spec {inst : MSTAInstance Slot Tag Zone Traj}
    {req : Tag → Zone → ℕ} (hunif : IsUniformZoneInfluence inst req)
    {zonesList : List Zone} (hzEq : zonesList.toFinset = inst.zones)
    {avail : List Slot} (hnodup : avail.Nodup) (havail : avail.toFinset ⊆ inst.slots)
    {t : Tag} (ht : t ∈ inst.tags) :
    (∀ S, selectCheapestTagSlots inst req zonesList avail t = some S →
      TagFeasible inst avail.toFinset t S ∧
      S.card ≤ ∑ z ∈ inst.zones, req t z ∧
      ∀ S', TagFeasible inst avail.toFinset t S' →
        inst.allocCost t S ≤ inst.allocCost t S') ∧
    (selectCheapestTagSlots inst req zonesList avail t = none →
      ∀ S', ¬ TagFeasible inst avail.toFinset t S') := by
  classical
  let R : Zone → Finset Slot := fun w ↦
    (selectCheapestZoneSlots inst avail t w (req t w)).getD ∅
  have hfold : ∀ (zs : List Zone), zs.toFinset ⊆ inst.zones →
      (∀ S, zs.foldr (fun z acc ↦
          match acc, selectCheapestZoneSlots inst avail t z (req t z) with
          | some Sacc, some Sz => some (Sz ∪ Sacc)
          | _, _ => none) (some ∅) = some S →
        S = zs.toFinset.biUnion R ∧
        ∀ z ∈ zs.toFinset, selectCheapestZoneSlots inst avail t z (req t z) = some (R z)) ∧
      (zs.foldr (fun z acc ↦
          match acc, selectCheapestZoneSlots inst avail t z (req t z) with
          | some Sacc, some Sz => some (Sz ∪ Sacc)
          | _, _ => none) (some ∅) = none →
        ∃ z ∈ zs.toFinset, selectCheapestZoneSlots inst avail t z (req t z) = none) := by
    intro zs
    induction zs with
    | nil =>
      intro _
      refine ⟨fun S hS ↦ ?_, by simp⟩
      injection hS with hSeq
      subst hSeq
      exact ⟨by simp, by simp⟩
    | cons z tl ih =>
      intro hsub
      have htlSub : tl.toFinset ⊆ inst.zones := fun w hw ↦ hsub (by simp [hw])
      obtain ⟨ihSome, ihNone⟩ := ih htlSub
      cases hacc : tl.foldr (fun z acc ↦
          match acc, selectCheapestZoneSlots inst avail t z (req t z) with
          | some Sacc, some Sz => some (Sz ∪ Sacc)
          | _, _ => none) (some ∅) with
      | none =>
        simp only [List.foldr_cons, hacc]
        refine ⟨by simp, fun _ ↦ ?_⟩
        obtain ⟨w, hw, hfail⟩ := ihNone hacc
        exact ⟨w, by simp [hw], hfail⟩
      | some Sacc =>
        cases hsz : selectCheapestZoneSlots inst avail t z (req t z) with
        | none =>
          simp only [List.foldr_cons, hacc, hsz]
          exact ⟨by simp, fun _ ↦ ⟨z, by simp, hsz⟩⟩
        | some Sz =>
          simp only [List.foldr_cons, hacc, hsz]
          refine ⟨fun S hS ↦ ?_, by simp⟩
          injection hS with hSeq
          subst hSeq
          obtain ⟨hSaccEq, htlSpec⟩ := ihSome Sacc hacc
          have hRz : R z = Sz := by simp [R, hsz]
          refine ⟨?_, ?_⟩
          · rw [hSaccEq, List.toFinset_cons, Finset.biUnion_insert, hRz]
          · intro w hw
            rw [List.toFinset_cons, Finset.mem_insert] at hw
            rcases hw with rfl | hwtl
            · rw [hRz]; exact hsz
            · exact htlSpec w hwtl
  obtain ⟨hSome, hNone⟩ := hfold zonesList (hzEq ▸ Finset.Subset.refl _)
  constructor
  · intro S hS
    obtain ⟨hSeq, hRspec⟩ := hSome S hS
    rw [hzEq] at hSeq hRspec
    have hR : ∀ z ∈ inst.zones, ZoneFeasible inst avail.toFinset t z (R z) ∧
        ∀ S', ZoneFeasible inst avail.toFinset t z S' →
          inst.allocCost t (R z) ≤ inst.allocCost t S' := by
      intro z hz
      have hspec := (selectCheapestZoneSlots_spec hunif hnodup havail ht hz).1 (R z) (hRspec z hz)
      exact ⟨hspec.1, hspec.2.2⟩
    obtain ⟨htag, hmin⟩ := zoneMinCost_biUnion_minimizes_tagFeasible inst havail hR
    have hcard : S.card ≤ ∑ z ∈ inst.zones, req t z := by
      rw [hSeq]
      calc
        (inst.zones.biUnion R).card ≤ ∑ z ∈ inst.zones, (R z).card := Finset.card_biUnion_le
        _ = ∑ z ∈ inst.zones, req t z := by
              refine Finset.sum_congr rfl fun z hz ↦ ?_
              exact ((selectCheapestZoneSlots_spec hunif hnodup havail ht hz).1 (R z)
                (hRspec z hz)).2.1
    exact ⟨hSeq ▸ htag, hcard, hSeq ▸ hmin⟩
  · intro hnone S' hS'
    obtain ⟨z, hz, hznone⟩ := hNone hnone
    rw [hzEq] at hz
    have hfail := (selectCheapestZoneSlots_spec hunif hnodup havail ht hz).2 hznone
      (S' ∩ inst.zoneSlots z)
    apply hfail
    rw [zoneFeasible_iff]
    refine ⟨Finset.inter_subset_inter_right hS'.subset, ?_⟩
    rw [inst.zonalInfluence_inter_zoneSlots]
    exact hS'.zonal_ge hz

end UniformRegime

section UniformLoop

variable {Slot Tag Zone Traj : Type*} [DecidableEq Slot] [DecidableEq Tag] [DecidableEq Zone]

/-- Exact polynomial-time execution of Algorithm 1 in the uniform-influence regime:
given duplicate-free lists of tags, slots, and zones, runs up to `fuel` greedy rounds by selecting
for each remaining tag the cheapest `req t z` remaining slots in each zone `z`. -/
noncomputable def uniformCEGLoop (inst : MSTAInstance Slot Tag Zone Traj)
    (req : Tag → Zone → ℕ) (zonesList : List Zone) :
    ℕ → List Tag → List Slot → ℝ → List (Tag × Finset Slot)
  | 0, _, _, _ => []
  | fuel + 1, remTags, availSlots, spent =>
    let cands : List (Tag × Finset Slot) :=
      remTags.filterMap fun t ↦
        (selectCheapestTagSlots inst req zonesList availSlots t).map fun S ↦ (t, S)
    match cands with
    | [] => []
    | hd :: tl =>
      let best := tl.foldl (fun acc p ↦
        @ite _ (inst.allocCost p.1 p.2 < inst.allocCost acc.1 acc.2)
          (Classical.propDecidable _) p acc) hd
      @ite _ (spent + inst.allocCost best.1 best.2 ≤ inst.budget) (Classical.propDecidable _)
        (best :: uniformCEGLoop inst req zonesList fuel
          (remTags.erase best.1)
          (availSlots.filter fun s ↦ decide (s ∉ best.2))
          (spent + inst.allocCost best.1 best.2))
        []

/-- Top-level polynomial-time uniform-influence CEG execution starting from duplicate-free lists
of `inst.tags`, `inst.slots`, and `inst.zones`. -/
noncomputable def uniformCEG (inst : MSTAInstance Slot Tag Zone Traj)
    (req : Tag → Zone → ℕ) (tagsList : List Tag) (slotsList : List Slot)
    (zonesList : List Zone) : List (Tag × Finset Slot) :=
  uniformCEGLoop inst req zonesList tagsList.length tagsList slotsList 0

omit [DecidableEq Slot] [DecidableEq Tag] [DecidableEq Zone] in
private lemma foldl_minCost_spec {inst : MSTAInstance Slot Tag Zone Traj}
    [DecidableRel (fun x y : ℝ ↦ x < y)]
    (l : List (Tag × Finset Slot)) (init : Tag × Finset Slot) :
    let best := l.foldl (fun acc p ↦
      if inst.allocCost p.1 p.2 < inst.allocCost acc.1 acc.2 then p else acc) init
    best ∈ init :: l ∧
      inst.allocCost best.1 best.2 ≤ inst.allocCost init.1 init.2 ∧
      ∀ p ∈ l, inst.allocCost best.1 best.2 ≤ inst.allocCost p.1 p.2 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    let next := if inst.allocCost x.1 x.2 < inst.allocCost init.1 init.2 then x else init
    obtain ⟨hmem, hinit, hxs⟩ := ih next
    have hnext_mem : next ∈ init :: x :: xs := by
      dsimp [next]
      split_ifs <;> simp
    have hnext_init : inst.allocCost next.1 next.2 ≤ inst.allocCost init.1 init.2 := by
      dsimp [next]; split_ifs with h <;> [exact le_of_lt h; exact le_rfl]
    have hnext_x : inst.allocCost next.1 next.2 ≤ inst.allocCost x.1 x.2 := by
      dsimp [next]; split_ifs with h
      · exact le_rfl
      · exact not_lt.mp h
    refine ⟨?_, hinit.trans hnext_init, ?_⟩
    · rcases List.mem_cons.mp hmem with heq | hm
      · rw [heq]; exact hnext_mem
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hinit.trans hnext_x
      · exact hxs p hp'

private lemma uniformCEGLoop_spec {inst : MSTAInstance Slot Tag Zone Traj}
    {req : Tag → Zone → ℕ} (hunif : IsUniformZoneInfluence inst req)
    {zonesList : List Zone} (hzEq : zonesList.toFinset = inst.zones) :
    ∀ (fuel : ℕ) (remTags : List Tag) (availSlots : List Slot) (spent : ℝ),
      remTags.Nodup → remTags.toFinset ⊆ inst.tags → remTags.length ≤ fuel →
      availSlots.Nodup → availSlots.toFinset ⊆ inst.slots →
      let Y := uniformCEGLoop inst req zonesList fuel remTags availSlots spent
      (∀ (j : ℕ) (hj : j < Y.length), Y[j].1 ∈ remTags.toFinset \ prefixUsedTags Y j) ∧
      (∀ (j : ℕ) (hj : j < Y.length),
        TagFeasible inst (availSlots.toFinset \ prefixUsedSlots Y j) Y[j].1 Y[j].2) ∧
      (∀ p ∈ Y, p.2.card ≤ ∑ z ∈ inst.zones, req p.1 z) ∧
      (∀ (j : ℕ) (hj : j < Y.length),
        ∀ t' ∈ remTags.toFinset \ prefixUsedTags Y j, ∀ S',
          TagFeasible inst (availSlots.toFinset \ prefixUsedSlots Y j) t' S' →
          inst.allocCost Y[j].1 Y[j].2 ≤ inst.allocCost t' S') ∧
      (∀ (j : ℕ) (hj : j < Y.length),
        spent + prefixSpent inst Y j + inst.allocCost Y[j].1 Y[j].2 ≤ inst.budget) ∧
      (∀ t' ∈ remTags.toFinset \ prefixUsedTags Y Y.length, ∀ S',
        TagFeasible inst (availSlots.toFinset \ prefixUsedSlots Y Y.length) t' S' →
        inst.budget < spent + prefixSpent inst Y Y.length + inst.allocCost t' S') := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro remTags availSlots spent _ _ hlen _ _
    have hnil : remTags = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    simp [uniformCEGLoop]
  | succ fuel ih =>
    intro remTags availSlots spent hremNodup hremSub hremLen havailNodup havailSub
    let cands : List (Tag × Finset Slot) :=
      remTags.filterMap fun t ↦
        (selectCheapestTagSlots inst req zonesList availSlots t).map fun S ↦ (t, S)
    cases hcands : cands with
    | nil =>
      have hYeq : uniformCEGLoop inst req zonesList (fuel + 1) remTags availSlots spent = [] := by
        unfold uniformCEGLoop
        dsimp only
        change (match cands with | [] => [] | hd :: tl => _) = []
        rw [hcands]
      rw [hYeq]
      refine ⟨by simp, by simp, by simp, by simp, by simp, ?_⟩
      intro t' ht' S' hS'
      exfalso
      rw [List.length_nil, prefixUsedTags_zero, Finset.sdiff_empty, List.mem_toFinset] at ht'
      rw [List.length_nil, prefixUsedSlots_zero, Finset.sdiff_empty] at hS'
      have ht'Tags : t' ∈ inst.tags := hremSub (List.mem_toFinset.mpr ht')
      cases hsel : selectCheapestTagSlots inst req zonesList availSlots t' with
      | none =>
        exact (selectCheapestTagSlots_spec hunif hzEq havailNodup havailSub ht'Tags).2 hsel S' hS'
      | some S =>
        have hmem : (t', S) ∈ cands := by
          rw [List.mem_filterMap]
          exact ⟨t', ht', by simp [hsel]⟩
        rw [hcands] at hmem
        exact List.not_mem_nil hmem
    | cons hd tl =>
      let best := tl.foldl (fun acc p ↦
        if inst.allocCost p.1 p.2 < inst.allocCost acc.1 acc.2 then p else acc) hd
      have hbestFold := foldl_minCost_spec (inst := inst) tl hd
      have hbestMemCands : best ∈ cands := hcands ▸ hbestFold.1
      rw [List.mem_filterMap] at hbestMemCands
      obtain ⟨tB, htBRem, htBSel⟩ := hbestMemCands
      cases hselB : selectCheapestTagSlots inst req zonesList availSlots tB with
      | none => simp [hselB] at htBSel
      | some SB =>
        simp only [hselB, Option.map_some, Option.some.injEq] at htBSel
        have htBTags : tB ∈ inst.tags := hremSub (List.mem_toFinset.mpr htBRem)
        obtain ⟨hSBFeas, hSBCard, hSBMin⟩ :=
          (selectCheapestTagSlots_spec hunif hzEq havailNodup havailSub htBTags).1 SB hselB
        have hbestEq : best = (tB, SB) := htBSel.symm
        have hbestMinGlobal : ∀ t' ∈ remTags.toFinset, ∀ S',
            TagFeasible inst availSlots.toFinset t' S' →
            inst.allocCost best.1 best.2 ≤ inst.allocCost t' S' := by
          intro t' ht' S' hS'
          have ht'Tags : t' ∈ inst.tags := hremSub ht'
          cases hsel' : selectCheapestTagSlots inst req zonesList availSlots t' with
          | none =>
            exact False.elim
              ((selectCheapestTagSlots_spec hunif hzEq havailNodup havailSub ht'Tags).2
                hsel' S' hS')
          | some S0 =>
            have hS0Min :=
              ((selectCheapestTagSlots_spec hunif hzEq havailNodup havailSub ht'Tags).1
                S0 hsel').2.2 S' hS'
            have hmemC : (t', S0) ∈ cands := by
              rw [List.mem_filterMap]
              exact ⟨t', List.mem_toFinset.mp ht', by simp [hsel']⟩
            simp only [hcands, List.mem_cons] at hmemC
            have hle1 : inst.allocCost best.1 best.2 ≤ inst.allocCost t' S0 := by
              rcases hmemC with heq | hmemTl
              · have h1 : inst.allocCost best.1 best.2 ≤ inst.allocCost hd.1 hd.2 := hbestFold.2.1
                rw [← heq] at h1
                exact h1
              · exact hbestFold.2.2 (t', S0) hmemTl
            exact hle1.trans hS0Min
        have hstepEq : uniformCEGLoop inst req zonesList (fuel + 1) remTags availSlots spent =
            if spent + inst.allocCost best.1 best.2 ≤ inst.budget then
              best :: uniformCEGLoop inst req zonesList fuel
                (remTags.erase best.1)
                (availSlots.filter fun s ↦ decide (s ∉ best.2))
                (spent + inst.allocCost best.1 best.2)
            else [] := by
          rw [uniformCEGLoop]
          dsimp only
          rw [show (remTags.filterMap fun t ↦
            (selectCheapestTagSlots inst req zonesList availSlots t).map fun S ↦ (t, S)) =
            hd :: tl from hcands]
        by_cases hfit : spent + inst.allocCost best.1 best.2 ≤ inst.budget
        · let remNext := remTags.erase best.1
          let availNext := availSlots.filter fun s ↦ decide (s ∉ best.2)
          let Y' := uniformCEGLoop inst req zonesList fuel remNext availNext
            (spent + inst.allocCost best.1 best.2)
          have hYeq : uniformCEGLoop inst req zonesList (fuel + 1) remTags availSlots spent =
              best :: Y' := by
            rw [hstepEq]; simp only [hfit, ↓reduceIte, Y', remNext, availNext]
          have hremNext_nodup : remNext.Nodup := hremNodup.erase _
          have hremNext_toFinset : remNext.toFinset = remTags.toFinset.erase best.1 := by
            ext t
            simp only [remNext, List.mem_toFinset, Finset.mem_erase,
              hremNodup.mem_erase_iff]
          have hremNext_sub : remNext.toFinset ⊆ inst.tags := by
            rw [hremNext_toFinset]
            exact (Finset.erase_subset _ _).trans hremSub
          have hremNext_len : remNext.length ≤ fuel := by
            have hbMem : best.1 ∈ remTags := hbestEq ▸ htBRem
            have hlenE : remNext.length = remTags.length - 1 := List.length_erase_of_mem hbMem
            have hpos : 0 < remTags.length := List.length_pos_of_mem hbMem
            omega
          have havailNext_nodup : availNext.Nodup := havailNodup.filter _
          have havailNext_toFinset : availNext.toFinset = availSlots.toFinset \ best.2 := by
            ext s
            simp [availNext]
          have havailNext_sub : availNext.toFinset ⊆ inst.slots := by
            rw [havailNext_toFinset]
            exact Finset.sdiff_subset.trans havailSub
          obtain ⟨ihTag, ihFeas, ihCard, ihMin, ihBud, ihStop⟩ :=
            ih remNext availNext (spent + inst.allocCost best.1 best.2)
              hremNext_nodup hremNext_sub hremNext_len havailNext_nodup havailNext_sub
          have hdiffTag : ∀ j, remTags.toFinset \ prefixUsedTags (best :: Y') (j + 1) =
              remNext.toFinset \ prefixUsedTags Y' j := by
            intro j
            rw [prefixUsedTags_cons_succ, hremNext_toFinset]
            ext t
            simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            tauto
          have hdiffSlot : ∀ j, availSlots.toFinset \ prefixUsedSlots (best :: Y') (j + 1) =
              availNext.toFinset \ prefixUsedSlots Y' j := by
            intro j
            rw [prefixUsedSlots_cons_succ, havailNext_toFinset]
            ext s
            simp [Finset.mem_sdiff, Finset.mem_union]
            tauto
          rw [hYeq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j hj
            cases j with
            | zero =>
              rw [prefixUsedTags_zero, Finset.sdiff_empty]
              exact List.mem_toFinset.mpr (hbestEq ▸ htBRem)
            | succ j' =>
              rw [hdiffTag j']
              exact ihTag j' (by simpa using hj)
          · intro j hj
            cases j with
            | zero =>
              rw [prefixUsedSlots_zero, Finset.sdiff_empty]
              simpa [hbestEq] using hSBFeas
            | succ j' =>
              rw [hdiffSlot j']
              exact ihFeas j' (by simpa using hj)
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · simpa [hbestEq] using hSBCard
            · exact ihCard p hp'
          · intro j hj t' ht' S' hS'
            cases j with
            | zero =>
              rw [prefixUsedTags_zero, Finset.sdiff_empty] at ht'
              rw [prefixUsedSlots_zero, Finset.sdiff_empty] at hS'
              exact hbestMinGlobal t' ht' S' hS'
            | succ j' =>
              rw [hdiffTag j'] at ht'
              rw [hdiffSlot j'] at hS'
              exact ihMin j' (by simpa using hj) t' ht' S' hS'
          · intro j hj
            cases j with
            | zero =>
              rw [prefixSpent_zero, add_zero]
              exact hfit
            | succ j' =>
              rw [prefixSpent_cons_succ, ← add_assoc]
              exact ihBud j' (by simpa using hj)
          · intro t' ht' S' hS'
            rw [List.length_cons, hdiffTag Y'.length] at ht'
            rw [List.length_cons, hdiffSlot Y'.length] at hS'
            rw [List.length_cons, prefixSpent_cons_succ, ← add_assoc]
            exact ihStop t' ht' S' hS'
        · push Not at hfit
          have hYeq :
              uniformCEGLoop inst req zonesList (fuel + 1) remTags availSlots spent = [] := by
            have hnot : ¬ (spent + inst.allocCost best.1 best.2 ≤ inst.budget) := not_le.mpr hfit
            rw [hstepEq]; simp only [hnot, ↓reduceIte]
          rw [hYeq]
          refine ⟨by simp, by simp, by simp, by simp, by simp, ?_⟩
          intro t' ht' S' hS'
          rw [List.length_nil, prefixUsedTags_zero, Finset.sdiff_empty] at ht'
          rw [List.length_nil, prefixUsedSlots_zero, Finset.sdiff_empty] at hS'
          rw [List.length_nil, prefixSpent_zero, add_zero]
          have hle := hbestMinGlobal t' ht' S' hS'
          linarith

/-- **Repaired Theorem 2 (`TH2`, Part 1 + Part 2 in the uniform-influence regime)**:
`uniformCEG` produces a valid exact-oracle CEG output (`IsCEGOutput inst`). -/
theorem uniformCEG_isCEGOutput {inst : MSTAInstance Slot Tag Zone Traj}
    {req : Tag → Zone → ℕ} (hunif : IsUniformZoneInfluence inst req)
    {tagsList : List Tag} (htNodup : tagsList.Nodup) (htEq : tagsList.toFinset = inst.tags)
    {slotsList : List Slot} (hsNodup : slotsList.Nodup) (hsEq : slotsList.toFinset = inst.slots)
    {zonesList : List Zone} (hzEq : zonesList.toFinset = inst.zones) :
    IsCEGOutput inst (uniformCEG inst req tagsList slotsList zonesList) := by
  rw [uniformCEG]
  obtain ⟨h1, h2, _, h4, h5, h6⟩ :=
    uniformCEGLoop_spec hunif hzEq tagsList.length tagsList slotsList 0
      htNodup (htEq ▸ Finset.Subset.refl _) le_rfl hsNodup (hsEq ▸ Finset.Subset.refl _)
  rw [htEq] at h1 h4 h6
  rw [hsEq] at h2 h4 h6
  exact ⟨h1, h2, h4, fun j hj ↦ by simpa using h5 j hj, fun t' ht' S' hS' ↦ by
    simpa using h6 t' ht' S' hS'⟩

/-- **Theorem 2 (`TH2`) approximation guarantee in the uniform-influence regime** using the paper's
exact parameter `P* = max_{j ∈ T} P_j` where `P_j = ∑_{z ∈ Z} req j z` (`main.tex:291`). -/
theorem uniformCEG_approx_guarantee {inst : MSTAInstance Slot Tag Zone Traj}
    {req : Tag → Zone → ℕ} (hunif : IsUniformZoneInfluence inst req)
    {tagsList : List Tag} (htNodup : tagsList.Nodup) (htEq : tagsList.toFinset = inst.tags)
    {slotsList : List Slot} (hsNodup : slotsList.Nodup) (hsEq : slotsList.toFinset = inst.slots)
    {zonesList : List Zone} (hzEq : zonesList.toFinset = inst.zones) :
    optHandledCount inst ≤
      (inst.tags.sup (fun t ↦ ∑ z ∈ inst.zones, req t z) + 1) *
        (uniformCEG inst req tagsList slotsList zonesList).length := by
  have hY := uniformCEG_isCEGOutput hunif htNodup htEq hsNodup hsEq hzEq
  obtain ⟨_, _, hCard, _, _, _⟩ :=
    uniformCEGLoop_spec hunif hzEq tagsList.length tagsList slotsList 0
      htNodup (htEq ▸ Finset.Subset.refl _) le_rfl hsNodup (hsEq ▸ Finset.Subset.refl _)
  obtain ⟨Q, hQ⟩ := exists_optAllocation inst
  rw [← hQ]
  refine ceg_approx_guarantee hY ?_ Q
  intro p hp
  have hle1 := hCard p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have hpTag : (uniformCEG inst req tagsList slotsList zonesList)[i].1 ∈ inst.tags :=
    (Finset.mem_sdiff.mp (hY.step_tag_mem i hi)).1
  exact hle1.trans (Finset.le_sup (f := fun t ↦ ∑ z ∈ inst.zones, req t z) hpTag)

end UniformLoop

/-- Explicit polynomial operation-count bound for `uniformCEG` (`main.tex:291, 294`): across at
most `k` rounds, `k` remaining tags, and `ℓ` zones, sorting/selecting from `≤ m` slots takes at
most `m ^ 2` comparisons per zone call, yielding `O(k ^ 2 * ℓ * m ^ 2)` total elementary steps
(polynomial in `k, ℓ, m`). -/
theorem uniformCEG_work_bound {k ℓ m rounds : ℕ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hrounds : rounds ≤ k) :
    k + cegZoneOracleCalls k ℓ rounds * (m ^ 2 + m) + k ^ 2 + k * m ≤
      5 * (k ^ 2 * ℓ * m ^ 2) := by
  have hcalls := cegZoneOracleCalls_le k ℓ rounds hrounds
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hm2_pos : 1 ≤ m ^ 2 := by nlinarith
  have h1 : k ≤ k ^ 2 * ℓ * m ^ 2 := by
    calc
      k ≤ k ^ 2 := hk2
      _ ≤ k ^ 2 * ℓ := Nat.le_mul_of_pos_right _ hℓ
      _ ≤ k ^ 2 * ℓ * m ^ 2 := Nat.le_mul_of_pos_right _ hm2_pos
  have h2 : k ^ 2 ≤ k ^ 2 * ℓ * m ^ 2 := by
    calc
      k ^ 2 ≤ k ^ 2 * ℓ := Nat.le_mul_of_pos_right _ hℓ
      _ ≤ k ^ 2 * ℓ * m ^ 2 := Nat.le_mul_of_pos_right _ hm2_pos
  have h3 : k * m ≤ k ^ 2 * ℓ * m ^ 2 := by
    calc
      k * m ≤ k ^ 2 * m ^ 2 := Nat.mul_le_mul hk2 hm2
      _ ≤ (k ^ 2 * ℓ) * m ^ 2 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hℓ)
  have h4 : cegZoneOracleCalls k ℓ rounds * (m ^ 2 + m) ≤ 2 * (k ^ 2 * ℓ * m ^ 2) := by
    calc
      cegZoneOracleCalls k ℓ rounds * (m ^ 2 + m)
          ≤ (k ^ 2 * ℓ) * (m ^ 2 + m) := Nat.mul_le_mul_right _ hcalls
      _ ≤ (k ^ 2 * ℓ) * (m ^ 2 + m ^ 2) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hm2 _)
      _ = 2 * (k ^ 2 * ℓ * m ^ 2) := by ring
  linarith

end Papers.arxiv_2409_09623

