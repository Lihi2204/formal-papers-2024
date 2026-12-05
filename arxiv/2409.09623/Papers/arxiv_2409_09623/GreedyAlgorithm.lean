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

public import Papers.arxiv_2409_09623.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost-Effective Greedy Algorithm and Approximation Guarantee (`Algo:1`, `TH2`)

This module formalizes Algorithm 1 (`Algo:1`, `main.tex:243-279`)
and the `(P* + 1)`-approximation guarantee of Theorem 2 (`TH2`, `main.tex:290-308`) for
`arXiv:2409.09623`:

- Per-zone and full-tag feasibility (`ZoneFeasible`, `TagFeasible`) and exact decomposition of
  minimum-cost tag feasibility into independent per-zone minimizations
  (`zoneMinCost_biUnion_minimizes_tagFeasible`).
- `IsCEGOutput`: tie-breaking-agnostic characterization of exact-oracle Cost-Effective Greedy
  executions, proved inhabited for every MSTA instance (`exists_cegOutput`) and producing a
  feasible allocation (`IsCEGOutput.toAllocation`).
- `ceg_approx_guarantee`, `ceg_approx_guarantee_div`, `ceg_opt_approx_guarantee`, and
  `ceg_opt_approx_guarantee_div`: Theorem 2's `(P* + 1)`-approximation bound
  `OPT ≤ (P* + 1) * |Y|` (and `|Y| ≥ OPT / (P* + 1)`) for any `P*` bounding the allocated slot
  sizes in `Y` (in particular `P* = maxAllocatedSlots Y`).

Tightness (`main.tex:200`), the literal multi-zone pseudocode counterexample (`main.tex:254-266`),
and the unconditional non-degenerate joint non-vacuity witness are proved in
`Papers.arxiv_2409_09623.GreedyTightness`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_09623

section Feasibility

variable {Slot Tag Zone Traj : Type*} [DecidableEq Slot] [DecidableEq Zone]

/-- A slot subset `S` satisfies tag `t`'s influence demand in zone `z` using available slots
`avail` (Line 7 of Algorithm 1, `main.tex:256`). -/
def ZoneFeasible (inst : MSTAInstance Slot Tag Zone Traj)
    (avail : Finset Slot) (t : Tag) (z : Zone) (S : Finset Slot) : Prop :=
  S ⊆ avail ∩ inst.zoneSlots z ∧ inst.demand t z ≤ inst.zonalInfluence z S

/-- A slot subset `S ⊆ avail` satisfies tag `t`'s influence demand in every zone. -/
def TagFeasible (inst : MSTAInstance Slot Tag Zone Traj)
    (avail : Finset Slot) (t : Tag) (S : Finset Slot) : Prop :=
  S ⊆ avail ∧ ∀ z ∈ inst.zones, inst.demand t z ≤ inst.zonalInfluence z S

/-- Characterization of `ZoneFeasible`. -/
theorem zoneFeasible_iff {inst : MSTAInstance Slot Tag Zone Traj}
    {avail : Finset Slot} {t : Tag} {z : Zone} {S : Finset Slot} :
    ZoneFeasible inst avail t z S ↔
      S ⊆ avail ∩ inst.zoneSlots z ∧ inst.demand t z ≤ inst.zonalInfluence z S :=
  Iff.rfl

/-- Characterization of `TagFeasible`. -/
theorem tagFeasible_iff {inst : MSTAInstance Slot Tag Zone Traj}
    {avail : Finset Slot} {t : Tag} {S : Finset Slot} :
    TagFeasible inst avail t S ↔
      S ⊆ avail ∧ ∀ z ∈ inst.zones, inst.demand t z ≤ inst.zonalInfluence z S :=
  Iff.rfl

/-- Slot-subset inclusion of a tag-feasible subset. -/
theorem TagFeasible.subset {inst : MSTAInstance Slot Tag Zone Traj}
    {avail : Finset Slot} {t : Tag} {S : Finset Slot} (h : TagFeasible inst avail t S) :
    S ⊆ avail :=
  h.1

/-- Zonal influence satisfaction of a tag-feasible subset. -/
theorem TagFeasible.zonal_ge {inst : MSTAInstance Slot Tag Zone Traj}
    {avail : Finset Slot} {t : Tag} {S : Finset Slot} (h : TagFeasible inst avail t S)
    {z : Zone} (hz : z ∈ inst.zones) :
    inst.demand t z ≤ inst.zonalInfluence z S :=
  h.2 z hz

/-- Combining per-zone feasible slot subsets via `biUnion` yields a tag-feasible subset whose
cost is the sum of per-zone costs. -/
theorem tagFeasible_biUnion_of_zoneFeasible (inst : MSTAInstance Slot Tag Zone Traj)
    {avail : Finset Slot} {t : Tag} {R : Zone → Finset Slot}
    (hR : ∀ z ∈ inst.zones, ZoneFeasible inst avail t z (R z)) :
    TagFeasible inst avail t (inst.zones.biUnion R) ∧
      inst.allocCost t (inst.zones.biUnion R) = ∑ z ∈ inst.zones, inst.allocCost t (R z) := by
  have hdisj : (inst.zones : Set Zone).PairwiseDisjoint R := by
    intro z₁ hz₁ z₂ hz₂ hne
    have h1 : R z₁ ⊆ inst.zoneSlots z₁ := (hR z₁ hz₁).1.trans Finset.inter_subset_right
    have h2 : R z₂ ⊆ inst.zoneSlots z₂ := (hR z₂ hz₂).1.trans Finset.inter_subset_right
    exact (inst.zoneSlots_disjoint hne).mono h1 h2
  refine ⟨⟨?_, ?_⟩, inst.allocCost_biUnion t inst.zones R hdisj⟩
  · refine Finset.biUnion_subset.mpr fun z hz ↦ (hR z hz).1.trans Finset.inter_subset_left
  · intro z hz
    have hsub : R z ⊆ inst.zones.biUnion R := Finset.subset_biUnion_of_mem R hz
    exact (hR z hz).2.trans (inst.zonalInfluence_monotone z hsub)

/-- Whenever `avail ∩ inst.zoneSlots z` itself satisfies tag `t`'s demand in zone `z`, there exists
a minimum-cost zone-feasible subset (existence of the `argmin` in Line 7, `main.tex:256`). -/
theorem exists_minCost_zoneFeasible (inst : MSTAInstance Slot Tag Zone Traj)
    (avail : Finset Slot) (t : Tag) (z : Zone)
    (hfeas : inst.demand t z ≤ inst.zonalInfluence z (avail ∩ inst.zoneSlots z)) :
    ∃ R : Finset Slot, ZoneFeasible inst avail t z R ∧
      ∀ S', ZoneFeasible inst avail t z S' → inst.allocCost t R ≤ inst.allocCost t S' := by
  classical
  let cands : Finset (Finset Slot) :=
    (avail ∩ inst.zoneSlots z).powerset.filter fun S ↦ inst.demand t z ≤ inst.zonalInfluence z S
  have hne : cands.Nonempty := by
    refine ⟨avail ∩ inst.zoneSlots z, Finset.mem_filter.mpr ⟨?_, hfeas⟩⟩
    exact Finset.mem_powerset.mpr (Finset.Subset.refl _)
  obtain ⟨R, hRmem, hRmin⟩ := Finset.exists_min_image cands (inst.allocCost t) hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hRmem
  refine ⟨R, hRmem, fun S' hS' ↦ hRmin S' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'.1,
    hS'.2⟩)⟩

/-- Exact zonal decomposition of minimum-cost tag allocation: uniting per-zone minimum-cost
feasible subsets produces a globally minimum-cost tag-feasible subset over `avail ⊆ inst.slots`. -/
theorem zoneMinCost_biUnion_minimizes_tagFeasible (inst : MSTAInstance Slot Tag Zone Traj)
    {avail : Finset Slot} (havail : avail ⊆ inst.slots) {t : Tag} {R : Zone → Finset Slot}
    (hR : ∀ z ∈ inst.zones, ZoneFeasible inst avail t z (R z) ∧
      ∀ S', ZoneFeasible inst avail t z S' → inst.allocCost t (R z) ≤ inst.allocCost t S') :
    TagFeasible inst avail t (inst.zones.biUnion R) ∧
      ∀ S', TagFeasible inst avail t S' →
        inst.allocCost t (inst.zones.biUnion R) ≤ inst.allocCost t S' := by
  obtain ⟨htag, hcost⟩ := tagFeasible_biUnion_of_zoneFeasible inst (fun z hz ↦ (hR z hz).1)
  refine ⟨htag, fun S' hS' ↦ ?_⟩
  rw [hcost, inst.allocCost_eq_sum_zones t (hS'.1.trans havail)]
  refine Finset.sum_le_sum fun z hz ↦ (hR z hz).2 (S' ∩ inst.zoneSlots z) ⟨?_, ?_⟩
  · exact Finset.inter_subset_inter_right hS'.1
  · rw [inst.zonalInfluence_inter_zoneSlots]
    exact hS'.2 z hz

/-- A tag `t` has a feasible slot subset inside `avail ⊆ inst.slots` if and only if every zone's
available slice `avail ∩ inst.zoneSlots z` meets `inst.demand t z`. -/
theorem exists_tagFeasible_iff (inst : MSTAInstance Slot Tag Zone Traj)
    {avail : Finset Slot} (t : Tag) :
    (∃ S, TagFeasible inst avail t S) ↔
      ∀ z ∈ inst.zones, inst.demand t z ≤ inst.zonalInfluence z (avail ∩ inst.zoneSlots z) := by
  constructor
  · rintro ⟨S, hSsub, hSinf⟩ z hz
    have hsub : S ∩ inst.zoneSlots z ⊆ avail ∩ inst.zoneSlots z :=
      Finset.inter_subset_inter_right hSsub
    calc
      inst.demand t z ≤ inst.zonalInfluence z S := hSinf z hz
      _ = inst.zonalInfluence z (S ∩ inst.zoneSlots z) :=
        (inst.zonalInfluence_inter_zoneSlots z S).symm
      _ ≤ inst.zonalInfluence z (avail ∩ inst.zoneSlots z) :=
        inst.zonalInfluence_monotone z hsub
  · intro hall
    refine ⟨avail, Finset.Subset.refl _, fun z hz ↦ ?_⟩
    rw [← inst.zonalInfluence_inter_zoneSlots]
    exact hall z hz

end Feasibility

/-! ### Exact-Oracle Cost-Effective Greedy Specification (`Algo:1`) -/

section TraceHelpers

variable {Slot Tag Zone Traj : Type*}

/-- Set of tags selected in the first `j` steps of a greedy trace `Y`. -/
def prefixUsedTags [DecidableEq Tag] (Y : List (Tag × Finset Slot)) (j : ℕ) : Finset Tag :=
  ((Y.take j).map Prod.fst).toFinset

/-- Union of slot subsets selected in the first `j` steps of a greedy trace `Y`. -/
def prefixUsedSlots [DecidableEq Slot] (Y : List (Tag × Finset Slot)) (j : ℕ) : Finset Slot :=
  ((Y.take j).map Prod.snd).toFinset.biUnion id

/-- Cumulative allocation cost spent during the first `j` steps of a greedy trace `Y`. -/
def prefixSpent (inst : MSTAInstance Slot Tag Zone Traj)
    (Y : List (Tag × Finset Slot)) (j : ℕ) : ℝ :=
  ((Y.take j).map fun p ↦ inst.allocCost p.1 p.2).sum

/-- Maximum number of slots assigned to any single tag in a greedy trace `Y`, representing
`P* = max_{j} |S_j|` in Theorem 2 (`main.tex:291, 296`). -/
def maxAllocatedSlots (Y : List (Tag × Finset Slot)) : ℕ :=
  Y.foldr (fun p acc ↦ max p.2.card acc) 0

/-- Membership characterization for `prefixUsedTags`. -/
theorem mem_prefixUsedTags [DecidableEq Tag] {Y : List (Tag × Finset Slot)} {j : ℕ} {t : Tag} :
    t ∈ prefixUsedTags Y j ↔ ∃ e : Fin Y.length, e.1 < j ∧ Y[e].1 = t := by
  rw [prefixUsedTags, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hiY : i < Y.length := lt_of_lt_of_le hi (List.length_take_le' j Y)
    have hij : i < j := lt_of_lt_of_le hi (List.length_take_le j Y)
    exact ⟨⟨i, hiY⟩, hij, by simp⟩
  · rintro ⟨⟨i, hiY⟩, hij, rfl⟩
    have hi : i < (Y.take j).length := by simp [hiY, hij]
    refine ⟨(Y.take j)[i], List.getElem_mem hi, by simp⟩

/-- Membership characterization for `prefixUsedSlots`. -/
theorem mem_prefixUsedSlots [DecidableEq Slot] {Y : List (Tag × Finset Slot)} {j : ℕ} {s : Slot} :
    s ∈ prefixUsedSlots Y j ↔ ∃ e : Fin Y.length, e.1 < j ∧ s ∈ Y[e].2 := by
  rw [prefixUsedSlots, Finset.mem_biUnion]
  constructor
  · rintro ⟨S, hS, hs⟩
    rw [List.mem_toFinset, List.mem_map] at hS
    obtain ⟨p, hp, rfl⟩ := hS
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hiY : i < Y.length := lt_of_lt_of_le hi (List.length_take_le' j Y)
    have hij : i < j := lt_of_lt_of_le hi (List.length_take_le j Y)
    exact ⟨⟨i, hiY⟩, hij, by simpa using hs⟩
  · rintro ⟨⟨i, hiY⟩, hij, hs⟩
    have hi : i < (Y.take j).length := by simp [hiY, hij]
    refine ⟨(Y.take j)[i].2, ?_, by simpa using hs⟩
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨(Y.take j)[i], List.getElem_mem hi, rfl⟩

/-- `prefixUsedTags` on `0` steps is empty. -/
@[simp]
theorem prefixUsedTags_zero [DecidableEq Tag] (Y : List (Tag × Finset Slot)) :
    prefixUsedTags Y 0 = ∅ := by
  simp [prefixUsedTags]

/-- `prefixUsedSlots` on `0` steps is empty. -/
@[simp]
theorem prefixUsedSlots_zero [DecidableEq Slot] (Y : List (Tag × Finset Slot)) :
    prefixUsedSlots Y 0 = ∅ := by
  simp [prefixUsedSlots]

/-- `prefixSpent` on `0` steps is `0`. -/
@[simp]
theorem prefixSpent_zero (inst : MSTAInstance Slot Tag Zone Traj)
    (Y : List (Tag × Finset Slot)) :
    prefixSpent inst Y 0 = 0 := by
  simp [prefixSpent]

/-- Expressing `prefixSpent inst Y Y.length` as a `Finset.univ` sum over `Fin Y.length`. -/
theorem prefixSpent_full_eq_sum (inst : MSTAInstance Slot Tag Zone Traj)
    (Y : List (Tag × Finset Slot)) :
    prefixSpent inst Y Y.length = ∑ j : Fin Y.length, inst.allocCost Y[j].1 Y[j].2 := by
  rw [prefixSpent, List.take_length, Fin.sum_univ_def]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp

/-- Stepwise recurrence for `prefixSpent`. -/
theorem prefixSpent_succ (inst : MSTAInstance Slot Tag Zone Traj)
    (Y : List (Tag × Finset Slot)) {j : ℕ} (hj : j < Y.length) :
    prefixSpent inst Y (j + 1) = prefixSpent inst Y j + inst.allocCost Y[j].1 Y[j].2 := by
  simp only [prefixSpent, List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]

/-- Cons-step recurrence for `prefixUsedTags`. -/
theorem prefixUsedTags_cons_succ [DecidableEq Tag] (a : Tag × Finset Slot)
    (Y : List (Tag × Finset Slot)) (j : ℕ) :
    prefixUsedTags (a :: Y) (j + 1) = insert a.1 (prefixUsedTags Y j) := by
  simp [prefixUsedTags]

/-- Cons-step recurrence for `prefixUsedSlots`. -/
theorem prefixUsedSlots_cons_succ [DecidableEq Slot] (a : Tag × Finset Slot)
    (Y : List (Tag × Finset Slot)) (j : ℕ) :
    prefixUsedSlots (a :: Y) (j + 1) = a.2 ∪ prefixUsedSlots Y j := by
  simp [prefixUsedSlots]

/-- Cons-step recurrence for `prefixSpent`. -/
theorem prefixSpent_cons_succ (inst : MSTAInstance Slot Tag Zone Traj)
    (a : Tag × Finset Slot) (Y : List (Tag × Finset Slot)) (j : ℕ) :
    prefixSpent inst (a :: Y) (j + 1) = inst.allocCost a.1 a.2 + prefixSpent inst Y j := by
  simp [prefixSpent]

/-- Every element in `Y` has slot-set size bounded by `maxAllocatedSlots Y`. -/
theorem card_le_maxAllocatedSlots {Y : List (Tag × Finset Slot)} {p : Tag × Finset Slot}
    (hp : p ∈ Y) :
    p.2.card ≤ maxAllocatedSlots Y := by
  induction Y with
  | nil => simp at hp
  | cons hd tl ih =>
    simp only [maxAllocatedSlots, List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

/-- `maxAllocatedSlots Y ≤ P` iff every element in `Y` has at most `P` slots. -/
theorem maxAllocatedSlots_le_iff {Y : List (Tag × Finset Slot)} {P : ℕ} :
    maxAllocatedSlots Y ≤ P ↔ ∀ p ∈ Y, p.2.card ≤ P := by
  constructor
  · intro h p hp
    exact (card_le_maxAllocatedSlots hp).trans h
  · intro h
    induction Y with
    | nil => simp [maxAllocatedSlots]
    | cons hd tl ih =>
      simp only [maxAllocatedSlots, List.foldr_cons, max_le_iff]
      exact ⟨h hd List.mem_cons_self, ih fun p hp ↦ h p (List.mem_cons_of_mem _ hp)⟩

end TraceHelpers

section GreedySpec

variable {Slot Tag Zone Traj : Type*} [DecidableEq Slot] [DecidableEq Tag] [DecidableEq Zone]

/-- Tie-breaking-agnostic specification of an exact-oracle execution of Cost-Effective Greedy
(Algorithm 1, `main.tex:243-279`, with the multi-zone feasibility, per-iteration reset, and full
slot-set removal repairs). Each round picks a minimum-cost feasible `(tag, slot-set)` pair from the
remaining tags and slots within budget, and stops only when no remaining feasible pair fits in the
remaining budget. -/
structure IsCEGOutput (inst : MSTAInstance Slot Tag Zone Traj)
    (Y : List (Tag × Finset Slot)) : Prop where
  /-- Round `j` selects a previously unselected tag from `inst.tags`. -/
  step_tag_mem : ∀ (j : ℕ) (hj : j < Y.length), Y[j].1 ∈ inst.tags \ prefixUsedTags Y j
  /-- Round `j`'s slot subset is feasible for `Y[j].1` inside the remaining available slots. -/
  step_feasible :
    ∀ (j : ℕ) (hj : j < Y.length),
      TagFeasible inst (inst.slots \ prefixUsedSlots Y j) Y[j].1 Y[j].2
  /-- Round `j` minimizes allocation cost across all remaining feasible tag-slot pairs. -/
  step_min_cost :
    ∀ (j : ℕ) (hj : j < Y.length),
      ∀ t' ∈ inst.tags \ prefixUsedTags Y j, ∀ S',
        TagFeasible inst (inst.slots \ prefixUsedSlots Y j) t' S' →
        inst.allocCost Y[j].1 Y[j].2 ≤ inst.allocCost t' S'
  /-- Round `j` respects the cumulative budget `B`. -/
  step_budget :
    ∀ (j : ℕ) (hj : j < Y.length),
      prefixSpent inst Y j + inst.allocCost Y[j].1 Y[j].2 ≤ inst.budget
  /-- Stopping condition: no remaining feasible tag-slot pair fits in the remaining budget. -/
  stopping :
    ∀ t' ∈ inst.tags \ prefixUsedTags Y Y.length, ∀ S',
      TagFeasible inst (inst.slots \ prefixUsedSlots Y Y.length) t' S' →
      inst.budget < prefixSpent inst Y Y.length + inst.allocCost t' S'

/-- Selected tags in a CEG output are pairwise distinct. -/
theorem IsCEGOutput.nodup_tags {inst : MSTAInstance Slot Tag Zone Traj}
    {Y : List (Tag × Finset Slot)} (hY : IsCEGOutput inst Y) :
    (Y.map Prod.fst).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  have hi : i.1 < Y.length := by simpa using i.2
  have hj : j.1 < Y.length := by simpa using j.2
  have heq' : Y[i.1].1 = Y[j.1].1 := by simpa using heq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem := (Finset.mem_sdiff.mp (hY.step_tag_mem j.1 hj)).2
    exact hmem (mem_prefixUsedTags.mpr ⟨⟨i.1, hi⟩, hlt, heq'⟩)
  · have hmem := (Finset.mem_sdiff.mp (hY.step_tag_mem i.1 hi)).2
    exact hmem (mem_prefixUsedTags.mpr ⟨⟨j.1, hj⟩, hgt, heq'.symm⟩)

/-- Distinct entries of a CEG output receive pairwise disjoint slot subsets. -/
theorem IsCEGOutput.pairwise_disjoint_slots {inst : MSTAInstance Slot Tag Zone Traj}
    {Y : List (Tag × Finset Slot)} (hY : IsCEGOutput inst Y)
    {i j : ℕ} (hi : i < Y.length) (hj : j < Y.length) (hne : i ≠ j) :
    Disjoint Y[i].2 Y[j].2 := by
  rw [Finset.disjoint_left]
  intro s hsi hsj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub := (hY.step_feasible j hj).1 hsj
    exact (Finset.mem_sdiff.mp hsub).2 (mem_prefixUsedSlots.mpr ⟨⟨i, hi⟩, hlt, hsi⟩)
  · have hsub := (hY.step_feasible i hi).1 hsi
    exact (Finset.mem_sdiff.mp hsub).2 (mem_prefixUsedSlots.mpr ⟨⟨j, hj⟩, hgt, hsj⟩)

/-- Cumulative cost of a CEG output is at most the budget. -/
theorem IsCEGOutput.totalSpent_le_budget {inst : MSTAInstance Slot Tag Zone Traj}
    {Y : List (Tag × Finset Slot)} (hY : IsCEGOutput inst Y) :
    prefixSpent inst Y Y.length ≤ inst.budget := by
  cases hlen : Y.length with
  | zero =>
    have hnil : Y = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simpa using inst.budget_nonneg
  | succ m =>
    have hm : m < Y.length := by omega
    rw [prefixSpent_succ inst Y hm]
    exact hY.step_budget m hm

/-- Every CEG output produces a feasible `MSTAAllocation` handling `Y.length` tags. -/
noncomputable def IsCEGOutput.toAllocation {inst : MSTAInstance Slot Tag Zone Traj}
    {Y : List (Tag × Finset Slot)} (hY : IsCEGOutput inst Y) : MSTAAllocation inst where
  handled := (Y.map Prod.fst).toFinset
  assigned := fun t ↦
    if h : ∃ i : Fin Y.length, Y[i].1 = t then Y[h.choose].2 else ∅
  handled_subset := by
    intro t ht
    rw [List.mem_toFinset, List.mem_map] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    exact (Finset.mem_sdiff.mp (hY.step_tag_mem i hi)).1
  assigned_subset := by
    intro t ht
    rw [List.mem_toFinset, List.mem_map] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hex : ∃ j : Fin Y.length, Y[j].1 = Y[i].1 := ⟨⟨i, hi⟩, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact (hY.step_feasible hex.choose.1 hex.choose.2).1.trans Finset.sdiff_subset
  assigned_empty_of_not_mem := by
    intro t ht
    have hnot : ¬ ∃ i : Fin Y.length, Y[i].1 = t := by
      rintro ⟨i, rfl⟩
      apply ht
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨Y[i], List.getElem_mem i.2, rfl⟩
    simp only [hnot, ↓reduceDIte]
  pairwise_disjoint := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at ht₁ ht₂
    obtain ⟨p₁, hp₁, rfl⟩ := ht₁
    obtain ⟨p₂, hp₂, rfl⟩ := ht₂
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hp₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hp₂
    have hex₁ : ∃ j : Fin Y.length, Y[j].1 = Y[i₁].1 := ⟨⟨i₁, hi₁⟩, rfl⟩
    have hex₂ : ∃ j : Fin Y.length, Y[j].1 = Y[i₂].1 := ⟨⟨i₂, hi₂⟩, rfl⟩
    rw [Function.onFun]
    simp only [hex₁, hex₂, ↓reduceDIte]
    have hne' : hex₁.choose.1 ≠ hex₂.choose.1 := by
      intro heq
      apply hne
      have hfin : hex₁.choose = hex₂.choose := Fin.ext heq
      rw [← hex₁.choose_spec, ← hex₂.choose_spec, hfin]
    exact hY.pairwise_disjoint_slots hex₁.choose.2 hex₂.choose.2 hne'
  zonal_satisfied := by
    intro t ht z hz
    rw [List.mem_toFinset, List.mem_map] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hex : ∃ j : Fin Y.length, Y[j].1 = Y[i].1 := ⟨⟨i, hi⟩, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hspec : Y[hex.choose.1].1 = Y[i].1 := hex.choose_spec
    have hfeas := (hY.step_feasible hex.choose.1 hex.choose.2).2 z hz
    rw [hspec] at hfeas
    exact hfeas
  budget_satisfied := by
    have hinjTag : ∀ (a b : Fin Y.length), Y[a].1 = Y[b].1 → a = b := by
      intro a b hab
      have hnodup := hY.nodup_tags
      rw [List.nodup_iff_injective_getElem] at hnodup
      have hfin : (⟨a.1, by simp [a.2]⟩ : Fin (Y.map Prod.fst).length) =
          ⟨b.1, by simp [b.2]⟩ :=
        hnodup (by simpa using hab)
      have hval : a.1 = b.1 := congrArg (fun x : Fin (Y.map Prod.fst).length ↦ x.1) hfin
      exact Fin.ext hval
    have hbij :
        ∑ t ∈ (Y.map Prod.fst).toFinset,
            inst.allocCost t (if h : ∃ i : Fin Y.length, Y[i].1 = t then Y[h.choose].2 else ∅) =
          ∑ j : Fin Y.length, inst.allocCost Y[j].1 Y[j].2 := by
      symm
      refine Finset.sum_bij (fun j _ ↦ Y[j].1) ?_ ?_ ?_ ?_
      · intro j _
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨Y[j], List.getElem_mem j.2, rfl⟩
      · intro j₁ _ j₂ _ heq
        exact hinjTag j₁ j₂ heq
      · intro t ht
        rw [List.mem_toFinset, List.mem_map] at ht
        obtain ⟨p, hp, rfl⟩ := ht
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
        exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
      · intro j _
        have hex : ∃ i : Fin Y.length, Y[i].1 = Y[j].1 := ⟨j, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hidx : hex.choose = j := hinjTag hex.choose j hex.choose_spec
        simp only [hidx]
    rw [hbij, ← prefixSpent_full_eq_sum]
    exact hY.totalSpent_le_budget

/-- The allocation induced by a CEG output handles exactly `Y.length` tags. -/
theorem IsCEGOutput.card_toAllocation_eq {inst : MSTAInstance Slot Tag Zone Traj}
    {Y : List (Tag × Finset Slot)} (hY : IsCEGOutput inst Y) :
    hY.toAllocation.handled.card = Y.length := by
  simp only [IsCEGOutput.toAllocation]
  rw [List.toFinset_card_of_nodup hY.nodup_tags, List.length_map]

/-- The number of rounds / handled tags in a CEG output is at most `|inst.tags|`. -/
theorem IsCEGOutput.length_le_tags {inst : MSTAInstance Slot Tag Zone Traj}
    {Y : List (Tag × Finset Slot)} (hY : IsCEGOutput inst Y) :
    Y.length ≤ inst.tags.card := by
  rw [← hY.card_toAllocation_eq]
  exact hY.toAllocation.card_handled_le_tags

/-- Existence of a valid exact-oracle CEG output for every MSTA instance, constructed by choosing
per-zone minimum-cost slot subsets at each greedy round
(`zoneMinCost_biUnion_minimizes_tagFeasible`). -/
theorem exists_cegOutput (inst : MSTAInstance Slot Tag Zone Traj) :
    ∃ Y : List (Tag × Finset Slot), IsCEGOutput inst Y := by
  classical
  have hex : ∀ r : ℕ, ∀ Y : List (Tag × Finset Slot),
      (inst.tags \ prefixUsedTags Y Y.length).card ≤ r →
      (∀ (j : ℕ) (hj : j < Y.length), Y[j].1 ∈ inst.tags \ prefixUsedTags Y j) →
      (∀ (j : ℕ) (hj : j < Y.length),
        TagFeasible inst (inst.slots \ prefixUsedSlots Y j) Y[j].1 Y[j].2) →
      (∀ (j : ℕ) (hj : j < Y.length),
        ∀ t' ∈ inst.tags \ prefixUsedTags Y j, ∀ S',
          TagFeasible inst (inst.slots \ prefixUsedSlots Y j) t' S' →
          inst.allocCost Y[j].1 Y[j].2 ≤ inst.allocCost t' S') →
      (∀ (j : ℕ) (hj : j < Y.length),
        prefixSpent inst Y j + inst.allocCost Y[j].1 Y[j].2 ≤ inst.budget) →
      ∃ Y' : List (Tag × Finset Slot), IsCEGOutput inst Y' := by
    intro r
    induction r with
    | zero =>
      intro Y hr htag hfeas hmin hbud
      have hempty : inst.tags \ prefixUsedTags Y Y.length = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
      refine ⟨Y, ⟨htag, hfeas, hmin, hbud, ?_⟩⟩
      intro t' ht'
      rw [hempty] at ht'
      exact False.elim (Finset.notMem_empty _ ht')
    | succ r ih =>
      intro Y hr htag hfeas hmin hbud
      let rem := inst.tags \ prefixUsedTags Y Y.length
      let avail := inst.slots \ prefixUsedSlots Y Y.length
      let feasTags := rem.filter fun t ↦
        ∀ z ∈ inst.zones, inst.demand t z ≤ inst.zonalInfluence z (avail ∩ inst.zoneSlots z)
      by_cases hne : feasTags.Nonempty
      · have hzoneChoice : ∀ t ∈ feasTags, ∃ S : Finset Slot,
            TagFeasible inst avail t S ∧
              ∀ S', TagFeasible inst avail t S' → inst.allocCost t S ≤ inst.allocCost t S' := by
          intro t ht
          have hall := (Finset.mem_filter.mp ht).2
          have hchoose : ∀ z ∈ inst.zones, ∃ R, ZoneFeasible inst avail t z R ∧
              ∀ S', ZoneFeasible inst avail t z S' →
                inst.allocCost t R ≤ inst.allocCost t S' :=
            fun z hz ↦ exists_minCost_zoneFeasible inst avail t z (hall z hz)
          let R : Zone → Finset Slot := fun z ↦
            if hz : z ∈ inst.zones then (hchoose z hz).choose else ∅
          have hR : ∀ z ∈ inst.zones, ZoneFeasible inst avail t z (R z) ∧
              ∀ S', ZoneFeasible inst avail t z S' →
                inst.allocCost t (R z) ≤ inst.allocCost t S' := by
            intro z hz
            simp only [R, hz, ↓reduceDIte]
            exact (hchoose z hz).choose_spec
          exact ⟨inst.zones.biUnion R,
            zoneMinCost_biUnion_minimizes_tagFeasible inst Finset.sdiff_subset hR⟩
        let bestS : Tag → Finset Slot := fun t ↦
          if ht : t ∈ feasTags then (hzoneChoice t ht).choose else ∅
        obtain ⟨tStar, htStarMem, htStarMin⟩ :=
          Finset.exists_min_image feasTags (fun t ↦ inst.allocCost t (bestS t)) hne
        have htStarSpec : TagFeasible inst avail tStar (bestS tStar) ∧
            ∀ S', TagFeasible inst avail tStar S' →
              inst.allocCost tStar (bestS tStar) ≤ inst.allocCost tStar S' := by
          simp only [bestS, htStarMem, ↓reduceDIte]
          exact (hzoneChoice tStar htStarMem).choose_spec
        have hglobalMin : ∀ t' ∈ rem, ∀ S', TagFeasible inst avail t' S' →
            inst.allocCost tStar (bestS tStar) ≤ inst.allocCost t' S' := by
          intro t' ht' S' hS'
          have ht'Feas : t' ∈ feasTags := Finset.mem_filter.mpr ⟨ht',
            (exists_tagFeasible_iff inst t').mp ⟨S', hS'⟩⟩
          have h1 : inst.allocCost tStar (bestS tStar) ≤ inst.allocCost t' (bestS t') :=
            htStarMin t' ht'Feas
          have h2 : inst.allocCost t' (bestS t') ≤ inst.allocCost t' S' := by
            simp only [bestS, ht'Feas, ↓reduceDIte]
            exact (hzoneChoice t' ht'Feas).choose_spec.2 S' hS'
          exact h1.trans h2
        by_cases hfit : prefixSpent inst Y Y.length + inst.allocCost tStar (bestS tStar) ≤
            inst.budget
        · let Ynext := Y ++ [(tStar, bestS tStar)]
          have htake_le : ∀ j ≤ Y.length, Ynext.take j = Y.take j := by
            intro j hj
            simp [Ynext, List.take_append_of_le_length hj]
          have htags_le : ∀ j ≤ Y.length, prefixUsedTags Ynext j = prefixUsedTags Y j := by
            intro j hj
            simp [prefixUsedTags, htake_le j hj]
          have hslots_le : ∀ j ≤ Y.length, prefixUsedSlots Ynext j = prefixUsedSlots Y j := by
            intro j hj
            simp [prefixUsedSlots, htake_le j hj]
          have hspent_le : ∀ j ≤ Y.length, prefixSpent inst Ynext j = prefixSpent inst Y j := by
            intro j hj
            simp [prefixSpent, htake_le j hj]
          have hlenNext : Ynext.length = Y.length + 1 := by simp [Ynext]
          have htStarRem : tStar ∈ rem := (Finset.mem_filter.mp htStarMem).1
          have hremCard : (inst.tags \ prefixUsedTags Ynext Ynext.length).card ≤ r := by
            have hss : inst.tags \ prefixUsedTags Ynext Ynext.length ⊆ rem.erase tStar := by
              intro t ht
              rw [Finset.mem_sdiff] at ht
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨ht.1, ?_⟩⟩
              · intro heq
                subst heq
                apply ht.2
                rw [mem_prefixUsedTags]
                refine ⟨⟨Y.length, by omega⟩, by omega, ?_⟩
                simp [Ynext]
              · intro hmem
                apply ht.2
                rw [mem_prefixUsedTags] at hmem ⊢
                obtain ⟨e, he, hye⟩ := hmem
                refine ⟨⟨e.1, by omega⟩, by omega, ?_⟩
                have hget : Ynext[e.1]'(by omega) = Y[e.1]'e.2 := by
                  simp [Ynext, List.getElem_append_left e.2]
                simpa [hget] using hye
            have hcardErase : (rem.erase tStar).card + 1 = rem.card :=
              Finset.card_erase_add_one htStarRem
            have hle1 := Finset.card_le_card hss
            have hremEq : rem.card = (inst.tags \ prefixUsedTags Y Y.length).card := rfl
            omega
          refine ih Ynext hremCard ?_ ?_ ?_ ?_
          · intro j hj
            have hj' : j < Y.length + 1 := hlenNext ▸ hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
            · rw [htags_le j hlt.le]
              simpa [Ynext, List.getElem_append_left hlt] using htag j hlt
            · rw [htags_le Y.length le_rfl]
              have hget : Ynext[Y.length]'hj = (tStar, bestS tStar) := by simp [Ynext]
              rw [hget]
              exact htStarRem
          · intro j hj
            have hj' : j < Y.length + 1 := hlenNext ▸ hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
            · rw [hslots_le j hlt.le]
              simpa [Ynext, List.getElem_append_left hlt] using hfeas j hlt
            · rw [hslots_le Y.length le_rfl]
              have hget : Ynext[Y.length]'hj = (tStar, bestS tStar) := by simp [Ynext]
              rw [hget]
              exact htStarSpec.1
          · intro j hj t' ht' S' hS'
            have hj' : j < Y.length + 1 := hlenNext ▸ hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
            · rw [htags_le j hlt.le] at ht'
              rw [hslots_le j hlt.le] at hS'
              simpa [Ynext, List.getElem_append_left hlt] using hmin j hlt t' ht' S' hS'
            · rw [htags_le Y.length le_rfl] at ht'
              rw [hslots_le Y.length le_rfl] at hS'
              have hget : Ynext[Y.length]'hj = (tStar, bestS tStar) := by simp [Ynext]
              rw [hget]
              exact hglobalMin t' ht' S' hS'
          · intro j hj
            have hj' : j < Y.length + 1 := hlenNext ▸ hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
            · rw [hspent_le j hlt.le]
              simpa [Ynext, List.getElem_append_left hlt] using hbud j hlt
            · rw [hspent_le Y.length le_rfl]
              have hget : Ynext[Y.length]'hj = (tStar, bestS tStar) := by simp [Ynext]
              rw [hget]
              exact hfit
        · push Not at hfit
          refine ⟨Y, ⟨htag, hfeas, hmin, hbud, ?_⟩⟩
          intro t' ht' S' hS'
          have hle := hglobalMin t' ht' S' hS'
          linarith
      · refine ⟨Y, ⟨htag, hfeas, hmin, hbud, ?_⟩⟩
        intro t' ht' S' hS'
        exfalso
        apply hne
        exact ⟨t', Finset.mem_filter.mpr ⟨ht',
          (exists_tagFeasible_iff inst t').mp ⟨S', hS'⟩⟩⟩
  exact hex inst.tags.card [] (by simp [Finset.sdiff_empty]) (by simp) (by simp) (by simp) (by simp)

/-! ### Theorem 2 (`TH2`, `main.tex:290-308`): `(P* + 1)`-Approximation Guarantee -/

/-- **Theorem 2 (`TH2`, `main.tex:290-308`)**: Any exact-oracle Cost-Effective Greedy output `Y`
whose assigned slot subsets each have size at most `Pstar` satisfies
`|Q| ≤ (Pstar + 1) * |Y|` against every feasible MSTA allocation `Q`. -/
theorem ceg_approx_guarantee {inst : MSTAInstance Slot Tag Zone Traj}
    {Y : List (Tag × Finset Slot)} (hY : IsCEGOutput inst Y)
    {Pstar : ℕ} (hP : ∀ p ∈ Y, p.2.card ≤ Pstar) (Q : MSTAAllocation inst) :
    Q.handled.card ≤ (Pstar + 1) * Y.length := by
  classical
  -- Step 1: Partition `Q.handled` by first impeding greedy round `j` (`main.tex:296`).
  let impeded (j : Fin Y.length) (t' : Tag) : Prop :=
    t' = Y[j].1 ∨ ¬ Disjoint (Q.assigned t') Y[j].2
  let Qj (j : Fin Y.length) : Finset Tag :=
    Q.handled.filter fun t' ↦ impeded j t' ∧ ∀ e : Fin Y.length, e.1 < j.1 → ¬ impeded e t'
  let Qblocked : Finset Tag := Finset.univ.biUnion Qj
  let Qrem : Finset Tag := Q.handled \ Qblocked
  have hQj_sub : ∀ j : Fin Y.length, Qj j ⊆ Q.handled := fun j ↦ Finset.filter_subset _ _
  have hQblocked_sub : Qblocked ⊆ Q.handled := Finset.biUnion_subset.mpr fun j _ ↦ hQj_sub j
  have hQj_disj : ((Finset.univ : Finset (Fin Y.length)) : Set (Fin Y.length)).PairwiseDisjoint
      Qj := by
    intro i _ j _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t' hti htj
    have hi := (Finset.mem_filter.mp hti).2
    have hj := (Finset.mem_filter.mp htj).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hj.2 i hlt hi.1
    · exact hi.2 j hgt hj.1
  -- Step 2: Every `t' ∈ Q.handled` unimpeded before round `m` is feasible at round `m`.
  have hFeas_of_unimpeded : ∀ (m : ℕ) (hm : m ≤ Y.length) (t' : Tag),
      t' ∈ Q.handled → (∀ e : Fin Y.length, e.1 < m → ¬ impeded e t') →
      t' ∈ inst.tags \ prefixUsedTags Y m ∧
        TagFeasible inst (inst.slots \ prefixUsedSlots Y m) t' (Q.assigned t') := by
    intro m _ t' htQ hunimp
    refine ⟨Finset.mem_sdiff.mpr ⟨Q.handled_subset htQ, ?_⟩, ⟨?_, ?_⟩⟩
    · intro hmem
      obtain ⟨e, hem, het⟩ := mem_prefixUsedTags.mp hmem
      exact hunimp e hem (Or.inl het.symm)
    · intro s hs
      refine Finset.mem_sdiff.mpr ⟨Q.assigned_subset t' htQ hs, ?_⟩
      intro hmem
      obtain ⟨e, hem, hse⟩ := mem_prefixUsedSlots.mp hmem
      refine hunimp e hem (Or.inr fun hdisj ↦ ?_)
      exact Finset.disjoint_left.mp hdisj hs hse
    · exact fun z hz ↦ Q.zonal_satisfied t' htQ z hz
  -- Step 3: Cardinality bound `|Qj j| ≤ |Y[j].2| + 1 ≤ Pstar + 1` (`main.tex:296`).
  have hQj_card : ∀ j : Fin Y.length, (Qj j).card ≤ Pstar + 1 := by
    intro j
    let hitSlots : Finset Tag := Q.handled.filter fun t' ↦ ¬ Disjoint (Q.assigned t') Y[j].2
    have hsub : Qj j ⊆ insert Y[j].1 hitSlots := by
      intro t' ht'
      obtain ⟨htQ, himp, _⟩ := Finset.mem_filter.mp ht'
      rw [Finset.mem_insert]
      rcases himp with rfl | hnd
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_filter.mpr ⟨htQ, hnd⟩)
    have hhit_card : hitSlots.card ≤ Y[j].2.card := by
      by_cases hne : hitSlots.Nonempty
      · have hexSlot : ∀ t' ∈ hitSlots, ∃ s ∈ Y[j].2, s ∈ Q.assigned t' := by
          intro t' ht'
          have hnd := (Finset.mem_filter.mp ht').2
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨s, hsQ, hsY⟩ := hnd
          exact ⟨s, hsY, hsQ⟩
        obtain ⟨tDefault, htDefault⟩ := hne
        let sDefault : Slot := (hexSlot tDefault htDefault).choose
        let pick : Tag → Slot := fun t' ↦
          if h : t' ∈ hitSlots then (hexSlot t' h).choose else sDefault
        have hmaps : Set.MapsTo pick (hitSlots : Set Tag) (Y[j].2 : Set Slot) := by
          intro t' ht'
          have ht'' : t' ∈ hitSlots := ht'
          simp only [pick, ht'', ↓reduceDIte]
          exact (hexSlot t' ht'').choose_spec.1
        have hinj : Set.InjOn pick (hitSlots : Set Tag) := by
          intro t₁ ht₁ t₂ ht₂ heq
          have ht₁' : t₁ ∈ hitSlots := ht₁
          have ht₂' : t₂ ∈ hitSlots := ht₂
          simp only [pick, ht₁', ht₂', ↓reduceDIte] at heq
          by_contra hne'
          have hs₁ := (hexSlot t₁ ht₁').choose_spec.2
          have hs₂ := (hexSlot t₂ ht₂').choose_spec.2
          rw [← heq] at hs₂
          have hdisj := Q.pairwise_disjoint (Finset.mem_filter.mp ht₁').1
            (Finset.mem_filter.mp ht₂').1 hne'
          exact Finset.disjoint_left.mp hdisj hs₁ hs₂
        exact Finset.card_le_card_of_injOn pick hmaps hinj
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    have hYcard : Y[j].2.card ≤ Pstar := hP Y[j] (List.getElem_mem j.2)
    calc
      (Qj j).card ≤ (insert Y[j].1 hitSlots).card := Finset.card_le_card hsub
      _ ≤ hitSlots.card + 1 := Finset.card_insert_le _ _
      _ ≤ Y[j].2.card + 1 := Nat.add_le_add_right hhit_card 1
      _ ≤ Pstar + 1 := Nat.add_le_add_right hYcard 1
  -- Step 4: Partition greedy rounds into `Y₁` (`|Qj j| ≥ 1`) and `Y₂` (`Qj j = ∅`).
  let Y₁ : Finset (Fin Y.length) := Finset.univ.filter fun j ↦ (Qj j).Nonempty
  let Y₂ : Finset (Fin Y.length) := Finset.univ.filter fun j ↦ ¬ (Qj j).Nonempty
  have hYpart : Y₁.card + Y₂.card = Y.length := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin Y.length))) (p := fun j ↦ (Qj j).Nonempty)
    simpa [Y₁, Y₂] using hcard
  have hQblocked_card : Qblocked.card ≤ (Pstar + 1) * Y₁.card := by
    rw [Finset.card_biUnion hQj_disj]
    calc
      ∑ j : Fin Y.length, (Qj j).card = ∑ j ∈ Y₁, (Qj j).card := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjnot ↦ ?_
        simp only [Y₁, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.not_nonempty_iff_eq_empty] at hjnot
        simp [hjnot]
      _ ≤ ∑ _j ∈ Y₁, (Pstar + 1) := Finset.sum_le_sum fun j _ ↦ hQj_card j
      _ = Y₁.card * (Pstar + 1) := by simp
      _ = (Pstar + 1) * Y₁.card := Nat.mul_comm _ _
  -- Step 5: Cost dominance on `Y₁` (Equation (299), `main.tex:299`).
  have hY₁_cost :
      ∑ j ∈ Y₁, inst.allocCost Y[j].1 Y[j].2 ≤
        ∑ t' ∈ Qblocked, inst.allocCost t' (Q.assigned t') := by
    rw [Finset.sum_biUnion hQj_disj]
    have hsum_eq :
        ∑ j : Fin Y.length, ∑ t' ∈ Qj j, inst.allocCost t' (Q.assigned t') =
          ∑ j ∈ Y₁, ∑ t' ∈ Qj j, inst.allocCost t' (Q.assigned t') := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjnot ↦ ?_
      simp only [Y₁, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.not_nonempty_iff_eq_empty] at hjnot
      simp [hjnot]
    rw [hsum_eq]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨t', ht'⟩ := (Finset.mem_filter.mp hj).2
    have ht'spec := Finset.mem_filter.mp ht'
    obtain ⟨ht'rem, ht'feas⟩ := hFeas_of_unimpeded j.1 j.2.le t' ht'spec.1 ht'spec.2.2
    have hle1 : inst.allocCost Y[j].1 Y[j].2 ≤ inst.allocCost t' (Q.assigned t') :=
      hY.step_min_cost j.1 j.2 t' ht'rem (Q.assigned t') ht'feas
    have hle2 : inst.allocCost t' (Q.assigned t') ≤
        ∑ t ∈ Qj j, inst.allocCost t (Q.assigned t) :=
      Finset.single_le_sum (fun t _ ↦ inst.allocCost_nonneg t (Q.assigned t)) ht'
    exact hle1.trans hle2
  -- Step 6: Every `t' ∈ Qrem` is unimpeded by ALL greedy rounds (`main.tex:302`).
  have hQrem_unimp : ∀ t' ∈ Qrem, ∀ j : Fin Y.length, ¬ impeded j t' := by
    intro t' ht' j hj
    have htQ : t' ∈ Q.handled := (Finset.mem_sdiff.mp ht').1
    have htnot : t' ∉ Qblocked := (Finset.mem_sdiff.mp ht').2
    have hex : ∃ n : ℕ, ∃ hn : n < Y.length, impeded ⟨n, hn⟩ t' := ⟨j.1, j.2, hj⟩
    let n₀ := Nat.find hex
    obtain ⟨hn₀, himp₀⟩ := Nat.find_spec hex
    apply htnot
    refine Finset.mem_biUnion.mpr ⟨⟨n₀, hn₀⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨htQ,
      himp₀, fun e he ↦ ?_⟩⟩
    intro himpe
    exact Nat.find_min hex he ⟨e.2, himpe⟩
  -- Step 7: Show `Qrem.card ≤ Y₂.card` via the budget stopping contradiction (`main.tex:302`).
  have hQrem_le_Y₂ : Qrem.card ≤ Y₂.card := by
    by_contra hlt
    push Not at hlt
    have hQrem_ne : Qrem.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t₀, ht₀Mem, ht₀Min⟩ :=
      Finset.exists_min_image Qrem (fun t' ↦ inst.allocCost t' (Q.assigned t')) hQrem_ne
    have ht₀Q : t₀ ∈ Q.handled := (Finset.mem_sdiff.mp ht₀Mem).1
    have ht₀Unimp : ∀ j : Fin Y.length, ¬ impeded j t₀ := hQrem_unimp t₀ ht₀Mem
    have hY₂_le :
        ∑ j ∈ Y₂, inst.allocCost Y[j].1 Y[j].2 ≤
          (Y₂.card : ℝ) * inst.allocCost t₀ (Q.assigned t₀) := by
      calc
        ∑ j ∈ Y₂, inst.allocCost Y[j].1 Y[j].2
            ≤ ∑ _j ∈ Y₂, inst.allocCost t₀ (Q.assigned t₀) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              obtain ⟨ht₀rem, ht₀feas⟩ := hFeas_of_unimpeded j.1 j.2.le t₀ ht₀Q
                (fun e _ ↦ ht₀Unimp e)
              exact hY.step_min_cost j.1 j.2 t₀ ht₀rem (Q.assigned t₀) ht₀feas
        _ = (Y₂.card : ℝ) * inst.allocCost t₀ (Q.assigned t₀) := by simp
    have hQrem_cost :
        ((Y₂.card : ℝ) + 1) * inst.allocCost t₀ (Q.assigned t₀) ≤
          ∑ t' ∈ Qrem, inst.allocCost t' (Q.assigned t') := by
      have hcardR : (Y₂.card : ℝ) + 1 ≤ (Qrem.card : ℝ) := by exact_mod_cast hlt
      calc
        ((Y₂.card : ℝ) + 1) * inst.allocCost t₀ (Q.assigned t₀)
            ≤ (Qrem.card : ℝ) * inst.allocCost t₀ (Q.assigned t₀) :=
              mul_le_mul_of_nonneg_right hcardR (inst.allocCost_nonneg t₀ (Q.assigned t₀))
        _ = ∑ _t' ∈ Qrem, inst.allocCost t₀ (Q.assigned t₀) := by simp
        _ ≤ ∑ t' ∈ Qrem, inst.allocCost t' (Q.assigned t') :=
              Finset.sum_le_sum fun t' ht' ↦ ht₀Min t' ht'
    have hspentSplit :
        prefixSpent inst Y Y.length =
          (∑ j ∈ Y₁, inst.allocCost Y[j].1 Y[j].2) +
            ∑ j ∈ Y₂, inst.allocCost Y[j].1 Y[j].2 := by
      rw [prefixSpent_full_eq_sum]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin Y.length ↦ (Qj j).Nonempty)
        (fun j : Fin Y.length ↦ inst.allocCost Y[j].1 Y[j].2)).symm
    have hQsplit :
        (∑ t' ∈ Qblocked, inst.allocCost t' (Q.assigned t')) +
            (∑ t' ∈ Qrem, inst.allocCost t' (Q.assigned t')) =
          ∑ t' ∈ Q.handled, inst.allocCost t' (Q.assigned t') := by
      rw [Finset.sum_sdiff_eq_sub hQblocked_sub]
      ring
    have hle_budget :
        prefixSpent inst Y Y.length + inst.allocCost t₀ (Q.assigned t₀) ≤ inst.budget := by
      have hQbud := Q.budget_satisfied
      linarith
    obtain ⟨ht₀rem, ht₀feas⟩ := hFeas_of_unimpeded Y.length le_rfl t₀ ht₀Q
      (fun e _ ↦ ht₀Unimp e)
    have hgt := hY.stopping t₀ ht₀rem (Q.assigned t₀) ht₀feas
    linarith
  -- Step 8: Combine `Qblocked` and `Qrem` bounds (`main.tex:305`).
  have hQcardSplit : Q.handled.card = Qblocked.card + Qrem.card := by
    have h : Qrem.card + Qblocked.card = Q.handled.card :=
      Finset.card_sdiff_add_card_eq_card hQblocked_sub
    omega
  calc
    Q.handled.card = Qblocked.card + Qrem.card := hQcardSplit
    _ ≤ (Pstar + 1) * Y₁.card + Y₂.card := Nat.add_le_add hQblocked_card hQrem_le_Y₂
    _ ≤ (Pstar + 1) * Y₁.card + (Pstar + 1) * Y₂.card :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_left Y₂.card (Nat.succ_pos Pstar)) _
    _ = (Pstar + 1) * (Y₁.card + Y₂.card) := (Nat.mul_add _ _ _).symm
    _ = (Pstar + 1) * Y.length := by rw [hYpart]

/-- Real-valued division form of Theorem 2 (`main.tex:294, 305`):
`|Y| ≥ |Q| / (P* + 1)` for every feasible allocation `Q`. -/
theorem ceg_approx_guarantee_div {inst : MSTAInstance Slot Tag Zone Traj}
    {Y : List (Tag × Finset Slot)} (hY : IsCEGOutput inst Y)
    {Pstar : ℕ} (hP : ∀ p ∈ Y, p.2.card ≤ Pstar) (Q : MSTAAllocation inst) :
    (Q.handled.card : ℝ) / ((Pstar : ℝ) + 1) ≤ (Y.length : ℝ) := by
  have hpos : (0 : ℝ) < (Pstar : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  have hnat := ceg_approx_guarantee hY hP Q
  have hcast : (Q.handled.card : ℝ) ≤ ((Pstar : ℝ) + 1) * (Y.length : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Theorem 2 against `optHandledCount inst` using `P* = maxAllocatedSlots Y`. -/
theorem ceg_opt_approx_guarantee {inst : MSTAInstance Slot Tag Zone Traj}
    {Y : List (Tag × Finset Slot)} (hY : IsCEGOutput inst Y) :
    optHandledCount inst ≤ (maxAllocatedSlots Y + 1) * Y.length := by
  obtain ⟨Q, hQ⟩ := exists_optAllocation inst
  rw [← hQ]
  exact ceg_approx_guarantee hY (fun _ hp ↦ card_le_maxAllocatedSlots hp) Q

/-- Real-valued division form of Theorem 2 against `optHandledCount inst`. -/
theorem ceg_opt_approx_guarantee_div {inst : MSTAInstance Slot Tag Zone Traj}
    {Y : List (Tag × Finset Slot)} (hY : IsCEGOutput inst Y) :
    (optHandledCount inst : ℝ) / ((maxAllocatedSlots Y : ℝ) + 1) ≤ (Y.length : ℝ) := by
  obtain ⟨Q, hQ⟩ := exists_optAllocation inst
  rw [← hQ]
  exact ceg_approx_guarantee_div hY (fun _ hp ↦ card_le_maxAllocatedSlots hp) Q

end GreedySpec

end Papers.arxiv_2409_09623
