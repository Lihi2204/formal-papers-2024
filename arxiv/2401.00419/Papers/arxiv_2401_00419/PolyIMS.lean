module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Bergé, Mari Chaikovskaia,
   Jean-Philippe Gayon, Alain Quilliot, "Approximation algorithms for Job Scheduling with
   reconfigurable resources", arXiv:2401.00419, https://arxiv.org/abs/2401.00419. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2401_00419.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Packing-to-IMS Transformation and LPT Approximation Analysis

This module formalizes Section 4.2 (`subsec:groups`) and Section 4.3 (`subsec:meta`) of
Bergé, Chaikovskaia, Gayon, and Quilliot, *Approximation algorithms for Job Scheduling with
reconfigurable resources* (`arXiv:2401.00419`).

## Main definitions

* `BlockItem`: a grouped item representing `mult` copies of a `(config.val + 1)`-resource
  performing job type `job`.
* `polyIMSItems`, `polyIMS`: the polynomial-time transformation `I(π)` (`def:transfo_poly`).
* `scheduleOfIMSAssignment`, `lptScheduleOfPacking`: converting an `IMS` assignment (in
  particular `Cslib.Algorithms.Lean.Scheduling.lptSchedule`) back into a `Multi_Bot` schedule.

## Main results

* `polyIMS_card_le`, `polyIMS_card_isBigO`, `polyIMS_volume_eq`,
  `polyIMS_item_size_le_third_optH`: Lemma 2 (`le:poly_input`).
* `lpt_approx_large_optH`: Theorem 3 (`th:approx_1`), proving the `4/3`-approximation bound when
  `H* ≥ 3P`.
* `lpt_approx_small_optH`: Theorem 4 (`th:approx_2`), proving the `4/3`-approximation bound when
  `H* < 3P` under the volume, maximum, and scale conditions.
-/

public section

namespace Papers.arxiv_2401_00419

open Finset

/-! ### Polynomial packing-to-IMS transformation (`def:transfo_poly`) -/

/-- A grouped `IMS` item representing `mult` copies of `(config.val + 1)`-resources processing
jobs of type `job` (`main.tex:364-374`). -/
@[ext] structure BlockItem (P K : ℕ) where
  /-- Configuration index `p ∈ Fin P` (resource size `p.val + 1`). -/
  config : Fin P
  /-- Job type index `k ∈ Fin K`. -/
  job : Fin K
  /-- Number of `(config.val + 1)`-resources grouped into this item. -/
  mult : ℕ

/-- The `IMS` size of a block item: `(config.val + 1) * mult`. -/
@[expose] def BlockItem.size {P K : ℕ} (b : BlockItem P K) : ℕ :=
  (b.config.val + 1) * b.mult

/-- Block size `α_p = ⌊vol(π) / (3 · (p.val + 1) · T)⌋` used when `vol(π) > 3PT`
(`def:transfo_poly`, `main.tex:368`). -/
@[expose] def blockAlpha (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (p : Fin inst.P) : ℕ :=
  packingVolume π / (3 * (p.val + 1) * inst.T)

/-- Items generated for a single pair `(p, k)` in the polynomial transformation `I(π)`
(`def:transfo_poly`, `main.tex:367-373`). -/
@[expose] def pairBlockItems (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (p : Fin inst.P) (k : Fin inst.K) : List (BlockItem inst.P inst.K) :=
  if packingVolume π ≤ 3 * inst.P * inst.T then
    List.replicate (π p k) ⟨p, k, 1⟩
  else
    let α := blockAlpha inst π p
    List.replicate (π p k / α) ⟨p, k, α⟩ ++
      if 0 < π p k % α then [⟨p, k, π p k % α⟩] else []

/-- The list of grouped items produced by transformation `I(π)` (`def:transfo_poly`). -/
@[expose] def polyIMSItems (inst : MultiBotInstance) (π : Packing inst.P inst.K) :
    List (BlockItem inst.P inst.K) :=
  (List.finRange inst.P).flatMap fun p ↦
    (List.finRange inst.K).flatMap fun k ↦ pairBlockItems inst π p k

/-- The `IMS` instance `I(π)` with `T` boxes and sizes given by `polyIMSItems`
(`def:transfo_poly`, `main.tex:364-371`). -/
abbrev polyIMS (inst : MultiBotInstance) (π : Packing inst.P inst.K) : IMSInstance where
  n := (polyIMSItems inst π).length
  m := inst.T
  hm := inst.hT
  size i := ((polyIMSItems inst π)[i]).size

/-- Convert any `IMS` box assignment `σ` for `I(π)` into a `Multi_Bot` schedule
(`main.tex:358,399`). -/
@[expose] def scheduleOfIMSAssignment (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (σ : Fin (polyIMSItems inst π).length → Fin inst.T) : Schedule inst.P inst.K inst.T :=
  fun p k t ↦
    ∑ i : Fin (polyIMSItems inst π).length with
      σ i = t ∧ ((polyIMSItems inst π)[i]).config = p ∧ ((polyIMSItems inst π)[i]).job = k,
      ((polyIMSItems inst π)[i]).mult

/-- The `Multi_Bot` schedule obtained by transforming `π` into `I(π)` and running Graham's
`LPT-first` (`Cslib.Algorithms.Lean.Scheduling.lptSchedule`) on `T` periods
(`main.tex:306-307,334`). -/
@[expose] def lptScheduleOfPacking (inst : MultiBotInstance) (π : Packing inst.P inst.K) :
    Schedule inst.P inst.K inst.T :=
  scheduleOfIMSAssignment inst π (imsLptSchedule (polyIMS inst π))

/-! ### Exact correspondence between `I(π)` and schedules -/

private theorem mem_pairBlockItems_eq (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (p : Fin inst.P) (k : Fin inst.K) {b : BlockItem inst.P inst.K}
    (hb : b ∈ pairBlockItems inst π p k) : b.config = p ∧ b.job = k := by
  unfold pairBlockItems at hb
  split_ifs at hb with hvol
  · rcases List.mem_replicate.mp hb with ⟨_, rfl⟩
    exact ⟨rfl, rfl⟩
  · rcases List.mem_append.mp hb with h1 | h2
    · rcases List.mem_replicate.mp h1 with ⟨_, rfl⟩
      exact ⟨rfl, rfl⟩
    · split_ifs at h2
      · rcases List.mem_singleton.mp h2 with rfl
        exact ⟨rfl, rfl⟩
      · exact (List.not_mem_nil h2).elim

private theorem sum_mult_pairBlockItems (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (p : Fin inst.P) (k : Fin inst.K) :
    ((pairBlockItems inst π p k).map BlockItem.mult).sum = π p k := by
  unfold pairBlockItems
  split_ifs with hvol
  · simp
  · simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    split_ifs with hrem
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [mul_comm, Nat.div_add_mod]
    · have hzero : π p k % blockAlpha inst π p = 0 := by omega
      simp only [List.map_nil, List.sum_nil, add_zero]
      rw [mul_comm, ← add_zero (blockAlpha inst π p * (π p k / blockAlpha inst π p)),
        ← hzero, Nat.div_add_mod]

private theorem sum_size_pairBlockItems (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (p : Fin inst.P) (k : Fin inst.K) :
    ((pairBlockItems inst π p k).map BlockItem.size).sum = (p.val + 1) * π p k := by
  have hmap : (pairBlockItems inst π p k).map BlockItem.size =
      ((pairBlockItems inst π p k).map BlockItem.mult).map ((p.val + 1) * ·) := by
    rw [List.map_map]
    refine List.map_congr_left fun b hb ↦ ?_
    simp [BlockItem.size, (mem_pairBlockItems_eq inst π p k hb).1]
  rw [hmap, List.sum_map_mul_left, List.map_id', sum_mult_pairBlockItems]

private theorem sum_flatMap_nat {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem fin_sum_list_eq_sum_map {α : Type*} (l : List α) (f : α → ℕ) :
    ∑ i : Fin l.length, f l[i] = (l.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (fun i h1 h2 ↦ by simp)

private theorem sum_map_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have h : (List.finRange n).map f = List.ofFn f :=
    List.ext_getElem (by simp) (fun i h1 h2 ↦ by simp)
  rw [h, List.sum_ofFn]

private theorem sum_polyIMSItems (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (f : BlockItem inst.P inst.K → ℕ) :
    ∑ i : Fin (polyIMSItems inst π).length, f (polyIMSItems inst π)[i] =
      ∑ p : Fin inst.P, ∑ k : Fin inst.K, ((pairBlockItems inst π p k).map f).sum := by
  rw [fin_sum_list_eq_sum_map, polyIMSItems, List.map_flatMap, sum_flatMap_nat, sum_map_finRange]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [List.map_flatMap, sum_flatMap_nat, sum_map_finRange]

/-- Every element of `polyIMSItems inst π` comes from `pairBlockItems inst π p k` for some
`(p, k)`. -/
private theorem mem_polyIMSItems_iff (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (b : BlockItem inst.P inst.K) :
    b ∈ polyIMSItems inst π ↔
      ∃ (p : Fin inst.P) (k : Fin inst.K), b ∈ pairBlockItems inst π p k := by
  simp [polyIMSItems, List.mem_flatMap]

/-- The associated packing of any schedule reconstructed from `I(π)` is exactly `π`
(`main.tex:358`). -/
theorem associatedPacking_scheduleOfIMSAssignment (inst : MultiBotInstance)
    (π : Packing inst.P inst.K) (σ : Fin (polyIMSItems inst π).length → Fin inst.T) :
    associatedPacking (scheduleOfIMSAssignment inst π σ) = π := by
  refine associatedPacking_eq_of_sum _ _ fun p k ↦ ?_
  simp only [scheduleOfIMSAssignment]
  have hfib : ∀ t : Fin inst.T,
      ∑ i : Fin (polyIMSItems inst π).length with
        σ i = t ∧ ((polyIMSItems inst π)[i]).config = p ∧ ((polyIMSItems inst π)[i]).job = k,
        ((polyIMSItems inst π)[i]).mult =
      ∑ i ∈ (Finset.univ.filter fun i : Fin (polyIMSItems inst π).length ↦
          ((polyIMSItems inst π)[i]).config = p ∧ ((polyIMSItems inst π)[i]).job = k)
        with σ i = t, ((polyIMSItems inst π)[i]).mult := by
    intro t
    refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
    simp [and_comm]
  simp_rw [hfib]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), Finset.sum_filter]
  rw [sum_polyIMSItems inst π (fun b ↦ if b.config = p ∧ b.job = k then b.mult else 0)]
  have hpair : ∀ (p' : Fin inst.P) (k' : Fin inst.K),
      ((pairBlockItems inst π p' k').map
        fun b ↦ if b.config = p ∧ b.job = k then b.mult else 0).sum =
      if p' = p ∧ k' = k then π p k else 0 := by
    intro p' k'
    by_cases hpk : p' = p ∧ k' = k
    · rcases hpk with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      have hcongr : (pairBlockItems inst π p' k').map
          (fun b ↦ if b.config = p' ∧ b.job = k' then b.mult else 0) =
          (pairBlockItems inst π p' k').map BlockItem.mult := by
        refine List.map_congr_left fun b hb ↦ ?_
        rw [ite_eq_left (mem_pairBlockItems_eq inst π p' k' hb)]
      rw [hcongr, sum_mult_pairBlockItems]
    · rw [ite_eq_right hpk]
      have hcongr : (pairBlockItems inst π p' k').map
          (fun b ↦ if b.config = p ∧ b.job = k then b.mult else 0) =
          (pairBlockItems inst π p' k').map (fun _ ↦ 0) := by
        refine List.map_congr_left fun b hb ↦ ?_
        have heq := mem_pairBlockItems_eq inst π p' k' hb
        have hne : ¬ (b.config = p ∧ b.job = k) := fun h ↦
          hpk ⟨heq.1.symm.trans h.1, heq.2.symm.trans h.2⟩
        rw [ite_eq_right hne]
      rw [hcongr, List.sum_eq_zero]
      intro x hx
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rfl
  simp_rw [hpair]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk']
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro p' _ hp'
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    simp [hp']
  · intro hp; exact (hp (Finset.mem_univ p)).elim

/-- If `π` satisfies all demands, then `lptScheduleOfPacking inst π` is a feasible `Multi_Bot`
schedule. -/
theorem scheduleFeasible_lptScheduleOfPacking (inst : MultiBotInstance)
    {π : Packing inst.P inst.K} (hπ : PackingSatisfiesDemands inst π) :
    ScheduleFeasible inst (lptScheduleOfPacking inst π) := by
  rw [scheduleFeasible_iff_associatedPacking, lptScheduleOfPacking,
    associatedPacking_scheduleOfIMSAssignment]
  exact hπ

/-- Each period load of `scheduleOfIMSAssignment` equals the corresponding `IMS` machine load. -/
theorem periodLoad_scheduleOfIMSAssignment (inst : MultiBotInstance)
    (π : Packing inst.P inst.K) (σ : Fin (polyIMSItems inst π).length → Fin inst.T)
    (t : Fin inst.T) :
    periodLoad (scheduleOfIMSAssignment inst π σ) t = imsLoad (polyIMS inst π) σ t := by
  rw [periodLoad_eq_sum_product, imsLoad_eq_sum_filter]
  simp only [scheduleOfIMSAssignment, BlockItem.size]
  have hmul : ∀ kp ∈ (Finset.univ : Finset (Fin inst.K)) ×ˢ (Finset.univ : Finset (Fin inst.P)),
      (kp.2.val + 1) *
        ∑ i : Fin (polyIMSItems inst π).length with
          σ i = t ∧ ((polyIMSItems inst π)[i]).config = kp.2 ∧
            ((polyIMSItems inst π)[i]).job = kp.1,
          ((polyIMSItems inst π)[i]).mult =
      ∑ i : Fin (polyIMSItems inst π).length with
        σ i = t ∧ ((polyIMSItems inst π)[i]).config = kp.2 ∧
          ((polyIMSItems inst π)[i]).job = kp.1,
        (((polyIMSItems inst π)[i]).config.val + 1) * ((polyIMSItems inst π)[i]).mult := by
    intro kp _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2.2.1]
  rw [Finset.sum_congr rfl hmul]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun i : Fin (polyIMSItems inst π).length ↦ σ i = t)
    (t := (Finset.univ : Finset (Fin inst.K)) ×ˢ (Finset.univ : Finset (Fin inst.P)))
    (g := fun i : Fin (polyIMSItems inst π).length ↦
      (((polyIMSItems inst π)[i]).job, ((polyIMSItems inst π)[i]).config))
    (f := fun i : Fin (polyIMSItems inst π).length ↦
      (((polyIMSItems inst π)[i]).config.val + 1) * ((polyIMSItems inst π)[i]).mult)
    (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  rw [← hfib]
  refine Finset.sum_congr rfl fun kp _ ↦ ?_
  refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
  simp [Prod.ext_iff, and_comm]

/-- The makespan of `scheduleOfIMSAssignment` equals the `IMS` makespan of `σ`. -/
theorem scheduleMakespan_scheduleOfIMSAssignment (inst : MultiBotInstance)
    (π : Packing inst.P inst.K) (σ : Fin (polyIMSItems inst π).length → Fin inst.T) :
    scheduleMakespan (scheduleOfIMSAssignment inst π σ) = imsMakespan (polyIMS inst π) σ := by
  refine le_antisymm ?_ ?_
  · rw [scheduleMakespan_le_iff]
    intro t
    rw [periodLoad_scheduleOfIMSAssignment]
    exact imsLoad_le_imsMakespan (polyIMS inst π) σ t
  · rw [imsMakespan_le_iff]
    intro t
    rw [← periodLoad_scheduleOfIMSAssignment]
    exact periodLoad_le_scheduleMakespan _ t

/-- Reconstruct a `Multi_Bot` schedule from an arbitrary list of grouped `BlockItem`s and an
`IMS` period assignment `σ`. -/
@[expose] def scheduleOfBlockList (inst : MultiBotInstance)
    (items : List (BlockItem inst.P inst.K)) (σ : Fin items.length → Fin inst.T) :
    Schedule inst.P inst.K inst.T :=
  fun p k t ↦
    ∑ i : Fin items.length with σ i = t ∧ items[i].config = p ∧ items[i].job = k,
      items[i].mult

private theorem sum_blockItems (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    {items : List (BlockItem inst.P inst.K)} (hperm : items.Perm (polyIMSItems inst π))
    (f : BlockItem inst.P inst.K → ℕ) :
    ∑ i : Fin items.length, f items[i] =
      ∑ p : Fin inst.P, ∑ k : Fin inst.K, ((pairBlockItems inst π p k).map f).sum := by
  rw [fin_sum_list_eq_sum_map, (hperm.map f).sum_eq, ← fin_sum_list_eq_sum_map]
  exact sum_polyIMSItems inst π f

/-- The associated packing of `scheduleOfBlockList` for any permutation of `polyIMSItems inst π`
is `π`. -/
theorem associatedPacking_scheduleOfBlockList (inst : MultiBotInstance)
    (π : Packing inst.P inst.K) {items : List (BlockItem inst.P inst.K)}
    (hperm : items.Perm (polyIMSItems inst π)) (σ : Fin items.length → Fin inst.T) :
    associatedPacking (scheduleOfBlockList inst items σ) = π := by
  refine associatedPacking_eq_of_sum _ _ fun p k ↦ ?_
  simp only [scheduleOfBlockList]
  have hfib : ∀ t : Fin inst.T,
      ∑ i : Fin items.length with
        σ i = t ∧ items[i].config = p ∧ items[i].job = k, items[i].mult =
      ∑ i ∈ (Finset.univ.filter fun i : Fin items.length ↦
          items[i].config = p ∧ items[i].job = k)
        with σ i = t, items[i].mult := by
    intro t
    refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
    simp [and_comm]
  simp_rw [hfib]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), Finset.sum_filter]
  rw [sum_blockItems inst π hperm (fun b ↦ if b.config = p ∧ b.job = k then b.mult else 0)]
  have hpair : ∀ (p' : Fin inst.P) (k' : Fin inst.K),
      ((pairBlockItems inst π p' k').map
        fun b ↦ if b.config = p ∧ b.job = k then b.mult else 0).sum =
      if p' = p ∧ k' = k then π p k else 0 := by
    intro p' k'
    by_cases hpk : p' = p ∧ k' = k
    · rcases hpk with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      have hcongr : (pairBlockItems inst π p' k').map
          (fun b ↦ if b.config = p' ∧ b.job = k' then b.mult else 0) =
          (pairBlockItems inst π p' k').map BlockItem.mult := by
        refine List.map_congr_left fun b hb ↦ ?_
        rw [ite_eq_left (mem_pairBlockItems_eq inst π p' k' hb)]
      rw [hcongr, sum_mult_pairBlockItems]
    · rw [ite_eq_right hpk]
      have hcongr : (pairBlockItems inst π p' k').map
          (fun b ↦ if b.config = p ∧ b.job = k then b.mult else 0) =
          (pairBlockItems inst π p' k').map (fun _ ↦ 0) := by
        refine List.map_congr_left fun b hb ↦ ?_
        have heq := mem_pairBlockItems_eq inst π p' k' hb
        have hne : ¬ (b.config = p ∧ b.job = k) := fun h ↦
          hpk ⟨heq.1.symm.trans h.1, heq.2.symm.trans h.2⟩
        rw [ite_eq_right hne]
      rw [hcongr, List.sum_eq_zero]
      intro x hx
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rfl
  simp_rw [hpair]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk']
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro p' _ hp'
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    simp [hp']
  · intro hp; exact (hp (Finset.mem_univ p)).elim

/-- If `π` satisfies all demands and `items` is a permutation of `polyIMSItems inst π`, then
`scheduleOfBlockList inst items σ` is a feasible `Multi_Bot` schedule. -/
theorem scheduleFeasible_scheduleOfBlockList (inst : MultiBotInstance)
    {π : Packing inst.P inst.K} (hπ : PackingSatisfiesDemands inst π)
    {items : List (BlockItem inst.P inst.K)} (hperm : items.Perm (polyIMSItems inst π))
    (σ : Fin items.length → Fin inst.T) :
    ScheduleFeasible inst (scheduleOfBlockList inst items σ) := by
  rw [scheduleFeasible_iff_associatedPacking, associatedPacking_scheduleOfBlockList inst π hperm σ]
  exact hπ

/-- Each period load of `scheduleOfBlockList` equals the corresponding `IMS` machine load. -/
theorem periodLoad_scheduleOfBlockList (inst : MultiBotInstance)
    (items : List (BlockItem inst.P inst.K)) (σ : Fin items.length → Fin inst.T)
    (t : Fin inst.T) :
    periodLoad (scheduleOfBlockList inst items σ) t =
      Cslib.Algorithms.Lean.Scheduling.load (fun i : Fin items.length ↦ items[i].size) σ t := by
  rw [periodLoad_eq_sum_product, Cslib.Algorithms.Lean.Scheduling.load_def]
  simp only [scheduleOfBlockList, BlockItem.size]
  have hmul : ∀ kp ∈ (Finset.univ : Finset (Fin inst.K)) ×ˢ (Finset.univ : Finset (Fin inst.P)),
      (kp.2.val + 1) *
        ∑ i : Fin items.length with
          σ i = t ∧ items[i].config = kp.2 ∧ items[i].job = kp.1,
          items[i].mult =
      ∑ i : Fin items.length with
        σ i = t ∧ items[i].config = kp.2 ∧ items[i].job = kp.1,
        (items[i].config.val + 1) * items[i].mult := by
    intro kp _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2.2.1]
  rw [Finset.sum_congr rfl hmul]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun i : Fin items.length ↦ σ i = t)
    (t := (Finset.univ : Finset (Fin inst.K)) ×ˢ (Finset.univ : Finset (Fin inst.P)))
    (g := fun i : Fin items.length ↦ (items[i].job, items[i].config))
    (f := fun i : Fin items.length ↦ (items[i].config.val + 1) * items[i].mult)
    (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  rw [← hfib]
  refine Finset.sum_congr rfl fun kp _ ↦ ?_
  refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
  simp [Prod.ext_iff, and_comm]

/-- The makespan of `scheduleOfBlockList` equals the `IMS` makespan of `σ`. -/
theorem scheduleMakespan_scheduleOfBlockList (inst : MultiBotInstance)
    (items : List (BlockItem inst.P inst.K)) (σ : Fin items.length → Fin inst.T) :
    let _ : NeZero inst.T := ⟨inst.hT.ne'⟩
    scheduleMakespan (scheduleOfBlockList inst items σ) =
      Cslib.Algorithms.Lean.Scheduling.makespan
        (fun i : Fin items.length ↦ items[i].size) σ := by
  let _ : NeZero inst.T := ⟨inst.hT.ne'⟩
  refine le_antisymm ?_ ?_
  · rw [scheduleMakespan_le_iff]
    intro t
    rw [periodLoad_scheduleOfBlockList]
    exact Cslib.Algorithms.Lean.Scheduling.load_le_makespan _ σ t
  · rw [Cslib.Algorithms.Lean.Scheduling.makespan_le_iff]
    intro t
    rw [← periodLoad_scheduleOfBlockList]
    exact periodLoad_le_scheduleMakespan _ t

/-! ### Lemma 2 (`le:poly_input`, `main.tex:379-395`) -/

/-- **Lemma 2(1) (`le:poly_input`, explicit bound)**: `I(π)` contains at most `P K (6T + 1)`
items (`main.tex:382,390`). -/
theorem polyIMS_card_le (inst : MultiBotInstance) (π : Packing inst.P inst.K) :
    (polyIMS inst π).n ≤ inst.P * inst.K * (6 * inst.T + 1) := by
  have hlen : (polyIMSItems inst π).length =
      ∑ p : Fin inst.P, ∑ k : Fin inst.K, (pairBlockItems inst π p k).length := by
    have h1 := sum_polyIMSItems inst π (fun _ ↦ 1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      List.map_const', List.sum_replicate] at h1
    exact h1
  change (polyIMSItems inst π).length ≤ _
  rw [hlen]
  by_cases hvol : packingVolume π ≤ 3 * inst.P * inst.T
  · have hpair : ∀ p k, (pairBlockItems inst π p k).length = π p k := by
      intro p k
      simp [pairBlockItems, hvol]
    simp_rw [hpair]
    have hle_vol : ∑ p : Fin inst.P, ∑ k : Fin inst.K, π p k ≤ packingVolume π := by
      rw [packingVolume_eq_sum_swap]
      refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    calc ∑ p : Fin inst.P, ∑ k : Fin inst.K, π p k
        ≤ 3 * inst.P * inst.T := hle_vol.trans hvol
      _ ≤ 3 * inst.P * inst.T * inst.K := Nat.le_mul_of_pos_right _ inst.hK
      _ ≤ inst.P * inst.K * (6 * inst.T + 1) := by nlinarith
  · have hvol_gt : 3 * inst.P * inst.T < packingVolume π := Nat.lt_of_not_ge hvol
    have hvol_pos : 0 < packingVolume π := lt_of_le_of_lt (Nat.zero_le _) hvol_gt
    have hpair : ∀ p k, (pairBlockItems inst π p k).length ≤
        π p k / blockAlpha inst π p + 1 := by
      intro p k
      simp only [pairBlockItems, ite_eq_right hvol, List.length_append, List.length_replicate]
      split_ifs <;> simp
    have hquot : ∑ p : Fin inst.P, ∑ k : Fin inst.K, π p k / blockAlpha inst π p ≤
        6 * inst.T := by
      have hmul : packingVolume π *
          ∑ p : Fin inst.P, ∑ k : Fin inst.K, π p k / blockAlpha inst π p ≤
          packingVolume π * (6 * inst.T) := by
        rw [Finset.mul_sum]
        have hstep : ∀ p : Fin inst.P,
            packingVolume π * ∑ k : Fin inst.K, π p k / blockAlpha inst π p ≤
              6 * inst.T * ∑ k : Fin inst.K, (p.val + 1) * π p k := by
          intro p
          have h3pT_le : 3 * (p.val + 1) * inst.T ≤ 3 * inst.P * inst.T :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p.isLt)
          have h3pT_pos : 0 < 3 * (p.val + 1) * inst.T :=
            Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) inst.hT
          have hα_pos : 1 ≤ blockAlpha inst π p :=
            (Nat.le_div_iff_mul_le h3pT_pos).mpr (by omega)
          have hvol_lt : packingVolume π <
              (blockAlpha inst π p + 1) * (3 * (p.val + 1) * inst.T) := by
            have := Nat.lt_div_mul_add (a := packingVolume π) h3pT_pos
            unfold blockAlpha
            linarith
          have hvol_le : packingVolume π ≤
              6 * inst.T * (p.val + 1) * blockAlpha inst π p := by
            have h2 : blockAlpha inst π p + 1 ≤ 2 * blockAlpha inst π p := by omega
            have h3 := Nat.mul_le_mul_right (3 * (p.val + 1) * inst.T) h2
            nlinarith
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          calc packingVolume π * (π p k / blockAlpha inst π p)
              ≤ (6 * inst.T * (p.val + 1) * blockAlpha inst π p) *
                  (π p k / blockAlpha inst π p) := Nat.mul_le_mul_right _ hvol_le
            _ = 6 * inst.T * (p.val + 1) *
                  (blockAlpha inst π p * (π p k / blockAlpha inst π p)) := by ring
            _ ≤ 6 * inst.T * (p.val + 1) * π p k :=
                Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
            _ = 6 * inst.T * ((p.val + 1) * π p k) := by ring
        calc ∑ p : Fin inst.P, packingVolume π * ∑ k : Fin inst.K, π p k / blockAlpha inst π p
            ≤ ∑ p : Fin inst.P, 6 * inst.T * ∑ k : Fin inst.K, (p.val + 1) * π p k :=
              Finset.sum_le_sum fun p _ ↦ hstep p
          _ = 6 * inst.T * ∑ p : Fin inst.P, ∑ k : Fin inst.K, (p.val + 1) * π p k := by
              rw [← Finset.mul_sum]
          _ = 6 * inst.T * packingVolume π := by
              rw [packingVolume_eq_sum_swap]
          _ = packingVolume π * (6 * inst.T) := mul_comm _ _
      exact Nat.le_of_mul_le_mul_left hmul hvol_pos
    have hPK : 1 ≤ inst.P * inst.K := Nat.mul_pos inst.hP inst.hK
    calc ∑ p : Fin inst.P, ∑ k : Fin inst.K, (pairBlockItems inst π p k).length
        ≤ ∑ p : Fin inst.P, ∑ k : Fin inst.K, (π p k / blockAlpha inst π p + 1) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun k _ ↦ hpair p k
      _ = (∑ p : Fin inst.P, ∑ k : Fin inst.K, π p k / blockAlpha inst π p) + inst.P * inst.K := by
          simp [Finset.sum_add_distrib]
      _ ≤ 6 * inst.T + inst.P * inst.K := Nat.add_le_add_right hquot _
      _ ≤ 6 * inst.T * (inst.P * inst.K) + inst.P * inst.K :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hPK) _
      _ = inst.P * inst.K * (6 * inst.T + 1) := by ring

/-- **Lemma 2(1) (`le:poly_input`, asymptotic `CostIsBigO`)**: the number of items in `I(π)` is
`O(PKT)` (`main.tex:382`). -/
theorem polyIMS_card_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun s : ℕ × ℕ × ℕ ↦ (s.1 * s.2.1 * s.2.2 : ℝ))
      (fun x : Σ inst : MultiBotInstance, Packing inst.P inst.K ↦ (x.1.P, x.1.K, x.1.T))
      (fun x ↦ (polyIMS x.1 x.2).n) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun s : ℕ × ℕ × ℕ ↦ s.1 * s.2.1 * (6 * s.2.2 + 1)) ?_ ?_
    (fun x ↦ polyIMS_card_le x.1 x.2)
  · intro a b hab
    exact Nat.mul_le_mul (Nat.mul_le_mul hab.1 hab.2.1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hab.2.2) 1)
  · refine Asymptotics.IsBigO.of_bound 7 ?_
    filter_upwards [Filter.eventually_ge_atTop (1, 1, 1)] with s hs
    rcases s with ⟨P, K, T⟩
    have hT : 1 ≤ T := hs.2.2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hnat : P * K * (6 * T + 1) ≤ 7 * (P * K * T) := by
      calc P * K * (6 * T + 1)
          ≤ P * K * (7 * T) := Nat.mul_le_mul_left _ (by omega)
        _ = 7 * (P * K * T) := by ring
    exact_mod_cast hnat

/-- **Lemma 2(2) (`le:poly_input`)**: `vol(I(π)) = vol(π)` (`main.tex:383`). -/
theorem polyIMS_volume_eq (inst : MultiBotInstance) (π : Packing inst.P inst.K) :
    imsVolume (polyIMS inst π) = packingVolume π := by
  change ∑ i : Fin (polyIMSItems inst π).length, ((polyIMSItems inst π)[i]).size = _
  rw [sum_polyIMSItems inst π BlockItem.size]
  simp_rw [sum_size_pairBlockItems]
  rw [packingVolume_eq_sum_swap]

/-- **Lemma 2(3) (`le:poly_input`)**: If `vol(π) > 3PT` and `vol(π) ≤ vol(π*)` for an optimal
schedule `x*`, then every item in `I(π)` has size at most `H* / 3` (`3 · s_i ≤ H*`,
`main.tex:384`). -/
theorem polyIMS_item_size_le_third_optH (inst : MultiBotInstance)
    {π : Packing inst.P inst.K} {xStar : Schedule inst.P inst.K inst.T}
    (hxStar : IsOptSchedule inst xStar)
    (hgt : 3 * inst.P * inst.T < packingVolume π)
    (hvol : packingVolume π ≤ packingVolume (associatedPacking xStar))
    (i : Fin (polyIMS inst π).n) :
    3 * (polyIMS inst π).size i ≤ optH inst := by
  set b := (polyIMSItems inst π)[i]
  have hmem : b ∈ polyIMSItems inst π := List.getElem_mem i.isLt
  obtain ⟨p, k, hmem_pk⟩ := (mem_polyIMSItems_iff inst π b).mp hmem
  have hnotle : ¬ packingVolume π ≤ 3 * inst.P * inst.T := Nat.not_le_of_gt hgt
  have hmult_le : b.mult ≤ blockAlpha inst π p := by
    unfold pairBlockItems at hmem_pk
    rw [ite_eq_right hnotle] at hmem_pk
    rcases List.mem_append.mp hmem_pk with h1 | h2
    · rcases List.mem_replicate.mp h1 with ⟨_, hb⟩
      rw [hb]
    · split_ifs at h2 with hrem
      · rcases List.mem_singleton.mp h2 with hb
        rw [hb]
        have h3pT_pos : 0 < 3 * (p.val + 1) * inst.T :=
          Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) inst.hT
        have h3pT_le : 3 * (p.val + 1) * inst.T ≤ 3 * inst.P * inst.T :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p.isLt)
        have hα_pos : 0 < blockAlpha inst π p := Nat.div_pos (by omega) h3pT_pos
        exact (Nat.mod_lt _ hα_pos).le
      · exact (List.not_mem_nil h2).elim
  have hcfg : b.config = p := (mem_pairBlockItems_eq inst π p k hmem_pk).1
  have hmulT : inst.T * (3 * b.size) ≤ inst.T * optH inst := by
    calc inst.T * (3 * b.size)
        = (3 * (p.val + 1) * inst.T) * b.mult := by
          simp only [BlockItem.size, hcfg]
          ring
      _ ≤ (3 * (p.val + 1) * inst.T) * blockAlpha inst π p :=
          Nat.mul_le_mul_left _ hmult_le
      _ ≤ packingVolume π := Nat.mul_div_le _ _
      _ ≤ packingVolume (associatedPacking xStar) := hvol
      _ ≤ inst.T * scheduleMakespan xStar := packingVolume_associatedPacking_le xStar
      _ = inst.T * optH inst := by rw [hxStar.2]
  exact Nat.le_of_mul_le_mul_left hmulT inst.hT

/-! ### Helper lemmas for LPT list-scheduling analysis -/

private theorem prefixLoad_const_mul {n m : ℕ} (c : ℕ) (s : Fin n → ℕ)
    (σ : Fin n → Fin m) (k : ℕ) (t : Fin m) :
    Cslib.Algorithms.Lean.Scheduling.prefixLoad (fun i ↦ c * s i) σ k t =
      c * Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ k t := by
  simp only [Cslib.Algorithms.Lean.Scheduling.prefixLoad_def, Finset.mul_sum]

private theorem load_const_mul {n m : ℕ} (c : ℕ) (s : Fin n → ℕ)
    (σ : Fin n → Fin m) (t : Fin m) :
    Cslib.Algorithms.Lean.Scheduling.load (fun i ↦ c * s i) σ t =
      c * Cslib.Algorithms.Lean.Scheduling.load s σ t := by
  simp only [Cslib.Algorithms.Lean.Scheduling.load_def, Finset.mul_sum]

private theorem three_mul_makespan_le_of_completion {n m : ℕ} [NeZero m]
    (s : Fin n → ℕ) (σ : Fin n → Fin m) {H : ℕ}
    (h : ∀ j : Fin n,
      3 * (Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j (σ j) + s j) ≤ 4 * H) :
    3 * Cslib.Algorithms.Lean.Scheduling.makespan s σ ≤ 4 * H := by
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (Cslib.Algorithms.Lean.Scheduling.load s σ)
  rw [Cslib.Algorithms.Lean.Scheduling.makespan_def, ht, ← load_const_mul]
  refine Cslib.Algorithms.Lean.Scheduling.load_le_of_forall_completion_le
    (fun i ↦ 3 * s i) σ (Nat.zero_le _) ?_ t
  intro j
  rw [prefixLoad_const_mul, ← mul_add]
  exact h j

private theorem prefixLoad_le_of_sum_le {n m : ℕ} (hm : 0 < m)
    {s : Fin n → ℕ} {σ : Fin n → Fin m}
    (hlist : Cslib.Algorithms.Lean.Scheduling.IsListSchedule s σ)
    {H : ℕ} (hsum : ∑ i : Fin n, s i ≤ m * H) (j : Fin n) :
    Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j (σ j) ≤ H := by
  have h1 : m * Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j (σ j) ≤
      ∑ t : Fin m, Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j t := by
    calc m * Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j (σ j)
        = ∑ _t : Fin m, Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j (σ j) := by simp
      _ ≤ ∑ t : Fin m, Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j t :=
          Finset.sum_le_sum fun t _ ↦ hlist.prefixLoad_le j t
  rw [Cslib.Algorithms.Lean.Scheduling.sum_prefixLoad] at h1
  have h2 : ∑ i : Fin n with i.val < j.val, s i ≤ ∑ i : Fin n, s i :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact Nat.le_of_mul_le_mul_left (h1.trans (h2.trans hsum)) hm

private theorem mem_downward_fin_iff {N : ℕ} (S : Finset (Fin N))
    (hdown : ∀ {a b : Fin N}, a ≤ b → b ∈ S → a ∈ S) (i : Fin N) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ S := fun a ha ↦ hdown (Finset.mem_Iic.mp ha) hi
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro hlt
    by_contra hni
    have hsub : S ⊆ Finset.Iio i := by
      intro a ha
      rw [Finset.mem_Iio]
      by_contra hge
      exact hni (hdown (not_lt.mp hge) ha)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

/-- Abstract three-phase LPT analysis (`th:approx_2`): for antitone item sizes `s` on `m ≥ 1`
machines with total volume `≤ mH`, max item `≤ H`, and `H`-scale `≤ m`, any list schedule
achieves `3 · makespan ≤ 4 · H`. -/
private theorem three_mul_makespan_le_of_scale {N m H : ℕ} (hm : 0 < m)
    {s : Fin N → ℕ} {σ : Fin N → Fin m}
    (hanti : Antitone s)
    (hlist : Cslib.Algorithms.Lean.Scheduling.IsListSchedule s σ)
    (hsum_s : ∑ i : Fin N, s i ≤ m * H)
    (hitem_le_H : ∀ i : Fin N, s i ≤ H)
    (hscale_items : ∑ i : Fin N, scaleWeight H (s i) ≤ 2 * m) :
    let _ : NeZero m := ⟨hm.ne'⟩
    3 * Cslib.Algorithms.Lean.Scheduling.makespan s σ ≤ 4 * H := by
  let _ : NeZero m := ⟨hm.ne'⟩
  -- Step 1: Partition sorted items into big (`< B`), medium (`[B, B + M)`), and small (`≥ B + M`).
  set Sbig : Finset (Fin N) := Finset.univ.filter fun i ↦ 2 * H < 3 * s i
  set Smed : Finset (Fin N) :=
    Finset.univ.filter fun i ↦ H < 3 * s i ∧ 3 * s i ≤ 2 * H
  set Sbm : Finset (Fin N) := Finset.univ.filter fun i ↦ H < 3 * s i
  set B := Sbig.card
  set M := Smed.card
  have hSbm_eq : Sbm = Sbig ∪ Smed := by
    ext i
    simp only [Sbm, Sbig, Smed, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint Sbig Smed := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Sbig, Smed, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  have hSbm_card : Sbm.card = B + M := by
    rw [hSbm_eq, Finset.card_union_of_disjoint hdisj]
  have hscale_BM : 2 * B + M ≤ 2 * m := by
    have hsum_eq : ∑ i : Fin N, scaleWeight H (s i) = 2 * B + M := by
      have h1 : ∑ i : Fin N, scaleWeight H (s i) =
          (∑ i : Fin N, if 2 * H < 3 * s i then 2 else 0) +
            ∑ i : Fin N, if H < 3 * s i ∧ 3 * s i ≤ 2 * H then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h1 : 2 * H < 3 * s i
        · have h2 : ¬ (H < 3 * s i ∧ 3 * s i ≤ 2 * H) := by omega
          rw [scaleWeight_eq_two h1, ite_eq_left h1, ite_eq_right h2]
        · by_cases h2 : H < 3 * s i
          · have hle : 3 * s i ≤ 2 * H := by omega
            have h3 : H < 3 * s i ∧ 3 * s i ≤ 2 * H := ⟨h2, hle⟩
            rw [scaleWeight_eq_one h2 hle, ite_eq_right h1, ite_eq_left h3]
          · have hle : 3 * s i ≤ H := by omega
            have h3 : ¬ (H < 3 * s i ∧ 3 * s i ≤ 2 * H) := by omega
            rw [scaleWeight_eq_zero hle, ite_eq_right h1, ite_eq_right h3]
      rw [h1, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [Sbig, Smed, B, M, mul_comm]
    linarith
  have hbig_iff : ∀ i : Fin N, 2 * H < 3 * s i ↔ i.val < B := by
    intro i
    have h := mem_downward_fin_iff Sbig (fun {a b} hab hb ↦ by
      simp only [Sbig, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have := hanti hab
      omega) i
    simpa [Sbig, B] using h
  have hbm_iff : ∀ i : Fin N, H < 3 * s i ↔ i.val < B + M := by
    intro i
    have h := mem_downward_fin_iff Sbm (fun {a b} hab hb ↦ by
      simp only [Sbm, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have := hanti hab
      omega) i
    simpa [Sbm, hSbm_card] using h
  -- Step 2: Track item counts per machine `cnt k t` across Phases 1 (big) and 2 (medium).
  let cnt : ℕ → Fin m → ℕ :=
    fun k t ↦ (Finset.univ.filter fun i : Fin N ↦ i.val < k ∧ σ i = t).card
  have hcnt_zero : ∀ t, cnt 0 t = 0 := fun t ↦ by simp [cnt]
  have hcnt_succ : ∀ (j : Fin N) (t : Fin m),
      cnt (j.val + 1) t = cnt j.val t + if σ j = t then 1 else 0 := by
    intro j t
    have h := Cslib.Algorithms.Lean.Scheduling.prefixLoad_succ (fun _ : Fin N ↦ (1 : ℕ)) σ j t
    simpa [cnt, Cslib.Algorithms.Lean.Scheduling.prefixLoad_def] using h
  have hcnt_sum : ∀ k ≤ N, ∑ t : Fin m, cnt k t = k := by
    intro k hk
    have h := Cslib.Algorithms.Lean.Scheduling.sum_prefixLoad (fun _ : Fin N ↦ (1 : ℕ)) σ k
    have hcard : (Finset.univ.filter fun i : Fin N ↦ i.val < k).card = k := by
      have hbij : (Finset.univ.filter fun i : Fin N ↦ i.val < k).image Fin.val =
          Finset.range k := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hk⟩, hx, rfl⟩⟩
      calc (Finset.univ.filter fun i : Fin N ↦ i.val < k).card
          = ((Finset.univ.filter fun i : Fin N ↦ i.val < k).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ = (Finset.range k).card := congrArg Finset.card hbij
        _ = k := Finset.card_range k
    simpa [cnt, Cslib.Algorithms.Lean.Scheduling.prefixLoad_def, hcard] using h
  have hB_le_n : B ≤ N := by
    have := Finset.card_le_univ Sbig
    simpa [B] using this
  have hBM_le_n : B + M ≤ N := by
    have := Finset.card_le_univ Sbm
    simpa [hSbm_card] using this
  have hphase1 : ∀ k ≤ B, ∀ t : Fin m, cnt k t ≤ 1 := by
    intro k
    induction k with
    | zero => intro _ t; simp [hcnt_zero]
    | succ k ih =>
      intro hk t
      have hkj : k < N := lt_of_lt_of_le hk hB_le_n
      let j : Fin N := ⟨k, hkj⟩
      have hex_empty : ∃ t₀ : Fin m, cnt k t₀ = 0 := by
        by_contra hall
        push Not at hall
        have hge : m ≤ ∑ t' : Fin m, cnt k t' := by
          calc m = ∑ _t' : Fin m, 1 := by simp
            _ ≤ ∑ t' : Fin m, cnt k t' :=
                Finset.sum_le_sum fun t' _ ↦ Nat.pos_of_ne_zero (hall t')
        rw [hcnt_sum k (le_trans (Nat.le_of_lt hk) hB_le_n)] at hge
        omega
      obtain ⟨t₀, ht₀⟩ := hex_empty
      have hpre0 : Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j t₀ = 0 := by
        rw [Cslib.Algorithms.Lean.Scheduling.prefixLoad_def, Finset.sum_eq_zero]
        intro i hi
        have hpos : 0 < cnt k t₀ := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      have hpre_le : Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j (σ j) = 0 :=
        Nat.le_zero.mp ((hlist.prefixLoad_le j t₀).trans hpre0.le)
      have hcnt_σj : cnt k (σ j) = 0 := by
        by_contra hne
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        have hi_lt : i.val < B := lt_of_lt_of_le (Finset.mem_filter.mp hi).2.1 (Nat.le_of_lt hk)
        have hsi_pos : 0 < s i := by
          have := (hbig_iff i).mpr hi_lt
          omega
        have hle := Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) hi
        rw [← Cslib.Algorithms.Lean.Scheduling.prefixLoad_def, hpre_le] at hle
        omega
      have hstep := hcnt_succ j t
      have hjv : j.val = k := rfl
      rw [hjv] at hstep
      have hprev := ih (Nat.le_of_lt hk) t
      split_ifs at hstep with hEq
      · subst hEq; omega
      · omega
  have hbig_load : ∀ {k : ℕ} {t : Fin m}, B ≤ k → cnt B t = 1 →
      2 * H < 3 * Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ k t := by
    intro k t hBk ht
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < cnt B t)
    have hi' := Finset.mem_filter.mp hi
    have hsi : 2 * H < 3 * s i := (hbig_iff i).mpr hi'.2.1
    have hi_in : i ∈ Finset.univ.filter fun a : Fin N ↦ a.val < k ∧ σ a = t :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hi'.2.1 hBk, hi'.2.2⟩
    have hle := Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) hi_in
    rw [← Cslib.Algorithms.Lean.Scheduling.prefixLoad_def] at hle
    omega
  -- Partition machines into `B` big machines and `m - B` non-big machines.
  set Tbig : Finset (Fin m) := Finset.univ.filter fun t ↦ cnt B t = 1
  set Tnon : Finset (Fin m) := Finset.univ.filter fun t ↦ cnt B t = 0
  have hpart : Tbig ∪ Tnon = Finset.univ := by
    ext t
    have hle1 := hphase1 B le_rfl t
    simp only [Tbig, Tnon, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have hdisjT : Disjoint Tbig Tnon := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Tbig, Tnon, Finset.mem_filter] at h1 h2
    omega
  have hTbig_card : Tbig.card = B := by
    have hsumB := hcnt_sum B hB_le_n
    rw [← hpart, Finset.sum_union hdisjT] at hsumB
    have h1 : ∑ t ∈ Tbig, cnt B t = Tbig.card := by
      calc ∑ t ∈ Tbig, cnt B t = ∑ _t ∈ Tbig, 1 :=
            Finset.sum_congr rfl fun t ht ↦ (Finset.mem_filter.mp ht).2
        _ = Tbig.card := by simp
    have h0 : ∑ t ∈ Tnon, cnt B t = 0 :=
      Finset.sum_eq_zero fun t ht ↦ (Finset.mem_filter.mp ht).2
    omega
  have hTnon_card : Tnon.card = m - B := by
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisjT, Finset.card_univ, Fintype.card_fin,
      hTbig_card] at hcard
    omega
  have hex_light_nonbig : ∀ {r : ℕ} (hr : r < M)
      (hbig_r : ∀ t : Fin m, cnt B t = 1 → cnt (B + r) t = 1),
      ∃ t₀ ∈ Tnon, cnt (B + r) t₀ ≤ 1 ∧
        3 * Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ (B + r) t₀ ≤ 2 * H := by
    intro r hr hbig_r
    have hnon_sum : ∑ t ∈ Tnon, cnt (B + r) t = r := by
      have hsum_all := hcnt_sum (B + r) (le_trans (Nat.add_le_add_left hr.le B) hBM_le_n)
      rw [← hpart, Finset.sum_union hdisjT] at hsum_all
      have h1 : ∑ t ∈ Tbig, cnt (B + r) t = B := by
        calc ∑ t ∈ Tbig, cnt (B + r) t = ∑ _t ∈ Tbig, 1 :=
              Finset.sum_congr rfl fun t ht ↦ hbig_r t (Finset.mem_filter.mp ht).2
          _ = Tbig.card := by simp
          _ = B := hTbig_card
      omega
    have hex_t0 : ∃ t₀ ∈ Tnon, cnt (B + r) t₀ ≤ 1 := by
      by_contra hall
      push Not at hall
      have hge : 2 * Tnon.card ≤ ∑ t ∈ Tnon, cnt (B + r) t := by
        calc 2 * Tnon.card = ∑ _t ∈ Tnon, 2 := by simp [mul_comm]
          _ ≤ ∑ t ∈ Tnon, cnt (B + r) t := Finset.sum_le_sum fun t ht ↦ hall t ht
      omega
    obtain ⟨t₀, ht₀_non, ht₀_le1⟩ := hex_t0
    have ht₀_zero : cnt B t₀ = 0 := (Finset.mem_filter.mp ht₀_non).2
    refine ⟨t₀, ht₀_non, ht₀_le1, ?_⟩
    rw [Cslib.Algorithms.Lean.Scheduling.prefixLoad_def, Finset.mul_sum]
    calc ∑ i ∈ Finset.univ.filter (fun a : Fin N ↦ a.val < B + r ∧ σ a = t₀), 3 * s i
        ≤ ∑ _i ∈ Finset.univ.filter (fun a : Fin N ↦ a.val < B + r ∧ σ a = t₀), 2 * H := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' := Finset.mem_filter.mp hi
          by_contra hgt
          have hiB : i.val < B := (hbig_iff i).mp (Nat.lt_of_not_ge hgt)
          have hmemB : i ∈ Finset.univ.filter fun a : Fin N ↦ a.val < B ∧ σ a = t₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiB, hi'.2.2⟩
          have hpos : 0 < cnt B t₀ := Finset.card_pos.mpr ⟨i, hmemB⟩
          omega
      _ = cnt (B + r) t₀ * (2 * H) := by simp [cnt]
      _ ≤ 1 * (2 * H) := Nat.mul_le_mul_right _ ht₀_le1
      _ = 2 * H := one_mul _
  have hphase2 : ∀ r ≤ M,
      (∀ t : Fin m, cnt B t = 1 → cnt (B + r) t = 1) ∧
      (∀ t : Fin m, cnt B t = 0 → cnt (B + r) t ≤ 2) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨fun _ ht ↦ ht, fun _ ht ↦ by simp [ht]⟩
    | succ r ih =>
      intro hr
      obtain ⟨hbig_prev, hnon_prev⟩ := ih (Nat.le_of_lt hr)
      have hkj : B + r < N := lt_of_lt_of_le (Nat.add_le_add_left hr B) hBM_le_n
      let j : Fin N := ⟨B + r, hkj⟩
      obtain ⟨t₀, _, _, ht₀_load⟩ := hex_light_nonbig hr hbig_prev
      have hσj_load : 3 * Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j (σ j) ≤ 2 * H :=
        (Nat.mul_le_mul_left 3 (hlist.prefixLoad_le j t₀)).trans ht₀_load
      have hσj_nonbig : cnt B (σ j) = 0 := by
        have hle1 := hphase1 B le_rfl (σ j)
        by_contra hne
        have h1 : cnt B (σ j) = 1 := by omega
        have hgt := hbig_load (k := B + r) (Nat.le_add_right B r) h1
        change 2 * H < 3 * Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j (σ j) at hgt
        omega
      have hσj_le1 : cnt (B + r) (σ j) ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ cnt (B + r) (σ j) := by omega
        have hlb : cnt (B + r) (σ j) * (H + 1) ≤
            3 * Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j (σ j) := by
          rw [Cslib.Algorithms.Lean.Scheduling.prefixLoad_def, Finset.mul_sum]
          calc cnt (B + r) (σ j) * (H + 1)
              = ∑ _i ∈ Finset.univ.filter (fun a : Fin N ↦ a.val < B + r ∧ σ a = σ j),
                  (H + 1) := by simp [cnt]
            _ ≤ ∑ i ∈ Finset.univ.filter (fun a : Fin N ↦ a.val < B + r ∧ σ a = σ j),
                  3 * s i := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hi' := Finset.mem_filter.mp hi
                have hltBM : i.val < B + M := by have := hi'.2.1; omega
                exact (hbm_iff i).mpr hltBM
        nlinarith
      constructor
      · intro t ht
        have hstep := hcnt_succ j t
        have hne : σ j ≠ t := fun hEq ↦ by rw [hEq] at hσj_nonbig; omega
        rw [ite_eq_right hne, add_zero] at hstep
        simpa [j, Nat.add_assoc] using hstep.trans (hbig_prev t ht)
      · intro t ht
        have hstep := hcnt_succ j t
        have hjv : j.val = B + r := rfl
        rw [hjv] at hstep
        by_cases hEq : σ j = t
        · rw [ite_eq_left hEq] at hstep
          subst hEq
          change cnt (B + r + 1) (σ j) ≤ 2
          omega
        · rw [ite_eq_right hEq, add_zero] at hstep
          have := hnon_prev t ht
          change cnt (B + r + 1) t ≤ 2
          omega
  -- Step 3: Verify completion bound `3 * (prefixLoad s σ j (σ j) + s j) ≤ 4 * H` for all `j`.
  refine three_mul_makespan_le_of_completion s σ fun j ↦ ?_
  by_cases hjB : j.val < B
  · have hex_empty : ∃ t₀ : Fin m, cnt j.val t₀ = 0 := by
      by_contra hall
      push Not at hall
      have hge : m ≤ ∑ t' : Fin m, cnt j.val t' := by
        calc m = ∑ _t' : Fin m, 1 := by simp
          _ ≤ ∑ t' : Fin m, cnt j.val t' :=
              Finset.sum_le_sum fun t' _ ↦ Nat.pos_of_ne_zero (hall t')
      rw [hcnt_sum j.val j.isLt.le] at hge
      omega
    obtain ⟨t₀, ht₀⟩ := hex_empty
    have hpre0 : Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j t₀ = 0 := by
      rw [Cslib.Algorithms.Lean.Scheduling.prefixLoad_def, Finset.sum_eq_zero]
      intro i hi
      have hpos : 0 < cnt j.val t₀ := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    have hpre_le : Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j (σ j) = 0 :=
      Nat.le_zero.mp ((hlist.prefixLoad_le j t₀).trans hpre0.le)
    have hsj := hitem_le_H j
    omega
  · by_cases hjBM : j.val < B + M
    · set r := j.val - B
      have hr : r < M := by omega
      have hBr : B + r = j.val := by omega
      obtain ⟨hbig_r, _⟩ := hphase2 r hr.le
      obtain ⟨t₀, _, _, ht₀_load⟩ := hex_light_nonbig hr hbig_r
      rw [hBr] at ht₀_load
      have hpre_le : 3 * Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j (σ j) ≤ 2 * H :=
        (Nat.mul_le_mul_left 3 (hlist.prefixLoad_le j t₀)).trans ht₀_load
      have hsj : 3 * s j ≤ 2 * H := by
        by_contra hgt
        exact hjB ((hbig_iff j).mp (Nat.lt_of_not_ge hgt))
      omega
    · have hpre := prefixLoad_le_of_sum_le hm hlist hsum_s j
      have hsj : 3 * s j ≤ H := by
        by_contra hgt
        exact hjBM ((hbm_iff j).mp (Nat.lt_of_not_ge hgt))
      omega

/-! ### Theorem 3 (`th:approx_1`, `main.tex:403-411`) -/

/-- **Theorem 3 (`th:approx_1`, `main.tex:403-411`)**: If `π` satisfies all demands with
`vol(π) ≤ vol(π*)` and `H* ≥ 3P`, then solving `I(π)` with `LPT-first` produces a feasible
schedule with `3 · H ≤ 4 · H*`. -/
theorem lpt_approx_large_optH (inst : MultiBotInstance)
    {π : Packing inst.P inst.K} {xStar : Schedule inst.P inst.K inst.T}
    (hxStar : IsOptSchedule inst xStar)
    (hdem : PackingSatisfiesDemands inst π)
    (hvol : packingVolume π ≤ packingVolume (associatedPacking xStar))
    (hH : 3 * inst.P ≤ optH inst) :
    ScheduleFeasible inst (lptScheduleOfPacking inst π) ∧
      3 * scheduleMakespan (lptScheduleOfPacking inst π) ≤ 4 * optH inst := by
  refine ⟨scheduleFeasible_lptScheduleOfPacking inst hdem, ?_⟩
  let _ : NeZero inst.T := ⟨inst.hT.ne'⟩
  have hitem_le : ∀ i : Fin (polyIMS inst π).n, 3 * (polyIMS inst π).size i ≤ optH inst := by
    intro i
    by_cases hgt : 3 * inst.P * inst.T < packingVolume π
    · exact polyIMS_item_size_le_third_optH inst hxStar hgt hvol i
    · have hle : packingVolume π ≤ 3 * inst.P * inst.T := Nat.le_of_not_gt hgt
      set b := (polyIMSItems inst π)[i]
      have hmem : b ∈ polyIMSItems inst π := List.getElem_mem i.isLt
      obtain ⟨p, k, hmem_pk⟩ := (mem_polyIMSItems_iff inst π b).mp hmem
      unfold pairBlockItems at hmem_pk
      rw [ite_eq_left hle] at hmem_pk
      rcases List.mem_replicate.mp hmem_pk with ⟨_, hb⟩
      have hsize : b.size = p.val + 1 := by simp [hb, BlockItem.size]
      have hp : p.val + 1 ≤ inst.P := p.isLt
      change 3 * b.size ≤ optH inst
      omega
  set e := Cslib.Algorithms.Lean.Scheduling.lptOrder (polyIMS inst π).size
  set s := (polyIMS inst π).size ∘ e
  set σ := Cslib.Algorithms.Lean.Scheduling.listSchedule (m := inst.T) s
  rw [lptScheduleOfPacking, scheduleMakespan_scheduleOfIMSAssignment, imsMakespan_imsLptSchedule]
  have hsum_s : ∑ i : Fin (polyIMS inst π).n, s i ≤ inst.T * optH inst := by
    calc ∑ i : Fin (polyIMS inst π).n, s i
        = ∑ i : Fin (polyIMS inst π).n, (polyIMS inst π).size i :=
          Equiv.sum_comp e (fun i ↦ (polyIMS inst π).size i)
      _ = packingVolume π := polyIMS_volume_eq inst π
      _ ≤ packingVolume (associatedPacking xStar) := hvol
      _ ≤ inst.T * scheduleMakespan xStar := packingVolume_associatedPacking_le xStar
      _ = inst.T * optH inst := by rw [hxStar.2]
  refine three_mul_makespan_le_of_completion s σ fun j ↦ ?_
  have hpre : Cslib.Algorithms.Lean.Scheduling.prefixLoad s σ j (σ j) ≤ optH inst :=
    prefixLoad_le_of_sum_le inst.hT
      (Cslib.Algorithms.Lean.Scheduling.isListSchedule_listSchedule (m := inst.T) s) hsum_s j
  have hsj : 3 * s j ≤ optH inst := hitem_le (e j)
  omega

/-- Rational form of Theorem 3 (`th:approx_1`): `H ≤ (4/3) · H*`. -/
theorem lpt_approx_large_optH_rat (inst : MultiBotInstance)
    {π : Packing inst.P inst.K} {xStar : Schedule inst.P inst.K inst.T}
    (hxStar : IsOptSchedule inst xStar)
    (hdem : PackingSatisfiesDemands inst π)
    (hvol : packingVolume π ≤ packingVolume (associatedPacking xStar))
    (hH : 3 * inst.P ≤ optH inst) :
    ScheduleFeasible inst (lptScheduleOfPacking inst π) ∧
      (scheduleMakespan (lptScheduleOfPacking inst π) : ℚ) ≤ (4 / 3 : ℚ) * (optH inst : ℚ) := by
  obtain ⟨hfeas, hnat⟩ := lpt_approx_large_optH inst hxStar hdem hvol hH
  have hq : (3 : ℚ) * (scheduleMakespan (lptScheduleOfPacking inst π) : ℚ) ≤
      (4 : ℚ) * (optH inst : ℚ) := by exact_mod_cast hnat
  exact ⟨hfeas, by linarith⟩

/-! ### Theorem 4 (`th:approx_2`, `main.tex:414-440`) -/

/-- **Theorem 4 (`th:approx_2`, `main.tex:414-440`)**: If `π` satisfies all demands with
`vol(π) ≤ vol(π*)`, `max(π) ≤ H*`, `scale_{H*}(π) ≤ T`, and `H* < 3P`, then solving `I(π)` with
`LPT-first` produces a feasible schedule with `3 · H ≤ 4 · H*`. -/
theorem lpt_approx_small_optH (inst : MultiBotInstance)
    {π : Packing inst.P inst.K} {xStar : Schedule inst.P inst.K inst.T}
    (hxStar : IsOptSchedule inst xStar)
    (hdem : PackingSatisfiesDemands inst π)
    (hvol : packingVolume π ≤ packingVolume (associatedPacking xStar))
    (hmax : packingMax π ≤ optH inst)
    (hscale : packingScale (optH inst) π ≤ (inst.T : ℚ))
    (hH : optH inst < 3 * inst.P) :
    ScheduleFeasible inst (lptScheduleOfPacking inst π) ∧
      3 * scheduleMakespan (lptScheduleOfPacking inst π) ≤ 4 * optH inst := by
  refine ⟨scheduleFeasible_lptScheduleOfPacking inst hdem, ?_⟩
  let _ : NeZero inst.T := ⟨inst.hT.ne'⟩
  set H := optH inst
  have hvol_le_TH : packingVolume π ≤ inst.T * H := by
    calc packingVolume π
        ≤ packingVolume (associatedPacking xStar) := hvol
      _ ≤ inst.T * scheduleMakespan xStar := packingVolume_associatedPacking_le xStar
      _ = inst.T * H := by rw [hxStar.2]
  have hvol_le_3PT : packingVolume π ≤ 3 * inst.P * inst.T := by
    have hmul : inst.T * H ≤ inst.T * (3 * inst.P) := Nat.mul_le_mul_left _ hH.le
    linarith
  set e := Cslib.Algorithms.Lean.Scheduling.lptOrder (polyIMS inst π).size
  set s := (polyIMS inst π).size ∘ e
  set σ := Cslib.Algorithms.Lean.Scheduling.listSchedule (m := inst.T) s
  have hsum_s : ∑ i : Fin (polyIMS inst π).n, s i ≤ inst.T * H := by
    calc ∑ i : Fin (polyIMS inst π).n, s i
        = ∑ i : Fin (polyIMS inst π).n, (polyIMS inst π).size i :=
          Equiv.sum_comp e (fun i ↦ (polyIMS inst π).size i)
      _ = packingVolume π := polyIMS_volume_eq inst π
      _ ≤ inst.T * H := hvol_le_TH
  have hitem_le_H : ∀ i : Fin (polyIMS inst π).n, s i ≤ H := by
    intro i
    set b := (polyIMSItems inst π)[e i]
    have hmem : b ∈ polyIMSItems inst π := List.getElem_mem (e i).isLt
    obtain ⟨p, k, hmem_pk⟩ := (mem_polyIMSItems_iff inst π b).mp hmem
    unfold pairBlockItems at hmem_pk
    rw [ite_eq_left hvol_le_3PT] at hmem_pk
    rcases List.mem_replicate.mp hmem_pk with ⟨hne_zero, hb⟩
    have hsize : b.size = p.val + 1 := by simp [hb, BlockItem.size]
    change b.size ≤ H
    rw [hsize]
    by_contra hgt
    exact hne_zero ((packingMax_le_iff π).mp hmax p k (Nat.lt_of_not_ge hgt))
  have hscale_items : ∑ i : Fin (polyIMS inst π).n, scaleWeight H (s i) ≤ 2 * inst.T := by
    have heq_w : ∑ i : Fin (polyIMS inst π).n, scaleWeight H (s i) = twiceScale H π := by
      calc ∑ i : Fin (polyIMS inst π).n, scaleWeight H (s i)
          = ∑ i : Fin (polyIMS inst π).n, scaleWeight H ((polyIMS inst π).size i) :=
            Equiv.sum_comp e (fun i ↦ scaleWeight H ((polyIMS inst π).size i))
        _ = ∑ p : Fin inst.P, ∑ k : Fin inst.K,
              ((pairBlockItems inst π p k).map (fun b ↦ scaleWeight H b.size)).sum :=
            sum_polyIMSItems inst π (fun b ↦ scaleWeight H b.size)
        _ = ∑ p : Fin inst.P, ∑ k : Fin inst.K, scaleWeight H (p.val + 1) * π p k := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [pairBlockItems, ite_eq_left hvol_le_3PT, List.map_replicate,
              List.sum_replicate, smul_eq_mul, BlockItem.size, mul_one]
            exact mul_comm _ _
        _ = twiceScale H π := by rw [twiceScale_eq_sum_swap]
    rw [heq_w]
    exact (packingScale_le_nat_iff H π inst.T).mp hscale
  rw [lptScheduleOfPacking, scheduleMakespan_scheduleOfIMSAssignment, imsMakespan_imsLptSchedule]
  exact three_mul_makespan_le_of_scale inst.hT
    (Cslib.Algorithms.Lean.Scheduling.antitone_comp_lptOrder _)
    (Cslib.Algorithms.Lean.Scheduling.isListSchedule_listSchedule (m := inst.T) s)
    hsum_s hitem_le_H hscale_items

/-- Rational form of Theorem 4 (`th:approx_2`): `H ≤ (4/3) · H*`. -/
theorem lpt_approx_small_optH_rat (inst : MultiBotInstance)
    {π : Packing inst.P inst.K} {xStar : Schedule inst.P inst.K inst.T}
    (hxStar : IsOptSchedule inst xStar)
    (hdem : PackingSatisfiesDemands inst π)
    (hvol : packingVolume π ≤ packingVolume (associatedPacking xStar))
    (hmax : packingMax π ≤ optH inst)
    (hscale : packingScale (optH inst) π ≤ (inst.T : ℚ))
    (hH : optH inst < 3 * inst.P) :
    ScheduleFeasible inst (lptScheduleOfPacking inst π) ∧
      (scheduleMakespan (lptScheduleOfPacking inst π) : ℚ) ≤ (4 / 3 : ℚ) * (optH inst : ℚ) := by
  obtain ⟨hfeas, hnat⟩ := lpt_approx_small_optH inst hxStar hdem hvol hmax hscale hH
  have hq : (3 : ℚ) * (scheduleMakespan (lptScheduleOfPacking inst π) : ℚ) ≤
      (4 : ℚ) * (optH inst : ℚ) := by exact_mod_cast hnat
  exact ⟨hfeas, by linarith⟩

/-- List-based Theorem 3 (`th:approx_1`): for any permutation `items` of `polyIMSItems inst π`
and any list schedule `σ`, if `vol(π) ≤ vol(π*)` and `H* ≥ 3P`, then `3 · H ≤ 4 · H*`. -/
theorem lpt_approx_large_optH_of_list (inst : MultiBotInstance)
    {π : Packing inst.P inst.K} {xStar : Schedule inst.P inst.K inst.T}
    (hxStar : IsOptSchedule inst xStar)
    (hdem : PackingSatisfiesDemands inst π)
    (hvol : packingVolume π ≤ packingVolume (associatedPacking xStar))
    (hH : 3 * inst.P ≤ optH inst)
    {items : List (BlockItem inst.P inst.K)} (hperm : items.Perm (polyIMSItems inst π))
    {σ : Fin items.length → Fin inst.T}
    (hlist : Cslib.Algorithms.Lean.Scheduling.IsListSchedule
      (fun i : Fin items.length ↦ items[i].size) σ) :
    ScheduleFeasible inst (scheduleOfBlockList inst items σ) ∧
      3 * scheduleMakespan (scheduleOfBlockList inst items σ) ≤ 4 * optH inst := by
  refine ⟨scheduleFeasible_scheduleOfBlockList inst hdem hperm σ, ?_⟩
  let _ : NeZero inst.T := ⟨inst.hT.ne'⟩
  have hitem_le : ∀ i : Fin items.length, 3 * items[i].size ≤ optH inst := by
    intro i
    have hmem : items[i] ∈ polyIMSItems inst π := hperm.mem_iff.mp (List.getElem_mem i.isLt)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem.mp hmem
    have hsz : items[i].size = (polyIMS inst π).size ⟨j, hj.1⟩ := by
      simp [polyIMS, hj.2]
    rw [hsz]
    by_cases hgt : 3 * inst.P * inst.T < packingVolume π
    · exact polyIMS_item_size_le_third_optH inst hxStar hgt hvol ⟨j, hj.1⟩
    · have hle : packingVolume π ≤ 3 * inst.P * inst.T := Nat.le_of_not_gt hgt
      set b := (polyIMSItems inst π)[j]'hj.1
      have hmem' : b ∈ polyIMSItems inst π := List.getElem_mem hj.1
      obtain ⟨p, k, hmem_pk⟩ := (mem_polyIMSItems_iff inst π b).mp hmem'
      unfold pairBlockItems at hmem_pk
      rw [ite_eq_left hle] at hmem_pk
      rcases List.mem_replicate.mp hmem_pk with ⟨_, hb⟩
      have hsize : b.size = p.val + 1 := by simp [hb, BlockItem.size]
      have hp : p.val + 1 ≤ inst.P := p.isLt
      change 3 * b.size ≤ optH inst
      omega
  have hsum_s : ∑ i : Fin items.length, items[i].size ≤ inst.T * optH inst := by
    calc ∑ i : Fin items.length, items[i].size
        = ∑ i : Fin (polyIMS inst π).n, (polyIMS inst π).size i := by
          rw [fin_sum_list_eq_sum_map, (hperm.map BlockItem.size).sum_eq,
            ← fin_sum_list_eq_sum_map]
      _ = packingVolume π := polyIMS_volume_eq inst π
      _ ≤ packingVolume (associatedPacking xStar) := hvol
      _ ≤ inst.T * scheduleMakespan xStar := packingVolume_associatedPacking_le xStar
      _ = inst.T * optH inst := by rw [hxStar.2]
  rw [scheduleMakespan_scheduleOfBlockList]
  refine three_mul_makespan_le_of_completion _ σ fun j ↦ ?_
  have hpre : Cslib.Algorithms.Lean.Scheduling.prefixLoad
      (fun i : Fin items.length ↦ items[i].size) σ j (σ j) ≤ optH inst :=
    prefixLoad_le_of_sum_le inst.hT hlist hsum_s j
  have hsj : 3 * items[j].size ≤ optH inst := hitem_le j
  omega

/-- List-based Theorem 4 (`th:approx_2`): for any descending-sorted permutation `items` of
`polyIMSItems inst π` and any list schedule `σ`, if `vol(π) ≤ vol(π*)`, `max(π) ≤ H*`,
`scale_{H*}(π) ≤ T`, and `H* < 3P`, then `3 · H ≤ 4 · H*`. -/
theorem lpt_approx_small_optH_of_list (inst : MultiBotInstance)
    {π : Packing inst.P inst.K} {xStar : Schedule inst.P inst.K inst.T}
    (hxStar : IsOptSchedule inst xStar)
    (hdem : PackingSatisfiesDemands inst π)
    (hvol : packingVolume π ≤ packingVolume (associatedPacking xStar))
    (hmax : packingMax π ≤ optH inst)
    (hscale : packingScale (optH inst) π ≤ (inst.T : ℚ))
    (hH : optH inst < 3 * inst.P)
    {items : List (BlockItem inst.P inst.K)} (hperm : items.Perm (polyIMSItems inst π))
    (hsort : items.Pairwise fun a b ↦ b.size ≤ a.size)
    {σ : Fin items.length → Fin inst.T}
    (hlist : Cslib.Algorithms.Lean.Scheduling.IsListSchedule
      (fun i : Fin items.length ↦ items[i].size) σ) :
    ScheduleFeasible inst (scheduleOfBlockList inst items σ) ∧
      3 * scheduleMakespan (scheduleOfBlockList inst items σ) ≤ 4 * optH inst := by
  refine ⟨scheduleFeasible_scheduleOfBlockList inst hdem hperm σ, ?_⟩
  let _ : NeZero inst.T := ⟨inst.hT.ne'⟩
  set H := optH inst
  have hvol_le_TH : packingVolume π ≤ inst.T * H := by
    calc packingVolume π
        ≤ packingVolume (associatedPacking xStar) := hvol
      _ ≤ inst.T * scheduleMakespan xStar := packingVolume_associatedPacking_le xStar
      _ = inst.T * H := by rw [hxStar.2]
  have hvol_le_3PT : packingVolume π ≤ 3 * inst.P * inst.T := by
    have hmul : inst.T * H ≤ inst.T * (3 * inst.P) := Nat.mul_le_mul_left _ hH.le
    linarith
  have hsum_s : ∑ i : Fin items.length, items[i].size ≤ inst.T * H := by
    calc ∑ i : Fin items.length, items[i].size
        = ∑ i : Fin (polyIMS inst π).n, (polyIMS inst π).size i := by
          rw [fin_sum_list_eq_sum_map, (hperm.map BlockItem.size).sum_eq,
            ← fin_sum_list_eq_sum_map]
      _ = packingVolume π := polyIMS_volume_eq inst π
      _ ≤ inst.T * H := hvol_le_TH
  have hitem_le_H : ∀ i : Fin items.length, items[i].size ≤ H := by
    intro i
    have hmem : items[i] ∈ polyIMSItems inst π := hperm.mem_iff.mp (List.getElem_mem i.isLt)
    obtain ⟨p, k, hmem_pk⟩ := (mem_polyIMSItems_iff inst π items[i]).mp hmem
    unfold pairBlockItems at hmem_pk
    rw [ite_eq_left hvol_le_3PT] at hmem_pk
    rcases List.mem_replicate.mp hmem_pk with ⟨hne_zero, hb⟩
    have hsize : items[i].size = p.val + 1 := by simp [hb, BlockItem.size]
    rw [hsize]
    by_contra hgt
    exact hne_zero ((packingMax_le_iff π).mp hmax p k (Nat.lt_of_not_ge hgt))
  have hscale_items : ∑ i : Fin items.length, scaleWeight H items[i].size ≤ 2 * inst.T := by
    have heq_w : ∑ i : Fin items.length, scaleWeight H items[i].size = twiceScale H π := by
      calc ∑ i : Fin items.length, scaleWeight H items[i].size
          = ∑ p : Fin inst.P, ∑ k : Fin inst.K,
              ((pairBlockItems inst π p k).map (fun b ↦ scaleWeight H b.size)).sum :=
            sum_blockItems inst π hperm (fun b ↦ scaleWeight H b.size)
        _ = ∑ p : Fin inst.P, ∑ k : Fin inst.K, scaleWeight H (p.val + 1) * π p k := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [pairBlockItems, ite_eq_left hvol_le_3PT, List.map_replicate,
              List.sum_replicate, smul_eq_mul, BlockItem.size, mul_one]
            exact mul_comm _ _
        _ = twiceScale H π := by rw [twiceScale_eq_sum_swap]
    rw [heq_w]
    exact (packingScale_le_nat_iff H π inst.T).mp hscale
  have hanti : Antitone (fun i : Fin items.length ↦ items[i].size) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsort) i.val j.val i.isLt j.isLt hlt
  rw [scheduleMakespan_scheduleOfBlockList]
  exact three_mul_makespan_le_of_scale inst.hT hanti hlist hsum_s hitem_le_H hscale_items

end Papers.arxiv_2401_00419
