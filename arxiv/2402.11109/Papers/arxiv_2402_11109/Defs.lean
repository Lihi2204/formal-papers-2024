module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Calinescu, Gruia Calinescu, Sami
   Davies, Samir Khuller, Shirley Zhang, "Online Flexible Busy Time Scheduling on Heterogeneous
   Machines", arXiv:2402.11109, https://arxiv.org/abs/2402.11109. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Online Flexible Busy Time Scheduling

This module formalizes the problem setup from Section 1.3 (`sec:prelims`) of
*Online Flexible Busy Time Scheduling on Heterogeneous Machines* (`arXiv:2402.11109`).

## Main definitions

- `Job`: a unit-length job with integral release time and deadline satisfying `release ≤ deadline`.
- `MachineSpec`: a finite collection of `K ≥ 1` heterogeneous machine types with strictly
  increasing positive integer capacities `B_k ≥ 1` and strictly increasing costs `c_k ≥ 1`.
- `Pow2MachineSpec`: a normalized family of machine types (Assumption 3.1 / Proposition 3.2) where
  type `k : ℕ` has cost `2 ^ k` and capacity `B_k ≥ 1` with non-increasing cost per job
  `2 ^ (k + 1) / B_{k+1} ≤ 2 ^ k / B_k`.
- `Batch`, `scheduleCost`, `IsValidSchedule`, `optCost`: batches, schedule costs, valid
  partitions of jobs into batches, and offline optimal cost `cost(OPT)`.
- `Agreeable`: agreeable deadlines (`r_j < r_{j'} → d_j ≤ d_{j'}`).
- `OnlineAlgorithm`, `OnlineAlgorithm.runUntil`, `OnlineAlgorithm.run`: causal step-by-step
  deterministic online scheduling algorithms.

## Main results

- `exists_validSchedule`, `optCost_le`, `le_optCost`, `optCost_mono_subset`: core API for
  `optCost` guarding totalized `sInf`.
- `optCost_disjoint_intervals`: offline optimal cost decomposes additively across job subsets
  whose active intervals lie in pairwise disjoint closed intervals.
- `OnlineAlgorithm.runUntil_eq_of_arrivals_eq`: prefix causality of online algorithms.
-/

public section

namespace Papers.arxiv_2402_11109

/-- A unit-length job with integral release time `r_j` and deadline `d_j`,
satisfying `r_j ≤ d_j`. -/
@[ext]
structure Job where
  /-- Integral release (arrival) time `r_j`. -/
  release : ℕ
  /-- Integral deadline `d_j`. -/
  deadline : ℕ
  /-- Feasibility window invariant `r_j ≤ d_j`. -/
  release_le_deadline : release ≤ deadline
  deriving DecidableEq

/-- A finite specification of `K ≥ 1` heterogeneous machine types ordered by strictly increasing
capacities `B_0 < B_1 < ...` and strictly increasing costs `1 ≤ c_0 < c_1 < ...`
(Section 1.3 `sec:prelims`). -/
@[ext]
structure MachineSpec where
  /-- Number `K` of distinct machine types. -/
  numTypes : ℕ
  /-- At least one machine type is available. -/
  numTypes_pos : 0 < numTypes
  /-- Capacity `B_k ∈ ℤ_{≥ 1}` of machine type `k`. -/
  capacity : Fin numTypes → ℕ
  /-- Per-step busy cost `c_k ≥ 1` of machine type `k`. -/
  cost : Fin numTypes → ℝ
  /-- Every machine type has capacity at least `1`. -/
  capacity_pos : ∀ k, 1 ≤ capacity k
  /-- Machine capacities are strictly increasing in type index. -/
  capacity_strictMono : StrictMono capacity
  /-- Every machine type has cost at least `1`. -/
  cost_ge_one : ∀ k, 1 ≤ cost k
  /-- Machine costs are strictly increasing in type index. -/
  cost_strictMono : StrictMono cost

namespace MachineSpec

/-- The cheapest machine type (type `0`). -/
def typeZero (M : MachineSpec) : Fin M.numTypes := ⟨0, M.numTypes_pos⟩

/-- Every machine type has nonnegative cost. -/
theorem cost_nonneg (M : MachineSpec) (k : Fin M.numTypes) : 0 ≤ M.cost k :=
  le_trans zero_le_one (M.cost_ge_one k)

/-- Every machine type has strictly positive cost. -/
theorem cost_pos (M : MachineSpec) (k : Fin M.numTypes) : 0 < M.cost k :=
  lt_of_lt_of_le zero_lt_one (M.cost_ge_one k)

/-- Machine type `0` has the smallest cost among all types. -/
theorem cost_typeZero_le (M : MachineSpec) (k : Fin M.numTypes) :
    M.cost M.typeZero ≤ M.cost k :=
  M.cost_strictMono.monotone (Nat.zero_le k.val)

end MachineSpec

/-- Normalized machine types satisfying Assumption `assm: cost-ratios` (`c_k = 2 ^ k`) and
Proposition `prop: cost-per-person` (non-increasing cost per unit capacity
`2 ^ (k + 1) / B_{k+1} ≤ 2 ^ k / B_k`, equivalently `2 * B_k ≤ B_{k+1}`). -/
@[ext]
structure Pow2MachineSpec where
  /-- Capacity `B_k ≥ 1` of machine type `k : ℕ` (with cost `2 ^ k`). -/
  capacity : ℕ → ℕ
  /-- Every machine type has capacity at least `1`. -/
  capacity_pos : ∀ k, 1 ≤ capacity k
  /-- Capacities at least double at each step (equivalent to non-increasing cost per job
  `2 ^ (k + 1) / B_{k+1} ≤ 2 ^ k / B_k`). -/
  two_mul_capacity_le : ∀ k, 2 * capacity k ≤ capacity (k + 1)

namespace Pow2MachineSpec

/-- Cost `c_k = 2 ^ k` of machine type `k` under Assumption `assm: cost-ratios`. -/
@[expose] def cost (k : ℕ) : ℝ := (2 : ℝ) ^ k

/-- Formula for `Pow2MachineSpec.cost k` as `(2 : ℝ) ^ k`. -/
theorem cost_eq_pow (k : ℕ) : cost k = (2 : ℝ) ^ k := by rfl

/-- Machine type `0` has unit cost `1`. -/
theorem cost_zero : cost 0 = 1 := by simp [cost]

/-- Stepping up one virtual machine type doubles the cost. -/
theorem cost_succ (k : ℕ) : cost (k + 1) = 2 * cost k := by
  simp [cost, pow_succ, mul_comm]

/-- `Pow2MachineSpec.cost k` is at least `1`. -/
theorem one_le_cost (k : ℕ) : (1 : ℝ) ≤ cost k := by
  unfold cost
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

/-- `Pow2MachineSpec.cost k` is nonnegative. -/
theorem cost_nonneg (k : ℕ) : 0 ≤ cost k := by
  unfold cost
  positivity

/-- `Pow2MachineSpec.cost k` is strictly positive. -/
theorem cost_pos (k : ℕ) : 0 < cost k := by
  unfold cost
  positivity

/-- Capacity grows at least as fast as `2 ^ k * B_0`. -/
theorem pow_two_mul_le_capacity (M : Pow2MachineSpec) :
    ∀ k, 2 ^ k * M.capacity 0 ≤ M.capacity k
  | 0 => by simp
  | k + 1 => by
    calc
      2 ^ (k + 1) * M.capacity 0 = 2 * (2 ^ k * M.capacity 0) := by ring
      _ ≤ 2 * M.capacity k := Nat.mul_le_mul_left 2 (M.pow_two_mul_le_capacity k)
      _ ≤ M.capacity (k + 1) := M.two_mul_capacity_le k

/-- Capacity of type `k` is at least `2 ^ k`. -/
theorem pow_two_le_capacity (M : Pow2MachineSpec) (k : ℕ) : 2 ^ k ≤ M.capacity k := by
  calc
    2 ^ k = 2 ^ k * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ k * M.capacity 0 := Nat.mul_le_mul_left _ (M.capacity_pos 0)
    _ ≤ M.capacity k := M.pow_two_mul_le_capacity k

/-- Capacities are strictly increasing in type index. -/
theorem capacity_strictMono (M : Pow2MachineSpec) : StrictMono M.capacity := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hpos := M.capacity_pos k
  have h2 := M.two_mul_capacity_le k
  omega

/-- Cost-per-job ratio `2 ^ k / B_k` is antitone in `k` (Proposition `prop: cost-per-person`). -/
theorem costPerJob_antitone (M : Pow2MachineSpec) :
    Antitone (fun k ↦ cost k / (M.capacity k : ℝ)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hpos1 : (0 : ℝ) < M.capacity k := Nat.cast_pos.mpr (M.capacity_pos k)
  have hpos2 : (0 : ℝ) < M.capacity (k + 1) := Nat.cast_pos.mpr (M.capacity_pos (k + 1))
  rw [div_le_div_iff₀ hpos2 hpos1]
  have hcap : (2 : ℝ) * M.capacity k ≤ M.capacity (k + 1) := by
    exact_mod_cast M.two_mul_capacity_le k
  have hpow : cost (k + 1) = 2 * cost k := by
    simp [cost, pow_succ, mul_comm]
  rw [hpow]
  have hcost : 0 ≤ cost k := cost_nonneg k
  nlinarith

/-- Equivalence between `2 * B_k ≤ B_{k+1}` and `2^(k+1) / B_{k+1} ≤ 2^k / B_k`. -/
theorem costPerJob_step_iff {b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (k : ℕ) :
    cost (k + 1) / (b₂ : ℝ) ≤ cost k / (b₁ : ℝ) ↔ 2 * b₁ ≤ b₂ := by
  have h1 : (0 : ℝ) < b₁ := Nat.cast_pos.mpr hb₁
  have h2 : (0 : ℝ) < b₂ := Nat.cast_pos.mpr hb₂
  have hpow : cost (k + 1) = 2 * cost k := by simp [cost, pow_succ, mul_comm]
  have hck : 0 < cost k := cost_pos k
  rw [div_le_div_iff₀ h2 h1, hpow]
  constructor
  · intro h
    have h' : (2 * b₁ : ℝ) ≤ (b₂ : ℝ) := by nlinarith
    exact_mod_cast h'
  · intro h
    have h' : (2 * b₁ : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast h
    nlinarith

end Pow2MachineSpec

/-- A batch of jobs executed simultaneously on one machine of type `machineType` at time `time`
(Section 1.3 `sec:prelims`). -/
@[ext]
structure Batch (ι : Type*) (κ : Type*) where
  /-- The set of jobs `J(X)` executed in this batch. -/
  jobs : Finset ι
  /-- The machine type `t(X)` executing this batch. -/
  machineType : κ
  /-- The execution time slot `τ(X)`. -/
  time : ℕ

/-- Total cost of a schedule (list of batches) under per-type cost function `cost`. -/
def scheduleCost {ι κ : Type*} (cost : κ → ℝ) (S : List (Batch ι κ)) : ℝ :=
  (S.map fun X ↦ cost X.machineType).sum

/-- Semantic characterization of `scheduleCost` as the sum of batch machine costs. -/
theorem scheduleCost_eq_sum {ι κ : Type*} (cost : κ → ℝ) (S : List (Batch ι κ)) :
    scheduleCost cost S = (S.map fun X ↦ cost X.machineType).sum := by rfl

@[simp]
theorem scheduleCost_nil {ι κ : Type*} (cost : κ → ℝ) :
    scheduleCost (ι := ι) cost [] = 0 := by rfl

@[simp]
theorem scheduleCost_cons {ι κ : Type*} (cost : κ → ℝ) (X : Batch ι κ) (S : List (Batch ι κ)) :
    scheduleCost cost (X :: S) = cost X.machineType + scheduleCost cost S := by rfl

@[simp]
theorem scheduleCost_append {ι κ : Type*} (cost : κ → ℝ) (S₁ S₂ : List (Batch ι κ)) :
    scheduleCost cost (S₁ ++ S₂) = scheduleCost cost S₁ + scheduleCost cost S₂ := by
  simp [scheduleCost]

/-- `scheduleCost` is nonnegative whenever all machine costs are nonnegative. -/
theorem scheduleCost_nonneg {ι κ : Type*} {cost : κ → ℝ} (hcost : ∀ k, 0 ≤ cost k)
    (S : List (Batch ι κ)) : 0 ≤ scheduleCost cost S := by
  induction S with
  | nil => simp
  | cons X S ih =>
    simp only [scheduleCost_cons]
    exact add_nonneg (hcost X.machineType) ih

/-- A list of batches `S` is a valid schedule for job set `J` under capacities `cap` if:
1. every batch contains only jobs from `J`,
2. every batch respects its machine capacity `|J(X)| ≤ B_{t(X)}`,
3. every job `j ∈ J(X)` is active at `τ(X)` (`r_j ≤ τ(X) ≤ d_j`),
4. batches are pairwise disjoint, and
5. every job in `J` is assigned to some batch in `S`. -/
structure IsValidSchedule {ι κ : Type*} (cap : κ → ℕ) (job : ι → Job)
    (J : Finset ι) (S : List (Batch ι κ)) : Prop where
  /-- Every batch contains only jobs from `J`. -/
  subset : ∀ X ∈ S, X.jobs ⊆ J
  /-- Every batch has size at most the capacity of its machine type. -/
  card_le : ∀ X ∈ S, X.jobs.card ≤ cap X.machineType
  /-- Every job in a batch is executed within its `[r_j, d_j]` window. -/
  in_window : ∀ X ∈ S, ∀ j ∈ X.jobs, (job j).release ≤ X.time ∧ X.time ≤ (job j).deadline
  /-- Distinct batches in `S` have disjoint job sets. -/
  pairwise_disjoint : S.Pairwise (fun X Y ↦ Disjoint X.jobs Y.jobs)
  /-- Every job in `J` is scheduled in some batch of `S`. -/
  covers : ∀ j ∈ J, ∃ X ∈ S, j ∈ X.jobs

/-- The empty schedule is valid for the empty job set. -/
theorem isValidSchedule_empty {ι κ : Type*} (cap : κ → ℕ) (job : ι → Job) :
    IsValidSchedule cap job ∅ ([] : List (Batch ι κ)) where
  subset _ h := absurd h (by simp)
  card_le _ h := absurd h (by simp)
  in_window _ h := absurd h (by simp)
  pairwise_disjoint := List.Pairwise.nil
  covers _ h := absurd h (by simp)

/-- Every job in `J` belongs to a unique batch index in a valid schedule `S`. -/
theorem IsValidSchedule.existsUnique_batch_index {ι κ : Type*} {cap : κ → ℕ} {job : ι → Job}
    {J : Finset ι} {S : List (Batch ι κ)} (hS : IsValidSchedule cap job J S)
    {j : ι} (hj : j ∈ J) :
    ∃! idx : Fin S.length, j ∈ (S[idx]).jobs := by
  obtain ⟨X, hX, hjX⟩ := hS.covers j hj
  obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hX
  refine ⟨⟨idx, hlt⟩, hjX, ?_⟩
  intro idx' hj'
  by_contra hne
  have hval : idx'.val ≠ idx := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt' | hgt'
  · have hdisj := (List.pairwise_iff_getElem.mp hS.pairwise_disjoint) idx'.val idx
      idx'.isLt hlt hlt'
    exact Finset.disjoint_left.mp hdisj hj' hjX
  · have hdisj := (List.pairwise_iff_getElem.mp hS.pairwise_disjoint) idx idx'.val
      hlt idx'.isLt hgt'
    exact Finset.disjoint_left.mp hdisj hjX hj'

/-- Whenever some machine type `k₀` has capacity at least `1`, every finite job set `J` admits
a valid schedule (placing each job in its own singleton batch at its release time). -/
theorem exists_validSchedule {ι κ : Type*} {cap : κ → ℕ}
    (k₀ : κ) (hk₀ : 1 ≤ cap k₀) (job : ι → Job) (J : Finset ι) :
    ∃ S : List (Batch ι κ), IsValidSchedule cap job J S := by
  classical
  refine ⟨J.toList.map fun j ↦ ⟨{j}, k₀, (job j).release⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases List.mem_map.mp hX with ⟨j, hj, rfl⟩
    exact Finset.singleton_subset_iff.mpr (Finset.mem_toList.mp hj)
  · intro X hX
    rcases List.mem_map.mp hX with ⟨j, _, rfl⟩
    simpa using hk₀
  · intro X hX j' hj'
    rcases List.mem_map.mp hX with ⟨j, _, rfl⟩
    simp only [Finset.mem_singleton] at hj'
    subst hj'
    exact ⟨le_rfl, (job j').release_le_deadline⟩
  · rw [List.pairwise_map]
    exact (Finset.nodup_toList J).imp fun hne ↦ Finset.disjoint_singleton.mpr hne
  · intro j hj
    exact ⟨⟨{j}, k₀, (job j).release⟩,
      List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩,
      Finset.mem_singleton_self j⟩

/-- Restricting a valid schedule for `J₂` to a subset `J₁ ⊆ J₂` yields a valid schedule for `J₁`
with the same cost. -/
theorem IsValidSchedule.restrict {ι κ : Type*} [DecidableEq ι] {cap : κ → ℕ} {job : ι → Job}
    {J₁ J₂ : Finset ι} {S : List (Batch ι κ)} (hS : IsValidSchedule cap job J₂ S)
    (hsub : J₁ ⊆ J₂) :
    IsValidSchedule cap job J₁ (S.map fun X ↦ ⟨X.jobs ∩ J₁, X.machineType, X.time⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases List.mem_map.mp hX with ⟨Y, _, rfl⟩
    exact Finset.inter_subset_right
  · intro X hX
    rcases List.mem_map.mp hX with ⟨Y, hY, rfl⟩
    exact le_trans (Finset.card_le_card Finset.inter_subset_left) (hS.card_le Y hY)
  · intro X hX j hj
    rcases List.mem_map.mp hX with ⟨Y, hY, rfl⟩
    exact hS.in_window Y hY j (Finset.mem_inter.mp hj).1
  · rw [List.pairwise_map]
    exact hS.pairwise_disjoint.imp fun hdisj ↦
      hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
  · intro j hj
    obtain ⟨Y, hY, hjY⟩ := hS.covers j (hsub hj)
    exact ⟨⟨Y.jobs ∩ J₁, Y.machineType, Y.time⟩,
      List.mem_map.mpr ⟨Y, hY, rfl⟩, Finset.mem_inter.mpr ⟨hjY, hj⟩⟩

/-- Restricting a schedule preserves its cost. -/
theorem scheduleCost_restrict {ι κ : Type*} [DecidableEq ι] (cost : κ → ℝ)
    (J₁ : Finset ι) (S : List (Batch ι κ)) :
    scheduleCost cost (S.map fun X ↦ ⟨X.jobs ∩ J₁, X.machineType, X.time⟩) =
      scheduleCost cost S := by
  simp [scheduleCost, List.map_map, Function.comp_def]

/-- Concatenating valid schedules for disjoint job sets yields a valid schedule for their union. -/
theorem IsValidSchedule.append {ι κ : Type*} [DecidableEq ι] {cap : κ → ℕ} {job : ι → Job}
    {J₁ J₂ : Finset ι} {S₁ S₂ : List (Batch ι κ)}
    (h₁ : IsValidSchedule cap job J₁ S₁) (h₂ : IsValidSchedule cap job J₂ S₂)
    (hdisj : Disjoint J₁ J₂) :
    IsValidSchedule cap job (J₁ ∪ J₂) (S₁ ++ S₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases List.mem_append.mp hX with hX₁ | hX₂
    · exact (h₁.subset X hX₁).trans Finset.subset_union_left
    · exact (h₂.subset X hX₂).trans Finset.subset_union_right
  · intro X hX
    rcases List.mem_append.mp hX with hX₁ | hX₂
    · exact h₁.card_le X hX₁
    · exact h₂.card_le X hX₂
  · intro X hX j hj
    rcases List.mem_append.mp hX with hX₁ | hX₂
    · exact h₁.in_window X hX₁ j hj
    · exact h₂.in_window X hX₂ j hj
  · rw [List.pairwise_append]
    refine ⟨h₁.pairwise_disjoint, h₂.pairwise_disjoint, ?_⟩
    intro X hX Y hY
    exact hdisj.mono (h₁.subset X hX) (h₂.subset Y hY)
  · intro j hj
    rcases Finset.mem_union.mp hj with hj₁ | hj₂
    · obtain ⟨X, hX, hjX⟩ := h₁.covers j hj₁
      exact ⟨X, List.mem_append_left _ hX, hjX⟩
    · obtain ⟨X, hX, hjX⟩ := h₂.covers j hj₂
      exact ⟨X, List.mem_append_right _ hX, hjX⟩

/-- Offline optimal cost `cost(OPT)` for job set `J` under capacities `cap` and costs `cost`. -/
noncomputable def optCost {ι κ : Type*} (cap : κ → ℕ) (cost : κ → ℝ) (job : ι → Job)
    (J : Finset ι) : ℝ :=
  sInf { c : ℝ | ∃ S : List (Batch ι κ), IsValidSchedule cap job J S ∧ scheduleCost cost S = c }

/-- The set of costs of valid schedules is bounded below by `0` when all machine costs are
nonnegative. -/
theorem bddBelow_validSchedule_costs {ι κ : Type*} {cap : κ → ℕ} {cost : κ → ℝ}
    (hcost : ∀ k, 0 ≤ cost k) (job : ι → Job) (J : Finset ι) :
    BddBelow { c : ℝ | ∃ S : List (Batch ι κ),
      IsValidSchedule cap job J S ∧ scheduleCost cost S = c } := by
  refine ⟨0, ?_⟩
  rintro c ⟨S, _, rfl⟩
  exact scheduleCost_nonneg hcost S

/-- `optCost` is at most the cost of any valid schedule. -/
theorem optCost_le {ι κ : Type*} {cap : κ → ℕ} {cost : κ → ℝ}
    (hcost : ∀ k, 0 ≤ cost k) {job : ι → Job} {J : Finset ι} {S : List (Batch ι κ)}
    (hS : IsValidSchedule cap job J S) :
    optCost cap cost job J ≤ scheduleCost cost S :=
  csInf_le (bddBelow_validSchedule_costs hcost job J) ⟨S, hS, rfl⟩

/-- A lower bound `c` holding for every valid schedule is a lower bound on `optCost`. -/
theorem le_optCost {ι κ : Type*} {cap : κ → ℕ} {cost : κ → ℝ}
    (k₀ : κ) (hk₀ : 1 ≤ cap k₀) {job : ι → Job} {J : Finset ι} {c : ℝ}
    (h : ∀ S : List (Batch ι κ), IsValidSchedule cap job J S → c ≤ scheduleCost cost S) :
    c ≤ optCost cap cost job J := by
  obtain ⟨S₀, hS₀⟩ := exists_validSchedule k₀ hk₀ job J
  refine le_csInf ⟨scheduleCost cost S₀, S₀, hS₀, rfl⟩ ?_
  rintro _ ⟨S, hS, rfl⟩
  exact h S hS

/-- `optCost` is nonnegative whenever all machine costs are nonnegative. -/
theorem optCost_nonneg {ι κ : Type*} {cap : κ → ℕ} {cost : κ → ℝ}
    (k₀ : κ) (hk₀ : 1 ≤ cap k₀) (hcost : ∀ k, 0 ≤ cost k) (job : ι → Job) (J : Finset ι) :
    0 ≤ optCost cap cost job J :=
  le_optCost k₀ hk₀ fun S _ ↦ scheduleCost_nonneg hcost S

/-- `optCost` of the empty job set is `0`. -/
theorem optCost_empty {ι κ : Type*} {cap : κ → ℕ} {cost : κ → ℝ}
    (hcost : ∀ k, 0 ≤ cost k) (job : ι → Job) :
    optCost cap cost job (∅ : Finset ι) = 0 := by
  apply le_antisymm
  · simpa using optCost_le hcost (isValidSchedule_empty cap job)
  · refine le_csInf ⟨0, [], isValidSchedule_empty cap job, rfl⟩ ?_
    rintro _ ⟨S, _, rfl⟩
    exact scheduleCost_nonneg hcost S

/-- `optCost` is monotone under taking job subsets. -/
theorem optCost_mono_subset {ι κ : Type*} {cap : κ → ℕ} {cost : κ → ℝ}
    (k₀ : κ) (hk₀ : 1 ≤ cap k₀) (hcost : ∀ k, 0 ≤ cost k) {job : ι → Job}
    {J₁ J₂ : Finset ι} (hsub : J₁ ⊆ J₂) :
    optCost cap cost job J₁ ≤ optCost cap cost job J₂ := by
  classical
  refine le_optCost k₀ hk₀ fun S hS ↦ ?_
  calc
    optCost cap cost job J₁ ≤
        scheduleCost cost (S.map fun X ↦ ⟨X.jobs ∩ J₁, X.machineType, X.time⟩) :=
      optCost_le hcost (hS.restrict hsub)
    _ = scheduleCost cost S := scheduleCost_restrict cost J₁ S

/-- If a finite family of job subsets `G i` have active windows contained in pairwise disjoint
closed intervals `[lo i, hi i]`, then `optCost` of their disjoint union equals the sum of the
individual `optCost`s. -/
theorem optCost_biUnion_disjoint_intervals {ι κ α : Type*} [DecidableEq ι]
    {cap : κ → ℕ} {cost : κ → ℝ} (k₀ : κ) (hk₀ : 1 ≤ cap k₀) (hcost : ∀ k, 0 ≤ cost k)
    {job : ι → Job} (s : Finset α) (G : α → Finset ι) (lo hi : α → ℕ)
    (hwin : ∀ a ∈ s, ∀ j ∈ G a, lo a ≤ (job j).release ∧ (job j).deadline ≤ hi a)
    (hdisjI : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → hi a < lo b ∨ hi b < lo a) :
    optCost cap cost job (s.biUnion G) = ∑ a ∈ s, optCost cap cost job (G a) := by
  classical
  have hdisjG : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (G a) (G b) := by
    intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro j hja hjb
    have h1 := hwin a ha j hja
    have h2 := hwin b hb j hjb
    have hle := (job j).release_le_deadline
    rcases hdisjI a ha b hb hab with hlt | hlt <;> omega
  apply le_antisymm
  · -- Upper bound: for any ε > 0 pick near-optimal schedules for each `G a` and concatenate.
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hs : s = ∅
    · subst hs
      simp [optCost_empty hcost]
      linarith
    · have hspos : (0 : ℝ) < s.card :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs))
      have hδ : 0 < ε / s.card := div_pos hε hspos
      have hex : ∀ a ∈ s, ∃ S : List (Batch ι κ),
          IsValidSchedule cap job (G a) S ∧
            scheduleCost cost S ≤ optCost cap cost job (G a) + ε / s.card := by
        intro a _
        obtain ⟨S₀, hS₀⟩ := exists_validSchedule k₀ hk₀ job (G a)
        have hne : { c : ℝ | ∃ S : List (Batch ι κ),
            IsValidSchedule cap job (G a) S ∧ scheduleCost cost S = c }.Nonempty :=
          ⟨scheduleCost cost S₀, S₀, hS₀, rfl⟩
        obtain ⟨c, ⟨S, hS, rfl⟩, hc⟩ :=
          exists_lt_of_csInf_lt hne (lt_add_of_pos_right (optCost cap cost job (G a)) hδ)
        exact ⟨S, hS, le_of_lt hc⟩
      classical
      choose f hf using hex
      -- Combine schedules over `s.toList`.
      have hcomb : ∀ l : List α, l.Nodup → (∀ a ∈ l, a ∈ s) →
          ∃ S : List (Batch ι κ),
            IsValidSchedule cap job (l.toFinset.biUnion G) S ∧
              scheduleCost cost S ≤
                ∑ a ∈ l.toFinset, (optCost cap cost job (G a) + ε / s.card) := by
        intro l
        induction l with
        | nil =>
          intro _ _
          exact ⟨[], by simpa using isValidSchedule_empty cap job, by simp⟩
        | cons a tl ih =>
          intro hnd hmem
          rw [List.nodup_cons] at hnd
          have ha : a ∈ s := hmem a List.mem_cons_self
          have htl : ∀ b ∈ tl, b ∈ s := fun b hb ↦ hmem b (List.mem_cons_of_mem a hb)
          obtain ⟨Stl, hStl_v, hStl_c⟩ := ih hnd.2 htl
          have hdisj_a : Disjoint (G a) (tl.toFinset.biUnion G) := by
            rw [Finset.disjoint_biUnion_right]
            intro b hb
            have hbtl : b ∈ tl := List.mem_toFinset.mp hb
            have hab : a ≠ b := fun h ↦ hnd.1 (h ▸ hbtl)
            exact hdisjG a ha b (htl b hbtl) hab
          refine ⟨f a ha ++ Stl, ?_, ?_⟩
          · rw [List.toFinset_cons, Finset.biUnion_insert]
            exact (hf a ha).1.append hStl_v hdisj_a
          · rw [scheduleCost_append, List.toFinset_cons,
              Finset.sum_insert (by simp [hnd.1])]
            exact add_le_add (hf a ha).2 hStl_c
      obtain ⟨S, hSv, hSc⟩ := hcomb s.toList (Finset.nodup_toList s)
        (fun a ha ↦ Finset.mem_toList.mp ha)
      rw [Finset.toList_toFinset] at hSv hSc
      calc
        optCost cap cost job (s.biUnion G) ≤ scheduleCost cost S := optCost_le hcost hSv
        _ ≤ ∑ a ∈ s, (optCost cap cost job (G a) + ε / s.card) := hSc
        _ = (∑ a ∈ s, optCost cap cost job (G a)) + ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel₀ _ (ne_of_gt hspos)]
  · -- Lower bound: any valid schedule for `s.biUnion G` has each non-empty batch lying in a
    -- unique `G a`, so filtering batches by `a` yields valid schedules for every `G a` whose
    -- costs sum to at most `scheduleCost cost S`.
    refine le_optCost k₀ hk₀ fun S hS ↦ ?_
    have huniq : ∀ X ∈ S, ∀ a ∈ s, ∀ b ∈ s,
        (∃ j ∈ X.jobs, j ∈ G a) → (∃ j ∈ X.jobs, j ∈ G b) → a = b := by
      intro X hX a ha b hb ⟨j₁, hj₁X, hj₁a⟩ ⟨j₂, hj₂X, hj₂b⟩
      by_contra hab
      have hw₁ := hS.in_window X hX j₁ hj₁X
      have hw₂ := hS.in_window X hX j₂ hj₂X
      have hi₁ := hwin a ha j₁ hj₁a
      have hi₂ := hwin b hb j₂ hj₂b
      rcases hdisjI a ha b hb hab with hlt | hlt <;> omega
    classical
    let Sa (a : α) : List (Batch ι κ) := S.filter (fun X ↦ decide (∃ j ∈ X.jobs, j ∈ G a))
    have hSa_valid : ∀ a ∈ s, IsValidSchedule cap job (G a) (Sa a) := by
      intro a ha
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro X hX
        rcases List.mem_filter.mp hX with ⟨hXS, hpred⟩
        rw [decide_eq_true_eq] at hpred
        intro j hj
        have hjU : j ∈ s.biUnion G := hS.subset X hXS hj
        rcases Finset.mem_biUnion.mp hjU with ⟨b, hb, hjb⟩
        have hab : a = b := huniq X hXS a ha b hb hpred ⟨j, hj, hjb⟩
        exact hab ▸ hjb
      · intro X hX
        exact hS.card_le X (List.mem_filter.mp hX).1
      · intro X hX j hj
        exact hS.in_window X (List.mem_filter.mp hX).1 j hj
      · exact hS.pairwise_disjoint.filter _
      · intro j hj
        obtain ⟨X, hXS, hjX⟩ := hS.covers j (Finset.mem_biUnion.mpr ⟨a, ha, hj⟩)
        exact ⟨X, List.mem_filter.mpr ⟨hXS, decide_eq_true ⟨j, hjX, hj⟩⟩, hjX⟩
    have hsum_le : ∑ a ∈ s, scheduleCost cost (Sa a) ≤ scheduleCost cost S := by
      -- Prove by induction on `S` using uniqueness of `a ∈ s` per batch `X`.
      have hgen : ∀ L : List (Batch ι κ),
          (∀ X ∈ L, ∀ a ∈ s, ∀ b ∈ s,
            (∃ j ∈ X.jobs, j ∈ G a) → (∃ j ∈ X.jobs, j ∈ G b) → a = b) →
          ∑ a ∈ s, scheduleCost cost (L.filter fun X ↦ decide (∃ j ∈ X.jobs, j ∈ G a)) ≤
            scheduleCost cost L := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons X tl ih =>
          intro hL
          have htl := ih (fun Y hY ↦ hL Y (List.mem_cons_of_mem X hY))
          have hX : ∑ a ∈ s, (if ∃ j ∈ X.jobs, j ∈ G a then cost X.machineType else 0) ≤
              cost X.machineType := by
            by_cases hex : ∃ a ∈ s, ∃ j ∈ X.jobs, j ∈ G a
            · obtain ⟨a₀, ha₀, hja₀⟩ := hex
              rw [Finset.sum_eq_single a₀]
              · simp [hja₀]
              · intro b hb hba
                have hno : ¬ ∃ j ∈ X.jobs, j ∈ G b := fun hjb ↦
                  hba (hL X List.mem_cons_self b hb a₀ ha₀ hjb hja₀)
                simp [hno]
              · intro habs; exact absurd ha₀ habs
            · push Not at hex
              have hzero : ∀ a ∈ s,
                  (if ∃ j ∈ X.jobs, j ∈ G a then cost X.machineType else 0) = 0 := by
                intro a ha
                simp only [ite_eq_right_iff]
                rintro ⟨j, hjX, hja⟩
                exact absurd hja (hex a ha j hjX)
              rw [Finset.sum_eq_zero hzero]
              exact hcost X.machineType
          have hstep : ∀ a ∈ s,
              scheduleCost cost ((X :: tl).filter fun Y ↦ decide (∃ j ∈ Y.jobs, j ∈ G a)) =
                (if ∃ j ∈ X.jobs, j ∈ G a then cost X.machineType else 0) +
                  scheduleCost cost (tl.filter fun Y ↦ decide (∃ j ∈ Y.jobs, j ∈ G a)) := by
            intro a _
            rw [List.filter_cons]
            by_cases h : ∃ j ∈ X.jobs, j ∈ G a <;> simp [h]
          calc
            ∑ a ∈ s, scheduleCost cost ((X :: tl).filter fun Y ↦ decide (∃ j ∈ Y.jobs, j ∈ G a))
                = ∑ a ∈ s, ((if ∃ j ∈ X.jobs, j ∈ G a then cost X.machineType else 0) +
                    scheduleCost cost (tl.filter fun Y ↦ decide (∃ j ∈ Y.jobs, j ∈ G a))) :=
                  Finset.sum_congr rfl hstep
            _ = (∑ a ∈ s, if ∃ j ∈ X.jobs, j ∈ G a then cost X.machineType else 0) +
                  ∑ a ∈ s, scheduleCost cost (tl.filter fun Y ↦ decide (∃ j ∈ Y.jobs, j ∈ G a)) :=
                  Finset.sum_add_distrib
            _ ≤ cost X.machineType + scheduleCost cost tl := add_le_add hX htl
            _ = scheduleCost cost (X :: tl) := rfl
      exact hgen S huniq
    calc
      ∑ a ∈ s, optCost cap cost job (G a)
          ≤ ∑ a ∈ s, scheduleCost cost (Sa a) :=
            Finset.sum_le_sum fun a ha ↦ optCost_le hcost (hSa_valid a ha)
      _ ≤ scheduleCost cost S := hsum_le

/-- Agreeable deadlines (Section 1.1 / Section 2): if job `j₁` arrives strictly before job `j₂`,
then `j₁`'s deadline is at most `j₂`'s deadline. -/
def Agreeable {ι : Type*} (job : ι → Job) (J : Finset ι) : Prop :=
  ∀ j₁ ∈ J, ∀ j₂ ∈ J, (job j₁).release < (job j₂).release →
    (job j₁).deadline ≤ (job j₂).deadline

/-- Characterization of `Agreeable`. -/
theorem agreeable_iff {ι : Type*} (job : ι → Job) (J : Finset ι) :
    Agreeable job J ↔
      ∀ j₁ ∈ J, ∀ j₂ ∈ J, (job j₁).release < (job j₂).release →
        (job j₁).deadline ≤ (job j₂).deadline := Iff.rfl

/-- Extracting the deadline inequality from `Agreeable`. -/
theorem Agreeable.deadline_le {ι : Type*} {job : ι → Job} {J : Finset ι}
    (h : Agreeable job J) {j₁ j₂ : ι} (h₁ : j₁ ∈ J) (h₂ : j₂ ∈ J)
    (hlt : (job j₁).release < (job j₂).release) :
    (job j₁).deadline ≤ (job j₂).deadline :=
  h j₁ h₁ j₂ h₂ hlt

/-- Maximum deadline among jobs in `J` (or `0` when `J = ∅`). -/
def maxDeadline {ι : Type*} (job : ι → Job) (J : Finset ι) : ℕ :=
  J.sup (fun j ↦ (job j).deadline)

@[simp]
theorem maxDeadline_empty {ι : Type*} (job : ι → Job) :
    maxDeadline job (∅ : Finset ι) = 0 := by
  simp [maxDeadline]

/-- Every job in `J` has deadline at most `maxDeadline job J`. -/
theorem deadline_le_maxDeadline {ι : Type*} {job : ι → Job} {J : Finset ι} {j : ι}
    (hj : j ∈ J) : (job j).deadline ≤ maxDeadline job J :=
  Finset.le_sup (f := fun j ↦ (job j).deadline) hj

/-- `maxDeadline job J ≤ B` iff every job in `J` has deadline at most `B`. -/
theorem maxDeadline_le_iff {ι : Type*} (job : ι → Job) (J : Finset ι) (B : ℕ) :
    maxDeadline job J ≤ B ↔ ∀ j ∈ J, (job j).deadline ≤ B :=
  Finset.sup_le_iff

/-- The set of `(id, deadline)` pairs for jobs in `J` arriving at time `τ`. -/
def arrivalsAt (job : ℕ → Job) (J : Finset ℕ) (τ : ℕ) : Finset (ℕ × ℕ) :=
  (J.filter fun j ↦ (job j).release = τ).image fun j ↦ (j, (job j).deadline)

/-- Membership characterization for `arrivalsAt`. -/
theorem mem_arrivalsAt_iff {job : ℕ → Job} {J : Finset ℕ} {τ : ℕ} {p : ℕ × ℕ} :
    p ∈ arrivalsAt job J τ ↔ p.1 ∈ J ∧ (job p.1).release = τ ∧ p.2 = (job p.1).deadline := by
  simp only [arrivalsAt, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨j, ⟨hjJ, hjr⟩, rfl⟩
    exact ⟨hjJ, hjr, rfl⟩
  · rintro ⟨hjJ, hjr, hjd⟩
    exact ⟨p.1, ⟨hjJ, hjr⟩, Prod.ext rfl hjd.symm⟩

/-- A deterministic online scheduling algorithm over machine types `κ`.
At each integral time step `τ = 0, 1, 2, ...`, the algorithm observes ONLY its internal state
and the newly arrived `(jobId, deadline)` pairs at time `τ` (never future arrivals or the time
horizon), updates its state, and outputs the list of batches executed at time `τ` (each having
execution time `X.time = τ`). -/
structure OnlineAlgorithm (κ : Type*) where
  /-- Internal controller state maintained across time steps. -/
  State : Type*
  /-- Initial state before time `0`. -/
  init : State
  /-- Causal step function consuming current state, time `τ`, and jobs arriving at `τ`. -/
  step : State → ℕ → Finset (ℕ × ℕ) → State × List (Batch ℕ κ)
  /-- Every batch emitted during time step `τ` is executed at time `τ` (no backdating or
  pre-dating batches across time slots). -/
  time_eq : ∀ st τ arrivals, ∀ X ∈ (step st τ arrivals).2, X.time = τ

namespace OnlineAlgorithm

/-- Execute an online algorithm across time steps `0, 1, ..., T` (inclusive), returning the
final state and accumulated list of batches. -/
def runUntilState {κ : Type*} (A : OnlineAlgorithm κ) (arrivals : ℕ → Finset (ℕ × ℕ)) :
    ℕ → A.State × List (Batch ℕ κ)
  | 0 => A.step A.init 0 (arrivals 0)
  | T + 1 =>
    let (st, acc) := runUntilState A arrivals T
    let (st', bs) := A.step st (T + 1) (arrivals (T + 1))
    (st', acc ++ bs)

@[simp]
theorem runUntilState_zero {κ : Type*} (A : OnlineAlgorithm κ) (arrivals : ℕ → Finset (ℕ × ℕ)) :
    A.runUntilState arrivals 0 = A.step A.init 0 (arrivals 0) := by rfl

@[simp]
theorem runUntilState_succ {κ : Type*} (A : OnlineAlgorithm κ) (arrivals : ℕ → Finset (ℕ × ℕ))
    (T : ℕ) :
    A.runUntilState arrivals (T + 1) =
      let r := A.runUntilState arrivals T
      let r' := A.step r.1 (T + 1) (arrivals (T + 1))
      (r'.1, r.2 ++ r'.2) := by rfl

/-- Batches produced by running online algorithm `A` across time steps `0, 1, ..., T`. -/
def runUntil {κ : Type*} (A : OnlineAlgorithm κ) (arrivals : ℕ → Finset (ℕ × ℕ)) (T : ℕ) :
    List (Batch ℕ κ) :=
  (A.runUntilState arrivals T).2

/-- `runUntil` equals the second component of `runUntilState`. -/
theorem runUntil_eq_snd {κ : Type*} (A : OnlineAlgorithm κ) (arrivals : ℕ → Finset (ℕ × ℕ))
    (T : ℕ) : A.runUntil arrivals T = (A.runUntilState arrivals T).2 := by rfl

/-- Prefix causality: if two arrival streams agree at all times `t ≤ T`, any deterministic
online algorithm produces identical states and batches through time `T`. -/
theorem runUntilState_eq_of_arrivals_eq {κ : Type*} (A : OnlineAlgorithm κ)
    {arr₁ arr₂ : ℕ → Finset (ℕ × ℕ)} {T : ℕ}
    (h : ∀ t ≤ T, arr₁ t = arr₂ t) :
    A.runUntilState arr₁ T = A.runUntilState arr₂ T := by
  induction T with
  | zero =>
    simp only [runUntilState, h 0 le_rfl]
  | succ T ih =>
    simp only [runUntilState]
    rw [ih (fun t ht ↦ h t (Nat.le_succ_of_le ht)), h (T + 1) le_rfl]

/-- Prefix causality on output batches. -/
theorem runUntil_eq_of_arrivals_eq {κ : Type*} (A : OnlineAlgorithm κ)
    {arr₁ arr₂ : ℕ → Finset (ℕ × ℕ)} {T : ℕ}
    (h : ∀ t ≤ T, arr₁ t = arr₂ t) :
    A.runUntil arr₁ T = A.runUntil arr₂ T :=
  congrArg Prod.snd (A.runUntilState_eq_of_arrivals_eq h)

/-- Prefix monotonicity: `runUntil` at time `T₁ ≤ T₂` is a prefix of `runUntil` at time `T₂`. -/
theorem runUntil_prefix {κ : Type*} (A : OnlineAlgorithm κ) (arrivals : ℕ → Finset (ℕ × ℕ))
    {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) :
    A.runUntil arrivals T₁ <+: A.runUntil arrivals T₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step m _ ih =>
    refine ih.trans ?_
    simp only [runUntil, runUntilState]
    exact List.prefix_append _ _

/-- Run an online algorithm on a finite job instance `(job, J)` up to `maxDeadline job J`. -/
def run {κ : Type*} (A : OnlineAlgorithm κ) (job : ℕ → Job) (J : Finset ℕ) :
    List (Batch ℕ κ) :=
  A.runUntil (arrivalsAt job J) (maxDeadline job J)

/-- `run` equals `runUntil` at `maxDeadline job J`. -/
theorem run_eq_runUntil {κ : Type*} (A : OnlineAlgorithm κ) (job : ℕ → Job) (J : Finset ℕ) :
    A.run job J = A.runUntil (arrivalsAt job J) (maxDeadline job J) := by rfl

/-- `run` equals the second component of `runUntilState` at `maxDeadline job J`. -/
theorem run_eq_runUntilState_snd {κ : Type*} (A : OnlineAlgorithm κ) (job : ℕ → Job)
    (J : Finset ℕ) :
    A.run job J = (A.runUntilState (arrivalsAt job J) (maxDeadline job J)).2 := by rfl

/-- Every batch produced during `runUntil A arrivals T` has execution time at most `T`. -/
theorem runUntil_time_le {κ : Type*} (A : OnlineAlgorithm κ) (arrivals : ℕ → Finset (ℕ × ℕ)) :
    ∀ T : ℕ, ∀ X ∈ A.runUntil arrivals T, X.time ≤ T
  | 0, X, hX => le_of_eq (A.time_eq A.init 0 (arrivals 0) X hX)
  | T + 1, X, hX => by
    rw [runUntil_eq_snd, runUntilState_succ] at hX
    rcases List.mem_append.mp hX with hprev | hnow
    · exact Nat.le_succ_of_le (A.runUntil_time_le arrivals T X hprev)
    · exact le_of_eq (A.time_eq _ (T + 1) (arrivals (T + 1)) X hnow)

/-- Every batch added to `runUntil` strictly after time `T₁` (up to `T₂ ≥ T₁`) has execution time
strictly greater than `T₁`. -/
theorem runUntil_split_after {κ : Type*} (A : OnlineAlgorithm κ) (arrivals : ℕ → Finset (ℕ × ℕ))
    {T₁ T₂ : ℕ} (hle : T₁ ≤ T₂) :
    ∃ tail : List (Batch ℕ κ),
      A.runUntil arrivals T₂ = A.runUntil arrivals T₁ ++ tail ∧
      ∀ X ∈ tail, T₁ < X.time ∧ X.time ≤ T₂ := by
  induction hle with
  | refl => exact ⟨[], (List.append_nil _).symm, fun _ h ↦ absurd h (by simp)⟩
  | @step m hm ih =>
    obtain ⟨tail, heq, htime⟩ := ih
    refine ⟨tail ++ (A.step (A.runUntilState arrivals m).1 (m + 1) (arrivals (m + 1))).2, ?_, ?_⟩
    · rw [runUntil_eq_snd, runUntilState_succ]
      dsimp only
      rw [← runUntil_eq_snd, heq, List.append_assoc]
    · intro X hX
      rcases List.mem_append.mp hX with ht | hnow
      · obtain ⟨h1, h2⟩ := htime X ht
        exact ⟨h1, Nat.le_succ_of_le h2⟩
      · have heqt := A.time_eq _ (m + 1) (arrivals (m + 1)) X hnow
        have hle' : T₁ ≤ m := hm
        exact ⟨by omega, le_of_eq heqt⟩

/-- An online algorithm `A` is valid for capacities `cap` if on every finite job instance it
produces a valid schedule. -/
def IsValid {κ : Type*} (A : OnlineAlgorithm κ) (cap : κ → ℕ) : Prop :=
  ∀ (job : ℕ → Job) (J : Finset ℕ), IsValidSchedule cap job J (A.run job J)

/-- Characterization of `IsValid`. -/
theorem isValid_iff {κ : Type*} (A : OnlineAlgorithm κ) (cap : κ → ℕ) :
    A.IsValid cap ↔ ∀ (job : ℕ → Job) (J : Finset ℕ), IsValidSchedule cap job J (A.run job J) :=
  Iff.rfl

/-- An online algorithm `A` is valid on agreeable instances for capacities `cap`. -/
def IsValidOnAgreeable {κ : Type*} (A : OnlineAlgorithm κ) (cap : κ → ℕ) : Prop :=
  ∀ (job : ℕ → Job) (J : Finset ℕ), Agreeable job J → IsValidSchedule cap job J (A.run job J)

/-- Characterization of `IsValidOnAgreeable`. -/
theorem isValidOnAgreeable_iff {κ : Type*} (A : OnlineAlgorithm κ) (cap : κ → ℕ) :
    A.IsValidOnAgreeable cap ↔
      ∀ (job : ℕ → Job) (J : Finset ℕ), Agreeable job J → IsValidSchedule cap job J (A.run job J) :=
  Iff.rfl

/-- `A` is `c`-competitive for machine specification `(cap, cost)` on instances satisfying `P`. -/
def IsCompetitiveOn {κ : Type*} (A : OnlineAlgorithm κ) (cap : κ → ℕ) (cost : κ → ℝ)
    (P : (ℕ → Job) → Finset ℕ → Prop) (c : ℝ) : Prop :=
  ∀ (job : ℕ → Job) (J : Finset ℕ), P job J →
    IsValidSchedule cap job J (A.run job J) ∧
      scheduleCost cost (A.run job J) ≤ c * optCost cap cost job J

/-- Characterization of `IsCompetitiveOn`. -/
theorem isCompetitiveOn_iff {κ : Type*} (A : OnlineAlgorithm κ) (cap : κ → ℕ) (cost : κ → ℝ)
    (P : (ℕ → Job) → Finset ℕ → Prop) (c : ℝ) :
    A.IsCompetitiveOn cap cost P c ↔
      ∀ (job : ℕ → Job) (J : Finset ℕ), P job J →
        IsValidSchedule cap job J (A.run job J) ∧
          scheduleCost cost (A.run job J) ≤ c * optCost cap cost job J := Iff.rfl

end OnlineAlgorithm

end Papers.arxiv_2402_11109
