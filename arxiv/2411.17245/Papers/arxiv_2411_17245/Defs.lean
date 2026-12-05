module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Ashkan Safari, Tjark
   Vredeveld, "Smoothed Analysis of the k-Swap Neighborhood for Makespan Scheduling",
   arXiv:2411.17245, https://arxiv.org/abs/2411.17245. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_17245/README.md.
-/

public import CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Makespan Scheduling and the `k`-Swap Neighborhood

Core definitions and foundational structural lemmas for the formalization of Lars Rohwedder,
Ashkan Safari, and Tjark Vredeveld, *"Smoothed Analysis of the k-Swap Neighborhood for Makespan
Scheduling"* (`arXiv:2411.17245`, Sections 2–3).

We model identical-machine makespan scheduling (`P || C_max`) directly on the upstream carriers
`Cslib.Algorithms.Lean.Scheduling.load` and `Cslib.Algorithms.Lean.Scheduling.makespan` for
assignments `σ : Fin n → Fin m` and job processing times `p : Fin n → ℝ`.

## Main definitions

* `jobSet`, `subsetLoad`: the set `M_i` of jobs assigned to machine `i` and total load `p(S)`.
* `IsCritical`, `IsNonCritical`, `numCritical`: critical/non-critical machines and critical count.
* `sortedLoad`, `IsLMinMachine`: the `ℓ`-th minimum machine load `L_{ℓmin}` (0-indexed).
* `swapSchedule`, `IsKSwap`, `IsImprovingKSwap`, `IsImprovingKSwapStep`, `IsKSwapOptimal`:
  the `k`-swap local search neighborhood and improving transitions.
* `validJobPairs`, `deltaMin`: the minimum absolute load difference `δ_min` over disjoint job pairs
  with `1 ≤ |A| + |B| ≤ k`.
* `gammaL`, `gammaS`, `IsType1ImprovingKSwap`, `IsType2ImprovingKSwap`: the load-threshold
  machine partition `γ_l`, `γ_s` and the type-1 / type-2 classification of improving `k`-swaps.
* `potential`: the pairwise load-difference potential `Φ = ∑ i, ∑ i', |L_i - L_{i'}|`.
* `IsImprovingKSwapSeq`, `maxKSwapSteps`: sequences of improving `k`-swaps and the worst-case
  maximum number of improving steps from any initial schedule.

## Main results

* `load_swapSchedule_fst`, `load_swapSchedule_snd`, `load_swapSchedule_other`: exact load updates
  after a `k`-swap.
* `makespan_swapSchedule_le`, `lex_decrease_of_isImprovingKSwap`: every improving `k`-swap
  strictly decreases `(makespan, numCritical)` lexicographically;
  `lex_decrease_iff_isImprovingKSwap` connects this to the optimality definition of Section 2.
* `length_lt_pow`, `maxKSwapSteps_lt_pow`: every improving `k`-swap sequence visits distinct
  schedules and therefore has length strictly less than `m ^ n`.
* `card_validJobPairs_le`: at most `(2 * n) ^ k` disjoint job pairs satisfy `1 ≤ |A| + |B| ≤ k`.
* `sortedLoad_le_iff`, `sortedLoad_le_threshold_iff`: exact order-statistic characterization of
  `sortedLoad` and `gammaS` (valid even with tied machine loads).
-/

public section

namespace Papers.arxiv_2411_17245

open Finset
open Cslib.Algorithms.Lean.Scheduling

variable {n m : ℕ}

section ScheduleBasics

/-- The set `M_i` of jobs assigned to machine `i` under schedule `σ`. -/
def jobSet (σ : Fin n → Fin m) (i : Fin m) : Finset (Fin n) :=
  univ.filter fun j ↦ σ j = i

/-- The total processing time `p(S) = ∑ j ∈ S, p j` of a subset of jobs `S`. -/
def subsetLoad (p : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ j ∈ S, p j

/-- Membership in `jobSet σ i` characterizes jobs assigned to machine `i`. -/
@[simp]
theorem mem_jobSet {σ : Fin n → Fin m} {i : Fin m} {j : Fin n} :
    j ∈ jobSet σ i ↔ σ j = i := by
  simp [jobSet]

/-- Distinct machines have disjoint job sets. -/
theorem disjoint_jobSet {σ : Fin n → Fin m} {i i' : Fin m} (h : i ≠ i') :
    Disjoint (jobSet σ i) (jobSet σ i') := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  exact h ((mem_jobSet.mp hj).symm.trans (mem_jobSet.mp hj'))

/-- The subset load of a machine's job set equals its upstream `load`. -/
theorem subsetLoad_jobSet (p : Fin n → ℝ) (σ : Fin n → Fin m) (i : Fin m) :
    subsetLoad p (jobSet σ i) = load p σ i := by
  rw [subsetLoad, jobSet, load_def]

/-- Sum formula for `subsetLoad`. -/
theorem subsetLoad_eq_sum (p : Fin n → ℝ) (S : Finset (Fin n)) :
    subsetLoad p S = ∑ j ∈ S, p j := by
  rfl

/-- The subset load of the empty set is zero. -/
@[simp]
theorem subsetLoad_empty (p : Fin n → ℝ) : subsetLoad p ∅ = 0 := by
  simp [subsetLoad]

/-- The subset load of a singleton `{j}` is `p j`. -/
@[simp]
theorem subsetLoad_singleton (p : Fin n → ℝ) (j : Fin n) : subsetLoad p {j} = p j := by
  simp [subsetLoad]

/-- Subset loads are nonnegative when all processing times are nonnegative. -/
theorem subsetLoad_nonneg {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (S : Finset (Fin n)) :
    0 ≤ subsetLoad p S :=
  Finset.sum_nonneg fun j _ ↦ hp j

/-- Machine loads are nonnegative when all processing times are nonnegative. -/
theorem load_nonneg {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (σ : Fin n → Fin m) (i : Fin m) :
    0 ≤ load p σ i := by
  rw [← subsetLoad_jobSet]
  exact subsetLoad_nonneg hp _

/-- Machine `i` is critical if its load achieves the makespan `L_max`. -/
def IsCritical [NeZero m] (p : Fin n → ℝ) (σ : Fin n → Fin m) (i : Fin m) : Prop :=
  load p σ i = makespan p σ

/-- Characterization of `IsCritical`. -/
theorem isCritical_iff [NeZero m] {p : Fin n → ℝ} {σ : Fin n → Fin m} {i : Fin m} :
    IsCritical p σ i ↔ load p σ i = makespan p σ :=
  Iff.rfl

/-- A critical machine has load equal to the makespan. -/
theorem IsCritical.load_eq [NeZero m] {p : Fin n → ℝ} {σ : Fin n → Fin m} {i : Fin m}
    (h : IsCritical p σ i) : load p σ i = makespan p σ :=
  h

/-- Machine `i` is non-critical if its load is strictly less than the makespan `L_max`. -/
def IsNonCritical [NeZero m] (p : Fin n → ℝ) (σ : Fin n → Fin m) (i : Fin m) : Prop :=
  load p σ i < makespan p σ

/-- Characterization of `IsNonCritical`. -/
theorem isNonCritical_iff [NeZero m] {p : Fin n → ℝ} {σ : Fin n → Fin m} {i : Fin m} :
    IsNonCritical p σ i ↔ load p σ i < makespan p σ :=
  Iff.rfl

/-- The number of critical machines in schedule `σ`. -/
noncomputable def numCritical [NeZero m] (p : Fin n → ℝ) (σ : Fin n → Fin m) : ℕ := by
  classical
  exact (univ.filter fun i : Fin m ↦ IsCritical p σ i).card

/-- Every schedule on a positive number of machines has at least one critical machine. -/
theorem exists_isCritical [NeZero m] (p : Fin n → ℝ) (σ : Fin n → Fin m) :
    ∃ i : Fin m, IsCritical p σ i := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin m)) (load p σ)
  exact ⟨i, hi.symm.trans (makespan_def p σ).symm⟩

/-- A machine is non-critical if and only if it is not critical. -/
theorem isNonCritical_iff_not_isCritical [NeZero m] (p : Fin n → ℝ) (σ : Fin n → Fin m)
    (i : Fin m) : IsNonCritical p σ i ↔ ¬ IsCritical p σ i := by
  constructor
  · intro h hc
    exact ne_of_lt h hc
  · intro h
    exact lt_of_le_of_ne (load_le_makespan p σ i) h

/-- The `ℓ`-th smallest machine load `L_{ℓmin}` (0-indexed, so `ℓ = 0` is the minimum load and
`ℓ = m - 1` is the maximum load). -/
noncomputable def sortedLoad (p : Fin n → ℝ) (σ : Fin n → Fin m) (ℓ : Fin m) : ℝ :=
  load p σ (Tuple.sort (load p σ) ℓ)

/-- Machine `i` is an `ℓ`min-load machine if its load equals the `ℓ`-th smallest machine load. -/
def IsLMinMachine (p : Fin n → ℝ) (σ : Fin n → Fin m) (ℓ i : Fin m) : Prop :=
  load p σ i = sortedLoad p σ ℓ

/-- Characterization of `IsLMinMachine`. -/
theorem isLMinMachine_iff {p : Fin n → ℝ} {σ : Fin n → Fin m} {ℓ i : Fin m} :
    IsLMinMachine p σ ℓ i ↔ load p σ i = sortedLoad p σ ℓ :=
  Iff.rfl

/-- An `ℓ`min-load machine has load equal to `sortedLoad p σ ℓ`. -/
theorem IsLMinMachine.load_eq {p : Fin n → ℝ} {σ : Fin n → Fin m} {ℓ i : Fin m}
    (h : IsLMinMachine p σ ℓ i) : load p σ i = sortedLoad p σ ℓ :=
  h

/-- The sorted load vector is monotone non-decreasing in rank `ℓ`. -/
theorem monotone_sortedLoad (p : Fin n → ℝ) (σ : Fin n → Fin m) :
    Monotone (sortedLoad p σ) :=
  Tuple.monotone_sort (load p σ)

/-- Every machine `i` realizes `sortedLoad p σ ℓ` for some rank `ℓ`. -/
theorem exists_isLMinMachine (p : Fin n → ℝ) (σ : Fin n → Fin m) (i : Fin m) :
    ∃ ℓ : Fin m, IsLMinMachine p σ ℓ i := by
  refine ⟨(Tuple.sort (load p σ)).symm i, ?_⟩
  simp [IsLMinMachine, sortedLoad]

/-- Order-statistic characterization: `L_{ℓmin} ≤ a` if and only if strictly more than `ℓ`
machines have load at most `a`. -/
theorem sortedLoad_le_iff (p : Fin n → ℝ) (σ : Fin n → Fin m) (ℓ : Fin m) (a : ℝ) :
    sortedLoad p σ ℓ ≤ a ↔
      by
        classical
        exact ℓ.val < (univ.filter fun i : Fin m ↦ load p σ i ≤ a).card := by
  classical
  have hmono : Monotone (sortedLoad p σ) := monotone_sortedLoad p σ
  have hiff := Tuple.lt_card_le_iff_apply_le_of_monotone (j := ℓ) (a := a) hmono
  have hcard :
      (univ.filter fun j : Fin m ↦ sortedLoad p σ j ≤ a).card =
        (univ.filter fun i : Fin m ↦ load p σ i ≤ a).card := by
    refine Finset.card_bij (fun j _ ↦ Tuple.sort (load p σ) j) ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h
      exact (Tuple.sort (load p σ)).injective h
    · intro i hi
      refine ⟨(Tuple.sort (load p σ)).symm i, ?_, by simp⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa [sortedLoad] using (mem_filter.mp hi).2
  simpa [hcard] using hiff.symm

end ScheduleBasics

section KSwap

/-- The schedule obtained from `σ` by exchanging job set `A` (moving to machine `i'`) and job set
`B` (moving to machine `i`). -/
def swapSchedule (σ : Fin n → Fin m) (i i' : Fin m) (A B : Finset (Fin n)) (j : Fin n) : Fin m :=
  if j ∈ A then i' else if j ∈ B then i else σ j

/-- A valid `k`-swap moves a nonempty subset `A ⊆ M_i` and a subset `B ⊆ M_{i'}` between two
distinct machines `i ≠ i'` with `|A| + |B| ≤ k`. -/
structure IsKSwap (k : ℕ) (σ : Fin n → Fin m) (i i' : Fin m) (A B : Finset (Fin n)) : Prop where
  /-- The two participating machines are distinct. -/
  ne : i ≠ i'
  /-- The job subset `A` comes from machine `i`. -/
  subset_fst : A ⊆ jobSet σ i
  /-- The job subset `B` comes from machine `i'`. -/
  subset_snd : B ⊆ jobSet σ i'
  /-- The job subset `A` is nonempty (`|A| ≥ 1`). -/
  one_le_card_fst : 1 ≤ A.card
  /-- At most `k` jobs participate in total (`|A| + |B| ≤ k`). -/
  card_add_le : A.card + B.card ≤ k

/-- An improving `k`-swap swaps `A ⊆ M_i` on a critical machine `i` with `B ⊆ M_{i'}` on a
machine `i'` such that `0 < p(A) - p(B) < L_i - L_{i'}` (Section 2, `main.tex:1098-1099`). -/
structure IsImprovingKSwap [NeZero m] (k : ℕ) (p : Fin n → ℝ) (σ : Fin n → Fin m)
    (i i' : Fin m) (A B : Finset (Fin n)) : Prop where
  /-- The underlying move is a valid `k`-swap. -/
  isKSwap : IsKSwap k σ i i' A B
  /-- Machine `i` is critical (`L_i = L_max`). -/
  isCritical : IsCritical p σ i
  /-- The net load transferred from `i` to `i'` is positive (`0 < p(A) - p(B)`). -/
  sub_pos : 0 < subsetLoad p A - subsetLoad p B
  /-- The net load transferred is strictly less than the load gap (`p(A) - p(B) < L_i - L_{i'}`). -/
  sub_lt_load_sub : subsetLoad p A - subsetLoad p B < load p σ i - load p σ i'

/-- Single-step transition relation: `σ'` is obtained from `σ` by an improving `k`-swap. -/
def IsImprovingKSwapStep [NeZero m] (k : ℕ) (p : Fin n → ℝ) (σ σ' : Fin n → Fin m) : Prop :=
  ∃ i i' A B, IsImprovingKSwap k p σ i i' A B ∧ σ' = swapSchedule σ i i' A B

/-- Characterization of `IsImprovingKSwapStep`. -/
theorem isImprovingKSwapStep_iff [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ σ' : Fin n → Fin m} :
    IsImprovingKSwapStep k p σ σ' ↔
      ∃ i i' A B, IsImprovingKSwap k p σ i i' A B ∧ σ' = swapSchedule σ i i' A B :=
  Iff.rfl

/-- Schedule `σ` is `k`-swap optimal if no improving `k`-swap exists. -/
def IsKSwapOptimal [NeZero m] (k : ℕ) (p : Fin n → ℝ) (σ : Fin n → Fin m) : Prop :=
  ¬ ∃ i i' A B, IsImprovingKSwap k p σ i i' A B

/-- The two job sets in a valid `k`-swap are disjoint. -/
theorem IsKSwap.disjoint {k : ℕ} {σ : Fin n → Fin m} {i i' : Fin m} {A B : Finset (Fin n)}
    (h : IsKSwap k σ i i' A B) : Disjoint A B :=
  (disjoint_jobSet h.ne).mono h.subset_fst h.subset_snd

/-- Job set of the first machine after a valid `k`-swap. -/
theorem jobSet_swapSchedule_fst {k : ℕ} {σ : Fin n → Fin m} {i i' : Fin m} {A B : Finset (Fin n)}
    (h : IsKSwap k σ i i' A B) :
    jobSet (swapSchedule σ i i' A B) i = (jobSet σ i \ A) ∪ B := by
  ext j
  simp only [mem_jobSet, swapSchedule, mem_union, mem_sdiff]
  by_cases hjA : j ∈ A
  · have hjB : j ∉ B := Finset.disjoint_left.mp h.disjoint hjA
    simp [hjA, hjB, h.ne.symm]
  · by_cases hjB : j ∈ B
    · simp [hjA, hjB]
    · simp [hjA, hjB]

/-- Job set of the second machine after a valid `k`-swap. -/
theorem jobSet_swapSchedule_snd {k : ℕ} {σ : Fin n → Fin m} {i i' : Fin m} {A B : Finset (Fin n)}
    (h : IsKSwap k σ i i' A B) :
    jobSet (swapSchedule σ i i' A B) i' = (jobSet σ i' \ B) ∪ A := by
  ext j
  simp only [mem_jobSet, swapSchedule, mem_union, mem_sdiff]
  by_cases hjA : j ∈ A
  · simp [hjA]
  · by_cases hjB : j ∈ B
    · simp [hjA, hjB, h.ne]
    · simp [hjA, hjB]

/-- Job sets of non-participating machines are unchanged by a valid `k`-swap. -/
theorem jobSet_swapSchedule_other {k : ℕ} {σ : Fin n → Fin m} {i i' r : Fin m}
    {A B : Finset (Fin n)} (h : IsKSwap k σ i i' A B) (hri : r ≠ i) (hri' : r ≠ i') :
    jobSet (swapSchedule σ i i' A B) r = jobSet σ r := by
  ext j
  simp only [mem_jobSet, swapSchedule]
  by_cases hjA : j ∈ A
  · have hσj : σ j = i := mem_jobSet.mp (h.subset_fst hjA)
    simp [hjA, hri'.symm, hσj, hri.symm]
  · by_cases hjB : j ∈ B
    · have hσj : σ j = i' := mem_jobSet.mp (h.subset_snd hjB)
      simp [hjA, hjB, hri.symm, hσj, hri'.symm]
    · simp [hjA, hjB]

/-- Load of machine `i` after swapping `A ⊆ M_i` with `B ⊆ M_{i'}`. -/
theorem load_swapSchedule_fst {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m} {i i' : Fin m}
    {A B : Finset (Fin n)} (h : IsKSwap k σ i i' A B) :
    load p (swapSchedule σ i i' A B) i = load p σ i - (subsetLoad p A - subsetLoad p B) := by
  rw [← subsetLoad_jobSet, jobSet_swapSchedule_fst h]
  have hdisj : Disjoint (jobSet σ i \ A) B := by
    refine Finset.disjoint_left.mpr fun j hj hjB ↦ ?_
    exact Finset.disjoint_left.mp (disjoint_jobSet h.ne) (mem_sdiff.mp hj).1 (h.subset_snd hjB)
  have hsub := Finset.sum_sdiff h.subset_fst (f := p)
  rw [subsetLoad, Finset.sum_union hdisj, ← subsetLoad, ← subsetLoad, ← subsetLoad_jobSet]
  have : subsetLoad p (jobSet σ i \ A) + subsetLoad p A = subsetLoad p (jobSet σ i) := by
    simpa [subsetLoad] using hsub
  linarith

/-- Load of machine `i'` after swapping `A ⊆ M_i` with `B ⊆ M_{i'}`. -/
theorem load_swapSchedule_snd {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m} {i i' : Fin m}
    {A B : Finset (Fin n)} (h : IsKSwap k σ i i' A B) :
    load p (swapSchedule σ i i' A B) i' = load p σ i' + (subsetLoad p A - subsetLoad p B) := by
  rw [← subsetLoad_jobSet, jobSet_swapSchedule_snd h]
  have hdisj : Disjoint (jobSet σ i' \ B) A := by
    refine Finset.disjoint_left.mpr fun j hj hjA ↦ ?_
    exact Finset.disjoint_left.mp (disjoint_jobSet h.ne.symm) (mem_sdiff.mp hj).1 (h.subset_fst hjA)
  have hsub := Finset.sum_sdiff h.subset_snd (f := p)
  rw [subsetLoad, Finset.sum_union hdisj, ← subsetLoad, ← subsetLoad, ← subsetLoad_jobSet]
  have : subsetLoad p (jobSet σ i' \ B) + subsetLoad p B = subsetLoad p (jobSet σ i') := by
    simpa [subsetLoad] using hsub
  linarith

/-- Loads of non-participating machines are unchanged by a valid `k`-swap. -/
theorem load_swapSchedule_other {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m} {i i' r : Fin m}
    {A B : Finset (Fin n)} (h : IsKSwap k σ i i' A B) (hri : r ≠ i) (hri' : r ≠ i') :
    load p (swapSchedule σ i i' A B) r = load p σ r := by
  rw [← subsetLoad_jobSet, ← subsetLoad_jobSet, jobSet_swapSchedule_other h hri hri']

/-- The receiving machine `i'` in an improving `k`-swap is non-critical. -/
theorem IsImprovingKSwap.isNonCritical [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsImprovingKSwap k p σ i i' A B) :
    IsNonCritical p σ i' := by
  rw [IsNonCritical]
  linarith [h.isCritical.load_eq, h.sub_pos, h.sub_lt_load_sub]

/-- After an improving `k`-swap, machine `i` has load strictly below the old makespan. -/
theorem IsImprovingKSwap.load_fst_lt [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsImprovingKSwap k p σ i i' A B) :
    load p (swapSchedule σ i i' A B) i < makespan p σ := by
  rw [load_swapSchedule_fst h.isKSwap]
  linarith [h.isCritical.load_eq, h.sub_pos]

/-- After an improving `k`-swap, machine `i` has load strictly above the old load of `i'`. -/
theorem IsImprovingKSwap.load_fst_gt [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsImprovingKSwap k p σ i i' A B) :
    load p σ i' < load p (swapSchedule σ i i' A B) i := by
  rw [load_swapSchedule_fst h.isKSwap]
  linarith [h.sub_lt_load_sub]

/-- After an improving `k`-swap, machine `i'` has load strictly below the old makespan. -/
theorem IsImprovingKSwap.load_snd_lt [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsImprovingKSwap k p σ i i' A B) :
    load p (swapSchedule σ i i' A B) i' < makespan p σ := by
  rw [load_swapSchedule_snd h.isKSwap]
  linarith [h.isCritical.load_eq, h.sub_lt_load_sub]

/-- After an improving `k`-swap, machine `i'` has load strictly above its old load. -/
theorem IsImprovingKSwap.load_snd_gt [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsImprovingKSwap k p σ i i' A B) :
    load p σ i' < load p (swapSchedule σ i i' A B) i' := by
  rw [load_swapSchedule_snd h.isKSwap]
  linarith [h.sub_pos]

/-- An improving `k`-swap never increases the makespan. -/
theorem makespan_swapSchedule_le [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsImprovingKSwap k p σ i i' A B) :
    makespan p (swapSchedule σ i i' A B) ≤ makespan p σ := by
  rw [makespan_le_iff]
  intro r
  by_cases hri : r = i
  · subst hri
    exact le_of_lt h.load_fst_lt
  · by_cases hri' : r = i'
    · subst hri'
      exact le_of_lt h.load_snd_lt
    · rw [load_swapSchedule_other h.isKSwap hri hri']
      exact load_le_makespan p σ r

/-- Every improving `k`-swap strictly decreases the makespan, or keeps the makespan unchanged while
strictly decreasing the number of critical machines. -/
theorem lex_decrease_of_isImprovingKSwap [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsImprovingKSwap k p σ i i' A B) :
    makespan p (swapSchedule σ i i' A B) < makespan p σ ∨
      (makespan p (swapSchedule σ i i' A B) = makespan p σ ∧
        numCritical p (swapSchedule σ i i' A B) < numCritical p σ) := by
  classical
  have hle := makespan_swapSchedule_le h
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    have hss : (univ.filter fun r : Fin m ↦ IsCritical p (swapSchedule σ i i' A B) r) ⊂
        (univ.filter fun r : Fin m ↦ IsCritical p σ r) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro r hr
        have hcr : load p (swapSchedule σ i i' A B) r = makespan p σ := by
          have hr' : IsCritical p (swapSchedule σ i i' A B) r := (mem_filter.mp hr).2
          rw [IsCritical, heq] at hr'
          exact hr'
        have hri : r ≠ i := fun hEq ↦ by subst hEq; exact ne_of_lt h.load_fst_lt hcr
        have hri' : r ≠ i' := fun hEq ↦ by subst hEq; exact ne_of_lt h.load_snd_lt hcr
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [IsCritical, ← load_swapSchedule_other h.isKSwap hri hri']
        exact hcr
      · intro hEq
        have hi_mem : i ∈ univ.filter fun r : Fin m ↦ IsCritical p σ r :=
          mem_filter.mpr ⟨mem_univ _, h.isCritical⟩
        rw [← hEq] at hi_mem
        have hi_cr : load p (swapSchedule σ i i' A B) i = makespan p σ := by
          have hi' : IsCritical p (swapSchedule σ i i' A B) i := (mem_filter.mp hi_mem).2
          rw [IsCritical, heq] at hi'
          exact hi'
        exact ne_of_lt h.load_fst_lt hi_cr
    simpa [numCritical] using Finset.card_lt_card hss

/-- Converse characterization: for nonnegative processing times, a valid `k`-swap between `i` and
`i'` strictly decreases `(makespan, numCritical)` lexicographically if and only if either
`(i, i', A, B)` or `(i', i, B, A)` is an improving `k`-swap. -/
theorem lex_decrease_iff_isImprovingKSwap [NeZero m] {k : ℕ} {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) {σ : Fin n → Fin m} {i i' : Fin m} {A B : Finset (Fin n)}
    (h : IsKSwap k σ i i' A B) :
    (makespan p (swapSchedule σ i i' A B) < makespan p σ ∨
      (makespan p (swapSchedule σ i i' A B) = makespan p σ ∧
        numCritical p (swapSchedule σ i i' A B) < numCritical p σ)) ↔
      IsImprovingKSwap k p σ i i' A B ∨ IsImprovingKSwap k p σ i' i B A := by
  classical
  constructor
  · intro hlex
    have hms_le : makespan p (swapSchedule σ i i' A B) ≤ makespan p σ := by
      rcases hlex with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    have hi_le : load p (swapSchedule σ i i' A B) i ≤ makespan p σ :=
      (load_le_makespan p _ i).trans hms_le
    have hi'_le : load p (swapSchedule σ i i' A B) i' ≤ makespan p σ :=
      (load_le_makespan p _ i').trans hms_le
    rw [load_swapSchedule_fst h] at hi_le
    rw [load_swapSchedule_snd h] at hi'_le
    have hcrit_drop :
        ∃ r : Fin m, IsCritical p σ r ∧ load p (swapSchedule σ i i' A B) r < makespan p σ := by
      rcases hlex with hlt | ⟨heq, hcard⟩
      · obtain ⟨r, hr⟩ := exists_isCritical p σ
        exact ⟨r, hr, (load_le_makespan p _ r).trans_lt hlt⟩
      · by_contra hno
        push Not at hno
        have hsub : (univ.filter fun r : Fin m ↦ IsCritical p σ r) ⊆
            (univ.filter fun r : Fin m ↦ IsCritical p (swapSchedule σ i i' A B) r) := by
          intro r hr
          have hcr : IsCritical p σ r := (mem_filter.mp hr).2
          have hge : makespan p σ ≤ load p (swapSchedule σ i i' A B) r := hno r hcr
          have hle' : load p (swapSchedule σ i i' A B) r ≤ makespan p σ :=
            (load_le_makespan p _ r).trans_eq heq
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [IsCritical, heq]
          exact le_antisymm hle' hge
        have hle_card := Finset.card_le_card hsub
        simp only [numCritical] at hcard
        omega
    obtain ⟨r, hrcr, hrlt⟩ := hcrit_drop
    have hcases : r = i ∨ r = i' := by
      by_contra hne
      push Not at hne
      have hsame := load_swapSchedule_other (p := p) h hne.1 hne.2
      rw [hsame, hrcr] at hrlt
      exact lt_irrefl _ hrlt
    rcases hcases with hri | hri'
    · left
      rw [hri] at hrcr hrlt
      have hrcr' : load p σ i = makespan p σ := hrcr
      have hpos : 0 < subsetLoad p A - subsetLoad p B := by
        rw [load_swapSchedule_fst h, hrcr'] at hrlt
        linarith
      have hlt_diff : subsetLoad p A - subsetLoad p B < load p σ i - load p σ i' := by
        by_contra hge
        push Not at hge
        have hi'_cr : load p (swapSchedule σ i i' A B) i' = makespan p σ := by
          rw [load_swapSchedule_snd h]
          linarith [hrcr', hi'_le]
        rcases hlex with hlt | ⟨heq, hcard⟩
        · exact not_lt_of_ge (hi'_cr ▸ load_le_makespan p _ i') hlt
        · have hsub : (univ.filter fun s : Fin m ↦ IsCritical p σ s).erase i ⊆
              (univ.filter fun s : Fin m ↦ IsCritical p (swapSchedule σ i i' A B) s).erase i' := by
            intro s hs
            have hsne : s ≠ i := (mem_erase.mp hs).1
            have hscr : IsCritical p σ s := (mem_filter.mp (mem_erase.mp hs).2).2
            have hsne' : s ≠ i' := by
              intro hEq
              rw [hEq] at hscr
              have hEq' : load p σ i' = makespan p σ := hscr
              linarith [hrcr', hpos, hi'_le]
            refine mem_erase.mpr ⟨hsne', mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
            rw [IsCritical, heq, load_swapSchedule_other h hsne hsne', hscr]
          have hi_in : i ∈ univ.filter fun s : Fin m ↦ IsCritical p σ s :=
            mem_filter.mpr ⟨mem_univ _, hrcr⟩
          have hi'_in : i' ∈ univ.filter fun s : Fin m ↦
              IsCritical p (swapSchedule σ i i' A B) s :=
            mem_filter.mpr ⟨mem_univ _, by rw [IsCritical, heq]; exact hi'_cr⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hi_in, Finset.card_erase_of_mem hi'_in] at h1
          have hpos' : 0 < (univ.filter fun s : Fin m ↦
              IsCritical p (swapSchedule σ i i' A B) s).card :=
            Finset.card_pos.mpr ⟨i', hi'_in⟩
          simp only [numCritical] at hcard
          omega
      exact ⟨h, hrcr, hpos, hlt_diff⟩
    · right
      rw [hri'] at hrcr hrlt
      have hrcr' : load p σ i' = makespan p σ := hrcr
      have hpos : 0 < subsetLoad p B - subsetLoad p A := by
        rw [load_swapSchedule_snd h, hrcr'] at hrlt
        linarith
      have hBcard : 1 ≤ B.card := by
        by_contra hB0
        have hBempty : B = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hBempty
        have hAnonneg : 0 ≤ subsetLoad p A := subsetLoad_nonneg hp A
        simp only [subsetLoad_empty] at hpos
        linarith
      have hABle : A.card + B.card ≤ k := h.card_add_le
      have hrev : IsKSwap k σ i' i B A :=
        ⟨h.ne.symm, h.subset_snd, h.subset_fst, hBcard, by omega⟩
      have hlt_diff : subsetLoad p B - subsetLoad p A < load p σ i' - load p σ i := by
        by_contra hge
        push Not at hge
        have hi_cr : load p (swapSchedule σ i i' A B) i = makespan p σ := by
          rw [load_swapSchedule_fst h]
          linarith [hrcr', hi_le]
        rcases hlex with hlt | ⟨heq, hcard⟩
        · exact not_lt_of_ge (hi_cr ▸ load_le_makespan p _ i) hlt
        · have hsub : (univ.filter fun s : Fin m ↦ IsCritical p σ s).erase i' ⊆
              (univ.filter fun s : Fin m ↦ IsCritical p (swapSchedule σ i i' A B) s).erase i := by
            intro s hs
            have hsne' : s ≠ i' := (mem_erase.mp hs).1
            have hscr : IsCritical p σ s := (mem_filter.mp (mem_erase.mp hs).2).2
            have hsne : s ≠ i := by
              intro hEq
              rw [hEq] at hscr
              have hEq' : load p σ i = makespan p σ := hscr
              linarith [hrcr', hpos, hi_le]
            refine mem_erase.mpr ⟨hsne, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
            rw [IsCritical, heq, load_swapSchedule_other h hsne hsne', hscr]
          have hi'_in : i' ∈ univ.filter fun s : Fin m ↦ IsCritical p σ s :=
            mem_filter.mpr ⟨mem_univ _, hrcr⟩
          have hi_in : i ∈ univ.filter fun s : Fin m ↦
              IsCritical p (swapSchedule σ i i' A B) s :=
            mem_filter.mpr ⟨mem_univ _, by rw [IsCritical, heq]; exact hi_cr⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hi'_in, Finset.card_erase_of_mem hi_in] at h1
          have hpos' : 0 < (univ.filter fun s : Fin m ↦
              IsCritical p (swapSchedule σ i i' A B) s).card :=
            Finset.card_pos.mpr ⟨i, hi_in⟩
          simp only [numCritical] at hcard
          omega
      exact ⟨hrev, hrcr, hpos, hlt_diff⟩
  · intro hdisj
    rcases hdisj with h1 | h2
    · exact lex_decrease_of_isImprovingKSwap h1
    · have hswap_eq : swapSchedule σ i i' A B = swapSchedule σ i' i B A := by
        funext j
        simp only [swapSchedule]
        by_cases hjA : j ∈ A
        · have hjB : j ∉ B := Finset.disjoint_left.mp h.disjoint hjA
          simp [hjA, hjB]
        · by_cases hjB : j ∈ B <;> simp [hjA, hjB]
      rw [hswap_eq]
      exact lex_decrease_of_isImprovingKSwap h2

/-- Equivalence with the Section 2 optimality definition (`main.tex:1100`): for nonnegative
processing times, `σ` is `k`-swap optimal if and only if no valid `k`-swap strictly decreases the
makespan or keeps the makespan fixed while strictly decreasing the number of critical machines. -/
theorem isKSwapOptimal_iff_no_lex_decrease [NeZero m] {k : ℕ} {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) {σ : Fin n → Fin m} :
    IsKSwapOptimal k p σ ↔
      ∀ i i' A B, IsKSwap k σ i i' A B →
        ¬ (makespan p (swapSchedule σ i i' A B) < makespan p σ ∨
          (makespan p (swapSchedule σ i i' A B) = makespan p σ ∧
            numCritical p (swapSchedule σ i i' A B) < numCritical p σ)) := by
  constructor
  · intro hopt i i' A B hkswap hlex
    rcases (lex_decrease_iff_isImprovingKSwap hp hkswap).mp hlex with h1 | h2
    · exact hopt ⟨i, i', A, B, h1⟩
    · exact hopt ⟨i', i, B, A, h2⟩
  · intro hno ⟨i, i', A, B, himp⟩
    exact hno i i' A B himp.isKSwap (lex_decrease_of_isImprovingKSwap himp)

end KSwap

section Sequences

/-- A sequence `σ : Fin (T + 1) → Fin n → Fin m` of schedules where each consecutive step is an
improving `k`-swap. -/
def IsImprovingKSwapSeq [NeZero m] (k : ℕ) (p : Fin n → ℝ) {T : ℕ}
    (σ : Fin (T + 1) → Fin n → Fin m) : Prop :=
  ∀ t : Fin T, IsImprovingKSwapStep k p (σ t.castSucc) (σ t.succ)

/-- Characterization of `IsImprovingKSwapSeq`. -/
theorem isImprovingKSwapSeq_iff [NeZero m] {k T : ℕ} {p : Fin n → ℝ}
    {σ : Fin (T + 1) → Fin n → Fin m} :
    IsImprovingKSwapSeq k p σ ↔
      ∀ t : Fin T, IsImprovingKSwapStep k p (σ t.castSucc) (σ t.succ) :=
  Iff.rfl

/-- Extract the `t`-th improving step from an improving `k`-swap sequence. -/
theorem IsImprovingKSwapSeq.step [NeZero m] {k T : ℕ} {p : Fin n → ℝ}
    {σ : Fin (T + 1) → Fin n → Fin m} (hseq : IsImprovingKSwapSeq k p σ) (t : Fin T) :
    IsImprovingKSwapStep k p (σ t.castSucc) (σ t.succ) :=
  hseq t

/-- Makespan is antitone (non-increasing) along any improving `k`-swap sequence. -/
theorem makespan_antitone_of_seq [NeZero m] {k T : ℕ} {p : Fin n → ℝ}
    {σ : Fin (T + 1) → Fin n → Fin m} (hseq : IsImprovingKSwapSeq k p σ) :
    Antitone fun t ↦ makespan p (σ t) := by
  intro a b hab
  induction b using Fin.induction with
  | zero =>
    have : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero hab)
    subst this
    exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hab' : a ≤ b.castSucc := Fin.le_castSucc_iff.mpr hlt
      obtain ⟨i, i', A, B, himp, hEq⟩ := hseq b
      have hstep : makespan p (σ b.succ) ≤ makespan p (σ b.castSucc) := by
        rw [hEq]
        exact makespan_swapSchedule_le himp
      exact hstep.trans (ih hab')

/-- Along an improving `k`-swap sequence, `(makespan, numCritical)` strictly decreases
lexicographically at every pair `a < b`. -/
theorem lex_strictAnti_of_seq [NeZero m] {k T : ℕ} {p : Fin n → ℝ}
    {σ : Fin (T + 1) → Fin n → Fin m} (hseq : IsImprovingKSwapSeq k p σ)
    {a b : Fin (T + 1)} (hab : a < b) :
    makespan p (σ b) < makespan p (σ a) ∨
      (makespan p (σ b) = makespan p (σ a) ∧ numCritical p (σ b) < numCritical p (σ a)) := by
  induction b using Fin.induction with
  | zero => exact absurd hab (Fin.not_lt_zero _)
  | succ b ih =>
    obtain ⟨i, i', A, B, himp, hEq⟩ := hseq b
    have hstep := lex_decrease_of_isImprovingKSwap himp
    rw [← hEq] at hstep
    have hle : a ≤ b.castSucc := Fin.le_castSucc_iff.mpr hab
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hstep
    · rcases ih hlt with hms_lt | ⟨hms_eq, hnc_lt⟩
      · rcases hstep with hms_lt' | ⟨hms_eq', _⟩
        · exact Or.inl (hms_lt'.trans hms_lt)
        · exact Or.inl (hms_eq'.symm ▸ hms_lt)
      · rcases hstep with hms_lt' | ⟨hms_eq', hnc_lt'⟩
        · exact Or.inl (hms_eq ▸ hms_lt')
        · exact Or.inr ⟨hms_eq'.trans hms_eq, hnc_lt'.trans hnc_lt⟩

/-- Every sequence of improving `k`-swaps visits pairwise distinct schedules. -/
theorem isImprovingKSwapSeq_injective [NeZero m] {k T : ℕ} {p : Fin n → ℝ}
    {σ : Fin (T + 1) → Fin n → Fin m} (hseq : IsImprovingKSwapSeq k p σ) :
    Function.Injective σ := by
  intro a b hEq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · rcases lex_strictAnti_of_seq hseq hab with hlt | ⟨_, hlt⟩ <;> simp [hEq] at hlt
  · rcases lex_strictAnti_of_seq hseq hba with hlt | ⟨_, hlt⟩ <;> simp [hEq] at hlt

/-- Every sequence of improving `k`-swaps visits pairwise distinct schedules, so its length is
strictly smaller than the total number `m ^ n` of schedules. -/
theorem length_lt_pow [NeZero m] {k T : ℕ} {p : Fin n → ℝ}
    {σ : Fin (T + 1) → Fin n → Fin m} (hseq : IsImprovingKSwapSeq k p σ) :
    T < m ^ n := by
  have hcard := Fintype.card_le_of_injective σ (isImprovingKSwapSeq_injective hseq)
  simp only [Fintype.card_fin, Fintype.card_fun] at hcard
  omega

/-- The maximum number of iterations in any sequence of improving `k`-swaps for processing times
`p` (across all initial schedules and improving pivot choices). -/
noncomputable def maxKSwapSteps [NeZero m] (k : ℕ) (p : Fin n → ℝ) : ℕ := by
  classical
  exact ((Finset.range (m ^ n)).filter fun T ↦
    ∃ σ : Fin (T + 1) → Fin n → Fin m, IsImprovingKSwapSeq k p σ).max' ⟨0, by
      refine mem_filter.mpr ⟨mem_range.mpr (pow_pos (NeZero.pos m) n), ?_⟩
      exact ⟨fun _ _ ↦ 0, fun t ↦ Fin.elim0 t⟩⟩

/-- `maxKSwapSteps k p` is strictly smaller than `m ^ n`. -/
theorem maxKSwapSteps_lt_pow [NeZero m] (k : ℕ) (p : Fin n → ℝ) :
    maxKSwapSteps (m := m) k p < m ^ n := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.range (m ^ n)).filter fun T ↦
      ∃ σ : Fin (T + 1) → Fin n → Fin m, IsImprovingKSwapSeq k p σ)
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (pow_pos (NeZero.pos m) n),
      ⟨fun _ _ ↦ 0, fun t ↦ Fin.elim0 t⟩⟩⟩
  exact mem_range.mp (mem_filter.mp hmem).1

/-- There exists an improving `k`-swap sequence achieving length `maxKSwapSteps k p`. -/
theorem exists_isImprovingKSwapSeq_maxKSwapSteps [NeZero m] (k : ℕ) (p : Fin n → ℝ) :
    ∃ σ : Fin (maxKSwapSteps (m := m) k p + 1) → Fin n → Fin m,
      IsImprovingKSwapSeq k p σ := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.range (m ^ n)).filter fun T ↦
      ∃ σ : Fin (T + 1) → Fin n → Fin m, IsImprovingKSwapSeq k p σ)
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (pow_pos (NeZero.pos m) n),
      ⟨fun _ _ ↦ 0, fun t ↦ Fin.elim0 t⟩⟩⟩
  exact (mem_filter.mp hmem).2

/-- Every improving `k`-swap sequence has length at most `maxKSwapSteps k p`. -/
theorem le_maxKSwapSteps [NeZero m] {k T : ℕ} {p : Fin n → ℝ}
    {σ : Fin (T + 1) → Fin n → Fin m} (hseq : IsImprovingKSwapSeq k p σ) :
    T ≤ maxKSwapSteps (m := m) k p := by
  classical
  exact Finset.le_max' _ T (mem_filter.mpr ⟨mem_range.mpr (length_lt_pow hseq), ⟨σ, hseq⟩⟩)

/-- `t ≤ maxKSwapSteps k p` if and only if there exists an improving `k`-swap sequence of length
`t`. -/
theorem le_maxKSwapSteps_iff [NeZero m] (k : ℕ) (p : Fin n → ℝ) (t : ℕ) :
    t ≤ maxKSwapSteps (m := m) k p ↔
      ∃ σ : Fin (t + 1) → Fin n → Fin m, IsImprovingKSwapSeq k p σ := by
  constructor
  · intro ht
    obtain ⟨σ, hseq⟩ := exists_isImprovingKSwapSeq_maxKSwapSteps (m := m) k p
    refine ⟨fun s ↦ σ ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.add_le_add_right ht 1)⟩, ?_⟩
    intro s
    have hs : s.val < maxKSwapSteps (m := m) k p := Nat.lt_of_lt_of_le s.isLt ht
    exact hseq ⟨s.val, hs⟩
  · rintro ⟨σ, hseq⟩
    exact le_maxKSwapSteps hseq

/-- Every improving `k`-swap sequence achieving the maximum length `maxKSwapSteps k p` terminates in
a `k`-swap optimal schedule. -/
theorem isKSwapOptimal_last_of_maxKSwapSteps [NeZero m] {k : ℕ} {p : Fin n → ℝ}
    {σ : Fin (maxKSwapSteps (m := m) k p + 1) → Fin n → Fin m}
    (hseq : IsImprovingKSwapSeq k p σ) :
    IsKSwapOptimal k p (σ (Fin.last (maxKSwapSteps (m := m) k p))) := by
  rintro ⟨i, i', A, B, himp⟩
  let T := maxKSwapSteps (m := m) k p
  let σ' : Fin ((T + 1) + 1) → Fin n → Fin m :=
    Fin.snoc σ (swapSchedule (σ (Fin.last T)) i i' A B)
  have hseq' : IsImprovingKSwapSeq k p σ' := by
    rw [isImprovingKSwapSeq_iff]
    intro t
    refine Fin.lastCases ?_ ?_ t
    · simp only [σ', Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨i, i', A, B, himp, rfl⟩
    · intro u
      simp only [σ', Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hseq.step u
  have hle := le_maxKSwapSteps hseq'
  omega

end Sequences

section PartitionAndPotential

/-- All disjoint pairs `(A, B)` of job subsets with `1 ≤ |A| + |B| ≤ k`. -/
def validJobPairs (n k : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  ((univ : Finset (Finset (Fin n))).product (univ : Finset (Finset (Fin n)))).filter fun ab ↦
    Disjoint ab.1 ab.2 ∧ 1 ≤ ab.1.card + ab.2.card ∧ ab.1.card + ab.2.card ≤ k

/-- Membership characterization for `validJobPairs`. -/
theorem mem_validJobPairs {n k : ℕ} {A B : Finset (Fin n)} :
    (A, B) ∈ validJobPairs n k ↔ Disjoint A B ∧ 1 ≤ A.card + B.card ∧ A.card + B.card ≤ k := by
  simp [validJobPairs]

/-- `validJobPairs n k` is nonempty whenever `1 ≤ n` and `1 ≤ k`. -/
theorem validJobPairs_nonempty {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (validJobPairs n k).Nonempty := by
  refine ⟨({⟨0, hn⟩}, ∅), mem_validJobPairs.mpr ⟨Finset.disjoint_empty_right _, ?_, ?_⟩⟩ <;>
    simp [hk]

/-- The number of disjoint job pairs `(A, B)` with `1 ≤ |A| + |B| ≤ k` is at most `(2n)^k`. -/
theorem card_validJobPairs_le (n k : ℕ) :
    (validJobPairs n k).card ≤ (2 * n) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : validJobPairs n 0 = ∅ := by
      ext ⟨A, B⟩
      simp only [mem_validJobPairs, notMem_empty, iff_false]
      rintro ⟨_, h1, h0⟩
      omega
    simp [hzero]
  · let encode : { ab // ab ∈ validJobPairs n k } → (Fin k → Bool × Fin n) := fun ⟨⟨A, B⟩, hab⟩ t ↦
      let l := (A ∪ B).sort (· ≤ ·)
      have hlen : 0 < l.length := by
        have h := mem_validJobPairs.mp hab
        have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint h.1
        rw [Finset.length_sort, hcard]
        omega
      let j := l[min t.val (l.length - 1)]'(by omega)
      (decide (j ∈ A), j)
    have hinj : Function.Injective encode := by
      rintro ⟨⟨A₁, B₁⟩, h₁⟩ ⟨⟨A₂, B₂⟩, h₂⟩ hEq
      have hmem_iff : ∀ (A B : Finset (Fin n)) (hab : (A, B) ∈ validJobPairs n k) (j : Fin n),
          (j ∈ A ↔ ∃ t : Fin k, encode ⟨(A, B), hab⟩ t = (true, j)) ∧
          (j ∈ B ↔ ∃ t : Fin k, encode ⟨(A, B), hab⟩ t = (false, j)) := by
        intro A B hab j
        have h := mem_validJobPairs.mp hab
        let l := (A ∪ B).sort (· ≤ ·)
        have hcard : l.length = A.card + B.card := by
          rw [Finset.length_sort, Finset.card_union_of_disjoint h.1]
        have hlen_pos : 0 < l.length := by omega
        have hlen_le : l.length ≤ k := by omega
        constructor
        · constructor
          · intro hjA
            have hjl : j ∈ l := (Finset.mem_sort _).mpr (mem_union_left B hjA)
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hjl
            refine ⟨⟨idx, lt_of_lt_of_le hidx hlen_le⟩, ?_⟩
            have hmin : min idx (l.length - 1) = idx := Nat.min_eq_left (by omega)
            simp only [encode, l, hmin, hget, hjA, decide_true]
          · rintro ⟨t, ht⟩
            simp only [encode, Prod.mk.injEq, decide_eq_true_eq] at ht
            rw [← ht.2]
            exact ht.1
        · constructor
          · intro hjB
            have hjl : j ∈ l := (Finset.mem_sort _).mpr (mem_union_right A hjB)
            have hjA : j ∉ A := Finset.disjoint_right.mp h.1 hjB
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hjl
            refine ⟨⟨idx, lt_of_lt_of_le hidx hlen_le⟩, ?_⟩
            have hmin : min idx (l.length - 1) = idx := Nat.min_eq_left (by omega)
            simp only [encode, l, hmin, hget, hjA, decide_false]
          · rintro ⟨t, ht⟩
            simp only [encode, Prod.mk.injEq, decide_eq_false_iff_not] at ht
            have hget_mem :
                l[min t.val (l.length - 1)]'(by omega) ∈ l := List.getElem_mem _
            have hmemAB : j ∈ A ∪ B := by
              rw [← ht.2]
              exact (Finset.mem_sort _).mp hget_mem
            rcases mem_union.mp hmemAB with hjA | hjB
            · exact absurd (ht.2 ▸ hjA) ht.1
            · exact hjB
      apply Subtype.ext
      apply Prod.ext
      · ext j
        rw [(hmem_iff A₁ B₁ h₁ j).1, (hmem_iff A₂ B₂ h₂ j).1, hEq]
      · ext j
        rw [(hmem_iff A₁ B₁ h₁ j).2, (hmem_iff A₂ B₂ h₂ j).2, hEq]
    have hcard := Fintype.card_le_of_injective encode hinj
    simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin] at hcard
    exact hcard

/-- The minimum absolute load difference `δ_min = min |p(A) - p(B)|` over all disjoint job sets
`A, B` with `1 ≤ |A| + |B| ≤ k` (defined as `0` when the index set is empty, i.e., `n = 0` or
`k = 0`). -/
noncomputable def deltaMin (k : ℕ) (p : Fin n → ℝ) : ℝ :=
  if h : (validJobPairs n k).Nonempty then
    (validJobPairs n k).inf' h fun ab ↦ |subsetLoad p ab.1 - subsetLoad p ab.2|
  else 0

/-- `deltaMin k p` is always nonnegative. -/
theorem deltaMin_nonneg (k : ℕ) (p : Fin n → ℝ) : 0 ≤ deltaMin k p := by
  unfold deltaMin
  split_ifs with h
  · exact Finset.le_inf' h _ fun _ _ ↦ abs_nonneg _
  · exact le_rfl

/-- `deltaMin k p = 0` when `n = 0` or `k = 0`. -/
theorem deltaMin_eq_zero_of_zero {k : ℕ} (p : Fin n → ℝ) (h : n = 0 ∨ k = 0) :
    deltaMin k p = 0 := by
  have hemp : ¬ (validJobPairs n k).Nonempty := by
    rintro ⟨⟨A, B⟩, hab⟩
    have hmem := mem_validJobPairs.mp hab
    rcases h with rfl | rfl
    · have hA : A = ∅ := Subsingleton.elim A ∅
      have hB : B = ∅ := Subsingleton.elim B ∅
      subst hA hB
      simp at hmem
    · omega
  simp only [deltaMin, hemp, ↓reduceDIte]

/-- `deltaMin k p` is bounded above by `|p(A) - p(B)|` for every valid job pair `(A, B)`. -/
theorem deltaMin_le {k : ℕ} (p : Fin n → ℝ) {A B : Finset (Fin n)}
    (h : (A, B) ∈ validJobPairs n k) :
    deltaMin k p ≤ |subsetLoad p A - subsetLoad p B| := by
  have hne : (validJobPairs n k).Nonempty := ⟨(A, B), h⟩
  simp only [deltaMin, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun ab : Finset (Fin n) × Finset (Fin n) ↦
    |subsetLoad p ab.1 - subsetLoad p ab.2|) h

/-- Lower bound characterization for `deltaMin` when `1 ≤ n` and `1 ≤ k`. -/
theorem le_deltaMin_iff {k : ℕ} (p : Fin n → ℝ) (a : ℝ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    a ≤ deltaMin k p ↔
      ∀ ab ∈ validJobPairs n k, a ≤ |subsetLoad p ab.1 - subsetLoad p ab.2| := by
  have hne := validJobPairs_nonempty (n := n) (k := k) hn hk
  simp only [deltaMin, hne, ↓reduceDIte, Finset.le_inf'_iff]

/-- Every improving `k`-swap transfers at least `δ_min` load. -/
theorem deltaMin_le_of_isImprovingKSwap [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsImprovingKSwap k p σ i i' A B) :
    deltaMin k p ≤ subsetLoad p A - subsetLoad p B := by
  have hA1 : 1 ≤ A.card := h.isKSwap.one_le_card_fst
  have hmem : (A, B) ∈ validJobPairs n k :=
    mem_validJobPairs.mpr ⟨h.isKSwap.disjoint, by omega, h.isKSwap.card_add_le⟩
  have hle := deltaMin_le p hmem
  rwa [abs_of_pos h.sub_pos] at hle

/-- When processing times lie in `[0, 1]` and `1 ≤ n, 1 ≤ k`, `δ_min ≤ 1`. -/
theorem deltaMin_le_one {k : ℕ} {p : Fin n → ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) :
    deltaMin k p ≤ 1 := by
  let j₀ : Fin n := ⟨0, hn⟩
  have hmem : ({j₀}, (∅ : Finset (Fin n))) ∈ validJobPairs n k :=
    mem_validJobPairs.mpr ⟨Finset.disjoint_empty_right _, by simp, by simp [hk]⟩
  have hle := deltaMin_le p hmem
  simpa [subsetLoad_singleton, subsetLoad_empty, abs_of_nonneg (hp0 j₀)] using
    hle.trans (by simpa [abs_of_nonneg (hp0 j₀)] using hp1 j₀)

/-- Upper bound characterization: `δ_min ≤ α` iff some valid pair `(A, B)` has
`|p(A) - p(B)| ≤ α`. -/
theorem deltaMin_le_iff {k : ℕ} (p : Fin n → ℝ) (α : ℝ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    deltaMin k p ≤ α ↔
      ∃ ab ∈ validJobPairs n k, |subsetLoad p ab.1 - subsetLoad p ab.2| ≤ α := by
  have hne := validJobPairs_nonempty (n := n) (k := k) hn hk
  simp only [deltaMin, hne, ↓reduceDIte, Finset.inf'_le_iff]

/-- The set `γ_l` of machines with load strictly greater than `L_max - δ_min`. -/
noncomputable def gammaL [NeZero m] (k : ℕ) (p : Fin n → ℝ) (σ : Fin n → Fin m) : Finset (Fin m) :=
  by
    classical
    exact univ.filter fun i : Fin m ↦ makespan p σ - deltaMin k p < load p σ i

/-- The set `γ_s` of machines with load at most `L_max - δ_min`. -/
noncomputable def gammaS [NeZero m] (k : ℕ) (p : Fin n → ℝ) (σ : Fin n → Fin m) : Finset (Fin m) :=
  by
    classical
    exact univ.filter fun i : Fin m ↦ load p σ i ≤ makespan p σ - deltaMin k p

/-- Membership characterization for `γ_l`. -/
theorem mem_gammaL [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m} {i : Fin m} :
    i ∈ gammaL k p σ ↔ makespan p σ - deltaMin k p < load p σ i := by
  classical
  simp [gammaL]

/-- Membership characterization for `γ_s`. -/
theorem mem_gammaS [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m} {i : Fin m} :
    i ∈ gammaS k p σ ↔ load p σ i ≤ makespan p σ - deltaMin k p := by
  classical
  simp [gammaS]

/-- `γ_l` and `γ_s` are complementary subsets of machines. -/
theorem not_mem_gammaS_iff_mem_gammaL [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i : Fin m} : i ∉ gammaS k p σ ↔ i ∈ gammaL k p σ := by
  rw [mem_gammaS, mem_gammaL, not_le]

/-- `γ_s` and `γ_l` are complementary subsets of machines. -/
theorem not_mem_gammaL_iff_mem_gammaS [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i : Fin m} : i ∉ gammaL k p σ ↔ i ∈ gammaS k p σ := by
  rw [mem_gammaL, mem_gammaS, not_lt]

/-- When `δ_min > 0`, every critical machine belongs to `γ_l`. -/
theorem mem_gammaL_of_isCritical [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i : Fin m} (hδ : 0 < deltaMin k p) (hcr : IsCritical p σ i) :
    i ∈ gammaL k p σ := by
  rw [mem_gammaL, hcr.load_eq]
  linarith

/-- In any improving `k`-swap, the receiving machine `i'` belongs to `γ_s`. -/
theorem mem_gammaS_of_isImprovingKSwap [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsImprovingKSwap k p σ i i' A B) :
    i' ∈ gammaS k p σ := by
  rw [mem_gammaS]
  have hδ := deltaMin_le_of_isImprovingKSwap h
  linarith [h.isCritical.load_eq, h.sub_lt_load_sub]

/-- `sortedLoad p σ ℓ ≤ L_max - δ_min` if and only if `ℓ.val < |γ_s|`. -/
theorem sortedLoad_le_threshold_iff [NeZero m] (k : ℕ) (p : Fin n → ℝ) (σ : Fin n → Fin m)
    (ℓ : Fin m) :
    sortedLoad p σ ℓ ≤ makespan p σ - deltaMin k p ↔ ℓ.val < (gammaS k p σ).card := by
  classical
  rw [sortedLoad_le_iff]
  simp only [gammaS]

/-- An improving `k`-swap is of type-1 if the receiving machine `i'` moves to `γ_l` after the
swap (`i' ∈ γ_l(t+1)`). -/
structure IsType1ImprovingKSwap [NeZero m] (k : ℕ) (p : Fin n → ℝ) (σ : Fin n → Fin m)
    (i i' : Fin m) (A B : Finset (Fin n)) : Prop where
  /-- The underlying move is an improving `k`-swap. -/
  isImproving : IsImprovingKSwap k p σ i i' A B
  /-- After the swap, machine `i'` belongs to `γ_l`. -/
  mem_gammaL : i' ∈ gammaL k p (swapSchedule σ i i' A B)

/-- An improving `k`-swap is of type-2 if the receiving machine `i'` remains in `γ_s` after the
swap (`i' ∈ γ_s(t+1)`). -/
structure IsType2ImprovingKSwap [NeZero m] (k : ℕ) (p : Fin n → ℝ) (σ : Fin n → Fin m)
    (i i' : Fin m) (A B : Finset (Fin n)) : Prop where
  /-- The underlying move is an improving `k`-swap. -/
  isImproving : IsImprovingKSwap k p σ i i' A B
  /-- After the swap, machine `i'` remains in `γ_s`. -/
  mem_gammaS : i' ∈ gammaS k p (swapSchedule σ i i' A B)

/-- Every improving `k`-swap is either of type-1 or of type-2. -/
theorem isType1_or_isType2 [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsImprovingKSwap k p σ i i' A B) :
    IsType1ImprovingKSwap k p σ i i' A B ∨ IsType2ImprovingKSwap k p σ i i' A B := by
  by_cases hmem : i' ∈ gammaL k p (swapSchedule σ i i' A B)
  · exact Or.inl ⟨h, hmem⟩
  · exact Or.inr ⟨h, not_mem_gammaL_iff_mem_gammaS.mp hmem⟩

/-- The potential function `Φ = ∑ i, ∑ i', |L_i - L_{i'}|` (Section 3, `main.tex:1182`). -/
def potential (p : Fin n → ℝ) (σ : Fin n → Fin m) : ℝ :=
  ∑ i : Fin m, ∑ i' : Fin m, |load p σ i - load p σ i'|

/-- Sum representation of the potential function `Φ`. -/
theorem potential_eq_sum (p : Fin n → ℝ) (σ : Fin n → Fin m) :
    potential p σ = ∑ i : Fin m, ∑ i' : Fin m, |load p σ i - load p σ i'| := by
  rfl

/-- The potential function `Φ` is always nonnegative. -/
theorem potential_nonneg (p : Fin n → ℝ) (σ : Fin n → Fin m) :
    0 ≤ potential p σ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

end PartitionAndPotential

end Papers.arxiv_2411_17245
