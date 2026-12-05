module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennedy A. G. Araújo, Ernesto G. Birgin,
   Débora P. Ronconi, "Local search and trajectory metaheuristics for the flexible job shop
   scheduling problem with sequencing flexibility and position-based learning effect",
   arXiv:2403.16787 (v1), https://arxiv.org/abs/2403.16787v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16787.Defs

import Mathlib.Tactic.NormNum

/-!
# Constructive Dispatching Heuristics (`RandomizedEST` and `RandomizedECT`) and Feasibility

This module formalizes the randomized and deterministic constructive dispatching heuristics based on
the earliest starting time (EST) and earliest completion time (ECT) rules from Section 3.2 of
Araújo, Birgin, and Ronconi (`arXiv:2403.16787v1`), proving that every execution on any finite
acyclic instance with nonempty eligible machine sets constructs a feasible schedule:

1. **Ready operations, release times, and candidate timing (`readyOps`, `opReleaseTime`,
   `readyPairs`)**: unscheduled operations whose precedence predecessors have all been scheduled,
   nonemptiness of `readyOps` and `readyPairs` on acyclic instances, predecessor release times
   `opReleaseTime`, and candidate start, effective learning-adjusted processing, and completion
   times (`candStartTime`, `candProcTime`, `candCompTime`).
2. **Randomized earliest starting time (`estMinStart`, `estEarliestPairs`, `estRCL`)**: minimum
   achievable start time across ready eligible pairs, the set of earliest-starting pairs, extremal
   learning-adjusted processing times, the GRASP restricted candidate list `estRCL`, monotonicity in
   the threshold parameter, specializations at `0` and `1`, and nonemptiness (`estRCL_nonempty`).
3. **Randomized earliest completion time (`ectMinComp`, `ectMaxComp`, `ectRCL`)**: extremal
   candidate completion times across ready eligible pairs, completion-time dominance over
   earliest-start selection (`ectMinComp_le_estMinStart_add_estMinProc`), the restricted candidate
   list `ectRCL`, monotonicity, endpoint specializations, and nonemptiness (`ectRCL_nonempty`).
4. **Full constructive dispatch execution and guaranteed schedule feasibility (`PartialDispatch`,
   `randomizedEST`, `randomizedECT`, `deterministicEST`, `deterministicECT`)**: step-by-step queue
   and completion-time updates, proof that the chronological dispatch sequence induces a topological
   ordering of the resulting solution digraph, feasibility of `randomizedEST`, `randomizedECT`,
   `deterministicEST`, and `deterministicECT` for every step-indexed candidate selector, universal
   existence of feasible schedules (`exists_isFeasible_schedule`), and a concrete 3-operation DAG
   witness (`exampleDAGInstance`).

## Main declarations

- `Papers.arxiv_2403_16787.readyOps`, `Papers.arxiv_2403_16787.readyOps_nonempty`,
  `Papers.arxiv_2403_16787.precPreds`, `Papers.arxiv_2403_16787.opReleaseTime`,
  `Papers.arxiv_2403_16787.readyPairs`, `Papers.arxiv_2403_16787.readyPairs_nonempty`
- `Papers.arxiv_2403_16787.candStartTime`, `Papers.arxiv_2403_16787.candProcTime`,
  `Papers.arxiv_2403_16787.candCompTime`
- `Papers.arxiv_2403_16787.estMinStart`, `Papers.arxiv_2403_16787.estEarliestPairs`,
  `Papers.arxiv_2403_16787.estEarliestPairs_nonempty`, `Papers.arxiv_2403_16787.estMinProc`,
  `Papers.arxiv_2403_16787.estMaxProc`, `Papers.arxiv_2403_16787.estRCL`,
  `Papers.arxiv_2403_16787.estRCL_nonempty`
- `Papers.arxiv_2403_16787.ectMinComp`, `Papers.arxiv_2403_16787.ectMaxComp`,
  `Papers.arxiv_2403_16787.ectMinComp_le_estMinStart_add_estMinProc`,
  `Papers.arxiv_2403_16787.ectRCL`, `Papers.arxiv_2403_16787.ectRCL_nonempty`
- `Papers.arxiv_2403_16787.PartialDispatch`, `Papers.arxiv_2403_16787.estFullDispatch`,
  `Papers.arxiv_2403_16787.ectFullDispatch`, `Papers.arxiv_2403_16787.randomizedEST`,
  `Papers.arxiv_2403_16787.randomizedECT`, `Papers.arxiv_2403_16787.deterministicEST`,
  `Papers.arxiv_2403_16787.deterministicECT`,
  `Papers.arxiv_2403_16787.isTopologicalOrder_estFullDispatch`,
  `Papers.arxiv_2403_16787.isTopologicalOrder_ectFullDispatch`,
  `Papers.arxiv_2403_16787.isFeasible_randomizedEST`,
  `Papers.arxiv_2403_16787.isFeasible_randomizedECT`,
  `Papers.arxiv_2403_16787.isFeasible_deterministicEST`,
  `Papers.arxiv_2403_16787.isFeasible_deterministicECT`,
  `Papers.arxiv_2403_16787.exists_isFeasible_schedule`,
  `Papers.arxiv_2403_16787.FJSInstance.IsWellFormed.exists_isFeasible`
- `Papers.arxiv_2403_16787.unguardedOpReleaseTime`,
  `Papers.arxiv_2403_16787.unguardedCandCompTime`,
  `Papers.arxiv_2403_16787.unscheduledPairs`,
  `Papers.arxiv_2403_16787.sup'_unscheduledPairs_unguardedCandCompTime_eq_top`,
  `Papers.arxiv_2403_16787.sup'_unguardedCandCompTime_exampleDAGInstance`

## Source correspondence

- `arbro2024.tex` (`arXiv:2403.16787v1`):
  - Section 3.2 (lines 429–432, 474–487, 521–535): `readyOps`, `readyOps_nonempty`, `precPreds`,
    `opReleaseTime`, `readyPairs`, `readyPairs_nonempty`, `candStartTime`, `candProcTime`,
    `candCompTime`.
  - Section 3.2, Algorithm 10 (`\label{algo10}`, lines 465–509): `estMinStart`, `estEarliestPairs`,
    `estEarliestPairs_nonempty`, `estMinProc`, `estMaxProc`, `estRCL`, `estRCL_nonempty`,
    `estDispatchStep`, `estDispatchIter`, `estFullDispatch`, `randomizedEST`, `deterministicEST`,
    `isTopologicalOrder_estFullDispatch`, `isFeasible_randomizedEST`,
    `isFeasible_deterministicEST`.
  - Section 3.2, Algorithm 11 (`\label{algo11}`, lines 511–559): `ectMinComp`, `ectMaxComp`,
    `ectMinComp_le_estMinStart_add_estMinProc`, `ectRCL`, `ectRCL_nonempty`, `ectDispatchStep`,
    `ectDispatchIter`, `ectFullDispatch`, `randomizedECT`, `deterministicECT`,
    `isTopologicalOrder_ectFullDispatch`, `isFeasible_randomizedECT`,
    `isFeasible_deterministicECT`, `exists_isFeasible_schedule`, `unguardedOpReleaseTime`,
    `unguardedCandCompTime`, `unscheduledPairs`,
    `sup'_unscheduledPairs_unguardedCandCompTime_eq_top`,
    `sup'_unguardedCandCompTime_exampleDAGInstance`.

## Formalization Notes

In Algorithm 11 (`\label{algo11}`, lines 524 and 536–543 of `arXiv:2403.16787v1`), unscheduled
operations `v` whose precedence predecessors have not yet all been scheduled retain their initial
sentinel `r^{op}_v = +∞`; taking `c^{max} = max {c_{v, k} | v ∈ Π, k ∈ F_v}` literally over all
`v ∈ Π` rather than over ready pairs (`r^{op}_v < +∞`) would set `c^{max} = +∞` whenever any
unscheduled operation is blocked by an unscheduled predecessor (formalized in `WithTop ℤ` by
`unguardedOpReleaseTime`, `unguardedCandCompTime`,
`sup'_unscheduledPairs_unguardedCandCompTime_eq_top`, and
`sup'_unguardedCandCompTime_exampleDAGInstance` on `exampleDAGInstance`). Consistent with the prose
specification on line 431, `ectMinComp`, `ectMaxComp`, and `ectRCL` range over ready eligible
operation-machine pairs `readyPairs`.
-/

@[expose] public section

namespace Papers.arxiv_2403_16787

open Digraph Relation Scheduling TauCeti

universe u v

/-! ### Ready operations, release times, and candidate completion times -/

section ReadyPairs

variable {O : Type u} {F : Type v}

/-- Unscheduled operations in `U` whose `I.prec`-predecessors have all already been scheduled (lie
outside `U`). -/
noncomputable def readyOps (I : FJSInstance O F) (U : Finset O) : Finset O :=
  have := Classical.decPred fun v : O ↦ ∀ i ∈ U, ¬ I.prec.Adj i v
  U.filter fun v ↦ ∀ i ∈ U, ¬ I.prec.Adj i v
/-- Definitional unfolding of `readyOps`. -/
lemma readyOps_def (I : FJSInstance O F) (U : Finset O) :
    readyOps I U =
      @Finset.filter O (fun v ↦ ∀ i ∈ U, ¬ I.prec.Adj i v) (Classical.decPred _) U := rfl
/-- Membership characterization for `readyOps I U`. -/
@[simp, grind =] theorem mem_readyOps {I : FJSInstance O F} {U : Finset O} {v : O} :
    v ∈ readyOps I U ↔ v ∈ U ∧ ∀ i ∈ U, ¬ I.prec.Adj i v := by
  classical simp [readyOps_def]
/-- Every ready operation belongs to the unscheduled set `U`. -/
theorem readyOps_subset (I : FJSInstance O F) (U : Finset O) : readyOps I U ⊆ U :=
  fun _ hv ↦ (mem_readyOps.mp hv).1
/-- No operation is ready when the unscheduled set is empty. -/
@[simp] theorem readyOps_empty (I : FJSInstance O F) : readyOps I ∅ = ∅ := by ext v; simp

/-- Whenever `I.prec` is acyclic and `U` is nonempty, `readyOps I U` is nonempty. -/
theorem readyOps_nonempty {I : FJSInstance O F} {U : Finset O} (hprec : I.prec.IsAcyclic)
    (hU : U.Nonempty) : (readyOps I U).Nonempty := by
  obtain ⟨v₀, hv₀⟩ := hU
  have : Finite (U : Set O) := U.finite_toSet
  have : Nonempty (U : Set O) := ⟨⟨v₀, hv₀⟩⟩
  obtain ⟨⟨v, hv⟩, hsrc⟩ := (hprec.induce (U : Set O)).exists_isSource
  exact ⟨v, mem_readyOps.mpr ⟨hv, fun i hi hadj ↦ hsrc ⟨i, hi⟩ (induce_adj.mpr hadj)⟩⟩

/-- Finite set of `I.prec`-predecessors `{i : O | I.prec.Adj i v}` of operation `v`. -/
noncomputable def precPreds [Fintype O] (I : FJSInstance O F) (v : O) : Finset O :=
  have := Classical.decPred fun i : O ↦ I.prec.Adj i v
  Finset.univ.filter fun i ↦ I.prec.Adj i v
/-- Definitional unfolding of `precPreds`. -/
lemma precPreds_def [Fintype O] (I : FJSInstance O F) (v : O) :
    precPreds I v = @Finset.filter O (fun i ↦ I.prec.Adj i v) (Classical.decPred _) Finset.univ :=
  rfl
/-- Membership characterization for `precPreds I v`. -/
@[simp, grind =] theorem mem_precPreds [Fintype O] {I : FJSInstance O F} {v i : O} :
    i ∈ precPreds I v ↔ I.prec.Adj i v := by
  classical simp [precPreds_def]
/-- `precPreds I v` is empty if and only if `v` is a source of `I.prec`. -/
theorem precPreds_eq_empty_iff_isSource [Fintype O] {I : FJSInstance O F} {v : O} :
    precPreds I v = ∅ ↔ I.prec.IsSource v := by
  simp [Finset.eq_empty_iff_forall_notMem, isSource_iff]
/-- `precPreds I v` is nonempty if and only if `v` is not a source of `I.prec`. -/
theorem precPreds_nonempty_iff_not_isSource [Fintype O] {I : FJSInstance O F} {v : O} :
    (precPreds I v).Nonempty ↔ ¬ I.prec.IsSource v := by
  rw [← precPreds_eq_empty_iff_isSource, Finset.nonempty_iff_ne_empty]

/-- Earliest precedence release time `r^{op}_v` of a ready operation `v` given completion times
`compTime : O → ℤ` of scheduled operations: the maximum of `compTime i` over `precPreds I v` when
`v` has at least one `I.prec`-predecessor, and `0` (the dummy source completion time `c_s = 0`)
when `v` is a source of `I.prec`. -/
noncomputable def opReleaseTime [Fintype O] (I : FJSInstance O F) (compTime : O → ℤ) (v : O) : ℤ :=
  if h : (precPreds I v).Nonempty then (precPreds I v).sup' h compTime else 0
/-- Definitional unfolding of `opReleaseTime`. -/
lemma opReleaseTime_def [Fintype O] (I : FJSInstance O F) (compTime : O → ℤ) (v : O) :
    opReleaseTime I compTime v =
      if h : (precPreds I v).Nonempty then (precPreds I v).sup' h compTime else 0 := rfl
/-- When `v` has at least one `I.prec`-predecessor, `opReleaseTime` equals `Finset.sup'`. -/
theorem opReleaseTime_of_nonempty [Fintype O] {I : FJSInstance O F} (compTime : O → ℤ) {v : O}
    (h : (precPreds I v).Nonempty) :
    opReleaseTime I compTime v = (precPreds I v).sup' h compTime := by
  simp [opReleaseTime_def, h]
/-- When `v` is a source of `I.prec`, its precedence release time `opReleaseTime` is `0`. -/
@[simp] theorem opReleaseTime_of_isSource [Fintype O] {I : FJSInstance O F} (compTime : O → ℤ)
    {v : O} (hv : I.prec.IsSource v) : opReleaseTime I compTime v = 0 := by
  have hne : ¬ (precPreds I v).Nonempty := by
    rw [precPreds_nonempty_iff_not_isSource, not_not]; exact hv
  simp [opReleaseTime_def, hne]
/-- Every `I.prec`-predecessor `i` of `v` has `compTime i ≤ opReleaseTime I compTime v`. -/
theorem le_opReleaseTime_of_adj [Fintype O] {I : FJSInstance O F} (compTime : O → ℤ) {i v : O}
    (hadj : I.prec.Adj i v) : compTime i ≤ opReleaseTime I compTime v := by
  have hi : i ∈ precPreds I v := mem_precPreds.mpr hadj
  rw [opReleaseTime_of_nonempty compTime ⟨i, hi⟩]
  exact Finset.le_sup' compTime hi
/-- Nonnegativity of `opReleaseTime` when all `I.prec`-predecessors of `v` have nonnegative
completion times. -/
theorem opReleaseTime_nonneg [Fintype O] {I : FJSInstance O F} {compTime : O → ℤ} {v : O}
    (hcomp : ∀ i : O, I.prec.Adj i v → 0 ≤ compTime i) : 0 ≤ opReleaseTime I compTime v := by
  by_cases h : (precPreds I v).Nonempty
  · obtain ⟨i, hi⟩ := h
    exact (hcomp i (mem_precPreds.mp hi)).trans
      (le_opReleaseTime_of_adj compTime (mem_precPreds.mp hi))
  · simp [opReleaseTime_def, h]

/-- Eligible ready operation-machine pairs `{(v, k) | v ∈ readyOps I U ∧ k ∈ I.eligible v}`. -/
noncomputable def readyPairs [Fintype F] (I : FJSInstance O F) (U : Finset O) : Finset (O × F) :=
  have := Classical.decPred fun p : O × F ↦ p.2 ∈ I.eligible p.1
  (readyOps I U ×ˢ Finset.univ).filter fun p ↦ p.2 ∈ I.eligible p.1
/-- Definitional unfolding of `readyPairs`. -/
lemma readyPairs_def [Fintype F] (I : FJSInstance O F) (U : Finset O) :
    readyPairs I U =
      @Finset.filter (O × F) (fun p ↦ p.2 ∈ I.eligible p.1) (Classical.decPred _)
        (readyOps I U ×ˢ Finset.univ) := rfl
/-- Membership characterization for `readyPairs I U`. -/
@[simp, grind =] theorem mem_readyPairs [Fintype F] {I : FJSInstance O F} {U : Finset O}
    {p : O × F} : p ∈ readyPairs I U ↔ p.1 ∈ readyOps I U ∧ p.2 ∈ I.eligible p.1 := by
  classical simp [readyPairs_def]

/-- Whenever `I.prec` is acyclic, every operation has at least one eligible machine, and `U` is
nonempty, `readyPairs I U` is nonempty. -/
theorem readyPairs_nonempty [Fintype F] {I : FJSInstance O F} {U : Finset O}
    (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) :
    (readyPairs I U).Nonempty := by
  obtain ⟨v, hv⟩ := readyOps_nonempty hprec hU
  obtain ⟨k, hk⟩ := helig v
  exact ⟨(v, k), mem_readyPairs.mpr ⟨hv, hk⟩⟩

/-- Earliest start time `max (opReleaseTime I compTime p.1) (macReady p.2)` at which candidate pair
`p = (v, k)` can begin processing. -/
noncomputable def candStartTime [Fintype O] (I : FJSInstance O F) (compTime : O → ℤ)
    (macReady : F → ℤ) (p : O × F) : ℤ :=
  max (opReleaseTime I compTime p.1) (macReady p.2)
/-- Definitional unfolding of `candStartTime`. -/
lemma candStartTime_def [Fintype O] (I : FJSInstance O F) (compTime : O → ℤ) (macReady : F → ℤ)
    (p : O × F) :
    candStartTime I compTime macReady p = max (opReleaseTime I compTime p.1) (macReady p.2) := rfl

/-- Effective learning-adjusted processing time `ψ(p_{v, k}, |Q_k| + 1)` of candidate pair
`p = (v, k)` when appended at the end of machine queue `queues p.2`. -/
noncomputable def candProcTime (I : FJSInstance O F) (queues : F → List O) (p : O × F) : ℤ :=
  learningTime I.learningRate (I.procTime p.1 p.2) ((queues p.2).length + 1)
/-- Definitional unfolding of `candProcTime`. -/
lemma candProcTime_def (I : FJSInstance O F) (queues : F → List O) (p : O × F) :
    candProcTime I queues p =
      learningTime I.learningRate (I.procTime p.1 p.2) ((queues p.2).length + 1) := rfl

/-- Candidate completion time `candStartTime + candProcTime` of pair `p = (v, k)` when appended at
the end of `queues p.2`. -/
noncomputable def candCompTime [Fintype O] (I : FJSInstance O F) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (p : O × F) : ℤ :=
  candStartTime I compTime macReady p + candProcTime I queues p
/-- Definitional unfolding of `candCompTime`. -/
lemma candCompTime_def [Fintype O] (I : FJSInstance O F) (compTime : O → ℤ) (macReady : F → ℤ)
    (queues : F → List O) (p : O × F) :
    candCompTime I compTime macReady queues p =
      candStartTime I compTime macReady p + candProcTime I queues p := rfl

end ReadyPairs

/-! ### Randomized earliest starting time (`estRCL`) -/

section ESTCandidates

variable {O : Type u} {F : Type v} [Fintype O] [Fintype F]

/-- Minimum achievable start time `r_min` across all ready eligible pairs `readyPairs I U`. -/
noncomputable def estMinStart (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hU : U.Nonempty) : ℤ :=
  (readyPairs I U).inf' (readyPairs_nonempty hprec helig hU) (candStartTime I compTime macReady)
/-- Definitional unfolding of `estMinStart`. -/
lemma estMinStart_def (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ) (macReady : F → ℤ)
    (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) :
    estMinStart I U compTime macReady hprec helig hU =
      (readyPairs I U).inf' (readyPairs_nonempty hprec helig hU)
        (candStartTime I compTime macReady) := rfl
/-- Every ready eligible pair starts no earlier than `estMinStart`. -/
theorem estMinStart_le_of_mem_readyPairs {I : FJSInstance O F} {U : Finset O}
    (compTime : O → ℤ) (macReady : F → ℤ) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) {p : O × F}
    (hp : p ∈ readyPairs I U) :
    estMinStart I U compTime macReady hprec helig hU ≤ candStartTime I compTime macReady p :=
  Finset.inf'_le (candStartTime I compTime macReady) hp

/-- Subset `E ⊆ readyPairs I U` of ready eligible pairs attaining `estMinStart`. -/
noncomputable def estEarliestPairs (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hU : U.Nonempty) : Finset (O × F) :=
  (readyPairs I U).filter fun p ↦
    candStartTime I compTime macReady p = estMinStart I U compTime macReady hprec helig hU
/-- Definitional unfolding of `estEarliestPairs`. -/
lemma estEarliestPairs_def (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hU : U.Nonempty) :
    estEarliestPairs I U compTime macReady hprec helig hU =
      (readyPairs I U).filter fun p ↦
        candStartTime I compTime macReady p = estMinStart I U compTime macReady hprec helig hU :=
  rfl
/-- Membership characterization for `estEarliestPairs`. -/
@[simp, grind =] theorem mem_estEarliestPairs {I : FJSInstance O F} {U : Finset O}
    {compTime : O → ℤ} {macReady : F → ℤ} {hprec : I.prec.IsAcyclic}
    {helig : ∀ i : O, (I.eligible i).Nonempty} {hU : U.Nonempty} {p : O × F} :
    p ∈ estEarliestPairs I U compTime macReady hprec helig hU ↔
      p ∈ readyPairs I U ∧
        candStartTime I compTime macReady p = estMinStart I U compTime macReady hprec helig hU :=
  Finset.mem_filter
/-- Every earliest-starting pair is a ready eligible pair. -/
theorem estEarliestPairs_subset_readyPairs (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hU : U.Nonempty) :
    estEarliestPairs I U compTime macReady hprec helig hU ⊆ readyPairs I U :=
  Finset.filter_subset _ _

/-- The set `estEarliestPairs` of ready eligible pairs attaining `estMinStart` is nonempty. -/
theorem estEarliestPairs_nonempty (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hU : U.Nonempty) :
    (estEarliestPairs I U compTime macReady hprec helig hU).Nonempty := by
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_inf' (readyPairs_nonempty hprec helig hU)
    (candStartTime I compTime macReady)
  exact ⟨p, mem_estEarliestPairs.mpr ⟨hp, heq.symm⟩⟩

/-- Shortest effective processing time `ψ_min` across `estEarliestPairs`. -/
noncomputable def estMinProc (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) : ℤ :=
  (estEarliestPairs I U compTime macReady hprec helig hU).inf'
    (estEarliestPairs_nonempty I U compTime macReady hprec helig hU) (candProcTime I queues)
/-- Definitional unfolding of `estMinProc`. -/
lemma estMinProc_def (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ) (macReady : F → ℤ)
    (queues : F → List O) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hU : U.Nonempty) :
    estMinProc I U compTime macReady queues hprec helig hU =
      (estEarliestPairs I U compTime macReady hprec helig hU).inf'
        (estEarliestPairs_nonempty I U compTime macReady hprec helig hU) (candProcTime I queues) :=
  rfl

/-- Longest effective processing time `ψ_max` across `estEarliestPairs`. -/
noncomputable def estMaxProc (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) : ℤ :=
  (estEarliestPairs I U compTime macReady hprec helig hU).sup'
    (estEarliestPairs_nonempty I U compTime macReady hprec helig hU) (candProcTime I queues)
/-- Definitional unfolding of `estMaxProc`. -/
lemma estMaxProc_def (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ) (macReady : F → ℤ)
    (queues : F → List O) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hU : U.Nonempty) :
    estMaxProc I U compTime macReady queues hprec helig hU =
      (estEarliestPairs I U compTime macReady hprec helig hU).sup'
        (estEarliestPairs_nonempty I U compTime macReady hprec helig hU) (candProcTime I queues) :=
  rfl

/-- `estMinProc` never exceeds `estMaxProc`. -/
theorem estMinProc_le_estMaxProc (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) :
    estMinProc I U compTime macReady queues hprec helig hU ≤
      estMaxProc I U compTime macReady queues hprec helig hU := by
  obtain ⟨p, hp⟩ := estEarliestPairs_nonempty I U compTime macReady hprec helig hU
  exact (Finset.inf'_le (candProcTime I queues) hp).trans
    (Finset.le_sup' (candProcTime I queues) hp)

/-- Restricted candidate list `estRCL` for the randomized earliest starting time heuristic at
threshold parameter `α_grasp`, consisting of pairs `p ∈ estEarliestPairs` satisfying
`(candProcTime I queues p : ℝ) ≤ ψ_min + α_grasp * (ψ_max - ψ_min)`. -/
noncomputable def estRCL (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) (α_grasp : ℝ) :
    Finset (O × F) :=
  let ψmin := estMinProc I U compTime macReady queues hprec helig hU
  let ψmax := estMaxProc I U compTime macReady queues hprec helig hU
  have := Classical.decPred fun p : O × F ↦
    (candProcTime I queues p : ℝ) ≤ (ψmin : ℝ) + α_grasp * ((ψmax : ℝ) - (ψmin : ℝ))
  (estEarliestPairs I U compTime macReady hprec helig hU).filter fun p ↦
    (candProcTime I queues p : ℝ) ≤ (ψmin : ℝ) + α_grasp * ((ψmax : ℝ) - (ψmin : ℝ))
/-- Membership characterization for `estRCL`. -/
@[simp, grind =] theorem mem_estRCL {I : FJSInstance O F} {U : Finset O} {compTime : O → ℤ}
    {macReady : F → ℤ} {queues : F → List O} {hprec : I.prec.IsAcyclic}
    {helig : ∀ i : O, (I.eligible i).Nonempty} {hU : U.Nonempty} {α_grasp : ℝ} {p : O × F} :
    p ∈ estRCL I U compTime macReady queues hprec helig hU α_grasp ↔
      p ∈ estEarliestPairs I U compTime macReady hprec helig hU ∧
        (candProcTime I queues p : ℝ) ≤
          (estMinProc I U compTime macReady queues hprec helig hU : ℝ) +
            α_grasp * ((estMaxProc I U compTime macReady queues hprec helig hU : ℝ) -
              (estMinProc I U compTime macReady queues hprec helig hU : ℝ)) := by
  classical simp [estRCL]
/-- Every member of `estRCL` belongs to `estEarliestPairs`. -/
theorem estRCL_subset_estEarliestPairs (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) (α_grasp : ℝ) :
    estRCL I U compTime macReady queues hprec helig hU α_grasp ⊆
      estEarliestPairs I U compTime macReady hprec helig hU :=
  fun _ hp ↦ (mem_estRCL.mp hp).1
/-- Every member of `estRCL` is a ready eligible pair. -/
theorem estRCL_subset_readyPairs (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) (α_grasp : ℝ) :
    estRCL I U compTime macReady queues hprec helig hU α_grasp ⊆ readyPairs I U :=
  (estRCL_subset_estEarliestPairs I U compTime macReady queues hprec helig hU α_grasp).trans
    (estEarliestPairs_subset_readyPairs I U compTime macReady hprec helig hU)

/-- Monotonicity of `estRCL` in the GRASP threshold parameter `α_grasp`. -/
theorem estRCL_mono_alpha {I : FJSInstance O F} {U : Finset O} {compTime : O → ℤ}
    {macReady : F → ℤ} {queues : F → List O} {hprec : I.prec.IsAcyclic}
    {helig : ∀ i : O, (I.eligible i).Nonempty} {hU : U.Nonempty} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    estRCL I U compTime macReady queues hprec helig hU α₁ ⊆
      estRCL I U compTime macReady queues hprec helig hU α₂ := by
  intro p hp
  rcases mem_estRCL.mp hp with ⟨hpE, hle⟩
  have hdiff : 0 ≤ (estMaxProc I U compTime macReady queues hprec helig hU : ℝ) -
      (estMinProc I U compTime macReady queues hprec helig hU : ℝ) :=
    sub_nonneg.mpr (Int.cast_le.mpr
      (estMinProc_le_estMaxProc I U compTime macReady queues hprec helig hU))
  exact mem_estRCL.mpr ⟨hpE, hle.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hα hdiff))⟩

/-- At `α_grasp = 0`, `estRCL` selects precisely the earliest-starting pairs with minimum effective
processing time `estMinProc`. -/
theorem mem_estRCL_zero_iff {I : FJSInstance O F} {U : Finset O} {compTime : O → ℤ}
    {macReady : F → ℤ} {queues : F → List O} {hprec : I.prec.IsAcyclic}
    {helig : ∀ i : O, (I.eligible i).Nonempty} {hU : U.Nonempty} {p : O × F} :
    p ∈ estRCL I U compTime macReady queues hprec helig hU 0 ↔
      p ∈ estEarliestPairs I U compTime macReady hprec helig hU ∧
        candProcTime I queues p = estMinProc I U compTime macReady queues hprec helig hU := by
  rw [mem_estRCL, zero_mul, add_zero, Int.cast_le]
  exact and_congr_right fun hpE ↦
    ⟨fun hle ↦ le_antisymm hle (Finset.inf'_le (candProcTime I queues) hpE), le_of_eq⟩

/-- At `α_grasp = 1`, `estRCL` coincides with the full set `estEarliestPairs`. -/
@[simp] theorem estRCL_one (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) :
    estRCL I U compTime macReady queues hprec helig hU 1 =
      estEarliestPairs I U compTime macReady hprec helig hU := by
  ext p
  rw [mem_estRCL, one_mul, add_sub_cancel, Int.cast_le]
  exact and_iff_left_of_imp fun hpE ↦ Finset.le_sup' (candProcTime I queues) hpE

/-- For every `0 ≤ α_grasp`, the restricted candidate list `estRCL` is nonempty. -/
theorem estRCL_nonempty (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) {α_grasp : ℝ}
    (hα : 0 ≤ α_grasp) :
    (estRCL I U compTime macReady queues hprec helig hU α_grasp).Nonempty := by
  obtain ⟨p, hpE, heq⟩ := Finset.exists_mem_eq_inf'
    (estEarliestPairs_nonempty I U compTime macReady hprec helig hU) (candProcTime I queues)
  exact ⟨p, estRCL_mono_alpha hα (mem_estRCL_zero_iff.mpr ⟨hpE, heq.symm⟩)⟩

end ESTCandidates

/-! ### Randomized earliest completion time (`ectRCL`) -/

section ECTCandidates

variable {O : Type u} {F : Type v} [Fintype O] [Fintype F]

/-- Minimum candidate completion time `c^min` across all ready eligible pairs `readyPairs I U`. -/
noncomputable def ectMinComp (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) : ℤ :=
  (readyPairs I U).inf' (readyPairs_nonempty hprec helig hU)
    (candCompTime I compTime macReady queues)
/-- Definitional unfolding of `ectMinComp`. -/
lemma ectMinComp_def (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ) (macReady : F → ℤ)
    (queues : F → List O) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hU : U.Nonempty) :
    ectMinComp I U compTime macReady queues hprec helig hU =
      (readyPairs I U).inf' (readyPairs_nonempty hprec helig hU)
        (candCompTime I compTime macReady queues) := rfl

/-- Maximum candidate completion time `c^max` across all ready eligible pairs `readyPairs I U`. -/
noncomputable def ectMaxComp (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) : ℤ :=
  (readyPairs I U).sup' (readyPairs_nonempty hprec helig hU)
    (candCompTime I compTime macReady queues)
/-- Definitional unfolding of `ectMaxComp`. -/
lemma ectMaxComp_def (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ) (macReady : F → ℤ)
    (queues : F → List O) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hU : U.Nonempty) :
    ectMaxComp I U compTime macReady queues hprec helig hU =
      (readyPairs I U).sup' (readyPairs_nonempty hprec helig hU)
        (candCompTime I compTime macReady queues) := rfl

/-- `ectMinComp` never exceeds `ectMaxComp`. -/
theorem ectMinComp_le_ectMaxComp (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) :
    ectMinComp I U compTime macReady queues hprec helig hU ≤
      ectMaxComp I U compTime macReady queues hprec helig hU := by
  obtain ⟨p, hp⟩ := readyPairs_nonempty hprec helig hU
  exact (Finset.inf'_le (candCompTime I compTime macReady queues) hp).trans
    (Finset.le_sup' (candCompTime I compTime macReady queues) hp)

/-- The minimum candidate completion time `ectMinComp` over all ready eligible pairs is at most the
earliest completion time `estMinStart + estMinProc` achievable among earliest-starting pairs. -/
theorem ectMinComp_le_estMinStart_add_estMinProc (I : FJSInstance O F) (U : Finset O)
    (compTime : O → ℤ) (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) :
    ectMinComp I U compTime macReady queues hprec helig hU ≤
      estMinStart I U compTime macReady hprec helig hU +
        estMinProc I U compTime macReady queues hprec helig hU := by
  obtain ⟨p, hpE, heq⟩ := Finset.exists_mem_eq_inf'
    (estEarliestPairs_nonempty I U compTime macReady hprec helig hU) (candProcTime I queues)
  rcases mem_estEarliestPairs.mp hpE with ⟨hpR, hstart⟩
  calc ectMinComp I U compTime macReady queues hprec helig hU
      ≤ candCompTime I compTime macReady queues p :=
        Finset.inf'_le (candCompTime I compTime macReady queues) hpR
    _ = estMinStart I U compTime macReady hprec helig hU +
          estMinProc I U compTime macReady queues hprec helig hU := by
        rw [candCompTime_def, hstart, ← heq, estMinProc_def]

/-- Restricted candidate list `ectRCL` for the randomized earliest completion time heuristic at
threshold parameter `α_grasp`, consisting of pairs `p ∈ readyPairs I U` satisfying
`(candCompTime I compTime macReady queues p : ℝ) ≤ c^min + α_grasp * (c^max - c^min)`. -/
noncomputable def ectRCL (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) (α_grasp : ℝ) :
    Finset (O × F) :=
  let cmin := ectMinComp I U compTime macReady queues hprec helig hU
  let cmax := ectMaxComp I U compTime macReady queues hprec helig hU
  have := Classical.decPred fun p : O × F ↦
    (candCompTime I compTime macReady queues p : ℝ) ≤
      (cmin : ℝ) + α_grasp * ((cmax : ℝ) - (cmin : ℝ))
  (readyPairs I U).filter fun p ↦
    (candCompTime I compTime macReady queues p : ℝ) ≤
      (cmin : ℝ) + α_grasp * ((cmax : ℝ) - (cmin : ℝ))
/-- Membership characterization for `ectRCL`. -/
@[simp, grind =] theorem mem_ectRCL {I : FJSInstance O F} {U : Finset O} {compTime : O → ℤ}
    {macReady : F → ℤ} {queues : F → List O} {hprec : I.prec.IsAcyclic}
    {helig : ∀ i : O, (I.eligible i).Nonempty} {hU : U.Nonempty} {α_grasp : ℝ} {p : O × F} :
    p ∈ ectRCL I U compTime macReady queues hprec helig hU α_grasp ↔
      p ∈ readyPairs I U ∧
        (candCompTime I compTime macReady queues p : ℝ) ≤
          (ectMinComp I U compTime macReady queues hprec helig hU : ℝ) +
            α_grasp * ((ectMaxComp I U compTime macReady queues hprec helig hU : ℝ) -
              (ectMinComp I U compTime macReady queues hprec helig hU : ℝ)) := by
  classical simp [ectRCL]
/-- Every member of `ectRCL` is a ready eligible pair. -/
theorem ectRCL_subset_readyPairs (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) (α_grasp : ℝ) :
    ectRCL I U compTime macReady queues hprec helig hU α_grasp ⊆ readyPairs I U :=
  fun _ hp ↦ (mem_ectRCL.mp hp).1

/-- Monotonicity of `ectRCL` in the GRASP threshold parameter `α_grasp`. -/
theorem ectRCL_mono_alpha {I : FJSInstance O F} {U : Finset O} {compTime : O → ℤ}
    {macReady : F → ℤ} {queues : F → List O} {hprec : I.prec.IsAcyclic}
    {helig : ∀ i : O, (I.eligible i).Nonempty} {hU : U.Nonempty} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    ectRCL I U compTime macReady queues hprec helig hU α₁ ⊆
      ectRCL I U compTime macReady queues hprec helig hU α₂ := by
  intro p hp
  rcases mem_ectRCL.mp hp with ⟨hpR, hle⟩
  have hdiff : 0 ≤ (ectMaxComp I U compTime macReady queues hprec helig hU : ℝ) -
      (ectMinComp I U compTime macReady queues hprec helig hU : ℝ) :=
    sub_nonneg.mpr (Int.cast_le.mpr
      (ectMinComp_le_ectMaxComp I U compTime macReady queues hprec helig hU))
  exact mem_ectRCL.mpr ⟨hpR, hle.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hα hdiff))⟩

/-- At `α_grasp = 0`, `ectRCL` selects precisely the ready eligible pairs attaining `ectMinComp`. -/
theorem mem_ectRCL_zero_iff {I : FJSInstance O F} {U : Finset O} {compTime : O → ℤ}
    {macReady : F → ℤ} {queues : F → List O} {hprec : I.prec.IsAcyclic}
    {helig : ∀ i : O, (I.eligible i).Nonempty} {hU : U.Nonempty} {p : O × F} :
    p ∈ ectRCL I U compTime macReady queues hprec helig hU 0 ↔
      p ∈ readyPairs I U ∧
        candCompTime I compTime macReady queues p =
          ectMinComp I U compTime macReady queues hprec helig hU := by
  rw [mem_ectRCL, zero_mul, add_zero, Int.cast_le]
  exact and_congr_right fun hpR ↦ ⟨fun hle ↦ le_antisymm hle
    (Finset.inf'_le (candCompTime I compTime macReady queues) hpR), le_of_eq⟩

/-- At `α_grasp = 1`, `ectRCL` coincides with the full set `readyPairs I U`. -/
@[simp] theorem ectRCL_one (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) :
    ectRCL I U compTime macReady queues hprec helig hU 1 = readyPairs I U := by
  ext p
  rw [mem_ectRCL, one_mul, add_sub_cancel, Int.cast_le]
  exact and_iff_left_of_imp fun hpR ↦
    Finset.le_sup' (candCompTime I compTime macReady queues) hpR

/-- For every `0 ≤ α_grasp`, the restricted candidate list `ectRCL` is nonempty. -/
theorem ectRCL_nonempty (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ)
    (macReady : F → ℤ) (queues : F → List O) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) {α_grasp : ℝ}
    (hα : 0 ≤ α_grasp) :
    (ectRCL I U compTime macReady queues hprec helig hU α_grasp).Nonempty := by
  obtain ⟨p, hpR, heq⟩ := Finset.exists_mem_eq_inf' (readyPairs_nonempty hprec helig hU)
    (candCompTime I compTime macReady queues)
  exact ⟨p, ectRCL_mono_alpha hα (mem_ectRCL_zero_iff.mpr ⟨hpR, heq.symm⟩)⟩

end ECTCandidates

/-! ### Constructive dispatch execution and schedule feasibility -/

section ConstructiveExecution

/-- Intermediate partial dispatch record maintained across iterations of the EST and ECT
constructive dispatching heuristics. -/
@[ext]
structure PartialDispatch (O : Type u) (F : Type v) where
  /-- Remaining unscheduled operations. -/
  unscheduled : Finset O
  /-- Operations scheduled so far in chronological dispatch order. -/
  scheduledOrder : List O
  /-- Current operation-to-machine assignment `f`. -/
  assign : O → F
  /-- Current ordered processing queues `Q_k` on each machine. -/
  queues : F → List O
  /-- Completion times `c_v` recorded upon dispatching operations. -/
  compTime : O → ℤ
  /-- Current machine availability instants `r^{mac}_k`. -/
  macReady : F → ℤ

variable {O : Type u} {F : Type v}

/-- Underlying `Schedule O F` extracted from `d : PartialDispatch O F`. -/
def PartialDispatch.toSchedule (d : PartialDispatch O F) : Schedule O F where
  assign := d.assign
  queues := d.queues
/-- Definitional unfolding of `PartialDispatch.toSchedule`. -/
lemma PartialDispatch.toSchedule_def (d : PartialDispatch O F) :
    d.toSchedule = ⟨d.assign, d.queues⟩ := rfl
/-- Machine assignment projection of `d.toSchedule`. -/
@[simp] theorem PartialDispatch.toSchedule_assign (d : PartialDispatch O F) :
    d.toSchedule.assign = d.assign := rfl
/-- Machine queue projection of `d.toSchedule`. -/
@[simp] theorem PartialDispatch.toSchedule_queues (d : PartialDispatch O F) :
    d.toSchedule.queues = d.queues := rfl

/-- Initial partial dispatch record before scheduling any operation: `unscheduled = Finset.univ`,
empty queues and dispatch order, zero release/completion times, and default eligible machine
assignments. -/
noncomputable def PartialDispatch.init [Fintype O] (I : FJSInstance O F)
    (helig : ∀ i : O, (I.eligible i).Nonempty) : PartialDispatch O F where
  unscheduled := Finset.univ
  scheduledOrder := []
  assign i := (helig i).choose
  queues _ := []
  compTime _ := 0
  macReady _ := 0

/-- Single-operation dispatch transition appending operation `p.1` at the end of machine queue
`p.2`, recording its completion time and machine availability, and removing `p.1` from
`d.unscheduled`. -/
noncomputable def PartialDispatch.dispatchStep [Fintype O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (d : PartialDispatch O F) (p : O × F) : PartialDispatch O F :=
  let c := candCompTime I d.compTime d.macReady d.queues p
  { unscheduled := d.unscheduled.erase p.1
    scheduledOrder := d.scheduledOrder ++ [p.1]
    assign := Function.update d.assign p.1 p.2
    queues := Function.update d.queues p.2 (d.queues p.2 ++ [p.1])
    compTime := Function.update d.compTime p.1 c
    macReady := Function.update d.macReady p.2 c }

private def DispatchInv (I : FJSInstance O F) (d : PartialDispatch O F) : Prop :=
  d.scheduledOrder.Nodup ∧
    (∀ i : O, i ∈ d.scheduledOrder ↔ i ∉ d.unscheduled) ∧
    (∀ i : O, d.assign i ∈ I.eligible i) ∧
    (∀ k : F, (d.queues k).Nodup) ∧
    (∀ (i : O) (k : F), i ∈ d.queues k ↔ i ∈ d.scheduledOrder ∧ d.assign i = k) ∧
    (∀ k : F, (d.queues k).Sublist d.scheduledOrder) ∧
    (∀ ⦃i j : O⦄, j ∈ d.scheduledOrder → I.prec.Adj i j → i ∈ d.scheduledOrder) ∧
    ∀ ⦃a b : ℕ⦄ (ha : a < d.scheduledOrder.length) (hb : b < d.scheduledOrder.length),
      I.prec.Adj d.scheduledOrder[a] d.scheduledOrder[b] → a < b

private lemma dispatchInv_init [Fintype O] (I : FJSInstance O F)
    (helig : ∀ i : O, (I.eligible i).Nonempty) :
    DispatchInv I (PartialDispatch.init I helig) :=
  ⟨List.nodup_nil,
    fun _ ↦ by simp [PartialDispatch.init],
    fun i ↦ (helig i).choose_spec,
    fun _ ↦ List.nodup_nil,
    fun _ _ ↦ by simp [PartialDispatch.init],
    fun _ ↦ List.nil_sublist [],
    fun _ _ hj ↦ (List.not_mem_nil hj).elim,
    fun _ _ ha ↦ (Nat.not_lt_zero _ ha).elim⟩

private lemma dispatchInv_dispatchStep [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {d : PartialDispatch O F} {p : O × F} (hprec : I.prec.IsAcyclic)
    (hd : DispatchInv I d) (hp : p ∈ readyPairs I d.unscheduled) :
    DispatchInv I (d.dispatchStep I p) := by
  rcases p with ⟨v, k⟩
  rcases hd with ⟨hnodup_ord, hmem_ord, helig_a, hnodup_q, hmem_q, hsub_q, hprec_cl, hprec_ord⟩
  rcases mem_readyPairs.mp hp with ⟨hv_ready, hk_elig⟩
  rcases mem_readyOps.mp hv_ready with ⟨hv_un, hv_pred⟩
  have hv_not_sched : v ∉ d.scheduledOrder := fun hv ↦ (hmem_ord v).mp hv hv_un
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [PartialDispatch.dispatchStep]
    refine List.nodup_append.mpr ⟨hnodup_ord, List.nodup_singleton v, ?_⟩
    intro x hx y hy hxy
    rcases List.mem_singleton.mp hy with rfl
    subst hxy; exact hv_not_sched hx
  · intro i
    simp only [PartialDispatch.dispatchStep, List.mem_append, List.mem_singleton,
      Finset.mem_erase, not_and]
    by_cases hiv : i = v
    · simp [hiv]
    · simp [hiv, hmem_ord i]
  · intro i
    simp only [PartialDispatch.dispatchStep]
    by_cases hiv : i = v
    · subst hiv; simp [hk_elig]
    · simp [hiv, helig_a i]
  · intro m
    simp only [PartialDispatch.dispatchStep]
    by_cases hmk : m = k
    · subst hmk; rw [Function.update_self]
      refine List.nodup_append.mpr ⟨hnodup_q m, List.nodup_singleton v, ?_⟩
      intro x hx y hy hxy
      rcases List.mem_singleton.mp hy with rfl
      subst hxy; exact hv_not_sched ((hmem_q x m).mp hx).1
    · rw [Function.update_of_ne hmk]; exact hnodup_q m
  · intro i m
    simp only [PartialDispatch.dispatchStep, List.mem_append, List.mem_singleton]
    by_cases hiv : i = v <;> by_cases hmk : m = k
    · subst hiv; subst hmk; simp
    · subst hiv
      have hnot : i ∉ d.queues m := fun him ↦ hv_not_sched ((hmem_q i m).mp him).1
      simp [Function.update_of_ne hmk, hnot, Ne.symm hmk]
    · subst hmk
      simp [Function.update_self, hiv, hmem_q i m]
    · simp [Function.update_of_ne hmk, hiv, hmem_q i m]
  · intro m
    simp only [PartialDispatch.dispatchStep]
    by_cases hmk : m = k
    · subst hmk; rw [Function.update_self]
      exact (hsub_q m).append (List.Sublist.refl [v])
    · rw [Function.update_of_ne hmk]
      exact (hsub_q m).trans (List.sublist_append_left d.scheduledOrder [v])
  · intro i j hj hadj
    simp only [PartialDispatch.dispatchStep, List.mem_append, List.mem_singleton] at hj ⊢
    rcases hj with hjL | rfl
    · exact .inl (hprec_cl hjL hadj)
    · exact .inl ((hmem_ord i).mpr fun hi_un ↦ hv_pred i hi_un hadj)
  · intro a b ha hb hadj
    simp only [PartialDispatch.dispatchStep, List.length_append, List.length_singleton] at ha hb
    simp only [PartialDispatch.dispatchStep] at hadj
    let n := d.scheduledOrder.length
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with ha_lt | rfl
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hb_lt | rfl
      · rw [List.getElem_append_left ha_lt, List.getElem_append_left hb_lt] at hadj
        exact hprec_ord ha_lt hb_lt hadj
      · exact ha_lt
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hb_lt | rfl
      · rw [List.getElem_append_right (le_refl n), List.getElem_append_left hb_lt] at hadj
        simp only [List.getElem_singleton] at hadj
        exact (hv_not_sched (hprec_cl (List.getElem_mem hb_lt) hadj)).elim
      · rw [List.getElem_append_right (le_refl n)] at hadj
        simp only [List.getElem_singleton] at hadj
        exact (hprec.isLoopless.not_adj_self v hadj).elim

private lemma sublist_exists_order {α : Type*} {q L : List α} (hsub : q.Sublist L)
    {u v : ℕ} (hu : u < q.length) (hv : v < q.length) (huv : u < v) :
    ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j ∧ L[i] = q[u] ∧ L[j] = q[v] := by
  induction hsub generalizing u v with
  | slnil => exact (Nat.not_lt_zero u hu).elim
  | @cons l₁ l₂ x hsub' ih =>
    obtain ⟨i, j, hi, hj, hij, hli, hlj⟩ := ih hu hv huv
    exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, Nat.succ_lt_succ hij, hli, hlj⟩
  | @cons_cons l₁ l₂ x hsub' ih =>
    rcases Nat.eq_zero_or_pos u with rfl | hu_pos
    · obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp huv)
      have hv' : v' < l₁.length := Nat.lt_of_succ_lt_succ hv
      have hmem : l₁[v'] ∈ l₂ := hsub'.subset (List.getElem_mem hv')
      obtain ⟨j, hj, hlj⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨0, j + 1, Nat.succ_pos _, Nat.succ_lt_succ hj, Nat.succ_pos _, rfl, hlj⟩
    · obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hu_pos)
      obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hu_pos.trans huv))
      obtain ⟨i, j, hi, hj, hij, hli, hlj⟩ :=
        ih (Nat.lt_of_succ_lt_succ hu) (Nat.lt_of_succ_lt_succ hv) (Nat.lt_of_succ_lt_succ huv)
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, Nat.succ_lt_succ hij,
        hli, hlj⟩

private lemma isTopologicalOrder_of_dispatchInv {I : FJSInstance O F} {d : PartialDispatch O F}
    (hd : DispatchInv I d) (hempty : d.unscheduled = ∅) :
    (d.toSchedule.digraph I).IsTopologicalOrder (chainNodes d.scheduledOrder) := by
  rcases hd with ⟨hnodup_ord, hmem_ord, -, -, -, hsub_q, -, hprec_ord⟩
  have hall : ∀ i : O, i ∈ d.scheduledOrder :=
    fun i ↦ (hmem_ord i).mpr (by simp [hempty])
  refine ⟨nodup_chainNodes hnodup_ord, ?_, ?_⟩
  · intro u
    rcases eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨i, rfl⟩
    · simp [chainNodes_def]
    · simp [chainNodes_def]
    · exact mem_chainNodes_inr.mpr (hall i)
  · intro a b ha hb hadj
    have hlen : (chainNodes d.scheduledOrder).length = d.scheduledOrder.length + 2 :=
      length_chainNodes d.scheduledOrder
    have hzero : (chainNodes d.scheduledOrder)[0]'(by omega) = sourceNode := by
      simp [chainNodes_def]
    have hlast :
        (chainNodes d.scheduledOrder)[d.scheduledOrder.length + 1]'(by omega) = sinkNode := by
      simp [chainNodes_def, List.getElem_append_right]
    have htask : ∀ {k : ℕ} (hk : k < d.scheduledOrder.length),
        (chainNodes d.scheduledOrder)[k + 1]'(by omega) = Sum.inr d.scheduledOrder[k] :=
      fun hk ↦ by
        simp only [chainNodes_def, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp [hk])]; simp
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · rw [hzero] at hadj
      exact (isSource_sourceNode_solutionDigraph I.prec d.queues _ hadj).elim
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · exact hb_pos
    by_cases ha_last : a = d.scheduledOrder.length + 1
    · subst ha_last; rw [hlast] at hadj
      exact (isSink_sinkNode_solutionDigraph I.prec d.queues _ hadj).elim
    by_cases hb_last : b = d.scheduledOrder.length + 1
    · omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ha_pos)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hb_pos)
    have hi : i < d.scheduledOrder.length := by omega
    have hj : j < d.scheduledOrder.length := by omega
    rw [htask hi, htask hj, Schedule.digraph_adj] at hadj
    rcases hadj with hbase | hmac
    · exact Nat.succ_lt_succ (hprec_ord hi hj ((baseDigraph_adj_inr_inr I.prec _ _).mp hbase))
    · obtain ⟨k, hcons⟩ := (machineDigraph_adj_inr_inr d.queues _ _).mp hmac
      obtain ⟨idx, hidx, h1, h2⟩ := isConsecutiveIn_iff_getElem.mp hcons
      obtain ⟨i', j', _, _, hij', hli', hlj'⟩ :=
        sublist_exists_order (hsub_q k) (Nat.lt_succ_self idx |>.trans hidx) hidx
          (Nat.lt_succ_self idx)
      have hia : i' = i := hnodup_ord.getElem_inj_iff.mp (hli'.trans h1)
      have hjb : j' = j := hnodup_ord.getElem_inj_iff.mp (hlj'.trans h2)
      omega

private lemma isFeasible_of_dispatchInv {I : FJSInstance O F} {d : PartialDispatch O F}
    (hd : DispatchInv I d) (hempty : d.unscheduled = ∅) :
    d.toSchedule.IsFeasible I := by
  have htopo := isTopologicalOrder_of_dispatchInv hd hempty
  rcases hd with ⟨-, hmem_ord, helig_a, hnodup_q, hmem_q, -, -, -⟩
  have hall : ∀ i : O, i ∈ d.scheduledOrder :=
    fun i ↦ (hmem_ord i).mpr (by simp [hempty])
  refine ⟨helig_a, ⟨hnodup_q, fun i k ↦ ?_⟩, htopo.isAcyclic⟩
  simpa [hall i] using hmem_q i k

private noncomputable def readyDispatchIter [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (candSet : ∀ d : PartialDispatch O F, d.unscheduled.Nonempty → Finset (O × F))
    (hcand_ne : ∀ (d : PartialDispatch O F) (hU : d.unscheduled.Nonempty), (candSet d hU).Nonempty)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) : ℕ → PartialDispatch O F
  | 0 => PartialDispatch.init I helig
  | t + 1 =>
    let d := readyDispatchIter I helig candSet hcand_ne choice t
    if hU : d.unscheduled.Nonempty then
      d.dispatchStep I (choice t (candSet d hU) (hcand_ne d hU)).1
    else d

private lemma readyDispatchIter_inv_and_card [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (candSet : ∀ d : PartialDispatch O F, d.unscheduled.Nonempty → Finset (O × F))
    (hcand_sub : ∀ (d : PartialDispatch O F) (hU : d.unscheduled.Nonempty),
      candSet d hU ⊆ readyPairs I d.unscheduled)
    (hcand_ne : ∀ (d : PartialDispatch O F) (hU : d.unscheduled.Nonempty), (candSet d hU).Nonempty)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) (t : ℕ) :
    DispatchInv I (readyDispatchIter I helig candSet hcand_ne choice t) ∧
      (readyDispatchIter I helig candSet hcand_ne choice t).unscheduled.card =
        Fintype.card O - t := by
  induction t with
  | zero =>
    exact ⟨dispatchInv_init I helig, by simp [readyDispatchIter, PartialDispatch.init]⟩
  | succ t ih =>
    rcases ih with ⟨hinv, hcard⟩
    set d := readyDispatchIter I helig candSet hcand_ne choice t
    change DispatchInv I (if hU : d.unscheduled.Nonempty then
        d.dispatchStep I (choice t (candSet d hU) (hcand_ne d hU)).1 else d) ∧
      (if hU : d.unscheduled.Nonempty then
        d.dispatchStep I (choice t (candSet d hU) (hcand_ne d hU)).1 else d).unscheduled.card =
        Fintype.card O - (t + 1)
    by_cases hU : d.unscheduled.Nonempty
    · simp only [hU, ↓reduceDIte]
      have hsel : (choice t (candSet d hU) (hcand_ne d hU)).1 ∈ readyPairs I d.unscheduled :=
        hcand_sub d hU (choice t (candSet d hU) (hcand_ne d hU)).2
      have hv_mem : (choice t (candSet d hU) (hcand_ne d hU)).1.1 ∈ d.unscheduled :=
        (mem_readyOps.mp (mem_readyPairs.mp hsel).1).1
      refine ⟨dispatchInv_dispatchStep hprec hinv hsel, ?_⟩
      change (d.unscheduled.erase (choice t (candSet d hU) (hcand_ne d hU)).1.1).card =
        Fintype.card O - (t + 1)
      rw [Finset.card_erase_of_mem hv_mem]
      omega
    · simp only [hU, ↓reduceDIte]
      have hempty : d.unscheduled = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      have hzero : d.unscheduled.card = 0 := by simp [hempty]
      exact ⟨hinv, by omega⟩

/-- Single iteration of the randomized earliest starting time heuristic (`RandomizedEST`) at step
`t`, leaving `d` unchanged once all operations have been scheduled. -/
noncomputable def estDispatchStep [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L})
    (t : ℕ) (d : PartialDispatch O F) : PartialDispatch O F :=
  if hU : d.unscheduled.Nonempty then
    let L := estRCL I d.unscheduled d.compTime d.macReady d.queues hprec helig hU α_grasp
    let p := choice t L
      (estRCL_nonempty I d.unscheduled d.compTime d.macReady d.queues hprec helig hU hα)
    d.dispatchStep I p.1
  else d

/-- `t`-step partial dispatch state of `RandomizedEST` starting from `PartialDispatch.init`. -/
noncomputable def estDispatchIter [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) : ℕ → PartialDispatch O F
  | 0 => PartialDispatch.init I helig
  | t + 1 => estDispatchStep I hprec helig α_grasp hα choice t
      (estDispatchIter I hprec helig α_grasp hα choice t)

/-- Completed `Fintype.card O`-step dispatch state of `RandomizedEST`. -/
noncomputable def estFullDispatch [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) : PartialDispatch O F :=
  estDispatchIter I hprec helig α_grasp hα choice (Fintype.card O)

/-- Schedule constructed by the randomized earliest starting time heuristic (`RandomizedEST`) with
GRASP threshold `α_grasp ≥ 0` and step-indexed candidate selector `choice`. -/
noncomputable def randomizedEST [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) : Schedule O F :=
  (estFullDispatch I hprec helig α_grasp hα choice).toSchedule
/-- Definitional unfolding of `randomizedEST`. -/
lemma randomizedEST_def [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) :
    randomizedEST I hprec helig α_grasp hα choice =
      (estFullDispatch I hprec helig α_grasp hα choice).toSchedule := rfl

/-- Deterministic earliest starting time heuristic (`EST`), corresponding to `randomizedEST` at
`α_grasp = 0` with classical tie-breaking. -/
noncomputable def deterministicEST [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty) :
    Schedule O F :=
  randomizedEST I hprec helig 0 le_rfl fun _ _ hL ↦ ⟨hL.choose, hL.choose_spec⟩
/-- Definitional unfolding of `deterministicEST`. -/
lemma deterministicEST_def [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty) :
    deterministicEST I hprec helig =
      randomizedEST I hprec helig 0 le_rfl fun _ _ hL ↦ ⟨hL.choose, hL.choose_spec⟩ := rfl

private lemma estDispatchIter_eq_readyDispatchIter [Fintype O] [Fintype F] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) (t : ℕ) :
    estDispatchIter I hprec helig α_grasp hα choice t =
      readyDispatchIter I helig
        (fun d hU ↦ estRCL I d.unscheduled d.compTime d.macReady d.queues hprec helig hU α_grasp)
        (fun d hU ↦ estRCL_nonempty I d.unscheduled d.compTime d.macReady d.queues hprec helig hU
          hα) choice t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [estDispatchIter, readyDispatchIter]; rw [ih]; rfl

/-- After `Fintype.card O` steps of `RandomizedEST`, the unscheduled operation set is empty. -/
@[simp] theorem unscheduled_estFullDispatch [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) :
    (estFullDispatch I hprec helig α_grasp hα choice).unscheduled = ∅ := by
  have h := (readyDispatchIter_inv_and_card hprec helig
    (fun d hU ↦ estRCL I d.unscheduled d.compTime d.macReady d.queues hprec helig hU α_grasp)
    (fun d hU ↦ estRCL_subset_readyPairs I d.unscheduled d.compTime d.macReady d.queues hprec
      helig hU α_grasp)
    (fun d hU ↦ estRCL_nonempty I d.unscheduled d.compTime d.macReady d.queues hprec helig hU hα)
    choice (Fintype.card O)).2
  rw [← estDispatchIter_eq_readyDispatchIter I hprec helig α_grasp hα choice (Fintype.card O),
    Nat.sub_self] at h
  exact Finset.card_eq_zero.mp h

/-- The chronological dispatch sequence `chainNodes (estFullDispatch ...).scheduledOrder` is a
topological ordering of the `randomizedEST` solution digraph. -/
theorem isTopologicalOrder_estFullDispatch [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) :
    ((randomizedEST I hprec helig α_grasp hα choice).digraph I).IsTopologicalOrder
      (chainNodes (estFullDispatch I hprec helig α_grasp hα choice).scheduledOrder) := by
  have hinv := (readyDispatchIter_inv_and_card hprec helig
    (fun d hU ↦ estRCL I d.unscheduled d.compTime d.macReady d.queues hprec helig hU α_grasp)
    (fun d hU ↦ estRCL_subset_readyPairs I d.unscheduled d.compTime d.macReady d.queues hprec
      helig hU α_grasp)
    (fun d hU ↦ estRCL_nonempty I d.unscheduled d.compTime d.macReady d.queues hprec helig hU hα)
    choice (Fintype.card O)).1
  rw [← estDispatchIter_eq_readyDispatchIter I hprec helig α_grasp hα choice
    (Fintype.card O)] at hinv
  exact isTopologicalOrder_of_dispatchInv hinv
    (unscheduled_estFullDispatch I hprec helig α_grasp hα choice)

/-- **Feasibility of `RandomizedEST`**: for every finite instance with acyclic precedences and
nonempty eligible machine sets, every GRASP parameter `0 ≤ α_grasp`, and every step-indexed
candidate selector `choice`, `randomizedEST` produces a feasible schedule. -/
theorem isFeasible_randomizedEST [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) :
    (randomizedEST I hprec helig α_grasp hα choice).IsFeasible I := by
  have hinv := (readyDispatchIter_inv_and_card hprec helig
    (fun d hU ↦ estRCL I d.unscheduled d.compTime d.macReady d.queues hprec helig hU α_grasp)
    (fun d hU ↦ estRCL_subset_readyPairs I d.unscheduled d.compTime d.macReady d.queues hprec
      helig hU α_grasp)
    (fun d hU ↦ estRCL_nonempty I d.unscheduled d.compTime d.macReady d.queues hprec helig hU hα)
    choice (Fintype.card O)).1
  rw [← estDispatchIter_eq_readyDispatchIter I hprec helig α_grasp hα choice
    (Fintype.card O)] at hinv
  exact isFeasible_of_dispatchInv hinv (unscheduled_estFullDispatch I hprec helig α_grasp hα choice)

/-- **Feasibility of `deterministicEST`**: `deterministicEST` produces a feasible schedule on every
finite instance with acyclic precedences and nonempty eligible machine sets. -/
theorem isFeasible_deterministicEST [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty) :
    (deterministicEST I hprec helig).IsFeasible I :=
  isFeasible_randomizedEST I hprec helig 0 le_rfl _

/-- Single iteration of the randomized earliest completion time heuristic (`RandomizedECT`) at step
`t`, leaving `d` unchanged once all operations have been scheduled. -/
noncomputable def ectDispatchStep [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L})
    (t : ℕ) (d : PartialDispatch O F) : PartialDispatch O F :=
  if hU : d.unscheduled.Nonempty then
    let L := ectRCL I d.unscheduled d.compTime d.macReady d.queues hprec helig hU α_grasp
    let p := choice t L
      (ectRCL_nonempty I d.unscheduled d.compTime d.macReady d.queues hprec helig hU hα)
    d.dispatchStep I p.1
  else d

/-- `t`-step partial dispatch state of `RandomizedECT` starting from `PartialDispatch.init`. -/
noncomputable def ectDispatchIter [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) : ℕ → PartialDispatch O F
  | 0 => PartialDispatch.init I helig
  | t + 1 => ectDispatchStep I hprec helig α_grasp hα choice t
      (ectDispatchIter I hprec helig α_grasp hα choice t)

/-- Completed `Fintype.card O`-step dispatch state of `RandomizedECT`. -/
noncomputable def ectFullDispatch [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) : PartialDispatch O F :=
  ectDispatchIter I hprec helig α_grasp hα choice (Fintype.card O)

/-- Schedule constructed by the randomized earliest completion time heuristic (`RandomizedECT`)
with GRASP threshold `α_grasp ≥ 0` and step-indexed candidate selector `choice`. -/
noncomputable def randomizedECT [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) : Schedule O F :=
  (ectFullDispatch I hprec helig α_grasp hα choice).toSchedule
/-- Definitional unfolding of `randomizedECT`. -/
lemma randomizedECT_def [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) :
    randomizedECT I hprec helig α_grasp hα choice =
      (ectFullDispatch I hprec helig α_grasp hα choice).toSchedule := rfl

/-- Deterministic earliest completion time heuristic (`ECT`), corresponding to `randomizedECT` at
`α_grasp = 0` with classical tie-breaking. -/
noncomputable def deterministicECT [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty) :
    Schedule O F :=
  randomizedECT I hprec helig 0 le_rfl fun _ _ hL ↦ ⟨hL.choose, hL.choose_spec⟩
/-- Definitional unfolding of `deterministicECT`. -/
lemma deterministicECT_def [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty) :
    deterministicECT I hprec helig =
      randomizedECT I hprec helig 0 le_rfl fun _ _ hL ↦ ⟨hL.choose, hL.choose_spec⟩ := rfl

private lemma ectDispatchIter_eq_readyDispatchIter [Fintype O] [Fintype F] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) (t : ℕ) :
    ectDispatchIter I hprec helig α_grasp hα choice t =
      readyDispatchIter I helig
        (fun d hU ↦ ectRCL I d.unscheduled d.compTime d.macReady d.queues hprec helig hU α_grasp)
        (fun d hU ↦ ectRCL_nonempty I d.unscheduled d.compTime d.macReady d.queues hprec helig hU
          hα) choice t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [ectDispatchIter, readyDispatchIter]; rw [ih]; rfl

/-- After `Fintype.card O` steps of `RandomizedECT`, the unscheduled operation set is empty. -/
@[simp] theorem unscheduled_ectFullDispatch [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) :
    (ectFullDispatch I hprec helig α_grasp hα choice).unscheduled = ∅ := by
  have h := (readyDispatchIter_inv_and_card hprec helig
    (fun d hU ↦ ectRCL I d.unscheduled d.compTime d.macReady d.queues hprec helig hU α_grasp)
    (fun d hU ↦ ectRCL_subset_readyPairs I d.unscheduled d.compTime d.macReady d.queues hprec
      helig hU α_grasp)
    (fun d hU ↦ ectRCL_nonempty I d.unscheduled d.compTime d.macReady d.queues hprec helig hU hα)
    choice (Fintype.card O)).2
  rw [← ectDispatchIter_eq_readyDispatchIter I hprec helig α_grasp hα choice (Fintype.card O),
    Nat.sub_self] at h
  exact Finset.card_eq_zero.mp h

/-- The chronological dispatch sequence `chainNodes (ectFullDispatch ...).scheduledOrder` is a
topological ordering of the `randomizedECT` solution digraph. -/
theorem isTopologicalOrder_ectFullDispatch [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) :
    ((randomizedECT I hprec helig α_grasp hα choice).digraph I).IsTopologicalOrder
      (chainNodes (ectFullDispatch I hprec helig α_grasp hα choice).scheduledOrder) := by
  have hinv := (readyDispatchIter_inv_and_card hprec helig
    (fun d hU ↦ ectRCL I d.unscheduled d.compTime d.macReady d.queues hprec helig hU α_grasp)
    (fun d hU ↦ ectRCL_subset_readyPairs I d.unscheduled d.compTime d.macReady d.queues hprec
      helig hU α_grasp)
    (fun d hU ↦ ectRCL_nonempty I d.unscheduled d.compTime d.macReady d.queues hprec helig hU hα)
    choice (Fintype.card O)).1
  rw [← ectDispatchIter_eq_readyDispatchIter I hprec helig α_grasp hα choice
    (Fintype.card O)] at hinv
  exact isTopologicalOrder_of_dispatchInv hinv
    (unscheduled_ectFullDispatch I hprec helig α_grasp hα choice)

/-- **Feasibility of `RandomizedECT`**: for every finite instance with acyclic precedences and
nonempty eligible machine sets, every GRASP parameter `0 ≤ α_grasp`, and every step-indexed
candidate selector `choice`, `randomizedECT` produces a feasible schedule. -/
theorem isFeasible_randomizedECT [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (choice : ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}) :
    (randomizedECT I hprec helig α_grasp hα choice).IsFeasible I := by
  have hinv := (readyDispatchIter_inv_and_card hprec helig
    (fun d hU ↦ ectRCL I d.unscheduled d.compTime d.macReady d.queues hprec helig hU α_grasp)
    (fun d hU ↦ ectRCL_subset_readyPairs I d.unscheduled d.compTime d.macReady d.queues hprec
      helig hU α_grasp)
    (fun d hU ↦ ectRCL_nonempty I d.unscheduled d.compTime d.macReady d.queues hprec helig hU hα)
    choice (Fintype.card O)).1
  rw [← ectDispatchIter_eq_readyDispatchIter I hprec helig α_grasp hα choice
    (Fintype.card O)] at hinv
  exact isFeasible_of_dispatchInv hinv (unscheduled_ectFullDispatch I hprec helig α_grasp hα choice)

/-- **Feasibility of `deterministicECT`**: `deterministicECT` produces a feasible schedule on every
finite instance with acyclic precedences and nonempty eligible machine sets. -/
theorem isFeasible_deterministicECT [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty) :
    (deterministicECT I hprec helig).IsFeasible I :=
  isFeasible_randomizedECT I hprec helig 0 le_rfl _

/-- Every finite FJS-SF-LE instance with acyclic precedences and nonempty eligible machine sets
admits at least one feasible schedule. -/
theorem exists_isFeasible_schedule [Finite O] [Finite F] {I : FJSInstance O F}
    (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty) :
    ∃ S : Schedule O F, S.IsFeasible I := by
  classical
  cases nonempty_fintype O
  cases nonempty_fintype F
  exact ⟨deterministicEST I hprec helig, isFeasible_deterministicEST I hprec helig⟩

/-- Every well-formed finite FJS-SF-LE instance possesses at least one feasible schedule. -/
theorem FJSInstance.IsWellFormed.exists_isFeasible [Finite O] [Finite F] {I : FJSInstance O F}
    (hI : I.IsWellFormed) : ∃ S : Schedule O F, S.IsFeasible I :=
  exists_isFeasible_schedule hI.prec_isAcyclic hI.eligible_nonempty

end ConstructiveExecution

/-! ### Concrete non-vacuity witness on a 3-operation precedence DAG -/

section NonVacuity

/-- Concrete 3-operation, 2-machine FJS-SF-LE instance with precedence arc `0 → 2` and positive
learning rate `1`. -/
def exampleDAGInstance : FJSInstance (Fin 3) (Fin 2) where
  eligible _ := Set.univ
  procTime i k := if i = 0 then (if k = 0 then 2 else 5)
    else if i = 1 then (if k = 0 then 3 else 1)
    else (if k = 0 then 4 else 2)
  prec := { Adj i j := i = 0 ∧ j = 2 }
  learningRate := 1

/-- `exampleDAGInstance` is a well-formed FJS-SF-LE instance. -/
theorem isWellFormed_exampleDAGInstance : exampleDAGInstance.IsWellFormed := by
  have hacyc : exampleDAGInstance.prec.IsAcyclic := by
    intro v hvv
    have htr : ∀ {a b : Fin 3}, TransGen exampleDAGInstance.prec.Adj a b → a = 0 ∧ b = 2 := by
      intro a b ht
      induction ht with
      | single hadj => exact hadj
      | tail _ hadj ih => exact absurd hadj.1 (by rw [ih.2]; decide)
    rcases htr hvv with ⟨rfl, h⟩
    exact absurd h (by decide)
  refine ⟨hacyc, by norm_num [exampleDAGInstance], fun _ ↦ ⟨0, trivial⟩, fun i k _ ↦ ?_⟩
  dsimp only [exampleDAGInstance]; split_ifs <;> norm_num

/-- On `exampleDAGInstance`, operations `0` and `1` are initially ready while `2` is blocked by
`0 → 2`, and both `deterministicEST` and `deterministicECT` construct feasible schedules. -/
theorem readyOps_and_isFeasible_exampleDAGInstance :
    (0 : Fin 3) ∈ readyOps exampleDAGInstance Finset.univ ∧
      (1 : Fin 3) ∈ readyOps exampleDAGInstance Finset.univ ∧
      (2 : Fin 3) ∉ readyOps exampleDAGInstance Finset.univ ∧
      (deterministicEST exampleDAGInstance isWellFormed_exampleDAGInstance.prec_isAcyclic
        isWellFormed_exampleDAGInstance.eligible_nonempty).IsFeasible exampleDAGInstance ∧
      (deterministicECT exampleDAGInstance isWellFormed_exampleDAGInstance.prec_isAcyclic
        isWellFormed_exampleDAGInstance.eligible_nonempty).IsFeasible exampleDAGInstance := by
  refine ⟨?_, ?_, ?_, isFeasible_deterministicEST _ _ _, isFeasible_deterministicECT _ _ _⟩
  · rw [mem_readyOps]; refine ⟨Finset.mem_univ _, fun _ _ hadj ↦ ?_⟩
    exact absurd hadj.2 (by decide)
  · rw [mem_readyOps]; refine ⟨Finset.mem_univ _, fun _ _ hadj ↦ ?_⟩
    exact absurd hadj.2 (by decide)
  · rw [mem_readyOps]; rintro ⟨_, h⟩
    exact h 0 (Finset.mem_univ 0) ⟨rfl, rfl⟩

/-- Unscheduled operation release time in `WithTop ℤ`, equal to
`(opReleaseTime I compTime v : WithTop ℤ)` when `v ∈ readyOps I U` and retaining the initial
sentinel `⊤` otherwise. -/
noncomputable def unguardedOpReleaseTime {O : Type u} {F : Type v} [Fintype O]
    (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ) (v : O) : WithTop ℤ :=
  have := Classical.propDecidable (v ∈ readyOps I U)
  if v ∈ readyOps I U then (opReleaseTime I compTime v : WithTop ℤ) else ⊤
/-- Definitional unfolding of `unguardedOpReleaseTime`. -/
lemma unguardedOpReleaseTime_def {O : Type u} {F : Type v} [Fintype O]
    (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ) (v : O) :
    unguardedOpReleaseTime I U compTime v =
      @ite (WithTop ℤ) (v ∈ readyOps I U) (Classical.propDecidable _)
        (opReleaseTime I compTime v : WithTop ℤ) ⊤ := rfl
/-- When `v ∈ readyOps I U`, `unguardedOpReleaseTime` coerces `opReleaseTime`. -/
@[simp] theorem unguardedOpReleaseTime_of_mem_readyOps {O : Type u} {F : Type v} [Fintype O]
    {I : FJSInstance O F} {U : Finset O} (compTime : O → ℤ) {v : O} (hv : v ∈ readyOps I U) :
    unguardedOpReleaseTime I U compTime v = (opReleaseTime I compTime v : WithTop ℤ) := by
  simp [unguardedOpReleaseTime_def, hv]
/-- When `v ∉ readyOps I U`, `unguardedOpReleaseTime` retains the sentinel `⊤`. -/
@[simp] theorem unguardedOpReleaseTime_of_notMem_readyOps {O : Type u} {F : Type v} [Fintype O]
    {I : FJSInstance O F} {U : Finset O} (compTime : O → ℤ) {v : O} (hv : v ∉ readyOps I U) :
    unguardedOpReleaseTime I U compTime v = ⊤ := by
  simp [unguardedOpReleaseTime_def, hv]

/-- Literal unguarded candidate completion time
`max (unguardedOpReleaseTime I U compTime p.1) (macReady p.2) + candProcTime I queues p` in
`WithTop ℤ`, coinciding with `candCompTime` when `p.1 ∈ readyOps I U` and evaluating to `⊤` when
`p.1 ∉ readyOps I U`. -/
noncomputable def unguardedCandCompTime {O : Type u} {F : Type v} [Fintype O]
    (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ) (macReady : F → ℤ)
    (queues : F → List O) (p : O × F) : WithTop ℤ :=
  max (unguardedOpReleaseTime I U compTime p.1) (macReady p.2 : WithTop ℤ) +
    (candProcTime I queues p : WithTop ℤ)
/-- Definitional unfolding of `unguardedCandCompTime`. -/
lemma unguardedCandCompTime_def {O : Type u} {F : Type v} [Fintype O]
    (I : FJSInstance O F) (U : Finset O) (compTime : O → ℤ) (macReady : F → ℤ)
    (queues : F → List O) (p : O × F) :
    unguardedCandCompTime I U compTime macReady queues p =
      max (unguardedOpReleaseTime I U compTime p.1) (macReady p.2 : WithTop ℤ) +
        (candProcTime I queues p : WithTop ℤ) := rfl
/-- When `p.1 ∈ readyOps I U`, `unguardedCandCompTime` coerces `candCompTime`. -/
@[simp] theorem unguardedCandCompTime_of_mem_readyOps {O : Type u} {F : Type v} [Fintype O]
    {I : FJSInstance O F} {U : Finset O} (compTime : O → ℤ) (macReady : F → ℤ)
    (queues : F → List O) {p : O × F} (hp : p.1 ∈ readyOps I U) :
    unguardedCandCompTime I U compTime macReady queues p =
      (candCompTime I compTime macReady queues p : WithTop ℤ) := by
  rw [unguardedCandCompTime_def, unguardedOpReleaseTime_of_mem_readyOps compTime hp,
    ← WithTop.coe_max, ← WithTop.coe_add, ← candStartTime_def, ← candCompTime_def]
/-- When `p.1 ∉ readyOps I U`, `unguardedCandCompTime` evaluates to `⊤`. -/
@[simp] theorem unguardedCandCompTime_of_notMem_readyOps {O : Type u} {F : Type v} [Fintype O]
    {I : FJSInstance O F} {U : Finset O} (compTime : O → ℤ) (macReady : F → ℤ)
    (queues : F → List O) {p : O × F} (hp : p.1 ∉ readyOps I U) :
    unguardedCandCompTime I U compTime macReady queues p = ⊤ := by
  simp [unguardedCandCompTime_def, hp]

/-- Eligible operation-machine pairs `{(v, k) | v ∈ U ∧ k ∈ I.eligible v}` across all unscheduled
operations `v ∈ U`, without restricting `v` to `readyOps I U`. -/
noncomputable def unscheduledPairs {O : Type u} {F : Type v} [Fintype F]
    (I : FJSInstance O F) (U : Finset O) : Finset (O × F) :=
  have := Classical.decPred fun p : O × F ↦ p.2 ∈ I.eligible p.1
  (U ×ˢ Finset.univ).filter fun p ↦ p.2 ∈ I.eligible p.1
/-- Definitional unfolding of `unscheduledPairs`. -/
lemma unscheduledPairs_def {O : Type u} {F : Type v} [Fintype F]
    (I : FJSInstance O F) (U : Finset O) :
    unscheduledPairs I U =
      @Finset.filter (O × F) (fun p ↦ p.2 ∈ I.eligible p.1) (Classical.decPred _)
        (U ×ˢ Finset.univ) := rfl
/-- Membership characterization for `unscheduledPairs I U`. -/
@[simp, grind =] theorem mem_unscheduledPairs {O : Type u} {F : Type v} [Fintype F]
    {I : FJSInstance O F} {U : Finset O} {p : O × F} :
    p ∈ unscheduledPairs I U ↔ p.1 ∈ U ∧ p.2 ∈ I.eligible p.1 := by
  classical simp [unscheduledPairs_def]

/-- Whenever every operation has at least one eligible machine and `U` is nonempty,
`unscheduledPairs I U` is nonempty. -/
theorem unscheduledPairs_nonempty {O : Type u} {F : Type v} [Fintype F] {I : FJSInstance O F}
    {U : Finset O} (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty) :
    (unscheduledPairs I U).Nonempty := by
  obtain ⟨v, hv⟩ := hU
  obtain ⟨k, hk⟩ := helig v
  exact ⟨(v, k), mem_unscheduledPairs.mpr ⟨hv, hk⟩⟩

/-- Whenever some unscheduled operation `v ∈ U` is blocked by an unscheduled precedence predecessor
(`v ∉ readyOps I U`), the supremum of `unguardedCandCompTime` across all unscheduled eligible pairs
`unscheduledPairs I U` equals `⊤`. -/
theorem sup'_unscheduledPairs_unguardedCandCompTime_eq_top {O : Type u} {F : Type v}
    [Fintype O] [Fintype F] {I : FJSInstance O F} {U : Finset O}
    (compTime : O → ℤ) (macReady : F → ℤ) (queues : F → List O)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (hU : U.Nonempty)
    {v : O} (hvU : v ∈ U) (hvN : v ∉ readyOps I U) :
    (unscheduledPairs I U).sup' (unscheduledPairs_nonempty helig hU)
      (unguardedCandCompTime I U compTime macReady queues) = ⊤ := by
  obtain ⟨k, hk⟩ := helig v
  have hmem : (v, k) ∈ unscheduledPairs I U := mem_unscheduledPairs.mpr ⟨hvU, hk⟩
  apply eq_top_iff.mpr
  calc (⊤ : WithTop ℤ)
      = unguardedCandCompTime I U compTime macReady queues (v, k) :=
        (unguardedCandCompTime_of_notMem_readyOps compTime macReady queues hvN).symm
    _ ≤ (unscheduledPairs I U).sup' (unscheduledPairs_nonempty helig hU)
          (unguardedCandCompTime I U compTime macReady queues) :=
        Finset.le_sup' (unguardedCandCompTime I U compTime macReady queues) hmem

/-- On the well-formed instance `exampleDAGInstance` at the initial state (`U = Finset.univ`,
`compTime = 0`, `macReady = 0`, `queues = fun _ ↦ []`), the supremum of `unguardedCandCompTime`
over all unscheduled eligible pairs equals `⊤`, whereas the ready-pair maximum `ectMaxComp` equals
`500` (in particular, `(ectMaxComp ... : WithTop ℤ) < ⊤`). -/
theorem sup'_unguardedCandCompTime_exampleDAGInstance :
    (unscheduledPairs exampleDAGInstance Finset.univ).sup'
        (unscheduledPairs_nonempty isWellFormed_exampleDAGInstance.eligible_nonempty
          Finset.univ_nonempty)
        (unguardedCandCompTime exampleDAGInstance Finset.univ 0 0 (fun _ ↦ [])) = ⊤ ∧
      ectMaxComp exampleDAGInstance Finset.univ 0 0 (fun _ ↦ [])
          isWellFormed_exampleDAGInstance.prec_isAcyclic
          isWellFormed_exampleDAGInstance.eligible_nonempty Finset.univ_nonempty = 500 ∧
      (ectMaxComp exampleDAGInstance Finset.univ 0 0 (fun _ ↦ [])
          isWellFormed_exampleDAGInstance.prec_isAcyclic
          isWellFormed_exampleDAGInstance.eligible_nonempty Finset.univ_nonempty : WithTop ℤ) <
        ⊤ := by
  refine ⟨sup'_unscheduledPairs_unguardedCandCompTime_eq_top 0 0 (fun _ ↦ [])
    isWellFormed_exampleDAGInstance.eligible_nonempty Finset.univ_nonempty
    (Finset.mem_univ (2 : Fin 3)) readyOps_and_isFeasible_exampleDAGInstance.2.2.1, ?_,
    WithTop.coe_lt_top _⟩
  rw [ectMaxComp_def]
  apply le_antisymm
  · apply Finset.sup'_le _ _ fun p hp ↦ ?_
    rcases mem_readyPairs.mp hp with ⟨hp0, _⟩
    have hne2 : p.1 ≠ 2 := fun h2 ↦
      readyOps_and_isFeasible_exampleDAGInstance.2.2.1 (h2 ▸ hp0)
    have hsrc : exampleDAGInstance.prec.IsSource p.1 := by
      intro i hadj
      exact hne2 hadj.2
    rw [candCompTime_def, candStartTime_def, opReleaseTime_of_isSource 0 hsrc, candProcTime_def]
    simp only [Pi.zero_apply, max_self, zero_add, List.length_nil, learningTime_one]
    rcases p with ⟨⟨_ | _ | _ | i, hi⟩, ⟨_ | _ | k, hk⟩⟩
    all_goals first
      | omega
      | exact absurd rfl hne2
      | norm_num [exampleDAGInstance]
  · have hmem : ((0 : Fin 3), (1 : Fin 2)) ∈ readyPairs exampleDAGInstance Finset.univ :=
      mem_readyPairs.mpr ⟨readyOps_and_isFeasible_exampleDAGInstance.1, trivial⟩
    have hsrc0 : exampleDAGInstance.prec.IsSource (0 : Fin 3) := fun _ hadj ↦
      absurd hadj.2 (by decide)
    have hval : candCompTime exampleDAGInstance 0 0 (fun _ ↦ []) (0, 1) = 500 := by
      rw [candCompTime_def, candStartTime_def, opReleaseTime_of_isSource 0 hsrc0, candProcTime_def]
      norm_num [exampleDAGInstance]
    exact hval ▸ Finset.le_sup' (candCompTime exampleDAGInstance 0 0 (fun _ ↦ [])) hmem

end NonVacuity

end Papers.arxiv_2403_16787
