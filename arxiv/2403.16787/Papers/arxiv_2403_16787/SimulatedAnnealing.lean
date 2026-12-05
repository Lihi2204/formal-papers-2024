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

public import Papers.arxiv_2403_16787.CycleFreeInsertion
public import Papers.arxiv_2403_16787.ConstructiveHeuristics
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Tactic.NormNum

/-!
# Best-of-Two Constructive Initializer, Random Perturbation, and Simulated Annealing

This module formalizes the best-of-two deterministic constructive initializer, the random
cycle-free operation-relocation perturbation operator (`Perturb`), and the Simulated Annealing
metaheuristic (`SA`) from Section 3 of Araújo, Birgin, and Ronconi (`arXiv:2403.16787v1`), proved
under standard Lean axioms:

1. **Best-of-two constructive initializer (`bestConstructiveInit`)**: selects the smaller-makespan
   schedule between `deterministicECT` and `deterministicEST`, preserving schedule feasibility and
   attaining `min (makespan ECT) (makespan EST)`.
2. **Random feasible relocation perturbation (`Schedule.feasiblePosFinset`, `PerturbChoice`,
   `perturbStep`, `perturbIter`)**: packages the nonempty cycle-free insertion interval
   `{lowerGamma + 1, ..., upperGamma}` and proves that single-step and `ℓ`-step relocation
   perturbations preserve `Schedule.IsFeasible`.
3. **Simulated Annealing (`saRelDelta`, `saAcceptProb`, `saAccepts`, `saCoolStep`, `saCoolIter`,
   `SAState`, `saInnerStep`, `saInnerIter`, `saEpochStep`, `saEpochIter`, `simulatedAnnealing`)**:
   proves non-worsening acceptance certainty, strict `(0, 1)` bounds and strict temperature
   monotonicity for worsening candidates, geometric cooling bounds and antitonicity, feasibility
   invariance across all inner and outer iterations, incumbent makespan antitonicity bounded above
   by `min (makespan ECT) (makespan EST)`, and a concrete witness on `exampleDAGInstance`.

## Main declarations

- `Papers.arxiv_2403_16787.Schedule.opWeight_le_makespan`,
  `Papers.arxiv_2403_16787.bestConstructiveInit`,
  `Papers.arxiv_2403_16787.isFeasible_bestConstructiveInit`,
  `Papers.arxiv_2403_16787.makespan_bestConstructiveInit_eq_min`
- `Papers.arxiv_2403_16787.Schedule.feasiblePosFinset`,
  `Papers.arxiv_2403_16787.mem_feasiblePosFinset`,
  `Papers.arxiv_2403_16787.Schedule.feasiblePosFinset_nonempty`,
  `Papers.arxiv_2403_16787.PerturbChoice`, `Papers.arxiv_2403_16787.perturbStep`,
  `Papers.arxiv_2403_16787.perturbIter`, `Papers.arxiv_2403_16787.isFeasible_perturbStep`,
  `Papers.arxiv_2403_16787.isFeasible_perturbIter`
- `Papers.arxiv_2403_16787.saRelDelta`, `Papers.arxiv_2403_16787.saAcceptProb`,
  `Papers.arxiv_2403_16787.saAccepts`, `Papers.arxiv_2403_16787.one_le_saAcceptProb_of_le`,
  `Papers.arxiv_2403_16787.saAccepts_of_le`,
  `Papers.arxiv_2403_16787.saAcceptProb_mem_Ioo_of_lt`,
  `Papers.arxiv_2403_16787.saAcceptProb_strictMono_temp`,
  `Papers.arxiv_2403_16787.saCoolStep`, `Papers.arxiv_2403_16787.saCoolIter`,
  `Papers.arxiv_2403_16787.le_saCoolIter`, `Papers.arxiv_2403_16787.saCoolIter_le_init`,
  `Papers.arxiv_2403_16787.saCoolIter_pos`, `Papers.arxiv_2403_16787.saCoolIter_antitone`,
  `Papers.arxiv_2403_16787.saAcceptProb_saCoolIter_antitone`
- `Papers.arxiv_2403_16787.SAState`, `Papers.arxiv_2403_16787.saInitState`,
  `Papers.arxiv_2403_16787.saInnerStep`, `Papers.arxiv_2403_16787.saInnerIter`,
  `Papers.arxiv_2403_16787.saEpochStep`, `Papers.arxiv_2403_16787.saEpochIter`,
  `Papers.arxiv_2403_16787.simulatedAnnealing`,
  `Papers.arxiv_2403_16787.isFeasible_curr_simulatedAnnealing`,
  `Papers.arxiv_2403_16787.isFeasible_best_simulatedAnnealing`,
  `Papers.arxiv_2403_16787.temp_simulatedAnnealing_eq_saCoolIter`,
  `Papers.arxiv_2403_16787.makespan_best_saEpochIter_antitone`,
  `Papers.arxiv_2403_16787.makespan_simulatedAnnealing_le_bestConstructiveInit`,
  `Papers.arxiv_2403_16787.simulatedAnnealing_nonvacuity_exampleDAGInstance`

## Source correspondence

- `arbro2024.tex` (`arXiv:2403.16787v1`):
  - Section 3, Algorithms 7, 12, and 13 (`\label{algo7}`,
    lines 370–377, 574–581, 647–654): `bestConstructiveInit`, `isFeasible_bestConstructiveInit`,
    `makespan_bestConstructiveInit_eq_min`.
  - Section 3.1, Algorithms 7 and 8 (`\label{algo7}`, lines 388–423, 661):
    `Schedule.feasiblePosFinset`, `mem_feasiblePosFinset`, `Schedule.feasiblePosFinset_nonempty`,
    `PerturbChoice`, `perturbStep`, `perturbIter`, `isFeasible_perturbStep`,
    `isFeasible_perturbIter`.
  - Section 3.4, Algorithm 13 (`\label{algo13}`, lines 634–677): `saRelDelta`, `saAcceptProb`,
    `saAccepts`, `one_le_saAcceptProb_of_le`, `saAccepts_of_le`, `saAcceptProb_mem_Ioo_of_lt`,
    `saAcceptProb_strictMono_temp`, `saCoolStep`, `saCoolIter`, `le_saCoolIter`,
    `saCoolIter_le_init`, `saCoolIter_pos`, `saCoolIter_antitone`,
    `saAcceptProb_saCoolIter_antitone`, `SAState`, `saInitState`, `saInnerStep`, `saInnerIter`,
    `saEpochStep`, `saEpochIter`, `simulatedAnnealing`, `isFeasible_curr_simulatedAnnealing`,
    `isFeasible_best_simulatedAnnealing`, `temp_simulatedAnnealing_eq_saCoolIter`,
    `makespan_best_saEpochIter_antitone`, `makespan_simulatedAnnealing_le_bestConstructiveInit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_16787

open Digraph Relation Scheduling TauCeti

universe u v

/-! ### Best-of-two deterministic constructive initializer -/

section ConstructiveInitializer

variable {O : Type u} {F : Type v}

private lemma makespan_congr [Finite O] [Nonempty O] [DecidableEq O]
    {I : FJSInstance O F} {S₁ S₂ : Schedule O F} (h : S₁ = S₂)
    (hprec : I.prec.IsAcyclic) (h₁ : (S₁.digraph I).IsAcyclic)
    (h₂ : (S₂.digraph I).IsAcyclic) :
    S₁.makespan I hprec h₁ = S₂.makespan I hprec h₂ := by subst h; rfl

private lemma target_le_walkVertexWeight {V : Type*} {D : Digraph V} {w : V → ℤ}
    (hw : ∀ x : V, 0 ≤ w x) {s t : V} (hne : s ≠ t) (p : ArrowWalk D.AdjHom s t) :
    w t ≤ D.walkVertexWeight w p := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons _ _ _ e _ =>
    rw [D.walkVertexWeight_cons w _ e]
    exact le_add_of_nonneg_left (D.walkVertexWeight_nonneg _ fun x _ ↦ hw x)

private lemma exists_walk_ge_of_nonneg {V : Type*} {D : Digraph V} {w : V → ℤ}
    (hw : ∀ x : V, 0 ≤ w x) {s u t : V} (p₁ : ArrowWalk D.AdjHom s u)
    (p₂ : ArrowWalk D.AdjHom u t) :
    ∃ q : ArrowWalk D.AdjHom s t, D.walkVertexWeight w p₁ ≤ D.walkVertexWeight w q := by
  induction p₂ with
  | nil => exact ⟨p₁, le_rfl⟩
  | @cons _ z _ e ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨q.cons e,
      (D.walkVertexWeight_cons w q e).symm ▸ hq.trans (le_add_of_nonneg_right (hw z))⟩

/-- When all assigned operations have nonnegative standard processing times, the effective weight
`S.opWeight I i` of every operation `i : O` is bounded above by `S.makespan I hprec hacyc`. -/
theorem Schedule.opWeight_le_makespan [Finite O] [Nonempty O] [DecidableEq O]
    {I : FJSInstance O F} {S : Schedule O F} (hprec : I.prec.IsAcyclic)
    (hacyc : (S.digraph I).IsAcyclic) (hp : ∀ j : O, 0 ≤ I.procTime j (S.assign j)) (i : O) :
    S.opWeight I i ≤ S.makespan I hprec hacyc := by
  have hr₁ : ReflTransGen (S.digraph I).Adj sourceNode (Sum.inr i) :=
    ReflTransGen.mono (baseDigraph_le_solutionDigraph I.prec S.queues) _ _
      (reflTransGen_sourceNode_inr_baseDigraph hprec i)
  have hr₂ : ReflTransGen (S.digraph I).Adj (Sum.inr i) sinkNode :=
    ReflTransGen.mono (baseDigraph_le_solutionDigraph I.prec S.queues) _ _
      (reflTransGen_inr_sinkNode_baseDigraph hprec i)
  obtain ⟨p₁⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hr₁
  obtain ⟨p₂⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hr₂
  have hi_le : S.opWeight I i ≤ (S.digraph I).walkVertexWeight (S.vertexWeight I) p₁ :=
    target_le_walkVertexWeight (S.vertexWeight_nonneg hp) (sourceNode_ne_inr i) p₁
  obtain ⟨q, hq⟩ := exists_walk_ge_of_nonneg (S.vertexWeight_nonneg hp) p₁ p₂
  exact (hi_le.trans hq).trans (S.walkVertexWeight_le_makespan hprec hacyc q)

/-- Best-of-two deterministic constructive schedule initializer: returns `deterministicECT` when its
makespan is strictly smaller than that of `deterministicEST`, and `deterministicEST` otherwise. -/
noncomputable def bestConstructiveInit [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) : Schedule O F :=
  if (deterministicECT I hprec helig).makespan I hprec
      (isFeasible_deterministicECT I hprec helig).digraph_isAcyclic <
    (deterministicEST I hprec helig).makespan I hprec
      (isFeasible_deterministicEST I hprec helig).digraph_isAcyclic then
    deterministicECT I hprec helig
  else
    deterministicEST I hprec helig
/-- Definitional unfolding of `bestConstructiveInit`. -/
lemma bestConstructiveInit_def [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) :
    bestConstructiveInit I hprec helig =
      if (deterministicECT I hprec helig).makespan I hprec
          (isFeasible_deterministicECT I hprec helig).digraph_isAcyclic <
        (deterministicEST I hprec helig).makespan I hprec
          (isFeasible_deterministicEST I hprec helig).digraph_isAcyclic then
        deterministicECT I hprec helig
      else
        deterministicEST I hprec helig := rfl

/-- **Feasibility of `bestConstructiveInit`**: on any finite nonempty operation set with acyclic
precedences and nonempty eligible machine sets, `bestConstructiveInit` returns a feasible schedule.
-/
theorem isFeasible_bestConstructiveInit [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) :
    (bestConstructiveInit I hprec helig).IsFeasible I := by
  rw [bestConstructiveInit_def]; split_ifs
  exacts [isFeasible_deterministicECT I hprec helig, isFeasible_deterministicEST I hprec helig]

/-- **Makespan optimality of `bestConstructiveInit` over `{ECT, EST}`**: the makespan of
`bestConstructiveInit` equals `min (makespan deterministicECT) (makespan deterministicEST)`. -/
theorem makespan_bestConstructiveInit_eq_min [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) :
    (bestConstructiveInit I hprec helig).makespan I hprec
      (isFeasible_bestConstructiveInit I hprec helig).digraph_isAcyclic =
    min ((deterministicECT I hprec helig).makespan I hprec
          (isFeasible_deterministicECT I hprec helig).digraph_isAcyclic)
        ((deterministicEST I hprec helig).makespan I hprec
          (isFeasible_deterministicEST I hprec helig).digraph_isAcyclic) := by
  by_cases hlt :
      (deterministicECT I hprec helig).makespan I hprec
        (isFeasible_deterministicECT I hprec helig).digraph_isAcyclic <
      (deterministicEST I hprec helig).makespan I hprec
        (isFeasible_deterministicEST I hprec helig).digraph_isAcyclic
  · have heq : bestConstructiveInit I hprec helig = deterministicECT I hprec helig := by
      simp [bestConstructiveInit_def, hlt]
    rw [makespan_congr heq hprec _ _, min_eq_left hlt.le]
  · have heq : bestConstructiveInit I hprec helig = deterministicEST I hprec helig := by
      simp [bestConstructiveInit_def, hlt]
    rw [makespan_congr heq hprec _ _, min_eq_right (le_of_not_gt hlt)]

end ConstructiveInitializer

/-! ### Random feasible relocation perturbation (`Perturb`) -/

section Perturbation

/-- Single-step selection record for the `Perturb` operator, specifying the operation `op : O` to
relocate together with selectors for an eligible machine and a cycle-free 1-based queue position.
-/
@[ext]
structure PerturbChoice (O : Type u) (F : Type v) where
  /-- Operation selected for removal and reinsertion. -/
  op : O
  /-- Selector picking a machine from any nonempty finite subset of `F`. -/
  chooseMachine : ∀ L : Finset F, L.Nonempty → {k // k ∈ L}
  /-- Selector picking a 1-based queue position from any nonempty finite subset of `ℕ`. -/
  choosePos : ∀ P : Finset ℕ, P.Nonempty → {γ // γ ∈ P}

variable {O : Type u} {F : Type v}

/-- Cycle-free 1-based insertion position interval `{lowerGamma + 1, ..., upperGamma}` for
relocating operation `v` onto machine `k` from schedule `S`. -/
noncomputable def Schedule.feasiblePosFinset [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) (v : O) (k : F) : Finset ℕ :=
  Finset.Icc (S.lowerGamma I v k + 1) (S.upperGamma I v k)
/-- Definitional unfolding of `Schedule.feasiblePosFinset`. -/
lemma Schedule.feasiblePosFinset_def [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) (v : O) (k : F) :
    S.feasiblePosFinset I v k = Finset.Icc (S.lowerGamma I v k + 1) (S.upperGamma I v k) := rfl
/-- Membership characterization for `Schedule.feasiblePosFinset`. -/
@[simp, grind =] theorem mem_feasiblePosFinset [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} {v : O} {k : F} {γ : ℕ} :
    γ ∈ S.feasiblePosFinset I v k ↔
      S.lowerGamma I v k + 1 ≤ γ ∧ γ ≤ S.upperGamma I v k := Finset.mem_Icc

/-- For any queue-consistent acyclic schedule `S`, `S.feasiblePosFinset I v k` is nonempty. -/
theorem Schedule.feasiblePosFinset_nonempty [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} (hcons : S.IsQueueConsistent)
    (hacyc : (S.digraph I).IsAcyclic) (v : O) (k : F) :
    (S.feasiblePosFinset I v k).Nonempty :=
  Finset.nonempty_Icc.mpr (S.lowerGamma_lt_upperGamma hcons hacyc v k).1

/-- For any feasible schedule `S`, `S.feasiblePosFinset I v k` is nonempty on every `(v, k)`. -/
theorem Schedule.IsFeasible.feasiblePosFinset_nonempty [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} (hS : S.IsFeasible I) (v : O) (k : F) :
    (S.feasiblePosFinset I v k).Nonempty :=
  S.feasiblePosFinset_nonempty hS.queueConsistent hS.digraph_isAcyclic v k

/-- Reinserting operation `v` on `k ∈ I.eligible v` at `γ ∈ S.feasiblePosFinset I v k` preserves
`Schedule.IsFeasible`. -/
theorem Schedule.isFeasible_insertSchedule_of_mem_feasiblePosFinset [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} (hS : S.IsFeasible I) {v : O} {k : F}
    (hk : k ∈ I.eligible v) {γ : ℕ} (hγ : γ ∈ S.feasiblePosFinset I v k) :
    (S.insertSchedule v k γ).IsFeasible I := by
  rcases mem_feasiblePosFinset.mp hγ with ⟨hlow, hup⟩
  exact (S.isFeasible_insertSchedule_iff hS v hk (by omega)
    (hup.trans (S.upperGamma_le_length_add_one I v k))).mpr ⟨hlow, hup⟩

/-- Finite set `{k : F | k ∈ I.eligible v}` of machines eligible to process operation `v`. -/
noncomputable def perturbEligibleFinset [Fintype F] (I : FJSInstance O F) (v : O) : Finset F :=
  have := Classical.decPred fun k : F ↦ k ∈ I.eligible v
  Finset.univ.filter fun k ↦ k ∈ I.eligible v
/-- Definitional unfolding of `perturbEligibleFinset`. -/
lemma perturbEligibleFinset_def [Fintype F] (I : FJSInstance O F) (v : O) :
    perturbEligibleFinset I v =
      @Finset.filter F (fun k ↦ k ∈ I.eligible v) (Classical.decPred _) Finset.univ := rfl
/-- Membership characterization for `perturbEligibleFinset`. -/
@[simp, grind =] theorem mem_perturbEligibleFinset [Fintype F] {I : FJSInstance O F} {v : O}
    {k : F} : k ∈ perturbEligibleFinset I v ↔ k ∈ I.eligible v := by
  classical simp [perturbEligibleFinset_def]

/-- Whenever every operation has an eligible machine, `perturbEligibleFinset I v` is nonempty. -/
theorem perturbEligibleFinset_nonempty [Fintype F] (I : FJSInstance O F)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (v : O) :
    (perturbEligibleFinset I v).Nonempty :=
  let ⟨k, hk⟩ := helig v
  ⟨k, mem_perturbEligibleFinset.mpr hk⟩

/-- Single feasible relocation perturbation step (`Perturb`): selects operation `c.op`, an eligible
machine `k ∈ perturbEligibleFinset I c.op`, and a cycle-free position
`γ ∈ S.feasiblePosFinset I c.op k`, returning `S.insertSchedule c.op k γ`. -/
noncomputable def perturbStep [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (S : Schedule O F) (c : PerturbChoice O F) : Schedule O F :=
  let k := (c.chooseMachine (perturbEligibleFinset I c.op)
    (perturbEligibleFinset_nonempty I helig c.op)).1
  if hpos : (S.feasiblePosFinset I c.op k).Nonempty then
    S.insertSchedule c.op k (c.choosePos (S.feasiblePosFinset I c.op k) hpos).1
  else S
/-- Definitional unfolding of `perturbStep`. -/
lemma perturbStep_def [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (S : Schedule O F) (c : PerturbChoice O F) :
    perturbStep I helig S c =
      let k := (c.chooseMachine (perturbEligibleFinset I c.op)
        (perturbEligibleFinset_nonempty I helig c.op)).1
      if hpos : (S.feasiblePosFinset I c.op k).Nonempty then
        S.insertSchedule c.op k (c.choosePos (S.feasiblePosFinset I c.op k) hpos).1
      else S := rfl

/-- On any feasible schedule `S`, `perturbStep` unconditionally relocates `c.op` onto the selected
eligible machine `k` at the selected cycle-free position `γ`. -/
theorem perturbStep_of_isFeasible [Fintype F] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} (helig : ∀ i : O, (I.eligible i).Nonempty)
    {S : Schedule O F} (hS : S.IsFeasible I) (c : PerturbChoice O F) :
    perturbStep I helig S c =
      let k := (c.chooseMachine (perturbEligibleFinset I c.op)
        (perturbEligibleFinset_nonempty I helig c.op)).1
      S.insertSchedule c.op k
        (c.choosePos (S.feasiblePosFinset I c.op k)
          (hS.feasiblePosFinset_nonempty c.op k)).1 := by
  rw [perturbStep_def]; dsimp only
  simp only [hS.feasiblePosFinset_nonempty c.op _, ↓reduceDIte]

/-- **Feasibility preservation of `perturbStep`**: applying `perturbStep` to any feasible schedule
`S` yields a feasible schedule. -/
theorem isFeasible_perturbStep [Fintype F] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} (helig : ∀ i : O, (I.eligible i).Nonempty)
    {S : Schedule O F} (hS : S.IsFeasible I) (c : PerturbChoice O F) :
    (perturbStep I helig S c).IsFeasible I := by
  rw [perturbStep_of_isFeasible helig hS c]
  let km := c.chooseMachine (perturbEligibleFinset I c.op)
    (perturbEligibleFinset_nonempty I helig c.op)
  let gp := c.choosePos (S.feasiblePosFinset I c.op km.1) (hS.feasiblePosFinset_nonempty c.op km.1)
  exact S.isFeasible_insertSchedule_of_mem_feasiblePosFinset hS
    (mem_perturbEligibleFinset.mp km.2) gp.2

/-- Iterated `ℓ`-step relocation perturbation sequence applying `perturbStep` across `choices`. -/
noncomputable def perturbIter [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (S : Schedule O F) (choices : ℕ → PerturbChoice O F) : ℕ → Schedule O F
  | 0 => S
  | n + 1 => perturbStep I helig (perturbIter I helig S choices n) (choices n)
/-- Zero-step unfolding of `perturbIter`. -/
@[simp] theorem perturbIter_zero [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (S : Schedule O F) (choices : ℕ → PerturbChoice O F) :
    perturbIter I helig S choices 0 = S := rfl
/-- Successor-step unfolding of `perturbIter`. -/
@[simp] theorem perturbIter_succ [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (S : Schedule O F) (choices : ℕ → PerturbChoice O F) (n : ℕ) :
    perturbIter I helig S choices (n + 1) =
      perturbStep I helig (perturbIter I helig S choices n) (choices n) := rfl

/-- **Feasibility preservation of `perturbIter`**: every `ℓ`-fold perturbation sequence starting
from a feasible schedule `S` produces a feasible schedule. -/
theorem isFeasible_perturbIter [Fintype F] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} (helig : ∀ i : O, (I.eligible i).Nonempty)
    {S : Schedule O F} (hS : S.IsFeasible I) (choices : ℕ → PerturbChoice O F) (ℓ : ℕ) :
    (perturbIter I helig S choices ℓ).IsFeasible I := by
  induction ℓ with
  | zero => exact hS
  | succ n ih => exact isFeasible_perturbStep helig ih (choices n)

end Perturbation

/-! ### Metropolis acceptance criterion and geometric cooling schedule -/

section MetropolisAndCooling

/-- Relative makespan variation `(cCand - cCurr) / cCurr` between `cCurr` and `cCand`. -/
noncomputable def saRelDelta (cCurr cCand : ℤ) : ℝ :=
  ((cCand : ℝ) - (cCurr : ℝ)) / (cCurr : ℝ)
/-- Definitional unfolding of `saRelDelta`. -/
lemma saRelDelta_def (cCurr cCand : ℤ) :
    saRelDelta cCurr cCand = ((cCand : ℝ) - (cCurr : ℝ)) / (cCurr : ℝ) := rfl

/-- When `0 < cCurr` and `cCand ≤ cCurr`, `saRelDelta cCurr cCand ≤ 0`. -/
theorem saRelDelta_nonpos_of_le {cCurr cCand : ℤ} (hpos : 0 < cCurr) (hle : cCand ≤ cCurr) :
    saRelDelta cCurr cCand ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Int.cast_le.mpr hle))
    (Int.cast_pos.mpr hpos).le

/-- When `0 < cCurr` and `cCurr < cCand`, `0 < saRelDelta cCurr cCand`. -/
theorem saRelDelta_pos_of_lt {cCurr cCand : ℤ} (hpos : 0 < cCurr) (hlt : cCurr < cCand) :
    0 < saRelDelta cCurr cCand :=
  div_pos (sub_pos.mpr (Int.cast_lt.mpr hlt)) (Int.cast_pos.mpr hpos)

/-- Metropolis Boltzmann acceptance threshold `exp(- saRelDelta cCurr cCand / T)`. -/
noncomputable def saAcceptProb (cCurr cCand : ℤ) (T : ℝ) : ℝ :=
  Real.exp (- saRelDelta cCurr cCand / T)
/-- Definitional unfolding of `saAcceptProb`. -/
lemma saAcceptProb_def (cCurr cCand : ℤ) (T : ℝ) :
    saAcceptProb cCurr cCand T = Real.exp (- saRelDelta cCurr cCand / T) := rfl
/-- `saAcceptProb` is strictly positive for all makespans and temperatures. -/
theorem saAcceptProb_pos (cCurr cCand : ℤ) (T : ℝ) : 0 < saAcceptProb cCurr cCand T :=
  Real.exp_pos _

/-- Simulated Annealing Metropolis acceptance predicate `r ≤ saAcceptProb cCurr cCand T`. -/
def saAccepts (cCurr cCand : ℤ) (T r : ℝ) : Prop := r ≤ saAcceptProb cCurr cCand T
/-- Definitional unfolding of `saAccepts`. -/
lemma saAccepts_def (cCurr cCand : ℤ) (T r : ℝ) :
    saAccepts cCurr cCand T r = (r ≤ saAcceptProb cCurr cCand T) := rfl
/-- Characterization of `saAccepts`. -/
@[simp, grind =] theorem saAccepts_iff {cCurr cCand : ℤ} {T r : ℝ} :
    saAccepts cCurr cCand T r ↔ r ≤ saAcceptProb cCurr cCand T := .rfl

/-- Whenever `0 < cCurr`, `cCand ≤ cCurr`, and `0 < T`, `1 ≤ saAcceptProb cCurr cCand T`. -/
theorem one_le_saAcceptProb_of_le {cCurr cCand : ℤ} (hpos : 0 < cCurr) (hle : cCand ≤ cCurr)
    {T : ℝ} (hT : 0 < T) : 1 ≤ saAcceptProb cCurr cCand T := by
  rw [saAcceptProb_def, Real.one_le_exp_iff]
  exact div_nonneg (neg_nonneg.mpr (saRelDelta_nonpos_of_le hpos hle)) hT.le

/-- Every non-worsening candidate (`cCand ≤ cCurr`, `0 < cCurr`) is accepted at `0 < T` for all
`r ≤ 1`. -/
theorem saAccepts_of_le {cCurr cCand : ℤ} (hpos : 0 < cCurr) (hle : cCand ≤ cCurr)
    {T r : ℝ} (hT : 0 < T) (hr : r ≤ 1) : saAccepts cCurr cCand T r :=
  hr.trans (one_le_saAcceptProb_of_le hpos hle hT)

/-- For a strictly worse candidate (`0 < cCurr < cCand`) at `0 < T`, `saAcceptProb` lies strictly
in `(0, 1)`. -/
theorem saAcceptProb_mem_Ioo_of_lt {cCurr cCand : ℤ} (hpos : 0 < cCurr) (hlt : cCurr < cCand)
    {T : ℝ} (hT : 0 < T) :
    0 < saAcceptProb cCurr cCand T ∧ saAcceptProb cCurr cCand T < 1 := by
  refine ⟨saAcceptProb_pos cCurr cCand T, ?_⟩
  rw [saAcceptProb_def, Real.exp_lt_one_iff, neg_div, neg_lt_zero]
  exact div_pos (saRelDelta_pos_of_lt hpos hlt) hT

/-- **Strict temperature monotonicity of worsening acceptance**: when `0 < cCurr < cCand`,
`saAcceptProb cCurr cCand` is strictly increasing on positive temperatures `0 < T₁ < T₂`. -/
theorem saAcceptProb_strictMono_temp {cCurr cCand : ℤ} (hpos : 0 < cCurr) (hlt : cCurr < cCand)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₁₂ : T₁ < T₂) :
    saAcceptProb cCurr cCand T₁ < saAcceptProb cCurr cCand T₂ := by
  rw [saAcceptProb_def, saAcceptProb_def, Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left (saRelDelta_pos_of_lt hpos hlt) hT₁ hT₁₂

/-- Single outer-loop temperature cooling update `max (δ * T) T_f`. -/
def saCoolStep (δ T_f T : ℝ) : ℝ := max (δ * T) T_f
/-- Definitional unfolding of `saCoolStep`. -/
lemma saCoolStep_def (δ T_f T : ℝ) : saCoolStep δ T_f T = max (δ * T) T_f := rfl
/-- `saCoolStep δ T_f T` is bounded below by `T_f`. -/
theorem le_saCoolStep (δ T_f T : ℝ) : T_f ≤ saCoolStep δ T_f T := le_max_right _ _

/-- Iterated temperature schedule `saCoolIter δ T_f T₀ n` after `n` outer cooling epochs. -/
def saCoolIter (δ T_f T₀ : ℝ) : ℕ → ℝ
  | 0 => T₀
  | n + 1 => saCoolStep δ T_f (saCoolIter δ T_f T₀ n)
/-- Initial epoch unfolding of `saCoolIter`. -/
@[simp] theorem saCoolIter_zero (δ T_f T₀ : ℝ) : saCoolIter δ T_f T₀ 0 = T₀ := rfl
/-- Successor epoch unfolding of `saCoolIter`. -/
@[simp] theorem saCoolIter_succ (δ T_f T₀ : ℝ) (n : ℕ) :
    saCoolIter δ T_f T₀ (n + 1) = saCoolStep δ T_f (saCoolIter δ T_f T₀ n) := rfl

/-- Whenever `T_f ≤ T₀`, every cooled temperature `saCoolIter δ T_f T₀ n` is at least `T_f`. -/
theorem le_saCoolIter (δ : ℝ) {T_f T₀ : ℝ} (hTf : T_f ≤ T₀) :
    ∀ n : ℕ, T_f ≤ saCoolIter δ T_f T₀ n
  | 0 => hTf
  | n + 1 => le_saCoolStep δ T_f (saCoolIter δ T_f T₀ n)

/-- Whenever `0 < T_f` and `T_f ≤ T₀`, every cooled temperature `saCoolIter δ T_f T₀ n` is
positive. -/
theorem saCoolIter_pos (δ : ℝ) {T_f T₀ : ℝ} (hTf_pos : 0 < T_f) (hTf : T_f ≤ T₀) (n : ℕ) :
    0 < saCoolIter δ T_f T₀ n := hTf_pos.trans_le (le_saCoolIter δ hTf n)

/-- One epoch of cooling does not increase temperature when `δ ≤ 1` and `0 ≤ T_f ≤ T₀`. -/
theorem saCoolIter_succ_le {δ T_f T₀ : ℝ} (hδ1 : δ ≤ 1) (hTf0 : 0 ≤ T_f) (hTf : T_f ≤ T₀)
    (n : ℕ) : saCoolIter δ T_f T₀ (n + 1) ≤ saCoolIter δ T_f T₀ n := by
  have hlow : T_f ≤ saCoolIter δ T_f T₀ n := le_saCoolIter δ hTf n
  exact max_le (mul_le_of_le_one_left (hTf0.trans hlow) hδ1) hlow

/-- **Antitonicity of `saCoolIter`**: when `δ ≤ 1` and `0 ≤ T_f ≤ T₀`, `saCoolIter δ T_f T₀` is
antitone in the epoch index. -/
theorem saCoolIter_antitone {δ T_f T₀ : ℝ} (hδ1 : δ ≤ 1) (hTf0 : 0 ≤ T_f) (hTf : T_f ≤ T₀) :
    Antitone (saCoolIter δ T_f T₀) :=
  antitone_nat_of_succ_le (saCoolIter_succ_le hδ1 hTf0 hTf)

/-- Whenever `δ ≤ 1` and `0 ≤ T_f ≤ T₀`, `saCoolIter δ T_f T₀ n ≤ T₀`. -/
theorem saCoolIter_le_init {δ T_f T₀ : ℝ} (hδ1 : δ ≤ 1) (hTf0 : 0 ≤ T_f) (hTf : T_f ≤ T₀)
    (n : ℕ) : saCoolIter δ T_f T₀ n ≤ T₀ :=
  saCoolIter_antitone hδ1 hTf0 hTf (Nat.zero_le n)

/-- Closed-form geometric cooling formula `saCoolIter δ T_f T₀ n = max (δ ^ n * T₀) T_f` when
`0 ≤ δ ≤ 1` and `0 ≤ T_f ≤ T₀`. -/
theorem saCoolIter_eq_max_pow {δ T_f T₀ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hTf0 : 0 ≤ T_f)
    (hTf : T_f ≤ T₀) : ∀ n : ℕ, saCoolIter δ T_f T₀ n = max (δ ^ n * T₀) T_f
  | 0 => by simp [max_eq_left hTf]
  | n + 1 => by
    rw [saCoolIter_succ, saCoolIter_eq_max_pow hδ0 hδ1 hTf0 hTf n, saCoolStep_def,
      mul_max_of_nonneg _ _ hδ0, pow_succ', mul_assoc, max_assoc,
      max_eq_right (mul_le_of_le_one_left hTf0 hδ1)]

/-- **Antitonicity of worsening acceptance across cooling epochs**: for `0 < cCurr < cCand`,
`δ ≤ 1`, and `0 < T_f ≤ T₀`, `saAcceptProb cCurr cCand (saCoolIter δ T_f T₀ n)` is antitone in `n`.
-/
theorem saAcceptProb_saCoolIter_antitone {cCurr cCand : ℤ} (hpos : 0 < cCurr) (hlt : cCurr < cCand)
    {δ T_f T₀ : ℝ} (hδ1 : δ ≤ 1) (hTf_pos : 0 < T_f) (hTf : T_f ≤ T₀) :
    Antitone (fun n : ℕ ↦ saAcceptProb cCurr cCand (saCoolIter δ T_f T₀ n)) := by
  intro m n hmn; dsimp only
  have hTn : 0 < saCoolIter δ T_f T₀ n := saCoolIter_pos δ hTf_pos hTf n
  rcases lt_or_eq_of_le (saCoolIter_antitone hδ1 hTf_pos.le hTf hmn) with hlt_T | heq_T
  · exact (saAcceptProb_strictMono_temp hpos hlt hTn hlt_T).le
  · rw [heq_T]

end MetropolisAndCooling

/-! ### Simulated Annealing state and inner/outer iteration loops (`SA`) -/

section SimulatedAnnealingState

/-- Algorithm state of Simulated Annealing maintaining the current working schedule `curr`, the
best incumbent schedule `best`, and the current temperature `temp`. -/
@[ext]
structure SAState (O : Type u) (F : Type v) where
  /-- Current working schedule `(f, Q)`. -/
  curr : Schedule O F
  /-- Incumbent best schedule `(f^\star, Q^\star)` encountered so far. -/
  best : Schedule O F
  /-- Current temperature `T`. -/
  temp : ℝ

end SimulatedAnnealingState

section SimulatedAnnealingLoop

variable {O : Type u} {F : Type v} [Fintype O] [Fintype F] [Nonempty O]
  [DecidableEq O] [DecidableEq F]

/-- Initial Simulated Annealing state setting `curr` and `best` to `bestConstructiveInit` and
`temp` to `T₀`. -/
noncomputable def saInitState (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (T₀ : ℝ) : SAState O F where
  curr := bestConstructiveInit I hprec helig
  best := bestConstructiveInit I hprec helig
  temp := T₀
/-- Definitional unfolding of `saInitState`. -/
lemma saInitState_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (T₀ : ℝ) :
    saInitState I hprec helig T₀ =
      ⟨bestConstructiveInit I hprec helig, bestConstructiveInit I hprec helig, T₀⟩ := rfl
/-- Temperature projection of `saInitState`. -/
@[simp] theorem temp_saInitState (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (T₀ : ℝ) :
    (saInitState I hprec helig T₀).temp = T₀ := rfl

/-- Single inner perturbation-acceptance step of Simulated Annealing: perturbs `st.curr` via
`perturbStep`, accepts when `saAccepts` holds at `(st.temp, r)`, and updates `st.best` when
accepted with strictly smaller makespan. -/
noncomputable def saInnerStep (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (c : PerturbChoice O F) (r : ℝ)
    (st : SAState O F) : SAState O F :=
  have := Classical.propDecidable (st.curr.IsFeasible I ∧ st.best.IsFeasible I)
  if h : st.curr.IsFeasible I ∧ st.best.IsFeasible I then
    let cand := perturbStep I helig st.curr c
    let hcand := isFeasible_perturbStep helig h.1 c
    let cCurr := st.curr.makespan I hprec h.1.digraph_isAcyclic
    let cCand := cand.makespan I hprec hcand.digraph_isAcyclic
    let cBest := st.best.makespan I hprec h.2.digraph_isAcyclic
    have := Classical.propDecidable (saAccepts cCurr cCand st.temp r)
    if saAccepts cCurr cCand st.temp r then
      { curr := cand, best := if cCand < cBest then cand else st.best, temp := st.temp }
    else st
  else st

/-- `saInnerStep` leaves `temp` unchanged. -/
@[simp] theorem temp_saInnerStep (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (c : PerturbChoice O F) (r : ℝ)
    (st : SAState O F) : (saInnerStep I hprec helig c r st).temp = st.temp := by
  dsimp only [saInnerStep]; split_ifs <;> rfl

private lemma saInnerStep_of_accepts {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (c : PerturbChoice O F) (r : ℝ)
    {st : SAState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I)
    (hacc : saAccepts (st.curr.makespan I hprec hcurr.digraph_isAcyclic)
      ((perturbStep I helig st.curr c).makespan I hprec
        (isFeasible_perturbStep helig hcurr c).digraph_isAcyclic) st.temp r) :
    saInnerStep I hprec helig c r st =
      let cand := perturbStep I helig st.curr c
      let cCand := cand.makespan I hprec (isFeasible_perturbStep helig hcurr c).digraph_isAcyclic
      let cBest := st.best.makespan I hprec hbest.digraph_isAcyclic
      { curr := cand, best := if cCand < cBest then cand else st.best, temp := st.temp } := by
  dsimp only [saInnerStep]
  simp only [hcurr, hbest, and_self, ↓reduceDIte, hacc, ↓reduceIte]

private lemma saInnerStep_of_not_accepts {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (c : PerturbChoice O F) (r : ℝ)
    {st : SAState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I)
    (hacc : ¬ saAccepts (st.curr.makespan I hprec hcurr.digraph_isAcyclic)
      ((perturbStep I helig st.curr c).makespan I hprec
        (isFeasible_perturbStep helig hcurr c).digraph_isAcyclic) st.temp r) :
    saInnerStep I hprec helig c r st = st := by
  dsimp only [saInnerStep]
  simp only [hcurr, hbest, and_self, ↓reduceDIte, hacc, ↓reduceIte]

/-- `saInnerStep` preserves feasibility of `curr`. -/
theorem isFeasible_curr_saInnerStep {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (c : PerturbChoice O F) (r : ℝ)
    {st : SAState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    (saInnerStep I hprec helig c r st).curr.IsFeasible I := by
  by_cases hacc : saAccepts (st.curr.makespan I hprec hcurr.digraph_isAcyclic)
      ((perturbStep I helig st.curr c).makespan I hprec
        (isFeasible_perturbStep helig hcurr c).digraph_isAcyclic) st.temp r
  · rw [saInnerStep_of_accepts hprec helig c r hcurr hbest hacc]
    exact isFeasible_perturbStep helig hcurr c
  · rw [saInnerStep_of_not_accepts hprec helig c r hcurr hbest hacc]; exact hcurr

/-- `saInnerStep` preserves feasibility of `best`. -/
theorem isFeasible_best_saInnerStep {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (c : PerturbChoice O F) (r : ℝ)
    {st : SAState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    (saInnerStep I hprec helig c r st).best.IsFeasible I := by
  by_cases hacc : saAccepts (st.curr.makespan I hprec hcurr.digraph_isAcyclic)
      ((perturbStep I helig st.curr c).makespan I hprec
        (isFeasible_perturbStep helig hcurr c).digraph_isAcyclic) st.temp r
  · rw [saInnerStep_of_accepts hprec helig c r hcurr hbest hacc]
    dsimp only; split_ifs; exacts [isFeasible_perturbStep helig hcurr c, hbest]
  · rw [saInnerStep_of_not_accepts hprec helig c r hcurr hbest hacc]; exact hbest

/-- `saInnerStep` never increases the incumbent makespan `best.makespan`. -/
theorem makespan_best_saInnerStep_le {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (c : PerturbChoice O F) (r : ℝ)
    {st : SAState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    (saInnerStep I hprec helig c r st).best.makespan I hprec
      (isFeasible_best_saInnerStep hprec helig c r hcurr hbest).digraph_isAcyclic ≤
    st.best.makespan I hprec hbest.digraph_isAcyclic := by
  let cand := perturbStep I helig st.curr c
  let hcand := isFeasible_perturbStep helig hcurr c
  let cCurr := st.curr.makespan I hprec hcurr.digraph_isAcyclic
  let cCand := cand.makespan I hprec hcand.digraph_isAcyclic
  let cBest := st.best.makespan I hprec hbest.digraph_isAcyclic
  by_cases hacc : saAccepts cCurr cCand st.temp r
  · by_cases hlt : cCand < cBest
    · have hb : (saInnerStep I hprec helig c r st).best = cand := by
        rw [saInnerStep_of_accepts hprec helig c r hcurr hbest hacc]
        dsimp only; simp only [cCand, cand, cBest, hlt, ↓reduceIte]
      rw [makespan_congr hb hprec _ hcand.digraph_isAcyclic]; exact hlt.le
    · have hb : (saInnerStep I hprec helig c r st).best = st.best := by
        rw [saInnerStep_of_accepts hprec helig c r hcurr hbest hacc]
        dsimp only; simp only [cCand, cand, cBest, hlt, ↓reduceIte]
      rw [makespan_congr hb hprec _ hbest.digraph_isAcyclic]
  · have hb : (saInnerStep I hprec helig c r st).best = st.best :=
      congrArg SAState.best (saInnerStep_of_not_accepts hprec helig c r hcurr hbest hacc)
    rw [makespan_congr hb hprec _ hbest.digraph_isAcyclic]

/-- Fixed-temperature inner loop executing `n` perturbation-acceptance steps of `SA`. -/
noncomputable def saInnerIter (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (choices : ℕ → PerturbChoice O F)
    (draws : ℕ → ℝ) (st : SAState O F) : ℕ → SAState O F
  | 0 => st
  | n + 1 =>
    saInnerStep I hprec helig (choices n) (draws n)
      (saInnerIter I hprec helig choices draws st n)
/-- Zero-step unfolding of `saInnerIter`. -/
@[simp] theorem saInnerIter_zero (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (choices : ℕ → PerturbChoice O F)
    (draws : ℕ → ℝ) (st : SAState O F) :
    saInnerIter I hprec helig choices draws st 0 = st := rfl
/-- Successor-step unfolding of `saInnerIter`. -/
@[simp] theorem saInnerIter_succ (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (choices : ℕ → PerturbChoice O F)
    (draws : ℕ → ℝ) (st : SAState O F) (n : ℕ) :
    saInnerIter I hprec helig choices draws st (n + 1) =
      saInnerStep I hprec helig (choices n) (draws n)
        (saInnerIter I hprec helig choices draws st n) := rfl

/-- `saInnerIter` preserves temperature across all inner steps. -/
@[simp] theorem temp_saInnerIter (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (choices : ℕ → PerturbChoice O F)
    (draws : ℕ → ℝ) (st : SAState O F) :
    ∀ n : ℕ, (saInnerIter I hprec helig choices draws st n).temp = st.temp
  | 0 => rfl
  | n + 1 => by simp [temp_saInnerIter I hprec helig choices draws st n]

private theorem isFeasible_saInnerIter {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (choices : ℕ → PerturbChoice O F)
    (draws : ℕ → ℝ) {st : SAState O F} (hcurr : st.curr.IsFeasible I)
    (hbest : st.best.IsFeasible I) :
    ∀ n : ℕ, (saInnerIter I hprec helig choices draws st n).curr.IsFeasible I ∧
      (saInnerIter I hprec helig choices draws st n).best.IsFeasible I
  | 0 => ⟨hcurr, hbest⟩
  | n + 1 =>
    let ih := isFeasible_saInnerIter hprec helig choices draws hcurr hbest n
    ⟨isFeasible_curr_saInnerStep hprec helig (choices n) (draws n) ih.1 ih.2,
     isFeasible_best_saInnerStep hprec helig (choices n) (draws n) ih.1 ih.2⟩

/-- `saInnerIter` preserves feasibility of `curr`. -/
theorem isFeasible_curr_saInnerIter {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (choices : ℕ → PerturbChoice O F)
    (draws : ℕ → ℝ) {st : SAState O F} (hcurr : st.curr.IsFeasible I)
    (hbest : st.best.IsFeasible I) (n : ℕ) :
    (saInnerIter I hprec helig choices draws st n).curr.IsFeasible I :=
  (isFeasible_saInnerIter hprec helig choices draws hcurr hbest n).1

/-- `saInnerIter` preserves feasibility of `best`. -/
theorem isFeasible_best_saInnerIter {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (choices : ℕ → PerturbChoice O F)
    (draws : ℕ → ℝ) {st : SAState O F} (hcurr : st.curr.IsFeasible I)
    (hbest : st.best.IsFeasible I) (n : ℕ) :
    (saInnerIter I hprec helig choices draws st n).best.IsFeasible I :=
  (isFeasible_saInnerIter hprec helig choices draws hcurr hbest n).2

/-- `saInnerIter` never increases the incumbent makespan `best.makespan`. -/
theorem makespan_best_saInnerIter_le {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (choices : ℕ → PerturbChoice O F)
    (draws : ℕ → ℝ) {st : SAState O F} (hcurr : st.curr.IsFeasible I)
    (hbest : st.best.IsFeasible I) :
    ∀ n : ℕ,
      (saInnerIter I hprec helig choices draws st n).best.makespan I hprec
        (isFeasible_best_saInnerIter hprec helig choices draws hcurr hbest n).digraph_isAcyclic ≤
      st.best.makespan I hprec hbest.digraph_isAcyclic
  | 0 => le_rfl
  | n + 1 => by
    have hstep := makespan_best_saInnerStep_le hprec helig (choices n) (draws n)
      (isFeasible_curr_saInnerIter hprec helig choices draws hcurr hbest n)
      (isFeasible_best_saInnerIter hprec helig choices draws hcurr hbest n)
    have heq : (saInnerIter I hprec helig choices draws st (n + 1)).best =
        (saInnerStep I hprec helig (choices n) (draws n)
          (saInnerIter I hprec helig choices draws st n)).best := rfl
    rw [makespan_congr heq hprec _
      (isFeasible_best_saInnerStep hprec helig (choices n) (draws n)
        (isFeasible_curr_saInnerIter hprec helig choices draws hcurr hbest n)
        (isFeasible_best_saInnerIter hprec helig choices draws hcurr hbest n)).digraph_isAcyclic]
    exact hstep.trans (makespan_best_saInnerIter_le hprec helig choices draws hcurr hbest n)

/-- Single outer cooling epoch of Simulated Annealing: runs `barEll` inner Metropolis steps at
`st.temp`, then cools temperature via `saCoolStep δ T_f`. -/
noncomputable def saEpochStep (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f : ℝ)
    (choices : ℕ → PerturbChoice O F) (draws : ℕ → ℝ) (st : SAState O F) : SAState O F :=
  let st' := saInnerIter I hprec helig choices draws st barEll
  { st' with temp := saCoolStep δ T_f st'.temp }
/-- Definitional unfolding of `saEpochStep`. -/
lemma saEpochStep_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f : ℝ)
    (choices : ℕ → PerturbChoice O F) (draws : ℕ → ℝ) (st : SAState O F) :
    saEpochStep I hprec helig barEll δ T_f choices draws st =
      let st' := saInnerIter I hprec helig choices draws st barEll
      { st' with temp := saCoolStep δ T_f st'.temp } := rfl
/-- Temperature update of `saEpochStep`. -/
@[simp] theorem temp_saEpochStep (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f : ℝ)
    (choices : ℕ → PerturbChoice O F) (draws : ℕ → ℝ) (st : SAState O F) :
    (saEpochStep I hprec helig barEll δ T_f choices draws st).temp =
      saCoolStep δ T_f st.temp := by simp [saEpochStep_def]

/-- Multi-epoch outer loop of Simulated Annealing starting from arbitrary state `st`. -/
noncomputable def saEpochIter (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f : ℝ)
    (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ)
    (st : SAState O F) : ℕ → SAState O F
  | 0 => st
  | e + 1 =>
    saEpochStep I hprec helig barEll δ T_f (choices e) (draws e)
      (saEpochIter I hprec helig barEll δ T_f choices draws st e)
/-- Zero-epoch unfolding of `saEpochIter`. -/
@[simp] theorem saEpochIter_zero (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f : ℝ)
    (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ) (st : SAState O F) :
    saEpochIter I hprec helig barEll δ T_f choices draws st 0 = st := rfl
/-- Successor-epoch unfolding of `saEpochIter`. -/
@[simp] theorem saEpochIter_succ (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f : ℝ)
    (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ) (st : SAState O F) (e : ℕ) :
    saEpochIter I hprec helig barEll δ T_f choices draws st (e + 1) =
      saEpochStep I hprec helig barEll δ T_f (choices e) (draws e)
        (saEpochIter I hprec helig barEll δ T_f choices draws st e) := rfl

/-- Temperature after `e` epochs of `saEpochIter` equals `saCoolIter δ T_f st.temp e`. -/
theorem temp_saEpochIter_eq_saCoolIter (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f : ℝ)
    (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ) (st : SAState O F) :
    ∀ e : ℕ, (saEpochIter I hprec helig barEll δ T_f choices draws st e).temp =
      saCoolIter δ T_f st.temp e
  | 0 => rfl
  | e + 1 => by simp [temp_saEpochIter_eq_saCoolIter I hprec helig barEll δ T_f choices draws st e]

private theorem isFeasible_saEpochIter {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f : ℝ)
    (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ)
    {st : SAState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    ∀ e : ℕ, (saEpochIter I hprec helig barEll δ T_f choices draws st e).curr.IsFeasible I ∧
      (saEpochIter I hprec helig barEll δ T_f choices draws st e).best.IsFeasible I
  | 0 => ⟨hcurr, hbest⟩
  | e + 1 =>
    let ih := isFeasible_saEpochIter hprec helig barEll δ T_f choices draws hcurr hbest e
    ⟨isFeasible_curr_saInnerIter hprec helig (choices e) (draws e) ih.1 ih.2 barEll,
     isFeasible_best_saInnerIter hprec helig (choices e) (draws e) ih.1 ih.2 barEll⟩

/-- `saEpochIter` preserves feasibility of `curr`. -/
theorem isFeasible_curr_saEpochIter {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f : ℝ)
    (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ)
    {st : SAState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) (e : ℕ) :
    (saEpochIter I hprec helig barEll δ T_f choices draws st e).curr.IsFeasible I :=
  (isFeasible_saEpochIter hprec helig barEll δ T_f choices draws hcurr hbest e).1

/-- `saEpochIter` preserves feasibility of `best`. -/
theorem isFeasible_best_saEpochIter {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f : ℝ)
    (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ)
    {st : SAState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) (e : ℕ) :
    (saEpochIter I hprec helig barEll δ T_f choices draws st e).best.IsFeasible I :=
  (isFeasible_saEpochIter hprec helig barEll δ T_f choices draws hcurr hbest e).2

/-- **Incumbent makespan antitonicity across outer cooling epochs**: starting from any state with
feasible `curr` and `best` schedules, `best.makespan` along `saEpochIter` is antitone in `e`. -/
theorem makespan_best_saEpochIter_antitone {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f : ℝ)
    (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ)
    {st : SAState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    Antitone (fun e : ℕ ↦
      (saEpochIter I hprec helig barEll δ T_f choices draws st e).best.makespan I hprec
        (isFeasible_best_saEpochIter hprec helig barEll δ T_f choices draws hcurr hbest
          e).digraph_isAcyclic) := by
  refine antitone_nat_of_succ_le fun e ↦ ?_
  have heq : (saEpochIter I hprec helig barEll δ T_f choices draws st (e + 1)).best =
      (saInnerIter I hprec helig (choices e) (draws e)
        (saEpochIter I hprec helig barEll δ T_f choices draws st e) barEll).best := rfl
  rw [makespan_congr heq hprec _
    (isFeasible_best_saInnerIter hprec helig (choices e) (draws e)
      (isFeasible_curr_saEpochIter hprec helig barEll δ T_f choices draws hcurr hbest e)
      (isFeasible_best_saEpochIter hprec helig barEll δ T_f choices draws hcurr hbest e)
      barEll).digraph_isAcyclic]
  exact makespan_best_saInnerIter_le hprec helig (choices e) (draws e)
    (isFeasible_curr_saEpochIter hprec helig barEll δ T_f choices draws hcurr hbest e)
    (isFeasible_best_saEpochIter hprec helig barEll δ T_f choices draws hcurr hbest e) barEll

/-- Complete Simulated Annealing metaheuristic (`SA`) initialized at `saInitState I hprec helig T₀`
and executed for `epochs` cooling epochs of `barEll` inner Metropolis perturbations each. -/
noncomputable def simulatedAnnealing (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f T₀ : ℝ)
    (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ) (epochs : ℕ) : SAState O F :=
  saEpochIter I hprec helig barEll δ T_f choices draws (saInitState I hprec helig T₀) epochs
/-- Definitional unfolding of `simulatedAnnealing`. -/
lemma simulatedAnnealing_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f T₀ : ℝ)
    (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ) (epochs : ℕ) :
    simulatedAnnealing I hprec helig barEll δ T_f T₀ choices draws epochs =
      saEpochIter I hprec helig barEll δ T_f choices draws
        (saInitState I hprec helig T₀) epochs := rfl

/-- **Current-schedule feasibility of `simulatedAnnealing`**: `(simulatedAnnealing ...).curr` is
feasible across all epochs. -/
theorem isFeasible_curr_simulatedAnnealing (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f T₀ : ℝ)
    (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ) (epochs : ℕ) :
    (simulatedAnnealing I hprec helig barEll δ T_f T₀ choices draws epochs).curr.IsFeasible I :=
  isFeasible_curr_saEpochIter hprec helig barEll δ T_f choices draws
    (isFeasible_bestConstructiveInit I hprec helig)
    (isFeasible_bestConstructiveInit I hprec helig) epochs

/-- **Incumbent-schedule feasibility of `simulatedAnnealing`**: `(simulatedAnnealing ...).best` is
feasible across all epochs. -/
theorem isFeasible_best_simulatedAnnealing (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f T₀ : ℝ)
    (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ) (epochs : ℕ) :
    (simulatedAnnealing I hprec helig barEll δ T_f T₀ choices draws epochs).best.IsFeasible I :=
  isFeasible_best_saEpochIter hprec helig barEll δ T_f choices draws
    (isFeasible_bestConstructiveInit I hprec helig)
    (isFeasible_bestConstructiveInit I hprec helig) epochs

/-- **Temperature characterization of `simulatedAnnealing`**: after `epochs` cooling epochs, the
temperature equals `saCoolIter δ T_f T₀ epochs`. -/
theorem temp_simulatedAnnealing_eq_saCoolIter (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) (δ T_f T₀ : ℝ)
    (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ) (epochs : ℕ) :
    (simulatedAnnealing I hprec helig barEll δ T_f T₀ choices draws epochs).temp =
      saCoolIter δ T_f T₀ epochs :=
  temp_saEpochIter_eq_saCoolIter I hprec helig barEll δ T_f choices draws
    (saInitState I hprec helig T₀) epochs

/-- Whenever `δ ≤ 1` and `0 ≤ T_f ≤ T₀`, `(simulatedAnnealing ...).temp ∈ Set.Icc T_f T₀`. -/
theorem temp_simulatedAnnealing_mem_Icc (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ) {δ T_f T₀ : ℝ}
    (hδ1 : δ ≤ 1) (hTf0 : 0 ≤ T_f) (hTf : T_f ≤ T₀)
    (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ) (epochs : ℕ) :
    (simulatedAnnealing I hprec helig barEll δ T_f T₀ choices draws epochs).temp ∈
      Set.Icc T_f T₀ := by
  rw [temp_simulatedAnnealing_eq_saCoolIter]
  exact ⟨le_saCoolIter δ hTf epochs, saCoolIter_le_init hδ1 hTf0 hTf epochs⟩

/-- **Constructive-initializer dominance of `simulatedAnnealing`**: after any number `epochs` of
cooling epochs, the incumbent makespan never exceeds
`min (makespan deterministicECT) (makespan deterministicEST)`. -/
theorem makespan_simulatedAnnealing_le_bestConstructiveInit (I : FJSInstance O F)
    (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty) (barEll : ℕ)
    (δ T_f T₀ : ℝ) (choices : ℕ → ℕ → PerturbChoice O F) (draws : ℕ → ℕ → ℝ) (epochs : ℕ) :
    (simulatedAnnealing I hprec helig barEll δ T_f T₀ choices draws epochs).best.makespan I hprec
      (isFeasible_best_simulatedAnnealing I hprec helig barEll δ T_f T₀ choices draws
        epochs).digraph_isAcyclic ≤
    min ((deterministicECT I hprec helig).makespan I hprec
          (isFeasible_deterministicECT I hprec helig).digraph_isAcyclic)
        ((deterministicEST I hprec helig).makespan I hprec
          (isFeasible_deterministicEST I hprec helig).digraph_isAcyclic) := by
  have hle := makespan_best_saEpochIter_antitone hprec helig barEll δ T_f choices draws
    (st := saInitState I hprec helig T₀)
    (isFeasible_bestConstructiveInit I hprec helig)
    (isFeasible_bestConstructiveInit I hprec helig) (Nat.zero_le epochs)
  dsimp only at hle
  have h0 : (saEpochIter I hprec helig barEll δ T_f choices draws
      (saInitState I hprec helig T₀) 0).best = bestConstructiveInit I hprec helig := rfl
  rw [makespan_congr h0 hprec _ (isFeasible_bestConstructiveInit I hprec helig).digraph_isAcyclic,
    makespan_bestConstructiveInit_eq_min I hprec helig] at hle
  exact hle

end SimulatedAnnealingLoop

/-! ### Concrete non-vacuity witness on `exampleDAGInstance` -/

section NonVacuity

/-- Deterministic perturbation draw on `Fin 3` and `Fin 2` relocating operation `v` to the minimum
available eligible machine and minimum cycle-free 1-based queue position. -/
def minPerturbChoice (v : Fin 3) : PerturbChoice (Fin 3) (Fin 2) where
  op := v
  chooseMachine L hL := ⟨L.min' hL, L.min'_mem hL⟩
  choosePos P hP := ⟨P.min' hP, P.min'_mem hP⟩

/-- Every feasible schedule on `exampleDAGInstance` has strictly positive makespan, witnessing
non-vacuity of the positive-makespan guard `0 < cCurr` in `saRelDelta`. -/
theorem makespan_pos_of_isFeasible_exampleDAGInstance {S : Schedule (Fin 3) (Fin 2)}
    (hS : S.IsFeasible exampleDAGInstance) :
    0 < S.makespan exampleDAGInstance isWellFormed_exampleDAGInstance.prec_isAcyclic
      hS.digraph_isAcyclic := by
  have hp : ∀ j : Fin 3, 0 ≤ exampleDAGInstance.procTime j (S.assign j) :=
    fun j ↦ isWellFormed_exampleDAGInstance.procTime_nonneg (hS.assign_mem_eligible j)
  have hle_mk :=
    S.opWeight_le_makespan isWellFormed_exampleDAGInstance.prec_isAcyclic hS.digraph_isAcyclic hp 0
  have hlen : (S.queues (S.assign 0)).length ≤ 3 := by
    simpa using (hS.nodup_queues (S.assign 0)).length_le_card
  have hpos_le : queuePos (S.queues (S.assign 0)) 0 ≤ 3 :=
    (queuePos_le_length_of_mem (hS.mem_queues_assign 0)).trans hlen
  have hproc : (2 : ℝ) ≤ exampleDAGInstance.procTime 0 (S.assign 0) := by
    rcases S.assign 0 with ⟨_ | _ | n, hn⟩
    · exact le_of_eq (rfl : (2 : ℝ) = exampleDAGInstance.procTime 0 ⟨0, hn⟩)
    · have hv : exampleDAGInstance.procTime 0 ⟨1, hn⟩ = 5 := rfl
      rw [hv]; norm_num
    · omega
  have hrate : exampleDAGInstance.learningRate = 1 := rfl
  have hlt1 : (0 : ℤ) < learningTime 1 2 3 := by rw [learningTime_def]; norm_num
  have hlt2 := learningTime_mono_proc 1 3 hproc
  have hlt3 : learningTime 1 (exampleDAGInstance.procTime 0 (S.assign 0)) 3 ≤
      S.opWeight exampleDAGInstance 0 := by
    rw [Schedule.opWeight_def, hrate]
    exact learningTime_antitone_pos (by norm_num) (le_trans (by norm_num) hproc)
      (one_le_queuePos _ _) hpos_le
  exact hlt1.trans_le ((hlt2.trans hlt3).trans hle_mk)

/-- Concrete non-vacuity witness on `exampleDAGInstance` simultaneously verifying feasibility and
positivity of `bestConstructiveInit`, strict cooling decrease of `saAcceptProb` in `(0, 1)` along
`saCoolIter`, and feasibility, exact temperature cooling, and initializer-dominance of a 2-epoch
`simulatedAnnealing` run. -/
theorem simulatedAnnealing_nonvacuity_exampleDAGInstance :
    let hprec := isWellFormed_exampleDAGInstance.prec_isAcyclic
    let helig := isWellFormed_exampleDAGInstance.eligible_nonempty
    let choices : ℕ → ℕ → PerturbChoice (Fin 3) (Fin 2) :=
      fun e step ↦ minPerturbChoice ⟨(e + step) % 3, Nat.mod_lt _ (by decide)⟩
    let draws : ℕ → ℕ → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
    let st := simulatedAnnealing exampleDAGInstance hprec helig 3 (1 / 2) (1 / 8) 1 choices draws 2
    (bestConstructiveInit exampleDAGInstance hprec helig).IsFeasible exampleDAGInstance ∧
      0 < (bestConstructiveInit exampleDAGInstance hprec helig).makespan exampleDAGInstance hprec
        (isFeasible_bestConstructiveInit exampleDAGInstance hprec helig).digraph_isAcyclic ∧
      0 < saAcceptProb 500 600 (saCoolIter (1 / 2) (1 / 8) 1 2) ∧
      saAcceptProb 500 600 (saCoolIter (1 / 2) (1 / 8) 1 2) <
        saAcceptProb 500 600 (saCoolIter (1 / 2) (1 / 8) 1 1) ∧
      saAcceptProb 500 600 (saCoolIter (1 / 2) (1 / 8) 1 1) <
        saAcceptProb 500 600 (saCoolIter (1 / 2) (1 / 8) 1 0) ∧
      saAcceptProb 500 600 (saCoolIter (1 / 2) (1 / 8) 1 0) < 1 ∧
      st.curr.IsFeasible exampleDAGInstance ∧
      st.best.IsFeasible exampleDAGInstance ∧
      st.temp = 1 / 4 ∧
      st.best.makespan exampleDAGInstance hprec
        (isFeasible_best_simulatedAnnealing exampleDAGInstance hprec helig 3 (1 / 2) (1 / 8) 1
          choices draws 2).digraph_isAcyclic ≤
        min ((deterministicECT exampleDAGInstance hprec helig).makespan exampleDAGInstance hprec
              (isFeasible_deterministicECT exampleDAGInstance hprec helig).digraph_isAcyclic)
            ((deterministicEST exampleDAGInstance hprec helig).makespan exampleDAGInstance hprec
              (isFeasible_deterministicEST exampleDAGInstance hprec helig).digraph_isAcyclic) := by
  intro hprec helig choices draws st
  have hinit_feas := isFeasible_bestConstructiveInit exampleDAGInstance hprec helig
  have hc0 : saCoolIter (1 / 2) (1 / 8) 1 0 = 1 := rfl
  have hc1 : saCoolIter (1 / 2) (1 / 8) 1 1 = 1 / 2 := by simp [saCoolStep_def]; norm_num
  have hc2 : saCoolIter (1 / 2) (1 / 8) 1 2 = 1 / 4 := by simp [saCoolStep_def]; norm_num
  refine ⟨hinit_feas, makespan_pos_of_isFeasible_exampleDAGInstance hinit_feas,
    saAcceptProb_pos 500 600 _, ?_, ?_, ?_,
    isFeasible_curr_simulatedAnnealing exampleDAGInstance hprec helig 3 (1 / 2) (1 / 8) 1
      choices draws 2,
    isFeasible_best_simulatedAnnealing exampleDAGInstance hprec helig 3 (1 / 2) (1 / 8) 1
      choices draws 2,
    (temp_simulatedAnnealing_eq_saCoolIter exampleDAGInstance hprec helig 3 (1 / 2) (1 / 8) 1
      choices draws 2).trans hc2,
    makespan_simulatedAnnealing_le_bestConstructiveInit exampleDAGInstance hprec helig 3 (1 / 2)
      (1 / 8) 1 choices draws 2⟩
  · rw [hc2, hc1]
    exact saAcceptProb_strictMono_temp (by decide) (by decide) (by norm_num) (by norm_num)
  · rw [hc1, hc0]
    exact saAcceptProb_strictMono_temp (by decide) (by decide) (by norm_num) (by norm_num)
  · rw [hc0]
    exact (saAcceptProb_mem_Ioo_of_lt (by decide) (by decide) (by norm_num)).2

end NonVacuity

end Papers.arxiv_2403_16787
