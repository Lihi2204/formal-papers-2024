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

public import Papers.arxiv_2403_16787.ConstructiveHeuristics
public import Papers.arxiv_2403_16787.LocalSearch
public import Papers.arxiv_2403_16787.SimulatedAnnealing

import Mathlib.Tactic.NormNum

/-!
# Greedy Randomized Adaptive Search Procedure (GRASP)

This module formalizes the Greedy Randomized Adaptive Search Procedure (`GRASP`) metaheuristic and
its reduced-neighborhood (`GRASP-RN`) and cropped-neighborhood (`GRASP-CN`) variants from
Section 3.2 and Section 4.2 of Araújo, Birgin, and Ronconi (`arXiv:2403.16787v1`), proved under
standard Lean axioms:

1. **Per-iteration randomized construction and local search (`RCLSelector`, `graspInitSchedule`,
   `graspCandidate`)**: selects the smaller-makespan schedule between `randomizedECT` and
   `randomizedEST` at `α_grasp ≥ 0` (recovering `bestConstructiveInit` at `α_grasp = 0`) and
   applies `bestImprovementLocalSearch` to obtain a feasible locally optimal candidate.
2. **Multi-start GRASP loop with `+∞` sentinel (`graspOpt`, `graspOptMakespan`, `grasp`,
   `graspReduced`, `graspCropped`, `graspFull`)**: models the `C^\star_{\max} = +∞` sentinel loop
   (`none` / `⊤ : WithTop ℤ`) and the `GRASP-RN`, `GRASP-CN`, and full-neighborhood variants.
3. **Optimality, extremal makespan characterization, and `GRASP-RN = GRASP-Full` equivalence**:
   proves feasibility, local optimality, incumbent attainment in `Finset.Iic n`, makespan
   antitonicity and constructive-pair dominance across all restarts, exact equality
   `graspReduced = graspFull` (yielding full-neighborhood local optimality of `graspReduced`), and
   a calibrated witness (`α = 0.38`, `α = 0.59`) on `exampleDAGInstance`.

## Main declarations

- `Papers.arxiv_2403_16787.RCLSelector`, `Papers.arxiv_2403_16787.MoveNeighborhood`,
  `Papers.arxiv_2403_16787.graspInitSchedule`,
  `Papers.arxiv_2403_16787.isFeasible_graspInitSchedule`,
  `Papers.arxiv_2403_16787.makespan_graspInitSchedule_eq_min`,
  `Papers.arxiv_2403_16787.graspInitSchedule_zero_eq_bestConstructiveInit`
- `Papers.arxiv_2403_16787.graspCandidate`,
  `Papers.arxiv_2403_16787.isFeasible_graspCandidate`,
  `Papers.arxiv_2403_16787.makespan_graspCandidate_le_graspInitSchedule`,
  `Papers.arxiv_2403_16787.makespan_graspCandidate_le_min`,
  `Papers.arxiv_2403_16787.isLocallyOptimal_graspCandidate`,
  `Papers.arxiv_2403_16787.graspCandidate_reduced_eq_full`
- `Papers.arxiv_2403_16787.graspOpt`, `Papers.arxiv_2403_16787.graspOptMakespan`,
  `Papers.arxiv_2403_16787.grasp`, `Papers.arxiv_2403_16787.graspOpt_succ`,
  `Papers.arxiv_2403_16787.graspOptMakespan_antitone`,
  `Papers.arxiv_2403_16787.isFeasible_grasp`,
  `Papers.arxiv_2403_16787.exists_mem_Iic_grasp_eq_graspCandidate`,
  `Papers.arxiv_2403_16787.makespan_grasp_antitone`,
  `Papers.arxiv_2403_16787.makespan_grasp_le_graspCandidate`,
  `Papers.arxiv_2403_16787.makespan_grasp_le_min`,
  `Papers.arxiv_2403_16787.isLocallyOptimal_grasp`,
  `Papers.arxiv_2403_16787.graspOpt_reduced_eq_full`
- `Papers.arxiv_2403_16787.graspReduced`, `Papers.arxiv_2403_16787.graspCropped`,
  `Papers.arxiv_2403_16787.graspFull`, `Papers.arxiv_2403_16787.isFeasible_graspReduced`,
  `Papers.arxiv_2403_16787.isFeasible_graspCropped`,
  `Papers.arxiv_2403_16787.isFeasible_graspFull`,
  `Papers.arxiv_2403_16787.graspReduced_eq_graspFull`,
  `Papers.arxiv_2403_16787.isLocallyOptimal_graspFull`,
  `Papers.arxiv_2403_16787.isLocallyOptimal_graspReduced`,
  `Papers.arxiv_2403_16787.isLocallyOptimal_graspCropped`,
  `Papers.arxiv_2403_16787.minLexRCLSelector`, `Papers.arxiv_2403_16787.maxLexRCLSelector`,
  `Papers.arxiv_2403_16787.grasp_nonvacuity_exampleDAGInstance`

## Source correspondence

- `arbro2024.tex` (`arXiv:2403.16787v1`):
  - Section 3.2, Algorithm 9 (`\label{algo9}`, lines 425–463): `RCLSelector`, `graspInitSchedule`,
    `isFeasible_graspInitSchedule`, `makespan_graspInitSchedule_eq_min`,
    `graspInitSchedule_zero_eq_bestConstructiveInit`, `graspCandidate`,
    `isFeasible_graspCandidate`, `makespan_graspCandidate_le_min`,
    `isLocallyOptimal_graspCandidate`, `graspOpt`, `graspOptMakespan`, `grasp`, `graspOpt_succ`,
    `graspOptMakespan_antitone`, `isFeasible_grasp`, `exists_mem_Iic_grasp_eq_graspCandidate`,
    `makespan_grasp_antitone`, `makespan_grasp_le_graspCandidate`, `makespan_grasp_le_min`,
    `isLocallyOptimal_grasp`.
  - Section 4.2 (`GRASP-RN` and `GRASP-CN`, lines 1080–1088): `graspReduced`, `graspCropped`,
    `graspFull`, `isFeasible_graspReduced`, `isFeasible_graspCropped`, `isFeasible_graspFull`,
    `graspOpt_reduced_eq_full`, `graspReduced_eq_graspFull`, `isLocallyOptimal_graspFull`,
    `isLocallyOptimal_graspReduced`, `isLocallyOptimal_graspCropped`, `minLexRCLSelector`,
    `maxLexRCLSelector`, `grasp_nonvacuity_exampleDAGInstance`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_16787

open Digraph Relation Scheduling TauCeti

universe u v

/-! ### Per-iteration randomized construction and local search -/

section SingleIteration

/-- Step-indexed restricted candidate list (RCL) selector choosing an operation-machine pair from
any nonempty finite candidate set `L : Finset (O × F)` at dispatch step `t : ℕ`. -/
abbrev RCLSelector (O : Type u) (F : Type v) : Type (max u v) :=
  ℕ → ∀ L : Finset (O × F), L.Nonempty → {x // x ∈ L}

/-- Feasibility-indexed relocation move neighborhood family on an instance `I`. -/
abbrev MoveNeighborhood {O : Type u} {F : Type v} (I : FJSInstance O F) : Type (max u v) :=
  ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F)

private lemma makespan_congr {O : Type u} {F : Type v} [Finite O] [Nonempty O] [DecidableEq O]
    {I : FJSInstance O F} {S₁ S₂ : Schedule O F} (h : S₁ = S₂) (hprec : I.prec.IsAcyclic)
    (h₁ : (S₁.digraph I).IsAcyclic) (h₂ : (S₂.digraph I).IsAcyclic) :
    S₁.makespan I hprec h₁ = S₂.makespan I hprec h₂ := by subst h; rfl

private lemma isLocallyOptimal_congr {O : Type u} {F : Type v} [Finite O] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} {hprec : I.prec.IsAcyclic}
    {S₁ S₂ : Schedule O F} (h : S₁ = S₂) {hS₁ : S₁.IsFeasible I} {hS₂ : S₂.IsFeasible I}
    {M : MoveNeighborhood I} (hopt : S₁.IsLocallyOptimal I hprec hS₁ (M S₁ hS₁)) :
    S₂.IsLocallyOptimal I hprec hS₂ (M S₂ hS₂) := by subst h; exact hopt

variable {O : Type u} {F : Type v} [Fintype O] [Fintype F] [Nonempty O]
  [DecidableEq O] [DecidableEq F]

/-- Per-iteration randomized constructive schedule of GRASP: returns `randomizedECT` when its
makespan is strictly smaller than that of `randomizedEST`, and `randomizedEST` otherwise. -/
noncomputable def graspInitSchedule (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSel estSel : RCLSelector O F) : Schedule O F :=
  if (randomizedECT I hprec helig α_grasp hα ectSel).makespan I hprec
      (isFeasible_randomizedECT I hprec helig α_grasp hα ectSel).digraph_isAcyclic <
    (randomizedEST I hprec helig α_grasp hα estSel).makespan I hprec
      (isFeasible_randomizedEST I hprec helig α_grasp hα estSel).digraph_isAcyclic then
    randomizedECT I hprec helig α_grasp hα ectSel
  else
    randomizedEST I hprec helig α_grasp hα estSel
/-- Definitional unfolding of `graspInitSchedule`. -/
lemma graspInitSchedule_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSel estSel : RCLSelector O F) :
    graspInitSchedule I hprec helig α_grasp hα ectSel estSel =
      if (randomizedECT I hprec helig α_grasp hα ectSel).makespan I hprec
          (isFeasible_randomizedECT I hprec helig α_grasp hα ectSel).digraph_isAcyclic <
        (randomizedEST I hprec helig α_grasp hα estSel).makespan I hprec
          (isFeasible_randomizedEST I hprec helig α_grasp hα estSel).digraph_isAcyclic then
        randomizedECT I hprec helig α_grasp hα ectSel
      else
        randomizedEST I hprec helig α_grasp hα estSel := by rfl

/-- **Feasibility of `graspInitSchedule`** for every `0 ≤ α_grasp` and RCL selector pair. -/
theorem isFeasible_graspInitSchedule (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSel estSel : RCLSelector O F) :
    (graspInitSchedule I hprec helig α_grasp hα ectSel estSel).IsFeasible I := by
  rw [graspInitSchedule_def]; split_ifs
  exacts [isFeasible_randomizedECT I hprec helig α_grasp hα ectSel,
    isFeasible_randomizedEST I hprec helig α_grasp hα estSel]

/-- **Best-of-two makespan identity for `graspInitSchedule`**. -/
theorem makespan_graspInitSchedule_eq_min (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSel estSel : RCLSelector O F) :
    (graspInitSchedule I hprec helig α_grasp hα ectSel estSel).makespan I hprec
      (isFeasible_graspInitSchedule I hprec helig α_grasp hα ectSel estSel).digraph_isAcyclic =
    min ((randomizedECT I hprec helig α_grasp hα ectSel).makespan I hprec
          (isFeasible_randomizedECT I hprec helig α_grasp hα ectSel).digraph_isAcyclic)
        ((randomizedEST I hprec helig α_grasp hα estSel).makespan I hprec
          (isFeasible_randomizedEST I hprec helig α_grasp hα estSel).digraph_isAcyclic) := by
  by_cases hlt :
      (randomizedECT I hprec helig α_grasp hα ectSel).makespan I hprec
        (isFeasible_randomizedECT I hprec helig α_grasp hα ectSel).digraph_isAcyclic <
      (randomizedEST I hprec helig α_grasp hα estSel).makespan I hprec
        (isFeasible_randomizedEST I hprec helig α_grasp hα estSel).digraph_isAcyclic
  · have heq : graspInitSchedule I hprec helig α_grasp hα ectSel estSel =
        randomizedECT I hprec helig α_grasp hα ectSel := by simp [graspInitSchedule_def, hlt]
    rw [makespan_congr heq hprec _ _, min_eq_left hlt.le]
  · have heq : graspInitSchedule I hprec helig α_grasp hα ectSel estSel =
        randomizedEST I hprec helig α_grasp hα estSel := by simp [graspInitSchedule_def, hlt]
    rw [makespan_congr heq hprec _ _, min_eq_right (le_of_not_gt hlt)]

/-- At `α_grasp = 0` with classical choice selectors, `graspInitSchedule` equals
`bestConstructiveInit`. -/
theorem graspInitSchedule_zero_eq_bestConstructiveInit (I : FJSInstance O F)
    (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hα : 0 ≤ (0 : ℝ) := le_rfl) :
    graspInitSchedule I hprec helig 0 hα (fun _ _ hL ↦ ⟨hL.choose, hL.choose_spec⟩)
        (fun _ _ hL ↦ ⟨hL.choose, hL.choose_spec⟩) =
      bestConstructiveInit I hprec helig := by
  rw [graspInitSchedule_def, bestConstructiveInit_def]; rfl

/-- Single-restart GRASP candidate schedule obtained by applying `bestImprovementLocalSearch` to
`graspInitSchedule`. -/
noncomputable def graspCandidate (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSel estSel : RCLSelector O F) : Schedule O F :=
  bestImprovementLocalSearch I hprec M order
    (graspInitSchedule I hprec helig α_grasp hα ectSel estSel)
    (isFeasible_graspInitSchedule I hprec helig α_grasp hα ectSel estSel)
/-- Definitional unfolding of `graspCandidate`. -/
lemma graspCandidate_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSel estSel : RCLSelector O F) :
    graspCandidate I hprec helig M order α_grasp hα ectSel estSel =
      bestImprovementLocalSearch I hprec M order
        (graspInitSchedule I hprec helig α_grasp hα ectSel estSel)
        (isFeasible_graspInitSchedule I hprec helig α_grasp hα ectSel estSel) := by rfl

/-- **Feasibility of `graspCandidate`**. -/
theorem isFeasible_graspCandidate (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSel estSel : RCLSelector O F) :
    (graspCandidate I hprec helig M order α_grasp hα ectSel estSel).IsFeasible I :=
  isFeasible_bestImprovementLocalSearch I hprec M order _ _

/-- `graspCandidate` never worsens the makespan of `graspInitSchedule`. -/
theorem makespan_graspCandidate_le_graspInitSchedule (I : FJSInstance O F)
    (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSel estSel : RCLSelector O F) :
    (graspCandidate I hprec helig M order α_grasp hα ectSel estSel).makespan I hprec
      (isFeasible_graspCandidate I hprec helig M order α_grasp hα
        ectSel estSel).digraph_isAcyclic ≤
    (graspInitSchedule I hprec helig α_grasp hα ectSel estSel).makespan I hprec
      (isFeasible_graspInitSchedule I hprec helig α_grasp hα ectSel estSel).digraph_isAcyclic :=
  makespan_bestImprovementLocalSearch_le I hprec M order _ _

/-- **Constructive-pair dominance of `graspCandidate`**. -/
theorem makespan_graspCandidate_le_min (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSel estSel : RCLSelector O F) :
    (graspCandidate I hprec helig M order α_grasp hα ectSel estSel).makespan I hprec
      (isFeasible_graspCandidate I hprec helig M order α_grasp hα
        ectSel estSel).digraph_isAcyclic ≤
    min ((randomizedECT I hprec helig α_grasp hα ectSel).makespan I hprec
          (isFeasible_randomizedECT I hprec helig α_grasp hα ectSel).digraph_isAcyclic)
        ((randomizedEST I hprec helig α_grasp hα estSel).makespan I hprec
          (isFeasible_randomizedEST I hprec helig α_grasp hα estSel).digraph_isAcyclic) :=
  (makespan_graspCandidate_le_graspInitSchedule I hprec helig M order α_grasp hα ectSel
    estSel).trans_eq (makespan_graspInitSchedule_eq_min I hprec helig α_grasp hα ectSel estSel)

/-- **Local optimality of `graspCandidate`** under nonnegative processing times when `M` consists
of feasible moves covered by `order`. -/
theorem isLocallyOptimal_graspCandidate {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k) {M : MoveNeighborhood I}
    (hM : ∀ (S : Schedule O F) (hS : S.IsFeasible I), ∀ m ∈ M S hS, (S.applyMove m).IsFeasible I)
    {order : List (RelocationMove O F)}
    (hord : ∀ (S : Schedule O F) (hS : S.IsFeasible I), ∀ m ∈ M S hS, m ∈ order)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp) (ectSel estSel : RCLSelector O F) :
    let S_cand := graspCandidate I hprec helig M order α_grasp hα ectSel estSel
    let hS_cand := isFeasible_graspCandidate I hprec helig M order α_grasp hα ectSel estSel
    S_cand.IsLocallyOptimal I hprec hS_cand (M S_cand hS_cand) :=
  isLocallyOptimal_bestImprovementLocalSearch hprec hp hM hord _ _

/-- Under nonnegative processing times, `graspCandidate` over `Schedule.reducedMoves` equals
`graspCandidate` over `Schedule.fullMoves`. -/
theorem graspCandidate_reduced_eq_full {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSel estSel : RCLSelector O F) :
    graspCandidate I hprec helig (fun S hS ↦ S.reducedMoves I hprec hS) order α_grasp hα
        ectSel estSel =
      graspCandidate I hprec helig (fun S _ ↦ S.fullMoves I) order α_grasp hα ectSel estSel :=
  bestImprovementLocalSearch_reduced_eq_full hprec hp order _ _

end SingleIteration

/-! ### Multi-start GRASP loop with `+∞` sentinel and concrete neighborhood variants -/

section MultiStartGRASP

variable {O : Type u} {F : Type v} [Fintype O] [Fintype F] [Nonempty O]
  [DecidableEq O] [DecidableEq F]

/-- Multi-start GRASP incumbent trajectory with `+∞` sentinel (`none` at `0`), updating the
incumbent whenever the new restart candidate strictly reduces the incumbent makespan. -/
noncomputable def graspOpt (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) : ℕ → Option (Schedule O F)
  | 0 => none
  | n + 1 =>
    let cand := graspCandidate I hprec helig M order α_grasp hα (ectSels n) (estSels n)
    let hcand :=
      isFeasible_graspCandidate I hprec helig M order α_grasp hα (ectSels n) (estSels n)
    match graspOpt I hprec helig M order α_grasp hα ectSels estSels n with
    | none => some cand
    | some best =>
      @dite _ (best.IsFeasible I) (Classical.propDecidable _)
        (fun hbest ↦
          if cand.makespan I hprec hcand.digraph_isAcyclic <
              best.makespan I hprec hbest.digraph_isAcyclic then some cand else some best)
        (fun _ ↦ some cand)

/-- Initial `+∞` sentinel state (`none`) of `graspOpt` prior to the first restart. -/
@[simp] theorem graspOpt_zero (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) :
    graspOpt I hprec helig M order α_grasp hα ectSels estSels 0 = none := by rfl

/-- Extended incumbent makespan `C^\star_{\max} ∈ WithTop ℤ` after `n` GRASP iterations, equal to
`⊤` (`+∞`) on `none` and `(S.makespan ... : WithTop ℤ)` when `some S` is feasible. -/
noncomputable def graspOptMakespan (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) : WithTop ℤ :=
  match graspOpt I hprec helig M order α_grasp hα ectSels estSels n with
  | none => ⊤
  | some S =>
    @dite (WithTop ℤ) (S.IsFeasible I) (Classical.propDecidable _)
      (fun hS ↦ (S.makespan I hprec hS.digraph_isAcyclic : WithTop ℤ)) (fun _ ↦ ⊤)
/-- Definitional unfolding of `graspOptMakespan`. -/
lemma graspOptMakespan_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    graspOptMakespan I hprec helig M order α_grasp hα ectSels estSels n =
      match graspOpt I hprec helig M order α_grasp hα ectSels estSels n with
      | none => ⊤
      | some S =>
        @dite (WithTop ℤ) (S.IsFeasible I) (Classical.propDecidable _)
          (fun hS ↦ (S.makespan I hprec hS.digraph_isAcyclic : WithTop ℤ)) (fun _ ↦ ⊤) := by rfl

/-- Prior to the first iteration, `graspOptMakespan` equals `⊤`. -/
@[simp] theorem graspOptMakespan_zero (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) :
    graspOptMakespan I hprec helig M order α_grasp hα ectSels estSels 0 = ⊤ := by rfl

private noncomputable def graspBundle (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) : ℕ → {S : Schedule O F // S.IsFeasible I}
  | 0 =>
    ⟨graspCandidate I hprec helig M order α_grasp hα (ectSels 0) (estSels 0),
     isFeasible_graspCandidate I hprec helig M order α_grasp hα (ectSels 0) (estSels 0)⟩
  | n + 1 =>
    let prev := graspBundle I hprec helig M order α_grasp hα ectSels estSels n
    let cand :=
      graspCandidate I hprec helig M order α_grasp hα (ectSels (n + 1)) (estSels (n + 1))
    let hcand := isFeasible_graspCandidate I hprec helig M order α_grasp hα
      (ectSels (n + 1)) (estSels (n + 1))
    if cand.makespan I hprec hcand.digraph_isAcyclic <
        prev.1.makespan I hprec prev.2.digraph_isAcyclic then ⟨cand, hcand⟩ else prev

/-- Multi-start GRASP incumbent schedule after `n + 1` completed restarts (`n = 0` is the first
restart candidate, and `n + 1` updates the incumbent when strictly smaller). -/
noncomputable def grasp (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) : Schedule O F :=
  (graspBundle I hprec helig M order α_grasp hα ectSels estSels n).1

/-- **Feasibility of `grasp`** across all restart counts `n : ℕ`. -/
theorem isFeasible_grasp (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    (grasp I hprec helig M order α_grasp hα ectSels estSels n).IsFeasible I :=
  (graspBundle I hprec helig M order α_grasp hα ectSels estSels n).2

/-- On the first completed restart (`n = 0`), `grasp` equals `graspCandidate`. -/
@[simp] theorem grasp_zero (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) :
    grasp I hprec helig M order α_grasp hα ectSels estSels 0 =
      graspCandidate I hprec helig M order α_grasp hα (ectSels 0) (estSels 0) := by rfl

/-- Successor-restart update equation of `grasp`. -/
theorem grasp_succ (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    grasp I hprec helig M order α_grasp hα ectSels estSels (n + 1) =
      let prev := grasp I hprec helig M order α_grasp hα ectSels estSels n
      let hprev := isFeasible_grasp I hprec helig M order α_grasp hα ectSels estSels n
      let cand :=
        graspCandidate I hprec helig M order α_grasp hα (ectSels (n + 1)) (estSels (n + 1))
      let hcand := isFeasible_graspCandidate I hprec helig M order α_grasp hα
        (ectSels (n + 1)) (estSels (n + 1))
      if cand.makespan I hprec hcand.digraph_isAcyclic <
          prev.makespan I hprec hprev.digraph_isAcyclic then cand else prev := by
  dsimp only [grasp, isFeasible_grasp, graspBundle]; split_ifs <;> rfl

/-- After `n + 1` iterations, `graspOpt` holds `some (grasp ... n)`. -/
@[simp] theorem graspOpt_succ (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    graspOpt I hprec helig M order α_grasp hα ectSels estSels (n + 1) =
      some (grasp I hprec helig M order α_grasp hα ectSels estSels n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [graspOpt.eq_2, ih]; dsimp only
    rw [dite_eq_left_of_eq_true
      (eq_true (isFeasible_grasp I hprec helig M order α_grasp hα ectSels estSels n)), grasp_succ]
    dsimp only; split_ifs <;> rfl

/-- After `n + 1` iterations, `graspOptMakespan` equals the coerced makespan of `grasp ... n`. -/
@[simp] theorem graspOptMakespan_succ (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    graspOptMakespan I hprec helig M order α_grasp hα ectSels estSels (n + 1) =
      ((grasp I hprec helig M order α_grasp hα ectSels estSels n).makespan I hprec
        (isFeasible_grasp I hprec helig M order α_grasp hα ectSels estSels n).digraph_isAcyclic :
        WithTop ℤ) := by
  rw [graspOptMakespan_def, graspOpt_succ]
  exact dite_eq_left_of_eq_true
    (eq_true (isFeasible_grasp I hprec helig M order α_grasp hα ectSels estSels n))

/-! ### Extremal makespan characterization, local optimality, and neighborhood variants -/

/-- **Attainment of the incumbent**: for every `n : ℕ`, there exists `t ∈ Finset.Iic n` (`t ≤ n`)
whose candidate schedule equals `grasp ... n`. -/
theorem exists_mem_Iic_grasp_eq_graspCandidate (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    ∃ t ∈ Finset.Iic n,
      grasp I hprec helig M order α_grasp hα ectSels estSels n =
        graspCandidate I hprec helig M order α_grasp hα (ectSels t) (estSels t) := by
  induction n with
  | zero => exact ⟨0, Finset.mem_Iic.mpr le_rfl, rfl⟩
  | succ n ih =>
    rw [grasp_succ]; dsimp only; split_ifs
    · exact ⟨n + 1, Finset.mem_Iic.mpr le_rfl, rfl⟩
    · obtain ⟨t, ht, heq⟩ := ih
      exact ⟨t, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp ht).trans (Nat.le_succ n)), heq⟩

private lemma makespan_grasp_succ_bounds (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    (grasp I hprec helig M order α_grasp hα ectSels estSels (n + 1)).makespan I hprec
        (isFeasible_grasp I hprec helig M order α_grasp hα ectSels estSels
          (n + 1)).digraph_isAcyclic ≤
      (grasp I hprec helig M order α_grasp hα ectSels estSels n).makespan I hprec
        (isFeasible_grasp I hprec helig M order α_grasp hα ectSels estSels n).digraph_isAcyclic ∧
    (grasp I hprec helig M order α_grasp hα ectSels estSels (n + 1)).makespan I hprec
        (isFeasible_grasp I hprec helig M order α_grasp hα ectSels estSels
          (n + 1)).digraph_isAcyclic ≤
      (graspCandidate I hprec helig M order α_grasp hα
          (ectSels (n + 1)) (estSels (n + 1))).makespan
        I hprec (isFeasible_graspCandidate I hprec helig M order α_grasp hα
          (ectSels (n + 1)) (estSels (n + 1))).digraph_isAcyclic := by
  let prev := grasp I hprec helig M order α_grasp hα ectSels estSels n
  let hprev := isFeasible_grasp I hprec helig M order α_grasp hα ectSels estSels n
  let cand :=
    graspCandidate I hprec helig M order α_grasp hα (ectSels (n + 1)) (estSels (n + 1))
  let hcand := isFeasible_graspCandidate I hprec helig M order α_grasp hα
    (ectSels (n + 1)) (estSels (n + 1))
  by_cases hlt : cand.makespan I hprec hcand.digraph_isAcyclic <
      prev.makespan I hprec hprev.digraph_isAcyclic
  · have heq : grasp I hprec helig M order α_grasp hα ectSels estSels (n + 1) = cand := by
      rw [grasp_succ]; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
    rw [makespan_congr heq hprec _ hcand.digraph_isAcyclic]; exact ⟨hlt.le, le_rfl⟩
  · have heq : grasp I hprec helig M order α_grasp hα ectSels estSels (n + 1) = prev := by
      rw [grasp_succ]; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ (hlt h).elim
    rw [makespan_congr heq hprec _ hprev.digraph_isAcyclic]; exact ⟨le_rfl, not_lt.mp hlt⟩

/-- **Makespan antitonicity of `grasp`** across restarts. -/
theorem makespan_grasp_antitone (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) :
    Antitone (fun n ↦
      (grasp I hprec helig M order α_grasp hα ectSels estSels n).makespan I hprec
        (isFeasible_grasp I hprec helig M order α_grasp hα
          ectSels estSels n).digraph_isAcyclic) :=
  antitone_nat_of_succ_le fun n ↦
    (makespan_grasp_succ_bounds I hprec helig M order α_grasp hα ectSels estSels n).1

/-- **Extended makespan antitonicity of `graspOptMakespan`** in `WithTop ℤ` starting from `⊤`. -/
theorem graspOptMakespan_antitone (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) :
    Antitone (graspOptMakespan I hprec helig M order α_grasp hα ectSels estSels) := by
  intro a b hab
  cases a with
  | zero => simp only [graspOptMakespan_zero, le_top]
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [graspOptMakespan_succ, WithTop.coe_le_coe]
      exact makespan_grasp_antitone I hprec helig M order α_grasp hα ectSels estSels (by omega)

/-- **Extremal dominance over all restarts**: for every `t ≤ n`, the incumbent makespan after
`n + 1` restarts is at most the makespan of restart `t`'s local-search candidate. -/
theorem makespan_grasp_le_graspCandidate (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) {t n : ℕ} (ht : t ≤ n) :
    (grasp I hprec helig M order α_grasp hα ectSels estSels n).makespan I hprec
      (isFeasible_grasp I hprec helig M order α_grasp hα ectSels estSels n).digraph_isAcyclic ≤
    (graspCandidate I hprec helig M order α_grasp hα (ectSels t) (estSels t)).makespan I hprec
      (isFeasible_graspCandidate I hprec helig M order α_grasp hα
        (ectSels t) (estSels t)).digraph_isAcyclic := by
  refine (makespan_grasp_antitone I hprec helig M order α_grasp hα ectSels estSels ht).trans ?_
  cases t with
  | zero => exact le_rfl
  | succ k =>
    exact (makespan_grasp_succ_bounds I hprec helig M order α_grasp hα ectSels estSels k).2

/-- For every `t ≤ n`, `grasp ... n` has makespan bounded above by
`min (makespan (randomizedECT ... t)) (makespan (randomizedEST ... t))`. -/
theorem makespan_grasp_le_min (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (M : MoveNeighborhood I)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) {t n : ℕ} (ht : t ≤ n) :
    (grasp I hprec helig M order α_grasp hα ectSels estSels n).makespan I hprec
      (isFeasible_grasp I hprec helig M order α_grasp hα ectSels estSels n).digraph_isAcyclic ≤
    min ((randomizedECT I hprec helig α_grasp hα (ectSels t)).makespan I hprec
          (isFeasible_randomizedECT I hprec helig α_grasp hα (ectSels t)).digraph_isAcyclic)
        ((randomizedEST I hprec helig α_grasp hα (estSels t)).makespan I hprec
          (isFeasible_randomizedEST I hprec helig α_grasp hα (estSels t)).digraph_isAcyclic) :=
  (makespan_grasp_le_graspCandidate I hprec helig M order α_grasp hα ectSels estSels ht).trans
    (makespan_graspCandidate_le_min I hprec helig M order α_grasp hα (ectSels t) (estSels t))

/-- **Local optimality of `grasp`** across all restarts `n : ℕ` under nonnegative processing times
when `M` consists of feasible moves covered by `order`. -/
theorem isLocallyOptimal_grasp {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k) {M : MoveNeighborhood I}
    (hM : ∀ (S : Schedule O F) (hS : S.IsFeasible I), ∀ m ∈ M S hS, (S.applyMove m).IsFeasible I)
    {order : List (RelocationMove O F)}
    (hord : ∀ (S : Schedule O F) (hS : S.IsFeasible I), ∀ m ∈ M S hS, m ∈ order)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp) (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    let S_star := grasp I hprec helig M order α_grasp hα ectSels estSels n
    let hS_star := isFeasible_grasp I hprec helig M order α_grasp hα ectSels estSels n
    S_star.IsLocallyOptimal I hprec hS_star (M S_star hS_star) := by
  intro S_star hS_star
  obtain ⟨t, _, heq⟩ :=
    exists_mem_Iic_grasp_eq_graspCandidate I hprec helig M order α_grasp hα ectSels estSels n
  exact isLocallyOptimal_congr heq.symm
    (isLocallyOptimal_graspCandidate hprec helig hp hM hord α_grasp hα (ectSels t) (estSels t))

private lemma grasp_reducedMoves_eq_fullMoves {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    grasp I hprec helig (fun S hS ↦ S.reducedMoves I hprec hS) order α_grasp hα
        ectSels estSels n =
      grasp I hprec helig (fun S _ ↦ S.fullMoves I) order α_grasp hα ectSels estSels n := by
  induction n with
  | zero =>
    exact graspCandidate_reduced_eq_full hprec helig hp order α_grasp hα (ectSels 0) (estSels 0)
  | succ n ih =>
    rw [grasp_succ, grasp_succ]; dsimp only
    have hcand := graspCandidate_reduced_eq_full hprec helig hp order α_grasp hα
      (ectSels (n + 1)) (estSels (n + 1))
    rw [makespan_congr hcand hprec _
        (isFeasible_graspCandidate I hprec helig (fun S _ ↦ S.fullMoves I) order α_grasp hα
          (ectSels (n + 1)) (estSels (n + 1))).digraph_isAcyclic,
      makespan_congr ih hprec _
        (isFeasible_grasp I hprec helig (fun S _ ↦ S.fullMoves I) order α_grasp hα
          ectSels estSels n).digraph_isAcyclic,
      hcand, ih]

/-- **Exact equivalence for `graspOpt` over reduced vs. full neighborhoods** under nonnegative
processing times. -/
theorem graspOpt_reduced_eq_full {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (order : List (RelocationMove O F)) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    graspOpt I hprec helig (fun S hS ↦ S.reducedMoves I hprec hS) order α_grasp hα
        ectSels estSels n =
      graspOpt I hprec helig (fun S _ ↦ S.fullMoves I) order α_grasp hα ectSels estSels n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [graspOpt_succ]
    exact congrArg Option.some
      (grasp_reducedMoves_eq_fullMoves hprec helig hp order α_grasp hα ectSels estSels n)

/-- Reduced-neighborhood GRASP variant (`GRASP-RN`) over `canonicalMoveOrder O F`. -/
noncomputable def graspReduced (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) : Schedule O F :=
  grasp I hprec helig (fun S hS ↦ S.reducedMoves I hprec hS) (canonicalMoveOrder O F) α_grasp hα
    ectSels estSels n
/-- Definitional unfolding of `graspReduced`. -/
lemma graspReduced_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    graspReduced I hprec helig α_grasp hα ectSels estSels n =
      grasp I hprec helig (fun S hS ↦ S.reducedMoves I hprec hS) (canonicalMoveOrder O F) α_grasp
        hα ectSels estSels n := by rfl

/-- Cropped-neighborhood GRASP variant (`GRASP-CN`) over `canonicalMoveOrder O F`. -/
noncomputable def graspCropped (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) : Schedule O F :=
  grasp I hprec helig (fun S hS ↦ S.croppedMoves I hprec hS) (canonicalMoveOrder O F) α_grasp hα
    ectSels estSels n
/-- Definitional unfolding of `graspCropped`. -/
lemma graspCropped_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    graspCropped I hprec helig α_grasp hα ectSels estSels n =
      grasp I hprec helig (fun S hS ↦ S.croppedMoves I hprec hS) (canonicalMoveOrder O F) α_grasp
        hα ectSels estSels n := by rfl

/-- Full-neighborhood GRASP variant over `canonicalMoveOrder O F`. -/
noncomputable def graspFull (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) : Schedule O F :=
  grasp I hprec helig (fun S _ ↦ S.fullMoves I) (canonicalMoveOrder O F) α_grasp hα
    ectSels estSels n
/-- Definitional unfolding of `graspFull`. -/
lemma graspFull_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    graspFull I hprec helig α_grasp hα ectSels estSels n =
      grasp I hprec helig (fun S _ ↦ S.fullMoves I) (canonicalMoveOrder O F) α_grasp hα
        ectSels estSels n := by rfl

/-- Feasibility of `graspReduced` (`GRASP-RN`) across all restarts `n : ℕ`. -/
theorem isFeasible_graspReduced (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    (graspReduced I hprec helig α_grasp hα ectSels estSels n).IsFeasible I := by
  rw [graspReduced_def]; exact isFeasible_grasp I hprec helig _ _ α_grasp hα ectSels estSels n

/-- Feasibility of `graspCropped` (`GRASP-CN`) across all restarts `n : ℕ`. -/
theorem isFeasible_graspCropped (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    (graspCropped I hprec helig α_grasp hα ectSels estSels n).IsFeasible I := by
  rw [graspCropped_def]; exact isFeasible_grasp I hprec helig _ _ α_grasp hα ectSels estSels n

/-- Feasibility of `graspFull` across all restarts `n : ℕ`. -/
theorem isFeasible_graspFull (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (α_grasp : ℝ) (hα : 0 ≤ α_grasp)
    (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    (graspFull I hprec helig α_grasp hα ectSels estSels n).IsFeasible I := by
  rw [graspFull_def]; exact isFeasible_grasp I hprec helig _ _ α_grasp hα ectSels estSels n

/-- **Exact multi-restart equivalence `graspReduced = graspFull`** under nonnegative processing
times. -/
theorem graspReduced_eq_graspFull {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp) (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    graspReduced I hprec helig α_grasp hα ectSels estSels n =
      graspFull I hprec helig α_grasp hα ectSels estSels n := by
  rw [graspReduced_def, graspFull_def]
  exact grasp_reducedMoves_eq_fullMoves hprec helig hp (canonicalMoveOrder O F) α_grasp hα
    ectSels estSels n

/-- **Full-neighborhood local optimality of `graspFull`** under nonnegative processing times. -/
theorem isLocallyOptimal_graspFull {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp) (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    let S_star := graspFull I hprec helig α_grasp hα ectSels estSels n
    let hS_star := isFeasible_graspFull I hprec helig α_grasp hα ectSels estSels n
    S_star.IsLocallyOptimal I hprec hS_star (S_star.fullMoves I) := by
  intro S_star hS_star
  exact isLocallyOptimal_congr (M := fun S _ ↦ S.fullMoves I)
    (graspFull_def I hprec helig α_grasp hα ectSels estSels n).symm
    (isLocallyOptimal_grasp hprec helig hp
      (fun _ hS _ hm ↦ Schedule.isFeasible_applyMove_of_mem_fullMoves hS hm)
      (fun S hS _ hm ↦ S.mem_canonicalMoveOrder_of_mem_fullMoves hS.queueConsistent hm)
      α_grasp hα ectSels estSels n)

/-- **Exact full-neighborhood local optimality of `graspReduced` (`GRASP-RN`)**: although
`graspReduced` searches only `Schedule.reducedMoves`, its incumbent is locally optimal across
`Schedule.fullMoves` under nonnegative processing times. -/
theorem isLocallyOptimal_graspReduced {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp) (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    let S_star := graspReduced I hprec helig α_grasp hα ectSels estSels n
    let hS_star := isFeasible_graspReduced I hprec helig α_grasp hα ectSels estSels n
    S_star.IsLocallyOptimal I hprec hS_star (S_star.fullMoves I) := by
  intro S_star hS_star
  exact isLocallyOptimal_congr (M := fun S _ ↦ S.fullMoves I)
    (graspReduced_eq_graspFull hprec helig hp α_grasp hα ectSels estSels n).symm
    (isLocallyOptimal_graspFull hprec helig hp α_grasp hα ectSels estSels n)

/-- **Cropped-neighborhood local optimality of `graspCropped` (`GRASP-CN`)** across
`Schedule.croppedMoves` under nonnegative processing times. -/
theorem isLocallyOptimal_graspCropped {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (α_grasp : ℝ) (hα : 0 ≤ α_grasp) (ectSels estSels : ℕ → RCLSelector O F) (n : ℕ) :
    let S_star := graspCropped I hprec helig α_grasp hα ectSels estSels n
    let hS_star := isFeasible_graspCropped I hprec helig α_grasp hα ectSels estSels n
    S_star.IsLocallyOptimal I hprec hS_star (S_star.croppedMoves I hprec hS_star) := by
  intro S_star hS_star
  exact isLocallyOptimal_congr (M := fun S hS ↦ S.croppedMoves I hprec hS)
    (graspCropped_def I hprec helig α_grasp hα ectSels estSels n).symm
    (isLocallyOptimal_grasp hprec helig hp
      (fun _ hS _ hm ↦ Schedule.isFeasible_applyMove_of_mem_croppedMoves hS hm)
      (fun S hS _ hm ↦ S.mem_canonicalMoveOrder_of_mem_fullMoves hS.queueConsistent
        (S.reducedMoves_subset_fullMoves I hprec hS
          (S.croppedMoves_subset_reducedMoves I hprec hS hm)))
      α_grasp hα ectSels estSels n)

end MultiStartGRASP

/-! ### Concrete calibrated non-vacuity witness on `exampleDAGInstance` -/

section NonVacuity

/-- Lexicographically minimal RCL selector on linearly ordered operation and machine types. -/
def minLexRCLSelector {O : Type u} {F : Type v} [LinearOrder O] [LinearOrder F] :
    RCLSelector O F := fun _ L hL ↦
  let L_lex : Finset (O ×ₗ F) := L.map toLex.toEmbedding
  let x := L_lex.min' hL.map
  ⟨ofLex x, by
    rcases Finset.mem_map.mp (L_lex.min'_mem hL.map) with ⟨p, hp, hpeq⟩
    exact (congrArg ofLex hpeq) ▸ hp⟩

/-- Lexicographically maximal RCL selector on linearly ordered operation and machine types. -/
def maxLexRCLSelector {O : Type u} {F : Type v} [LinearOrder O] [LinearOrder F] :
    RCLSelector O F := fun _ L hL ↦
  let L_lex : Finset (O ×ₗ F) := L.map toLex.toEmbedding
  let x := L_lex.max' hL.map
  ⟨ofLex x, by
    rcases Finset.mem_map.mp (L_lex.max'_mem hL.map) with ⟨p, hp, hpeq⟩
    exact (congrArg ofLex hpeq) ▸ hp⟩

/-- Concrete calibrated non-vacuity witness on `exampleDAGInstance` (`α_grasp = 38 / 100` for
`GRASP-RN` and `59 / 100` for `GRASP-CN`), verifying `+∞` sentinel drop, schedule feasibility,
positive makespan, full-neighborhood local optimality of `graspReduced`,
`graspReduced = graspFull`, cropped-neighborhood local optimality of `graspCropped`, and
multi-restart makespan dominance. -/
theorem grasp_nonvacuity_exampleDAGInstance :
    let I := exampleDAGInstance
    let hprec := isWellFormed_exampleDAGInstance.prec_isAcyclic
    let helig := isWellFormed_exampleDAGInstance.eligible_nonempty
    let α_rn : ℝ := 38 / 100
    let hα_rn : 0 ≤ α_rn := by norm_num
    let α_cn : ℝ := 59 / 100
    let hα_cn : 0 ≤ α_cn := by norm_num
    let ectSels : ℕ → RCLSelector (Fin 3) (Fin 2) :=
      fun r ↦ if r % 2 = 0 then minLexRCLSelector else maxLexRCLSelector
    let estSels : ℕ → RCLSelector (Fin 3) (Fin 2) :=
      fun r ↦ if r % 2 = 0 then maxLexRCLSelector else minLexRCLSelector
    let S_rn := graspReduced I hprec helig α_rn hα_rn ectSels estSels 1
    let hS_rn := isFeasible_graspReduced I hprec helig α_rn hα_rn ectSels estSels 1
    let S_cn := graspCropped I hprec helig α_cn hα_cn ectSels estSels 1
    let hS_cn := isFeasible_graspCropped I hprec helig α_cn hα_cn ectSels estSels 1
    α_rn ∈ Set.Ioc (0 : ℝ) 1 ∧ α_cn ∈ Set.Ioc (0 : ℝ) 1 ∧
      graspOptMakespan I hprec helig (fun S hS ↦ S.reducedMoves I hprec hS)
        (canonicalMoveOrder (Fin 3) (Fin 2)) α_rn hα_rn ectSels estSels 0 = ⊤ ∧
      graspOptMakespan I hprec helig (fun S hS ↦ S.reducedMoves I hprec hS)
        (canonicalMoveOrder (Fin 3) (Fin 2)) α_rn hα_rn ectSels estSels 2 < ⊤ ∧
      S_rn.IsFeasible I ∧ 0 < S_rn.makespan I hprec hS_rn.digraph_isAcyclic ∧
      S_rn.IsLocallyOptimal I hprec hS_rn (S_rn.fullMoves I) ∧
      S_rn = graspFull I hprec helig α_rn hα_rn ectSels estSels 1 ∧
      S_cn.IsLocallyOptimal I hprec hS_cn (S_cn.croppedMoves I hprec hS_cn) ∧
      S_rn.makespan I hprec hS_rn.digraph_isAcyclic ≤
        (graspReduced I hprec helig α_rn hα_rn ectSels estSels 0).makespan I hprec
          (isFeasible_graspReduced I hprec helig α_rn hα_rn ectSels estSels 0).digraph_isAcyclic ∧
      (∀ t ≤ 1, S_rn.makespan I hprec hS_rn.digraph_isAcyclic ≤
        min ((randomizedECT I hprec helig α_rn hα_rn (ectSels t)).makespan I hprec
              (isFeasible_randomizedECT I hprec helig α_rn hα_rn (ectSels t)).digraph_isAcyclic)
            ((randomizedEST I hprec helig α_rn hα_rn (estSels t)).makespan I hprec
              (isFeasible_randomizedEST I hprec helig α_rn hα_rn
                (estSels t)).digraph_isAcyclic)) := by
  intro I hprec helig α_rn hα_rn α_cn hα_cn ectSels estSels S_rn hS_rn S_cn hS_cn
  have hp : ∀ (i : Fin 3) (k : Fin 2), k ∈ I.eligible i → 0 ≤ I.procTime i k :=
    fun _ _ hk ↦ isWellFormed_exampleDAGInstance.procTime_nonneg hk
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    graspOptMakespan_zero _ _ _ _ _ _ _ _ _, ?_,
    hS_rn, makespan_pos_of_isFeasible_exampleDAGInstance hS_rn,
    isLocallyOptimal_graspReduced hprec helig hp α_rn hα_rn ectSels estSels 1,
    graspReduced_eq_graspFull hprec helig hp α_rn hα_rn ectSels estSels 1,
    isLocallyOptimal_graspCropped hprec helig hp α_cn hα_cn ectSels estSels 1,
    makespan_grasp_antitone I hprec helig _ _ α_rn hα_rn ectSels estSels (Nat.zero_le 1),
    fun t ht ↦ makespan_grasp_le_min I hprec helig _ _ α_rn hα_rn ectSels estSels ht⟩
  rw [graspOptMakespan_succ]; exact WithTop.coe_lt_top _

end NonVacuity

end Papers.arxiv_2403_16787
