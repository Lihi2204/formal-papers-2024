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

public import Papers.arxiv_2403_16787.LocalSearch
public import Papers.arxiv_2403_16787.SimulatedAnnealing

/-!
# Iterated Local Search Metaheuristic and Neighborhood Equivalence

This module formalizes the Iterated Local Search metaheuristic (`ILS`) and its reduced-neighborhood
(`ILS-RN`), cropped-neighborhood (`ILS-CN`), and full-neighborhood variants from Sections 3.1 and
4.2 of Araújo, Birgin, and Ronconi (`arXiv:2403.16787v1`), proved under standard Lean axioms:

1. **Perturbation-count bounds, state, and initialization (`ValidPerturbBounds`, `ILSState`,
   `ilsInitState`)**: models the perturbation-count interval `ellMin ≤ ellSeq t ≤ ellMax` and sets
   both `curr` and `best` to `bestConstructiveInit`, attaining
   `min (makespan deterministicECT) (makespan deterministicEST)`.
2. **Outer local-search-and-perturbation loop (`ilsStep`, `ilsIter`, `iteratedLocalSearch`,
   `ilsReduced`, `ilsCropped`, `ilsFull`)**: runs `bestImprovementLocalSearch` from `st.curr`,
   updates `st.best` on strict makespan improvement, and perturbs the local optimum for `ellP`
   steps via `perturbIter`, instantiated on reduced, cropped, and full neighborhoods.
3. **Feasibility, makespan antitonicity, local optimality, and exact reduced-vs-full equivalence**:
   proves feasibility across all iterations, incumbent makespan antitonicity, constructive and
   first-iteration local-search dominance, incumbent `M`-neighborhood local optimality after `≥ 1`
   iteration, exact iterate-by-iterate equality `ilsReduced = ilsFull`, full-neighborhood local
   optimality of `ilsReduced` after `≥ 1` iteration, and concrete witnesses on `fig1Instance` and
   `exampleDAGInstance`.

## Main declarations

- `Papers.arxiv_2403_16787.ValidPerturbBounds`,
  `Papers.arxiv_2403_16787.validPerturbBounds_iff`, `Papers.arxiv_2403_16787.ILSState`,
  `Papers.arxiv_2403_16787.ilsInitState`,
  `Papers.arxiv_2403_16787.isFeasible_curr_ilsInitState`,
  `Papers.arxiv_2403_16787.isFeasible_best_ilsInitState`,
  `Papers.arxiv_2403_16787.makespan_best_ilsInitState_eq_min`
- `Papers.arxiv_2403_16787.ilsStep`, `Papers.arxiv_2403_16787.ilsIter`,
  `Papers.arxiv_2403_16787.iteratedLocalSearch`, `Papers.arxiv_2403_16787.ilsReduced`,
  `Papers.arxiv_2403_16787.ilsCropped`, `Papers.arxiv_2403_16787.ilsFull`
- `Papers.arxiv_2403_16787.isFeasible_curr_ilsIter`,
  `Papers.arxiv_2403_16787.isFeasible_best_ilsIter`,
  `Papers.arxiv_2403_16787.isFeasible_curr_iteratedLocalSearch`,
  `Papers.arxiv_2403_16787.isFeasible_best_iteratedLocalSearch`,
  `Papers.arxiv_2403_16787.makespan_best_ilsIter_antitone`,
  `Papers.arxiv_2403_16787.makespan_best_iteratedLocalSearch_antitone`,
  `Papers.arxiv_2403_16787.makespan_best_iteratedLocalSearch_le_min`,
  `Papers.arxiv_2403_16787.makespan_best_iteratedLocalSearch_succ_le_localSearch`
- `Papers.arxiv_2403_16787.isLocallyOptimal_best_iteratedLocalSearch_succ`,
  `Papers.arxiv_2403_16787.ilsStep_reduced_eq_full`,
  `Papers.arxiv_2403_16787.ilsIter_reduced_eq_full`,
  `Papers.arxiv_2403_16787.ilsReduced_eq_ilsFull`,
  `Papers.arxiv_2403_16787.isLocallyOptimal_best_ilsReduced_succ`,
  `Papers.arxiv_2403_16787.isLocallyOptimal_best_ilsCropped_succ`,
  `Papers.arxiv_2403_16787.makespan_best_ilsIter_fig2aSchedule_lt`,
  `Papers.arxiv_2403_16787.ils_nonvacuity_exampleDAGInstance`

## Source correspondence

- `arbro2024.tex` (`arXiv:2403.16787v1`):
  - Section 3.1, Algorithm 7 (`\label{algo7}`, lines 357–393): `ValidPerturbBounds`, `ILSState`,
    `ilsInitState`, `isFeasible_curr_ilsInitState`, `isFeasible_best_ilsInitState`,
    `makespan_best_ilsInitState_eq_min`, `ilsStep`, `ilsIter`, `iteratedLocalSearch`,
    `isFeasible_curr_ilsIter`, `isFeasible_best_ilsIter`, `isFeasible_curr_iteratedLocalSearch`,
    `isFeasible_best_iteratedLocalSearch`, `makespan_best_ilsIter_antitone`,
    `makespan_best_iteratedLocalSearch_antitone`, `makespan_best_iteratedLocalSearch_le_min`,
    `makespan_best_iteratedLocalSearch_succ_le_localSearch`,
    `isLocallyOptimal_best_iteratedLocalSearch_succ`.
  - Section 4.2 (`\label{experiments}`, lines 1080–1086): `ilsReduced`, `ilsCropped`, `ilsFull`,
    `isFeasible_curr_ilsReduced`, `isFeasible_best_ilsReduced`, `isFeasible_curr_ilsCropped`,
    `isFeasible_best_ilsCropped`, `ilsStep_reduced_eq_full`, `ilsIter_reduced_eq_full`,
    `ilsReduced_eq_ilsFull`, `isLocallyOptimal_best_ilsReduced_succ`,
    `isLocallyOptimal_best_ilsCropped_succ`, `makespan_best_ilsIter_fig2aSchedule_lt`,
    `ils_nonvacuity_exampleDAGInstance`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_16787

open Digraph Relation Scheduling TauCeti

universe u v

/-! ### Perturbation-count bounds and Iterated Local Search state -/

section PerturbBoundsAndState

/-- Admissibility of a step-indexed perturbation-count sequence `ellSeq` within
`[ellMin, ellMax]`. -/
def ValidPerturbBounds (ellMin ellMax : ℕ) (ellSeq : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, ellMin ≤ ellSeq t ∧ ellSeq t ≤ ellMax

/-- Definitional unfolding of `ValidPerturbBounds`. -/
lemma validPerturbBounds_def (ellMin ellMax : ℕ) (ellSeq : ℕ → ℕ) :
    ValidPerturbBounds ellMin ellMax ellSeq = (∀ t : ℕ, ellMin ≤ ellSeq t ∧ ellSeq t ≤ ellMax) := by
  rfl

/-- Pointwise characterization of `ValidPerturbBounds`. -/
@[simp, grind =] theorem validPerturbBounds_iff {ellMin ellMax : ℕ} {ellSeq : ℕ → ℕ} :
    ValidPerturbBounds ellMin ellMax ellSeq ↔ ∀ t : ℕ, ellMin ≤ ellSeq t ∧ ellSeq t ≤ ellMax := by
  rfl

/-- Algorithm state of Iterated Local Search maintaining the current working schedule `curr` and
the best incumbent schedule `best` encountered so far. -/
@[ext]
structure ILSState (O : Type u) (F : Type v) where
  /-- Current working schedule `(f, Q)` passed to local search at the start of the iteration. -/
  curr : Schedule O F
  /-- Incumbent best schedule `(f^\star, Q^\star)` encountered so far. -/
  best : Schedule O F

end PerturbBoundsAndState

/-! ### Initialization, outer local-search-and-perturbation loop, and makespan bounds -/

section IteratedLocalSearchHelpers

variable {O : Type u} {F : Type v}

private lemma makespan_congr [Finite O] [Nonempty O] [DecidableEq O]
    {I : FJSInstance O F} {S₁ S₂ : Schedule O F} (h : S₁ = S₂) (hprec : I.prec.IsAcyclic)
    (h₁ : (S₁.digraph I).IsAcyclic) (h₂ : (S₂.digraph I).IsAcyclic) :
    S₁.makespan I hprec h₁ = S₂.makespan I hprec h₂ := by subst h; rfl

private lemma isLocallyOptimal_congr [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    {M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F)}
    {S₁ S₂ : Schedule O F} (h : S₁ = S₂) (h₁ : S₁.IsFeasible I) (h₂ : S₂.IsFeasible I) :
    S₁.IsLocallyOptimal I hprec h₁ (M S₁ h₁) ↔ S₂.IsLocallyOptimal I hprec h₂ (M S₂ h₂) := by
  subst h; rfl

end IteratedLocalSearchHelpers

section IteratedLocalSearchLoop

variable {O : Type u} {F : Type v} [Fintype O] [Fintype F] [Nonempty O]
  [DecidableEq O] [DecidableEq F]

/-- Initial Iterated Local Search state setting both `curr` and `best` to `bestConstructiveInit`. -/
noncomputable def ilsInitState (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) : ILSState O F :=
  ⟨bestConstructiveInit I hprec helig, bestConstructiveInit I hprec helig⟩

/-- Definitional unfolding of `ilsInitState`. -/
lemma ilsInitState_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) :
    ilsInitState I hprec helig =
      ⟨bestConstructiveInit I hprec helig, bestConstructiveInit I hprec helig⟩ := by rfl

/-- Working-schedule projection of `ilsInitState`. -/
@[simp] theorem curr_ilsInitState (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) :
    (ilsInitState I hprec helig).curr = bestConstructiveInit I hprec helig := by rfl

/-- Incumbent-schedule projection of `ilsInitState`. -/
@[simp] theorem best_ilsInitState (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) :
    (ilsInitState I hprec helig).best = bestConstructiveInit I hprec helig := by rfl

/-- Feasibility of `(ilsInitState I hprec helig).curr`. -/
theorem isFeasible_curr_ilsInitState (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) :
    (ilsInitState I hprec helig).curr.IsFeasible I := by
  exact isFeasible_bestConstructiveInit I hprec helig

/-- Feasibility of `(ilsInitState I hprec helig).best`. -/
theorem isFeasible_best_ilsInitState (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) :
    (ilsInitState I hprec helig).best.IsFeasible I := by
  exact isFeasible_bestConstructiveInit I hprec helig

/-- The initial incumbent makespan of `ilsInitState` equals
`min (makespan deterministicECT) (makespan deterministicEST)`. -/
theorem makespan_best_ilsInitState_eq_min (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) :
    (ilsInitState I hprec helig).best.makespan I hprec
      (isFeasible_best_ilsInitState I hprec helig).digraph_isAcyclic =
    min ((deterministicECT I hprec helig).makespan I hprec
          (isFeasible_deterministicECT I hprec helig).digraph_isAcyclic)
        ((deterministicEST I hprec helig).makespan I hprec
          (isFeasible_deterministicEST I hprec helig).digraph_isAcyclic) := by
  exact makespan_bestConstructiveInit_eq_min I hprec helig

/-- Single outer iteration of Iterated Local Search: runs `bestImprovementLocalSearch` from
`st.curr`, updates `st.best` on strict makespan improvement, and perturbs the resulting local
optimum `S'` for `ellP` relocation steps via `perturbIter` to obtain the next `curr`. -/
noncomputable def ilsStep (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellP : ℕ) (choices : ℕ → PerturbChoice O F)
    (st : ILSState O F) : ILSState O F :=
  have := Classical.propDecidable (st.curr.IsFeasible I ∧ st.best.IsFeasible I)
  if h : st.curr.IsFeasible I ∧ st.best.IsFeasible I then
    let S' := bestImprovementLocalSearch I hprec M order st.curr h.1
    let hS' := isFeasible_bestImprovementLocalSearch I hprec M order st.curr h.1
    { curr := perturbIter I helig S' choices ellP
      best := if S'.makespan I hprec hS'.digraph_isAcyclic <
          st.best.makespan I hprec h.2.digraph_isAcyclic then S' else st.best }
  else st

/-- Unfolding of `ilsStep` on any state whose `curr` and `best` schedules are feasible. -/
theorem ilsStep_of_isFeasible {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellP : ℕ) (choices : ℕ → PerturbChoice O F)
    {st : ILSState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    ilsStep I hprec helig M order ellP choices st =
      let S' := bestImprovementLocalSearch I hprec M order st.curr hcurr
      let hS' := isFeasible_bestImprovementLocalSearch I hprec M order st.curr hcurr
      { curr := perturbIter I helig S' choices ellP
        best := if S'.makespan I hprec hS'.digraph_isAcyclic <
            st.best.makespan I hprec hbest.digraph_isAcyclic then S' else st.best } := by
  dsimp only [ilsStep]; simp only [hcurr, hbest, and_self, ↓reduceDIte]

/-- `ilsStep` preserves feasibility of the working schedule `curr`. -/
theorem isFeasible_curr_ilsStep {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellP : ℕ) (choices : ℕ → PerturbChoice O F)
    {st : ILSState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    (ilsStep I hprec helig M order ellP choices st).curr.IsFeasible I := by
  rw [ilsStep_of_isFeasible hprec helig M order ellP choices hcurr hbest]
  exact isFeasible_perturbIter helig
    (isFeasible_bestImprovementLocalSearch I hprec M order st.curr hcurr) choices ellP

/-- `ilsStep` preserves feasibility of the incumbent schedule `best`. -/
theorem isFeasible_best_ilsStep {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellP : ℕ) (choices : ℕ → PerturbChoice O F)
    {st : ILSState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    (ilsStep I hprec helig M order ellP choices st).best.IsFeasible I := by
  rw [ilsStep_of_isFeasible hprec helig M order ellP choices hcurr hbest]
  dsimp only; split_ifs
  exacts [isFeasible_bestImprovementLocalSearch I hprec M order st.curr hcurr, hbest]

/-- After one `ilsStep`, `best.makespan` equals `min (makespan S') st.best.makespan`. -/
theorem makespan_best_ilsStep_eq_min {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellP : ℕ) (choices : ℕ → PerturbChoice O F)
    {st : ILSState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    (ilsStep I hprec helig M order ellP choices st).best.makespan I hprec
      (isFeasible_best_ilsStep hprec helig M order ellP choices hcurr hbest).digraph_isAcyclic =
    min ((bestImprovementLocalSearch I hprec M order st.curr hcurr).makespan I hprec
          (isFeasible_bestImprovementLocalSearch I hprec M order st.curr hcurr).digraph_isAcyclic)
        (st.best.makespan I hprec hbest.digraph_isAcyclic) := by
  let S' := bestImprovementLocalSearch I hprec M order st.curr hcurr
  let hS' := isFeasible_bestImprovementLocalSearch I hprec M order st.curr hcurr
  by_cases hlt : S'.makespan I hprec hS'.digraph_isAcyclic <
      st.best.makespan I hprec hbest.digraph_isAcyclic
  · have hb : (ilsStep I hprec helig M order ellP choices st).best = S' := by
      rw [ilsStep_of_isFeasible hprec helig M order ellP choices hcurr hbest]
      dsimp only; simp only [S', hlt, ↓reduceIte]
    rw [makespan_congr hb hprec _ hS'.digraph_isAcyclic, min_eq_left hlt.le]
  · have hb : (ilsStep I hprec helig M order ellP choices st).best = st.best := by
      rw [ilsStep_of_isFeasible hprec helig M order ellP choices hcurr hbest]
      dsimp only; simp only [S', hlt, ↓reduceIte]
    rw [makespan_congr hb hprec _ hbest.digraph_isAcyclic, min_eq_right (not_lt.mp hlt)]

/-- `ilsStep` never increases the incumbent makespan `best.makespan`. -/
theorem makespan_best_ilsStep_le {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellP : ℕ) (choices : ℕ → PerturbChoice O F)
    {st : ILSState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    (ilsStep I hprec helig M order ellP choices st).best.makespan I hprec
      (isFeasible_best_ilsStep hprec helig M order ellP choices hcurr hbest).digraph_isAcyclic ≤
    st.best.makespan I hprec hbest.digraph_isAcyclic :=
  (makespan_best_ilsStep_eq_min hprec helig M order ellP choices hcurr hbest).trans_le
    (min_le_right _ _)

/-- Multi-iteration outer loop of Iterated Local Search starting from arbitrary state `st`. -/
noncomputable def ilsIter (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (st : ILSState O F) : ℕ → ILSState O F
  | 0 => st
  | n + 1 => ilsStep I hprec helig M order (ellSeq n) (choices n)
      (ilsIter I hprec helig M order ellSeq choices st n)

/-- Zero-iteration unfolding of `ilsIter`. -/
@[simp] theorem ilsIter_zero (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (st : ILSState O F) :
    ilsIter I hprec helig M order ellSeq choices st 0 = st := by rfl

/-- Successor-iteration unfolding of `ilsIter`. -/
@[simp] theorem ilsIter_succ (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (st : ILSState O F) (n : ℕ) :
    ilsIter I hprec helig M order ellSeq choices st (n + 1) =
      ilsStep I hprec helig M order (ellSeq n) (choices n)
        (ilsIter I hprec helig M order ellSeq choices st n) := by rfl

private theorem isFeasible_ilsIter {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ) (choices : ℕ → ℕ → PerturbChoice O F)
    {st : ILSState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    ∀ n : ℕ, (ilsIter I hprec helig M order ellSeq choices st n).curr.IsFeasible I ∧
      (ilsIter I hprec helig M order ellSeq choices st n).best.IsFeasible I
  | 0 => ⟨hcurr, hbest⟩
  | n + 1 =>
    let ih := isFeasible_ilsIter hprec helig M order ellSeq choices hcurr hbest n
    ⟨isFeasible_curr_ilsStep hprec helig M order (ellSeq n) (choices n) ih.1 ih.2,
     isFeasible_best_ilsStep hprec helig M order (ellSeq n) (choices n) ih.1 ih.2⟩

/-- `ilsIter` preserves feasibility of the working schedule `curr` across all iterations `n`. -/
theorem isFeasible_curr_ilsIter {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ) (choices : ℕ → ℕ → PerturbChoice O F)
    {st : ILSState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) (n : ℕ) :
    (ilsIter I hprec helig M order ellSeq choices st n).curr.IsFeasible I :=
  (isFeasible_ilsIter hprec helig M order ellSeq choices hcurr hbest n).1

/-- `ilsIter` preserves feasibility of the incumbent schedule `best` across all iterations `n`. -/
theorem isFeasible_best_ilsIter {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ) (choices : ℕ → ℕ → PerturbChoice O F)
    {st : ILSState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) (n : ℕ) :
    (ilsIter I hprec helig M order ellSeq choices st n).best.IsFeasible I :=
  (isFeasible_ilsIter hprec helig M order ellSeq choices hcurr hbest n).2

/-- **Incumbent makespan antitonicity along `ilsIter`** from any feasible `(curr, best)` state. -/
theorem makespan_best_ilsIter_antitone {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ) (choices : ℕ → ℕ → PerturbChoice O F)
    {st : ILSState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) :
    Antitone (fun n : ℕ ↦
      (ilsIter I hprec helig M order ellSeq choices st n).best.makespan I hprec
        (isFeasible_best_ilsIter hprec helig M order ellSeq choices hcurr hbest
          n).digraph_isAcyclic) := by
  exact antitone_nat_of_succ_le fun n ↦
    makespan_best_ilsStep_le hprec helig M order (ellSeq n) (choices n)
      (isFeasible_curr_ilsIter hprec helig M order ellSeq choices hcurr hbest n)
      (isFeasible_best_ilsIter hprec helig M order ellSeq choices hcurr hbest n)

/-- After `n + 1` iterations of `ilsIter` from `st`, `best.makespan` is bounded above by the
makespan of `bestImprovementLocalSearch` applied to `st.curr`. -/
theorem makespan_best_ilsIter_succ_le_localSearch {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ) (choices : ℕ → ℕ → PerturbChoice O F)
    {st : ILSState O F} (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I) (n : ℕ) :
    (ilsIter I hprec helig M order ellSeq choices st (n + 1)).best.makespan I hprec
      (isFeasible_best_ilsIter hprec helig M order ellSeq choices hcurr hbest
        (n + 1)).digraph_isAcyclic ≤
    (bestImprovementLocalSearch I hprec M order st.curr hcurr).makespan I hprec
      (isFeasible_bestImprovementLocalSearch I hprec M order st.curr hcurr).digraph_isAcyclic := by
  exact (makespan_best_ilsIter_antitone hprec helig M order ellSeq choices hcurr hbest
    (Nat.succ_le_succ (Nat.zero_le n))).trans
    ((makespan_best_ilsStep_eq_min hprec helig M order (ellSeq 0) (choices 0) hcurr hbest).trans_le
      (min_le_left _ _))

/-- Complete Iterated Local Search metaheuristic (`ILS`) initialized at `ilsInitState I hprec helig`
and executed for `n` outer local-search-and-perturbation iterations. -/
noncomputable def iteratedLocalSearch (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) : ILSState O F :=
  ilsIter I hprec helig M order ellSeq choices (ilsInitState I hprec helig) n

/-- Definitional unfolding of `iteratedLocalSearch`. -/
lemma iteratedLocalSearch_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    iteratedLocalSearch I hprec helig M order ellSeq choices n =
      ilsIter I hprec helig M order ellSeq choices (ilsInitState I hprec helig) n := by rfl

/-- Zero-iteration unfolding of `iteratedLocalSearch`. -/
@[simp] theorem iteratedLocalSearch_zero (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) :
    iteratedLocalSearch I hprec helig M order ellSeq choices 0 = ilsInitState I hprec helig := by
  rfl

/-- Successor-iteration unfolding of `iteratedLocalSearch`. -/
@[simp] theorem iteratedLocalSearch_succ (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    iteratedLocalSearch I hprec helig M order ellSeq choices (n + 1) =
      ilsStep I hprec helig M order (ellSeq n) (choices n)
        (iteratedLocalSearch I hprec helig M order ellSeq choices n) := by rfl

/-- **Working-schedule feasibility of `iteratedLocalSearch`** across all iterations `n`. -/
theorem isFeasible_curr_iteratedLocalSearch (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    (iteratedLocalSearch I hprec helig M order ellSeq choices n).curr.IsFeasible I := by
  exact isFeasible_curr_ilsIter hprec helig M order ellSeq choices
    (isFeasible_curr_ilsInitState I hprec helig) (isFeasible_best_ilsInitState I hprec helig) n

/-- **Incumbent-schedule feasibility of `iteratedLocalSearch`** across all iterations `n`. -/
theorem isFeasible_best_iteratedLocalSearch (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    (iteratedLocalSearch I hprec helig M order ellSeq choices n).best.IsFeasible I := by
  exact isFeasible_best_ilsIter hprec helig M order ellSeq choices
    (isFeasible_curr_ilsInitState I hprec helig) (isFeasible_best_ilsInitState I hprec helig) n

/-- **Incumbent makespan antitonicity of `iteratedLocalSearch`** in the outer iteration `n`. -/
theorem makespan_best_iteratedLocalSearch_antitone (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) :
    Antitone (fun n : ℕ ↦
      (iteratedLocalSearch I hprec helig M order ellSeq choices n).best.makespan I hprec
        (isFeasible_best_iteratedLocalSearch I hprec helig M order ellSeq choices
          n).digraph_isAcyclic) := by
  exact makespan_best_ilsIter_antitone hprec helig M order ellSeq choices
    (isFeasible_curr_ilsInitState I hprec helig) (isFeasible_best_ilsInitState I hprec helig)

/-- **Constructive-initializer dominance of `iteratedLocalSearch`**: for every `n`, `best.makespan`
never exceeds `min (makespan deterministicECT) (makespan deterministicEST)`. -/
theorem makespan_best_iteratedLocalSearch_le_min (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    (iteratedLocalSearch I hprec helig M order ellSeq choices n).best.makespan I hprec
      (isFeasible_best_iteratedLocalSearch I hprec helig M order ellSeq choices
        n).digraph_isAcyclic ≤
    min ((deterministicECT I hprec helig).makespan I hprec
          (isFeasible_deterministicECT I hprec helig).digraph_isAcyclic)
        ((deterministicEST I hprec helig).makespan I hprec
          (isFeasible_deterministicEST I hprec helig).digraph_isAcyclic) := by
  exact (makespan_best_iteratedLocalSearch_antitone I hprec helig M order ellSeq choices
    (Nat.zero_le n)).trans_eq (makespan_best_ilsInitState_eq_min I hprec helig)

/-- **First-iteration local-search dominance**: after `n + 1` outer iterations, `best.makespan` is
at most that of `bestImprovementLocalSearch` started from `bestConstructiveInit`. -/
theorem makespan_best_iteratedLocalSearch_succ_le_localSearch (I : FJSInstance O F)
    (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    (iteratedLocalSearch I hprec helig M order ellSeq choices (n + 1)).best.makespan I hprec
      (isFeasible_best_iteratedLocalSearch I hprec helig M order ellSeq choices
        (n + 1)).digraph_isAcyclic ≤
    (bestImprovementLocalSearch I hprec M order (bestConstructiveInit I hprec helig)
      (isFeasible_bestConstructiveInit I hprec helig)).makespan I hprec
      (isFeasible_bestImprovementLocalSearch I hprec M order (bestConstructiveInit I hprec helig)
        (isFeasible_bestConstructiveInit I hprec helig)).digraph_isAcyclic := by
  exact makespan_best_ilsIter_succ_le_localSearch hprec helig M order ellSeq choices
    (isFeasible_curr_ilsInitState I hprec helig) (isFeasible_best_ilsInitState I hprec helig) n

/-! ### Incumbent local optimality, neighborhood variants, and exact reduced-vs-full equivalence -/

private theorem isLocallyOptimal_best_ilsStep_aux {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    {M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F)}
    (hM : ∀ (S : Schedule O F) (hS : S.IsFeasible I), ∀ m ∈ M S hS, (S.applyMove m).IsFeasible I)
    {order : List (RelocationMove O F)}
    (hord : ∀ (S : Schedule O F) (hS : S.IsFeasible I), ∀ m ∈ M S hS, m ∈ order)
    (ellP : ℕ) (choices : ℕ → PerturbChoice O F) {st : ILSState O F}
    (hcurr : st.curr.IsFeasible I) (hbest : st.best.IsFeasible I)
    (hinit : st.best.IsLocallyOptimal I hprec hbest (M st.best hbest) ∨ st.curr = st.best) :
    let B := (ilsStep I hprec helig M order ellP choices st).best
    let hB := isFeasible_best_ilsStep hprec helig M order ellP choices hcurr hbest
    B.IsLocallyOptimal I hprec hB (M B hB) := by
  intro B hB
  let S' := bestImprovementLocalSearch I hprec M order st.curr hcurr
  let hS' := isFeasible_bestImprovementLocalSearch I hprec M order st.curr hcurr
  have hopt_S' : S'.IsLocallyOptimal I hprec hS' (M S' hS') :=
    isLocallyOptimal_bestImprovementLocalSearch hprec hp hM hord st.curr hcurr
  by_cases hlt : S'.makespan I hprec hS'.digraph_isAcyclic <
      st.best.makespan I hprec hbest.digraph_isAcyclic
  · have hb : B = S' := by
      dsimp only [B]; rw [ilsStep_of_isFeasible hprec helig M order ellP choices hcurr hbest]
      dsimp only; simp only [S', hlt, ↓reduceIte]
    exact (isLocallyOptimal_congr hprec hb hB hS').mpr hopt_S'
  · have hb : B = st.best := by
      dsimp only [B]; rw [ilsStep_of_isFeasible hprec helig M order ellP choices hcurr hbest]
      dsimp only; simp only [S', hlt, ↓reduceIte]
    rcases hinit with hopt | heq_cb
    · exact (isLocallyOptimal_congr hprec hb hB hbest).mpr hopt
    · have hge : st.curr.makespan I hprec hcurr.digraph_isAcyclic ≤
          S'.makespan I hprec hS'.digraph_isAcyclic :=
        (makespan_congr heq_cb hprec hcurr.digraph_isAcyclic hbest.digraph_isAcyclic).le.trans
          (not_lt.mp hlt)
      have hS'_eq : S' = st.best :=
        (bestImprovementLocalSearch_eq_self_of_makespan_ge hprec hp M order st.curr hcurr hge).trans
          heq_cb
      exact (isLocallyOptimal_congr hprec (hb.trans hS'_eq.symm) hB hS').mpr hopt_S'

/-- **Incumbent local optimality of `iteratedLocalSearch` after at least one outer iteration**:
under nonnegative eligible processing times, feasible moves `hM`, and scan-order coverage `hord`,
`(iteratedLocalSearch ... (n + 1)).best` is locally optimal over `M` for every `n : ℕ`. -/
theorem isLocallyOptimal_best_iteratedLocalSearch_succ {I : FJSInstance O F}
    (hprec : I.prec.IsAcyclic) (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    {M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F)}
    (hM : ∀ (S : Schedule O F) (hS : S.IsFeasible I), ∀ m ∈ M S hS, (S.applyMove m).IsFeasible I)
    {order : List (RelocationMove O F)}
    (hord : ∀ (S : Schedule O F) (hS : S.IsFeasible I), ∀ m ∈ M S hS, m ∈ order)
    (ellSeq : ℕ → ℕ) (choices : ℕ → ℕ → PerturbChoice O F) :
    ∀ n : ℕ,
      let B := (iteratedLocalSearch I hprec helig M order ellSeq choices (n + 1)).best
      let hB := isFeasible_best_iteratedLocalSearch I hprec helig M order ellSeq choices (n + 1)
      B.IsLocallyOptimal I hprec hB (M B hB)
  | 0 => by
    exact isLocallyOptimal_best_ilsStep_aux hprec helig hp hM hord (ellSeq 0) (choices 0)
      (isFeasible_curr_ilsInitState I hprec helig) (isFeasible_best_ilsInitState I hprec helig)
      (.inr rfl)
  | n + 1 => by
    exact isLocallyOptimal_best_ilsStep_aux hprec helig hp hM hord
      (ellSeq (n + 1)) (choices (n + 1))
      (isFeasible_curr_iteratedLocalSearch I hprec helig M order ellSeq choices (n + 1))
      (isFeasible_best_iteratedLocalSearch I hprec helig M order ellSeq choices (n + 1))
      (.inl (isLocallyOptimal_best_iteratedLocalSearch_succ hprec helig hp hM hord
        ellSeq choices n))

/-- Reduced-neighborhood Iterated Local Search (`ILS-RN`) over `Schedule.reducedMoves` and
`canonicalMoveOrder O F`. -/
noncomputable def ilsReduced (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) : ILSState O F :=
  iteratedLocalSearch I hprec helig (fun S hS ↦ S.reducedMoves I hprec hS)
    (canonicalMoveOrder O F) ellSeq choices n

/-- Definitional unfolding of `ilsReduced`. -/
lemma ilsReduced_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    ilsReduced I hprec helig ellSeq choices n =
      iteratedLocalSearch I hprec helig (fun S hS ↦ S.reducedMoves I hprec hS)
        (canonicalMoveOrder O F) ellSeq choices n := by rfl

/-- Cropped-neighborhood Iterated Local Search (`ILS-CN`) over `Schedule.croppedMoves` and
`canonicalMoveOrder O F`. -/
noncomputable def ilsCropped (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) : ILSState O F :=
  iteratedLocalSearch I hprec helig (fun S hS ↦ S.croppedMoves I hprec hS)
    (canonicalMoveOrder O F) ellSeq choices n

/-- Definitional unfolding of `ilsCropped`. -/
lemma ilsCropped_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    ilsCropped I hprec helig ellSeq choices n =
      iteratedLocalSearch I hprec helig (fun S hS ↦ S.croppedMoves I hprec hS)
        (canonicalMoveOrder O F) ellSeq choices n := by rfl

/-- Full-neighborhood Iterated Local Search over `Schedule.fullMoves` and
`canonicalMoveOrder O F`. -/
noncomputable def ilsFull (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) : ILSState O F :=
  iteratedLocalSearch I hprec helig (fun S _ ↦ S.fullMoves I)
    (canonicalMoveOrder O F) ellSeq choices n

/-- Definitional unfolding of `ilsFull`. -/
lemma ilsFull_def (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    ilsFull I hprec helig ellSeq choices n =
      iteratedLocalSearch I hprec helig (fun S _ ↦ S.fullMoves I)
        (canonicalMoveOrder O F) ellSeq choices n := by rfl

/-- Working-schedule feasibility of `ilsReduced` across all iterations `n`. -/
theorem isFeasible_curr_ilsReduced (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    (ilsReduced I hprec helig ellSeq choices n).curr.IsFeasible I := by
  exact isFeasible_curr_iteratedLocalSearch I hprec helig _ _ ellSeq choices n

/-- Incumbent-schedule feasibility of `ilsReduced` across all iterations `n`. -/
theorem isFeasible_best_ilsReduced (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    (ilsReduced I hprec helig ellSeq choices n).best.IsFeasible I := by
  exact isFeasible_best_iteratedLocalSearch I hprec helig _ _ ellSeq choices n

/-- Working-schedule feasibility of `ilsCropped` across all iterations `n`. -/
theorem isFeasible_curr_ilsCropped (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    (ilsCropped I hprec helig ellSeq choices n).curr.IsFeasible I := by
  exact isFeasible_curr_iteratedLocalSearch I hprec helig _ _ ellSeq choices n

/-- Incumbent-schedule feasibility of `ilsCropped` across all iterations `n`. -/
theorem isFeasible_best_ilsCropped (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    (ilsCropped I hprec helig ellSeq choices n).best.IsFeasible I := by
  exact isFeasible_best_iteratedLocalSearch I hprec helig _ _ ellSeq choices n

/-- Constructive-initializer dominance of `ilsReduced` across all iterations `n`. -/
theorem makespan_best_ilsReduced_le_min (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    (ilsReduced I hprec helig ellSeq choices n).best.makespan I hprec
      (isFeasible_best_ilsReduced I hprec helig ellSeq choices n).digraph_isAcyclic ≤
    min ((deterministicECT I hprec helig).makespan I hprec
          (isFeasible_deterministicECT I hprec helig).digraph_isAcyclic)
        ((deterministicEST I hprec helig).makespan I hprec
          (isFeasible_deterministicEST I hprec helig).digraph_isAcyclic) := by
  exact makespan_best_iteratedLocalSearch_le_min I hprec helig _ _ ellSeq choices n

/-- Constructive-initializer dominance of `ilsCropped` across all iterations `n`. -/
theorem makespan_best_ilsCropped_le_min (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    (ilsCropped I hprec helig ellSeq choices n).best.makespan I hprec
      (isFeasible_best_ilsCropped I hprec helig ellSeq choices n).digraph_isAcyclic ≤
    min ((deterministicECT I hprec helig).makespan I hprec
          (isFeasible_deterministicECT I hprec helig).digraph_isAcyclic)
        ((deterministicEST I hprec helig).makespan I hprec
          (isFeasible_deterministicEST I hprec helig).digraph_isAcyclic) := by
  exact makespan_best_iteratedLocalSearch_le_min I hprec helig _ _ ellSeq choices n

/-- **Single-iteration equivalence between reduced and full neighborhoods**: under nonnegative
eligible processing times, `ilsStep` over `Schedule.reducedMoves` equals `ilsStep` over
`Schedule.fullMoves`. -/
theorem ilsStep_reduced_eq_full {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (order : List (RelocationMove O F)) (ellP : ℕ) (choices : ℕ → PerturbChoice O F)
    (st : ILSState O F) :
    ilsStep I hprec helig (fun S hS ↦ S.reducedMoves I hprec hS) order ellP choices st =
      ilsStep I hprec helig (fun S _ ↦ S.fullMoves I) order ellP choices st := by
  by_cases h : st.curr.IsFeasible I ∧ st.best.IsFeasible I
  · rw [ilsStep_of_isFeasible hprec helig _ order ellP choices h.1 h.2,
      ilsStep_of_isFeasible hprec helig _ order ellP choices h.1 h.2]
    dsimp only
    have heq := bestImprovementLocalSearch_reduced_eq_full hprec hp order st.curr h.1
    have hmk := makespan_congr heq hprec
      (isFeasible_bestImprovementLocalSearch I hprec (fun S hS ↦ S.reducedMoves I hprec hS)
        order st.curr h.1).digraph_isAcyclic
      (isFeasible_bestImprovementLocalSearch I hprec (fun S _ ↦ S.fullMoves I)
        order st.curr h.1).digraph_isAcyclic
    ext1 <;> dsimp only
    · rw [heq]
    · rw [hmk, heq]
  · dsimp only [ilsStep]; simp only [h, ↓reduceDIte]

/-- **All-iterates equivalence for `ilsIter` between reduced and full neighborhoods**: under
nonnegative eligible processing times, every outer iterate `n` over `Schedule.reducedMoves` equals
outer iterate `n` over `Schedule.fullMoves`. -/
theorem ilsIter_reduced_eq_full {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (order : List (RelocationMove O F)) (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice O F) (st : ILSState O F) :
    ∀ n : ℕ,
      ilsIter I hprec helig (fun S hS ↦ S.reducedMoves I hprec hS) order ellSeq choices st n =
        ilsIter I hprec helig (fun S _ ↦ S.fullMoves I) order ellSeq choices st n
  | 0 => by rfl
  | n + 1 => by
    rw [ilsIter_succ, ilsIter_succ,
      ilsIter_reduced_eq_full hprec helig hp order ellSeq choices st n,
      ilsStep_reduced_eq_full hprec helig hp order (ellSeq n) (choices n)]

/-- **Exact iterate-by-iterate equivalence between `ilsReduced` and `ilsFull`**: under nonnegative
eligible processing times, `ilsReduced` and `ilsFull` produce the exact same `(curr, best)` state
at every outer iteration `n : ℕ`. -/
theorem ilsReduced_eq_ilsFull {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (ellSeq : ℕ → ℕ) (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    ilsReduced I hprec helig ellSeq choices n = ilsFull I hprec helig ellSeq choices n := by
  exact ilsIter_reduced_eq_full hprec helig hp (canonicalMoveOrder O F) ellSeq choices
    (ilsInitState I hprec helig) n

/-- **Exact full-neighborhood local optimality of `ilsReduced` after at least one outer iteration**:
although `ilsReduced` explores only `Schedule.reducedMoves`, its incumbent schedule `B` after
`n + 1` iterations is locally optimal over the entire `B.fullMoves I` neighborhood. -/
theorem isLocallyOptimal_best_ilsReduced_succ {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (ellSeq : ℕ → ℕ) (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    let B := (ilsReduced I hprec helig ellSeq choices (n + 1)).best
    let hB := isFeasible_best_ilsReduced I hprec helig ellSeq choices (n + 1)
    B.IsLocallyOptimal I hprec hB (B.fullMoves I) := by
  intro B hB
  have hopt_full := isLocallyOptimal_best_iteratedLocalSearch_succ hprec helig hp
    (M := fun S _ ↦ S.fullMoves I)
    (fun _ hS _ hm ↦ Schedule.isFeasible_applyMove_of_mem_fullMoves hS hm)
    (fun S hS _ hm ↦ S.mem_canonicalMoveOrder_of_mem_fullMoves hS.queueConsistent hm)
    ellSeq choices n
  have heq : B = (ilsFull I hprec helig ellSeq choices (n + 1)).best :=
    congrArg ILSState.best (ilsReduced_eq_ilsFull hprec helig hp ellSeq choices (n + 1))
  exact (isLocallyOptimal_congr (M := fun S _ ↦ S.fullMoves I) hprec heq hB
    (isFeasible_best_iteratedLocalSearch I hprec helig _ _ ellSeq choices (n + 1))).mpr hopt_full

/-- **Cropped-neighborhood local optimality of `ilsCropped` after at least one outer iteration**:
under nonnegative eligible processing times, `(ilsCropped ... (n + 1)).best` is locally optimal over
`Schedule.croppedMoves`. -/
theorem isLocallyOptimal_best_ilsCropped_succ {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (helig : ∀ i : O, (I.eligible i).Nonempty)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (ellSeq : ℕ → ℕ) (choices : ℕ → ℕ → PerturbChoice O F) (n : ℕ) :
    let B := (ilsCropped I hprec helig ellSeq choices (n + 1)).best
    let hB := isFeasible_best_ilsCropped I hprec helig ellSeq choices (n + 1)
    B.IsLocallyOptimal I hprec hB (B.croppedMoves I hprec hB) := by
  exact isLocallyOptimal_best_iteratedLocalSearch_succ hprec helig hp
    (M := fun S hS ↦ S.croppedMoves I hprec hS)
    (fun _ hS _ hm ↦ Schedule.isFeasible_applyMove_of_mem_croppedMoves hS hm)
    (fun S hS _ hm ↦ S.mem_canonicalMoveOrder_of_mem_fullMoves hS.queueConsistent
      (S.reducedMoves_subset_fullMoves I hprec hS
        (S.croppedMoves_subset_reducedMoves I hprec hS hm)))
    ellSeq choices n

end IteratedLocalSearchLoop

/-! ### Concrete non-vacuity and strict-improvement witnesses -/

section NonVacuity

/-- Starting `ilsIter` with `Schedule.reducedMoves` on `fig1Instance` from
`⟨fig2aSchedule, fig2aSchedule⟩` (`makespan = 658`) strictly reduces the incumbent makespan below
`658` after `n + 1` outer iterations for every perturbation sequence. -/
theorem makespan_best_ilsIter_fig2aSchedule_lt (ellSeq : ℕ → ℕ)
    (choices : ℕ → ℕ → PerturbChoice (Fin 5) (Fin 2)) (n : ℕ) :
    let hI := isWellFormed_fig1Instance
    let st₀ : ILSState (Fin 5) (Fin 2) := ⟨fig2aSchedule, fig2aSchedule⟩
    (ilsIter fig1Instance hI.prec_isAcyclic hI.eligible_nonempty
      (fun S hS ↦ S.reducedMoves fig1Instance hI.prec_isAcyclic hS)
      (canonicalMoveOrder (Fin 5) (Fin 2)) ellSeq choices st₀ (n + 1)).best.makespan
      fig1Instance hI.prec_isAcyclic
      (isFeasible_best_ilsIter hI.prec_isAcyclic hI.eligible_nonempty
        (fun S hS ↦ S.reducedMoves fig1Instance hI.prec_isAcyclic hS)
        (canonicalMoveOrder (Fin 5) (Fin 2)) ellSeq choices
        isFeasible_fig2aSchedule isFeasible_fig2aSchedule (n + 1)).digraph_isAcyclic <
      fig2aSchedule.makespan fig1Instance hI.prec_isAcyclic
        isFeasible_fig2aSchedule.digraph_isAcyclic := by
  intro hI st₀
  have hp : ∀ (i : Fin 5) (k : Fin 2),
      k ∈ fig1Instance.eligible i → 0 ≤ fig1Instance.procTime i k :=
    fun _ _ hk ↦ hI.procTime_nonneg hk
  have hdom := makespan_best_ilsIter_succ_le_localSearch hI.prec_isAcyclic hI.eligible_nonempty
    (fun S hS ↦ S.reducedMoves fig1Instance hI.prec_isAcyclic hS)
    (canonicalMoveOrder (Fin 5) (Fin 2)) ellSeq choices (st := st₀)
    isFeasible_fig2aSchedule isFeasible_fig2aSchedule n
  have heq_rf := bestImprovementLocalSearch_reduced_eq_full hI.prec_isAcyclic hp
    (canonicalMoveOrder (Fin 5) (Fin 2)) fig2aSchedule isFeasible_fig2aSchedule
  let S_full := bestImprovementLocalSearch fig1Instance hI.prec_isAcyclic
    (fun S _ ↦ S.fullMoves fig1Instance) (canonicalMoveOrder (Fin 5) (Fin 2))
    fig2aSchedule isFeasible_fig2aSchedule
  let hS_full := isFeasible_bestImprovementLocalSearch fig1Instance hI.prec_isAcyclic
    (fun S _ ↦ S.fullMoves fig1Instance) (canonicalMoveOrder (Fin 5) (Fin 2))
    fig2aSchedule isFeasible_fig2aSchedule
  have hlt_full : S_full.makespan fig1Instance hI.prec_isAcyclic hS_full.digraph_isAcyclic <
      fig2aSchedule.makespan fig1Instance hI.prec_isAcyclic
        isFeasible_fig2aSchedule.digraph_isAcyclic := by
    by_contra hge; push Not at hge
    have hself := bestImprovementLocalSearch_eq_self_of_makespan_ge hI.prec_isAcyclic hp
      (fun S _ ↦ S.fullMoves fig1Instance) (canonicalMoveOrder (Fin 5) (Fin 2))
      fig2aSchedule isFeasible_fig2aSchedule hge
    have hopt_full := isLocallyOptimal_bestImprovementLocalSearch hI.prec_isAcyclic hp
      (M := fun S _ ↦ S.fullMoves fig1Instance)
      (fun _ hS _ hm ↦ Schedule.isFeasible_applyMove_of_mem_fullMoves hS hm)
      (fun S hS _ hm ↦ S.mem_canonicalMoveOrder_of_mem_fullMoves hS.queueConsistent hm)
      fig2aSchedule isFeasible_fig2aSchedule
    have hopt_2a := (isLocallyOptimal_congr (M := fun S _ ↦ S.fullMoves fig1Instance)
      hI.prec_isAcyclic hself hS_full isFeasible_fig2aSchedule).mp hopt_full
    obtain ⟨heq_2b, ⟨hacyc_m, hlt_m⟩, -⟩ := croppedMovesWith_misses_improving_move_fig2a
    have hm_full : (⟨1, 1, 2⟩ : RelocationMove (Fin 5) (Fin 2)) ∈
        fig2aSchedule.fullMoves fig1Instance :=
      (fig2aSchedule.mem_fullMoves_iff_isFeasible_applyMove isFeasible_fig2aSchedule
        (by decide) (by decide)).mpr (heq_2b.symm ▸ isFeasible_fig2bSchedule)
    exact hlt_m.not_ge (Schedule.isLocallyOptimal_iff.mp hopt_2a ⟨1, 1, 2⟩ hm_full hacyc_m)
  exact (hdom.trans_eq (makespan_congr heq_rf hI.prec_isAcyclic _
    hS_full.digraph_isAcyclic)).trans_lt hlt_full

/-- Concrete non-vacuity witness on `exampleDAGInstance` simultaneously verifying calibrated
perturbation-count bounds (`[2, 4]` and `[1, 3]`), working and incumbent schedule feasibility,
strictly positive incumbent makespan, full-neighborhood local optimality of `ilsReduced`, exact
equality `ilsReduced = ilsFull`, local-search dominance, and constructive-initializer dominance. -/
theorem ils_nonvacuity_exampleDAGInstance :
    let hprec := isWellFormed_exampleDAGInstance.prec_isAcyclic
    let helig := isWellFormed_exampleDAGInstance.eligible_nonempty
    let ellSeq : ℕ → ℕ := fun _ ↦ 2
    let choices : ℕ → ℕ → PerturbChoice (Fin 3) (Fin 2) :=
      fun t i ↦ minPerturbChoice ⟨(t + i) % 3, Nat.mod_lt _ (by decide)⟩
    let st := ilsReduced exampleDAGInstance hprec helig ellSeq choices 2
    let hB := isFeasible_best_ilsReduced exampleDAGInstance hprec helig ellSeq choices 2
    ValidPerturbBounds 2 4 ellSeq ∧
      ValidPerturbBounds 1 3 ellSeq ∧
      st.curr.IsFeasible exampleDAGInstance ∧
      st.best.IsFeasible exampleDAGInstance ∧
      0 < st.best.makespan exampleDAGInstance hprec hB.digraph_isAcyclic ∧
      st.best.IsLocallyOptimal exampleDAGInstance hprec hB
        (st.best.fullMoves exampleDAGInstance) ∧
      st = ilsFull exampleDAGInstance hprec helig ellSeq choices 2 ∧
      st.best.makespan exampleDAGInstance hprec hB.digraph_isAcyclic ≤
        (bestImprovementLocalSearch exampleDAGInstance hprec
          (fun S hS ↦ S.reducedMoves exampleDAGInstance hprec hS)
          (canonicalMoveOrder (Fin 3) (Fin 2))
          (bestConstructiveInit exampleDAGInstance hprec helig)
          (isFeasible_bestConstructiveInit exampleDAGInstance hprec helig)).makespan
          exampleDAGInstance hprec
          (isFeasible_bestImprovementLocalSearch exampleDAGInstance hprec
            (fun S hS ↦ S.reducedMoves exampleDAGInstance hprec hS)
            (canonicalMoveOrder (Fin 3) (Fin 2))
            (bestConstructiveInit exampleDAGInstance hprec helig)
            (isFeasible_bestConstructiveInit exampleDAGInstance hprec helig)).digraph_isAcyclic ∧
      st.best.makespan exampleDAGInstance hprec hB.digraph_isAcyclic ≤
        min ((deterministicECT exampleDAGInstance hprec helig).makespan exampleDAGInstance hprec
              (isFeasible_deterministicECT exampleDAGInstance hprec helig).digraph_isAcyclic)
            ((deterministicEST exampleDAGInstance hprec helig).makespan exampleDAGInstance hprec
              (isFeasible_deterministicEST exampleDAGInstance hprec helig).digraph_isAcyclic) := by
  intro hprec helig ellSeq choices st hB
  refine ⟨validPerturbBounds_iff.mpr fun _ ↦ ⟨by decide, by decide⟩,
    validPerturbBounds_iff.mpr fun _ ↦ ⟨by decide, by decide⟩,
    isFeasible_curr_ilsReduced exampleDAGInstance hprec helig ellSeq choices 2,
    hB,
    makespan_pos_of_isFeasible_exampleDAGInstance hB,
    isLocallyOptimal_best_ilsReduced_succ hprec helig
      (fun _ _ hk ↦ isWellFormed_exampleDAGInstance.procTime_nonneg hk) ellSeq choices 1,
    ilsReduced_eq_ilsFull hprec helig
      (fun _ _ hk ↦ isWellFormed_exampleDAGInstance.procTime_nonneg hk) ellSeq choices 2,
    makespan_best_iteratedLocalSearch_succ_le_localSearch exampleDAGInstance hprec helig
      (fun S hS ↦ S.reducedMoves exampleDAGInstance hprec hS)
      (canonicalMoveOrder (Fin 3) (Fin 2)) ellSeq choices 1,
    makespan_best_ilsReduced_le_min exampleDAGInstance hprec helig ellSeq choices 2⟩

end NonVacuity

end Papers.arxiv_2403_16787
