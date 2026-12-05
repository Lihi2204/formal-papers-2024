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

public import Papers.arxiv_2403_16787.NeighborhoodReduction

/-!
# Relocation Neighborhoods, Six Local Search Variations, and Exact Iterate Equivalence

This module formalizes the finite single-operation relocation neighborhoods, best-improvement and
first-improvement local search procedures, the six neighborhood-by-pivot variations, and the exact
stepwise and all-iterates equivalence between reduced-neighborhood and full-neighborhood local
search from Sections 2 and 4.1 of Araújo, Birgin, and Ronconi (`arXiv:2403.16787v1`):

1. **Finite relocation move sets (`Schedule.allCandidateMoves`, `Schedule.fullMoves`,
   `Schedule.reducedUpperBound`, `Schedule.reducedMovesWith`, `Schedule.reducedMoves`,
   `Schedule.croppedMovesWith`, `Schedule.croppedMoves`)**: membership characterizations,
   inclusions `cropped ⊆ reduced ⊆ full`, feasibility preservation, nonemptiness via self-moves,
   exact preservation of strictly improving moves under `Schedule.reducedMovesWith`, and strict
   loss of an improving move under `Schedule.croppedMovesWith` on `fig1Instance` and
   `fig2aSchedule`.
2. **Single-step neighborhood search (`Schedule.IsLocallyOptimal`, `canonicalMoveOrder`,
   `bestImprovingMove`, `firstImprovingMove`)**: optimality and first-occurrence tie-breaking
   specifications, and stepwise identity between `Schedule.reducedMovesWith` and
   `Schedule.fullMoves`.
3. **Multi-step local search (`bestImprovementIter`, `bestImprovementLocalSearch`,
   `firstImprovementIter`, `firstImprovementLocalSearch`, `localSearch`)**: convergence within
   `(S₀.makespan ...).toNat` steps, feasibility, monotone makespan descent, local optimality, all
   six Section 4.1 variations, and exact equality of all iterates and active iteration counts
   between reduced and full neighborhoods.

## Main declarations (in `Papers.arxiv_2403_16787`)

- `Schedule.allCandidateMoves`, `Schedule.fullMoves`, `Schedule.mem_fullMoves`,
  `Schedule.isFeasible_applyMove_of_mem_fullMoves`, `Schedule.selfMove_mem_fullMoves`,
  `Schedule.fullMoves_nonempty`
- `Schedule.reducedUpperBound`, `Schedule.reducedMovesWith`,
  `Schedule.mem_reducedMovesWith_and_makespan_lt_iff`, `Schedule.reducedMoves`
- `Schedule.croppedMovesWith`, `Schedule.croppedMoves`,
  `croppedMovesWith_misses_improving_move_fig2a`
- `Schedule.IsLocallyOptimal`, `canonicalMoveOrder`, `bestImprovingMove`, `firstImprovingMove`,
  `bestImprovingMove_reducedMovesWith_eq_fullMoves`,
  `firstImprovingMove_reducedMovesWith_eq_fullMoves`
- `bestImprovementIter`, `bestImprovementLocalSearch`, `firstImprovementIter`,
  `firstImprovementLocalSearch`, `fullBestLocalSearch`, `reducedBestLocalSearch`,
  `croppedBestLocalSearch`, `fullFirstLocalSearch`, `reducedFirstLocalSearch`,
  `croppedFirstLocalSearch`, `localSearch`, `isFeasible_localSearch`, `makespan_localSearch_le`,
  `isLocallyOptimal_localSearch`, `bestImprovementIter_reduced_eq_full`,
  `bestImprovementLocalSearch_reduced_eq_full`, `firstImprovementIter_reduced_eq_full`,
  `firstImprovementLocalSearch_reduced_eq_full`

## Source correspondence

- `arbro2024.tex` (`arXiv:2403.16787v1`):
  - Section 2, Algorithm 6 (`\label{algo6}`, lines 290–352): `Schedule.fullMoves`,
    `Schedule.reducedUpperBound`, `Schedule.reducedMovesWith`, `Schedule.reducedMoves`,
    `Schedule.mem_reducedMovesWith_and_makespan_lt_iff`, `Schedule.IsLocallyOptimal`,
    `canonicalMoveOrder`, `bestImprovingMove`, `bestImprovementIter`,
    `bestImprovementLocalSearch`, `localSearch`, `isFeasible_localSearch`,
    `makespan_localSearch_le`, `isLocallyOptimal_localSearch`.
  - Section 2, Figures 1–2 (`\label{fig1}`, lines 93–186) and Section 4.1
    (`\label{experiments}`, line 689): `Schedule.croppedMovesWith`, `Schedule.croppedMoves`,
    `croppedMovesWith_misses_improving_move_fig2a`.
  - Section 4.1 (`\label{experiments}`, lines 685–696): `firstImprovingMove`,
    `bestImprovingMove_reducedMovesWith_eq_fullMoves`,
    `firstImprovingMove_reducedMovesWith_eq_fullMoves`, `firstImprovementIter`,
    `firstImprovementLocalSearch`, `fullBestLocalSearch`, `reducedBestLocalSearch`,
    `croppedBestLocalSearch`, `fullFirstLocalSearch`, `reducedFirstLocalSearch`,
    `croppedFirstLocalSearch`, `bestImprovementIter_reduced_eq_full`,
    `bestImprovementLocalSearch_reduced_eq_full`, `firstImprovementIter_reduced_eq_full`,
    `firstImprovementLocalSearch_reduced_eq_full`, `bestImprovementSteps_reduced_eq_full`,
    `firstImprovementSteps_reduced_eq_full`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_16787

open Digraph Relation Scheduling TauCeti

universe u v

/-! ### Finite relocation move neighborhoods -/

section RelocationNeighborhoods

variable {O : Type u} {F : Type v}

private lemma makespan_congr [Finite O] [Nonempty O] [DecidableEq O]
    {I : FJSInstance O F} {S₁ S₂ : Schedule O F} (h : S₁ = S₂) (hprec : I.prec.IsAcyclic)
    (h₁ : (S₁.digraph I).IsAcyclic) (h₂ : (S₂.digraph I).IsAcyclic) :
    S₁.makespan I hprec h₁ = S₂.makespan I hprec h₂ := by subst h; rfl

private lemma mem_biUnion_moves [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} {ub : O → F → ℕ} {m : RelocationMove O F} :
    m ∈ Finset.univ.biUnion (fun v ↦
      (@Finset.filter F (· ∈ I.eligible v) (Classical.decPred _) Finset.univ).biUnion fun k ↦
        ((Finset.range (ub v k + 1)).filter (S.lowerGamma I v k + 1 ≤ ·)).image
          (RelocationMove.mk v k)) ↔
      m.machine ∈ I.eligible m.op ∧ S.lowerGamma I m.op m.machine + 1 ≤ m.pos ∧
        m.pos ≤ ub m.op m.machine := by
  rcases m with ⟨v, k, γ⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_image,
    Finset.mem_range, RelocationMove.mk.injEq]
  refine ⟨?_, fun ⟨hk, hlow, hup⟩ ↦ ⟨v, k, hk, γ, ⟨by omega, hlow⟩, rfl, rfl, rfl⟩⟩
  rintro ⟨_, _, hk', _, ⟨_, hlow⟩, rfl, rfl, rfl⟩; exact ⟨hk', hlow, by omega⟩

/-- Finite set of position-valid relocation candidates `⟨v, k, γ⟩` of `S` with
`1 ≤ γ ≤ (S.removeQueues v k).length + 1`. -/
def Schedule.allCandidateMoves [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (S : Schedule O F) : Finset (RelocationMove O F) :=
  Finset.univ.biUnion fun v ↦ Finset.univ.biUnion fun k ↦
    ((Finset.range ((S.removeQueues v k).length + 2)).filter (1 ≤ ·)).image (RelocationMove.mk v k)

@[simp, grind =] theorem Schedule.mem_allCandidateMoves [Fintype O] [Fintype F] [DecidableEq O]
    [DecidableEq F] {S : Schedule O F} {m : RelocationMove O F} :
    m ∈ S.allCandidateMoves ↔
      1 ≤ m.pos ∧ m.pos ≤ (S.removeQueues m.op m.machine).length + 1 := by
  rcases m with ⟨v, k, γ⟩
  simp only [allCandidateMoves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range, RelocationMove.mk.injEq]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨v, k, γ, ⟨by omega, h1⟩, rfl, rfl, rfl⟩⟩
  rintro ⟨_, _, _, ⟨_, h1⟩, rfl, rfl, rfl⟩; exact ⟨h1, by omega⟩

/-- Full feasible relocation neighborhood of `S`: all moves `⟨v, k, γ⟩` with `k ∈ I.eligible v` and
`S.lowerGamma I v k + 1 ≤ γ ≤ S.upperGamma I v k`. -/
noncomputable def Schedule.fullMoves [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) : Finset (RelocationMove O F) :=
  Finset.univ.biUnion fun v ↦
    (@Finset.filter F (· ∈ I.eligible v) (Classical.decPred _) Finset.univ).biUnion fun k ↦
      ((Finset.range (S.upperGamma I v k + 1)).filter (S.lowerGamma I v k + 1 ≤ ·)).image
        (RelocationMove.mk v k)

@[simp, grind =] theorem Schedule.mem_fullMoves [Fintype O] [Fintype F] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F} {m : RelocationMove O F} :
    m ∈ S.fullMoves I ↔
      m.machine ∈ I.eligible m.op ∧ S.lowerGamma I m.op m.machine + 1 ≤ m.pos ∧
        m.pos ≤ S.upperGamma I m.op m.machine := mem_biUnion_moves

/-- Every move in `S.fullMoves I` belongs to `S.allCandidateMoves`. -/
theorem Schedule.fullMoves_subset_allCandidateMoves [Fintype O] [Fintype F] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F) :
    S.fullMoves I ⊆ S.allCandidateMoves := fun m hm ↦ by
  rcases (S.mem_fullMoves).mp hm with ⟨_, hlow, hup⟩
  exact (S.mem_allCandidateMoves).mpr
    ⟨by omega, hup.trans (S.upperGamma_le_length_add_one I m.op m.machine)⟩

/-- Applying any move in `S.fullMoves I` to a feasible schedule `S` yields a feasible schedule. -/
theorem Schedule.isFeasible_applyMove_of_mem_fullMoves [Fintype O] [Fintype F] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F} (hS : S.IsFeasible I)
    {m : RelocationMove O F} (hm : m ∈ S.fullMoves I) : (S.applyMove m).IsFeasible I := by
  rcases (S.mem_fullMoves).mp hm with ⟨hκ, hlow, hup⟩
  exact (S.isFeasible_applyMove_iff hS hκ (by omega)
    (hup.trans (S.upperGamma_le_length_add_one I m.op m.machine))).mpr ⟨hlow, hup⟩

/-- For position-valid candidates, membership in `S.fullMoves I` characterizes feasibility of
`S.applyMove m`. -/
theorem Schedule.mem_fullMoves_iff_isFeasible_applyMove [Fintype O] [Fintype F] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F} (hS : S.IsFeasible I)
    {m : RelocationMove O F} (hγ1 : 1 ≤ m.pos)
    (hγ2 : m.pos ≤ (S.removeQueues m.op m.machine).length + 1) :
    m ∈ S.fullMoves I ↔ (S.applyMove m).IsFeasible I := by
  refine ⟨S.isFeasible_applyMove_of_mem_fullMoves hS, fun hfeas ↦ ?_⟩
  have hκ : m.machine ∈ I.eligible m.op := by
    simpa [Schedule.applyMove_def] using hfeas.assign_mem_eligible m.op
  exact (S.mem_fullMoves).mpr ⟨hκ, (S.isFeasible_applyMove_iff hS hκ hγ1 hγ2).mp hfeas⟩

/-- Reinserting any operation `v` at its original machine and queue position belongs to
`S.fullMoves I`. -/
theorem Schedule.selfMove_mem_fullMoves [Fintype O] [Fintype F] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} (hS : S.IsFeasible I) (v : O) :
    ⟨v, S.assign v, queuePos (S.queues (S.assign v)) v⟩ ∈ S.fullMoves I := by
  have hlen : queuePos (S.queues (S.assign v)) v ≤
      (S.removeQueues v (S.assign v)).length + 1 := by
    rw [hS.queueConsistent.length_removeQueues_assign v]
    exact queuePos_le_length_of_mem (hS.mem_queues_assign v)
  rw [S.mem_fullMoves_iff_isFeasible_applyMove hS (one_le_queuePos _ _) hlen]
  simpa [Schedule.applyMove_mk, S.insertSchedule_self hS.queueConsistent v] using hS

/-- On a nonempty finite operation set, `S.fullMoves I` is nonempty for every feasible `S`. -/
theorem Schedule.fullMoves_nonempty [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F} (hS : S.IsFeasible I) :
    (S.fullMoves I).Nonempty :=
  let ⟨v⟩ := ‹Nonempty O›; ⟨_, S.selfMove_mem_fullMoves hS v⟩

/-- Pruned insertion upper bound on machine `k` after removing operation `v`: equals
`min (S.upperGamma I v k) (S.lastCriticalPos v (P_minus v).vertices k)` when
`S.makespan ≤ S.reducedCriticalLength`, and `S.upperGamma I v k` otherwise. -/
noncomputable def Schedule.reducedUpperBound [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic) (hS : S.IsFeasible I)
    (P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode)
    (v : O) (k : F) : ℕ :=
  if S.makespan I hprec hS.digraph_isAcyclic ≤
      S.reducedCriticalLength I v hprec
        (S.isAcyclic_reducedDigraph hS.queueConsistent hS.digraph_isAcyclic v) then
    min (S.upperGamma I v k) (S.lastCriticalPos v (P_minus v).vertices k)
  else S.upperGamma I v k

/-- Definitional unfolding of `Schedule.reducedUpperBound`. -/
theorem Schedule.reducedUpperBound_def [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic) (hS : S.IsFeasible I)
    (P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode)
    (v : O) (k : F) :
    S.reducedUpperBound I hprec hS P_minus v k =
      if S.makespan I hprec hS.digraph_isAcyclic ≤
          S.reducedCriticalLength I v hprec
            (S.isAcyclic_reducedDigraph hS.queueConsistent hS.digraph_isAcyclic v) then
        min (S.upperGamma I v k) (S.lastCriticalPos v (P_minus v).vertices k)
      else S.upperGamma I v k := by rfl

/-- `Schedule.reducedUpperBound` is bounded above by `Schedule.upperGamma`. -/
theorem Schedule.reducedUpperBound_le_upperGamma [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic)
    (hS : S.IsFeasible I)
    (P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode)
    (v : O) (k : F) : S.reducedUpperBound I hprec hS P_minus v k ≤ S.upperGamma I v k := by
  dsimp only [reducedUpperBound]; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- Reduced relocation neighborhood of `S` parameterized by reduced-digraph walks `P_minus`. -/
noncomputable def Schedule.reducedMovesWith [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic)
    (hS : S.IsFeasible I)
    (P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode) :
    Finset (RelocationMove O F) :=
  Finset.univ.biUnion fun v ↦
    (@Finset.filter F (· ∈ I.eligible v) (Classical.decPred _) Finset.univ).biUnion fun k ↦
      ((Finset.range (S.reducedUpperBound I hprec hS P_minus v k + 1)).filter
        (S.lowerGamma I v k + 1 ≤ ·)).image (RelocationMove.mk v k)

@[simp, grind =] theorem Schedule.mem_reducedMovesWith [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F}
    {hprec : I.prec.IsAcyclic} {hS : S.IsFeasible I}
    {P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode}
    {m : RelocationMove O F} :
    m ∈ S.reducedMovesWith I hprec hS P_minus ↔
      m.machine ∈ I.eligible m.op ∧ S.lowerGamma I m.op m.machine + 1 ≤ m.pos ∧
        m.pos ≤ S.reducedUpperBound I hprec hS P_minus m.op m.machine := mem_biUnion_moves

/-- Every reduced-neighborhood move lies in `Schedule.fullMoves`. -/
theorem Schedule.reducedMovesWith_subset_fullMoves [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F)
    (hprec : I.prec.IsAcyclic) (hS : S.IsFeasible I)
    (P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode) :
    S.reducedMovesWith I hprec hS P_minus ⊆ S.fullMoves I := fun m hm ↦ by
  rcases (S.mem_reducedMovesWith).mp hm with ⟨hk, hlow, hup⟩
  exact (S.mem_fullMoves).mpr
    ⟨hk, hlow, hup.trans (S.reducedUpperBound_le_upperGamma I hprec hS P_minus m.op m.machine)⟩

/-- Applying any move in `Schedule.reducedMovesWith` preserves schedule feasibility. -/
theorem Schedule.isFeasible_applyMove_of_mem_reducedMovesWith [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F}
    {hprec : I.prec.IsAcyclic} (hS : S.IsFeasible I)
    {P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode}
    {m : RelocationMove O F} (hm : m ∈ S.reducedMovesWith I hprec hS P_minus) :
    (S.applyMove m).IsFeasible I :=
  S.isFeasible_applyMove_of_mem_fullMoves hS
    (S.reducedMovesWith_subset_fullMoves I hprec hS P_minus hm)

/-- **Exact preservation of strictly improving moves**: under nonnegative eligible processing times
and critical reduced walks `P_minus`, a move `m` belongs to `S.reducedMovesWith` and strictly
lowers `S.makespan` if and only if `m` belongs to `S.fullMoves` and strictly lowers `S.makespan`.
-/
theorem Schedule.mem_reducedMovesWith_and_makespan_lt_iff [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k) {S : Schedule O F}
    (hS : S.IsFeasible I)
    {P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode}
    (hP_minus : ∀ v : O, (S.reducedDigraph I v).IsCriticalWalk (S.reducedWeight I v) (P_minus v))
    (m : RelocationMove O F) :
    (m ∈ S.reducedMovesWith I hprec hS P_minus ∧
      ∃ hacyc : ((S.applyMove m).digraph I).IsAcyclic,
        (S.applyMove m).makespan I hprec hacyc < S.makespan I hprec hS.digraph_isAcyclic) ↔
    (m ∈ S.fullMoves I ∧
      ∃ hacyc : ((S.applyMove m).digraph I).IsAcyclic,
        (S.applyMove m).makespan I hprec hacyc < S.makespan I hprec hS.digraph_isAcyclic) := by
  refine ⟨fun ⟨hm, hlt⟩ ↦ ⟨S.reducedMovesWith_subset_fullMoves I hprec hS P_minus hm, hlt⟩,
    fun ⟨hm, hacyc, hlt⟩ ↦ ⟨?_, hacyc, hlt⟩⟩
  rcases (S.mem_fullMoves).mp hm with ⟨hκ, hlow, hup⟩
  rw [S.mem_reducedMovesWith]; refine ⟨hκ, hlow, ?_⟩; dsimp only [Schedule.reducedUpperBound]
  split_ifs with hxi
  · exact S.le_min_upperGamma_lastCriticalPos_of_makespan_insertSchedule_lt hprec hp hS m.op
      (P_minus m.op) (hP_minus m.op) hκ hlow hup hxi hlt
  · exact hup

/-- Canonical choice of critical walk from `sourceNode` to `sinkNode` in `S.reducedDigraph I v`. -/
noncomputable def Schedule.canonicalReducedWalk [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic)
    (hS : S.IsFeasible I) (v : O) : ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode :=
  (S.exists_isCriticalWalk_reducedDigraph hprec
    (S.isAcyclic_reducedDigraph hS.queueConsistent hS.digraph_isAcyclic v)).choose

/-- `Schedule.canonicalReducedWalk` is a critical walk of `S.reducedDigraph I v`. -/
theorem Schedule.isCriticalWalk_canonicalReducedWalk [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic)
    (hS : S.IsFeasible I) (v : O) :
    (S.reducedDigraph I v).IsCriticalWalk (S.reducedWeight I v)
      (S.canonicalReducedWalk I hprec hS v) :=
  (S.exists_isCriticalWalk_reducedDigraph hprec
    (S.isAcyclic_reducedDigraph hS.queueConsistent hS.digraph_isAcyclic v)).choose_spec

/-- Canonical reduced relocation neighborhood of `S`, instantiated with
`Schedule.canonicalReducedWalk`. -/
noncomputable def Schedule.reducedMoves [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic)
    (hS : S.IsFeasible I) : Finset (RelocationMove O F) :=
  S.reducedMovesWith I hprec hS (S.canonicalReducedWalk I hprec hS)

/-- Definitional unfolding of `Schedule.reducedMoves`. -/
theorem Schedule.reducedMoves_def [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic)
    (hS : S.IsFeasible I) :
    S.reducedMoves I hprec hS =
      S.reducedMovesWith I hprec hS (S.canonicalReducedWalk I hprec hS) := by rfl

/-- `Schedule.reducedMoves` is a subset of `Schedule.fullMoves`. -/
theorem Schedule.reducedMoves_subset_fullMoves [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic)
    (hS : S.IsFeasible I) : S.reducedMoves I hprec hS ⊆ S.fullMoves I :=
  S.reducedMovesWith_subset_fullMoves I hprec hS _

/-- Applying any move in `Schedule.reducedMoves` preserves schedule feasibility. -/
theorem Schedule.isFeasible_applyMove_of_mem_reducedMoves [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F}
    {hprec : I.prec.IsAcyclic} (hS : S.IsFeasible I) {m : RelocationMove O F}
    (hm : m ∈ S.reducedMoves I hprec hS) : (S.applyMove m).IsFeasible I :=
  S.isFeasible_applyMove_of_mem_reducedMovesWith hS hm

/-- Cropped relocation neighborhood of `S`, restricting `Schedule.reducedMovesWith` to moves whose
relocated operation `m.op` lies on the walk `P`. -/
noncomputable def Schedule.croppedMovesWith [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic)
    (hS : S.IsFeasible I)
    (P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode)
    (P : ArrowWalk (S.digraph I).AdjHom sourceNode sinkNode) : Finset (RelocationMove O F) :=
  (S.reducedMovesWith I hprec hS P_minus).filter fun m ↦ Sum.inr m.op ∈ P.vertices

@[simp, grind =] theorem Schedule.mem_croppedMovesWith [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F}
    {hprec : I.prec.IsAcyclic} {hS : S.IsFeasible I}
    {P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode}
    {P : ArrowWalk (S.digraph I).AdjHom sourceNode sinkNode} {m : RelocationMove O F} :
    m ∈ S.croppedMovesWith I hprec hS P_minus P ↔
      m ∈ S.reducedMovesWith I hprec hS P_minus ∧ Sum.inr m.op ∈ P.vertices := Finset.mem_filter

/-- `Schedule.croppedMovesWith` is contained in `Schedule.reducedMovesWith`. -/
theorem Schedule.croppedMovesWith_subset_reducedMovesWith [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F)
    (hprec : I.prec.IsAcyclic) (hS : S.IsFeasible I)
    (P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode)
    (P : ArrowWalk (S.digraph I).AdjHom sourceNode sinkNode) :
    S.croppedMovesWith I hprec hS P_minus P ⊆ S.reducedMovesWith I hprec hS P_minus :=
  Finset.filter_subset _ _

/-- Applying any move in `Schedule.croppedMovesWith` preserves schedule feasibility. -/
theorem Schedule.isFeasible_applyMove_of_mem_croppedMovesWith [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F}
    {hprec : I.prec.IsAcyclic} (hS : S.IsFeasible I)
    {P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode}
    {P : ArrowWalk (S.digraph I).AdjHom sourceNode sinkNode} {m : RelocationMove O F}
    (hm : m ∈ S.croppedMovesWith I hprec hS P_minus P) : (S.applyMove m).IsFeasible I :=
  S.isFeasible_applyMove_of_mem_reducedMovesWith hS
    (S.croppedMovesWith_subset_reducedMovesWith I hprec hS P_minus P hm)

/-- Canonical critical path of a feasible schedule `S` from `sourceNode` to `sinkNode`. -/
noncomputable def Schedule.canonicalCriticalPath [Finite O] [Nonempty O] [DecidableEq O]
    (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic) (hS : S.IsFeasible I) :
    ArrowWalk (S.digraph I).AdjHom sourceNode sinkNode :=
  (S.exists_isCriticalPath hprec hS.digraph_isAcyclic).choose

/-- `Schedule.canonicalCriticalPath` satisfies `Schedule.IsCriticalPath`. -/
theorem Schedule.isCriticalPath_canonicalCriticalPath [Finite O] [Nonempty O] [DecidableEq O]
    (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic) (hS : S.IsFeasible I) :
    S.IsCriticalPath I (S.canonicalCriticalPath I hprec hS) :=
  (S.exists_isCriticalPath hprec hS.digraph_isAcyclic).choose_spec

/-- Canonical cropped relocation neighborhood of `S`, restricting `Schedule.reducedMoves` to
operations on `Schedule.canonicalCriticalPath`. -/
noncomputable def Schedule.croppedMoves [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic)
    (hS : S.IsFeasible I) : Finset (RelocationMove O F) :=
  S.croppedMovesWith I hprec hS (S.canonicalReducedWalk I hprec hS)
    (S.canonicalCriticalPath I hprec hS)

/-- Definitional unfolding of `Schedule.croppedMoves`. -/
theorem Schedule.croppedMoves_def [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic)
    (hS : S.IsFeasible I) :
    S.croppedMoves I hprec hS =
      S.croppedMovesWith I hprec hS (S.canonicalReducedWalk I hprec hS)
        (S.canonicalCriticalPath I hprec hS) := by rfl

/-- `Schedule.croppedMoves` is a subset of `Schedule.reducedMoves`. -/
theorem Schedule.croppedMoves_subset_reducedMoves [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F)
    (hprec : I.prec.IsAcyclic) (hS : S.IsFeasible I) :
    S.croppedMoves I hprec hS ⊆ S.reducedMoves I hprec hS :=
  S.croppedMovesWith_subset_reducedMovesWith I hprec hS _ _

/-- Applying any move in `Schedule.croppedMoves` preserves schedule feasibility. -/
theorem Schedule.isFeasible_applyMove_of_mem_croppedMoves [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F}
    {hprec : I.prec.IsAcyclic} (hS : S.IsFeasible I) {m : RelocationMove O F}
    (hm : m ∈ S.croppedMoves I hprec hS) : (S.applyMove m).IsFeasible I :=
  S.isFeasible_applyMove_of_mem_reducedMoves hS
    (S.croppedMoves_subset_reducedMoves I hprec hS hm)

/-- **Strict loss of improving moves under the cropped neighborhood**: on `fig1Instance` and
`fig2aSchedule`, the move `⟨1, 1, 2⟩` yields `fig2bSchedule` with strictly smaller makespan
(`528 < 658`) and lies in `fig2aSchedule.reducedMovesWith` for every critical reduced-walk family
`P_minus`, yet lies outside `fig2aSchedule.croppedMovesWith` for every `P_minus` and every critical
path `P` of `fig2aSchedule`. -/
theorem croppedMovesWith_misses_improving_move_fig2a :
    let m : RelocationMove (Fin 5) (Fin 2) := ⟨1, 1, 2⟩
    let hprec := isWellFormed_fig1Instance.prec_isAcyclic
    let hS := isFeasible_fig2aSchedule
    fig2aSchedule.applyMove m = fig2bSchedule ∧
    (∃ hacyc : ((fig2aSchedule.applyMove m).digraph fig1Instance).IsAcyclic,
      (fig2aSchedule.applyMove m).makespan fig1Instance hprec hacyc <
        fig2aSchedule.makespan fig1Instance hprec hS.digraph_isAcyclic) ∧
    (∀ P_minus : ∀ v : Fin 5,
        ArrowWalk (fig2aSchedule.reducedDigraph fig1Instance v).AdjHom sourceNode sinkNode,
      (∀ v : Fin 5, (fig2aSchedule.reducedDigraph fig1Instance v).IsCriticalWalk
        (fig2aSchedule.reducedWeight fig1Instance v) (P_minus v)) →
      m ∈ fig2aSchedule.reducedMovesWith fig1Instance hprec hS P_minus) ∧
    (∀ (P_minus : ∀ v : Fin 5,
          ArrowWalk (fig2aSchedule.reducedDigraph fig1Instance v).AdjHom sourceNode sinkNode)
        (P : ArrowWalk (fig2aSchedule.digraph fig1Instance).AdjHom sourceNode sinkNode),
      fig2aSchedule.IsCriticalPath fig1Instance P →
      m ∉ fig2aSchedule.croppedMovesWith fig1Instance hprec hS P_minus P) := by
  intro m hprec hS
  have heq : fig2aSchedule.applyMove m = fig2bSchedule := by
    simpa [m, Schedule.applyMove_mk] using fig2bSchedule_eq_insertSchedule.symm
  have hfeas_m : (fig2aSchedule.applyMove m).IsFeasible fig1Instance :=
    heq.symm ▸ isFeasible_fig2bSchedule
  have hlt : (fig2aSchedule.applyMove m).makespan fig1Instance hprec hfeas_m.digraph_isAcyclic <
      fig2aSchedule.makespan fig1Instance hprec hS.digraph_isAcyclic := by
    rw [makespan_congr heq hprec hfeas_m.digraph_isAcyclic
      isFeasible_fig2bSchedule.digraph_isAcyclic, makespan_fig2bSchedule, makespan_fig2aSchedule]
    decide
  have hm_full : m ∈ fig2aSchedule.fullMoves fig1Instance := by
    rw [fig2aSchedule.mem_fullMoves_iff_isFeasible_applyMove hS (by decide) (by decide)]
    exact hfeas_m
  refine ⟨heq, ⟨hfeas_m.digraph_isAcyclic, hlt⟩, fun P_minus hP_minus ↦ ?_,
    fun P_minus P hP hmem ↦ ?_⟩
  · exact ((fig2aSchedule.mem_reducedMovesWith_and_makespan_lt_iff hprec
      (fun _ _ hk ↦ isWellFormed_fig1Instance.procTime_nonneg hk) hS hP_minus m).mpr
      ⟨hm_full, hfeas_m.digraph_isAcyclic, hlt⟩).1
  · exact not_mem_criticalPath_fig2aSchedule P hP ((fig2aSchedule.mem_croppedMovesWith).mp hmem).2

end RelocationNeighborhoods

/-! ### Single-step best-improvement and first-improvement selection -/

section SingleStepSearch

variable {O : Type u} {F : Type v}

/-- Local optimality of feasible schedule `S` with respect to move set `M`: every acyclic neighbor
obtained from `S` by a move in `M` has makespan at least `S.makespan`. -/
def Schedule.IsLocallyOptimal [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (S : Schedule O F) (hS : S.IsFeasible I)
    (M : Finset (RelocationMove O F)) : Prop :=
  ∀ m ∈ M, ∀ hacyc : ((S.applyMove m).digraph I).IsAcyclic,
    S.makespan I hprec hS.digraph_isAcyclic ≤ (S.applyMove m).makespan I hprec hacyc

@[simp, grind =] theorem Schedule.isLocallyOptimal_iff [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} {hprec : I.prec.IsAcyclic} {S : Schedule O F}
    {hS : S.IsFeasible I} {M : Finset (RelocationMove O F)} :
    S.IsLocallyOptimal I hprec hS M ↔
      ∀ m ∈ M, ∀ hacyc : ((S.applyMove m).digraph I).IsAcyclic,
        S.makespan I hprec hS.digraph_isAcyclic ≤ (S.applyMove m).makespan I hprec hacyc := .rfl

/-- Under nonnegative processing times and critical reduced walks `P_minus`, local optimality over
`Schedule.reducedMovesWith` is equivalent to local optimality over `Schedule.fullMoves`. -/
theorem Schedule.isLocallyOptimal_reducedMovesWith_iff_fullMoves [Fintype O] [Fintype F]
    [Nonempty O] [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k) {S : Schedule O F}
    (hS : S.IsFeasible I)
    {P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode}
    (hP_minus : ∀ v : O, (S.reducedDigraph I v).IsCriticalWalk (S.reducedWeight I v) (P_minus v)) :
    S.IsLocallyOptimal I hprec hS (S.reducedMovesWith I hprec hS P_minus) ↔
      S.IsLocallyOptimal I hprec hS (S.fullMoves I) := by
  refine ⟨fun hred m hm hacyc ↦ ?_, fun hfull m hm hacyc ↦
    hfull m (S.reducedMovesWith_subset_fullMoves I hprec hS P_minus hm) hacyc⟩
  by_contra hlt; push Not at hlt
  have hmem := ((S.mem_reducedMovesWith_and_makespan_lt_iff hprec hp hS hP_minus m).mpr
    ⟨hm, hacyc, hlt⟩).1
  exact hlt.not_ge (hred m hmem hacyc)

/-- Deterministic scan order over all relocation triples `⟨v, k, γ⟩` on finite `O` and `F` with
`1 ≤ γ ≤ Fintype.card O + 1`. -/
noncomputable def canonicalMoveOrder (O : Type u) (F : Type v) [Fintype O] [Fintype F] :
    List (RelocationMove O F) :=
  (Finset.univ : Finset O).toList.flatMap fun v ↦
    (Finset.univ : Finset F).toList.flatMap fun k ↦
      (List.range (Fintype.card O + 1)).map fun n ↦ ⟨v, k, n + 1⟩

@[simp, grind =] theorem mem_canonicalMoveOrder [Fintype O] [Fintype F]
    {m : RelocationMove O F} :
    m ∈ canonicalMoveOrder O F ↔ 1 ≤ m.pos ∧ m.pos ≤ Fintype.card O + 1 := by
  rcases m with ⟨v, k, γ⟩
  simp only [canonicalMoveOrder, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_map, List.mem_range, RelocationMove.mk.injEq]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨v, k, γ - 1, by omega, rfl, rfl, by omega⟩⟩
  rintro ⟨_, _, n, hn, rfl, rfl, rfl⟩; omega

/-- Every move in `S.fullMoves I` of a queue-consistent schedule `S` belongs to
`canonicalMoveOrder O F`. -/
theorem Schedule.mem_canonicalMoveOrder_of_mem_fullMoves [Fintype O] [Fintype F] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F} (hcons : S.IsQueueConsistent)
    {m : RelocationMove O F} (hm : m ∈ S.fullMoves I) : m ∈ canonicalMoveOrder O F := by
  rcases (S.mem_fullMoves).mp hm with ⟨_, hlow, hup⟩
  have hlen := (hcons.nodup_removeQueues m.op m.machine).length_le_card
  have hbound := S.upperGamma_le_length_add_one I m.op m.machine
  exact mem_canonicalMoveOrder.mpr ⟨by omega, by omega⟩

/-- Accumulator update for `bestImprovingMove`: retains a move `m ∈ M` when `S.applyMove m` is
feasible and strictly beats the running makespan bound `acc.2`. -/
noncomputable def bestImprovingStep [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (S : Schedule O F)
    (M : Finset (RelocationMove O F)) (acc : Option (RelocationMove O F) × ℤ)
    (m : RelocationMove O F) : Option (RelocationMove O F) × ℤ :=
  if m ∈ M then
    @dite _ ((S.applyMove m).IsFeasible I) (Classical.propDecidable _)
      (fun hfeas ↦
        let c := (S.applyMove m).makespan I hprec hfeas.digraph_isAcyclic
        if c < acc.2 then (some m, c) else acc)
      (fun _ ↦ acc)
  else acc

/-- Best-improvement move selector scanning `order`, keeping feasible moves in `M` that strictly
improve the running minimum makespan initialized at `S.makespan` (with first-occurrence
tie-breaking). -/
noncomputable def bestImprovingMove [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (S : Schedule O F) (hS : S.IsFeasible I)
    (M : Finset (RelocationMove O F)) (order : List (RelocationMove O F)) :
    Option (RelocationMove O F) :=
  (order.foldl (bestImprovingStep I hprec S M) (none, S.makespan I hprec hS.digraph_isAcyclic)).1

private lemma bestFold_spec [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} (hprec : I.prec.IsAcyclic) {S : Schedule O F} (hS : S.IsFeasible I)
    (M : Finset (RelocationMove O F)) (order : List (RelocationMove O F)) :
    let B₀ := S.makespan I hprec hS.digraph_isAcyclic
    let res := order.foldl (bestImprovingStep I hprec S M) (none, B₀)
    (res.1 = none ∧ res.2 = B₀ ∧
      ∀ m ∈ order, m ∈ M → ∀ hfeas : (S.applyMove m).IsFeasible I,
        B₀ ≤ (S.applyMove m).makespan I hprec hfeas.digraph_isAcyclic) ∨
    ∃ (m_star : RelocationMove O F) (hfeas : (S.applyMove m_star).IsFeasible I)
        (l₁ l₂ : List (RelocationMove O F)),
      res.1 = some m_star ∧ m_star ∈ M ∧ order = l₁ ++ m_star :: l₂ ∧
      res.2 = (S.applyMove m_star).makespan I hprec hfeas.digraph_isAcyclic ∧ res.2 < B₀ ∧
      (∀ m ∈ l₁, m ∈ M → ∀ hf : (S.applyMove m).IsFeasible I,
        res.2 < (S.applyMove m).makespan I hprec hf.digraph_isAcyclic) ∧
      (∀ m ∈ l₂, m ∈ M → ∀ hf : (S.applyMove m).IsFeasible I,
        res.2 ≤ (S.applyMove m).makespan I hprec hf.digraph_isAcyclic) := by
  intro B₀
  induction order using List.reverseRecOn with
  | nil => exact .inl ⟨rfl, rfl, fun _ hm ↦ (List.not_mem_nil hm).elim⟩
  | append_singleton pref x ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hupdate : ∃ (hxM : x ∈ M) (hfx : (S.applyMove x).IsFeasible I),
        (S.applyMove x).makespan I hprec hfx.digraph_isAcyclic <
          (pref.foldl (bestImprovingStep I hprec S M) (none, B₀)).2
    · rcases hupdate with ⟨hxM, hfx, hlt⟩
      have hstep : bestImprovingStep I hprec S M
            (pref.foldl (bestImprovingStep I hprec S M) (none, B₀)) x =
          (some x, (S.applyMove x).makespan I hprec hfx.digraph_isAcyclic) := by
        simp only [bestImprovingStep, hxM, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hfx), hlt]
      rw [hstep]
      refine .inr ⟨x, hfx, pref, [], rfl, hxM, rfl, rfl, ?_, ?_,
        fun _ hm ↦ (List.not_mem_nil hm).elim⟩
      · rcases ih with ⟨_, hval, _⟩ | ⟨_, _, _, _, _, _, _, _, hlt₀, _, _⟩
        · exact hlt.trans_eq hval
        · exact hlt.trans hlt₀
      · intro m hm hmM hf
        rcases ih with ⟨_, hval, hall⟩ | ⟨m₀, hf₀, l₁, l₂, _, _, hsplit, hval, _, hl₁, hl₂⟩
        · exact (hlt.trans_eq hval).trans_le (hall m hm hmM hf)
        · rw [hsplit] at hm
          rcases List.mem_append.mp hm with hm₁ | hm₂
          · exact hlt.trans (hl₁ m hm₁ hmM hf)
          · rcases List.mem_cons.mp hm₂ with rfl | hm_l₂
            · exact hlt.trans_eq hval
            · exact hlt.trans_le (hl₂ m hm_l₂ hmM hf)
    · have hno : bestImprovingStep I hprec S M
            (pref.foldl (bestImprovingStep I hprec S M) (none, B₀)) x =
            pref.foldl (bestImprovingStep I hprec S M) (none, B₀) ∧
          (x ∈ M → ∀ hfx : (S.applyMove x).IsFeasible I,
            (pref.foldl (bestImprovingStep I hprec S M) (none, B₀)).2 ≤
              (S.applyMove x).makespan I hprec hfx.digraph_isAcyclic) := by
        by_cases hxM : x ∈ M
        · by_cases hfx : (S.applyMove x).IsFeasible I
          · have hnlt : ¬ (S.applyMove x).makespan I hprec hfx.digraph_isAcyclic <
                (pref.foldl (bestImprovingStep I hprec S M) (none, B₀)).2 :=
              fun h ↦ hupdate ⟨hxM, hfx, h⟩
            exact ⟨by simp only [bestImprovingStep, hxM, ↓reduceIte,
              dite_eq_left_of_eq_true (eq_true hfx), hnlt], fun _ _ ↦ not_lt.mp hnlt⟩
          · exact ⟨by simp only [bestImprovingStep, hxM, ↓reduceIte,
              dite_eq_right_of_eq_false (eq_false hfx)], fun _ hf ↦ (hfx hf).elim⟩
        · exact ⟨by simp only [bestImprovingStep, hxM, ↓reduceIte], fun hm ↦ (hxM hm).elim⟩
      rw [hno.1]
      rcases ih with ⟨hnone, hval, hall⟩ |
          ⟨m₀, hf₀, l₁, l₂, hsome, hm₀M, hsplit, hval, hlt₀, hl₁, hl₂⟩
      · refine .inl ⟨hnone, hval, fun m hm hmM hf ↦ ?_⟩
        rcases List.mem_append.mp hm with hm_pref | hm_x
        · exact hall m hm_pref hmM hf
        · rcases List.mem_singleton.mp hm_x with rfl
          exact hval.symm.trans_le (hno.2 hmM hf)
      · refine .inr ⟨m₀, hf₀, l₁, l₂ ++ [x], hsome, hm₀M, by simp [hsplit], hval, hlt₀, hl₁,
          fun m hm hmM hf ↦ ?_⟩
        rcases List.mem_append.mp hm with hm_l₂ | hm_x
        · exact hl₂ m hm_l₂ hmM hf
        · rcases List.mem_singleton.mp hm_x with rfl
          exact hno.2 hmM hf

/-- `bestImprovingMove` returns `none` iff no feasible move in `order` belonging to `M` strictly
lowers `S.makespan`. -/
theorem bestImprovingMove_eq_none_iff [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {hprec : I.prec.IsAcyclic} {S : Schedule O F} {hS : S.IsFeasible I}
    {M : Finset (RelocationMove O F)} {order : List (RelocationMove O F)} :
    bestImprovingMove I hprec S hS M order = none ↔
      ∀ m ∈ order, m ∈ M → ∀ hfeas : (S.applyMove m).IsFeasible I,
        S.makespan I hprec hS.digraph_isAcyclic ≤
          (S.applyMove m).makespan I hprec hfeas.digraph_isAcyclic := by
  dsimp only [bestImprovingMove]
  rcases bestFold_spec hprec hS M order with ⟨hnone, _, hall⟩ |
      ⟨m_star, hfeas, _, _, hsome, hmM, hsplit, hval, hlt₀, _, _⟩
  · exact ⟨fun _ ↦ hall, fun _ ↦ hnone⟩
  · rw [hsome]
    exact ⟨by simp, fun hall ↦
      ((hval.symm.trans_lt hlt₀).not_ge (hall m_star (by simp [hsplit]) hmM hfeas)).elim⟩

/-- Exact optimality and first-occurrence tie-breaking specification of `bestImprovingMove` when it
returns `some m_star`. -/
theorem bestImprovingMove_eq_some_spec [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {hprec : I.prec.IsAcyclic} {S : Schedule O F} {hS : S.IsFeasible I}
    {M : Finset (RelocationMove O F)} {order : List (RelocationMove O F)}
    {m_star : RelocationMove O F}
    (heq : bestImprovingMove I hprec S hS M order = some m_star) :
    m_star ∈ M ∧
      ∃ (hfeas : (S.applyMove m_star).IsFeasible I) (l₁ l₂ : List (RelocationMove O F)),
        order = l₁ ++ m_star :: l₂ ∧
        (S.applyMove m_star).makespan I hprec hfeas.digraph_isAcyclic <
          S.makespan I hprec hS.digraph_isAcyclic ∧
        (∀ m ∈ l₁, m ∈ M → ∀ hf : (S.applyMove m).IsFeasible I,
          (S.applyMove m_star).makespan I hprec hfeas.digraph_isAcyclic <
            (S.applyMove m).makespan I hprec hf.digraph_isAcyclic) ∧
        (∀ m ∈ l₂, m ∈ M → ∀ hf : (S.applyMove m).IsFeasible I,
          (S.applyMove m_star).makespan I hprec hfeas.digraph_isAcyclic ≤
            (S.applyMove m).makespan I hprec hf.digraph_isAcyclic) := by
  dsimp only [bestImprovingMove] at heq
  rcases bestFold_spec hprec hS M order with ⟨hnone, _, _⟩ |
      ⟨m', hfeas, l₁, l₂, hsome, hmM, hsplit, hval, hlt₀, hl₁, hl₂⟩
  · rw [hnone] at heq; simp at heq
  · rw [hsome, Option.some.injEq] at heq; subst heq
    exact ⟨hmM, hfeas, l₁, l₂, hsplit, hval.symm.trans_lt hlt₀,
      fun m hm hmM' hf ↦ hval.symm.trans_lt (hl₁ m hm hmM' hf),
      fun m hm hmM' hf ↦ hval.symm.trans_le (hl₂ m hm hmM' hf)⟩

/-- **Best-improvement step equivalence**: for every scan order `order` and every critical
reduced-walk family `P_minus`, `bestImprovingMove` over `S.reducedMovesWith` equals
`bestImprovingMove` over `S.fullMoves`. -/
theorem bestImprovingMove_reducedMovesWith_eq_fullMoves [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k) {S : Schedule O F}
    (hS : S.IsFeasible I)
    {P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode}
    (hP_minus : ∀ v : O, (S.reducedDigraph I v).IsCriticalWalk (S.reducedWeight I v) (P_minus v))
    (order : List (RelocationMove O F)) :
    bestImprovingMove I hprec S hS (S.reducedMovesWith I hprec hS P_minus) order =
      bestImprovingMove I hprec S hS (S.fullMoves I) order := by
  let M₁ := S.reducedMovesWith I hprec hS P_minus
  let M₂ := S.fullMoves I
  have hstep : ∀ (acc : Option (RelocationMove O F) × ℤ),
      acc.2 ≤ S.makespan I hprec hS.digraph_isAcyclic → ∀ m : RelocationMove O F,
        bestImprovingStep I hprec S M₁ acc m = bestImprovingStep I hprec S M₂ acc m ∧
          (bestImprovingStep I hprec S M₂ acc m).2 ≤ S.makespan I hprec hS.digraph_isAcyclic := by
    intro acc hacc m
    by_cases hm₁ : m ∈ M₁
    · have hm₂ : m ∈ M₂ := S.reducedMovesWith_subset_fullMoves I hprec hS P_minus hm₁
      have hfeas : (S.applyMove m).IsFeasible I := S.isFeasible_applyMove_of_mem_fullMoves hS hm₂
      simp only [bestImprovingStep, hm₁, hm₂, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hfeas)]
      refine ⟨trivial, ?_⟩; split_ifs <;> omega
    · by_cases hm₂ : m ∈ M₂
      · have hfeas : (S.applyMove m).IsFeasible I := S.isFeasible_applyMove_of_mem_fullMoves hS hm₂
        have hnlt : ¬ (S.applyMove m).makespan I hprec hfeas.digraph_isAcyclic < acc.2 :=
          fun hlt ↦ hm₁ (((S.mem_reducedMovesWith_and_makespan_lt_iff hprec hp hS hP_minus m).mpr
            ⟨hm₂, hfeas.digraph_isAcyclic, hlt.trans_le hacc⟩).1)
        simp only [bestImprovingStep, hm₁, hm₂, ↓reduceIte,
          dite_eq_left_of_eq_true (eq_true hfeas), hnlt]
        exact ⟨trivial, hacc⟩
      · simp only [bestImprovingStep, hm₁, hm₂, ↓reduceIte]
        exact ⟨trivial, hacc⟩
  have hfold : ∀ (L : List (RelocationMove O F)) (acc : Option (RelocationMove O F) × ℤ),
      acc.2 ≤ S.makespan I hprec hS.digraph_isAcyclic →
      L.foldl (bestImprovingStep I hprec S M₁) acc =
        L.foldl (bestImprovingStep I hprec S M₂) acc := by
    intro L; induction L with
    | nil => intro _ _; rfl
    | cons m ms ih =>
      intro acc hacc
      obtain ⟨heq, hle⟩ := hstep acc hacc m
      simp only [List.foldl_cons, heq]; exact ih _ hle
  dsimp only [bestImprovingMove]; rw [hfold order _ le_rfl]

/-- First-improvement move selector returning the first feasible move in `order` belonging to `M`
that strictly lowers `S.makespan`, or `none` if none exists. -/
noncomputable def firstImprovingMove [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (S : Schedule O F) (hS : S.IsFeasible I)
    (M : Finset (RelocationMove O F)) (order : List (RelocationMove O F)) :
    Option (RelocationMove O F) :=
  order.find? fun m ↦
    decide (m ∈ M) &&
      @dite Bool ((S.applyMove m).IsFeasible I) (Classical.propDecidable _)
        (fun hfeas ↦ decide ((S.applyMove m).makespan I hprec hfeas.digraph_isAcyclic <
          S.makespan I hprec hS.digraph_isAcyclic))
        (fun _ ↦ false)

private lemma firstPred_eq_true_iff [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic) (S : Schedule O F) (hS : S.IsFeasible I)
    (M : Finset (RelocationMove O F)) (m : RelocationMove O F) :
    (decide (m ∈ M) &&
      @dite Bool ((S.applyMove m).IsFeasible I) (Classical.propDecidable _)
        (fun hfeas ↦ decide ((S.applyMove m).makespan I hprec hfeas.digraph_isAcyclic <
          S.makespan I hprec hS.digraph_isAcyclic))
        (fun _ ↦ false)) = true ↔
      m ∈ M ∧ ∃ hfeas : (S.applyMove m).IsFeasible I,
        (S.applyMove m).makespan I hprec hfeas.digraph_isAcyclic <
          S.makespan I hprec hS.digraph_isAcyclic := by
  by_cases hfeas : (S.applyMove m).IsFeasible I
  · simp only [dite_eq_left_of_eq_true (eq_true hfeas), Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hm, hlt⟩ ↦ ⟨hm, hfeas, hlt⟩, fun ⟨hm, _, hlt⟩ ↦ ⟨hm, hlt⟩⟩
  · simp only [dite_eq_right_of_eq_false (eq_false hfeas), Bool.and_false, Bool.false_eq_true,
      false_iff]
    rintro ⟨_, hf, _⟩; exact hfeas hf

/-- `firstImprovingMove` returns `none` iff no feasible move in `order` belonging to `M` strictly
lowers `S.makespan`. -/
theorem firstImprovingMove_eq_none_iff [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {hprec : I.prec.IsAcyclic} {S : Schedule O F} {hS : S.IsFeasible I}
    {M : Finset (RelocationMove O F)} {order : List (RelocationMove O F)} :
    firstImprovingMove I hprec S hS M order = none ↔
      ∀ m ∈ order, m ∈ M → ∀ hfeas : (S.applyMove m).IsFeasible I,
        S.makespan I hprec hS.digraph_isAcyclic ≤
          (S.applyMove m).makespan I hprec hfeas.digraph_isAcyclic := by
  rw [firstImprovingMove, List.find?_eq_none]
  refine ⟨fun h m hm hmM hfeas ↦ ?_, fun h m hm htrue ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    exact h m hm ((firstPred_eq_true_iff I hprec S hS M m).mpr ⟨hmM, hfeas, hlt⟩)
  · obtain ⟨hmM, hfeas, hlt⟩ := (firstPred_eq_true_iff I hprec S hS M m).mp htrue
    exact hlt.not_ge (h m hm hmM hfeas)

/-- When `firstImprovingMove` returns `some m_star`, `m_star` is the first feasible move in `order`
belonging to `M` that strictly lowers `S.makespan`. -/
theorem firstImprovingMove_eq_some_spec [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {hprec : I.prec.IsAcyclic} {S : Schedule O F} {hS : S.IsFeasible I}
    {M : Finset (RelocationMove O F)} {order : List (RelocationMove O F)}
    {m_star : RelocationMove O F}
    (heq : firstImprovingMove I hprec S hS M order = some m_star) :
    m_star ∈ M ∧
      ∃ (hfeas : (S.applyMove m_star).IsFeasible I) (l₁ l₂ : List (RelocationMove O F)),
        order = l₁ ++ m_star :: l₂ ∧
        (S.applyMove m_star).makespan I hprec hfeas.digraph_isAcyclic <
          S.makespan I hprec hS.digraph_isAcyclic ∧
        ∀ m ∈ l₁, m ∈ M → ∀ hf : (S.applyMove m).IsFeasible I,
          S.makespan I hprec hS.digraph_isAcyclic ≤
            (S.applyMove m).makespan I hprec hf.digraph_isAcyclic := by
  rw [firstImprovingMove, List.find?_eq_some_iff_append] at heq
  rcases heq with ⟨htrue, l₁, l₂, hsplit, hbefore⟩
  obtain ⟨hmM, hfeas, hlt⟩ := (firstPred_eq_true_iff I hprec S hS M m_star).mp htrue
  refine ⟨hmM, hfeas, l₁, l₂, hsplit, hlt, fun m hm hmM' hf ↦ ?_⟩
  by_contra hlt'; push Not at hlt'
  have htr := (firstPred_eq_true_iff I hprec S hS M m).mpr ⟨hmM', hf, hlt'⟩
  simpa [htr] using hbefore m hm

/-- **First-improvement step equivalence**: for every scan order `order` and every critical
reduced-walk family `P_minus`, `firstImprovingMove` over `S.reducedMovesWith` equals
`firstImprovingMove` over `S.fullMoves`. -/
theorem firstImprovingMove_reducedMovesWith_eq_fullMoves [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k) {S : Schedule O F}
    (hS : S.IsFeasible I)
    {P_minus : ∀ v : O, ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode}
    (hP_minus : ∀ v : O, (S.reducedDigraph I v).IsCriticalWalk (S.reducedWeight I v) (P_minus v))
    (order : List (RelocationMove O F)) :
    firstImprovingMove I hprec S hS (S.reducedMovesWith I hprec hS P_minus) order =
      firstImprovingMove I hprec S hS (S.fullMoves I) order := by
  dsimp only [firstImprovingMove]
  congr 1; ext m
  rw [Bool.eq_iff_iff, firstPred_eq_true_iff I hprec S hS, firstPred_eq_true_iff I hprec S hS]
  exact ⟨fun ⟨hm, hf, hlt⟩ ↦ ⟨S.reducedMovesWith_subset_fullMoves I hprec hS P_minus hm, hf, hlt⟩,
    fun ⟨hm, hf, hlt⟩ ↦ ⟨((S.mem_reducedMovesWith_and_makespan_lt_iff hprec hp hS hP_minus m).mpr
      ⟨hm, hf.digraph_isAcyclic, hlt⟩).1, hf, hlt⟩⟩

end SingleStepSearch

/-! ### Multi-step local search, six neighborhood-pivot variants, and exact iterate equivalence -/

section MultiStepLocalSearch

variable {O : Type u} {F : Type v}

/-- Single feasibility-preserving step under a move selector `sel`: applies `m` when `sel` returns
`some m` with a feasible image, and keeps `p` unchanged otherwise. -/
noncomputable def feasibleDescentStep [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (sel : ∀ S : Schedule O F, S.IsFeasible I → Option (RelocationMove O F))
    (p : {S : Schedule O F // S.IsFeasible I}) : {S : Schedule O F // S.IsFeasible I} :=
  match sel p.1 p.2 with
  | some m =>
    @dite _ ((p.1.applyMove m).IsFeasible I) (Classical.propDecidable _)
      (fun hf ↦ ⟨p.1.applyMove m, hf⟩) (fun _ ↦ p)
  | none => p

/-- Bundled feasible-schedule trajectory obtained by iterating `feasibleDescentStep` from
`⟨S₀, hS₀⟩`. -/
noncomputable def feasibleDescentIter [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (sel : ∀ S : Schedule O F, S.IsFeasible I → Option (RelocationMove O F))
    (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) : ℕ → {S : Schedule O F // S.IsFeasible I}
  | 0 => ⟨S₀, hS₀⟩
  | t + 1 => feasibleDescentStep I sel (feasibleDescentIter I sel S₀ hS₀ t)

private lemma feasibleDescentStep_of_none [DecidableEq O] [DecidableEq F] {I : FJSInstance O F}
    {sel : ∀ S : Schedule O F, S.IsFeasible I → Option (RelocationMove O F)}
    {p : {S : Schedule O F // S.IsFeasible I}} (hn : sel p.1 p.2 = none) :
    feasibleDescentStep I sel p = p := by simp only [feasibleDescentStep, hn]

private lemma feasibleDescentStep_of_some [DecidableEq O] [DecidableEq F] {I : FJSInstance O F}
    {sel : ∀ S : Schedule O F, S.IsFeasible I → Option (RelocationMove O F)}
    {p : {S : Schedule O F // S.IsFeasible I}} {m : RelocationMove O F}
    (hm : sel p.1 p.2 = some m) (hf : (p.1.applyMove m).IsFeasible I) :
    feasibleDescentStep I sel p = ⟨p.1.applyMove m, hf⟩ := by
  simp only [feasibleDescentStep, hm, dite_eq_left_of_eq_true (eq_true hf)]

private lemma makespan_feasibleDescentIter_antitone [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    {sel : ∀ S : Schedule O F, S.IsFeasible I → Option (RelocationMove O F)}
    (himp : ∀ (S : Schedule O F) (hS : S.IsFeasible I) (m : RelocationMove O F),
      sel S hS = some m → ∃ hf : (S.applyMove m).IsFeasible I,
        (S.applyMove m).makespan I hprec hf.digraph_isAcyclic <
          S.makespan I hprec hS.digraph_isAcyclic)
    (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    Antitone (fun t ↦
      (feasibleDescentIter I sel S₀ hS₀ t).1.makespan I hprec
        (feasibleDescentIter I sel S₀ hS₀ t).2.digraph_isAcyclic) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rcases heq : sel (feasibleDescentIter I sel S₀ hS₀ t).1
      (feasibleDescentIter I sel S₀ hS₀ t).2 with _ | m
  · have hval : (feasibleDescentIter I sel S₀ hS₀ (t + 1)).1 =
        (feasibleDescentIter I sel S₀ hS₀ t).1 :=
      congrArg Subtype.val (feasibleDescentStep_of_none heq)
    rw [makespan_congr hval hprec _ (feasibleDescentIter I sel S₀ hS₀ t).2.digraph_isAcyclic]
  · obtain ⟨hf, hlt⟩ := himp _ _ m heq
    have hval : (feasibleDescentIter I sel S₀ hS₀ (t + 1)).1 =
        (feasibleDescentIter I sel S₀ hS₀ t).1.applyMove m :=
      congrArg Subtype.val (feasibleDescentStep_of_some heq hf)
    rw [makespan_congr hval hprec _ hf.digraph_isAcyclic]
    exact hlt.le

private lemma feasibleDescentIter_add_of_none [DecidableEq O] [DecidableEq F] {I : FJSInstance O F}
    {sel : ∀ S : Schedule O F, S.IsFeasible I → Option (RelocationMove O F)}
    {S₀ : Schedule O F} {hS₀ : S₀.IsFeasible I} {t : ℕ}
    (hnone : sel (feasibleDescentIter I sel S₀ hS₀ t).1
      (feasibleDescentIter I sel S₀ hS₀ t).2 = none) :
    ∀ d : ℕ, feasibleDescentIter I sel S₀ hS₀ (t + d) = feasibleDescentIter I sel S₀ hS₀ t
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, feasibleDescentIter, feasibleDescentIter_add_of_none hnone d,
      feasibleDescentStep_of_none hnone]

private lemma sel_feasibleDescentIter_toNat_eq_none [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    {sel : ∀ S : Schedule O F, S.IsFeasible I → Option (RelocationMove O F)}
    (himp : ∀ (S : Schedule O F) (hS : S.IsFeasible I) (m : RelocationMove O F),
      sel S hS = some m → ∃ hf : (S.applyMove m).IsFeasible I,
        (S.applyMove m).makespan I hprec hf.digraph_isAcyclic <
          S.makespan I hprec hS.digraph_isAcyclic)
    (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    let T := (S₀.makespan I hprec hS₀.digraph_isAcyclic).toNat
    sel (feasibleDescentIter I sel S₀ hS₀ T).1 (feasibleDescentIter I sel S₀ hS₀ T).2 = none := by
  intro T
  by_contra hne
  obtain ⟨mT, hmT⟩ := Option.ne_none_iff_exists'.mp hne
  have hall_some : ∀ t < T,
      sel (feasibleDescentIter I sel S₀ hS₀ t).1 (feasibleDescentIter I sel S₀ hS₀ t).2 ≠ none :=
    fun t ht hnone ↦ by
      have heq := feasibleDescentIter_add_of_none hnone (T - t)
      rw [Nat.add_sub_of_le ht.le] at heq
      rw [heq] at hmT
      cases hnone.symm.trans hmT
  have hdec : ∀ t ≤ T,
      (feasibleDescentIter I sel S₀ hS₀ t).1.makespan I hprec
          (feasibleDescentIter I sel S₀ hS₀ t).2.digraph_isAcyclic + (t : ℤ) ≤
        S₀.makespan I hprec hS₀.digraph_isAcyclic := by
    intro t ht
    induction t with
    | zero => simp [feasibleDescentIter]
    | succ k ih =>
      have ihk := ih (by omega)
      obtain ⟨mk, hmk⟩ := Option.ne_none_iff_exists'.mp (hall_some k (by omega))
      obtain ⟨hfk, hstep_lt⟩ := himp _ _ mk hmk
      have hval : (feasibleDescentIter I sel S₀ hS₀ (k + 1)).1 =
          (feasibleDescentIter I sel S₀ hS₀ k).1.applyMove mk :=
        congrArg Subtype.val (feasibleDescentStep_of_some hmk hfk)
      rw [makespan_congr hval hprec _ hfk.digraph_isAcyclic]
      omega
  have h0_init : 0 ≤ S₀.makespan I hprec hS₀.digraph_isAcyclic :=
    S₀.makespan_nonneg hprec hS₀.digraph_isAcyclic fun i ↦ hp i _ (hS₀.assign_mem_eligible i)
  have hT_le : (feasibleDescentIter I sel S₀ hS₀ T).1.makespan I hprec
      (feasibleDescentIter I sel S₀ hS₀ T).2.digraph_isAcyclic ≤ 0 := by
    have hT := hdec T le_rfl
    have hT_cast : (T : ℤ) = S₀.makespan I hprec hS₀.digraph_isAcyclic :=
      Int.toNat_of_nonneg h0_init
    omega
  obtain ⟨hf_next, hlt_T⟩ := himp _ _ mT hmT
  have h0_next : 0 ≤ ((feasibleDescentIter I sel S₀ hS₀ T).1.applyMove mT).makespan I hprec
      hf_next.digraph_isAcyclic :=
    ((feasibleDescentIter I sel S₀ hS₀ T).1.applyMove mT).makespan_nonneg hprec
      hf_next.digraph_isAcyclic fun i ↦ hp i _ (hf_next.assign_mem_eligible i)
  omega

private lemma feasibleDescentIter_congr [DecidableEq O] [DecidableEq F] {I : FJSInstance O F}
    {sel₁ sel₂ : ∀ S : Schedule O F, S.IsFeasible I → Option (RelocationMove O F)}
    (heq : ∀ (S : Schedule O F) (hS : S.IsFeasible I), sel₁ S hS = sel₂ S hS)
    (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    ∀ t : ℕ, feasibleDescentIter I sel₁ S₀ hS₀ t = feasibleDescentIter I sel₂ S₀ hS₀ t
  | 0 => rfl
  | t + 1 => by
    dsimp only [feasibleDescentIter]
    rw [feasibleDescentIter_congr heq S₀ hS₀ t]
    dsimp only [feasibleDescentStep]; rw [heq]

/-- Iterate `t` of best-improvement local search starting from `(S₀, hS₀)` under neighborhood
selector `M` and scan order `order`. -/
noncomputable def bestImprovementIter [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) (t : ℕ) :
    Schedule O F :=
  (feasibleDescentIter I (fun S hS ↦ bestImprovingMove I hprec S hS (M S hS) order) S₀ hS₀ t).1

@[simp] theorem bestImprovementIter_zero [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    bestImprovementIter I hprec M order S₀ hS₀ 0 = S₀ := by rfl

/-- Every iterate of `bestImprovementIter` is feasible for `I`. -/
theorem isFeasible_bestImprovementIter [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) (t : ℕ) :
    (bestImprovementIter I hprec M order S₀ hS₀ t).IsFeasible I :=
  (feasibleDescentIter I (fun S hS ↦ bestImprovingMove I hprec S hS (M S hS) order) S₀ hS₀ t).2

/-- Successor-step recurrence of `bestImprovementIter`. -/
theorem bestImprovementIter_succ [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) (t : ℕ) :
    bestImprovementIter I hprec M order S₀ hS₀ (t + 1) =
      match bestImprovingMove I hprec (bestImprovementIter I hprec M order S₀ hS₀ t)
        (isFeasible_bestImprovementIter I hprec M order S₀ hS₀ t)
        (M (bestImprovementIter I hprec M order S₀ hS₀ t)
          (isFeasible_bestImprovementIter I hprec M order S₀ hS₀ t)) order with
      | some m => (bestImprovementIter I hprec M order S₀ hS₀ t).applyMove m
      | none => bestImprovementIter I hprec M order S₀ hS₀ t := by
  dsimp only [bestImprovementIter, isFeasible_bestImprovementIter, feasibleDescentIter]
  cases heq : bestImprovingMove I hprec _ _ _ order with
  | none => rw [feasibleDescentStep_of_none heq]; simp only [heq]
  | some m =>
    obtain ⟨_, hf, _, _, _, _, _, _⟩ := bestImprovingMove_eq_some_spec heq
    rw [feasibleDescentStep_of_some heq hf]; simp only [heq]

/-- Makespan along `bestImprovementIter` is antitone in the step index `t`. -/
theorem makespan_bestImprovementIter_antitone [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    Antitone (fun t ↦
      (bestImprovementIter I hprec M order S₀ hS₀ t).makespan I hprec
        (isFeasible_bestImprovementIter I hprec M order S₀ hS₀ t).digraph_isAcyclic) :=
  makespan_feasibleDescentIter_antitone hprec
    (fun _ _ _ hm ↦
      let ⟨_, hf, _, _, _, hlt, _, _⟩ := bestImprovingMove_eq_some_spec hm
      ⟨hf, hlt⟩)
    S₀ hS₀

/-- Best-improvement local search run to convergence at step `(S₀.makespan ...).toNat`. -/
noncomputable def bestImprovementLocalSearch [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    Schedule O F :=
  bestImprovementIter I hprec M order S₀ hS₀ (S₀.makespan I hprec hS₀.digraph_isAcyclic).toNat

/-- Feasibility of the final schedule returned by `bestImprovementLocalSearch`. -/
theorem isFeasible_bestImprovementLocalSearch [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    (bestImprovementLocalSearch I hprec M order S₀ hS₀).IsFeasible I :=
  isFeasible_bestImprovementIter I hprec M order S₀ hS₀ _

/-- `bestImprovementLocalSearch` never worsens the initial makespan. -/
theorem makespan_bestImprovementLocalSearch_le [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    (bestImprovementLocalSearch I hprec M order S₀ hS₀).makespan I hprec
        (isFeasible_bestImprovementLocalSearch I hprec M order S₀ hS₀).digraph_isAcyclic ≤
      S₀.makespan I hprec hS₀.digraph_isAcyclic := by
  have h := makespan_bestImprovementIter_antitone I hprec M order S₀ hS₀
    (Nat.zero_le (S₀.makespan I hprec hS₀.digraph_isAcyclic).toNat)
  dsimp only [bestImprovementLocalSearch]
  exact h.trans_eq (makespan_congr (bestImprovementIter_zero I hprec M order S₀ hS₀) hprec _ _)

/-- Exact local optimality of `bestImprovementLocalSearch` under nonnegative processing times when
`M` consists of feasible moves covered by `order`. -/
theorem isLocallyOptimal_bestImprovementLocalSearch [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    {M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F)}
    (hM : ∀ (S : Schedule O F) (hS : S.IsFeasible I), ∀ m ∈ M S hS, (S.applyMove m).IsFeasible I)
    {order : List (RelocationMove O F)}
    (hord : ∀ (S : Schedule O F) (hS : S.IsFeasible I), ∀ m ∈ M S hS, m ∈ order)
    (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    let S_star := bestImprovementLocalSearch I hprec M order S₀ hS₀
    let hS_star := isFeasible_bestImprovementLocalSearch I hprec M order S₀ hS₀
    S_star.IsLocallyOptimal I hprec hS_star (M S_star hS_star) := by
  intro S_star hS_star m hm hacyc
  have hnone : bestImprovingMove I hprec S_star hS_star (M S_star hS_star) order = none :=
    sel_feasibleDescentIter_toNat_eq_none hprec hp
      (sel := fun S hS ↦ bestImprovingMove I hprec S hS (M S hS) order)
      (fun _ _ _ hm' ↦
        let ⟨_, hf, _, _, _, hlt, _, _⟩ := bestImprovingMove_eq_some_spec hm'
        ⟨hf, hlt⟩)
      S₀ hS₀
  exact bestImprovingMove_eq_none_iff.mp hnone m (hord S_star hS_star m hm) hm
    (hM S_star hS_star m hm)

/-- Iterate `t` of first-improvement local search starting from `(S₀, hS₀)` under neighborhood
selector `M` and scan order `order`. -/
noncomputable def firstImprovementIter [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) (t : ℕ) :
    Schedule O F :=
  (feasibleDescentIter I (fun S hS ↦ firstImprovingMove I hprec S hS (M S hS) order) S₀ hS₀ t).1

@[simp] theorem firstImprovementIter_zero [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    firstImprovementIter I hprec M order S₀ hS₀ 0 = S₀ := by rfl

/-- Every iterate of `firstImprovementIter` is feasible for `I`. -/
theorem isFeasible_firstImprovementIter [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) (t : ℕ) :
    (firstImprovementIter I hprec M order S₀ hS₀ t).IsFeasible I :=
  (feasibleDescentIter I (fun S hS ↦ firstImprovingMove I hprec S hS (M S hS) order) S₀ hS₀ t).2

/-- Successor-step recurrence of `firstImprovementIter`. -/
theorem firstImprovementIter_succ [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) (t : ℕ) :
    firstImprovementIter I hprec M order S₀ hS₀ (t + 1) =
      match firstImprovingMove I hprec (firstImprovementIter I hprec M order S₀ hS₀ t)
        (isFeasible_firstImprovementIter I hprec M order S₀ hS₀ t)
        (M (firstImprovementIter I hprec M order S₀ hS₀ t)
          (isFeasible_firstImprovementIter I hprec M order S₀ hS₀ t)) order with
      | some m => (firstImprovementIter I hprec M order S₀ hS₀ t).applyMove m
      | none => firstImprovementIter I hprec M order S₀ hS₀ t := by
  dsimp only [firstImprovementIter, isFeasible_firstImprovementIter, feasibleDescentIter]
  cases heq : firstImprovingMove I hprec _ _ _ order with
  | none => rw [feasibleDescentStep_of_none heq]; simp only [heq]
  | some m =>
    obtain ⟨_, hf, _, _, _, _, _⟩ := firstImprovingMove_eq_some_spec heq
    rw [feasibleDescentStep_of_some heq hf]; simp only [heq]

/-- Makespan along `firstImprovementIter` is antitone in the step index `t`. -/
theorem makespan_firstImprovementIter_antitone [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    Antitone (fun t ↦
      (firstImprovementIter I hprec M order S₀ hS₀ t).makespan I hprec
        (isFeasible_firstImprovementIter I hprec M order S₀ hS₀ t).digraph_isAcyclic) :=
  makespan_feasibleDescentIter_antitone hprec
    (fun _ _ _ hm ↦
      let ⟨_, hf, _, _, _, hlt, _⟩ := firstImprovingMove_eq_some_spec hm
      ⟨hf, hlt⟩)
    S₀ hS₀

/-- First-improvement local search run to convergence at step `(S₀.makespan ...).toNat`. -/
noncomputable def firstImprovementLocalSearch [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    Schedule O F :=
  firstImprovementIter I hprec M order S₀ hS₀ (S₀.makespan I hprec hS₀.digraph_isAcyclic).toNat

/-- Feasibility of the final schedule returned by `firstImprovementLocalSearch`. -/
theorem isFeasible_firstImprovementLocalSearch [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    (firstImprovementLocalSearch I hprec M order S₀ hS₀).IsFeasible I :=
  isFeasible_firstImprovementIter I hprec M order S₀ hS₀ _

/-- `firstImprovementLocalSearch` never worsens the initial makespan. -/
theorem makespan_firstImprovementLocalSearch_le [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    (firstImprovementLocalSearch I hprec M order S₀ hS₀).makespan I hprec
        (isFeasible_firstImprovementLocalSearch I hprec M order S₀ hS₀).digraph_isAcyclic ≤
      S₀.makespan I hprec hS₀.digraph_isAcyclic := by
  have h := makespan_firstImprovementIter_antitone I hprec M order S₀ hS₀
    (Nat.zero_le (S₀.makespan I hprec hS₀.digraph_isAcyclic).toNat)
  dsimp only [firstImprovementLocalSearch]
  exact h.trans_eq (makespan_congr (firstImprovementIter_zero I hprec M order S₀ hS₀) hprec _ _)

/-- Exact local optimality of `firstImprovementLocalSearch` under nonnegative processing times when
`M` consists of feasible moves covered by `order`. -/
theorem isLocallyOptimal_firstImprovementLocalSearch [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    {M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F)}
    (hM : ∀ (S : Schedule O F) (hS : S.IsFeasible I), ∀ m ∈ M S hS, (S.applyMove m).IsFeasible I)
    {order : List (RelocationMove O F)}
    (hord : ∀ (S : Schedule O F) (hS : S.IsFeasible I), ∀ m ∈ M S hS, m ∈ order)
    (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    let S_star := firstImprovementLocalSearch I hprec M order S₀ hS₀
    let hS_star := isFeasible_firstImprovementLocalSearch I hprec M order S₀ hS₀
    S_star.IsLocallyOptimal I hprec hS_star (M S_star hS_star) := by
  intro S_star hS_star m hm hacyc
  have hnone : firstImprovingMove I hprec S_star hS_star (M S_star hS_star) order = none :=
    sel_feasibleDescentIter_toNat_eq_none hprec hp
      (sel := fun S hS ↦ firstImprovingMove I hprec S hS (M S hS) order)
      (fun _ _ _ hm' ↦
        let ⟨_, hf, _, _, _, hlt, _⟩ := firstImprovingMove_eq_some_spec hm'
        ⟨hf, hlt⟩)
      S₀ hS₀
  exact firstImprovingMove_eq_none_iff.mp hnone m (hord S_star hS_star m hm) hm
    (hM S_star hS_star m hm)

/-- **Exact all-iterates equivalence for best-improvement local search** (parametric in critical
reduced walks): every iterate `t` over `Schedule.reducedMovesWith` equals iterate `t` over
`Schedule.fullMoves`. -/
theorem bestImprovementIter_reducedMovesWith_eq_full [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    {P_minus : ∀ (S : Schedule O F), S.IsFeasible I → ∀ v : O,
      ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode}
    (hP_minus : ∀ (S : Schedule O F) (hS : S.IsFeasible I) (v : O),
      (S.reducedDigraph I v).IsCriticalWalk (S.reducedWeight I v) (P_minus S hS v))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) (t : ℕ) :
    bestImprovementIter I hprec (fun S hS ↦ S.reducedMovesWith I hprec hS (P_minus S hS))
        order S₀ hS₀ t =
      bestImprovementIter I hprec (fun S _ ↦ S.fullMoves I) order S₀ hS₀ t :=
  congrArg Subtype.val <| feasibleDescentIter_congr
    (fun S hS ↦ bestImprovingMove_reducedMovesWith_eq_fullMoves hprec hp hS (hP_minus S hS) order)
    S₀ hS₀ t

/-- **Exact all-iterates equivalence for canonical reduced best-improvement local search**: every
iterate `t` over `Schedule.reducedMoves` equals iterate `t` over `Schedule.fullMoves`. -/
theorem bestImprovementIter_reduced_eq_full [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) (t : ℕ) :
    bestImprovementIter I hprec (fun S hS ↦ S.reducedMoves I hprec hS) order S₀ hS₀ t =
      bestImprovementIter I hprec (fun S _ ↦ S.fullMoves I) order S₀ hS₀ t :=
  bestImprovementIter_reducedMovesWith_eq_full hprec hp
    (fun S hS ↦ S.isCriticalWalk_canonicalReducedWalk I hprec hS) order S₀ hS₀ t

/-- **Final-solution equivalence for best-improvement local search**: reduced-neighborhood and
full-neighborhood best-improvement local search converge to the exact same schedule. -/
theorem bestImprovementLocalSearch_reduced_eq_full [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    bestImprovementLocalSearch I hprec (fun S hS ↦ S.reducedMoves I hprec hS) order S₀ hS₀ =
      bestImprovementLocalSearch I hprec (fun S _ ↦ S.fullMoves I) order S₀ hS₀ :=
  bestImprovementIter_reduced_eq_full hprec hp order S₀ hS₀ _

/-- **Exact all-iterates equivalence for first-improvement local search** (parametric in critical
reduced walks): every iterate `t` over `Schedule.reducedMovesWith` equals iterate `t` over
`Schedule.fullMoves`. -/
theorem firstImprovementIter_reducedMovesWith_eq_full [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    {P_minus : ∀ (S : Schedule O F), S.IsFeasible I → ∀ v : O,
      ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode}
    (hP_minus : ∀ (S : Schedule O F) (hS : S.IsFeasible I) (v : O),
      (S.reducedDigraph I v).IsCriticalWalk (S.reducedWeight I v) (P_minus S hS v))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) (t : ℕ) :
    firstImprovementIter I hprec (fun S hS ↦ S.reducedMovesWith I hprec hS (P_minus S hS))
        order S₀ hS₀ t =
      firstImprovementIter I hprec (fun S _ ↦ S.fullMoves I) order S₀ hS₀ t :=
  congrArg Subtype.val <| feasibleDescentIter_congr
    (fun S hS ↦ firstImprovingMove_reducedMovesWith_eq_fullMoves hprec hp hS (hP_minus S hS) order)
    S₀ hS₀ t

/-- **Exact all-iterates equivalence for canonical reduced first-improvement local search**: every
iterate `t` over `Schedule.reducedMoves` equals iterate `t` over `Schedule.fullMoves`. -/
theorem firstImprovementIter_reduced_eq_full [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) (t : ℕ) :
    firstImprovementIter I hprec (fun S hS ↦ S.reducedMoves I hprec hS) order S₀ hS₀ t =
      firstImprovementIter I hprec (fun S _ ↦ S.fullMoves I) order S₀ hS₀ t :=
  firstImprovementIter_reducedMovesWith_eq_full hprec hp
    (fun S hS ↦ S.isCriticalWalk_canonicalReducedWalk I hprec hS) order S₀ hS₀ t

/-- **Final-solution equivalence for first-improvement local search**: reduced-neighborhood and
full-neighborhood first-improvement local search converge to the exact same schedule. -/
theorem firstImprovementLocalSearch_reduced_eq_full [Fintype O] [Fintype F] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    firstImprovementLocalSearch I hprec (fun S hS ↦ S.reducedMoves I hprec hS) order S₀ hS₀ =
      firstImprovementLocalSearch I hprec (fun S _ ↦ S.fullMoves I) order S₀ hS₀ :=
  firstImprovementIter_reduced_eq_full hprec hp order S₀ hS₀ _

/-- Number of active improving iterations executed by `bestImprovementIter` before convergence. -/
noncomputable def bestImprovementSteps [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) : ℕ :=
  (@Finset.filter ℕ
    (fun t ↦ bestImprovementIter I hprec M order S₀ hS₀ (t + 1) ≠
      bestImprovementIter I hprec M order S₀ hS₀ t)
    (Classical.decPred _)
    (Finset.range (S₀.makespan I hprec hS₀.digraph_isAcyclic).toNat)).card

/-- Number of active improving iterations executed by `firstImprovementIter` before convergence. -/
noncomputable def firstImprovementSteps [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) : ℕ :=
  (@Finset.filter ℕ
    (fun t ↦ firstImprovementIter I hprec M order S₀ hS₀ (t + 1) ≠
      firstImprovementIter I hprec M order S₀ hS₀ t)
    (Classical.decPred _)
    (Finset.range (S₀.makespan I hprec hS₀.digraph_isAcyclic).toNat)).card

/-- Reduced-neighborhood and full-neighborhood best-improvement local search execute the exact same
number of active improving iterations. -/
theorem bestImprovementSteps_reduced_eq_full [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    bestImprovementSteps I hprec (fun S hS ↦ S.reducedMoves I hprec hS) order S₀ hS₀ =
      bestImprovementSteps I hprec (fun S _ ↦ S.fullMoves I) order S₀ hS₀ := by
  dsimp only [bestImprovementSteps]
  refine congrArg Finset.card
    (@Finset.filter_congr ℕ _ _ (Classical.decPred _) (Classical.decPred _) _ fun t _ ↦ ?_)
  rw [bestImprovementIter_reduced_eq_full hprec hp order S₀ hS₀,
    bestImprovementIter_reduced_eq_full hprec hp order S₀ hS₀]

/-- Reduced-neighborhood and full-neighborhood first-improvement local search execute the exact
same number of active improving iterations. -/
theorem firstImprovementSteps_reduced_eq_full [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    firstImprovementSteps I hprec (fun S hS ↦ S.reducedMoves I hprec hS) order S₀ hS₀ =
      firstImprovementSteps I hprec (fun S _ ↦ S.fullMoves I) order S₀ hS₀ := by
  dsimp only [firstImprovementSteps]
  refine congrArg Finset.card
    (@Finset.filter_congr ℕ _ _ (Classical.decPred _) (Classical.decPred _) _ fun t _ ↦ ?_)
  rw [firstImprovementIter_reduced_eq_full hprec hp order S₀ hS₀,
    firstImprovementIter_reduced_eq_full hprec hp order S₀ hS₀]

/-! ### The six local search variations and canonical `localSearch` operator -/

/-- Variation 1 (Full × Best-Improvement): best-neighbor local search over `Schedule.fullMoves`. -/
noncomputable def fullBestLocalSearch [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    Schedule O F :=
  bestImprovementLocalSearch I hprec (fun S _ ↦ S.fullMoves I) order S₀ hS₀

/-- Variation 2 (Reduced × Best-Improvement): best-neighbor local search over
`Schedule.reducedMoves`. -/
noncomputable def reducedBestLocalSearch [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    Schedule O F :=
  bestImprovementLocalSearch I hprec (fun S hS ↦ S.reducedMoves I hprec hS) order S₀ hS₀

/-- Variation 3 (Cropped × Best-Improvement): best-neighbor local search over
`Schedule.croppedMoves`. -/
noncomputable def croppedBestLocalSearch [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    Schedule O F :=
  bestImprovementLocalSearch I hprec (fun S hS ↦ S.croppedMoves I hprec hS) order S₀ hS₀

/-- Variation 4 (Full × First-Improvement): first-improvement local search over
`Schedule.fullMoves`. -/
noncomputable def fullFirstLocalSearch [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    Schedule O F :=
  firstImprovementLocalSearch I hprec (fun S _ ↦ S.fullMoves I) order S₀ hS₀

/-- Variation 5 (Reduced × First-Improvement): first-improvement local search over
`Schedule.reducedMoves`. -/
noncomputable def reducedFirstLocalSearch [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    Schedule O F :=
  firstImprovementLocalSearch I hprec (fun S hS ↦ S.reducedMoves I hprec hS) order S₀ hS₀

/-- Variation 6 (Cropped × First-Improvement): first-improvement local search over
`Schedule.croppedMoves`. -/
noncomputable def croppedFirstLocalSearch [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hprec : I.prec.IsAcyclic)
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I) :
    Schedule O F :=
  firstImprovementLocalSearch I hprec (fun S hS ↦ S.croppedMoves I hprec hS) order S₀ hS₀

/-- Canonical best-neighbor local search with reduced neighborhood over `canonicalMoveOrder O F`
on a well-formed instance `I`. -/
noncomputable def localSearch [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hI : I.IsWellFormed) (S : Schedule O F) (hS : S.IsFeasible I) :
    Schedule O F :=
  reducedBestLocalSearch I hI.prec_isAcyclic (canonicalMoveOrder O F) S hS

/-- `localSearch` produces the exact same schedule as `fullBestLocalSearch` over
`canonicalMoveOrder O F`. -/
theorem localSearch_eq_fullBestLocalSearch [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hI : I.IsWellFormed) (S : Schedule O F)
    (hS : S.IsFeasible I) :
    localSearch I hI S hS =
      fullBestLocalSearch I hI.prec_isAcyclic (canonicalMoveOrder O F) S hS :=
  bestImprovementLocalSearch_reduced_eq_full hI.prec_isAcyclic
    (fun _ _ hk ↦ hI.procTime_nonneg hk) (canonicalMoveOrder O F) S hS

/-- Feasibility of the schedule returned by `localSearch`. -/
theorem isFeasible_localSearch [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (hI : I.IsWellFormed) (S : Schedule O F) (hS : S.IsFeasible I) :
    (localSearch I hI S hS).IsFeasible I :=
  isFeasible_bestImprovementLocalSearch I hI.prec_isAcyclic _ _ S hS

/-- `localSearch` never increases makespan relative to its input schedule `S`. -/
theorem makespan_localSearch_le [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hI : I.IsWellFormed) (S : Schedule O F)
    (hS : S.IsFeasible I) :
    (localSearch I hI S hS).makespan I hI.prec_isAcyclic
        (isFeasible_localSearch I hI S hS).digraph_isAcyclic ≤
      S.makespan I hI.prec_isAcyclic hS.digraph_isAcyclic :=
  makespan_bestImprovementLocalSearch_le I hI.prec_isAcyclic _ _ S hS

/-- **Exact full-neighborhood local optimality of `localSearch`**: although `localSearch` inspects
only `Schedule.reducedMoves`, the returned schedule `S_star` is locally optimal across the entire
`S_star.fullMoves I` neighborhood. -/
theorem isLocallyOptimal_localSearch [Fintype O] [Fintype F] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (hI : I.IsWellFormed) (S : Schedule O F)
    (hS : S.IsFeasible I) :
    let S_star := localSearch I hI S hS
    let hS_star := isFeasible_localSearch I hI S hS
    S_star.IsLocallyOptimal I hI.prec_isAcyclic hS_star (S_star.fullMoves I) := by
  intro S_star hS_star
  have hopt_red : S_star.IsLocallyOptimal I hI.prec_isAcyclic hS_star
      (S_star.reducedMoves I hI.prec_isAcyclic hS_star) :=
    isLocallyOptimal_bestImprovementLocalSearch hI.prec_isAcyclic
      (fun _ _ hk ↦ hI.procTime_nonneg hk)
      (fun _ hS' _ hm ↦ Schedule.isFeasible_applyMove_of_mem_reducedMoves hS' hm)
      (fun S' hS' _ hm ↦ S'.mem_canonicalMoveOrder_of_mem_fullMoves hS'.queueConsistent
        (S'.reducedMoves_subset_fullMoves I hI.prec_isAcyclic hS' hm))
      S hS
  exact (S_star.isLocallyOptimal_reducedMovesWith_iff_fullMoves hI.prec_isAcyclic
    (fun _ _ hk ↦ hI.procTime_nonneg hk) hS_star
    (S_star.isCriticalWalk_canonicalReducedWalk I hI.prec_isAcyclic hS_star)).mp hopt_red

/-- Concrete non-vacuity and strict-improvement verification: running `localSearch` on
`fig1Instance` from `fig2aSchedule` (`makespan = 658`) produces a feasible locally optimal schedule
with makespan at most `528`. -/
theorem makespan_localSearch_fig2aSchedule_le :
    (localSearch fig1Instance isWellFormed_fig1Instance fig2aSchedule
      isFeasible_fig2aSchedule).makespan fig1Instance
      isWellFormed_fig1Instance.prec_isAcyclic
      (isFeasible_localSearch fig1Instance isWellFormed_fig1Instance fig2aSchedule
        isFeasible_fig2aSchedule).digraph_isAcyclic ≤ 528 := by
  let hI := isWellFormed_fig1Instance
  let hS := isFeasible_fig2aSchedule
  let M : ∀ S : Schedule (Fin 5) (Fin 2), S.IsFeasible fig1Instance →
      Finset (RelocationMove (Fin 5) (Fin 2)) :=
    fun S hS' ↦ S.reducedMoves fig1Instance hI.prec_isAcyclic hS'
  let ord := canonicalMoveOrder (Fin 5) (Fin 2)
  have hm_red : (⟨1, 1, 2⟩ : RelocationMove (Fin 5) (Fin 2)) ∈ M fig2aSchedule hS :=
    croppedMovesWith_misses_improving_move_fig2a.2.2.1 _
      (fig2aSchedule.isCriticalWalk_canonicalReducedWalk fig1Instance hI.prec_isAcyclic hS)
  have hm_ord : (⟨1, 1, 2⟩ : RelocationMove (Fin 5) (Fin 2)) ∈ ord :=
    fig2aSchedule.mem_canonicalMoveOrder_of_mem_fullMoves hS.queueConsistent
      (fig2aSchedule.reducedMoves_subset_fullMoves fig1Instance hI.prec_isAcyclic hS hm_red)
  have heq_m : fig2aSchedule.applyMove ⟨1, 1, 2⟩ = fig2bSchedule :=
    croppedMovesWith_misses_improving_move_fig2a.1
  have hfeas_m : (fig2aSchedule.applyMove ⟨1, 1, 2⟩).IsFeasible fig1Instance :=
    heq_m.symm ▸ isFeasible_fig2bSchedule
  have h528 : (fig2aSchedule.applyMove ⟨1, 1, 2⟩).makespan fig1Instance hI.prec_isAcyclic
      hfeas_m.digraph_isAcyclic = 528 := by
    rw [makespan_congr heq_m hI.prec_isAcyclic hfeas_m.digraph_isAcyclic
      isFeasible_fig2bSchedule.digraph_isAcyclic, makespan_fig2bSchedule]
  have hnot_none : bestImprovingMove fig1Instance hI.prec_isAcyclic fig2aSchedule hS
      (M fig2aSchedule hS) ord ≠ none := fun hnone ↦ by
    have hge := bestImprovingMove_eq_none_iff.mp hnone ⟨1, 1, 2⟩ hm_ord hm_red hfeas_m
    rw [makespan_fig2aSchedule, h528] at hge; omega
  obtain ⟨m_star, hm_star⟩ := Option.ne_none_iff_exists'.mp hnot_none
  obtain ⟨_, hfeas_star, l₁, l₂, hsplit, _, hl₁, hl₂⟩ := bestImprovingMove_eq_some_spec hm_star
  have hstep1_le : (fig2aSchedule.applyMove m_star).makespan fig1Instance hI.prec_isAcyclic
      hfeas_star.digraph_isAcyclic ≤ 528 := by
    rw [← h528]; rw [hsplit] at hm_ord
    rcases List.mem_append.mp hm_ord with h₁ | h₂
    · exact (hl₁ _ h₁ hm_red hfeas_m).le
    · rcases List.mem_cons.mp h₂ with rfl | h₃
      · exact le_rfl
      · exact hl₂ _ h₃ hm_red hfeas_m
  have hiter1 : bestImprovementIter fig1Instance hI.prec_isAcyclic M ord fig2aSchedule hS 1 =
      fig2aSchedule.applyMove m_star :=
    congrArg Subtype.val (feasibleDescentStep_of_some hm_star hfeas_star)
  have hT_pos : 1 ≤ (fig2aSchedule.makespan fig1Instance hI.prec_isAcyclic
      hS.digraph_isAcyclic).toNat := by rw [makespan_fig2aSchedule]; decide
  have hanti := makespan_bestImprovementIter_antitone fig1Instance hI.prec_isAcyclic M ord
    fig2aSchedule hS hT_pos
  have h1_eq := makespan_congr hiter1 hI.prec_isAcyclic
    (isFeasible_bestImprovementIter fig1Instance hI.prec_isAcyclic M ord
      fig2aSchedule hS 1).digraph_isAcyclic
    hfeas_star.digraph_isAcyclic
  exact hanti.trans (h1_eq.le.trans hstep1_le)

/-- Under nonnegative processing times, if `bestImprovementLocalSearch` does not strictly reduce
the makespan of `S₀`, then it returns `S₀` unchanged. -/
theorem bestImprovementLocalSearch_eq_self_of_makespan_ge [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    (M : ∀ S : Schedule O F, S.IsFeasible I → Finset (RelocationMove O F))
    (order : List (RelocationMove O F)) (S₀ : Schedule O F) (hS₀ : S₀.IsFeasible I)
    (hge : S₀.makespan I hprec hS₀.digraph_isAcyclic ≤
      (bestImprovementLocalSearch I hprec M order S₀ hS₀).makespan I hprec
        (isFeasible_bestImprovementLocalSearch I hprec M order S₀ hS₀).digraph_isAcyclic) :
    bestImprovementLocalSearch I hprec M order S₀ hS₀ = S₀ := by
  cases hsel : bestImprovingMove I hprec S₀ hS₀ (M S₀ hS₀) order with
  | none =>
    have h0 := congrArg Subtype.val <| feasibleDescentIter_add_of_none
      (sel := fun S hS ↦ bestImprovingMove I hprec S hS (M S hS) order) (hS₀ := hS₀) (t := 0)
      hsel (S₀.makespan I hprec hS₀.digraph_isAcyclic).toNat
    rw [Nat.zero_add] at h0
    exact h0
  | some m =>
    exfalso
    obtain ⟨_, hfm, _, _, _, hlt, _, _⟩ := bestImprovingMove_eq_some_spec hsel
    have h0_m : 0 ≤ (S₀.applyMove m).makespan I hprec hfm.digraph_isAcyclic :=
      (S₀.applyMove m).makespan_nonneg hprec hfm.digraph_isAcyclic
        fun i ↦ hp i _ (hfm.assign_mem_eligible i)
    have hT1 : 1 ≤ (S₀.makespan I hprec hS₀.digraph_isAcyclic).toNat := by omega
    have hiter1 : bestImprovementIter I hprec M order S₀ hS₀ 1 = S₀.applyMove m :=
      congrArg Subtype.val (feasibleDescentStep_of_some hsel hfm)
    have hanti := makespan_bestImprovementIter_antitone I hprec M order S₀ hS₀ hT1
    dsimp only at hanti
    dsimp only [bestImprovementLocalSearch] at hge
    rw [makespan_congr hiter1 hprec _ hfm.digraph_isAcyclic] at hanti
    omega

end MultiStepLocalSearch

end Papers.arxiv_2403_16787
