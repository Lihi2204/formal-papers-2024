module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Azogagh, Zelma Aubin Birba, Josée
   Desharnais, Sébastien Gambs, Marc-Olivier Killijian, Nadia Tawbi, "GRAND : Graph
   Reconstruction from potential partial Adjacency and Neighborhood Data", arXiv:2412.02329,
   https://arxiv.org/abs/2412.02329. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02329.Propositions

import Mathlib.Data.Finset.Powerset

/-!
# Topological Attacks (Algorithms 1–8) and Soundness Proofs (`arXiv:2412.02329`)

This module formalizes all eight deterministic topological reconstruction algorithms from
Section 4.1 of Azogagh et al., *"GRAND : Graph Reconstruction from potential
partial Adjacency and Neighborhood Data"* (`arXiv:2412.02329`), proves monotone refinement and
consistency preservation for every pass, establishes termination and exact recovery on complete
outputs for the composed fixpoint loop `TopologicalAttack`, and provides an end-to-end exact
reconstruction witness with zero prior knowledge.

## Main definitions

* `degreeCombinationAttack` (Algorithm 1, with repaired
  candidate bound `deg(v) + deg(u) ≤ s + 1` and exact unique-subset check).
* `degreeMatchingAttack` (Algorithm 2).
* `neighborMatchingAttack` (Algorithm 3).
* `degreeCompletionAttack` (Algorithm 4).
* `neighborCompletionAttack` (Algorithm 5).
* `triangleAttack` (Algorithm 6).
* `bicliqueAttack` (Algorithm 7, with repaired `V \ (Γ⋆(u) ∪ Γ⋆(v))`
  complement branch).
* `topologicalStep`, `topologicalLoop`, and `topologicalAttack` (Algorithm 8).

## Main results

* Soundness (`Consistent G Gstar → Consistent G (attack Gstar (commonNeighborsMatrix G))`) and
  monotonicity (`Gstar.Refines (attack Gstar M)`) for all seven atomic attacks and
  `topologicalStep`.
* `topologicalAttack_consistent`, `topologicalAttack_fixpoint`, and
  `topologicalAttack_knownGraph_eq_of_isComplete`: termination at a sound fixpoint and exact
  recovery of `G` whenever the output is complete.
* `topologicalAttack_reconstructs_path3_empty_prior`: concrete end-to-end witness that
  `topologicalAttack` with empty prior knowledge (`E₀ = E₁ = ⊥`) completely and exactly
  reconstructs `P₃`.
-/

public section

namespace Papers.arxiv_2412_02329

section AtomicAttacks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Candidate neighbor pool for vertex `u` in repaired Algorithm 1 (`DegreeCombinationAttack`):
vertices `v ≠ u` satisfying the sharp Proposition 1 degree bound
`M(v, v) + M(u, u) ≤ (∑ x, M(u, x)) + 1`. -/
@[expose] def degreeCombinationCandidates (M : Matrix V V ℕ) (u : V) : Finset V :=
  Finset.univ.filter fun v ↦ v ≠ u ∧ M v v + M u u ≤ (∑ x : V, M u x) + 1

/-- All candidate neighbor subsets of size `M(u, u)` whose diagonal-degree sum equals the `u`-th
row sum of `M`. -/
@[expose] def degreeCombinationValidSets (M : Matrix V V ℕ) (u : V) : Finset (Finset V) :=
  ((degreeCombinationCandidates M u).powersetCard (M u u)).filter fun C ↦
    ∑ w ∈ C, M w w = ∑ x : V, M u x

/-- **Algorithm 1** (`DegreeCombinationAttack`, lines 445–480,
with repaired candidate bound `M(v, v) + M(u, u) ≤ s + 1` and exact unique-subset check):
infers `present` edges from a unique matching degree-sum subset and `absent` edges outside the
candidate pool. -/
@[expose] def degreeCombinationAttack (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    PartialGraph V :=
  Gstar.refineWith
    (fun u v ↦ decide ((degreeCombinationValidSets M u).card = 1 ∧
      ∀ C ∈ degreeCombinationValidSets M u, v ∈ C))
    (fun u v ↦ decide ((∑ x : V, M u x) + 1 < M v v + M u u))

/-- Monotone refinement of `degreeCombinationAttack`. -/
theorem refines_degreeCombinationAttack (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    Gstar.Refines (degreeCombinationAttack Gstar M) :=
  Gstar.refines_refineWith _ _

/-- Soundness of repaired Algorithm 1 (`degreeCombinationAttack`). -/
theorem consistent_degreeCombinationAttack {G : SimpleGraph V} [DecidableRel G.Adj]
    {Gstar : PartialGraph V} (hcons : Gstar.Consistent G) :
    (degreeCombinationAttack Gstar (commonNeighborsMatrix G)).Consistent G := by
  refine Gstar.consistent_refineWith hcons ?_ ?_
  · intro u v hp
    simp only [decide_eq_true_eq] at hp
    have hmem : G.neighborFinset u ∈ degreeCombinationValidSets (commonNeighborsMatrix G) u := by
      rw [degreeCombinationValidSets, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, by rw [commonNeighborsMatrix_diag, SimpleGraph.card_neighborFinset_eq_degree]⟩,
        ?_⟩
      · intro w hw
        have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        rw [degreeCombinationCandidates, Finset.mem_filter]
        refine ⟨Finset.mem_univ w, huw.ne', ?_⟩
        simpa [commonNeighborsMatrix_diag] using degree_add_degree_le_row_sum_add_one G huw
      · simpa [commonNeighborsMatrix_diag] using
          (sum_row_commonNeighborsMatrix_eq_sum_neighbor_degree G u).symm
    exact (G.mem_neighborFinset u v).mp (hp.2 (G.neighborFinset u) hmem)
  · intro u v ha huv
    simp only [decide_eq_true_eq, commonNeighborsMatrix_diag] at ha
    have hle := degree_add_degree_le_row_sum_add_one G huv
    omega

/-- **Algorithm 2** (`DegreeMatchingAttack`, lines 498–516):
if `|Γ⋆(u)| = M(u, u)`, marks all vertices outside `Γ⋆(u)` as non-neighbors of `u`. -/
@[expose] def degreeMatchingAttack (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    PartialGraph V :=
  Gstar.refineWith
    (fun _ _ ↦ false)
    (fun u v ↦ decide ((Gstar.knownNeighbors u).card = M u u ∧ v ∉ Gstar.knownNeighbors u))

/-- Monotone refinement of `degreeMatchingAttack`. -/
theorem refines_degreeMatchingAttack (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    Gstar.Refines (degreeMatchingAttack Gstar M) :=
  Gstar.refines_refineWith _ _

/-- Soundness of Algorithm 2 (`degreeMatchingAttack`), by Proposition 2 Part 1. -/
theorem consistent_degreeMatchingAttack {G : SimpleGraph V} [DecidableRel G.Adj]
    {Gstar : PartialGraph V} (hcons : Gstar.Consistent G) :
    (degreeMatchingAttack Gstar (commonNeighborsMatrix G)).Consistent G := by
  refine Gstar.consistent_refineWith hcons (fun _ _ h ↦ by cases h) ?_
  intro u v ha
  simp only [decide_eq_true_eq, commonNeighborsMatrix_diag] at ha
  exact not_adj_of_card_knownNeighbors_eq_degree hcons ha.1 v ha.2

/-- **Algorithm 3** (`NeighborMatchingAttack`, lines 530–555):
if `|Γ⋆(u) ∩ Γ⋆(v)| = M(u, v)`, marks every `w ∈ Γ⋆(u) \ Γ⋆(v)` as non-adjacent to `v` (and
symmetrically for `u` and `v` interchanged). -/
@[expose] def neighborMatchingAttack (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    PartialGraph V :=
  Gstar.refineWith
    (fun _ _ ↦ false)
    (fun w v ↦ decide (∃ u : V,
      (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v).card = M u v ∧
      w ∈ Gstar.knownNeighbors u \ Gstar.knownNeighbors v))

/-- Monotone refinement of `neighborMatchingAttack`. -/
theorem refines_neighborMatchingAttack (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    Gstar.Refines (neighborMatchingAttack Gstar M) :=
  Gstar.refines_refineWith _ _

/-- Soundness of Algorithm 3 (`neighborMatchingAttack`), by Proposition 2 Part 2. -/
theorem consistent_neighborMatchingAttack {G : SimpleGraph V} [DecidableRel G.Adj]
    {Gstar : PartialGraph V} (hcons : Gstar.Consistent G) :
    (neighborMatchingAttack Gstar (commonNeighborsMatrix G)).Consistent G := by
  refine Gstar.consistent_refineWith hcons (fun _ _ h ↦ by cases h) ?_
  intro w v ha
  simp only [decide_eq_true_eq] at ha
  obtain ⟨u, hcard, hw⟩ := ha
  exact not_adj_of_card_commonKnownNeighbors_eq hcons hcard w hw

/-- **Algorithm 4** (`DegreeCompletionAttack`, lines 572–589):
if `M(u, u) = |Γ⋆(u)| + |U_?(u)|`, marks every unknown edge `(u, v)` (`v ∈ U_?(u)`) as `present`. -/
@[expose] def degreeCompletionAttack (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    PartialGraph V :=
  Gstar.refineWith
    (fun u v ↦ decide (M u u = (Gstar.knownNeighbors u).card + (Gstar.unknownNeighbors u).card ∧
      v ∈ Gstar.unknownNeighbors u))
    (fun _ _ ↦ false)

/-- Monotone refinement of `degreeCompletionAttack`. -/
theorem refines_degreeCompletionAttack (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    Gstar.Refines (degreeCompletionAttack Gstar M) :=
  Gstar.refines_refineWith _ _

/-- Soundness of Algorithm 4 (`degreeCompletionAttack`), by Proposition 3 Part 1. -/
theorem consistent_degreeCompletionAttack {G : SimpleGraph V} [DecidableRel G.Adj]
    {Gstar : PartialGraph V} (hcons : Gstar.Consistent G) :
    (degreeCompletionAttack Gstar (commonNeighborsMatrix G)).Consistent G := by
  refine Gstar.consistent_refineWith hcons ?_ (fun _ _ h ↦ by cases h)
  intro u v hp
  simp only [decide_eq_true_eq, commonNeighborsMatrix_diag] at hp
  have hmiss : G.degree u - (Gstar.knownNeighbors u).card = (Gstar.unknownNeighbors u).card := by
    omega
  exact adj_of_missing_neighbors_eq_card_unknown hcons hmiss rfl v hp.2

/-- **Algorithm 5** (`NeighborCompletionAttack`, lines 596–624):
for any `(u, v)` with `M(u, v) = |Γ⋆(u)| + |U_?(u)|`, marks `(u, w)` and `(v, w)` as `present` for
every `w ∈ U_?(u)` (and symmetrically with `u` and `v` interchanged). -/
@[expose] def neighborCompletionAttack (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    PartialGraph V :=
  Gstar.refineWith
    (fun x w ↦ decide (∃ p : V × V,
      M p.1 p.2 = (Gstar.knownNeighbors p.1).card + (Gstar.unknownNeighbors p.1).card ∧
      w ∈ Gstar.unknownNeighbors p.1 ∧ (x = p.1 ∨ x = p.2)))
    (fun _ _ ↦ false)

/-- Monotone refinement of `neighborCompletionAttack`. -/
theorem refines_neighborCompletionAttack (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    Gstar.Refines (neighborCompletionAttack Gstar M) :=
  Gstar.refines_refineWith _ _

/-- Soundness of Algorithm 5 (`neighborCompletionAttack`), by Repair A of Proposition 3 Part 2. -/
theorem consistent_neighborCompletionAttack {G : SimpleGraph V} [DecidableRel G.Adj]
    {Gstar : PartialGraph V} (hcons : Gstar.Consistent G) :
    (neighborCompletionAttack Gstar (commonNeighborsMatrix G)).Consistent G := by
  refine Gstar.consistent_refineWith hcons ?_ (fun _ _ h ↦ by cases h)
  intro x w hp
  simp only [decide_eq_true_eq] at hp
  obtain ⟨⟨u, v⟩, heq, hw, rfl | rfl⟩ := hp
  · exact (adj_of_commonNeighbors_eq_card_known_add_unknown hcons heq w
      (Finset.mem_union_right _ hw)).1
  · exact (adj_of_commonNeighbors_eq_card_known_add_unknown hcons heq w
      (Finset.mem_union_right _ hw)).2

/-- **Algorithm 6** (`TriangleAttack`, lines 630–655):
for any known edge `(u, v)` (`G⋆(u, v) = 1`), if `|triangleCandidates M u v| = M(u, v)`, marks
`(u, w)` and `(v, w)` as `present` for every `w ∈ triangleCandidates M u v`. -/
@[expose] def triangleAttack (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    PartialGraph V :=
  Gstar.refineWith
    (fun x w ↦ decide (∃ p : V × V,
      Gstar.entry p.1 p.2 = .present ∧
      (triangleCandidates M p.1 p.2).card = M p.1 p.2 ∧
      w ∈ triangleCandidates M p.1 p.2 ∧ (x = p.1 ∨ x = p.2)))
    (fun _ _ ↦ false)

/-- Monotone refinement of `triangleAttack`. -/
theorem refines_triangleAttack (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    Gstar.Refines (triangleAttack Gstar M) :=
  Gstar.refines_refineWith _ _

/-- Soundness of Algorithm 6 (`triangleAttack`), by Proposition 4. -/
theorem consistent_triangleAttack {G : SimpleGraph V} [DecidableRel G.Adj]
    {Gstar : PartialGraph V} (hcons : Gstar.Consistent G) :
    (triangleAttack Gstar (commonNeighborsMatrix G)).Consistent G := by
  refine Gstar.consistent_refineWith hcons ?_ (fun _ _ h ↦ by cases h)
  intro x w hp
  simp only [decide_eq_true_eq] at hp
  obtain ⟨⟨u, v⟩, huv, hcard, hw, rfl | rfl⟩ := hp
  · exact (adj_of_card_triangleCandidates_eq hcons huv hcard w hw).1
  · exact (adj_of_card_triangleCandidates_eq hcons huv hcard w hw).2

/-- **Algorithm 7** (`BicliqueAttack`, lines 677–706, with repaired
`V \ (Γ⋆(u) ∪ Γ⋆(v))` complement branch):
for each vertex `u` with complete known neighborhood (`|Γ⋆(u)| = M(u, u)`):
- if `M(u, v) = M(u, u)`, marks `(v, w)` as `present` for all `w ∈ Γ⋆(u)`;
- otherwise, if `M(v, v) - |Γ⋆(v)| = M(u, v) - |Γ⋆(u) ∩ Γ⋆(v)|`, marks `(v, w)` as `absent` for
  all `w ∉ Γ⋆(u) ∪ Γ⋆(v)`. -/
@[expose] def bicliqueAttack (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    PartialGraph V :=
  Gstar.refineWith
    (fun v w ↦ decide (∃ u : V,
      (Gstar.knownNeighbors u).card = M u u ∧
      M u v = M u u ∧
      w ∈ Gstar.knownNeighbors u))
    (fun v w ↦ decide (∃ u : V,
      (Gstar.knownNeighbors u).card = M u u ∧
      M u v ≠ M u u ∧
      M v v - (Gstar.knownNeighbors v).card =
        M u v - (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v).card ∧
      w ∉ Gstar.knownNeighbors u ∧ w ∉ Gstar.knownNeighbors v))

/-- Monotone refinement of `bicliqueAttack`. -/
theorem refines_bicliqueAttack (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    Gstar.Refines (bicliqueAttack Gstar M) :=
  Gstar.refines_refineWith _ _

/-- Soundness of repaired Algorithm 7 (`bicliqueAttack`), by Proposition 5 and its complement
rule. -/
theorem consistent_bicliqueAttack {G : SimpleGraph V} [DecidableRel G.Adj]
    {Gstar : PartialGraph V} (hcons : Gstar.Consistent G) :
    (bicliqueAttack Gstar (commonNeighborsMatrix G)).Consistent G := by
  refine Gstar.consistent_refineWith hcons ?_ ?_
  · intro v w hp
    simp only [decide_eq_true_eq] at hp
    obtain ⟨u, hdeg, hcomm, hw⟩ := hp
    exact adj_of_biclique_branch hcons hdeg hcomm w hw
  · intro v w ha
    simp only [decide_eq_true_eq, commonNeighborsMatrix_diag] at ha
    obtain ⟨u, hdeg, _, hmiss, hwu, hwv⟩ := ha
    exact not_adj_of_missing_degree_eq_missing_commonNeighbors hcons
      (by simpa [commonNeighborsMatrix_diag] using hdeg) hmiss w hwu hwv

end AtomicAttacks

section ComposedAttack

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One full iteration of the `while`-loop body of **Algorithm 8** (`TopologicalAttack`, lines
724–730), composing all seven topological attacks in sequence. -/
@[expose] def topologicalStep (Gstar : PartialGraph V) (M : Matrix V V ℕ) : PartialGraph V :=
  let g1 := degreeCombinationAttack Gstar M
  let g2 := degreeMatchingAttack g1 M
  let g3 := neighborMatchingAttack g2 M
  let g4 := degreeCompletionAttack g3 M
  let g5 := neighborCompletionAttack g4 M
  let g6 := triangleAttack g5 M
  bicliqueAttack g6 M

/-- `topologicalStep` monotonically refines `Gstar`. -/
theorem refines_topologicalStep (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    Gstar.Refines (topologicalStep Gstar M) :=
  (refines_degreeCombinationAttack _ _).trans <|
  (refines_degreeMatchingAttack _ _).trans <|
  (refines_neighborMatchingAttack _ _).trans <|
  (refines_degreeCompletionAttack _ _).trans <|
  (refines_neighborCompletionAttack _ _).trans <|
  (refines_triangleAttack _ _).trans
  (refines_bicliqueAttack _ _)

/-- Soundness of `topologicalStep`: if `G⋆` is consistent with `G`, then applying all seven
topological attacks preserves consistency with `G`. -/
theorem consistent_topologicalStep {G : SimpleGraph V} [DecidableRel G.Adj]
    {Gstar : PartialGraph V} (hcons : Gstar.Consistent G) :
    (topologicalStep Gstar (commonNeighborsMatrix G)).Consistent G :=
  consistent_bicliqueAttack <|
  consistent_triangleAttack <|
  consistent_neighborCompletionAttack <|
  consistent_degreeCompletionAttack <|
  consistent_neighborMatchingAttack <|
  consistent_degreeMatchingAttack <|
  consistent_degreeCombinationAttack hcons

/-- Decidability of equality on `PartialGraph V` for finite `V`. -/
instance instDecidableEqPartialGraph : DecidableEq (PartialGraph V) := fun a b ↦
  decidable_of_iff (∀ u v : V, a.entry u v = b.entry u v)
    ⟨fun h ↦ by ext u v; exact h u v, fun h u v ↦ h ▸ rfl⟩

/-- Fixpoint loop of **Algorithm 8** (`TopologicalAttack`, lines 723–731): repeatedly applies
`topologicalStep` until no entry of `G⋆` changes. Termination is guaranteed by strict decrease of
`Gstar.unknownCount`. -/
@[expose] def topologicalLoop (Gstar : PartialGraph V) (M : Matrix V V ℕ) : PartialGraph V :=
  if topologicalStep Gstar M = Gstar then Gstar
  else topologicalLoop (topologicalStep Gstar M) M
termination_by Gstar.unknownCount
decreasing_by
  exact (refines_topologicalStep Gstar M).unknownCount_lt_of_ne (Ne.symm ‹_›)

/-- `topologicalLoop` refines its starting partial graph. -/
theorem refines_topologicalLoop (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    Gstar.Refines (topologicalLoop Gstar M) := by
  rw [topologicalLoop]
  split_ifs with h
  · exact PartialGraph.Refines.refl Gstar
  · exact (refines_topologicalStep Gstar M).trans
      (refines_topologicalLoop (topologicalStep Gstar M) M)
termination_by Gstar.unknownCount
decreasing_by
  exact (refines_topologicalStep Gstar M).unknownCount_lt_of_ne (Ne.symm h)

/-- Soundness of `topologicalLoop`: preserves consistency with `G`. -/
theorem consistent_topologicalLoop {G : SimpleGraph V} [DecidableRel G.Adj]
    {Gstar : PartialGraph V} (hcons : Gstar.Consistent G) :
    (topologicalLoop Gstar (commonNeighborsMatrix G)).Consistent G := by
  rw [topologicalLoop]
  split_ifs with h
  · exact hcons
  · exact consistent_topologicalLoop (consistent_topologicalStep hcons)
termination_by Gstar.unknownCount
decreasing_by
  exact (refines_topologicalStep Gstar (commonNeighborsMatrix G)).unknownCount_lt_of_ne (Ne.symm h)

/-- Fixpoint property of `topologicalLoop`: its output is invariant under `topologicalStep`. -/
theorem topologicalStep_topologicalLoop (Gstar : PartialGraph V) (M : Matrix V V ℕ) :
    topologicalStep (topologicalLoop Gstar M) M = topologicalLoop Gstar M := by
  rw [topologicalLoop]
  split_ifs with h
  · exact h
  · exact topologicalStep_topologicalLoop (topologicalStep Gstar M) M
termination_by Gstar.unknownCount
decreasing_by
  exact (refines_topologicalStep Gstar M).unknownCount_lt_of_ne (Ne.symm h)

/-- **Algorithm 8** (`TopologicalAttack`, lines 715–735):
initializes `G⋆` from prior knowledge `(E₀, E₁)` and runs the topological attack fixpoint loop. -/
@[expose] def topologicalAttack (E₀ E₁ : SimpleGraph V)
    [DecidableRel E₀.Adj] [DecidableRel E₁.Adj] (M : Matrix V V ℕ) : PartialGraph V :=
  topologicalLoop (PartialGraph.init E₀ E₁) M

/-- Soundness of Algorithm 8 (`TopologicalAttack`): given sound prior knowledge `E₁ ≤ G` and
`Disjoint E₀ G`, every `0` and `1` inferred by `topologicalAttack` is guaranteed exact in `G`. -/
theorem topologicalAttack_consistent {G E₀ E₁ : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel E₀.Adj] [DecidableRel E₁.Adj]
    (h₁ : E₁ ≤ G) (h₀ : Disjoint E₀ G) :
    (topologicalAttack E₀ E₁ (commonNeighborsMatrix G)).Consistent G :=
  consistent_topologicalLoop (PartialGraph.consistent_init h₁ h₀)

/-- Fixpoint invariance of Algorithm 8 (`TopologicalAttack`). -/
theorem topologicalAttack_fixpoint (E₀ E₁ : SimpleGraph V)
    [DecidableRel E₀.Adj] [DecidableRel E₁.Adj] (M : Matrix V V ℕ) :
    topologicalStep (topologicalAttack E₀ E₁ M) M = topologicalAttack E₀ E₁ M :=
  topologicalStep_topologicalLoop _ M

/-- Exact recovery theorem: whenever `topologicalAttack` leaves no unknown entries (`IsComplete`),
its known graph recovers the target graph `G` with zero error. -/
theorem topologicalAttack_knownGraph_eq_of_isComplete {G E₀ E₁ : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel E₀.Adj] [DecidableRel E₁.Adj]
    (h₁ : E₁ ≤ G) (h₀ : Disjoint E₀ G)
    (hcomp : (topologicalAttack E₀ E₁ (commonNeighborsMatrix G)).IsComplete) :
    (topologicalAttack E₀ E₁ (commonNeighborsMatrix G)).knownGraph = G :=
  (topologicalAttack_consistent h₁ h₀).knownGraph_eq_of_isComplete hcomp

/-- Helper for the `P₃` witness: on any partial graph consistent with `P₃`, vertex `1` has degree
`2` on `Fin 3`, so `degreeCompletionAttack` marks every neighbor `v` of `1` as `present`. -/
private theorem path3_degreeCompletion_present {g : PartialGraph (Fin 3)}
    (hg : g.Consistent path3Graph) {v : Fin 3} (hadj : path3Graph.Adj 1 v) :
    (degreeCompletionAttack g (commonNeighborsMatrix path3Graph)).entry 1 v = .present := by
  have hcard1 : (g.knownNeighbors 1).card + (g.unknownNeighbors 1).card = 2 := by
    have hdisj := g.disjoint_knownNeighbors_unknownNeighbors 1
    have hsub : g.knownNeighbors 1 ∪ g.unknownNeighbors 1 ⊆ Finset.univ.erase 1 := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
      intro h1; subst h1
      rcases Finset.mem_union.mp hx with hk | hu
      · rw [PartialGraph.mem_knownNeighbors, g.loopless] at hk; cases hk
      · rw [PartialGraph.mem_unknownNeighbors, g.loopless] at hu; cases hu
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ 1),
      Finset.card_univ, Fintype.card_fin] at hle
    have hge := Finset.card_le_card (hg.neighborFinset_subset_known_union_unknown 1)
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at hge
    have hdeg1 : path3Graph.degree 1 = 2 := by decide
    omega
  cases h1v : g.entry 1 v with
  | present => exact (refines_degreeCompletionAttack g _).present_of_present h1v
  | absent => exact absurd hadj (hg.not_adj_of_absent h1v)
  | unknown =>
    have heq1 : path3Graph.degree 1 =
        (g.knownNeighbors 1).card + (g.unknownNeighbors 1).card := by
      rw [hcard1]; decide
    have hne : (1 : Fin 3) ≠ v := hadj.ne
    exact PartialGraph.refineWith_entry_of_unknown_present h1v hne
      (Or.inl (by simp [commonNeighborsMatrix_diag, heq1, h1v]))

/-- Concrete non-degenerate end-to-end witness for Algorithm 8 (`TopologicalAttack`):
even for an **unknowledgeable adversary** (`E₀ = E₁ = ⊥`), `topologicalAttack` completely
eliminates all unknown entries on `P₃` (`path3Graph`) and reconstructs `P₃` exactly. -/
theorem topologicalAttack_reconstructs_path3_empty_prior :
    (topologicalAttack (⊥ : SimpleGraph (Fin 3)) ⊥
      (commonNeighborsMatrix path3Graph)).IsComplete ∧
    (topologicalAttack (⊥ : SimpleGraph (Fin 3)) ⊥
      (commonNeighborsMatrix path3Graph)).knownGraph = path3Graph := by
  have hcomp : (topologicalAttack (⊥ : SimpleGraph (Fin 3)) ⊥
      (commonNeighborsMatrix path3Graph)).IsComplete := by
    rw [PartialGraph.isComplete_iff]
    intro u v
    have hfix := topologicalAttack_fixpoint (⊥ : SimpleGraph (Fin 3)) ⊥
      (commonNeighborsMatrix path3Graph)
    have hcons := topologicalAttack_consistent (G := path3Graph) (E₀ := ⊥) (E₁ := ⊥)
      bot_le disjoint_bot_left
    set T := topologicalAttack (⊥ : SimpleGraph (Fin 3)) ⊥ (commonNeighborsMatrix path3Graph)
    have hT1_present : ∀ w : Fin 3, path3Graph.Adj 1 w → T.entry 1 w = .present := by
      intro w hadj
      set g3 := neighborMatchingAttack
        (degreeMatchingAttack (degreeCombinationAttack T (commonNeighborsMatrix path3Graph))
          (commonNeighborsMatrix path3Graph)) (commonNeighborsMatrix path3Graph)
      have hg3_cons : g3.Consistent path3Graph :=
        consistent_neighborMatchingAttack <|
        consistent_degreeMatchingAttack <|
        consistent_degreeCombinationAttack hcons
      have hg4_1w : (degreeCompletionAttack g3 (commonNeighborsMatrix path3Graph)).entry 1 w =
          .present := path3_degreeCompletion_present hg3_cons hadj
      have href_post : (degreeCompletionAttack g3 (commonNeighborsMatrix path3Graph)).Refines
          (topologicalStep T (commonNeighborsMatrix path3Graph)) :=
        (refines_neighborCompletionAttack _ _).trans <|
        (refines_triangleAttack _ _).trans (refines_bicliqueAttack _ _)
      have hstep1w : (topologicalStep T (commonNeighborsMatrix path3Graph)).entry 1 w = .present :=
        href_post.present_of_present hg4_1w
      rwa [hfix] at hstep1w
    have hT10 : T.entry 1 0 = .present := hT1_present 0 (by decide)
    have hT12 : T.entry 1 2 = .present := hT1_present 2 (by decide)
    have hT02 : T.entry 0 2 = .absent := by
      set g1 := degreeCombinationAttack T (commonNeighborsMatrix path3Graph)
      have hg1_cons : g1.Consistent path3Graph := consistent_degreeCombinationAttack hcons
      have hg1_01 : g1.entry 0 1 = .present :=
        (refines_degreeCombinationAttack T (commonNeighborsMatrix path3Graph)).present_of_present
          (by rw [T.symm]; exact hT10)
      have hg2_02 : (degreeMatchingAttack g1 (commonNeighborsMatrix path3Graph)).entry 0 2 =
          .absent := by
        cases h1_02 : g1.entry 0 2 with
        | absent => exact (refines_degreeMatchingAttack g1 _).absent_of_absent h1_02
        | present =>
          exact absurd (hg1_cons.adj_of_present h1_02) (by decide : ¬ path3Graph.Adj 0 2)
        | unknown =>
          have hkn0 : g1.knownNeighbors 0 = {1} := by
            ext x
            rw [PartialGraph.mem_knownNeighbors, Finset.mem_singleton]
            fin_cases x
            · simp [g1.loopless]
            · simp [hg1_01]
            · simp [h1_02]
          have hdeg0 : path3Graph.degree 0 = 1 := by decide
          exact PartialGraph.refineWith_entry_of_unknown_absent h1_02 (by decide) ⟨rfl, rfl⟩
            (Or.inl (by simp [commonNeighborsMatrix_diag, hkn0, hdeg0]))
      have href_post : (degreeMatchingAttack g1 (commonNeighborsMatrix path3Graph)).Refines
          (topologicalStep T (commonNeighborsMatrix path3Graph)) :=
        (refines_neighborMatchingAttack _ _).trans <|
        (refines_degreeCompletionAttack _ _).trans <|
        (refines_neighborCompletionAttack _ _).trans <|
        (refines_triangleAttack _ _).trans (refines_bicliqueAttack _ _)
      have hstep02 : (topologicalStep T (commonNeighborsMatrix path3Graph)).entry 0 2 = .absent :=
        href_post.absent_of_absent hg2_02
      rwa [hfix] at hstep02
    fin_cases u <;> fin_cases v
    · simp [T.loopless]
    · simp [T.symm 0 1, hT10]
    · simp [hT02]
    · simp [hT10]
    · simp [T.loopless]
    · simp [hT12]
    · simp [T.symm 2 0, hT02]
    · simp [T.symm 2 1, hT12]
    · simp [T.loopless]
  exact ⟨hcomp, topologicalAttack_knownGraph_eq_of_isComplete bot_le disjoint_bot_left hcomp⟩

end ComposedAttack

end Papers.arxiv_2412_02329
