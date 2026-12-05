/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Brennan, Susan Morey, "Regular
   Edges, Matchings and Hilbert Series", arXiv:2412.10335v1, https://arxiv.org/abs/2412.10335,
   DOI: https://doi.org/10.1007/s10801-025-01495-3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import PaperLib.RingTheory.GradedAlgebra.HilbertReduction
public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import PaperLib.RingTheory.StanleyReisner.FVector
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
import Mathlib.Data.Finsupp.Basic

/-!
# Core Definitions for Regular Edges, Matchings, and Hilbert Series

This module defines the core graph-theoretic and commutative-algebraic objects for the
formalization of Brennan and Morey, *Regular Edges, Matchings and Hilbert Series*
(`arXiv:2412.10335`, DOI `10.1007/s10801-025-01495-3`).

We build directly on the canonical carriers `SimpleGraph V`, `SimpleGraph.edgeIdeal`,
`SimpleGraph.EdgeRing`, `SimpleGraph.IsMinimalVertexCover`, `SimpleGraph.IsInducedMatching`,
`SimpleGraph.Subgraph.IsPerfectMatching`, `associatedPrimes`, `RingTheory.Sequence.IsRegular`,
`GradedAlgebra.hilbertSeries`, `TauCeti.GradedAlgebra.quotientPiece`, `LowerSet.faceCount`,
`LowerSet.hVector`, and `TauCeti.Ring.IsCohenMacaulay`.

## Main declarations

- `LoopGraph`: a graph on vertex type `V` potentially with loops, consisting of a simple graph
  `base : SimpleGraph V` and a set of looped vertices `loops : Set V`, together with
  `LoopGraph.ofSimpleGraph`, adjacency, neighborhoods, leaves (`LoopGraph.IsLeaf`), vertex covers,
  minimal vertex covers, edge ideals (`LoopGraph.edgeIdeal`), and edge rings (`LoopGraph.EdgeRing`).
- `HasPropertyP`, `LoopGraph.HasPropertyP`: Property $P$ for edges of simple graphs and graphs
  potentially with loops (Definitions `\label{Property P}` and `\label{Property P loops}`).
- `IsRegularEdge`, `LoopGraph.IsRegularEdge`: regular edges via associated primes of $R/I(G)$
  (Definition `\label{regular}`).
- `LoopGraph.contractEdge`, `LoopGraph.polarizeEdge`: single-edge contraction $G_e$ and partial
  polarization $G^e$ (Definitions `\label{Ge}` and `\label{polarizedGe}`), together with iterated
  versions `LoopGraph.contractEdges` and `LoopGraph.polarizeEdges`.
- `IsWellCovered`, `IsVeryWellCovered`, `indMatchNum`: well-covered graphs, very well-covered
  graphs, and the induced matching number $\mathrm{ind}(G)$.
- `edgeRingGrading`, `edgeRingHilbertSeries`, `LoopGraph.edgeRingGrading`,
  `LoopGraph.edgeRingHilbertSeries`, `LoopGraph.krullDimNat`, `LoopGraph.hSeries`,
  `LoopGraph.hVector`: standard grading, Hilbert series, and $h$-vector of edge rings.

## Source correspondence

- `BrennanMorey_Nov_2024.tex` (`arXiv:2412.10335`):
  - Section 2: vertex covers, matchings, well-covered / very well-covered
    graphs, and Definition `\label{Property P}` (`HasPropertyP`).
  - Section 3: Definition `\label{regular}` (`IsRegularEdge`).
  - Section 4: Definition `\label{Property P loops}` (`LoopGraph.HasPropertyP`) and leaf
    convention for graphs with loops (`LoopGraph.IsLeaf`).
  - Section 5: Definitions `\label{Ge}` (`LoopGraph.contractEdge`)
    and `\label{polarizedGe}` (`LoopGraph.polarizeEdge`).
  - Section 7: Hilbert series, $h$-vector, and induced matching number (`indMatchNum`).

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_10335

open SimpleGraph MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Graphs Potentially with Loops -/

/-- A graph on vertex type `V` potentially with loops: a simple graph `base` encoding the non-loop
edges together with a set `loops ⊆ V` of vertices carrying a loop `{v, v}`. -/
@[ext]
structure LoopGraph (V : Type*) where
  /-- The underlying simple graph of non-loop edges. -/
  base : SimpleGraph V
  /-- The set of vertices that carry a self-loop. -/
  loops : Set V

namespace LoopGraph

section Basic

variable {V : Type*}

/-- Embed a simple graph into `LoopGraph V` with no loops. -/
def ofSimpleGraph (G : SimpleGraph V) : LoopGraph V :=
  ⟨G, ∅⟩

/-- Definitional unfolding of `LoopGraph.ofSimpleGraph`. -/
theorem ofSimpleGraph_def (G : SimpleGraph V) : ofSimpleGraph G = ⟨G, ∅⟩ := by
  rfl

/-- The underlying simple graph of `ofSimpleGraph G` is `G`. -/
@[simp]
theorem base_ofSimpleGraph (G : SimpleGraph V) : (ofSimpleGraph G).base = G := by
  rfl

/-- `ofSimpleGraph G` has no loops. -/
@[simp]
theorem loops_ofSimpleGraph (G : SimpleGraph V) : (ofSimpleGraph G).loops = ∅ := by
  rfl

/-- `LoopGraph.ofSimpleGraph` is injective. -/
theorem ofSimpleGraph_injective : Function.Injective (ofSimpleGraph (V := V)) := by
  intro G H h
  exact congrArg LoopGraph.base h

/-- Adjacency in a graph potentially with loops: `{u, v}` is an edge of `G` iff either `u` and
`v` are adjacent in `G.base`, or `u = v` and `u ∈ G.loops`. -/
def Adj (G : LoopGraph V) (u v : V) : Prop :=
  G.base.Adj u v ∨ (u = v ∧ u ∈ G.loops)

/-- Definitional unfolding of `LoopGraph.Adj`. -/
theorem adj_def (G : LoopGraph V) (u v : V) :
    G.Adj u v = (G.base.Adj u v ∨ (u = v ∧ u ∈ G.loops)) := by
  rfl

/-- Equivalence characterization of `LoopGraph.Adj`. -/
theorem adj_iff (G : LoopGraph V) (u v : V) :
    G.Adj u v ↔ G.base.Adj u v ∨ (u = v ∧ u ∈ G.loops) := by
  rfl

/-- `LoopGraph.Adj` is symmetric. -/
theorem Adj.symm {G : LoopGraph V} {u v : V} (h : G.Adj u v) : G.Adj v u := by
  rcases h with h | ⟨rfl, hl⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨rfl, hl⟩

/-- Symmetry equivalence for `LoopGraph.Adj`. -/
theorem adj_comm (G : LoopGraph V) (u v : V) : G.Adj u v ↔ G.Adj v u :=
  ⟨Adj.symm, Adj.symm⟩

/-- A self-adjacency `G.Adj v v` holds iff `v ∈ G.loops`. -/
@[simp]
theorem adj_self_iff (G : LoopGraph V) (v : V) : G.Adj v v ↔ v ∈ G.loops := by
  simp [Adj]

/-- For distinct vertices `u ≠ v`, `G.Adj u v` coincides with `G.base.Adj u v`. -/
theorem adj_iff_base_adj_of_ne (G : LoopGraph V) {u v : V} (hne : u ≠ v) :
    G.Adj u v ↔ G.base.Adj u v := by
  simp [Adj, hne]

/-- Adjacency in `ofSimpleGraph G` coincides with adjacency in `G`. -/
@[simp]
theorem adj_ofSimpleGraph_iff (G : SimpleGraph V) (u v : V) :
    (ofSimpleGraph G).Adj u v ↔ G.Adj u v := by
  simp [Adj, ofSimpleGraph]

/-- Open neighborhood `N_G(v) = {u | {u, v} ∈ E(G)}` of a vertex `v` in a graph potentially with
loops (note: `v ∈ G.neighborSet v ↔ v ∈ G.loops`). -/
def neighborSet (G : LoopGraph V) (v : V) : Set V :=
  {u : V | G.Adj u v}

/-- Definitional unfolding of `LoopGraph.neighborSet`. -/
theorem neighborSet_def (G : LoopGraph V) (v : V) :
    G.neighborSet v = {u : V | G.Adj u v} := by
  rfl

/-- Membership in `LoopGraph.neighborSet`. -/
@[simp]
theorem mem_neighborSet (G : LoopGraph V) {u v : V} : u ∈ G.neighborSet v ↔ G.Adj u v := by
  rfl

/-- For a loop-free graph `ofSimpleGraph G`, `neighborSet` agrees with `SimpleGraph.neighborSet`. -/
@[simp]
theorem neighborSet_ofSimpleGraph (G : SimpleGraph V) (v : V) :
    (ofSimpleGraph G).neighborSet v = G.neighborSet v := by
  ext u
  simp only [mem_neighborSet, adj_ofSimpleGraph_iff, SimpleGraph.mem_neighborSet]
  exact G.adj_comm u v

/-- Closed neighborhood `N_G[v] = N_G(v) ∪ {v}` of a vertex `v`. -/
def closedNeighborSet (G : LoopGraph V) (v : V) : Set V :=
  insert v (G.neighborSet v)

/-- Definitional unfolding of `LoopGraph.closedNeighborSet`. -/
theorem closedNeighborSet_def (G : LoopGraph V) (v : V) :
    G.closedNeighborSet v = insert v (G.neighborSet v) := by
  rfl

/-- Membership in `LoopGraph.closedNeighborSet`. -/
@[simp]
theorem mem_closedNeighborSet (G : LoopGraph V) {u v : V} :
    u ∈ G.closedNeighborSet v ↔ u = v ∨ G.Adj u v := by
  rfl

/-- A vertex `v` always belongs to its own closed neighborhood. -/
theorem self_mem_closedNeighborSet (G : LoopGraph V) (v : V) : v ∈ G.closedNeighborSet v :=
  Or.inl rfl

/-- Following Section 4 of the paper, a vertex `v` of a graph potentially with loops is a *leaf*
if it has no loop and is incident to a unique non-loop edge (equivalently, `v ∉ G.loops` and
`∃! w, G.base.Adj v w`). -/
def IsLeaf (G : LoopGraph V) (v : V) : Prop :=
  v ∉ G.loops ∧ ∃! w : V, G.base.Adj v w

/-- Definitional unfolding of `LoopGraph.IsLeaf`. -/
theorem isLeaf_def (G : LoopGraph V) (v : V) :
    G.IsLeaf v = (v ∉ G.loops ∧ ∃! w : V, G.base.Adj v w) := by
  rfl

/-- Characterization of `LoopGraph.IsLeaf`. -/
theorem isLeaf_iff (G : LoopGraph V) (v : V) :
    G.IsLeaf v ↔ v ∉ G.loops ∧ ∃! w : V, G.base.Adj v w := by
  rfl

/-- A vertex cover of a graph potentially with loops covers every non-loop edge and contains every
looped vertex. -/
def IsVertexCover (G : LoopGraph V) (C : Set V) : Prop :=
  G.base.IsVertexCover C ∧ G.loops ⊆ C

/-- Definitional unfolding of `LoopGraph.IsVertexCover`. -/
theorem isVertexCover_def (G : LoopGraph V) (C : Set V) :
    G.IsVertexCover C = (G.base.IsVertexCover C ∧ G.loops ⊆ C) := by
  rfl

/-- Characterization of `LoopGraph.IsVertexCover`. -/
theorem isVertexCover_iff (G : LoopGraph V) (C : Set V) :
    G.IsVertexCover C ↔ G.base.IsVertexCover C ∧ G.loops ⊆ C := by
  rfl

/-- Equivalently, `C` is a vertex cover of `G` iff every adjacency `G.Adj u v` (including loops)
meets `C`. -/
theorem isVertexCover_iff_forall_adj (G : LoopGraph V) (C : Set V) :
    G.IsVertexCover C ↔ ∀ ⦃u v : V⦄, G.Adj u v → u ∈ C ∨ v ∈ C := by
  constructor
  · rintro ⟨hbase, hloops⟩ u v (huv | ⟨rfl, hl⟩)
    · exact hbase huv
    · exact Or.inl (hloops hl)
  · intro h
    refine ⟨fun u v huv ↦ h (Or.inl huv), fun v hv ↦ ?_⟩
    rcases h (Or.inr ⟨rfl, hv⟩) with hv' | hv' <;> exact hv'

/-- For `ofSimpleGraph G`, `LoopGraph.IsVertexCover` agrees with `SimpleGraph.IsVertexCover`. -/
@[simp]
theorem isVertexCover_ofSimpleGraph_iff (G : SimpleGraph V) (C : Set V) :
    (ofSimpleGraph G).IsVertexCover C ↔ G.IsVertexCover C := by
  simp [IsVertexCover, ofSimpleGraph]

/-- A minimal vertex cover of a graph potentially with loops. -/
def IsMinimalVertexCover (G : LoopGraph V) (C : Set V) : Prop :=
  Minimal G.IsVertexCover C

/-- Definitional unfolding of `LoopGraph.IsMinimalVertexCover`. -/
theorem isMinimalVertexCover_def (G : LoopGraph V) (C : Set V) :
    G.IsMinimalVertexCover C = Minimal G.IsVertexCover C := by
  rfl

/-- Characterization of `LoopGraph.IsMinimalVertexCover`. -/
theorem isMinimalVertexCover_iff (G : LoopGraph V) (C : Set V) :
    G.IsMinimalVertexCover C ↔
      G.IsVertexCover C ∧ ∀ ⦃D : Set V⦄, G.IsVertexCover D → D ⊆ C → C ⊆ D := by
  rfl

/-- For `ofSimpleGraph G`, `LoopGraph.IsMinimalVertexCover` agrees with
`SimpleGraph.IsMinimalVertexCover`. -/
@[simp]
theorem isMinimalVertexCover_ofSimpleGraph_iff (G : SimpleGraph V) (C : Set V) :
    (ofSimpleGraph G).IsMinimalVertexCover C ↔ G.IsMinimalVertexCover C := by
  simp only [IsMinimalVertexCover, SimpleGraph.isMinimalVertexCover_iff, Minimal,
    isVertexCover_ofSimpleGraph_iff]

/-- Monotonicity of `LoopGraph.IsVertexCover`. -/
theorem IsVertexCover.subset {G : LoopGraph V} {C D : Set V}
    (hCD : C ⊆ D) (hC : G.IsVertexCover C) : G.IsVertexCover D :=
  ⟨hC.1.subset hCD, hC.2.trans hCD⟩

/-- `Set.univ` is always a vertex cover. -/
@[simp]
theorem isVertexCover_univ (G : LoopGraph V) : G.IsVertexCover Set.univ :=
  ⟨SimpleGraph.isVertexCover_univ, Set.subset_univ _⟩

/-- Every vertex cover of a finite graph with loops contains a minimal vertex cover. -/
theorem exists_subset_isMinimalVertexCover [Finite V] {G : LoopGraph V} {W : Set V}
    (hW : G.IsVertexCover W) : ∃ C : Set V, C ⊆ W ∧ G.IsMinimalVertexCover C := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset (Finset V) :=
    Finset.univ.filter fun s ↦ (s : Set V) ⊆ W ∧ G.IsVertexCover (s : Set V)
  have hne : S.Nonempty := by
    refine ⟨W.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simp
    · simpa using hW
  obtain ⟨m, hmS, hmin⟩ := S.exists_min_image Finset.card hne
  obtain ⟨_, hmW, hmCov⟩ := Finset.mem_filter.mp hmS
  refine ⟨(m : Set V), hmW, hmCov, fun D hDCov hDm ↦ ?_⟩
  have hDS : D.toFinset ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simpa using hDm.trans hmW
    · simpa using hDCov
  have hcard : m.card ≤ D.toFinset.card := hmin D.toFinset hDS
  have hsub : D.toFinset ⊆ m := fun x hx ↦ hDm (Set.mem_toFinset.mp hx)
  have heq : D.toFinset = m := Finset.eq_of_subset_of_card_le hsub hcard
  intro x hx
  have hx' : x ∈ D.toFinset := heq ▸ hx
  exact Set.mem_toFinset.mp hx'

/-! ### 2. Edge Ideals and Edge Rings of Graphs with Loops -/

/-- The edge ideal `I(G)` of a graph `G` potentially with loops in `MvPolynomial V R`, generated
by `{X u * X v | G.base.Adj u v}` and `{X v ^ 2 | v ∈ G.loops}`. -/
noncomputable def edgeIdeal (R : Type*) [CommSemiring R] (G : LoopGraph V) :
    Ideal (MvPolynomial V R) :=
  G.base.edgeIdeal R ⊔ Ideal.span ((fun v : V ↦ (X v : MvPolynomial V R) ^ 2) '' G.loops)

/-- Definitional unfolding of `LoopGraph.edgeIdeal`. -/
theorem edgeIdeal_def (R : Type*) [CommSemiring R] (G : LoopGraph V) :
    G.edgeIdeal R =
      G.base.edgeIdeal R ⊔ Ideal.span ((fun v : V ↦ (X v : MvPolynomial V R) ^ 2) '' G.loops) := by
  rfl

/-- For a loop-free graph `ofSimpleGraph G`, `LoopGraph.edgeIdeal` equals `SimpleGraph.edgeIdeal`.
-/
@[simp]
theorem edgeIdeal_ofSimpleGraph (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    (ofSimpleGraph G).edgeIdeal R = G.edgeIdeal R := by
  simp [edgeIdeal, ofSimpleGraph]

/-- `X u * X v ∈ G.edgeIdeal R` whenever `G.Adj u v`. -/
theorem mul_X_mem_edgeIdeal_of_adj (R : Type*) [CommSemiring R] {G : LoopGraph V} {u v : V}
    (huv : G.Adj u v) : (X u : MvPolynomial V R) * X v ∈ G.edgeIdeal R := by
  rcases huv with h | ⟨rfl, hl⟩
  · exact Ideal.mem_sup_left (G.base.mul_X_mem_edgeIdeal_of_adj R h)
  · rw [← sq]
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨u, hl, rfl⟩)

/-- `X v ^ 2 ∈ G.edgeIdeal R` whenever `v ∈ G.loops`. -/
theorem X_sq_mem_edgeIdeal_of_loop (R : Type*) [CommSemiring R] {G : LoopGraph V} {v : V}
    (hv : v ∈ G.loops) : (X v : MvPolynomial V R) ^ 2 ∈ G.edgeIdeal R :=
  Ideal.mem_sup_right (Ideal.subset_span ⟨v, hv, rfl⟩)

/-- Alternative generator characterization `I(G) = ⟨{X u * X v | G.Adj u v}⟩`. -/
theorem edgeIdeal_eq_span_adj (R : Type*) [CommSemiring R] (G : LoopGraph V) :
    G.edgeIdeal R = Ideal.span {p : MvPolynomial V R | ∃ u v : V, G.Adj u v ∧ p = X u * X v} := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
      rintro p ⟨u, v, huv, rfl⟩
      exact Ideal.subset_span ⟨u, v, Or.inl huv, rfl⟩
    · rw [Ideal.span_le]
      rintro p ⟨v, hv, rfl⟩
      exact Ideal.subset_span ⟨v, v, Or.inr ⟨rfl, hv⟩, sq _⟩
  · rw [Ideal.span_le]
    rintro p ⟨u, v, huv, rfl⟩
    exact mul_X_mem_edgeIdeal_of_adj R huv

private lemma loopIdeal_eq_span_monomial (R : Type*) [CommSemiring R] (G : LoopGraph V) :
    Ideal.span ((fun v : V ↦ (X v : MvPolynomial V R) ^ 2) '' G.loops) =
      Ideal.span ((fun β : V →₀ ℕ ↦ monomial β (1 : R)) ''
        ((fun v : V ↦ Finsupp.single v 2) '' G.loops)) := by
  congr 1
  ext p
  simp only [Set.mem_image, exists_exists_and_eq_and]
  constructor <;> rintro ⟨v, hv, rfl⟩ <;> refine ⟨v, hv, ?_⟩
  · rw [sq, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
  · rw [sq, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]

/-- The edge ideal of a graph with loops is a monomial ideal. -/
theorem isMonomialIdeal_edgeIdeal (R : Type*) [CommSemiring R] (G : LoopGraph V) :
    MvPolynomial.IsMonomialIdeal (G.edgeIdeal R) := by
  rw [edgeIdeal_def]
  refine (MvPolynomial.IsSquarefreeMonomialIdeal.isMonomialIdeal ?_).sup ?_
  · rw [G.base.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet R]
    exact MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal R _
  · rw [loopIdeal_eq_span_monomial]
    exact MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- The edge ideal of a graph with loops is homogeneous for the standard grading. -/
theorem isHomogeneous_edgeIdeal (R : Type*) [CommSemiring R] (G : LoopGraph V) :
    (G.edgeIdeal R).IsHomogeneous (homogeneousSubmodule V R) :=
  (isMonomialIdeal_edgeIdeal R G).isHomogeneous

/-- Monomial membership criterion for `G.edgeIdeal R`: a monic monomial `monomial α 1` lies in
`G.edgeIdeal R` iff either some `v ∈ G.loops` has `2 ≤ α v` or some edge `G.base.Adj u v` has
`1 ≤ α u` and `1 ≤ α v`. -/
theorem monomial_one_mem_edgeIdeal_iff (R : Type*) [CommSemiring R] [Nontrivial R]
    {G : LoopGraph V} {α : V →₀ ℕ} :
    monomial α (1 : R) ∈ G.edgeIdeal R ↔
      (∃ u v : V, G.base.Adj u v ∧ 1 ≤ α u ∧ 1 ≤ α v) ∨
      (∃ v ∈ G.loops, 2 ≤ α v) := by
  classical
  have hbase : MvPolynomial.IsMonomialIdeal (G.base.edgeIdeal R) := by
    rw [G.base.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet R]
    exact MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal R _
  have hloop : MvPolynomial.IsMonomialIdeal
      (Ideal.span ((fun v : V ↦ (X v : MvPolynomial V R) ^ 2) '' G.loops)) := by
    rw [loopIdeal_eq_span_monomial]
    exact MvPolynomial.isMonomialIdeal_span_monomial_image _
  rw [edgeIdeal_def, hbase.monomial_mem_sup_iff hloop]
  constructor
  · rintro (h1 | h2)
    · left
      rw [SimpleGraph.mem_edgeIdeal_iff] at h1
      have hα_supp : α ∈ (monomial α (1 : R)).support := by
        rw [mem_support_iff, coeff_monomial, ite_eq_left rfl]; exact one_ne_zero
      have hnot := h1 α hα_supp
      simp only [SimpleGraph.IsIndepSet, Set.Pairwise, not_forall, Classical.not_not,
        exists_prop] at hnot
      obtain ⟨u, hu, v, hv, _, huv⟩ := hnot
      exact ⟨u, v, huv, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu),
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)⟩
    · right
      rw [loopIdeal_eq_span_monomial, MvPolynomial.mem_ideal_span_monomial_image] at h2
      have hα_supp : α ∈ (monomial α (1 : R)).support := by
        rw [mem_support_iff, coeff_monomial, ite_eq_left rfl]; exact one_ne_zero
      obtain ⟨β, ⟨v, hv, rfl⟩, hβα⟩ := h2 α hα_supp
      refine ⟨v, hv, ?_⟩
      have := hβα v
      simpa using this
  · rintro (⟨u, v, huv, hu, hv⟩ | ⟨v, hv, hαv⟩)
    · left
      rw [SimpleGraph.mem_edgeIdeal_iff]
      intro m hm
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
      subst hm
      intro hind
      exact hind (Finsupp.mem_support_iff.mpr (by omega))
        (Finsupp.mem_support_iff.mpr (by omega)) huv.ne huv
    · right
      rw [loopIdeal_eq_span_monomial, MvPolynomial.mem_ideal_span_monomial_image]
      intro m hm
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
      subst hm
      refine ⟨Finsupp.single v 2, ⟨v, hv, rfl⟩, fun w ↦ ?_⟩
      by_cases hw : w = v
      · subst hw; simpa using hαv
      · rw [Finsupp.single_eq_of_ne hw]; exact Nat.zero_le _

/-- Polynomial membership criterion for `G.edgeIdeal R`. -/
theorem mem_edgeIdeal_iff (R : Type*) [CommSemiring R] [Nontrivial R]
    {G : LoopGraph V} {f : MvPolynomial V R} :
    f ∈ G.edgeIdeal R ↔
      ∀ α ∈ f.support,
        (∃ u v : V, G.base.Adj u v ∧ 1 ≤ α u ∧ 1 ≤ α v) ∨
        (∃ v ∈ G.loops, 2 ≤ α v) := by
  rw [(isMonomialIdeal_edgeIdeal R G).mem_iff]
  simp only [monomial_one_mem_edgeIdeal_iff]

/-- Every edge ideal of a graph with loops over a nontrivial semiring is proper (`≠ ⊤`). -/
theorem edgeIdeal_ne_top (R : Type*) [CommSemiring R] [Nontrivial R] (G : LoopGraph V) :
    G.edgeIdeal R ≠ ⊤ := by
  intro htop
  have h1 : monomial (0 : V →₀ ℕ) (1 : R) ∈ G.edgeIdeal R := by
    rw [htop]; exact Submodule.mem_top
  rw [monomial_one_mem_edgeIdeal_iff] at h1
  rcases h1 with ⟨_, _, _, hu, _⟩ | ⟨_, _, hv⟩
  · simp at hu
  · simp at hv

/-- The edge ring `R[V] / I(G)` of a graph potentially with loops. -/
abbrev EdgeRing (R : Type*) [CommRing R] (G : LoopGraph V) : Type _ :=
  MvPolynomial V R ⧸ G.edgeIdeal R

/-- The quotient `R`-algebra map `MvPolynomial V R →ₐ[R] G.EdgeRing R`. -/
noncomputable def edgeRingMk (R : Type*) [CommRing R] (G : LoopGraph V) :
    MvPolynomial V R →ₐ[R] G.EdgeRing R :=
  Ideal.Quotient.mkₐ R (G.edgeIdeal R)

/-- Definitional unfolding of `LoopGraph.edgeRingMk`. -/
theorem edgeRingMk_def (R : Type*) [CommRing R] (G : LoopGraph V) :
    G.edgeRingMk R = Ideal.Quotient.mkₐ R (G.edgeIdeal R) := by
  rfl

/-- The image of `X v` in `G.EdgeRing R`. -/
noncomputable def edgeRingVar (R : Type*) [CommRing R] (G : LoopGraph V) (v : V) :
    G.EdgeRing R :=
  G.edgeRingMk R (X v)

/-- Definitional unfolding of `LoopGraph.edgeRingVar`. -/
theorem edgeRingVar_def (R : Type*) [CommRing R] (G : LoopGraph V) (v : V) :
    G.edgeRingVar R v = G.edgeRingMk R (X v) := by
  rfl

/-- Over a nontrivial ring, `G.EdgeRing R` is nontrivial. -/
instance instNontrivialEdgeRing (R : Type*) [CommRing R] [Nontrivial R] (G : LoopGraph V) :
    Nontrivial (G.EdgeRing R) :=
  Ideal.Quotient.nontrivial_iff.mpr (G.edgeIdeal_ne_top R)

/-- Canonical `R`-algebra isomorphism between `(ofSimpleGraph G).EdgeRing R` and `G.EdgeRing R`. -/
noncomputable def edgeRingEquivSimple (R : Type*) [CommRing R] (G : SimpleGraph V) :
    (ofSimpleGraph G).EdgeRing R ≃ₐ[R] G.EdgeRing R :=
  Ideal.quotientEquivAlgOfEq R (edgeIdeal_ofSimpleGraph R G)

/-- Standard `ℕ`-grading on `G.EdgeRing R`. -/
noncomputable def edgeRingGrading (R : Type*) [CommRing R] (G : LoopGraph V) :
    ℕ → Submodule R (G.EdgeRing R) :=
  TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule V R) (G.edgeIdeal R)

/-- Definitional unfolding of `LoopGraph.edgeRingGrading`. -/
theorem edgeRingGrading_def (R : Type*) [CommRing R] (G : LoopGraph V) :
    G.edgeRingGrading R =
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule V R) (G.edgeIdeal R) := by
  rfl

/-- `G.EdgeRing R` is a `GradedAlgebra` with respect to `G.edgeRingGrading R`. -/
@[instance_reducible]
noncomputable def instGradedAlgebraEdgeRing (R : Type*) [CommRing R] (G : LoopGraph V) :
    GradedAlgebra (G.edgeRingGrading R) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (homogeneousSubmodule V R) (G.edgeIdeal R)
    (G.isHomogeneous_edgeIdeal R)

/-- The Hilbert series `∑_s dim_k (R/I(G))_s t^s ∈ ℤ⟦t⟧` of `G.EdgeRing k`. -/
noncomputable def edgeRingHilbertSeries (k : Type*) [Field k] (G : LoopGraph V) :
    PowerSeries ℤ :=
  GradedAlgebra.hilbertSeries k (G.edgeRingGrading k)

/-- Definitional unfolding of `LoopGraph.edgeRingHilbertSeries`. -/
theorem edgeRingHilbertSeries_def (k : Type*) [Field k] (G : LoopGraph V) :
    G.edgeRingHilbertSeries k = GradedAlgebra.hilbertSeries k (G.edgeRingGrading k) := by
  rfl

/-- The `n`-th coefficient of `G.edgeRingHilbertSeries k` is `finrank k (G.edgeRingGrading k n)`. -/
@[simp]
theorem coeff_edgeRingHilbertSeries (k : Type*) [Field k] (G : LoopGraph V) (n : ℕ) :
    PowerSeries.coeff n (G.edgeRingHilbertSeries k) =
      (Module.finrank k (G.edgeRingGrading k n) : ℤ) :=
  GradedAlgebra.coeff_hilbertSeries k (G.edgeRingGrading k) n

/-- The Krull dimension of `G.EdgeRing k` (for finite `V`): the independence number of `G.base`
induced on the non-looped vertices `V \ G.loops`. -/
noncomputable def krullDimNat (G : LoopGraph V) : ℕ :=
  (G.base.induce G.loopsᶜ).indepNum

/-- Definitional unfolding of `LoopGraph.krullDimNat`. -/
theorem krullDimNat_def (G : LoopGraph V) :
    G.krullDimNat = (G.base.induce G.loopsᶜ).indepNum := by
  rfl

/-- For a loop-free graph `ofSimpleGraph G`, `krullDimNat` equals `G.indepNum`. -/
@[simp]
theorem krullDimNat_ofSimpleGraph (G : SimpleGraph V) :
    (ofSimpleGraph G).krullDimNat = G.indepNum := by
  rw [krullDimNat_def, loops_ofSimpleGraph, base_ofSimpleGraph, Set.compl_empty]
  let e : G.induce (Set.univ : Set V) ≃g G :=
    { toEquiv := Equiv.Set.univ V
      map_rel_iff' := Iff.rfl }
  exact SimpleGraph.indepNum_eq_of_iso e

/-- The `h`-series `HS_{R/I(G)}(t) * (1 - t)^d ∈ ℤ⟦t⟧`, where `d = G.krullDimNat`. -/
noncomputable def hSeries (k : Type*) [Field k] (G : LoopGraph V) : PowerSeries ℤ :=
  G.edgeRingHilbertSeries k * (1 - PowerSeries.X) ^ G.krullDimNat

/-- Definitional unfolding of `LoopGraph.hSeries`. -/
theorem hSeries_def (k : Type*) [Field k] (G : LoopGraph V) :
    G.hSeries k = G.edgeRingHilbertSeries k * (1 - PowerSeries.X) ^ G.krullDimNat := by
  rfl

/-- The `j`-th entry `h_j` of the `h`-vector of `G.EdgeRing k`. -/
noncomputable def hVector (k : Type*) [Field k] (G : LoopGraph V) (j : ℕ) : ℤ :=
  PowerSeries.coeff j (G.hSeries k)

/-- Definitional unfolding of `LoopGraph.hVector`. -/
theorem hVector_def (k : Type*) [Field k] (G : LoopGraph V) (j : ℕ) :
    G.hVector k j = PowerSeries.coeff j (G.hSeries k) := by
  rfl

/-! ### 3. Property P and Regular Edges (Graphs Potentially with Loops) -/

/-- Definition `\label{Property P loops}`: an edge `e = {x, y}` of a graph `G` potentially with
loops has *Property P* if `G.Adj x y`, neither `x` nor `y` has a loop, and for all `a, b ∈ V`
with `G.Adj a x` and `G.Adj y b`, we have `a ≠ b` and `G.Adj a b`. -/
def HasPropertyP (G : LoopGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ x ∉ G.loops ∧ y ∉ G.loops ∧
    ∀ ⦃a b : V⦄, G.Adj a x → G.Adj y b → a ≠ b ∧ G.Adj a b

/-- Definitional unfolding of `LoopGraph.HasPropertyP`. -/
theorem hasPropertyP_def (G : LoopGraph V) (x y : V) :
    G.HasPropertyP x y =
      (G.Adj x y ∧ x ∉ G.loops ∧ y ∉ G.loops ∧
        ∀ ⦃a b : V⦄, G.Adj a x → G.Adj y b → a ≠ b ∧ G.Adj a b) := by
  rfl

/-- Characterization of `LoopGraph.HasPropertyP`. -/
theorem hasPropertyP_iff (G : LoopGraph V) (x y : V) :
    G.HasPropertyP x y ↔
      G.Adj x y ∧ x ∉ G.loops ∧ y ∉ G.loops ∧
        ∀ ⦃a b : V⦄, G.Adj a x → G.Adj y b → a ≠ b ∧ G.Adj a b := by
  rfl

/-- `LoopGraph.HasPropertyP` implies `x ≠ y`. -/
theorem HasPropertyP.ne {G : LoopGraph V} {x y : V} (h : G.HasPropertyP x y) : x ≠ y := by
  rintro rfl
  exact h.2.1 ((G.adj_self_iff x).mp h.1)

/-- `LoopGraph.HasPropertyP` implies `G.base.Adj x y`. -/
theorem HasPropertyP.base_adj {G : LoopGraph V} {x y : V} (h : G.HasPropertyP x y) :
    G.base.Adj x y :=
  (G.adj_iff_base_adj_of_ne h.ne).mp h.1

/-- `LoopGraph.HasPropertyP` is symmetric in `x` and `y`. -/
theorem HasPropertyP.symm {G : LoopGraph V} {x y : V} (h : G.HasPropertyP x y) :
    G.HasPropertyP y x := by
  refine ⟨h.1.symm, h.2.2.1, h.2.1, fun a b hay hxb ↦ ?_⟩
  have ⟨hne, hab⟩ := h.2.2.2 hxb.symm hay.symm
  exact ⟨hne.symm, hab.symm⟩

/-- Symmetry equivalence for `LoopGraph.HasPropertyP`. -/
theorem hasPropertyP_comm (G : LoopGraph V) (x y : V) :
    G.HasPropertyP x y ↔ G.HasPropertyP y x :=
  ⟨HasPropertyP.symm, HasPropertyP.symm⟩

/-- Definition `\label{regular}` (for graphs potentially with loops): an edge `{x, y}` of `G` is
a *regular edge* over a ring `R` if `G.Adj x y` and for every associated prime
`Q ∈ associatedPrimes (MvPolynomial V R) (G.EdgeRing R)`, we have `X x * X y ∉ Q ^ 2`. -/
def IsRegularEdge (R : Type*) [CommRing R] (G : LoopGraph V) (x y : V) : Prop :=
  G.Adj x y ∧
    ∀ Q ∈ associatedPrimes (MvPolynomial V R) (G.EdgeRing R),
      (X x : MvPolynomial V R) * X y ∉ Q ^ 2

/-- Definitional unfolding of `LoopGraph.IsRegularEdge`. -/
theorem isRegularEdge_def (R : Type*) [CommRing R] (G : LoopGraph V) (x y : V) :
    G.IsRegularEdge R x y =
      (G.Adj x y ∧
        ∀ Q ∈ associatedPrimes (MvPolynomial V R) (G.EdgeRing R),
          (X x : MvPolynomial V R) * X y ∉ Q ^ 2) := by
  rfl

/-- Characterization of `LoopGraph.IsRegularEdge`. -/
theorem isRegularEdge_iff (R : Type*) [CommRing R] (G : LoopGraph V) (x y : V) :
    G.IsRegularEdge R x y ↔
      G.Adj x y ∧
        ∀ Q ∈ associatedPrimes (MvPolynomial V R) (G.EdgeRing R),
          (X x : MvPolynomial V R) * X y ∉ Q ^ 2 := by
  rfl

/-- Symmetry of `LoopGraph.IsRegularEdge`. -/
theorem isRegularEdge_comm (R : Type*) [CommRing R] (G : LoopGraph V) (x y : V) :
    G.IsRegularEdge R x y ↔ G.IsRegularEdge R y x := by
  simp only [isRegularEdge_iff, adj_comm, mul_comm (X x)]

/-! ### 4. Edge Contraction `G_e` and Partial Polarization `G^e` -/

/-- Definition `\label{Ge}`: for an edge `e = {x, y}` of `G` with `x ≠ y`, `G.contractEdge x y`
(denoted $G_e$ in the paper) has vertex set `{v : V // v ≠ y}`, edges `{a, b}` inherited from
`G` for `a, b ≠ y`, and edges `{a, x}` whenever `{a, y}` is an edge of `G` (including a loop at
`x` whenever `G.Adj x y`). -/
def contractEdge (G : LoopGraph V) (x y : V) : LoopGraph {v : V // v ≠ y} where
  base :=
    { Adj := fun a b ↦
        a.1 ≠ b.1 ∧
          (G.base.Adj a.1 b.1 ∨
            (a.1 = x ∧ G.base.Adj b.1 y) ∨
            (b.1 = x ∧ G.base.Adj a.1 y))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
        rcases h with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  loops := {a : {v : V // v ≠ y} | a.1 ∈ G.loops ∨ (a.1 = x ∧ (G.Adj x y ∨ y ∈ G.loops))}

/-- Adjacency of distinct vertices in `G.contractEdge x y`. -/
@[simp]
theorem contractEdge_base_adj_iff (G : LoopGraph V) (x y : V) (a b : {v : V // v ≠ y}) :
    (G.contractEdge x y).base.Adj a b ↔
      a.1 ≠ b.1 ∧
        (G.base.Adj a.1 b.1 ∨
          (a.1 = x ∧ G.base.Adj b.1 y) ∨
          (b.1 = x ∧ G.base.Adj a.1 y)) := by
  rfl

/-- Loop membership in `G.contractEdge x y`. -/
@[simp]
theorem mem_contractEdge_loops_iff (G : LoopGraph V) (x y : V) (a : {v : V // v ≠ y}) :
    a ∈ (G.contractEdge x y).loops ↔
      a.1 ∈ G.loops ∨ (a.1 = x ∧ (G.Adj x y ∨ y ∈ G.loops)) := by
  rfl

/-- Full adjacency characterization of `G.contractEdge x y` matching Definition `\label{Ge}`:
`{a, b} ∈ E(G_e)` iff `{a, b} ∈ E(G)`, or (`b = x` and `{a, y} ∈ E(G)`), or (`a = x` and
`{b, y} ∈ E(G)`), or (`a = x`, `b = x`, and `y ∈ G.loops`). -/
theorem contractEdge_adj_iff (G : LoopGraph V) (x y : V) (a b : {v : V // v ≠ y}) :
    (G.contractEdge x y).Adj a b ↔
      G.Adj a.1 b.1 ∨ (b.1 = x ∧ G.Adj a.1 y) ∨ (a.1 = x ∧ G.Adj b.1 y) ∨
        (a.1 = x ∧ b.1 = x ∧ y ∈ G.loops) := by
  by_cases hab : a.1 = b.1
  · have ha_eq : a = b := Subtype.ext hab
    subst ha_eq
    simp only [adj_self_iff, mem_contractEdge_loops_iff]
    constructor
    · rintro (hl | ⟨rfl, hxy' | hyl⟩)
      · exact Or.inl hl
      · exact Or.inr (Or.inl ⟨rfl, hxy'⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hyl⟩))
    · rintro (hl | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _, hyl⟩)
      · exact Or.inl hl
      · exact Or.inr ⟨rfl, Or.inl h⟩
      · exact Or.inr ⟨rfl, Or.inl h⟩
      · exact Or.inr ⟨rfl, Or.inr hyl⟩
  · have hne : a ≠ b := fun h ↦ hab (congrArg Subtype.val h)
    rw [adj_iff_base_adj_of_ne _ hne, contractEdge_base_adj_iff]
    simp only [adj_iff_base_adj_of_ne G hab, adj_iff_base_adj_of_ne G a.2,
      adj_iff_base_adj_of_ne G b.2]
    constructor
    · rintro ⟨_, h | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hx1, hx2, _⟩)
      · exact ⟨hab, Or.inl h⟩
      · exact ⟨hab, Or.inr (Or.inr ⟨rfl, h⟩)⟩
      · exact ⟨hab, Or.inr (Or.inl ⟨rfl, h⟩)⟩
      · exact absurd (hx1.trans hx2.symm) hab

/-- When `G.Adj x y` and `x ≠ y`, `x` carries a loop in `G.contractEdge x y`. -/
theorem mem_contractEdge_loops_self (G : LoopGraph V) {x y : V} (hxy : x ≠ y) (hadj : G.Adj x y) :
    (⟨x, hxy⟩ : {v : V // v ≠ y}) ∈ (G.contractEdge x y).loops :=
  Or.inr ⟨rfl, Or.inl hadj⟩

/-- Definition `\label{polarizedGe}`: for an edge `e = {x, y}` of `G` with `x ≠ y`,
`G.polarizeEdge x y` (denoted $G^e$ in the paper) has the same vertex set `V`, retains all edges
not incident to `y`, redirects every edge `{a, y}` (`a ≠ x, y`) to `{a, x}`, retains the edge
`{x, y}` (making `y` a leaf adjacent only to `x`), and keeps loops on vertices `v ≠ y`. -/
def polarizeEdge (G : LoopGraph V) (x y : V) : LoopGraph V where
  base :=
    { Adj := fun a b ↦
        a ≠ b ∧
          ((a ≠ y ∧ b ≠ y ∧
              (G.base.Adj a b ∨ (a = x ∧ G.base.Adj b y) ∨ (b = x ∧ G.base.Adj a y))) ∨
            (a = x ∧ b = y) ∨ (a = y ∧ b = x))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
        rcases h with ⟨ha, hb, h1 | h2 | h3⟩ | h4 | h5
        · exact Or.inl ⟨hb, ha, Or.inl h1.symm⟩
        · exact Or.inl ⟨hb, ha, Or.inr (Or.inr h2)⟩
        · exact Or.inl ⟨hb, ha, Or.inr (Or.inl h3)⟩
        · exact Or.inr (Or.inr ⟨h4.2, h4.1⟩)
        · exact Or.inr (Or.inl ⟨h5.2, h5.1⟩)⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  loops := G.loops \ {y}

/-- Adjacency of distinct vertices in `G.polarizeEdge x y`. -/
@[simp]
theorem polarizeEdge_base_adj_iff (G : LoopGraph V) (x y a b : V) :
    (G.polarizeEdge x y).base.Adj a b ↔
      a ≠ b ∧
        ((a ≠ y ∧ b ≠ y ∧
            (G.base.Adj a b ∨ (a = x ∧ G.base.Adj b y) ∨ (b = x ∧ G.base.Adj a y))) ∨
          (a = x ∧ b = y) ∨ (a = y ∧ b = x)) := by
  rfl

/-- Loop membership in `G.polarizeEdge x y`. -/
@[simp]
theorem mem_polarizeEdge_loops_iff (G : LoopGraph V) (x y v : V) :
    v ∈ (G.polarizeEdge x y).loops ↔ v ∈ G.loops ∧ v ≠ y := by
  rfl

/-- In `G.polarizeEdge x y` (with `x ≠ y`), `y` is a leaf whose unique neighbor is `x`. -/
theorem isLeaf_polarizeEdge_right (G : LoopGraph V) {x y : V} (hxy : x ≠ y) :
    (G.polarizeEdge x y).IsLeaf y := by
  refine ⟨fun h ↦ h.2 rfl, x, ⟨hxy.symm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, fun w hw ↦ ?_⟩
  rcases hw.2 with ⟨hy, _, _⟩ | ⟨hyx, _⟩ | ⟨_, rfl⟩
  · exact absurd rfl hy
  · exact absurd hyx.symm hxy
  · rfl

/-- Contracting `e = {x, y}` in `G^e` yields `G_e` (when `y ∉ G.loops` and `G.Adj x y`). -/
theorem contractEdge_polarizeEdge (G : LoopGraph V) {x y : V} (hxy : x ≠ y)
    (hadj : G.Adj x y) (hyloop : y ∉ G.loops) :
    (G.polarizeEdge x y).contractEdge x y = G.contractEdge x y := by
  ext a b
  · simp only [contractEdge_base_adj_iff, polarizeEdge_base_adj_iff]
    constructor
    · rintro ⟨hab, h1 | ⟨hax, h2⟩ | ⟨hbx, h3⟩⟩
      · rcases h1.2 with ⟨_, _, h⟩ | ⟨_, hby⟩ | ⟨hay, _⟩
        · exact ⟨hab, h⟩
        · exact absurd hby b.2
        · exact absurd hay a.2
      · rcases h2.2 with ⟨_, hy, _⟩ | ⟨hbx, _⟩ | ⟨hby, _⟩
        · exact absurd rfl hy
        · exact absurd (hax.trans hbx.symm) hab
        · exact absurd hby b.2
      · rcases h3.2 with ⟨_, hy, _⟩ | ⟨hax, _⟩ | ⟨hay, _⟩
        · exact absurd rfl hy
        · exact absurd (hax.trans hbx.symm) hab
        · exact absurd hay a.2
    · rintro ⟨hab, h⟩
      exact ⟨hab, Or.inl ⟨hab, Or.inl ⟨a.2, b.2, h⟩⟩⟩
  · have hp : (G.polarizeEdge x y).Adj x y :=
      Or.inl ⟨hxy, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    simp only [mem_contractEdge_loops_iff, mem_polarizeEdge_loops_iff, hp, hadj, hyloop,
      or_false, true_or, and_true, a.2, ne_eq, not_false_eq_true]

/-! ### 5. Iterated Contraction and Polarization along a List of Disjoint Edges -/

/-- The vertex-collapsing projection sending `y_i ↦ x_i` along a list of edges `(x_i, y_i)`,
leaving all other vertices fixed. -/
def collapseMap [DecidableEq V] : List (V × V) → V → V
  | [], v => v
  | (x, y) :: rest, v => collapseMap rest (if v = y then x else v)

/-- Definitional unfolding of `collapseMap` on the empty list. -/
@[simp]
theorem collapseMap_nil [DecidableEq V] (v : V) : collapseMap [] v = v := by
  rfl

/-- Definitional unfolding of `collapseMap` on `cons`. -/
@[simp]
theorem collapseMap_cons [DecidableEq V] (x y : V) (rest : List (V × V)) (v : V) :
    collapseMap ((x, y) :: rest) v = collapseMap rest (if v = y then x else v) := by
  rfl

/-- Set of right endpoints `y_i` removed by contracting a list of edges `es`. -/
def removedVerts (es : List (V × V)) : Set V :=
  {v : V | ∃ e ∈ es, v = e.2}

/-- Membership in `removedVerts`. -/
@[simp]
theorem mem_removedVerts_iff (es : List (V × V)) (v : V) :
    v ∈ removedVerts es ↔ ∃ e ∈ es, v = e.2 := by
  rfl

/-- Iterated partial polarization `G^{e_1, ..., e_t}` on the same vertex type `V`. -/
def polarizeEdges (G : LoopGraph V) : List (V × V) → LoopGraph V
  | [] => G
  | (x, y) :: rest => (G.polarizeEdge x y).polarizeEdges rest

/-- Definitional unfolding of `polarizeEdges` on `[]`. -/
@[simp]
theorem polarizeEdges_nil (G : LoopGraph V) : G.polarizeEdges [] = G := by
  rfl

/-- Definitional unfolding of `polarizeEdges` on `cons`. -/
@[simp]
theorem polarizeEdges_cons (G : LoopGraph V) (x y : V) (rest : List (V × V)) :
    G.polarizeEdges ((x, y) :: rest) = (G.polarizeEdge x y).polarizeEdges rest := by
  rfl

/-- Iterated edge contraction `G_{e_1, ..., e_t}` on `{v : V // v ∉ removedVerts es}`: obtained by
quotienting the edges of `G` via `collapseMap es` (identifying each `y_i` with `x_i`) and adding
loops at the image of every contracted edge. -/
def contractEdges [DecidableEq V] (G : LoopGraph V) (es : List (V × V)) :
    LoopGraph {v : V // v ∉ removedVerts es} where
  base :=
    { Adj := fun a b ↦
        a.1 ≠ b.1 ∧
          ∃ u v : V, G.Adj u v ∧
            ((collapseMap es u = a.1 ∧ collapseMap es v = b.1) ∨
             (collapseMap es u = b.1 ∧ collapseMap es v = a.1))
      symm := ⟨fun _ _ ⟨hne, u, v, huv, h⟩ ↦ ⟨hne.symm, u, v, huv, h.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  loops :=
    {a : {v : V // v ∉ removedVerts es} |
      ∃ u v : V, G.Adj u v ∧ collapseMap es u = a.1 ∧ collapseMap es v = a.1}

/-- Non-loop adjacency characterization of `LoopGraph.contractEdges`. -/
@[simp]
theorem contractEdges_base_adj_iff [DecidableEq V] (G : LoopGraph V) (es : List (V × V))
    (a b : {v : V // v ∉ removedVerts es}) :
    (G.contractEdges es).base.Adj a b ↔
      a.1 ≠ b.1 ∧
        ∃ u v : V, G.Adj u v ∧
          ((collapseMap es u = a.1 ∧ collapseMap es v = b.1) ∨
           (collapseMap es u = b.1 ∧ collapseMap es v = a.1)) := by
  rfl

/-- Loop characterization of `LoopGraph.contractEdges`. -/
@[simp]
theorem mem_contractEdges_loops_iff [DecidableEq V] (G : LoopGraph V) (es : List (V × V))
    (a : {v : V // v ∉ removedVerts es}) :
    a ∈ (G.contractEdges es).loops ↔
      ∃ u v : V, G.Adj u v ∧ collapseMap es u = a.1 ∧ collapseMap es v = a.1 := by
  rfl

/-- Full adjacency characterization of `LoopGraph.contractEdges`. -/
theorem contractEdges_adj_iff [DecidableEq V] (G : LoopGraph V) (es : List (V × V))
    (a b : {v : V // v ∉ removedVerts es}) :
    (G.contractEdges es).Adj a b ↔
      ∃ u v : V, G.Adj u v ∧ collapseMap es u = a.1 ∧ collapseMap es v = b.1 := by
  by_cases hab : a.1 = b.1
  · have ha_eq : a = b := Subtype.ext hab
    subst ha_eq
    simp
  · have hne : a ≠ b := fun h ↦ hab (congrArg Subtype.val h)
    rw [adj_iff_base_adj_of_ne _ hne, contractEdges_base_adj_iff]
    constructor
    · rintro ⟨_, u, v, huv, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact ⟨u, v, huv, hu, hv⟩
      · exact ⟨v, u, huv.symm, hv, hu⟩
    · rintro ⟨u, v, huv, hu, hv⟩
      exact ⟨hab, u, v, huv, Or.inl ⟨hu, hv⟩⟩

end Basic

end LoopGraph

/-! ### 6. Simple-Graph Specializations and Background Graph Properties -/

section SimpleGraphDefs

variable {V : Type*}

/-- Definition `\label{Property P}` for simple graphs: an edge `{x, y} ∈ E(G)` has *Property P* if
for any `a, b ∈ V` with `{a, x}, {y, b} ∈ E(G)` we have `a ≠ b` and `{a, b} ∈ E(G)`. -/
def HasPropertyP (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ∀ ⦃a b : V⦄, G.Adj a x → G.Adj y b → a ≠ b ∧ G.Adj a b

/-- Definitional unfolding of `HasPropertyP`. -/
theorem hasPropertyP_def (G : SimpleGraph V) (x y : V) :
    HasPropertyP G x y =
      (G.Adj x y ∧ ∀ ⦃a b : V⦄, G.Adj a x → G.Adj y b → a ≠ b ∧ G.Adj a b) := by
  rfl

/-- Characterization of `HasPropertyP`. -/
theorem hasPropertyP_iff (G : SimpleGraph V) (x y : V) :
    HasPropertyP G x y ↔
      G.Adj x y ∧ ∀ ⦃a b : V⦄, G.Adj a x → G.Adj y b → a ≠ b ∧ G.Adj a b := by
  rfl

/-- `HasPropertyP` for simple graphs agrees with `LoopGraph.HasPropertyP` on `ofSimpleGraph G`. -/
@[simp]
theorem loopGraph_hasPropertyP_ofSimpleGraph_iff (G : SimpleGraph V) (x y : V) :
    (LoopGraph.ofSimpleGraph G).HasPropertyP x y ↔ HasPropertyP G x y := by
  simp [LoopGraph.HasPropertyP, HasPropertyP]

/-- Symmetry of `HasPropertyP`. -/
theorem HasPropertyP.symm {G : SimpleGraph V} {x y : V} (h : HasPropertyP G x y) :
    HasPropertyP G y x :=
  (loopGraph_hasPropertyP_ofSimpleGraph_iff G y x).mp
    ((loopGraph_hasPropertyP_ofSimpleGraph_iff G x y).mpr h).symm

/-- `SimpleGraph.IsLeaf` agrees with `LoopGraph.IsLeaf` on `ofSimpleGraph G`. -/
@[simp]
theorem loopGraph_isLeaf_ofSimpleGraph_iff (G : SimpleGraph V) (v : V) :
    (LoopGraph.ofSimpleGraph G).IsLeaf v ↔ G.IsLeaf v := by
  simp [LoopGraph.IsLeaf, SimpleGraph.isLeaf_iff]

/-- Definition `\label{regular}` for simple graphs: `{x, y}` is a regular edge of `G` over `R`
if `G.Adj x y` and `X x * X y ∉ Q ^ 2` for every associated prime `Q` of `G.EdgeRing R`. -/
def IsRegularEdge (R : Type*) [CommRing R] (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧
    ∀ Q ∈ associatedPrimes (MvPolynomial V R) (G.EdgeRing R),
      (X x : MvPolynomial V R) * X y ∉ Q ^ 2

/-- Definitional unfolding of `IsRegularEdge`. -/
theorem isRegularEdge_def (R : Type*) [CommRing R] (G : SimpleGraph V) (x y : V) :
    IsRegularEdge R G x y =
      (G.Adj x y ∧
        ∀ Q ∈ associatedPrimes (MvPolynomial V R) (G.EdgeRing R),
          (X x : MvPolynomial V R) * X y ∉ Q ^ 2) := by
  rfl

/-- Characterization of `IsRegularEdge`. -/
theorem isRegularEdge_iff (R : Type*) [CommRing R] (G : SimpleGraph V) (x y : V) :
    IsRegularEdge R G x y ↔
      G.Adj x y ∧
        ∀ Q ∈ associatedPrimes (MvPolynomial V R) (G.EdgeRing R),
          (X x : MvPolynomial V R) * X y ∉ Q ^ 2 := by
  rfl

/-- `associatedPrimes` of `(ofSimpleGraph G).EdgeRing R` equals that of `G.EdgeRing R`. -/
theorem associatedPrimes_ofSimpleGraph (R : Type*) [CommRing R] (G : SimpleGraph V) :
    associatedPrimes (MvPolynomial V R) ((LoopGraph.ofSimpleGraph G).EdgeRing R) =
      associatedPrimes (MvPolynomial V R) (G.EdgeRing R) := by
  let e : (LoopGraph.ofSimpleGraph G).EdgeRing R ≃ₗ[MvPolynomial V R] G.EdgeRing R :=
    { toEquiv := (LoopGraph.edgeRingEquivSimple R G).toEquiv
      map_add' := fun x y ↦ map_add (LoopGraph.edgeRingEquivSimple R G) x y
      map_smul' := fun r x ↦ by
        induction x using Submodule.Quotient.induction_on with
        | _ p =>
          change Ideal.quotientEquivAlgOfEq R (LoopGraph.edgeIdeal_ofSimpleGraph R G)
            (Ideal.Quotient.mk _ (r * p)) =
            r • Ideal.quotientEquivAlgOfEq R (LoopGraph.edgeIdeal_ofSimpleGraph R G)
              (Ideal.Quotient.mk _ p)
          change Ideal.Quotient.mk _ (r * p) = r • Ideal.Quotient.mk _ p
          rfl }
  exact LinearEquiv.AssociatedPrimes.eq e

/-- `IsRegularEdge` for simple graphs agrees with `LoopGraph.IsRegularEdge` on `ofSimpleGraph G`.
-/
@[simp]
theorem loopGraph_isRegularEdge_ofSimpleGraph_iff (R : Type*) [CommRing R]
    (G : SimpleGraph V) (x y : V) :
    (LoopGraph.ofSimpleGraph G).IsRegularEdge R x y ↔ IsRegularEdge R G x y := by
  simp only [LoopGraph.isRegularEdge_iff, isRegularEdge_iff, LoopGraph.adj_ofSimpleGraph_iff,
    associatedPrimes_ofSimpleGraph]

/-- A simple graph `G` is *well-covered* if all minimal vertex covers have the same cardinality. -/
def IsWellCovered (G : SimpleGraph V) : Prop :=
  ∀ ⦃C₁ C₂ : Set V⦄, G.IsMinimalVertexCover C₁ → G.IsMinimalVertexCover C₂ →
    C₁.encard = C₂.encard

/-- Definitional unfolding of `IsWellCovered`. -/
theorem isWellCovered_def (G : SimpleGraph V) :
    IsWellCovered G =
      (∀ ⦃C₁ C₂ : Set V⦄, G.IsMinimalVertexCover C₁ → G.IsMinimalVertexCover C₂ →
        C₁.encard = C₂.encard) := by
  rfl

/-- A finite simple graph `G` is *very well-covered* if it has no isolated vertices and every
minimal vertex cover has cardinality `|V| / 2` (equivalently `2 * C.encard = Set.univ.encard`). -/
def IsVeryWellCovered (G : SimpleGraph V) : Prop :=
  G.HasNoIsolatedVertices ∧
    ∀ ⦃C : Set V⦄, G.IsMinimalVertexCover C → 2 * C.encard = (Set.univ : Set V).encard

/-- Definitional unfolding of `IsVeryWellCovered`. -/
theorem isVeryWellCovered_def (G : SimpleGraph V) :
    IsVeryWellCovered G =
      (G.HasNoIsolatedVertices ∧
        ∀ ⦃C : Set V⦄, G.IsMinimalVertexCover C → 2 * C.encard = (Set.univ : Set V).encard) := by
  rfl

/-- A perfect matching subgraph `M : G.Subgraph` satisfies *Property P* if every edge of `M`
satisfies `HasPropertyP G`. -/
def MatchingHasPropertyP (G : SimpleGraph V) (M : G.Subgraph) : Prop :=
  M.IsPerfectMatching ∧ ∀ ⦃x y : V⦄, M.Adj x y → HasPropertyP G x y

/-- Definitional unfolding of `MatchingHasPropertyP`. -/
theorem matchingHasPropertyP_def (G : SimpleGraph V) (M : G.Subgraph) :
    MatchingHasPropertyP G M =
      (M.IsPerfectMatching ∧ ∀ ⦃x y : V⦄, M.Adj x y → HasPropertyP G x y) := by
  rfl

/-- The induced matching number `ind(G)` of a simple graph `G`: the supremum of cardinalities of
finite induced matchings of `G`. -/
noncomputable def indMatchNum (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : Finset (Sym2 V), M.card = k ∧ G.IsInducedMatching (M : Set (Sym2 V))}

/-- Definitional unfolding of `indMatchNum`. -/
theorem indMatchNum_def (G : SimpleGraph V) :
    indMatchNum G =
      sSup {k : ℕ |
        ∃ M : Finset (Sym2 V), M.card = k ∧ G.IsInducedMatching (M : Set (Sym2 V))} := by
  rfl

/-- For a finite graph `G`, the set of sizes of induced matchings is bounded above. -/
theorem bddAbove_indMatchNum_set [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ |
      ∃ M : Finset (Sym2 V), M.card = k ∧ G.IsInducedMatching (M : Set (Sym2 V))} := by
  have : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card (Sym2 V), ?_⟩
  rintro k ⟨M, rfl, _⟩
  exact Finset.card_le_univ M

/-- For a finite graph `G`, any finite induced matching `M` has `M.card ≤ indMatchNum G`. -/
theorem card_le_indMatchNum [Finite V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsInducedMatching (M : Set (Sym2 V))) : M.card ≤ indMatchNum G :=
  le_csSup (bddAbove_indMatchNum_set G) ⟨M, rfl, hM⟩

/-- Standard `ℕ`-grading on `G.EdgeRing R` for a simple graph `G`. -/
noncomputable def edgeRingGrading (R : Type*) [CommRing R] (G : SimpleGraph V) :
    ℕ → Submodule R (G.EdgeRing R) :=
  TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule V R) (G.edgeIdeal R)

/-- Definitional unfolding of `edgeRingGrading`. -/
theorem edgeRingGrading_def (R : Type*) [CommRing R] (G : SimpleGraph V) :
    edgeRingGrading R G =
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule V R) (G.edgeIdeal R) := by
  rfl

/-- The Hilbert series of `G.EdgeRing k` for a simple graph `G`. -/
noncomputable def edgeRingHilbertSeries (k : Type*) [Field k] (G : SimpleGraph V) :
    PowerSeries ℤ :=
  GradedAlgebra.hilbertSeries k (edgeRingGrading k G)

/-- Definitional unfolding of `edgeRingHilbertSeries`. -/
theorem edgeRingHilbertSeries_def (k : Type*) [Field k] (G : SimpleGraph V) :
    edgeRingHilbertSeries k G = GradedAlgebra.hilbertSeries k (edgeRingGrading k G) := by
  rfl

/-- The Hilbert series of `ofSimpleGraph G` equals `edgeRingHilbertSeries k G`. -/
@[simp]
theorem loopGraph_edgeRingHilbertSeries_ofSimpleGraph (k : Type*) [Field k] (G : SimpleGraph V) :
    (LoopGraph.ofSimpleGraph G).edgeRingHilbertSeries k = edgeRingHilbertSeries k G := by
  ext n
  rw [LoopGraph.coeff_edgeRingHilbertSeries, edgeRingHilbertSeries_def,
    GradedAlgebra.coeff_hilbertSeries]
  congr 1
  let e := (LoopGraph.edgeRingEquivSimple k G).toLinearEquiv
  have hmap :
      ((LoopGraph.ofSimpleGraph G).edgeRingGrading k n).map e.toLinearMap =
        edgeRingGrading k G n := by
    rw [LoopGraph.edgeRingGrading_def, edgeRingGrading_def,
      TauCeti.GradedAlgebra.quotientPiece_def, TauCeti.GradedAlgebra.quotientPiece_def,
      ← Submodule.map_comp]
    rfl
  rw [← hmap, e.finrank_map_eq]

/-- The `h`-vector entry `h_j` of a simple graph edge ring `G.EdgeRing k`. -/
noncomputable def edgeRingHVector (k : Type*) [Field k] (G : SimpleGraph V) (j : ℕ) : ℤ :=
  (LoopGraph.ofSimpleGraph G).hVector k j

/-- Definitional unfolding of `edgeRingHVector`. -/
theorem edgeRingHVector_def (k : Type*) [Field k] (G : SimpleGraph V) (j : ℕ) :
    edgeRingHVector k G j = (LoopGraph.ofSimpleGraph G).hVector k j := by
  rfl

end SimpleGraphDefs

end Papers.arxiv_2412_10335
