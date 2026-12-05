module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Reza Hosseini Dolatabadi,
   Mohsen Jamaali, Sandi Klavžar, Nazanin Movarraei, "On the Δ-edge stability number of
   graphs", arXiv:2403.05254 (v1), https://arxiv.org/abs/2403.05254, DOI:
   https://doi.org/10.1016/j.ejc.2025.104167. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.EdgeColoring.AvdTotalColoring
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import PaperLib.Combinatorics.SimpleGraph.Matching.TutteBerge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Core Definitions and Edge-Stability API

This module formalizes the foundational graph-theoretic concepts and preliminary identities from
Section 1 of Akbari, Hosseini Dolatabadi, Jamaali, Klavžar, and Movarraei (`arXiv:2403.05254v1`),
on canonical Mathlib `SimpleGraph V` carriers under standard Lean axioms:

- **Core vertices (`Papers.«arxiv-2403.05254».core`)**: the finite set of maximum-degree vertices
  of a finite simple graph, together with regularity, strict degree-drop off the core, and
  isomorphism equivariance (`core_def`, `mem_core`, `core_nonempty`, `core_eq_univ_iff_isRegular`,
  `core_eq_univ_of_isRegularOfDegree`, `degree_lt_maxDegree_of_notMem_core`, `core_map_iso`).
- **Closed neighborhood (`SimpleGraph.setClosedNeighborSet`)**: degree and maximum-degree
  preservation on induced subgraphs `G.induce (G.setClosedNeighborSet S)` for nonempty subsets
  `S ⊆ core G` (`degree_induce_setClosedNeighborSet_of_mem`,
  `maxDegree_induce_setClosedNeighborSet_of_subset_core`).
- **Edge-induced subgraph (`Papers.«arxiv-2403.05254».edgeInducedGraph`)**: the subgraph induced
  on the vertex support of `S ∩ G.edgeSet` (`edgeInducedGraph_def`, `edgeInducedGraph_adj`,
  `mem_support_fromEdgeSet_inter_iff`).
- **Mitigating sets and Δ-edge stability number (`Papers.«arxiv-2403.05254».IsMitigatingSet`,
  `Papers.«arxiv-2403.05254».edgeStability`)**: edge subsets whose deletion strictly decreases the
  maximum degree, core-incidence characterization, attainment, monotonicity, isomorphism
  invariance, equivalence with attaining maximum degree `Δ(G) - 1`, and Borg–Fenech's exact
  core-matching identity `edgeStability_eq_card_core_sub_maxMatchingSize`
  (`isMitigatingSet_def`, `isMitigatingSet_iff`, `isMitigatingSet_iff_maxDegree`,
  `isMitigatingSet_iff_exists_incidence`, `isMitigatingSet_edgeSet`, `IsMitigatingSet.mono_set`,
  `IsMitigatingSet.congr`, `edgeStability_def`, `exists_isMitigatingSet_card_eq_edgeStability`,
  `edgeStability_le_card_of_isMitigatingSet`, `edgeStability_pos`, `edgeStability_le_card_core`,
  `edgeStability_eq_sInf_maxDegree_eq_sub_one`, `edgeStability_congr`, `edgeStability_bot`,
  `edgeStability_add_half_maxMatchedOn_core`, `edgeStability_add_maxMatchingSize_core`,
  `edgeStability_eq_card_core_sub_maxMatchingSize`).
- **Class 1 graphs (`SimpleGraph.IsClassOne`)**: proper `Δ(G)`-edge-coloring equivalence
  (`isClassOne_iff_exists_isProperEdgeColoring`) on Vizing Class 1 graphs from
  `PaperLib.Combinatorics.EdgeColoring.AvdTotalColoring`.
- **Concrete nontrivial witnesses**: `edgeStability_top_fin_two`, `edgeStability_top_fin_three`,
  `edgeStability_top_fin_four`, `isClassOne_top_fin_two`, `not_isClassOne_top_fin_three`,
  `isClassOne_top_fin_four`.

## Source correspondence

- Section 1 (`main.tex`, lines 88–115): definitions of
  `core`, `edgeInducedGraph`, `IsMitigatingSet`, `edgeStability`, plus bridges to canonical
  `SimpleGraph.setClosedNeighborSet` and `SimpleGraph.IsClassOne`.
- `\label{thm:exact es-Delta}` (`main.tex`, lines 111–114):
  `edgeStability_add_half_maxMatchedOn_core`, `edgeStability_add_maxMatchingSize_core`, and
  `edgeStability_eq_card_core_sub_maxMatchingSize`.
-/

public section

namespace Papers.arxiv_2403_05254

open Finset SimpleGraph

/-! ### 1. Core Vertices -/

section Core

variable {V W : Type*}

/-- The *core* `core G` of a finite simple graph `G` is the finite set of vertices attaining the
maximum degree `G.maxDegree`. -/
def core [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ G.degree v = G.maxDegree

/-- Definitional unfolding of `core`. -/
lemma core_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    core G = Finset.univ.filter fun v ↦ G.degree v = G.maxDegree := by
  rfl

/-- A vertex belongs to `core G` if and only if its degree equals `G.maxDegree`. -/
@[simp, grind =]
theorem mem_core [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ core G ↔ G.degree v = G.maxDegree := by
  simp [core]

/-- Every finite simple graph on a nonempty vertex type has a nonempty core. -/
theorem core_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (core G).Nonempty := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact ⟨v, mem_core.mpr hv.symm⟩

/-- Every regular finite simple graph has `core G = Finset.univ`. -/
theorem core_eq_univ_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (h : G.IsRegularOfDegree d) : core G = Finset.univ := by
  cases isEmpty_or_nonempty V with
  | inl => ext v; exact IsEmpty.elim ‹_› v
  | inr =>
    ext v
    simp [h.degree_eq v, h.maxDegree_eq]

/-- The core of a finite simple graph equals `Finset.univ` if and only if `G` is regular of degree
`G.maxDegree`. -/
theorem core_eq_univ_iff_isRegular [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    core G = Finset.univ ↔ G.IsRegularOfDegree G.maxDegree := by
  simp [Finset.eq_univ_iff_forall, IsRegularOfDegree]

/-- Every vertex outside `core G` has degree strictly less than `G.maxDegree`. -/
theorem degree_lt_maxDegree_of_notMem_core [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hv : v ∉ core G) : G.degree v < G.maxDegree :=
  lt_of_le_of_ne (G.degree_le_maxDegree v) (mem_core.not.mp hv)

/-- Graph isomorphisms map core vertices to core vertices. -/
theorem core_map_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    (core G).map f.toEquiv.toEmbedding = core H := by
  ext w
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_core, ← f.maxDegree_eq]
  refine ⟨fun ⟨v, hv, hvw⟩ ↦ ?_, fun hw ↦ ⟨f.symm w, ?_, f.apply_symm_apply w⟩⟩
  · have hvw' : f v = w := hvw
    exact hvw' ▸ (f.degree_eq v).trans hv
  · have hdeg := f.degree_eq (f.symm w)
    rw [f.apply_symm_apply] at hdeg
    exact hdeg.symm.trans hw

end Core

/-! ### 2. Closed Neighborhood Degree Preservation -/

section ClosedNeighborhood

variable {V : Type*}

/-- Every vertex `v ∈ S` retains its full `G`-degree inside the subgraph induced on
`G.setClosedNeighborSet S`. -/
theorem degree_induce_setClosedNeighborSet_of_mem {G : SimpleGraph V} {S : Set V} {v : V}
    (hv : v ∈ S) [Fintype (G.neighborSet v)]
    [Fintype ((G.induce (G.setClosedNeighborSet S)).neighborSet
      ⟨v, (G.mem_setClosedNeighborSet S v).mpr (Or.inl hv)⟩)] :
    (G.induce (G.setClosedNeighborSet S)).degree
      ⟨v, (G.mem_setClosedNeighborSet S v).mpr (Or.inl hv)⟩ = G.degree v := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  have himg : Subtype.val '' ((G.induce (G.setClosedNeighborSet S)).neighborSet
      ⟨v, (G.mem_setClosedNeighborSet S v).mpr (Or.inl hv)⟩) = G.neighborSet v := by
    ext w
    simp only [Set.mem_image, Subtype.exists, mem_neighborSet, induce_adj]
    exact ⟨fun ⟨u, _, hadj, huw⟩ ↦ huw ▸ hadj,
      fun hadj ↦ ⟨w, (G.mem_setClosedNeighborSet S w).mpr (Or.inr ⟨v, hv, hadj⟩), hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- If `S` is a nonempty subset of `core G`, then the subgraph induced on
`G.setClosedNeighborSet S` has maximum degree equal to `G.maxDegree`. -/
theorem maxDegree_induce_setClosedNeighborSet_of_subset_core [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} (hS : S ⊆ (core G : Set V)) (hne : S.Nonempty)
    [Fintype (G.setClosedNeighborSet S)] :
    (G.induce (G.setClosedNeighborSet S)).maxDegree = G.maxDegree := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ _ fun u ↦ ?_
    have hsub : Subtype.val '' ((G.induce (G.setClosedNeighborSet S)).neighborSet u) ⊆
        G.neighborSet u.1 := by
      rintro w ⟨x, hx, rfl⟩
      exact hx
    have hle : (G.induce (G.setClosedNeighborSet S)).degree u ≤ G.degree u.1 := by
      rw [← ncard_neighborSet, ← ncard_neighborSet,
        ← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact Set.ncard_le_ncard hsub
    exact hle.trans (G.degree_le_maxDegree u.1)
  · obtain ⟨v, hv⟩ := hne
    have hv_core : v ∈ core G := hS hv
    rw [← mem_core.mp hv_core, ← degree_induce_setClosedNeighborSet_of_mem hv]
    exact (G.induce (G.setClosedNeighborSet S)).degree_le_maxDegree _

end ClosedNeighborhood

/-! ### 3. Edge-Induced Subgraph -/

section EdgeInducedGraph

variable {V : Type*}

/-- The *edge-induced subgraph* `edgeInducedGraph G S` determined by an edge subset `S` is the
simple graph on the support of `S ∩ G.edgeSet` whose edges are precisely the edges of `G` in `S`.
-/
def edgeInducedGraph (G : SimpleGraph V) (S : Set (Sym2 V)) :
    SimpleGraph ((SimpleGraph.fromEdgeSet (S ∩ G.edgeSet)).support) :=
  (SimpleGraph.fromEdgeSet (S ∩ G.edgeSet)).induce
    (SimpleGraph.fromEdgeSet (S ∩ G.edgeSet)).support

/-- Definitional unfolding of `edgeInducedGraph`. -/
lemma edgeInducedGraph_def (G : SimpleGraph V) (S : Set (Sym2 V)) :
    edgeInducedGraph G S =
      (SimpleGraph.fromEdgeSet (S ∩ G.edgeSet)).induce
        (SimpleGraph.fromEdgeSet (S ∩ G.edgeSet)).support := by
  rfl

/-- Two vertices in `(SimpleGraph.fromEdgeSet (S ∩ G.edgeSet)).support` are adjacent in
`edgeInducedGraph G S` if and only if they are adjacent in `G` and their edge lies in `S`. -/
@[simp, grind =]
theorem edgeInducedGraph_adj {G : SimpleGraph V} {S : Set (Sym2 V)}
    {u v : (SimpleGraph.fromEdgeSet (S ∩ G.edgeSet)).support} :
    (edgeInducedGraph G S).Adj u v ↔ G.Adj u v ∧ s((u : V), (v : V)) ∈ S := by
  simp only [edgeInducedGraph, induce_adj, fromEdgeSet_adj, Set.mem_inter_iff, mem_edgeSet]
  exact ⟨fun ⟨⟨hS, hadj⟩, _⟩ ↦ ⟨hadj, hS⟩, fun ⟨hadj, hS⟩ ↦ ⟨⟨hS, hadj⟩, hadj.ne⟩⟩

/-- A vertex `v` belongs to the support of `SimpleGraph.fromEdgeSet (S ∩ G.edgeSet)` if and only if
it is incident to an edge of `G` belonging to `S`. -/
theorem mem_support_fromEdgeSet_inter_iff {G : SimpleGraph V} {S : Set (Sym2 V)} {v : V} :
    v ∈ (SimpleGraph.fromEdgeSet (S ∩ G.edgeSet)).support ↔ ∃ w, G.Adj v w ∧ s(v, w) ∈ S := by
  simp only [mem_support, fromEdgeSet_adj, Set.mem_inter_iff, mem_edgeSet]
  exact ⟨fun ⟨w, ⟨hS, hadj⟩, _⟩ ↦ ⟨w, hadj, hS⟩,
    fun ⟨w, hadj, hS⟩ ↦ ⟨w, ⟨hS, hadj⟩, hadj.ne⟩⟩

end EdgeInducedGraph

/-! ### 4. Mitigating Sets and the Δ-Edge Stability Number -/

section EdgeStability

variable {V W : Type*}

/-- A subset `S` of edges of a finite simple graph `G` is a *mitigating set* if `S ⊆ G.edgeSet` and
deleting `S` reduces the degree of every vertex strictly below `G.maxDegree`. -/
def IsMitigatingSet [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set (Sym2 V)) : Prop :=
  S ⊆ G.edgeSet ∧ ∀ v : V, ((G.deleteEdges S).neighborSet v).ncard + 1 ≤ G.maxDegree

/-- Definitional unfolding of `IsMitigatingSet`. -/
lemma isMitigatingSet_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set (Sym2 V)) :
    IsMitigatingSet G S ↔
      S ⊆ G.edgeSet ∧ ∀ v : V, ((G.deleteEdges S).neighborSet v).ncard + 1 ≤ G.maxDegree := by
  rfl

/-- Characterization of `IsMitigatingSet`. -/
@[simp, grind =]
theorem isMitigatingSet_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set (Sym2 V)} :
    IsMitigatingSet G S ↔
      S ⊆ G.edgeSet ∧ ∀ v : V, ((G.deleteEdges S).neighborSet v).ncard + 1 ≤ G.maxDegree := by
  rfl

/-- Every mitigating set of `G` is contained in `G.edgeSet`. -/
theorem IsMitigatingSet.subset_edgeSet [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set (Sym2 V)} (h : IsMitigatingSet G S) : S ⊆ G.edgeSet :=
  h.1

/-- Deleting a mitigating set reduces every vertex's neighbor-set cardinality strictly below
`G.maxDegree`. -/
theorem IsMitigatingSet.ncard_neighborSet_add_one_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set (Sym2 V)} (h : IsMitigatingSet G S) (v : V) :
    ((G.deleteEdges S).neighborSet v).ncard + 1 ≤ G.maxDegree :=
  h.2 v

/-- On a nonempty vertex type, `S` is a mitigating set of `G` if and only if `S ⊆ G.edgeSet` and
`(G.deleteEdges S).maxDegree + 1 ≤ G.maxDegree`. -/
theorem isMitigatingSet_iff_maxDegree [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set (Sym2 V)} [DecidableRel (G.deleteEdges S).Adj] :
    IsMitigatingSet G S ↔ S ⊆ G.edgeSet ∧ (G.deleteEdges S).maxDegree + 1 ≤ G.maxDegree := by
  rw [isMitigatingSet_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, hv⟩ := (G.deleteEdges S).exists_maximal_degree_vertex
    rw [hv, ← ncard_neighborSet]
    exact h v
  · rw [ncard_neighborSet]
    exact Nat.add_le_add_right ((G.deleteEdges S).degree_le_maxDegree v) 1 |>.trans h

private lemma maxDegree_pos_of_ne_bot [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) : 0 < G.maxDegree :=
  Nat.pos_of_ne_zero (maxDegree_eq_zero_iff.not.mpr hG)

private lemma nonempty_of_ne_bot {G : SimpleGraph V} (hG : G ≠ ⊥) : Nonempty V := by
  obtain ⟨v, _, _⟩ := ne_bot_iff_exists_adj.mp hG
  exact ⟨v⟩

/-- For a graph `G ≠ ⊥` and an edge subset `S ⊆ G.edgeSet`, `S` is a mitigating set of `G` if and
only if every vertex in `core G` is incident to at least one edge in `S`. -/
theorem isMitigatingSet_iff_exists_incidence [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set (Sym2 V)} (hG : G ≠ ⊥) (hS : S ⊆ G.edgeSet) :
    IsMitigatingSet G S ↔ ∀ v ∈ core G, ∃ e ∈ S, v ∈ e := by
  have hpos : 0 < G.maxDegree := maxDegree_pos_of_ne_bot hG
  rw [isMitigatingSet_def]
  constructor
  · intro hM v hv
    by_contra hno
    push Not at hno
    have hset : (G.deleteEdges S).neighborSet v = G.neighborSet v := by
      ext w
      simp only [mem_neighborSet, deleteEdges_adj, and_iff_left_iff_imp]
      exact fun hadj heS ↦ hno s(v, w) heS (Sym2.mem_mk_left v w)
    have hdeg := hM.2 v
    rw [hset, ncard_neighborSet, mem_core.mp hv] at hdeg
    omega
  · intro hinc
    refine ⟨hS, fun v ↦ ?_⟩
    have hsub : (G.deleteEdges S).neighborSet v ⊆ G.neighborSet v :=
      fun w hw ↦ (deleteEdges_adj.mp hw).1
    by_cases hv : v ∈ core G
    · obtain ⟨e, heS, hve⟩ := hinc v hv
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
      have hadj : G.Adj v w := hS heS
      have hssub : (G.deleteEdges S).neighborSet v ⊂ G.neighborSet v :=
        ⟨hsub, fun h ↦ (deleteEdges_adj.mp (h hadj)).2 heS⟩
      have hlt : ((G.deleteEdges S).neighborSet v).ncard < G.degree v := by
        rw [← ncard_neighborSet]
        exact Set.ncard_lt_ncard hssub
      rw [mem_core.mp hv] at hlt
      omega
    · have hlt : G.degree v < G.maxDegree := degree_lt_maxDegree_of_notMem_core hv
      have hle : ((G.deleteEdges S).neighborSet v).ncard ≤ G.degree v := by
        rw [← ncard_neighborSet]
        exact Set.ncard_le_ncard hsub
      omega

/-- For any finite simple graph `G ≠ ⊥`, its entire edge set `G.edgeSet` is a mitigating set. -/
theorem isMitigatingSet_edgeSet [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) : IsMitigatingSet G G.edgeSet := by
  have hpos : 0 < G.maxDegree := maxDegree_pos_of_ne_bot hG
  rw [isMitigatingSet_def]
  refine ⟨subset_rfl, fun v ↦ ?_⟩
  have hempty : (G.deleteEdges G.edgeSet).neighborSet v = ∅ := by
    ext w
    simp
  rw [hempty, Set.ncard_empty]
  omega

/-- Enlarging a mitigating set within `G.edgeSet` yields a mitigating set. -/
theorem IsMitigatingSet.mono_set [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Set (Sym2 V)} (hS : IsMitigatingSet G S) (hST : S ⊆ T) (hT : T ⊆ G.edgeSet) :
    IsMitigatingSet G T := by
  rw [isMitigatingSet_def] at hS ⊢
  refine ⟨hT, fun v ↦ ?_⟩
  have hsub : (G.deleteEdges T).neighborSet v ⊆ (G.deleteEdges S).neighborSet v :=
    fun w hw ↦ deleteEdges_adj.mpr
      ⟨(deleteEdges_adj.mp hw).1, fun hwS ↦ (deleteEdges_adj.mp hw).2 (hST hwS)⟩
  exact (Nat.add_le_add_right (Set.ncard_le_ncard hsub) 1).trans (hS.2 v)

/-- Mitigating sets transport along graph isomorphisms. -/
theorem IsMitigatingSet.congr [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {S : Set (Sym2 V)}
    (hS : IsMitigatingSet G S) (f : G ≃g H) :
    IsMitigatingSet H (Sym2.map f '' S) := by
  rw [isMitigatingSet_def] at hS ⊢
  refine ⟨?_, fun w ↦ ?_⟩
  · rintro _ ⟨e, heS, rfl⟩
    exact f.map_mem_edgeSet_iff.mpr (hS.1 heS)
  · obtain ⟨v, rfl⟩ := f.surjective w
    have himg : f '' ((G.deleteEdges S).neighborSet v) =
        (H.deleteEdges (Sym2.map f '' S)).neighborSet (f v) := by
      ext u'
      simp only [Set.mem_image, mem_neighborSet, deleteEdges_adj]
      constructor
      · rintro ⟨u, ⟨hadj, hnotS⟩, rfl⟩
        refine ⟨f.map_adj_iff.mpr hadj, ?_⟩
        rintro ⟨e, heS, heq⟩
        have heq' : e.map f = (s(v, u)).map f := heq
        exact hnotS ((Sym2.map.injective f.injective heq') ▸ heS)
      · rintro ⟨hadj, hnot⟩
        refine ⟨f.symm u', ⟨?_, ?_⟩, f.apply_symm_apply u'⟩
        · rwa [← f.map_adj_iff, f.apply_symm_apply]
        · intro heS
          refine hnot ⟨s(v, f.symm u'), heS, ?_⟩
          simp [f.apply_symm_apply]
    rw [← himg, Set.ncard_image_of_injective _ f.injective, ← f.maxDegree_eq]
    exact hS.2 v

/-- The *Δ-edge stability number* `edgeStability G` (`\mathrm{es}_\Delta(G)`) of a finite simple
graph `G` is the minimum cardinality of a finite mitigating edge set of `G` (taking the value `0`
when `G = ⊥`). -/
noncomputable def edgeStability [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Sym2 V), IsMitigatingSet G (S : Set (Sym2 V)) ∧ S.card = k}

/-- Definitional unfolding of `edgeStability`. -/
lemma edgeStability_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeStability G =
      sInf {k : ℕ | ∃ S : Finset (Sym2 V),
        IsMitigatingSet G (S : Set (Sym2 V)) ∧ S.card = k} := by
  rfl

/-- Every finite simple graph `G ≠ ⊥` admits a finite mitigating set of cardinality
`edgeStability G`. -/
theorem exists_isMitigatingSet_card_eq_edgeStability [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    ∃ S : Finset (Sym2 V),
      IsMitigatingSet G (S : Set (Sym2 V)) ∧ S.card = edgeStability G := by
  classical
  rw [edgeStability_def]
  refine Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset (Sym2 V),
      IsMitigatingSet G (S : Set (Sym2 V)) ∧ S.card = k}) ?_
  exact ⟨G.edgeFinset.card, G.edgeFinset, by simpa using isMitigatingSet_edgeSet hG, rfl⟩

/-- Every finite mitigating set of `G` has cardinality at least `edgeStability G`. -/
theorem edgeStability_le_card_of_isMitigatingSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset (Sym2 V)}
    (hS : IsMitigatingSet G (S : Set (Sym2 V))) :
    edgeStability G ≤ S.card := by
  rw [edgeStability_def]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- The Δ-edge stability number of any finite simple graph `G ≠ ⊥` is strictly positive. -/
theorem edgeStability_pos [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) : 0 < edgeStability G := by
  have _ : Nonempty V := nonempty_of_ne_bot hG
  obtain ⟨S, hS, hcard⟩ := exists_isMitigatingSet_card_eq_edgeStability hG
  obtain ⟨v, hv⟩ := core_nonempty G
  obtain ⟨e, heS, _⟩ := (isMitigatingSet_iff_exists_incidence hG hS.1).mp hS v hv
  rw [← hcard]
  exact Finset.card_pos.mpr ⟨e, heS⟩

/-- On the edgeless graph `⊥`, `edgeStability` equals `0`. -/
@[simp]
theorem edgeStability_bot [Fintype V] : edgeStability (⊥ : SimpleGraph V) = 0 := by
  cases isEmpty_or_nonempty V with
  | inl =>
    rw [edgeStability_def]
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, ⟨by simp, fun v ↦ IsEmpty.elim ‹_› v⟩, rfl⟩)
  | inr hne =>
    obtain ⟨v₀⟩ := hne
    have hempty : {k : ℕ | ∃ S : Finset (Sym2 V),
        IsMitigatingSet (⊥ : SimpleGraph V) (S : Set (Sym2 V)) ∧ S.card = k} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro S hS _
      have h := (isMitigatingSet_iff.mp hS).2 v₀
      simp at h
    rw [edgeStability_def, hempty, Nat.sInf_empty]

/-- Graph isomorphisms preserve the Δ-edge stability number. -/
theorem edgeStability_congr [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    edgeStability G = edgeStability H := by
  have hset : {k : ℕ | ∃ S : Finset (Sym2 V),
        IsMitigatingSet G (S : Set (Sym2 V)) ∧ S.card = k} =
      {k : ℕ | ∃ T : Finset (Sym2 W),
        IsMitigatingSet H (T : Set (Sym2 W)) ∧ T.card = k} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hS, rfl⟩
      refine ⟨S.map f.toEquiv.toEmbedding.sym2Map, ?_, Finset.card_map _⟩
      have hcoe : ((S.map f.toEquiv.toEmbedding.sym2Map : Finset (Sym2 W)) : Set (Sym2 W)) =
          Sym2.map f '' (S : Set (Sym2 V)) := by
        ext e'
        simp [Function.Embedding.sym2Map_apply]
      rw [hcoe]
      exact hS.congr f
    · rintro ⟨T, hT, rfl⟩
      refine ⟨T.map f.symm.toEquiv.toEmbedding.sym2Map, ?_, Finset.card_map _⟩
      have hcoe : ((T.map f.symm.toEquiv.toEmbedding.sym2Map : Finset (Sym2 V)) : Set (Sym2 V)) =
          Sym2.map f.symm '' (T : Set (Sym2 W)) := by
        ext e
        simp [Function.Embedding.sym2Map_apply]
      rw [hcoe]
      exact hT.congr f.symm
  rw [edgeStability_def, edgeStability_def, hset]

/-- Deleting at most one additional edge can decrease the neighbor-set cardinality at any vertex by
at most `1`. -/
private lemma ncard_neighborSet_deleteEdges_erase_le [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset (Sym2 V)) (e : Sym2 V) (v : V) :
    ((G.deleteEdges ((S.erase e : Finset (Sym2 V)) : Set (Sym2 V))).neighborSet v).ncard ≤
      ((G.deleteEdges (S : Set (Sym2 V))).neighborSet v).ncard + 1 := by
  induction e using Sym2.ind with | _ a b =>
  let extra : Set V := if v = a then {b} else if v = b then {a} else ∅
  have hsub : (G.deleteEdges ((S.erase s(a, b) : Finset (Sym2 V)) : Set (Sym2 V))).neighborSet v ⊆
      (G.deleteEdges (S : Set (Sym2 V))).neighborSet v ∪ extra := by
    intro w hw
    simp only [mem_neighborSet, deleteEdges_adj, Finset.mem_coe, Finset.mem_erase, not_and] at hw
    by_cases heq : s(v, w) = s(a, b)
    · right
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [extra]
      · simp [extra, hw.1.ne]
    · exact Or.inl (deleteEdges_adj.mpr ⟨hw.1, hw.2 heq⟩)
  have hextra : extra.ncard ≤ 1 := by
    dsimp only [extra]
    split_ifs <;> simp
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans (by omega))

/-- For any finite simple graph `G ≠ ⊥`, `edgeStability G` equals the minimum cardinality of a
finite subset `S` of `G.edgeSet` whose removal yields maximum degree exactly `G.maxDegree - 1`. -/
theorem edgeStability_eq_sInf_maxDegree_eq_sub_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    edgeStability G =
      sInf {k : ℕ | ∃ S : Finset (Sym2 V),
        (S : Set (Sym2 V)) ⊆ G.edgeSet ∧
          (G.deleteEdges (S : Set (Sym2 V))).maxDegree = G.maxDegree - 1 ∧
          S.card = k} := by
  have _ : Nonempty V := nonempty_of_ne_bot hG
  have hpos : 0 < G.maxDegree := maxDegree_pos_of_ne_bot hG
  obtain ⟨S₀, hS₀, hcard₀⟩ := exists_isMitigatingSet_card_eq_edgeStability hG
  have hS₀_max : (G.deleteEdges (S₀ : Set (Sym2 V))).maxDegree = G.maxDegree - 1 := by
    have hle : (G.deleteEdges (S₀ : Set (Sym2 V))).maxDegree + 1 ≤ G.maxDegree :=
      (isMitigatingSet_iff_maxDegree.mp hS₀).2
    by_contra hne
    have hlt : (G.deleteEdges (S₀ : Set (Sym2 V))).maxDegree + 2 ≤ G.maxDegree := by omega
    have hS₀_pos : 0 < S₀.card := hcard₀ ▸ edgeStability_pos hG
    obtain ⟨e, he⟩ := Finset.card_pos.mp hS₀_pos
    have hmit' : IsMitigatingSet G ((S₀.erase e : Finset (Sym2 V)) : Set (Sym2 V)) := by
      rw [isMitigatingSet_def]
      refine ⟨(Finset.coe_subset.mpr (Finset.erase_subset e S₀)).trans hS₀.1, fun v ↦ ?_⟩
      have h1 := ncard_neighborSet_deleteEdges_erase_le G S₀ e v
      have h2 : ((G.deleteEdges (S₀ : Set (Sym2 V))).neighborSet v).ncard ≤
          (G.deleteEdges (S₀ : Set (Sym2 V))).maxDegree := by
        rw [ncard_neighborSet]
        exact (G.deleteEdges (S₀ : Set (Sym2 V))).degree_le_maxDegree v
      omega
    have hmin := edgeStability_le_card_of_isMitigatingSet hmit'
    have herase := Finset.card_erase_of_mem he
    omega
  apply le_antisymm
  · exact le_csInf ⟨S₀.card, S₀, hS₀.1, hS₀_max, rfl⟩ fun k ⟨S, hS_sub, hS_deg, hk⟩ ↦ by
      rw [← hk]
      refine edgeStability_le_card_of_isMitigatingSet (isMitigatingSet_iff_maxDegree.mpr ⟨hS_sub,
        ?_⟩)
      omega
  · rw [← hcard₀]
    exact Nat.sInf_le ⟨S₀, hS₀.1, hS₀_max, rfl⟩

/-- Extending a partial-involution matching on `H` by an edge between two unmatched vertices. -/
private def addCoreMatchEdge {W : Type*} [DecidableEq W] (m : W → Option W) (a b : W) :
    W → Option W :=
  fun x ↦ if x = a then some b else if x = b then some a else m x

private lemma isMatchOn_univ_addCoreMatchEdge {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {m : W → Option W} (hm : H.IsMatchOn Finset.univ m)
    {a b : W} (hab : H.Adj a b) (ha : m a = none) (hb : m b = none) :
    H.IsMatchOn Finset.univ (addCoreMatchEdge m a b) ∧
      matchedOn Finset.univ (addCoreMatchEdge m a b) = matchedOn Finset.univ m + 2 := by
  have hne : a ≠ b := H.ne_of_adj hab
  rw [isMatchOn_def] at hm ⊢
  refine ⟨⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩, ?_⟩
  · simp only [addCoreMatchEdge] at hxy
    split_ifs at hxy with h1 h2
    · cases hxy; exact ⟨mem_univ _, mem_univ _, h1 ▸ hab⟩
    · cases hxy; exact ⟨mem_univ _, mem_univ _, h2 ▸ hab.symm⟩
    · exact hm.1 x y hxy
  · simp only [addCoreMatchEdge] at hxy ⊢
    split_ifs at hxy with h1 h2
    · cases hxy; simp [hne.symm, h1]
    · cases hxy; simp [h2]
    · have hya : y ≠ a := fun h ↦ by have := hm.2 x y hxy; rw [h, ha] at this; cases this
      have hyb : y ≠ b := fun h ↦ by have := hm.2 x y hxy; rw [h, hb] at this; cases this
      simp [hya, hyb, hm.2 x y hxy]
  · rw [matchedOn_def, matchedOn_def]
    have hset : Finset.univ.filter (fun x : W ↦ (addCoreMatchEdge m a b x).isSome) =
        insert a (insert b (Finset.univ.filter fun x : W ↦ (m x).isSome)) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [addCoreMatchEdge]
      · by_cases hxb : x = b
        · subst hxb; simp [addCoreMatchEdge, hne.symm]
        · simp [addCoreMatchEdge, hxa, hxb]
    rw [hset, card_insert_of_notMem (by simp [hne, ha]), card_insert_of_notMem (by simp [hb])]

/-- Inductive extraction of a core matching from any finite set `S` of edges of `G`: the number of
core vertices covered by `S` is at most `S.card` plus half the number of vertices matched inside
`core G`. -/
private lemma card_covered_core_le_card_add_half_matchedOn [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ G.edgeSet →
      ∃ m : ↥(core G : Set V) → Option ↥(core G : Set V),
        (G.induce (core G : Set V)).IsMatchOn Finset.univ m ∧
        (∀ x y, m x = some y → ∃ e ∈ S, x.1 ∈ e) ∧
        ((core G).filter fun v ↦ ∃ e ∈ S, v ∈ e).card ≤
          S.card + matchedOn (Finset.univ : Finset ↥(core G : Set V)) m / 2 := by
  refine Finset.induction ?_ ?_
  · intro _
    refine ⟨fun _ ↦ none, isMatchOn_none _ _, fun _ _ h ↦ (Option.some_ne_none _ h.symm).elim, ?_⟩
    simp
  · intro e S' heS' ih hS
    have hS' : (S' : Set (Sym2 V)) ⊆ G.edgeSet :=
      (Finset.coe_subset.mpr (Finset.subset_insert e S')).trans hS
    have heG : e ∈ G.edgeSet := hS (Finset.mem_insert_self e S')
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := heG
    obtain ⟨m', hm', hcov', hbound'⟩ := ih hS'
    let U' := (core G).filter fun v ↦ ∃ e' ∈ S', v ∈ e'
    let U := (core G).filter fun v ↦ ∃ e' ∈ insert s(a, b) S', v ∈ e'
    have hbound'' : U'.card ≤ S'.card + matchedOn Finset.univ m' / 2 := hbound'
    by_cases hboth : (a ∈ core G ∧ a ∉ U') ∧ (b ∈ core G ∧ b ∉ U')
    · let a' : ↥(core G : Set V) := ⟨a, hboth.1.1⟩
      let b' : ↥(core G : Set V) := ⟨b, hboth.2.1⟩
      have ha_none : m' a' = none := by
        cases hma : m' a' with
        | none => rfl
        | some y =>
          exact False.elim (hboth.1.2 (Finset.mem_filter.mpr ⟨hboth.1.1, hcov' a' y hma⟩))
      have hb_none : m' b' = none := by
        cases hmb : m' b' with
        | none => rfl
        | some y =>
          exact False.elim (hboth.2.2 (Finset.mem_filter.mpr ⟨hboth.2.1, hcov' b' y hmb⟩))
      obtain ⟨hm, hmc⟩ := isMatchOn_univ_addCoreMatchEdge hm' (show (G.induce _).Adj a' b' from hab)
        ha_none hb_none
      refine ⟨addCoreMatchEdge m' a' b', hm, fun x y hxy ↦ ?_, ?_⟩
      · simp only [addCoreMatchEdge] at hxy
        split_ifs at hxy with h1 h2
        · subst h1; exact ⟨s(a, b), Finset.mem_insert_self _ _, Sym2.mem_mk_left a b⟩
        · subst h2; exact ⟨s(a, b), Finset.mem_insert_self _ _, Sym2.mem_mk_right a b⟩
        · obtain ⟨e', he', hx⟩ := hcov' x y hxy
          exact ⟨e', Finset.mem_insert_of_mem he', hx⟩
      · change U.card ≤ _
        have hUsub : U ⊆ insert a (insert b U') := by
          intro v hv
          obtain ⟨hvC, e', he', hve'⟩ := Finset.mem_filter.mp hv
          rcases Finset.mem_insert.mp he' with rfl | he'S'
          · rcases Sym2.mem_iff.mp hve' with rfl | rfl
            · exact Finset.mem_insert_self v _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨hvC, e', he'S', hve'⟩))
        have hUcard : U.card ≤ U'.card + 2 :=
          (Finset.card_le_card hUsub).trans
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
        rw [Finset.card_insert_of_notMem heS', hmc]
        omega
    · refine ⟨m', hm', fun x y hxy ↦ ?_, ?_⟩
      · obtain ⟨e', he', hx⟩ := hcov' x y hxy
        exact ⟨e', Finset.mem_insert_of_mem he', hx⟩
      · change U.card ≤ _
        have hdiff_le : (U \ U').card ≤ 1 := by
          by_cases ha_in : a ∈ U \ U'
          · have hb_not : b ∉ U \ U' := by
              intro hb_in
              exact hboth ⟨⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha_in).1).1,
                (Finset.mem_sdiff.mp ha_in).2⟩,
                ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hb_in).1).1,
                (Finset.mem_sdiff.mp hb_in).2⟩⟩
            have hsub1 : U \ U' ⊆ {a} := by
              intro v hv
              obtain ⟨hvU, hvNot⟩ := Finset.mem_sdiff.mp hv
              obtain ⟨hvC, e', he', hve'⟩ := Finset.mem_filter.mp hvU
              rcases Finset.mem_insert.mp he' with rfl | he'S'
              · rcases Sym2.mem_iff.mp hve' with rfl | rfl
                · exact Finset.mem_singleton_self v
                · exact False.elim (hb_not hv)
              · exact False.elim (hvNot (Finset.mem_filter.mpr ⟨hvC, e', he'S', hve'⟩))
            exact (Finset.card_le_card hsub1).trans (by simp)
          · have hsub2 : U \ U' ⊆ {b} := by
              intro v hv
              obtain ⟨hvU, hvNot⟩ := Finset.mem_sdiff.mp hv
              obtain ⟨hvC, e', he', hve'⟩ := Finset.mem_filter.mp hvU
              rcases Finset.mem_insert.mp he' with rfl | he'S'
              · rcases Sym2.mem_iff.mp hve' with rfl | rfl
                · exact False.elim (ha_in hv)
                · exact Finset.mem_singleton_self v
              · exact False.elim (hvNot (Finset.mem_filter.mpr ⟨hvC, e', he'S', hve'⟩))
            exact (Finset.card_le_card hsub2).trans (by simp)
        have hU'sub : U' ⊆ U := by
          intro v hv
          obtain ⟨hvC, e', he', hve'⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hvC, e', Finset.mem_insert_of_mem he', hve'⟩
        have hsum : (U \ U').card + U'.card = U.card := Finset.card_sdiff_add_card_eq_card hU'sub
        rw [Finset.card_insert_of_notMem heS']
        omega

/-- **Exact core-matching formula for the Δ-edge stability number** (Gallai–Edmonds form): for
every finite simple graph `G ≠ ⊥`, the sum of `edgeStability G` and half the maximum number of
vertices matched in the induced core subgraph `G.induce (core G : Set V)` equals `(core G).card`.
-/
theorem edgeStability_add_half_maxMatchedOn_core [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    edgeStability G + (G.induce (core G : Set V)).maxMatchedOn Finset.univ / 2 =
      (core G).card := by
  classical
  have hpos : 0 < G.maxDegree := maxDegree_pos_of_ne_bot hG
  apply le_antisymm
  · obtain ⟨m, hm, hm_max⟩ :=
      (G.induce (core G : Set V)).exists_isMatchOn_maxMatchedOn Finset.univ
    let F : Finset ↥(core G : Set V) := Finset.univ.filter fun u ↦ (m u).isSome
    let U : Finset ↥(core G : Set V) := Finset.univ.filter fun u ↦ m u = none
    let g : ↥(core G : Set V) → Sym2 V := fun u ↦
      match m u with
      | some w => s(u.1, w.1)
      | none => s(u.1, u.1)
    have hne_nbhd : ∀ u : ↥(core G : Set V), (G.neighborSet u.1).Nonempty := fun u ↦ by
      rw [← G.degree_pos_iff_nonempty, mem_core.mp u.2]
      exact hpos
    let h : ↥(core G : Set V) → Sym2 V := fun u ↦ s(u.1, (hne_nbhd u).choose)
    let M_edges : Finset (Sym2 V) := F.image g
    let U_edges : Finset (Sym2 V) := U.image h
    let S : Finset (Sym2 V) := M_edges ∪ U_edges
    have hm_def := (isMatchOn_def (G.induce (core G : Set V)) Finset.univ m).mp hm
    have hS_sub : (S : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      rcases Finset.mem_union.mp he with heM | heU
      · obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp heM
        obtain ⟨w, huw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp huF).2
        simp only [g, huw]
        exact (hm_def.1 u w huw).2.2
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp heU
        exact (hne_nbhd u).choose_spec
    have hS_mit : IsMitigatingSet G (S : Set (Sym2 V)) := by
      rw [isMitigatingSet_iff_exists_incidence hG hS_sub]
      intro v hv
      let u : ↥(core G : Set V) := ⟨v, hv⟩
      cases hmu : m u with
      | some w =>
        have huF : u ∈ F := Finset.mem_filter.mpr ⟨mem_univ u, by simp [hmu]⟩
        refine ⟨g u, Finset.mem_union_left _ (Finset.mem_image_of_mem g huF), ?_⟩
        simp [g, hmu, u]
      | none =>
        have huU : u ∈ U := Finset.mem_filter.mpr ⟨mem_univ u, hmu⟩
        exact ⟨h u, Finset.mem_union_right _ (Finset.mem_image_of_mem h huU),
          Sym2.mem_mk_left v _⟩
    have hM_two : 2 * M_edges.card ≤ F.card := by
      have hfib : ∀ e ∈ M_edges, 2 ≤ (F.filter fun x ↦ g x = e).card := by
        intro e he
        obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨w, huw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp huF).2
        have hwu : m w = some u := hm_def.2 u w huw
        have hadj : (G.induce (core G : Set V)).Adj u w := (hm_def.1 u w huw).2.2
        have hne_uw : u ≠ w := (G.induce (core G : Set V)).ne_of_adj hadj
        have hwF : w ∈ F := Finset.mem_filter.mpr ⟨mem_univ w, by simp [hwu]⟩
        have hsub2 : ({u, w} : Finset ↥(core G : Set V)) ⊆ F.filter fun x ↦ g x = g u := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_filter.mpr ⟨huF, rfl⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_filter.mpr ⟨hwF, by simp [g, huw, hwu, Sym2.eq_swap]⟩
        calc 2 = ({u, w} : Finset ↥(core G : Set V)).card := (Finset.card_pair hne_uw).symm
          _ ≤ (F.filter fun x ↦ g x = g u).card := Finset.card_le_card hsub2
      have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := F) (t := M_edges)
        (fun x hx ↦ Finset.mem_image_of_mem g hx)
      rw [hsum]
      calc 2 * M_edges.card = ∑ _e ∈ M_edges, 2 := by simp [mul_comm]
        _ ≤ ∑ e ∈ M_edges, (F.filter fun x ↦ g x = e).card := Finset.sum_le_sum hfib
    have hF_eq : F.card = (G.induce (core G : Set V)).maxMatchedOn Finset.univ := by
      rw [← hm_max, matchedOn_def]
    have hU_le : U_edges.card ≤ unmatchedOn Finset.univ m := by
      rw [unmatchedOn_def]
      exact Finset.card_image_le
    have hcard_coe : (Finset.univ : Finset ↥(core G : Set V)).card = (core G).card := by
      rw [Finset.card_univ, ← Set.toFinset_card, Finset.toFinset_coe]
    have hpart :
        (G.induce (core G : Set V)).maxMatchedOn Finset.univ + unmatchedOn Finset.univ m =
          (core G).card := by
      rw [← hm_max, matchedOn_add_unmatchedOn, hcard_coe]
    obtain ⟨r, hr⟩ := (G.induce (core G : Set V)).even_maxMatchedOn Finset.univ
    have hS_le : edgeStability G ≤ S.card := edgeStability_le_card_of_isMitigatingSet hS_mit
    have hScard : S.card ≤ M_edges.card + U_edges.card := Finset.card_union_le _ _
    omega
  · obtain ⟨S, hS, hcard⟩ := exists_isMitigatingSet_card_eq_edgeStability hG
    obtain ⟨m, hm, _, hcov_le⟩ := card_covered_core_le_card_add_half_matchedOn S hS.1
    have hcov_eq : ((core G).filter fun v ↦ ∃ e ∈ S, v ∈ e) = core G := by
      ext v
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hv
      obtain ⟨e, heS, hve⟩ := (isMitigatingSet_iff_exists_incidence hG hS.1).mp hS v hv
      exact ⟨e, heS, hve⟩
    rw [hcov_eq, hcard] at hcov_le
    have hm_le : matchedOn Finset.univ m ≤
        (G.induce (core G : Set V)).maxMatchedOn Finset.univ :=
      matchedOn_le_maxMatchedOn hm
    omega

/-- **Borg–Fenech core-matching identity** (additive form): for every finite simple graph `G ≠ ⊥`,
`edgeStability G + (G.induce (core G : Set V)).maxMatchingSize = (core G).card`. -/
theorem edgeStability_add_maxMatchingSize_core [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    edgeStability G + (G.induce (core G : Set V)).maxMatchingSize = (core G).card := by
  have h := edgeStability_add_half_maxMatchedOn_core hG
  rwa [(G.induce (core G : Set V)).maxMatchedOn_univ_eq_two_mul_maxMatchingSize,
    Nat.mul_div_cancel_left _ (by decide)] at h

/-- **Borg–Fenech formula**: for every finite simple graph `G ≠ ⊥`,
`edgeStability G = (core G).card - (G.induce (core G : Set V)).maxMatchingSize`. -/
theorem edgeStability_eq_card_core_sub_maxMatchingSize [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    edgeStability G = (core G).card - (G.induce (core G : Set V)).maxMatchingSize := by
  have h := edgeStability_add_maxMatchingSize_core hG
  omega

/-- The Δ-edge stability number of any finite simple graph `G ≠ ⊥` is at most `(core G).card`. -/
theorem edgeStability_le_card_core [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) : edgeStability G ≤ (core G).card := by
  have h := edgeStability_add_maxMatchingSize_core hG
  omega

end EdgeStability

/-! ### 5. Edge-Coloring Class 1 Graphs -/

section ClassOne

variable {V : Type*}

/-- A finite simple graph `G` is Class 1 (`SimpleGraph.IsClassOne`) if and only if it admits a
proper edge coloring with palette `Fin G.maxDegree`. -/
theorem isClassOne_iff_exists_isProperEdgeColoring [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.IsClassOne ↔ ∃ c : G.EdgeLabeling (Fin G.maxDegree), G.IsProperEdgeColoring c :=
  isClassOne_iff_colorable.trans colorable_lineGraph_iff_exists_isProperEdgeColoring

end ClassOne

/-! ### 6. Concrete Nontrivial Witnesses -/

section Witnesses

private lemma two_le_edgeStability_of_three_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hcore : 3 ≤ (core G).card) :
    2 ≤ edgeStability G := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isMitigatingSet_card_eq_edgeStability hG
  rw [← hcard]
  by_contra hlt
  have hpos : 0 < S.card := hcard ▸ edgeStability_pos hG
  have h1 : S.card = 1 := by omega
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
  obtain ⟨a, b⟩ := e
  have hlt_card : ({a, b} : Finset V).card < (core G).card :=
    (Finset.card_insert_le a {b}).trans_lt (by simp only [Finset.card_singleton]; omega)
  obtain ⟨v, hvC, hvNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  obtain ⟨e', he', hve'⟩ := (isMitigatingSet_iff_exists_incidence hG hS.1).mp hS v hvC
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at he'
  subst he'
  rcases Sym2.mem_iff.mp hve' with rfl | rfl
  · exact hvNot (Finset.mem_insert_self v {b})
  · exact hvNot (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))

/-- The complete graph `K_2` (`⊤ : SimpleGraph (Fin 2)`) has Δ-edge stability number `1`. -/
theorem edgeStability_top_fin_two : edgeStability (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have hne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ :=
    ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  apply le_antisymm
  · let S : Finset (Sym2 (Fin 2)) := {s(0, 1)}
    have hsub : (S : Set (Sym2 (Fin 2))) ⊆ (⊤ : SimpleGraph (Fin 2)).edgeSet := by
      intro e he
      have he' : e = s(0, 1) := Finset.mem_singleton.mp he
      subst he'
      decide
    have hmit : IsMitigatingSet (⊤ : SimpleGraph (Fin 2)) (S : Set (Sym2 (Fin 2))) := by
      rw [isMitigatingSet_iff_exists_incidence hne hsub]
      intro v _
      exact ⟨s(0, 1), Finset.mem_singleton_self _, by fin_cases v <;> decide⟩
    exact (edgeStability_le_card_of_isMitigatingSet hmit).trans_eq rfl
  · exact edgeStability_pos hne

/-- The complete graph `K_3` (`⊤ : SimpleGraph (Fin 3)`) has Δ-edge stability number `2`. -/
theorem edgeStability_top_fin_three : edgeStability (⊤ : SimpleGraph (Fin 3)) = 2 := by
  have hne : (⊤ : SimpleGraph (Fin 3)) ≠ ⊥ :=
    ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  apply le_antisymm
  · let S : Finset (Sym2 (Fin 3)) := {s(0, 1), s(0, 2)}
    have hsub : (S : Set (Sym2 (Fin 3))) ⊆ (⊤ : SimpleGraph (Fin 3)).edgeSet := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · decide
      · rw [Finset.mem_singleton.mp he']; decide
    have hmit : IsMitigatingSet (⊤ : SimpleGraph (Fin 3)) (S : Set (Sym2 (Fin 3))) := by
      rw [isMitigatingSet_iff_exists_incidence hne hsub]
      intro v _
      fin_cases v
      · exact ⟨s(0, 1), by simp [S], by decide⟩
      · exact ⟨s(0, 1), by simp [S], by decide⟩
      · exact ⟨s(0, 2), by simp [S], by decide⟩
    exact (edgeStability_le_card_of_isMitigatingSet hmit).trans (by decide)
  · refine two_le_edgeStability_of_three_le_card hne ?_
    rw [core_eq_univ_of_isRegularOfDegree IsRegularOfDegree.top]
    decide

/-- The complete graph `K_4` (`⊤ : SimpleGraph (Fin 4)`) has Δ-edge stability number `2`. -/
theorem edgeStability_top_fin_four : edgeStability (⊤ : SimpleGraph (Fin 4)) = 2 := by
  have hne : (⊤ : SimpleGraph (Fin 4)) ≠ ⊥ :=
    ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  apply le_antisymm
  · let S : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
    have hsub : (S : Set (Sym2 (Fin 4))) ⊆ (⊤ : SimpleGraph (Fin 4)).edgeSet := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · decide
      · rw [Finset.mem_singleton.mp he']; decide
    have hmit : IsMitigatingSet (⊤ : SimpleGraph (Fin 4)) (S : Set (Sym2 (Fin 4))) := by
      rw [isMitigatingSet_iff_exists_incidence hne hsub]
      intro v _
      fin_cases v
      · exact ⟨s(0, 1), by simp [S], by decide⟩
      · exact ⟨s(0, 1), by simp [S], by decide⟩
      · exact ⟨s(2, 3), by simp [S], by decide⟩
      · exact ⟨s(2, 3), by simp [S], by decide⟩
    exact (edgeStability_le_card_of_isMitigatingSet hmit).trans (by decide)
  · refine two_le_edgeStability_of_three_le_card hne ?_
    rw [core_eq_univ_of_isRegularOfDegree IsRegularOfDegree.top]
    decide

/-- `K_2` (`⊤ : SimpleGraph (Fin 2)`) is Class 1. -/
theorem isClassOne_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsClassOne := by
  rw [isClassOne_def, chromaticNumber_lineGraph_top_fin_two, maxDegree_top]
  rfl

/-- `K_3` (`⊤ : SimpleGraph (Fin 3)`) is not Class 1 (it is Class 2). -/
theorem not_isClassOne_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsClassOne := by
  rw [isClassOne_def, chromaticNumber_lineGraph_top_fin_three, maxDegree_top]
  decide

/-- `K_4` (`⊤ : SimpleGraph (Fin 4)`) is Class 1. -/
theorem isClassOne_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsClassOne := by
  rw [isClassOne_def, chromaticNumber_lineGraph_top_fin_four, maxDegree_top]
  rfl

end Witnesses

end Papers.arxiv_2403_05254
