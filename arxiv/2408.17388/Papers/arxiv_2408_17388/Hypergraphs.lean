module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin M. Stoltz, Cliff A. Joslyn,
   "Dynamical Properties of Random Boolean Hypernetworks", arXiv:2408.17388,
   https://arxiv.org/abs/2408.17388. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Tactic.Ring

/-!
# Hypergraphs, Directed Hypergraphs, and Bipartite Graph Bijections

This module formalizes Section 3.1 ("Hypergraphs and Bipartite Graphs") of Stoltz and Joslyn,
*Dynamical Properties of Random Boolean Hypernetworks* (`arXiv:2408.17388`):

- Undirected hypergraphs via `MultiHypergraph` (`PaperLib.Combinatorics.Hypergraph`) and their
  bijection with undirected bipartite graphs on `V ⊕ E` (`undirectedHypergraphEquivBipartiteGraph`).
- Directed hypergraphs `DirectedHypergraph` (where each hyperedge `e` is covered by a head
  `head e` and tail `tail e` that need not be disjoint), B-hyperedges and B-networks, and their
  bijection with directed bipartite graphs on `V ⊕ E`
  (`directedHypergraphEquivBipartiteDigraph`), characterizing head-tail overlap `v ∈ head e ∩
  tail e` as a directed `2`-cycle.
- Directed `(k, l, 1)`-regular bipartite graphs (`IsDirectedBipartiteNetworkGraph`), embedding
  any finite digraph into a `2`-uniform directed hypergraph, and the exact cardinality law
  `|E| = k |V|`.

## Main declarations

- `Papers.arxiv_2408_17388.IsBipartiteSimpleGraph`,
  `Papers.arxiv_2408_17388.undirectedHypergraphEquivBipartiteGraph`,
  `Papers.arxiv_2408_17388.undirectedToBipartiteGraph_iso_leviGraph`
- `Papers.arxiv_2408_17388.DirectedHypergraph`,
  `Papers.arxiv_2408_17388.DirectedHypergraph.toMultiHypergraph`,
  `Papers.arxiv_2408_17388.DirectedHypergraph.IsBHyperedge`,
  `Papers.arxiv_2408_17388.DirectedHypergraph.IsBNetwork`,
  `Papers.arxiv_2408_17388.DirectedHypergraph.leviDigraph`
- `Papers.arxiv_2408_17388.IsBipartiteDigraph`,
  `Papers.arxiv_2408_17388.directedHypergraphEquivBipartiteDigraph`,
  `Papers.arxiv_2408_17388.DirectedHypergraph.leviDigraph_twoCycle_iff_mem_head_inter_tail`,
  `Papers.arxiv_2408_17388.digraphToDirectedHypergraph`
- `Papers.arxiv_2408_17388.IsDirectedBipartiteNetworkGraph`,
  `Papers.arxiv_2408_17388.IsDirectedBipartiteNetworkGraph.card_edge_eq_mul`,
  `Papers.arxiv_2408_17388.IsDirectedBipartiteNetworkGraph.card_edge_eq_card_vert_of_k_one`

## Source correspondence

- `main.tex` (`arXiv:2408.17388`, Section 3.1):
  - Definition 1 (Undirected Hypergraph) and bipartite bijection: `MultiHypergraph`,
    `IsBipartiteSimpleGraph`, `undirectedHypergraphEquivBipartiteGraph`,
    `undirectedToBipartiteGraph_iso_leviGraph`, `isGraphHypergraph_iff`.
  - Definition 2 (Directed Hypergraph) and `2`-cycle overlap remark: `DirectedHypergraph`,
    `DirectedHypergraph.toMultiHypergraph`, `DirectedHypergraph.leviDigraph`,
    `directedHypergraphEquivBipartiteDigraph`,
    `DirectedHypergraph.leviDigraph_twoCycle_iff_mem_head_inter_tail`.
  - Definition 3 (Directed Bipartite Graph) and cardinality observation:
    `IsBipartiteDigraph`, `IsDirectedBipartiteNetworkGraph`,
    `IsDirectedBipartiteNetworkGraph.card_edge_eq_mul`,
    `IsDirectedBipartiteNetworkGraph.card_edge_eq_card_vert_of_k_one`.
  - Section 4 / Section 6 directed-graph-to-hypergraph and B-network remarks:
    `digraphToDirectedHypergraph`, `DirectedHypergraph.IsBHyperedge`,
    `DirectedHypergraph.IsBNetwork`.

## Formalization Notes

None in Section 3.1.
-/

@[expose] public section

namespace Papers.arxiv_2408_17388

open Finset

/-! ### Undirected Hypergraphs and Bipartite Graphs -/

section UndirectedHypergraphs

variable {V E : Type*}

/-- Predicate on `SimpleGraph (V ⊕ E)` asserting that `G` is bipartite with fixed parts
`Set.range Sum.inl` (vertices) and `Set.range Sum.inr` (hyperedges). -/
def IsBipartiteSimpleGraph (G : SimpleGraph (V ⊕ E)) : Prop :=
  G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)

/-- Definitional unfolding of `IsBipartiteSimpleGraph`. -/
lemma isBipartiteSimpleGraph_def (G : SimpleGraph (V ⊕ E)) :
    IsBipartiteSimpleGraph G = G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  rfl

/-- A simple graph on `V ⊕ E` is bipartite with parts `V` and `E` if and only if no edge connects
two `Sum.inl` vertices or two `Sum.inr` vertices. -/
@[simp, grind =]
theorem isBipartiteSimpleGraph_iff (G : SimpleGraph (V ⊕ E)) :
    IsBipartiteSimpleGraph G ↔
      (∀ v₁ v₂ : V, ¬ G.Adj (Sum.inl v₁) (Sum.inl v₂)) ∧
        (∀ e₁ e₂ : E, ¬ G.Adj (Sum.inr e₁) (Sum.inr e₂)) := by
  constructor
  · intro h
    refine ⟨fun v₁ v₂ hadj ↦ ?_, fun e₁ e₂ hadj ↦ ?_⟩
    · rcases h.mem_of_adj hadj with ⟨_, ⟨e, he⟩⟩ | ⟨⟨e, he⟩, _⟩ <;> cases he
    · rcases h.mem_of_adj hadj with ⟨⟨v, hv⟩, _⟩ | ⟨_, ⟨v, hv⟩⟩ <;> cases hv
  · rintro ⟨hL, hR⟩
    refine ⟨Set.disjoint_left.mpr ?_, fun u w hadj ↦ ?_⟩
    · rintro _ ⟨v, rfl⟩ ⟨e, he⟩; cases he
    · cases u with
      | inl v₁ =>
        cases w with
        | inl v₂ => exact False.elim (hL v₁ v₂ hadj)
        | inr e₂ => exact Or.inl ⟨⟨v₁, rfl⟩, ⟨e₂, rfl⟩⟩
      | inr e₁ =>
        cases w with
        | inl v₂ => exact Or.inr ⟨⟨e₁, rfl⟩, ⟨v₂, rfl⟩⟩
        | inr e₂ => exact False.elim (hR e₁ e₂ hadj)

/-- Every undirected hypergraph with `2`-element hyperedges is `2`-uniform. -/
theorem isGraphHypergraph_iff (H : MultiHypergraph V E) :
    H.IsUniform 2 ↔ ∀ e ∈ H.edges, #(H.inc e) = 2 :=
  MultiHypergraph.isUniform_iff

/-- Construct the bipartite simple graph on `V ⊕ E` associated to a hypergraph `H`. -/
def undirectedToBipartiteGraph (H : MultiHypergraph V E) : SimpleGraph (V ⊕ E) where
  Adj
    | Sum.inl v, Sum.inr e | Sum.inr e, Sum.inl v => v ∈ H.inc e
    | _, _ => False
  symm := ⟨fun u w ↦ by cases u <;> cases w <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

/-- Definitional unfolding of `undirectedToBipartiteGraph`. -/
lemma undirectedToBipartiteGraph_def (H : MultiHypergraph V E) :
    undirectedToBipartiteGraph H =
      { Adj := fun u w ↦ match u, w with
          | Sum.inl v, Sum.inr e | Sum.inr e, Sum.inl v => v ∈ H.inc e
          | _, _ => False
        symm := ⟨fun u w ↦ by cases u <;> cases w <;> exact id⟩
        loopless := ⟨fun u ↦ by cases u <;> exact id⟩ } :=
  rfl

/-- Adjacency characterization of `undirectedToBipartiteGraph H` from vertex to edge. -/
@[simp, grind =]
theorem undirectedToBipartiteGraph_adj_inl_inr (H : MultiHypergraph V E) (v : V) (e : E) :
    (undirectedToBipartiteGraph H).Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ H.inc e :=
  Iff.rfl

/-- Adjacency characterization of `undirectedToBipartiteGraph H` from edge to vertex. -/
@[simp, grind =]
theorem undirectedToBipartiteGraph_adj_inr_inl (H : MultiHypergraph V E) (e : E) (v : V) :
    (undirectedToBipartiteGraph H).Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ H.inc e :=
  Iff.rfl

/-- `undirectedToBipartiteGraph H` is bipartite with parts `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteSimpleGraph_undirectedToBipartiteGraph (H : MultiHypergraph V E) :
    IsBipartiteSimpleGraph (undirectedToBipartiteGraph H) := by
  rw [isBipartiteSimpleGraph_iff]
  exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

section FiniteUndirected

variable [Fintype V] [Fintype E]

/-- A spanning undirected hypergraph on `(V, E)` is a `MultiHypergraph V E` whose vertex and
edge-index sets are all of `V` and `E`. -/
def IsSpanningMultiHypergraph (H : MultiHypergraph V E) : Prop :=
  H.verts = Finset.univ ∧ H.edges = Finset.univ

/-- Definitional unfolding of `IsSpanningMultiHypergraph`. -/
lemma isSpanningMultiHypergraph_def (H : MultiHypergraph V E) :
    IsSpanningMultiHypergraph H = (H.verts = Finset.univ ∧ H.edges = Finset.univ) :=
  rfl

/-- Characterization of `IsSpanningMultiHypergraph`. -/
@[simp, grind =]
theorem isSpanningMultiHypergraph_iff (H : MultiHypergraph V E) :
    IsSpanningMultiHypergraph H ↔ H.verts = Finset.univ ∧ H.edges = Finset.univ :=
  Iff.rfl

/-- Reconstruct a spanning `MultiHypergraph V E` from a bipartite simple graph on `V ⊕ E`. -/
noncomputable def bipartiteGraphToUndirected (G : SimpleGraph (V ⊕ E)) :
    MultiHypergraph V E where
  verts := Finset.univ
  edges := Finset.univ
  inc e :=
    @Finset.filter V (fun v ↦ G.Adj (Sum.inl v) (Sum.inr e)) (Classical.decPred _) Finset.univ
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Definitional unfolding of `bipartiteGraphToUndirected`. -/
lemma bipartiteGraphToUndirected_def (G : SimpleGraph (V ⊕ E)) :
    bipartiteGraphToUndirected G =
      ⟨Finset.univ, Finset.univ,
        fun e ↦ @Finset.filter V (fun v ↦ G.Adj (Sum.inl v) (Sum.inr e))
          (Classical.decPred _) Finset.univ,
        fun _ _ ↦ Finset.subset_univ _,
        fun _ h ↦ False.elim (h (Finset.mem_univ _))⟩ :=
  rfl

/-- Membership characterization for `(bipartiteGraphToUndirected G).inc e`. -/
@[simp, grind =]
theorem mem_bipartiteGraphToUndirected_inc (G : SimpleGraph (V ⊕ E)) (e : E) (v : V) :
    v ∈ (bipartiteGraphToUndirected G).inc e ↔ G.Adj (Sum.inl v) (Sum.inr e) := by
  simp [bipartiteGraphToUndirected]

/-- `bipartiteGraphToUndirected G` is always spanning on `(V, E)`. -/
theorem isSpanning_bipartiteGraphToUndirected (G : SimpleGraph (V ⊕ E)) :
    IsSpanningMultiHypergraph (bipartiteGraphToUndirected G) :=
  ⟨rfl, rfl⟩

/-- Explicit bijection between spanning undirected hypergraphs on `(V, E)` and bipartite simple
graphs on `V ⊕ E` with fixed parts `V` and `E`. -/
noncomputable def undirectedHypergraphEquivBipartiteGraph :
    { H : MultiHypergraph V E // IsSpanningMultiHypergraph H } ≃
      { G : SimpleGraph (V ⊕ E) // IsBipartiteSimpleGraph G } where
  toFun H := ⟨undirectedToBipartiteGraph H.1, isBipartiteSimpleGraph_undirectedToBipartiteGraph H.1⟩
  invFun G := ⟨bipartiteGraphToUndirected G.1, isSpanning_bipartiteGraphToUndirected G.1⟩
  left_inv H := by
    apply Subtype.ext
    rcases H with ⟨H, hV, hE⟩
    ext1
    · exact hV.symm
    · exact hE.symm
    · funext e
      ext v
      simp
  right_inv G := by
    apply Subtype.ext
    rcases G with ⟨G, hG⟩
    rw [isBipartiteSimpleGraph_iff] at hG
    ext u w
    cases u with
    | inl v₁ =>
      cases w with
      | inl v₂ => exact ⟨fun h ↦ False.elim h, fun h ↦ False.elim (hG.1 v₁ v₂ h)⟩
      | inr e₂ => simp
    | inr e₁ =>
      cases w with
      | inl v₂ => simp [G.adj_comm]
      | inr e₂ => exact ⟨fun h ↦ False.elim h, fun h ↦ False.elim (hG.2 e₁ e₂ h)⟩

/-- Forward evaluation of `undirectedHypergraphEquivBipartiteGraph`. -/
@[simp, grind =]
lemma undirectedHypergraphEquivBipartiteGraph_apply
    (H : { H : MultiHypergraph V E // IsSpanningMultiHypergraph H }) :
    (undirectedHypergraphEquivBipartiteGraph H).1 = undirectedToBipartiteGraph H.1 :=
  rfl

/-- Inverse evaluation of `undirectedHypergraphEquivBipartiteGraph`. -/
@[simp, grind =]
lemma undirectedHypergraphEquivBipartiteGraph_symm_apply
    (G : { G : SimpleGraph (V ⊕ E) // IsBipartiteSimpleGraph G }) :
    (undirectedHypergraphEquivBipartiteGraph.symm G).1 = bipartiteGraphToUndirected G.1 :=
  rfl

/-- For a spanning hypergraph `H`, `undirectedToBipartiteGraph H` is graph-isomorphic to
`H.leviGraph` via the canonical vertex/edge sum equivalence. -/
def undirectedToBipartiteGraph_iso_leviGraph {H : MultiHypergraph V E}
    (hH : IsSpanningMultiHypergraph H) :
    undirectedToBipartiteGraph H ≃g H.leviGraph where
  toFun
    | Sum.inl v => Sum.inl ⟨v, hH.1 ▸ Finset.mem_univ v⟩
    | Sum.inr e => Sum.inr ⟨e, hH.2 ▸ Finset.mem_univ e⟩
  invFun
    | Sum.inl v => Sum.inl v.1
    | Sum.inr e => Sum.inr e.1
  left_inv u := by cases u <;> rfl
  right_inv u := by cases u <;> rfl
  map_rel_iff' {u w} := by cases u <;> cases w <;> rfl

end FiniteUndirected

end UndirectedHypergraphs

/-! ### Directed Hypergraphs and Directed Bipartite Graphs -/

section DirectedHypergraphs

/-- A finite edge-indexed *directed hypergraph* over vertex type `V` and edge-index type `E`:
each hyperedge `e ∈ edges` carries a head vertex set `head e ⊆ verts` and a tail vertex set
`tail e ⊆ verts` whose union is the underlying hyperedge `head e ∪ tail e`. Head and tail need
not be disjoint, permitting self-loops (`v ∈ head e ∩ tail e`). -/
@[ext]
structure DirectedHypergraph (V E : Type*) where
  /-- The finite vertex set of the directed hypergraph. -/
  verts : Finset V
  /-- The finite edge-index set of the directed hypergraph. -/
  edges : Finset E
  /-- The head vertex set `e_j^h` of each hyperedge `e_j`. -/
  head : E → Finset V
  /-- The tail vertex set `e_j^t` of each hyperedge `e_j`. -/
  tail : E → Finset V
  /-- Every active hyperedge's head is contained in `verts`. -/
  head_subset_verts : ∀ ⦃e⦄, e ∈ edges → head e ⊆ verts
  /-- Every active hyperedge's tail is contained in `verts`. -/
  tail_subset_verts : ∀ ⦃e⦄, e ∈ edges → tail e ⊆ verts
  /-- Inactive edge indices have empty head. -/
  head_eq_empty_of_notMem : ∀ ⦃e⦄, e ∉ edges → head e = ∅
  /-- Inactive edge indices have empty tail. -/
  tail_eq_empty_of_notMem : ∀ ⦃e⦄, e ∉ edges → tail e = ∅

namespace DirectedHypergraph

section Basic

variable {V E : Type*}

/-- The empty directed hypergraph on `(V, E)`. -/
def empty : DirectedHypergraph V E where
  verts := ∅
  edges := ∅
  head := fun _ ↦ ∅
  tail := fun _ ↦ ∅
  head_subset_verts _ h := False.elim (Finset.notMem_empty _ h)
  tail_subset_verts _ h := False.elim (Finset.notMem_empty _ h)
  head_eq_empty_of_notMem _ _ := rfl
  tail_eq_empty_of_notMem _ _ := rfl

/-- Definitional unfolding of `DirectedHypergraph.empty`. -/
lemma empty_def :
    (empty : DirectedHypergraph V E) =
      ⟨∅, ∅, fun _ ↦ ∅, fun _ ↦ ∅,
        fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ :=
  rfl

/-- Underlying undirected `MultiHypergraph V E` obtained by forgetting direction (`inc e = head e ∪
tail e`). -/
def toMultiHypergraph [DecidableEq V] (H : DirectedHypergraph V E) : MultiHypergraph V E where
  verts := H.verts
  edges := H.edges
  inc e := H.head e ∪ H.tail e
  inc_subset_verts e he := Finset.union_subset (H.head_subset_verts he) (H.tail_subset_verts he)
  inc_eq_empty_of_notMem e he := by
    rw [H.head_eq_empty_of_notMem he, H.tail_eq_empty_of_notMem he, Finset.empty_union]

/-- Definitional unfolding of `H.toMultiHypergraph`. -/
lemma toMultiHypergraph_def [DecidableEq V] (H : DirectedHypergraph V E) :
    H.toMultiHypergraph =
      ⟨H.verts, H.edges, fun e ↦ H.head e ∪ H.tail e,
        fun _ he ↦ Finset.union_subset (H.head_subset_verts he) (H.tail_subset_verts he),
        fun _ he ↦ by
          rw [H.head_eq_empty_of_notMem he, H.tail_eq_empty_of_notMem he, Finset.empty_union]⟩ :=
  rfl

/-- Incidence in `H.toMultiHypergraph` is `H.head e ∪ H.tail e`. -/
@[simp, grind =]
theorem toMultiHypergraph_inc [DecidableEq V] (H : DirectedHypergraph V E) (e : E) :
    H.toMultiHypergraph.inc e = H.head e ∪ H.tail e :=
  rfl

/-- Every head vertex belongs to the underlying undirected hyperedge. -/
theorem head_subset_toMultiHypergraph_inc [DecidableEq V] (H : DirectedHypergraph V E) (e : E) :
    H.head e ⊆ H.toMultiHypergraph.inc e :=
  Finset.subset_union_left

/-- Every tail vertex belongs to the underlying undirected hyperedge. -/
theorem tail_subset_toMultiHypergraph_inc [DecidableEq V] (H : DirectedHypergraph V E) (e : E) :
    H.tail e ⊆ H.toMultiHypergraph.inc e :=
  Finset.subset_union_right

/-- A hyperedge `e` is a *B-hyperedge* (backward hyperedge in the sense of Gallo et al.) if its
head has cardinality `1`. -/
def IsBHyperedge (H : DirectedHypergraph V E) (e : E) : Prop :=
  #(H.head e) = 1

/-- Definitional unfolding of `IsBHyperedge`. -/
lemma isBHyperedge_def (H : DirectedHypergraph V E) (e : E) :
    H.IsBHyperedge e = (#(H.head e) = 1) :=
  rfl

/-- A directed hypergraph `H` is a *B-network* if every active hyperedge `e ∈ H.edges` is a
B-hyperedge (`#(H.head e) = 1`). -/
def IsBNetwork (H : DirectedHypergraph V E) : Prop :=
  ∀ e ∈ H.edges, H.IsBHyperedge e

/-- Definitional unfolding of `IsBNetwork`. -/
lemma isBNetwork_def (H : DirectedHypergraph V E) :
    H.IsBNetwork = ∀ e ∈ H.edges, H.IsBHyperedge e :=
  rfl

/-- Characterization of `IsBNetwork`. -/
@[simp, grind =]
theorem isBNetwork_iff (H : DirectedHypergraph V E) :
    H.IsBNetwork ↔ ∀ e ∈ H.edges, #(H.head e) = 1 :=
  Iff.rfl

/-- The *directed Levi bipartite graph* of `H` on `H.verts ⊕ H.edges`, with directed arcs
`Sum.inl v → Sum.inr e` when `v ∈ H.tail e` and `Sum.inr e → Sum.inl v` when `v ∈ H.head e`. -/
def leviDigraph (H : DirectedHypergraph V E) : Digraph (H.verts ⊕ H.edges) where
  Adj
    | Sum.inl v, Sum.inr e => (v : V) ∈ H.tail (e : E)
    | Sum.inr e, Sum.inl v => (v : V) ∈ H.head (e : E)
    | _, _ => False

/-- Definitional unfolding of `DirectedHypergraph.leviDigraph`. -/
lemma leviDigraph_def (H : DirectedHypergraph V E) :
    H.leviDigraph =
      { Adj := fun u w ↦ match u, w with
          | Sum.inl v, Sum.inr e => (v : V) ∈ H.tail (e : E)
          | Sum.inr e, Sum.inl v => (v : V) ∈ H.head (e : E)
          | _, _ => False } :=
  rfl

/-- Adjacency in `H.leviDigraph` from a vertex to an edge is tail membership. -/
@[simp, grind =]
theorem leviDigraph_adj_inl_inr (H : DirectedHypergraph V E) (v : H.verts) (e : H.edges) :
    H.leviDigraph.Adj (Sum.inl v) (Sum.inr e) ↔ (v : V) ∈ H.tail (e : E) :=
  Iff.rfl

/-- Adjacency in `H.leviDigraph` from an edge to a vertex is head membership. -/
@[simp, grind =]
theorem leviDigraph_adj_inr_inl (H : DirectedHypergraph V E) (e : H.edges) (v : H.verts) :
    H.leviDigraph.Adj (Sum.inr e) (Sum.inl v) ↔ (v : V) ∈ H.head (e : E) :=
  Iff.rfl

/-- A vertex `v` lies in both `H.head e` and `H.tail e` if and only if `(inl v, inr e)` forms a
directed `2`-cycle in `H.leviDigraph`. -/
theorem leviDigraph_twoCycle_iff_mem_head_inter_tail [DecidableEq V] (H : DirectedHypergraph V E)
    (v : H.verts) (e : H.edges) :
    (H.leviDigraph.Adj (Sum.inl v) (Sum.inr e) ∧ H.leviDigraph.Adj (Sum.inr e) (Sum.inl v)) ↔
      (v : V) ∈ H.head (e : E) ∩ H.tail (e : E) := by
  simp only [leviDigraph_adj_inl_inr, leviDigraph_adj_inr_inl, Finset.mem_inter, and_comm]

end Basic

end DirectedHypergraph

/-- Predicate on `Digraph (V ⊕ E)` asserting that `D` is a directed bipartite graph between
`V` and `E` (no arcs inside `Sum.inl` and no arcs inside `Sum.inr`). -/
def IsBipartiteDigraph {V E : Type*} (D : Digraph (V ⊕ E)) : Prop :=
  ∀ u w : V ⊕ E, D.Adj u w → (u.isLeft ∧ w.isRight) ∨ (u.isRight ∧ w.isLeft)

/-- Definitional unfolding of `IsBipartiteDigraph`. -/
lemma isBipartiteDigraph_def {V E : Type*} (D : Digraph (V ⊕ E)) :
    IsBipartiteDigraph D =
      ∀ u w : V ⊕ E, D.Adj u w → (u.isLeft ∧ w.isRight) ∨ (u.isRight ∧ w.isLeft) :=
  rfl

/-- A digraph on `V ⊕ E` is bipartite if and only if there are no arcs within `V` and no arcs
within `E`. -/
@[simp, grind =]
theorem isBipartiteDigraph_iff {V E : Type*} (D : Digraph (V ⊕ E)) :
    IsBipartiteDigraph D ↔
      (∀ v₁ v₂ : V, ¬ D.Adj (Sum.inl v₁) (Sum.inl v₂)) ∧
        (∀ e₁ e₂ : E, ¬ D.Adj (Sum.inr e₁) (Sum.inr e₂)) := by
  constructor
  · intro h
    exact ⟨fun v₁ v₂ hadj ↦ by cases h _ _ hadj <;> simp_all,
      fun e₁ e₂ hadj ↦ by cases h _ _ hadj <;> simp_all⟩
  · rintro ⟨hL, hR⟩ u w hadj
    cases u with
    | inl v₁ =>
      cases w with
      | inl v₂ => exact False.elim (hL v₁ v₂ hadj)
      | inr e₂ => exact Or.inl ⟨rfl, rfl⟩
    | inr e₁ =>
      cases w with
      | inl v₂ => exact Or.inr ⟨rfl, rfl⟩
      | inr e₂ => exact False.elim (hR e₁ e₂ hadj)

/-- Every `DirectedHypergraph.leviDigraph` is a directed bipartite graph. -/
theorem DirectedHypergraph.isBipartiteDigraph_leviDigraph {V E : Type*}
    (H : DirectedHypergraph V E) : IsBipartiteDigraph H.leviDigraph := by
  rw [isBipartiteDigraph_iff]
  exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- Convert a directed hypergraph `H` on `(V, E)` to a directed bipartite graph on `V ⊕ E`. -/
def directedToBipartiteDigraph {V E : Type*} (H : DirectedHypergraph V E) : Digraph (V ⊕ E) where
  Adj
    | Sum.inl v, Sum.inr e => v ∈ H.tail e
    | Sum.inr e, Sum.inl v => v ∈ H.head e
    | _, _ => False

/-- `directedToBipartiteDigraph H` is always a directed bipartite graph. -/
theorem isBipartiteDigraph_directedToBipartiteDigraph {V E : Type*} (H : DirectedHypergraph V E) :
    IsBipartiteDigraph (directedToBipartiteDigraph H) := by
  rw [isBipartiteDigraph_iff]
  exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- Adjacency in `directedToBipartiteDigraph H` from vertex to edge. -/
@[simp, grind =]
theorem directedToBipartiteDigraph_adj_inl_inr {V E : Type*} (H : DirectedHypergraph V E)
    (v : V) (e : E) :
    (directedToBipartiteDigraph H).Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ H.tail e :=
  Iff.rfl

/-- Adjacency in `directedToBipartiteDigraph H` from edge to vertex. -/
@[simp, grind =]
theorem directedToBipartiteDigraph_adj_inr_inl {V E : Type*} (H : DirectedHypergraph V E)
    (e : E) (v : V) :
    (directedToBipartiteDigraph H).Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ H.head e :=
  Iff.rfl

/-- In the bipartite digraph of a directed hypergraph, a `2`-cycle between `v` and `e`
occurs if and only if `v ∈ H.head e ∩ H.tail e`. -/
theorem directedToBipartiteDigraph_twoCycle_iff {V E : Type*} [DecidableEq V]
    (H : DirectedHypergraph V E) (v : V) (e : E) :
    ((directedToBipartiteDigraph H).Adj (Sum.inl v) (Sum.inr e) ∧
        (directedToBipartiteDigraph H).Adj (Sum.inr e) (Sum.inl v)) ↔
      v ∈ H.head e ∩ H.tail e := by
  simp [Finset.mem_inter, and_comm]

section SpanningDirectedBijection

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Predicate asserting that a `DirectedHypergraph V E` spans all of `V` and `E`. -/
def IsSpanningDirectedHypergraph (H : DirectedHypergraph V E) : Prop :=
  H.verts = Finset.univ ∧ H.edges = Finset.univ

/-- Definitional unfolding of `IsSpanningDirectedHypergraph`. -/
lemma isSpanningDirectedHypergraph_def (H : DirectedHypergraph V E) :
    IsSpanningDirectedHypergraph H = (H.verts = Finset.univ ∧ H.edges = Finset.univ) :=
  rfl

/-- Characterization of `IsSpanningDirectedHypergraph`. -/
@[simp, grind =]
theorem isSpanningDirectedHypergraph_iff (H : DirectedHypergraph V E) :
    IsSpanningDirectedHypergraph H ↔ H.verts = Finset.univ ∧ H.edges = Finset.univ :=
  Iff.rfl

/-- Reconstruct a spanning `DirectedHypergraph V E` from a directed bipartite graph on `V ⊕ E`. -/
noncomputable def bipartiteDigraphToDirected (D : Digraph (V ⊕ E)) :
    DirectedHypergraph V E where
  verts := Finset.univ
  edges := Finset.univ
  head e := @Finset.filter V (fun v ↦ D.Adj (Sum.inr e) (Sum.inl v))
    (Classical.decPred _) Finset.univ
  tail e := @Finset.filter V (fun v ↦ D.Adj (Sum.inl v) (Sum.inr e))
    (Classical.decPred _) Finset.univ
  head_subset_verts _ _ := Finset.subset_univ _
  tail_subset_verts _ _ := Finset.subset_univ _
  head_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))
  tail_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Definitional unfolding of `bipartiteDigraphToDirected`. -/
lemma bipartiteDigraphToDirected_def (D : Digraph (V ⊕ E)) :
    bipartiteDigraphToDirected D =
      ⟨Finset.univ, Finset.univ,
        fun e ↦ @Finset.filter V (fun v ↦ D.Adj (Sum.inr e) (Sum.inl v))
          (Classical.decPred _) Finset.univ,
        fun e ↦ @Finset.filter V (fun v ↦ D.Adj (Sum.inl v) (Sum.inr e))
          (Classical.decPred _) Finset.univ,
        fun _ _ ↦ Finset.subset_univ _,
        fun _ _ ↦ Finset.subset_univ _,
        fun _ h ↦ False.elim (h (Finset.mem_univ _)),
        fun _ h ↦ False.elim (h (Finset.mem_univ _))⟩ :=
  rfl

/-- Head membership in `bipartiteDigraphToDirected D`. -/
@[simp, grind =]
theorem mem_bipartiteDigraphToDirected_head (D : Digraph (V ⊕ E)) (e : E) (v : V) :
    v ∈ (bipartiteDigraphToDirected D).head e ↔ D.Adj (Sum.inr e) (Sum.inl v) := by
  simp [bipartiteDigraphToDirected]

/-- Tail membership in `bipartiteDigraphToDirected D`. -/
@[simp, grind =]
theorem mem_bipartiteDigraphToDirected_tail (D : Digraph (V ⊕ E)) (e : E) (v : V) :
    v ∈ (bipartiteDigraphToDirected D).tail e ↔ D.Adj (Sum.inl v) (Sum.inr e) := by
  simp [bipartiteDigraphToDirected]

/-- `bipartiteDigraphToDirected D` is always spanning. -/
theorem isSpanning_bipartiteDigraphToDirected (D : Digraph (V ⊕ E)) :
    IsSpanningDirectedHypergraph (bipartiteDigraphToDirected D) :=
  ⟨rfl, rfl⟩

/-- Explicit bijection between spanning directed hypergraphs on `(V, E)` and directed bipartite
graphs on `V ⊕ E` (Section 3.1). -/
noncomputable def directedHypergraphEquivBipartiteDigraph :
    { H : DirectedHypergraph V E // IsSpanningDirectedHypergraph H } ≃
      { D : Digraph (V ⊕ E) // IsBipartiteDigraph D } where
  toFun H := ⟨directedToBipartiteDigraph H.1, isBipartiteDigraph_directedToBipartiteDigraph H.1⟩
  invFun D := ⟨bipartiteDigraphToDirected D.1, isSpanning_bipartiteDigraphToDirected D.1⟩
  left_inv H := by
    apply Subtype.ext
    rcases H with ⟨H, hV, hE⟩
    ext1
    · exact hV.symm
    · exact hE.symm
    · funext e; ext v; simp
    · funext e; ext v; simp
  right_inv D := by
    apply Subtype.ext
    rcases D with ⟨D, hD⟩
    rw [isBipartiteDigraph_iff] at hD
    ext u w
    cases u with
    | inl v₁ =>
      cases w with
      | inl v₂ => exact ⟨fun h ↦ False.elim h, fun h ↦ False.elim (hD.1 v₁ v₂ h)⟩
      | inr e₂ => simp
    | inr e₁ =>
      cases w with
      | inl v₂ => simp
      | inr e₂ => exact ⟨fun h ↦ False.elim h, fun h ↦ False.elim (hD.2 e₁ e₂ h)⟩

/-- Forward evaluation of `directedHypergraphEquivBipartiteDigraph`. -/
@[simp, grind =]
lemma directedHypergraphEquivBipartiteDigraph_apply
    (H : { H : DirectedHypergraph V E // IsSpanningDirectedHypergraph H }) :
    (directedHypergraphEquivBipartiteDigraph H).1 = directedToBipartiteDigraph H.1 :=
  rfl

/-- Inverse evaluation of `directedHypergraphEquivBipartiteDigraph`. -/
@[simp, grind =]
lemma directedHypergraphEquivBipartiteDigraph_symm_apply
    (D : { D : Digraph (V ⊕ E) // IsBipartiteDigraph D }) :
    (directedHypergraphEquivBipartiteDigraph.symm D).1 = bipartiteDigraphToDirected D.1 :=
  rfl

/-- For a spanning directed hypergraph `H`, `directedToBipartiteDigraph H` is digraph-isomorphic to
`H.leviDigraph`. -/
def directedToBipartiteDigraph_iso_leviDigraph {H : DirectedHypergraph V E}
    (hH : IsSpanningDirectedHypergraph H) :
    (directedToBipartiteDigraph H).Iso H.leviDigraph where
  toFun
    | Sum.inl v => Sum.inl ⟨v, hH.1 ▸ Finset.mem_univ v⟩
    | Sum.inr e => Sum.inr ⟨e, hH.2 ▸ Finset.mem_univ e⟩
  invFun
    | Sum.inl v => Sum.inl v.1
    | Sum.inr e => Sum.inr e.1
  left_inv u := by cases u <;> rfl
  right_inv u := by cases u <;> rfl
  map_rel_iff' {u w} := by cases u <;> cases w <;> rfl

end SpanningDirectedBijection

section DigraphToHypergraph

/-- View a finite digraph `G : Digraph V` as a directed hypergraph on `(V, G.arcSet)` where each
arc `a = (u, v)` has tail `{u}` and head `{v}`. -/
noncomputable def digraphToDirectedHypergraph {V : Type*} [Fintype V]
    (G : Digraph V) : DirectedHypergraph V G.arcSet where
  verts := Finset.univ
  edges := @Finset.univ G.arcSet (@Subtype.fintype _ _ (Classical.decPred _) inferInstance)
  head a := {a.1.2}
  tail a := {a.1.1}
  head_subset_verts _ _ := Finset.subset_univ _
  tail_subset_verts _ _ := Finset.subset_univ _
  head_eq_empty_of_notMem _ h := by
    exfalso
    exact h (@Finset.mem_univ G.arcSet (@Subtype.fintype _ _ (Classical.decPred _) inferInstance) _)
  tail_eq_empty_of_notMem _ h := by
    exfalso
    exact h (@Finset.mem_univ G.arcSet (@Subtype.fintype _ _ (Classical.decPred _) inferInstance) _)

/-- Definitional unfolding of `digraphToDirectedHypergraph`. -/
lemma digraphToDirectedHypergraph_def {V : Type*} [Fintype V] (G : Digraph V) :
    digraphToDirectedHypergraph G =
      { verts := Finset.univ
        edges :=
          @Finset.univ G.arcSet (@Subtype.fintype _ _ (Classical.decPred _) inferInstance)
        head := fun a ↦ {a.1.2}
        tail := fun a ↦ {a.1.1}
        head_subset_verts := fun _ _ ↦ Finset.subset_univ _
        tail_subset_verts := fun _ _ ↦ Finset.subset_univ _
        head_eq_empty_of_notMem := fun _ h ↦ by
          exfalso
          exact h
            (@Finset.mem_univ G.arcSet (@Subtype.fintype _ _ (Classical.decPred _) inferInstance) _)
        tail_eq_empty_of_notMem := fun _ h ↦ by
          exfalso
          exact h
            (@Finset.mem_univ G.arcSet
              (@Subtype.fintype _ _ (Classical.decPred _) inferInstance) _) } :=
  rfl

/-- Vertex set of `digraphToDirectedHypergraph G`. -/
@[simp, grind =]
theorem digraphToDirectedHypergraph_verts {V : Type*} [Fintype V] (G : Digraph V) :
    (digraphToDirectedHypergraph G).verts = Finset.univ :=
  rfl

/-- Edge set of `digraphToDirectedHypergraph G`. -/
@[simp, grind =]
theorem digraphToDirectedHypergraph_edges {V : Type*} [Fintype V] (G : Digraph V) :
    (digraphToDirectedHypergraph G).edges =
      @Finset.univ G.arcSet (@Subtype.fintype _ _ (Classical.decPred _) inferInstance) :=
  rfl

/-- Head set of an arc in `digraphToDirectedHypergraph G`. -/
@[simp, grind =]
theorem digraphToDirectedHypergraph_head {V : Type*} [Fintype V] (G : Digraph V)
    (a : G.arcSet) :
    (digraphToDirectedHypergraph G).head a = {a.1.2} :=
  rfl

/-- Tail set of an arc in `digraphToDirectedHypergraph G`. -/
@[simp, grind =]
theorem digraphToDirectedHypergraph_tail {V : Type*} [Fintype V] (G : Digraph V)
    (a : G.arcSet) :
    (digraphToDirectedHypergraph G).tail a = {a.1.1} :=
  rfl

/-- Every arc in `digraphToDirectedHypergraph G` has a singleton head, so it is a B-network. -/
theorem isBNetwork_digraphToDirectedHypergraph {V : Type*} [Fintype V]
    (G : Digraph V) : (digraphToDirectedHypergraph G).IsBNetwork := by
  intro a _
  simp [DirectedHypergraph.IsBHyperedge, digraphToDirectedHypergraph]

/-- Every non-loop arc `(u, v)` (`u ≠ v`) in `digraphToDirectedHypergraph G` has underlying
hyperedge cardinality `2` (a `2`-uniform directed hypergraph on loopless digraphs). -/
theorem card_inc_digraphToDirectedHypergraph_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) {a : G.arcSet} (hne : a.1.1 ≠ a.1.2) :
    #((digraphToDirectedHypergraph G).toMultiHypergraph.inc a) = 2 := by
  simp only [DirectedHypergraph.toMultiHypergraph_inc, digraphToDirectedHypergraph]
  exact Finset.card_pair hne.symm

/-- A self-loop `(v, v)` in `G` appears in `head a ∩ tail a`, giving a `2`-cycle in the bipartite
digraph representation. -/
theorem selfLoop_mem_head_inter_tail {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (a : G.arcSet) (hloop : a.1.1 = a.1.2) :
    a.1.1 ∈ (digraphToDirectedHypergraph G).head a ∩
      (digraphToDirectedHypergraph G).tail a := by
  simp [digraphToDirectedHypergraph, hloop]

end DigraphToHypergraph

end DirectedHypergraphs

/-! ### Degree-Regular Directed Bipartite Graphs (Definition 3 & Cardinality Laws) -/

section DirectedBipartiteRegular

variable {V E : Type*} [Fintype V] [Fintype E]

/-- A directed bipartite graph `D : Digraph (V ⊕ E)` is `(k, l, 1)`-regular if `D` is bipartite
between `V` and `E`, every `v : V` has in-degree `k`, and every `e : E` has in-degree `l` and
out-degree `1`. Definition 3 is the `l = 1` case; Definition 6 generalizes to `l ≥ 1`. -/
def IsDirectedBipartiteNetworkGraph (D : Digraph (V ⊕ E)) (k l : ℕ) : Prop :=
  IsBipartiteDigraph D ∧
    (∀ v : V, D.inDegree (Sum.inl v) = k) ∧
    (∀ e : E, D.inDegree (Sum.inr e) = l ∧ D.outDegree (Sum.inr e) = 1)

/-- Definitional unfolding of `IsDirectedBipartiteNetworkGraph`. -/
lemma isDirectedBipartiteNetworkGraph_def (D : Digraph (V ⊕ E)) (k l : ℕ) :
    IsDirectedBipartiteNetworkGraph D k l =
      (IsBipartiteDigraph D ∧
        (∀ v : V, D.inDegree (Sum.inl v) = k) ∧
        (∀ e : E, D.inDegree (Sum.inr e) = l ∧ D.outDegree (Sum.inr e) = 1)) :=
  rfl

/-- Characterization of `IsDirectedBipartiteNetworkGraph`. -/
@[simp, grind =]
theorem isDirectedBipartiteNetworkGraph_iff (D : Digraph (V ⊕ E)) (k l : ℕ) :
    IsDirectedBipartiteNetworkGraph D k l ↔
      IsBipartiteDigraph D ∧
        (∀ v : V, D.inDegree (Sum.inl v) = k) ∧
        (∀ e : E, D.inDegree (Sum.inr e) = l ∧ D.outDegree (Sum.inr e) = 1) :=
  Iff.rfl

private lemma outDegree_inr_eq_card_filter {D : Digraph (V ⊕ E)} (hD : IsBipartiteDigraph D)
    (e : E) :
    D.outDegree (Sum.inr e) =
      @Finset.card V (@Finset.filter V (fun v ↦ D.Adj (Sum.inr e) (Sum.inl v))
        (Classical.decPred _) Finset.univ) := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  rw [isBipartiteDigraph_iff] at hD
  refine Finset.card_bij (fun w hw ↦ ?_) ?_ ?_ ?_
  · rcases w with v | e'
    · exact v
    · exfalso
      exact hD.2 e e' (Finset.mem_filter.mp hw).2
  · intro w hw
    rcases w with v | e'
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw
    · exfalso
      exact hD.2 e e' (Finset.mem_filter.mp hw).2
  · intro w₁ hw₁ w₂ hw₂ heq
    rcases w₁ with v₁ | e₁
    · rcases w₂ with v₂ | e₂
      · exact congrArg Sum.inl heq
      · exfalso; exact hD.2 e e₂ (Finset.mem_filter.mp hw₂).2
    · exfalso; exact hD.2 e e₁ (Finset.mem_filter.mp hw₁).2
  · intro v hv
    refine ⟨Sum.inl v, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv

private lemma inDegree_inl_eq_card_filter {D : Digraph (V ⊕ E)} (hD : IsBipartiteDigraph D)
    (v : V) :
    D.inDegree (Sum.inl v) =
      @Finset.card E (@Finset.filter E (fun e ↦ D.Adj (Sum.inr e) (Sum.inl v))
        (Classical.decPred _) Finset.univ) := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  rw [isBipartiteDigraph_iff] at hD
  refine Finset.card_bij (fun w hw ↦ ?_) ?_ ?_ ?_
  · rcases w with v' | e
    · exfalso
      exact hD.1 v' v (Finset.mem_filter.mp hw).2
    · exact e
  · intro w hw
    rcases w with v' | e
    · exfalso
      exact hD.1 v' v (Finset.mem_filter.mp hw).2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw
  · intro w₁ hw₁ w₂ hw₂ heq
    rcases w₁ with v₁ | e₁
    · exfalso; exact hD.1 v₁ v (Finset.mem_filter.mp hw₁).2
    · rcases w₂ with v₂ | e₂
      · exfalso; exact hD.1 v₂ v (Finset.mem_filter.mp hw₂).2
      · exact congrArg Sum.inr heq
  · intro e he
    refine ⟨Sum.inr e, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he

/-- Double-counting across the bipartition: in any directed bipartite graph on `V ⊕ E`, the sum of
out-degrees over `E` equals the sum of in-degrees over `V`. -/
theorem sum_outDegree_inr_eq_sum_inDegree_inl {D : Digraph (V ⊕ E)} (hD : IsBipartiteDigraph D) :
    ∑ e : E, D.outDegree (Sum.inr e) = ∑ v : V, D.inDegree (Sum.inl v) := by
  classical
  simp_rw [outDegree_inr_eq_card_filter hD, inDegree_inl_eq_card_filter hD]
  exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun e v ↦ D.Adj (Sum.inr e) (Sum.inl v))

/-- In any `(k, l, 1)`-regular directed bipartite network graph, `|E| = k * |V|` (so `m = nk`
holds by construction, as noted in Definition 3 and Section 5). -/
theorem IsDirectedBipartiteNetworkGraph.card_edge_eq_mul {D : Digraph (V ⊕ E)} {k l : ℕ}
    (h : IsDirectedBipartiteNetworkGraph D k l) :
    Fintype.card E = k * Fintype.card V := by
  have hsum := sum_outDegree_inr_eq_sum_inDegree_inl h.1
  have hL : ∑ _e : E, D.outDegree (Sum.inr _e) = Fintype.card E := by
    calc
      ∑ e : E, D.outDegree (Sum.inr e) = ∑ _e : E, 1 := by
        refine Finset.sum_congr rfl fun e _ ↦ (h.2.2 e).2
      _ = Fintype.card E := by simp
  have hR : ∑ v : V, D.inDegree (Sum.inl v) = k * Fintype.card V := by
    calc
      ∑ v : V, D.inDegree (Sum.inl v) = ∑ _v : V, k := by
        refine Finset.sum_congr rfl fun v _ ↦ h.2.1 v
      _ = Fintype.card V * k := by simp
      _ = k * Fintype.card V := mul_comm _ _
  exact hL.symm.trans (hsum.trans hR)

/-- The total number of vertices in `V ⊕ E` for a `(k, l, 1)`-regular directed bipartite graph is
`(k + 1) * |V|`. -/
theorem IsDirectedBipartiteNetworkGraph.card_sum_eq {D : Digraph (V ⊕ E)} {k l : ℕ}
    (h : IsDirectedBipartiteNetworkGraph D k l) :
    Fintype.card (V ⊕ E) = (k + 1) * Fintype.card V := by
  rw [Fintype.card_sum, h.card_edge_eq_mul]
  ring

/-- When `k = 1`, the vertex and hyperedge parts have equal cardinality `|E| = |V|` (50% each). -/
theorem IsDirectedBipartiteNetworkGraph.card_edge_eq_card_vert_of_k_one {D : Digraph (V ⊕ E)}
    {l : ℕ} (h : IsDirectedBipartiteNetworkGraph D 1 l) :
    Fintype.card E = Fintype.card V := by
  simpa using h.card_edge_eq_mul

end DirectedBipartiteRegular

end Papers.arxiv_2408_17388
