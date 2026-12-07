module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Caputi, Carlo Collari, Sabino Di
   Trani, "Multipath matroids, digraph colourings, and the Tutte polynomial", arXiv:2409.14528,
   https://arxiv.org/abs/2409.14528, DOI: https://doi.org/10.1016/j.disc.2026.115320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.MatrixTree.Directed

/-!
# Core Definitions for Multipath Matroids, Digraphs, Dynamical Regions, and Flowing Colourings

This module defines the foundational digraph, multipath, poset, avoiding-subgraph, dynamical-region,
and flowing-colouring carriers for the formalization of Luigi Caputi, Carlo Collari, and Sabino
Di Trani, *Multipath matroids, digraph colourings, and the Tutte polynomial* (`arXiv:2409.14528v1`,
*Discrete Mathematics*, 2026), Sections 1, 3, 4, and 5.

All declarations live strictly inside `namespace Papers.arxiv_2409_14528`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set
open scoped Graph

/-! ### 1. Finite Simple-Arc Directed Graphs (Loops with Multiplicity Allowed) -/

/-- A finite directed graph on ambient vertex type `V` and edge type `E`, wrapping
`DirectedMultigraph V E`, with finite `vertexSet` and `edgeSet` and at most one directed edge from
`v` to `w` whenever `v ≠ w` (multiple loops at the same vertex are allowed). -/
structure MPDigraph (V : Type*) (E : Type*) where
  /-- Underlying directed multigraph providing `src` and `tgt` incidence maps. -/
  toMultigraph : DirectedMultigraph V E
  /-- Finite set of vertices of the digraph. -/
  vertexSet : Set V
  /-- Finite set of edges of the digraph. -/
  edgeSet : Set E
  /-- Finiteness of the vertex set. -/
  vertexSet_finite : vertexSet.Finite
  /-- Finiteness of the edge set. -/
  edgeSet_finite : edgeSet.Finite
  /-- Source vertices of edges belong to `vertexSet`. -/
  src_mem : ∀ {e}, e ∈ edgeSet → toMultigraph.src e ∈ vertexSet
  /-- Target vertices of edges belong to `vertexSet`. -/
  tgt_mem : ∀ {e}, e ∈ edgeSet → toMultigraph.tgt e ∈ vertexSet
  /-- Uniqueness of non-loop directed edges between distinct vertices `v ≠ w`. -/
  simple_nonloop : ∀ {e₁ e₂}, e₁ ∈ edgeSet → e₂ ∈ edgeSet →
    toMultigraph.src e₁ = toMultigraph.src e₂ →
    toMultigraph.tgt e₁ = toMultigraph.tgt e₂ →
    toMultigraph.src e₁ ≠ toMultigraph.tgt e₁ → e₁ = e₂

namespace MPDigraph

section Basic

variable {V E : Type*}

/-- Extensionality for `MPDigraph` sharing the underlying `toMultigraph`, `vertexSet`, and
`edgeSet`. -/
@[ext]
theorem ext {G₁ G₂ : MPDigraph V E} (hM : G₁.toMultigraph = G₂.toMultigraph)
    (hV : G₁.vertexSet = G₂.vertexSet) (hE : G₁.edgeSet = G₂.edgeSet) : G₁ = G₂ := by
  cases G₁; cases G₂; simp only [mk.injEq]; exact ⟨hM, hV, hE⟩

/-- Source vertex of an edge `e` in `G`. -/
abbrev src (G : MPDigraph V E) (e : E) : V := G.toMultigraph.src e

/-- Target vertex of an edge `e` in `G`. -/
abbrev tgt (G : MPDigraph V E) (e : E) : V := G.toMultigraph.tgt e

/-- Definitional expansion of `MPDigraph.src`. -/
theorem src_def (G : MPDigraph V E) (e : E) : G.src e = G.toMultigraph.src e := rfl

/-- Definitional expansion of `MPDigraph.tgt`. -/
theorem tgt_def (G : MPDigraph V E) (e : E) : G.tgt e = G.toMultigraph.tgt e := rfl

@[simp]
theorem src_mk (M : DirectedMultigraph V E) (vs : Set V) (es : Set E)
    (hv he hs ht hsn) (e : E) :
    (⟨M, vs, es, hv, he, hs, ht, hsn⟩ : MPDigraph V E).src e = M.src e := rfl

@[simp]
theorem tgt_mk (M : DirectedMultigraph V E) (vs : Set V) (es : Set E)
    (hv he hs ht hsn) (e : E) :
    (⟨M, vs, es, hv, he, hs, ht, hsn⟩ : MPDigraph V E).tgt e = M.tgt e := rfl

/-- An edge `e ∈ E(G)` is a loop if its source and target coincide. -/
@[expose] def IsLoopEdge (G : MPDigraph V E) (e : E) : Prop :=
  e ∈ G.edgeSet ∧ G.src e = G.tgt e

/-- Expansion of `MPDigraph.IsLoopEdge`. -/
theorem isLoopEdge_def (G : MPDigraph V E) (e : E) :
    G.IsLoopEdge e ↔ e ∈ G.edgeSet ∧ G.src e = G.tgt e := by
  cases G; exact Iff.rfl

/-- A digraph is loopless if no edge of `G` is a loop. -/
@[expose] def Loopless (G : MPDigraph V E) : Prop :=
  ∀ e ∈ G.edgeSet, G.src e ≠ G.tgt e

/-- Expansion of `MPDigraph.Loopless`. -/
theorem loopless_def (G : MPDigraph V E) :
    G.Loopless ↔ ∀ e ∈ G.edgeSet, G.src e ≠ G.tgt e := by
  cases G; exact Iff.rfl

/-- Predicate expressing that `(v, w)` is a non-loop directed arc in `G`. -/
@[expose] def HasArc (G : MPDigraph V E) (v w : V) : Prop :=
  v ≠ w ∧ ∃ e ∈ G.edgeSet, G.src e = v ∧ G.tgt e = w

/-- Expansion of `MPDigraph.HasArc`. -/
theorem hasArc_def (G : MPDigraph V E) (v w : V) :
    G.HasArc v w ↔ v ≠ w ∧ ∃ e ∈ G.edgeSet, G.src e = v ∧ G.tgt e = w := by
  cases G; exact Iff.rfl

/-- Predicate expressing that edge `e ∈ E(G)` is incident to vertex `v`. -/
@[expose] def Inc (G : MPDigraph V E) (e : E) (v : V) : Prop :=
  e ∈ G.edgeSet ∧ (G.src e = v ∨ G.tgt e = v)

/-- Expansion of `MPDigraph.Inc`. -/
theorem inc_def (G : MPDigraph V E) (e : E) (v : V) :
    G.Inc e v ↔ e ∈ G.edgeSet ∧ (G.src e = v ∨ G.tgt e = v) := by
  cases G; exact Iff.rfl

/-- Underlying undirected multigraph `G^{\mathrm{ud}}` as a canonical Mathlib `Graph V E`. -/
def toGraph (G : MPDigraph V E) : Graph V E where
  vertexSet := G.vertexSet
  edgeSet := G.edgeSet
  IsLink e x y := e ∈ G.edgeSet ∧ ((G.src e = x ∧ G.tgt e = y) ∨ (G.src e = y ∧ G.tgt e = x))
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, h.2.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨G.src e, G.tgt e, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
  left_mem_of_isLink e x y h := by
    rcases h.2 with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact G.src_mem h.1
    · exact G.tgt_mem h.1

@[simp]
theorem toGraph_vertexSet (G : MPDigraph V E) : V(G.toGraph) = G.vertexSet := by
  cases G; dsimp only [toGraph]

@[simp]
theorem toGraph_edgeSet (G : MPDigraph V E) : E(G.toGraph) = G.edgeSet := by
  cases G; dsimp only [toGraph]

@[simp]
theorem toGraph_isLink (G : MPDigraph V E) (e : E) (x y : V) :
    G.toGraph.IsLink e x y ↔
      e ∈ G.edgeSet ∧ ((G.src e = x ∧ G.tgt e = y) ∨ (G.src e = y ∧ G.tgt e = x)) := by
  cases G; dsimp only [toGraph]; exact Iff.rfl

@[simp]
theorem toGraph_inc_iff (G : MPDigraph V E) (e : E) (v : V) :
    G.toGraph.Inc e v ↔ G.Inc e v := by
  constructor
  · rintro ⟨y, h⟩
    rw [toGraph_isLink] at h
    rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h.1, Or.inl rfl⟩
    · exact ⟨h.1, Or.inr rfl⟩
  · rintro ⟨he, hst⟩
    rcases hst with rfl | rfl
    · exact ⟨G.tgt e, (G.toGraph_isLink e (G.src e) (G.tgt e)).mpr ⟨he, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨G.src e, (G.toGraph_isLink e (G.tgt e) (G.src e)).mpr ⟨he, Or.inr ⟨rfl, rfl⟩⟩⟩

@[simp]
theorem toGraph_isLoopAt_iff (G : MPDigraph V E) (e : E) (v : V) :
    G.toGraph.IsLoopAt e v ↔ e ∈ G.edgeSet ∧ G.src e = v ∧ G.tgt e = v := by
  rw [← Graph.isLink_self_iff, G.toGraph_isLink]
  aesop

@[simp]
theorem toGraph_loopless_iff (G : MPDigraph V E) : G.toGraph.Loopless ↔ G.Loopless := by
  constructor
  · intro h e he hst
    have : G.toGraph.IsLoopAt e (G.src e) :=
      (G.toGraph_isLoopAt_iff e (G.src e)).mpr ⟨he, rfl, hst.symm⟩
    exact h.not_isLoopAt e (G.src e) this
  · intro h
    rw [Graph.loopless_iff]
    intro e x hx
    rw [toGraph_isLoopAt_iff] at hx
    exact h e hx.1 (hx.2.1.trans hx.2.2.symm)

/-- Number of connected components `p_0(G)` of `G`. -/
noncomputable def p0 (G : MPDigraph V E) : ℕ := G.toGraph.componentCount

/-- Expansion of `MPDigraph.p0`. -/
theorem p0_def (G : MPDigraph V E) : G.p0 = G.toGraph.componentCount := by
  cases G; dsimp only [p0]

/-- Connectedness of the underlying undirected graph of `G`. -/
@[expose] def Connected (G : MPDigraph V E) : Prop := G.toGraph.Connected

/-- Expansion of `MPDigraph.Connected`. -/
theorem connected_def (G : MPDigraph V E) : G.Connected ↔ G.toGraph.Connected := by
  cases G; exact Iff.rfl

/-- Acyclicity of the underlying undirected graph of `G` (MP-forest property when MP). -/
@[expose] def IsForest (G : MPDigraph V E) : Prop := G.toGraph.IsForest

/-- Expansion of `MPDigraph.IsForest`. -/
theorem isForest_def (G : MPDigraph V E) : G.IsForest ↔ G.toGraph.IsForest := by
  cases G; exact Iff.rfl

/-- Underlying undirected graph of `G` is a tree. -/
@[expose] def IsTree (G : MPDigraph V E) : Prop := G.toGraph.IsTree

/-- Expansion of `MPDigraph.IsTree`. -/
theorem isTree_def (G : MPDigraph V E) : G.IsTree ↔ G.toGraph.IsTree := by
  cases G; exact Iff.rfl

/-- Outgoing edge set at `v` in `G`. -/
@[expose] def outEdges (G : MPDigraph V E) (v : V) : Set E := {e ∈ G.edgeSet | G.src e = v}

/-- Incoming edge set at `v` in `G`. -/
@[expose] def inEdges (G : MPDigraph V E) (v : V) : Set E := {e ∈ G.edgeSet | G.tgt e = v}

@[simp]
theorem mem_outEdges (G : MPDigraph V E) (v : V) (e : E) :
    e ∈ G.outEdges v ↔ e ∈ G.edgeSet ∧ G.src e = v := by
  cases G; exact Iff.rfl

@[simp]
theorem mem_inEdges (G : MPDigraph V E) (v : V) (e : E) :
    e ∈ G.inEdges v ↔ e ∈ G.edgeSet ∧ G.tgt e = v := by
  cases G; exact Iff.rfl

/-- Out-degree of vertex `v` in `G`. -/
noncomputable def outdeg (G : MPDigraph V E) (v : V) : ℕ := (G.outEdges v).ncard

/-- In-degree of vertex `v` in `G`. -/
noncomputable def indeg (G : MPDigraph V E) (v : V) : ℕ := (G.inEdges v).ncard

/-- Expansion of `MPDigraph.outdeg`. -/
theorem outdeg_def (G : MPDigraph V E) (v : V) : G.outdeg v = (G.outEdges v).ncard := by
  cases G; dsimp only [outdeg]

/-- Expansion of `MPDigraph.indeg`. -/
theorem indeg_def (G : MPDigraph V E) (v : V) : G.indeg v = (G.inEdges v).ncard := by
  cases G; dsimp only [indeg]

/-- Non-loop outgoing edge set at `v` in `G`. -/
@[expose] def nonloopOutEdges (G : MPDigraph V E) (v : V) : Set E :=
  {e ∈ G.edgeSet | G.src e = v ∧ G.tgt e ≠ v}

/-- Non-loop incoming edge set at `v` in `G`. -/
@[expose] def nonloopInEdges (G : MPDigraph V E) (v : V) : Set E :=
  {e ∈ G.edgeSet | G.tgt e = v ∧ G.src e ≠ v}

@[simp]
theorem mem_nonloopOutEdges (G : MPDigraph V E) (v : V) (e : E) :
    e ∈ G.nonloopOutEdges v ↔ e ∈ G.edgeSet ∧ G.src e = v ∧ G.tgt e ≠ v := by
  cases G; exact Iff.rfl

@[simp]
theorem mem_nonloopInEdges (G : MPDigraph V E) (v : V) (e : E) :
    e ∈ G.nonloopInEdges v ↔ e ∈ G.edgeSet ∧ G.tgt e = v ∧ G.src e ≠ v := by
  cases G; exact Iff.rfl

/-- Non-loop out-degree of vertex `v` in `G`. -/
noncomputable def nonloopOutdeg (G : MPDigraph V E) (v : V) : ℕ := (G.nonloopOutEdges v).ncard

/-- Non-loop in-degree of vertex `v` in `G`. -/
noncomputable def nonloopIndeg (G : MPDigraph V E) (v : V) : ℕ := (G.nonloopInEdges v).ncard

/-- Valence of vertex `v` in `G` (the degree of `v` in `G^{\mathrm{ud}}`, counting loops twice). -/
noncomputable def valence (G : MPDigraph V E) (v : V) : ℕ := G.toGraph.degree v

/-- Expansion of `MPDigraph.valence`. -/
theorem valence_def (G : MPDigraph V E) (v : V) : G.valence v = G.toGraph.degree v := by
  cases G; dsimp only [valence]

/-- Valence equals the sum of out-degree and in-degree (including loops, which contribute `1` to
each of `outdeg` and `indeg`, hence `2` to `valence`). -/
theorem valence_eq_outdeg_add_indeg (G : MPDigraph V E) (v : V) :
    G.valence v = G.outdeg v + G.indeg v := by
  have hfinE : G.edgeSet.Finite := G.edgeSet_finite
  have hfinInc : (G.toGraph.incidenceSet v).Finite :=
    hfinE.subset fun _ he ↦ he.edge_mem
  rw [valence_def, G.toGraph.degree_eq_ncard_add_ncard hfinInc, outdeg_def, indeg_def]
  have hinc_eq : G.toGraph.incidenceSet v = G.outEdges v ∪ G.inEdges v := by
    ext e
    simp only [Graph.mem_incidenceSet, toGraph_inc_iff, inc_def, mem_union, mem_outEdges,
      mem_inEdges]
    tauto
  have hloop_eq : G.toGraph.loopSet v = G.outEdges v ∩ G.inEdges v := by
    ext e
    simp only [Graph.mem_loopSet, toGraph_isLoopAt_iff, mem_inter_iff, mem_outEdges, mem_inEdges]
    tauto
  rw [hinc_eq, hloop_eq]
  exact Set.ncard_union_add_ncard_inter (G.outEdges v) (G.inEdges v)
    (hfinE.subset fun _ h ↦ h.1) (hfinE.subset fun _ h ↦ h.1)

/-! ### 2. Subgraphs, Operations, and Morphisms -/

/-- `H` is a subgraph of `G` if `V(H) ⊆ V(G)`, `E(H) ⊆ E(G)`, and incidence agrees on `E(H)`. -/
@[expose] def IsSubgraph (H G : MPDigraph V E) : Prop :=
  H.vertexSet ⊆ G.vertexSet ∧ H.edgeSet ⊆ G.edgeSet ∧
    ∀ e ∈ H.edgeSet, H.src e = G.src e ∧ H.tgt e = G.tgt e

/-- Expansion of `MPDigraph.IsSubgraph`. -/
theorem isSubgraph_def (H G : MPDigraph V E) :
    H.IsSubgraph G ↔
      H.vertexSet ⊆ G.vertexSet ∧ H.edgeSet ⊆ G.edgeSet ∧
      ∀ e ∈ H.edgeSet, H.src e = G.src e ∧ H.tgt e = G.tgt e := Iff.rfl

/-- `H` is a spanning subgraph of `G` if `H ≤ G` and `V(H) = V(G)`. -/
@[expose] def IsSpanningSubgraph (H G : MPDigraph V E) : Prop :=
  H.IsSubgraph G ∧ H.vertexSet = G.vertexSet

/-- Expansion of `MPDigraph.IsSpanningSubgraph`. -/
theorem isSpanningSubgraph_def (H G : MPDigraph V E) :
    H.IsSpanningSubgraph G ↔ H.IsSubgraph G ∧ H.vertexSet = G.vertexSet := Iff.rfl

/-- Subgraph relationship induces a `Graph` subgraph relationship on `toGraph`. -/
theorem IsSubgraph.toGraph_le {H G : MPDigraph V E} (h : H.IsSubgraph G) :
    H.toGraph ≤ G.toGraph := by
  refine ⟨by simpa using h.1, fun e x y he ↦ ?_⟩
  simp only [toGraph_isLink] at he ⊢
  obtain ⟨hs, ht⟩ := h.2.2 e he.1
  refine ⟨h.2.1 he.1, ?_⟩
  rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hs.symm.trans h1, ht.symm.trans h2⟩
  · exact Or.inr ⟨hs.symm.trans h1, ht.symm.trans h2⟩

/-- Spanning subgraph of `G` obtained by restricting edges to `G.edgeSet ∩ S`. -/
def restrictEdges (G : MPDigraph V E) (S : Set E) : MPDigraph V E where
  toMultigraph := G.toMultigraph
  vertexSet := G.vertexSet
  edgeSet := G.edgeSet ∩ S
  vertexSet_finite := G.vertexSet_finite
  edgeSet_finite := G.edgeSet_finite.inter_of_left S
  src_mem he := G.src_mem he.1
  tgt_mem he := G.tgt_mem he.1
  simple_nonloop he₁ he₂ := G.simple_nonloop he₁.1 he₂.1

@[simp]
theorem restrictEdges_toMultigraph (G : MPDigraph V E) (S : Set E) :
    (G.restrictEdges S).toMultigraph = G.toMultigraph := by
  cases G; dsimp only [restrictEdges]

@[simp]
theorem restrictEdges_vertexSet (G : MPDigraph V E) (S : Set E) :
    (G.restrictEdges S).vertexSet = G.vertexSet := by
  cases G; dsimp only [restrictEdges]

@[simp]
theorem restrictEdges_edgeSet (G : MPDigraph V E) (S : Set E) :
    (G.restrictEdges S).edgeSet = G.edgeSet ∩ S := by
  cases G; dsimp only [restrictEdges]

@[simp]
theorem restrictEdges_src (G : MPDigraph V E) (S : Set E) (e : E) :
    (G.restrictEdges S).src e = G.src e := by
  cases G; dsimp only [restrictEdges]

@[simp]
theorem restrictEdges_tgt (G : MPDigraph V E) (S : Set E) (e : E) :
    (G.restrictEdges S).tgt e = G.tgt e := by
  cases G; dsimp only [restrictEdges]

theorem restrictEdges_isSpanningSubgraph (G : MPDigraph V E) (S : Set E) :
    (G.restrictEdges S).IsSpanningSubgraph G :=
  ⟨⟨Subset.rfl, inter_subset_left, fun _ _ ↦ ⟨rfl, rfl⟩⟩, rfl⟩

/-- Subgraph of `G` spanned by the edge set `G.edgeSet ∩ S` (whose vertices are the endpoints of
edges in `G.edgeSet ∩ S`). -/
def edgeSpan (G : MPDigraph V E) (S : Set E) : MPDigraph V E where
  toMultigraph := G.toMultigraph
  vertexSet := {v ∈ G.vertexSet | ∃ e ∈ G.edgeSet ∩ S, G.src e = v ∨ G.tgt e = v}
  edgeSet := G.edgeSet ∩ S
  vertexSet_finite := G.vertexSet_finite.subset fun _ h ↦ h.1
  edgeSet_finite := G.edgeSet_finite.inter_of_left S
  src_mem he := ⟨G.src_mem he.1, _, he, Or.inl rfl⟩
  tgt_mem he := ⟨G.tgt_mem he.1, _, he, Or.inr rfl⟩
  simple_nonloop he₁ he₂ := G.simple_nonloop he₁.1 he₂.1

@[simp]
theorem edgeSpan_toMultigraph (G : MPDigraph V E) (S : Set E) :
    (G.edgeSpan S).toMultigraph = G.toMultigraph := by
  cases G; dsimp only [edgeSpan]

@[simp]
theorem edgeSpan_edgeSet (G : MPDigraph V E) (S : Set E) :
    (G.edgeSpan S).edgeSet = G.edgeSet ∩ S := by
  cases G; dsimp only [edgeSpan]

@[simp]
theorem edgeSpan_vertexSet (G : MPDigraph V E) (S : Set E) :
    (G.edgeSpan S).vertexSet =
      {v ∈ G.vertexSet | ∃ e ∈ G.edgeSet ∩ S, G.src e = v ∨ G.tgt e = v} := by
  cases G; dsimp only [edgeSpan]

@[simp]
theorem edgeSpan_src (G : MPDigraph V E) (S : Set E) (e : E) :
    (G.edgeSpan S).src e = G.src e := by
  cases G; dsimp only [edgeSpan]

@[simp]
theorem edgeSpan_tgt (G : MPDigraph V E) (S : Set E) (e : E) :
    (G.edgeSpan S).tgt e = G.tgt e := by
  cases G; dsimp only [edgeSpan]

theorem edgeSpan_isSubgraph (G : MPDigraph V E) (S : Set E) :
    (G.edgeSpan S).IsSubgraph G :=
  ⟨fun _ h ↦ h.1, inter_subset_left, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Deletion of an edge `e`: `G \ e`. -/
def delEdge (G : MPDigraph V E) (e : E) : MPDigraph V E :=
  G.restrictEdges (G.edgeSet \ {e})

@[simp]
theorem delEdge_toMultigraph (G : MPDigraph V E) (e : E) :
    (G.delEdge e).toMultigraph = G.toMultigraph := by
  cases G; dsimp only [delEdge]; simp

@[simp]
theorem delEdge_vertexSet (G : MPDigraph V E) (e : E) :
    (G.delEdge e).vertexSet = G.vertexSet := by
  cases G; dsimp only [delEdge]; simp

@[simp]
theorem delEdge_edgeSet (G : MPDigraph V E) (e : E) :
    (G.delEdge e).edgeSet = G.edgeSet \ {e} := by
  cases G; simp [delEdge]

@[simp]
theorem delEdge_src (G : MPDigraph V E) (e a : E) :
    (G.delEdge e).src a = G.src a := by
  cases G; dsimp only [delEdge]; simp

@[simp]
theorem delEdge_tgt (G : MPDigraph V E) (e a : E) :
    (G.delEdge e).tgt a = G.tgt a := by
  cases G; dsimp only [delEdge]; simp

/-- Loopless reduction `\widetilde{G}` obtained by deleting all loops from `G`. -/
def delLoops (G : MPDigraph V E) : MPDigraph V E :=
  G.restrictEdges {e ∈ G.edgeSet | G.src e ≠ G.tgt e}

@[simp]
theorem delLoops_toMultigraph (G : MPDigraph V E) :
    G.delLoops.toMultigraph = G.toMultigraph := by
  cases G; dsimp only [delLoops]; simp

@[simp]
theorem delLoops_vertexSet (G : MPDigraph V E) :
    G.delLoops.vertexSet = G.vertexSet := by
  cases G; dsimp only [delLoops]; simp

@[simp]
theorem delLoops_edgeSet (G : MPDigraph V E) :
    G.delLoops.edgeSet = {e ∈ G.edgeSet | G.src e ≠ G.tgt e} := by
  cases G; ext e; simp [delLoops]

@[simp]
theorem delLoops_src (G : MPDigraph V E) (e : E) :
    G.delLoops.src e = G.src e := by
  cases G; dsimp only [delLoops]; simp

@[simp]
theorem delLoops_tgt (G : MPDigraph V E) (e : E) :
    G.delLoops.tgt e = G.tgt e := by
  cases G; dsimp only [delLoops]; simp

theorem delLoops_loopless (G : MPDigraph V E) : G.delLoops.Loopless := by
  intro e he
  exact (G.delLoops_edgeSet ▸ he).2

/-- Edge-reversed digraph `G^{\mathrm{op}}` obtained by reversing all edge orientations. -/
def reverse (G : MPDigraph V E) : MPDigraph V E where
  toMultigraph := { src := G.tgt, tgt := G.src }
  vertexSet := G.vertexSet
  edgeSet := G.edgeSet
  vertexSet_finite := G.vertexSet_finite
  edgeSet_finite := G.edgeSet_finite
  src_mem := G.tgt_mem
  tgt_mem := G.src_mem
  simple_nonloop he₁ he₂ hs ht hne :=
    G.simple_nonloop he₁ he₂ ht hs (Ne.symm hne)

@[simp]
theorem reverse_vertexSet (G : MPDigraph V E) : G.reverse.vertexSet = G.vertexSet := by
  cases G; dsimp only [reverse]

@[simp]
theorem reverse_edgeSet (G : MPDigraph V E) : G.reverse.edgeSet = G.edgeSet := by
  cases G; dsimp only [reverse]

@[simp]
theorem reverse_src (G : MPDigraph V E) (e : E) : G.reverse.src e = G.tgt e := by
  cases G; dsimp only [reverse]

@[simp]
theorem reverse_tgt (G : MPDigraph V E) (e : E) : G.reverse.tgt e = G.src e := by
  cases G; dsimp only [reverse]

@[simp]
theorem reverse_reverse (G : MPDigraph V E) : G.reverse.reverse = G := by
  cases G; rfl

/-- Disjoint union `G₁ ⊔ G₂` of two digraphs. -/
def disjointUnion {V₁ E₁ V₂ E₂ : Type*} (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) :
    MPDigraph (V₁ ⊕ V₂) (E₁ ⊕ E₂) where
  toMultigraph :=
    { src := Sum.elim (Sum.inl ∘ G₁.src) (Sum.inr ∘ G₂.src)
      tgt := Sum.elim (Sum.inl ∘ G₁.tgt) (Sum.inr ∘ G₂.tgt) }
  vertexSet := Sum.inl '' G₁.vertexSet ∪ Sum.inr '' G₂.vertexSet
  edgeSet := Sum.inl '' G₁.edgeSet ∪ Sum.inr '' G₂.edgeSet
  vertexSet_finite := (G₁.vertexSet_finite.image _).union (G₂.vertexSet_finite.image _)
  edgeSet_finite := (G₁.edgeSet_finite.image _).union (G₂.edgeSet_finite.image _)
  src_mem := by
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl (mem_image_of_mem _ (G₁.src_mem he))
    · exact Or.inr (mem_image_of_mem _ (G₂.src_mem he))
  tgt_mem := by
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl (mem_image_of_mem _ (G₁.tgt_mem he))
    · exact Or.inr (mem_image_of_mem _ (G₂.tgt_mem he))
  simple_nonloop := by
    rintro (e₁ | e₁) (e₂ | e₂) he₁ he₂ hs ht hne
    · have h1 : e₁ ∈ G₁.edgeSet := by
        rcases he₁ with ⟨a, ha, hae⟩ | ⟨a, _, hae⟩
        · exact (Sum.inl.inj hae) ▸ ha
        · cases hae
      have h2 : e₂ ∈ G₁.edgeSet := by
        rcases he₂ with ⟨a, ha, hae⟩ | ⟨a, _, hae⟩
        · exact (Sum.inl.inj hae) ▸ ha
        · cases hae
      exact congrArg Sum.inl (G₁.simple_nonloop h1 h2 (Sum.inl.inj hs) (Sum.inl.inj ht)
        fun h ↦ hne (congrArg Sum.inl h))
    · cases hs
    · cases hs
    · have h1 : e₁ ∈ G₂.edgeSet := by
        rcases he₁ with ⟨a, _, hae⟩ | ⟨a, ha, hae⟩
        · cases hae
        · exact (Sum.inr.inj hae) ▸ ha
      have h2 : e₂ ∈ G₂.edgeSet := by
        rcases he₂ with ⟨a, _, hae⟩ | ⟨a, ha, hae⟩
        · cases hae
        · exact (Sum.inr.inj hae) ▸ ha
      exact congrArg Sum.inr (G₂.simple_nonloop h1 h2 (Sum.inr.inj hs) (Sum.inr.inj ht)
        fun h ↦ hne (congrArg Sum.inr h))

@[simp]
theorem disjointUnion_vertexSet {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) :
    (G₁.disjointUnion G₂).vertexSet = Sum.inl '' G₁.vertexSet ∪ Sum.inr '' G₂.vertexSet := by
  dsimp only [disjointUnion]

@[simp]
theorem disjointUnion_edgeSet {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) :
    (G₁.disjointUnion G₂).edgeSet = Sum.inl '' G₁.edgeSet ∪ Sum.inr '' G₂.edgeSet := by
  dsimp only [disjointUnion]

@[simp]
theorem disjointUnion_src_inl {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) (e : E₁) :
    (G₁.disjointUnion G₂).src (Sum.inl e) = Sum.inl (G₁.src e) := by
  dsimp only [disjointUnion]; rfl

@[simp]
theorem disjointUnion_src_inr {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) (e : E₂) :
    (G₁.disjointUnion G₂).src (Sum.inr e) = Sum.inr (G₂.src e) := by
  dsimp only [disjointUnion]; rfl

@[simp]
theorem disjointUnion_tgt_inl {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) (e : E₁) :
    (G₁.disjointUnion G₂).tgt (Sum.inl e) = Sum.inl (G₁.tgt e) := by
  dsimp only [disjointUnion]; rfl

@[simp]
theorem disjointUnion_tgt_inr {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) (e : E₂) :
    (G₁.disjointUnion G₂).tgt (Sum.inr e) = Sum.inr (G₂.tgt e) := by
  dsimp only [disjointUnion]; rfl

section MPContract

private def mpContractSrc [DecidableEq V] (G : MPDigraph V E) (e a : E) : Option V :=
  let v := G.src e
  let w := G.tgt e
  if G.src a = v ∨ G.tgt a = w ∨ G.src a = w then none else some (G.src a)

private def mpContractTgt [DecidableEq V] (G : MPDigraph V E) (e a : E) : Option V :=
  let v := G.src e
  let w := G.tgt e
  if G.src a = v ∨ G.tgt a = w ∨ G.tgt a = v then none else some (G.tgt a)

private lemma mpContractSrc_eq_some_iff [DecidableEq V] (G : MPDigraph V E) (e a : E) (u : V) :
    mpContractSrc G e a = some u ↔
      G.src a ≠ G.src e ∧ G.tgt a ≠ G.tgt e ∧ G.src a ≠ G.tgt e ∧ G.src a = u := by
  dsimp only [mpContractSrc]
  split_ifs with h
  · constructor
    · intro h1; cases h1
    · intro ⟨h1, h2, h3, _⟩; tauto
  · push Not at h
    simp [h]

private lemma mpContractTgt_eq_some_iff [DecidableEq V] (G : MPDigraph V E) (e a : E) (u : V) :
    mpContractTgt G e a = some u ↔
      G.src a ≠ G.src e ∧ G.tgt a ≠ G.tgt e ∧ G.tgt a ≠ G.src e ∧ G.tgt a = u := by
  dsimp only [mpContractTgt]
  split_ifs with h
  · constructor
    · intro h1; cases h1
    · intro ⟨h1, h2, h3, _⟩; tauto
  · push Not at h
    simp [h]

private lemma mpContractSrc_eq_none_iff [DecidableEq V] (G : MPDigraph V E) (e a : E) :
    mpContractSrc G e a = none ↔
      G.src a = G.src e ∨ G.tgt a = G.tgt e ∨ G.src a = G.tgt e := by
  dsimp only [mpContractSrc]
  split_ifs with h
  · simp [h]
  · constructor
    · intro h1; cases h1
    · intro h2; exact absurd h2 h

private lemma mpContractTgt_eq_none_iff [DecidableEq V] (G : MPDigraph V E) (e a : E) :
    mpContractTgt G e a = none ↔
      G.src a = G.src e ∨ G.tgt a = G.tgt e ∨ G.tgt a = G.src e := by
  dsimp only [mpContractTgt]
  split_ifs with h
  · simp [h]
  · constructor
    · intro h1; cases h1
    · intro h2; exact absurd h2 h

private lemma mpContract_pair_cases [DecidableEq V] (G : MPDigraph V E) (e a₁ a₂ : E)
    (ha₁ : a₁ ∈ G.edgeSet) (ha₂ : a₂ ∈ G.edgeSet)
    (hs : mpContractSrc G e a₁ = mpContractSrc G e a₂)
    (ht : mpContractTgt G e a₁ = mpContractTgt G e a₂)
    (hne : mpContractSrc G e a₁ ≠ mpContractTgt G e a₁) :
    a₁ = a₂ := by
  cases h1s : mpContractSrc G e a₁ with
  | none =>
    have hs₂ : mpContractSrc G e a₂ = none := hs.symm.trans h1s
    cases h1t : mpContractTgt G e a₁ with
    | none => exact False.elim (hne (h1s.trans h1t.symm))
    | some u =>
      have ht₂ : mpContractTgt G e a₂ = some u := ht.symm.trans h1t
      obtain ⟨h1sv, h1tw, _, h1u⟩ := (mpContractTgt_eq_some_iff G e a₁ u).mp h1t
      obtain ⟨h2sv, h2tw, _, h2u⟩ := (mpContractTgt_eq_some_iff G e a₂ u).mp ht₂
      have hsrc1 : G.src a₁ = G.tgt e := by
        rcases (mpContractSrc_eq_none_iff G e a₁).mp h1s with h | h | h
        · exact absurd h h1sv
        · exact absurd h h1tw
        · exact h
      have hsrc2 : G.src a₂ = G.tgt e := by
        rcases (mpContractSrc_eq_none_iff G e a₂).mp hs₂ with h | h | h
        · exact absurd h h2sv
        · exact absurd h h2tw
        · exact h
      have hst1 : G.src a₁ ≠ G.tgt a₁ := by rw [hsrc1]; exact h1tw.symm
      exact G.simple_nonloop ha₁ ha₂ (hsrc1.trans hsrc2.symm) (h1u.trans h2u.symm) hst1
  | some u =>
    have hs₂ : mpContractSrc G e a₂ = some u := hs.symm.trans h1s
    obtain ⟨h1sv, h1tw, _, h1u⟩ := (mpContractSrc_eq_some_iff G e a₁ u).mp h1s
    obtain ⟨h2sv, h2tw, _, h2u⟩ := (mpContractSrc_eq_some_iff G e a₂ u).mp hs₂
    cases h1t : mpContractTgt G e a₁ with
    | some v =>
      have ht₂ : mpContractTgt G e a₂ = some v := ht.symm.trans h1t
      obtain ⟨_, _, _, h1v⟩ := (mpContractTgt_eq_some_iff G e a₁ v).mp h1t
      obtain ⟨_, _, _, h2v⟩ := (mpContractTgt_eq_some_iff G e a₂ v).mp ht₂
      have hne' : G.src a₁ ≠ G.tgt a₁ := fun h ↦ hne (by rw [h1s, h1t, ← h1u, ← h1v, h])
      exact G.simple_nonloop ha₁ ha₂ (h1u.trans h2u.symm) (h1v.trans h2v.symm) hne'
    | none =>
      have ht₂ : mpContractTgt G e a₂ = none := ht.symm.trans h1t
      have htgt1 : G.tgt a₁ = G.src e := by
        rcases (mpContractTgt_eq_none_iff G e a₁).mp h1t with h | h | h
        · exact absurd h h1sv
        · exact absurd h h1tw
        · exact h
      have htgt2 : G.tgt a₂ = G.src e := by
        rcases (mpContractTgt_eq_none_iff G e a₂).mp ht₂ with h | h | h
        · exact absurd h h2sv
        · exact absurd h h2tw
        · exact h
      have hst1 : G.src a₁ ≠ G.tgt a₁ := by rw [htgt1]; exact h1sv
      exact G.simple_nonloop ha₁ ha₂ (h1u.trans h2u.symm) (htgt1.trans htgt2.symm) hst1

/-- MP-contraction `G \mpslash e` of a non-loop edge `e = (v, w)` (Definition 5.1):
vertices are `(V(G) \ {v, w}) ∪ {x}` (where `x = none` and `some u` embeds `V(G) \ {v, w}`),
edges are `E(G) \ {e}`, redirecting `(a, v) ↦ (a, x)`, `(w, b) ↦ (x, b)`, and mapping all edges
leaving `v`, entering `w`, or running `(w, v)` to loops at `x`. -/
def mpContract [DecidableEq V] (G : MPDigraph V E) (e : E) : MPDigraph (Option V) E where
  toMultigraph :=
    { src := mpContractSrc G e
      tgt := mpContractTgt G e }
  vertexSet := insert none (some '' (G.vertexSet \ {G.src e, G.tgt e}))
  edgeSet := G.edgeSet \ {e}
  vertexSet_finite := (G.vertexSet_finite.sdiff.image some).insert none
  edgeSet_finite := G.edgeSet_finite.sdiff
  src_mem := by
    intro a ha
    dsimp only [mpContractSrc]
    split_ifs with h
    · exact mem_insert none _
    · push Not at h
      exact mem_insert_of_mem none (mem_image_of_mem some ⟨G.src_mem ha.1, by simp [h]⟩)
  tgt_mem := by
    intro a ha
    dsimp only [mpContractTgt]
    split_ifs with h
    · exact mem_insert none _
    · push Not at h
      exact mem_insert_of_mem none (mem_image_of_mem some ⟨G.tgt_mem ha.1, by simp [h]⟩)
  simple_nonloop ha₁ ha₂ := mpContract_pair_cases G e _ _ ha₁.1 ha₂.1

@[simp]
theorem mpContract_vertexSet [DecidableEq V] (G : MPDigraph V E) (e : E) :
    (G.mpContract e).vertexSet = insert none (some '' (G.vertexSet \ {G.src e, G.tgt e})) := by
  cases G; dsimp only [mpContract]

@[simp]
theorem mpContract_edgeSet [DecidableEq V] (G : MPDigraph V E) (e : E) :
    (G.mpContract e).edgeSet = G.edgeSet \ {e} := by
  cases G; dsimp only [mpContract]

theorem mpContract_src_eq_some [DecidableEq V] (G : MPDigraph V E) (e a : E)
    (hs : G.src a ≠ G.src e) (hsw : G.src a ≠ G.tgt e) (htw : G.tgt a ≠ G.tgt e) :
    (G.mpContract e).src a = some (G.src a) := by
  dsimp only [mpContract, src]
  exact (mpContractSrc_eq_some_iff G e a (G.src a)).mpr ⟨hs, htw, hsw, rfl⟩

theorem mpContract_tgt_eq_some [DecidableEq V] (G : MPDigraph V E) (e a : E)
    (hsv : G.src a ≠ G.src e) (htv : G.tgt a ≠ G.src e) (htw : G.tgt a ≠ G.tgt e) :
    (G.mpContract e).tgt a = some (G.tgt a) := by
  dsimp only [mpContract, tgt]
  exact (mpContractTgt_eq_some_iff G e a (G.tgt a)).mpr ⟨hsv, htw, htv, rfl⟩

theorem mpContract_src_eq_none [DecidableEq V] (G : MPDigraph V E) (e a : E)
    (h : G.src a = G.src e ∨ G.tgt a = G.tgt e ∨ G.src a = G.tgt e) :
    (G.mpContract e).src a = none := by
  dsimp only [mpContract, src]
  exact (mpContractSrc_eq_none_iff G e a).mpr h

theorem mpContract_tgt_eq_none [DecidableEq V] (G : MPDigraph V E) (e a : E)
    (h : G.src a = G.src e ∨ G.tgt a = G.tgt e ∨ G.tgt a = G.src e) :
    (G.mpContract e).tgt a = none := by
  dsimp only [mpContract, tgt]
  exact (mpContractTgt_eq_none_iff G e a).mpr h

end MPContract

/-- An isomorphism between two digraphs `G₁` and `G₂`. -/
structure DigraphIso {V₁ E₁ V₂ E₂ : Type*} (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) where
  /-- Bijection on vertex sets. -/
  vertexEquiv : G₁.vertexSet ≃ G₂.vertexSet
  /-- Bijection on edge sets. -/
  edgeEquiv : G₁.edgeSet ≃ G₂.edgeSet
  /-- Compatibility with edge sources. -/
  map_src : ∀ e : G₁.edgeSet, (vertexEquiv ⟨G₁.src e.1, G₁.src_mem e.2⟩).1 =
    G₂.src (edgeEquiv e).1
  /-- Compatibility with edge targets. -/
  map_tgt : ∀ e : G₁.edgeSet, (vertexEquiv ⟨G₁.tgt e.1, G₁.tgt_mem e.2⟩).1 =
    G₂.tgt (edgeEquiv e).1

/-- Reflexivity of `DigraphIso`. -/
def DigraphIso.refl (G : MPDigraph V E) : G.DigraphIso G where
  vertexEquiv := Equiv.refl _
  edgeEquiv := Equiv.refl _
  map_src _ := rfl
  map_tgt _ := rfl

/-- Symmetry of `DigraphIso`. -/
def DigraphIso.symm {V₂ E₂ : Type*} {G₁ : MPDigraph V E} {G₂ : MPDigraph V₂ E₂}
    (φ : G₁.DigraphIso G₂) : G₂.DigraphIso G₁ where
  vertexEquiv := φ.vertexEquiv.symm
  edgeEquiv := φ.edgeEquiv.symm
  map_src e := by
    have hs := φ.map_src (φ.edgeEquiv.symm e)
    simp only [Equiv.apply_symm_apply] at hs
    have hsub : (⟨G₁.src (φ.edgeEquiv.symm e).1, G₁.src_mem (φ.edgeEquiv.symm e).2⟩ :
        G₁.vertexSet) = φ.vertexEquiv.symm ⟨G₂.src e.1, G₂.src_mem e.2⟩ :=
      φ.vertexEquiv.injective (by simp [Subtype.ext_iff, hs])
    exact (congrArg Subtype.val hsub).symm
  map_tgt e := by
    have ht := φ.map_tgt (φ.edgeEquiv.symm e)
    simp only [Equiv.apply_symm_apply] at ht
    have hsub : (⟨G₁.tgt (φ.edgeEquiv.symm e).1, G₁.tgt_mem (φ.edgeEquiv.symm e).2⟩ :
        G₁.vertexSet) = φ.vertexEquiv.symm ⟨G₂.tgt e.1, G₂.tgt_mem e.2⟩ :=
      φ.vertexEquiv.injective (by simp [Subtype.ext_iff, ht])
    exact (congrArg Subtype.val hsub).symm

end Basic

/-! ### 3. Special Digraph Classes, Cycles, Multipaths, and Path Poset -/

section ClassesAndMultipaths

variable {V E : Type*}

/-- Vertex `v ∈ V(G)` is a sink if every edge incident to `v` is non-loop and targets `v`. -/
@[expose] def IsSinkVertex (G : MPDigraph V E) (v : V) : Prop :=
  v ∈ G.vertexSet ∧ ∀ e ∈ G.edgeSet, (G.src e = v ∨ G.tgt e = v) → G.tgt e = v ∧ G.src e ≠ G.tgt e

/-- Vertex `v ∈ V(G)` is a source if every edge incident to `v` is non-loop and leaves `v`. -/
@[expose] def IsSourceVertex (G : MPDigraph V E) (v : V) : Prop :=
  v ∈ G.vertexSet ∧ ∀ e ∈ G.edgeSet, (G.src e = v ∨ G.tgt e = v) → G.src e = v ∧ G.src e ≠ G.tgt e

/-- A digraph `G` is a sink graph if it is loopless, has a unique sink vertex `v`, and every edge
has `v` as target. -/
@[expose] def IsSinkGraph (G : MPDigraph V E) : Prop :=
  G.Loopless ∧ ∃ v ∈ G.vertexSet, G.IsSinkVertex v ∧
    (∀ w ∈ G.vertexSet, G.IsSinkVertex w → w = v) ∧ ∀ e ∈ G.edgeSet, G.tgt e = v

/-- A digraph `G` is a source graph if it is loopless, has a unique source vertex `v`, and every
edge has `v` as source. -/
@[expose] def IsSourceGraph (G : MPDigraph V E) : Prop :=
  G.Loopless ∧ ∃ v ∈ G.vertexSet, G.IsSourceVertex v ∧
    (∀ w ∈ G.vertexSet, G.IsSourceVertex w → w = v) ∧ ∀ e ∈ G.edgeSet, G.src e = v

/-- A linear sink is a sink graph with 2 edges (`v₀ → v₁ ← v₂`). -/
@[expose] def IsLinearSink (G : MPDigraph V E) : Prop :=
  G.IsSinkGraph ∧ G.edgeSet.ncard = 2

/-- A linear source is a source graph with 2 edges (`v₀ ← v₁ → v₂`). -/
@[expose] def IsLinearSource (G : MPDigraph V E) : Prop :=
  G.IsSourceGraph ∧ G.edgeSet.ncard = 2

/-- `G` is a coherently oriented cycle (allowing length `1`, i.e., a single loop) if `V(G)` is
nonempty, `G` is connected, and every vertex has out-degree `1` and in-degree `1`. -/
@[expose] def IsCoherentCycleGraph (G : MPDigraph V E) : Prop :=
  G.vertexSet.Nonempty ∧ G.Connected ∧ ∀ v ∈ G.vertexSet, G.outdeg v = 1 ∧ G.indeg v = 1

/-- `G` is a non-loop coherently oriented cycle (length `≥ 2`). -/
@[expose] def IsNonloopCycleGraph (G : MPDigraph V E) : Prop :=
  G.Loopless ∧ G.IsCoherentCycleGraph

/-- `G` is an undirected linear graph (loopless, tree with maximum valence `≤ 2`). -/
@[expose] def IsLinearGraph (G : MPDigraph V E) : Prop :=
  G.Loopless ∧ G.IsTree ∧ ∀ v ∈ G.vertexSet, G.valence v ≤ 2

/-- `G` is a coherently oriented linear graph `I_n` (`IsLinearGraph` and every vertex has
`outdeg ≤ 1` and `indeg ≤ 1`). -/
@[expose] def IsCoherentLinearGraph (G : MPDigraph V E) : Prop :=
  G.IsLinearGraph ∧ ∀ v ∈ G.vertexSet, G.outdeg v ≤ 1 ∧ G.indeg v ≤ 1

/-- A subgraph `H` is a connected component subgraph of `G`. -/
@[expose] def IsConnectedComponentOf (H G : MPDigraph V E) : Prop :=
  H.IsSubgraph G ∧ H.Connected ∧
    ∀ e ∈ G.edgeSet, (G.src e ∈ H.vertexSet ∨ G.tgt e ∈ H.vertexSet) → e ∈ H.edgeSet

/-- A simple directed path in `G`: a non-empty list of non-loop edges `e₁, ..., eₙ` satisfying
`tgt eᵢ = src eᵢ₊₁`, pairwise distinct visited vertices `[src e₁, tgt e₁, ..., tgt eₙ]`,
and `src e₁ ≠ tgt eₙ`. -/
structure SimplePath (G : MPDigraph V E) where
  /-- Edge sequence of the simple path. -/
  edges : List E
  /-- Non-emptiness of the edge sequence. -/
  nonempty : edges ≠ []
  /-- All edges belong to `G`. -/
  edges_mem : ∀ e ∈ edges, e ∈ G.edgeSet
  /-- No loops occur. -/
  loopless : ∀ e ∈ edges, G.src e ≠ G.tgt e
  /-- Consecutive edges match target to source. -/
  chain : edges.IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂)
  /-- All visited vertices (`src` of first edge followed by `tgt` of every edge) are distinct. -/
  nodup_vertices :
    (match edges with
      | [] => []
      | e :: _ => G.src e :: edges.map G.tgt).Nodup

/-- `H` is a multipath digraph (`MP`-independent structure): loopless, each vertex has `outdeg ≤ 1`
and `indeg ≤ 1`, and `H` contains no coherently oriented cycle. -/
@[expose] def IsMultipathGraph (H : MPDigraph V E) : Prop :=
  H.Loopless ∧ (∀ v ∈ H.vertexSet, H.outdeg v ≤ 1 ∧ H.indeg v ≤ 1) ∧
    ∀ C : MPDigraph V E, C.IsSubgraph H → ¬ C.IsCoherentCycleGraph

/-- Literal paper definition of a multipath (Definition 3.2): every connected component of `H` is
either an isolated vertex (`|E(K)| = 0`, `|V(K)| = 1`) or spanned by a single `SimplePath`. -/
@[expose] def IsMultipathComponents (H : MPDigraph V E) : Prop :=
  ∀ K : MPDigraph V E, K.IsConnectedComponentOf H →
    (K.edgeSet = ∅ ∧ ∃ v, K.vertexSet = {v}) ∨
      ∃ p : K.SimplePath,
        K.edgeSet = {e | e ∈ p.edges} ∧
          K.vertexSet = {v | ∃ e ∈ p.edges, K.src e = v ∨ K.tgt e = v}

/-- Edge set `I ⊆ E(G)` defines a multipath in `G` (a spanning subgraph `G.restrictEdges I` that
is a multipath). -/
@[expose] def IsMultipathSet (G : MPDigraph V E) (I : Set E) : Prop :=
  I ⊆ G.edgeSet ∧ (G.restrictEdges I).IsMultipathGraph

/-- Expansion of `MPDigraph.IsMultipathSet`. -/
theorem isMultipathSet_def (G : MPDigraph V E) (I : Set E) :
    G.IsMultipathSet I ↔ I ⊆ G.edgeSet ∧ (G.restrictEdges I).IsMultipathGraph := by
  cases G; exact Iff.rfl

/-- Set `\Mult(G)` of edge sets of multipaths of `G`. -/
@[expose] def multipaths (G : MPDigraph V E) : Set (Set E) := {I | G.IsMultipathSet I}

/-- Set `\Mult_i(G)` of multipaths of `G` of length `i`. -/
@[expose] def multipathsLen (G : MPDigraph V E) (i : ℕ) : Set (Set E) :=
  {I | G.IsMultipathSet I ∧ I.ncard = i}

/-- The path poset `P(G)` of `G`, ordered by inclusion of multipath edge sets. -/
abbrev PathPoset (G : MPDigraph V E) : Type _ := {I : Set E // G.IsMultipathSet I}

/-- Candidate circuit edge sets of `M_G`: edge sets `C ⊆ E(G)` whose edge-induced subgraph is a
linear sink, linear source, or coherently oriented cycle (including loops). -/
@[expose] def IsMultipathCircuitSet (G : MPDigraph V E) (C : Set E) : Prop :=
  C ⊆ G.edgeSet ∧
    ((G.edgeSpan C).IsLinearSink ∨ (G.edgeSpan C).IsLinearSource ∨
      (G.edgeSpan C).IsCoherentCycleGraph)

/-- Family of candidate circuit edge sets of `G`. -/
@[expose] def multipathCircuitSets (G : MPDigraph V E) : Set (Set E) :=
  {C | G.IsMultipathCircuitSet C}

/-- Proposition asserting that `(E(G), \Mult(G))` is a matroid on `E`. -/
@[expose] def IsMultipathMatroid (G : MPDigraph V E) : Prop :=
  ∃ M : Matroid E, M.E = G.edgeSet ∧ ∀ I : Set E, M.Indep I ↔ G.IsMultipathSet I

/-! ### 4. Avoiding Subgraphs and MP-Digraph Conditions -/

/-- `G` contains Figure 5(a) (`subfig:avoidingA`: `v₁ → v₀`, `v₀ → v₂`, `v₁ → v₂` on 3 distinct
vertices). -/
@[expose] def ContainsAvoidingA (G : MPDigraph V E) : Prop :=
  ∃ v₀ v₁ v₂ : V, v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂ ∧
    G.HasArc v₁ v₀ ∧ G.HasArc v₀ v₂ ∧ G.HasArc v₁ v₂

/-- `G` contains Figure 5(b) (`subfig:avoidingB`: `v₀ → v₁`, `v₂ → v₁`, `v₂ → v₃` on 4 distinct
vertices, `A_3`). -/
@[expose] def ContainsAvoidingB (G : MPDigraph V E) : Prop :=
  ∃ v₀ v₁ v₂ v₃ : V,
    v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
    G.HasArc v₀ v₁ ∧ G.HasArc v₂ v₁ ∧ G.HasArc v₂ v₃

/-- Condition `(MP1)`: `G` avoids both digraphs in Figure 5 (`fig:avoiding`, including up to edge
reversal). -/
@[expose] def SatisfiesMP1 (G : MPDigraph V E) : Prop :=
  ¬ G.ContainsAvoidingA ∧ ¬ G.ContainsAvoidingB ∧
    ¬ G.reverse.ContainsAvoidingA ∧ ¬ G.reverse.ContainsAvoidingB

/-- Literal `(MP2)` from Theorem 1.1 / Theorem 4.12 (`thm:boom`): every non-loop coherently
oriented cycle in `G` is a connected component of `G`. -/
@[expose] def SatisfiesMP2Literal (G : MPDigraph V E) : Prop :=
  ∀ C : MPDigraph V E, C.IsSubgraph G → C.IsNonloopCycleGraph → C.IsConnectedComponentOf G

/-- Repaired `(MP2)`: every non-loop coherently oriented cycle in `G` is a connected component of
the loopless reduction `\widetilde{G}` (equivalently, meets no other non-loop edge of `G`). -/
@[expose] def SatisfiesMP2 (G : MPDigraph V E) : Prop :=
  G.delLoops.SatisfiesMP2Literal

/-- `G` is an MP-digraph iff `(MP1)` and repaired `(MP2)` hold. -/
@[expose] def IsMPDigraph (G : MPDigraph V E) : Prop :=
  G.SatisfiesMP1 ∧ G.SatisfiesMP2

/-- Expansion of `MPDigraph.IsMPDigraph`. -/
theorem isMPDigraph_def (G : MPDigraph V E) :
    G.IsMPDigraph ↔ G.SatisfiesMP1 ∧ G.SatisfiesMP2 := by
  cases G; exact Iff.rfl

/-! ### 5. Dynamical Regions and Dynamical Modules -/

/-- Complement `C_G(G')` of a subgraph `G'` in `G`, spanned by `E(G) \ E(G')`. -/
def complement (G G' : MPDigraph V E) : MPDigraph V E :=
  G.edgeSpan (G.edgeSet \ G'.edgeSet)

@[simp]
theorem complement_edgeSet (G G' : MPDigraph V E) :
    (G.complement G').edgeSet = G.edgeSet \ G'.edgeSet := by
  ext e; simp [complement]

@[simp]
theorem complement_vertexSet (G G' : MPDigraph V E) :
    (G.complement G').vertexSet =
      {v ∈ G.vertexSet | ∃ e ∈ G.edgeSet \ G'.edgeSet, G.src e = v ∨ G.tgt e = v} := by
  ext v
  dsimp only [complement]
  rw [edgeSpan_vertexSet, Set.inter_eq_right.mpr Set.sdiff_subset]

@[simp]
theorem complement_src (G G' : MPDigraph V E) (e : E) :
    (G.complement G').src e = G.src e := by
  dsimp only [complement]; exact G.edgeSpan_src _ e

@[simp]
theorem complement_tgt (G G' : MPDigraph V E) (e : E) :
    (G.complement G').tgt e = G.tgt e := by
  dsimp only [complement]; exact G.edgeSpan_tgt _ e

theorem complement_isSubgraph (G G' : MPDigraph V E) :
    (G.complement G').IsSubgraph G := by
  dsimp only [complement]; exact G.edgeSpan_isSubgraph _

/-- Boundary `\partial_G G' = V(G') ∩ V(C_G(G'))`. -/
@[expose] def boundary (G G' : MPDigraph V E) : Set V :=
  G'.vertexSet ∩ (G.complement G').vertexSet

/-- A vertex `v` is stable in `G` if `indeg_G(v) = 0` or `outdeg_G(v) = 0`. -/
@[expose] def IsStableVertex (G : MPDigraph V E) (v : V) : Prop :=
  v ∈ G.vertexSet ∧ (G.indeg v = 0 ∨ G.outdeg v = 0)

/-- A vertex `v` is unstable in `G` if `indeg_G(v) > 0` and `outdeg_G(v) > 0`. -/
@[expose] def IsUnstableVertex (G : MPDigraph V E) (v : V) : Prop :=
  v ∈ G.vertexSet ∧ 0 < G.indeg v ∧ 0 < G.outdeg v

/-- A subgraph `R ≤ G` is a dynamical region (Definition 3.5) if `R` is connected with `≥ 1` edge,
every vertex in `\partial_G R` is unstable in `G` and stable in both `R` and `C_G(R)`, and no edge
of `R` belongs to an oriented cycle in `G` not contained in `R`. -/
@[expose] def IsDynamicalRegion (G R : MPDigraph V E) : Prop :=
  R.IsSubgraph G ∧ R.Connected ∧ R.edgeSet.Nonempty ∧
    (∀ v ∈ G.boundary R,
      G.IsUnstableVertex v ∧ R.IsStableVertex v ∧ (G.complement R).IsStableVertex v) ∧
    (∀ C : MPDigraph V E, C.IsSubgraph G → C.IsCoherentCycleGraph →
      (∃ e ∈ R.edgeSet, e ∈ C.edgeSet) → C.IsSubgraph R)

/-- A dynamical region `R` is stable if every non-boundary vertex of `R` is stable in `R`. -/
@[expose] def IsStableRegion (G R : MPDigraph V E) : Prop :=
  G.IsDynamicalRegion R ∧ ∀ v ∈ R.vertexSet \ G.boundary R, R.IsStableVertex v

/-- A dynamical region `R` is unstable if every non-boundary vertex of `R` is unstable in `R` and
at least one such vertex exists. -/
@[expose] def IsUnstableRegion (G R : MPDigraph V E) : Prop :=
  G.IsDynamicalRegion R ∧
    (∀ v ∈ R.vertexSet \ G.boundary R, R.IsUnstableVertex v) ∧
    ∃ v ∈ R.vertexSet \ G.boundary R, R.IsUnstableVertex v

/-- A dynamical module of `G` is a minimal dynamical region (minimal by edge-set inclusion). -/
@[expose] def IsDynamicalModule (G R : MPDigraph V E) : Prop :=
  G.IsDynamicalRegion R ∧ ∀ S : MPDigraph V E, G.IsDynamicalRegion S → S.edgeSet ⊆ R.edgeSet →
    R.edgeSet ⊆ S.edgeSet

/-! ### 6. Flowing Colourings -/

/-- A flowing `k`-colouring (Definition 5.6) of a digraph `G`. -/
structure FlowingColoring (G : MPDigraph V E) (k : ℕ) where
  /-- Vertex colouring map `V(G) → Fin k`. -/
  toFun : G.vertexSet → Fin k
  /-- Adjacent vertices (including loop endpoints) receive distinct colours. -/
  ne_of_edge : ∀ e ∈ G.edgeSet, ∀ (hv : G.src e ∈ G.vertexSet) (hw : G.tgt e ∈ G.vertexSet),
    toFun ⟨G.src e, hv⟩ ≠ toFun ⟨G.tgt e, hw⟩
  /-- Edges sharing a target have identically coloured sources. -/
  eq_src_of_same_tgt : ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, G.tgt e₁ = G.tgt e₂ →
    ∀ (h₁ : G.src e₁ ∈ G.vertexSet) (h₂ : G.src e₂ ∈ G.vertexSet),
    toFun ⟨G.src e₁, h₁⟩ = toFun ⟨G.src e₂, h₂⟩
  /-- Edges sharing a source have identically coloured targets. -/
  eq_tgt_of_same_src : ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, G.src e₁ = G.src e₂ →
    ∀ (h₁ : G.tgt e₁ ∈ G.vertexSet) (h₂ : G.tgt e₂ ∈ G.vertexSet),
    toFun ⟨G.tgt e₁, h₁⟩ = toFun ⟨G.tgt e₂, h₂⟩

/-- Number `\tau_G(k)` of flowing `k`-colourings of `G`. -/
@[expose] noncomputable def tau (G : MPDigraph V E) (k : ℕ) : ℕ :=
  Nat.card (G.FlowingColoring k)

/-- Extensionality for `FlowingColoring`. -/
@[ext]
theorem FlowingColoring.ext {G : MPDigraph V E} {k : ℕ} {c₁ c₂ : G.FlowingColoring k}
    (h : c₁.toFun = c₂.toFun) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [mk.injEq]; exact h

end ClassesAndMultipaths

end MPDigraph

end Papers.arxiv_2409_14528
