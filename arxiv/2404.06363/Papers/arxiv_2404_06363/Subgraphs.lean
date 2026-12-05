/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Albin, Joan Lind, Anna Melikyan,
   Pietro Poggi‐Corradini, "Minimizing the Determinant of the Graph Laplacian",
   arXiv:2404.06363, https://arxiv.org/abs/2404.06363v1, DOI: https://doi.org/10.1002/jgt.23275.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.Graph.Eulerian
public import TauCeti.Combinatorics.Graph.Connectivity.Block
public import TauCeti.Combinatorics.Graph.Connectivity.VertexConnectivity

/-!
# Edge-Induced Subgraphs, Block Decomposition, and Subgraph Shrinking

This module develops the combinatorial multigraph infrastructure on `Graph α β` underlying the
characterization of Laplacian determinant bounds, $\beta$-homogeneity, $\beta$-density, and minimal
core deflation in `main.tex`:

1. **Edge-induced subgraphs**: `edgeInduce`, `IsEdgeInducedSubgraph`, and the family
   `edgeInducedSubgraphs` ($\mathcal{S}(G)$) of connected, edge-nonempty, edge-induced
   subgraphs, together with finiteness, connected-component extraction on edge subsets, and the
   spanning-tree intersection bound $|\gamma \cap E(H)| \le |V(H)| - 1$ with equality iff
   $\gamma \cap E(H)$ is a spanning tree of $H$.
2. **Biconnectivity, articulation decomposition, and spanning-tree edge swaps**:
   `IsBiconnected`, equivalence with `Graph.IsVertexConnected 2` when $|V(G)| \ge 3$,
   articulation-vertex decomposition into two edge-disjoint proper subgraphs in $\mathcal{S}(G)$
   meeting at a single vertex when $G$ is not biconnected, and existence of a spanning-tree edge
   swap across any proper nonempty edge cut $E_0 \subsetneq E(G)$ on a biconnected loopless
   multigraph.
3. **Block decomposition**: `blocks` and `blockSubgraph`, biconnectivity and edge
   partition of block subgraphs, the vertex-rank additivity identity
   $\sum_{B} (|V(G_B)| - 1) = |V(G)| - 1$, and the direct-sum decomposition of spanning trees across
   blocks.
4. **Shrunk graphs**: `shrinkSubgraph` ($G / H$), looplessness, connectedness, vertex-count
   reduction $|V(G / H)| + (|V(H)| - 1) = |V(G)|$, and the spanning-tree coupling equivalence
   between $G$, $H$, and $G / H$ for connected vertex-induced subgraphs $H \le G$.

## Main declarations

* `edgeInduce`, `IsEdgeInducedSubgraph`, `edgeInducedSubgraphs`:
  edge-induced subgraphs and the family $\mathcal{S}(G)$.
* `exists_mem_edgeInducedSubgraphs_of_mem`,
  `ncard_inter_edgeSet_le_of_mem_spanningTreeSets`,
  `ncard_inter_edgeSet_eq_iff_mem_spanningTreeSets`:
  component extraction and spanning-tree restriction bounds on $\mathcal{S}(G)$.
* `IsBiconnected`, `isBiconnected_iff_isVertexConnected_two`,
  `exists_articulation_decomp_of_not_isBiconnected`,
  `IsBiconnected.exists_spanningTree_edge_swap`:
  biconnectivity, articulation decomposition, and spanning-tree edge exchange across $E_0$.
* `blocks`, `blockSubgraph`, `iUnion_edgeSet_blockSubgraph`,
  `disjoint_edgeSet_blockSubgraph`, `finsum_ncard_vertexSet_blockSubgraph_sub_one`,
  `mem_spanningTreeSets_iff_forall_blocks`:
  multigraph block decomposition and spanning-tree direct sum.
* `shrinkSubgraph`, `shrinkSubgraph_eq_contractEdges`,
  `ncard_vertexSet_shrinkSubgraph_of_induce_eq`,
  `mem_spanningTreeSets_and_inter_iff_shrinkSubgraph`,
  `union_mem_spanningTreeSets_of_shrinkSubgraph`:
  subgraph shrinking $G / H$ and spanning-tree coupling.

## Source correspondence

Source file: `main.tex`:

* `\label{def:subgraphs}` (lines 555--557): `edgeInduce`, `IsEdgeInducedSubgraph`,
  `edgeInducedSubgraphs`, `ncard_inter_edgeSet_le_of_mem_spanningTreeSets`,
  `ncard_inter_edgeSet_eq_iff_mem_spanningTreeSets`.
* `\label{eq:gamma-decomposition}` (lines 897--900): `blocks`, `blockSubgraph`,
  `finsum_ncard_vertexSet_blockSubgraph_sub_one`,
  `mem_spanningTreeSets_iff_forall_blocks`.
* `\label{cl:tree-norestrict}` (lines 917--942): `IsBiconnected`,
  `IsBiconnected.exists_spanningTree_edge_swap`.
* `\label{lem:sdense-is-shomogeneous}` articulation step (lines 1081--1088):
  `exists_articulation_decomp_of_not_isBiconnected`.
* `\label{thm:mincore}` shrunk-graph deflation infrastructure (lines 1182--1212):
  `shrinkSubgraph`, `shrinkSubgraph_eq_contractEdges`,
  `edgeSet_shrinkSubgraph_of_induce_eq`,
  `ncard_vertexSet_shrinkSubgraph_of_induce_eq`,
  `mem_spanningTreeSets_and_inter_iff_shrinkSubgraph`,
  `union_mem_spanningTreeSets_of_shrinkSubgraph`.

## Formalization Notes

None.
-/

public section

open Graph Set Matroid
open scoped Graph Matroid

universe u v

namespace Papers.arxiv_2404_06363

/-! ### 1. Edge-Induced Subgraphs -/

section EdgeInduce

variable {α : Type u} {β : Type v} {G H : Graph α β} {F : Set β} {e : β} {x y : α}

/-- The edge-induced subgraph of `G` on `F`, obtained by restricting `G` to `F` and deleting all
isolated vertices (`(G.restrict F).activeVertexSet`). -/
def edgeInduce (G : Graph α β) (F : Set β) : Graph α β :=
  (G.restrict F).induce (G.restrict F).activeVertexSet

/-- Unfolding characterization of `edgeInduce`. -/
theorem edgeInduce_def (G : Graph α β) (F : Set β) :
    edgeInduce G F = (G.restrict F).induce (G.restrict F).activeVertexSet := by rfl

/-- The vertex set of `G.edgeInduce F` is `(G.restrict F).activeVertexSet`. -/
@[simp, grind =]
theorem vertexSet_edgeInduce (G : Graph α β) (F : Set β) :
    V(edgeInduce G F) = (G.restrict F).activeVertexSet := by rfl

/-- A vertex belongs to `V(G.edgeInduce F)` if and only if it is incident in `G` to an edge in
`F`. -/
theorem mem_vertexSet_edgeInduce_iff :
    x ∈ V(edgeInduce G F) ↔ ∃ e ∈ F, G.Inc e x := by
  rw [vertexSet_edgeInduce, mem_activeVertexSet_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨e, heF, hex⟩ ↦ ⟨e, ?_⟩⟩
  · rw [mem_incidenceSet, restrict_inc] at he
    exact ⟨e, he.2, he.1⟩
  · rw [mem_incidenceSet, restrict_inc]
    exact ⟨hex, heF⟩

/-- An edge `e` links `x` and `y` in `G.edgeInduce F` if and only if `G.IsLink e x y` and
`e ∈ F`. -/
@[simp, grind =]
theorem edgeInduce_isLink (G : Graph α β) (F : Set β) (e : β) (x y : α) :
    (edgeInduce G F).IsLink e x y ↔ G.IsLink e x y ∧ e ∈ F := by
  simp only [edgeInduce, induce_isLink, restrict_isLink]
  refine ⟨fun ⟨⟨heF, hxy⟩, _, _⟩ ↦ ⟨hxy, heF⟩, fun ⟨hxy, heF⟩ ↦ ⟨⟨heF, hxy⟩, ?_, ?_⟩⟩
  · exact mem_vertexSet_edgeInduce_iff.mpr ⟨e, heF, hxy.inc_left⟩
  · exact mem_vertexSet_edgeInduce_iff.mpr ⟨e, heF, hxy.inc_right⟩

/-- The edge set of `G.edgeInduce F` is `E(G) ∩ F`. -/
@[simp, grind =]
theorem edgeSet_edgeInduce (G : Graph α β) (F : Set β) :
    E(edgeInduce G F) = E(G) ∩ F := by
  refine Subset.antisymm (fun e he ↦ ?_) (fun e ⟨heG, heF⟩ ↦ ?_)
  · obtain ⟨x, y, hxy⟩ := (edgeInduce G F).exists_isLink_of_mem_edgeSet he
    rw [edgeInduce_isLink] at hxy
    exact ⟨hxy.1.edge_mem, hxy.2⟩
  · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heG
    exact ((edgeInduce_isLink G F e x y).mpr ⟨hxy, heF⟩).edge_mem

/-- For `F ⊆ E(G)`, the edge set of `G.edgeInduce F` is `F`. -/
theorem edgeSet_edgeInduce_of_subset (hF : F ⊆ E(G)) : E(edgeInduce G F) = F := by
  rw [edgeSet_edgeInduce, inter_eq_right.mpr hF]

/-- Every edge-induced subgraph `G.edgeInduce F` is a subgraph of `G`. -/
theorem edgeInduce_le (G : Graph α β) (F : Set β) : edgeInduce G F ≤ G :=
  ((G.restrict F).induce_le (G.restrict F).activeVertexSet_subset_vertexSet).trans restrict_le

/-- An edge-induced subgraph of a loopless multigraph is loopless. -/
scoped instance loopless_edgeInduce [G.Loopless] : (edgeInduce G F).Loopless :=
  Loopless.anti (edgeInduce_le G F)

private lemma vertexSet_eq_activeVertexSet_of_connected_nonempty (hG : G.Connected)
    (hE : E(G).Nonempty) : V(G) = G.activeVertexSet := by
  refine Subset.antisymm (fun x hx ↦ ?_) G.activeVertexSet_subset_vertexSet
  obtain ⟨e, he⟩ := hE
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
  by_cases hxu : x = u
  · exact mem_activeVertexSet_iff.mpr ⟨e, hxu ▸ huv.inc_left⟩
  · obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hG.reachable hx huv.left_mem)
    cases p with
    | nil => exact (hxu rfl).elim
    | cons f hf _ => exact mem_activeVertexSet_iff.mpr ⟨f, hf.inc_left⟩

/-- A connected multigraph with at least one edge coincides with `G.edgeInduce E(G)`. -/
theorem edgeInduce_edgeSet_of_connected_nonempty (hG : G.Connected) (hE : E(G).Nonempty) :
    edgeInduce G E(G) = G := by
  rw [edgeInduce_def, restrict_self, ← vertexSet_eq_activeVertexSet_of_connected_nonempty hG hE,
    induce_vertexSet]

/-- `H` is an edge-induced subgraph of `G` if `H ≤ G` and `H` has no isolated vertices
(`V(H) = H.activeVertexSet`). -/
def IsEdgeInducedSubgraph (G H : Graph α β) : Prop :=
  H ≤ G ∧ V(H) = H.activeVertexSet

/-- Unfolding characterization of `IsEdgeInducedSubgraph`. -/
theorem isEdgeInducedSubgraph_def (G H : Graph α β) :
    IsEdgeInducedSubgraph G H ↔ H ≤ G ∧ V(H) = H.activeVertexSet := Iff.rfl

/-- Every `G.edgeInduce F` is an edge-induced subgraph of `G`. -/
theorem isEdgeInducedSubgraph_edgeInduce (G : Graph α β) (F : Set β) :
    IsEdgeInducedSubgraph G (edgeInduce G F) := by
  refine ⟨edgeInduce_le G F, Subset.antisymm (fun x hx ↦ ?_)
    (edgeInduce G F).activeVertexSet_subset_vertexSet⟩
  obtain ⟨e, heF, y, hxy⟩ := mem_vertexSet_edgeInduce_iff.mp hx
  exact mem_activeVertexSet_iff.mpr ⟨e, y, (edgeInduce_isLink G F e x y).mpr ⟨hxy, heF⟩⟩

/-- `H` is an edge-induced subgraph of `G` if and only if `H = G.edgeInduce E(H)`. -/
theorem isEdgeInducedSubgraph_iff_eq_edgeInduce :
    IsEdgeInducedSubgraph G H ↔ H = edgeInduce G E(H) := by
  refine ⟨fun ⟨hHG, hVH⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · refine (Compatible.of_le_le hHG (edgeInduce_le G E(H))).ext ?_ ?_
    · ext x
      rw [hVH, mem_activeVertexSet_iff, mem_vertexSet_edgeInduce_iff]
      refine ⟨fun ⟨e, he⟩ ↦ ⟨e, he.edge_mem, he.mono hHG⟩,
        fun ⟨e, heH, hex⟩ ↦ ⟨e, (hHG.inc_congr heH).mpr hex⟩⟩
    · rw [edgeSet_edgeInduce, inter_eq_right.mpr hHG.edgeSet_mono]
  · rw [isEdgeInducedSubgraph_def]
    refine ⟨hEq ▸ (edgeInduce_le G) E(H), ?_⟩
    have hind := (isEdgeInducedSubgraph_edgeInduce G E(H)).2
    rwa [← hEq] at hind

/-- The family `𝒮(G)` of all connected, edge-nonempty, edge-induced subgraphs of `G`. -/
def edgeInducedSubgraphs (G : Graph α β) : Set (Graph α β) :=
  {H : Graph α β | IsEdgeInducedSubgraph G H ∧ H.Connected ∧ E(H).Nonempty}

/-- Unfolding characterization of `edgeInducedSubgraphs`. -/
theorem edgeInducedSubgraphs_def (G : Graph α β) :
    edgeInducedSubgraphs G =
      {H : Graph α β | IsEdgeInducedSubgraph G H ∧ H.Connected ∧ E(H).Nonempty} := by rfl

/-- Membership in `G.edgeInducedSubgraphs` holds iff `H` is a connected, edge-nonempty,
edge-induced subgraph of `G`. -/
@[simp, grind =]
theorem mem_edgeInducedSubgraphs_iff :
    H ∈ edgeInducedSubgraphs G ↔ IsEdgeInducedSubgraph G H ∧ H.Connected ∧ E(H).Nonempty :=
  Iff.rfl

/-- When `E(G)` is finite, the family `G.edgeInducedSubgraphs` is finite. -/
theorem finite_edgeInducedSubgraphs [Finite E(G)] : (edgeInducedSubgraphs G).Finite := by
  have himg : (Graph.edgeSet '' (edgeInducedSubgraphs G)).Finite :=
    (Set.toFinite E(G)).powerset.subset fun _ ⟨H, hH, hEq⟩ ↦ hEq ▸ hH.1.1.edgeSet_mono
  refine himg.of_finite_image fun H₁ hH₁ H₂ hH₂ hEq ↦ ?_
  rw [isEdgeInducedSubgraph_iff_eq_edgeInduce.mp hH₁.1,
    isEdgeInducedSubgraph_iff_eq_edgeInduce.mp hH₂.1, hEq]

/-- A connected, edge-nonempty multigraph `G` belongs to `G.edgeInducedSubgraphs`. -/
theorem self_mem_edgeInducedSubgraphs (hG : G.Connected) (hE : E(G).Nonempty) :
    G ∈ edgeInducedSubgraphs G :=
  ⟨isEdgeInducedSubgraph_iff_eq_edgeInduce.mpr
    (edgeInduce_edgeSet_of_connected_nonempty hG hE).symm, hG, hE⟩

/-- For `H ∈ G.edgeInducedSubgraphs` inside a connected, edge-nonempty multigraph `G`, `H = G`
holds if and only if `E(H) = E(G)`. -/
theorem eq_self_iff_edgeSet_eq_of_mem_edgeInducedSubgraphs (hG : G.Connected) (hE : E(G).Nonempty)
    (hH : H ∈ edgeInducedSubgraphs G) : H = G ↔ E(H) = E(G) :=
  ⟨congrArg Graph.edgeSet, fun hEq ↦ by
    rw [isEdgeInducedSubgraph_iff_eq_edgeInduce.mp hH.1, hEq,
      edgeInduce_edgeSet_of_connected_nonempty hG hE]⟩

/-- Every subgraph `H ∈ G.edgeInducedSubgraphs` of a loopless multigraph `G` has at least two
distinct actual vertices. -/
theorem vertexSet_nontrivial_of_mem_edgeInducedSubgraphs [G.Loopless]
    (hH : H ∈ edgeInducedSubgraphs G) : V(H).Nontrivial := by
  have : H.Loopless := Loopless.anti hH.1.1
  exact vertexSet_nontrivial_of_edgeSet_nonempty_of_loopless hH.2.2

/-- Every subgraph `H ∈ G.edgeInducedSubgraphs` of a finite-vertex loopless multigraph `G` satisfies
`2 ≤ V(H).ncard`. -/
theorem two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs [Finite V(G)] [G.Loopless]
    (hH : H ∈ edgeInducedSubgraphs G) : 2 ≤ V(H).ncard := by
  obtain ⟨u, hu, v, hv, huv⟩ := vertexSet_nontrivial_of_mem_edgeInducedSubgraphs hH
  have hsub : ({u, v} : Set α) ⊆ V(H) := pair_subset hu hv
  have hle := ncard_le_ncard hsub ((Set.toFinite V(G)).subset hH.1.1.vertexSet_mono)
  rwa [ncard_pair huv] at hle

/-- Connected-component extraction for an edge subset `F ⊆ E(G)`: every edge `e ∈ F` belongs to a
connected edge-induced subgraph `H ∈ G.edgeInducedSubgraphs` with `E(H) ⊆ F` and closed under
incidence with edges of `F`. -/
theorem exists_mem_edgeInducedSubgraphs_of_mem (hF : F ⊆ E(G)) (he : e ∈ F) :
    ∃ H ∈ edgeInducedSubgraphs G, e ∈ E(H) ∧ E(H) ⊆ F ∧
      ∀ f ∈ F, ∀ x ∈ V(H), G.Inc f x → f ∈ E(H) := by
  let K : Graph α β := edgeInduce G F
  have heK : e ∈ E(K) := by rw [edgeSet_edgeInduce]; exact ⟨hF he, he⟩
  obtain ⟨u, v, huv⟩ := K.exists_isLink_of_mem_edgeSet heK
  let C := K.connectedComponentOf u huv.left_mem
  have hCK : C.1 ≤c K := C.property.isClosedSubgraph
  have hHG : C.1 ≤ G := hCK.le.trans (edgeInduce_le G F)
  have heC : e ∈ E(C.1) :=
    hCK.closed huv.inc_left (K.mem_vertexSet_connectedComponentOf_self huv.left_mem)
  have hVC : V(C.1) = C.1.activeVertexSet :=
    vertexSet_eq_activeVertexSet_of_connected_nonempty C.property.connected ⟨e, heC⟩
  refine ⟨C.1, ⟨⟨hHG, hVC⟩, C.property.connected, ⟨e, heC⟩⟩, heC,
    hCK.le.edgeSet_mono.trans (by rw [edgeSet_edgeInduce]; exact inter_subset_right), ?_⟩
  intro f hfF x hxC ⟨w, hfxw⟩
  exact hCK.closed ⟨w, (edgeInduce_isLink G F f x w).mpr ⟨hfxw, hfF⟩⟩ hxC

end EdgeInduce

section SpanningTreeIntersection

variable {α : Type u} {β : Type v} {G H : Graph α β} {γ : Set β}

private lemma ncard_vertexSet_eq_ncard_inter_add_componentCount [Finite V(G)]
    (hγ : γ ∈ G.spanningTreeSets) (hH : H ≤ G) :
    V(H).ncard = (γ ∩ E(H)).ncard + (H.restrict (γ ∩ E(H))).componentCount := by
  have hVH : Finite V(H) := ((Set.toFinite V(G)).subset hH.vertexSet_mono).to_subtype
  have hVHr : Finite V(H.restrict (γ ∩ E(H))) := by simpa only [vertexSet_restrict] using hVH
  have hle : H.restrict (γ ∩ E(H)) ≤ G.restrict γ :=
    ⟨hH.vertexSet_mono, fun _ _ _ ⟨he, hxy⟩ ↦ ⟨he.1, hxy.mono hH⟩⟩
  have hfor : (H.restrict (γ ∩ E(H))).IsForest := hγ.2.isTree.isForest.anti hle
  have hident := hfor.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  rwa [vertexSet_restrict, edgeSet_restrict, inter_eq_right.mpr inter_subset_right] at hident

/-- For any spanning tree `γ ∈ G.spanningTreeSets` of a finite multigraph `G` and any
`H ∈ G.edgeInducedSubgraphs`, the intersection `γ ∩ E(H)` has at most `V(H).ncard - 1` edges. -/
theorem ncard_inter_edgeSet_le_of_mem_spanningTreeSets [Finite V(G)]
    (hγ : γ ∈ G.spanningTreeSets) (hH : H ∈ edgeInducedSubgraphs G) :
    (γ ∩ E(H)).ncard ≤ V(H).ncard - 1 := by
  have hident := ncard_vertexSet_eq_ncard_inter_add_componentCount hγ hH.1.1
  have hVH : Finite V(H.restrict (γ ∩ E(H))) := by
    rw [vertexSet_restrict]
    exact ((Set.toFinite V(G)).subset hH.1.1.vertexSet_mono).to_subtype
  have hc_ne : (H.restrict (γ ∩ E(H))).componentCount ≠ 0 := by
    rw [ne_eq, componentCount_eq_zero_iff, vertexSet_restrict]
    exact hH.2.1.nonempty.ne_empty
  omega

/-- For any spanning tree `γ ∈ G.spanningTreeSets` of a finite multigraph `G` and any
`H ∈ G.edgeInducedSubgraphs`, `(γ ∩ E(H)).ncard = V(H).ncard - 1` holds if and only if
`γ ∩ E(H)` is a spanning tree of `H`. -/
theorem ncard_inter_edgeSet_eq_iff_mem_spanningTreeSets [Finite V(G)] [Finite E(G)]
    (hγ : γ ∈ G.spanningTreeSets) (hH : H ∈ edgeInducedSubgraphs G) :
    (γ ∩ E(H)).ncard = V(H).ncard - 1 ↔ γ ∩ E(H) ∈ H.spanningTreeSets := by
  have hVH : Finite V(H) := ((Set.toFinite V(G)).subset hH.1.1.vertexSet_mono).to_subtype
  have hEH : Finite E(H) := ((Set.toFinite E(G)).subset hH.1.1.edgeSet_mono).to_subtype
  have hident := ncard_vertexSet_eq_ncard_inter_add_componentCount hγ hH.1.1
  have hVpos : 1 ≤ V(H).ncard :=
    (ncard_pos ((Set.toFinite V(G)).subset hH.1.1.vertexSet_mono)).mpr hH.2.1.nonempty
  rw [mem_spanningTreeSets_iff_connected_and_ncard, ← componentCount_eq_one_iff]
  refine ⟨fun hEq ↦ ⟨inter_subset_right, by omega, by omega⟩, fun ⟨_, _, hcard⟩ ↦ by omega⟩

end SpanningTreeIntersection

/-! ### 2. Biconnectivity, Articulation Decomposition, and Spanning-Tree Edge Swaps -/

section Biconnectivity

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A multigraph `G` is biconnected if it is connected, has at least two actual vertices, and has
no cut vertices. -/
def IsBiconnected (G : Graph α β) : Prop :=
  G.Connected ∧ V(G).Nontrivial ∧ ∀ v : V(G), ¬ G.IsCutVertex v

/-- Unfolding characterization of `IsBiconnected`. -/
theorem isBiconnected_def (G : Graph α β) :
    IsBiconnected G ↔ G.Connected ∧ V(G).Nontrivial ∧ ∀ v : V(G), ¬ G.IsCutVertex v := Iff.rfl

/-- Every biconnected multigraph is connected. -/
theorem IsBiconnected.connected (hG : IsBiconnected G) : G.Connected := hG.1

/-- Every biconnected multigraph has a nontrivial vertex set. -/
theorem IsBiconnected.vertexSet_nontrivial (hG : IsBiconnected G) : V(G).Nontrivial := hG.2.1

/-- No ambient point is a cut vertex of a biconnected multigraph. -/
theorem IsBiconnected.not_isCutVertex (hG : IsBiconnected G) (v : α) : ¬ G.IsCutVertex v :=
  fun hv ↦ hG.2.2 ⟨v, hv.mem_vertexSet⟩ hv

/-- Every biconnected multigraph has at least one edge. -/
theorem IsBiconnected.edgeSet_nonempty (hG : IsBiconnected G) : E(G).Nonempty := by
  obtain ⟨u, hu, v, hv, huv⟩ := hG.vertexSet_nontrivial
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hG.connected.reachable hu hv)
  cases p with
  | nil => exact (huv rfl).elim
  | cons e h _ => exact ⟨e, h.edge_mem⟩

/-- Every `2`-vertex-connected multigraph is biconnected. -/
theorem isBiconnected_of_isVertexConnected (h : G.IsVertexConnected 2) : IsBiconnected G := by
  have h1 : G.Connected ∧ V(G).Nontrivial := isVertexConnected_one.mp (h.anti (by decide))
  have h2 := SimpleGraph.isVertexConnected_two_iff.mp h
  exact ⟨h1.1, h1.2, fun v hv ↦ h2.2.2 v ((G.isCutVertex_iff_toSimpleGraph_isCutVertex v.2).mp hv)⟩

/-- On a finite-vertex multigraph with `3 ≤ V(G).ncard`, biconnectivity is equivalent to
`2`-vertex-connectivity (`G.IsVertexConnected 2`). -/
theorem isBiconnected_iff_isVertexConnected_two [Finite V(G)] (hV : 3 ≤ V(G).ncard) :
    IsBiconnected G ↔ G.IsVertexConnected 2 := by
  refine ⟨fun hG ↦ SimpleGraph.isVertexConnected_two_iff.mpr ⟨?_, ?_, ?_⟩,
    isBiconnected_of_isVertexConnected⟩
  · rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]
    exact_mod_cast hV
  · exact connected_iff_toSimpleGraph_connected.mp hG.connected
  · exact fun v hv ↦ hG.2.2 v ((G.isCutVertex_iff_toSimpleGraph_isCutVertex v.2).mpr hv)

private lemma reachable_induce_insert_of_closed (hG : G.Connected) {v₀ : α} (hv₀ : v₀ ∈ V(G))
    {C₀ : Graph α β} (hC₀ : C₀ ≤c G.deleteVerts {v₀}) :
    (∀ a ∈ insert v₀ V(C₀), (G.induce (insert v₀ V(C₀))).Reachable a v₀) ∧
      (∀ a ∈ insert v₀ (V(G) \ insert v₀ V(C₀)),
        (G.induce (insert v₀ (V(G) \ insert v₀ V(C₀)))).Reachable a v₀) := by
  let V₁ : Set α := insert v₀ V(C₀)
  let V₂ : Set α := insert v₀ (V(G) \ V₁)
  have hV₁G : V₁ ⊆ V(G) :=
    insert_subset hv₀ (hC₀.le.vertexSet_mono.trans deleteVerts_le.vertexSet_mono)
  have hV₂G : V₂ ⊆ V(G) := insert_subset hv₀ sdiff_subset
  have hv₀₁ : v₀ ∈ V(G.induce V₁) := mem_insert v₀ _
  have hv₀₂ : v₀ ∈ V(G.induce V₂) := mem_insert v₀ _
  have hwalk₁ : ∀ {a c : α}, G.Walk a c → c = v₀ → a ∈ V₁ → (G.induce V₁).Reachable a v₀ := by
    intro a c p
    induction p with
    | nil => rintro rfl _; exact Reachable.refl hv₀₁
    | @cons a b _ e hab _ ih =>
      intro hcv ha
      by_cases hav : a = v₀
      · subst hav; exact Reachable.refl hv₀₁
      · have haC : a ∈ V(C₀) := ha.resolve_left hav
        by_cases hbv : b = v₀
        · subst hbv
          exact IsLink.reachable (e := e)
            ((G.induce_isLink V₁ e a b).mpr ⟨hab, Or.inr haC, mem_insert b _⟩)
        · have hdel : (G.deleteVerts {v₀}).IsLink e a b := by
            rw [deleteVerts_isLink]; exact ⟨hab, hav, hbv⟩
          have hbC : b ∈ V(C₀) := (hC₀.mem_iff_of_isLink hdel).mp haC
          exact (IsLink.reachable (e := e)
            ((G.induce_isLink V₁ e a b).mpr ⟨hab, Or.inr haC, Or.inr hbC⟩)).trans
            (ih hcv (Or.inr hbC))
  have hwalk₂ : ∀ {a c : α}, G.Walk a c → c = v₀ → a ∈ V₂ → (G.induce V₂).Reachable a v₀ := by
    intro a c p
    induction p with
    | nil => rintro rfl _; exact Reachable.refl hv₀₂
    | @cons a b _ e hab _ ih =>
      intro hcv ha
      by_cases hav : a = v₀
      · subst hav; exact Reachable.refl hv₀₂
      · have ha' : a ∈ V(G) \ V₁ := ha.resolve_left hav
        by_cases hbv : b = v₀
        · subst hbv
          exact IsLink.reachable (e := e)
            ((G.induce_isLink V₂ e a b).mpr ⟨hab, Or.inr ha', mem_insert b _⟩)
        · have hdel : (G.deleteVerts {v₀}).IsLink e a b := by
            rw [deleteVerts_isLink]; exact ⟨hab, hav, hbv⟩
          have hbC : b ∉ V(C₀) := fun hbC ↦ ha'.2 (Or.inr ((hC₀.mem_iff_of_isLink hdel).mpr hbC))
          have hb₂ : b ∈ V₂ := Or.inr ⟨hab.right_mem, fun hb₁ ↦ hb₁.elim hbv hbC⟩
          exact (IsLink.reachable (e := e)
            ((G.induce_isLink V₂ e a b).mpr ⟨hab, Or.inr ha', hb₂⟩)).trans (ih hcv hb₂)
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hG.reachable (hV₁G ha) hv₀)
    exact hwalk₁ p rfl ha
  · obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hG.reachable (hV₂G ha) hv₀)
    exact hwalk₂ p rfl ha

/-- **Articulation decomposition**: every connected, vertex-nontrivial, loopless finite-vertex
multigraph `G` that is not biconnected splits into two proper subgraphs
`H₁, H₂ ∈ G.edgeInducedSubgraphs` whose edge sets partition `E(G)` and whose vertex sets meet at a
single articulation vertex (`(V(H₁) ∩ V(H₂)).ncard = 1` and
`V(H₁).ncard + V(H₂).ncard = V(G).ncard + 1`). -/
theorem exists_articulation_decomp_of_not_isBiconnected [Finite V(G)] [G.Loopless]
    (hG : G.Connected) (hV : V(G).Nontrivial) (hnbi : ¬ IsBiconnected G) :
    ∃ H₁ ∈ edgeInducedSubgraphs G, ∃ H₂ ∈ edgeInducedSubgraphs G,
      H₁ ≠ G ∧ H₂ ≠ G ∧ E(H₁) ∪ E(H₂) = E(G) ∧ Disjoint E(H₁) E(H₂) ∧
      (V(H₁) ∩ V(H₂)).ncard = 1 ∧ V(H₁).ncard + V(H₂).ncard = V(G).ncard + 1 := by
  have hex_cut : ∃ v : V(G), G.IsCutVertex v := by
    by_contra! hall; exact hnbi ⟨hG, hV, hall⟩
  obtain ⟨⟨v₀, hv₀⟩, hcut⟩ := hex_cut
  obtain ⟨u, w, huv, hwv, huw, hnreach⟩ := isCutVertex_def.mp hcut
  have hu' : u ∈ V(G.deleteVerts {v₀}) := by
    rw [vertexSet_deleteVerts]; exact ⟨huw.left_mem, huv⟩
  let C := (G.deleteVerts {v₀}).connectedComponentOf u hu'
  have hC₀ : C.1 ≤c G.deleteVerts {v₀} := C.property.isClosedSubgraph
  have huC : u ∈ V(C.1) := (G.deleteVerts {v₀}).mem_vertexSet_connectedComponentOf_self hu'
  have hwC : w ∉ V(C.1) := fun hwC ↦
    hnreach (((G.deleteVerts {v₀}).mem_vertexSet_connectedComponentOf_iff hu').mp hwC)
  let V₁ : Set α := insert v₀ V(C.1)
  let V₂ : Set α := insert v₀ (V(G) \ V₁)
  have hV₁G : V₁ ⊆ V(G) :=
    insert_subset hv₀ (hC₀.le.vertexSet_mono.trans deleteVerts_le.vertexSet_mono)
  have hV₂G : V₂ ⊆ V(G) := insert_subset hv₀ sdiff_subset
  have hVunion : V₁ ∪ V₂ = V(G) := by
    refine Subset.antisymm (union_subset hV₁G hV₂G) fun x hx ↦ ?_
    by_cases hx₁ : x ∈ V₁
    · exact Or.inl hx₁
    · exact Or.inr (Or.inr ⟨hx, hx₁⟩)
  have hVinter : V₁ ∩ V₂ = {v₀} := by
    ext x
    simp only [V₂, mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨hx₁, hx₂⟩ ↦ hx₂.elim id fun h ↦ (h.2 hx₁).elim,
      fun hxv ↦ by subst hxv; exact ⟨mem_insert x _, Or.inl rfl⟩⟩
  obtain ⟨hr₁, hr₂⟩ := reachable_induce_insert_of_closed hG hv₀ hC₀
  let H₁ : Graph α β := G.induce V₁
  let H₂ : Graph α β := G.induce V₂
  have hH₁conn : H₁.Connected := connected_iff_forall_reachable.mpr
    ⟨⟨v₀, mem_insert v₀ _⟩, fun a b ha hb ↦ (hr₁ a ha).trans (hr₁ b hb).symm⟩
  have hH₂conn : H₂.Connected := connected_iff_forall_reachable.mpr
    ⟨⟨v₀, mem_insert v₀ _⟩, fun a b ha hb ↦ (hr₂ a ha).trans (hr₂ b hb).symm⟩
  have hwV₁ : w ∉ V₁ := fun h ↦ h.elim hwv hwC
  have hwV₂ : w ∈ V₂ := Or.inr ⟨huw.right_mem, hwV₁⟩
  have hEH₁ : E(H₁).Nonempty := by
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hH₁conn.reachable (Or.inr huC) (mem_insert v₀ _))
    cases p with
    | nil => exact (huv rfl).elim
    | cons e h _ => exact ⟨e, h.edge_mem⟩
  have hEH₂ : E(H₂).Nonempty := by
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hH₂conn.reachable hwV₂ (mem_insert v₀ _))
    cases p with
    | nil => exact (hwv rfl).elim
    | cons e h _ => exact ⟨e, h.edge_mem⟩
  have hH₁S : H₁ ∈ edgeInducedSubgraphs G :=
    ⟨⟨G.induce_le hV₁G, vertexSet_eq_activeVertexSet_of_connected_nonempty hH₁conn hEH₁⟩,
      hH₁conn, hEH₁⟩
  have hH₂S : H₂ ∈ edgeInducedSubgraphs G :=
    ⟨⟨G.induce_le hV₂G, vertexSet_eq_activeVertexSet_of_connected_nonempty hH₂conn hEH₂⟩,
      hH₂conn, hEH₂⟩
  have hH₁ne : H₁ ≠ G := fun hEq ↦ by
    have hVeq : V₁ = V(G) := congrArg Graph.vertexSet hEq
    exact hwV₁ (hVeq.symm ▸ huw.right_mem)
  have hH₂ne : H₂ ≠ G := fun hEq ↦ by
    have hVeq : V₂ = V(G) := congrArg Graph.vertexSet hEq
    have huV₂ : u ∈ V₂ := hVeq.symm ▸ huw.left_mem
    have huv₀ : u ∈ ({v₀} : Set α) := hVinter ▸ ⟨Or.inr huC, huV₂⟩
    exact huv huv₀
  have hEunion : E(H₁) ∪ E(H₂) = E(G) := by
    refine Subset.antisymm
      (union_subset (G.induce_le hV₁G).edgeSet_mono (G.induce_le hV₂G).edgeSet_mono) fun e he ↦ ?_
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    by_cases hxv : x = v₀
    · subst hxv
      rcases (hVunion ▸ hxy.right_mem : y ∈ V₁ ∪ V₂) with hy₁ | hy₂
      · exact Or.inl ⟨x, y, hxy, mem_insert x _, hy₁⟩
      · exact Or.inr ⟨x, y, hxy, mem_insert x _, hy₂⟩
    · by_cases hyv : y = v₀
      · subst hyv
        rcases (hVunion ▸ hxy.left_mem : x ∈ V₁ ∪ V₂) with hx₁ | hx₂
        · exact Or.inl ⟨x, y, hxy, hx₁, mem_insert y _⟩
        · exact Or.inr ⟨x, y, hxy, hx₂, mem_insert y _⟩
      · have hdel : (G.deleteVerts {v₀}).IsLink e x y := by
          rw [deleteVerts_isLink]; exact ⟨hxy, hxv, hyv⟩
        by_cases hxC : x ∈ V(C.1)
        · exact Or.inl ⟨x, y, hxy, Or.inr hxC, Or.inr ((hC₀.mem_iff_of_isLink hdel).mp hxC)⟩
        · have hyC : y ∉ V(C.1) := fun hyC ↦ hxC ((hC₀.mem_iff_of_isLink hdel).mpr hyC)
          exact Or.inr ⟨x, y, hxy, Or.inr ⟨hxy.left_mem, fun h ↦ h.elim hxv hxC⟩,
            Or.inr ⟨hxy.right_mem, fun h ↦ h.elim hyv hyC⟩⟩
  have hEdisj : Disjoint E(H₁) E(H₂) := disjoint_left.mpr fun e he₁ he₂ ↦ by
    obtain ⟨x, y, hxy, hx₁, hy₁⟩ := he₁
    have hxy₂ : H₂.IsLink e x y := ((G.induce_le hV₂G).isLink_iff he₂).mpr hxy
    have hxv₀ : x = v₀ := by
      have : x ∈ V₁ ∩ V₂ := ⟨hx₁, hxy₂.2.1⟩
      rwa [hVinter, mem_singleton_iff] at this
    have hyv₀ : y = v₀ := by
      have : y ∈ V₁ ∩ V₂ := ⟨hy₁, hxy₂.2.2⟩
      rwa [hVinter, mem_singleton_iff] at this
    exact hxy.ne (hxv₀.trans hyv₀.symm)
  have hV₁fin : V₁.Finite := (Set.toFinite V(G)).subset hV₁G
  have hV₂fin : V₂.Finite := (Set.toFinite V(G)).subset hV₂G
  have hncard_inter : (V(H₁) ∩ V(H₂)).ncard = 1 := by
    change (V₁ ∩ V₂).ncard = 1
    rw [hVinter, ncard_singleton]
  have hncard_sum : V(H₁).ncard + V(H₂).ncard = V(G).ncard + 1 := by
    have hadd := ncard_union_add_ncard_inter V₁ V₂ hV₁fin hV₂fin
    rw [hVunion, hVinter, ncard_singleton] at hadd
    exact hadd.symm
  exact ⟨H₁, hH₁S, H₂, hH₂S, hH₁ne, hH₂ne, hEunion, hEdisj, hncard_inter, hncard_sum⟩

private lemma exists_boundary_isLink_of_connected (hG : G.Connected) {X : Set α}
    {z a : α} (hzG : z ∈ V(G)) (hzX : z ∉ X) (haG : a ∈ V(G)) (haX : a ∈ X) :
    ∃ e x y, G.IsLink e x y ∧ x ∉ X ∧ y ∈ X := by
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hG.reachable hzG haG)
  clear hzG haG
  induction p with
  | nil => exact (hzX haX).elim
  | @cons x y _ e hxy _ ih =>
    by_cases hyX : y ∈ X
    · exact ⟨e, x, y, hxy, hzX, hyX⟩
    · exact ih hyX haX

private lemma exists_isCycle_crossing_of_isBiconnected [G.Loopless] (hG : IsBiconnected G)
    {E₀ : Set β} (hE₀_sub : E₀ ⊆ E(G)) (hE₀_ne : E₀.Nonempty)
    (hE₀_proper : (E(G) \ E₀).Nonempty) :
    ∃ (u : α) (c : G.Walk u u) (ePos eNeg : β),
      c.IsCycle ∧ ePos ∈ E(G) \ E₀ ∧ eNeg ∈ E₀ ∧ ePos ∈ c.edges ∧ eNeg ∈ c.edges := by
  classical
  obtain ⟨e₀, he₀⟩ := hE₀_proper
  obtain ⟨A, hAS, -, hAE, hAclosed⟩ :=
    exists_mem_edgeInducedSubgraphs_of_mem (sdiff_subset : E(G) \ E₀ ⊆ E(G)) he₀
  have hAG : A ≤ G := hAS.1.1
  by_cases hcase1 : ∃ eNeg ∈ E₀, ∃ x ∈ V(A), ∃ y ∈ V(A), G.IsLink eNeg x y
  · obtain ⟨eNeg, heNeg, x, hxA, y, hyA, hxy⟩ := hcase1
    obtain ⟨-, ⟨q⟩⟩ := reachable_def.mp (hAS.2.1.reachable hyA hxA)
    let p : A.Walk y x := q.bypass
    have hp_path : (p.mapLe hAG).IsPath := (Walk.isPath_mapLe hAG p).mpr q.bypass_isPath
    have hp_ne : ¬ p.Nil := fun hnil ↦ hxy.ne hnil.eq.symm
    obtain ⟨ePos, hePos_p⟩ : ∃ ePos, ePos ∈ p.edges := by
      cases h_eq : p with
      | nil => exact (hp_ne (h_eq ▸ Walk.Nil.nil)).elim
      | cons e _ _ => exact ⟨e, by simp⟩
    have hp_sub : ∀ f ∈ (p.mapLe hAG).edges, f ∈ E(G) \ E₀ := by
      intro f hf
      rw [Walk.edges_mapLe_eq_edges] at hf
      exact hAE (p.edges_subset_edgeSet hf)
    have heNeg_not : eNeg ∉ (p.mapLe hAG).edges := fun hm ↦ (hp_sub eNeg hm).2 heNeg
    let c : G.Walk x x := .cons eNeg hxy (p.mapLe hAG)
    have hc : c.IsCycle := (Walk.cons_isCycle_iff eNeg hxy (p.mapLe hAG)).mpr ⟨hp_path, heNeg_not⟩
    refine ⟨x, c, ePos, eNeg, hc, hp_sub ePos (by simpa using hePos_p), heNeg, ?_, by simp [c]⟩
    simp [c, hePos_p]
  · push Not at hcase1
    have hVne : (V(G) \ V(A)).Nonempty := by
      obtain ⟨eNeg, heNeg⟩ := hE₀_ne
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (hE₀_sub heNeg)
      by_cases hxA : x ∈ V(A)
      · refine ⟨y, hxy.right_mem, fun hyA ↦ hcase1 eNeg heNeg x hxA y hyA hxy⟩
      · exact ⟨x, hxy.left_mem, hxA⟩
    obtain ⟨z, hzG, hzA⟩ := hVne
    obtain ⟨a₀, ha₀A⟩ := hAS.2.1.nonempty
    obtain ⟨e₁, x₁, y₁, he₁, hx₁A, hy₁A⟩ :=
      exists_boundary_isLink_of_connected hG.connected hzG hzA (hAG.vertexSet_mono ha₀A) ha₀A
    have he₁E₀ : e₁ ∈ E₀ := by
      by_contra he₁n
      have he₁A : e₁ ∈ E(A) := hAclosed e₁ ⟨he₁.edge_mem, he₁n⟩ y₁ hy₁A he₁.inc_right
      exact hx₁A ((hAG.isLink_iff he₁A).mpr he₁).left_mem
    have hy₁act : y₁ ∈ A.activeVertexSet := hAS.1.2 ▸ hy₁A
    obtain ⟨e₂, y₂, he₂A⟩ := mem_activeVertexSet_iff.mp hy₁act
    have he₂G : G.IsLink e₂ y₁ y₂ := he₂A.mono hAG
    have hy₁₂ : y₂ ≠ y₁ := he₂G.ne.symm
    have hx₁y₁ : x₁ ≠ y₁ := fun h ↦ hx₁A (h ▸ hy₁A)
    have hr_del : (G.deleteVerts {y₁}).Reachable y₂ x₁ := by
      by_contra hnr
      exact hG.not_isCutVertex y₁
        (isCutVertex_def.mpr ⟨y₂, x₁, hy₁₂, hx₁y₁, hG.connected.reachable he₂G.right_mem
          he₁.left_mem, hnr⟩)
    obtain ⟨hy₂del, ⟨q₀⟩⟩ := reachable_def.mp hr_del
    let p₂ : (G.deleteVerts {y₁}).Walk y₂ x₁ := q₀.bypass
    let q₂ : G.Walk y₂ x₁ := p₂.mapLe deleteVerts_le
    have hq₂_path : q₂.IsPath := (Walk.isPath_mapLe deleteVerts_le p₂).mpr q₀.bypass_isPath
    have hy₁_not_q₂ : y₁ ∉ q₂.support := by
      rw [Walk.support_mapLe_eq_support]
      intro hm
      have hmem := p₂.support_subset_vertexSet hy₂del y₁ hm
      simp at hmem
    let q₁ : G.Walk y₁ x₁ := .cons e₂ he₂G q₂
    have hq₁_path : q₁.IsPath := (Walk.isPath_cons e₂ he₂G q₂).mpr ⟨hq₂_path, hy₁_not_q₂⟩
    have he₁_not_q₂ : e₁ ∉ q₂.edges := by
      rw [Walk.edges_mapLe_eq_edges]
      intro hm
      have he₁del : e₁ ∈ E(G.deleteVerts {y₁}) := p₂.edges_subset_edgeSet hm
      rw [edgeSet_deleteVerts] at he₁del
      obtain ⟨u, v, huv, huy₁, hvy₁⟩ := he₁del
      rcases he₁.eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hvy₁ rfl
      · exact huy₁ rfl
    have he₂_diff : e₂ ∈ E(G) \ E₀ := hAE he₂A.edge_mem
    have he₁₂ : e₁ ≠ e₂ := fun h ↦ he₂_diff.2 (h ▸ he₁E₀)
    have he₁_not_q₁ : e₁ ∉ q₁.edges := by simp [q₁, he₁₂, he₁_not_q₂]
    let c : G.Walk x₁ x₁ := .cons e₁ he₁ q₁
    have hc : c.IsCycle := (Walk.cons_isCycle_iff e₁ he₁ q₁).mpr ⟨hq₁_path, he₁_not_q₁⟩
    exact ⟨x₁, c, e₂, e₁, hc, he₂_diff, he₁E₀, by simp [c, q₁], by simp [c]⟩

/-- **Spanning-tree edge exchange on biconnected loopless multigraphs**: for any proper nonempty
edge subset `E₀ ⊂ E(G)` of a biconnected loopless multigraph `G`, there exist edges
`ePos ∈ E(G) \ E₀` and `eNeg ∈ E₀` and spanning trees `γ, γ' ∈ G.spanningTreeSets` such that
`eNeg ∈ γ`, `ePos ∉ γ`, and `γ' = insert ePos (γ \ {eNeg})`. -/
theorem IsBiconnected.exists_spanningTree_edge_swap [G.Loopless] (hG : IsBiconnected G)
    {E₀ : Set β} (hE₀_sub : E₀ ⊆ E(G)) (hE₀_ne : E₀.Nonempty)
    (hE₀_proper : (E(G) \ E₀).Nonempty) :
    ∃ ePos ∈ E(G) \ E₀, ∃ eNeg ∈ E₀, ∃ γ ∈ G.spanningTreeSets, ∃ γ' ∈ G.spanningTreeSets,
      eNeg ∈ γ ∧ ePos ∉ γ ∧ γ' = insert ePos (γ \ {eNeg}) := by
  obtain ⟨u, c, ePos, eNeg, hc, hePos, heNeg, hePos_c, heNeg_c⟩ :=
    exists_isCycle_crossing_of_isBiconnected hG hE₀_sub hE₀_ne hE₀_proper
  have hpos : 0 < c.length := Nat.pos_of_ne_zero fun hz ↦ hc.not_nil (Walk.length_eq_zero_iff.mp hz)
  have huG : u ∈ V(G) := c.support_subset_vertexSet_of_pos hpos u c.start_mem_support
  let C : Set β := {e | e ∈ c.edges}
  have hC : G.cycleMatroid.IsCircuit C :=
    cycleMatroid_isCircuit_iff.mpr ⟨u, huG, c, hc, rfl⟩
  obtain ⟨γ, hγ_base, hC_sub⟩ := (hC.sdiff_singleton_indep hePos_c).exists_isBase_superset
  have heNP : eNeg ≠ ePos := fun h ↦ hePos.2 (h ▸ heNeg)
  have heNeg_γ : eNeg ∈ γ := hC_sub ⟨heNeg_c, heNP⟩
  have hePos_γ : ePos ∉ γ := fun hm ↦ by
    have hsubC : C ⊆ γ := fun f hfC ↦ by
      by_cases hfe : f = ePos
      · exact hfe ▸ hm
      · exact hC_sub ⟨hfC, hfe⟩
    exact hC.not_indep (hγ_base.indep.subset hsubC)
  have hsub_cl : C \ {eNeg} ⊆ insert ePos γ \ {eNeg} := by
    intro f ⟨hfC, hfeNeg⟩
    by_cases hfePos : f = ePos
    · exact ⟨hfePos ▸ mem_insert ePos γ, hfeNeg⟩
    · exact ⟨mem_insert_of_mem ePos (hC_sub ⟨hfC, hfePos⟩), hfeNeg⟩
  have heNeg_cl : eNeg ∈ G.cycleMatroid.closure (insert ePos γ \ {eNeg}) :=
    G.cycleMatroid.closure_subset_closure hsub_cl (hC.mem_closure_sdiff_singleton_of_mem heNeg_c)
  have hγ'_base : G.cycleMatroid.IsBase (insert ePos γ \ {eNeg}) :=
    hγ_base.isBase_insert_sdiff_of_mem_closure heNeg_cl (mem_insert_of_mem ePos heNeg_γ)
  have hswap_eq : insert ePos (γ \ {eNeg}) = insert ePos γ \ {eNeg} :=
    insert_sdiff_singleton_comm heNP.symm γ
  exact ⟨ePos, hePos, eNeg, heNeg, γ, hG.connected.mem_spanningTreeSets_iff_isBase.mpr hγ_base,
    insert ePos (γ \ {eNeg}),
    hG.connected.mem_spanningTreeSets_iff_isBase.mpr (hswap_eq ▸ hγ'_base),
    heNeg_γ, hePos_γ, rfl⟩

end Biconnectivity

/-! ### 3. Block Decomposition -/

section Blocks

variable {α : Type u} {β : Type v} {G : Graph α β} {B B₁ B₂ : Set V(G)} {γ : Set β}

/-- The family of vertex blocks `{B : Set V(G) | G.IsBlock B}` of a multigraph `G`. -/
def blocks (G : Graph α β) : Set (Set V(G)) := {B | G.IsBlock B}

/-- Unfolding characterization of `blocks`. -/
theorem blocks_def (G : Graph α β) : blocks G = {B | G.IsBlock B} := by rfl

/-- A set `B : Set V(G)` belongs to `G.blocks` if and only if `G.IsBlock B`. -/
@[simp, grind =]
theorem mem_blocks_iff : B ∈ blocks G ↔ G.IsBlock B := Iff.rfl

/-- The block subgraph `G_B` induced on the ambient vertex set `Subtype.val '' B`. -/
def blockSubgraph (G : Graph α β) (B : Set V(G)) : Graph α β :=
  G.induce (Subtype.val '' B)

/-- Unfolding characterization of `blockSubgraph`. -/
theorem blockSubgraph_def (G : Graph α β) (B : Set V(G)) :
    blockSubgraph G B = G.induce (Subtype.val '' B) := by rfl

/-- The vertex set of `G.blockSubgraph B` is `Subtype.val '' B`. -/
@[simp, grind =]
theorem vertexSet_blockSubgraph (G : Graph α β) (B : Set V(G)) :
    V(blockSubgraph G B) = Subtype.val '' B := by rfl

/-- Every block subgraph `G.blockSubgraph B` is a subgraph of `G`. -/
theorem blockSubgraph_le (G : Graph α β) (B : Set V(G)) : blockSubgraph G B ≤ G :=
  G.induce_le (Subtype.coe_image_subset V(G) B)

/-- Every block subgraph of a loopless multigraph is loopless. -/
scoped instance loopless_blockSubgraph [G.Loopless] (B : Set V(G)) : (blockSubgraph G B).Loopless :=
  Loopless.anti (blockSubgraph_le G B)

/-- On a finite-vertex multigraph, the set of blocks `G.blocks` is finite. -/
theorem finite_blocks [Finite V(G)] : (blocks G).Finite := Set.toFinite (blocks G)

private def blockSubgraphSimpleIso (G : Graph α β) (B : Set V(G)) :
    G.toSimpleGraph.induce B ≃g (blockSubgraph G B).toSimpleGraph where
  toFun u := ⟨u.1.1, u.1, u.2, rfl⟩
  invFun v := ⟨⟨v.1, (blockSubgraph_le G B).vertexSet_mono v.2⟩, by
    obtain ⟨w, hwB, hwv⟩ := v.2
    have heq : w = ⟨v.1, (blockSubgraph_le G B).vertexSet_mono v.2⟩ := Subtype.ext hwv
    exact heq ▸ hwB⟩
  left_inv u := by ext; rfl
  right_inv v := by ext; rfl
  map_rel_iff' {u w} := by
    simp only [Equiv.coe_fn_mk, toSimpleGraph_adj, SimpleGraph.induce_adj]
    refine ⟨fun ⟨hne, e, he, _, _⟩ ↦ ⟨fun h ↦ hne (Subtype.ext
      (congrArg (Subtype.val : V(G) → α) h)), e, he⟩,
      fun ⟨hne, e, he⟩ ↦ ⟨fun h ↦ hne (Subtype.ext
        (congrArg (Subtype.val : V(blockSubgraph G B) → α) h)), e, he,
        ⟨u.1, u.2, rfl⟩, ⟨w.1, w.2, rfl⟩⟩⟩

private lemma simpleGraphIso_isCutVertex_iff {W₁ W₂ : Type*} {S₁ : SimpleGraph W₁}
    {S₂ : SimpleGraph W₂} (φ : S₁ ≃g S₂) (v : W₁) :
    S₂.IsCutVertex (φ v) ↔ S₁.IsCutVertex v := by
  simp only [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨fun ⟨u₂, w₂, hu₂, hw₂, hr₂, hall₂⟩ ↦ ?_, fun ⟨u₁, w₁, hu₁, hw₁, hr₁, hall₁⟩ ↦ ?_⟩
  · refine ⟨φ.symm u₂, φ.symm w₂, fun h ↦ hu₂ (by simpa using congrArg φ h),
      fun h ↦ hw₂ (by simpa using congrArg φ h), ?_, fun p ↦ ?_⟩
    · exact (SimpleGraph.Iso.reachable_iff (φ := φ)).mp (by simpa using hr₂)
    · have hm := hall₂ ((p.map φ.toHom).copy (by simp) (by simp))
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hm
      obtain ⟨z, hz, hzv⟩ := hm
      exact φ.injective hzv ▸ hz
  · refine ⟨φ u₁, φ w₁, fun h ↦ hu₁ (φ.injective h), fun h ↦ hw₁ (φ.injective h),
      (SimpleGraph.Iso.reachable_iff (φ := φ)).mpr hr₁, fun p ↦ ?_⟩
    have hm := hall₁ ((p.map φ.symm.toHom).copy (by simp) (by simp))
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hm
    obtain ⟨z, hz, hzv⟩ := hm
    have heq : z = φ v := by simpa using congrArg φ hzv
    exact heq ▸ hz

/-- For every block `B ∈ G.blocks`, the induced block subgraph `G.blockSubgraph B` is connected. -/
theorem connected_blockSubgraph (hB : B ∈ blocks G) : (blockSubgraph G B).Connected := by
  rw [connected_iff_toSimpleGraph_connected]
  exact (SimpleGraph.Iso.connected_iff (blockSubgraphSimpleIso G B)).mp hB.connected

/-- In a connected, vertex-nontrivial multigraph `G`, every block subgraph `G.blockSubgraph B`
(`B ∈ G.blocks`) is biconnected. -/
theorem isBiconnected_blockSubgraph (hG : G.Connected) (hV : V(G).Nontrivial) (hB : B ∈ blocks G) :
    IsBiconnected (blockSubgraph G B) := by
  refine ⟨connected_blockSubgraph (G := G) hB, ?_, fun v hv ↦ ?_⟩
  · obtain ⟨u, huB⟩ := hB.nonempty
    have hnot_iso : ¬ G.toSimpleGraph.IsIsolated u := by
      intro hiso
      obtain ⟨x, hxG, y, hyG, hxy⟩ := hV
      obtain ⟨w, hwG, hwu⟩ : ∃ w ∈ V(G), w ≠ u.1 := by
        by_cases hxu : x = u.1
        · exact ⟨y, hyG, fun hyu ↦ hxy (hxu.trans hyu.symm)⟩
        · exact ⟨x, hxG, hxu⟩
      have hSG := connected_iff_toSimpleGraph_connected.mp hG
      obtain ⟨p⟩ := hSG.preconnected u ⟨w, hwG⟩
      have hp_ne : ¬ p.Nil :=
        SimpleGraph.Walk.not_nil_of_ne fun h ↦ hwu (congrArg Subtype.val h).symm
      exact hiso p.snd (p.adj_snd hp_ne)
    obtain ⟨u₁, hu₁B, u₂, hu₂B, hu₁₂⟩ := hB.nontrivial_of_not_isIsolated huB hnot_iso
    exact ⟨u₁.1, ⟨u₁, hu₁B, rfl⟩, u₂.1, ⟨u₂, hu₂B, rfl⟩, fun h ↦ hu₁₂ (Subtype.ext h)⟩
  · have hcutS := (isCutVertex_iff_toSimpleGraph_isCutVertex v.2).mp hv
    let uB := (blockSubgraphSimpleIso G B).symm v
    have hvu : blockSubgraphSimpleIso G B uB = v := (blockSubgraphSimpleIso G B).apply_symm_apply v
    rw [← hvu] at hcutS
    exact hB.not_isCutVertex uB
      ((simpleGraphIso_isCutVertex_iff (blockSubgraphSimpleIso G B) uB).mp hcutS)

/-- In a connected, vertex-nontrivial multigraph `G`, every block subgraph `G.blockSubgraph B`
(`B ∈ G.blocks`) belongs to `G.edgeInducedSubgraphs`. -/
theorem blockSubgraph_mem_edgeInducedSubgraphs (hG : G.Connected) (hV : V(G).Nontrivial)
    (hB : B ∈ blocks G) : blockSubgraph G B ∈ edgeInducedSubgraphs G := by
  have hbi := isBiconnected_blockSubgraph (G := G) hG hV hB
  exact ⟨⟨blockSubgraph_le G B,
    vertexSet_eq_activeVertexSet_of_connected_nonempty hbi.connected hbi.edgeSet_nonempty⟩,
    hbi.connected, hbi.edgeSet_nonempty⟩

/-- On a finite-vertex loopless multigraph `G`, the edge sets of `G.blockSubgraph B` for
`B ∈ G.blocks` cover `E(G)`. -/
theorem iUnion_edgeSet_blockSubgraph [Finite V(G)] [G.Loopless] :
    ⋃ B ∈ blocks G, E(blockSubgraph G B) = E(G) := by
  refine Subset.antisymm (iUnion₂_subset fun B _ ↦ (blockSubgraph_le G B).edgeSet_mono)
    fun e he ↦ ?_
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  obtain ⟨B, ⟨hB, huvB⟩, -⟩ := hxy.existsUnique_isBlock_superset_pair hxy.ne
  refine mem_iUnion₂.mpr ⟨B, hB, x, y, hxy, ?_, ?_⟩
  · exact ⟨⟨x, hxy.left_mem⟩, huvB (by simp), rfl⟩
  · exact ⟨⟨y, hxy.right_mem⟩, huvB (by simp), rfl⟩

/-- On a loopless multigraph `G`, distinct blocks `B₁ ≠ B₂` have disjoint block-subgraph edge
sets. -/
theorem disjoint_edgeSet_blockSubgraph [G.Loopless] (hB₁ : B₁ ∈ blocks G) (hB₂ : B₂ ∈ blocks G)
    (hne : B₁ ≠ B₂) : Disjoint E(blockSubgraph G B₁) E(blockSubgraph G B₂) := by
  refine disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_
  obtain ⟨x, y, hxy, ⟨ux, hux₁, rfl⟩, ⟨uy, huy₁, rfl⟩⟩ := he₁
  have hxy₂ : (blockSubgraph G B₂).IsLink e ux.1 uy.1 :=
    ((blockSubgraph_le G B₂).isLink_iff he₂).mpr hxy
  obtain ⟨-, ⟨vx, hvx₂, hvx_eq⟩, ⟨vy, hvy₂, hvy_eq⟩⟩ := hxy₂
  have hx₂ : (⟨ux.1, hxy.left_mem⟩ : V(G)) ∈ B₂ := Subtype.ext hvx_eq ▸ hvx₂
  have hy₂ : (⟨uy.1, hxy.right_mem⟩ : V(G)) ∈ B₂ := Subtype.ext hvy_eq ▸ hvy₂
  exact hB₁.eq_of_isLink_mem hB₂ hxy hxy.ne hux₁ huy₁ hx₂ hy₂

private def pathToSimpleWalk {x y : α} :
    ∀ (p : G.Walk x y), p.IsPath → (hx : x ∈ V(G)) → (hy : y ∈ V(G)) →
      {q : G.toSimpleGraph.Walk ⟨x, hx⟩ ⟨y, hy⟩ //
        q.IsPath ∧ p.support = q.support.map Subtype.val}
  | .nil, _, _, _ => ⟨.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
  | @Walk.cons _ _ _ x w y e hxw p', hp, hx, hy => by
    obtain ⟨hp', hxp'⟩ := (Walk.isPath_cons e hxw p').mp hp
    have hxw_ne : x ≠ w := fun h ↦ hxp' (h ▸ p'.start_mem_support)
    have hadj : G.toSimpleGraph.Adj ⟨x, hx⟩ ⟨w, hxw.right_mem⟩ :=
      ⟨fun h ↦ hxw_ne (congrArg Subtype.val h), e, hxw⟩
    obtain ⟨q', hq'_path, hq'_supp⟩ := pathToSimpleWalk p' hp' hxw.right_mem hy
    refine ⟨.cons hadj q', ?_, ?_⟩
    · rw [SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨hq'_path, fun hm ↦ hxp' ?_⟩
      rw [hq'_supp]
      exact List.mem_map_of_mem hm
    · rw [Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons, hq'_supp]

private lemma edges_subset_blockSubgraph_of_isPath {x y : α} {p : G.Walk x y} (hp : p.IsPath)
    (hB : B ∈ blocks G) (hx : x ∈ V(blockSubgraph G B)) (hy : y ∈ V(blockSubgraph G B)) :
    ∀ e ∈ p.edges, e ∈ E(blockSubgraph G B) := by
  have hxG : x ∈ V(G) := (blockSubgraph_le G B).vertexSet_mono hx
  have hyG : y ∈ V(G) := (blockSubgraph_le G B).vertexSet_mono hy
  have hxB : (⟨x, hxG⟩ : V(G)) ∈ B := by
    obtain ⟨ux, huxB, hux_eq⟩ := hx
    exact (Subtype.ext hux_eq : ux = ⟨x, hxG⟩) ▸ huxB
  have hyB : (⟨y, hyG⟩ : V(G)) ∈ B := by
    obtain ⟨uy, huyB, huy_eq⟩ := hy
    exact (Subtype.ext huy_eq : uy = ⟨y, hyG⟩) ▸ huyB
  obtain ⟨q, hq_path, hsupp_eq⟩ := pathToSimpleWalk p hp hxG hyG
  let C : Set V(G) := B ∪ {z : V(G) | z ∈ q.support}
  have hconnC : (G.toSimpleGraph.induce C).Connected :=
    SimpleGraph.induce_union_connected hB.connected.preconnected
      q.connected_induce_support.preconnected ⟨⟨x, hxG⟩, hxB, q.start_mem_support⟩
  have hcutC : ∀ v, ¬ (G.toSimpleGraph.induce C).IsCutVertex v :=
    hq_path.not_isCutVertex_induce_union_support hB.connected hB.not_isCutVertex hxB hyB
  have hBC : B = C := hB.eq_of_subset hconnC hcutC subset_union_left
  have hp_verts : ∀ z ∈ p.support, z ∈ V(blockSubgraph G B) := by
    intro z hz
    rw [hsupp_eq, List.mem_map] at hz
    obtain ⟨uz, huz, rfl⟩ := hz
    exact ⟨uz, hBC ▸ Or.inr huz, rfl⟩
  clear hx hy hxG hyG hxB hyB q hq_path hsupp_eq C hconnC hcutC hBC
  induction p with
  | nil => simp
  | @cons a w _ f haw p' ih =>
    intro e he
    obtain ⟨hp', -⟩ := (Walk.isPath_cons f haw p').mp hp
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨a, w, haw, hp_verts a (by simp), hp_verts w (by simp [p'.start_mem_support])⟩
    · refine ih hp' (fun z hz ↦ hp_verts z ?_) e he'
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem a hz

private lemma inter_edgeSet_blockSubgraph_mem_spanningTreeSets
    (hγ : γ ∈ G.spanningTreeSets) (hB : B ∈ blocks G) :
    γ ∩ E(blockSubgraph G B) ∈ (blockSubgraph G B).spanningTreeSets := by
  classical
  let GB := blockSubgraph G B
  let γB := γ ∩ E(GB)
  have hle : GB.restrict γB ≤ G.restrict γ :=
    ⟨(blockSubgraph_le G B).vertexSet_mono, fun _ _ _ ⟨he, hxy⟩ ↦
      ⟨he.1, hxy.mono (blockSubgraph_le G B)⟩⟩
  have hfor : (GB.restrict γB).IsForest := hγ.2.isTree.isForest.anti hle
  obtain ⟨u₀, hu₀B⟩ := hB.nonempty
  have hconn : (GB.restrict γB).Connected := by
    rw [connected_iff_forall_reachable]
    refine ⟨⟨u₀.1, u₀, hu₀B, rfl⟩, fun x y hx hy ↦ ?_⟩
    have hxG : x ∈ V(G.restrict γ) := (blockSubgraph_le G B).vertexSet_mono hx
    have hyG : y ∈ V(G.restrict γ) := (blockSubgraph_le G B).vertexSet_mono hy
    obtain ⟨-, ⟨w⟩⟩ := reachable_def.mp (hγ.2.isTree.connected.reachable hxG hyG)
    let p : (G.restrict γ).Walk x y := w.bypass
    let q : G.Walk x y := p.mapLe restrict_le
    have hq_path : q.IsPath := (Walk.isPath_mapLe restrict_le p).mpr w.bypass_isPath
    have hq_edges : ∀ e, e ∈ q.edges → e ∈ E(GB.restrict γB) := by
      intro e he
      have heGB : e ∈ E(GB) := edges_subset_blockSubgraph_of_isPath hq_path hB hx hy e he
      rw [Walk.edges_mapLe_eq_edges] at he
      have heγ : e ∈ γ := (p.edges_subset_edgeSet he).2
      rw [edgeSet_restrict]
      exact ⟨heGB, heγ, heGB⟩
    exact (q.transfer ((GB.restrict_le (E₀ := γB)).trans (blockSubgraph_le G B)) hq_edges).reachable
      hx
  exact ⟨inter_subset_right, (isSpanningTree_def _ _).mpr
    ⟨GB.restrict_isSpanningSubgraph γB, (isTree_def _).mpr ⟨hconn, hfor⟩⟩⟩

private lemma ncard_biUnion_eq_finsum {ι κ : Type*} {s : Set ι} (hs : s.Finite)
    {t : ι → Set κ} (ht : ∀ i, (t i).Finite)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (t i) (t j)) :
    (⋃ i ∈ s, t i).ncard = ∑ᶠ i ∈ s, (t i).ncard := by
  classical
  let F : Finset ι := hs.toFinset
  let Gf : ι → Finset κ := fun i ↦ (ht i).toFinset
  have hEq : (⋃ i ∈ s, t i) = ↑(F.biUnion Gf) := by
    ext x
    simp only [Finset.coe_biUnion, Finset.mem_coe, Finite.mem_toFinset, mem_iUnion, F, Gf]
  have hdisjF : (F : Set ι).PairwiseDisjoint Gf := by
    intro i hi j hj hij
    change Disjoint (Gf i) (Gf j)
    rw [← Finset.disjoint_coe]
    simp only [Gf, Finite.coe_toFinset]
    exact hdisj i (hs.mem_toFinset.mp hi) j (hs.mem_toFinset.mp hj) hij
  rw [hEq, ncard_coe_finset, Finset.card_biUnion hdisjF, finsum_mem_eq_finite_toFinset_sum _ hs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Gf, ← ncard_coe_finset, Finite.coe_toFinset]

/-- **Block vertex-rank additivity**: for any finite, connected, loopless multigraph `G`, the sum
of `V(G.blockSubgraph B).ncard - 1` over all blocks `B ∈ G.blocks` equals `V(G).ncard - 1`. -/
theorem finsum_ncard_vertexSet_blockSubgraph_sub_one [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) :
    ∑ᶠ B ∈ blocks G, (V(blockSubgraph G B).ncard - 1) = V(G).ncard - 1 := by
  obtain ⟨T, hT⟩ := hG.exists_isSpanningTree
  have hγE : E(T) ⊆ E(G) := hT.le.edgeSet_mono
  have hγ : E(T) ∈ G.spanningTreeSets := by
    refine ⟨hγE, ?_⟩
    have hEq : G.restrict E(T) = T := Graph.ext (by simp [hT.vertexSet_eq]) fun a x y ↦ by
      rw [restrict_isLink, hT.le.isLink_iff', and_comm]
    rwa [hEq]
  have hγ_card : E(T).ncard + 1 = V(G).ncard :=
    (mem_spanningTreeSets_iff_connected_and_ncard.mp hγ).2.2
  have hpart : ⋃ B ∈ blocks G, (E(T) ∩ E(blockSubgraph G B)) = E(T) := by
    rw [← inter_iUnion₂, iUnion_edgeSet_blockSubgraph (G := G), inter_eq_left.mpr hγE]
  have hsum := ncard_biUnion_eq_finsum (finite_blocks (G := G))
    (fun _ ↦ (Set.toFinite E(G)).subset (inter_subset_left.trans hγE))
    (fun B₁ hB₁ B₂ hB₂ hne ↦ (disjoint_edgeSet_blockSubgraph (G := G) hB₁ hB₂ hne).mono
      inter_subset_right inter_subset_right)
  rw [hpart] at hsum
  have hcongr : ∑ᶠ B ∈ blocks G, (E(T) ∩ E(blockSubgraph G B)).ncard =
      ∑ᶠ B ∈ blocks G, (V(blockSubgraph G B).ncard - 1) := by
    refine finsum_mem_congr rfl fun B hB ↦ ?_
    have hVB : Finite V(blockSubgraph G B) :=
      ((Set.toFinite V(G)).subset (blockSubgraph_le G B).vertexSet_mono).to_subtype
    have hEB : Finite E(blockSubgraph G B) :=
      ((Set.toFinite E(G)).subset (blockSubgraph_le G B).edgeSet_mono).to_subtype
    have hTB := inter_edgeSet_blockSubgraph_mem_spanningTreeSets hγ hB
    have hBcard := (mem_spanningTreeSets_iff_connected_and_ncard.mp hTB).2.2
    omega
  omega

/-- **Block spanning-tree decomposition**: on a finite, connected, loopless multigraph `G`, an edge
set `γ` is a spanning tree of `G` if and only if `γ ⊆ E(G)` and `γ ∩ E(G.blockSubgraph B)` is a
spanning tree of `G.blockSubgraph B` for every block `B ∈ G.blocks`. -/
theorem mem_spanningTreeSets_iff_forall_blocks [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) :
    γ ∈ G.spanningTreeSets ↔ γ ⊆ E(G) ∧
      ∀ B ∈ blocks G, γ ∩ E(blockSubgraph G B) ∈ (blockSubgraph G B).spanningTreeSets := by
  refine ⟨fun hγ ↦ ⟨hγ.1, fun B hB ↦ inter_edgeSet_blockSubgraph_mem_spanningTreeSets hγ hB⟩,
    fun ⟨hγE, hall⟩ ↦ mem_spanningTreeSets_iff_connected_and_ncard.mpr ⟨hγE, ?_, ?_⟩⟩
  · rw [connected_iff_forall_reachable]
    refine ⟨by rw [vertexSet_restrict]; exact hG.nonempty, fun x y hx hy ↦ ?_⟩
    rw [vertexSet_restrict] at hx hy
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hG.reachable hx hy)
    clear hy
    revert hx
    induction p with
    | nil => intro hx; exact Reachable.refl (by rw [vertexSet_restrict]; exact hx)
    | @cons a b _ e hab _ ih =>
      intro _
      have heU : e ∈ ⋃ B ∈ blocks G, E(blockSubgraph G B) :=
        (iUnion_edgeSet_blockSubgraph (G := G)).symm ▸ hab.edge_mem
      obtain ⟨B, hB, heB⟩ := mem_iUnion₂.mp heU
      have habB : (blockSubgraph G B).IsLink e a b :=
        ((blockSubgraph_le G B).isLink_iff heB).mpr hab
      have hTB := (hall B hB).2.isTree.connected
      have hrB : ((blockSubgraph G B).restrict (γ ∩ E(blockSubgraph G B))).Reachable a b :=
        hTB.reachable habB.left_mem habB.right_mem
      have hle : (blockSubgraph G B).restrict (γ ∩ E(blockSubgraph G B)) ≤ G.restrict γ :=
        ⟨(blockSubgraph_le G B).vertexSet_mono, fun _ _ _ ⟨he', hxy⟩ ↦
          ⟨he'.1, hxy.mono (blockSubgraph_le G B)⟩⟩
      exact (hrB.mono hle).trans (ih hab.right_mem)
  · have hpart : ⋃ B ∈ blocks G, (γ ∩ E(blockSubgraph G B)) = γ := by
      rw [← inter_iUnion₂, iUnion_edgeSet_blockSubgraph (G := G), inter_eq_left.mpr hγE]
    have hsum := ncard_biUnion_eq_finsum (finite_blocks (G := G))
      (fun _ ↦ (Set.toFinite E(G)).subset (inter_subset_left.trans hγE))
      (fun B₁ hB₁ B₂ hB₂ hne ↦ (disjoint_edgeSet_blockSubgraph (G := G) hB₁ hB₂ hne).mono
        inter_subset_right inter_subset_right)
    rw [hpart] at hsum
    have hcongr : ∑ᶠ B ∈ blocks G, (γ ∩ E(blockSubgraph G B)).ncard =
        ∑ᶠ B ∈ blocks G, (V(blockSubgraph G B).ncard - 1) := by
      refine finsum_mem_congr rfl fun B hB ↦ ?_
      have hVB : Finite V(blockSubgraph G B) :=
        ((Set.toFinite V(G)).subset (blockSubgraph_le G B).vertexSet_mono).to_subtype
      have hEB : Finite E(blockSubgraph G B) :=
        ((Set.toFinite E(G)).subset (blockSubgraph_le G B).edgeSet_mono).to_subtype
      have hBcard := (mem_spanningTreeSets_iff_connected_and_ncard.mp (hall B hB)).2.2
      omega
    have hvsum := finsum_ncard_vertexSet_blockSubgraph_sub_one (G := G) hG
    have hVpos : 1 ≤ V(G).ncard := (ncard_pos (Set.toFinite V(G))).mpr hG.nonempty
    omega

end Blocks

/-! ### 4. Shrunk Graph `shrinkSubgraph` (`G / H`) -/

section ShrinkSubgraph

variable {α : Type u} {β : Type v} {G H : Graph α β} {γ γ₁ γ₂ : Set β}

/-- The shrunk multigraph `G / H` obtained by contracting the edges `E(H)` in `G` and removing all
resulting self-loops while preserving all nonloop parallel edges. -/
def shrinkSubgraph (G : Graph α β) (H : Graph α β) :
    Graph (Quotient (G.contractSetoid E(H))) β :=
  (G.contractEdges E(H)).deleteEdges {e | ∃ x, (G.contractEdges E(H)).IsLoopAt e x}

/-- Unfolding characterization of `shrinkSubgraph`. -/
theorem shrinkSubgraph_def (G H : Graph α β) :
    shrinkSubgraph G H =
      (G.contractEdges E(H)).deleteEdges {e | ∃ x, (G.contractEdges E(H)).IsLoopAt e x} := by rfl

/-- The vertex set of `G.shrinkSubgraph H` is `G.contractProj E(H) '' V(G)`. -/
@[simp, grind =]
theorem vertexSet_shrinkSubgraph (G H : Graph α β) :
    V(shrinkSubgraph G H) = G.contractProj E(H) '' V(G) := by
  rw [shrinkSubgraph_def, vertexSet_deleteEdges, vertexSet_contractEdges]

/-- An edge `e` links `u` and `v` in `G.shrinkSubgraph H` iff it links distinct vertices `u ≠ v` in
`G.contractEdges E(H)`. -/
@[simp, grind =]
theorem shrinkSubgraph_isLink (G H : Graph α β) (e : β)
    (u v : Quotient (G.contractSetoid E(H))) :
    (shrinkSubgraph G H).IsLink e u v ↔ (G.contractEdges E(H)).IsLink e u v ∧ u ≠ v := by
  rw [shrinkSubgraph_def, deleteEdges_isLink]
  refine and_congr_right fun huv ↦ ⟨fun hnl hEq ↦ hnl ⟨u, hEq ▸ huv⟩, fun hne ⟨x, hx⟩ ↦ ?_⟩
  rcases huv.eq_and_eq_or_eq_and_eq hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl

/-- The edge set of `G.shrinkSubgraph H` is contained in `E(G) \ E(H)`. -/
theorem edgeSet_shrinkSubgraph_subset (G H : Graph α β) :
    E(shrinkSubgraph G H) ⊆ E(G) \ E(H) := by
  rw [shrinkSubgraph_def, edgeSet_deleteEdges, edgeSet_contractEdges]
  exact sdiff_subset

/-- The shrunk multigraph `G.shrinkSubgraph H` is always loopless. -/
scoped instance loopless_shrinkSubgraph (G H : Graph α β) : (shrinkSubgraph G H).Loopless :=
  ⟨fun e x hx ↦ ((shrinkSubgraph_isLink G H e x x).mp hx).2 rfl⟩

/-- Shrinking any graph `H` inside a connected multigraph `G` yields a connected multigraph. -/
theorem connected_shrinkSubgraph (hG : G.Connected) : (shrinkSubgraph G H).Connected := by
  have hcon : (G.contractEdges E(H)).Connected := (G.contractEdges_connected_iff E(H)).mpr hG
  rw [connected_iff_forall_reachable]
  refine ⟨by rw [vertexSet_shrinkSubgraph]; exact hG.nonempty.image _, fun u v hu hv ↦ ?_⟩
  rw [vertexSet_shrinkSubgraph, ← vertexSet_contractEdges] at hu hv
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hcon.reachable hu hv)
  clear hv
  revert hu
  induction p with
  | nil =>
    intro hu
    exact Reachable.refl (by rwa [vertexSet_shrinkSubgraph, ← vertexSet_contractEdges])
  | @cons a b _ e hab _ ih =>
    intro _
    by_cases hab_eq : a = b
    · subst hab_eq
      exact ih hab.right_mem
    · have hlink : (shrinkSubgraph G H).IsLink e a b :=
        (shrinkSubgraph_isLink G H e a b).mpr ⟨hab, hab_eq⟩
      exact hlink.reachable.trans (ih hab.right_mem)

/-- If `G` has finitely many actual vertices, so does `G.shrinkSubgraph H`. -/
scoped instance finite_vertexSet_shrinkSubgraph (G H : Graph α β) [Finite V(G)] :
    Finite V(shrinkSubgraph G H) := by
  rw [vertexSet_shrinkSubgraph]
  exact ((Set.toFinite V(G)).image _).to_subtype

/-- If `G` has finitely many actual edges, so does `G.shrinkSubgraph H`. -/
scoped instance finite_edgeSet_shrinkSubgraph (G H : Graph α β) [Finite E(G)] :
    Finite E(shrinkSubgraph G H) :=
  ((Set.toFinite E(G)).subset ((edgeSet_shrinkSubgraph_subset G H).trans sdiff_subset)).to_subtype

private lemma mem_vertexSet_of_reachable_restrict_ne (hHG : H ≤ G) {x y : α}
    (hr : (G.restrict E(H)).Reachable x y) (hxy : x ≠ y) : x ∈ V(H) ∧ y ∈ V(H) := by
  have hfirst : ∀ {a b : α}, (G.restrict E(H)).Walk a b → a ≠ b → a ∈ V(H) := by
    intro a b p hab
    cases p with
    | nil => exact (hab rfl).elim
    | cons e he _ => exact ((hHG.isLink_iff he.1).mpr he.2).left_mem
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
  exact ⟨hfirst p hxy, hfirst p.reverse hxy.symm⟩

/-- When `G` is loopless and `H ≤ G` is vertex-induced (`G.induce V(H) = H`), contracting `E(H)`
creates no self-loops, so `G.shrinkSubgraph H = G.contractEdges E(H)`. -/
theorem shrinkSubgraph_eq_contractEdges [G.Loopless] (hHG : H ≤ G) (hind : G.induce V(H) = H) :
    shrinkSubgraph G H = G.contractEdges E(H) := by
  have hempty : {e | ∃ x, (G.contractEdges E(H)).IsLoopAt e x} = ∅ := by
    refine eq_empty_of_forall_notMem fun e ⟨u, hu⟩ ↦ ?_
    obtain ⟨x, y, hxy, heH, hxu, hyu⟩ := (G.contractEdges_isLink E(H) e u u).mp hu
    have hr : (G.restrict E(H)).Reachable x y :=
      (G.contractProj_eq_iff_reachable_restrict hxy.left_mem).mp (hxu.trans hyu.symm)
    obtain ⟨hxH, hyH⟩ := mem_vertexSet_of_reachable_restrict_ne hHG hr hxy.ne
    have hlinkH : H.IsLink e x y := hind ▸ ⟨hxy, hxH, hyH⟩
    exact heH hlinkH.edge_mem
  rw [shrinkSubgraph_def, hempty, deleteEdges_empty]

/-- When `G` is loopless and `H ≤ G` is vertex-induced (`G.induce V(H) = H`), the edge set of
`G.shrinkSubgraph H` is `E(G) \ E(H)`. -/
theorem edgeSet_shrinkSubgraph_of_induce_eq [G.Loopless] (hHG : H ≤ G)
    (hind : G.induce V(H) = H) : E(shrinkSubgraph G H) = E(G) \ E(H) := by
  rw [shrinkSubgraph_eq_contractEdges (G := G) hHG hind, edgeSet_contractEdges]

/-- For any connected subgraph `H ≤ G` of a finite-vertex multigraph `G`, shrinking `H` reduces the
vertex count by `V(H).ncard - 1`: `V(G.shrinkSubgraph H).ncard + (V(H).ncard - 1) = V(G).ncard`. -/
theorem ncard_vertexSet_shrinkSubgraph_of_induce_eq [Finite V(G)] (hHG : H ≤ G)
    (hHconn : H.Connected) :
    V(shrinkSubgraph G H).ncard + (V(H).ncard - 1) = V(G).ncard := by
  obtain ⟨v₀, hv₀H⟩ := hHconn.nonempty
  have hv₀G : v₀ ∈ V(G) := hHG.vertexSet_mono hv₀H
  have hle_rest : H ≤ G.restrict E(H) :=
    ⟨hHG.vertexSet_mono, fun _ _ _ h ↦ ⟨h.edge_mem, h.mono hHG⟩⟩
  have hproj_iff : ∀ {x y : α}, x ∈ V(G) →
      (G.contractProj E(H) x = G.contractProj E(H) y ↔ x = y ∨ (x ∈ V(H) ∧ y ∈ V(H))) := by
    intro x y hxG
    rw [G.contractProj_eq_iff_reachable_restrict hxG]
    refine ⟨fun hr ↦ ?_, fun h ↦ ?_⟩
    · by_cases hxy : x = y
      · exact Or.inl hxy
      · exact Or.inr (mem_vertexSet_of_reachable_restrict_ne hHG hr hxy)
    · rcases h with rfl | ⟨hxH, hyH⟩
      · exact Reachable.refl hxG
      · exact (hHconn.reachable hxH hyH).mono hle_rest
  have himg_eq : G.contractProj E(H) '' V(G) =
      insert (G.contractProj E(H) v₀) (G.contractProj E(H) '' (V(G) \ V(H))) := by
    ext u
    simp only [mem_image, mem_insert_iff, mem_sdiff]
    refine ⟨fun ⟨x, hxG, hxu⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hxH : x ∈ V(H)
      · exact Or.inl (hxu ▸ (hproj_iff hxG).mpr (Or.inr ⟨hxH, hv₀H⟩))
      · exact Or.inr ⟨x, ⟨hxG, hxH⟩, hxu⟩
    · rcases h with rfl | ⟨x, ⟨hxG, -⟩, hxu⟩
      · exact ⟨v₀, hv₀G, rfl⟩
      · exact ⟨x, hxG, hxu⟩
  have hnot_mem : G.contractProj E(H) v₀ ∉ G.contractProj E(H) '' (V(G) \ V(H)) := by
    rintro ⟨x, ⟨hxG, hxH⟩, hxv₀⟩
    rcases (hproj_iff hxG).mp hxv₀ with rfl | ⟨hxH', -⟩
    · exact hxH hv₀H
    · exact hxH hxH'
  have hinj : (V(G) \ V(H)).InjOn (G.contractProj E(H)) := by
    intro x ⟨hxG, hxH⟩ y ⟨_, _⟩ hxy
    rcases (hproj_iff hxG).mp hxy with h | ⟨hxH', -⟩
    · exact h
    · exact (hxH hxH').elim
  have hVG_fin : V(G).Finite := Set.toFinite V(G)
  have hVH_fin : V(H).Finite := hVG_fin.subset hHG.vertexSet_mono
  have hsdiff_fin : (V(G) \ V(H)).Finite := hVG_fin.sdiff
  rw [vertexSet_shrinkSubgraph, himg_eq, ncard_insert_of_notMem hnot_mem (hsdiff_fin.image _),
    hinj.ncard_image]
  have hVH_pos : 1 ≤ V(H).ncard := (ncard_pos hVH_fin).mpr hHconn.nonempty
  have hpart_card : (V(G) \ V(H)).ncard + V(H).ncard = V(G).ncard :=
    ncard_sdiff_add_ncard_of_subset hHG.vertexSet_mono hVG_fin
  omega

private lemma cycleMatroid_of_le (hHG : H ≤ G) : H.cycleMatroid = G.cycleMatroid ↾ E(H) := by
  refine ext_indep (by simp) fun I hI ↦ ?_
  rw [cycleMatroid_ground] at hI
  rw [cycleMatroid_indep_iff, restrict_indep_iff, cycleMatroid_indep_iff]
  have hIEG : I ⊆ E(G) := hI.trans hHG.edgeSet_mono
  simp only [hI, hIEG, true_and, and_true]
  have hle : H.restrict I ≤ G.restrict I := restrict_mono_left hHG I
  refine ⟨fun hF ↦ isForest_def.mpr fun u c hc ↦ ?_, fun hF ↦ hF.anti hle⟩
  have hcH : ∀ e, e ∈ c.edges → e ∈ E(H.restrict I) := by
    intro e he
    have heI : e ∈ I := (c.edges_subset_edgeSet he).2
    rw [edgeSet_restrict]
    exact ⟨hI heI, heI⟩
  exact isForest_def.mp hF (c.transfer hle hcH) ((Walk.isCycle_transfer hle c hcH).mpr hc)

private lemma contract_isBase_iff_of_isBasis {M : Matroid β} {I C J : Set β} (hI : M.IsBasis I C) :
    (M ／ C).IsBase J ↔ M.IsBase (J ∪ I) ∧ Disjoint C J := by
  simp only [isBase_iff_maximal_indep, maximal_subset_iff, hI.contract_indep_iff]
  refine ⟨fun ⟨⟨hJI, hdisj⟩, hmax⟩ ↦ ⟨⟨hJI, fun K hK hJIK ↦ ?_⟩, hdisj⟩,
    fun ⟨⟨hJI, hmax⟩, hdisj⟩ ↦ ⟨⟨hJI, hdisj⟩, fun K ⟨hKI, hCK⟩ hJK ↦ ?_⟩⟩
  · have hKC_eq : K ∩ C = I :=
      (hI.eq_of_subset_indep (hK.inter_right C)
        (subset_inter (subset_union_right.trans hJIK) hI.subset) inter_subset_right).symm
    have hKsdiff_union : (K \ C) ∪ I = K := by rw [← hKC_eq, sdiff_union_inter]
    have hJKsdiff : J ⊆ K \ C := subset_sdiff.mpr ⟨subset_union_left.trans hJIK, hdisj.symm⟩
    have hJ_eq : J = K \ C := hmax ⟨hKsdiff_union.symm ▸ hK, disjoint_sdiff_right⟩ hJKsdiff
    rw [← hKsdiff_union, ← hJ_eq]
  · have hJI_eq : J ∪ I = K ∪ I := hmax hKI (union_subset_union_left I hJK)
    have hJ_sdiff : (J ∪ I) \ C = J := by
      rw [union_sdiff_distrib, sdiff_eq_empty.mpr hI.subset, union_empty,
        hdisj.symm.sdiff_eq_left]
    have hK_sdiff : (K ∪ I) \ C = K := by
      rw [union_sdiff_distrib, sdiff_eq_empty.mpr hI.subset, union_empty,
        hCK.symm.sdiff_eq_left]
    have hEq := congrArg (· \ C) hJI_eq
    rwa [hJ_sdiff, hK_sdiff] at hEq

/-- **Spanning-tree coupling equivalence**: when `G` is loopless and `H ≤ G` is connected and
vertex-induced (`G.induce V(H) = H`), an edge set `γ` is a spanning tree of `G` restricting to a
spanning tree `γ ∩ E(H)` of `H` if and only if `γ ⊆ E(G)`, `γ ∩ E(H) ∈ H.spanningTreeSets`, and
`γ \ E(H)` is a spanning tree of `G.shrinkSubgraph H`. -/
theorem mem_spanningTreeSets_and_inter_iff_shrinkSubgraph [G.Loopless] (hHG : H ≤ G)
    (hHconn : H.Connected) (hind : G.induce V(H) = H) :
    γ ∈ G.spanningTreeSets ∧ γ ∩ E(H) ∈ H.spanningTreeSets ↔
      γ ⊆ E(G) ∧ γ ∩ E(H) ∈ H.spanningTreeSets ∧
        γ \ E(H) ∈ (shrinkSubgraph G H).spanningTreeSets := by
  rw [shrinkSubgraph_eq_contractEdges (G := G) hHG hind]
  by_cases hG : G.Connected
  · have hSconn : (G.contractEdges E(H)).Connected := (G.contractEdges_connected_iff E(H)).mpr hG
    rw [hG.mem_spanningTreeSets_iff_isBase, hHconn.mem_spanningTreeSets_iff_isBase,
      hSconn.mem_spanningTreeSets_iff_isBase, cycleMatroid_of_le hHG,
      isBase_restrict_iff (by rw [cycleMatroid_ground]; exact hHG.edgeSet_mono),
      cycleMatroid_contractEdges]
    refine ⟨fun ⟨hB, hBas⟩ ↦ ⟨by simpa only [cycleMatroid_ground] using hB.subset_ground, hBas, ?_⟩,
      fun ⟨_, hBas, hBcon⟩ ↦ ?_⟩
    · rw [contract_isBase_iff_of_isBasis hBas, sdiff_union_inter]
      exact ⟨hB, disjoint_sdiff_right⟩
    · rw [contract_isBase_iff_of_isBasis hBas, sdiff_union_inter] at hBcon
      exact ⟨hBcon.1, hBas⟩
  · have hSnot : ¬ (G.contractEdges E(H)).Connected := by
      rwa [contractEdges_connected_iff]
    rw [spanningTreeSets_eq_empty_of_not_connected hG,
      spanningTreeSets_eq_empty_of_not_connected hSnot]
    simp

/-- **Spanning-tree coupling union**: when `G` is loopless and `H ≤ G` is connected and
vertex-induced (`G.induce V(H) = H`), coupling any spanning tree `γ₁ ∈ H.spanningTreeSets` with any
spanning tree `γ₂ ∈ (G.shrinkSubgraph H).spanningTreeSets` produces `γ₁ ∪ γ₂ ∈ G.spanningTreeSets`
with `(γ₁ ∪ γ₂) ∩ E(H) = γ₁` and `(γ₁ ∪ γ₂) \ E(H) = γ₂`. -/
theorem union_mem_spanningTreeSets_of_shrinkSubgraph [G.Loopless] (hHG : H ≤ G)
    (hHconn : H.Connected) (hind : G.induce V(H) = H) (hγ₁ : γ₁ ∈ H.spanningTreeSets)
    (hγ₂ : γ₂ ∈ (shrinkSubgraph G H).spanningTreeSets) :
    γ₁ ∪ γ₂ ∈ G.spanningTreeSets ∧ (γ₁ ∪ γ₂) ∩ E(H) = γ₁ ∧ (γ₁ ∪ γ₂) \ E(H) = γ₂ := by
  have hγ₁E : γ₁ ⊆ E(H) := hγ₁.1
  have hγ₂E : γ₂ ⊆ E(G) \ E(H) := hγ₂.1.trans (edgeSet_shrinkSubgraph_subset G H)
  have hdisj : Disjoint γ₂ E(H) := disjoint_sdiff_left.mono_left hγ₂E
  have hinter : (γ₁ ∪ γ₂) ∩ E(H) = γ₁ := by
    rw [union_inter_distrib_right, inter_eq_left.mpr hγ₁E, hdisj.inter_eq, union_empty]
  have hsdiff : (γ₁ ∪ γ₂) \ E(H) = γ₂ := by
    rw [union_sdiff_distrib, sdiff_eq_empty.mpr hγ₁E, empty_union, hdisj.sdiff_eq_left]
  have hsubG : γ₁ ∪ γ₂ ⊆ E(G) :=
    union_subset (hγ₁E.trans hHG.edgeSet_mono) (hγ₂E.trans sdiff_subset)
  have hiff :=
    mem_spanningTreeSets_and_inter_iff_shrinkSubgraph (G := G) hHG hHconn hind (γ := γ₁ ∪ γ₂)
  rw [hinter, hsdiff] at hiff
  exact ⟨(hiff.mpr ⟨hsubG, hγ₁, hγ₂⟩).1, hinter, hsdiff⟩

end ShrinkSubgraph

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Intended-domain non-vacuity witness on the 3-vertex triangle multigraph: it is biconnected,
loopless, and `2`-vertex-connected, and admits a spanning-tree edge swap across a proper nonempty
edge subset `E₀`. -/
theorem exists_biconnected_three_verts_edge_swap_witness :
    ∃ (G : Graph (Fin 3) (Sym2 (Fin 3))) (E₀ : Set (Sym2 (Fin 3))),
      G.Loopless ∧ IsBiconnected G ∧ G.IsVertexConnected 2 ∧
        E₀ ⊆ E(G) ∧ E₀.Nonempty ∧ (E(G) \ E₀).Nonempty ∧
        ∃ ePos ∈ E(G) \ E₀, ∃ eNeg ∈ E₀, ∃ γ ∈ G.spanningTreeSets, ∃ γ' ∈ G.spanningTreeSets,
          eNeg ∈ γ ∧ ePos ∉ γ ∧ γ' = insert ePos (γ \ {eNeg}) := by
  let S : SimpleGraph (Fin 3) := ⊤
  let G : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph S
  have hloop : G.Loopless := ⟨fun e x hx ↦ by
    rw [← isLink_self_iff, ofSimpleGraph_isLink] at hx
    exact (S.mem_edgeSet.mp (hx.1 ▸ hx.2)).ne rfl⟩
  have hvc2 : G.IsVertexConnected 2 := by
    rw [isVertexConnected_ofSimpleGraph_iff]
    refine SimpleGraph.isVertexConnected_iff.mpr
      ⟨by simp only [Nat.cast_ofNat, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide, ?_⟩
    intro _ _ ⟨u, _⟩ ⟨v, _⟩
    by_cases huv : u = v
    · subst huv; exact .rfl
    · exact SimpleGraph.Adj.reachable (by simp [S, huv])
  have hbi : IsBiconnected G := isBiconnected_of_isVertexConnected hvc2
  let e₀₁ : Sym2 (Fin 3) := s(0, 1)
  let e₁₂ : Sym2 (Fin 3) := s(1, 2)
  have he₀₁ : e₀₁ ∈ E(G) := by simp [G, S, e₀₁]
  have he₁₂ : e₁₂ ∈ E(G) := by simp [G, S, e₁₂]
  have hne_e : e₁₂ ≠ e₀₁ := by decide
  let E₀ : Set (Sym2 (Fin 3)) := {e₀₁}
  have hE₀_sub : E₀ ⊆ E(G) := singleton_subset_iff.mpr he₀₁
  have hE₀_ne : E₀.Nonempty := singleton_nonempty e₀₁
  have hE₀_proper : (E(G) \ E₀).Nonempty := ⟨e₁₂, he₁₂, hne_e⟩
  exact ⟨G, E₀, hloop, hbi, hvc2, hE₀_sub, hE₀_ne, hE₀_proper,
    hbi.exists_spanningTree_edge_swap hE₀_sub hE₀_ne hE₀_proper⟩

private def pawSimpleGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (i ≠ 3 ∧ j ≠ 3 ∨ i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Intended-domain non-vacuity witness on the 4-vertex paw graph (`main.tex`): it is connected,
nontrivial, loopless, and *not* biconnected, so it admits
an articulation decomposition into two proper subgraphs in `G.edgeInducedSubgraphs`, and shrinking
its triangle core yields a 2-vertex, 1-edge loopless graph. -/
theorem exists_paw_not_isBiconnected_articulation_and_shrink_witness :
    ∃ (G H : Graph (Fin 4) (Sym2 (Fin 4))),
      G.Loopless ∧ G.Connected ∧ V(G).Nontrivial ∧ ¬ IsBiconnected G ∧
        H ∈ edgeInducedSubgraphs G ∧ G.induce V(H) = H ∧
        V(shrinkSubgraph G H).ncard = 2 ∧ E(shrinkSubgraph G H).ncard = 1 := by
  let G : Graph (Fin 4) (Sym2 (Fin 4)) := Graph.ofSimpleGraph pawSimpleGraph
  have hloop : G.Loopless := ⟨fun e x hx ↦ by
    rw [← isLink_self_iff, ofSimpleGraph_isLink] at hx
    exact (pawSimpleGraph.mem_edgeSet.mp (hx.1 ▸ hx.2)).ne rfl⟩
  have h01G : G.IsLink s(0, 1) 0 1 := by simp [G, pawSimpleGraph]
  have h12G : G.IsLink s(1, 2) 1 2 := by simp [G, pawSimpleGraph]
  have h02G : G.IsLink s(0, 2) 0 2 := by simp [G, pawSimpleGraph]
  have h23G : G.IsLink s(2, 3) 2 3 := by simp [G, pawSimpleGraph]
  have hconn : G.Connected := by
    rw [connected_iff_forall_reachable]
    refine ⟨⟨2, by simp [G]⟩, fun x y _ _ ↦ ?_⟩
    have hr2 : ∀ z : Fin 4, G.Reachable z 2 := fun z ↦ by
      fin_cases z
      · exact h02G.reachable
      · exact h12G.reachable
      · exact Reachable.refl (by simp [G])
      · exact h23G.symm.reachable
    exact (hr2 x).trans (hr2 y).symm
  have hVnt : V(G).Nontrivial := ⟨0, by simp [G], 1, by simp [G], by decide⟩
  have hcut2 : G.IsCutVertex 2 := by
    rw [isCutVertex_def]
    refine ⟨0, 3, by decide, by decide, hconn.reachable (by simp [G]) (by simp [G]), fun hr ↦ ?_⟩
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
    have hstep : ∀ {a b : Fin 4}, (G.deleteVerts {2}).Walk a b → a = 0 ∨ a = 1 → b = 0 ∨ b = 1 := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons x y _ e hxy _ ih =>
        intro hx
        rw [deleteVerts_isLink, ofSimpleGraph_isLink, mem_singleton_iff] at hxy
        have hadj : pawSimpleGraph.Adj x y := pawSimpleGraph.mem_edgeSet.mp (hxy.1.1 ▸ hxy.1.2)
        have hy2 : y ≠ 2 := hxy.2.2
        have hy01 : y = 0 ∨ y = 1 := by
          fin_cases x <;> fin_cases y <;> simp_all [pawSimpleGraph]
        exact ih hy01
    rcases hstep p (Or.inl rfl) with h | h <;> exact absurd h (by decide)
  have hnbi : ¬ IsBiconnected G := fun hbi ↦ hbi.not_isCutVertex 2 hcut2
  let V_tri : Set (Fin 4) := {0, 1, 2}
  let H : Graph (Fin 4) (Sym2 (Fin 4)) := G.induce V_tri
  have hHG : H ≤ G := G.induce_le (subset_univ _)
  have hind : G.induce V(H) = H := rfl
  have h01H : H.IsLink s(0, 1) 0 1 := ⟨h01G, by simp [V_tri], by simp [V_tri]⟩
  have h12H : H.IsLink s(1, 2) 1 2 := ⟨h12G, by simp [V_tri], by simp [V_tri]⟩
  have hHconn : H.Connected := by
    rw [connected_iff_forall_reachable]
    refine ⟨⟨1, by simp [H, V_tri]⟩, fun x y hx hy ↦ ?_⟩
    have hr1 : ∀ z ∈ V_tri, H.Reachable z 1 := by
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact h01H.reachable
      · exact Reachable.refl (by simp [H, V_tri])
      · exact h12H.symm.reachable
    exact (hr1 x hx).trans (hr1 y hy).symm
  have hHE_ne : E(H).Nonempty := ⟨s(0, 1), h01H.edge_mem⟩
  have hHS : H ∈ edgeInducedSubgraphs G :=
    ⟨⟨hHG, vertexSet_eq_activeVertexSet_of_connected_nonempty hHconn hHE_ne⟩, hHconn, hHE_ne⟩
  have hVG_card : V(G).ncard = 4 := by
    change (univ : Set (Fin 4)).ncard = 4
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hVH_card : V(H).ncard = 3 := by
    have hEq : V_tri = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by simp [V_tri]
    change V_tri.ncard = 3
    rw [hEq, ncard_coe_finset]
    decide
  have hv_shrink := ncard_vertexSet_shrinkSubgraph_of_induce_eq (G := G) hHG hHconn
  have hv_shrink_eq : V(shrinkSubgraph G H).ncard = 2 := by omega
  have he_shrink_set : E(shrinkSubgraph G H) = {s(2, 3)} := by
    rw [edgeSet_shrinkSubgraph_of_induce_eq (G := G) hHG hind]
    ext e
    induction e using Sym2.ind with | _ a b => ?_
    have heG_iff : s(a, b) ∈ E(G) ↔ pawSimpleGraph.Adj a b := pawSimpleGraph.mem_edgeSet
    rw [mem_sdiff, heG_iff, mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨hab, hnH⟩
      rcases hab.2 with ⟨ha3, hb3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have haV : a ∈ V_tri := by fin_cases a <;> simp_all [V_tri]
        have hbV : b ∈ V_tri := by fin_cases b <;> simp_all [V_tri]
        exact (hnH ⟨a, b, ⟨rfl, pawSimpleGraph.mem_edgeSet.mpr hab⟩, haV, hbV⟩).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨by simp [pawSimpleGraph], fun ⟨x, y, ⟨heq, _⟩, hx, hy⟩ ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [V_tri] at hx hy
      · refine ⟨by simp [pawSimpleGraph], fun ⟨x, y, ⟨heq, _⟩, hx, hy⟩ ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [V_tri] at hx hy
  have he_shrink_eq : E(shrinkSubgraph G H).ncard = 1 := by
    rw [he_shrink_set, ncard_singleton]
  exact ⟨G, H, hloop, hconn, hVnt, hnbi, hHS, hind, hv_shrink_eq, he_shrink_eq⟩

end NonVacuity

end Papers.arxiv_2404_06363
