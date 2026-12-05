module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isolde Adler, Eva Fluck, "Monotonicity of
   the cops and robber game for bounded depth treewidth", arXiv:2402.09139 (v1),
   https://arxiv.org/abs/2402.09139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.EdgeComponentGraph
public import Papers.arxiv_2402_09139.Partitions

/-!
# Edge Component Graphs and Edge Components

This module formalizes the edge component graph $H^X$, its edge and component bijections, and
edge components $\gamma^X_e$ from Section 4 (`\label{sec:game}`, lines 425-440, 455) of
`arXiv:2402.09139v1`.

## Main declarations

* `Papers.«arxiv-2402.09139».EdgeCompVert`, `Papers.«arxiv-2402.09139».edgeComponentGraph`,
  `Papers.«arxiv-2402.09139».edgeSet_edgeComponentGraph`,
  `Papers.«arxiv-2402.09139».edgeComponentGraph_edgeEquiv`,
  `Papers.«arxiv-2402.09139».edgeComponentGraph_componentEquiv`: the edge component graph $H^X$,
  the natural bijection $\Psi : E(H^X) \simeq E(H)$, and the component decomposition of $H^X$.
* `Papers.«arxiv-2402.09139».edgeComponent`: the edge component $\gamma^X_e$ containing an edge
  $e \in E(H)$, with component, walk, boundary, and monotonicity characterizations.
-/

public section

namespace Papers.arxiv_2402_09139

open Set
open scoped Graph Sym2

/-! ### 1. Edge component graph $H^X$ -/

/-- Vertices of the edge component graph $H^X$: disjoint union of endpoint copies for each edge
in $H[X]$, and copies of $V(C) \cup N_H(V(C))$ for each connected component $C$ of
$H \setminus X$. -/
abbrev EdgeCompVert {V β : Type*} (H : Graph V β) (X : Set V) : Type _ :=
  SimpleGraph.PlacementCopRobber.EdgeCompVert H X

/-- Underlying vertex of `H` represented by a vertex of `EdgeCompVert H X`. -/
abbrev EdgeCompVert.val {V β : Type*} {H : Graph V β} {X : Set V} : EdgeCompVert H X → V :=
  SimpleGraph.PlacementCopRobber.EdgeCompVert.val

theorem EdgeCompVert.val_inSet {V β : Type*} {H : Graph V β} {X : Set V}
    (e : {e : β // e ∈ E(H.induce X)}) (v : {v : V // H.Inc e.1 v}) :
    (SimpleGraph.PlacementCopRobber.EdgeCompVert.inSet (H := H) (X := X) e v).val = v.1 :=
  SimpleGraph.PlacementCopRobber.EdgeCompVert.val_inSet e v

theorem EdgeCompVert.val_comp {V β : Type*} {H : Graph V β} {X : Set V}
    (C : (H.deleteVerts X).ConnectedComponent)
    (v : {v : V // v ∈ V(C.1) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C.1), H.Adj v w)}) :
    (SimpleGraph.PlacementCopRobber.EdgeCompVert.comp (H := H) (X := X) C v).val = v.1 :=
  SimpleGraph.PlacementCopRobber.EdgeCompVert.val_comp C v

/-- The edge component graph $H^X$ of a graph $H$ with respect to $X \subseteq V(H)$. -/
abbrev edgeComponentGraph {V β : Type*} (H : Graph V β) (X : Set V) :
    Graph (EdgeCompVert H X) β := SimpleGraph.PlacementCopRobber.edgeComponentGraph H X

/-- Explicit vertex set of `edgeComponentGraph H X`. -/
theorem vertexSet_edgeComponentGraph {V β : Type*} (H : Graph V β) (X : Set V) :
    V(edgeComponentGraph H X) = Set.univ :=
  SimpleGraph.PlacementCopRobber.vertexSet_edgeComponentGraph H X

/-- Natural edge-set equality $E(H^X) = E(H)$. -/
theorem edgeSet_edgeComponentGraph {V β : Type*} (H : Graph V β) (X : Set V) :
    E(edgeComponentGraph H X) = E(H) :=
  SimpleGraph.PlacementCopRobber.edgeSet_edgeComponentGraph H X

/-- Natural bijection $\Psi : E(H^X) \simeq E(H)$ between edges of $H^X$ and edges of $H$. -/
abbrev edgeComponentGraph_edgeEquiv {V β : Type*} (H : Graph V β) (X : Set V) :
    E(edgeComponentGraph H X) ≃ E(H) :=
  SimpleGraph.PlacementCopRobber.edgeComponentGraphEdgeEquiv H X

theorem edgeComponentGraph_edgeEquiv_apply {V β : Type*} (H : Graph V β) (X : Set V)
    (e : E(edgeComponentGraph H X)) :
    (edgeComponentGraph_edgeEquiv H X e : β) = e.1 :=
  SimpleGraph.PlacementCopRobber.edgeComponentGraphEdgeEquiv_apply H X e

theorem edgeComponentGraph_edgeEquiv_symm_apply {V β : Type*} (H : Graph V β) (X : Set V)
    (e : E(H)) :
    ((edgeComponentGraph_edgeEquiv H X).symm e : β) = e.1 :=
  SimpleGraph.PlacementCopRobber.edgeComponentGraphEdgeEquiv_symm_apply H X e

theorem edgeComponentGraph_isLink_inSet_iff {V β : Type*} {H : Graph V β} {X : Set V} {e : β}
    {e₁ e₂ : {e : β // e ∈ E(H.induce X)}} {u₁ : {v : V // H.Inc e₁.1 v}}
    {u₂ : {v : V // H.Inc e₂.1 v}} :
    (edgeComponentGraph H X).IsLink e (.inSet e₁ u₁) (.inSet e₂ u₂) ↔
      e₁.1 = e ∧ e₂.1 = e ∧ H.IsLink e u₁.1 u₂.1 :=
  SimpleGraph.PlacementCopRobber.edgeComponentGraph_isLink_inSet_iff

theorem edgeComponentGraph_isLink_comp_iff {V β : Type*} {H : Graph V β} {X : Set V} {e : β}
    {C₁ C₂ : (H.deleteVerts X).ConnectedComponent}
    {u₁ : {v : V // v ∈ V(C₁.1) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C₁.1), H.Adj v w)}}
    {u₂ : {v : V // v ∈ V(C₂.1) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C₂.1), H.Adj v w)}} :
    (edgeComponentGraph H X).IsLink e (.comp C₁ u₁) (.comp C₂ u₂) ↔
      C₁ = C₂ ∧ H.IsLink e u₁.1 u₂.1 ∧ (u₁.1 ∈ V(C₁.1) ∨ u₂.1 ∈ V(C₁.1)) :=
  SimpleGraph.PlacementCopRobber.edgeComponentGraph_isLink_comp_iff

theorem not_edgeComponentGraph_isLink_inSet_comp {V β : Type*} {H : Graph V β} {X : Set V}
    {e : β} {e₁ : {e : β // e ∈ E(H.induce X)}} {u₁ : {v : V // H.Inc e₁.1 v}}
    {C₂ : (H.deleteVerts X).ConnectedComponent}
    {u₂ : {v : V // v ∈ V(C₂.1) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C₂.1), H.Adj v w)}} :
    ¬ (edgeComponentGraph H X).IsLink e (.inSet e₁ u₁) (.comp C₂ u₂) :=
  SimpleGraph.PlacementCopRobber.not_edgeComponentGraph_isLink_inSet_comp

theorem not_edgeComponentGraph_isLink_comp_inSet {V β : Type*} {H : Graph V β} {X : Set V}
    {e : β} {C₁ : (H.deleteVerts X).ConnectedComponent}
    {u₁ : {v : V // v ∈ V(C₁.1) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C₁.1), H.Adj v w)}}
    {e₂ : {e : β // e ∈ E(H.induce X)}} {u₂ : {v : V // H.Inc e₂.1 v}} :
    ¬ (edgeComponentGraph H X).IsLink e (.comp C₁ u₁) (.inSet e₂ u₂) :=
  SimpleGraph.PlacementCopRobber.not_edgeComponentGraph_isLink_comp_inSet

/-- Characterization of `edgeComponentGraph H X` links. -/
theorem edgeComponentGraph_def {V β : Type*} (H : Graph V β) (X : Set V) :
    V(edgeComponentGraph H X) = Set.univ ∧ E(edgeComponentGraph H X) = E(H) ∧
      ∀ e u v, (edgeComponentGraph H X).IsLink e u v ↔
        (∃ (e₁ e₂ : {e : β // e ∈ E(H.induce X)}) (u₁ : {v : V // H.Inc e₁.1 v})
            (u₂ : {v : V // H.Inc e₂.1 v}),
          u = .inSet e₁ u₁ ∧ v = .inSet e₂ u₂ ∧ e₁.1 = e ∧ e₂.1 = e ∧ H.IsLink e u₁.1 u₂.1) ∨
        (∃ (C : (H.deleteVerts X).ConnectedComponent)
            (u₁ u₂ : {v : V // v ∈ V(C.1) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C.1), H.Adj v w)}),
          u = .comp C u₁ ∧ v = .comp C u₂ ∧ H.IsLink e u₁.1 u₂.1 ∧
            (u₁.1 ∈ V(C.1) ∨ u₂.1 ∈ V(C.1))) :=
  SimpleGraph.PlacementCopRobber.edgeComponentGraph_def H X

/-- Vertex block in $H^X$ corresponding to an edge $e \in E(H[X])$. -/
abbrev inSetBlockVerts {V β : Type*} (H : Graph V β) (X : Set V)
    (e : {e : β // e ∈ E(H.induce X)}) : Set (EdgeCompVert H X) :=
  SimpleGraph.PlacementCopRobber.inSetBlockVerts H X e

/-- Vertex block in $H^X$ corresponding to a connected component $C$ of $H \setminus X$. -/
abbrev compBlockVerts {V β : Type*} (H : Graph V β) (X : Set V)
    (C : (H.deleteVerts X).ConnectedComponent) : Set (EdgeCompVert H X) :=
  SimpleGraph.PlacementCopRobber.compBlockVerts H X C

/-- Reachability in `edgeComponentGraph H X` holds if and only if the two vertices lie in the
same `inSet e` block or the same `comp C` block. -/
theorem edgeComponentGraph_reachable_iff {V β : Type*} {H : Graph V β} {X : Set V}
    {u v : EdgeCompVert H X} :
    (edgeComponentGraph H X).Reachable u v ↔
      (∃ (e : {e : β // e ∈ E(H.induce X)}) (u₁ u₂ : {w : V // H.Inc e.1 w}),
        u = .inSet e u₁ ∧ v = .inSet e u₂) ∨
      (∃ (C : (H.deleteVerts X).ConnectedComponent)
          (u₁ u₂ : {w : V // w ∈ V(C.1) ∨ (w ∈ V(H) ∧ ∃ z ∈ V(C.1), H.Adj w z)}),
        u = .comp C u₁ ∧ v = .comp C u₂) :=
  SimpleGraph.PlacementCopRobber.edgeComponentGraph_reachable_iff

/-- Every `inSet e` block induces a connected component of `edgeComponentGraph H X`. -/
theorem isConnectedComponentOf_inSetBlock {V β : Type*} (H : Graph V β) (X : Set V)
    (e : {e : β // e ∈ E(H.induce X)}) :
    ((edgeComponentGraph H X).induce (inSetBlockVerts H X e)).IsConnectedComponentOf
      (edgeComponentGraph H X) :=
  SimpleGraph.PlacementCopRobber.isConnectedComponentOf_inSetBlock H X e

/-- Every `comp C` block induces a connected component of `edgeComponentGraph H X`. -/
theorem isConnectedComponentOf_compBlock {V β : Type*} (H : Graph V β) (X : Set V)
    (C : (H.deleteVerts X).ConnectedComponent) :
    ((edgeComponentGraph H X).induce (compBlockVerts H X C)).IsConnectedComponentOf
      (edgeComponentGraph H X) :=
  SimpleGraph.PlacementCopRobber.isConnectedComponentOf_compBlock H X C

/-- Bijection between connected components of $H^X$ and the disjoint union of $E(H[X])$ and
connected components of $H \setminus X$. -/
noncomputable abbrev edgeComponentGraph_componentEquiv {V β : Type*} (H : Graph V β) (X : Set V) :
    ({e : β // e ∈ E(H.induce X)} ⊕ (H.deleteVerts X).ConnectedComponent) ≃
      (edgeComponentGraph H X).ConnectedComponent :=
  SimpleGraph.PlacementCopRobber.edgeComponentGraphComponentEquiv H X

/-! ### 2. Edge components $\gamma^X_e$ (`edgeComponent`) -/

/-- The edge component $\gamma^X_e \subseteq E(H)$ of $e$ in $H$ with respect to $X$: defined as
the edge set of the connected component of $H^X$ containing $e$ (and $\emptyset$ if
$e \notin E(H)$). -/
abbrev edgeComponent {V β : Type*} (H : Graph V β) (X : Set V) (e : β) : Set β :=
  SimpleGraph.PlacementCopRobber.edgeComponent H X e

theorem edgeComponent_def {V β : Type*} (H : Graph V β) (X : Set V) (e : β) :
    edgeComponent H X e =
      {e' : β | ∃ D : (edgeComponentGraph H X).ConnectedComponent, e ∈ E(D.1) ∧ e' ∈ E(D.1)} :=
  SimpleGraph.PlacementCopRobber.edgeComponent_def H X e

theorem mem_edgeComponent_iff_exists_component {V β : Type*} {H : Graph V β} {X : Set V}
    {e e' : β} :
    e' ∈ edgeComponent H X e ↔
      ∃ D : (edgeComponentGraph H X).ConnectedComponent, e ∈ E(D.1) ∧ e' ∈ E(D.1) :=
  SimpleGraph.PlacementCopRobber.mem_edgeComponent_iff_exists_component

/-- Every edge in `edgeComponent H X e` belongs to `E(H)`. -/
theorem edgeComponent_subset_edgeSet {V β : Type*} (H : Graph V β) (X : Set V) (e : β) :
    edgeComponent H X e ⊆ E(H) := SimpleGraph.PlacementCopRobber.edgeComponent_subset_edgeSet H X e

/-- If $e \notin E(H)$, its edge component is empty. -/
theorem edgeComponent_eq_empty_of_notMem {V β : Type*} {H : Graph V β} {X : Set V} {e : β}
    (he : e ∉ E(H)) : edgeComponent H X e = ∅ :=
  SimpleGraph.PlacementCopRobber.edgeComponent_eq_empty_of_notMem he

/-- Every edge $e \in E(H)$ belongs to its own edge component $\gamma^X_e$. -/
theorem mem_edgeComponent_self {V β : Type*} {H : Graph V β} {X : Set V} {e : β}
    (he : e ∈ E(H)) : e ∈ edgeComponent H X e :=
  SimpleGraph.PlacementCopRobber.mem_edgeComponent_self he

/-- If all endpoints of $e \in E(H)$ lie in $X$, then $\gamma^X_e = \{e\}$. -/
theorem edgeComponent_eq_singleton_of_captured {V β : Type*} {H : Graph V β} {X : Set V}
    {e : β} (he : e ∈ E(H)) (hcap : ∀ v, H.Inc e v → v ∈ X) :
    edgeComponent H X e = {e} :=
  SimpleGraph.PlacementCopRobber.edgeComponent_eq_singleton_of_captured he hcap

/-- If $e \in E(H)$ is incident to $u \notin X$ and $C$ is the component of $u$ in $H \setminus X$,
then $\gamma^X_e$ consists of all edges of $H$ incident to $V(C)$. -/
theorem edgeComponent_eq_comp_of_not_captured {V β : Type*} {H : Graph V β} {X : Set V}
    {e : β} {u : V} (huX : u ∉ X) (hinc : H.Inc e u) :
    let hu_del : u ∈ V(H.deleteVerts X) :=
      (Graph.vertexSet_deleteVerts H X).symm ▸ ⟨hinc.vertex_mem, huX⟩
    let C := (H.deleteVerts X).connectedComponentOf u hu_del
    edgeComponent H X e = {e' ∈ E(H) | ∃ w ∈ V(C.1), H.Inc e' w} :=
  SimpleGraph.PlacementCopRobber.edgeComponent_eq_comp_of_not_captured huX hinc

/-- If $e' \in \gamma^X_e$, then $\gamma^X_{e'} = \gamma^X_e$. -/
theorem edgeComponent_eq_of_mem {V β : Type*} {H : Graph V β} {X : Set V} {e e' : β}
    (h : e' ∈ edgeComponent H X e) : edgeComponent H X e' = edgeComponent H X e :=
  SimpleGraph.PlacementCopRobber.edgeComponent_eq_of_mem h

/-- Any two edge components in $H$ with respect to $X$ are either disjoint or equal. -/
theorem disjoint_or_eq_edgeComponent {V β : Type*} (H : Graph V β) (X : Set V) (e₁ e₂ : β) :
    Disjoint (edgeComponent H X e₁) (edgeComponent H X e₂) ∨
      edgeComponent H X e₁ = edgeComponent H X e₂ :=
  SimpleGraph.PlacementCopRobber.disjoint_or_eq_edgeComponent H X e₁ e₂

/-- Walk characterization of $\gamma^X_e$: $e' \in \gamma^X_e$ if and only if either
$e' = e \in E(H)$ or there are non-$X$ endpoints of $e$ and $e'$ connected by a walk in $H$
avoiding $X$. -/
theorem mem_edgeComponent_iff_exists_walk {V β : Type*} {H : Graph V β} {X : Set V} {e e' : β} :
    e' ∈ edgeComponent H X e ↔
      (e ∈ E(H) ∧ e' = e) ∨
      ∃ u v : V, H.Inc e u ∧ H.Inc e' v ∧ u ∉ X ∧ v ∉ X ∧
        ∃ p : H.Walk u v, ∀ w ∈ p.support, w ∉ X :=
  SimpleGraph.PlacementCopRobber.mem_edgeComponent_iff_exists_walk

/-- Reverse monotonicity of edge components: if $X_1 \subseteq X_2$ and $e \in E(H)$, then
$\gamma^{X_2}_e \subseteq \gamma^{X_1}_e$. -/
theorem edgeComponent_mono_of_subset {V β : Type*} {H : Graph V β} {X₁ X₂ : Set V} {e : β}
    (hsub : X₁ ⊆ X₂) (he : e ∈ E(H)) :
    edgeComponent H X₂ e ⊆ edgeComponent H X₁ e :=
  SimpleGraph.PlacementCopRobber.edgeComponent_mono_of_subset hsub he

/-- Every vertex in the edge boundary $\delta_H(\gamma^X_e)$ lies in $X$. -/
theorem edgeBoundary_edgeComponent_subset {V β : Type*} {H : Graph V β} (X : Set V) {e : β} :
    edgeBoundary H (edgeComponent H X e) ⊆ X :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_edgeComponent_subset X

/-- If `edgeComponent H X e` is nonempty, then `e ∈ E(H)`. -/
theorem mem_edgeSet_of_mem_edgeComponent {V β : Type*} {H : Graph V β} {X : Set V}
    {e e' : β} (h : e' ∈ edgeComponent H X e) : e ∈ E(H) :=
  SimpleGraph.PlacementCopRobber.mem_edgeSet_of_mem_edgeComponent h

end Papers.arxiv_2402_09139
