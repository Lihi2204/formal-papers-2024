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

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.Partitions

/-!
# Set Partitions, Self-Loop Closures, Edge Boundaries, and Submodularity

This module formalizes the preliminary definitions and edge-partition submodularity results for
`arXiv:2402.09139v1`:

- `loopClosure`: the multigraph $G^\circ$ obtained from a simple graph $G$ by adding a self-loop
  $vv$ at every vertex $v \in V(G)$.
- `edgeBoundary`: the vertex boundary $\delta_H(X)$ of an edge subset $X$ in a graph $H$,
  consisting of vertices incident both to an edge in $X$ and to an edge of $H$ outside $X$.
- `SetPartition`: ordered finite-tuple partitions of a set $A$ (allowing empty parts), together
  with `SetPartition.ofFintype`, `SetPartition.twoParts`, and the $F$-extension
  `SetPartition.extend`.
- `partBoundary` and `partWidth`: the vertex boundary $\delta(\pi)$ and width
  $\mathrm{wd}(\pi) = |\delta(\pi)|$ of an edge partition $\pi$.
- `IsSubmodularPartFn`, `partWidth_add_partWidth_extend_le`, and `isSubmodularPartFn_partWidth`:
  submodularity of edge-partition width under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_09139

open Set
open scoped Graph Sym2

/-! ### Self-loop closure $G^\circ$ -/

/-- The graph $G^\circ$ obtained from a simple graph $G$ by adding all self-loops $s(v, v)$ for
every vertex $v$. -/
abbrev loopClosure {V : Type*} (G : SimpleGraph V) : Graph V (Sym2 V) :=
  SimpleGraph.PlacementCopRobber.loopClosure G

/-- Characterization of the vertex set, edge set, and link relation of `loopClosure G`. -/
theorem loopClosure_def {V : Type*} (G : SimpleGraph V) :
    V(loopClosure G) = Set.univ ∧
      E(loopClosure G) = {e : Sym2 V | e.IsDiag ∨ e ∈ G.edgeSet} ∧
      ∀ e x y, (loopClosure G).IsLink e x y ↔ e = s(x, y) ∧ (x = y ∨ G.Adj x y) :=
  SimpleGraph.PlacementCopRobber.loopClosure_def G

/-- The vertex set of `loopClosure G` is `Set.univ`. -/
theorem vertexSet_loopClosure {V : Type*} (G : SimpleGraph V) :
    V(loopClosure G) = Set.univ := SimpleGraph.PlacementCopRobber.vertexSet_loopClosure G

/-- Explicit description of the edge set of `loopClosure G`. -/
theorem edgeSet_loopClosure {V : Type*} (G : SimpleGraph V) :
    E(loopClosure G) = {e : Sym2 V | e.IsDiag ∨ e ∈ G.edgeSet} :=
  SimpleGraph.PlacementCopRobber.edgeSet_loopClosure G

/-- An unordered pair lies in `E(loopClosure G)` if and only if it is a self-loop or an edge of
`G`. -/
theorem mem_edgeSet_loopClosure_iff {V : Type*} {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ E(loopClosure G) ↔ e.IsDiag ∨ e ∈ G.edgeSet :=
  SimpleGraph.PlacementCopRobber.mem_edgeSet_loopClosure_iff

/-- Link relation in `loopClosure G`. -/
theorem loopClosure_isLink_iff {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {x y : V} :
    (loopClosure G).IsLink e x y ↔ e = s(x, y) ∧ (x = y ∨ G.Adj x y) :=
  SimpleGraph.PlacementCopRobber.loopClosure_isLink_iff

/-- Incidence in `loopClosure G` in terms of edge validity and pair membership. -/
theorem loopClosure_inc_iff {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {x : V} :
    (loopClosure G).Inc e x ↔ (e.IsDiag ∨ e ∈ G.edgeSet) ∧ x ∈ e :=
  SimpleGraph.PlacementCopRobber.loopClosure_inc_iff

/-- Incidence in `loopClosure G` holds if and only if the edge belongs to `E(loopClosure G)` and
contains the vertex. -/
theorem loopClosure_inc_iff_mem_edgeSet {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {x : V} :
    (loopClosure G).Inc e x ↔ e ∈ E(loopClosure G) ∧ x ∈ e :=
  SimpleGraph.PlacementCopRobber.loopClosure_inc_iff_mem_edgeSet

/-- Self-loops at `x` in `loopClosure G` are precisely the diagonal pairs `s(x, x)`. -/
theorem loopClosure_isLoopAt_iff {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {x : V} :
    (loopClosure G).IsLoopAt e x ↔ e = s(x, x) :=
  SimpleGraph.PlacementCopRobber.loopClosure_isLoopAt_iff

/-- Adjacency in `loopClosure G` is reflexive closure of adjacency in `G`. -/
theorem loopClosure_adj_iff {V : Type*} {G : SimpleGraph V} {x y : V} :
    (loopClosure G).Adj x y ↔ x = y ∨ G.Adj x y :=
  SimpleGraph.PlacementCopRobber.loopClosure_adj_iff

/-- `Graph.ofSimpleGraph G` is a spanning subgraph of `loopClosure G`. -/
theorem ofSimpleGraph_isSpanningSubgraph_loopClosure {V : Type*} (G : SimpleGraph V) :
    Graph.ofSimpleGraph G ≤s loopClosure G :=
  SimpleGraph.PlacementCopRobber.ofSimpleGraph_isSpanningSubgraph_loopClosure G

/-- `Graph.ofSimpleGraph G` is a subgraph of `loopClosure G`. -/
theorem ofSimpleGraph_le_loopClosure {V : Type*} (G : SimpleGraph V) :
    Graph.ofSimpleGraph G ≤ loopClosure G :=
  SimpleGraph.PlacementCopRobber.ofSimpleGraph_le_loopClosure G

/-- The edge set of `loopClosure G` is empty if and only if the vertex type `V` is empty. -/
theorem loopClosure_edgeSet_eq_empty_iff {V : Type*} {G : SimpleGraph V} :
    E(loopClosure G) = ∅ ↔ IsEmpty V :=
  SimpleGraph.PlacementCopRobber.loopClosure_edgeSet_eq_empty_iff

/-! ### Edge boundary $\delta_H(X)$ -/

/-- The vertex boundary $\delta_H(X)$ of an edge set $X$ in a graph $H$: the set of vertices
incident to both an edge in $X$ and an edge of $H$ outside $X$. -/
abbrev edgeBoundary {V β : Type*} (H : Graph V β) (X : Set β) : Set V :=
  SimpleGraph.PlacementCopRobber.edgeBoundary H X

/-- Explicit set-builder definition of `edgeBoundary`. -/
theorem edgeBoundary_def {V β : Type*} (H : Graph V β) (X : Set β) :
    edgeBoundary H X = {v : V | ∃ e ∈ X, ∃ e' ∉ X, H.Inc e v ∧ H.Inc e' v} :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_def H X

/-- Membership in `edgeBoundary H X`. -/
theorem mem_edgeBoundary_iff {V β : Type*} {H : Graph V β} {X : Set β} {v : V} :
    v ∈ edgeBoundary H X ↔ ∃ e ∈ X, ∃ e' ∉ X, H.Inc e v ∧ H.Inc e' v :=
  SimpleGraph.PlacementCopRobber.mem_edgeBoundary_iff

/-- Membership in `edgeBoundary H X` expressed with `e' ∈ E(H) \ X`. -/
theorem mem_edgeBoundary_iff_sdiff {V β : Type*} {H : Graph V β} {X : Set β} {v : V} :
    v ∈ edgeBoundary H X ↔ ∃ e ∈ X, ∃ e' ∈ E(H) \ X, H.Inc e v ∧ H.Inc e' v :=
  SimpleGraph.PlacementCopRobber.mem_edgeBoundary_iff_sdiff

/-- Expression of `edgeBoundary H X` as a nested bounded union over edge pairs. -/
theorem edgeBoundary_eq_biUnion {V β : Type*} (H : Graph V β) (X : Set β) :
    edgeBoundary H X = ⋃ e ∈ X, ⋃ e' ∈ E(H) \ X, {v : V | H.Inc e v ∧ H.Inc e' v} :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_eq_biUnion H X

/-- Every vertex in `edgeBoundary H X` belongs to `V(H)`. -/
theorem edgeBoundary_subset_vertexSet {V β : Type*} (H : Graph V β) (X : Set β) :
    edgeBoundary H X ⊆ V(H) := SimpleGraph.PlacementCopRobber.edgeBoundary_subset_vertexSet H X

/-- Intersecting `X` with `E(H)` does not change `edgeBoundary H X`. -/
theorem edgeBoundary_inter_edgeSet {V β : Type*} (H : Graph V β) (X : Set β) :
    edgeBoundary H (X ∩ E(H)) = edgeBoundary H X :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_inter_edgeSet H X

/-- Intersecting `E(H)` on the left with `X` does not change `edgeBoundary H X`. -/
theorem edgeBoundary_edgeSet_inter {V β : Type*} (H : Graph V β) (X : Set β) :
    edgeBoundary H (E(H) ∩ X) = edgeBoundary H X :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_edgeSet_inter H X

/-- The edge boundary of the empty set is empty. -/
theorem edgeBoundary_empty {V β : Type*} (H : Graph V β) :
    edgeBoundary H ∅ = ∅ := SimpleGraph.PlacementCopRobber.edgeBoundary_empty H

/-- The edge boundary of `Set.univ` is empty. -/
theorem edgeBoundary_univ {V β : Type*} (H : Graph V β) :
    edgeBoundary H Set.univ = ∅ := SimpleGraph.PlacementCopRobber.edgeBoundary_univ H

/-- The edge boundary of the full edge set `E(H)` is empty. -/
theorem edgeBoundary_edgeSet {V β : Type*} (H : Graph V β) :
    edgeBoundary H E(H) = ∅ := SimpleGraph.PlacementCopRobber.edgeBoundary_edgeSet H

/-- Taking the complement of `X` removes no boundary vertices and adds none. -/
theorem edgeBoundary_compl {V β : Type*} (H : Graph V β) (X : Set β) :
    edgeBoundary H Xᶜ = edgeBoundary H X := SimpleGraph.PlacementCopRobber.edgeBoundary_compl H X

/-- Taking the relative complement `E(H) \ X` preserves `edgeBoundary H`. -/
theorem edgeBoundary_sdiff_self {V β : Type*} (H : Graph V β) (X : Set β) :
    edgeBoundary H (E(H) \ X) = edgeBoundary H X :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_sdiff_self H X

/-- Monotonicity of `edgeBoundary` with respect to the subgraph relation `H₁ ≤ H₂`. -/
theorem edgeBoundary_mono_sub {V β : Type*} {H₁ H₂ : Graph V β} (h : H₁ ≤ H₂) (X : Set β) :
    edgeBoundary H₁ X ⊆ edgeBoundary H₂ X :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_mono_sub h X

/-- Subadditivity of `edgeBoundary` under union. -/
theorem edgeBoundary_union_subset {V β : Type*} (H : Graph V β) (X Y : Set β) :
    edgeBoundary H (X ∪ Y) ⊆ edgeBoundary H X ∪ edgeBoundary H Y :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_union_subset H X Y

/-- Subadditivity of `edgeBoundary` under intersection. -/
theorem edgeBoundary_inter_subset {V β : Type*} (H : Graph V β) (X Y : Set β) :
    edgeBoundary H (X ∩ Y) ⊆ edgeBoundary H X ∪ edgeBoundary H Y :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_inter_subset H X Y

/-- Subadditivity of `edgeBoundary` under set difference. -/
theorem edgeBoundary_sdiff_subset {V β : Type*} (H : Graph V β) (X Y : Set β) :
    edgeBoundary H (X \ Y) ⊆ edgeBoundary H X ∪ edgeBoundary H Y :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_sdiff_subset H X Y

/-- If every edge of `H` is a loop and each vertex has at most one loop, every edge boundary in
`H` is empty. -/
theorem edgeBoundary_eq_empty_of_isLoopAt_only {V β : Type*} {H : Graph V β}
    (hloop : ∀ e v, H.Inc e v → H.IsLoopAt e v)
    (huniq : ∀ e₁ e₂ v, H.IsLoopAt e₁ v → H.IsLoopAt e₂ v → e₁ = e₂) (X : Set β) :
    edgeBoundary H X = ∅ :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_eq_empty_of_isLoopAt_only hloop huniq X

/-- In `loopClosure ⊥`, every edge boundary is empty because each vertex has only its own
self-loop. -/
theorem edgeBoundary_loopClosure_bot {V : Type*} (X : Set (Sym2 V)) :
    edgeBoundary (loopClosure (⊥ : SimpleGraph V)) X = ∅ :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_loopClosure_bot X

/-- For an edge $uv$ of $G$, the boundary $\delta_{G^\circ}(\{s(u, v)\})$ in `loopClosure G` is
$\{u, v\}$. -/
theorem edgeBoundary_loopClosure_singleton_nonloop {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    edgeBoundary (loopClosure G) {s(u, v)} = {u, v} :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_loopClosure_singleton_nonloop hadj

/-- Membership in $\delta_{G^\circ}(\{s(v, v)\})$ holds if and only if the vertex is $v$ and $v$
is non-isolated in $G$. -/
theorem mem_edgeBoundary_loopClosure_singleton_loop_iff {V : Type*} {G : SimpleGraph V}
    {v w : V} :
    w ∈ edgeBoundary (loopClosure G) {s(v, v)} ↔ w = v ∧ ∃ u, G.Adj v u :=
  SimpleGraph.PlacementCopRobber.mem_edgeBoundary_loopClosure_singleton_loop_iff

/-- The boundary $\delta_{G^\circ}(\{s(v, v)\})$ is always contained in $\{v\}$. -/
theorem edgeBoundary_loopClosure_singleton_loop_subset {V : Type*} (G : SimpleGraph V) (v : V) :
    edgeBoundary (loopClosure G) {s(v, v)} ⊆ {v} :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_loopClosure_singleton_loop_subset G v

/-- When $v$ has a neighbor in $G$, $\delta_{G^\circ}(\{s(v, v)\}) = \{v\}$. -/
theorem edgeBoundary_loopClosure_singleton_loop_of_exists_adj {V : Type*} {G : SimpleGraph V}
    {v : V} (h : ∃ u, G.Adj v u) :
    edgeBoundary (loopClosure G) {s(v, v)} = {v} :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_loopClosure_singleton_loop_of_exists_adj h

/-- When $v$ has a neighbor $u$ in $G$, $\delta_{G^\circ}(\{s(v, v)\}) = \{v\}$. -/
theorem edgeBoundary_loopClosure_singleton_loop_of_adj {V : Type*} {G : SimpleGraph V}
    {v u : V} (hadj : G.Adj v u) :
    edgeBoundary (loopClosure G) {s(v, v)} = {v} :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_loopClosure_singleton_loop_of_adj hadj

/-- When $v$ is isolated in $G$, $\delta_{G^\circ}(\{s(v, v)\}) = \emptyset$. -/
theorem edgeBoundary_loopClosure_singleton_loop_of_isolated {V : Type*} {G : SimpleGraph V}
    {v : V} (h : ∀ u, ¬ G.Adj v u) :
    edgeBoundary (loopClosure G) {s(v, v)} = ∅ :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_loopClosure_singleton_loop_of_isolated h

/-- Dichotomy for $\delta_{G^\circ}(\{s(v, v)\})$: equals $\{v\}$ when $v$ has a neighbor in $G$,
and $\emptyset$ when $v$ is isolated in $G$. -/
theorem edgeBoundary_loopClosure_singleton_loop {V : Type*} (G : SimpleGraph V) (v : V) :
    ((∃ u, G.Adj v u) ∧ edgeBoundary (loopClosure G) {s(v, v)} = {v}) ∨
      ((∀ u, ¬ G.Adj v u) ∧ edgeBoundary (loopClosure G) {s(v, v)} = ∅) :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_loopClosure_singleton_loop G v

/-! ### Ordered finite-tuple set partitions -/

/-- An ordered finite-tuple partition of a set $A$, allowing empty parts. -/
abbrev SetPartition {α : Type*} (A : Set α) : Type _ :=
  SimpleGraph.PlacementCopRobber.SetPartition A

namespace SetPartition

/-- Extensionality for `SetPartition` of equal size. -/
theorem ext_of_size_eq {α : Type*} {A : Set α} {P Q : SetPartition A} (hsize : P.size = Q.size)
    (hparts : ∀ (i : Fin P.size), P.parts i = Q.parts (Fin.cast hsize i)) : P = Q :=
  SimpleGraph.PlacementCopRobber.SetPartition.ext_of_size_eq hsize hparts

/-- Every part of a `SetPartition A` is a subset of $A$. -/
theorem parts_subset {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size) :
    P.parts i ⊆ A := SimpleGraph.PlacementCopRobber.SetPartition.parts_subset P i

/-- Distinct indices of `P` have disjoint parts. -/
theorem disjoint_parts {α : Type*} {A : Set α} (P : SetPartition A) {i j : Fin P.size}
    (hij : i ≠ j) : Disjoint (P.parts i) (P.parts j) :=
  SimpleGraph.PlacementCopRobber.SetPartition.disjoint_parts P hij

/-- Every element of $A$ belongs to some part of `P`. -/
theorem exists_mem_parts {α : Type*} {A : Set α} (P : SetPartition A) {x : α} (hx : x ∈ A) :
    ∃ i : Fin P.size, x ∈ P.parts i :=
  SimpleGraph.PlacementCopRobber.SetPartition.exists_mem_parts P hx

/-- If an element belongs to two parts of `P`, their indices are equal. -/
theorem eq_of_mem_parts {α : Type*} {A : Set α} (P : SetPartition A) {i j : Fin P.size} {x : α}
    (hi : x ∈ P.parts i) (hj : x ∈ P.parts j) : i = j :=
  SimpleGraph.PlacementCopRobber.SetPartition.eq_of_mem_parts P hi hj

/-- Smart constructor building a `SetPartition A` from a finite-indexed pairwise-disjoint family
covering $A$. -/
noncomputable abbrev ofFintype {α ι : Type*} {A : Set α} [Fintype ι] (f : ι → Set α)
    (hdisj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) (hunion : (⋃ x, f x) = A) :
    SetPartition A := SimpleGraph.PlacementCopRobber.SetPartition.ofFintype f hdisj hunion

/-- The size of `SetPartition.ofFintype` equals `Fintype.card ι`. -/
theorem ofFintype_size {α ι : Type*} {A : Set α} [Fintype ι] (f : ι → Set α)
    (hdisj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) (hunion : (⋃ x, f x) = A) :
    (ofFintype f hdisj hunion).size = Fintype.card ι :=
  SimpleGraph.PlacementCopRobber.SetPartition.ofFintype_size f hdisj hunion

/-- Canonical equivalence between the index type `ι` and `Fin (ofFintype f hdisj hunion).size`. -/
noncomputable abbrev ofFintypeEquiv {α ι : Type*} {A : Set α} [Fintype ι] (f : ι → Set α)
    (hdisj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) (hunion : (⋃ x, f x) = A) :
    ι ≃ Fin (ofFintype f hdisj hunion).size :=
  SimpleGraph.PlacementCopRobber.SetPartition.ofFintypeEquiv f hdisj hunion

/-- Explicit formula for the parts of `SetPartition.ofFintype`. -/
theorem ofFintype_parts_def {α ι : Type*} {A : Set α} [Fintype ι] (f : ι → Set α)
    (hdisj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) (hunion : (⋃ x, f x) = A)
    (i : Fin (ofFintype f hdisj hunion).size) :
    (ofFintype f hdisj hunion).parts i = f ((ofFintypeEquiv f hdisj hunion).symm i) :=
  SimpleGraph.PlacementCopRobber.SetPartition.ofFintype_parts_def f hdisj hunion i

/-- Evaluating `ofFintype` at `ofFintypeEquiv ... x` recovers `f x`. -/
theorem ofFintype_parts_equiv {α ι : Type*} {A : Set α} [Fintype ι] (f : ι → Set α)
    (hdisj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) (hunion : (⋃ x, f x) = A) (x : ι) :
    (ofFintype f hdisj hunion).parts (ofFintypeEquiv f hdisj hunion x) = f x :=
  SimpleGraph.PlacementCopRobber.SetPartition.ofFintype_parts_equiv f hdisj hunion x

/-- Reindexing an `iUnion` over the parts of `ofFintype` back to `ι`. -/
theorem iUnion_ofFintype_parts {α β ι : Type*} {A : Set α} [Fintype ι] (f : ι → Set α)
    (hdisj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) (hunion : (⋃ x, f x) = A)
    (g : Set α → Set β) :
    (⋃ i, g ((ofFintype f hdisj hunion).parts i)) = ⋃ x : ι, g (f x) :=
  SimpleGraph.PlacementCopRobber.SetPartition.iUnion_ofFintype_parts f hdisj hunion g

/-- The two-part partition $(X, A \setminus X)$ of $A$ for $X \subseteq A$. -/
abbrev twoParts {α : Type*} (A X : Set α) (hX : X ⊆ A) : SetPartition A :=
  SimpleGraph.PlacementCopRobber.SetPartition.twoParts A X hX

/-- `twoParts` has size `2`. -/
theorem twoParts_size {α : Type*} (A X : Set α) (hX : X ⊆ A) :
    (twoParts A X hX).size = 2 := SimpleGraph.PlacementCopRobber.SetPartition.twoParts_size A X hX

/-- Non-zero size instance witness for `twoParts`. -/
abbrev instNeZeroTwoPartsSize {α : Type*} (A X : Set α) (hX : X ⊆ A) :
    NeZero (twoParts A X hX).size :=
  SimpleGraph.PlacementCopRobber.SetPartition.instNeZeroTwoPartsSize A X hX

/-- Explicit formula for the parts of `SetPartition.twoParts`. -/
theorem twoParts_parts_def {α : Type*} (A X : Set α) (hX : X ⊆ A)
    (i : Fin (twoParts A X hX).size) :
    (twoParts A X hX).parts i = if i.val = 0 then X else A \ X :=
  SimpleGraph.PlacementCopRobber.SetPartition.twoParts_parts_def A X hX i

/-- Part `0` of `twoParts A X hX` is `X`. -/
theorem twoParts_parts_zero {α : Type*} (A X : Set α) (hX : X ⊆ A) :
    (twoParts A X hX).parts 0 = X :=
  SimpleGraph.PlacementCopRobber.SetPartition.twoParts_parts_zero A X hX

/-- Part `1` of `twoParts A X hX` is `A \ X`. -/
theorem twoParts_parts_one {α : Type*} (A X : Set α) (hX : X ⊆ A) :
    (twoParts A X hX).parts 1 = A \ X :=
  SimpleGraph.PlacementCopRobber.SetPartition.twoParts_parts_one A X hX

/-- The $F$-extension $P_{X_i \to F}$ of a partition $P$ of $A$ at index $i$: adds $F \cap A$ to
part $i$ and removes $F$ from all other parts. -/
abbrev extend {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size) (F : Set α) :
    SetPartition A := SimpleGraph.PlacementCopRobber.SetPartition.extend P i F

/-- Unapplied formula for the parts of `P.extend i F`. -/
theorem extend_parts_def {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size)
    (F : Set α) :
    (P.extend i F).parts = fun j ↦ if j = i then (P.parts i ∪ F) ∩ A else P.parts j \ F :=
  SimpleGraph.PlacementCopRobber.SetPartition.extend_parts_def P i F

/-- Extending a partition preserves its size. -/
theorem extend_size {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size) (F : Set α) :
    (P.extend i F).size = P.size := SimpleGraph.PlacementCopRobber.SetPartition.extend_size P i F

/-- At the extended index `i`, `(P.extend i F).parts i` equals `(P.parts i ∪ F) ∩ A`. -/
theorem extend_parts_self {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size)
    (F : Set α) :
    (P.extend i F).parts i = (P.parts i ∪ F) ∩ A :=
  SimpleGraph.PlacementCopRobber.SetPartition.extend_parts_self P i F

/-- At any index `j ≠ i`, `(P.extend i F).parts j` equals `P.parts j \ F`. -/
theorem extend_parts_ne {α : Type*} {A : Set α} (P : SetPartition A) (i j : Fin P.size)
    (F : Set α) (h : j ≠ i) :
    (P.extend i F).parts j = P.parts j \ F :=
  SimpleGraph.PlacementCopRobber.SetPartition.extend_parts_ne P i j F h

/-- When `F ⊆ A`, `(P.extend i F).parts i` simplifies to `P.parts i ∪ F`. -/
theorem extend_parts_self_of_subset {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size)
    {F : Set α} (hF : F ⊆ A) :
    (P.extend i F).parts i = P.parts i ∪ F :=
  SimpleGraph.PlacementCopRobber.SetPartition.extend_parts_self_of_subset P i hF

/-- Complement of part `i` in `A` equals the union of all other parts. -/
theorem sdiff_parts_eq_biUnion {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size) :
    A \ P.parts i = ⋃ (j : Fin P.size) (_ : j ≠ i), P.parts j :=
  SimpleGraph.PlacementCopRobber.SetPartition.sdiff_parts_eq_biUnion P i

/-- Extending part `i` by a subset already contained in `P.parts i` leaves `P` unchanged. -/
theorem extend_of_subset_parts {α : Type*} {A : Set α} {P : SetPartition A} {i : Fin P.size}
    {F : Set α} (hF : F ⊆ P.parts i) :
    P.extend i F = P := SimpleGraph.PlacementCopRobber.SetPartition.extend_of_subset_parts hF

/-- Extending any part by the empty set leaves `P` unchanged. -/
theorem extend_empty {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size) :
    P.extend i ∅ = P := SimpleGraph.PlacementCopRobber.SetPartition.extend_empty P i

end SetPartition

/-! ### Partition boundary $\delta(\pi)$ and partition width $\mathrm{wd}(\pi)$ -/

/-- The vertex boundary $\delta_H(P) = \bigcup_i \delta_H(P_i)$ of an edge partition $P$ of
$H$. -/
abbrev partBoundary {V β : Type*} (H : Graph V β) (P : SetPartition E(H)) : Set V :=
  SimpleGraph.PlacementCopRobber.partBoundary H P

/-- Explicit `iUnion` definition of `partBoundary`. -/
theorem partBoundary_def {V β : Type*} (H : Graph V β) (P : SetPartition E(H)) :
    partBoundary H P = ⋃ i : Fin P.size, edgeBoundary H (P.parts i) :=
  SimpleGraph.PlacementCopRobber.partBoundary_def H P

/-- Membership in `partBoundary H P`. -/
theorem mem_partBoundary_iff {V β : Type*} {H : Graph V β} {P : SetPartition E(H)} {v : V} :
    v ∈ partBoundary H P ↔ ∃ i : Fin P.size, v ∈ edgeBoundary H (P.parts i) :=
  SimpleGraph.PlacementCopRobber.mem_partBoundary_iff

/-- Every part's edge boundary is contained in `partBoundary H P`. -/
theorem edgeBoundary_parts_subset_partBoundary {V β : Type*} (H : Graph V β)
    (P : SetPartition E(H)) (i : Fin P.size) :
    edgeBoundary H (P.parts i) ⊆ partBoundary H P :=
  SimpleGraph.PlacementCopRobber.edgeBoundary_parts_subset_partBoundary H P i

/-- `partBoundary H P` is always a subset of `V(H)`. -/
theorem partBoundary_subset_vertexSet {V β : Type*} (H : Graph V β) (P : SetPartition E(H)) :
    partBoundary H P ⊆ V(H) := SimpleGraph.PlacementCopRobber.partBoundary_subset_vertexSet H P

/-- Partition boundary of `SetPartition.ofFintype` as a union over the original index type. -/
theorem partBoundary_ofFintype {V β ι : Type*} [Fintype ι] (H : Graph V β) (f : ι → Set β)
    (hdisj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) (hunion : (⋃ x, f x) = E(H)) :
    partBoundary H (SetPartition.ofFintype f hdisj hunion) = ⋃ x : ι, edgeBoundary H (f x) :=
  SimpleGraph.PlacementCopRobber.partBoundary_ofFintype H f hdisj hunion

/-- For any two-part partition `P` of `E(H)` and any index `i`, `partBoundary H P` equals
`edgeBoundary H (P.parts i)`. -/
theorem partBoundary_eq_edgeBoundary_of_size_eq_two {V β : Type*} (H : Graph V β)
    (P : SetPartition E(H)) (h : P.size = 2) (i : Fin P.size) :
    partBoundary H P = edgeBoundary H (P.parts i) :=
  SimpleGraph.PlacementCopRobber.partBoundary_eq_edgeBoundary_of_size_eq_two H P h i

/-- For a two-part partition `P` of `E(H)`, `partBoundary H P` equals the boundary of its first
part. -/
theorem partBoundary_two_parts {V β : Type*} (H : Graph V β) (P : SetPartition E(H))
    (h : P.size = 2) :
    partBoundary H P = edgeBoundary H (P.parts ⟨0, by omega⟩) :=
  SimpleGraph.PlacementCopRobber.partBoundary_two_parts H P h

/-- Partition boundary of `SetPartition.twoParts E(H) X hX` equals `edgeBoundary H X`. -/
theorem partBoundary_twoParts {V β : Type*} (H : Graph V β) (X : Set β) (hX : X ⊆ E(H)) :
    partBoundary H (SetPartition.twoParts E(H) X hX) = edgeBoundary H X :=
  SimpleGraph.PlacementCopRobber.partBoundary_twoParts H X hX

/-- The width $\mathrm{wd}(P) = |\delta_H(P)|$ of an edge partition $P$ of $H$. -/
noncomputable abbrev partWidth {V β : Type*} (H : Graph V β) (P : SetPartition E(H)) : ℕ :=
  SimpleGraph.PlacementCopRobber.partWidth H P

/-- Definition of `partWidth` as the `Set.ncard` of `partBoundary`. -/
theorem partWidth_apply {V β : Type*} (H : Graph V β) (P : SetPartition E(H)) :
    partWidth H P = (partBoundary H P).ncard := SimpleGraph.PlacementCopRobber.partWidth_apply H P

/-- Explicit definition of `partWidth`. -/
theorem partWidth_def {V β : Type*} (H : Graph V β) (P : SetPartition E(H)) :
    partWidth H P = (partBoundary H P).ncard := SimpleGraph.PlacementCopRobber.partWidth_def H P

/-! ### Submodularity of partition width -/

/-- Extending $P$ by $F$ adds only boundary vertices from $\delta_H(F)$:
$\delta(P_{X_i \to F}) \subseteq \delta(P) \cup \delta(F)$. -/
theorem partBoundary_extend_subset_union {V β : Type*} (H : Graph V β) (P : SetPartition E(H))
    (i : Fin P.size) (F : Set β) :
    partBoundary H (P.extend i F) ⊆ partBoundary H P ∪ edgeBoundary H F :=
  SimpleGraph.PlacementCopRobber.partBoundary_extend_subset_union H P i F

/-- Intersection inclusion for complementary partition extensions:
$\delta(P_{X_i \to E(H) \setminus Y_j}) \cap \delta(Q_{Y_j \to E(H) \setminus X_i})
\subseteq \delta(P) \cap \delta(Q)$. -/
theorem partBoundary_extend_inter_subset {V β : Type*} (H : Graph V β)
    (P Q : SetPartition E(H)) (i : Fin P.size) (j : Fin Q.size) :
    partBoundary H (P.extend i (E(H) \ Q.parts j)) ∩
        partBoundary H (Q.extend j (E(H) \ P.parts i)) ⊆
      partBoundary H P ∩ partBoundary H Q :=
  SimpleGraph.PlacementCopRobber.partBoundary_extend_inter_subset H P Q i j

/-- Submodularity of partition functions $w : \mathrm{Part}(A) \to \mathbb{N}$: for all partitions
$P, Q$ of $A$ and parts $X_i \in P$, $Y_j \in Q$ with $X_i \cup Y_j \ne A$,
$w(P_{X_i \to A \setminus Y_j}) + w(Q_{Y_j \to A \setminus X_i}) \le w(P) + w(Q)$. -/
abbrev IsSubmodularPartFn {α : Type*} {A : Set α} (w : SetPartition A → ℕ) : Prop :=
  SimpleGraph.PlacementCopRobber.IsSubmodularPartFn w

/-- Explicit definition of `IsSubmodularPartFn`. -/
theorem isSubmodularPartFn_def {α : Type*} {A : Set α} (w : SetPartition A → ℕ) :
    IsSubmodularPartFn w =
      ∀ (P Q : SetPartition A) (i : Fin P.size) (j : Fin Q.size),
        P.parts i ∪ Q.parts j ≠ A →
        w (P.extend i (A \ Q.parts j)) + w (Q.extend j (A \ P.parts i)) ≤ w P + w Q :=
  SimpleGraph.PlacementCopRobber.isSubmodularPartFn_def w

/-- Logical equivalence for `IsSubmodularPartFn`. -/
theorem isSubmodularPartFn_iff {α : Type*} {A : Set α} {w : SetPartition A → ℕ} :
    IsSubmodularPartFn w ↔
      ∀ (P Q : SetPartition A) (i : Fin P.size) (j : Fin Q.size),
        P.parts i ∪ Q.parts j ≠ A →
        w (P.extend i (A \ Q.parts j)) + w (Q.extend j (A \ P.parts i)) ≤ w P + w Q :=
  SimpleGraph.PlacementCopRobber.isSubmodularPartFn_iff

/-- Unrestricted submodularity inequality for `partWidth H` on a finite-vertex graph:
$\mathrm{wd}(P_{X_i \to E(H) \setminus Y_j}) + \mathrm{wd}(Q_{Y_j \to E(H) \setminus X_i})
\le \mathrm{wd}(P) + \mathrm{wd}(Q)$. -/
theorem partWidth_add_partWidth_extend_le {V β : Type*} [Finite V] (H : Graph V β)
    (P Q : SetPartition E(H)) (i : Fin P.size) (j : Fin Q.size) :
    partWidth H (P.extend i (E(H) \ Q.parts j)) +
        partWidth H (Q.extend j (E(H) \ P.parts i)) ≤
      partWidth H P + partWidth H Q :=
  SimpleGraph.PlacementCopRobber.partWidth_add_partWidth_extend_le H P Q i j

/-- For every graph $H$ on a finite vertex type, `partWidth H` is a submodular partition
function. -/
theorem isSubmodularPartFn_partWidth {V β : Type*} [Finite V] (H : Graph V β) :
    IsSubmodularPartFn (partWidth H) :=
  SimpleGraph.PlacementCopRobber.isSubmodularPartFn_partWidth H

end Papers.arxiv_2402_09139
