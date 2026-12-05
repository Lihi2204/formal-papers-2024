/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Title: Weakly Negative Circles Versus Best Clustering in Signed Graphs.
Authors: Michael G. Gottstein, Leila Parsaei-Majd, Thomas Zaslavsky.
Source: arXiv:2405.03114 (2024-05-05), https://arxiv.org/abs/2405.03114
Copyright © 2024 Michael G. Gottstein, Leila Parsaei-Majd, Thomas Zaslavsky.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
This AI-generated Lean 4 formalization adapted from the source preprint is provided without
warranties (see Section 5 of CC BY 4.0). No endorsement by the authors is implied. -/

public import PaperLib.Combinatorics.SignedGraph.Basic
public import PaperLib.Combinatorics.SignedGraph.Cactus
public import PaperLib.Combinatorics.SignedGraph.Looped

/-!
# Bridge-Cactus Characterization of Edge-Disjoint Weakly Negative Circles

This module formalizes the structural characterization of signed multigraphs in which every two
weakly negative circles are edge-disjoint, the resulting optimality of the positive-component
partition for correlation clustering, the six-step recognition equivalence, and a non-degenerate
concrete witness graph.

## Main declarations

* **Component trees with negative edges**:
  `SignedGraph.treeWithNegEdges`, `SignedGraph.treeWithNegEdges_def`,
  `SignedGraph.vertexSet_treeWithNegEdges`, `SignedGraph.edgeSet_treeWithNegEdges`,
  `SignedGraph.treeWithNegEdges_isLink`, `SignedGraph.treeWithNegEdges_le`,
  `SignedGraph.le_treeWithNegEdges`, `SignedGraph.treeWithNegEdges_loopless`,
  `SignedGraph.HasBridgeCactusDecomposition`, `SignedGraph.hasBridgeCactusDecomposition_def`,
  `SignedGraph.posGraph_component_bridgeSubgraph_le`,
  `SignedGraph.negEdge_same_bridgeComponent_of_pairwise_disjoint`,
  `SignedGraph.treeWithNegEdges_isCactus_of_pairwise_disjoint`.
* **Main characterization theorem**:
  `SignedGraph.pairwise_disjoint_isWeaklyNegCircle_iff_hasBridgeCactusDecomposition`.
* **Optimal clustering and minimum disagreeing set**:
  `SignedGraph.posComponentPartition_optimal_of_pairwise_disjoint`.
* **Six-step recognition equivalence**:
  `SignedGraph.recognitionCondition`, `SignedGraph.recognitionCondition_def`,
  `SignedGraph.recognitionCondition_iff_pairwise_disjoint`,
  `SignedGraph.posComponentPartition_optimal_of_recognitionCondition`.
* **Non-degenerate witness**:
  `SignedGraph.bridgeCactusWitness`, `SignedGraph.bridgeCactusWitness_loopless`,
  `SignedGraph.bridgeCactusWitness_simple`, `SignedGraph.bridgeCactusWitness_isWeaklyNegCircle_iff`,
  `SignedGraph.bridgeCactusWitness_pairwise_disjoint`,
  `SignedGraph.bridgeCactusWitness_hasBridgeCactusDecomposition`,
  `SignedGraph.bridgeCactusWitness_recognitionCondition`,
  `SignedGraph.bridgeCactusWitness_posComponentPartition_optimal`,
  `SignedGraph.bridgeCactusWitness_invariants`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.03114`):

* Bridge-forest components `F(Ψ)` and `F(Σ^+)` (`main.tex`, Theorem proof):
  `SignedGraph.treeWithNegEdges`, `SignedGraph.posGraph_component_bridgeSubgraph_le`,
  `SignedGraph.negEdge_same_bridgeComponent_of_pairwise_disjoint`,
  `SignedGraph.treeWithNegEdges_isCactus_of_pairwise_disjoint`.
* Main Theorem (`main.tex`, Theorem):
  `SignedGraph.HasBridgeCactusDecomposition`,
  `SignedGraph.pairwise_disjoint_isWeaklyNegCircle_iff_hasBridgeCactusDecomposition`.
* Optimal clustering (`main.tex`, minimum disagreeing set remark and Step 6):
  `SignedGraph.posComponentPartition_optimal_of_pairwise_disjoint`.
* Six-step recognition algorithm equivalence (`main.tex`, Steps 1--6, `\label{forest}`,
  `\label{cactus}`):
  `SignedGraph.recognitionCondition`, `SignedGraph.recognitionCondition_iff_pairwise_disjoint`,
  `SignedGraph.posComponentPartition_optimal_of_recognitionCondition`.
* Concrete non-degenerate witness:
  `SignedGraph.bridgeCactusWitness` and its accompanying verification lemmas.
-/

@[expose] public section

open Set
open scoped Graph

universe u v

namespace Papers.«arxiv_2405_03114»

open _root_.SignedGraph

namespace SignedGraph

/-! ### Bridge-Forest Component Trees with Negative Edges -/

section BridgeCactusDecomposition

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β}

/-- Given a connected component `T` of the positive bridge-forest `Sg.posGraph.bridgeSubgraph`,
the multigraph formed by `T.1` together with all negative edges of `Sg` having both endpoints in
`V(T.1)`. -/
def treeWithNegEdges (Sg : SignedGraph α β)
    (T : Sg.posGraph.bridgeSubgraph.ConnectedComponent) : Graph α β :=
  (Sg.graph.induce V(T.1)).restrict (E(T.1) ∪ Sg.negEdgeSet)

/-- Definitional unfolding of `SignedGraph.treeWithNegEdges`. -/
theorem treeWithNegEdges_def (Sg : SignedGraph α β)
    (T : Sg.posGraph.bridgeSubgraph.ConnectedComponent) :
    treeWithNegEdges Sg T = (Sg.graph.induce V(T.1)).restrict (E(T.1) ∪ Sg.negEdgeSet) :=
  rfl

/-- The vertex set of `treeWithNegEdges Sg T` equals `V(T.1)`. -/
@[simp]
theorem vertexSet_treeWithNegEdges (Sg : SignedGraph α β)
    (T : Sg.posGraph.bridgeSubgraph.ConnectedComponent) :
    V(treeWithNegEdges Sg T) = V(T.1) :=
  rfl

/-- The edge set of `treeWithNegEdges Sg T` consists of `E(T.1)` together with all negative edges
of `Sg` having both endpoints in `V(T.1)`. -/
theorem edgeSet_treeWithNegEdges (Sg : SignedGraph α β)
    (T : Sg.posGraph.bridgeSubgraph.ConnectedComponent) :
    E(treeWithNegEdges Sg T) =
      E(T.1) ∪ {e ∈ Sg.negEdgeSet | ∃ x y, Sg.graph.IsLink e x y ∧ x ∈ V(T.1) ∧ y ∈ V(T.1)} := by
  ext e
  simp only [treeWithNegEdges, Graph.edgeSet_restrict, Graph.edgeSet_induce, mem_inter_iff,
    mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x, y, hxy, hx, hy⟩, heT | heneg⟩
    · exact Or.inl heT
    · exact Or.inr ⟨heneg, x, y, hxy, hx, hy⟩
  · rintro (heT | ⟨heneg, x, y, hxy, hx, hy⟩)
    · obtain ⟨x, y, hxyT⟩ := Graph.exists_isLink_of_mem_edgeSet heT
      have hTle : T.1 ≤ Sg.graph :=
        T.2.le.trans (Sg.posGraph.bridgeSubgraph_le.trans Sg.posGraph_le)
      exact ⟨⟨x, y, hxyT.mono hTle, hxyT.left_mem, hxyT.right_mem⟩, Or.inl heT⟩
    · exact ⟨⟨x, y, hxy, hx, hy⟩, Or.inr heneg⟩

/-- Link characterization of `treeWithNegEdges Sg T`. -/
@[simp]
theorem treeWithNegEdges_isLink (Sg : SignedGraph α β)
    (T : Sg.posGraph.bridgeSubgraph.ConnectedComponent) (e : β) (x y : α) :
    (treeWithNegEdges Sg T).IsLink e x y ↔
      (e ∈ E(T.1) ∨ Sg.sign e = .neg) ∧ Sg.graph.IsLink e x y ∧ x ∈ V(T.1) ∧ y ∈ V(T.1) := by
  simp only [treeWithNegEdges, Graph.restrict_isLink, Graph.induce_isLink, mem_union,
    mem_negEdgeSet_iff]
  constructor
  · rintro ⟨heT | ⟨_, heneg⟩, hxy, hx, hy⟩
    · exact ⟨Or.inl heT, hxy, hx, hy⟩
    · exact ⟨Or.inr heneg, hxy, hx, hy⟩
  · rintro ⟨heT | heneg, hxy, hx, hy⟩
    · exact ⟨Or.inl heT, hxy, hx, hy⟩
    · exact ⟨Or.inr ⟨hxy.edge_mem, heneg⟩, hxy, hx, hy⟩

/-- `treeWithNegEdges Sg T` is a subgraph of `Sg.graph`. -/
theorem treeWithNegEdges_le (Sg : SignedGraph α β)
    (T : Sg.posGraph.bridgeSubgraph.ConnectedComponent) :
    treeWithNegEdges Sg T ≤ Sg.graph := by
  have hTV : V(T.1) ⊆ V(Sg.graph) :=
    (T.2.le.trans (Sg.posGraph.bridgeSubgraph_le.trans Sg.posGraph_le)).vertexSet_mono
  exact Graph.restrict_le.trans (Graph.induce_le hTV)

/-- Every bridge-forest component tree `T.1` is a subgraph of `treeWithNegEdges Sg T`. -/
theorem le_treeWithNegEdges (Sg : SignedGraph α β)
    (T : Sg.posGraph.bridgeSubgraph.ConnectedComponent) :
    T.1 ≤ treeWithNegEdges Sg T := by
  refine ⟨le_rfl, fun e x y hxy ↦ ?_⟩
  have hTle : T.1 ≤ Sg.graph :=
    T.2.le.trans (Sg.posGraph.bridgeSubgraph_le.trans Sg.posGraph_le)
  exact (treeWithNegEdges_isLink Sg T e x y).mpr
    ⟨Or.inl hxy.edge_mem, hxy.mono hTle, hxy.left_mem, hxy.right_mem⟩

/-- If `Sg.graph` is loopless, then `treeWithNegEdges Sg T` is loopless. -/
theorem treeWithNegEdges_loopless [Sg.graph.Loopless]
    (T : Sg.posGraph.bridgeSubgraph.ConnectedComponent) :
    (treeWithNegEdges Sg T).Loopless :=
  ‹Sg.graph.Loopless›.anti (treeWithNegEdges_le Sg T)

/-- A signed multigraph has a bridge-cactus decomposition if every component tree `T` of the
positive bridge forest `Sg.posGraph.bridgeSubgraph` together with its induced negative edges
forms a cactus graph, and every negative edge either has both endpoints in some `T` or connects
distinct connected components of `Sg.posGraph`. -/
def HasBridgeCactusDecomposition (Sg : SignedGraph α β) : Prop :=
  (∀ T : Sg.posGraph.bridgeSubgraph.ConnectedComponent, (treeWithNegEdges Sg T).IsCactus) ∧
    ∀ e ∈ Sg.negEdgeSet, ∀ x y, Sg.graph.IsLink e x y →
      (∃ T : Sg.posGraph.bridgeSubgraph.ConnectedComponent, x ∈ V(T.1) ∧ y ∈ V(T.1)) ∨
        ¬ Sg.posGraph.Reachable x y

/-- Definitional unfolding of `SignedGraph.HasBridgeCactusDecomposition`. -/
theorem hasBridgeCactusDecomposition_def (Sg : SignedGraph α β) :
    HasBridgeCactusDecomposition Sg ↔
      (∀ T : Sg.posGraph.bridgeSubgraph.ConnectedComponent, (treeWithNegEdges Sg T).IsCactus) ∧
        ∀ e ∈ Sg.negEdgeSet, ∀ x y, Sg.graph.IsLink e x y →
          (∃ T : Sg.posGraph.bridgeSubgraph.ConnectedComponent, x ∈ V(T.1) ∧ y ∈ V(T.1)) ∨
            ¬ Sg.posGraph.Reachable x y :=
  Iff.rfl

private theorem isClosedSubgraph_reachable {G H : Graph α β} (hHG : H ≤c G)
    {x y : α} (hx : x ∈ V(H)) (hxy : G.Reachable x y) : H.Reachable x y := by
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hxy
  clear hxy
  induction p with
  | nil => exact Graph.Reachable.refl hx
  | @cons a b c e h p ih =>
    have hab : H.IsLink e a b := (hHG.isLink_congr hx).mpr h
    exact (Graph.IsLink.reachable hab).trans (ih hab.right_mem)

private theorem isBridge_posComponent_iff {Ψ : Sg.posGraph.ConnectedComponent} {e : β}
    (he : e ∈ E(Ψ.1)) : Ψ.1.IsBridge e ↔ Sg.posGraph.IsBridge e := by
  have hΨcl : Ψ.1 ≤c Sg.posGraph := Ψ.2.isClosedSubgraph
  obtain ⟨u, v, huvΨ⟩ := Graph.exists_isLink_of_mem_edgeSet he
  have huv : Sg.posGraph.IsLink e u v := huvΨ.mono hΨcl.le
  rw [huvΨ.isBridge_iff_not_reachable_deleteEdges, huv.isBridge_iff_not_reachable_deleteEdges]
  refine not_congr ⟨fun hr ↦ hr.mono (Graph.deleteEdges_mono_left hΨcl.le {e}), fun hr ↦ ?_⟩
  have hdelcl : Ψ.1.deleteEdges {e} ≤c Sg.posGraph.deleteEdges {e} :=
    Graph.IsClosedSubgraph.mk' (Graph.deleteEdges_mono_left hΨcl.le {e}) fun f a hfa ha ↦ by
      rw [Graph.deleteEdges_inc] at hfa
      rw [Graph.edgeSet_deleteEdges]
      exact ⟨hΨcl.closed hfa.1 ha, hfa.2⟩
  exact isClosedSubgraph_reachable hdelcl (by simpa using huvΨ.left_mem) hr

/-- Every bridge-forest component `T` of `Sg.posGraph` meeting a connected component `Ψ` of
`Sg.posGraph` satisfies `V(T.1) ⊆ V(Ψ.1)`, `T.1 ≤ Ψ.1`, and `T.1.IsConnectedComponentOf
Ψ.1.bridgeSubgraph`. -/
theorem posGraph_component_bridgeSubgraph_le
    {T : Sg.posGraph.bridgeSubgraph.ConnectedComponent}
    {Ψ : Sg.posGraph.ConnectedComponent} {x : α}
    (hxT : x ∈ V(T.1)) (hxΨ : x ∈ V(Ψ.1)) :
    V(T.1) ⊆ V(Ψ.1) ∧ T.1 ≤ Ψ.1 ∧ T.1.IsConnectedComponentOf Ψ.1.bridgeSubgraph := by
  have hTΨ : T.1 ≤ Ψ.1 := Graph.bridgeSubgraph_connectedComponent_le_of_mem hxT hxΨ
  have hT_sub : T.1 ≤ Ψ.1.bridgeSubgraph := by
    refine ⟨hTΨ.vertexSet_mono, fun e a b hab ↦ ?_⟩
    have habB : Sg.posGraph.bridgeSubgraph.IsLink e a b := hab.mono T.2.le
    rw [Graph.bridgeSubgraph_isLink] at habB ⊢
    have habΨ : Ψ.1.IsLink e a b := hab.mono hTΨ
    exact ⟨(isBridge_posComponent_iff habΨ.edge_mem).mpr habB.1, habΨ⟩
  have hΨB_le : Ψ.1.bridgeSubgraph ≤ Sg.posGraph.bridgeSubgraph := by
    refine ⟨Ψ.2.le.vertexSet_mono, fun e a b hab ↦ ?_⟩
    rw [Graph.bridgeSubgraph_isLink] at hab ⊢
    exact ⟨(isBridge_posComponent_iff hab.2.edge_mem).mp hab.1, hab.2.mono Ψ.2.le⟩
  exact ⟨hTΨ.vertexSet_mono, hTΨ, T.2.anti_right hT_sub hΨB_le⟩

private theorem eq_of_isPath_of_edges_subset {G : Graph α β} {u v : α}
    {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (hsub : ∀ e ∈ p.edges, e ∈ q.edges) : p = q := by
  induction p with
  | nil => exact (Graph.Walk.isPath_iff_nil.mp hq).eq_nil.symm
  | @cons x y z e hxy p' ih =>
    have hp' := (Graph.Walk.isPath_cons e hxy p').mp hp
    have hxz : x ≠ z := fun heq ↦ hp'.2 (heq ▸ p'.end_mem_support)
    cases q with
    | nil => exact (hxz rfl).elim
    | @cons _ w _ f hxw q' =>
      have hq' := (Graph.Walk.isPath_cons f hxw q').mp hq
      have heq : e ∈ (Graph.Walk.cons f hxw q').edges := hsub e (by simp)
      simp only [Graph.Walk.edges_cons, List.mem_cons] at heq
      have hef : e = f := heq.resolve_right fun hm ↦
        hq'.2 (q'.mem_support_of_isLink_of_mem_edges hxy hm)
      subst f
      obtain rfl := hxy.right_unique hxw
      have he_not_p' : e ∉ p'.edges := fun hm ↦
        hp'.2 (p'.mem_support_of_isLink_of_mem_edges hxy hm)
      have hsub' : ∀ g ∈ p'.edges, g ∈ q'.edges := fun g hg ↦ by
        have hgm : g ∈ (Graph.Walk.cons e hxw q').edges := hsub g (by simp [hg])
        simp only [Graph.Walk.edges_cons, List.mem_cons] at hgm
        exact hgm.resolve_left fun hge ↦ he_not_p' (hge ▸ hg)
      exact congrArg (Graph.Walk.cons e hxy) (ih hp'.1 hq'.1 hsub')

/-- Under pairwise edge-disjointness of weakly negative circles, any negative edge linking two
vertices reachable in `Sg.posGraph` has its endpoints reachable in the positive bridge forest
`Sg.posGraph.bridgeSubgraph`. -/
theorem negEdge_same_bridgeComponent_of_pairwise_disjoint
    (hdisj : ∀ C₁ C₂, Sg.IsWeaklyNegCircle C₁ → Sg.IsWeaklyNegCircle C₂ → C₁ ≠ C₂ →
      Disjoint C₁ C₂)
    {e : β} {v w : α} (he : e ∈ Sg.negEdgeSet) (hlink : Sg.graph.IsLink e v w)
    (hreach : Sg.posGraph.Reachable v w) :
    Sg.posGraph.bridgeSubgraph.Reachable v w := by
  rw [Graph.bridgeSubgraph_reachable_iff_unique_isPath hreach]
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  by_contra hne
  let C₁ : Set β := insert e {f | f ∈ p.edges}
  let C₂ : Set β := insert e {f | f ∈ q.edges}
  have hC₁ : Sg.IsWeaklyNegCircle C₁ :=
    isWeaklyNegCircle_iff_exists_posGraph_isPath.mpr ⟨e, he, v, w, hlink, p, hp, rfl⟩
  have hC₂ : Sg.IsWeaklyNegCircle C₂ :=
    isWeaklyNegCircle_iff_exists_posGraph_isPath.mpr ⟨e, he, v, w, hlink, q, hq, rfl⟩
  have hCne : C₁ ≠ C₂ := by
    intro heq
    have he_not_p : e ∉ {f | f ∈ p.edges} := fun hm ↦
      disjoint_left.mp Sg.posEdgeSet_disjoint_negEdgeSet
        (Sg.edgeSet_posGraph ▸ p.edges_subset_edgeSet hm) he
    have he_not_q : e ∉ {f | f ∈ q.edges} := fun hm ↦
      disjoint_left.mp Sg.posEdgeSet_disjoint_negEdgeSet
        (Sg.edgeSet_posGraph ▸ q.edges_subset_edgeSet hm) he
    have hedges_eq : {f | f ∈ p.edges} = {f | f ∈ q.edges} := by
      have h1 : C₁ \ {e} = {f | f ∈ p.edges} := by
        simp [C₁, Set.insert_sdiff_self_of_notMem he_not_p]
      have h2 : C₂ \ {e} = {f | f ∈ q.edges} := by
        simp [C₂, Set.insert_sdiff_self_of_notMem he_not_q]
      rw [← h1, ← h2, heq]
    have hsub : ∀ f ∈ q.edges, f ∈ p.edges := fun f hf ↦ by
      have hf' : f ∈ {g | g ∈ q.edges} := hf
      rwa [← hedges_eq] at hf'
    exact hne (eq_of_isPath_of_edges_subset hq hp hsub)
  exact disjoint_left.mp (hdisj C₁ C₂ hC₁ hC₂ hCne) (mem_insert e _) (mem_insert e _)

/-- Under looplessness and pairwise edge-disjointness of weakly negative circles, every component
tree `T` of `Sg.posGraph.bridgeSubgraph` augmented with its induced negative edges forms a
cactus graph. -/
theorem treeWithNegEdges_isCactus_of_pairwise_disjoint [Sg.graph.Loopless]
    (hdisj : ∀ C₁ C₂, Sg.IsWeaklyNegCircle C₁ → Sg.IsWeaklyNegCircle C₂ → C₁ ≠ C₂ →
      Disjoint C₁ C₂)
    (T : Sg.posGraph.bridgeSubgraph.ConnectedComponent) :
    (treeWithNegEdges Sg T).IsCactus := by
  have hloop : (treeWithNegEdges Sg T).Loopless := treeWithNegEdges_loopless T
  have hTtree : T.1.IsTree :=
    Graph.ConnectedComponent.isTree_of_isForest Sg.posGraph.isForest_bridgeSubgraph T
  refine Graph.isCactus_of_tree_addEdges_disjoint_paths (le_treeWithNegEdges Sg T) hTtree
    (vertexSet_treeWithNegEdges Sg T) ?_
  intro e₁ e₂ u₁ v₁ u₂ v₂ he₁ he₂ hene hl₁ hl₂ p₁ p₂ hp₁ hp₂
  rw [treeWithNegEdges_isLink] at hl₁ hl₂
  have he₁_neg : e₁ ∈ Sg.negEdgeSet :=
    Sg.mem_negEdgeSet_iff.mpr ⟨hl₁.2.1.edge_mem, hl₁.1.resolve_left he₁.2⟩
  have he₂_neg : e₂ ∈ Sg.negEdgeSet :=
    Sg.mem_negEdgeSet_iff.mpr ⟨hl₂.2.1.edge_mem, hl₂.1.resolve_left he₂.2⟩
  have hTP : T.1 ≤ Sg.posGraph := T.2.le.trans Sg.posGraph.bridgeSubgraph_le
  let q₁ : Sg.posGraph.Walk u₁ v₁ := p₁.mapLe hTP
  let q₂ : Sg.posGraph.Walk u₂ v₂ := p₂.mapLe hTP
  let C₁ : Set β := insert e₁ {f | f ∈ q₁.edges}
  let C₂ : Set β := insert e₂ {f | f ∈ q₂.edges}
  have hC₁ : Sg.IsWeaklyNegCircle C₁ :=
    isWeaklyNegCircle_iff_exists_posGraph_isPath.mpr
      ⟨e₁, he₁_neg, u₁, v₁, hl₁.2.1, q₁, hp₁.mapLe hTP, rfl⟩
  have hC₂ : Sg.IsWeaklyNegCircle C₂ :=
    isWeaklyNegCircle_iff_exists_posGraph_isPath.mpr
      ⟨e₂, he₂_neg, u₂, v₂, hl₂.2.1, q₂, hp₂.mapLe hTP, rfl⟩
  have hCne : C₁ ≠ C₂ := by
    intro heq
    have he₁C₂ : e₁ ∈ C₂ := heq ▸ mem_insert e₁ _
    rcases he₁C₂ with rfl | hq₂
    · exact hene rfl
    · exact disjoint_left.mp Sg.posEdgeSet_disjoint_negEdgeSet
        (Sg.edgeSet_posGraph ▸ q₂.edges_subset_edgeSet hq₂) he₁_neg
  have hdisjC := hdisj C₁ C₂ hC₁ hC₂ hCne
  rw [disjoint_left]
  intro f hf₁ hf₂
  have hfC₁ : f ∈ C₁ := Or.inr (by simpa [q₁] using hf₁)
  have hfC₂ : f ∈ C₂ := Or.inr (by simpa [q₂] using hf₂)
  exact disjoint_left.mp hdisjC hfC₁ hfC₂

end BridgeCactusDecomposition

/-! ### Main Characterization Theorem -/

section MainTheorem

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β}

private theorem isCircle_treeWithNegEdges_of_isWeaklyNegCircle
    (hdecomp : HasBridgeCactusDecomposition Sg) {C : Set β} (hC : Sg.IsWeaklyNegCircle C) :
    ∃ T : Sg.posGraph.bridgeSubgraph.ConnectedComponent, (treeWithNegEdges Sg T).IsCircle C := by
  obtain ⟨e, heneg, u, v, huv, p, hp, rfl⟩ :=
    isWeaklyNegCircle_iff_exists_posGraph_isPath.mp hC
  have hreach : Sg.posGraph.Reachable u v :=
    p.reachable (Sg.vertexSet_posGraph ▸ huv.left_mem)
  rcases hdecomp.2 e heneg u v huv with ⟨T, huT, hvT⟩ | hno
  · refine ⟨T, hC.1.of_subset_edgeSet (treeWithNegEdges_le Sg T) ?_⟩
    intro f hf
    rcases hf with rfl | hfp
    · exact ((treeWithNegEdges_isLink Sg T f u v).mpr
        ⟨Or.inr heneg.2, huv, huT, hvT⟩).edge_mem
    · have hfT : f ∈ E(T.1) :=
        Graph.Walk.edges_subset_bridgeSubgraph_of_isPath p hp huT hvT f hfp
      exact (le_treeWithNegEdges Sg T).edgeSet_mono hfT
  · exact (hno hreach).elim

/-- **Bridge-cactus characterization theorem**: in a loopless signed multigraph `Sg`, every two
distinct weakly negative circles are edge-disjoint if and only if `Sg` admits a bridge-cactus
decomposition (`HasBridgeCactusDecomposition Sg`). -/
theorem pairwise_disjoint_isWeaklyNegCircle_iff_hasBridgeCactusDecomposition
    [Sg.graph.Loopless] :
    (∀ C₁ C₂, Sg.IsWeaklyNegCircle C₁ → Sg.IsWeaklyNegCircle C₂ → C₁ ≠ C₂ →
      Disjoint C₁ C₂) ↔ HasBridgeCactusDecomposition Sg := by
  constructor
  · intro hdisj
    refine ⟨fun T ↦ treeWithNegEdges_isCactus_of_pairwise_disjoint hdisj T,
      fun e he x y hxy ↦ ?_⟩
    by_cases hreach : Sg.posGraph.Reachable x y
    · left
      have hB := negEdge_same_bridgeComponent_of_pairwise_disjoint hdisj he hxy hreach
      let T : Sg.posGraph.bridgeSubgraph.ConnectedComponent :=
        Sg.posGraph.bridgeSubgraph.connectedComponentOf x hB.left_mem
      exact ⟨T, Graph.mem_vertexSet_connectedComponentOf_self hB.left_mem,
        (Graph.mem_vertexSet_connectedComponentOf_iff hB.left_mem).mpr hB⟩
    · exact Or.inr hreach
  · intro hdecomp C₁ C₂ hC₁ hC₂ hCne
    obtain ⟨T₁, hC₁T⟩ := isCircle_treeWithNegEdges_of_isWeaklyNegCircle hdecomp hC₁
    obtain ⟨T₂, hC₂T⟩ := isCircle_treeWithNegEdges_of_isWeaklyNegCircle hdecomp hC₂
    by_cases hTeq : T₁ = T₂
    · subst hTeq
      have hloop : (treeWithNegEdges Sg T₁).Loopless := treeWithNegEdges_loopless T₁
      have hdisjT := (Graph.isCactus_iff_connected_and_pairwise_disjoint_isCircle.mp
        (hdecomp.1 T₁)).2
      exact hdisjT C₁ C₂ hC₁T hC₂T hCne
    · rw [disjoint_left]
      intro f hf₁ hf₂
      obtain ⟨x, y, hxy₁⟩ := Graph.exists_isLink_of_mem_edgeSet (hC₁T.subset_edgeSet hf₁)
      obtain ⟨a, b, hab₂⟩ := Graph.exists_isLink_of_mem_edgeSet (hC₂T.subset_edgeSet hf₂)
      have hx₁ : x ∈ V(T₁.1) := (vertexSet_treeWithNegEdges Sg T₁) ▸ hxy₁.left_mem
      have hxyG : Sg.graph.IsLink f x y := hxy₁.mono (treeWithNegEdges_le Sg T₁)
      have habG : Sg.graph.IsLink f a b := hab₂.mono (treeWithNegEdges_le Sg T₂)
      have hx₂ : x ∈ V(T₂.1) := by
        rcases hxyG.eq_and_eq_or_eq_and_eq habG with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (vertexSet_treeWithNegEdges Sg T₂) ▸ hab₂.left_mem
        · exact (vertexSet_treeWithNegEdges Sg T₂) ▸ hab₂.right_mem
      exact hTeq (Graph.ConnectedComponent.eq_of_mem_of_mem hx₁ hx₂)

end MainTheorem

/-! ### Optimal Clustering and Six-Step Recognition Equivalence -/

section OptimalClusteringAndRecognition

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β}

private theorem posComponentPartition_disagreeSet_ncard_of_pairwise_disjoint
    (hdisj : ∀ C₁ C₂, Sg.IsWeaklyNegCircle C₁ → Sg.IsWeaklyNegCircle C₂ → C₁ ≠ C₂ →
      Disjoint C₁ C₂) :
    (Sg.disagreeSet Sg.posComponentPartition).ncard = Sg.weaklyNegCircleCount := by
  classical
  let D : Set β := Sg.disagreeSet Sg.posComponentPartition
  let W : Set (Set β) := {C : Set β | Sg.IsWeaklyNegCircle C}
  let g : W → D := fun C ↦ ⟨C.2.2.choose, by
    obtain ⟨e', he'neg, u, v, huv, p, -, hCeq⟩ :=
      isWeaklyNegCircle_iff_exists_posGraph_isPath.mp C.2
    have he'_mem : e' ∈ C.1 := hCeq ▸ mem_insert e' _
    have heq : e' = C.2.2.choose :=
      C.2.2.choose_spec.2 e' ⟨he'_mem, he'neg.2⟩
    rw [← heq]
    change e' ∈ Sg.disagreeSet Sg.posComponentPartition
    rw [Sg.posComponentPartition_disagreeSet_eq]
    exact ⟨he'neg, u, v, huv, p.reachable (Sg.vertexSet_posGraph ▸ huv.left_mem)⟩⟩
  have hbij : Function.Bijective g := by
    refine ⟨fun C₁ C₂ hge ↦ ?_, fun e ↦ ?_⟩
    · have hmem₁ : (g C₁).1 ∈ C₁.1 := C₁.2.2.choose_spec.1.1
      have hmem₂ : (g C₁).1 ∈ C₂.1 := (congrArg Subtype.val hge) ▸ C₂.2.2.choose_spec.1.1
      by_contra hne
      have hne' : C₁.1 ≠ C₂.1 := fun h ↦ hne (Subtype.ext h)
      exact disjoint_left.mp (hdisj C₁.1 C₂.1 C₁.2 C₂.2 hne') hmem₁ hmem₂
    · have heD : e.1 ∈ Sg.disagreeSet Sg.posComponentPartition := e.2
      rw [Sg.posComponentPartition_disagreeSet_eq] at heD
      obtain ⟨heneg, x, y, hxy, hreach⟩ := heD
      obtain ⟨p, hp⟩ := hreach.exists_isPath
      let C : Set β := insert e.1 {f | f ∈ p.edges}
      have hC : Sg.IsWeaklyNegCircle C :=
        isWeaklyNegCircle_iff_exists_posGraph_isPath.mpr ⟨e.1, heneg, x, y, hxy, p, hp, rfl⟩
      refine ⟨⟨C, hC⟩, Subtype.ext ?_⟩
      exact (hC.2.choose_spec.2 e.1 ⟨mem_insert e.1 _, heneg.2⟩).symm
  rw [weaklyNegCircleCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective g hbij)).symm

/-- **Optimal clustering for pairwise edge-disjoint weakly negative circles**: when `E(Sg.graph)`
is finite and every two distinct weakly negative circles are edge-disjoint,
`Sg.posComponentPartition` achieves the inclusterability index `Sg.inclusterabilityIndex`, and its
disagreeing edge set consists exclusively of negative edges linking vertices within the same
positive component. -/
theorem posComponentPartition_optimal_of_pairwise_disjoint
    [Finite E(Sg.graph)]
    (hdisj : ∀ C₁ C₂, Sg.IsWeaklyNegCircle C₁ → Sg.IsWeaklyNegCircle C₂ → C₁ ≠ C₂ →
      Disjoint C₁ C₂) :
    (Sg.disagreeSet Sg.posComponentPartition).ncard = Sg.inclusterabilityIndex ∧
      Sg.disagreeSet Sg.posComponentPartition ⊆ Sg.negEdgeSet ∧
      ∀ e ∈ Sg.disagreeSet Sg.posComponentPartition,
        ∃ x y, Sg.graph.IsLink e x y ∧ Sg.posComponentPartition.Rel x y := by
  have hncard := posComponentPartition_disagreeSet_ncard_of_pairwise_disjoint hdisj
  let F : Finset (Set β) := Sg.finite_weaklyNegCircleSet.toFinset
  have hF : ∀ C ∈ F, Sg.IsWeaklyNegCircle C :=
    fun C hC ↦ Sg.finite_weaklyNegCircleSet.mem_toFinset.mp hC
  have hFdisj : (F : Set (Set β)).PairwiseDisjoint id := fun C₁ hC₁ C₂ hC₂ hne ↦
    hdisj C₁ C₂ (hF C₁ hC₁) (hF C₂ hC₂) hne
  have hcard_F : F.card = Sg.weaklyNegCircleCount := by
    rw [← Set.ncard_coe_finset F, Set.Finite.coe_toFinset, weaklyNegCircleCount_def]
  have ht_le_w : Sg.weaklyNegCircleCount ≤ Sg.weaklyNegPackingNum :=
    hcard_F ▸ Sg.card_le_weaklyNegPackingNum hF hFdisj
  have hw_le_Q : Sg.weaklyNegPackingNum ≤ Sg.inclusterabilityIndex :=
    Sg.weaklyNegPackingNum_le_inclusterabilityIndex
  have hQ_le_D : Sg.inclusterabilityIndex ≤ (Sg.disagreeSet Sg.posComponentPartition).ncard :=
    Sg.inclusterabilityIndex_le_ncard_disagreeSet Sg.posComponentPartition
  refine ⟨by omega, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · rw [Sg.posComponentPartition_disagreeSet_eq] at he
    exact he.1
  · rw [Sg.posComponentPartition_disagreeSet_eq] at he
    obtain ⟨-, x, y, hxy, hreach⟩ := he
    exact ⟨x, y, hxy, Sg.posComponentPartition_rel_iff.mpr hreach⟩

/-- The six-step recognition condition: every negative edge whose endpoints are reachable in
`Sg.posGraph` has its endpoints reachable in `Sg.posGraph.bridgeSubgraph`, and every bridge-tree
component `T` together with its induced negative edges forms a cactus graph. -/
def recognitionCondition (Sg : SignedGraph α β) : Prop :=
  (∀ e ∈ Sg.negEdgeSet, ∀ x y, Sg.graph.IsLink e x y →
    Sg.posGraph.Reachable x y → Sg.posGraph.bridgeSubgraph.Reachable x y) ∧
    ∀ T : Sg.posGraph.bridgeSubgraph.ConnectedComponent, (treeWithNegEdges Sg T).IsCactus

/-- Definitional unfolding of `SignedGraph.recognitionCondition`. -/
theorem recognitionCondition_def (Sg : SignedGraph α β) :
    recognitionCondition Sg ↔
      (∀ e ∈ Sg.negEdgeSet, ∀ x y, Sg.graph.IsLink e x y →
        Sg.posGraph.Reachable x y → Sg.posGraph.bridgeSubgraph.Reachable x y) ∧
        ∀ T : Sg.posGraph.bridgeSubgraph.ConnectedComponent, (treeWithNegEdges Sg T).IsCactus :=
  Iff.rfl

private theorem recognitionCondition_iff_hasBridgeCactusDecomposition (Sg : SignedGraph α β) :
    recognitionCondition Sg ↔ HasBridgeCactusDecomposition Sg := by
  rw [recognitionCondition_def, hasBridgeCactusDecomposition_def, and_comm]
  refine and_congr_right fun _ ↦ forall₂_congr fun e he ↦ forall₂_congr fun x y ↦
    forall_congr' fun _ ↦ ?_
  have hreach_iff :
      (∃ T : Sg.posGraph.bridgeSubgraph.ConnectedComponent, x ∈ V(T.1) ∧ y ∈ V(T.1)) ↔
        Sg.posGraph.bridgeSubgraph.Reachable x y := by
    refine ⟨fun ⟨T, hx, hy⟩ ↦ (T.2.connected.reachable hx hy).mono T.2.le, fun hB ↦ ?_⟩
    exact ⟨Sg.posGraph.bridgeSubgraph.connectedComponentOf x hB.left_mem,
      Graph.mem_vertexSet_connectedComponentOf_self hB.left_mem,
      (Graph.mem_vertexSet_connectedComponentOf_iff hB.left_mem).mpr hB⟩
  rw [hreach_iff, or_comm, ← imp_iff_not_or]

/-- **Six-step recognition equivalence**: on a loopless signed multigraph `Sg`, the recognition
condition holds if and only if every two distinct weakly negative circles of `Sg` are
edge-disjoint. -/
theorem recognitionCondition_iff_pairwise_disjoint [Sg.graph.Loopless] :
    recognitionCondition Sg ↔
      ∀ C₁ C₂, Sg.IsWeaklyNegCircle C₁ → Sg.IsWeaklyNegCircle C₂ → C₁ ≠ C₂ → Disjoint C₁ C₂ :=
  (recognitionCondition_iff_hasBridgeCactusDecomposition Sg).trans
    pairwise_disjoint_isWeaklyNegCircle_iff_hasBridgeCactusDecomposition.symm

/-- When `Sg.graph` is loopless with finite edge set and satisfies `recognitionCondition Sg`,
`Sg.posComponentPartition` is an optimal clustering attaining `Sg.inclusterabilityIndex`. -/
theorem posComponentPartition_optimal_of_recognitionCondition [Sg.graph.Loopless]
    [Finite E(Sg.graph)] (hrec : recognitionCondition Sg) :
    (Sg.disagreeSet Sg.posComponentPartition).ncard = Sg.inclusterabilityIndex :=
  (posComponentPartition_optimal_of_pairwise_disjoint
    (recognitionCondition_iff_pairwise_disjoint.mp hrec)).1

end OptimalClusteringAndRecognition

/-! ### Non-Degenerate Intended-Domain Witness -/

section ConcreteWitness

private def witnessPosEdges : Finset (Sym2 (Fin 8)) :=
  {s(0, 1), s(1, 2), s(0, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6)}

private def witnessNegEdges : Finset (Sym2 (Fin 8)) :=
  {s(2, 4), s(4, 6), s(0, 7), s(5, 7)}

/-- Concrete signed simple graph on `Fin 8` combining a positive `K₃` block on `{0, 1, 2}`, a
positive bridge tree on `{2, 3, 4, 5, 6}` with negative chords `s(2, 4)` and `s(4, 6)` forming a
two-triangle cactus at vertex `4`, and cross-component negative edges `s(0, 7)` and `s(5, 7)` to
the isolated vertex `7` in the positive subgraph. -/
def bridgeCactusWitness : SignedGraph (Fin 8) (Sym2 (Fin 8)) where
  graph := Graph.ofSimpleGraph
    { Adj := fun u v ↦
        s(u, v) ∈ ({s(0, 1), s(1, 2), s(0, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6)} :
          Finset (Sym2 (Fin 8))) ∨
        s(u, v) ∈ ({s(2, 4), s(4, 6), s(0, 7), s(5, 7)} : Finset (Sym2 (Fin 8)))
      symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
      loopless := ⟨fun u h ↦ by
        have hirr : ∀ x : Fin 8,
            ¬ (s(x, x) ∈ ({s(0, 1), s(1, 2), s(0, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6)} :
              Finset (Sym2 (Fin 8))) ∨
              s(x, x) ∈ ({s(2, 4), s(4, 6), s(0, 7), s(5, 7)} :
                Finset (Sym2 (Fin 8)))) := by decide
        exact hirr u h⟩ }
  sign e :=
    if e ∈ ({s(2, 4), s(4, 6), s(0, 7), s(5, 7)} : Finset (Sym2 (Fin 8))) then .neg else .pos

/-- `SignedGraph.bridgeCactusWitness.graph` is loopless. -/
theorem bridgeCactusWitness_loopless : bridgeCactusWitness.graph.Loopless :=
  ⟨fun e x hx ↦ by
    rw [← Graph.isLink_self_iff] at hx
    simp only [bridgeCactusWitness, Graph.ofSimpleGraph_isLink] at hx
    rcases hx with ⟨rfl, hmem⟩
    rw [SimpleGraph.mem_edgeSet] at hmem
    have hirr : ∀ u : Fin 8,
        ¬ (s(u, u) ∈ witnessPosEdges ∨ s(u, u) ∈ witnessNegEdges) := by decide
    exact hirr x hmem⟩

/-- `SignedGraph.bridgeCactusWitness.graph` is simple. -/
theorem bridgeCactusWitness_simple : bridgeCactusWitness.graph.Simple where
  toLoopless := bridgeCactusWitness_loopless
  eq_of_isLink e f x y he hf := by
    simp only [bridgeCactusWitness, Graph.ofSimpleGraph_isLink] at he hf
    exact he.1.trans hf.1.symm

private theorem witness_posGraph_isLink_iff (e : Sym2 (Fin 8)) (x y : Fin 8) :
    bridgeCactusWitness.posGraph.IsLink e x y ↔ e = s(x, y) ∧ s(x, y) ∈ witnessPosEdges := by
  simp only [posGraph_isLink, bridgeCactusWitness, Graph.ofSimpleGraph_isLink]
  constructor
  · rintro ⟨hsign, rfl, hmem⟩
    rw [SimpleGraph.mem_edgeSet] at hmem
    rcases hmem with hpos | hneg
    · exact ⟨rfl, hpos⟩
    · have hneg' : s(x, y) ∈ ({s(2, 4), s(4, 6), s(0, 7), s(5, 7)} : Finset (Sym2 (Fin 8))) :=
        hneg
      simp [hneg'] at hsign
  · rintro ⟨rfl, hpos⟩
    have hnot : s(x, y) ∉ witnessNegEdges := by
      have hdisj : Disjoint witnessPosEdges witnessNegEdges := by decide
      exact Finset.disjoint_left.mp hdisj hpos
    refine ⟨ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, rfl, ?_⟩
    rw [SimpleGraph.mem_edgeSet]
    exact Or.inl hpos

private theorem witness_negEdgeSet_iff (e : Sym2 (Fin 8)) :
    e ∈ bridgeCactusWitness.negEdgeSet ↔ e ∈ witnessNegEdges := by
  simp only [_root_.SignedGraph.mem_negEdgeSet_iff, bridgeCactusWitness,
    Graph.edgeSet_ofSimpleGraph]
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨_, hsign⟩
      by_contra hnot
      have hnot' :
          s(x, y) ∉ ({s(2, 4), s(4, 6), s(0, 7), s(5, 7)} : Finset (Sym2 (Fin 8))) := hnot
      simp [hnot'] at hsign
    · intro hneg
      exact ⟨Or.inr hneg, ite_eq_left_iff.mpr fun h ↦ (h hneg).elim⟩

private theorem walk_mem_boundary_of_step {G : Graph (Fin 8) (Sym2 (Fin 8))}
    (S : Finset (Fin 8)) (v₀ : Fin 8)
    (hstep : ∀ ⦃e x y⦄, G.IsLink e x y → x ∈ S → y ∈ S ∨ y = v₀)
    {a b : Fin 8} (q : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : v₀ ∈ q.support := by
  induction q with
  | nil => exact (hb ha).elim
  | @cons a c b e h q' ih =>
    simp only [Graph.Walk.support_cons, List.mem_cons]
    rcases hstep h ha with hcS | rfl
    · exact Or.inr (ih hcS hb)
    · exact Or.inr q'.start_mem_support

private theorem witness_posWalk_not_seven {a b : Fin 8}
    (q : bridgeCactusWitness.posGraph.Walk a b) (ha : a = 7) : b = 7 := by
  induction q with
  | nil => exact ha
  | @cons x y z e h q' ih =>
    rw [witness_posGraph_isLink_iff] at h
    have h7 : ∀ u v : Fin 8, s(u, v) ∈ witnessPosEdges → u ≠ 7 := by decide
    exact (h7 x y h.2 ha).elim

private theorem witness_posIsPath_2_4 {p : bridgeCactusWitness.posGraph.Walk 2 4}
    (hp : p.IsPath) : {f | f ∈ p.edges} = {s(2, 3), s(3, 4)} := by
  have hS01 : ∀ ⦃e x y⦄, bridgeCactusWitness.posGraph.IsLink e x y →
      x ∈ ({0, 1} : Finset (Fin 8)) → y ∈ ({0, 1} : Finset (Fin 8)) ∨ y = 2 := by
    intro e x y h hx
    rw [witness_posGraph_isLink_iff] at h
    have hdec : ∀ u v : Fin 8, s(u, v) ∈ witnessPosEdges →
        u ∈ ({0, 1} : Finset (Fin 8)) → v ∈ ({0, 1} : Finset (Fin 8)) ∨ v = 2 := by decide
    exact hdec x y h.2 hx
  cases p with
  | @cons _ y _ e₁ h₁ p₁ =>
    have hp₁ := (Graph.Walk.isPath_cons e₁ h₁ p₁).mp hp
    rw [witness_posGraph_isLink_iff] at h₁
    have h2nbr : ∀ v : Fin 8, s(2, v) ∈ witnessPosEdges → v = 0 ∨ v = 1 ∨ v = 3 := by decide
    have hy : y = 3 := by
      rcases h2nbr y h₁.2 with rfl | rfl | rfl
      · exact (hp₁.2 (walk_mem_boundary_of_step {0, 1} 2 hS01 p₁ (by simp) (by decide))).elim
      · exact (hp₁.2 (walk_mem_boundary_of_step {0, 1} 2 hS01 p₁ (by simp) (by decide))).elim
      · rfl
    subst y
    cases p₁ with
    | @cons _ z _ e₂ h₂ p₂ =>
      have hp₂ := (Graph.Walk.isPath_cons e₂ h₂ p₂).mp hp₁.1
      rw [witness_posGraph_isLink_iff] at h₂
      have h3nbr : ∀ v : Fin 8, s(3, v) ∈ witnessPosEdges → v = 2 ∨ v = 4 := by decide
      have hz : z = 4 := by
        rcases h3nbr z h₂.2 with rfl | rfl
        · exact (hp₁.2 (by simp)).elim
        · rfl
      subst z
      have hp₂nil : p₂.Nil := Graph.Walk.isPath_iff_nil.mp hp₂.1
      rw [hp₂nil.eq_nil]
      ext f
      simp [h₁.1, h₂.1]

private theorem witness_posIsPath_4_6 {p : bridgeCactusWitness.posGraph.Walk 4 6}
    (hp : p.IsPath) : {f | f ∈ p.edges} = {s(4, 5), s(5, 6)} := by
  have hS0123 : ∀ ⦃e x y⦄, bridgeCactusWitness.posGraph.IsLink e x y →
      x ∈ ({0, 1, 2, 3} : Finset (Fin 8)) →
        y ∈ ({0, 1, 2, 3} : Finset (Fin 8)) ∨ y = 4 := by
    intro e x y h hx
    rw [witness_posGraph_isLink_iff] at h
    have hdec : ∀ u v : Fin 8, s(u, v) ∈ witnessPosEdges →
        u ∈ ({0, 1, 2, 3} : Finset (Fin 8)) →
          v ∈ ({0, 1, 2, 3} : Finset (Fin 8)) ∨ v = 4 := by decide
    exact hdec x y h.2 hx
  cases p with
  | @cons _ y _ e₁ h₁ p₁ =>
    have hp₁ := (Graph.Walk.isPath_cons e₁ h₁ p₁).mp hp
    rw [witness_posGraph_isLink_iff] at h₁
    have h4nbr : ∀ v : Fin 8, s(4, v) ∈ witnessPosEdges → v = 3 ∨ v = 5 := by decide
    have hy : y = 5 := by
      rcases h4nbr y h₁.2 with rfl | rfl
      · exact (hp₁.2 (walk_mem_boundary_of_step {0, 1, 2, 3} 4 hS0123 p₁
          (by simp) (by decide))).elim
      · rfl
    subst y
    cases p₁ with
    | @cons _ z _ e₂ h₂ p₂ =>
      have hp₂ := (Graph.Walk.isPath_cons e₂ h₂ p₂).mp hp₁.1
      rw [witness_posGraph_isLink_iff] at h₂
      have h5nbr : ∀ v : Fin 8, s(5, v) ∈ witnessPosEdges → v = 4 ∨ v = 6 := by decide
      have hz : z = 6 := by
        rcases h5nbr z h₂.2 with rfl | rfl
        · exact (hp₁.2 (by simp)).elim
        · rfl
      subst z
      have hp₂nil : p₂.Nil := Graph.Walk.isPath_iff_nil.mp hp₂.1
      rw [hp₂nil.eq_nil]
      ext f
      simp [h₁.1, h₂.1]

/-- The weakly negative circles of `SignedGraph.bridgeCactusWitness` are precisely the two
edge-disjoint triangles `{s(2, 3), s(3, 4), s(2, 4)}` and `{s(4, 5), s(5, 6), s(4, 6)}`. -/
theorem bridgeCactusWitness_isWeaklyNegCircle_iff (C : Set (Sym2 (Fin 8))) :
    bridgeCactusWitness.IsWeaklyNegCircle C ↔
      C = {s(2, 3), s(3, 4), s(2, 4)} ∨ C = {s(4, 5), s(5, 6), s(4, 6)} := by
  constructor
  · intro hC
    obtain ⟨e, he, u, v, huv, p, hp, rfl⟩ :=
      _root_.SignedGraph.isWeaklyNegCircle_iff_exists_posGraph_isPath.mp hC
    rw [witness_negEdgeSet_iff] at he
    have huv_eq : e = s(u, v) := by
      simp only [bridgeCactusWitness, Graph.ofSimpleGraph_isLink] at huv
      exact huv.1
    simp only [witnessNegEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · have hpair : (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) := by
        simpa [Sym2.eq_iff] using huv_eq.symm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        rw [witness_posIsPath_2_4 hp]
        ext f; simp [or_comm, or_left_comm]
      · left
        have hp' : p.reverse.IsPath := (Graph.Walk.isPath_reverse p).mpr hp
        have hrev : {f | f ∈ p.edges} = {f | f ∈ p.reverse.edges} := by
          ext f; simp [Graph.Walk.edges_reverse]
        rw [hrev, witness_posIsPath_2_4 hp']
        ext f; simp [or_comm, or_left_comm]
    · have hpair : (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4) := by
        simpa [Sym2.eq_iff] using huv_eq.symm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right
        rw [witness_posIsPath_4_6 hp]
        ext f; simp [or_comm, or_left_comm]
      · right
        have hp' : p.reverse.IsPath := (Graph.Walk.isPath_reverse p).mpr hp
        have hrev : {f | f ∈ p.edges} = {f | f ∈ p.reverse.edges} := by
          ext f; simp [Graph.Walk.edges_reverse]
        rw [hrev, witness_posIsPath_4_6 hp']
        ext f; simp [or_comm, or_left_comm]
    · have hpair : (u = 0 ∧ v = 7) ∨ (u = 7 ∧ v = 0) := by
        simpa [Sym2.eq_iff] using huv_eq.symm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (witness_posWalk_not_seven p.reverse rfl) (by decide)
      · exact absurd (witness_posWalk_not_seven p rfl) (by decide)
    · have hpair : (u = 5 ∧ v = 7) ∨ (u = 7 ∧ v = 5) := by
        simpa [Sym2.eq_iff] using huv_eq.symm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (witness_posWalk_not_seven p.reverse rfl) (by decide)
      · exact absurd (witness_posWalk_not_seven p rfl) (by decide)
  · rintro (rfl | rfl)
    · have h23 : bridgeCactusWitness.posGraph.IsLink s(2, 3) 2 3 :=
        (witness_posGraph_isLink_iff s(2, 3) 2 3).mpr ⟨rfl, by decide⟩
      have h34 : bridgeCactusWitness.posGraph.IsLink s(3, 4) 3 4 :=
        (witness_posGraph_isLink_iff s(3, 4) 3 4).mpr ⟨rfl, by decide⟩
      let p : bridgeCactusWitness.posGraph.Walk 2 4 :=
        Graph.Walk.cons s(2, 3) h23 h34.toWalk
      have hp : p.IsPath := by
        rw [Graph.Walk.isPath_cons]
        exact ⟨h34.isPath_toWalk_iff.mpr (by decide), by simp⟩
      have h24 : bridgeCactusWitness.graph.IsLink s(2, 4) 2 4 := by
        simp only [bridgeCactusWitness, Graph.ofSimpleGraph_isLink, true_and,
          SimpleGraph.mem_edgeSet]
        exact Or.inr (by decide)
      refine _root_.SignedGraph.isWeaklyNegCircle_iff_exists_posGraph_isPath.mpr
        ⟨s(2, 4), (witness_negEdgeSet_iff s(2, 4)).mpr (by decide), 2, 4, h24, p, hp, ?_⟩
      ext f; simp [p, or_comm, or_left_comm]
    · have h45 : bridgeCactusWitness.posGraph.IsLink s(4, 5) 4 5 :=
        (witness_posGraph_isLink_iff s(4, 5) 4 5).mpr ⟨rfl, by decide⟩
      have h56 : bridgeCactusWitness.posGraph.IsLink s(5, 6) 5 6 :=
        (witness_posGraph_isLink_iff s(5, 6) 5 6).mpr ⟨rfl, by decide⟩
      let p : bridgeCactusWitness.posGraph.Walk 4 6 :=
        Graph.Walk.cons s(4, 5) h45 h56.toWalk
      have hp : p.IsPath := by
        rw [Graph.Walk.isPath_cons]
        exact ⟨h56.isPath_toWalk_iff.mpr (by decide), by simp⟩
      have h46 : bridgeCactusWitness.graph.IsLink s(4, 6) 4 6 := by
        simp only [bridgeCactusWitness, Graph.ofSimpleGraph_isLink, true_and,
          SimpleGraph.mem_edgeSet]
        exact Or.inr (by decide)
      refine _root_.SignedGraph.isWeaklyNegCircle_iff_exists_posGraph_isPath.mpr
        ⟨s(4, 6), (witness_negEdgeSet_iff s(4, 6)).mpr (by decide), 4, 6, h46, p, hp, ?_⟩
      ext f; simp [p, or_comm, or_left_comm]

/-- Every two distinct weakly negative circles of `SignedGraph.bridgeCactusWitness` are
edge-disjoint. -/
theorem bridgeCactusWitness_pairwise_disjoint :
    ∀ C₁ C₂, bridgeCactusWitness.IsWeaklyNegCircle C₁ →
      bridgeCactusWitness.IsWeaklyNegCircle C₂ → C₁ ≠ C₂ → Disjoint C₁ C₂ := by
  intro C₁ C₂ hC₁ hC₂ hne
  rw [bridgeCactusWitness_isWeaklyNegCircle_iff] at hC₁ hC₂
  have hdisj : Disjoint
      ({s((2 : Fin 8), 3), s(3, 4), s(2, 4)} : Set (Sym2 (Fin 8)))
      {s(4, 5), s(5, 6), s(4, 6)} := by
    rw [disjoint_left]
    intro e he₁ he₂
    simp only [mem_insert_iff, mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with he₂ | he₂ | he₂ <;> revert he₂ <;> decide
  rcases hC₁ with rfl | rfl <;> rcases hC₂ with rfl | rfl
  · exact (hne rfl).elim
  · exact hdisj
  · exact hdisj.symm
  · exact (hne rfl).elim

/-- `SignedGraph.bridgeCactusWitness` admits a bridge-cactus decomposition. -/
theorem bridgeCactusWitness_hasBridgeCactusDecomposition :
    HasBridgeCactusDecomposition bridgeCactusWitness := by
  have hloop : bridgeCactusWitness.graph.Loopless := bridgeCactusWitness_loopless
  exact pairwise_disjoint_isWeaklyNegCircle_iff_hasBridgeCactusDecomposition.mp
    bridgeCactusWitness_pairwise_disjoint

/-- `SignedGraph.bridgeCactusWitness` satisfies the six-step recognition condition. -/
theorem bridgeCactusWitness_recognitionCondition :
    recognitionCondition bridgeCactusWitness := by
  have hloop : bridgeCactusWitness.graph.Loopless := bridgeCactusWitness_loopless
  exact recognitionCondition_iff_pairwise_disjoint.mpr
    bridgeCactusWitness_pairwise_disjoint

/-- The positive-component partition of `SignedGraph.bridgeCactusWitness` attains the minimum
disagreeing edge count, and all its disagreeing edges are negative edges linking vertices in the
same positive component. -/
theorem bridgeCactusWitness_posComponentPartition_optimal :
    (bridgeCactusWitness.disagreeSet bridgeCactusWitness.posComponentPartition).ncard =
        bridgeCactusWitness.inclusterabilityIndex ∧
      bridgeCactusWitness.disagreeSet bridgeCactusWitness.posComponentPartition ⊆
        bridgeCactusWitness.negEdgeSet ∧
      ∀ e ∈ bridgeCactusWitness.disagreeSet bridgeCactusWitness.posComponentPartition,
        ∃ x y, bridgeCactusWitness.graph.IsLink e x y ∧
          bridgeCactusWitness.posComponentPartition.Rel x y :=
  posComponentPartition_optimal_of_pairwise_disjoint
    bridgeCactusWitness_pairwise_disjoint

/-- On `SignedGraph.bridgeCactusWitness`, the packing number, inclusterability index, and weakly
negative circle count all equal `2`. -/
theorem bridgeCactusWitness_invariants :
    bridgeCactusWitness.weaklyNegPackingNum = 2 ∧
      bridgeCactusWitness.inclusterabilityIndex = 2 ∧
      bridgeCactusWitness.weaklyNegCircleCount = 2 := by
  let C₁ : Set (Sym2 (Fin 8)) := {s(2, 3), s(3, 4), s(2, 4)}
  let C₂ : Set (Sym2 (Fin 8)) := {s(4, 5), s(5, 6), s(4, 6)}
  have hC₁ : bridgeCactusWitness.IsWeaklyNegCircle C₁ :=
    (bridgeCactusWitness_isWeaklyNegCircle_iff C₁).mpr (Or.inl rfl)
  have hC₂ : bridgeCactusWitness.IsWeaklyNegCircle C₂ :=
    (bridgeCactusWitness_isWeaklyNegCircle_iff C₂).mpr (Or.inr rfl)
  have hne : C₁ ≠ C₂ := fun heq ↦ by
    have hmem : s((2 : Fin 8), 3) ∈ C₂ := heq ▸ (by simp [C₁])
    simp only [C₂, mem_insert_iff, mem_singleton_iff] at hmem
    revert hmem; decide
  have ht : bridgeCactusWitness.weaklyNegCircleCount = 2 := by
    rw [_root_.SignedGraph.weaklyNegCircleCount_def]
    have hset : {C | bridgeCactusWitness.IsWeaklyNegCircle C} = {C₁, C₂} := by
      ext C; exact bridgeCactusWitness_isWeaklyNegCircle_iff C
    rw [hset, Set.ncard_pair hne]
  have hw_ge : 2 ≤ bridgeCactusWitness.weaklyNegPackingNum := by
    classical
    let F : Finset (Set (Sym2 (Fin 8))) := {C₁, C₂}
    have hF : ∀ C ∈ F, bridgeCactusWitness.IsWeaklyNegCircle C := by
      intro C hCF
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hCF
      rcases hCF with rfl | rfl <;> assumption
    have hdisj : (F : Set (Set (Sym2 (Fin 8)))).PairwiseDisjoint id := by
      intro A hA B hB hAB
      exact bridgeCactusWitness_pairwise_disjoint A B (hF A (by simpa using hA))
        (hF B (by simpa using hB)) hAB
    have hcard := bridgeCactusWitness.card_le_weaklyNegPackingNum hF hdisj
    have hFcard : F.card = 2 := Finset.card_pair hne
    omega
  have hwQ := bridgeCactusWitness.weaklyNegPackingNum_le_inclusterabilityIndex
  have hQt := bridgeCactusWitness.inclusterabilityIndex_le_weaklyNegCircleCount
  omega

end ConcreteWitness

end SignedGraph

end Papers.«arxiv_2405_03114»
