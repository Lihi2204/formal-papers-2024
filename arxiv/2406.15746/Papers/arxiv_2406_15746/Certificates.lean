module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Farr, Kerri Morgan, "Graph
   polynomials: some questions on the edge", arXiv:2406.15746, https://arxiv.org/abs/2406.15746v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CliqueGluing
public import PaperLib.Combinatorics.SimpleGraph.MultigraphChromatic
public import PaperLib.Combinatorics.SimpleGraph.TutteWhitney
public import Mathlib.RingTheory.FreeCommRing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

/-!
# Edge-Colouring Reduction Relations and Formal Equivalence/Factorization Certificates

Sections 5.1 (`\label{sec:redn-relns-edge-col}`, lines 1380–1415) and 8 (`\label{sec:certs}`,
lines 1889–2013) of Graham Farr and Kerri Morgan, *Graph polynomials: some questions on the edge*
(`arXiv:2406.15746v1`), proved under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2406_15746.edgeChromaticPoly_eq_lineGraph_chromaticPoly`,
  `Papers.arxiv_2406_15746.lineGraph_eq_bot_iff_isMatchingPlusIsolated`,
  `Papers.arxiv_2406_15746.isEmpty_lineGraph_iso_pawSourceTree_deleteEdge`.
* `Papers.arxiv_2406_15746.GraphExpr`, `Papers.arxiv_2406_15746.PolyCertificate`,
  `Papers.arxiv_2406_15746.TutteCertificate`, `Papers.arxiv_2406_15746.ChromaticCertificate`.
* `Papers.arxiv_2406_15746.tutteEquivSchema`, `Papers.arxiv_2406_15746.tutteBlockSchema`,
  `Papers.arxiv_2406_15746.chromaticSchemaTwo`, `Papers.arxiv_2406_15746.chromaticSchemaOne`,
  `Papers.arxiv_2406_15746.witnessG_tutteCert_witnessH`,
  `Papers.arxiv_2406_15746.blockWitnessG_tutteCert_blockWitnessH`,
  `Papers.arxiv_2406_15746.witnessG_chromaticCert_schemaTwo_witnessH`,
  `Papers.arxiv_2406_15746.witnessG_chromaticCert_schemaOne_witnessH`.
## Source correspondence
`gph-polys-qns-on-edge-v3.1.tex` (Section 5.1, lines 1380–1415;
Section 8, lines 1889–2013).
## Formalization Notes
None.
-/

public section
open Set Function SimpleGraph
namespace Papers.arxiv_2406_15746
universe u v

/-! ### 1. Edge-Colouring Polynomial Reduction Relation & Line-Graph Non-Closure -/

/-- Identity $P'(G; q) = P(L(G); q)$ for `G.edgeChromaticPoly`. -/
theorem edgeChromaticPoly_eq_lineGraph_chromaticPoly {α : Type u} {β : Type v} (G : Graph α β)
    [Finite G.edgeSet] :
    G.edgeChromaticPoly = G.lineGraph.chromaticPolynomial := G.edgeChromaticPoly_def
/-- Base case of deletion–identification on `G.lineGraph` when `G.lineGraph = ⊥`. -/
theorem lineGraph_chromaticPoly_of_eq_bot {α : Type u} {β : Type v} (G : Graph α β)
    [Finite G.edgeSet] (hbot : G.lineGraph = ⊥) :
    G.lineGraph.chromaticPolynomial = Polynomial.X ^ G.edgeSet.ncard := by
  rw [hbot, _root_.SimpleGraph.chromaticPolynomial_bot_natCard, Nat.card_coe_set_eq]
/-- Recursive deletion–identification step on `G.lineGraph` for adjacent edges `u, v`. -/
theorem lineGraph_chromaticPoly_delete_sub_identify {α : Type u} {β : Type v} (G : Graph α β)
    [Finite G.edgeSet] {u v : G.edgeSet} (hadj : G.lineGraph.Adj u v) :
    G.lineGraph.chromaticPolynomial = (G.lineGraph.deleteEdges {s(u, v)}).chromaticPolynomial -
      (G.lineGraph.contractEdge s(u, v)).chromaticPolynomial :=
  _root_.SimpleGraph.Adj.chromaticPolynomial_eq_deleteEdges_sub_contractEdge hadj
/-- Edge-colouring polynomial reduction relation written directly on `G.edgeChromaticPoly`. -/
theorem edgeChromaticPoly_delete_sub_identify {α : Type u} {β : Type v} (G : Graph α β)
    [Finite G.edgeSet] {u v : G.edgeSet} (hadj : G.lineGraph.Adj u v) :
    G.edgeChromaticPoly = (G.lineGraph.deleteEdges {s(u, v)}).chromaticPolynomial -
      (G.lineGraph.contractEdge s(u, v)).chromaticPolynomial := by
  rw [edgeChromaticPoly_eq_lineGraph_chromaticPoly,
    lineGraph_chromaticPoly_delete_sub_identify G hadj]

/-- A multigraph `G` is a *matching plus isolated vertices* if `G` is loopless and no two distinct
edges of `G` share an incident vertex. -/
def IsMatchingPlusIsolated {α : Type u} {β : Type v} (G : Graph α β) : Prop :=
  G.Loopless ∧ ∀ ⦃e f : β⦄, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
    ∀ x : α, ¬ (G.Inc e x ∧ G.Inc f x)
/-- Unfolding characterization of `IsMatchingPlusIsolated`. -/
theorem isMatchingPlusIsolated_def {α : Type u} {β : Type v} (G : Graph α β) :
    IsMatchingPlusIsolated G ↔ G.Loopless ∧ ∀ ⦃e f : β⦄, e ∈ G.edgeSet → f ∈ G.edgeSet →
      e ≠ f → ∀ x : α, ¬ (G.Inc e x ∧ G.Inc f x) := by rfl
/-- Simp characterization of `IsMatchingPlusIsolated`. -/
@[simp, grind =] theorem isMatchingPlusIsolated_iff {α : Type u} {β : Type v} {G : Graph α β} :
    IsMatchingPlusIsolated G ↔ G.Loopless ∧ ∀ ⦃e f : β⦄, e ∈ G.edgeSet → f ∈ G.edgeSet →
      e ≠ f → ∀ x : α, ¬ (G.Inc e x ∧ G.Inc f x) := by rfl

/-- Base-case characterization: a loopless multigraph `G` has `G.lineGraph = ⊥` iff `G` is a
matching plus isolated vertices. -/
theorem lineGraph_eq_bot_iff_isMatchingPlusIsolated {α : Type u} {β : Type v} (G : Graph α β)
    [hloop : G.Loopless] : G.lineGraph = ⊥ ↔ IsMatchingPlusIsolated G := by
  rw [isMatchingPlusIsolated_def]
  refine ⟨fun hbot ↦ ⟨hloop, fun e f he hf hef x ⟨hxe, hxf⟩ ↦ ?_⟩, ?_⟩
  · have hadj : G.lineGraph.Adj ⟨e, he⟩ ⟨f, hf⟩ :=
      Graph.lineGraph_adj.mpr ⟨fun h ↦ hef (Subtype.mk.inj h), x, hxe, hxf⟩
    rw [hbot] at hadj; exact hadj
  · rintro ⟨_, hdisj⟩; ext ⟨e, he⟩ ⟨f, hf⟩
    simp only [Graph.lineGraph_adj, _root_.SimpleGraph.bot_adj, iff_false, not_and, not_exists]
    exact fun hef x hxe hxf ↦ hdisj he hf (Subtype.coe_ne_coe.mpr hef) x ⟨hxe, hxf⟩
/-- Equivalence on finite-edge loopless multigraphs with `∀ x ∈ G.vertexSet, |I(x)| ≤ 1`. -/
theorem isMatchingPlusIsolated_iff_forall_ncard_incidenceSet_le_one {α : Type u} {β : Type v}
    (G : Graph α β) [Finite G.edgeSet] [G.Loopless] :
    IsMatchingPlusIsolated G ↔ ∀ x ∈ G.vertexSet, (G.incidenceSet x).ncard ≤ 1 := by
  rw [← lineGraph_eq_bot_iff_isMatchingPlusIsolated G, G.lineGraph_eq_bot_iff]

/-- Every edgeless simple graph `(⊥ : SimpleGraph W)` is isomorphic to `M.lineGraph` for a
matching-plus-isolated-vertices multigraph `M` on `W × Bool`. -/
theorem exists_matchingPlusIsolated_lineGraph_iso_bot (W : Type u) :
    ∃ M : Graph (W × Bool) W,
      IsMatchingPlusIsolated M ∧ Nonempty (M.lineGraph ≃g (⊥ : _root_.SimpleGraph W)) := by
  let M : Graph (W × Bool) W :=
    { vertexSet := Set.univ, edgeSet := Set.univ
      IsLink := fun e x y ↦ (x = (e, false) ∧ y = (e, true)) ∨ (x = (e, true) ∧ y = (e, false))
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦
        h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ he hf ↦ by
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf with ⟨rfl, rfl⟩ | ⟨h1, h2⟩ <;> simp_all
      edge_mem_iff_exists_isLink := fun e ↦
        ⟨fun _ ↦ ⟨(e, false), (e, true), Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩ }
  have hloop : M.Loopless := ⟨fun _ _ hxx ↦ by
    rcases hxx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1.symm.trans h2⟩
  have hM : IsMatchingPlusIsolated M := ⟨hloop, fun _ _ _ _ hef _ ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩ ↦ by
    rcases h₁ with ⟨hx₁, _⟩ | ⟨hx₁, _⟩ <;> rcases h₂ with ⟨hx₂, _⟩ | ⟨hx₂, _⟩ <;>
      exact hef (congrArg Prod.fst (hx₁.symm.trans hx₂))⟩
  have hbot : M.lineGraph = ⊥ := (lineGraph_eq_bot_iff_isMatchingPlusIsolated M).mpr hM
  exact ⟨M, hM, ⟨{ toEquiv := Equiv.Set.univ W, map_rel_iff' := fun {a b} ↦ by rw [hbot]; rfl }⟩⟩

/-- The claw simple graph $K_{1,3}$ on `Fin 4` with centre `0` adjacent to `1, 2, 3`. -/
def clawGraph : _root_.SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0); symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩
/-- Adjacency characterization of `clawGraph`. -/
@[simp, grind =] theorem clawGraph_adj (u v : Fin 4) :
    clawGraph.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := by rfl
/-- Beineke obstruction: `clawGraph` ($K_{1,3}$) is not isomorphic to `H.lineGraph` for any `H`. -/
theorem isEmpty_lineGraph_iso_clawGraph {α : Type u} {β : Type v} (H : Graph α β) :
    IsEmpty (H.lineGraph ≃g clawGraph) := ⟨fun φ ↦ by
  obtain ⟨a, b, hab⟩ := H.exists_isLink_of_mem_edgeSet (φ.symm 0).2
  have hadj : ∀ i : Fin 4, i ≠ 0 → H.lineGraph.Adj (φ.symm 0) (φ.symm i) := fun i hi ↦
    φ.symm.map_rel_iff.mpr (Or.inl ⟨rfl, hi⟩)
  obtain ⟨_, x₁, h01, h1⟩ := Graph.lineGraph_adj.mp (hadj 1 (by decide))
  obtain ⟨_, x₂, h02, h2⟩ := Graph.lineGraph_adj.mp (hadj 2 (by decide))
  obtain ⟨_, x₃, h03, h3⟩ := Graph.lineGraph_adj.mp (hadj 3 (by decide))
  have hnot : ∀ i j : Fin 4, i ≠ j → i ≠ 0 → j ≠ 0 →
      ¬ ∃ x, H.Inc (φ.symm i) x ∧ H.Inc (φ.symm j) x := fun i j hij hi0 hj0 ⟨x, hi, hj⟩ ↦ by
    rcases (clawGraph_adj i j).mp (φ.symm.map_rel_iff.mp
      (Graph.lineGraph_adj.mpr ⟨φ.symm.injective.ne hij, x, hi, hj⟩)) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      [exact hi0 rfl; exact hj0 rfl]
  rcases h01.eq_or_eq_of_isLink hab with h1a | h1b <;>
    rcases h02.eq_or_eq_of_isLink hab with h2a | h2b <;>
    rcases h03.eq_or_eq_of_isLink hab with h3a | h3b
  · exact hnot 1 2 (by decide) (by decide) (by decide) ⟨a, h1a ▸ h1, h2a ▸ h2⟩
  · exact hnot 1 2 (by decide) (by decide) (by decide) ⟨a, h1a ▸ h1, h2a ▸ h2⟩
  · exact hnot 1 3 (by decide) (by decide) (by decide) ⟨a, h1a ▸ h1, h3a ▸ h3⟩
  · exact hnot 2 3 (by decide) (by decide) (by decide) ⟨b, h2b ▸ h2, h3b ▸ h3⟩
  · exact hnot 2 3 (by decide) (by decide) (by decide) ⟨a, h2a ▸ h2, h3a ▸ h3⟩
  · exact hnot 1 3 (by decide) (by decide) (by decide) ⟨b, h1b ▸ h1, h3b ▸ h3⟩
  · exact hnot 1 2 (by decide) (by decide) (by decide) ⟨b, h1b ▸ h1, h2b ▸ h2⟩
  · exact hnot 1 2 (by decide) (by decide) (by decide) ⟨b, h1b ▸ h1, h2b ▸ h2⟩⟩

private def pawTreeEndA : Fin 4 → Fin 5 | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1
private def pawTreeEndB : Fin 4 → Fin 5 | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4
/-- Concrete $5$-vertex, $4$-edge tree (`0-1, 0-2, 0-3, 1-4`) whose line graph is the paw graph. -/
def pawSourceTree : Graph (Fin 5) (Fin 4) where
  vertexSet := Set.univ; edgeSet := Set.univ
  IsLink e x y := (x = pawTreeEndA e ∧ y = pawTreeEndB e) ∨ (x = pawTreeEndB e ∧ y = pawTreeEndA e)
  isLink_symm _ _ := ⟨fun _ _ h ↦
    h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink e u v x y h1 h2 := by
    fin_cases e <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all [pawTreeEndA, pawTreeEndB]
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨pawTreeEndA e, pawTreeEndB e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
/-- Every `e : Fin 4` belongs to `pawSourceTree.edgeSet`. -/
@[simp] theorem pawSourceTree_edgeSet : pawSourceTree.edgeSet = Set.univ := by rfl
/-- Membership witness `e ∈ pawSourceTree.edgeSet` for `e : Fin 4`. -/
theorem mem_pawSourceTree_edgeSet (e : Fin 4) : e ∈ pawSourceTree.edgeSet := trivial
private theorem pawSourceTree_inc_iff (e : Fin 4) (x : Fin 5) :
    pawSourceTree.Inc e x ↔ x = pawTreeEndA e ∨ x = pawTreeEndB e :=
  ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1),
   fun h ↦ h.elim (fun h1 ↦ ⟨pawTreeEndB e, Or.inl ⟨h1, rfl⟩⟩)
     (fun h2 ↦ ⟨pawTreeEndA e, Or.inr ⟨h2, rfl⟩⟩)⟩
/-- Edges `1` and `2` of `pawSourceTree` are adjacent in `pawSourceTree.lineGraph`. -/
theorem pawSourceTree_lineGraph_adj :
    pawSourceTree.lineGraph.Adj ⟨1, mem_pawSourceTree_edgeSet 1⟩ ⟨2, mem_pawSourceTree_edgeSet 2⟩ :=
  Graph.lineGraph_adj.mpr ⟨by decide, 0, ⟨2, Or.inl ⟨rfl, rfl⟩⟩, ⟨3, Or.inl ⟨rfl, rfl⟩⟩⟩
/-- Deleting `{s(1, 2)}` from `pawSourceTree.lineGraph` yields a graph isomorphic to `clawGraph`. -/
def pawSourceTreeDeleteEdgeIsoClaw :
    pawSourceTree.lineGraph.deleteEdges
      {s(⟨1, mem_pawSourceTree_edgeSet 1⟩, ⟨2, mem_pawSourceTree_edgeSet 2⟩)} ≃g clawGraph where
  toEquiv := { toFun := Subtype.val, invFun := fun e ↦ ⟨e, mem_pawSourceTree_edgeSet e⟩
               left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' {a b} := by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; change clawGraph.Adj a b ↔ _
    simp only [clawGraph_adj, deleteEdges_adj, Graph.lineGraph_adj, pawSourceTree_inc_iff,
      mem_singleton_iff, Sym2.eq_iff, ne_eq, Subtype.mk.injEq]
    clear ha hb; revert a b; decide
/-- Line-graph non-closure witness: deleting edge `s(1, 2)` from `pawSourceTree.lineGraph` yields
a graph not isomorphic to `H.lineGraph` for any multigraph `H`. -/
theorem isEmpty_lineGraph_iso_pawSourceTree_deleteEdge {α : Type u} {β : Type v} (H : Graph α β) :
    IsEmpty (H.lineGraph ≃g pawSourceTree.lineGraph.deleteEdges
      {s(⟨1, mem_pawSourceTree_edgeSet 1⟩, ⟨2, mem_pawSourceTree_edgeSet 2⟩)}) :=
  ⟨fun φ ↦ (isEmpty_lineGraph_iso_clawGraph H).false (φ.trans pawSourceTreeDeleteEdgeIsoClaw)⟩

/-! ### 2. Formal Graph Expressions, Ring Homomorphisms & Certificates -/

/-- Bundled finite multigraph carrier closed under deletion, contraction, disjoint union, and
vertex $1$-sum. -/
structure FinMultigraph : Type (max (u + 1) (v + 1)) where
  /-- Ambient vertex type. -/ Vert : Type u
  /-- Ambient edge type. -/ Edge : Type v
  /-- Underlying multigraph. -/ graph : Graph Vert Edge
  /-- Finite actual vertex set. -/ [finite_verts : Finite graph.vertexSet]
  /-- Finite actual edge set. -/ [finite_edges : Finite graph.edgeSet]
scoped[Papers.arxiv_2406_15746] attribute [instance]
  FinMultigraph.finite_verts FinMultigraph.finite_edges
/-- Embed a finite simple graph `H : SimpleGraph W` into `FinMultigraph.{u, u}`. -/
abbrev FinMultigraph.ofSimpleGraph {W : Type u} [Finite W]
    (H : _root_.SimpleGraph W) : FinMultigraph.{u, u} where
  Vert := W; Edge := Sym2 W; graph := Graph.ofSimpleGraph H; finite_verts := Set.toFinite _
  finite_edges := by
    have _ : Finite (Sym2 W) := Finite.of_surjective (Quot.mk _) Quot.exists_rep
    exact Set.toFinite _
/-- Delete a single edge `e` in `FinMultigraph.{u, v}`. -/
abbrev FinMultigraph.deleteEdge (G : FinMultigraph.{u, v}) (e : G.Edge) : FinMultigraph.{u, v} where
  Vert := G.Vert; Edge := G.Edge; graph := G.graph.deleteEdges {e}
  finite_verts := G.graph.vertexSet_deleteEdges {e} ▸ G.finite_verts
  finite_edges := Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp G.finite_edges).subset (by simp))
/-- Contract a single edge `e` in `FinMultigraph.{u, v}`. -/
abbrev FinMultigraph.contractEdge (G : FinMultigraph.{u, v}) (e : G.Edge) :
    FinMultigraph.{u, v} where
  Vert := Quotient (G.graph.contractSetoid {e}); Edge := G.Edge; graph := G.graph.contractEdges {e}
  finite_verts := Set.finite_coe_iff.mpr <| by
    rw [Graph.vertexSet_contractEdges]; exact (Set.finite_coe_iff.mp G.finite_verts).image _
  finite_edges := Set.finite_coe_iff.mpr <| by
    rw [Graph.edgeSet_contractEdges]
    exact (Set.finite_coe_iff.mp G.finite_edges).subset Set.sdiff_subset
/-- Vertex $1$-sum of two `FinMultigraph.{u, v}` values at `v₁` and `v₂`. -/
abbrev FinMultigraph.oneSum (G₁ G₂ : FinMultigraph.{u, v}) (v₁ : G₁.Vert) (v₂ : G₂.Vert) :
    FinMultigraph.{u, v} where
  Vert := Quotient (Graph.oneSumSetoid v₁ v₂); Edge := G₁.Edge ⊕ G₂.Edge
  graph := G₁.graph.oneSum G₂.graph v₁ v₂
  finite_verts := Set.finite_coe_iff.mpr <| by
    rw [Graph.vertexSet_oneSum]; exact ((Set.finite_coe_iff.mp G₁.finite_verts).image _).union
      ((Set.finite_coe_iff.mp G₂.finite_verts).image _)
  finite_edges := Set.finite_coe_iff.mpr <| by
    rw [Graph.edgeSet_oneSum]; exact ((Set.finite_coe_iff.mp G₁.finite_edges).image _).union
      ((Set.finite_coe_iff.mp G₂.finite_edges).image _)
/-- Disjoint union of two `FinMultigraph.{u, v}` values. -/
abbrev FinMultigraph.disjointUnion (G₁ G₂ : FinMultigraph.{u, v}) : FinMultigraph.{u, v} where
  Vert := G₁.Vert ⊕ G₂.Vert; Edge := G₁.Edge ⊕ G₂.Edge; graph := G₁.graph.disjointUnion G₂.graph
  finite_verts := Set.finite_coe_iff.mpr <| by
    rw [Graph.vertexSet_disjointUnion]
    exact ((Set.finite_coe_iff.mp G₁.finite_verts).image _).union
      ((Set.finite_coe_iff.mp G₂.finite_verts).image _)
  finite_edges := Set.finite_coe_iff.mpr <| by
    rw [Graph.edgeSet_disjointUnion]
    exact ((Set.finite_coe_iff.mp G₁.finite_edges).image _).union
      ((Set.finite_coe_iff.mp G₂.finite_edges).image _)

/-- Bundled finite simple-graph carrier closed under deletion, addition, and identification. -/
structure FinSimpleGraph : Type (u + 1) where
  /-- Vertex type. -/ Vert : Type u
  /-- Underlying simple graph. -/ graph : _root_.SimpleGraph Vert
  /-- Finite vertex type. -/ [finite_verts : Finite Vert]
scoped[Papers.arxiv_2406_15746] attribute [instance] FinSimpleGraph.finite_verts
/-- Delete `{s(u, v)}` in `FinSimpleGraph.{u}`. -/
abbrev FinSimpleGraph.deleteEdge (G : FinSimpleGraph.{u}) (u v : G.Vert) : FinSimpleGraph.{u} :=
  ⟨G.Vert, G.graph.deleteEdges {s(u, v)}⟩
/-- Add `{s(u, v)}` in `FinSimpleGraph.{u}`. -/
abbrev FinSimpleGraph.addEdge (G : FinSimpleGraph.{u}) (u v : G.Vert) : FinSimpleGraph.{u} :=
  ⟨G.Vert, G.graph ⊔ _root_.SimpleGraph.fromEdgeSet {s(u, v)}⟩
/-- Identify vertices `u` and `v` in `FinSimpleGraph.{u}`. -/
abbrev FinSimpleGraph.identify (G : FinSimpleGraph.{u}) (u v : G.Vert) : FinSimpleGraph.{u} :=
  have _ : Finite (Quotient (_root_.SimpleGraph.edgeSetoid s(u, v))) :=
    Finite.of_surjective _ Quotient.exists_rep
  ⟨Quotient (_root_.SimpleGraph.edgeSetoid s(u, v)), G.graph.contractEdge s(u, v)⟩

/-- Formal polynomial-ring expressions over a graph carrier `Γ`. -/
inductive GraphExpr (Γ : Type*) : Type _ where
  | var : Γ → GraphExpr Γ | zero : GraphExpr Γ | one : GraphExpr Γ
  | add : GraphExpr Γ → GraphExpr Γ → GraphExpr Γ | neg : GraphExpr Γ → GraphExpr Γ
  | sub : GraphExpr Γ → GraphExpr Γ → GraphExpr Γ | mul : GraphExpr Γ → GraphExpr Γ → GraphExpr Γ
/-- Interpretation of a syntactic `GraphExpr Γ` in `FreeCommRing Γ`. -/
noncomputable def GraphExpr.toFreeCommRing {Γ : Type*} : GraphExpr Γ → FreeCommRing Γ
  | .var G => FreeCommRing.of G | .zero => 0 | .one => 1
  | .add A B => A.toFreeCommRing + B.toFreeCommRing | .neg A => -A.toFreeCommRing
  | .sub A B => A.toFreeCommRing - B.toFreeCommRing
  | .mul A B => A.toFreeCommRing * B.toFreeCommRing
@[simp] private theorem toFCR_var {Γ : Type*} (G : Γ) :
    (GraphExpr.var G).toFreeCommRing = FreeCommRing.of G := rfl
@[simp] private theorem toFCR_zero {Γ : Type*} :
    (GraphExpr.zero : GraphExpr Γ).toFreeCommRing = 0 := rfl
@[simp] private theorem toFCR_one {Γ : Type*} :
    (GraphExpr.one : GraphExpr Γ).toFreeCommRing = 1 := rfl
@[simp] private theorem toFCR_add {Γ : Type*} (A B : GraphExpr Γ) :
    (GraphExpr.add A B).toFreeCommRing = A.toFreeCommRing + B.toFreeCommRing := rfl
@[simp] private theorem toFCR_neg {Γ : Type*} (A : GraphExpr Γ) :
    (GraphExpr.neg A).toFreeCommRing = -A.toFreeCommRing := rfl
@[simp] private theorem toFCR_sub {Γ : Type*} (A B : GraphExpr Γ) :
    (GraphExpr.sub A B).toFreeCommRing = A.toFreeCommRing - B.toFreeCommRing := rfl
@[simp] private theorem toFCR_mul {Γ : Type*} (A B : GraphExpr Γ) :
    (GraphExpr.mul A B).toFreeCommRing = A.toFreeCommRing * B.toFreeCommRing := rfl

/-- Congruence and ring-identity closure of an atomic graph-polynomial rewrite relation `R`. -/
inductive CertStep {Γ : Type*} (R : GraphExpr Γ → GraphExpr Γ → Prop) :
    GraphExpr Γ → GraphExpr Γ → Prop where
  | base {A B} (h : R A B) : CertStep R A B
  | ring_eq {A B} (h : A.toFreeCommRing = B.toFreeCommRing) : CertStep R A B
  | add_left {A A'} (B) (h : CertStep R A A') : CertStep R (.add A B) (.add A' B)
  | add_right (A) {B B'} (h : CertStep R B B') : CertStep R (.add A B) (.add A B')
  | sub_left {A A'} (B) (h : CertStep R A A') : CertStep R (.sub A B) (.sub A' B)
  | sub_right (A) {B B'} (h : CertStep R B B') : CertStep R (.sub A B) (.sub A B')
  | neg_congr {A A'} (h : CertStep R A A') : CertStep R (.neg A) (.neg A')
  | mul_left {A A'} (B) (h : CertStep R A A') : CertStep R (.mul A B) (.mul A' B)
  | mul_right (A) {B B'} (h : CertStep R B B') : CertStep R (.mul A B) (.mul A B')
/-- Soundness of `CertStep R` with respect to any ring homomorphism `φ` preserving `R`. -/
theorem CertStep.sound {Γ P : Type*} [CommRing P] {R : GraphExpr Γ → GraphExpr Γ → Prop}
    (φ : FreeCommRing Γ →+* P) (hR : ∀ {A B}, R A B → φ A.toFreeCommRing = φ B.toFreeCommRing)
    {A B : GraphExpr Γ} (h : CertStep R A B) : φ A.toFreeCommRing = φ B.toFreeCommRing := by
  induction h with
  | base hr => exact hR hr
  | ring_eq heq => rw [heq]
  | add_left _ _ ih | add_right _ _ ih | sub_left _ _ ih | sub_right _ _ ih
  | neg_congr _ ih | mul_left _ _ ih | mul_right _ _ ih => simp [ih]

/-- Multi-step formal certificate from `E₀` to `Eₖ` over atomic rules `R`. -/
structure PolyCertificate {Γ : Type*} (R : GraphExpr Γ → GraphExpr Γ → Prop)
    (E₀ Eₖ : GraphExpr Γ) where
  /-- Intermediate/final expression sequence following `E₀`. -/ steps : List (GraphExpr Γ)
  /-- Every consecutive pair in `E₀ :: steps` is a valid `CertStep R`. -/
  valid : List.IsChain (CertStep R) (E₀ :: steps)
  /-- Final expression equals `Eₖ`. -/ last_eq : (E₀ :: steps).getLast (List.cons_ne_nil _ _) = Eₖ
/-- Number of rewrite steps in a `PolyCertificate`. -/
def PolyCertificate.length {Γ : Type*} {R : GraphExpr Γ → GraphExpr Γ → Prop}
    {E₀ Eₖ : GraphExpr Γ} (C : PolyCertificate R E₀ Eₖ) : ℕ := C.steps.length
/-- Multi-step soundness of `PolyCertificate R` for any `R`-preserving ring homomorphism `φ`. -/
theorem PolyCertificate.sound_hom {Γ P : Type*} [CommRing P] {R : GraphExpr Γ → GraphExpr Γ → Prop}
    (φ : FreeCommRing Γ →+* P) (hR : ∀ {A B}, R A B → φ A.toFreeCommRing = φ B.toFreeCommRing)
    {E₀ Eₖ : GraphExpr Γ} (C : PolyCertificate R E₀ Eₖ) :
    φ E₀.toFreeCommRing = φ Eₖ.toFreeCommRing := by
  obtain ⟨steps, valid, rfl⟩ := C
  induction steps generalizing E₀ with
  | nil => rfl
  | cons _ _ ih =>
    rcases List.isChain_cons_cons.mp valid with ⟨h01, hrest⟩
    exact (h01.sound φ hR).trans (ih hrest)

/-- Universal ring homomorphism sending `G : FinMultigraph` to `G.graph.tuttePoly`. -/
noncomputable def evalTutteRingHom :
    FreeCommRing FinMultigraph.{u, v} →+* MvPolynomial (Fin 2) ℤ :=
  FreeCommRing.lift fun G ↦ G.graph.tuttePoly
@[simp] private theorem evalTutteRingHom_of (G : FinMultigraph.{u, v}) :
    evalTutteRingHom (FreeCommRing.of G) = G.graph.tuttePoly := FreeCommRing.lift_of _ G
/-- Evaluation of a syntactic `GraphExpr FinMultigraph` to its graphic Tutte polynomial. -/
noncomputable def evalTutte (E : GraphExpr FinMultigraph.{u, v}) : MvPolynomial (Fin 2) ℤ :=
  evalTutteRingHom E.toFreeCommRing
/-- Unfolding characterization of `evalTutte`. -/
theorem evalTutte_def (E : GraphExpr FinMultigraph.{u, v}) :
    evalTutte E = evalTutteRingHom E.toFreeCommRing := by rfl
/-- Evaluation of `evalTutte` on `.var G`. -/
@[simp] theorem evalTutte_var (G : FinMultigraph.{u, v}) :
    evalTutte (.var G) = G.graph.tuttePoly := by simp [evalTutte_def]
/-- Evaluation of `evalTutte` on `.mul A B`. -/
@[simp] theorem evalTutte_mul (A B : GraphExpr FinMultigraph.{u, v}) :
    evalTutte (.mul A B) = evalTutte A * evalTutte B := by simp [evalTutte_def]

/-- Universal ring homomorphism sending `G : FinSimpleGraph` to `G.graph.chromaticPolynomial`. -/
noncomputable def evalChromaticRingHom : FreeCommRing FinSimpleGraph.{u} →+* Polynomial ℤ :=
  FreeCommRing.lift fun G ↦ G.graph.chromaticPolynomial
@[simp] private theorem evalChromaticRingHom_of (G : FinSimpleGraph.{u}) :
    evalChromaticRingHom (FreeCommRing.of G) = G.graph.chromaticPolynomial :=
  FreeCommRing.lift_of _ G
/-- Evaluation of a syntactic `GraphExpr FinSimpleGraph` to its chromatic polynomial. -/
noncomputable def evalChromatic (E : GraphExpr FinSimpleGraph.{u}) : Polynomial ℤ :=
  evalChromaticRingHom E.toFreeCommRing
/-- Unfolding characterization of `evalChromatic`. -/
theorem evalChromatic_def (E : GraphExpr FinSimpleGraph.{u}) :
    evalChromatic E = evalChromaticRingHom E.toFreeCommRing := by rfl
/-- Evaluation of `evalChromatic` on `.var G`. -/
@[simp] theorem evalChromatic_var (G : FinSimpleGraph.{u}) :
    evalChromatic (.var G) = G.graph.chromaticPolynomial := by simp [evalChromatic_def]
/-- Evaluation of `evalChromatic` on `.mul A B`. -/
@[simp] theorem evalChromatic_mul (A B : GraphExpr FinSimpleGraph.{u}) :
    evalChromatic (.mul A B) = evalChromatic A * evalChromatic B := by simp [evalChromatic_def]

/-- Atomic Tutte reduction rules: ordinary deletion–contraction, rearranged addition–contraction,
isomorphism replacement, vertex $1$-sum splitting/joining, and disjoint-union splitting/joining. -/
inductive TutteBaseStep :
    GraphExpr FinMultigraph.{u, v} → GraphExpr FinMultigraph.{u, v} → Prop where
  | del_contract (G : FinMultigraph.{u, v}) (e : G.Edge) (he : e ∈ G.graph.edgeSet)
      (hl : ∀ x, ¬ G.graph.IsLoopAt e x) (hb : ¬ G.graph.IsBridge e) :
      TutteBaseStep (.var G) (.add (.var (G.deleteEdge e)) (.var (G.contractEdge e)))
  | add_contract (M H' : FinMultigraph.{u, v}) (f : H'.Edge) (hf : f ∈ H'.graph.edgeSet)
      (hl : ∀ x, ¬ H'.graph.IsLoopAt f x) (hb : ¬ H'.graph.IsBridge f)
      (φ : M.graph.Iso (H'.deleteEdge f).graph) :
      TutteBaseStep (.var M) (.sub (.var H') (.var (H'.contractEdge f)))
  | iso {G H : FinMultigraph.{u, v}} (φ : G.graph.Iso H.graph) : TutteBaseStep (.var G) (.var H)
  | oneSum_split (G₁ G₂ : FinMultigraph.{u, v}) (v₁ : G₁.Vert) (v₂ : G₂.Vert) :
      TutteBaseStep (.var (G₁.oneSum G₂ v₁ v₂)) (.mul (.var G₁) (.var G₂))
  | oneSum_join (G₁ G₂ : FinMultigraph.{u, v}) (v₁ : G₁.Vert) (v₂ : G₂.Vert) :
      TutteBaseStep (.mul (.var G₁) (.var G₂)) (.var (G₁.oneSum G₂ v₁ v₂))
  | disjointUnion_split (G₁ G₂ : FinMultigraph.{u, v}) :
      TutteBaseStep (.var (G₁.disjointUnion G₂)) (.mul (.var G₁) (.var G₂))
  | disjointUnion_join (G₁ G₂ : FinMultigraph.{u, v}) :
      TutteBaseStep (.mul (.var G₁) (.var G₂)) (.var (G₁.disjointUnion G₂))
/-- Single-step Tutte certificate relation. -/
abbrev TutteCertStep := CertStep TutteBaseStep.{u, v}
/-- Multi-step Tutte certificate type. -/
abbrev TutteCertificate := PolyCertificate TutteBaseStep.{u, v}
private theorem tutteBaseStep_sound {A B : GraphExpr FinMultigraph.{u, v}}
    (h : TutteBaseStep A B) :
    evalTutteRingHom A.toFreeCommRing = evalTutteRingHom B.toFreeCommRing := by
  cases h with
  | del_contract G e he hl hb =>
    simpa using G.graph.tuttePoly_of_not_isLoopAt_of_not_isBridge he hl hb
  | add_contract M H' f hf hl hb φ =>
    simp only [toFCR_var, toFCR_sub, map_sub, evalTutteRingHom_of, FinMultigraph.contractEdge]
    have hdc := H'.graph.tuttePoly_of_not_isLoopAt_of_not_isBridge hf hl hb
    rw [φ.tuttePoly_eq]; change (H'.graph.deleteEdges {f}).tuttePoly = _; linear_combination -hdc
  | iso φ => simpa using φ.tuttePoly_eq
  | oneSum_split _ _ _ _ | oneSum_join _ _ _ _
  | disjointUnion_split _ _ | disjointUnion_join _ _ => simp
/-- Soundness of multi-step `TutteCertificate`s: `evalTutte E₀ = evalTutte Eₖ`. -/
theorem TutteCertificate.sound {E₀ Eₖ : GraphExpr FinMultigraph.{u, v}}
    (C : TutteCertificate E₀ Eₖ) : evalTutte E₀ = evalTutte Eₖ :=
  C.sound_hom evalTutteRingHom tutteBaseStep_sound
/-- Soundness of Tutte equivalence certificates (`var G ⟶* var H` implies Tutte equivalence). -/
theorem TutteCertificate.sound_equiv {G H : FinMultigraph.{u, v}}
    (C : TutteCertificate (.var G) (.var H)) : G.graph.tuttePoly = H.graph.tuttePoly := by
  simpa using C.sound
/-- Soundness of Tutte factorization certificates (`var G ⟶* mul E₁ E₂`). -/
theorem TutteCertificate.sound_factor {G : FinMultigraph.{u, v}}
    {E₁ E₂ : GraphExpr FinMultigraph.{u, v}} (C : TutteCertificate (.var G) (.mul E₁ E₂)) :
    G.graph.tuttePoly = evalTutte E₁ * evalTutte E₂ := by simpa using C.sound

/-- Atomic chromatic reduction rules: deletion–identification, Zykov addition–identification,
their reverse forms, and isomorphism replacement. -/
inductive ChromaticBaseStep :
    GraphExpr FinSimpleGraph.{u} → GraphExpr FinSimpleGraph.{u} → Prop where
  | del_identify (G : FinSimpleGraph.{u}) {u v : G.Vert} (hadj : G.graph.Adj u v) :
      ChromaticBaseStep (.var G) (.sub (.var (G.deleteEdge u v)) (.var (G.identify u v)))
  | rev_del_identify (H : FinSimpleGraph.{u}) {x y : H.Vert} (hadj : H.graph.Adj x y) :
      ChromaticBaseStep (.sub (.var (H.deleteEdge x y)) (.var (H.identify x y))) (.var H)
  | add_identify (G : FinSimpleGraph.{u}) {u v : G.Vert} (hne : u ≠ v) (hnadj : ¬ G.graph.Adj u v) :
      ChromaticBaseStep (.var G) (.add (.var (G.addEdge u v)) (.var (G.identify u v)))
  | rev_add_identify (H : FinSimpleGraph.{u}) {x y : H.Vert} (hne : x ≠ y)
      (hnadj : ¬ H.graph.Adj x y) :
      ChromaticBaseStep (.add (.var (H.addEdge x y)) (.var (H.identify x y))) (.var H)
  | iso {G H : FinSimpleGraph.{u}} (φ : G.graph ≃g H.graph) : ChromaticBaseStep (.var G) (.var H)
/-- Single-step chromatic certificate relation. -/
abbrev ChromaticCertStep := CertStep ChromaticBaseStep.{u}
/-- Multi-step chromatic certificate type. -/
abbrev ChromaticCertificate := PolyCertificate ChromaticBaseStep.{u}
private theorem chromaticBaseStep_sound {A B : GraphExpr FinSimpleGraph.{u}}
    (h : ChromaticBaseStep A B) :
    evalChromaticRingHom A.toFreeCommRing = evalChromaticRingHom B.toFreeCommRing := by
  cases h with
  | del_identify _ hadj =>
    simpa using hadj.chromaticPolynomial_eq_deleteEdges_sub_contractEdge
  | rev_del_identify _ hadj =>
    simpa using hadj.chromaticPolynomial_eq_deleteEdges_sub_contractEdge.symm
  | add_identify _ hne hnadj =>
    simpa using _root_.SimpleGraph.chromaticPolynomial_eq_sup_edge_add_contractEdge hne hnadj
  | rev_add_identify _ hne hnadj =>
    simpa using
      (_root_.SimpleGraph.chromaticPolynomial_eq_sup_edge_add_contractEdge hne hnadj).symm
  | iso φ => simpa using _root_.SimpleGraph.Iso.chromaticPolynomial_eq φ
/-- Soundness of multi-step `ChromaticCertificate`s: `evalChromatic E₀ = evalChromatic Eₖ`. -/
theorem ChromaticCertificate.sound {E₀ Eₖ : GraphExpr FinSimpleGraph.{u}}
    (C : ChromaticCertificate E₀ Eₖ) : evalChromatic E₀ = evalChromatic Eₖ :=
  C.sound_hom evalChromaticRingHom chromaticBaseStep_sound
/-- Soundness of chromatic equivalence certificates (`var G ⟶* var H`). -/
theorem ChromaticCertificate.sound_equiv {G H : FinSimpleGraph.{u}}
    (C : ChromaticCertificate (.var G) (.var H)) :
    G.graph.chromaticPolynomial = H.graph.chromaticPolynomial := by simpa using C.sound
/-- Soundness of chromatic factorization certificates (`var G ⟶* mul E₁ E₂`). -/
theorem ChromaticCertificate.sound_factor {G : FinSimpleGraph.{u}}
    {E₁ E₂ : GraphExpr FinSimpleGraph.{u}} (C : ChromaticCertificate (.var G) (.mul E₁ E₂)) :
    G.graph.chromaticPolynomial = evalChromatic E₁ * evalChromatic E₂ := by simpa using C.sound

/-! ### 3. The Four Explicit Equivalence Schemas -/

/-- **Tutte Equivalence Schema**: ordinary deletion–contraction `G ⟶ G \ e + G / e`, rearranged
addition–contraction `G \ e ⟶ H - H / f`, isomorphism `H / f ⟶ G / e`, and cancellation. -/
def tutteEquivSchema {G H : FinMultigraph.{u, v}} (e : G.Edge) (he : e ∈ G.graph.edgeSet)
    (hlG : ∀ x, ¬ G.graph.IsLoopAt e x) (hbG : ¬ G.graph.IsBridge e)
    (f : H.Edge) (hf : f ∈ H.graph.edgeSet) (hlH : ∀ x, ¬ H.graph.IsLoopAt f x)
    (hbH : ¬ H.graph.IsBridge f) (φ_del : (G.deleteEdge e).graph.Iso (H.deleteEdge f).graph)
    (φ_con : (H.contractEdge f).graph.Iso (G.contractEdge e).graph) :
    TutteCertificate (.var G) (.var H) where
  steps := [ .add (.var (G.deleteEdge e)) (.var (G.contractEdge e)),
    .add (.sub (.var H) (.var (H.contractEdge f))) (.var (G.contractEdge e)),
    .add (.sub (.var H) (.var (G.contractEdge e))) (.var (G.contractEdge e)), .var H ]
  valid := List.IsChain.cons_cons (.base (.del_contract G e he hlG hbG)) <|
    List.IsChain.cons_cons
      (.add_left _ (.base (.add_contract (G.deleteEdge e) H f hf hlH hbH φ_del))) <|
    List.IsChain.cons_cons (.add_left _ (.sub_right _ (.base (.iso φ_con)))) <|
    List.IsChain.cons_cons (.ring_eq (by simp)) (List.isChain_singleton _)
  last_eq := rfl
/-- **Block Ungluing/Regluing Schema**: $2$-step Tutte equivalence certificate
`B₁ ⊕₁ B₂ ⟶ B₁ · B₂ ⟶ B₁ ⊕₁' B₂` for vertex $1$-sums of the same pair of blocks. -/
def tutteBlockSchema (B₁ B₂ : FinMultigraph.{u, v}) (v₁ w₁ : B₁.Vert) (v₂ w₂ : B₂.Vert) :
    TutteCertificate (.var (B₁.oneSum B₂ v₁ v₂)) (.var (B₁.oneSum B₂ w₁ w₂)) where
  steps := [.mul (.var B₁) (.var B₂), .var (B₁.oneSum B₂ w₁ w₂)]
  valid := List.IsChain.cons_cons (.base (.oneSum_split B₁ B₂ v₁ v₂)) <|
    List.IsChain.cons_cons (.base (.oneSum_join B₁ B₂ w₁ w₂)) (List.isChain_singleton _)
  last_eq := rfl
/-- **Chromatic Equivalence Schema 2**: deletion–identification on `(G, uv)`, isomorphisms
`G \ uv ≃g H \ xy` and `G / uv ≃g H / xy`, and reverse deletion–identification into `H`. -/
def chromaticSchemaTwo {G H : FinSimpleGraph.{u}} {u v : G.Vert} (hadjG : G.graph.Adj u v)
    {x y : H.Vert} (hadjH : H.graph.Adj x y)
    (φ_del : (G.deleteEdge u v).graph ≃g (H.deleteEdge x y).graph)
    (φ_id : (G.identify u v).graph ≃g (H.identify x y).graph) :
    ChromaticCertificate (.var G) (.var H) where
  steps := [ .sub (.var (G.deleteEdge u v)) (.var (G.identify u v)),
    .sub (.var (H.deleteEdge x y)) (.var (G.identify u v)),
    .sub (.var (H.deleteEdge x y)) (.var (H.identify x y)), .var H ]
  valid := List.IsChain.cons_cons (.base (.del_identify G hadjG)) <|
    List.IsChain.cons_cons (.sub_left _ (.base (.iso φ_del))) <|
    List.IsChain.cons_cons (.sub_right _ (.base (.iso φ_id))) <|
    List.IsChain.cons_cons (.base (.rev_del_identify H hadjH)) (List.isChain_singleton _)
  last_eq := rfl
/-- **Chromatic Equivalence Schema 1**: Zykov addition–identification on `(G, uv)`, isomorphisms
`G + uv ≃g H + xy` and `G / uv ≃g H / xy`, and reverse addition–identification into `H`. -/
def chromaticSchemaOne {G H : FinSimpleGraph.{u}} {u v : G.Vert} (hneG : u ≠ v)
    (hnadjG : ¬ G.graph.Adj u v) {x y : H.Vert} (hneH : x ≠ y) (hnadjH : ¬ H.graph.Adj x y)
    (φ_add : (G.addEdge u v).graph ≃g (H.addEdge x y).graph)
    (φ_id : (G.identify u v).graph ≃g (H.identify x y).graph) :
    ChromaticCertificate (.var G) (.var H) where
  steps := [ .add (.var (G.addEdge u v)) (.var (G.identify u v)),
    .add (.var (H.addEdge x y)) (.var (G.identify u v)),
    .add (.var (H.addEdge x y)) (.var (H.identify x y)), .var H ]
  valid := List.IsChain.cons_cons (.base (.add_identify G hneG hnadjG)) <|
    List.IsChain.cons_cons (.add_left _ (.base (.iso φ_add))) <|
    List.IsChain.cons_cons (.add_right _ (.base (.iso φ_id))) <|
    List.IsChain.cons_cons (.base (.rev_add_identify H hneH hnadjH)) (List.isChain_singleton _)
  last_eq := rfl

/-! ### 4. Concrete Non-Isomorphic Instantiations of All Four Schemas -/

private noncomputable def contractEdgeIsoOfProj {n m : ℕ} {H : _root_.SimpleGraph (Fin n)}
    {M : _root_.SimpleGraph (Fin m)} {u₀ v₀ : Fin n} (π : Fin n → Fin m) (hsurj : Surjective π)
    (hker : ∀ x y : Fin n, π x = π y ↔ x = y ∨ (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀))
    (hadj : ∀ a b : Fin m, M.Adj a b ↔ a ≠ b ∧ ∃ x y : Fin n, π x = a ∧ π y = b ∧ H.Adj x y) :
    H.contractEdge s(u₀, v₀) ≃g M := by
  let f : Quotient (_root_.SimpleGraph.edgeSetoid s(u₀, v₀)) → Fin m :=
    Quotient.lift π fun x y hxy ↦ (hker x y).mpr (by
      rcases _root_.SimpleGraph.edgeSetoid_rel_iff.mp hxy with rfl | hpair
      · exact Or.inl rfl
      · exact Or.inr (Sym2.eq_iff.mp hpair))
  have hinj : Injective f := fun a b hab ↦ by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    have hxy := (hker x y).mp hab
    have hrel : x = y ∨ s(x, y) = s(u₀, v₀) := hxy.imp id fun h ↦ Sym2.eq_iff.mpr h
    exact _root_.SimpleGraph.contractProj_eq_iff.mpr hrel
  refine
    { toEquiv := Equiv.ofBijective f
        ⟨hinj, fun b ↦ let ⟨x, hx⟩ := hsurj b; ⟨_root_.SimpleGraph.contractProj _ x, hx⟩⟩
      map_rel_iff' := ?_ }
  intro a b; change M.Adj (f a) (f b) ↔ (H.contractEdge s(u₀, v₀)).Adj a b
  have hπ : ∀ z, π z = f (_root_.SimpleGraph.contractProj s(u₀, v₀) z) := fun _ ↦ rfl
  rw [hadj, _root_.SimpleGraph.contractEdge_adj_iff, hinj.ne_iff]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨x, y, hx, hy, hxy⟩ ↦ ⟨x, y, hxy, ?_, ?_⟩,
      fun ⟨x, y, hxy, hx, hy⟩ ↦ ⟨x, y, ?_, ?_, hxy⟩⟩
  · rw [hπ] at hx; exact hinj hx
  · rw [hπ] at hy; exact hinj hy
  · rw [hπ]; exact congrArg f hx
  · rw [hπ]; exact congrArg f hy

private noncomputable def contractEdgesOfSimpleGraphIso {n m : ℕ}
    {H : _root_.SimpleGraph (Fin n)} {M : _root_.SimpleGraph (Fin m)} {u₀ v₀ : Fin n}
    (hadj₀ : H.Adj u₀ v₀) (π : Fin n → Fin m) (hsurj : Surjective π)
    (hker : ∀ x y : Fin n, π x = π y ↔ x = y ∨ (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀))
    (hmap : ∀ x y : Fin n, H.Adj x y → s(x, y) ≠ s(u₀, v₀) → M.Adj (π x) (π y))
    (hinj_e : ∀ x₁ y₁ x₂ y₂ : Fin n, H.Adj x₁ y₁ → s(x₁, y₁) ≠ s(u₀, v₀) →
      H.Adj x₂ y₂ → s(x₂, y₂) ≠ s(u₀, v₀) → s(π x₁, π y₁) = s(π x₂, π y₂) → s(x₁, y₁) = s(x₂, y₂))
    (hsurj_e : ∀ a b : Fin m, M.Adj a b →
      ∃ x y : Fin n, H.Adj x y ∧ s(x, y) ≠ s(u₀, v₀) ∧ π x = a ∧ π y = b) :
    ((Graph.ofSimpleGraph H).contractEdges {s(u₀, v₀)}).Iso (Graph.ofSimpleGraph M) := by
  let G₀ := Graph.ofSimpleGraph H; let e₀ : Sym2 (Fin n) := s(u₀, v₀)
  let Gc := G₀.contractEdges {e₀}; let Gm := Graph.ofSimpleGraph M
  have hwalk : ∀ {a b : Fin n} (_ : (G₀.restrict {e₀}).Walk a b), π a = π b := fun p ↦ by
    induction p with
    | nil => rfl
    | @cons a b _ e he _ ih =>
      exact ((hker a b).mpr (Or.inr (Sym2.eq_iff.mp
        (he.2.1.symm.trans (mem_singleton_iff.mp he.1))))).trans ih
  have hproj_iff : ∀ x y : Fin n,
      G₀.contractProj {e₀} x = G₀.contractProj {e₀} y ↔ π x = π y := fun x y ↦ by
    rw [G₀.contractProj_eq_iff_reachable_restrict (show x ∈ G₀.vertexSet from trivial)]
    refine ⟨fun hr ↦ let ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr; hwalk p, fun hxy ↦ ?_⟩
    rcases (hker x y).mp hxy with rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Graph.Reachable.refl (show x ∈ (G₀.restrict {e₀}).vertexSet by simp [G₀])
    · rw [hx, hy]; exact Graph.IsLink.reachable
        (show (G₀.restrict {e₀}).IsLink e₀ u₀ v₀ from ⟨mem_singleton e₀, rfl, hadj₀⟩)
    · rw [hx, hy]; exact (Graph.IsLink.reachable
        (show (G₀.restrict {e₀}).IsLink e₀ u₀ v₀ from ⟨mem_singleton e₀, rfl, hadj₀⟩)).symm
  have hmem_v : ∀ x : Fin n, G₀.contractProj {e₀} x ∈ Gc.vertexSet := fun x ↦ by
    rw [Graph.vertexSet_contractEdges]; exact ⟨x, trivial, rfl⟩
  have hrep_v : ∀ q : Gc.vertexSet, ∃ x : Fin n, G₀.contractProj {e₀} x = q.1 := fun q ↦ by
    have hq : q.1 ∈ G₀.contractProj {e₀} '' G₀.vertexSet := G₀.vertexSet_contractEdges {e₀} ▸ q.2
    rcases hq with ⟨x, _, hqx⟩; exact ⟨x, hqx⟩
  let vf : Gc.vertexSet → Gm.vertexSet := fun q ↦ ⟨π (hrep_v q).choose, trivial⟩
  have hvf : ∀ (x : Fin n) (hx : G₀.contractProj {e₀} x ∈ Gc.vertexSet),
      (vf ⟨G₀.contractProj {e₀} x, hx⟩).1 = π x := fun x hx ↦
    (hproj_iff _ _).mp (hrep_v ⟨G₀.contractProj {e₀} x, hx⟩).choose_spec
  have hinj_v : Injective vf := fun q₁ q₂ h12 ↦ by
    obtain ⟨x₁, hx₁⟩ := hrep_v q₁; obtain ⟨x₂, hx₂⟩ := hrep_v q₂
    rw [show q₁ = ⟨G₀.contractProj {e₀} x₁, hx₁ ▸ q₁.2⟩ from Subtype.ext hx₁.symm,
      show q₂ = ⟨G₀.contractProj {e₀} x₂, hx₂ ▸ q₂.2⟩ from Subtype.ext hx₂.symm] at h12 ⊢
    refine Subtype.ext ((hproj_iff x₁ x₂).mpr ?_)
    have := congrArg Subtype.val h12; rwa [hvf, hvf] at this
  have hsurj_v : Surjective vf := fun ⟨b, _⟩ ↦
    let ⟨x, hx⟩ := hsurj b; ⟨⟨G₀.contractProj {e₀} x, hmem_v x⟩, Subtype.ext ((hvf x _).trans hx)⟩
  let ef : Gc.edgeSet → Gm.edgeSet := fun ⟨d, hd⟩ ↦ ⟨Sym2.map π d, by
    rw [Graph.edgeSet_contractEdges] at hd
    induction d using Sym2.ind with | _ a b => exact hmap a b hd.1 (mt mem_singleton_iff.mpr hd.2)⟩
  have hinj_ef : Injective ef := fun ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ h12 ↦ by
    rw [Graph.edgeSet_contractEdges] at hd₁ hd₂
    induction d₁ using Sym2.ind with | _ a₁ b₁ =>
    induction d₂ using Sym2.ind with | _ a₂ b₂ =>
    exact Subtype.ext (hinj_e a₁ b₁ a₂ b₂ hd₁.1 (mt mem_singleton_iff.mpr hd₁.2)
      hd₂.1 (mt mem_singleton_iff.mpr hd₂.2) (congrArg Subtype.val h12))
  have hsurj_ef : Surjective ef := fun ⟨d', hd'⟩ ↦ by
    induction d' using Sym2.ind with | _ a b =>
    obtain ⟨x, y, hxy, hne, rfl, rfl⟩ := hsurj_e a b hd'
    exact ⟨⟨s(x, y), by rw [Graph.edgeSet_contractEdges]; exact ⟨hxy, by simp [e₀, hne]⟩⟩,
      Subtype.ext rfl⟩
  refine { vertexEquiv := Equiv.ofBijective vf ⟨hinj_v, hsurj_v⟩
           edgeEquiv := Equiv.ofBijective ef ⟨hinj_ef, hsurj_ef⟩, map_isLink_iff := ?_ }
  intro ⟨d, hd⟩ q₁ q₂; obtain ⟨x₁, hx₁⟩ := hrep_v q₁; obtain ⟨x₂, hx₂⟩ := hrep_v q₂
  rw [show q₁ = ⟨G₀.contractProj {e₀} x₁, hx₁ ▸ q₁.2⟩ from Subtype.ext hx₁.symm,
    show q₂ = ⟨G₀.contractProj {e₀} x₂, hx₂ ▸ q₂.2⟩ from Subtype.ext hx₂.symm]
  have hd' := hd; rw [Graph.edgeSet_contractEdges] at hd'
  induction d using Sym2.ind with | _ a b =>
  have hmab : s(π a, π b) ∈ M.edgeSet := hmap a b hd'.1 (mt mem_singleton_iff.mpr hd'.2)
  change (s(π a, π b) = s((vf _).1, (vf _).1) ∧ s(π a, π b) ∈ M.edgeSet) ↔
    Gc.IsLink s(a, b) (G₀.contractProj {e₀} x₁) (G₀.contractProj {e₀} x₂)
  rw [hvf, hvf, and_iff_left hmab, Graph.contractEdges_isLink]
  simp only [G₀, Graph.ofSimpleGraph_isLink, mem_singleton_iff, hproj_iff, Sym2.eq_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨a, b, ⟨Or.inl ⟨rfl, rfl⟩, hd'.1⟩, mt mem_singleton_iff.mpr hd'.2, h1, h2⟩
    · exact ⟨b, a, ⟨Or.inr ⟨rfl, rfl⟩, hd'.1⟩, mt mem_singleton_iff.mpr hd'.2, h2, h1⟩
  · rintro ⟨x, y, ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩, _, hx, hy⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hy, hx⟩

private def baseKEdge (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) || (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 0 && v == 2) || (u == 2 && v == 0) || (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 4) || (u == 4 && v == 3) || (u == 1 && v == 5) || (u == 5 && v == 1)
private def baseKGraph : _root_.SimpleGraph (Fin 6) where
  Adj u v := baseKEdge u v = true; symm := ⟨by decide⟩; loopless := ⟨by decide⟩
/-- First concrete $6$-vertex graph `witnessG` (triangle `{0,1,2}` glued to $4$-cycle `{0,2,3,4}`
with pendant edge `1-5`). -/
def witnessG : _root_.SimpleGraph (Fin 6) where
  Adj u v := (baseKEdge u v || (u == 0 && v == 4) || (u == 4 && v == 0)) = true
  symm := ⟨by decide⟩; loopless := ⟨by decide⟩
/-- Second concrete $6$-vertex graph `witnessH` (triangle `{0,1,2}` glued to $4$-cycle `{1,2,3,5}`
with pendant edge `3-4`). -/
def witnessH : _root_.SimpleGraph (Fin 6) where
  Adj u v := (baseKEdge u v || (u == 3 && v == 5) || (u == 5 && v == 3)) = true
  symm := ⟨by decide⟩; loopless := ⟨by decide⟩
private def witnessM : _root_.SimpleGraph (Fin 6) where
  Adj u v := (baseKEdge u v || (u == 0 && v == 4) || (u == 4 && v == 0) ||
    (u == 3 && v == 5) || (u == 5 && v == 3)) = true
  symm := ⟨by decide⟩; loopless := ⟨by decide⟩
private local instance instDecBaseK : DecidableRel baseKGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))
private local instance instDecWitnessG : DecidableRel witnessG.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))
private local instance instDecWitnessH : DecidableRel witnessH.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))
private local instance instDecWitnessM : DecidableRel witnessM.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- `witnessG` and `witnessH` are non-isomorphic simple graphs. -/
theorem isEmpty_witnessG_iso_witnessH : IsEmpty (witnessG ≃g witnessH) := ⟨fun φ ↦ by
  have hH : witnessH.Adj 4 3 ∧ (∀ z : Fin 6, witnessH.Adj 4 z → z = 3) ∧
      (∀ a b : Fin 6, witnessH.Adj 3 a → witnessH.Adj 3 b → ¬ witnessH.Adj a b) := by decide
  have hnoG : ¬ ∃ v u : Fin 6, witnessG.Adj v u ∧ (∀ z : Fin 6, witnessG.Adj v z → z = u) ∧
      (∀ a b : Fin 6, witnessG.Adj u a → witnessG.Adj u b → ¬ witnessG.Adj a b) := by decide
  refine hnoG ⟨φ.symm 4, φ.symm 3, φ.symm.map_rel_iff.mpr hH.1, fun z hz ↦ ?_,
    fun a b ha hb hab ↦ hH.2.2 (φ a) (φ b) (by simpa using φ.map_rel_iff.mpr ha)
      (by simpa using φ.map_rel_iff.mpr hb) (φ.map_rel_iff.mpr hab)⟩
  have h3 : φ z = 3 := hH.2.1 (φ z) (by simpa using φ.map_rel_iff.mpr hz)
  exact (φ.symm_apply_apply z).symm.trans (congrArg φ.symm h3)⟩
/-- Multigraphs `Graph.ofSimpleGraph witnessG` and `Graph.ofSimpleGraph witnessH` are also
non-isomorphic. -/
theorem isEmpty_ofSimpleGraph_witnessG_iso_witnessH :
    IsEmpty ((Graph.ofSimpleGraph witnessG).Iso (Graph.ofSimpleGraph witnessH)) := ⟨fun φ ↦ by
  refine isEmpty_witnessG_iso_witnessH.false
    { toEquiv :=
        { toFun := fun a ↦ (φ.vertexEquiv ⟨a, trivial⟩).1
          invFun := fun a ↦ (φ.vertexEquiv.symm ⟨a, trivial⟩).1
          left_inv := fun a ↦ congrArg Subtype.val (φ.vertexEquiv.symm_apply_apply ⟨a, trivial⟩)
          right_inv := fun a ↦ congrArg Subtype.val (φ.vertexEquiv.apply_symm_apply ⟨a, trivial⟩) }
      map_rel_iff' := fun {a b} ↦ ?_ }
  change witnessH.Adj (φ.vertexEquiv ⟨a, trivial⟩).1 (φ.vertexEquiv ⟨b, trivial⟩).1 ↔
    witnessG.Adj a b
  rw [← Graph.ofSimpleGraph_adj_iff, ← Graph.ofSimpleGraph_adj_iff]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨_, (φ.map_isLink_iff (φ.edgeEquiv.symm ⟨e, he.edge_mem⟩)
    ⟨a, trivial⟩ ⟨b, trivial⟩).mp (by simpa using he)⟩,
    fun ⟨e, he⟩ ↦ ⟨_, (φ.map_isLink_iff ⟨e, he.edge_mem⟩ ⟨a, trivial⟩ ⟨b, trivial⟩).mpr he⟩⟩⟩

private def contractModel5Edge (u v : Fin 5) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) || (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 1 && v == 3) || (u == 3 && v == 1) || (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 2 && v == 4) || (u == 4 && v == 2) || (u == 3 && v == 4) || (u == 4 && v == 3)
private def contractModel5 : _root_.SimpleGraph (Fin 5) where
  Adj u v := contractModel5Edge u v = true; symm := ⟨by decide⟩; loopless := ⟨by decide⟩
private def contractModel5Plus : _root_.SimpleGraph (Fin 5) where
  Adj u v := (contractModel5Edge u v || (u == 0 && v == 4) || (u == 4 && v == 0)) = true
  symm := ⟨by decide⟩; loopless := ⟨by decide⟩
private local instance instDecModel5 : DecidableRel contractModel5.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))
private local instance instDecModel5Plus : DecidableRel contractModel5Plus.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))
private def gProj : Fin 6 → Fin 5 | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 2 | 5 => 0
private def hProj : Fin 6 → Fin 5 | 0 => 4 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 0 | 5 => 1

private theorem ofSimpleGraph_deleteEdges_eq {W : Type u} (H : _root_.SimpleGraph W)
    (S : Set (Sym2 W)) :
    (Graph.ofSimpleGraph H).deleteEdges S = Graph.ofSimpleGraph (H.deleteEdges S) := by
  refine Graph.ext rfl fun e x y ↦ ?_
  have hmem : e ∈ (H.deleteEdges S).edgeSet ↔ e ∈ H.edgeSet ∧ e ∉ S := by
    induction e using Sym2.ind with | _ _ _ => exact _root_.SimpleGraph.deleteEdges_adj
  change ((e = s(x, y) ∧ e ∈ H.edgeSet) ∧ e ∉ S) ↔ e = s(x, y) ∧ e ∈ (H.deleteEdges S).edgeSet
  rw [hmem, and_assoc]
private theorem witnessG_delete_eq : witnessG.deleteEdges {s(0, 4)} = baseKGraph := by
  ext u v; simp only [deleteEdges_adj, mem_singleton_iff]; revert u v; decide
private theorem witnessH_delete_eq : witnessH.deleteEdges {s(3, 5)} = baseKGraph := by
  ext u v; simp only [deleteEdges_adj, mem_singleton_iff]; revert u v; decide
private theorem not_isLoopAt_ofSimpleGraph {W : Type u} (H : _root_.SimpleGraph W)
    (e : Sym2 W) (x : W) : ¬ (Graph.ofSimpleGraph H).IsLoopAt e x := fun h ↦ by
  rcases h with ⟨rfl, hmem⟩; exact H.loopless.irrefl x hmem
private theorem not_isBridge_of_path3 {H : _root_.SimpleGraph (Fin 6)} {u w a b : Fin 6}
    (hadj : H.Adj u w) (hdel : H.deleteEdges {s(u, w)} = baseKGraph)
    (h1 : baseKGraph.Adj u a) (h2 : baseKGraph.Adj a b) (h3 : baseKGraph.Adj b w) :
    ¬ (Graph.ofSimpleGraph H).IsBridge s(u, w) := by
  have hlink : (Graph.ofSimpleGraph H).IsLink s(u, w) u w := ⟨rfl, hadj⟩
  rw [hlink.isBridge_iff_not_reachable_deleteEdges, not_not, ofSimpleGraph_deleteEdges_eq, hdel]
  have r1 : (Graph.ofSimpleGraph baseKGraph).Reachable u a := Graph.IsLink.reachable ⟨rfl, h1⟩
  have r2 : (Graph.ofSimpleGraph baseKGraph).Reachable a b := Graph.IsLink.reachable ⟨rfl, h2⟩
  have r3 : (Graph.ofSimpleGraph baseKGraph).Reachable b w := Graph.IsLink.reachable ⟨rfl, h3⟩
  exact r1.trans (r2.trans r3)

/-- Concrete instantiation of `tutteEquivSchema` on `witnessG` and `witnessH`. -/
noncomputable def witnessG_tutteCert_witnessH :
    TutteCertificate (.var (FinMultigraph.ofSimpleGraph witnessG))
      (.var (FinMultigraph.ofSimpleGraph witnessH)) :=
  have φ_del : ((FinMultigraph.ofSimpleGraph witnessG).deleteEdge s(0, 4)).graph.Iso
      ((FinMultigraph.ofSimpleGraph witnessH).deleteEdge s(3, 5)).graph := by
    change ((Graph.ofSimpleGraph witnessG).deleteEdges {s(0, 4)}).Iso
      ((Graph.ofSimpleGraph witnessH).deleteEdges {s(3, 5)})
    rw [ofSimpleGraph_deleteEdges_eq, ofSimpleGraph_deleteEdges_eq, witnessG_delete_eq,
      witnessH_delete_eq]
  have φ_G := contractEdgesOfSimpleGraphIso (H := witnessG) (M := contractModel5) (u₀ := 0)
    (v₀ := 4) (by decide) gProj (by decide) (by decide) (by decide) (by decide) (by decide)
  have φ_H := contractEdgesOfSimpleGraphIso (H := witnessH) (M := contractModel5) (u₀ := 3)
    (v₀ := 5) (by decide) hProj (by decide) (by decide) (by decide) (by decide) (by decide)
  tutteEquivSchema s(0, 4) (show witnessG.Adj 0 4 by decide)
    (not_isLoopAt_ofSimpleGraph witnessG s(0, 4))
    (not_isBridge_of_path3 (by decide) witnessG_delete_eq (a := 2) (b := 3)
      (by decide) (by decide) (by decide)) s(3, 5) (show witnessH.Adj 3 5 by decide)
    (not_isLoopAt_ofSimpleGraph witnessH s(3, 5))
    (not_isBridge_of_path3 (by decide) witnessH_delete_eq (a := 2) (b := 1)
      (by decide) (by decide) (by decide)) φ_del (φ_H.trans φ_G.symm)
/-- Certified Tutte equivalence of `witnessG` and `witnessH`. -/
theorem witnessG_tuttePoly_eq_witnessH :
    (Graph.ofSimpleGraph witnessG).tuttePoly = (Graph.ofSimpleGraph witnessH).tuttePoly :=
  witnessG_tutteCert_witnessH.sound_equiv

/-- Concrete instantiation of `chromaticSchemaTwo` on `witnessG` and `witnessH`. -/
noncomputable def witnessG_chromaticCert_schemaTwo_witnessH :
    ChromaticCertificate (.var ⟨Fin 6, witnessG⟩) (.var ⟨Fin 6, witnessH⟩) :=
  have φ_del : (witnessG.deleteEdges {s(0, 4)}) ≃g (witnessH.deleteEdges {s(3, 5)}) := by
    rw [witnessG_delete_eq, witnessH_delete_eq]
  have φ_G : witnessG.contractEdge s(0, 4) ≃g contractModel5 :=
    contractEdgeIsoOfProj gProj (by decide) (by decide) (by decide)
  have φ_H : witnessH.contractEdge s(3, 5) ≃g contractModel5 :=
    contractEdgeIsoOfProj hProj (by decide) (by decide) (by decide)
  chromaticSchemaTwo (G := ⟨Fin 6, witnessG⟩) (H := ⟨Fin 6, witnessH⟩) (u := 0) (v := 4)
    (by decide) (x := 3) (y := 5) (by decide) φ_del (φ_G.trans φ_H.symm)
/-- Concrete instantiation of `chromaticSchemaOne` on `witnessG` and `witnessH`. -/
noncomputable def witnessG_chromaticCert_schemaOne_witnessH :
    ChromaticCertificate (.var ⟨Fin 6, witnessG⟩) (.var ⟨Fin 6, witnessH⟩) :=
  have hG : witnessG ⊔ _root_.SimpleGraph.fromEdgeSet {s(3, 5)} = witnessM := by
    ext u v; simp only [sup_adj, fromEdgeSet_adj, mem_singleton_iff]; revert u v; decide
  have hH : witnessH ⊔ _root_.SimpleGraph.fromEdgeSet {s(0, 4)} = witnessM := by
    ext u v; simp only [sup_adj, fromEdgeSet_adj, mem_singleton_iff]; revert u v; decide
  have φ_add : (witnessG ⊔ _root_.SimpleGraph.fromEdgeSet {s(3, 5)}) ≃g
      (witnessH ⊔ _root_.SimpleGraph.fromEdgeSet {s(0, 4)}) := by rw [hG, hH]
  have φ_G : witnessG.contractEdge s(3, 5) ≃g contractModel5Plus :=
    contractEdgeIsoOfProj hProj (by decide) (by decide) (by decide)
  have φ_H : witnessH.contractEdge s(0, 4) ≃g contractModel5Plus :=
    contractEdgeIsoOfProj gProj (by decide) (by decide) (by decide)
  chromaticSchemaOne (G := ⟨Fin 6, witnessG⟩) (H := ⟨Fin 6, witnessH⟩) (u := 3) (v := 5)
    (by decide) (by decide) (x := 0) (y := 4) (by decide) (by decide) φ_add (φ_G.trans φ_H.symm)
/-- Certified chromatic equivalence of `witnessG` and `witnessH`. -/
theorem witnessG_chromaticPoly_eq_witnessH :
    witnessG.chromaticPolynomial = witnessH.chromaticPolynomial :=
  witnessG_chromaticCert_schemaTwo_witnessH.sound_equiv

/-- Diamond graph $K_4 - e$ on `Fin 4` (missing edge `0-3`). -/
def diamondGraph : _root_.SimpleGraph (Fin 4) where
  Adj u v := ((u != v) && !(u == 0 && v == 3) && !(u == 3 && v == 0)) = true
  symm := ⟨by decide⟩; loopless := ⟨by decide⟩
private local instance instDecDiamond : DecidableRel diamondGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))
/-- First $1$-sum witness `blockWitnessG`: `diamondGraph` glued at degree-`2` tip `0` to $K_2$. -/
abbrev blockWitnessG : FinMultigraph.{0, 0} :=
  (FinMultigraph.ofSimpleGraph diamondGraph).oneSum
    (FinMultigraph.ofSimpleGraph (completeGraph (Fin 2))) 0 0
/-- Second $1$-sum witness `blockWitnessH`: `diamondGraph` glued at degree-`3` hub `1` to $K_2$. -/
abbrev blockWitnessH : FinMultigraph.{0, 0} :=
  (FinMultigraph.ofSimpleGraph diamondGraph).oneSum
    (FinMultigraph.ofSimpleGraph (completeGraph (Fin 2))) 1 0

private def sym2MinMax {n : ℕ} : Sym2 (Fin n) → Fin n × Fin n :=
  Sym2.lift ⟨fun a b ↦ (min a b, max a b), fun a b ↦ Prod.ext (min_comm a b) (max_comm a b)⟩
private theorem sym2MinMax_injective {n : ℕ} : Injective (sym2MinMax (n := n)) := fun e₁ e₂ h ↦ by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  have hpair : ∀ x y : Fin n, s(x, y) = s((sym2MinMax s(x, y)).1, (sym2MinMax s(x, y)).2) :=
    fun x y ↦ by
      change s(x, y) = s(min x y, max x y)
      rcases le_total x y with hxy | hxy
      · rw [min_eq_left hxy, max_eq_right hxy]
      · rw [min_eq_right hxy, max_eq_left hxy, Sym2.eq_swap]
  rw [hpair a b, hpair c d, h]
private def blockCodeAllowed (s : Fin 4 ⊕ Fin 2) : (Fin 4 × Fin 4) ⊕ (Fin 2 × Fin 2) → Bool
  | Sum.inl (a, b) => (decide (a < b) && !(a == 0 && b == 3)) && match s with
    | Sum.inl u => a == u || b == u | Sum.inr u => u == 0 && a == 0
  | Sum.inr (a, b) => (a == 0 && b == 1) && match s with | Sum.inl u => u == 0 | Sum.inr _ => true
private def blockCodeFinset (s : Fin 4 ⊕ Fin 2) : Finset ((Fin 4 × Fin 4) ⊕ (Fin 2 × Fin 2)) :=
  Finset.univ.filter fun c ↦ blockCodeAllowed s c
private theorem card_blockCodeFinset_le (s : Fin 4 ⊕ Fin 2) :
    (blockCodeFinset s).card ≤ 3 := by revert s; decide
private theorem mem_blockCodeFinset_inl (s : Fin 4 ⊕ Fin 2) (u₁ w₁ : Fin 4)
    (hrel : s = Sum.inl u₁ ∨ (s = Sum.inl 0 ∧ Sum.inl u₁ = (Sum.inr 0 : Fin 4 ⊕ Fin 2)) ∨
      (s = Sum.inr 0 ∧ (Sum.inl u₁ : Fin 4 ⊕ Fin 2) = Sum.inl 0))
    (hadj : ((u₁ != w₁) && !(u₁ == 0 && w₁ == 3) && !(u₁ == 3 && w₁ == 0)) = true) :
    Sum.inl (min u₁ w₁, max u₁ w₁) ∈ blockCodeFinset s := by
  rw [blockCodeFinset, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
  revert s u₁ w₁ hrel hadj; decide
private theorem mem_blockCodeFinset_inr (s : Fin 4 ⊕ Fin 2) (u₂ w₂ : Fin 2)
    (hrel : s = Sum.inr u₂ ∨ (s = Sum.inl 0 ∧ (Sum.inr u₂ : Fin 4 ⊕ Fin 2) = Sum.inr 0) ∨
      (s = Sum.inr 0 ∧ Sum.inr u₂ = (Sum.inl 0 : Fin 4 ⊕ Fin 2))) (hne : u₂ ≠ w₂) :
    Sum.inr (min u₂ w₂, max u₂ w₂) ∈ blockCodeFinset s := by
  rw [blockCodeFinset, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
  revert s u₂ w₂ hrel hne; decide

/-- `blockWitnessG` and `blockWitnessH` are non-isomorphic multigraphs: `blockWitnessH` has a
vertex of degree `4`, whereas every vertex of `blockWitnessG` has degree at most `3`. -/
theorem isEmpty_blockWitnessG_iso_blockWitnessH :
    IsEmpty (blockWitnessG.graph.Iso blockWitnessH.graph) := ⟨fun φ ↦ by
  let wH : blockWitnessH.graph.vertexSet :=
    ⟨Quotient.mk (Graph.oneSumSetoid (1 : Fin 4) (0 : Fin 2)) (Sum.inl 1), Or.inl ⟨1, trivial, rfl⟩⟩
  let fH : Fin 4 → blockWitnessH.graph.edgeSet :=
    ![⟨Sum.inl s(1, 0), Or.inl ⟨s(1, 0), show diamondGraph.Adj 1 0 by decide, rfl⟩⟩,
      ⟨Sum.inl s(1, 2), Or.inl ⟨s(1, 2), show diamondGraph.Adj 1 2 by decide, rfl⟩⟩,
      ⟨Sum.inl s(1, 3), Or.inl ⟨s(1, 3), show diamondGraph.Adj 1 3 by decide, rfl⟩⟩,
      ⟨Sum.inr s(0, 1), Or.inr ⟨s(0, 1), show (completeGraph (Fin 2)).Adj 0 1 by decide, rfl⟩⟩]
  have hinjH : Injective fH := fun i j hij ↦ by
    have hval := congrArg Subtype.val hij; fin_cases i <;> fin_cases j <;> simp [fH] at hval ⊢
  have hincH : ∀ i : Fin 4, blockWitnessH.graph.Inc (fH i).1 wH.1 := fun i ↦ by
    fin_cases i
    · exact ⟨Quotient.mk _ (Sum.inl 0), ⟨1, 0, rfl, rfl, rfl, show diamondGraph.Adj 1 0 by decide⟩⟩
    · exact ⟨Quotient.mk _ (Sum.inl 2), ⟨1, 2, rfl, rfl, rfl, show diamondGraph.Adj 1 2 by decide⟩⟩
    · exact ⟨Quotient.mk _ (Sum.inl 3), ⟨1, 3, rfl, rfl, rfl, show diamondGraph.Adj 1 3 by decide⟩⟩
    · exact ⟨Quotient.mk _ (Sum.inr 1), ⟨0, 1, Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        rfl, rfl, show (completeGraph (Fin 2)).Adj 0 1 by decide⟩⟩
  let wG : blockWitnessG.graph.vertexSet := φ.symm.vertexEquiv wH
  let fG : Fin 4 → blockWitnessG.graph.edgeSet := fun i ↦ φ.symm.edgeEquiv (fH i)
  have hinjG : Injective fG := φ.symm.edgeEquiv.injective.comp hinjH
  have hincG : ∀ i : Fin 4, blockWitnessG.graph.Inc (fG i).1 wG.1 := fun i ↦ by
    obtain ⟨y, hy⟩ := hincH i
    exact ⟨(φ.symm.vertexEquiv ⟨y, hy.right_mem⟩).1,
      (φ.symm.map_isLink_iff (fH i) wH ⟨y, hy.right_mem⟩).mpr hy⟩
  obtain ⟨q, _⟩ := wG; induction q using Quotient.inductionOn with | _ s =>
  let encode := Sum.map (sym2MinMax (n := 4)) (sym2MinMax (n := 2))
  have hinjEnc : Injective encode :=
    Sum.map_injective.mpr ⟨sym2MinMax_injective, sym2MinMax_injective⟩
  have hmemS : ∀ i : Fin 4, encode (fG i).1 ∈ blockCodeFinset s := fun i ↦ by
    obtain ⟨_, hy⟩ := hincG i; rcases e_cases : (fG i).1 with e | e
    · rw [e_cases, Graph.oneSum_isLink_inl] at hy; rcases hy with ⟨u₁, w₁, hq_eq, _, rfl, hadj⟩
      exact mem_blockCodeFinset_inl s u₁ w₁ (Quotient.exact hq_eq) hadj
    · rw [e_cases, Graph.oneSum_isLink_inr] at hy; rcases hy with ⟨u₂, w₂, hq_eq, _, rfl, hadj⟩
      exact mem_blockCodeFinset_inr s u₂ w₂ (Quotient.exact hq_eq) hadj
  let gS : Fin 4 → blockCodeFinset s := fun i ↦ ⟨encode (fG i).1, hmemS i⟩
  have hinjS : Injective gS := fun i j hij ↦ hinjG (Subtype.ext (hinjEnc
    (congrArg (Subtype.val : blockCodeFinset s → _) hij)))
  have hcard4 : 4 ≤ (blockCodeFinset s).card := by
    simpa using Fintype.card_le_of_injective gS hinjS
  have hcard3 := card_blockCodeFinset_le s; omega⟩

/-- Concrete instantiation of `tutteBlockSchema` on `blockWitnessG` and `blockWitnessH`. -/
def blockWitnessG_tutteCert_blockWitnessH :
    TutteCertificate (.var blockWitnessG) (.var blockWitnessH) :=
  tutteBlockSchema (FinMultigraph.ofSimpleGraph diamondGraph)
    (FinMultigraph.ofSimpleGraph (completeGraph (Fin 2))) 0 1 0 0
/-- Certified Tutte equivalence of `blockWitnessG` and `blockWitnessH`. -/
theorem blockWitnessG_tuttePoly_eq_blockWitnessH :
    blockWitnessG.graph.tuttePoly = blockWitnessH.graph.tuttePoly :=
  blockWitnessG_tutteCert_blockWitnessH.sound_equiv

end Papers.arxiv_2406_15746
