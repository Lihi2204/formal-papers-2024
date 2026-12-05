module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula M. S. Fialho, Emanuel Juliano, Aldo
   Procacci, "A remark on the Whitney Broken Circuit Theorem", arXiv:2407.04035 (v1),
   https://arxiv.org/abs/2407.04035v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Combinatorial Definitions, Forests, Broken Circuits, and Partition Schemes

This module develops under standard Lean axioms the graph-theoretic carriers, subset expansions,
forest decompositions, broken circuits, and partition schemes introduced in Paula M. S. Fialho,
Emanuel Juliano, and Aldo Procacci, *"A remark on the Whitney Broken Circuit Theorem"*
(`arXiv:2407.04035v1`, Section 1):

1. **Graph edges, spanning subgraphs, and cut connectivity**: `graphEdges`,
   `spanningGraphOfEdges`, `connected_iff_exists_edge_between_bipartition`, and
   `connected_iff_exists_mem_edgeSet_between_bipartition`.
2. **Colorings and classical subset expansion**: `vertexColorings`, `properColorings`,
   `properColoringsEquivColoring`, `numComponents`, `properColorings_card_eq_sum_powerset`, and
   `chromaticPolynomial_eq_sum_powerset`.
3. **Polymers, induced subgraphs, and edge liftings**: `inducedGraph`, `polymers`,
   `connectedSpanningSubgraphs`, `spanningTrees`, `spannedEdges`, and `subgraphEdgesIn`.
4. **Forests, simple circuits, and broken circuits**: `forests`, `mem_forests_iff_isAcyclic`,
   `IsSimpleCircuit`, `IsBrokenCircuit`, and `brokenCircuitFreeForests`.
5. **Partition schemes and forest component-tree bijection**: `schemeInterval`,
   `LocalPartitionScheme`, `PartitionScheme`, `nontrivialComponentSets`, `polymerGasConfigs`,
   `forestsEquivSigmaPolymerTrees`, `schemeFreeForests`, and `acyclicPartitionScheme`.

## Main declarations

- `Papers.arxiv_2407_04035.graphEdges`, `Papers.arxiv_2407_04035.spanningGraphOfEdges`,
  `Papers.arxiv_2407_04035.connected_iff_exists_edge_between_bipartition`
- `Papers.arxiv_2407_04035.vertexColorings`, `Papers.arxiv_2407_04035.properColorings`,
  `Papers.arxiv_2407_04035.numComponents`,
  `Papers.arxiv_2407_04035.properColorings_card_eq_sum_powerset`,
  `Papers.arxiv_2407_04035.chromaticPolynomial_eq_sum_powerset`
- `Papers.arxiv_2407_04035.inducedGraph`, `Papers.arxiv_2407_04035.polymers`,
  `Papers.arxiv_2407_04035.connectedSpanningSubgraphs`,
  `Papers.arxiv_2407_04035.spanningTrees`, `Papers.arxiv_2407_04035.spannedEdges`,
  `Papers.arxiv_2407_04035.subgraphEdgesIn`
- `Papers.arxiv_2407_04035.forests`, `Papers.arxiv_2407_04035.IsSimpleCircuit`,
  `Papers.arxiv_2407_04035.IsBrokenCircuit`,
  `Papers.arxiv_2407_04035.brokenCircuitFreeForests`
- `Papers.arxiv_2407_04035.schemeInterval`, `Papers.arxiv_2407_04035.LocalPartitionScheme`,
  `Papers.arxiv_2407_04035.PartitionScheme`, `Papers.arxiv_2407_04035.polymerGasConfigs`,
  `Papers.arxiv_2407_04035.forestsEquivSigmaPolymerTrees`,
  `Papers.arxiv_2407_04035.schemeFreeForests`

## Source correspondence

- `main.tex` (`arXiv:2407.04035v1`, Section 1, lines 297–382):
  - Lines 297–303: `graphEdges`, `spanningGraphOfEdges`,
    `connected_iff_exists_edge_between_bipartition`,
    `connected_iff_exists_mem_edgeSet_between_bipartition`
  - Lines 303–310 and `(1.1)`: `inducedGraph`, `polymers`,
    `connectedSpanningSubgraphs`, `spanningTrees`, `spannedEdges`, `subgraphEdgesIn`
  - Lines 311–319 and `(1.2)`: `vertexColorings`, `properColorings`,
    `numComponents`, `properColorings_card_eq_sum_powerset`, `chromaticPolynomial_eq_sum_powerset`
  - Lines 326–334: `forests`, `mem_forests_iff_isAcyclic`, `IsSimpleCircuit`, `IsBrokenCircuit`,
    `brokenCircuitFreeForests`, `mem_brokenCircuitFreeForests_iff_subset_and_no_brokenCircuit`
  - Lines 357–381, Definition 1.2, and `\mathcal{F}^{\mathbf{m}}_{\mathbb{G}}`
    in Theorem 1.3: `schemeInterval`, `LocalPartitionScheme`,
    `PartitionScheme`, `nontrivialComponentSets`, `polymerGasConfigs`,
    `forestsEquivSigmaPolymerTrees`, `schemeFreeForests`

## Formalization Notes

None.
-/

public section

open Polynomial

namespace Papers.arxiv_2407_04035

/-! ### 1. Graph edges, spanning subgraphs, and cut characterization of connectivity -/

/-- Finite set `\mathbb{E}` of all edges of a simple graph `G` on a finite vertex type `V`. -/
noncomputable def graphEdges {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) :=
  (Set.toFinite G.edgeSet).toFinset

/-- Definitional unfolding of `graphEdges`. -/
theorem graphEdges_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphEdges G = (Set.toFinite G.edgeSet).toFinset := by rfl

/-- Membership in `graphEdges G` coincides with membership in `G.edgeSet`. -/
@[simp, grind =] theorem mem_graphEdges {V : Type*} [Fintype V] {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ graphEdges G ↔ e ∈ G.edgeSet :=
  (Set.toFinite G.edgeSet).mem_toFinset

/-- Unordered pair membership in `graphEdges G` characterizes adjacency in `G`. -/
theorem mk_mem_graphEdges {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V} :
    s(u, v) ∈ graphEdges G ↔ G.Adj u v := by
  rw [mem_graphEdges, SimpleGraph.mem_edgeSet]

/-- The cardinality of `graphEdges G` equals `Nat.card G.edgeSet`. -/
theorem card_graphEdges {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (graphEdges G).card = Nat.card G.edgeSet := by
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card G.edgeSet (Set.toFinite G.edgeSet),
    ← graphEdges_def]

/-- When `G.Adj` is decidable, `graphEdges G` agrees with `G.edgeFinset`. -/
theorem graphEdges_eq_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : graphEdges G = G.edgeFinset := by ext e; simp

/-- The edgeless graph `⊥` has empty `graphEdges`. -/
@[simp] theorem graphEdges_bot {V : Type*} [Fintype V] :
    graphEdges (⊥ : SimpleGraph V) = ∅ := by ext e; simp

/-- Inclusion of `graphEdges` characterizes the subgraph order on `SimpleGraph V`. -/
@[simp] theorem graphEdges_subset_iff_le {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} :
    graphEdges G₁ ⊆ graphEdges G₂ ↔ G₁ ≤ G₂ := by
  rw [Finset.subset_iff]; simp_rw [mem_graphEdges]; exact SimpleGraph.edgeSet_subset_edgeSet

/-- Equality of `graphEdges` characterizes equality of simple graphs on `V`. -/
@[simp] theorem graphEdges_inj {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} :
    graphEdges G₁ = graphEdges G₂ ↔ G₁ = G₂ := by
  rw [Finset.ext_iff]; simp_rw [mem_graphEdges, ← Set.ext_iff]; exact SimpleGraph.edgeSet_inj

/-- The spanning simple graph `(\mathbb{V}, E)` on `V` with edge set `E`. -/
def spanningGraphOfEdges {V : Type*} (E : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 V))

/-- Definitional unfolding of `spanningGraphOfEdges`. -/
theorem spanningGraphOfEdges_def {V : Type*} (E : Finset (Sym2 V)) :
    spanningGraphOfEdges E = SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) := by rfl

/-- Adjacency in `spanningGraphOfEdges E` holds iff `s(u, v) ∈ E` and `u ≠ v`. -/
@[simp, grind =] theorem spanningGraphOfEdges_adj {V : Type*} {E : Finset (Sym2 V)} {u v : V} :
    (spanningGraphOfEdges E).Adj u v ↔ s(u, v) ∈ E ∧ u ≠ v := by simp [spanningGraphOfEdges]

/-- The empty edge set induces the edgeless spanning graph `⊥`. -/
@[simp] theorem spanningGraphOfEdges_empty {V : Type*} :
    spanningGraphOfEdges (∅ : Finset (Sym2 V)) = ⊥ := by ext u v; simp

/-- Monotonicity of `spanningGraphOfEdges` with respect to edge-set inclusion. -/
theorem spanningGraphOfEdges_mono {V : Type*} {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) :
    spanningGraphOfEdges E₁ ≤ spanningGraphOfEdges E₂ := fun _ _ huv ↦
  spanningGraphOfEdges_adj.mpr ⟨h (spanningGraphOfEdges_adj.mp huv).1,
    (spanningGraphOfEdges_adj.mp huv).2⟩

/-- For `E ⊆ graphEdges G`, `spanningGraphOfEdges E` is a spanning subgraph of `G`. -/
theorem spanningGraphOfEdges_le_of_subset {V : Type*} [Fintype V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} (hE : E ⊆ graphEdges G) : spanningGraphOfEdges E ≤ G :=
  fun _ _ huv ↦ mk_mem_graphEdges.mp (hE (spanningGraphOfEdges_adj.mp huv).1)

/-- For `E ⊆ graphEdges G`, `graphEdges (spanningGraphOfEdges E)` recovers `E`. -/
theorem graphEdges_spanningGraphOfEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} (hE : E ⊆ graphEdges G) :
    graphEdges (spanningGraphOfEdges E) = E := by
  ext e
  induction e with | h u v =>
    simp only [mem_graphEdges, SimpleGraph.mem_edgeSet, spanningGraphOfEdges_adj]
    exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, (mk_mem_graphEdges.mp (hE he)).ne⟩⟩

/-- Reconstructing a graph from `graphEdges G` recovers `G`. -/
@[simp] theorem spanningGraphOfEdges_graphEdges {V : Type*} [Fintype V] (G : SimpleGraph V) :
    spanningGraphOfEdges (graphEdges G) = G :=
  graphEdges_inj.mp (graphEdges_spanningGraphOfEdges Finset.Subset.rfl)

private lemma exists_adj_between_of_walk {V : Type*} {G : SimpleGraph V} {B C : Set V}
    (hunion : B ∪ C = Set.univ) (hinter : B ∩ C = ∅) :
    ∀ {b c : V}, G.Walk b c → b ∈ B → c ∈ C → ∃ u ∈ B, ∃ v ∈ C, G.Adj u v
  | b, _, .nil, hb, hc => False.elim (Set.eq_empty_iff_forall_notMem.mp hinter b ⟨hb, hc⟩)
  | b, _, .cons (v := w) hadj p, hb, hc => by
      rcases (hunion.symm ▸ Set.mem_univ w : w ∈ B ∪ C) with hwB | hwC
      · exact exists_adj_between_of_walk hunion hinter p hwB hc
      · exact ⟨b, hb, w, hwC, hadj⟩

/-- **Cut characterization of connectivity**: on a nonempty vertex type `V`, `G.Connected` holds
if and only if every disjoint nonempty bipartition `B ∪ C = Set.univ` is crossed by an edge. -/
theorem connected_iff_exists_edge_between_bipartition {V : Type*} [Nonempty V]
    (G : SimpleGraph V) :
    G.Connected ↔
      ∀ ⦃B C : Set V⦄, B.Nonempty → C.Nonempty → B ∪ C = Set.univ → B ∩ C = ∅ →
        ∃ u ∈ B, ∃ v ∈ C, G.Adj u v := by
  refine ⟨fun hG B C ⟨b, hb⟩ ⟨c, hc⟩ hunion hinter ↦ ?_, fun hcut ↦ ?_⟩
  · obtain ⟨p⟩ := hG b c
    exact exists_adj_between_of_walk hunion hinter p hb hc
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    rw [G.connected_iff_exists_forall_reachable]
    refine ⟨v₀, fun w ↦ by_contra fun hnw ↦ ?_⟩
    let B : Set V := {x | G.Reachable v₀ x}
    obtain ⟨u, huB, v, hvC, huv⟩ := hcut ⟨v₀, SimpleGraph.Reachable.rfl⟩ ⟨w, hnw⟩
      (Set.union_compl_self B) (Set.inter_compl_self B)
    exact hvC (huB.trans huv.reachable)

/-- **Cut characterization of connectivity (`edgeSet` form)**: `G` is connected iff every
disjoint nonempty bipartition `B ∪ C = Set.univ` meets some `e ∈ G.edgeSet` in both parts. -/
theorem connected_iff_exists_mem_edgeSet_between_bipartition {V : Type*} [Nonempty V]
    (G : SimpleGraph V) :
    G.Connected ↔
      ∀ ⦃B C : Set V⦄, B.Nonempty → C.Nonempty → B ∪ C = Set.univ → B ∩ C = ∅ →
        ∃ e ∈ G.edgeSet, (∃ u ∈ B, u ∈ e) ∧ (∃ v ∈ C, v ∈ e) := by
  rw [connected_iff_exists_edge_between_bipartition]
  refine forall₄_congr fun B C _ _ ↦ forall₂_congr fun _ hinter ↦ ⟨?_, ?_⟩
  · rintro ⟨u, huB, v, hvC, huv⟩
    exact ⟨s(u, v), G.mem_edgeSet.mpr huv, ⟨u, huB, Sym2.mem_mk_left u v⟩,
      ⟨v, hvC, Sym2.mem_mk_right u v⟩⟩
  · rintro ⟨e, he, ⟨u, huB, hue⟩, ⟨v, hvC, hve⟩⟩
    induction e with | h x y =>
      have hxy : G.Adj x y := G.mem_edgeSet.mp he
      rcases Sym2.mem_iff.mp hue with hux | huy <;> rcases Sym2.mem_iff.mp hve with hvx | hvy
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hinter x ⟨hux ▸ huB, hvx ▸ hvC⟩)
      · exact ⟨x, hux ▸ huB, y, hvy ▸ hvC, hxy⟩
      · exact ⟨y, huy ▸ huB, x, hvx ▸ hvC, hxy.symm⟩
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hinter y ⟨huy ▸ huB, hvy ▸ hvC⟩)

/-! ### 2. Colorings and classical subset expansion -/

/-- Finite set `\mathcal{K}_{\mathbb{V}}(q)` of all vertex colorings `V → Fin q`. -/
noncomputable def vertexColorings (V : Type*) [Fintype V] (q : ℕ) : Finset (V → Fin q) :=
  (Set.toFinite (Set.univ : Set (V → Fin q))).toFinset

/-- Definitional unfolding of `vertexColorings`. -/
theorem vertexColorings_def (V : Type*) [Fintype V] (q : ℕ) :
    vertexColorings V q = (Set.toFinite (Set.univ : Set (V → Fin q))).toFinset := by rfl

/-- Every function `V → Fin q` belongs to `vertexColorings V q`. -/
@[simp] theorem mem_vertexColorings {V : Type*} [Fintype V] {q : ℕ} (σ : V → Fin q) :
    σ ∈ vertexColorings V q := by simp [vertexColorings]

/-- The number of `q`-colorings of `V` is `q ^ Fintype.card V`. -/
@[simp, grind =] theorem card_vertexColorings (V : Type*) [Fintype V] (q : ℕ) :
    (vertexColorings V q).card = q ^ Fintype.card V := by
  classical
  have heq : vertexColorings V q = Finset.univ := by ext σ; simp
  rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- Finite set `\mathcal{K}^*_{\mathbb{V}}(q)` of all proper `q`-colorings of `G`. -/
noncomputable def properColorings {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    Finset (V → Fin q) :=
  (Set.toFinite {σ : V → Fin q | ∀ ⦃x y : V⦄, G.Adj x y → σ x ≠ σ y}).toFinset

/-- Definitional unfolding of `properColorings`. -/
theorem properColorings_def {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    properColorings G q =
      (Set.toFinite {σ : V → Fin q | ∀ ⦃x y : V⦄, G.Adj x y → σ x ≠ σ y}).toFinset := by rfl

/-- Membership in `properColorings G q` holds iff adjacent vertices receive distinct colors. -/
@[simp, grind =] theorem mem_properColorings {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    {σ : V → Fin q} :
    σ ∈ properColorings G q ↔ ∀ ⦃x y : V⦄, G.Adj x y → σ x ≠ σ y :=
  (Set.toFinite _).mem_toFinset

/-- Canonical equivalence between `properColorings G q` and bundled `G.Coloring (Fin q)`. -/
noncomputable def properColoringsEquivColoring {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℕ) : properColorings G q ≃ G.Coloring (Fin q) where
  toFun σ := SimpleGraph.Coloring.mk σ.1 (fun hadj ↦ mem_properColorings.mp σ.2 hadj)
  invFun C := ⟨⇑C, mem_properColorings.mpr fun _ _ hadj ↦ C.valid hadj⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := DFunLike.ext _ _ fun _ ↦ rfl

/-- Applying `properColoringsEquivColoring` preserves vertex evaluation. -/
@[simp] theorem properColoringsEquivColoring_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℕ) (σ : properColorings G q) (v : V) :
    properColoringsEquivColoring G q σ v = σ.1 v := by rfl

/-- Applying `(properColoringsEquivColoring G q).symm` recovers the underlying coloring map. -/
@[simp] theorem properColoringsEquivColoring_symm_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) (q : ℕ) (C : G.Coloring (Fin q)) :
    ((properColoringsEquivColoring G q).symm C).1 = ⇑C := by rfl

/-- The cardinality of `properColorings G q` equals `Fintype.card (G.Coloring (Fin q))`. -/
@[simp] theorem card_properColorings_eq_card_coloring {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℕ) : (properColorings G q).card = Fintype.card (G.Coloring (Fin q)) := by
  rw [← Fintype.card_coe, Fintype.card_congr (properColoringsEquivColoring G q)]

/-- Evaluating `G.chromaticPolynomial` at `(q : ℤ)` yields `(properColorings G q).card`. -/
theorem eval_chromaticPolynomial_eq_card_properColorings {V : Type*} [Fintype V]
    (G : SimpleGraph V) (q : ℕ) :
    G.chromaticPolynomial.eval (q : ℤ) = ((properColorings G q).card : ℤ) := by
  rw [SimpleGraph.eval_chromaticPolynomial_natCast, card_properColorings_eq_card_coloring]

/-- Number `k(E)` of connected components of `spanningGraphOfEdges E` (including isolated
vertices). -/
noncomputable def numComponents {V : Type*} (E : Finset (Sym2 V)) : ℕ :=
  Nat.card (spanningGraphOfEdges E).ConnectedComponent

/-- Definitional unfolding of `numComponents`. -/
theorem numComponents_def {V : Type*} (E : Finset (Sym2 V)) :
    numComponents E = Nat.card (spanningGraphOfEdges E).ConnectedComponent := by rfl

/-- The edgeless spanning graph `(V, ∅)` has `Fintype.card V` connected components. -/
@[simp] theorem numComponents_empty {V : Type*} [Fintype V] :
    numComponents (∅ : Finset (Sym2 V)) = Fintype.card V := by
  rw [numComponents_def, spanningGraphOfEdges_empty]
  have heqv : (⊥ : SimpleGraph V).ConnectedComponent ≃ V :=
    { toFun := SimpleGraph.ConnectedComponent.lift id fun _ _ p _ ↦
        SimpleGraph.reachable_bot.mp p.reachable
      invFun := (⊥ : SimpleGraph V).connectedComponentMk
      left_inv := SimpleGraph.ConnectedComponent.ind fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card]

private def isMonoEdge {V α : Type*} (σ : V → α) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦ σ u = σ v, fun _ _ ↦ propext eq_comm⟩

@[simp] private lemma isMonoEdge_mk {V α : Type*} (σ : V → α) (u v : V) :
    isMonoEdge σ s(u, v) ↔ σ u = σ v := Iff.rfl

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (M : Finset α) :
    ∑ E ∈ M.powerset, (-1 : ℤ) ^ E.card = if M = ∅ then 1 else 0 := by
  induction M using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, ih]
    · simp only [Finset.insert_ne_empty, ↓reduceIte, Finset.sum_image
        (fun x _ y _ hxy ↦ Finset.insert_erase_invOn.2.injOn
          (fun h ↦ ha (Finset.mem_powerset.mp ‹_› h))
          (fun h ↦ ha (Finset.mem_powerset.mp ‹_› h)) hxy)]
      have hcard : ∀ E ∈ s.powerset, (-1 : ℤ) ^ (insert a E).card = -((-1 : ℤ) ^ E.card) :=
        fun E hE ↦ by
          rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hE h)), pow_succ]
          ring
      rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib, ih]
      split_ifs <;> omega
    · rw [Finset.disjoint_left]
      intro E hE₁ hE₂
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hE₂
      exact ha (Finset.mem_powerset.mp hE₁ (Finset.mem_insert_self a _))

private noncomputable def edgeConstantEquivComponentFun {V α : Type*} (E : Finset (Sym2 V)) :
    {σ : V → α // ∀ e ∈ E, isMonoEdge σ e} ≃
      ((spanningGraphOfEdges E).ConnectedComponent → α) where
  toFun σ := Quot.lift σ.1 fun _ _ hr ↦ by
    obtain ⟨p⟩ := hr
    induction p with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      exact (σ.2 s(a, b) (spanningGraphOfEdges_adj.mp hadj).1).trans ih
  invFun f := ⟨fun v ↦ f ((spanningGraphOfEdges E).connectedComponentMk v), fun e he ↦ by
    induction e with | h u v =>
      change f ((spanningGraphOfEdges E).connectedComponentMk u) =
        f ((spanningGraphOfEdges E).connectedComponentMk v)
      by_cases huv : u = v
      · rw [huv]
      · exact congrArg f (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (spanningGraphOfEdges_adj.mpr ⟨he, huv⟩))⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext (SimpleGraph.ConnectedComponent.ind fun _ ↦ rfl)

private lemma card_filter_isMonoEdge {V : Type*} [Fintype V] (E : Finset (Sym2 V)) (q : ℕ)
    [DecidablePred fun σ : V → Fin q ↦ ∀ e ∈ E, isMonoEdge σ e] :
    ((vertexColorings V q).filter (fun σ ↦ ∀ e ∈ E, isMonoEdge σ e)).card =
      q ^ numComponents E := by
  let S := (vertexColorings V q).filter fun σ ↦ ∀ e ∈ E, isMonoEdge σ e
  have heqv : S ≃ {σ : V → Fin q // ∀ e ∈ E, isMonoEdge σ e} :=
    { toFun := fun σ ↦ ⟨σ.1, (Finset.mem_filter.mp σ.2).2⟩
      invFun := fun σ ↦ ⟨σ.1, Finset.mem_filter.mpr ⟨mem_vertexColorings σ.1, σ.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  change S.card = _
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    Nat.card_congr (heqv.trans (edgeConstantEquivComponentFun E)),
    Nat.card_fun, Nat.card_fin, numComponents_def]

/-- **Classical subset expansion of proper colorings**: for every finite simple graph `G` and
`q : ℕ`, `(properColorings G q).card = ∑ E ⊆ graphEdges G, (-1) ^ E.card * q ^ numComponents E`. -/
theorem properColorings_card_eq_sum_powerset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℕ) :
    ((properColorings G q).card : ℤ) =
      ∑ E ∈ (graphEdges G).powerset, (-1 : ℤ) ^ E.card * (q : ℤ) ^ numComponents E := by
  classical
  let mono : (V → Fin q) → Finset (Sym2 V) := fun σ ↦ (graphEdges G).filter (isMonoEdge σ)
  have hproper : properColorings G q = (vertexColorings V q).filter (fun σ ↦ mono σ = ∅) := by
    ext σ
    simp only [mem_properColorings, Finset.mem_filter, mem_vertexColorings, true_and, mono,
      Finset.filter_eq_empty_iff, mem_graphEdges]
    refine ⟨fun h e he ↦ ?_, fun h x y hxy heq ↦ h (G.mem_edgeSet.mpr hxy) heq⟩
    induction e with | h x y => exact h (G.mem_edgeSet.mp he)
  rw [hproper, Finset.card_filter, Nat.cast_sum]
  have hterm : ∀ σ ∈ vertexColorings V q,
      ((if mono σ = ∅ then 1 else 0 : ℕ) : ℤ) =
        ∑ E ∈ (graphEdges G).powerset,
          if ∀ e ∈ E, isMonoEdge σ e then (-1 : ℤ) ^ E.card else 0 := fun σ _ ↦ by
    have hpow : (mono σ).powerset =
        (graphEdges G).powerset.filter (fun E ↦ ∀ e ∈ E, isMonoEdge σ e) := by
      ext E
      simp only [Finset.mem_powerset, Finset.mem_filter, mono, Finset.subset_iff]
      exact ⟨fun h ↦ ⟨fun e he ↦ (h he).1, fun e he ↦ (h he).2⟩,
        fun ⟨h₁, h₂⟩ e he ↦ ⟨h₁ he, h₂ e he⟩⟩
    have hind := sum_powerset_neg_one_pow (mono σ)
    rw [hpow, Finset.sum_filter] at hind
    refine Eq.trans ?_ hind.symm; split_ifs <;> rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    card_filter_isMonoEdge E q, Nat.cast_pow]

/-- **Classical subset expansion of the chromatic polynomial** in `\mathbb{Z}[X]`. -/
theorem chromaticPolynomial_eq_sum_powerset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.chromaticPolynomial =
      ∑ E ∈ (graphEdges G).powerset, (-1 : Polynomial ℤ) ^ E.card * X ^ numComponents E := by
  symm
  refine SimpleGraph.eq_chromaticPolynomial_of_eval_natCast fun q ↦ ?_
  rw [eval_finsetSum, ← card_properColorings_eq_card_coloring,
    properColorings_card_eq_sum_powerset]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-! ### 3. Polymers, induced subgraphs, connected spanning subgraphs, and spanning trees -/

/-- Induced simple graph `\mathbb{G}|_R` on a finite vertex subset `R : Finset V`. -/
abbrev inducedGraph {V : Type*} (G : SimpleGraph V) (R : Finset V) : SimpleGraph R :=
  G.induce (R : Set V)

/-- Adjacency in `inducedGraph G R` coincides with adjacency of underlying vertices in `G`. -/
@[grind =] theorem inducedGraph_adj {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {x y : R} : (inducedGraph G R).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- Restricting the complete graph `⊤` to `R` yields `⊤ : SimpleGraph R`. -/
theorem inducedGraph_top {V : Type*} (R : Finset V) :
    inducedGraph (⊤ : SimpleGraph V) R = ⊤ := by ext x y; exact Subtype.coe_ne_coe

/-- Monotonicity of `inducedGraph` in the ambient graph `G`. -/
theorem inducedGraph_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (R : Finset V) :
    inducedGraph G₁ R ≤ inducedGraph G₂ R := fun _ _ hadj ↦ h hadj

/-- Finite set `\mathrm{C}_{\mathbb{V}}` of **polymers** of `G`: subsets `R : Finset V` with
`(inducedGraph G R).Connected` and `2 ≤ R.card`. -/
noncomputable def polymers {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Finset V) :=
  (Set.toFinite {R : Finset V | (inducedGraph G R).Connected ∧ 2 ≤ R.card}).toFinset

/-- Definitional unfolding of `polymers`. -/
theorem polymers_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    polymers G =
      (Set.toFinite {R : Finset V | (inducedGraph G R).Connected ∧ 2 ≤ R.card}).toFinset := by rfl

/-- Membership characterization of `polymers G`. -/
@[simp, grind =] theorem mem_polymers {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Finset V} :
    R ∈ polymers G ↔ (inducedGraph G R).Connected ∧ 2 ≤ R.card :=
  (Set.toFinite _).mem_toFinset

/-- Every polymer of `G` is nonempty. -/
theorem nonempty_of_mem_polymers {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Finset V}
    (hR : R ∈ polymers G) : R.Nonempty :=
  Finset.card_pos.mp (by have := (mem_polymers.mp hR).2; omega)

/-- Finite set `\mathcal{C}_{\mathbb{G}|_R}` of connected spanning subgraphs of
`inducedGraph G R`. -/
noncomputable def connectedSpanningSubgraphs {V : Type*} (G : SimpleGraph V) (R : Finset V) :
    Finset (SimpleGraph R) :=
  have _ : Finite (SimpleGraph R) := Finite.of_injective SimpleGraph.Adj fun _ _ ↦ SimpleGraph.ext
  (Set.toFinite {g : SimpleGraph R | g ≤ inducedGraph G R ∧ g.Connected}).toFinset

/-- Definitional unfolding of `connectedSpanningSubgraphs`. -/
theorem connectedSpanningSubgraphs_def {V : Type*} (G : SimpleGraph V) (R : Finset V) :
    connectedSpanningSubgraphs G R =
      have _ : Finite (SimpleGraph R) :=
        Finite.of_injective SimpleGraph.Adj fun _ _ ↦ SimpleGraph.ext
      (Set.toFinite {g : SimpleGraph R | g ≤ inducedGraph G R ∧ g.Connected}).toFinset := by rfl

/-- Membership in `connectedSpanningSubgraphs G R` characterizes connected subgraphs
`g ≤ inducedGraph G R`. -/
@[simp, grind =] theorem mem_connectedSpanningSubgraphs {V : Type*} {G : SimpleGraph V}
    {R : Finset V} {g : SimpleGraph R} :
    g ∈ connectedSpanningSubgraphs G R ↔ g ≤ inducedGraph G R ∧ g.Connected := by
  rw [connectedSpanningSubgraphs_def, Set.Finite.mem_toFinset]; rfl

/-- On `⊤`, `connectedSpanningSubgraphs ⊤ R` consists of all connected simple graphs on `R`. -/
theorem mem_connectedSpanningSubgraphs_top {V : Type*} {R : Finset V}
    {g : SimpleGraph R} :
    g ∈ connectedSpanningSubgraphs (⊤ : SimpleGraph V) R ↔ g.Connected := by simp

/-- Finite set `\mathcal{T}_{\mathbb{G}|_R}` of spanning trees of `inducedGraph G R`. -/
noncomputable def spanningTrees {V : Type*} (G : SimpleGraph V) (R : Finset V) :
    Finset (SimpleGraph R) :=
  have _ : Finite (SimpleGraph R) := Finite.of_injective SimpleGraph.Adj fun _ _ ↦ SimpleGraph.ext
  (Set.toFinite {τ : SimpleGraph R | τ ≤ inducedGraph G R ∧ τ.IsTree}).toFinset

/-- Definitional unfolding of `spanningTrees`. -/
theorem spanningTrees_def {V : Type*} (G : SimpleGraph V) (R : Finset V) :
    spanningTrees G R =
      have _ : Finite (SimpleGraph R) :=
        Finite.of_injective SimpleGraph.Adj fun _ _ ↦ SimpleGraph.ext
      (Set.toFinite {τ : SimpleGraph R | τ ≤ inducedGraph G R ∧ τ.IsTree}).toFinset := by rfl

/-- Membership in `spanningTrees G R` characterizes spanning trees `τ ≤ inducedGraph G R`. -/
@[simp, grind =] theorem mem_spanningTrees {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {τ : SimpleGraph R} :
    τ ∈ spanningTrees G R ↔ τ ≤ inducedGraph G R ∧ τ.IsTree := by
  rw [spanningTrees_def, Set.Finite.mem_toFinset]; rfl

/-- Every spanning tree of `inducedGraph G R` belongs to `connectedSpanningSubgraphs G R`. -/
theorem spanningTrees_subset_connectedSpanningSubgraphs {V : Type*} (G : SimpleGraph V)
    (R : Finset V) : spanningTrees G R ⊆ connectedSpanningSubgraphs G R := fun _ hτ ↦
  mem_connectedSpanningSubgraphs.mpr ⟨(mem_spanningTrees.mp hτ).1,
    (mem_spanningTrees.mp hτ).2.connected⟩

/-- If `inducedGraph G R` is connected, then `spanningTrees G R` is nonempty. -/
theorem spanningTrees_nonempty_of_connected {V : Type*} {G : SimpleGraph V} {R : Finset V}
    (hconn : (inducedGraph G R).Connected) : (spanningTrees G R).Nonempty :=
  let ⟨τ, hle, htree⟩ := hconn.exists_isTree_le
  ⟨τ, mem_spanningTrees.mpr ⟨hle, htree⟩⟩

/-- Finite set `E_g` of edges of `g : SimpleGraph R` lifted to `Sym2 V`. -/
noncomputable def spannedEdges {V : Type*} {R : Finset V} (g : SimpleGraph R) :
    Finset (Sym2 V) :=
  (graphEdges g).map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩

/-- Definitional unfolding of `spannedEdges`. -/
theorem spannedEdges_def {V : Type*} {R : Finset V} (g : SimpleGraph R) :
    spannedEdges g =
      (graphEdges g).map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by rfl

/-- Membership in `spannedEdges g` holds iff the pair is lifted from `g.edgeSet`. -/
@[simp, grind =] theorem mem_spannedEdges {V : Type*} {R : Finset V} {g : SimpleGraph R}
    {e : Sym2 V} : e ∈ spannedEdges g ↔ ∃ e' ∈ g.edgeSet, Sym2.map Subtype.val e' = e := by
  simp [spannedEdges]

/-- Vertex-pair characterization of membership in `spannedEdges g`. -/
theorem mk_mem_spannedEdges {V : Type*} {R : Finset V} {g : SimpleGraph R} {u v : V} :
    s(u, v) ∈ spannedEdges g ↔ ∃ (hu : u ∈ R) (hv : v ∈ R), g.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [mem_spannedEdges]
  refine ⟨fun ⟨e', he', hmap⟩ ↦ ?_, fun ⟨hu, hv, hadj⟩ ↦
    ⟨s(⟨u, hu⟩, ⟨v, hv⟩), g.mem_edgeSet.mpr hadj, rfl⟩⟩
  induction e' with | h x y =>
    have hxy : g.Adj x y := g.mem_edgeSet.mp he'
    rw [Sym2.map_mk, Sym2.eq_iff] at hmap
    rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨x.2, y.2, hxy⟩, ⟨y.2, x.2, hxy.symm⟩]

/-- Both endpoints of any edge in `spannedEdges g` belong to `R`. -/
theorem mem_of_mem_spannedEdges {V : Type*} {R : Finset V} {g : SimpleGraph R} {e : Sym2 V}
    (he : e ∈ spannedEdges g) {v : V} (hv : v ∈ e) : v ∈ R := by
  obtain ⟨e', -, rfl⟩ := mem_spannedEdges.mp he
  induction e' with | h x y =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> [exact x.2; exact y.2]

/-- Lifting edges via `spannedEdges` preserves edge count. -/
@[simp, grind =] theorem card_spannedEdges {V : Type*} {R : Finset V} (g : SimpleGraph R) :
    (spannedEdges g).card = (graphEdges g).card := Finset.card_map _

/-- The edgeless graph on `R` has empty `spannedEdges`. -/
@[simp] theorem spannedEdges_bot {V : Type*} {R : Finset V} :
    spannedEdges (⊥ : SimpleGraph R) = ∅ := by simp [spannedEdges]

/-- Inclusion of `spannedEdges` characterizes the subgraph order on `SimpleGraph R`. -/
@[simp] theorem spannedEdges_subset_iff_le {V : Type*} {R : Finset V} {g₁ g₂ : SimpleGraph R} :
    spannedEdges g₁ ⊆ spannedEdges g₂ ↔ g₁ ≤ g₂ := by
  rw [spannedEdges_def, spannedEdges_def, Finset.map_subset_map, graphEdges_subset_iff_le]

/-- Equality of `spannedEdges` characterizes equality of graphs on `R`. -/
@[simp] theorem spannedEdges_inj {V : Type*} {R : Finset V} {g₁ g₂ : SimpleGraph R} :
    spannedEdges g₁ = spannedEdges g₂ ↔ g₁ = g₂ := by
  rw [spannedEdges_def, spannedEdges_def, Finset.map_inj, graphEdges_inj]

/-- If `g ≤ inducedGraph G R`, every lifted edge of `g` belongs to `graphEdges G`. -/
theorem spannedEdges_subset_graphEdges {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Finset V}
    {g : SimpleGraph R} (hg : g ≤ inducedGraph G R) : spannedEdges g ⊆ graphEdges G := by
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_spannedEdges.mp he
  induction e' with | h x y => exact mk_mem_graphEdges.mpr (hg (g.mem_edgeSet.mp he'))

/-- For any tree `τ : SimpleGraph R`, `(spannedEdges τ).card + 1 = R.card`. -/
theorem card_spannedEdges_add_one_of_isTree {V : Type*} {R : Finset V} {τ : SimpleGraph R}
    (hτ : τ.IsTree) : (spannedEdges τ).card + 1 = R.card := by
  rw [card_spannedEdges, card_graphEdges, Nat.card_coe_set_eq, hτ.ncard_edgeSet_add_one,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Any tree `τ : SimpleGraph R` has `R.card - 1` edges. -/
theorem card_spannedEdges_of_isTree {V : Type*} {R : Finset V} {τ : SimpleGraph R}
    (hτ : τ.IsTree) : (spannedEdges τ).card = R.card - 1 := by
  have h := card_spannedEdges_add_one_of_isTree hτ; omega

/-- Finite set of edges in `G.edgeSet` belonging to `g : SimpleGraph R`. -/
noncomputable def subgraphEdgesIn {V : Type*} [Fintype V] (G : SimpleGraph V) {R : Finset V}
    (g : SimpleGraph R) : Finset G.edgeSet :=
  (Set.toFinite {e : G.edgeSet | (e : Sym2 V) ∈ spannedEdges g}).toFinset

/-- Definitional unfolding of `subgraphEdgesIn`. -/
theorem subgraphEdgesIn_def {V : Type*} [Fintype V] (G : SimpleGraph V) {R : Finset V}
    (g : SimpleGraph R) :
    subgraphEdgesIn G g =
      (Set.toFinite {e : G.edgeSet | (e : Sym2 V) ∈ spannedEdges g}).toFinset := by rfl

/-- Membership in `subgraphEdgesIn G g` holds iff `(e : Sym2 V) ∈ spannedEdges g`. -/
@[simp, grind =] theorem mem_subgraphEdgesIn {V : Type*} [Fintype V] {G : SimpleGraph V}
    {R : Finset V} {g : SimpleGraph R} {e : G.edgeSet} :
    e ∈ subgraphEdgesIn G g ↔ (e : Sym2 V) ∈ spannedEdges g :=
  (Set.toFinite _).mem_toFinset

/-- Monotonicity of `subgraphEdgesIn G` with respect to `g₁ ≤ g₂`. -/
theorem subgraphEdgesIn_mono {V : Type*} [Fintype V] (G : SimpleGraph V) {R : Finset V}
    {g₁ g₂ : SimpleGraph R} (h : g₁ ≤ g₂) :
    subgraphEdgesIn G g₁ ⊆ subgraphEdgesIn G g₂ := fun _ he ↦
  mem_subgraphEdgesIn.mpr (spannedEdges_subset_iff_le.mpr h (mem_subgraphEdgesIn.mp he))

/-- When `g ≤ inducedGraph G R`, mapping `subgraphEdgesIn G g` by `Subtype.val` gives
`spannedEdges g`. -/
theorem map_val_subgraphEdgesIn_of_le {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Finset V}
    {g : SimpleGraph R} (hg : g ≤ inducedGraph G R) :
    (subgraphEdgesIn G g).map ⟨Subtype.val, Subtype.val_injective⟩ = spannedEdges g := by
  ext x
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_subgraphEdgesIn, Subtype.exists]
  exact ⟨fun ⟨_, _, hx, heq⟩ ↦ heq ▸ hx, fun hx ↦
    ⟨x, mem_graphEdges.mp (spannedEdges_subset_graphEdges hg hx), hx, rfl⟩⟩

/-- When `g₁ ≤ inducedGraph G R`, `subgraphEdgesIn G g₁ ⊆ subgraphEdgesIn G g₂ ↔ g₁ ≤ g₂`. -/
theorem subgraphEdgesIn_subset_iff_le {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Finset V}
    {g₁ g₂ : SimpleGraph R} (hg₁ : g₁ ≤ inducedGraph G R) :
    subgraphEdgesIn G g₁ ⊆ subgraphEdgesIn G g₂ ↔ g₁ ≤ g₂ := by
  refine ⟨fun h ↦ spannedEdges_subset_iff_le.mp fun x hx ↦ ?_, subgraphEdgesIn_mono G⟩
  have hxG : x ∈ G.edgeSet := mem_graphEdges.mp (spannedEdges_subset_graphEdges hg₁ hx)
  exact mem_subgraphEdgesIn.mp (h (mem_subgraphEdgesIn.mpr hx : (⟨x, hxG⟩ : G.edgeSet) ∈ _))

/-- On subgraphs of `inducedGraph G R`, `subgraphEdgesIn G` is injective. -/
theorem subgraphEdgesIn_inj_of_le {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Finset V}
    {g₁ g₂ : SimpleGraph R} (hg₁ : g₁ ≤ inducedGraph G R) (hg₂ : g₂ ≤ inducedGraph G R) :
    subgraphEdgesIn G g₁ = subgraphEdgesIn G g₂ ↔ g₁ = g₂ :=
  ⟨fun h ↦ le_antisymm ((subgraphEdgesIn_subset_iff_le hg₁).mp h.le)
    ((subgraphEdgesIn_subset_iff_le hg₂).mp h.ge), fun h ↦ h ▸ rfl⟩

/-- When `g ≤ inducedGraph G R`, `(subgraphEdgesIn G g).card = (spannedEdges g).card`. -/
theorem card_subgraphEdgesIn_of_le {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Finset V}
    {g : SimpleGraph R} (hg : g ≤ inducedGraph G R) :
    (subgraphEdgesIn G g).card = (spannedEdges g).card := by
  rw [← map_val_subgraphEdgesIn_of_le hg, Finset.card_map]

/-! ### 4. Forests, simple circuits, and broken circuits -/

/-- Finite set `\mathcal{F}_{\mathbb{G}}` of **forests** in `G`: subsets `F ⊆ graphEdges G`
whose nontrivial connected components (`2 ≤ Nat.card c.supp`) in `(V, F)` are trees. -/
noncomputable def forests {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) :=
  (Set.toFinite {F : Finset (Sym2 V) | F ⊆ graphEdges G ∧
    ∀ c : (spanningGraphOfEdges F).ConnectedComponent,
      2 ≤ Nat.card c.supp → c.toSimpleGraph.IsTree}).toFinset

/-- Definitional unfolding of `forests`. -/
theorem forests_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    forests G =
      (Set.toFinite {F : Finset (Sym2 V) | F ⊆ graphEdges G ∧
        ∀ c : (spanningGraphOfEdges F).ConnectedComponent,
          2 ≤ Nat.card c.supp → c.toSimpleGraph.IsTree}).toFinset := by rfl

/-- Membership characterization of `forests G`. -/
@[simp, grind =] theorem mem_forests {V : Type*} [Fintype V] {G : SimpleGraph V}
    {F : Finset (Sym2 V)} :
    F ∈ forests G ↔
      F ⊆ graphEdges G ∧
        ∀ c : (spanningGraphOfEdges F).ConnectedComponent,
          2 ≤ Nat.card c.supp → c.toSimpleGraph.IsTree :=
  (Set.toFinite _).mem_toFinset

/-- The empty edge set belongs to `forests G`. -/
theorem empty_mem_forests {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∅ ∈ forests G := by
  rw [mem_forests]
  refine ⟨Finset.empty_subset _, ?_⟩
  rw [spanningGraphOfEdges_empty]
  refine SimpleGraph.ConnectedComponent.ind fun v hcard ↦ ?_
  have hsupp : ((⊥ : SimpleGraph V).connectedComponentMk v).supp = {v} := by ext x; simp [eq_comm]
  rw [hsupp, Nat.card_coe_set_eq, Set.ncard_singleton] at hcard; omega

private lemma support_induce_walk {V : Type*} {H : SimpleGraph V} {s : Set V} :
    ∀ {u v : V} (p : H.Walk u v) (hp : ∀ x ∈ p.support, x ∈ s),
      (p.induce s hp).support.map Subtype.val = p.support
  | _, _, .nil, _ => rfl
  | _, _, .cons hadj q, hp => by
      simp only [SimpleGraph.Walk.induce_cons, SimpleGraph.Walk.support_cons, List.map_cons]
      exact congrArg _ (support_induce_walk q fun x hx ↦
        hp x (SimpleGraph.Walk.support_subset_support_cons q hadj hx))

private lemma edges_induce_walk {V : Type*} {H : SimpleGraph V} {s : Set V} :
    ∀ {u v : V} (p : H.Walk u v) (hp : ∀ x ∈ p.support, x ∈ s),
      (p.induce s hp).edges.map (Sym2.map Subtype.val) = p.edges
  | _, _, .nil, _ => rfl
  | _, _, .cons hadj q, hp => by
      simp only [SimpleGraph.Walk.induce_cons, SimpleGraph.Walk.edges_cons, List.map_cons,
        Sym2.map_mk]
      exact congrArg _ (edges_induce_walk q fun x hx ↦
        hp x (SimpleGraph.Walk.support_subset_support_cons q hadj hx))

/-- `F ∈ forests G` holds iff `F ⊆ graphEdges G` and `spanningGraphOfEdges F` is acyclic. -/
theorem mem_forests_iff_isAcyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    {F : Finset (Sym2 V)} :
    F ∈ forests G ↔ F ⊆ graphEdges G ∧ (spanningGraphOfEdges F).IsAcyclic := by
  rw [mem_forests]
  refine and_congr_right fun _ ↦ ⟨fun hcomp v p hp ↦ ?_, fun hacyc c _ ↦
    hacyc.isTree_connectedComponent c⟩
  classical
  let H := spanningGraphOfEdges F
  let c : H.ConnectedComponent := H.connectedComponentMk v
  have hp_mem : ∀ x ∈ p.support, x ∈ c.supp := fun x hx ↦
    SimpleGraph.ConnectedComponent.sound (p.reachable_of_mem_support p.start_mem_support hx).symm
  have hadj : H.Adj v p.snd := p.adj_snd hp.not_nil
  have hv_mem : v ∈ c.supp := rfl
  have hsnd_mem : p.snd ∈ c.supp :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm
  have hc_card : 2 ≤ Nat.card c.supp := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨⟨v, hv_mem⟩, ⟨p.snd, hsnd_mem⟩,
      Subtype.coe_ne_coe.mp hadj.ne⟩
  let q : c.toSimpleGraph.Walk ⟨v, hv_mem⟩ ⟨v, hv_mem⟩ := p.induce c.supp hp_mem
  have hed : q.edges.map (Sym2.map Subtype.val) = p.edges := edges_induce_walk p hp_mem
  have hsup : q.support.map Subtype.val = p.support := support_induce_walk p hp_mem
  have hq_cyc : q.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    refine ⟨List.Nodup.of_map (Sym2.map Subtype.val) (hed.symm ▸ hp.edges_nodup), ?_, ?_⟩
    · intro hq_nil
      rw [hq_nil, SimpleGraph.Walk.edges_nil, List.map_nil] at hed
      exact hp.not_nil (SimpleGraph.Walk.edges_eq_nil.mp hed.symm)
    · have htail : q.support.tail.map Subtype.val = p.support.tail :=
        List.map_tail.trans (congrArg List.tail hsup)
      exact List.Nodup.of_map Subtype.val (htail.symm ▸ hp.support_nodup)
  exact (hcomp c hc_card).isAcyclic q hq_cyc

/-- Every forest `F ∈ forests G` satisfies `F.card + numComponents F = Fintype.card V`. -/
theorem card_add_numComponents_of_mem_forests {V : Type*} [Fintype V] {G : SimpleGraph V}
    {F : Finset (Sym2 V)} (hF : F ∈ forests G) :
    F.card + numComponents F = Fintype.card V := by
  obtain ⟨hsub, hacyc⟩ := mem_forests_iff_isAcyclic.mp hF
  have hrel := hacyc.ncard_edgeSet_add_card_connectedComponent
  rw [← Nat.card_coe_set_eq, ← card_graphEdges, graphEdges_spanningGraphOfEdges hsub,
    ← numComponents_def, Nat.card_eq_fintype_card] at hrel
  exact hrel

/-- Every forest `F ∈ forests G` has at most `Fintype.card V` edges. -/
theorem card_le_card_of_mem_forests {V : Type*} [Fintype V] {G : SimpleGraph V}
    {F : Finset (Sym2 V)} (hF : F ∈ forests G) : F.card ≤ Fintype.card V := by
  have h := card_add_numComponents_of_mem_forests hF; omega

/-- A subset `C : Finset (Sym2 V)` is a **simple circuit** of `G` if `C` is the edge set of a
simple cycle walk `w` in `G`. -/
def IsSimpleCircuit {V : Type*} (G : SimpleGraph V) (C : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ ∀ e, e ∈ C ↔ e ∈ w.edges

/-- Definitional characterization of `IsSimpleCircuit G C`. -/
theorem isSimpleCircuit_iff {V : Type*} {G : SimpleGraph V} {C : Finset (Sym2 V)} :
    IsSimpleCircuit G C ↔ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ ∀ e, e ∈ C ↔ e ∈ w.edges := by
  rfl

/-- Every edge of a simple circuit of `G` belongs to `G.edgeSet`. -/
theorem IsSimpleCircuit.subset_edgeSet {V : Type*} {G : SimpleGraph V} {C : Finset (Sym2 V)}
    (hC : IsSimpleCircuit G C) : (C : Set (Sym2 V)) ⊆ G.edgeSet := by
  obtain ⟨_, w, _, hwC⟩ := hC; exact fun e he ↦ w.edges_subset_edgeSet ((hwC e).mp he)

/-- Every simple circuit of `G` on a finite vertex type is a subset of `graphEdges G`. -/
theorem IsSimpleCircuit.subset_graphEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    {C : Finset (Sym2 V)} (hC : IsSimpleCircuit G C) : C ⊆ graphEdges G :=
  fun _ he ↦ mem_graphEdges.mpr (hC.subset_edgeSet he)

/-- Every simple circuit has at least `3` edges. -/
theorem IsSimpleCircuit.three_le_card {V : Type*} {G : SimpleGraph V} {C : Finset (Sym2 V)}
    (hC : IsSimpleCircuit G C) : 3 ≤ C.card := by
  classical
  obtain ⟨_, w, hw, hwC⟩ := hC
  have heq : C = w.edges.toFinset := by ext e; simp [hwC]
  rw [heq, List.toFinset_card_of_nodup hw.edges_nodup, SimpleGraph.Walk.length_edges]
  exact hw.three_le_length

/-- Every simple circuit is nonempty. -/
theorem IsSimpleCircuit.nonempty {V : Type*} {G : SimpleGraph V} {C : Finset (Sym2 V)}
    (hC : IsSimpleCircuit G C) : C.Nonempty :=
  Finset.card_pos.mp (by have := hC.three_le_card; omega)

/-- Relative to `ord : LinearOrder G.edgeSet`, `B : Finset (Sym2 V)` is a **broken circuit** of
`G` if `B = C \ {e}` for some simple circuit `C` of `G` and its `ord`-maximum edge `e`. -/
def IsBrokenCircuit {V : Type*} (G : SimpleGraph V) [ord : LinearOrder G.edgeSet]
    (B : Finset (Sym2 V)) : Prop :=
  ∃ C : Finset (Sym2 V), IsSimpleCircuit G C ∧
    ∃ e : G.edgeSet, (e : Sym2 V) ∈ C ∧
      (∀ e' : G.edgeSet, (e' : Sym2 V) ∈ C → @LE.le G.edgeSet ord.toLE e' e) ∧
      ∀ x, x ∈ B ↔ x ∈ C ∧ x ≠ (e : Sym2 V)

/-- Definitional characterization of `IsBrokenCircuit G B`. -/
theorem isBrokenCircuit_iff {V : Type*} (G : SimpleGraph V) [ord : LinearOrder G.edgeSet]
    {B : Finset (Sym2 V)} :
    IsBrokenCircuit G B ↔
      ∃ C : Finset (Sym2 V), IsSimpleCircuit G C ∧
        ∃ e : G.edgeSet, (e : Sym2 V) ∈ C ∧
          (∀ e' : G.edgeSet, (e' : Sym2 V) ∈ C → @LE.le G.edgeSet ord.toLE e' e) ∧
          ∀ x, x ∈ B ↔ x ∈ C ∧ x ≠ (e : Sym2 V) := by rfl

/-- Every edge of a broken circuit belongs to `G.edgeSet`. -/
theorem IsBrokenCircuit.subset_edgeSet {V : Type*} (G : SimpleGraph V) [LinearOrder G.edgeSet]
    {B : Finset (Sym2 V)} (hB : IsBrokenCircuit G B) : (B : Set (Sym2 V)) ⊆ G.edgeSet := by
  obtain ⟨C, hC, _, _, _, hBC⟩ := hB; exact fun x hx ↦ hC.subset_edgeSet ((hBC x).mp hx).1

/-- Every broken circuit of `G` on a finite vertex type is a subset of `graphEdges G`. -/
theorem IsBrokenCircuit.subset_graphEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] {B : Finset (Sym2 V)} (hB : IsBrokenCircuit G B) :
    B ⊆ graphEdges G := fun _ hx ↦ mem_graphEdges.mpr (hB.subset_edgeSet G hx)

/-- Every broken circuit has at least `2` edges. -/
theorem IsBrokenCircuit.two_le_card {V : Type*} (G : SimpleGraph V) [LinearOrder G.edgeSet]
    {B : Finset (Sym2 V)} (hB : IsBrokenCircuit G B) : 2 ≤ B.card := by
  classical
  obtain ⟨C, hC, e, heC, _, hBC⟩ := hB
  have heq : B = C.erase (e : Sym2 V) := by ext x; rw [Finset.mem_erase, and_comm, hBC]
  have hcard := hC.three_le_card
  rw [heq, Finset.card_erase_of_mem heC]; omega

/-- Every broken circuit is nonempty. -/
theorem IsBrokenCircuit.nonempty {V : Type*} (G : SimpleGraph V) [LinearOrder G.edgeSet]
    {B : Finset (Sym2 V)} (hB : IsBrokenCircuit G B) : B.Nonempty :=
  Finset.card_pos.mp (by have := hB.two_le_card G; omega)

/-- Finite set `\mathcal{F}^*_{\mathbb{G}}` of **broken-circuit-free forests** of `G`. -/
noncomputable def brokenCircuitFreeForests {V : Type*} [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] : Finset (Finset (Sym2 V)) :=
  (Set.toFinite {F : Finset (Sym2 V) |
    F ∈ forests G ∧ ¬ ∃ B, IsBrokenCircuit G B ∧ B ⊆ F}).toFinset

/-- Definitional unfolding of `brokenCircuitFreeForests`. -/
theorem brokenCircuitFreeForests_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] :
    brokenCircuitFreeForests G =
      (Set.toFinite {F : Finset (Sym2 V) |
        F ∈ forests G ∧ ¬ ∃ B, IsBrokenCircuit G B ∧ B ⊆ F}).toFinset := by rfl

/-- Membership characterization of `brokenCircuitFreeForests G`. -/
@[simp, grind =] theorem mem_brokenCircuitFreeForests {V : Type*} [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] {F : Finset (Sym2 V)} :
    F ∈ brokenCircuitFreeForests G ↔
      F ∈ forests G ∧ ¬ ∃ B, IsBrokenCircuit G B ∧ B ⊆ F :=
  (Set.toFinite _).mem_toFinset

/-- Every broken-circuit-free forest belongs to `forests G`. -/
theorem brokenCircuitFreeForests_subset_forests {V : Type*} [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] : brokenCircuitFreeForests G ⊆ forests G :=
  fun _ hF ↦ ((mem_brokenCircuitFreeForests G).mp hF).1

/-- The empty edge set is a broken-circuit-free forest of `G`. -/
theorem empty_mem_brokenCircuitFreeForests {V : Type*} [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] : ∅ ∈ brokenCircuitFreeForests G :=
  (mem_brokenCircuitFreeForests G).mpr ⟨empty_mem_forests G,
    fun ⟨_, hB, hBempty⟩ ↦ Finset.not_nonempty_empty ((hB.nonempty G).mono hBempty)⟩

/-- `F ∈ brokenCircuitFreeForests G` holds iff `F ⊆ graphEdges G` and `F` contains no broken
circuit of `G`. -/
theorem mem_brokenCircuitFreeForests_iff_subset_and_no_brokenCircuit {V : Type*} [Fintype V]
    (G : SimpleGraph V) [ord : LinearOrder G.edgeSet] {F : Finset (Sym2 V)} :
    F ∈ brokenCircuitFreeForests G ↔
      F ⊆ graphEdges G ∧ ¬ ∃ B, IsBrokenCircuit G B ∧ B ⊆ F := by
  rw [mem_brokenCircuitFreeForests G, mem_forests_iff_isAcyclic]
  refine ⟨fun ⟨⟨hsub, _⟩, hno⟩ ↦ ⟨hsub, hno⟩, fun ⟨hsub, hno⟩ ↦ ⟨⟨hsub, ?_⟩, hno⟩⟩
  classical
  intro v p hp
  let w : G.Walk v v := p.map (SimpleGraph.Hom.ofLE (spanningGraphOfEdges_le_of_subset hsub))
  have hw_cyc : w.IsCycle := hp.map Function.injective_id
  have hw_edges : w.edges = p.edges := by simp [w, SimpleGraph.Walk.edges_map]
  let C : Finset (Sym2 V) := w.edges.toFinset
  have hC : IsSimpleCircuit G C := ⟨v, w, hw_cyc, fun _ ↦ List.mem_toFinset⟩
  have hCF : C ⊆ F := fun x hx ↦ by
    have hxedge := p.edges_subset_edgeSet (hw_edges ▸ List.mem_toFinset.mp hx)
    induction x with | h a b =>
      exact (spanningGraphOfEdges_adj.mp ((spanningGraphOfEdges F).mem_edgeSet.mp hxedge)).1
  let C' : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ C
  have hC'_ne : C'.Nonempty :=
    let ⟨x, hx⟩ := hC.nonempty
    ⟨⟨x, hC.subset_edgeSet hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  let e : G.edgeSet := C'.max' hC'_ne
  have heC : (e : Sym2 V) ∈ C := (Finset.mem_filter.mp (Finset.max'_mem C' hC'_ne)).2
  have hemax : ∀ e' : G.edgeSet, (e' : Sym2 V) ∈ C → @LE.le G.edgeSet ord.toLE e' e :=
    fun e' he' ↦ Finset.le_max' C' e' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩)
  refine hno ⟨C.erase (e : Sym2 V), ⟨C, hC, e, heC, hemax, fun x ↦ ?_⟩,
    (Finset.erase_subset _ _).trans hCF⟩
  rw [Finset.mem_erase, and_comm]

/-! ### 5. Partition schemes, component-tree decomposition of forests, and scheme-free forests -/

/-- Boolean interval `[\tau, \mathrm{m}_R(\tau)]` in `connectedSpanningSubgraphs G R`. -/
noncomputable def schemeInterval {V : Type*} (G : SimpleGraph V) (R : Finset V)
    (τ mτ : SimpleGraph R) : Finset (SimpleGraph R) :=
  have _ : Finite (SimpleGraph R) := Finite.of_injective SimpleGraph.Adj fun _ _ ↦ SimpleGraph.ext
  (Set.toFinite {g : SimpleGraph R |
    g ∈ connectedSpanningSubgraphs G R ∧ τ ≤ g ∧ g ≤ mτ}).toFinset

/-- Definitional unfolding of `schemeInterval`. -/
theorem schemeInterval_def {V : Type*} (G : SimpleGraph V) (R : Finset V)
    (τ mτ : SimpleGraph R) :
    schemeInterval G R τ mτ =
      have _ : Finite (SimpleGraph R) :=
        Finite.of_injective SimpleGraph.Adj fun _ _ ↦ SimpleGraph.ext
      (Set.toFinite {g : SimpleGraph R |
        g ∈ connectedSpanningSubgraphs G R ∧ τ ≤ g ∧ g ≤ mτ}).toFinset := by rfl

/-- Membership characterization of `schemeInterval G R τ mτ`. -/
@[simp, grind =] theorem mem_schemeInterval {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {τ mτ g : SimpleGraph R} :
    g ∈ schemeInterval G R τ mτ ↔
      g ∈ connectedSpanningSubgraphs G R ∧ τ ≤ g ∧ g ≤ mτ := by
  rw [schemeInterval_def, Set.Finite.mem_toFinset]; rfl

/-- When `τ ∈ spanningTrees G R` and `mτ ∈ connectedSpanningSubgraphs G R`, membership in
`schemeInterval G R τ mτ` simplifies to `τ ≤ g ∧ g ≤ mτ`. -/
theorem mem_schemeInterval_iff_le {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {τ mτ g : SimpleGraph R} (hτ : τ ∈ spanningTrees G R)
    (hmτ : mτ ∈ connectedSpanningSubgraphs G R) :
    g ∈ schemeInterval G R τ mτ ↔ τ ≤ g ∧ g ≤ mτ := by
  rw [mem_schemeInterval]
  exact ⟨fun h ↦ h.2, fun ⟨h₁, h₂⟩ ↦ ⟨mem_connectedSpanningSubgraphs.mpr
    ⟨h₂.trans (mem_connectedSpanningSubgraphs.mp hmτ).1,
      (mem_spanningTrees.mp hτ).2.connected.mono h₁⟩, h₁, h₂⟩⟩

/-- A **local partition scheme** `\mathrm{m}_R` in `\mathbb{G}|_R`, partitioning
`connectedSpanningSubgraphs G R` into pairwise disjoint intervals `[\tau, \mathrm{m}_R(\tau)]`. -/
@[ext]
structure LocalPartitionScheme {V : Type*} (G : SimpleGraph V) (R : Finset V) where
  /-- Assignment of an upper-bound connected spanning subgraph `\mathrm{m}_R(\tau)` to `τ`. -/
  toFun : spanningTrees G R → connectedSpanningSubgraphs G R
  /-- Every spanning tree is contained in its assigned connected spanning subgraph. -/
  tree_le : ∀ τ : spanningTrees G R, (τ : SimpleGraph R) ≤ (toFun τ : SimpleGraph R)
  /-- Distinct spanning trees determine disjoint Boolean subgraph intervals. -/
  pairwiseDisjoint_interval :
    (Set.univ : Set (spanningTrees G R)).PairwiseDisjoint
      (fun τ ↦ schemeInterval G R τ.1 (toFun τ).1)
  /-- Every connected spanning subgraph lies in the interval of some spanning tree. -/
  exists_mem_interval :
    ∀ g ∈ connectedSpanningSubgraphs G R,
      ∃ τ : spanningTrees G R, g ∈ schemeInterval G R τ.1 (toFun τ).1

namespace LocalPartitionScheme

/-- Coercion of `LocalPartitionScheme G R` to a function. -/
instance {V : Type*} {G : SimpleGraph V} {R : Finset V} :
    CoeFun (LocalPartitionScheme G R)
      (fun _ ↦ spanningTrees G R → connectedSpanningSubgraphs G R) :=
  ⟨LocalPartitionScheme.toFun⟩

/-- Every spanning tree `τ` belongs to `schemeInterval G R τ.1 (m τ).1`. -/
theorem self_mem_schemeInterval {V : Type*} {G : SimpleGraph V} {R : Finset V}
    (m : LocalPartitionScheme G R) (τ : spanningTrees G R) :
    τ.1 ∈ schemeInterval G R τ.1 (m τ).1 :=
  (mem_schemeInterval_iff_le τ.2 (m τ).2).mpr ⟨le_rfl, m.tree_le τ⟩

/-- Every upper graph `(m τ).1` belongs to `schemeInterval G R τ.1 (m τ).1`. -/
theorem apply_mem_schemeInterval {V : Type*} {G : SimpleGraph V} {R : Finset V}
    (m : LocalPartitionScheme G R) (τ : spanningTrees G R) :
    (m τ).1 ∈ schemeInterval G R τ.1 (m τ).1 :=
  (mem_schemeInterval_iff_le τ.2 (m τ).2).mpr ⟨m.tree_le τ, le_rfl⟩

/-- Every `g ∈ connectedSpanningSubgraphs G R` belongs to `schemeInterval G R τ.1 (m τ).1` for a
unique spanning tree `τ`. -/
theorem existsUnique_mem_schemeInterval {V : Type*} {G : SimpleGraph V} {R : Finset V}
    (m : LocalPartitionScheme G R) {g : SimpleGraph R}
    (hg : g ∈ connectedSpanningSubgraphs G R) :
    ∃! τ : spanningTrees G R, g ∈ schemeInterval G R τ.1 (m τ).1 := by
  obtain ⟨τ, hτ⟩ := m.exists_mem_interval g hg
  refine ⟨τ, hτ, fun τ' hτ' ↦ by_contra fun hne ↦ ?_⟩
  exact Finset.disjoint_left.mp
    (m.pairwiseDisjoint_interval (Set.mem_univ τ') (Set.mem_univ τ) hne) hτ' hτ

/-- `Finset.biUnion` formulation of the interval partition identity for `m`. -/
theorem biUnion_interval_eq {V : Type*} {G : SimpleGraph V} {R : Finset V}
    [DecidableEq (SimpleGraph R)] (m : LocalPartitionScheme G R) :
    Finset.univ.biUnion (fun τ : spanningTrees G R ↦ schemeInterval G R τ.1 (m τ).1) =
      connectedSpanningSubgraphs G R := by
  ext g
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hτ⟩ ↦ (mem_schemeInterval.mp hτ).1, m.exists_mem_interval g⟩

/-- Reindexing any sum over `connectedSpanningSubgraphs G R` along the disjoint intervals of `m`.
-/
theorem sum_connectedSpanningSubgraphs {V M : Type*} [AddCommMonoid M] {G : SimpleGraph V}
    {R : Finset V} (m : LocalPartitionScheme G R) (f : SimpleGraph R → M) :
    ∑ g ∈ connectedSpanningSubgraphs G R, f g =
      ∑ τ : spanningTrees G R, ∑ g ∈ schemeInterval G R τ.1 (m τ).1, f g := by
  classical
  conv_lhs => rw [← m.biUnion_interval_eq]
  exact Finset.sum_biUnion fun τ₁ _ τ₂ _ hne ↦
    m.pairwiseDisjoint_interval (Set.mem_univ τ₁) (Set.mem_univ τ₂) hne

/-- Construct a `LocalPartitionScheme G R` from unique interval membership. -/
def ofExistsUnique {V : Type*} {G : SimpleGraph V} {R : Finset V}
    (toFun : spanningTrees G R → connectedSpanningSubgraphs G R)
    (tree_le : ∀ τ : spanningTrees G R, (τ : SimpleGraph R) ≤ (toFun τ : SimpleGraph R))
    (hexistsUnique : ∀ g ∈ connectedSpanningSubgraphs G R,
      ∃! τ : spanningTrees G R, τ.1 ≤ g ∧ g ≤ (toFun τ).1) :
    LocalPartitionScheme G R where
  toFun := toFun
  tree_le := tree_le
  pairwiseDisjoint_interval := by
    intro τ₁ _ τ₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro g hg₁ hg₂
    exact hne ((hexistsUnique g (mem_schemeInterval.mp hg₁).1).unique
      ((mem_schemeInterval_iff_le τ₁.2 (toFun τ₁).2).mp hg₁)
      ((mem_schemeInterval_iff_le τ₂.2 (toFun τ₂).2).mp hg₂))
  exists_mem_interval g hg :=
    let ⟨τ, hτ, _⟩ := hexistsUnique g hg
    ⟨τ, (mem_schemeInterval_iff_le τ.2 (toFun τ).2).mpr hτ⟩

/-- Evaluating `LocalPartitionScheme.ofExistsUnique` returns `toFun`. -/
@[simp] theorem ofExistsUnique_apply {V : Type*} {G : SimpleGraph V} {R : Finset V}
    (toFun : spanningTrees G R → connectedSpanningSubgraphs G R)
    (tree_le : ∀ τ : spanningTrees G R, (τ : SimpleGraph R) ≤ (toFun τ : SimpleGraph R))
    (hexistsUnique : ∀ g ∈ connectedSpanningSubgraphs G R,
      ∃! τ : spanningTrees G R, τ.1 ≤ g ∧ g ≤ (toFun τ).1)
    (τ : spanningTrees G R) :
    ofExistsUnique toFun tree_le hexistsUnique τ = toFun τ := by rfl

end LocalPartitionScheme

/-- A **partition scheme** `\mathbf{m} = \{\mathrm{m}_R\}_{R \in \mathrm{C}_{\mathbb{V}}}` in
`G`: a family of local partition schemes indexed by `R : polymers G`. -/
@[ext]
structure PartitionScheme {V : Type*} [Fintype V] (G : SimpleGraph V) where
  /-- Local partition scheme `\mathrm{m}_R` assigned to each polymer `R : polymers G`. -/
  localScheme : ∀ R : polymers G, LocalPartitionScheme G R.1

namespace PartitionScheme

/-- Coercion of `PartitionScheme G` to its dependent family of local partition schemes. -/
instance {V : Type*} [Fintype V] {G : SimpleGraph V} :
    CoeFun (PartitionScheme G) (fun _ ↦ ∀ R : polymers G, LocalPartitionScheme G R.1) :=
  ⟨PartitionScheme.localScheme⟩

end PartitionScheme

/-- Canonical identity partition scheme on any acyclic graph `G` (`G.IsAcyclic`). -/
noncomputable def acyclicPartitionScheme {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) : PartitionScheme G where
  localScheme R :=
    LocalPartitionScheme.ofExistsUnique
      (fun τ ↦ ⟨τ.1, spanningTrees_subset_connectedSpanningSubgraphs G R.1 τ.2⟩)
      (fun _ ↦ le_rfl)
      (fun g hg ↦ by
        obtain ⟨hgle, hgconn⟩ := mem_connectedSpanningSubgraphs.mp hg
        have hRtree : (inducedGraph G R.1).IsTree :=
          ⟨(mem_polymers.mp R.2).1, hG.induce (R.1 : Set V)⟩
        have hmin := SimpleGraph.isTree_iff_minimal_connected.mp hRtree
        have hgeq : g = inducedGraph G R.1 := le_antisymm hgle (hmin.2 hgconn hgle)
        subst hgeq
        refine ⟨⟨inducedGraph G R.1, mem_spanningTrees.mpr ⟨le_rfl, hRtree⟩⟩,
          ⟨le_rfl, le_rfl⟩, ?_⟩
        rintro ⟨τ, _⟩ ⟨h₁, h₂⟩
        exact Subtype.ext (le_antisymm h₁ h₂))

/-- Evaluating `acyclicPartitionScheme hG` on any polymer tree returns the tree itself. -/
@[simp] theorem acyclicPartitionScheme_apply {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (R : polymers G) (τ : spanningTrees G R.1) :
    ((acyclicPartitionScheme hG R) τ).1 = τ.1 := by rfl

/-- Finite set of vertex supports `R : Finset V` with `2 ≤ R.card` of nontrivial connected
components of `spanningGraphOfEdges F`. -/
noncomputable def nontrivialComponentSets {V : Type*} [Fintype V]
    (F : Finset (Sym2 V)) : Finset (Finset V) :=
  (Set.toFinite {R : Finset V | 2 ≤ R.card ∧
    ∃ c : (spanningGraphOfEdges F).ConnectedComponent, (R : Set V) = c.supp}).toFinset

/-- Definitional unfolding of `nontrivialComponentSets`. -/
theorem nontrivialComponentSets_def {V : Type*} [Fintype V] (F : Finset (Sym2 V)) :
    nontrivialComponentSets F =
      (Set.toFinite {R : Finset V | 2 ≤ R.card ∧
        ∃ c : (spanningGraphOfEdges F).ConnectedComponent,
          (R : Set V) = c.supp}).toFinset := by rfl

/-- Membership characterization of `nontrivialComponentSets F`. -/
@[simp, grind =] theorem mem_nontrivialComponentSets {V : Type*} [Fintype V]
    {F : Finset (Sym2 V)} {R : Finset V} :
    R ∈ nontrivialComponentSets F ↔
      2 ≤ R.card ∧
        ∃ c : (spanningGraphOfEdges F).ConnectedComponent, (R : Set V) = c.supp :=
  (Set.toFinite _).mem_toFinset

private def inducedGraphIsoComponent {V : Type*} {H : SimpleGraph V} {R : Finset V}
    {c : H.ConnectedComponent} (hRc : (R : Set V) = c.supp) :
    inducedGraph H R ≃g c.toSimpleGraph where
  toFun x := ⟨x.1, by change x.1 ∈ c.supp; rw [← hRc]; exact x.2⟩
  invFun y := ⟨y.1, by rw [← Finset.mem_coe, hRc]; exact y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- For any forest `F ∈ forests G`, `nontrivialComponentSets F ⊆ polymers G`. -/
theorem nontrivialComponentSets_subset_polymers {V : Type*} [Fintype V] {G : SimpleGraph V}
    {F : Finset (Sym2 V)} (hF : F ∈ forests G) :
    nontrivialComponentSets F ⊆ polymers G := by
  intro R hR
  obtain ⟨hcard, c, hRc⟩ := mem_nontrivialComponentSets.mp hR
  have hconnH : (inducedGraph (spanningGraphOfEdges F) R).Connected :=
    (inducedGraphIsoComponent hRc).connected_iff.mpr c.connected_toSimpleGraph
  exact mem_polymers.mpr ⟨hconnH.mono
    (inducedGraph_mono (spanningGraphOfEdges_le_of_subset (mem_forests.mp hF).1) R), hcard⟩

/-- Distinct nontrivial component sets of `spanningGraphOfEdges F` are pairwise disjoint. -/
theorem pairwiseDisjoint_nontrivialComponentSets {V : Type*} [Fintype V]
    (F : Finset (Sym2 V)) :
    (nontrivialComponentSets F : Set (Finset V)).PairwiseDisjoint id := by
  intro R₁ hR₁ R₂ hR₂ hne
  obtain ⟨_, c₁, hc₁⟩ := mem_nontrivialComponentSets.mp hR₁
  obtain ⟨_, c₂, hc₂⟩ := mem_nontrivialComponentSets.mp hR₂
  have hcne : c₁ ≠ c₂ := fun h ↦ hne (Finset.coe_inj.mp (hc₁.trans (h ▸ hc₂.symm)))
  exact Finset.disjoint_coe.mp (hc₁.symm ▸ hc₂.symm ▸
    SimpleGraph.pairwise_disjoint_supp_connectedComponent (spanningGraphOfEdges F) hcne)

/-- The empty edge set has no nontrivial connected components. -/
@[simp] theorem nontrivialComponentSets_empty {V : Type*} [Fintype V] :
    nontrivialComponentSets (∅ : Finset (Sym2 V)) = ∅ := by
  ext R
  simp only [mem_nontrivialComponentSets, Finset.notMem_empty, iff_false, not_and, not_exists]
  intro hcard c hRc
  refine SimpleGraph.ConnectedComponent.ind (fun v hc ↦ ?_) c hRc
  rw [spanningGraphOfEdges_empty] at hc
  have hsupp : ((⊥ : SimpleGraph V).connectedComponentMk v).supp = {v} := by ext x; simp [eq_comm]
  have hRcard : R.card = 1 := by rw [← Set.ncard_coe_finset, hc, hsupp, Set.ncard_singleton]
  omega

/-- For `F ⊆ graphEdges G`, `nontrivialComponentSets F = ∅ ↔ F = ∅`. -/
theorem nontrivialComponentSets_eq_empty_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {F : Finset (Sym2 V)} (hF : F ⊆ graphEdges G) :
    nontrivialComponentSets F = ∅ ↔ F = ∅ := by
  refine ⟨fun hempty ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ nontrivialComponentSets_empty⟩
  obtain ⟨e, heF⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  induction e with | h u v =>
    have huvG : G.Adj u v := mk_mem_graphEdges.mp (hF heF)
    have huvF : (spanningGraphOfEdges F).Adj u v := spanningGraphOfEdges_adj.mpr ⟨heF, huvG.ne⟩
    let c := (spanningGraphOfEdges F).connectedComponentMk u
    let R := (Set.toFinite c.supp).toFinset
    have huR : u ∈ R := (Set.toFinite c.supp).mem_toFinset.mpr rfl
    have hvR : v ∈ R := (Set.toFinite c.supp).mem_toFinset.mpr
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huvF.symm)
    have hmem : R ∈ nontrivialComponentSets F := mem_nontrivialComponentSets.mpr
      ⟨Finset.one_lt_card.mpr ⟨u, huR, v, hvR, huvG.ne⟩, c, (Set.toFinite c.supp).coe_toFinset⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty R hmem

/-- For `F ∈ forests G` and `R ∈ nontrivialComponentSets F`,
`inducedGraph (spanningGraphOfEdges F) R` belongs to `spanningTrees G R`. -/
theorem inducedGraph_mem_spanningTrees_of_mem_nontrivialComponentSets {V : Type*} [Fintype V]
    {G : SimpleGraph V} {F : Finset (Sym2 V)} (hF : F ∈ forests G) {R : Finset V}
    (hR : R ∈ nontrivialComponentSets F) :
    inducedGraph (spanningGraphOfEdges F) R ∈ spanningTrees G R := by
  obtain ⟨hsub, hcomp⟩ := mem_forests.mp hF
  obtain ⟨hcard, c, hRc⟩ := mem_nontrivialComponentSets.mp hR
  have hc_card : 2 ≤ Nat.card c.supp := by
    rw [Nat.card_coe_set_eq, ← hRc, Set.ncard_coe_finset]; exact hcard
  exact mem_spanningTrees.mpr
    ⟨inducedGraph_mono (spanningGraphOfEdges_le_of_subset hsub) R,
      (inducedGraphIsoComponent hRc).isTree_iff.mpr (hcomp c hc_card)⟩

private lemma pairwiseDisjoint_spannedEdges {V : Type*} {S : Finset (Finset V)}
    (hdisj : (S : Set (Finset V)).PairwiseDisjoint id) (g : ∀ R : Finset V, SimpleGraph R) :
    (S : Set (Finset V)).PairwiseDisjoint (fun R ↦ spannedEdges (g R)) := by
  intro R₁ hR₁ R₂ hR₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨e', -, rfl⟩ := mem_spannedEdges.mp he₁
  induction e' with | h x y =>
    exact Finset.disjoint_left.mp (hdisj hR₁ hR₂ hne) x.2
      (mem_of_mem_spannedEdges he₂ (Sym2.mem_mk_left x.1 y.1))

private lemma disjiUnion_spannedEdges_nontrivialComponentSets {V : Type*} [Fintype V]
    {G : SimpleGraph V} {F : Finset (Sym2 V)} (hF : F ⊆ graphEdges G) :
    (nontrivialComponentSets F).disjiUnion
      (fun R ↦ spannedEdges (inducedGraph (spanningGraphOfEdges F) R))
      (pairwiseDisjoint_spannedEdges (pairwiseDisjoint_nontrivialComponentSets F) _) = F := by
  ext e
  rw [Finset.mem_disjiUnion]
  induction e with | h u v =>
    refine ⟨fun ⟨_, _, heR⟩ ↦ ?_, fun heF ↦ ?_⟩
    · obtain ⟨_, _, hadj⟩ := mk_mem_spannedEdges.mp heR
      exact (spanningGraphOfEdges_adj.mp hadj).1
    · have huvG : G.Adj u v := mk_mem_graphEdges.mp (hF heF)
      have huvF : (spanningGraphOfEdges F).Adj u v := spanningGraphOfEdges_adj.mpr ⟨heF, huvG.ne⟩
      let c := (spanningGraphOfEdges F).connectedComponentMk u
      let R := (Set.toFinite c.supp).toFinset
      have huR : u ∈ R := (Set.toFinite c.supp).mem_toFinset.mpr rfl
      have hvR : v ∈ R := (Set.toFinite c.supp).mem_toFinset.mpr
        (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huvF.symm)
      exact ⟨R, mem_nontrivialComponentSets.mpr ⟨Finset.one_lt_card.mpr ⟨u, huR, v, hvR, huvG.ne⟩,
        c, (Set.toFinite c.supp).coe_toFinset⟩, mk_mem_spannedEdges.mpr ⟨huR, hvR, huvF⟩⟩

/-- `Finset.biUnion` form of the edge decomposition of `F ∈ forests G` across its nontrivial
component trees. -/
theorem biUnion_spannedEdges_nontrivialComponentSets {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Finset (Sym2 V)} (hF : F ∈ forests G) :
    (nontrivialComponentSets F).biUnion
      (fun R ↦ spannedEdges (inducedGraph (spanningGraphOfEdges F) R)) = F := by
  conv_rhs => rw [← disjiUnion_spannedEdges_nontrivialComponentSets (mem_forests.mp hF).1]
  ext e; simp

/-- The edge count of `F ∈ forests G` equals `∑ R ∈ nontrivialComponentSets F, (R.card - 1)`. -/
theorem card_eq_sum_nontrivialComponentSets {V : Type*} [Fintype V] {G : SimpleGraph V}
    {F : Finset (Sym2 V)} (hF : F ∈ forests G) :
    F.card = ∑ R ∈ nontrivialComponentSets F, (R.card - 1) := by
  conv_lhs =>
    rw [← disjiUnion_spannedEdges_nontrivialComponentSets (mem_forests.mp hF).1,
      Finset.card_disjiUnion]
  exact Finset.sum_congr rfl fun _ hR ↦ card_spannedEdges_of_isTree
    (mem_spanningTrees.mp
      (inducedGraph_mem_spanningTrees_of_mem_nontrivialComponentSets hF hR)).2

/-- Finite set of **hard-core polymer configurations** on `G`: pairwise disjoint subsets
`S ⊆ polymers G`. -/
noncomputable def polymerGasConfigs {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset (Finset V)) :=
  (Set.toFinite {S : Finset (Finset V) |
    S ⊆ polymers G ∧ (S : Set (Finset V)).PairwiseDisjoint id}).toFinset

/-- Definitional unfolding of `polymerGasConfigs`. -/
theorem polymerGasConfigs_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    polymerGasConfigs G =
      (Set.toFinite {S : Finset (Finset V) |
        S ⊆ polymers G ∧ (S : Set (Finset V)).PairwiseDisjoint id}).toFinset := by rfl

/-- Membership characterization of `polymerGasConfigs G`. -/
@[simp, grind =] theorem mem_polymerGasConfigs {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Finset V)} :
    S ∈ polymerGasConfigs G ↔
      S ⊆ polymers G ∧ (S : Set (Finset V)).PairwiseDisjoint id :=
  (Set.toFinite _).mem_toFinset

/-- The empty polymer configuration belongs to `polymerGasConfigs G`. -/
theorem empty_mem_polymerGasConfigs {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∅ ∈ polymerGasConfigs G := by simp

private lemma pairwiseDisjoint_attach_spannedEdges {V : Type*} {G : SimpleGraph V} [Fintype V]
    (S : polymerGasConfigs G) (τ : ∀ R : S.1, spanningTrees G R.1) :
    (S.1.attach : Set {R // R ∈ S.1}).PairwiseDisjoint (fun R ↦ spannedEdges (τ R).1) := by
  intro R₁ _ R₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro e he₁ he₂
  obtain ⟨e', -, rfl⟩ := mem_spannedEdges.mp he₁
  induction e' with | h x y =>
    exact Finset.disjoint_left.mp
      ((mem_polymerGasConfigs.mp S.2).2 R₁.2 R₂.2 (Subtype.coe_ne_coe.mpr hne)) x.2
      (mem_of_mem_spannedEdges he₂ (Sym2.mem_mk_left x.1 y.1))

private noncomputable def edgesOfPolymerTrees {V : Type*} [Fintype V] {G : SimpleGraph V}
    (S : polymerGasConfigs G) (τ : ∀ R : S.1, spanningTrees G R.1) : Finset (Sym2 V) :=
  S.1.attach.disjiUnion (fun R ↦ spannedEdges (τ R).1) (pairwiseDisjoint_attach_spannedEdges S τ)

private lemma spanningGraph_edgesOfPolymerTrees_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    (S : polymerGasConfigs G) (τ : ∀ R : S.1, spanningTrees G R.1) {u v : V} :
    (spanningGraphOfEdges (edgesOfPolymerTrees S τ)).Adj u v ↔
      ∃ (R : S.1) (hu : u ∈ R.1) (hv : v ∈ R.1), (τ R).1.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [spanningGraphOfEdges_adj, edgesOfPolymerTrees, Finset.mem_disjiUnion]
  refine ⟨fun ⟨⟨R, _, hm⟩, _⟩ ↦ ?_, fun ⟨R, hu, hv, hadj⟩ ↦
    ⟨⟨R, Finset.mem_attach _ R, mk_mem_spannedEdges.mpr ⟨hu, hv, hadj⟩⟩,
      fun heq ↦ hadj.ne (Subtype.ext heq)⟩⟩
  obtain ⟨hu, hv, hadj⟩ := mk_mem_spannedEdges.mp hm; exact ⟨R, hu, hv, hadj⟩

private lemma inducedGraph_edgesOfPolymerTrees_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (S : polymerGasConfigs G) (τ : ∀ R : S.1, spanningTrees G R.1) (R₀ : S.1) :
    inducedGraph (spanningGraphOfEdges (edgesOfPolymerTrees S τ)) R₀.1 = (τ R₀).1 := by
  ext x y; rw [inducedGraph_adj, spanningGraph_edgesOfPolymerTrees_adj]
  refine ⟨fun ⟨R, hxR, _, hadj⟩ ↦ ?_, fun hadj ↦ ⟨R₀, x.2, y.2, hadj⟩⟩
  have hRR₀ : R = R₀ := by_contra fun hne ↦ Finset.disjoint_left.mp
    ((mem_polymerGasConfigs.mp S.2).2 R.2 R₀.2 (Subtype.coe_ne_coe.mpr hne)) hxR x.2
  subst hRR₀; exact hadj

private lemma reachable_edgesOfPolymerTrees_mem {V : Type*} [Fintype V] {G : SimpleGraph V}
    (S : polymerGasConfigs G) (τ : ∀ R : S.1, spanningTrees G R.1) (R₀ : S.1) {u v : V}
    (hu : u ∈ R₀.1) (hr : (spanningGraphOfEdges (edgesOfPolymerTrees S τ)).Reachable u v) :
    v ∈ R₀.1 := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hu
  | @cons a b _ hadj _ ih =>
    obtain ⟨R, haR, hbR, _⟩ := (spanningGraph_edgesOfPolymerTrees_adj S τ).mp hadj
    have hRR₀ : R = R₀ := by_contra fun hne ↦ Finset.disjoint_left.mp
      ((mem_polymerGasConfigs.mp S.2).2 R.2 R₀.2 (Subtype.coe_ne_coe.mpr hne)) haR hu
    subst hRR₀; exact ih hbR

private lemma supp_componentMk_of_mem_polymer {V : Type*} [Fintype V] {G : SimpleGraph V}
    (S : polymerGasConfigs G) (τ : ∀ R : S.1, spanningTrees G R.1) (R₀ : S.1) {u : V}
    (hu : u ∈ R₀.1) :
    ((spanningGraphOfEdges (edgesOfPolymerTrees S τ)).connectedComponentMk u).supp =
      (R₀.1 : Set V) := by
  ext v
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    Finset.mem_coe]
  refine ⟨fun hvu ↦ reachable_edgesOfPolymerTrees_mem S τ R₀ hu hvu.symm, fun hv ↦ ?_⟩
  have htree : (inducedGraph (spanningGraphOfEdges (edgesOfPolymerTrees S τ)) R₀.1).IsTree := by
    rw [inducedGraph_edgesOfPolymerTrees_eq S τ R₀]; exact (mem_spanningTrees.mp (τ R₀).2).2
  obtain ⟨p⟩ := htree.connected ⟨v, hv⟩ ⟨u, hu⟩
  exact ⟨p.map (SimpleGraph.Embedding.induce (R₀.1 : Set V)).toHom⟩

private lemma supp_componentMk_of_notMem_polymers {V : Type*} [Fintype V] {G : SimpleGraph V}
    (S : polymerGasConfigs G) (τ : ∀ R : S.1, spanningTrees G R.1) {u : V}
    (hu : ∀ R : S.1, u ∉ R.1) :
    ((spanningGraphOfEdges (edgesOfPolymerTrees S τ)).connectedComponentMk u).supp = {u} := by
  ext v
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    Set.mem_singleton_iff]
  refine ⟨fun hvu ↦ ?_, fun h ↦ h ▸ SimpleGraph.Reachable.rfl⟩
  obtain ⟨p⟩ := hvu.symm
  cases p with
  | nil => rfl
  | @cons _ _ _ hadj _ =>
    obtain ⟨R, huR, _, _⟩ := (spanningGraph_edgesOfPolymerTrees_adj S τ).mp hadj
    exact False.elim (hu R huR)

private lemma edgesOfPolymerTrees_mem_forests {V : Type*} [Fintype V] {G : SimpleGraph V}
    (S : polymerGasConfigs G) (τ : ∀ R : S.1, spanningTrees G R.1) :
    edgesOfPolymerTrees S τ ∈ forests G := by
  rw [mem_forests]
  refine ⟨fun e he ↦ ?_, SimpleGraph.ConnectedComponent.ind fun u hcard ↦ ?_⟩
  · rw [edgesOfPolymerTrees, Finset.mem_disjiUnion] at he; obtain ⟨R, _, heR⟩ := he
    exact spannedEdges_subset_graphEdges (mem_spanningTrees.mp (τ R).2).1 heR
  · by_cases hex : ∃ R : S.1, u ∈ R.1
    · obtain ⟨R₀, hu⟩ := hex
      have hsupp := supp_componentMk_of_mem_polymer S τ R₀ hu
      have htree : (inducedGraph (spanningGraphOfEdges (edgesOfPolymerTrees S τ)) R₀.1).IsTree := by
        rw [inducedGraph_edgesOfPolymerTrees_eq S τ R₀]; exact (mem_spanningTrees.mp (τ R₀).2).2
      exact (inducedGraphIsoComponent hsupp.symm).isTree_iff.mp htree
    · push Not at hex
      rw [supp_componentMk_of_notMem_polymers S τ hex, Nat.card_coe_set_eq,
        Set.ncard_singleton] at hcard; omega

private lemma nontrivialComponentSets_edgesOfPolymerTrees {V : Type*} [Fintype V]
    {G : SimpleGraph V} (S : polymerGasConfigs G) (τ : ∀ R : S.1, spanningTrees G R.1) :
    nontrivialComponentSets (edgesOfPolymerTrees S τ) = S.1 := by
  ext R; rw [mem_nontrivialComponentSets]
  refine ⟨fun ⟨hcard, c, hRc⟩ ↦ ?_, fun hRS ↦ ?_⟩
  · refine SimpleGraph.ConnectedComponent.ind (fun u hc ↦ ?_) c hRc
    by_cases hex : ∃ R₀ : S.1, u ∈ R₀.1
    · obtain ⟨R₀, hu⟩ := hex
      exact (Finset.coe_inj.mp (hc.trans (supp_componentMk_of_mem_polymer S τ R₀ hu))) ▸ R₀.2
    · push Not at hex
      have hR1 : R.card = 1 := by
        rw [← Set.ncard_coe_finset, hc, supp_componentMk_of_notMem_polymers S τ hex,
          Set.ncard_singleton]
      omega
  · have hpoly : R ∈ polymers G := (mem_polymerGasConfigs.mp S.2).1 hRS
    obtain ⟨u, hu⟩ := nonempty_of_mem_polymers hpoly
    exact ⟨(mem_polymers.mp hpoly).2,
      (spanningGraphOfEdges (edgesOfPolymerTrees S τ)).connectedComponentMk u,
      (supp_componentMk_of_mem_polymer S τ ⟨R, hRS⟩ hu).symm⟩

/-- **Component-tree bijection for forests**: canonical equivalence between `forests G` and
`(S : polymerGasConfigs G) × (∀ R : S.1, spanningTrees G R.1)`. -/
noncomputable def forestsEquivSigmaPolymerTrees {V : Type*} [Fintype V] (G : SimpleGraph V) :
    forests G ≃ (S : polymerGasConfigs G) × (∀ R : S.1, spanningTrees G R.1) where
  toFun F :=
    ⟨⟨nontrivialComponentSets F.1, mem_polymerGasConfigs.mpr
        ⟨nontrivialComponentSets_subset_polymers F.2,
          pairwiseDisjoint_nontrivialComponentSets F.1⟩⟩,
      fun R ↦ ⟨inducedGraph (spanningGraphOfEdges F.1) R.1,
        inducedGraph_mem_spanningTrees_of_mem_nontrivialComponentSets F.2 R.2⟩⟩
  invFun p := ⟨edgesOfPolymerTrees p.1 p.2, edgesOfPolymerTrees_mem_forests p.1 p.2⟩
  left_inv F := by
    ext e
    change e ∈ edgesOfPolymerTrees _ _ ↔ e ∈ F.1
    rw [edgesOfPolymerTrees, Finset.mem_disjiUnion]
    conv_rhs => rw [← disjiUnion_spannedEdges_nontrivialComponentSets (mem_forests.mp F.2).1]
    rw [Finset.mem_disjiUnion]
    exact ⟨fun ⟨R, _, he⟩ ↦ ⟨R.1, R.2, he⟩,
      fun ⟨R, hR, he⟩ ↦ ⟨⟨R, hR⟩, Finset.mem_attach _ _, he⟩⟩
  right_inv := fun ⟨S, τ⟩ ↦ by
    have hS : nontrivialComponentSets (edgesOfPolymerTrees S τ) = S.1 :=
      nontrivialComponentSets_edgesOfPolymerTrees S τ
    have hsig :
        ∀ (S' : polymerGasConfigs G) (hSS' : S' = S) (τ' : ∀ R : S'.1, spanningTrees G R.1),
          (∀ (R : Finset V) (hR' : R ∈ S'.1) (hR : R ∈ S.1),
            (τ' ⟨R, hR'⟩).1 = (τ ⟨R, hR⟩).1) →
          (⟨S', τ'⟩ : (S : polymerGasConfigs G) × (∀ R : S.1, spanningTrees G R.1)) = ⟨S, τ⟩ := by
      rintro _ rfl τ' hτ'
      congr 1; funext ⟨R, hR⟩; exact Subtype.ext (hτ' R hR hR)
    exact hsig _ (Subtype.ext hS) _ fun R _ hR ↦
      inducedGraph_edgesOfPolymerTrees_eq S τ ⟨R, hR⟩

/-- First projection of `forestsEquivSigmaPolymerTrees G F`. -/
@[simp] theorem forestsEquivSigmaPolymerTrees_fst {V : Type*} [Fintype V] (G : SimpleGraph V)
    (F : forests G) :
    ((forestsEquivSigmaPolymerTrees G F).1 : Finset (Finset V)) =
      nontrivialComponentSets F.1 := by rfl

/-- Component spanning tree of `forestsEquivSigmaPolymerTrees G F` on `R`. -/
@[simp] theorem forestsEquivSigmaPolymerTrees_snd_coe {V : Type*} [Fintype V] (G : SimpleGraph V)
    (F : forests G) (R : (forestsEquivSigmaPolymerTrees G F).1.1) :
    ((forestsEquivSigmaPolymerTrees G F).2 R).1 =
      inducedGraph (spanningGraphOfEdges F.1) R.1 := by rfl

/-- With `[DecidableEq V]`, `(forestsEquivSigmaPolymerTrees G).symm ⟨S, τ⟩` equals
`S.1.attach.biUnion (fun R ↦ spannedEdges (τ R).1)`. -/
@[simp] theorem forestsEquivSigmaPolymerTrees_symm_coe_biUnion {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (S : polymerGasConfigs G)
    (τ : ∀ R : S.1, spanningTrees G R.1) :
    ((forestsEquivSigmaPolymerTrees G).symm ⟨S, τ⟩).1 =
      S.1.attach.biUnion (fun R ↦ spannedEdges (τ R).1) := by
  change edgesOfPolymerTrees S τ = _; ext e; simp [edgesOfPolymerTrees]

/-- Edge cardinality of `(forestsEquivSigmaPolymerTrees G).symm ⟨S, τ⟩` equals the sum of the
edge counts of its component trees `τ R`. -/
@[simp] theorem card_forestsEquivSigmaPolymerTrees_symm {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : polymerGasConfigs G) (τ : ∀ R : S.1, spanningTrees G R.1) :
    ((forestsEquivSigmaPolymerTrees G).symm ⟨S, τ⟩).1.card =
      ∑ R : S.1, (spannedEdges (τ R).1).card := by
  change (edgesOfPolymerTrees S τ).card = _
  rw [edgesOfPolymerTrees, Finset.card_disjiUnion, Finset.univ_eq_attach]

/-- Finite set `\mathcal{F}^{\mathbf{m}}_{\mathbb{G}}` of **scheme-free forests** of `G`
associated to `m : PartitionScheme G`: `∅` and all forests whose nontrivial component trees `τ`
satisfy `m(τ) = τ`. -/
noncomputable def schemeFreeForests {V : Type*} [Fintype V] (G : SimpleGraph V)
    (m : PartitionScheme G) : Finset (Finset (Sym2 V)) :=
  (Set.toFinite {F : Finset (Sym2 V) | ∃ hF : F ∈ forests G,
    F = ∅ ∨
      ∀ (R : Finset V) (hR : R ∈ nontrivialComponentSets F),
        (m ⟨R, nontrivialComponentSets_subset_polymers hF hR⟩
          ⟨inducedGraph (spanningGraphOfEdges F) R,
            inducedGraph_mem_spanningTrees_of_mem_nontrivialComponentSets hF hR⟩).1 =
          inducedGraph (spanningGraphOfEdges F) R}).toFinset

/-- Definitional unfolding of `schemeFreeForests`. -/
theorem schemeFreeForests_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (m : PartitionScheme G) :
    schemeFreeForests G m =
      (Set.toFinite {F : Finset (Sym2 V) | ∃ hF : F ∈ forests G,
        F = ∅ ∨
          ∀ (R : Finset V) (hR : R ∈ nontrivialComponentSets F),
            (m ⟨R, nontrivialComponentSets_subset_polymers hF hR⟩
              ⟨inducedGraph (spanningGraphOfEdges F) R,
                inducedGraph_mem_spanningTrees_of_mem_nontrivialComponentSets hF hR⟩).1 =
              inducedGraph (spanningGraphOfEdges F) R}).toFinset := by rfl

/-- Membership characterization of `schemeFreeForests G m`. -/
@[simp, grind =] theorem mem_schemeFreeForests_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m : PartitionScheme G} {F : Finset (Sym2 V)} :
    F ∈ schemeFreeForests G m ↔
      ∃ hF : F ∈ forests G,
        ∀ (R : Finset V) (hR : R ∈ nontrivialComponentSets F),
          (m ⟨R, nontrivialComponentSets_subset_polymers hF hR⟩
            ⟨inducedGraph (spanningGraphOfEdges F) R,
              inducedGraph_mem_spanningTrees_of_mem_nontrivialComponentSets hF hR⟩).1 =
            inducedGraph (spanningGraphOfEdges F) R := by
  rw [schemeFreeForests_def, Set.Finite.mem_toFinset]
  refine exists_congr fun _ ↦ ⟨?_, fun h ↦ .inr h⟩
  rintro (rfl | h)
  · intro R hR
    rw [nontrivialComponentSets_empty] at hR
    exact False.elim (Finset.notMem_empty R hR)
  · exact h

/-- Every scheme-free forest belongs to `forests G`. -/
theorem schemeFreeForests_subset_forests {V : Type*} [Fintype V] (G : SimpleGraph V)
    (m : PartitionScheme G) : schemeFreeForests G m ⊆ forests G :=
  fun _ hF ↦ (mem_schemeFreeForests_iff.mp hF).1

/-- The empty edge set belongs to `schemeFreeForests G m` for every partition scheme `m`. -/
theorem empty_mem_schemeFreeForests {V : Type*} [Fintype V] (G : SimpleGraph V)
    (m : PartitionScheme G) : ∅ ∈ schemeFreeForests G m := by
  rw [schemeFreeForests_def, Set.Finite.mem_toFinset]
  exact ⟨empty_mem_forests G, .inl rfl⟩

/-- Under `forestsEquivSigmaPolymerTrees G`, `F.1 ∈ schemeFreeForests G m` iff each of its
polymer component trees is fixed by `m`. -/
theorem mem_schemeFreeForests_iff_forall_sigma {V : Type*} [Fintype V] {G : SimpleGraph V}
    (m : PartitionScheme G) (F : forests G) :
    F.1 ∈ schemeFreeForests G m ↔
      ∀ R : (forestsEquivSigmaPolymerTrees G F).1.1,
        (m ⟨R.1, (mem_polymerGasConfigs.mp (forestsEquivSigmaPolymerTrees G F).1.2).1 R.2⟩
          ((forestsEquivSigmaPolymerTrees G F).2 R)).1 =
          ((forestsEquivSigmaPolymerTrees G F).2 R).1 := by
  rw [mem_schemeFreeForests_iff]
  exact ⟨fun ⟨_, h⟩ ⟨R, hR⟩ ↦ h R hR, fun h ↦ ⟨F.2, fun R hR ↦ h ⟨R, hR⟩⟩⟩

/-- Under `(forestsEquivSigmaPolymerTrees G).symm`, `⟨S, τ⟩` gives a forest in
`schemeFreeForests G m` iff `(m ⟨R.1, _⟩ (τ R)).1 = (τ R).1` for every `R : S.1`. -/
theorem mem_schemeFreeForests_forestsEquivSigmaPolymerTrees_symm {V : Type*} [Fintype V]
    {G : SimpleGraph V} (m : PartitionScheme G) (S : polymerGasConfigs G)
    (τ : ∀ R : S.1, spanningTrees G R.1) :
    ((forestsEquivSigmaPolymerTrees G).symm ⟨S, τ⟩).1 ∈ schemeFreeForests G m ↔
      ∀ R : S.1,
        (m ⟨R.1, (mem_polymerGasConfigs.mp S.2).1 R.2⟩ (τ R)).1 = (τ R).1 := by
  rw [mem_schemeFreeForests_iff_forall_sigma m ((forestsEquivSigmaPolymerTrees G).symm ⟨S, τ⟩),
    Equiv.apply_symm_apply]

end Papers.arxiv_2407_04035
