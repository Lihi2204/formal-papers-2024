module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonardo N. Coregliano, Jarosław Swaczyna, and Agnieszka Widz, "How to Get the Random Graph with
Non-Uniform Probabilities?", arXiv:2405.16142, https://arxiv.org/abs/2405.16142, published in
The Electronic Journal of Combinatorics (2025), https://doi.org/10.37236/12960. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Metric
public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import TauCeti.ModelTheory.Scott.RandomGraph

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

/-!
# Property `(★)` for Simple Graphs and the Random `t`-Uniform Hypergraph

This module develops the deterministic combinatorial theory of the extension property for simple
graphs and `t`-uniform hypergraphs needed for the characterization of non-uniform random graphs
and random `t`-hypergraphs.

## Main declarations

- **Simple graph property `(★)`**:
  - `SimpleGraph.hasExtensionProperty_iff_forall_disjoint`: equivalence between
    `SimpleGraph.HasExtensionProperty` and the paper's property `(★)` (without explicitly requiring
    `v ∉ B` in the witness).
  - `SimpleGraph.HasExtensionProperty.infinite_setOf_wellConnected`,
    `SimpleGraph.HasExtensionProperty.infinite_vertices`,
    `SimpleGraph.HasExtensionProperty.infinite_edgeSet`,
    `SimpleGraph.HasExtensionProperty.infinite_nonEdgeSet`: immediate consequences of `(★)`.
  - `SimpleGraph.hasExtensionProperty_iff_card_eq`,
    `SimpleGraph.HasExtensionProperty.notMem_union_of_wellConnected`: reduction of `(★)` on an
    infinite vertex set to equal-cardinality disjoint pairs `(A, B)`.
- **`t`-uniform hypergraphs, property `(★_t)`, and the Random `t`-Hypergraph**:
  - `Hypergraph.ofUniformEdges`: spanning `t`-uniform hypergraph from a set of `t`-element finsets,
    together with `Hypergraph.isUniform_ofUniformEdges` and membership lemmas.
  - `SimpleGraph.Iso.toHypergraphIso`: functorial hypergraph isomorphism induced by a simple graph
    isomorphism via `SimpleGraph.toHypergraph`.
  - `Hypergraph.HasUniformExtensionProperty`: property `(★_t)` for hypergraphs.
  - `SimpleGraph.toHypergraph_hasUniformExtensionProperty_iff`: identification of `(★_2)` on
    `G.toHypergraph` with `G.HasExtensionProperty`.
  - `Hypergraph.HasUniformExtensionProperty.exists_notMem_finset`,
    `Hypergraph.HasUniformExtensionProperty.infinite_setOf_wellConnected`,
    `Hypergraph.hasUniformExtensionProperty_iff_card_eq`,
    `Hypergraph.Iso.hasUniformExtensionProperty_iff`: witness avoidance, infinitely many witnesses,
    equal-cardinality reduction, and isomorphism invariance of `(★_t)`.
  - `Hypergraph.radoHypergraph`: explicit Rado `t`-uniform hypergraph on `ℕ`, with
    `Hypergraph.isUniform_radoHypergraph` and
    `Hypergraph.hasUniformExtensionProperty_radoHypergraph`.
  - `Hypergraph.nonempty_iso_of_hasUniformExtensionProperty` and
    `Hypergraph.nonempty_iso_radoHypergraph_iff`: Cantor back-and-forth uniqueness and
    characterization of the countable Random `t`-Hypergraph.

## Source correspondence

- `\label{star}` (`main.tex`, lines 64–75 & 181):
  `SimpleGraph.hasExtensionProperty_iff_forall_disjoint`,
  `SimpleGraph.HasExtensionProperty.infinite_setOf_wellConnected`,
  `SimpleGraph.HasExtensionProperty.infinite_vertices`,
  `SimpleGraph.HasExtensionProperty.infinite_edgeSet`,
  `SimpleGraph.HasExtensionProperty.infinite_nonEdgeSet`,
  `SimpleGraph.hasExtensionProperty_iff_card_eq`,
  and `SimpleGraph.HasExtensionProperty.nonempty_iso` / `TauCeti.nonempty_iso_radoGraph_iff`
  re-exported from `TauCeti.ModelTheory.Scott.RandomGraph`.
- `\label{tstar}` (`main.tex`, lines 218–230):
  `Hypergraph.HasUniformExtensionProperty`, `Hypergraph.radoHypergraph`,
  `Hypergraph.hasUniformExtensionProperty_radoHypergraph`,
  `Hypergraph.nonempty_iso_of_hasUniformExtensionProperty`,
  `Hypergraph.nonempty_iso_radoHypergraph_iff`.

-/

@[expose] public section

open scoped Hypergraph

namespace Papers.arxiv_2405_16142

/-! ### Part 1: Simple Graph Property `(★)` -/

namespace SimpleGraph

section ExtensionProperty

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex `v` that avoids `B` and is adjacent to every element of `A` automatically avoids
`A ∪ B` because `G` is loopless. -/
theorem HasExtensionProperty.notMem_union_of_wellConnected [DecidableEq V] {A B : Finset V} {v : V}
    (hvB : v ∉ B) (hA : ∀ a ∈ A, G.Adj v a) : v ∉ A ∪ B := by
  intro hv
  rcases Finset.mem_union.mp hv with hvA | hvB'
  · exact G.loopless.irrefl v (hA v hvA)
  · exact hvB hvB'

/-- Equivalence between `SimpleGraph.HasExtensionProperty` and the paper's property `(★)` without
explicitly requiring `v ∉ B` in the witness. -/
theorem hasExtensionProperty_iff_forall_disjoint :
    G.HasExtensionProperty ↔
      ∀ A B : Finset V, Disjoint A B →
        ∃ v : V, (∀ a ∈ A, G.Adj v a) ∧ ∀ b ∈ B, ¬ G.Adj v b := by
  classical
  rw [_root_.SimpleGraph.hasExtensionProperty_def]
  refine ⟨fun h A B hAB ↦ ?_, fun h A B hAB ↦ ?_⟩
  · obtain ⟨v, -, hA, hB⟩ := h A B hAB
    exact ⟨v, hA, hB⟩
  · by_cases hB : B.Nonempty
    · obtain ⟨w, hw, -⟩ := h (A ∪ B) ∅ (Finset.disjoint_empty_right _)
      have hwA : w ∉ A := fun hwA ↦ G.loopless.irrefl w (hw w (Finset.mem_union_left B hwA))
      have hdisj : Disjoint A (insert w B) := Finset.disjoint_insert_right.mpr ⟨hwA, hAB⟩
      obtain ⟨v, hvA, hvB⟩ := h A (insert w B) hdisj
      refine ⟨v, fun hvB' ↦ ?_, hvA, fun b hb ↦ hvB b (Finset.mem_insert_of_mem hb)⟩
      exact hvB w (Finset.mem_insert_self w B)
        (G.symm.symm _ _ (hw v (Finset.mem_union_right A hvB')))
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      subst hB
      obtain ⟨v, hvA, hvB⟩ := h A ∅ (Finset.disjoint_empty_right A)
      exact ⟨v, Finset.notMem_empty v, hvA, hvB⟩

/-- In a graph with the extension property, for every disjoint pair of finite vertex sets `A, B`
there are infinitely many vertices outside `B` adjacent to all of `A` and to none of `B`. -/
theorem HasExtensionProperty.infinite_setOf_wellConnected (hG : G.HasExtensionProperty)
    {A B : Finset V} (hAB : Disjoint A B) :
    {v : V | v ∉ B ∧ (∀ a ∈ A, G.Adj v a) ∧ ∀ b ∈ B, ¬ G.Adj v b}.Infinite := by
  classical
  intro hfin
  set S : Finset V := hfin.toFinset
  have hdisjA : Disjoint A S := by
    rw [Finset.disjoint_left]
    intro a ha haS
    have hmem := (Set.Finite.mem_toFinset hfin).mp haS
    exact G.loopless.irrefl a (hmem.2.1 a ha)
  obtain ⟨v, hvBS, hvA, hvB⟩ :=
    _root_.SimpleGraph.hasExtensionProperty_def.mp hG A (B ∪ S)
      (Finset.disjoint_union_right.mpr ⟨hAB, hdisjA⟩)
  have hvB' : v ∉ B := fun h ↦ hvBS (Finset.mem_union_left S h)
  have hvS : v ∈ S := (Set.Finite.mem_toFinset hfin).mpr
    ⟨hvB', hvA, fun b hb ↦ hvB b (Finset.mem_union_left S hb)⟩
  exact hvBS (Finset.mem_union_right B hvS)

/-- Every graph satisfying the extension property has infinitely many vertices. -/
theorem HasExtensionProperty.infinite_vertices (hG : G.HasExtensionProperty) : Infinite V := by
  have hinf := HasExtensionProperty.infinite_setOf_wellConnected hG (A := ∅) (B := ∅)
    (Finset.disjoint_empty_left ∅)
  exact Set.infinite_coe_iff.mpr hinf |>.of_injective Subtype.val Subtype.val_injective

/-- Every graph satisfying the extension property has infinitely many edges. -/
theorem HasExtensionProperty.infinite_edgeSet (hG : G.HasExtensionProperty) :
    G.edgeSet.Infinite := by
  have hinfV : Infinite V := HasExtensionProperty.infinite_vertices hG
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hinf := HasExtensionProperty.infinite_setOf_wellConnected hG (A := {v₀}) (B := ∅)
    (Finset.disjoint_empty_right {v₀})
  have hinj : Set.InjOn (fun v : V ↦ s(v₀, v))
      {v : V | v ∉ (∅ : Finset V) ∧ (∀ a ∈ ({v₀} : Finset V), G.Adj v a) ∧
        ∀ b ∈ (∅ : Finset V), ¬ G.Adj v b} := by
    intro u hu w hw heq
    rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨-, h2⟩
    · exact h
    · exact (G.loopless.irrefl v₀ (h2 ▸ hu.2.1 v₀ (Finset.mem_singleton_self v₀))).elim
  refine (hinf.image hinj).mono ?_
  rintro _ ⟨v, hv, rfl⟩
  exact G.symm.symm _ _ (hv.2.1 v₀ (Finset.mem_singleton_self v₀))

/-- Every graph satisfying the extension property has infinitely many non-edges (unordered pairs
of distinct non-adjacent vertices). -/
theorem HasExtensionProperty.infinite_nonEdgeSet (hG : G.HasExtensionProperty) :
    {e : Sym2 V | ¬ e.IsDiag ∧ e ∉ G.edgeSet}.Infinite := by
  have hinfV : Infinite V := HasExtensionProperty.infinite_vertices hG
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hinf := HasExtensionProperty.infinite_setOf_wellConnected hG (A := ∅) (B := {v₀})
    (Finset.disjoint_empty_left {v₀})
  have hinj : Set.InjOn (fun v : V ↦ s(v₀, v))
      {v : V | v ∉ ({v₀} : Finset V) ∧ (∀ a ∈ (∅ : Finset V), G.Adj v a) ∧
        ∀ b ∈ ({v₀} : Finset V), ¬ G.Adj v b} := by
    intro u hu w hw heq
    rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨-, h2⟩
    · exact h
    · exact (hu.1 (Finset.mem_singleton.mpr h2)).elim
  refine (hinf.image hinj).mono ?_
  rintro _ ⟨v, hv, rfl⟩
  have hne : v₀ ≠ v := fun h ↦ hv.1 (Finset.mem_singleton.mpr h.symm)
  refine ⟨by simpa [Sym2.mk_isDiag_iff] using hne, fun hadj ↦ ?_⟩
  exact hv.2.2 v₀ (Finset.mem_singleton_self v₀) (G.symm.symm _ _ hadj)

private lemma exists_superset_disjoint_card_eq {α : Type*} [Infinite α]
    (s t : Finset α) (hdisj : Disjoint s t) (hle : s.card ≤ t.card) :
    ∃ s' : Finset α, s ⊆ s' ∧ Disjoint s' t ∧ s'.card = t.card := by
  classical
  have hinf : ((s ∪ t : Finset α) : Set α)ᶜ.Infinite := (s ∪ t).finite_toSet.infinite_compl
  obtain ⟨u, huSub, huCard⟩ := hinf.exists_subset_card_eq (t.card - s.card)
  have huDisjST : Disjoint u (s ∪ t) := by
    rw [Finset.disjoint_left]
    intro x hxu hxst
    exact huSub hxu hxst
  have huDisjS : Disjoint u s := (Finset.disjoint_union_right.mp huDisjST).1
  have huDisjT : Disjoint u t := (Finset.disjoint_union_right.mp huDisjST).2
  refine ⟨s ∪ u, Finset.subset_union_left, Finset.disjoint_union_left.mpr ⟨hdisj, huDisjT⟩, ?_⟩
  rw [Finset.card_union_of_disjoint huDisjS.symm, huCard]
  omega

/-- On an infinite vertex type, checking the extension property reduces to disjoint pairs of
finite vertex sets of equal cardinality. -/
theorem hasExtensionProperty_iff_card_eq [Infinite V] :
    G.HasExtensionProperty ↔
      ∀ A B : Finset V, Disjoint A B → A.card = B.card →
        ∃ v : V, v ∉ B ∧ (∀ a ∈ A, G.Adj v a) ∧ ∀ b ∈ B, ¬ G.Adj v b := by
  rw [_root_.SimpleGraph.hasExtensionProperty_def]
  refine ⟨fun h A B hAB _ ↦ h A B hAB, fun h A B hAB ↦ ?_⟩
  rcases le_total A.card B.card with hle | hle
  · obtain ⟨A', hAA', hA'B, hcard⟩ := exists_superset_disjoint_card_eq A B hAB hle
    obtain ⟨v, hvB, hvA', hvB'⟩ := h A' B hA'B hcard
    exact ⟨v, hvB, fun a ha ↦ hvA' a (hAA' ha), hvB'⟩
  · obtain ⟨B', hBB', hB'A, hcard⟩ := exists_superset_disjoint_card_eq B A hAB.symm hle
    obtain ⟨v, hvB', hvA, hvB''⟩ := h A B' hB'A.symm hcard.symm
    exact ⟨v, fun hvB ↦ hvB' (hBB' hvB), hvA, fun b hb ↦ hvB'' b (hBB' hb)⟩

end ExtensionProperty

end SimpleGraph

/-! ### Part 2: `t`-Uniform Hypergraphs, Property `(★_t)`, and the Random `t`-Hypergraph -/

namespace Hypergraph

section OfUniformEdges

variable {V : Type*}

/-- The spanning `t`-uniform hypergraph on `V` whose hyperedges are the `t`-element finsets
belonging to `E`. -/
def ofUniformEdges (t : ℕ) (E : Set {e : Finset V // e.card = t}) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := (fun e : {e : Finset V // e.card = t} ↦ (e.1 : Set V)) '' E
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `ofUniformEdges t E` is `Set.univ`. -/
@[simp]
theorem ofUniformEdges_vertexSet (t : ℕ) (E : Set {e : Finset V // e.card = t}) :
    V(ofUniformEdges t E) = Set.univ := rfl

/-- The hyperedge set of `ofUniformEdges t E` is the coerced image of `E`. -/
theorem ofUniformEdges_edgeSet (t : ℕ) (E : Set {e : Finset V // e.card = t}) :
    E(ofUniformEdges t E) = (fun e : {e : Finset V // e.card = t} ↦ (e.1 : Set V)) '' E := rfl

/-- Every hypergraph built with `ofUniformEdges t E` is `t`-uniform. -/
theorem isUniform_ofUniformEdges (t : ℕ) (E : Set {e : Finset V // e.card = t}) :
    (ofUniformEdges t E).IsUniform t := by
  rintro _ ⟨e, -, rfl⟩
  exact ⟨e.1.finite_toSet, by rw [Set.ncard_coe_finset, e.2]⟩

/-- A `t`-element finset `e` is a hyperedge of `ofUniformEdges t E` iff `e ∈ E`. -/
@[simp, grind =]
theorem coe_mem_edgeSet_ofUniformEdges_iff {t : ℕ} {E : Set {e : Finset V // e.card = t}}
    {e : {e : Finset V // e.card = t}} :
    (e.1 : Set V) ∈ E(ofUniformEdges t E) ↔ e ∈ E := by
  rw [ofUniformEdges_edgeSet]
  refine ⟨fun ⟨f, hf, hfe⟩ ↦ ?_, fun he ↦ ⟨e, he, rfl⟩⟩
  have hEq : f = e := Subtype.ext (Finset.coe_injective hfe)
  exact hEq ▸ hf

/-- Characterization of arbitrary set membership in `E(ofUniformEdges t E)`. -/
theorem mem_edgeSet_ofUniformEdges_iff {t : ℕ} {E : Set {e : Finset V // e.card = t}}
    {s : Set V} :
    s ∈ E(ofUniformEdges t E) ↔ ∃ e ∈ E, (e.1 : Set V) = s := Iff.rfl

end OfUniformEdges

section SpanningIso

variable {V W : Type*}

/-- Construct a hypergraph isomorphism `H₁.Iso H₂` between spanning hypergraphs
(`V(H₁) = Set.univ`, `V(H₂) = Set.univ`) from a vertex bijection `e : V ≃ W` preserving and
reflecting hyperedges via `Set.image e`. -/
def Iso.ofSpanningEquiv {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (hV₁ : V(H₁) = Set.univ) (hV₂ : V(H₂) = Set.univ) (e : V ≃ W)
    (he : ∀ s : Set V, s ∈ E(H₁) ↔ e '' s ∈ E(H₂)) : H₁.Iso H₂ :=
  let toEq : V(H₁) ≃ V(H₂) :=
    { toFun := fun v ↦ ⟨e v.1, hV₂.symm ▸ Set.mem_univ _⟩
      invFun := fun w ↦ ⟨e.symm w.1, hV₁.symm ▸ Set.mem_univ _⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
  have hmapSet : ∀ s : Set V, Hypergraph.mapSet toEq s = e '' s := fun s ↦ by
    ext w
    rw [Hypergraph.mem_mapSet_iff]
    refine ⟨fun ⟨x, hx, hxw⟩ ↦ ⟨x.1, hx, hxw⟩, fun ⟨x, hx, hxw⟩ ↦
      ⟨⟨x, hV₁.symm ▸ Set.mem_univ x⟩, hx, hxw⟩⟩
  have hmapSetSymm : ∀ t : Set W, Hypergraph.mapSet toEq.symm t = e.symm '' t := fun t ↦ by
    ext v
    rw [Hypergraph.mem_mapSet_iff]
    refine ⟨fun ⟨y, hy, hyv⟩ ↦ ⟨y.1, hy, hyv⟩, fun ⟨y, hy, hyv⟩ ↦
      ⟨⟨y, hV₂.symm ▸ Set.mem_univ y⟩, hy, hyv⟩⟩
  _root_.Hypergraph.Iso.ofBijectiveEdges toEq
    (fun s hs ↦ by rw [hmapSet s]; exact (he s).mp hs)
    (fun t ht ↦ by
      rw [hmapSetSymm t, he]
      simpa [Set.image_image] using ht)

/-- On spanning hypergraphs, `Iso.ofSpanningEquiv` acts on vertices via `e`. -/
@[simp]
theorem Iso.ofSpanningEquiv_apply {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (hV₁ : V(H₁) = Set.univ) (hV₂ : V(H₂) = Set.univ) (e : V ≃ W)
    (he : ∀ s : Set V, s ∈ E(H₁) ↔ e '' s ∈ E(H₂)) (v : V(H₁)) :
    (Iso.ofSpanningEquiv hV₁ hV₂ e he).apply v = e v.1 := rfl

end SpanningIso

end Hypergraph

namespace SimpleGraph

/-- Every simple graph isomorphism `φ : G₁ ≃g G₂` induces a hypergraph isomorphism
`G₁.toHypergraph.Iso G₂.toHypergraph`. -/
def Iso.toHypergraphIso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (φ : G₁ ≃g G₂) : G₁.toHypergraph.Iso G₂.toHypergraph :=
  Hypergraph.Iso.ofSpanningEquiv G₁.toHypergraph_vertexSet G₂.toHypergraph_vertexSet φ.toEquiv
    fun s ↦ by
      refine ⟨?_, ?_⟩
      · rintro ⟨u, v, huv, rfl⟩
        exact ⟨φ u, φ v, φ.map_rel_iff.mpr huv, by simp⟩
      · rintro ⟨u', v', huv', hEq⟩
        refine ⟨φ.symm u', φ.symm v', φ.symm.map_rel_iff.mpr huv', ?_⟩
        have h := congrArg (φ.symm '' ·) hEq
        simpa [Set.image_image] using h

@[simp]
theorem Iso.toHypergraphIso_apply {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (φ : G₁ ≃g G₂) (v : V(G₁.toHypergraph)) :
    (Iso.toHypergraphIso φ).apply v = φ v.1 := rfl

end SimpleGraph

namespace Hypergraph

section UniformExtensionProperty

variable {V : Type*}

/-- Property `(★_t)` for a hypergraph `H` on `V`: for all finite disjoint families `A, B` of
`(t - 1)`-element subsets of `V`, there exists a vertex `v ∈ V(H)` such that
`insert v a ∈ E(H)` for every `a ∈ A` and `insert v b ∉ E(H)` for every `b ∈ B`. -/
def HasUniformExtensionProperty (H : Hypergraph V) (t : ℕ) : Prop :=
  ∀ A B : Finset {s : Finset V // s.card = t - 1}, Disjoint A B →
    ∃ v ∈ V(H),
      (∀ a ∈ A, insert v (a.1 : Set V) ∈ E(H)) ∧
      (∀ b ∈ B, insert v (b.1 : Set V) ∉ E(H))

/-- Definitional unfolding of `Hypergraph.HasUniformExtensionProperty`. -/
lemma hasUniformExtensionProperty_def (H : Hypergraph V) (t : ℕ) :
    HasUniformExtensionProperty H t ↔
      ∀ A B : Finset {s : Finset V // s.card = t - 1}, Disjoint A B →
        ∃ v ∈ V(H),
          (∀ a ∈ A, insert v (a.1 : Set V) ∈ E(H)) ∧
          (∀ b ∈ B, insert v (b.1 : Set V) ∉ E(H)) := Iff.rfl

/-- If `H` is `t`-uniform and `a` has cardinality `t - 1` with `insert v a ∈ E(H)`, then `v ∉ a`. -/
private lemma notMem_of_insert_mem_edgeSet {H : Hypergraph V} {t : ℕ} (ht : 1 ≤ t)
    (hu : H.IsUniform t) {a : Finset V} (ha : a.card = t - 1) {v : V}
    (hv : insert v (a : Set V) ∈ E(H)) : v ∉ a := by
  intro hva
  have hEq : insert v (a : Set V) = (a : Set V) := Set.insert_eq_of_mem (Finset.mem_coe.mpr hva)
  have hnc := hu.ncard_eq hv
  rw [hEq, Set.ncard_coe_finset, ha] at hnc
  omega

/-- On an infinite vertex set, for `2 ≤ t`, any `t`-uniform hypergraph with property `(★_t)`
provides witnesses avoiding any prescribed finite set `S` of vertices. -/
theorem HasUniformExtensionProperty.exists_notMem_finset [Infinite V] {t : ℕ}
    (ht : 2 ≤ t) {H : Hypergraph V} (hu : H.IsUniform t)
    (hH : HasUniformExtensionProperty H t)
    {A B : Finset {s : Finset V // s.card = t - 1}} (hAB : Disjoint A B)
    (S : Finset V) :
    ∃ v : V, v ∉ S ∧
      (∀ a ∈ A, insert v (a.1 : Set V) ∈ E(H)) ∧
      (∀ b ∈ B, insert v (b.1 : Set V) ∉ E(H)) := by
  classical
  by_cases ht3 : 3 ≤ t
  · set F : Finset V := S ∪ B.biUnion Subtype.val
    have hinf : (F : Set V)ᶜ.Infinite := F.finite_toSet.infinite_compl
    obtain ⟨u, huSub, huCard⟩ := hinf.exists_subset_card_eq (t - 2)
    have huNonempty : u.Nonempty := Finset.card_pos.mp (by omega)
    have huDisjF : Disjoint u F := by
      rw [Finset.disjoint_left]
      intro x hxu hxF
      exact huSub hxu hxF
    have hmkCard : ∀ x ∈ S, (insert x u).card = t - 1 := fun x hx ↦ by
      have hxNotU : x ∉ u := fun hxu ↦
        Finset.disjoint_left.mp huDisjF hxu (Finset.mem_union_left _ hx)
      rw [Finset.card_insert_of_notMem hxNotU, huCard]
      omega
    let S' : Finset {s : Finset V // s.card = t - 1} :=
      S.attach.image fun x ↦ ⟨insert x.1 u, hmkCard x.1 x.2⟩
    have hS'B : Disjoint S' B := by
      rw [Finset.disjoint_left]
      intro s hsS' hsB
      rcases Finset.mem_image.mp hsS' with ⟨x, -, rfl⟩
      obtain ⟨y, hyu⟩ := huNonempty
      have hyB : y ∈ B.biUnion Subtype.val :=
        Finset.mem_biUnion.mpr ⟨⟨insert x.1 u, _⟩, hsB, Finset.mem_insert_of_mem hyu⟩
      exact Finset.disjoint_left.mp huDisjF hyu (Finset.mem_union_right _ hyB)
    obtain ⟨v, -, hvA, hvB⟩ :=
      hH (A ∪ S') B (Finset.disjoint_union_left.mpr ⟨hAB, hS'B⟩)
    refine ⟨v, fun hvS ↦ ?_, fun a ha ↦ hvA a (Finset.mem_union_left S' ha), hvB⟩
    have hmem : (⟨insert v u, hmkCard v hvS⟩ : {s : Finset V // s.card = t - 1}) ∈ A ∪ S' :=
      Finset.mem_union_right A (Finset.mem_image.mpr ⟨⟨v, hvS⟩, Finset.mem_attach S _, rfl⟩)
    have hvNotMem := notMem_of_insert_mem_edgeSet (by omega) hu (hmkCard v hvS) (hvA _ hmem)
    exact hvNotMem (Finset.mem_insert_self v u)
  · have ht2 : t = 2 := by omega
    subst ht2
    set T : Finset V := S ∪ A.biUnion Subtype.val
    let A₀ : Finset {s : Finset V // s.card = 2 - 1} :=
      T.image fun x ↦ ⟨{x}, by simp⟩
    obtain ⟨w, -, hwA₀, -⟩ := hH A₀ ∅ (Finset.disjoint_empty_right A₀)
    have hwT : w ∉ T := fun hwT ↦ by
      have hmem : (⟨{w}, by simp⟩ : {s : Finset V // s.card = 2 - 1}) ∈ A₀ :=
        Finset.mem_image.mpr ⟨w, hwT, rfl⟩
      exact notMem_of_insert_mem_edgeSet (by omega) hu (by simp) (hwA₀ _ hmem)
        (Finset.mem_singleton_self w)
    have hwA : (⟨{w}, by simp⟩ : {s : Finset V // s.card = 2 - 1}) ∉ A := fun hmem ↦
      hwT (Finset.mem_union_right S (Finset.mem_biUnion.mpr
        ⟨⟨{w}, by simp⟩, hmem, Finset.mem_singleton_self w⟩))
    let B' : Finset {s : Finset V // s.card = 2 - 1} := insert ⟨{w}, by simp⟩ B
    obtain ⟨v, -, hvA, hvB'⟩ := hH A B' (Finset.disjoint_insert_right.mpr ⟨hwA, hAB⟩)
    refine ⟨v, fun hvS ↦ ?_, hvA, fun b hb ↦ hvB' b (Finset.mem_insert_of_mem hb)⟩
    have hvT : v ∈ T := Finset.mem_union_left _ hvS
    have hwv : insert w (({v} : Finset V) : Set V) ∈ E(H) :=
      hwA₀ ⟨{v}, by simp⟩ (Finset.mem_image.mpr ⟨v, hvT, rfl⟩)
    have hvw : insert v (({w} : Finset V) : Set V) = insert w (({v} : Finset V) : Set V) := by
      simpa using Set.pair_comm v w
    exact hvB' ⟨{w}, by simp⟩ (Finset.mem_insert_self _ B) (hvw ▸ hwv)

/-- For `2 ≤ t`, a `t`-uniform hypergraph on an infinite vertex type with property `(★_t)` has
infinitely many witnesses for every disjoint pair `(A, B)` of finite `(t - 1)`-set families. -/
theorem HasUniformExtensionProperty.infinite_setOf_wellConnected [Infinite V] {t : ℕ}
    (ht : 2 ≤ t) {H : Hypergraph V} (hu : H.IsUniform t)
    (hH : HasUniformExtensionProperty H t)
    {A B : Finset {s : Finset V // s.card = t - 1}} (hAB : Disjoint A B) :
    {v : V | (∀ a ∈ A, insert v (a.1 : Set V) ∈ E(H)) ∧
      ∀ b ∈ B, insert v (b.1 : Set V) ∉ E(H)}.Infinite := by
  intro hfin
  obtain ⟨v, hvNot, hvA, hvB⟩ := hH.exists_notMem_finset ht hu hAB hfin.toFinset
  exact hvNot ((Set.Finite.mem_toFinset hfin).mpr ⟨hvA, hvB⟩)

/-- For `2 ≤ t` and infinite `V`, the type of `(t - 1)`-element finsets of `V` is infinite. -/
private theorem infinite_finset_card [Infinite V] {k : ℕ} (hk : 1 ≤ k) :
    Infinite {s : Finset V // s.card = k} := by
  classical
  have hinf : (Set.univ : Set V).Infinite := Set.infinite_univ
  obtain ⟨u, -, huCard⟩ := hinf.exists_subset_card_eq (k - 1)
  have hcompl : (u : Set V)ᶜ.Infinite := u.finite_toSet.infinite_compl
  have : Infinite {x : V // x ∉ u} := Set.infinite_coe_iff.mpr hcompl
  refine Infinite.of_injective
    (fun x : {x : V // x ∉ u} ↦
      (⟨insert x.1 u, by rw [Finset.card_insert_of_notMem x.2, huCard]; omega⟩ :
        {s : Finset V // s.card = k}))
    fun x y hxy ↦ ?_
  have hEq : insert x.1 u = insert y.1 u := congrArg Subtype.val hxy
  have hxmem : x.1 ∈ insert y.1 u := hEq ▸ Finset.mem_insert_self x.1 u
  rcases Finset.mem_insert.mp hxmem with h | h
  · exact Subtype.ext h
  · exact (x.2 h).elim

/-- On an infinite vertex type for `2 ≤ t`, checking property `(★_t)` for a spanning hypergraph
reduces to disjoint pairs `(A, B)` of finite `(t - 1)`-set families with equal cardinality. -/
theorem hasUniformExtensionProperty_iff_card_eq [Infinite V] {t : ℕ} (ht : 2 ≤ t)
    {H : Hypergraph V} (hV : V(H) = Set.univ) :
    HasUniformExtensionProperty H t ↔
      ∀ A B : Finset {s : Finset V // s.card = t - 1}, Disjoint A B → A.card = B.card →
        ∃ v : V,
          (∀ a ∈ A, insert v (a.1 : Set V) ∈ E(H)) ∧
          (∀ b ∈ B, insert v (b.1 : Set V) ∉ E(H)) := by
  have : Infinite {s : Finset V // s.card = t - 1} := infinite_finset_card (by omega)
  rw [hasUniformExtensionProperty_def]
  refine ⟨fun h A B hAB _ ↦ ?_, fun h A B hAB ↦ ?_⟩
  · obtain ⟨v, -, hvA, hvB⟩ := h A B hAB
    exact ⟨v, hvA, hvB⟩
  · rcases le_total A.card B.card with hle | hle
    · obtain ⟨A', hAA', hA'B, hcard⟩ :=
        SimpleGraph.exists_superset_disjoint_card_eq A B hAB hle
      obtain ⟨v, hvA', hvB⟩ := h A' B hA'B hcard
      exact ⟨v, hV.symm ▸ Set.mem_univ v, fun a ha ↦ hvA' a (hAA' ha), hvB⟩
    · obtain ⟨B', hBB', hB'A, hcard⟩ :=
        SimpleGraph.exists_superset_disjoint_card_eq B A hAB.symm hle
      obtain ⟨v, hvA, hvB'⟩ := h A B' hB'A.symm hcard.symm
      exact ⟨v, hV.symm ▸ Set.mem_univ v, hvA, fun b hb ↦ hvB' b (hBB' hb)⟩

/-- Property `(★_t)` is invariant under hypergraph isomorphism when both hypergraphs are spanning
(`V(H₁) = Set.univ` and `V(H₂) = Set.univ`). -/
private lemma hasUniformExtensionProperty_of_iso {W : Type*} {t : ℕ}
    {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (hV₁ : V(H₁) = Set.univ) (hV₂ : V(H₂) = Set.univ)
    (φ : H₁.Iso H₂) (hH₁ : HasUniformExtensionProperty H₁ t) :
    HasUniformExtensionProperty H₂ t := by
  classical
  let e : V ≃ W :=
    { toFun := fun v ↦ (φ.toEquiv ⟨v, hV₁.symm ▸ Set.mem_univ v⟩).1
      invFun := fun w ↦ (φ.toEquiv.symm ⟨w, hV₂.symm ▸ Set.mem_univ w⟩).1
      left_inv := fun v ↦ congrArg Subtype.val (φ.toEquiv.symm_apply_apply _)
      right_inv := fun w ↦ congrArg Subtype.val (φ.toEquiv.apply_symm_apply _) }
  have hmapSet : ∀ s : Set V, φ.mapSet s = e '' s := fun s ↦ by
    ext w
    rw [_root_.Hypergraph.Iso.mem_mapSet_iff]
    refine ⟨fun ⟨hw, hx⟩ ↦ ⟨e.symm w, hx, e.apply_symm_apply w⟩, fun ⟨v, hv, hvw⟩ ↦ ?_⟩
    refine ⟨hV₂.symm ▸ Set.mem_univ w, ?_⟩
    have hvEq : (φ.toEquiv.symm ⟨w, hV₂.symm ▸ Set.mem_univ w⟩).1 = v := by
      change e.symm w = v
      exact e.symm_apply_eq.mpr hvw.symm
    exact hvEq.symm ▸ hv
  have hEdgeIff : ∀ s : Set V, e '' s ∈ E(H₂) ↔ s ∈ E(H₁) := fun s ↦ by
    rw [← hmapSet s]
    exact φ.mapSet_mem_edgeSet_iff' (hV₁.symm ▸ Set.subset_univ s)
  let pull : {s : Finset W // s.card = t - 1} ↪ {s : Finset V // s.card = t - 1} :=
    ⟨fun s ↦ ⟨s.1.map e.symm.toEmbedding, by rw [Finset.card_map, s.2]⟩,
      fun s₁ s₂ h ↦ Subtype.ext (Finset.map_injective e.symm.toEmbedding (congrArg Subtype.val h))⟩
  intro A B hAB
  have hDisjMap : Disjoint (A.map pull) (B.map pull) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_map.mp hxA with ⟨a, haA, rfl⟩
    rcases Finset.mem_map.mp hxB with ⟨b, hbB, hba⟩
    exact Finset.disjoint_left.mp hAB haA ((pull.injective hba) ▸ hbB)
  obtain ⟨v, -, hvA, hvB⟩ := hH₁ (A.map pull) (B.map pull) hDisjMap
  have hImgPull : ∀ s : {s : Finset W // s.card = t - 1},
      e '' insert v ((pull s).1 : Set V) = insert (e v) (s.1 : Set W) := fun s ↦ by
    have hp : (pull s).1 = s.1.map e.symm.toEmbedding := rfl
    rw [hp, Set.image_insert_eq, Finset.coe_map]
    ext w
    simp only [Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨x, ⟨w', hw', rfl⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (by simpa using hw')
    · rintro (rfl | hw)
      · exact Or.inl rfl
      · exact Or.inr ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
  refine ⟨e v, hV₂.symm ▸ Set.mem_univ _, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hmem : insert v ((pull a).1 : Set V) ∈ E(H₁) :=
      hvA (pull a) (Finset.mem_map_of_mem pull ha)
    exact hImgPull a ▸ (hEdgeIff _).mpr hmem
  · intro hmem
    have hmem₁ : insert v ((pull b).1 : Set V) ∈ E(H₁) := (hEdgeIff _).mp (hImgPull b ▸ hmem)
    exact hvB (pull b) (Finset.mem_map_of_mem pull hb) hmem₁

/-- Property `(★_t)` is invariant under hypergraph isomorphism between spanning hypergraphs. -/
theorem Iso.hasUniformExtensionProperty_iff {W : Type*} {t : ℕ}
    {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (hV₁ : V(H₁) = Set.univ) (hV₂ : V(H₂) = Set.univ)
    (φ : H₁.Iso H₂) :
    HasUniformExtensionProperty H₁ t ↔ HasUniformExtensionProperty H₂ t :=
  ⟨hasUniformExtensionProperty_of_iso hV₁ hV₂ φ,
    hasUniformExtensionProperty_of_iso hV₂ hV₁ φ.symm⟩

end UniformExtensionProperty

end Hypergraph

namespace SimpleGraph

/-- For a simple graph `G`, its `2`-uniform hypergraph `G.toHypergraph` satisfies `(★_2)` if and
only if `G` satisfies the simple-graph extension property `(★)`. -/
theorem toHypergraph_hasUniformExtensionProperty_iff {V : Type*} (G : SimpleGraph V) :
    Hypergraph.HasUniformExtensionProperty G.toHypergraph 2 ↔ G.HasExtensionProperty := by
  classical
  rw [Hypergraph.hasUniformExtensionProperty_def, hasExtensionProperty_iff_forall_disjoint]
  let singEmb : V ↪ {s : Finset V // s.card = 2 - 1} :=
    ⟨fun v ↦ ⟨{v}, by simp⟩, fun u v h ↦ Finset.singleton_injective (congrArg Subtype.val h)⟩
  have hsingSurj : Function.Surjective singEmb := fun ⟨s, hs⟩ ↦ by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs
    exact ⟨x, Subtype.ext hx.symm⟩
  let singEquiv : V ≃ {s : Finset V // s.card = 2 - 1} :=
    Equiv.ofBijective singEmb ⟨singEmb.injective, hsingSurj⟩
  refine ⟨fun h A B hAB ↦ ?_, fun h A B hAB ↦ ?_⟩
  · have hDisj : Disjoint (A.map singEmb) (B.map singEmb) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_map.mp hxA with ⟨a, haA, rfl⟩
      rcases Finset.mem_map.mp hxB with ⟨b, hbB, hba⟩
      exact Finset.disjoint_left.mp hAB haA ((singEmb.injective hba) ▸ hbB)
    obtain ⟨v, -, hvA, hvB⟩ := h (A.map singEmb) (B.map singEmb) hDisj
    refine ⟨v, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hmem := hvA (singEmb a) (Finset.mem_map_of_mem singEmb ha)
      have hval : ((singEmb a).1 : Set V) = {a} := by
        have h1 : (singEmb a).1 = {a} := rfl
        rw [h1, Finset.coe_singleton]
      rw [hval] at hmem
      exact _root_.SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mp hmem
    · have hnmem := hvB (singEmb b) (Finset.mem_map_of_mem singEmb hb)
      have hval : ((singEmb b).1 : Set V) = {b} := by
        have h1 : (singEmb b).1 = {b} := rfl
        rw [h1, Finset.coe_singleton]
      rw [hval] at hnmem
      exact fun hadj ↦ hnmem (_root_.SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr hadj)
  · let A' : Finset V := A.map singEquiv.symm.toEmbedding
    let B' : Finset V := B.map singEquiv.symm.toEmbedding
    have hA'B' : Disjoint A' B' := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_map.mp hxA with ⟨a, haA, rfl⟩
      rcases Finset.mem_map.mp hxB with ⟨b, hbB, hba⟩
      exact Finset.disjoint_left.mp hAB haA ((singEquiv.symm.injective hba) ▸ hbB)
    obtain ⟨v, hvA', hvB'⟩ := h A' B' hA'B'
    have hsingEq : ∀ s : {s : Finset V // s.card = 2 - 1}, s.1 = {singEquiv.symm s} := fun s ↦ by
      have h1 : singEquiv (singEquiv.symm s) = s := singEquiv.apply_symm_apply s
      exact (congrArg Subtype.val h1).symm
    refine ⟨v, Set.mem_univ v, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hmem : singEquiv.symm a ∈ A' := Finset.mem_map_of_mem _ ha
      rw [hsingEq a, Finset.coe_singleton]
      exact _root_.SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (hvA' _ hmem)
    · have hmem : singEquiv.symm b ∈ B' := Finset.mem_map_of_mem _ hb
      rw [hsingEq b, Finset.coe_singleton]
      intro hadj
      exact hvB' _ hmem (_root_.SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mp hadj)

end SimpleGraph

/-! ### Part 3: Canonical Random `t`-Hypergraph and Back-and-Forth Uniqueness -/

namespace Hypergraph

section RadoHypergraph

/-- Explicit Rado `t`-uniform hypergraph on `ℕ`: a `t`-element finset `e` is a hyperedge iff `e` is
nonempty with maximum element `m = e.max'` and bit `∑ i ∈ e.erase m, 2 ^ i` of `m` is set. -/
def radoHypergraph (t : ℕ) : Hypergraph ℕ :=
  ofUniformEdges t
    {e : {e : Finset ℕ // e.card = t} |
      ∃ hne : e.1.Nonempty, (e.1.max' hne).testBit (∑ i ∈ e.1.erase (e.1.max' hne), 2 ^ i) = true}

/-- The vertex set of `radoHypergraph t` is `Set.univ`. -/
@[simp]
theorem radoHypergraph_vertexSet (t : ℕ) : V(radoHypergraph t) = Set.univ := rfl

/-- `radoHypergraph t` is `t`-uniform. -/
theorem isUniform_radoHypergraph (t : ℕ) : (radoHypergraph t).IsUniform t :=
  isUniform_ofUniformEdges t _

/-- Binary encoding `s ↦ ∑ i ∈ s, 2 ^ i` is injective on `Finset ℕ`. -/
private lemma sum_two_pow_injective : Function.Injective (fun s : Finset ℕ ↦ ∑ i ∈ s, 2 ^ i) := by
  intro s₁ s₂ h
  dsimp only at h
  have hbit : ∀ j : ℕ, j ∈ s₁ ↔ j ∈ s₂ := fun j ↦ by
    have h₁ : (∑ i ∈ s₁, 2 ^ i).testBit j ↔ j ∈ s₁ := by
      rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
    have h₂ : (∑ i ∈ s₂, 2 ^ i).testBit j ↔ j ∈ s₂ := by
      rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
    rw [← h₁, h, h₂]
  exact Finset.ext hbit

/-- For `2 ≤ t`, the explicit Rado `t`-uniform hypergraph `radoHypergraph t` satisfies property
`(★_t)`. -/
theorem hasUniformExtensionProperty_radoHypergraph {t : ℕ} (ht : 2 ≤ t) :
    HasUniformExtensionProperty (radoHypergraph t) t := by
  intro A B hAB
  -- Encode each `a ∈ A` by its binary weight `code a = ∑ i ∈ a.1, 2 ^ i`.
  let code : {s : Finset ℕ // s.card = t - 1} → ℕ := fun s ↦ ∑ i ∈ s.1, 2 ^ i
  let M : ℕ := ((A ∪ B).biUnion Subtype.val).sup id + 1
  let codes : Finset ℕ := A.image code
  let allCodes : Finset ℕ := (A ∪ B).image code
  let N : ℕ := max M (allCodes.sup id + 1)
  let v : ℕ := ∑ k ∈ insert N codes, 2 ^ k
  have hbit (k : ℕ) : v.testBit k ↔ k ∈ insert N codes := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  have hMlt : M < v :=
    (le_max_left M _).trans_lt (Finset.lt_geomSum_of_mem le_rfl (Finset.mem_insert_self N codes))
  have hvGt : ∀ s ∈ A ∪ B, ∀ x ∈ s.1, x < v := fun s hs x hx ↦ by
    have hxM : x < M := Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_biUnion.mpr ⟨s, hs, hx⟩))
    exact hxM.trans hMlt
  have hcodeLtN : ∀ s ∈ A ∪ B, code s < N := fun s hs ↦ by
    have hle : code s ≤ allCodes.sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem code hs)
    exact (Nat.lt_succ_of_le hle).trans_le (le_max_right M _)
  have hmemIff : ∀ s ∈ A ∪ B, insert v (s.1 : Set ℕ) ∈ E(radoHypergraph t) ↔ s ∈ A := by
    intro s hs
    have hvNotMem : v ∉ s.1 := fun hvS ↦ (hvGt s hs v hvS).false
    have hcard : (insert v s.1).card = t := by
      rw [Finset.card_insert_of_notMem hvNotMem, s.2]
      omega
    have hcoe : insert v (s.1 : Set ℕ) = ((⟨insert v s.1, hcard⟩ :
        {e : Finset ℕ // e.card = t}).1 : Set ℕ) := by
      simp
    rw [hcoe, radoHypergraph, coe_mem_edgeSet_ofUniformEdges_iff]
    simp only [Set.mem_ofPred_eq]
    have hne : (insert v s.1).Nonempty := Finset.insert_nonempty v s.1
    have hmax : (insert v s.1).max' hne = v := by
      refine le_antisymm ?_ (Finset.le_max' _ _ (Finset.mem_insert_self v s.1))
      refine Finset.max'_le _ _ _ fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact le_rfl
      · exact (hvGt s hs x hxs).le
    have herase : (insert v s.1).erase v = s.1 := Finset.erase_insert hvNotMem
    refine ⟨?_, ?_⟩
    · rintro ⟨_, htest⟩
      rw [hmax, herase] at htest
      have hmem : code s ∈ insert N codes := (hbit (code s)).mp htest
      rcases Finset.mem_insert.mp hmem with hEq | hInCodes
      · exact ((hcodeLtN s hs).ne hEq).elim
      · rcases Finset.mem_image.mp hInCodes with ⟨a, haA, hacode⟩
        have hEq : a = s := Subtype.ext (sum_two_pow_injective hacode)
        exact hEq ▸ haA
    · intro hsA
      refine ⟨hne, ?_⟩
      rw [hmax, herase]
      exact (hbit (code s)).mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem code hsA))
  refine ⟨v, Set.mem_univ v, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · exact (hmemIff a (Finset.mem_union_left B ha)).mpr ha
  · intro h
    exact Finset.disjoint_right.mp hAB hb ((hmemIff b (Finset.mem_union_right A hb)).mp h)

end RadoHypergraph

section BackAndForth

variable {V W : Type*}

/-- A finite partial isomorphism between spanning hypergraphs `H₁` on `V` and `H₂` on `W`: an
injective map on a finite domain `dom : Finset V` preserving and reflecting hyperedges on subsets
of `dom`. -/
private structure PartialIso (H₁ : Hypergraph V) (H₂ : Hypergraph W) [DecidableEq W] where
  dom : Finset V
  toFun : V → W
  invFun : W → V
  left_inv : ∀ v ∈ dom, invFun (toFun v) = v
  right_inv : ∀ w ∈ dom.image toFun, toFun (invFun w) = w
  map_edge_iff : ∀ s : Finset V, s ⊆ dom → ((s : Set V) ∈ E(H₁) ↔ (s.image toFun : Set W) ∈ E(H₂))

private lemma PartialIso.injOn [DecidableEq W] {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (p : PartialIso H₁ H₂) : Set.InjOn p.toFun (p.dom : Set V) := by
  intro x hx y hy hxy
  have hx' := p.left_inv x hx
  have hy' := p.left_inv y hy
  rw [← hx', ← hy', hxy]

private lemma PartialIso.card_image [DecidableEq W] {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (p : PartialIso H₁ H₂) {s : Finset V} (hs : s ⊆ p.dom) :
    (s.image p.toFun).card = s.card :=
  Finset.card_image_of_injOn (p.injOn.mono hs)

private noncomputable def PartialIso.empty [Nonempty V] [Nonempty W] [DecidableEq W]
    (H₁ : Hypergraph V) (H₂ : Hypergraph W) {t : ℕ} (ht : 1 ≤ t)
    (hu₁ : H₁.IsUniform t) (hu₂ : H₂.IsUniform t) : PartialIso H₁ H₂ where
  dom := ∅
  toFun := fun _ ↦ Classical.arbitrary W
  invFun := fun _ ↦ Classical.arbitrary V
  left_inv := fun _ hv ↦ (Finset.notMem_empty _ hv).elim
  right_inv := fun _ hw ↦ by simp at hw
  map_edge_iff := fun s hs ↦ by
    have hsEmpty : s = ∅ := Finset.subset_empty.mp hs
    subst hsEmpty
    have h₁ : (∅ : Set V) ∉ E(H₁) :=
      _root_.Hypergraph.hasNonemptyEdges_iff_empty_notMem.mp (hu₁.hasNonemptyEdges ht)
    have h₂ : (∅ : Set W) ∉ E(H₂) :=
      _root_.Hypergraph.hasNonemptyEdges_iff_empty_notMem.mp (hu₂.hasNonemptyEdges ht)
    simp [h₁, h₂]

private def PartialIso.symm [DecidableEq V] [DecidableEq W] {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (p : PartialIso H₁ H₂) : PartialIso H₂ H₁ where
  dom := p.dom.image p.toFun
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    rw [p.left_inv u hu]
    exact p.left_inv u hu
  map_edge_iff := fun s' hs' ↦ by
    have hsSub : s'.image p.invFun ⊆ p.dom := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp (hs' hw) with ⟨u, hu, rfl⟩
      rwa [p.left_inv u hu]
    have hImg : (s'.image p.invFun).image p.toFun = s' := by
      ext w
      simp only [Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨w', hw', rfl⟩, rfl⟩
        rwa [p.right_inv w' (hs' hw')]
      · intro hw
        exact ⟨p.invFun w, ⟨w, hw, rfl⟩, p.right_inv w (hs' hw)⟩
    have h := p.map_edge_iff (s'.image p.invFun) hsSub
    rw [hImg] at h
    exact h.symm

/-- Extend a finite partial isomorphism `p` between spanning `t`-uniform hypergraphs to include a
specified vertex `x : V` in its domain, using property `(★_t)` on `H₂`. -/
private theorem PartialIso.extend_forth [Infinite W] [DecidableEq W]
    {t : ℕ} (ht : 2 ≤ t) {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (hu₁ : H₁.IsUniform t) (hu₂ : H₂.IsUniform t)
    (he₂ : HasUniformExtensionProperty H₂ t)
    (p : PartialIso H₁ H₂) (x : V) :
    ∃ p' : PartialIso H₁ H₂,
      p.dom ⊆ p'.dom ∧ x ∈ p'.dom ∧
      (∀ v ∈ p.dom, p'.toFun v = p.toFun v) ∧
      (∀ w ∈ p.dom.image p.toFun, p'.invFun w = p.invFun w) := by
  classical
  by_cases hx : x ∈ p.dom
  · exact ⟨p, Finset.Subset.rfl, hx, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · let subs : Finset (Finset V) := p.dom.powersetCard (t - 1)
    let mkW : ∀ s ∈ subs, {u : Finset W // u.card = t - 1} := fun s hs ↦
      ⟨s.image p.toFun, by
        rw [p.card_image (Finset.mem_powersetCard.mp hs).1, (Finset.mem_powersetCard.mp hs).2]⟩
    let A : Finset {u : Finset W // u.card = t - 1} :=
      (subs.filter fun s : Finset V ↦ insert x (s : Set V) ∈ E(H₁)).attach.image fun s ↦
        mkW s.1 (Finset.mem_filter.mp s.2).1
    let B : Finset {u : Finset W // u.card = t - 1} :=
      (subs.filter fun s : Finset V ↦ insert x (s : Set V) ∉ E(H₁)).attach.image fun s ↦
        mkW s.1 (Finset.mem_filter.mp s.2).1
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro u huA huB
      rcases Finset.mem_image.mp huA with ⟨⟨s₁, hs₁⟩, -, rfl⟩
      rcases Finset.mem_image.mp huB with ⟨⟨s₂, hs₂⟩, -, hEq⟩
      have hSub₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs₁).1).1
      have hSub₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs₂).1).1
      have hImgEq : s₂.image p.toFun = s₁.image p.toFun := congrArg Subtype.val hEq
      have hSetEq : s₁ = s₂ := by
        ext z
        refine ⟨fun hz₁ ↦ ?_, fun hz₂ ↦ ?_⟩
        · have hmem : p.toFun z ∈ s₂.image p.toFun :=
            hImgEq ▸ Finset.mem_image_of_mem p.toFun hz₁
          rcases Finset.mem_image.mp hmem with ⟨z', hz', hzz'⟩
          exact (p.injOn (hSub₂ hz') (hSub₁ hz₁) hzz') ▸ hz'
        · have hmem : p.toFun z ∈ s₁.image p.toFun :=
            hImgEq.symm ▸ Finset.mem_image_of_mem p.toFun hz₂
          rcases Finset.mem_image.mp hmem with ⟨z', hz', hzz'⟩
          exact (p.injOn (hSub₁ hz') (hSub₂ hz₂) hzz') ▸ hz'
      exact (Finset.mem_filter.mp hs₂).2 (hSetEq ▸ (Finset.mem_filter.mp hs₁).2)
    obtain ⟨y, hyNot, hyA, hyB⟩ :=
      he₂.exists_notMem_finset ht hu₂ hAB (p.dom.image p.toFun)
    let f' : V → W := fun v ↦ if v = x then y else p.toFun v
    let g' : W → V := fun w ↦ if w = y then x else p.invFun w
    have hImgEq : ∀ s : Finset V, s ⊆ p.dom → s.image f' = s.image p.toFun := fun s hs ↦
      Finset.image_congr fun z hz ↦ by
        have hzx : z ≠ x := fun h ↦ hx (h ▸ hs hz)
        simp [f', hzx]
    refine ⟨{
      dom := insert x p.dom
      toFun := f'
      invFun := g'
      left_inv := fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hvDom
        · simp [f', g']
        · have hvx : v ≠ x := fun h ↦ hx (h ▸ hvDom)
          have hvy : p.toFun v ≠ y := fun h ↦ hyNot (h ▸ Finset.mem_image_of_mem p.toFun hvDom)
          simp [f', g', hvx, hvy, p.left_inv v hvDom]
      right_inv := fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        rcases Finset.mem_insert.mp hv with rfl | hvDom
        · simp [f', g']
        · have hvx : v ≠ x := fun h ↦ hx (h ▸ hvDom)
          have hvy : p.toFun v ≠ y := fun h ↦ hyNot (h ▸ Finset.mem_image_of_mem p.toFun hvDom)
          simp [f', g', hvx, hvy, p.left_inv v hvDom]
      map_edge_iff := fun s hs ↦ by
        by_cases hxs : x ∈ s
        · let s₀ : Finset V := s.erase x
          have hs₀Sub : s₀ ⊆ p.dom := fun z hz ↦ by
            rcases Finset.mem_insert.mp (hs (Finset.mem_of_mem_erase hz)) with rfl | h
            · exact ((Finset.mem_erase.mp hz).1 rfl).elim
            · exact h
          have hsEq : s = insert x s₀ := (Finset.insert_erase hxs).symm
          have hImgS : s.image f' = insert y (s₀.image p.toFun) := by
            rw [hsEq, Finset.image_insert, hImgEq s₀ hs₀Sub]
            simp [f']
          by_cases hcard : s₀.card = t - 1
          · have hs₀Subs : s₀ ∈ subs := Finset.mem_powersetCard.mpr ⟨hs₀Sub, hcard⟩
            rw [hImgS, hsEq, Finset.coe_insert, Finset.coe_insert]
            by_cases hEdge : insert x (s₀ : Set V) ∈ E(H₁)
            · have hmemA : mkW s₀ hs₀Subs ∈ A :=
                Finset.mem_image.mpr ⟨⟨s₀, Finset.mem_filter.mpr ⟨hs₀Subs, hEdge⟩⟩,
                  Finset.mem_attach _ _, rfl⟩
              exact iff_of_true hEdge (hyA _ hmemA)
            · have hmemB : mkW s₀ hs₀Subs ∈ B :=
                Finset.mem_image.mpr ⟨⟨s₀, Finset.mem_filter.mpr ⟨hs₀Subs, hEdge⟩⟩,
                  Finset.mem_attach _ _, rfl⟩
              exact iff_of_false hEdge (hyB _ hmemB)
          · have hnot₁ : (s : Set V) ∉ E(H₁) := fun h ↦ by
              have hc := hu₁.ncard_eq h
              have hsCard : s.card = s₀.card + 1 := by
                rw [hsEq, Finset.card_insert_of_notMem (Finset.notMem_erase x s)]
              rw [Set.ncard_coe_finset, hsCard] at hc
              omega
            have hnot₂ : (s.image f' : Set W) ∉ E(H₂) := fun h ↦ by
              have hc := hu₂.ncard_eq h
              have hyNotS₀ : y ∉ s₀.image p.toFun := fun hm ↦
                hyNot (Finset.image_subset_image hs₀Sub hm)
              rw [Set.ncard_coe_finset, hImgS, Finset.card_insert_of_notMem hyNotS₀,
                p.card_image hs₀Sub] at hc
              omega
            exact iff_of_false hnot₁ hnot₂
        · have hsSub : s ⊆ p.dom := fun z hz ↦ by
            rcases Finset.mem_insert.mp (hs hz) with rfl | h
            · exact (hxs hz).elim
            · exact h
          rw [hImgEq s hsSub]
          exact p.map_edge_iff s hsSub
    }, Finset.subset_insert x p.dom, Finset.mem_insert_self x p.dom,
      fun v hv ↦ by
        have hvx : v ≠ x := fun h ↦ hx (h ▸ hv)
        simp [f', hvx],
      fun w hw ↦ by
        have hwy : w ≠ y := fun h ↦ hyNot (h ▸ hw)
        simp [g', hwy]⟩

/-- Extension relation between finite partial isomorphisms. -/
private structure PartialIso.Le [DecidableEq W] {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (p q : PartialIso H₁ H₂) : Prop where
  dom_sub : p.dom ⊆ q.dom
  img_sub : p.dom.image p.toFun ⊆ q.dom.image q.toFun
  toFun_eq : ∀ v ∈ p.dom, q.toFun v = p.toFun v
  invFun_eq : ∀ w ∈ p.dom.image p.toFun, q.invFun w = p.invFun w

private lemma PartialIso.Le.refl [DecidableEq W] {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (p : PartialIso H₁ H₂) : p.Le p :=
  ⟨Finset.Subset.rfl, Finset.Subset.rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private lemma PartialIso.Le.trans [DecidableEq W] {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    {p q r : PartialIso H₁ H₂} (hpq : p.Le q) (hqr : q.Le r) : p.Le r :=
  ⟨hpq.dom_sub.trans hqr.dom_sub, hpq.img_sub.trans hqr.img_sub,
    fun v hv ↦ (hqr.toFun_eq v (hpq.dom_sub hv)).trans (hpq.toFun_eq v hv),
    fun w hw ↦ (hqr.invFun_eq w (hpq.img_sub hw)).trans (hpq.invFun_eq w hw)⟩

private theorem PartialIso.extend_forth_le [Infinite W] [DecidableEq W]
    {t : ℕ} (ht : 2 ≤ t) {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (hu₁ : H₁.IsUniform t) (hu₂ : H₂.IsUniform t)
    (he₂ : HasUniformExtensionProperty H₂ t) (p : PartialIso H₁ H₂) (x : V) :
    ∃ p' : PartialIso H₁ H₂, p.Le p' ∧ x ∈ p'.dom := by
  obtain ⟨p', hdom, hx, hto, hinv⟩ := p.extend_forth ht hu₁ hu₂ he₂ x
  refine ⟨p', ⟨hdom, fun w hw ↦ ?_, hto, hinv⟩, hx⟩
  rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
  rw [← hto v hv]
  exact Finset.mem_image_of_mem _ (hdom hv)

private theorem PartialIso.extend_back_le [Infinite V] [DecidableEq W]
    {t : ℕ} (ht : 2 ≤ t) {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (hu₁ : H₁.IsUniform t) (hu₂ : H₂.IsUniform t)
    (he₁ : HasUniformExtensionProperty H₁ t) (p : PartialIso H₁ H₂) (y : W) :
    ∃ p' : PartialIso H₁ H₂, p.Le p' ∧ y ∈ p'.dom.image p'.toFun := by
  classical
  obtain ⟨q, hqdom, hy, hqto, hqinv⟩ := p.symm.extend_forth ht hu₂ hu₁ he₁ y
  refine ⟨q.symm, ⟨fun v hv ↦ ?_, fun w hw ↦ ?_, fun v hv ↦ ?_, hqto⟩, ?_⟩
  · have hw : p.toFun v ∈ q.dom := hqdom (Finset.mem_image_of_mem _ hv)
    have hinv : q.toFun (p.toFun v) = v := by
      rw [hqto _ (Finset.mem_image_of_mem _ hv)]
      exact p.left_inv v hv
    exact hinv ▸ Finset.mem_image_of_mem q.toFun hw
  · have hwq : w ∈ q.dom := hqdom hw
    exact (q.left_inv w hwq) ▸
      Finset.mem_image_of_mem q.invFun (Finset.mem_image_of_mem q.toFun hwq)
  · have hvImg : v ∈ p.symm.dom.image p.symm.toFun :=
      (p.left_inv v hv) ▸ Finset.mem_image_of_mem p.invFun (Finset.mem_image_of_mem _ hv)
    exact hqinv v hvImg
  · exact (q.left_inv y hy) ▸
      Finset.mem_image_of_mem q.invFun (Finset.mem_image_of_mem q.toFun hy)

/-- **Cantor back-and-forth uniqueness for the Random `t`-Hypergraph.** Any two countably infinite
spanning `t`-uniform hypergraphs (`2 ≤ t`) satisfying property `(★_t)` are isomorphic. -/
theorem nonempty_iso_of_hasUniformExtensionProperty
    [Countable V] [Infinite V] [Countable W] [Infinite W]
    {t : ℕ} (ht : 2 ≤ t) {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (hV₁ : V(H₁) = Set.univ) (hV₂ : V(H₂) = Set.univ)
    (hu₁ : H₁.IsUniform t) (hu₂ : H₂.IsUniform t)
    (he₁ : HasUniformExtensionProperty H₁ t) (he₂ : HasUniformExtensionProperty H₂ t) :
    Nonempty (H₁.Iso H₂) := by
  classical
  obtain ⟨eV, heV⟩ := exists_surjective_nat V
  obtain ⟨eW, heW⟩ := exists_surjective_nat W
  let step : ℕ → PartialIso H₁ H₂ → PartialIso H₁ H₂ := fun n p ↦
    if n % 2 = 0 then (p.extend_forth_le ht hu₁ hu₂ he₂ (eV (n / 2))).choose
    else (p.extend_back_le ht hu₁ hu₂ he₁ (eW (n / 2))).choose
  let chain : ℕ → PartialIso H₁ H₂ :=
    Nat.rec (PartialIso.empty H₁ H₂ (by omega) hu₁ hu₂) step
  have hstep : ∀ n, (chain n).Le (chain (n + 1)) := fun n ↦ by
    change (chain n).Le (step n (chain n))
    dsimp only [step]
    split_ifs
    · exact ((chain n).extend_forth_le ht hu₁ hu₂ he₂ (eV (n / 2))).choose_spec.1
    · exact ((chain n).extend_back_le ht hu₁ hu₂ he₁ (eW (n / 2))).choose_spec.1
  have hmono : ∀ {m n}, m ≤ n → (chain m).Le (chain n) := by
    intro m n hmn
    induction hmn with
    | refl => exact PartialIso.Le.refl (chain m)
    | step _ ih => exact ih.trans (hstep _)
  have hcovV : ∀ v : V, ∃ n, v ∈ (chain n).dom := fun v ↦ by
    obtain ⟨k, rfl⟩ := heV v
    refine ⟨2 * k + 1, ?_⟩
    change eV k ∈ (step (2 * k) (chain (2 * k))).dom
    dsimp only [step]
    have heven : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    split_ifs
    rw [hdiv]
    exact ((chain (2 * k)).extend_forth_le ht hu₁ hu₂ he₂ (eV k)).choose_spec.2
  have hcovW : ∀ w : W, ∃ n, w ∈ (chain n).dom.image (chain n).toFun := fun w ↦ by
    obtain ⟨k, rfl⟩ := heW w
    refine ⟨2 * k + 2, ?_⟩
    change eW k ∈ (step (2 * k + 1) (chain (2 * k + 1))).dom.image
      (step (2 * k + 1) (chain (2 * k + 1))).toFun
    dsimp only [step]
    have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    split_ifs
    rw [hdiv]
    exact ((chain (2 * k + 1)).extend_back_le ht hu₁ hu₂ he₁ (eW k)).choose_spec.2
  let F : V → W := fun v ↦ (chain (hcovV v).choose).toFun v
  let G : W → V := fun w ↦ (chain (hcovW w).choose).invFun w
  have hF_eq : ∀ n, ∀ v ∈ (chain n).dom, F v = (chain n).toFun v := fun n v hv ↦ by
    rcases le_total (hcovV v).choose n with hle | hle
    · exact ((hmono hle).toFun_eq v (hcovV v).choose_spec).symm
    · exact (hmono hle).toFun_eq v hv
  have hG_eq : ∀ n, ∀ w ∈ (chain n).dom.image (chain n).toFun, G w = (chain n).invFun w :=
    fun n w hw ↦ by
      rcases le_total (hcovW w).choose n with hle | hle
      · exact ((hmono hle).invFun_eq w (hcovW w).choose_spec).symm
      · exact (hmono hle).invFun_eq w hw
  let eqv : V ≃ W :=
    { toFun := F
      invFun := G
      left_inv := fun v ↦ by
        obtain ⟨n, hn⟩ := hcovV v
        rw [hF_eq n v hn, hG_eq n _ (Finset.mem_image_of_mem _ hn), (chain n).left_inv v hn]
      right_inv := fun w ↦ by
        obtain ⟨n, hn⟩ := hcovW w
        rw [hG_eq n w hn]
        rcases Finset.mem_image.mp hn with ⟨v, hv, rfl⟩
        rw [(chain n).left_inv v hv, hF_eq n v hv] }
  refine ⟨Iso.ofSpanningEquiv hV₁ hV₂ eqv fun s ↦ ?_⟩
  by_cases hfin : s.Finite
  · set sf : Finset V := hfin.toFinset
    let n : ℕ := sf.sup fun v ↦ (hcovV v).choose
    have hn : sf ⊆ (chain n).dom := fun v hv ↦
      (hmono (Finset.le_sup (f := fun v ↦ (hcovV v).choose) hv)).dom_sub (hcovV v).choose_spec
    have hcoe : (sf : Set V) = s := hfin.coe_toFinset
    have hImg : eqv '' (sf : Set V) = ((sf.image (chain n).toFun : Finset W) : Set W) := by
      rw [Finset.coe_image]
      ext w
      simp only [Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨v, hv, hvw⟩ ↦ ⟨v, hv, (hF_eq n v (hn hv)).symm.trans hvw⟩,
        fun ⟨v, hv, hvw⟩ ↦ ⟨v, hv, (hF_eq n v (hn hv)).trans hvw⟩⟩
    rw [← hcoe, hImg]
    exact (chain n).map_edge_iff sf hn
  · have hnot₁ : s ∉ E(H₁) := fun h ↦ hfin (hu₁.finite_of_mem h)
    have hnot₂ : eqv '' s ∉ E(H₂) := fun h ↦
      hfin ((Set.finite_image_iff eqv.injective.injOn).mp (hu₂.finite_of_mem h))
    exact iff_of_false hnot₁ hnot₂

/-- **Characterization of the countable Random `t`-Hypergraph (`2 ≤ t`).** A countably infinite
spanning `t`-uniform hypergraph is isomorphic to `radoHypergraph t` if and only if it satisfies
property `(★_t)`. -/
theorem nonempty_iso_radoHypergraph_iff [Countable V] [Infinite V] {t : ℕ} (ht : 2 ≤ t)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hu : H.IsUniform t) :
    Nonempty (H.Iso (radoHypergraph t)) ↔ HasUniformExtensionProperty H t := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun hH ↦ ?_⟩
  · exact (Iso.hasUniformExtensionProperty_iff hV (radoHypergraph_vertexSet t) φ).mpr
      (hasUniformExtensionProperty_radoHypergraph ht)
  · exact nonempty_iso_of_hasUniformExtensionProperty ht hV (radoHypergraph_vertexSet t)
      hu (isUniform_radoHypergraph t) hH (hasUniformExtensionProperty_radoHypergraph ht)

end BackAndForth

end Hypergraph

end Papers.arxiv_2405_16142
