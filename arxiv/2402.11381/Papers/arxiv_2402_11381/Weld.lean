/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Coleman, Gabrielle Fischberg, Charles
   Gong, Joshua Harrington, Tony W. H. Wong, "Paired $(n-1)$-to-$(n-1)$ disjoint path covers in
   bipartite transposition-like graphs", arXiv:2402.11381, https://arxiv.org/abs/2402.11381,
   DOI: https://doi.org/10.1016/j.dam.2025.07.038. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Defs
public import Papers.arxiv_2402_11381.Cayley

import Mathlib.Algebra.BigOperators.Fin

/-!
# Graph Welds

This module formalizes graph welds (`IsWeld`), corresponding to the notion of welding
a family of graphs $G_i$ along pairwise perfect matchings between every pair of distinct layers
$L_i$ and $L_j$. We build the layer-index and layer-neighbor bijection API, cardinality and
finiteness consequences, connectedness and equitable-bipartition inheritance, induced subwelds and
isomorphism transport, and connect the theory to Cayley transposition graphs
`transpositionGraph`.

## Main declarations

* `IsWeld`, `isWeld_def`, `IsWeld.pairwise_disjoint`,
  `IsWeld.iUnion_eq`, `IsWeld.existsUnique_adj`,
  `IsWeld.exists_mem`, `IsWeld.mem_inj`: the graph weld predicate and its
  fundamental layer-partition properties.
* `IsWeld.layerIndex`, `IsWeld.mem_layerIndex`,
  `IsWeld.layerIndex_eq_iff`, `IsWeld.layerNeighbor`,
  `IsWeld.layerNeighbor_mem`, `IsWeld.layerNeighbor_self`,
  `IsWeld.adj_layerNeighbor`, `IsWeld.layerNeighbor_eq_iff`,
  `IsWeld.layerNeighbor_layerNeighbor`,
  `IsWeld.layerNeighbor_injective_on`,
  `IsWeld.layerNeighbor_eq_layerNeighbor_iff`,
  `IsWeld.layerNeighborEquiv`: the layer index $\tau(v)$ and cross-layer matching
  neighbor map $v^*$, together with the resulting layer equivalences $L_i \simeq L_j$.
* `IsWeld.ncard_layer_eq`, `IsWeld.natCard_layer_eq`,
  `IsWeld.finite_of_layers`,
  `IsWeld.natCard_eq`: cardinality equality across layers, finiteness transfer, and
  total vertex count $|V| = |\iota| \cdot |L_{i_0}|$.
* `IsWeld.preconnected_of_layer`, `IsWeld.connected_of_layer`,
  `IsWeld.layerNeighbor_mem_bipartition_iff`,
  `IsWeld.ncard_layer_inter_bipartition_eq`,
  `IsWeld.isEquitableBipartition_of_layers`,
  `IsWeld.isEquitableBipartition_of_three_le_natCard`,
  `IsWeld.isEquitableBipartition_of_card_eq_two`,
  `IsWeld.isEquitableBipartition_of_two_le_natCard`: connectedness and equitability
  of bipartite welds (covering both $\ge 3$ layers and $2$ layers).
* `IsWeld.induce_biUnion`, `induceBiUnionLayerIso`,
  `IsWeld.iso_transport`, `iso_isWeld_iff`,
  `IsWeld.isEmpty_of_isEmpty`: subweld restriction, isomorphism transport, and empty
  index sets.
* `isWeld_transpositionGraph`, `transpositionLayerThreeIso`,
  `isWeld_transpositionGraph_three`, `preconnected_transpositionGraph`,
  `isEquitableBipartition_transpositionGraph`: weld structure of Cayley transposition
  graphs and concrete rank-$3$ witness.

## Source correspondence

* `main.tex` (`\label{sec:intro}` Definition 1.2):
  * Definition of graph weld (`IsWeld`, `isWeld_def`).
  * Layer index $\tau(v)$ and unique cross-layer neighbor $v^*$ (`IsWeld.layerIndex`,
    `IsWeld.layerNeighbor`, `IsWeld.layerNeighborEquiv`).
  * Bipartition equitability for welds of $\ge 3$ layers and of $2$ layers
    (`IsWeld.isEquitableBipartition_of_three_le_natCard`,
    `IsWeld.isEquitableBipartition_of_card_eq_two`,
    `IsWeld.isEquitableBipartition_of_two_le_natCard`, `IsWeld.isEquitableBipartition_of_layers`).
  * Cayley transposition graph $\Gamma(S_{n+1}, \mathcal{T}_{n+1})$ as a weld of $n+1$ layers
    (`isWeld_transpositionGraph`, `isWeld_transpositionGraph_three`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_11381

open SimpleGraph

section WeldDef

variable {V ι : Type*} {G : SimpleGraph V} {L : ι → Set V}

/-- A graph `G` is a weld of a family of vertex subsets `L : ι → Set V` if the sets `L i` are
pairwise disjoint, cover `Set.univ`, and between any two distinct layers `L i` and `L j`, every
vertex in `L i` has a unique neighbor in `L j`. -/
def IsWeld {V ι : Type*} (G : SimpleGraph V) (L : ι → Set V) : Prop :=
  Pairwise (Function.onFun Disjoint L) ∧
    (⋃ i, L i) = Set.univ ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ v ∈ L i, ∃! u ∈ L j, G.Adj v u

/-- Definitional expansion of `IsWeld`. -/
theorem isWeld_def :
    IsWeld G L ↔
      Pairwise (Function.onFun Disjoint L) ∧
        (⋃ i, L i) = Set.univ ∧
          ∀ ⦃i j : ι⦄, i ≠ j → ∀ v ∈ L i, ∃! u ∈ L j, G.Adj v u :=
  Iff.rfl

/-- Distinct layers in a weld are disjoint. -/
theorem IsWeld.pairwise_disjoint (h : IsWeld G L) : Pairwise (Function.onFun Disjoint L) :=
  h.1

/-- The layers of a weld cover the entire vertex set. -/
theorem IsWeld.iUnion_eq (h : IsWeld G L) : (⋃ i, L i) = Set.univ :=
  h.2.1

/-- Between distinct layers `i ≠ j`, every vertex in `L i` has a unique neighbor in `L j`. -/
theorem IsWeld.existsUnique_adj (h : IsWeld G L) {i j : ι} (hij : i ≠ j) {v : V}
    (hv : v ∈ L i) : ∃! u ∈ L j, G.Adj v u :=
  h.2.2 hij v hv

/-- Every vertex belongs to at least one layer of a weld. -/
theorem IsWeld.exists_mem (h : IsWeld G L) (v : V) : ∃ i, v ∈ L i := by
  have hv : v ∈ ⋃ i, L i := by
    rw [h.iUnion_eq]
    trivial
  exact Set.mem_iUnion.mp hv

/-- A vertex belongs to at most one layer of a weld. -/
theorem IsWeld.mem_inj (h : IsWeld G L) {i j : ι} {v : V} (hi : v ∈ L i) (hj : v ∈ L j) :
    i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (h.pairwise_disjoint hij) hi hj

end WeldDef

section LayerNeighbor

variable {V ι : Type*} {G : SimpleGraph V} {L : ι → Set V}

/-- The unique layer index `i : ι` such that `v ∈ L i` in a weld `IsWeld G L`. -/
noncomputable def IsWeld.layerIndex (h : IsWeld G L) (v : V) : ι :=
  (h.exists_mem v).choose

/-- Every vertex belongs to the layer indexed by `h.layerIndex v`. -/
@[simp]
theorem IsWeld.mem_layerIndex (h : IsWeld G L) (v : V) : v ∈ L (h.layerIndex v) :=
  (h.exists_mem v).choose_spec

/-- `h.layerIndex v = i` if and only if `v ∈ L i`. -/
@[simp]
theorem IsWeld.layerIndex_eq_iff (h : IsWeld G L) {v : V} {i : ι} :
    h.layerIndex v = i ↔ v ∈ L i :=
  ⟨fun hEq ↦ hEq ▸ h.mem_layerIndex v, fun hv ↦ h.mem_inj (h.mem_layerIndex v) hv⟩

/-- The cross-layer neighbor map of a weld `IsWeld G L`: sends `(v, j)` to `v` when
`j = h.layerIndex v`, and otherwise to the unique neighbor of `v` in `L j`. -/
noncomputable def IsWeld.layerNeighbor (h : IsWeld G L) (v : V) (j : ι) : V := by
  classical
  exact if hj : j = h.layerIndex v then v
    else (h.existsUnique_adj (Ne.symm hj) (h.mem_layerIndex v)).choose

/-- When `j = h.layerIndex v`, `h.layerNeighbor v j` equals `v`. -/
theorem IsWeld.layerNeighbor_of_eq (h : IsWeld G L) {v : V} {j : ι}
    (hj : j = h.layerIndex v) : h.layerNeighbor v j = v := by
  classical
  dsimp [layerNeighbor]
  split_ifs
  rfl

/-- `h.layerNeighbor v (h.layerIndex v)` equals `v`. -/
@[simp]
theorem IsWeld.layerNeighbor_self (h : IsWeld G L) (v : V) :
    h.layerNeighbor v (h.layerIndex v) = v :=
  h.layerNeighbor_of_eq rfl

/-- `h.layerNeighbor v j` always belongs to layer `L j`. -/
@[simp]
theorem IsWeld.layerNeighbor_mem (h : IsWeld G L) (v : V) (j : ι) :
    h.layerNeighbor v j ∈ L j := by
  by_cases hj : j = h.layerIndex v
  · rw [h.layerNeighbor_of_eq hj, hj]
    exact h.mem_layerIndex v
  · classical
    dsimp [layerNeighbor]
    split_ifs
    exact ((h.existsUnique_adj (Ne.symm hj) (h.mem_layerIndex v)).choose_spec).1.1

/-- The layer index of `h.layerNeighbor v j` is `j`. -/
theorem IsWeld.layerIndex_layerNeighbor (h : IsWeld G L) (v : V) (j : ι) :
    h.layerIndex (h.layerNeighbor v j) = j :=
  h.layerIndex_eq_iff.mpr (h.layerNeighbor_mem v j)

/-- For `j ≠ h.layerIndex v`, `v` is adjacent to `h.layerNeighbor v j`. -/
theorem IsWeld.adj_layerNeighbor (h : IsWeld G L) {v : V} {j : ι}
    (hj : j ≠ h.layerIndex v) : G.Adj v (h.layerNeighbor v j) := by
  classical
  dsimp [layerNeighbor]
  split_ifs with hc
  · exact absurd hc hj
  · exact ((h.existsUnique_adj (Ne.symm hj) (h.mem_layerIndex v)).choose_spec).1.2

/-- When `j ≠ h.layerIndex v`, `h.layerNeighbor v j = u` if and only if `u ∈ L j` and
`G.Adj v u`. -/
theorem IsWeld.layerNeighbor_eq_iff (h : IsWeld G L) {v u : V} {j : ι}
    (hj : j ≠ h.layerIndex v) : h.layerNeighbor v j = u ↔ u ∈ L j ∧ G.Adj v u := by
  constructor
  · rintro rfl
    exact ⟨h.layerNeighbor_mem v j, h.adj_layerNeighbor hj⟩
  · rintro ⟨hu, hadj⟩
    classical
    dsimp [layerNeighbor]
    split_ifs with hc
    · exact absurd hc hj
    · exact ((h.existsUnique_adj (Ne.symm hj)
        (h.mem_layerIndex v)).choose_spec).2 u ⟨hu, hadj⟩ |>.symm

/-- Taking the cross-layer neighbor into `L j` and back into `L (h.layerIndex v)` returns `v`. -/
@[simp]
theorem IsWeld.layerNeighbor_layerNeighbor (h : IsWeld G L) (v : V) (j : ι) :
    h.layerNeighbor (h.layerNeighbor v j) (h.layerIndex v) = v := by
  by_cases hj : j = h.layerIndex v
  · rw [h.layerNeighbor_of_eq hj, h.layerNeighbor_self]
  · have hidx : h.layerIndex v ≠ h.layerIndex (h.layerNeighbor v j) := by
      rw [h.layerIndex_layerNeighbor]
      exact Ne.symm hj
    exact (h.layerNeighbor_eq_iff hidx).mpr
      ⟨h.mem_layerIndex v, (h.adj_layerNeighbor hj).symm⟩

/-- Variant of `IsWeld.layerNeighbor_layerNeighbor` using an explicit layer membership `v ∈ L i`. -/
theorem IsWeld.layerNeighbor_layerNeighbor_of_mem (h : IsWeld G L) {i : ι} (j : ι) {v : V}
    (hv : v ∈ L i) : h.layerNeighbor (h.layerNeighbor v j) i = v := by
  rw [← h.layerIndex_eq_iff.mpr hv]
  exact h.layerNeighbor_layerNeighbor v j

/-- On each layer `L i`, the cross-layer neighbor map into `L j` is injective. -/
theorem IsWeld.layerNeighbor_injective_on (h : IsWeld G L) (i j : ι) :
    Set.InjOn (fun v ↦ h.layerNeighbor v j) (L i) := by
  intro u hu v hv hEq
  dsimp only at hEq
  calc
    u = h.layerNeighbor (h.layerNeighbor u j) i := (h.layerNeighbor_layerNeighbor_of_mem j hu).symm
    _ = h.layerNeighbor (h.layerNeighbor v j) i := by rw [hEq]
    _ = v := h.layerNeighbor_layerNeighbor_of_mem j hv

/-- For vertices `u, v ∈ L i`, `h.layerNeighbor u j = h.layerNeighbor v j` if and only if
`u = v`. -/
theorem IsWeld.layerNeighbor_eq_layerNeighbor_iff (h : IsWeld G L) {i j : ι} {u v : V}
    (hu : u ∈ L i) (hv : v ∈ L i) : h.layerNeighbor u j = h.layerNeighbor v j ↔ u = v :=
  (h.layerNeighbor_injective_on i j).eq_iff hu hv

/-- The bijection `↥(L i) ≃ ↥(L j)` induced by the cross-layer matching between layers `i` and
`j`. -/
noncomputable def IsWeld.layerNeighborEquiv (h : IsWeld G L) (i j : ι) : ↥(L i) ≃ ↥(L j) where
  toFun v := ⟨h.layerNeighbor v.1 j, h.layerNeighbor_mem v.1 j⟩
  invFun w := ⟨h.layerNeighbor w.1 i, h.layerNeighbor_mem w.1 i⟩
  left_inv v := Subtype.ext (h.layerNeighbor_layerNeighbor_of_mem j v.2)
  right_inv w := Subtype.ext (h.layerNeighbor_layerNeighbor_of_mem i w.2)

@[simp]
lemma IsWeld.layerNeighborEquiv_apply (h : IsWeld G L) (i j : ι) (v : L i) :
    (h.layerNeighborEquiv i j v : V) = h.layerNeighbor v.1 j :=
  rfl

@[simp]
lemma IsWeld.layerNeighborEquiv_symm_apply (h : IsWeld G L) (i j : ι) (w : L j) :
    ((h.layerNeighborEquiv i j).symm w : V) = h.layerNeighbor w.1 i :=
  rfl

lemma IsWeld.layerNeighborEquiv_symm (h : IsWeld G L) (i j : ι) :
    (h.layerNeighborEquiv i j).symm = h.layerNeighborEquiv j i :=
  rfl

@[simp]
lemma IsWeld.layerNeighborEquiv_self (h : IsWeld G L) (i : ι) :
    h.layerNeighborEquiv i i = Equiv.refl ↥(L i) := by
  ext v
  simp [h.layerNeighbor_of_eq (h.layerIndex_eq_iff.mpr v.2).symm]

/-- Any two layers of a weld have equal `Set.ncard`. -/
theorem IsWeld.ncard_layer_eq (h : IsWeld G L) (i j : ι) : (L i).ncard = (L j).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (h.layerNeighborEquiv i j)

/-- Any two layers of a weld have equal `Nat.card`. -/
theorem IsWeld.natCard_layer_eq (h : IsWeld G L) (i j : ι) : Nat.card (L i) = Nat.card (L j) :=
  Nat.card_congr (h.layerNeighborEquiv i j)

/-- If the index type of a weld is finite and every layer is finite, then the ambient vertex type
is finite. -/
theorem IsWeld.finite_of_layers (h : IsWeld G L) [Finite ι] (hfin : ∀ i, Finite (L i)) :
    Finite V := by
  have huniv : (Set.univ : Set V).Finite := by
    rw [← h.iUnion_eq]
    exact Set.finite_iUnion fun i ↦ Set.finite_coe_iff.mp (hfin i)
  exact Set.finite_univ_iff.mp huniv

private noncomputable def IsWeld.equivProd (h : IsWeld G L) (i₀ : ι) : V ≃ ι × ↥(L i₀) where
  toFun v := (h.layerIndex v, ⟨h.layerNeighbor v i₀, h.layerNeighbor_mem v i₀⟩)
  invFun p := h.layerNeighbor p.2.1 p.1
  left_inv v := h.layerNeighbor_layerNeighbor v i₀
  right_inv p := by
    ext
    · exact h.layerIndex_layerNeighbor p.2.1 p.1
    · exact h.layerNeighbor_layerNeighbor_of_mem p.1 p.2.2

/-- Total vertex cardinality of a weld indexed by a `Fintype` equals `Fintype.card ι` times the
cardinality of any single layer `L i₀`. -/
theorem IsWeld.natCard_eq (h : IsWeld G L) [Fintype ι] (i₀ : ι) :
    Nat.card V = Fintype.card ι * (L i₀).ncard := by
  rw [Nat.card_congr (h.equivProd i₀), Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

end LayerNeighbor

section ConnectivityAndBipartition

variable {V ι : Type*} {G : SimpleGraph V} {L : ι → Set V}

private theorem IsWeld.reachable_layerNeighbor (h : IsWeld G L) (v : V) (j : ι) :
    G.Reachable v (h.layerNeighbor v j) := by
  by_cases hj : j = h.layerIndex v
  · rw [h.layerNeighbor_of_eq hj]
  · exact (h.adj_layerNeighbor hj).reachable

/-- If one induced layer `G.induce (L i₀)` of a weld is preconnected, then the entire weld `G` is
preconnected. -/
theorem IsWeld.preconnected_of_layer (h : IsWeld G L) {i₀ : ι}
    (hc : (G.induce (L i₀)).Preconnected) : G.Preconnected := by
  intro u v
  have hmid : (G.induce (L i₀)).Reachable
      ⟨h.layerNeighbor u i₀, h.layerNeighbor_mem u i₀⟩
      ⟨h.layerNeighbor v i₀, h.layerNeighbor_mem v i₀⟩ :=
    hc _ _
  have hmap : G.Reachable (h.layerNeighbor u i₀) (h.layerNeighbor v i₀) :=
    hmid.map (Embedding.induce (L i₀)).toHom
  exact (h.reachable_layerNeighbor u i₀).trans (hmap.trans (h.reachable_layerNeighbor v i₀).symm)

/-- If one induced layer `G.induce (L i₀)` of a weld is connected, then the entire weld `G` is
connected. -/
theorem IsWeld.connected_of_layer (h : IsWeld G L) {i₀ : ι}
    (hc : (G.induce (L i₀)).Connected) : G.Connected where
  preconnected := h.preconnected_of_layer hc.preconnected
  nonempty := ⟨hc.nonempty.some.1⟩

/-- In a bipartite weld with bipartition `(V₁, V₂)`, stepping along a cross-layer edge (`j ≠
h.layerIndex v`) swaps the color class of `v`. -/
theorem IsWeld.layerNeighbor_mem_bipartition_iff (h : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {v : V} {j : ι} (hj : j ≠ h.layerIndex v) :
    (h.layerNeighbor v j ∈ V₂ ↔ v ∈ V₁) ∧ (h.layerNeighbor v j ∈ V₁ ↔ v ∈ V₂) := by
  have hadj : G.Adj v (h.layerNeighbor v j) := h.adj_layerNeighbor hj
  exact ⟨⟨fun hn ↦ hbip.mem_of_mem_adj' hn hadj.symm, fun hv ↦ hbip.mem_of_mem_adj hv hadj⟩,
    ⟨fun hn ↦ hbip.mem_of_mem_adj hn hadj.symm, fun hv ↦ hbip.mem_of_mem_adj' hv hadj⟩⟩

/-- In a bipartite weld with bipartition `(V₁, V₂)`, any two distinct layers `i ≠ j` have swapped
color-class cardinalities. -/
theorem IsWeld.ncard_layer_inter_bipartition_eq (h : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {i j : ι} (hij : i ≠ j) :
    (L i ∩ V₁).ncard = (L j ∩ V₂).ncard ∧ (L i ∩ V₂).ncard = (L j ∩ V₁).ncard := by
  have heq : ∀ {A B : Set V}, G.IsFullBipartition A B →
      (L i ∩ A).ncard = (L j ∩ B).ncard := fun {A B} hAB ↦ by
    let e : ↥(L i ∩ A) ≃ ↥(L j ∩ B) :=
      { toFun := fun v ↦
          ⟨h.layerNeighbor v.1 j, h.layerNeighbor_mem v.1 j,
            (h.layerNeighbor_mem_bipartition_iff hAB
              (by rw [h.layerIndex_eq_iff.mpr v.2.1]; exact hij.symm)).1.mpr v.2.2⟩
        invFun := fun w ↦
          ⟨h.layerNeighbor w.1 i, h.layerNeighbor_mem w.1 i,
            (h.layerNeighbor_mem_bipartition_iff hAB
              (by rw [h.layerIndex_eq_iff.mpr w.2.1]; exact hij)).2.mpr w.2.2⟩
        left_inv := fun v ↦ Subtype.ext (h.layerNeighbor_layerNeighbor_of_mem j v.2.1)
        right_inv := fun w ↦ Subtype.ext (h.layerNeighbor_layerNeighbor_of_mem i w.2.1) }
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e
  exact ⟨heq hbip, heq hbip.symm⟩

private theorem IsWeld.ncard_inter_eq_sum (h : IsWeld G L) [Finite V] [Fintype ι]
    (A : Set V) : A.ncard = ∑ i : ι, (L i ∩ A).ncard := by
  classical
  have hA : A = ⋃ i : ι, L i ∩ A := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hv ↦ ?_, fun ⟨_, _, hv⟩ ↦ hv⟩
    obtain ⟨i, hi⟩ := h.exists_mem v
    exact ⟨i, hi, hv⟩
  have hsub : ∀ s : Finset ι, (⋃ i ∈ s, L i ∩ A).ncard = ∑ i ∈ s, (L i ∩ A).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih, Set.ncard_union_eq]
      refine Set.disjoint_iUnion₂_right.mpr fun i hi ↦ ?_
      have hne : a ≠ i := fun hEq ↦ ha (hEq ▸ hi)
      exact (h.pairwise_disjoint hne).mono Set.inter_subset_left Set.inter_subset_left
  conv_lhs => rw [hA]
  simpa using hsub Finset.univ

/-- If a finite weld `IsWeld G L` has a bipartition `(V₁, V₂)` that is balanced on every layer,
then `(V₁, V₂)` is an equitable bipartition of `G`. -/
theorem IsWeld.isEquitableBipartition_of_layers (h : IsWeld G L) [Finite V] {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (heq : ∀ i, (L i ∩ V₁).ncard = (L i ∩ V₂).ncard) :
    G.IsEquitableBipartition V₁ V₂ := by
  refine isEquitableBipartition_def.mpr ⟨inferInstance, hbip, ?_⟩
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · have h1 : V₁ = ∅ := Set.eq_empty_of_isEmpty V₁
    have h2 : V₂ = ∅ := Set.eq_empty_of_isEmpty V₂
    simp [h1, h2]
  · have hfinι : Finite ι := by
      refine Finite.of_injective (fun i ↦ h.layerNeighbor v₀ i) fun i j hEq ↦ ?_
      have h1 := congrArg h.layerIndex hEq
      rwa [h.layerIndex_layerNeighbor, h.layerIndex_layerNeighbor] at h1
    have : Fintype ι := Fintype.ofFinite ι
    rw [h.ncard_inter_eq_sum V₁, h.ncard_inter_eq_sum V₂]
    exact Finset.sum_congr rfl fun i _ ↦ heq i

/-- In a finite bipartite weld with at least three layers, the bipartition is equitable. -/
theorem IsWeld.isEquitableBipartition_of_three_le_natCard (h : IsWeld G L) [Finite V]
    {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂) (hcard : 3 ≤ Nat.card ι) :
    G.IsEquitableBipartition V₁ V₂ := by
  classical
  have hpos : 0 < Nat.card ι := lt_of_lt_of_le (by decide) hcard
  have hfinι : Finite ι := Nat.finite_of_card_ne_zero hpos.ne'
  have : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at hcard
  refine h.isEquitableBipartition_of_layers hbip fun i ↦ ?_
  have hcard_erase : 2 ≤ (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hcard_erase)
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
  have h1 := (h.ncard_layer_inter_bipartition_eq hbip hij).1
  have h2 := (h.ncard_layer_inter_bipartition_eq hbip hjk).2
  have h3 := (h.ncard_layer_inter_bipartition_eq hbip hik).2
  omega

/-- In a finite bipartite weld with exactly two layers, the bipartition is equitable. -/
theorem IsWeld.isEquitableBipartition_of_card_eq_two (h : IsWeld G L) [Finite V] [Fintype ι]
    {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂) (hcard : Fintype.card ι = 2) :
    G.IsEquitableBipartition V₁ V₂ := by
  refine isEquitableBipartition_def.mpr ⟨inferInstance, hbip, ?_⟩
  let e : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  have hij : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
  have hsum : ∀ A : Set V, A.ncard = (L (e.symm 0) ∩ A).ncard + (L (e.symm 1) ∩ A).ncard := by
    intro A
    rw [h.ncard_inter_eq_sum A, ← Equiv.sum_comp e.symm, Fin.sum_univ_two]
  have hswap := h.ncard_layer_inter_bipartition_eq hbip hij
  rw [hsum V₁, hsum V₂, hswap.1, hswap.2, add_comm]

/-- In a finite bipartite weld with at least two layers, the bipartition is equitable. -/
theorem IsWeld.isEquitableBipartition_of_two_le_natCard (h : IsWeld G L) [Finite V]
    {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂) (hcard : 2 ≤ Nat.card ι) :
    G.IsEquitableBipartition V₁ V₂ := by
  rcases Nat.lt_or_eq_of_le hcard with h3 | h2
  · exact h.isEquitableBipartition_of_three_le_natCard hbip h3
  · have hpos : 0 < Nat.card ι := by omega
    have hfinι : Finite ι := Nat.finite_of_card_ne_zero hpos.ne'
    have : Fintype ι := Fintype.ofFinite ι
    rw [Nat.card_eq_fintype_card] at h2
    exact h.isEquitableBipartition_of_card_eq_two hbip h2.symm

end ConnectivityAndBipartition

section SubweldAndTransport

variable {V ι : Type*} {G : SimpleGraph V} {L : ι → Set V}

/-- Restricting a weld `IsWeld G L` to the union of a subset `J : Set ι` of layers yields a weld
on `G.induce (⋃ i ∈ J, L i)` with layers `fun j : J ↦ Subtype.val ⁻¹' L j.1`. -/
theorem IsWeld.induce_biUnion (h : IsWeld G L) (J : Set ι) :
    IsWeld (G.induce (⋃ i ∈ J, L i)) (fun j : J ↦ Subtype.val ⁻¹' L j.1) := by
  refine isWeld_def.mpr ⟨?_, ?_, ?_⟩
  · intro j₁ j₂ hj
    have hne : j₁.1 ≠ j₂.1 := fun hEq ↦ hj (Subtype.ext hEq)
    exact (h.pairwise_disjoint hne).preimage Subtype.val
  · ext ⟨v, hv⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    obtain ⟨i, hiJ, hiv⟩ := Set.mem_iUnion₂.mp hv
    exact ⟨⟨i, hiJ⟩, hiv⟩
  · rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hj ⟨v, hv⟩ hv₁
    have hne : j₁ ≠ j₂ := fun hEq ↦ hj (Subtype.ext hEq)
    obtain ⟨u, ⟨hu₂, hadj⟩, huniq⟩ := h.existsUnique_adj hne hv₁
    refine ⟨⟨u, Set.mem_biUnion hj₂ hu₂⟩, ⟨hu₂, hadj⟩, ?_⟩
    rintro ⟨w, hw⟩ ⟨hw₂, hadjw⟩
    exact Subtype.ext (huniq w ⟨hw₂, hadjw⟩)

/-- Canonical isomorphism between a layer of the induced subweld `G.induce (⋃ i ∈ J, L i)` and
the induced subgraph `G.induce (L j.1)` in `G`. -/
def induceBiUnionLayerIso (G : SimpleGraph V) (L : ι → Set V) (J : Set ι) (j : J) :
    (G.induce (⋃ i ∈ J, L i)).induce (Subtype.val ⁻¹' L j.1) ≃g G.induce (L j.1) where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, Set.mem_biUnion j.2 y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
lemma induceBiUnionLayerIso_apply (G : SimpleGraph V) (L : ι → Set V) (J : Set ι) (j : J)
    (x : Subtype.val ⁻¹' L j.1) :
    (induceBiUnionLayerIso G L J j x : V) = x.1.1 :=
  rfl

@[simp]
lemma induceBiUnionLayerIso_symm_apply (G : SimpleGraph V) (L : ι → Set V) (J : Set ι) (j : J)
    (y : L j.1) :
    ((induceBiUnionLayerIso G L J j).symm y).1.1 = y.1 :=
  rfl

/-- A graph isomorphism `e : G ≃g G'` transports a weld `IsWeld G L` to a weld on `G'` with
layers `fun i ↦ e '' L i`. -/
theorem IsWeld.iso_transport {V' : Type*} {G' : SimpleGraph V'} (h : IsWeld G L)
    (e : G ≃g G') : IsWeld G' (fun i ↦ e '' L i) := by
  refine isWeld_def.mpr ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩ ↦
      Set.disjoint_left.mp (h.pairwise_disjoint hij) ha
        ((e.injective (hax.trans hbx.symm)) ▸ hb)
  · rw [← Set.image_iUnion, h.iUnion_eq, Set.image_univ, e.surjective.range_eq]
  · intro i j hij v' hv'
    obtain ⟨v, hv, rfl⟩ := hv'
    obtain ⟨u, ⟨hu, hadj⟩, huniq⟩ := h.existsUnique_adj hij hv
    refine ⟨e u, ⟨⟨u, hu, rfl⟩, e.map_adj_iff.mpr hadj⟩, ?_⟩
    rintro w' ⟨⟨w, hw, rfl⟩, hadjw⟩
    exact congrArg e (huniq w ⟨hw, e.map_adj_iff.mp hadjw⟩)

/-- Graph isomorphisms preserve `IsWeld`. -/
theorem iso_isWeld_iff {V' : Type*} {G' : SimpleGraph V'} (e : G ≃g G') :
    IsWeld G' (fun i ↦ e '' L i) ↔ IsWeld G L := by
  constructor
  · intro h'
    have hback := h'.iso_transport e.symm
    have hL : (fun i ↦ e.symm '' (e '' L i)) = L := by
      funext i
      ext x
      simp
    rwa [hL] at hback
  · exact fun h ↦ h.iso_transport e

/-- A weld indexed by an empty type has an empty vertex type. -/
theorem IsWeld.isEmpty_of_isEmpty (h : IsWeld G L) [IsEmpty ι] : IsEmpty V :=
  ⟨fun v ↦ IsEmpty.false (h.layerIndex v)⟩

end SubweldAndTransport

section CayleyConnection

/-- For every `n : ℕ`, the Cayley transposition graph `transpositionGraph (n + 1)` is a weld of
the `n + 1` layers `transpositionLayer n`. -/
theorem isWeld_transpositionGraph (n : ℕ) :
    IsWeld (transpositionGraph (n + 1)) (transpositionLayer n) :=
  isWeld_def.mpr ⟨pairwise_disjoint_transpositionLayer n, iUnion_transpositionLayer n,
    fun _ _ hkl _ hσ ↦ existsUnique_adj_transpositionLayer n hkl hσ⟩

/-- Each of the three layers of `transpositionGraph 3` is isomorphic to `completeGraph (Fin 2)`. -/
def transpositionLayerThreeIso (k : Fin 3) :
    (transpositionGraph 3).induce (transpositionLayer 2 k) ≃g completeGraph (Fin 2) :=
  (transpositionLayerIso 2 k).trans transpositionGraphTwoIso

@[simp]
lemma transpositionLayerThreeIso_apply (k : Fin 3)
    (σ : transpositionLayer 2 k) :
    transpositionLayerThreeIso k σ = (transpositionLayerIso 2 k σ) 0 :=
  rfl

/-- Concrete witness: `transpositionGraph 3` is a weld of `3` layers, each isomorphic to
`completeGraph (Fin 2)`. -/
theorem isWeld_transpositionGraph_three :
    IsWeld (transpositionGraph 3) (transpositionLayer 2) ∧
      Fintype.card (Fin 3) = 3 ∧
      ∀ k : Fin 3, Nonempty ((transpositionGraph 3).induce (transpositionLayer 2 k) ≃g
        completeGraph (Fin 2)) :=
  ⟨isWeld_transpositionGraph 2, Fintype.card_fin 3, fun k ↦ ⟨transpositionLayerThreeIso k⟩⟩

/-- Every Cayley transposition graph `transpositionGraph n` is preconnected. -/
theorem preconnected_transpositionGraph : ∀ n : ℕ, (transpositionGraph n).Preconnected
  | 0 => Preconnected.of_subsingleton
  | n + 1 =>
    (isWeld_transpositionGraph n).preconnected_of_layer (i₀ := 0)
      ((transpositionLayerIso n 0).preconnected_iff.mpr (preconnected_transpositionGraph n))

/-- For `2 ≤ n`, the sign bipartition of `transpositionGraph n` is equitable, deduced directly
from its weld structure. -/
theorem isEquitableBipartition_transpositionGraph {n : ℕ} (hn : 2 ≤ n) :
    (transpositionGraph n).IsEquitableBipartition
      {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = 1}
      {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = -1} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hbip : (transpositionGraph (m + 2)).IsFullBipartition
      {σ : Equiv.Perm (Fin (m + 2)) | Equiv.Perm.sign σ = 1}
      {σ : Equiv.Perm (Fin (m + 2)) | Equiv.Perm.sign σ = -1} :=
    isFullBipartition_def.mpr
      ⟨isBipartiteWith_transpositionGraph (m + 2), union_sign_transpositionGraph (m + 2)⟩
  refine (isWeld_transpositionGraph (m + 1)).isEquitableBipartition_of_two_le_natCard hbip ?_
  simp only [Nat.card_fin]
  omega

end CayleyConnection

end Papers.arxiv_2402_11381
