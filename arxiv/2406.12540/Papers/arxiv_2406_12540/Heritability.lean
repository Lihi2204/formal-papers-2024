module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Kaufmann, Dominic van der Zypen,
   "Heritability of K\H{o}nig's Property from finite edge sets", arXiv:2406.12540,
   https://arxiv.org/abs/2406.12540. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marc Kaufmann and Dominic van der Zypen,
"Heritability of König's Property from finite edge sets", arXiv:2406.12540 (v1),
https://arxiv.org/abs/2406.12540. Original paper copyright (c) 2024 Marc Kaufmann and Dominic
van der Zypen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2406.12540/README.md.
-/

public import PaperLib.Combinatorics.InfiniteMatching.AharoniKonig
public import PaperLib.Combinatorics.InfiniteMatching.KonigDuality
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Papers.arxiv_2406_12540.Defs

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Compactness.Compact

/-!
# Finite Heritability of König's Property, Bipartiteness, and König's Weak Property

This module formalizes Sections 1 and 3 of Kaufmann and van der Zypen (`arXiv:2406.12540v1`),
covering König's finite bipartite theorem, Aharoni's infinite bipartite König theorem, the negative
resolution of Aharoni's Problem 6.7 via cofinite subsets of `ℕ`, positive finite heritability of
König's Property on simple graphs, failure of finite heritability of bipartiteness and König's Weak
Property on hypergraphs with infinite hyperedges, and Tychonoff-compactness finite heritability of
both bipartiteness and König's Weak Property on hypergraphs with finite hyperedges.

All declarations in this module are proved under standard Lean axioms except
`SimpleGraph.IsBipartite.hasKonigProperty_toHypergraph` and
`SimpleGraph.hasKonigProperty_toHypergraph_of_forall_finite_spanningSub`, which invoke the
uncountable case of Aharoni's 1984 infinite bipartite König duality theorem
(`SimpleGraph.IsBipartite.exists_isMatching_isVertexCover`) from
`PaperLib.Combinatorics.InfiniteMatching.AharoniKonig`. Finite, countable, and locally finite
bipartite König theorems, as well as the odd-cycle converse and full equivalence
`SimpleGraph.forall_finite_spanningSub_hasKonigProperty_iff_isBipartite`, are proved in Lean with
standard axioms.

## Main declarations

- `SimpleGraph.IsBipartite.exists_isVertexCover_maximum_isMatching_of_finite`,
  `SimpleGraph.IsBipartite.hasKonigProperty_toHypergraph_of_finite`,
  `SimpleGraph.IsBipartite.hasWeakKonigProperty_toHypergraph_of_finite`,
  `SimpleGraph.IsBipartite.hasKonigProperty_toHypergraph_of_countable_edgeSet`,
  `SimpleGraph.IsBipartite.hasKonigProperty_toHypergraph_of_countable`,
  `SimpleGraph.IsBipartite.hasKonigProperty_toHypergraph_of_locallyFinite`: König's 1931 finite
  bipartite theorem and countable / locally finite infinite bipartite König theorems on
  `SimpleGraph.toHypergraph` under standard Lean axioms.
- `SimpleGraph.IsBipartite.hasKonigProperty_toHypergraph`: Aharoni's 1984 König duality theorem for
  arbitrary bipartite simple graphs.
- `Hypergraph.cofiniteHypergraphNat`, `Hypergraph.cofiniteHypergraphNat_def`,
  `Hypergraph.cofiniteHypergraphNat_vertexSet`, `Hypergraph.cofiniteHypergraphNat_edgeSet`,
  `Hypergraph.hasNonemptyEdges_cofiniteHypergraphNat`,
  `Hypergraph.hasKonigProperty_spanningSub_cofiniteHypergraphNat_of_finite`,
  `Hypergraph.hasKonigProperty_spanningSub_cofiniteHypergraphNat`,
  `Hypergraph.card_le_one_of_isMatching_cofiniteHypergraphNat`,
  `Hypergraph.cardVertexCoverNum_cofiniteHypergraphNat`,
  `Hypergraph.not_hasWeakKonigProperty_cofiniteHypergraphNat`,
  `Hypergraph.not_hasKonigProperty_cofiniteHypergraphNat`,
  `Hypergraph.exists_not_finitely_inheritable_hasKonigProperty`,
  `Hypergraph.exists_not_finitely_inheritable_hasWeakKonigProperty`: negative resolution of
  Aharoni's Problem 6.7 (`\label{prop_one}`) and non-heritability of König's Weak Property on
  infinite-edge hypergraphs.
- `SimpleGraph.isBipartite_of_forall_finite_spanningSub_hasWeakKonigProperty`,
  `SimpleGraph.isBipartite_of_forall_finite_spanningSub_hasKonigProperty`,
  `SimpleGraph.forall_finite_spanningSub_hasKonigProperty_iff_isBipartite`,
  `SimpleGraph.hasKonigProperty_toHypergraph_of_forall_finite_spanningSub`: finite inheritability
  of König's Property on simple graphs (`\label{finiteineritability}`).
- `Hypergraph.infiniteSubsetsHypergraphNat`, `Hypergraph.infiniteSubsetsHypergraphNat_def`,
  `Hypergraph.infiniteSubsetsHypergraphNat_vertexSet`,
  `Hypergraph.infiniteSubsetsHypergraphNat_edgeSet`,
  `Hypergraph.hasNonemptyEdges_infiniteSubsetsHypergraphNat`,
  `Hypergraph.isBipartiteHypergraph_spanningSub_infiniteSubsetsHypergraphNat`,
  `Hypergraph.not_isBipartiteHypergraph_infiniteSubsetsHypergraphNat`: failure of finite
  heritability of hypergraph bipartiteness on `(ℕ, [ℕ]^ω)` (`\label{omegaex}`).
- `Hypergraph.isBipartiteHypergraph_of_forall_finite_spanningSub`: Tychonoff-compactness finite
  heritability of bipartiteness for hypergraphs with finite hyperedges (`\label{compactnessprop}`).
- `Hypergraph.exists_isMaximalMatching`,
  `Hypergraph.hasWeakKonigProperty_of_forall_finite_spanningSub`: Zorn existence of
  inclusion-maximal matchings and finite heritability of König's Weak Property for hypergraphs with
  nonempty finite hyperedges.

## Source correspondence

- `arXiv:2406.12540v1`, Theorem 1.1 (`main.tex` lines 59–61):
  `SimpleGraph.IsBipartite.exists_isVertexCover_maximum_isMatching_of_finite`,
  `SimpleGraph.IsBipartite.hasKonigProperty_toHypergraph_of_finite`,
  `SimpleGraph.IsBipartite.hasWeakKonigProperty_toHypergraph_of_finite`.
- `arXiv:2406.12540v1`, Theorem 1.2 (`main.tex` lines 63–65):
  `SimpleGraph.IsBipartite.hasKonigProperty_toHypergraph` (with countable and locally finite
  under standard Lean axioms specializations
  `SimpleGraph.IsBipartite.hasKonigProperty_toHypergraph_of_countable` and
  `SimpleGraph.IsBipartite.hasKonigProperty_toHypergraph_of_locallyFinite`).
- `arXiv:2406.12540v1`, Proposition 3.1 (`\label{prop_one}`, `main.tex` lines 171–198) and remark
  (`main.tex` lines 293–294): `Hypergraph.cofiniteHypergraphNat`,
  `Hypergraph.hasKonigProperty_spanningSub_cofiniteHypergraphNat`,
  `Hypergraph.card_le_one_of_isMatching_cofiniteHypergraphNat`,
  `Hypergraph.cardVertexCoverNum_cofiniteHypergraphNat`,
  `Hypergraph.not_hasWeakKonigProperty_cofiniteHypergraphNat`,
  `Hypergraph.not_hasKonigProperty_cofiniteHypergraphNat`,
  `Hypergraph.exists_not_finitely_inheritable_hasKonigProperty`,
  `Hypergraph.exists_not_finitely_inheritable_hasWeakKonigProperty`.
- `arXiv:2406.12540v1`, Proposition 3.2 (`\label{finiteineritability}`, `main.tex` lines 205–212):
  `SimpleGraph.isBipartite_of_forall_finite_spanningSub_hasWeakKonigProperty`,
  `SimpleGraph.isBipartite_of_forall_finite_spanningSub_hasKonigProperty`,
  `SimpleGraph.forall_finite_spanningSub_hasKonigProperty_iff_isBipartite`,
  `SimpleGraph.hasKonigProperty_toHypergraph_of_forall_finite_spanningSub`.
- `arXiv:2406.12540v1`, Example 3.3 (`\label{omegaex}`, `main.tex` lines 219–243):
  `Hypergraph.infiniteSubsetsHypergraphNat`,
  `Hypergraph.isBipartiteHypergraph_spanningSub_infiniteSubsetsHypergraphNat`,
  `Hypergraph.not_isBipartiteHypergraph_infiniteSubsetsHypergraphNat`.
- `arXiv:2406.12540v1`, Proposition 3.4 (`\label{compactnessprop}`, `main.tex` lines 248–289):
  `Hypergraph.isBipartiteHypergraph_of_forall_finite_spanningSub`.
- `arXiv:2406.12540v1`, Proposition 3.5 (`main.tex` lines 297–320):
  `Hypergraph.exists_isMaximalMatching`,
  `Hypergraph.hasWeakKonigProperty_of_forall_finite_spanningSub`.

## Formalization notes

- **Display typo in the proof of Proposition 3.4 (`arXiv:2406.12540v1`, `main.tex` lines 271–273)**
  and **inequality slip in the proof of Proposition 3.5 (`arXiv:2406.12540v1`, `main.tex` line
  308).** Both proposition statements hold cleanly without modification:
  1. In Proposition 3.4 (`main.tex` lines 271–272), the monochromatic set `C_e` for a finite
     hyperedge `e ∈ E_{>1}` is written with intersection index `v ∈ V` (`⋂_{v ∈ V} pr_v⁻¹({0}) ∪
     ⋂_{v ∈ V} pr_v⁻¹({1})`), whereas line 273 notes that the intersections are finite because `e`
     is finite — i.e. the intended index set is `v ∈ e`.
  2. In Proposition 3.5 (`main.tex` line 308), for an inclusion-maximal matching `M`, the display
     writes `|M| ≤ ν(H) ≤ |M|` before splitting into Case 1 (`M` infinite) and Case 2 (`M` finite);
     since `⋃ M` is a vertex cover (`main.tex` line 306), the upper bound from `ν(H)` is
     `|M| ≤ ν(H) ≤ |⋃ M|`, which collapses to `|M| = ν(H)` when `M` is infinite with finite edges
     and implies `ν(H) < ℵ₀` when `M` is finite.
-/

public section

universe u

open Cardinal
open scoped Hypergraph

namespace SimpleGraph

section SectionOneKonigAndAharoni

variable {V : Type u}

private lemma coe_sym2_eq_pair (u v : V) : (s(u, v) : Set V) = {u, v} := by
  ext x
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma hasKonigProperty_toHypergraph_of_konig_pair {G : SimpleGraph V}
    {M : G.Subgraph} {C : Set V} (hM : M.IsMatching) (hC : G.IsVertexCover C)
    (hCM : C ⊆ M.verts) (hxor : ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C)) :
    G.toHypergraph.HasKonigProperty := by
  let F : Set (Set V) := (fun e : Sym2 V ↦ (e : Set V)) '' M.edgeSet
  have htoEdge : ∀ {e : M.edgeSet} {w : V} (hw : w ∈ (e.1 : Sym2 V)),
      hM.toEdge ⟨w, M.mem_verts_of_mem_edge e.2 hw⟩ = e := by
    rintro ⟨e, he⟩ w hw
    induction e using Sym2.ind with
    | _ x y =>
      rw [Subgraph.mem_edgeSet] at he
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hM.toEdge_eq_of_adj he
      · exact (hM.toEdge_eq_of_adj he.symm).trans (Subtype.ext Sym2.eq_swap)
  have hFM : G.toHypergraph.IsMatching F := by
    rw [Hypergraph.isMatching_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        dsimp only
        rw [coe_sym2_eq_pair, pair_mem_toHypergraph_edgeSet_iff]
        exact M.adj_sub (Subgraph.mem_edgeSet.mp he)
    · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
      dsimp only at hne ⊢
      rw [Set.disjoint_left]
      intro w hw₁ hw₂
      have heq_sub : (⟨e₁, he₁⟩ : M.edgeSet) = ⟨e₂, he₂⟩ :=
        (htoEdge hw₁).symm.trans (htoEdge hw₂)
      exact hne (congrArg (fun e : Sym2 V ↦ (e : Set V)) (Subtype.ext_iff.mp heq_sub))
  have hCcov : G.toHypergraph.IsVertexCover C := by
    rw [Hypergraph.isVertexCover_iff]
    rintro _ ⟨u, v, huv, rfl⟩
    rcases hC huv with hu | hv
    · exact ⟨u, Set.mem_insert u {v}, hu⟩
    · exact ⟨v, Set.mem_insert_of_mem u (Set.mem_singleton v), hv⟩
  have hCF : C ⊆ ⋃₀ F := by
    intro x hxC
    have hxM : x ∈ M.verts := hCM hxC
    rw [hM.verts_eq_biUnion_edgeSet, Set.mem_iUnion₂] at hxM
    obtain ⟨e, he, hxe⟩ := hxM
    exact Set.mem_sUnion_of_mem hxe (Set.mem_image_of_mem _ he)
  refine ⟨F, C, hFM, Set.subset_univ C, hCcov, hCF, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : M.Adj u v := Subgraph.mem_edgeSet.mp he
    dsimp only
    rw [coe_sym2_eq_pair]
    by_cases hu : u ∈ C
    · have hv : v ∉ C := (hxor huv).mp hu
      have hinter : ({u, v} : Set V) ∩ C = {u} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, hxC⟩ ↦ hx.resolve_right fun hxv ↦ hv (hxv ▸ hxC),
          fun hx ↦ ⟨Or.inl hx, hx.symm ▸ hu⟩⟩
      rw [hinter, Set.encard_singleton]
    · have hv : v ∈ C := (hxor huv.symm).mpr hu
      have hinter : ({u, v} : Set V) ∩ C = {v} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, hxC⟩ ↦ hx.resolve_left fun hxu ↦ hu (hxu ▸ hxC),
          fun hx ↦ ⟨Or.inr hx, hx.symm ▸ hv⟩⟩
      rw [hinter, Set.encard_singleton]

/-- **König's finite bipartite min–max theorem (1931).** In any finite bipartite simple graph `G`,
there exist a maximum-size matching `M` and a vertex cover `C` of `G` whose size equals the size of
`M`. -/
theorem IsBipartite.exists_isVertexCover_maximum_isMatching_of_finite [Finite V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Set V),
      M.IsMatching ∧
        (∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.encard ≤ M.edgeSet.encard) ∧
        G.IsVertexCover C ∧ C.encard = M.edgeSet.encard := by
  obtain ⟨M, C, hM, hmax, hC, hcard, -⟩ := hbip.exists_maximum_isMatching_vertexCoverNum
  exact ⟨M, C, hM, hmax, hC, hcard⟩

/-- **König's Property for finite bipartite simple graphs (under standard Lean axioms).** Every
finite bipartite simple graph `G` satisfies `G.toHypergraph.HasKonigProperty`. -/
theorem IsBipartite.hasKonigProperty_toHypergraph_of_finite [Finite V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) : G.toHypergraph.HasKonigProperty := by
  obtain ⟨M, C, hM, hC, hCM, hxor⟩ := hbip.exists_isMatching_isVertexCover_of_finite
  exact hasKonigProperty_toHypergraph_of_konig_pair hM hC hCM hxor

/-- **König's Weak Property for finite bipartite simple graphs (under standard Lean axioms).** Every
finite bipartite simple graph `G` satisfies `G.toHypergraph.HasWeakKonigProperty`. -/
theorem IsBipartite.hasWeakKonigProperty_toHypergraph_of_finite [Finite V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) : G.toHypergraph.HasWeakKonigProperty :=
  hbip.hasKonigProperty_toHypergraph_of_finite.hasWeakKonigProperty
    G.toHypergraph_hasNonemptyEdges

/-- **König's Property for bipartite graphs with countable edge sets (under standard Lean axioms).**
Every bipartite simple graph `G` with `G.edgeSet.Countable` satisfies
`G.toHypergraph.HasKonigProperty`. -/
theorem IsBipartite.hasKonigProperty_toHypergraph_of_countable_edgeSet {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hcnt : G.edgeSet.Countable) :
    G.toHypergraph.HasKonigProperty := by
  obtain ⟨M, C, hM, hC, hCM, hxor⟩ :=
    hbip.exists_isMatching_isVertexCover_of_countable_edgeSet hcnt
  exact hasKonigProperty_toHypergraph_of_konig_pair hM hC hCM hxor

/-- **König's Property for countable bipartite simple graphs (under standard Lean axioms).** Every
bipartite simple graph on a countable vertex type `[Countable V]` satisfies
`G.toHypergraph.HasKonigProperty`. -/
theorem IsBipartite.hasKonigProperty_toHypergraph_of_countable [Countable V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) : G.toHypergraph.HasKonigProperty :=
  hbip.hasKonigProperty_toHypergraph_of_countable_edgeSet (Set.to_countable G.edgeSet)

/-- **König's Property for locally finite bipartite simple graphs (under standard Lean axioms).**
Every locally finite bipartite simple graph `G` satisfies `G.toHypergraph.HasKonigProperty`. -/
theorem IsBipartite.hasKonigProperty_toHypergraph_of_locallyFinite {G : SimpleGraph V}
    [G.LocallyFinite] (hbip : G.IsBipartite) : G.toHypergraph.HasKonigProperty := by
  obtain ⟨M, C, hM, hC, hCM, hxor⟩ := hbip.exists_isMatching_isVertexCover_of_locallyFinite
  exact hasKonigProperty_toHypergraph_of_konig_pair hM hC hCM hxor

/-- **Aharoni's König Duality Theorem for infinite bipartite graphs (1984).** Every bipartite simple
graph `G` (of arbitrary cardinality) satisfies `G.toHypergraph.HasKonigProperty`. -/
theorem IsBipartite.hasKonigProperty_toHypergraph {G : SimpleGraph V} (hbip : G.IsBipartite) :
    G.toHypergraph.HasKonigProperty :=
  Hypergraph.hasKonigProperty_iff.mpr hbip.exists_toHypergraph_isMatching_isVertexCover

end SectionOneKonigAndAharoni

end SimpleGraph

namespace Hypergraph

section CofiniteHypergraphNat

/-- The cofinite hypergraph `(ℕ, {A ⊆ ℕ | Aᶜ.Finite})` providing a negative answer to Aharoni's
Problem 6.7. -/
def cofiniteHypergraphNat : Hypergraph ℕ where
  vertexSet := Set.univ
  edgeSet := {A : Set ℕ | Aᶜ.Finite}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.cofiniteHypergraphNat`. -/
lemma cofiniteHypergraphNat_def :
    cofiniteHypergraphNat =
      ⟨Set.univ, {A : Set ℕ | Aᶜ.Finite}, fun _ _ ↦ Set.subset_univ _⟩ := by rfl

@[simp]
theorem cofiniteHypergraphNat_vertexSet : V(cofiniteHypergraphNat) = Set.univ := by rfl

@[simp]
theorem cofiniteHypergraphNat_edgeSet :
    E(cofiniteHypergraphNat) = {A : Set ℕ | Aᶜ.Finite} := by rfl

/-- Every cofinite subset of `ℕ` is infinite, so `cofiniteHypergraphNat` has nonempty hyperedges. -/
theorem hasNonemptyEdges_cofiniteHypergraphNat : cofiniteHypergraphNat.HasNonemptyEdges := by
  rw [hasNonemptyEdges_def]
  intro A hA
  have hinf : A.Infinite := fun hAfin ↦ Set.infinite_univ (by simpa using hAfin.union hA)
  exact hinf.nonempty

/-- For any finite family `E₀ : Set (Set ℕ)`, the spanning subhypergraph
`cofiniteHypergraphNat.spanningSub E₀` satisfies `HasKonigProperty`. -/
theorem hasKonigProperty_spanningSub_cofiniteHypergraphNat_of_finite {E₀ : Set (Set ℕ)}
    (hfin : E₀.Finite) : (cofiniteHypergraphNat.spanningSub E₀).HasKonigProperty := by
  let E₁ : Set (Set ℕ) := E₀ ∩ E(cofiniteHypergraphNat)
  have hE₁fin : E₁.Finite := hfin.subset Set.inter_subset_left
  rcases E₁.eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · refine ⟨∅, ∅, isMatching_empty _, Set.empty_subset _, ?_, Set.empty_subset _, by simp⟩
    rw [isVertexCover_iff]
    intro e he
    have heE₁ : e ∈ E₁ := he
    rw [hemp] at heE₁
    exact heE₁.elim
  · have hcompl_fin : (⋃ e ∈ E₁, eᶜ).Finite := hE₁fin.biUnion fun e he ↦ he.2
    obtain ⟨x, -, hxnot⟩ := (Set.infinite_univ.sdiff hcompl_fin).nonempty
    have hx_all : ∀ e ∈ E₁, x ∈ e := by
      intro e he
      by_contra hxe
      exact hxnot (Set.mem_biUnion he hxe)
    refine ⟨{e₀}, {x}, ?_, Set.subset_univ _, ?_, ?_, ?_⟩
    · rw [isMatching_iff]
      exact ⟨Set.singleton_subset_iff.mpr he₀, Set.pairwise_singleton _ _⟩
    · rw [isVertexCover_iff]
      intro e he
      exact ⟨x, hx_all e he, Set.mem_singleton x⟩
    · rw [Set.sUnion_singleton, Set.singleton_subset_iff]
      exact hx_all e₀ he₀
    · intro e he
      rw [Set.mem_singleton_iff.mp he]
      have hinter : e₀ ∩ {x} = {x} :=
        Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (hx_all e₀ he₀))
      rw [hinter, Set.encard_singleton]

/-- **Part (1) of the cofinite counterexample to Aharoni's Problem 6.7.** Every finite subhypergraph
`(ℕ, E₀)` with `E₀ ⊆ E(cofiniteHypergraphNat)` satisfies `HasKonigProperty`. -/
theorem hasKonigProperty_spanningSub_cofiniteHypergraphNat {E₀ : Set (Set ℕ)}
    (hsub : E₀ ⊆ E(cofiniteHypergraphNat)) (hfin : E₀.Finite) :
    (cofiniteHypergraphNat.spanningSub E₀).HasKonigProperty := by
  have heq : E(cofiniteHypergraphNat.spanningSub E₀) = E₀ :=
    cofiniteHypergraphNat.spanningSub_eq_of_subset hsub
  have hspan : cofiniteHypergraphNat.spanningSub E(cofiniteHypergraphNat.spanningSub E₀) =
      cofiniteHypergraphNat.spanningSub E₀ := by
    ext x
    · simp
    · rw [cofiniteHypergraphNat.spanningSub_edgeSet, heq, Set.inter_eq_self_of_subset_left hsub]
  rw [← hspan, heq]
  exact hasKonigProperty_spanningSub_cofiniteHypergraphNat_of_finite hfin

/-- Any two cofinite subsets of `ℕ` intersect, so every matching of `cofiniteHypergraphNat` has
cardinality at most `1`. -/
theorem card_le_one_of_isMatching_cofiniteHypergraphNat {M : Set (Set ℕ)}
    (hM : cofiniteHypergraphNat.IsMatching M) : #M ≤ 1 := by
  obtain ⟨hME, hMdisj⟩ := isMatching_iff.mp hM
  refine Cardinal.mk_le_one_iff_set_subsingleton.mpr fun A hA B hB ↦ ?_
  by_contra hne
  have hcfin : (Aᶜ ∪ Bᶜ).Finite := (hME hA).union (hME hB)
  obtain ⟨x, -, hxnot⟩ := (Set.infinite_univ.sdiff hcfin).nonempty
  simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hxnot
  exact Set.disjoint_left.mp (hMdisj hA hB hne) hxnot.1 hxnot.2

/-- `cofiniteHypergraphNat` admits no finite vertex cover, and its cardinal vertex covering number
equals `ℵ₀`. -/
theorem cardVertexCoverNum_cofiniteHypergraphNat :
    cofiniteHypergraphNat.cardVertexCoverNum = Cardinal.aleph0 := by
  have hH := hasNonemptyEdges_cofiniteHypergraphNat
  refine le_antisymm ?_ ?_
  · have huniv : cofiniteHypergraphNat.IsVertexCover Set.univ :=
      cofiniteHypergraphNat.isVertexCover_vertexSet_iff_hasNonemptyEdges.mpr hH
    exact (huniv.cardVertexCoverNum_le hH).trans_eq (by simp)
  · rw [le_cardVertexCoverNum_iff hH]
    intro C _ hC
    by_contra! hlt
    have hCfin : C.Finite := Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp hlt)
    have hcompl_mem : Cᶜ ∈ E(cofiniteHypergraphNat) := by
      simp [cofiniteHypergraphNat_edgeSet, hCfin]
    obtain ⟨x, hxCc, hxC⟩ := isVertexCover_iff.mp hC Cᶜ hcompl_mem
    exact hxCc hxC

/-- `cofiniteHypergraphNat` does not satisfy König's Weak Property. -/
theorem not_hasWeakKonigProperty_cofiniteHypergraphNat :
    ¬ cofiniteHypergraphNat.HasWeakKonigProperty := by
  rintro ⟨M, hM, hcard⟩
  have hle1 : #M ≤ 1 := card_le_one_of_isMatching_cofiniteHypergraphNat hM
  rw [cardVertexCoverNum_cofiniteHypergraphNat] at hcard
  rw [hcard] at hle1
  exact not_lt_of_ge hle1 (by simp)

/-- **Part (2) of the cofinite counterexample to Aharoni's Problem 6.7.** The cofinite hypergraph
`cofiniteHypergraphNat` does not satisfy König's Property. -/
theorem not_hasKonigProperty_cofiniteHypergraphNat :
    ¬ cofiniteHypergraphNat.HasKonigProperty :=
  fun hK ↦ not_hasWeakKonigProperty_cofiniteHypergraphNat
    (hK.hasWeakKonigProperty hasNonemptyEdges_cofiniteHypergraphNat)

/-- **Negative resolution of Aharoni's Problem 6.7.** There exists a hypergraph `H` on `ℕ` with
nonempty hyperedges whose finite spanning subhypergraphs all satisfy König's Property, while `H`
itself fails König's Property. -/
theorem exists_not_finitely_inheritable_hasKonigProperty :
    ∃ H : Hypergraph ℕ,
      H.HasNonemptyEdges ∧
        (∀ E₀ ⊆ E(H), E₀.Finite → (H.spanningSub E₀).HasKonigProperty) ∧
        ¬ H.HasKonigProperty :=
  ⟨cofiniteHypergraphNat, hasNonemptyEdges_cofiniteHypergraphNat,
    fun _ hsub hfin ↦ hasKonigProperty_spanningSub_cofiniteHypergraphNat hsub hfin,
    not_hasKonigProperty_cofiniteHypergraphNat⟩

/-- **Failure of finite heritability for König's Weak Property on infinite-edge hypergraphs.** There
exists a hypergraph `H` on `ℕ` with nonempty hyperedges whose finite spanning subhypergraphs all
satisfy König's Weak Property, while `H` itself fails König's Weak Property. -/
theorem exists_not_finitely_inheritable_hasWeakKonigProperty :
    ∃ H : Hypergraph ℕ,
      H.HasNonemptyEdges ∧
        (∀ E₀ ⊆ E(H), E₀.Finite → (H.spanningSub E₀).HasWeakKonigProperty) ∧
        ¬ H.HasWeakKonigProperty :=
  ⟨cofiniteHypergraphNat, hasNonemptyEdges_cofiniteHypergraphNat,
    fun _ hsub hfin ↦
      (hasKonigProperty_spanningSub_cofiniteHypergraphNat hsub hfin).hasWeakKonigProperty
        (hasNonemptyEdges_cofiniteHypergraphNat.spanningSub _),
    not_hasWeakKonigProperty_cofiniteHypergraphNat⟩

end CofiniteHypergraphNat

end Hypergraph

namespace SimpleGraph

section GraphFiniteHeritability

variable {V : Type u}

private def walkEdgeSet {G : SimpleGraph V} {u : V} (w : G.Walk u u) : Set (Set V) :=
  (fun i : Fin w.length ↦ ({w.getVert i.1, w.getVert (i.1 + 1)} : Set V)) '' Set.univ

private lemma walkEdgeSet_subset_toHypergraph {G : SimpleGraph V} {u : V} (w : G.Walk u u) :
    walkEdgeSet w ⊆ E(G.toHypergraph) := by
  rintro _ ⟨i, -, rfl⟩
  exact pair_mem_toHypergraph_edgeSet_iff.mpr (w.adj_getVert_succ i.2)

private lemma walkEdgeSet_finite {G : SimpleGraph V} {u : V} (w : G.Walk u u) :
    (walkEdgeSet w).Finite :=
  Set.finite_univ.image _

private lemma walkEdgeSet_injOn_of_isCycle {G : SimpleGraph V} {u : V} {w : G.Walk u u}
    (hw : w.IsCycle) :
    Set.InjOn (fun i : Fin w.length ↦ ({w.getVert i.1, w.getVert (i.1 + 1)} : Set V))
      Set.univ := by
  intro i _ j _ hEq
  dsimp only at hEq
  have hlen3 : 3 ≤ w.length := hw.three_le_length
  have hsym : s(w.getVert i.1, w.getVert (i.1 + 1)) = s(w.getVert j.1, w.getVert (j.1 + 1)) := by
    have hi1 : w.getVert i.1 ∈ ({w.getVert j.1, w.getVert (j.1 + 1)} : Set V) :=
      hEq ▸ Set.mem_insert _ _
    have hi2 : w.getVert (i.1 + 1) ∈ ({w.getVert j.1, w.getVert (j.1 + 1)} : Set V) :=
      hEq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hnei : w.getVert i.1 ≠ w.getVert (i.1 + 1) := (w.adj_getVert_succ i.2).ne
    rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2
    · exact (hnei (h1.trans h2.symm)).elim
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
    · exact (hnei (h1.trans h2.symm)).elim
  ext
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hw.getVert_injOn' (by simp; omega) (by simp; omega) h1
  · exfalso
    by_cases hi0 : i.1 = 0
    · have hj1 : j.1 + 1 = w.length := by
        have h0 : w.getVert (j.1 + 1) = u := by
          simpa [hi0, w.getVert_zero] using h1.symm
        rcases (hw.getVert_endpoint_iff (by omega)).mp h0 with h | h
        · omega
        · exact h
      have hij : w.getVert 1 = w.getVert (w.length - 1) := by
        have hjv : j.1 = w.length - 1 := by omega
        simpa [hi0, hjv] using h2
      have h1eq := hw.getVert_injOn (by simp; omega) (by simp; omega) hij
      omega
    · by_cases hj0 : j.1 = 0
      · have hi1 : i.1 + 1 = w.length := by
          have h0 : w.getVert (i.1 + 1) = u := by
            simpa [hj0, w.getVert_zero] using h2
          rcases (hw.getVert_endpoint_iff (by omega)).mp h0 with h | h
          · omega
          · exact h
        have hij : w.getVert (w.length - 1) = w.getVert 1 := by
          have hiv : i.1 = w.length - 1 := by omega
          simpa [hj0, hiv] using h1
        have h1eq := hw.getVert_injOn (by simp; omega) (by simp; omega) hij
        omega
      · have heq1 : i.1 = j.1 + 1 :=
          hw.getVert_injOn
            (show 1 ≤ i.1 ∧ i.1 ≤ w.length by omega)
            (show 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ w.length by omega) h1
        have heq2 : i.1 + 1 = j.1 :=
          hw.getVert_injOn
            (show 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ w.length by omega)
            (show 1 ≤ j.1 ∧ j.1 ≤ w.length by omega) h2
        omega

private lemma walkEdgeSet_ncard_of_isCycle {G : SimpleGraph V} {u : V} {w : G.Walk u u}
    (hw : w.IsCycle) : (walkEdgeSet w).ncard = w.length := by
  rw [walkEdgeSet, (walkEdgeSet_injOn_of_isCycle hw).ncard_image, Set.ncard_univ, Nat.card_fin]

private lemma not_hasWeakKonigProperty_walkEdgeSet_of_odd_isCycle {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hw : w.IsCycle) (hodd : Odd w.length) :
    ¬ (G.toHypergraph.spanningSub (walkEdgeSet w)).HasWeakKonigProperty := by
  classical
  obtain ⟨k, hlen⟩ := hodd
  have hlen_pos : 3 ≤ w.length := hw.three_le_length
  let Hc : Hypergraph V := G.toHypergraph.spanningSub (walkEdgeSet w)
  have hHc_ne : Hc.HasNonemptyEdges := G.toHypergraph_hasNonemptyEdges.spanningSub _
  have hEc_eq : E(Hc) = walkEdgeSet w :=
    G.toHypergraph.spanningSub_eq_of_subset (walkEdgeSet_subset_toHypergraph w)
  let Vc : Set V := (fun i : Fin w.length ↦ w.getVert i.1) '' Set.univ
  have hVc_fin : Vc.Finite := Set.finite_univ.image _
  have hVc_ncard : Vc.ncard ≤ w.length :=
    (Set.ncard_image_le Set.finite_univ).trans_eq (by rw [Set.ncard_univ, Nat.card_fin])
  have hedge_sub_Vc : ∀ e ∈ walkEdgeSet w, e ⊆ Vc := by
    rintro _ ⟨i, -, rfl⟩ x (rfl | rfl)
    · exact ⟨i, Set.mem_univ _, rfl⟩
    · by_cases hi : i.1 + 1 < w.length
      · exact ⟨⟨i.1 + 1, hi⟩, Set.mem_univ _, rfl⟩
      · have hi_eq : i.1 + 1 = w.length := by omega
        have h0 : (0 : ℕ) < w.length := by omega
        refine ⟨⟨0, h0⟩, Set.mem_univ _, ?_⟩
        change w.getVert 0 = w.getVert (i.1 + 1)
        rw [hi_eq, w.getVert_length, w.getVert_zero]
  have hmatch_le : ∀ M : Set (Set V), Hc.IsMatching M → #M ≤ (k : Cardinal.{u}) := by
    intro M hM
    obtain ⟨hME, hMdisj⟩ := Hypergraph.isMatching_iff.mp hM
    rw [hEc_eq] at hME
    have hMfin : M.Finite := (walkEdgeSet_finite w).subset hME
    have hsU_sub : ⋃₀ M ⊆ Vc := Set.sUnion_subset fun e he ↦ hedge_sub_Vc e (hME he)
    have hdisj_id : M.PairwiseDisjoint id := fun e₁ he₁ e₂ he₂ hne ↦ hMdisj he₁ he₂ hne
    have hsum : (⋃₀ M).ncard = 2 * M.ncard := by
      rw [Set.sUnion_eq_biUnion,
        hMfin.ncard_biUnion
          (fun e he ↦ G.toHypergraph_isUniform.finite_of_mem
            (walkEdgeSet_subset_toHypergraph w (hME he))) hdisj_id,
        finsum_mem_eq_finite_toFinset_sum _ hMfin]
      have h2 : ∀ e ∈ hMfin.toFinset, e.ncard = 2 := fun e he ↦
        G.toHypergraph_isUniform.ncard_eq
          (walkEdgeSet_subset_toHypergraph w (hME ((hMfin.mem_toFinset).mp he)))
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm,
        Set.ncard_eq_toFinset_card M hMfin]
    have h2le : 2 * M.ncard ≤ w.length := by
      have hle_vc : (⋃₀ M).ncard ≤ Vc.ncard := Set.ncard_le_ncard hsU_sub hVc_fin
      omega
    have hMk : M.ncard ≤ k := by omega
    have hMcard : #M = (M.ncard : Cardinal.{u}) := by
      have : Fintype M := hMfin.fintype
      rw [Set.ncard_eq_toFinset_card M hMfin, Cardinal.mk_fintype, Set.Finite.card_toFinset]
    rw [hMcard]
    exact Nat.cast_le.mpr hMk
  have hcov_ge : ((k + 1 : ℕ) : Cardinal.{u}) ≤ Hc.cardVertexCoverNum := by
    rw [Hypergraph.le_cardVertexCoverNum_iff hHc_ne]
    intro C _ hC
    let C' : Set V := C ∩ Vc
    have hC'fin : C'.Finite := hVc_fin.subset Set.inter_subset_right
    have hinc_le : ∀ v ∈ C', {e ∈ walkEdgeSet w | v ∈ e}.ncard ≤ 2 := by
      rintro v ⟨_, i, -, rfl⟩
      dsimp only
      let iprev : Fin w.length := ⟨(i.1 + w.length - 1) % w.length, Nat.mod_lt _ (by omega)⟩
      let e₁ : Set V := {w.getVert i.1, w.getVert (i.1 + 1)}
      let e₂ : Set V := {w.getVert iprev.1, w.getVert (iprev.1 + 1)}
      have hsub2 : {e ∈ walkEdgeSet w | w.getVert i.1 ∈ e} ⊆ {e₁, e₂} := by
        rintro _ ⟨⟨j, -, rfl⟩, hmem⟩
        dsimp only at hmem ⊢
        rcases hmem with hji | hji1
        · have hji_eq : j = i :=
            Fin.ext (hw.getVert_injOn' (by simp; omega) (by simp; omega) hji.symm)
          subst hji_eq
          exact Or.inl rfl
        · by_cases hi0 : i.1 = 0
          · have hjlen : j.1 + 1 = w.length := by
              have h0 : w.getVert (j.1 + 1) = u := by
                simpa [hi0, w.getVert_zero] using hji1.symm
              rcases (hw.getVert_endpoint_iff (by omega)).mp h0 with h | h
              · omega
              · exact h
            have hj_eq : j = iprev := by
              ext
              have hjv : j.1 = w.length - 1 := by omega
              simp [iprev, hi0, hjv, Nat.mod_eq_of_lt (show w.length - 1 < w.length by omega)]
            subst hj_eq
            exact Or.inr rfl
          · have hj1_eq : j.1 + 1 = i.1 := by
              by_cases hj1_lt : j.1 + 1 < w.length
              · exact (hw.getVert_injOn' (by simp; omega) (by simp; omega) hji1).symm
              · have hj1_len : j.1 + 1 = w.length := by omega
                exfalso
                have hu_eq : w.getVert i.1 = u := by
                  simpa [hj1_len, w.getVert_length] using hji1
                rcases (hw.getVert_endpoint_iff (by omega)).mp hu_eq with h | h <;> omega
            have hj_eq : j = iprev := by
              ext
              change j.1 = (i.1 + w.length - 1) % w.length
              have hjv : j.1 = i.1 - 1 := by omega
              have hsplit : i.1 + w.length - 1 = (i.1 - 1) + w.length := by omega
              rw [hjv, hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            subst hj_eq
            exact Or.inr rfl
      exact (Set.ncard_le_ncard hsub2 ((Set.finite_singleton e₂).insert e₁)).trans
        (Set.ncard_insert_le e₁ {e₂} |>.trans (by simp))
    have hcover_union : walkEdgeSet w ⊆ ⋃ v ∈ C', {e ∈ walkEdgeSet w | v ∈ e} := by
      intro e he
      have heHc : e ∈ E(Hc) := hEc_eq ▸ he
      obtain ⟨v, hve, hvC⟩ := Hypergraph.isVertexCover_iff.mp hC e heHc
      exact Set.mem_biUnion ⟨hvC, hedge_sub_Vc e he hve⟩ ⟨he, hve⟩
    have hcard_union : (walkEdgeSet w).ncard ≤ 2 * C'.ncard := by
      calc
        (walkEdgeSet w).ncard
          ≤ (⋃ v ∈ C', {e ∈ walkEdgeSet w | v ∈ e}).ncard :=
            Set.ncard_le_ncard hcover_union
              (hC'fin.biUnion fun v _ ↦ (walkEdgeSet_finite w).subset fun _ h ↦ h.1)
        _ ≤ ∑ v ∈ hC'fin.toFinset, {e ∈ walkEdgeSet w | v ∈ e}.ncard := by
            simpa [finsum_mem_eq_finite_toFinset_sum _ hC'fin] using
              (hC'fin.ncard_biUnion_le fun v ↦ {e ∈ walkEdgeSet w | v ∈ e})
        _ ≤ ∑ _ ∈ hC'fin.toFinset, 2 :=
            Finset.sum_le_sum fun v hv ↦ hinc_le v (hC'fin.mem_toFinset.mp hv)
        _ = 2 * C'.ncard := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card C' hC'fin]
    rw [walkEdgeSet_ncard_of_isCycle hw] at hcard_union
    have hk1 : k + 1 ≤ C'.ncard := by omega
    have hC'card : #C' = (C'.ncard : Cardinal.{u}) := by
      have : Fintype C' := hC'fin.fintype
      rw [Set.ncard_eq_toFinset_card C' hC'fin, Cardinal.mk_fintype, Set.Finite.card_toFinset]
    exact (Nat.cast_le.mpr hk1).trans (hC'card ▸ Cardinal.mk_le_mk_of_subset Set.inter_subset_left)
  rintro ⟨M, hM, hMeq⟩
  have hle : ((k + 1 : ℕ) : Cardinal.{u}) ≤ (k : Cardinal.{u}) :=
    hcov_ge.trans (hMeq ▸ hmatch_le M hM)
  have hnat : k + 1 ≤ k := Nat.cast_le.mp hle
  omega

/-- If every finite spanning subhypergraph of `G.toHypergraph` satisfies König's Weak Property,
then `G` is bipartite (proved under standard Lean axioms). -/
theorem isBipartite_of_forall_finite_spanningSub_hasWeakKonigProperty {G : SimpleGraph V}
    (h : ∀ E₀ ⊆ E(G.toHypergraph), E₀.Finite →
      (G.toHypergraph.spanningSub E₀).HasWeakKonigProperty) :
    G.IsBipartite := by
  rw [isBipartite_iff_not_exists_odd_isCycle]
  rintro ⟨u, c, hc, hcodd⟩
  exact not_hasWeakKonigProperty_walkEdgeSet_of_odd_isCycle hc hcodd
    (h (walkEdgeSet c) (walkEdgeSet_subset_toHypergraph c) (walkEdgeSet_finite c))

/-- If every finite spanning subhypergraph of `G.toHypergraph` satisfies König's Property, then `G`
is bipartite (proved under standard Lean axioms). -/
theorem isBipartite_of_forall_finite_spanningSub_hasKonigProperty {G : SimpleGraph V}
    (h : ∀ E₀ ⊆ E(G.toHypergraph), E₀.Finite →
      (G.toHypergraph.spanningSub E₀).HasKonigProperty) :
    G.IsBipartite :=
  isBipartite_of_forall_finite_spanningSub_hasWeakKonigProperty fun E₀ hsub hfin ↦
    (h E₀ hsub hfin).hasWeakKonigProperty (G.toHypergraph_hasNonemptyEdges.spanningSub E₀)

private lemma hasKonigProperty_spanningSub_of_isBipartite_of_finite {G : SimpleGraph V}
    (hbip : G.IsBipartite) {E₀ : Set (Set V)} (hfin : E₀.Finite) :
    (G.toHypergraph.spanningSub E₀).HasKonigProperty := by
  let G₀ : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ ({u, v} : Set V) ∈ E₀
      symm := ⟨fun u v h ↦ ⟨h.1.symm, Set.pair_comm u v ▸ h.2⟩⟩
      loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
  have hG₀bip : G₀.IsBipartite := by
    obtain ⟨s, t, hst⟩ := isBipartite_iff_exists_isBipartiteWith.mp hbip
    exact isBipartite_iff_exists_isBipartiteWith.mpr
      ⟨s, t, hst.disjoint, fun _ _ h ↦ hst.mem_of_adj h.1⟩
  let S : Set (Sym2 V) := {s : Sym2 V | ¬ s.IsDiag ∧ (s : Set V) ∈ E₀}
  have hsurj : G₀.edgeSet ⊆ S := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G₀.Adj u v := G₀.mem_edgeSet.mp he
      exact ⟨Sym2.mk_isDiag_iff.not.mpr huv.1.ne, coe_sym2_eq_pair u v ▸ huv.2⟩
  have hinj_coe : Set.InjOn (fun s : Sym2 V ↦ (s : Set V)) S := by
    intro s₁ hs₁ s₂ _ hEq
    dsimp only at hEq
    induction s₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction s₂ using Sym2.ind with
      | _ u₂ v₂ =>
        rw [coe_sym2_eq_pair, coe_sym2_eq_pair] at hEq
        have hu₁ : u₁ ∈ ({u₂, v₂} : Set V) := hEq ▸ Set.mem_insert u₁ {v₁}
        have hv₁ : v₁ ∈ ({u₂, v₂} : Set V) :=
          hEq ▸ Set.mem_insert_of_mem u₁ (Set.mem_singleton v₁)
        have hne₁ : u₁ ≠ v₁ := Sym2.mk_isDiag_iff.not.mp hs₁.1
        rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
        · exact (hne₁ rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hne₁ rfl).elim
  have hSfin : S.Finite :=
    (hfin.subset (by rintro _ ⟨s, hs, rfl⟩; exact hs.2)).of_finite_image hinj_coe
  have hG₀fin : G₀.edgeSet.Finite := hSfin.subset hsurj
  have hH_eq : G.toHypergraph.spanningSub E₀ = G₀.toHypergraph := by
    ext x
    · simp
    · simp only [Hypergraph.mem_spanningSub_edgeSet_iff, toHypergraph_edgeSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxE₀, u, v, huv, rfl⟩
        exact ⟨u, v, ⟨huv, hxE₀⟩, rfl⟩
      · rintro ⟨u, v, ⟨huv, hxE₀⟩, rfl⟩
        exact ⟨hxE₀, u, v, huv, rfl⟩
  rw [hH_eq]
  exact hG₀bip.hasKonigProperty_toHypergraph_of_countable_edgeSet hG₀fin.countable

/-- **Equivalence between finite-subgraph König's Property and bipartiteness on simple graphs
(under standard Lean axioms).** For any simple graph `G`, every finite spanning subhypergraph of
`G.toHypergraph` satisfies König's Property if and only if `G` is bipartite. -/
theorem forall_finite_spanningSub_hasKonigProperty_iff_isBipartite {G : SimpleGraph V} :
    (∀ E₀ ⊆ E(G.toHypergraph), E₀.Finite →
      (G.toHypergraph.spanningSub E₀).HasKonigProperty) ↔ G.IsBipartite :=
  ⟨isBipartite_of_forall_finite_spanningSub_hasKonigProperty,
    fun hbip _ _ hfin ↦ hasKonigProperty_spanningSub_of_isBipartite_of_finite hbip hfin⟩

/-- **Finite inheritability of König's Property for simple graphs.** If every finite spanning
subhypergraph of `G.toHypergraph` satisfies König's Property, then `G.toHypergraph` itself satisfies
König's Property. -/
theorem hasKonigProperty_toHypergraph_of_forall_finite_spanningSub {G : SimpleGraph V}
    (h : ∀ E₀ ⊆ E(G.toHypergraph), E₀.Finite →
      (G.toHypergraph.spanningSub E₀).HasKonigProperty) :
    G.toHypergraph.HasKonigProperty :=
  (isBipartite_of_forall_finite_spanningSub_hasKonigProperty h).hasKonigProperty_toHypergraph

end GraphFiniteHeritability

end SimpleGraph

namespace Hypergraph

section InfiniteSubsetsHypergraphNat

/-- The hypergraph `(ℕ, [ℕ]^ω)` whose hyperedges are all infinite subsets of `ℕ`. -/
def infiniteSubsetsHypergraphNat : Hypergraph ℕ where
  vertexSet := Set.univ
  edgeSet := {A : Set ℕ | A.Infinite}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.infiniteSubsetsHypergraphNat`. -/
lemma infiniteSubsetsHypergraphNat_def :
    infiniteSubsetsHypergraphNat =
      ⟨Set.univ, {A : Set ℕ | A.Infinite}, fun _ _ ↦ Set.subset_univ _⟩ := by rfl

@[simp]
theorem infiniteSubsetsHypergraphNat_vertexSet :
    V(infiniteSubsetsHypergraphNat) = Set.univ := by rfl

@[simp]
theorem infiniteSubsetsHypergraphNat_edgeSet :
    E(infiniteSubsetsHypergraphNat) = {A : Set ℕ | A.Infinite} := by rfl

/-- `infiniteSubsetsHypergraphNat` has nonempty hyperedges. -/
theorem hasNonemptyEdges_infiniteSubsetsHypergraphNat :
    infiniteSubsetsHypergraphNat.HasNonemptyEdges :=
  fun _ he ↦ he.nonempty

/-- **Part (1) of the `(ℕ, [ℕ]^ω)` example.** Every finite spanning subhypergraph of
`infiniteSubsetsHypergraphNat` is bipartite. -/
theorem isBipartiteHypergraph_spanningSub_infiniteSubsetsHypergraphNat {E₀ : Set (Set ℕ)}
    (hsub : E₀ ⊆ E(infiniteSubsetsHypergraphNat)) (hfin : E₀.Finite) :
    (infiniteSubsetsHypergraphNat.spanningSub E₀).IsBipartiteHypergraph := by
  classical
  have hne : ∀ e : E₀, e.1.Nonempty := fun e ↦ (hsub e.2).nonempty
  let D : Set ℕ := Set.range (fun e : E₀ ↦ Nat.find (hne e))
  have hDfin : D.Finite := by
    have : Finite E₀ := hfin.to_subtype
    exact Set.finite_range _
  rw [isBipartiteHypergraph_iff]
  refine ⟨D, Set.subset_univ _, fun e he _ ↦ ?_⟩
  have he₀ : e ∈ E₀ := (mem_spanningSub_edgeSet_iff.mp he).1
  have he_inf : e.Infinite := hsub he₀
  refine ⟨⟨Nat.find (hne ⟨e, he₀⟩), Nat.find_spec (hne ⟨e, he₀⟩), ⟨⟨e, he₀⟩, rfl⟩⟩, ?_⟩
  obtain ⟨y, hye, hyD⟩ := (he_inf.sdiff hDfin).nonempty
  exact ⟨y, hye, Set.mem_univ y, hyD⟩

/-- **Part (2) of the `(ℕ, [ℕ]^ω)` example.** The full hypergraph `infiniteSubsetsHypergraphNat`
is not bipartite, demonstrating that hypergraph bipartiteness is not finitely inheritable without
finite hyperedge size. -/
theorem not_isBipartiteHypergraph_infiniteSubsetsHypergraphNat :
    ¬ infiniteSubsetsHypergraphNat.IsBipartiteHypergraph := by
  rw [isBipartiteHypergraph_iff]
  rintro ⟨D, -, hD⟩
  rcases D.finite_or_infinite with hDfin | hDinf
  · have hcompl_inf : (Set.univ \ D).Infinite := Set.infinite_univ.sdiff hDfin
    obtain ⟨⟨x, ⟨-, hxnotD⟩, hxD⟩, -⟩ := hD (Set.univ \ D) hcompl_inf hcompl_inf.nontrivial
    exact hxnotD hxD
  · obtain ⟨-, ⟨y, hyD, -, hynotD⟩⟩ := hD D hDinf hDinf.nontrivial
    exact hynotD hyD

end InfiniteSubsetsHypergraphNat

section BipartitenessCompactness

/-- **Finite heritability of hypergraph bipartiteness for finite-edge hypergraphs.** If every
hyperedge of `H` is finite and `(H.spanningSub E₀)` is bipartite for every finite subset
`E₀ ⊆ E(H)`, then `H` itself is bipartite. -/
theorem isBipartiteHypergraph_of_forall_finite_spanningSub {V : Type u} {H : Hypergraph V}
    (hfin : ∀ e ∈ E(H), e.Finite)
    (hhered : ∀ E₀ ⊆ E(H), E₀.Finite → (H.spanningSub E₀).IsBipartiteHypergraph) :
    H.IsBipartiteHypergraph := by
  classical
  let E_nt : Set (Set V) := {e ∈ E(H) | e.Nontrivial}
  let K : E_nt → Set (V → Bool) :=
    fun e ↦ {f : V → Bool | (∃ u ∈ e.1, f u = true) ∧ (∃ v ∈ e.1, f v = false)}
  have hclosed : ∀ e : E_nt, IsClosed (K e) := by
    intro e
    have : Finite e.1 := (hfin e.1 e.2.1).to_subtype
    let res : (V → Bool) → (e.1 → Bool) := fun f x ↦ f x.1
    have hcont : Continuous res := continuous_pi fun x ↦ continuous_apply x.1
    have hpre : K e = res ⁻¹'
        {g : e.1 → Bool | (∃ x : e.1, g x = true) ∧ (∃ y : e.1, g y = false)} := by
      ext f
      simp [K, res]
    rw [hpre]
    exact (isClosed_discrete _).preimage hcont
  have hfip : ∀ s : Finset E_nt, (⋂ e ∈ s, K e).Nonempty := by
    intro s
    let E₀ : Set (Set V) := Subtype.val '' (s : Set E_nt)
    have hE₀sub : E₀ ⊆ E(H) := by
      rintro _ ⟨e, -, rfl⟩
      exact e.2.1
    have hE₀fin : E₀.Finite := s.finite_toSet.image Subtype.val
    obtain ⟨D₀, _, hD₀⟩ := isBipartiteHypergraph_iff.mp (hhered E₀ hE₀sub hE₀fin)
    refine ⟨fun v ↦ decide (v ∈ D₀), Set.mem_iInter₂.mpr fun e hes ↦ ?_⟩
    have heE₀ : e.1 ∈ E(H.spanningSub E₀) :=
      mem_spanningSub_edgeSet_iff.mpr ⟨⟨e, hes, rfl⟩, e.2.1⟩
    obtain ⟨⟨u, hue, huD₀⟩, ⟨v, hve, -, hvnotD₀⟩⟩ := hD₀ e.1 heE₀ e.2.2
    exact ⟨⟨u, hue, decide_eq_true huD₀⟩, ⟨v, hve, decide_eq_false hvnotD₀⟩⟩
  obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty hclosed hfip
  rw [isBipartiteHypergraph_iff]
  refine ⟨{v ∈ V(H) | f v = true}, fun _ hv ↦ hv.1, fun e he hnt ↦ ?_⟩
  obtain ⟨⟨u, hue, hfu⟩, ⟨v, hve, hfv⟩⟩ := Set.mem_iInter.mp hf ⟨e, he, hnt⟩
  refine ⟨⟨u, hue, H.mem_vertexSet_of_mem_edgeSet he hue, hfu⟩,
    ⟨v, hve, H.mem_vertexSet_of_mem_edgeSet he hve, fun h ↦ ?_⟩⟩
  have hfv_true : f v = true := h.2
  rw [hfv] at hfv_true
  exact Bool.false_ne_true hfv_true

end BipartitenessCompactness

section WeakKonigCompactness

variable {V : Type u}

/-- **Zorn existence of inclusion-maximal matchings.** Every hypergraph `H` admits an
inclusion-maximal matching `M`. -/
theorem exists_isMaximalMatching (H : Hypergraph V) :
    ∃ M : Set (Set V), H.IsMaximalMatching M := by
  have hchain : ∀ c ⊆ {M | H.IsMatching M}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {M | H.IsMatching M}, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch _
    refine ⟨⋃₀ c, ?_, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    rw [Set.mem_ofPred_eq, isMatching_iff]
    refine ⟨Set.sUnion_subset fun M hM ↦ (isMatching_iff.mp (hc hM)).1, ?_⟩
    rintro e₁ ⟨M₁, hM₁, he₁⟩ e₂ ⟨M₂, hM₂, he₂⟩ hne
    rcases hch.total hM₁ hM₂ with hsub | hsub
    · exact (isMatching_iff.mp (hc hM₂)).2 (hsub he₁) he₂ hne
    · exact (isMatching_iff.mp (hc hM₁)).2 he₁ (hsub he₂) hne
  obtain ⟨M, -, hmax⟩ := zorn_subset_nonempty {M | H.IsMatching M} hchain ∅ (H.isMatching_empty)
  exact ⟨M, hmax⟩

private def atMostTrueSet (H : Hypergraph V) (m : ℕ) : Set (V(H) → Bool) :=
  ⋂ (s : Finset V(H)) (_ : s.card = m + 1), {f : V(H) → Bool | ∃ v ∈ s, f v = false}

private lemma isClosed_atMostTrueSet (H : Hypergraph V) (m : ℕ) :
    IsClosed (atMostTrueSet H m) := by
  refine isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ ?_
  have heq : {f : V(H) → Bool | ∃ v ∈ s, f v = false} =
      ⋃ v ∈ (s : Set V(H)), ((fun f : V(H) → Bool ↦ f v) ⁻¹' ({false} : Set Bool)) := by
    ext f
    simp
  rw [heq]
  exact s.finite_toSet.isClosed_biUnion fun v _ ↦
    (isClosed_discrete ({false} : Set Bool)).preimage (continuous_apply v)

private lemma card_true_le_of_mem_atMostTrueSet {H : Hypergraph V} {m : ℕ} {f : V(H) → Bool}
    (hf : f ∈ atMostTrueSet H m) :
    #(Subtype.val '' {v : V(H) | f v = true}) ≤ (m : Cardinal.{u}) := by
  rw [Cardinal.mk_image_eq Subtype.val_injective]
  by_contra! hgt
  have hge : ((m + 1 : ℕ) : Cardinal.{u}) ≤ #{v : V(H) | f v = true} := by
    simpa [Nat.cast_add, Nat.cast_one] using Cardinal.add_one_le_of_lt hgt
  obtain ⟨t, htcard⟩ := Cardinal.exists_finset_eq_card hge
  let s : Finset V(H) := t.map ⟨Subtype.val, Subtype.val_injective⟩
  have hscard : s.card = m + 1 := by simp [s, htcard.symm]
  have hmem := Set.mem_iInter₂.mp hf s hscard
  obtain ⟨v, hvs, hfv⟩ := hmem
  rcases Finset.mem_map.mp hvs with ⟨x, -, rfl⟩
  change f x.1 = false at hfv
  have htrue : f x.1 = true := x.2
  rw [htrue] at hfv
  exact Bool.false_ne_true hfv.symm

private lemma mem_atMostTrueSet_of_card_le (H : Hypergraph V) {m : ℕ} {C : Set V}
    (hcard : #C ≤ (m : Cardinal.{u})) :
    (fun v : V(H) ↦ @decide (v.1 ∈ C) (Classical.propDecidable _)) ∈ atMostTrueSet H m := by
  classical
  refine Set.mem_iInter₂.mpr fun s hscard ↦ ?_
  rw [Set.mem_ofPred_eq]
  by_contra! hall
  let g : s → C := fun v ↦
    ⟨v.1.1, by
      by_contra hnot
      have hf : @decide (v.1.1 ∈ C) (Classical.propDecidable _) = false :=
        @decide_eq_false (v.1.1 ∈ C) (Classical.propDecidable _) hnot
      exact hall v.1 v.2 hf⟩
  have hginj : Function.Injective g := by
    rintro ⟨⟨x, hxV⟩, hxs⟩ ⟨⟨y, hyV⟩, hys⟩ hxy
    have hval : x = y := Subtype.ext_iff.mp hxy
    subst hval
    rfl
  have hle : #s ≤ #C := Cardinal.mk_le_of_injective hginj
  have hsc : #s = ((m + 1 : ℕ) : Cardinal.{u}) := by
    rw [Cardinal.mk_fintype, Fintype.card_coe, hscard]
  have hm1_le : ((m + 1 : ℕ) : Cardinal.{u}) ≤ (m : Cardinal.{u}) :=
    (hsc ▸ hle).trans hcard
  have hnat : m + 1 ≤ m := Nat.cast_le.mp hm1_le
  omega

/-- **Finite heritability of König's Weak Property for finite-edge hypergraphs.** If `H` has
nonempty finite hyperedges and `(H.spanningSub E₀)` satisfies König's Weak Property for every finite
subset `E₀ ⊆ E(H)`, then `H` satisfies König's Weak Property. -/
theorem hasWeakKonigProperty_of_forall_finite_spanningSub {H : Hypergraph V}
    (hH : H.HasNonemptyEdges) (hfin : ∀ e ∈ E(H), e.Finite)
    (hhered : ∀ E₀ ⊆ E(H), E₀.Finite → (H.spanningSub E₀).HasWeakKonigProperty) :
    H.HasWeakKonigProperty := by
  classical
  obtain ⟨M, hM⟩ := H.exists_isMaximalMatching
  have hcovU : H.IsVertexCover (⋃₀ M) := hM.isVertexCover_sUnion hH
  have hM_le : #M ≤ H.cardVertexCoverNum := hM.isMatching.card_le_cardVertexCoverNum hH
  have hnu_le : H.cardVertexCoverNum ≤ #(⋃₀ M) := hcovU.cardVertexCoverNum_le hH
  rcases M.finite_or_infinite with hMfin | hMinf
  · have hsU_fin : (⋃₀ M).Finite :=
      hMfin.sUnion fun e he ↦ hfin e ((isMatching_iff.mp hM.isMatching).1 he)
    have hnu_lt : H.cardVertexCoverNum < Cardinal.aleph0 := by
      have hsU_lt : #(⋃₀ M) < Cardinal.aleph0 :=
        Cardinal.lt_aleph0_iff_finite.mpr hsU_fin.to_subtype
      exact hnu_le.trans_lt hsU_lt
    obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hnu_lt
    rcases k with _ | m
    · refine ⟨∅, H.isMatching_empty, ?_⟩
      rw [hk]
      simp
    · let hit : E(H) → Set (V(H) → Bool) :=
        fun e ↦ {f : V(H) → Bool | ∃ v : V(H), v.1 ∈ e.1 ∧ f v = true}
      have hhit_closed : ∀ e : E(H), IsClosed (hit e) := by
        intro e
        have hef : e.1.Finite := hfin e.1 e.2
        let eV : Set V(H) := {v : V(H) | v.1 ∈ e.1}
        have heV_fin : eV.Finite :=
          (hef.preimage Subtype.val_injective.injOn)
        have heq : hit e =
            ⋃ v ∈ eV, ((fun f : V(H) → Bool ↦ f v) ⁻¹' ({true} : Set Bool)) := by
          ext f
          simp [hit, eV]
        rw [heq]
        exact heV_fin.isClosed_biUnion fun v _ ↦
          (isClosed_discrete ({true} : Set Bool)).preimage (continuous_apply v)
      have hnot_fip : ¬ ∀ s : Finset E(H), (atMostTrueSet H m ∩ ⋂ e ∈ s, hit e).Nonempty := by
        intro hall
        obtain ⟨f, hf_atMost, hf_hit⟩ :=
          (isClosed_atMostTrueSet H m).isCompact.inter_iInter_nonempty hit hhit_closed hall
        let C : Set V := Subtype.val '' {v : V(H) | f v = true}
        have hCcov : H.IsVertexCover C := by
          rw [isVertexCover_iff]
          intro e he
          obtain ⟨v, hve, hfv⟩ := Set.mem_iInter.mp hf_hit ⟨e, he⟩
          exact ⟨v.1, hve, ⟨v, hfv, rfl⟩⟩
        have hCle : #C ≤ (m : Cardinal.{u}) := card_true_le_of_mem_atMostTrueSet hf_atMost
        have hle_m : ((m + 1 : ℕ) : Cardinal.{u}) ≤ (m : Cardinal.{u}) :=
          (hk ▸ hCcov.cardVertexCoverNum_le hH).trans hCle
        have hnat : m + 1 ≤ m := Nat.cast_le.mp hle_m
        omega
      push Not at hnot_fip
      obtain ⟨s, hs_empty⟩ := hnot_fip
      let E₀ : Set (Set V) := Subtype.val '' (s : Set E(H))
      have hE₀sub : E₀ ⊆ E(H) := by rintro _ ⟨e, -, rfl⟩; exact e.2
      have hE₀fin : E₀.Finite := s.finite_toSet.image Subtype.val
      have hnu_sub_ge : ((m + 1 : ℕ) : Cardinal.{u}) ≤ (H.spanningSub E₀).cardVertexCoverNum := by
        rw [le_cardVertexCoverNum_iff (hH.spanningSub E₀)]
        intro C hCV hC
        by_contra! hlt
        obtain ⟨n, -, hn_eq⟩ := Cardinal.exists_nat_eq_of_le_nat hlt.le
        have hCle : #C ≤ (m : Cardinal.{u}) := by
          have hn_lt : n < m + 1 := Nat.cast_lt.mp (hn_eq ▸ hlt)
          have hn_m : n ≤ m := by omega
          exact hn_eq.trans_le (Nat.cast_le.mpr hn_m)
        let f : V(H) → Bool := fun v ↦ @decide (v.1 ∈ C) (Classical.propDecidable _)
        have hf_atMost : f ∈ atMostTrueSet H m := mem_atMostTrueSet_of_card_le H hCle
        have hf_hit : f ∈ ⋂ e ∈ s, hit e := by
          refine Set.mem_iInter₂.mpr fun e hes ↦ ?_
          have heE₀ : e.1 ∈ E(H.spanningSub E₀) :=
            mem_spanningSub_edgeSet_iff.mpr ⟨⟨e, hes, rfl⟩, e.2⟩
          obtain ⟨x, hxe, hxC⟩ := isVertexCover_iff.mp hC e.1 heE₀
          exact ⟨⟨x, hCV hxC⟩, hxe,
            @decide_eq_true (x ∈ C) (Classical.propDecidable _) hxC⟩
        have hmem : f ∈ (∅ : Set (V(H) → Bool)) := by
          rw [← hs_empty]
          exact ⟨hf_atMost, hf_hit⟩
        exact hmem
      have hnu_sub_eq : (H.spanningSub E₀).cardVertexCoverNum = H.cardVertexCoverNum :=
        le_antisymm (cardVertexCoverNum_spanningSub_le hH) (hk ▸ hnu_sub_ge)
      obtain ⟨M₀, hM₀, hM₀card⟩ := hhered E₀ hE₀sub hE₀fin
      have hM₀H : H.IsMatching M₀ := by
        obtain ⟨hM₀E, hM₀disj⟩ := isMatching_iff.mp hM₀
        exact isMatching_iff.mpr
          ⟨fun e he ↦ (mem_spanningSub_edgeSet_iff.mp (hM₀E he)).2, hM₀disj⟩
      exact ⟨M₀, hM₀H, hM₀card.trans hnu_sub_eq⟩
  · have haleph_le : Cardinal.aleph0 ≤ #M := Cardinal.aleph0_le_mk_iff.mpr hMinf.to_subtype
    have hsup_le : (⨆ e : M, #(e.1 : Set V)) ≤ Cardinal.aleph0 := by
      refine ciSup_le' fun e ↦ ?_
      have hef : e.1.Finite := hfin e.1 ((isMatching_iff.mp hM.isMatching).1 e.2)
      exact (Cardinal.lt_aleph0_iff_finite.mpr hef.to_subtype).le
    have hsUnion_le : #(⋃₀ M) ≤ #M := by
      calc
        #(⋃₀ M) ≤ #M * ⨆ e : M, #(e.1 : Set V) := Cardinal.mk_sUnion_le M
        _ ≤ #M * Cardinal.aleph0 := mul_le_mul' le_rfl hsup_le
        _ = #M := Cardinal.mul_eq_left haleph_le haleph_le Cardinal.aleph0_ne_zero
    exact ⟨M, hM.isMatching, le_antisymm hM_le (hnu_le.trans hsUnion_le)⟩

end WeakKonigCompactness

end Hypergraph
