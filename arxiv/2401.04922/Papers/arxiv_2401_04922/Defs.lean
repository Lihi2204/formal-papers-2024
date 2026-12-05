module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Gasarch, Gary Peng, "The Induced
   Bipartite Ramsey Theorem: An Exposition", arXiv:2401.04922, https://arxiv.org/abs/2401.04922.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort

/-!
# Bipartite Graphs, Subset-Incidence Graphs, and Hypergraph Preliminaries

This module formalizes Sections 1–3 of William Gasarch and Gary Peng, *The Induced Bipartite Ramsey
Theorem: An Exposition* (`arXiv:2401.04922`), under standard Lean axioms. It develops explicit
bipartite simple graphs $G = (A, B, E)$ on disjoint sum vertex types `A ⊕ B`, canonical
decomposition of $2$-colored simple graphs into explicit bipartite form, the subset-incidence
bipartite graphs $B_{n, k}$, part-preserving induced graph embeddings, induced monochromatic copy
predicates and functoriality under graph embeddings and isomorphisms, all seven concrete graph and
subgraph benchmarks from the preliminary figures, $a$-uniform hypergraphs and homogeneous sets, the
$a$-ary hypergraph Ramsey theorem and Ramsey number $R_{a, c}(k)$, and the quantitative two-color
bipartite Ramsey theorem for complete bipartite graphs $K_{a, b}$ inside $K_{a 2^{2b}, 2b}$.

## Main declarations

- `Papers.arxiv_2401_04922.fromBipartiteSet`: explicit bipartite graph on `A ⊕ B` from a relation
  `E : Set (A × B)`.
- `Papers.arxiv_2401_04922.isoFromBipartiteSetOfColoring`: graph isomorphism decomposing any
  `Fin 2`-colored graph `G` into `fromBipartiteSet` over its two color classes.
- `Papers.arxiv_2401_04922.SubsetVertex`, `Papers.arxiv_2401_04922.subsetIncidenceGraph`: the
  subset-incidence bipartite graph $B_{n, k}$ with `#edgeFinset = k * n.choose k`.
- `Papers.arxiv_2401_04922.embeddingFromBipartiteParts`,
  `Papers.arxiv_2401_04922.embeddingSubsetIncidenceOfParts`,
  `Papers.arxiv_2401_04922.embeddingSubsetIncidenceGraph`: part-preserving induced embeddings
  between explicit bipartite and subset-incidence graphs.
- `Papers.arxiv_2401_04922.HasInducedMonoCopy`: existence of an induced monochromatic copy of a
  target graph `G` inside an edge-labeled host graph `H`.
- `Papers.arxiv_2401_04922.UniformHypergraph`, `Papers.arxiv_2401_04922.IsHomogeneousSet`,
  `Papers.arxiv_2401_04922.IsCompleteHomogeneousSet`: $a$-uniform hypergraphs and homogeneous
  vertex subsets.
- `Papers.arxiv_2401_04922.exists_hypergraph_homogeneous_set`,
  `Papers.arxiv_2401_04922.hypergraphRamseyNumber`: the $a$-ary Ramsey theorem and minimal
  threshold $R_{a, c}(k)$, bridged to `Finset.hypergraphRamsey` when `0 < c`.
- `Papers.arxiv_2401_04922.hasInducedMonoCopy_completeBipartiteGraph_explicit`,
  `Papers.arxiv_2401_04922.bipartite_ramsey_explicit`,
  `Papers.arxiv_2401_04922.exists_bipartite_ramsey`: quantitative pigeonhole bipartite Ramsey
  theorem forcing an induced (and hence subgraph) monochromatic $K_{a, b}$ in $K_{a 2^{2b}, 2b}$.

## Source correspondence

Corresponds to Sections 1–3 (`main.tex`, lines 50–328) of `arXiv:2401.04922`:
- Section 2.1, Definition 2.3 (bipartite graphs) and Figure 2.1:
  `fromBipartiteSet`, `isBipartiteWith_fromBipartiteSet`, `isBipartite_fromBipartiteSet`,
  `isoFromBipartiteSetOfColoring`, `exists_fin_iso_fromBipartiteSet_of_isBipartite`,
  `figTwoOneGraph`, `isBipartite_figTwoOneGraph`, `card_edgeFinset_figTwoOneGraph`.
- Section 2.1, Definition 2.4 (complete bipartite graphs $K_{|A|, |B|}$) and Figure 2.2:
  `fromBipartiteSet_univ`, `card_edgeFinset_completeBipartiteGraph`,
  `card_edgeFinset_completeBipartiteGraph_fin_three`.
- Section 2.1, Notation 2.5 ($B_{n, k}$) and Figure 2.3:
  `SubsetVertex`, `card_subsetVertex`, `subsetIncidenceGraph`,
  `isBipartiteWith_subsetIncidenceGraph`, `isBipartite_subsetIncidenceGraph`,
  `card_edgeFinset_subsetIncidenceGraph`, `degree_inr_subsetIncidenceGraph`,
  `card_edgeFinset_subsetIncidenceGraph_four_two`.
- Section 2.1, Notation 2.6 (subgraphs vs induced subgraphs) and Figures 2.4–2.7:
  `HasInducedMonoCopy`, `figTwoFourGraph`, `figTwoFourRedSubgraph`,
  `not_isInduced_figTwoFourRedSubgraph`, `figTwoFiveBlueSubgraph`,
  `isInduced_figTwoFiveBlueSubgraph`, `figTwoSixGraph`, `figTwoSixRedSubgraph`,
  `not_isInduced_figTwoSixRedSubgraph`, `figTwoSevenBlueSubgraph`,
  `isInduced_figTwoSevenBlueSubgraph`.
- Section 3, Definitions 3.1–3.2 ($a$-ary hypergraphs and homogeneous sets):
  `UniformHypergraph`, `IsHomogeneousSet`, `IsCompleteHomogeneousSet`,
  `isHomogeneousSet_univ_iff`, `isCompleteHomogeneousSet_iff_exists_isUniformMono`.
- Section 3, Theorem 3.3 and Notation 3.4:
  `exists_hypergraph_homogeneous_set`, `hypergraphRamseyNumber`, `hypergraphRamseyNumber_spec`,
  `hypergraphRamseyNumber_le_iff`, `le_hypergraphRamseyNumber`,
  `hypergraphRamseyNumber_eq_hypergraphRamsey`.
- Section 3.1, Theorem 3.5:
  `hasInducedMonoCopy_completeBipartiteGraph_explicit`, `bipartite_ramsey_explicit`,
  `exists_bipartite_ramsey`, `exists_induced_bipartite_ramsey_completeBipartiteGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2401_04922

/-! ### 1. Explicit Bipartite Graphs $G = (A, B, E)$ -/

section ExplicitBipartite

/-- Explicit bipartite simple graph on `A ⊕ B` determined by a cross-edge relation
`E : Set (A × B)`: `Sum.inl a` and `Sum.inr b` are adjacent if and only if `(a, b) ∈ E`, while
both `Set.range Sum.inl` and `Set.range Sum.inr` are independent sets. -/
def fromBipartiteSet {A B : Type*} (E : Set (A × B)) : SimpleGraph (A ⊕ B) where
  Adj
  | .inl a, .inr b => (a, b) ∈ E
  | .inr b, .inl a => (a, b) ∈ E
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False
  symm.symm u v h := by cases u <;> cases v <;> exact h
  loopless.irrefl u h := by cases u <;> exact h

/-- Definitional unfolding of `fromBipartiteSet`. -/
lemma fromBipartiteSet_def {A B : Type*} (E : Set (A × B)) :
    fromBipartiteSet E =
      { Adj := fun u v ↦ match u, v with
          | .inl a, .inr b => (a, b) ∈ E
          | .inr b, .inl a => (a, b) ∈ E
          | .inl _, .inl _ => False
          | .inr _, .inr _ => False
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
        loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ } := by rfl

@[simp, grind =]
theorem fromBipartiteSet_adj_inl_inr {A B : Type*} {E : Set (A × B)} {a : A} {b : B} :
    (fromBipartiteSet E).Adj (.inl a) (.inr b) ↔ (a, b) ∈ E := by rfl

@[simp, grind =]
theorem fromBipartiteSet_adj_inr_inl {A B : Type*} {E : Set (A × B)} {a : A} {b : B} :
    (fromBipartiteSet E).Adj (.inr b) (.inl a) ↔ (a, b) ∈ E := by rfl

@[simp]
theorem not_fromBipartiteSet_adj_inl_inl {A B : Type*} {E : Set (A × B)} {a₁ a₂ : A} :
    ¬ (fromBipartiteSet E).Adj (.inl a₁) (.inl a₂) := by exact id

@[simp]
theorem not_fromBipartiteSet_adj_inr_inr {A B : Type*} {E : Set (A × B)} {b₁ b₂ : B} :
    ¬ (fromBipartiteSet E).Adj (.inr b₁) (.inr b₂) := by exact id

/-- Full vertex-pair adjacency characterization for `fromBipartiteSet E`. -/
theorem fromBipartiteSet_adj {A B : Type*} {E : Set (A × B)} {u v : A ⊕ B} :
    (fromBipartiteSet E).Adj u v ↔
      (∃ a b, u = .inl a ∧ v = .inr b ∧ (a, b) ∈ E) ∨
        (∃ a b, u = .inr b ∧ v = .inl a ∧ (a, b) ∈ E) := by
  cases u <;> cases v <;> simp

/-- Decidability of adjacency in `fromBipartiteSet E` from decidable membership in `E`. -/
instance instDecidableRelFromBipartiteSetAdj {A B : Type*} (E : Set (A × B))
    [h : DecidablePred (· ∈ E)] : DecidableRel (fromBipartiteSet E).Adj
  | .inl a, .inr b => h (a, b)
  | .inr b, .inl a => h (a, b)
  | .inl _, .inl _ => isFalse (by exact id)
  | .inr _, .inr _ => isFalse (by exact id)

/-- Scoped decidability of adjacency in `completeBipartiteGraph A B`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj (A B : Type*) :
    DecidableRel (completeBipartiteGraph A B).Adj
  | .inl _, .inr _ => isTrue (by simp)
  | .inr _, .inl _ => isTrue (by simp)
  | .inl _, .inl _ => isFalse (by simp)
  | .inr _, .inr _ => isFalse (by simp)

/-- Monotonicity of `fromBipartiteSet` with respect to inclusion of cross-edge relations. -/
theorem fromBipartiteSet_mono {A B : Type*} {E₁ E₂ : Set (A × B)} (h : E₁ ⊆ E₂) :
    fromBipartiteSet E₁ ≤ fromBipartiteSet E₂ := by
  rintro (a | b) (a' | b') hadj
  · exact hadj
  · exact h hadj
  · exact h hadj
  · exact hadj

/-- Every explicit bipartite graph `fromBipartiteSet E` is a spanning subgraph of
`completeBipartiteGraph A B`. -/
theorem fromBipartiteSet_le_completeBipartiteGraph {A B : Type*} (E : Set (A × B)) :
    fromBipartiteSet E ≤ completeBipartiteGraph A B := by
  rintro (a | b) (a' | b') hadj
  · exact hadj.elim
  · simp
  · simp
  · exact hadj.elim

@[simp]
theorem fromBipartiteSet_empty (A B : Type*) :
    fromBipartiteSet (∅ : Set (A × B)) = ⊥ := by
  ext u v
  cases u <;> cases v <;> simp

/-- When `E` is the full Cartesian product `Set.univ`, `fromBipartiteSet E` equals
`completeBipartiteGraph A B`. -/
@[simp]
theorem fromBipartiteSet_univ (A B : Type*) :
    fromBipartiteSet (@Set.univ (A × B)) = completeBipartiteGraph A B := by
  ext u v
  cases u <;> cases v <;> simp

/-- Every graph `fromBipartiteSet E` is bipartite with canonical left part `Set.range Sum.inl` and
right part `Set.range Sum.inr`. -/
theorem isBipartiteWith_fromBipartiteSet {A B : Type*} (E : Set (A × B)) :
    (fromBipartiteSet E).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact Sum.inl_ne_inr hb.symm
  mem_of_adj u v hadj := by
    cases u <;> cases v
    · cases hadj
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · cases hadj

/-- Every graph of the form `fromBipartiteSet E` satisfies `SimpleGraph.IsBipartite`. -/
theorem isBipartite_fromBipartiteSet {A B : Type*} (E : Set (A × B)) :
    (fromBipartiteSet E).IsBipartite :=
  (isBipartiteWith_fromBipartiteSet E).isBipartite

/-- Exact edge count of `fromBipartiteSet E` on finite parts: unordered edges in
`(fromBipartiteSet E).edgeFinset` biject with ordered pairs in `E.toFinset`. -/
theorem card_edgeFinset_fromBipartiteSet {A B : Type*} [Fintype A] [Fintype B]
    (E : Set (A × B)) [DecidablePred (· ∈ E)] :
    #(fromBipartiteSet E).edgeFinset = #E.toFinset := by
  symm
  refine Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun e he ↦ ?_)
  · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, fromBipartiteSet_adj_inl_inr]
    exact Set.mem_toFinset.mp hp
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Prod.ext (Sum.inl.inj h₁) (Sum.inr.inj h₂)
    · exact absurd h₁ Sum.inl_ne_inr
  · rw [SimpleGraph.mem_edgeFinset] at he
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    cases u with
    | inl a =>
      cases v with
      | inl _ => cases huv
      | inr b => exact ⟨(a, b), Set.mem_toFinset.mpr huv, rfl⟩
    | inr b =>
      cases v with
      | inl a => exact ⟨(a, b), Set.mem_toFinset.mpr huv, Sym2.eq_swap⟩
      | inr _ => cases huv

/-- Exact edge count `#(completeBipartiteGraph A B).edgeFinset = card A * card B` on finite vertex
parts. -/
theorem card_edgeFinset_completeBipartiteGraph (A B : Type*) [Fintype A] [Fintype B] :
    #(completeBipartiteGraph A B).edgeFinset = Fintype.card A * Fintype.card B := by
  rw [← Fintype.card_prod, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (p : A × B) _ ↦ s(Sum.inl p.1, Sum.inr p.2))
    (fun _ _ ↦ by simp) (fun p₁ _ p₂ _ heq ↦ ?_) (fun e he ↦ ?_)
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Prod.ext (Sum.inl.inj h₁) (Sum.inr.inj h₂)
    · exact absurd h₁ Sum.inl_ne_inr
  · rw [SimpleGraph.mem_edgeFinset] at he
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    rcases u with a | b <;> rcases v with a' | b'
    · simp at huv
    · exact ⟨(a, b'), Finset.mem_univ _, rfl⟩
    · exact ⟨(a', b), Finset.mem_univ _, Sym2.eq_swap⟩
    · simp at huv

/-- Canonical graph isomorphism from any `Fin 2`-colored simple graph `(G, c)` to the explicit
bipartite graph `fromBipartiteSet` on its color-`0` and color-`1` vertex subtypes. -/
def isoFromBipartiteSetOfColoring {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) :
    G ≃g fromBipartiteSet {p : {v : V // c v = 0} × {v : V // c v = 1} | G.Adj p.1.1 p.2.1} where
  toFun v :=
    if h : c v = 0 then Sum.inl ⟨v, h⟩
    else Sum.inr ⟨v, by ext; have := (c v).isLt; omega⟩
  invFun
  | .inl u => u.1
  | .inr w => w.1
  left_inv v := by
    dsimp only
    split_ifs <;> rfl
  right_inv x := by
    rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
    · dsimp only
      split_ifs
      rfl
    · have hne : c v ≠ 0 := by rw [hv]; decide
      dsimp only
      split_ifs with h
      · exact absurd h hne
      · rfl
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk]
    split_ifs with hu hv
    · simp only [not_fromBipartiteSet_adj_inl_inl, false_iff]
      exact fun hadj ↦ c.valid hadj (hu.trans hv.symm)
    · simp
    · simp [G.adj_comm]
    · simp only [not_fromBipartiteSet_adj_inr_inr, false_iff]
      intro hadj
      have hu1 : c u = 1 := by ext; have := (c u).isLt; omega
      have hv1 : c v = 1 := by ext; have := (c v).isLt; omega
      exact c.valid hadj (hu1.trans hv1.symm)

@[simp]
theorem isoFromBipartiteSetOfColoring_apply {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (v : V) :
    isoFromBipartiteSetOfColoring c v =
      if h : c v = 0 then Sum.inl ⟨v, h⟩
      else Sum.inr ⟨v, by ext; have := (c v).isLt; omega⟩ := by rfl

theorem isoFromBipartiteSetOfColoring_apply_of_eq_zero {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) {v : V} (hv : c v = 0) :
    isoFromBipartiteSetOfColoring c v = Sum.inl ⟨v, hv⟩ := by
  rw [isoFromBipartiteSetOfColoring_apply]
  split_ifs
  rfl

theorem isoFromBipartiteSetOfColoring_apply_of_eq_one {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) {v : V} (hv : c v = 1) :
    isoFromBipartiteSetOfColoring c v = Sum.inr ⟨v, hv⟩ := by
  have hne : c v ≠ 0 := by rw [hv]; decide
  rw [isoFromBipartiteSetOfColoring_apply]
  split_ifs with h
  · exact absurd h hne
  · rfl

@[simp]
theorem isoFromBipartiteSetOfColoring_symm_apply_inl {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (u : {v : V // c v = 0}) :
    (isoFromBipartiteSetOfColoring c).symm (.inl u) = u.1 := by rfl

@[simp]
theorem isoFromBipartiteSetOfColoring_symm_apply_inr {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (w : {v : V // c v = 1}) :
    (isoFromBipartiteSetOfColoring c).symm (.inr w) = w.1 := by rfl

/-- Part-preserving graph isomorphism between two explicit bipartite graphs induced by bijections
`eL : A₁ ≃ A₂` and `eR : B₁ ≃ B₂` respecting the cross-edge relations. -/
def isoFromBipartiteParts {A₁ B₁ A₂ B₂ : Type*} {E₁ : Set (A₁ × B₁)} {E₂ : Set (A₂ × B₂)}
    (eL : A₁ ≃ A₂) (eR : B₁ ≃ B₂) (hiff : ∀ a b, (eL a, eR b) ∈ E₂ ↔ (a, b) ∈ E₁) :
    fromBipartiteSet E₁ ≃g fromBipartiteSet E₂ where
  toEquiv := eL.sumCongr eR
  map_rel_iff' {u v} := by
    cases u <;> cases v
    · simp
    · simpa using hiff _ _
    · simpa using hiff _ _
    · simp

@[simp]
theorem isoFromBipartiteParts_apply_inl {A₁ B₁ A₂ B₂ : Type*} {E₁ : Set (A₁ × B₁)}
    {E₂ : Set (A₂ × B₂)} (eL : A₁ ≃ A₂) (eR : B₁ ≃ B₂)
    (hiff : ∀ a b, (eL a, eR b) ∈ E₂ ↔ (a, b) ∈ E₁) (a : A₁) :
    isoFromBipartiteParts eL eR hiff (.inl a) = .inl (eL a) := by rfl

@[simp]
theorem isoFromBipartiteParts_apply_inr {A₁ B₁ A₂ B₂ : Type*} {E₁ : Set (A₁ × B₁)}
    {E₂ : Set (A₂ × B₂)} (eL : A₁ ≃ A₂) (eR : B₁ ≃ B₂)
    (hiff : ∀ a b, (eL a, eR b) ∈ E₂ ↔ (a, b) ∈ E₁) (b : B₁) :
    isoFromBipartiteParts eL eR hiff (.inr b) = .inr (eR b) := by rfl

@[simp]
theorem isoFromBipartiteParts_symm_apply_inl {A₁ B₁ A₂ B₂ : Type*} {E₁ : Set (A₁ × B₁)}
    {E₂ : Set (A₂ × B₂)} (eL : A₁ ≃ A₂) (eR : B₁ ≃ B₂)
    (hiff : ∀ a b, (eL a, eR b) ∈ E₂ ↔ (a, b) ∈ E₁) (a : A₂) :
    (isoFromBipartiteParts eL eR hiff).symm (.inl a) = .inl (eL.symm a) := by rfl

@[simp]
theorem isoFromBipartiteParts_symm_apply_inr {A₁ B₁ A₂ B₂ : Type*} {E₁ : Set (A₁ × B₁)}
    {E₂ : Set (A₂ × B₂)} (eL : A₁ ≃ A₂) (eR : B₁ ≃ B₂)
    (hiff : ∀ a b, (eL a, eR b) ∈ E₂ ↔ (a, b) ∈ E₁) (b : B₂) :
    (isoFromBipartiteParts eL eR hiff).symm (.inr b) = .inr (eR.symm b) := by rfl

/-- Every finite bipartite simple graph is isomorphic to `fromBipartiteSet E` for some finite index
sizes `c, d : ℕ` and cross-edge relation `E : Set (Fin c × Fin d)`. -/
theorem exists_fin_iso_fromBipartiteSet_of_isBipartite {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    ∃ (c d : ℕ) (E : Set (Fin c × Fin d)), Nonempty (G ≃g fromBipartiteSet E) := by
  cases nonempty_fintype V
  obtain ⟨col⟩ := hG
  let A₀ := {v : V // col v = 0}
  let B₀ := {v : V // col v = 1}
  let eA : A₀ ≃ Fin (Fintype.card A₀) := Fintype.equivFin A₀
  let eB : B₀ ≃ Fin (Fintype.card B₀) := Fintype.equivFin B₀
  let E : Set (Fin (Fintype.card A₀) × Fin (Fintype.card B₀)) :=
    {q | G.Adj (eA.symm q.1).1 (eB.symm q.2).1}
  refine ⟨Fintype.card A₀, Fintype.card B₀, E, ⟨?_⟩⟩
  refine (isoFromBipartiteParts eA eB ?_).comp (isoFromBipartiteSetOfColoring col)
  intro a b
  simp only [E, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  rfl

end ExplicitBipartite

/-! ### 2. Subset-Incidence Bipartite Graph $B_{n, k}$ and Part-Preserving Embeddings -/

section SubsetIncidence

/-- Right-part vertex type of the subset-incidence bipartite graph $B_{n, k}$, consisting of the
$k$-element finite subsets of `Fin n`. -/
abbrev SubsetVertex (n k : ℕ) : Type :=
  {X : Finset (Fin n) // X.card = k}

/-- Exact cardinality `n.choose k` of `SubsetVertex n k` for all `n, k : ℕ`. -/
theorem card_subsetVertex (n k : ℕ) : Fintype.card (SubsetVertex n k) = n.choose k := by
  rw [Fintype.card_subtype]
  have hpow : (Finset.univ : Finset (Finset (Fin n))).filter (fun X ↦ X.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext X
    simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_fin]

/-- The subset-incidence bipartite graph $B_{n, k}$ on `Fin n ⊕ SubsetVertex n k`, where `x : Fin n`
is adjacent to `X : SubsetVertex n k` if and only if `x ∈ X.1`. -/
def subsetIncidenceGraph (n k : ℕ) : SimpleGraph (Fin n ⊕ SubsetVertex n k) :=
  fromBipartiteSet {p | p.1 ∈ p.2.1}

/-- Definitional equality for `subsetIncidenceGraph`. -/
lemma subsetIncidenceGraph_def (n k : ℕ) :
    subsetIncidenceGraph n k = fromBipartiteSet {p | p.1 ∈ p.2.1} := by rfl

@[simp, grind =]
theorem subsetIncidenceGraph_adj_inl_inr {n k : ℕ} {x : Fin n} {X : SubsetVertex n k} :
    (subsetIncidenceGraph n k).Adj (.inl x) (.inr X) ↔ x ∈ X.1 := by rfl

@[simp, grind =]
theorem subsetIncidenceGraph_adj_inr_inl {n k : ℕ} {x : Fin n} {X : SubsetVertex n k} :
    (subsetIncidenceGraph n k).Adj (.inr X) (.inl x) ↔ x ∈ X.1 := by rfl

@[simp]
theorem not_subsetIncidenceGraph_adj_inl_inl {n k : ℕ} {x₁ x₂ : Fin n} :
    ¬ (subsetIncidenceGraph n k).Adj (.inl x₁) (.inl x₂) := by exact id

@[simp]
theorem not_subsetIncidenceGraph_adj_inr_inr {n k : ℕ} {X₁ X₂ : SubsetVertex n k} :
    ¬ (subsetIncidenceGraph n k).Adj (.inr X₁) (.inr X₂) := by exact id

/-- Full vertex-pair adjacency characterization for `subsetIncidenceGraph n k`. -/
theorem subsetIncidenceGraph_adj {n k : ℕ} {u v : Fin n ⊕ SubsetVertex n k} :
    (subsetIncidenceGraph n k).Adj u v ↔
      (∃ x X, u = .inl x ∧ v = .inr X ∧ x ∈ X.1) ∨
        (∃ x X, u = .inr X ∧ v = .inl x ∧ x ∈ X.1) :=
  fromBipartiteSet_adj

/-- Decidability of adjacency in `subsetIncidenceGraph n k`. -/
instance instDecidableRelSubsetIncidenceGraphAdj (n k : ℕ) :
    DecidableRel (subsetIncidenceGraph n k).Adj
  | .inl x, .inr X => inferInstanceAs (Decidable (x ∈ X.1))
  | .inr X, .inl x => inferInstanceAs (Decidable (x ∈ X.1))
  | .inl _, .inl _ => isFalse (by exact id)
  | .inr _, .inr _ => isFalse (by exact id)

/-- Canonical bipartition of `subsetIncidenceGraph n k` into `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_subsetIncidenceGraph (n k : ℕ) :
    (subsetIncidenceGraph n k).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_fromBipartiteSet _

/-- Every subset-incidence graph `subsetIncidenceGraph n k` is bipartite. -/
theorem isBipartite_subsetIncidenceGraph (n k : ℕ) :
    (subsetIncidenceGraph n k).IsBipartite :=
  isBipartite_fromBipartiteSet _

/-- Every right vertex `X : SubsetVertex n k` in `subsetIncidenceGraph n k` has degree `k`. -/
theorem degree_inr_subsetIncidenceGraph (n k : ℕ) (X : SubsetVertex n k) :
    (subsetIncidenceGraph n k).degree (.inr X) = k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (subsetIncidenceGraph n k).neighborFinset (.inr X) =
      X.1.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext u
    cases u <;> simp
  rw [hnb, Finset.card_map, X.2]

/-- Exact edge count `#(subsetIncidenceGraph n k).edgeFinset = k * n.choose k` for all `n, k : ℕ`
(including `n < k`, where both sides equal `0`). -/
theorem card_edgeFinset_subsetIncidenceGraph (n k : ℕ) :
    #(subsetIncidenceGraph n k).edgeFinset = k * n.choose k := by
  have hbij : #(subsetIncidenceGraph n k).edgeFinset =
      #((Finset.univ : Finset (SubsetVertex n k)).sigma fun X ↦ X.1) := by
    symm
    refine Finset.card_bij (fun q _ ↦ s(Sum.inl q.2, Sum.inr q.1))
      (fun q hq ↦ ?_) (fun q₁ _ q₂ _ heq ↦ ?_) (fun e he ↦ ?_)
    · rw [Finset.mem_sigma] at hq
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, subsetIncidenceGraph_adj_inl_inr]
      exact hq.2
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
      · have hX : q₁.1 = q₂.1 := Sum.inr.inj h₂
        have hx : q₁.2 = q₂.2 := Sum.inl.inj h₁
        cases q₁; cases q₂
        dsimp only at hX hx
        subst hX hx
        rfl
      · exact absurd h₁ Sum.inl_ne_inr
    · rw [SimpleGraph.mem_edgeFinset] at he
      refine Sym2.ind (fun u v huv ↦ ?_) e he
      rcases u with x | X <;> rcases v with x' | X'
      · cases huv
      · exact ⟨⟨X', x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ X', huv⟩, rfl⟩
      · exact ⟨⟨X, x'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ X, huv⟩, Sym2.eq_swap⟩
      · cases huv
  have hsum : ∑ X : SubsetVertex n k, #X.1 = ∑ _X : SubsetVertex n k, k :=
    Finset.sum_congr rfl fun X _ ↦ X.2
  rw [hbij, Finset.card_sigma, hsum, Finset.sum_const, Finset.card_univ, card_subsetVertex,
    smul_eq_mul, Nat.mul_comm]

/-- Part-preserving induced graph embedding between two `fromBipartiteSet` graphs constructed from
injective maps on the left and right parts preserving the cross-edge relation. -/
def embeddingFromBipartiteParts {A₁ B₁ A₂ B₂ : Type*} {E₁ : Set (A₁ × B₁)} {E₂ : Set (A₂ × B₂)}
    (fL : A₁ ↪ A₂) (fR : B₁ ↪ B₂) (hiff : ∀ a b, (fL a, fR b) ∈ E₂ ↔ (a, b) ∈ E₁) :
    fromBipartiteSet E₁ ↪g fromBipartiteSet E₂ where
  toEmbedding := fL.sumMap fR
  map_rel_iff' {u v} := by
    cases u <;> cases v
    · simp
    · simpa using hiff _ _
    · simpa using hiff _ _
    · simp

@[simp, grind =]
theorem embeddingFromBipartiteParts_apply_inl {A₁ B₁ A₂ B₂ : Type*} {E₁ : Set (A₁ × B₁)}
    {E₂ : Set (A₂ × B₂)} (fL : A₁ ↪ A₂) (fR : B₁ ↪ B₂)
    (hiff : ∀ a b, (fL a, fR b) ∈ E₂ ↔ (a, b) ∈ E₁) (a : A₁) :
    embeddingFromBipartiteParts fL fR hiff (.inl a) = .inl (fL a) := by rfl

@[simp, grind =]
theorem embeddingFromBipartiteParts_apply_inr {A₁ B₁ A₂ B₂ : Type*} {E₁ : Set (A₁ × B₁)}
    {E₂ : Set (A₂ × B₂)} (fL : A₁ ↪ A₂) (fR : B₁ ↪ B₂)
    (hiff : ∀ a b, (fL a, fR b) ∈ E₂ ↔ (a, b) ∈ E₁) (b : B₁) :
    embeddingFromBipartiteParts fL fR hiff (.inr b) = .inr (fR b) := by rfl

/-- Part-preserving induced graph embedding of an explicit bipartite graph `fromBipartiteSet E`
into `subsetIncidenceGraph n k` from part embeddings `fL : A ↪ Fin n` and
`fR : B ↪ SubsetVertex n k` satisfying `fL a ∈ (fR b).1 ↔ (a, b) ∈ E`. -/
def embeddingSubsetIncidenceOfParts {A B : Type*} {E : Set (A × B)} {n k : ℕ}
    (fL : A ↪ Fin n) (fR : B ↪ SubsetVertex n k)
    (hiff : ∀ a b, fL a ∈ (fR b).1 ↔ (a, b) ∈ E) :
    fromBipartiteSet E ↪g subsetIncidenceGraph n k :=
  embeddingFromBipartiteParts fL fR hiff

@[simp, grind =]
theorem embeddingSubsetIncidenceOfParts_apply_inl {A B : Type*} {E : Set (A × B)} {n k : ℕ}
    (fL : A ↪ Fin n) (fR : B ↪ SubsetVertex n k)
    (hiff : ∀ a b, fL a ∈ (fR b).1 ↔ (a, b) ∈ E) (a : A) :
    embeddingSubsetIncidenceOfParts fL fR hiff (.inl a) = .inl (fL a) := by rfl

@[simp, grind =]
theorem embeddingSubsetIncidenceOfParts_apply_inr {A B : Type*} {E : Set (A × B)} {n k : ℕ}
    (fL : A ↪ Fin n) (fR : B ↪ SubsetVertex n k)
    (hiff : ∀ a b, fL a ∈ (fR b).1 ↔ (a, b) ∈ E) (b : B) :
    embeddingSubsetIncidenceOfParts fL fR hiff (.inr b) = .inr (fR b) := by rfl

/-- Part-preserving induced graph embedding `subsetIncidenceGraph a b ↪g subsetIncidenceGraph n k`
between two subset-incidence bipartite graphs. -/
def embeddingSubsetIncidenceGraph {a b n k : ℕ}
    (fL : Fin a ↪ Fin n) (fR : SubsetVertex a b ↪ SubsetVertex n k)
    (hiff : ∀ x X, fL x ∈ (fR X).1 ↔ x ∈ X.1) :
    subsetIncidenceGraph a b ↪g subsetIncidenceGraph n k :=
  embeddingSubsetIncidenceOfParts fL fR hiff

@[simp, grind =]
theorem embeddingSubsetIncidenceGraph_apply_inl {a b n k : ℕ}
    (fL : Fin a ↪ Fin n) (fR : SubsetVertex a b ↪ SubsetVertex n k)
    (hiff : ∀ x X, fL x ∈ (fR X).1 ↔ x ∈ X.1) (x : Fin a) :
    embeddingSubsetIncidenceGraph fL fR hiff (.inl x) = .inl (fL x) := by rfl

@[simp, grind =]
theorem embeddingSubsetIncidenceGraph_apply_inr {a b n k : ℕ}
    (fL : Fin a ↪ Fin n) (fR : SubsetVertex a b ↪ SubsetVertex n k)
    (hiff : ∀ x X, fL x ∈ (fR X).1 ↔ x ∈ X.1) (X : SubsetVertex a b) :
    embeddingSubsetIncidenceGraph fL fR hiff (.inr X) = .inr (fR X) := by rfl

end SubsetIncidence

/-! ### 3. Induced Monochromatic Copies and Preliminary Figure Benchmarks -/

section InducedMonoCopy

/-- An edge-labeled host graph `(H, col)` contains an induced monochromatic copy of `G` in color
`c` if there exists an induced graph embedding `f : G ↪g H` mapping every edge of `G` to an edge of
`H` labeled `c`. -/
def HasInducedMonoCopy {V W κ : Type*} (H : SimpleGraph W) (G : SimpleGraph V)
    (col : H.EdgeLabeling κ) (c : κ) : Prop :=
  ∃ f : G ↪g H, ∀ e : G.edgeSet, col (f.mapEdgeSet e) = c

/-- Definitional equality for `HasInducedMonoCopy`. -/
lemma hasInducedMonoCopy_def {V W κ : Type*} (H : SimpleGraph W) (G : SimpleGraph V)
    (col : H.EdgeLabeling κ) (c : κ) :
    HasInducedMonoCopy H G col c =
      (∃ f : G ↪g H, ∀ e : G.edgeSet, col (f.mapEdgeSet e) = c) := by rfl

@[simp, grind =]
lemma hasInducedMonoCopy_iff {V W κ : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {col : H.EdgeLabeling κ} {c : κ} :
    HasInducedMonoCopy H G col c ↔
      ∃ f : G ↪g H, ∀ e : G.edgeSet, col (f.mapEdgeSet e) = c := by rfl

/-- Vertex-adjacency characterization of `HasInducedMonoCopy` via `SimpleGraph.EdgeLabeling.get`. -/
theorem hasInducedMonoCopy_iff_forall_adj {V W κ : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {col : H.EdgeLabeling κ} {c : κ} :
    HasInducedMonoCopy H G col c ↔
      ∃ f : G ↪g H, ∀ ⦃u v : V⦄ (h : G.Adj u v),
        col.get (f u) (f v) (f.map_adj_iff.mpr h) = c := by
  rw [hasInducedMonoCopy_iff]
  refine exists_congr fun f ↦ ⟨fun he u v h ↦ ?_, fun hadj ⟨e, he⟩ ↦ ?_⟩
  · exact he ⟨s(u, v), h⟩
  · exact Sym2.ind (fun u v huv ↦ hadj huv) e he

/-- Constructor for `HasInducedMonoCopy` from an induced embedding `f : G ↪g H` and edge colors on
ordered adjacent vertex pairs. -/
theorem HasInducedMonoCopy.of_forall_adj {V W κ : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {col : H.EdgeLabeling κ} {c : κ} (f : G ↪g H)
    (hadj : ∀ ⦃u v : V⦄ (h : G.Adj u v), col.get (f u) (f v) (f.map_adj_iff.mpr h) = c) :
    HasInducedMonoCopy H G col c :=
  hasInducedMonoCopy_iff_forall_adj.mpr ⟨f, hadj⟩

/-- Specialized constructor for `HasInducedMonoCopy` when the target graph is `fromBipartiteSet E`,
checking edge colors only on left-to-right pairs `(a, b) ∈ E`. -/
theorem HasInducedMonoCopy.fromBipartiteSet_of_inl_inr {A B W κ : Type*} {H : SimpleGraph W}
    {E : Set (A × B)} {col : H.EdgeLabeling κ} {c : κ} (f : fromBipartiteSet E ↪g H)
    (hcross : ∀ (a : A) (b : B) (h : (a, b) ∈ E),
      col.get (f (.inl a)) (f (.inr b)) (f.map_adj_iff.mpr h) = c) :
    HasInducedMonoCopy H (fromBipartiteSet E) col c := by
  refine HasInducedMonoCopy.of_forall_adj f ?_
  rintro (a | b) (a' | b') hadj
  · cases hadj
  · exact hcross a b' hadj
  · rw [SimpleGraph.EdgeLabeling.get_comm]
    exact hcross a' b hadj
  · cases hadj

/-- Every induced `c`-monochromatic copy `f : G ↪g H` restricts to an induced graph embedding
`G ↪g col.labelGraph c` into the `c`-color subgraph. -/
theorem HasInducedMonoCopy.embedding_labelGraph {V W κ : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {col : H.EdgeLabeling κ} {c : κ}
    (h : HasInducedMonoCopy H G col c) :
    Nonempty (G ↪g col.labelGraph c) := by
  obtain ⟨f, hf⟩ := hasInducedMonoCopy_iff_forall_adj.mp h
  refine ⟨{ toEmbedding := f.toEmbedding, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
  refine ⟨fun ⟨hH, _⟩ ↦ f.map_adj_iff.mp hH, fun hG ↦ ?_⟩
  exact ⟨f.map_adj_iff.mpr hG, hf hG⟩

/-- An induced `c`-monochromatic copy of `G` in `(H, col)` yields induced containment
`G ⊴ col.labelGraph c`. -/
theorem HasInducedMonoCopy.isIndContained_labelGraph {V W κ : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {col : H.EdgeLabeling κ} {c : κ}
    (h : HasInducedMonoCopy H G col c) :
    G ⊴ col.labelGraph c :=
  let ⟨g⟩ := h.embedding_labelGraph
  g.isIndContained

/-- An induced `c`-monochromatic copy of `G` in `(H, col)` yields graph containment
`G ⊑ col.labelGraph c`. -/
theorem HasInducedMonoCopy.isContained_labelGraph {V W κ : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {col : H.EdgeLabeling κ} {c : κ}
    (h : HasInducedMonoCopy H G col c) :
    G ⊑ col.labelGraph c :=
  let ⟨g⟩ := h.embedding_labelGraph
  g.isContained

/-- Contravariant functoriality of `HasInducedMonoCopy` in the target graph along an induced
embedding `g : G₁ ↪g G₂`. -/
theorem HasInducedMonoCopy.of_embedding_target {V₁ V₂ W κ : Type*} {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {col : H.EdgeLabeling κ} {c : κ}
    (g : G₁ ↪g G₂) (h : HasInducedMonoCopy H G₂ col c) :
    HasInducedMonoCopy H G₁ col c := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.comp g, fun e ↦ ?_⟩
  have hmap : (f.comp g).mapEdgeSet e = f.mapEdgeSet (g.mapEdgeSet e) := by
    ext
    simp [Sym2.map_map]
  rw [hmap]
  exact hf (g.mapEdgeSet e)

/-- Covariant functoriality of `HasInducedMonoCopy` in the host graph along an induced embedding
`g : H₁ ↪g H₂` with pulled-back edge labeling `col.pullback g.toHom`. -/
theorem HasInducedMonoCopy.of_embedding_host {V W₁ W₂ κ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {G : SimpleGraph V} {col : H₂.EdgeLabeling κ} {c : κ}
    (g : H₁ ↪g H₂) (h : HasInducedMonoCopy H₁ G (col.pullback g.toHom) c) :
    HasInducedMonoCopy H₂ G col c := by
  obtain ⟨f, hf⟩ := h
  refine ⟨g.comp f, fun e ↦ ?_⟩
  have hmap : (g.comp f).mapEdgeSet e = g.toHom.mapEdgeSet (f.mapEdgeSet e) := by
    ext
    simp [Sym2.map_map]
  rw [hmap]
  exact hf e

/-- Transfer of `HasInducedMonoCopy` along a target graph isomorphism `e : G₁ ≃g G₂`. -/
theorem HasInducedMonoCopy.of_iso_target {V₁ V₂ W κ : Type*} {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {col : H.EdgeLabeling κ} {c : κ}
    (e : G₁ ≃g G₂) (h : HasInducedMonoCopy H G₂ col c) :
    HasInducedMonoCopy H G₁ col c :=
  h.of_embedding_target e.toEmbedding

/-- Invariance of `HasInducedMonoCopy` under target graph isomorphism `e : G₁ ≃g G₂`. -/
theorem hasInducedMonoCopy_iff_of_iso_target {V₁ V₂ W κ : Type*} {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {col : H.EdgeLabeling κ} {c : κ}
    (e : G₁ ≃g G₂) :
    HasInducedMonoCopy H G₁ col c ↔ HasInducedMonoCopy H G₂ col c :=
  ⟨fun h ↦ h.of_iso_target e.symm, fun h ↦ h.of_iso_target e⟩

/-- Transfer of `HasInducedMonoCopy` along a host graph isomorphism `e : H₁ ≃g H₂`. -/
theorem HasInducedMonoCopy.of_iso_host {V W₁ W₂ κ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {G : SimpleGraph V} {col : H₂.EdgeLabeling κ} {c : κ}
    (e : H₁ ≃g H₂) (h : HasInducedMonoCopy H₁ G (col.pullback e.toHom) c) :
    HasInducedMonoCopy H₂ G col c :=
  h.of_embedding_host e.toEmbedding

/-- Equivalence of `HasInducedMonoCopy` under host graph isomorphism `e : H₁ ≃g H₂`. -/
theorem hasInducedMonoCopy_iff_of_iso_host {V W₁ W₂ κ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {G : SimpleGraph V} {col : H₂.EdgeLabeling κ} {c : κ}
    (e : H₁ ≃g H₂) :
    HasInducedMonoCopy H₁ G (col.pullback e.toHom) c ↔ HasInducedMonoCopy H₂ G col c := by
  refine ⟨fun h ↦ h.of_iso_host e, fun h ↦ ?_⟩
  obtain ⟨f, hf⟩ := hasInducedMonoCopy_iff_forall_adj.mp h
  refine HasInducedMonoCopy.of_forall_adj (e.symm.toEmbedding.comp f) (fun u v hG ↦ ?_)
  have heq : (e.toHom.mapEdgeSet
      ⟨s(e.symm (f u), e.symm (f v)), (e.symm.toEmbedding.comp f).map_adj_iff.mpr hG⟩) =
      ⟨s(f u, f v), f.map_adj_iff.mpr hG⟩ := by
    ext
    simp
  exact (congrArg col heq).trans (hf hG)

end InducedMonoCopy

section FigureBenchmarks

/-- The seven cross-edges of the benchmark bipartite graph on `Fin 3 ⊕ Fin 3`:
`(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`, `(1, 2)`, `(2, 1)`, and `(2, 2)`. -/
def figTwoOneEdges : Finset (Fin 3 × Fin 3) :=
  {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)}

/-- Benchmark bipartite graph on `Fin 3 ⊕ Fin 3` with edge set `figTwoOneEdges`. -/
def figTwoOneGraph : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  fromBipartiteSet {p | p ∈ figTwoOneEdges}

/-- Decidability of adjacency in `figTwoOneGraph`. -/
instance instDecidableRelFigTwoOneGraphAdj : DecidableRel figTwoOneGraph.Adj
  | .inl a, .inr b => inferInstanceAs (Decidable ((a, b) ∈ figTwoOneEdges))
  | .inr b, .inl a => inferInstanceAs (Decidable ((a, b) ∈ figTwoOneEdges))
  | .inl _, .inl _ => isFalse (by exact id)
  | .inr _, .inr _ => isFalse (by exact id)

/-- Explicit bipartition of `figTwoOneGraph`. -/
theorem isBipartiteWith_figTwoOneGraph :
    figTwoOneGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_fromBipartiteSet _

/-- `figTwoOneGraph` is bipartite. -/
theorem isBipartite_figTwoOneGraph : figTwoOneGraph.IsBipartite :=
  isBipartite_fromBipartiteSet _

/-- `figTwoOneGraph` has exactly `7` edges. -/
theorem card_edgeFinset_figTwoOneGraph : #figTwoOneGraph.edgeFinset = 7 := by
  decide

/-- The complete bipartite graph $K_{3, 3}$ on `Fin 3 ⊕ Fin 3` has exactly `9` edges. -/
theorem card_edgeFinset_completeBipartiteGraph_fin_three :
    #(completeBipartiteGraph (Fin 3) (Fin 3)).edgeFinset = 9 := by
  rw [card_edgeFinset_completeBipartiteGraph]
  decide

/-- The subset-incidence bipartite graph $B_{4, 2}$ has exactly `12` edges. -/
theorem card_edgeFinset_subsetIncidenceGraph_four_two :
    #(subsetIncidenceGraph 4 2).edgeFinset = 12 := by
  rw [card_edgeFinset_subsetIncidenceGraph]
  decide

/-- Ambient five-edge set `{0, 1}`, `{0, 2}`, `{0, 3}`, `{1, 3}`, `{2, 3}` on `Fin 4`. -/
def figTwoFourAmbientEdges : Finset (Sym2 (Fin 4)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(1, 3), s(2, 3)}

/-- Ambient four-vertex benchmark graph on `Fin 4` with edge set `figTwoFourAmbientEdges`. -/
def figTwoFourGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {e | e ∈ figTwoFourAmbientEdges}

/-- Decidability of adjacency in `figTwoFourGraph`. -/
instance instDecidableRelFigTwoFourGraphAdj : DecidableRel figTwoFourGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (s(a, b) ∈ figTwoFourAmbientEdges ∧ a ≠ b))

/-- Non-induced three-vertex subgraph of `figTwoFourGraph` on `{0, 1, 3}` retaining only the two
edges `{0, 1}` and `{0, 3}` (omitting `{1, 3}`). -/
def figTwoFourRedSubgraph : figTwoFourGraph.Subgraph where
  verts := {v : Fin 4 | v ∈ ({0, 1, 3} : Finset (Fin 4))}
  Adj a b := s(a, b) ∈ ({s(0, 1), s(0, 3)} : Finset (Sym2 (Fin 4)))
  adj_sub {u v} h := by
    exact (by decide : ∀ a b : Fin 4,
      s(a, b) ∈ ({s(0, 1), s(0, 3)} : Finset (Sym2 (Fin 4))) →
        figTwoFourGraph.Adj a b) u v h
  edge_vert {u v} h := by
    exact (by decide : ∀ a b : Fin 4,
      s(a, b) ∈ ({s(0, 1), s(0, 3)} : Finset (Sym2 (Fin 4))) →
        a ∈ ({0, 1, 3} : Finset (Fin 4))) u v h
  symm := ⟨fun u v h ↦ by
    exact (by decide : ∀ a b : Fin 4,
      s(a, b) ∈ ({s(0, 1), s(0, 3)} : Finset (Sym2 (Fin 4))) →
        s(b, a) ∈ ({s(0, 1), s(0, 3)} : Finset (Sym2 (Fin 4)))) u v h⟩

/-- Decidability of adjacency in `figTwoFourRedSubgraph`. -/
instance instDecidableRelFigTwoFourRedSubgraphAdj : DecidableRel figTwoFourRedSubgraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (s(a, b) ∈ ({s(0, 1), s(0, 3)} : Finset (Sym2 (Fin 4)))))

/-- `figTwoFourRedSubgraph` is not an induced subgraph of `figTwoFourGraph`, witnessed by the
missing ambient edge between `1` and `3`. -/
theorem not_isInduced_figTwoFourRedSubgraph : ¬ figTwoFourRedSubgraph.IsInduced := by
  intro h
  have h13 : figTwoFourRedSubgraph.Adj 1 3 :=
    h (by decide : (1 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)))
      (by decide : (3 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)))
      (by decide : figTwoFourGraph.Adj 1 3)
  exact (by decide : ¬ figTwoFourRedSubgraph.Adj 1 3) h13

/-- Induced three-vertex subgraph of `figTwoFourGraph` on `{0, 1, 3}` retaining all three ambient
edges `{0, 1}`, `{0, 3}`, and `{1, 3}`. -/
def figTwoFiveBlueSubgraph : figTwoFourGraph.Subgraph where
  verts := {v : Fin 4 | v ∈ ({0, 1, 3} : Finset (Fin 4))}
  Adj a b := s(a, b) ∈ ({s(0, 1), s(0, 3), s(1, 3)} : Finset (Sym2 (Fin 4)))
  adj_sub {u v} h := by
    exact (by decide : ∀ a b : Fin 4,
      s(a, b) ∈ ({s(0, 1), s(0, 3), s(1, 3)} : Finset (Sym2 (Fin 4))) →
        figTwoFourGraph.Adj a b) u v h
  edge_vert {u v} h := by
    exact (by decide : ∀ a b : Fin 4,
      s(a, b) ∈ ({s(0, 1), s(0, 3), s(1, 3)} : Finset (Sym2 (Fin 4))) →
        a ∈ ({0, 1, 3} : Finset (Fin 4))) u v h
  symm := ⟨fun u v h ↦ by
    exact (by decide : ∀ a b : Fin 4,
      s(a, b) ∈ ({s(0, 1), s(0, 3), s(1, 3)} : Finset (Sym2 (Fin 4))) →
        s(b, a) ∈ ({s(0, 1), s(0, 3), s(1, 3)} : Finset (Sym2 (Fin 4)))) u v h⟩

/-- Decidability of adjacency in `figTwoFiveBlueSubgraph`. -/
instance instDecidableRelFigTwoFiveBlueSubgraphAdj : DecidableRel figTwoFiveBlueSubgraph.Adj :=
  fun a b ↦
    inferInstanceAs (Decidable (s(a, b) ∈ ({s(0, 1), s(0, 3), s(1, 3)} : Finset (Sym2 (Fin 4)))))

/-- `figTwoFiveBlueSubgraph` is an induced subgraph of `figTwoFourGraph`. -/
theorem isInduced_figTwoFiveBlueSubgraph : figTwoFiveBlueSubgraph.IsInduced :=
  fun v hv w hw hadj ↦
    (by decide : ∀ a b : Fin 4,
      a ∈ ({0, 1, 3} : Finset (Fin 4)) →
      b ∈ ({0, 1, 3} : Finset (Fin 4)) →
      figTwoFourGraph.Adj a b → figTwoFiveBlueSubgraph.Adj a b) v w hv hw hadj

/-- Ambient seven cross-edges `(0, 0)`, `(0, 1)`, `(0, 2)`, `(1, 1)`, `(2, 0)`, `(2, 1)`, `(2, 2)`
for the bipartite induced-vs-non-induced benchmark on `Fin 3 ⊕ Fin 3`. -/
def figTwoSixAmbientEdges : Finset (Fin 3 × Fin 3) :=
  {(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 1), (2, 2)}

/-- Ambient bipartite graph on `Fin 3 ⊕ Fin 3` with cross-edges `figTwoSixAmbientEdges`. -/
def figTwoSixGraph : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  fromBipartiteSet {p | p ∈ figTwoSixAmbientEdges}

/-- Decidability of adjacency in `figTwoSixGraph`. -/
instance instDecidableRelFigTwoSixGraphAdj : DecidableRel figTwoSixGraph.Adj
  | .inl a, .inr b => inferInstanceAs (Decidable ((a, b) ∈ figTwoSixAmbientEdges))
  | .inr b, .inl a => inferInstanceAs (Decidable ((a, b) ∈ figTwoSixAmbientEdges))
  | .inl _, .inl _ => isFalse (by exact id)
  | .inr _, .inr _ => isFalse (by exact id)

/-- `figTwoSixGraph` is bipartite. -/
theorem isBipartite_figTwoSixGraph : figTwoSixGraph.IsBipartite :=
  isBipartite_fromBipartiteSet _

/-- Five-vertex subset `{.inl 0, .inl 1, .inl 2, .inr 0, .inr 1}` on `Fin 3 ⊕ Fin 3`. -/
def figTwoSixSubgraphVerts : Finset (Fin 3 ⊕ Fin 3) :=
  {.inl 0, .inl 1, .inl 2, .inr 0, .inr 1}

/-- Three cross-edges `(0, 0)`, `(1, 1)`, `(2, 1)` of the non-induced bipartite subgraph on
`figTwoSixSubgraphVerts`. -/
def figTwoSixRedEdges : Finset (Fin 3 × Fin 3) :=
  {(0, 0), (1, 1), (2, 1)}

/-- Non-induced five-vertex subgraph of `figTwoSixGraph` on `figTwoSixSubgraphVerts` with cross-edge
set `figTwoSixRedEdges` (omitting `(0, 1)` and `(2, 0)`). -/
def figTwoSixRedSubgraph : figTwoSixGraph.Subgraph where
  verts := {u | u ∈ figTwoSixSubgraphVerts}
  Adj := (fromBipartiteSet {p | p ∈ figTwoSixRedEdges}).Adj
  adj_sub {u v} h := by
    exact fromBipartiteSet_mono
      (fun p hp ↦ (by decide : figTwoSixRedEdges ⊆ figTwoSixAmbientEdges) hp) h
  edge_vert {u v} h := by
    rcases u with a | b <;> rcases v with a' | b'
    · cases h
    · exact (by decide : ∀ p ∈ figTwoSixRedEdges, Sum.inl p.1 ∈ figTwoSixSubgraphVerts) (a, b') h
    · exact (by decide : ∀ p ∈ figTwoSixRedEdges, Sum.inr p.2 ∈ figTwoSixSubgraphVerts) (a', b) h
    · cases h

/-- Decidability of adjacency in `figTwoSixRedSubgraph`. -/
instance instDecidableRelFigTwoSixRedSubgraphAdj : DecidableRel figTwoSixRedSubgraph.Adj
  | .inl a, .inr b => inferInstanceAs (Decidable ((a, b) ∈ figTwoSixRedEdges))
  | .inr b, .inl a => inferInstanceAs (Decidable ((a, b) ∈ figTwoSixRedEdges))
  | .inl _, .inl _ => isFalse (by exact id)
  | .inr _, .inr _ => isFalse (by exact id)

/-- `figTwoSixRedSubgraph` is not an induced subgraph of `figTwoSixGraph`, witnessed by the missing
ambient edge between `Sum.inl 0` and `Sum.inr 1`. -/
theorem not_isInduced_figTwoSixRedSubgraph : ¬ figTwoSixRedSubgraph.IsInduced := by
  intro h
  have h01 : figTwoSixRedSubgraph.Adj (.inl 0) (.inr 1) :=
    h (by decide : (Sum.inl 0 : Fin 3 ⊕ Fin 3) ∈ figTwoSixSubgraphVerts)
      (by decide : (Sum.inr 1 : Fin 3 ⊕ Fin 3) ∈ figTwoSixSubgraphVerts)
      (by decide : figTwoSixGraph.Adj (.inl 0) (.inr 1))
  exact (by decide : ¬ figTwoSixRedSubgraph.Adj (.inl 0) (.inr 1)) h01

/-- Five cross-edges `(0, 0)`, `(0, 1)`, `(1, 1)`, `(2, 0)`, `(2, 1)` of the induced bipartite
subgraph on `figTwoSixSubgraphVerts`. -/
def figTwoSevenBlueEdges : Finset (Fin 3 × Fin 3) :=
  {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1)}

/-- Induced five-vertex subgraph of `figTwoSixGraph` on `figTwoSixSubgraphVerts` with cross-edge set
`figTwoSevenBlueEdges`. -/
def figTwoSevenBlueSubgraph : figTwoSixGraph.Subgraph where
  verts := {u | u ∈ figTwoSixSubgraphVerts}
  Adj := (fromBipartiteSet {p | p ∈ figTwoSevenBlueEdges}).Adj
  adj_sub {u v} h := by
    exact fromBipartiteSet_mono
      (fun p hp ↦ (by decide : figTwoSevenBlueEdges ⊆ figTwoSixAmbientEdges) hp) h
  edge_vert {u v} h := by
    rcases u with a | b <;> rcases v with a' | b'
    · cases h
    · exact (by decide : ∀ p ∈ figTwoSevenBlueEdges, Sum.inl p.1 ∈ figTwoSixSubgraphVerts)
        (a, b') h
    · exact (by decide : ∀ p ∈ figTwoSevenBlueEdges, Sum.inr p.2 ∈ figTwoSixSubgraphVerts)
        (a', b) h
    · cases h

/-- Decidability of adjacency in `figTwoSevenBlueSubgraph`. -/
instance instDecidableRelFigTwoSevenBlueSubgraphAdj : DecidableRel figTwoSevenBlueSubgraph.Adj
  | .inl a, .inr b => inferInstanceAs (Decidable ((a, b) ∈ figTwoSevenBlueEdges))
  | .inr b, .inl a => inferInstanceAs (Decidable ((a, b) ∈ figTwoSevenBlueEdges))
  | .inl _, .inl _ => isFalse (by exact id)
  | .inr _, .inr _ => isFalse (by exact id)

/-- `figTwoSevenBlueSubgraph` is an induced subgraph of `figTwoSixGraph`. -/
theorem isInduced_figTwoSevenBlueSubgraph : figTwoSevenBlueSubgraph.IsInduced :=
  fun v hv w hw hadj ↦
    (by decide : ∀ a b : Fin 3 ⊕ Fin 3,
      a ∈ figTwoSixSubgraphVerts →
      b ∈ figTwoSixSubgraphVerts →
      figTwoSixGraph.Adj a b → figTwoSevenBlueSubgraph.Adj a b) v w hv hw hadj

end FigureBenchmarks

/-! ### 4. Uniform Hypergraphs, $a$-ary Ramsey Numbers, and the Bipartite Ramsey Theorem -/

section UniformHypergraphs

/-- An $a$-uniform hypergraph on vertex type `V`, represented as a set of $a$-element finite
subsets of `V`. In classical hypergraph terminology one restricts to `1 ≤ a`, while this type is
well-defined for all `a : ℕ`. -/
abbrev UniformHypergraph (V : Type*) (a : ℕ) : Type _ :=
  Set {e : Finset V // e.card = a}

/-- A finite vertex subset `H : Finset V` is homogeneous for an edge coloring `col : E → κ` of an
`a`-uniform hypergraph `E : UniformHypergraph V a` if `col` takes a constant value on all
hyperedges of `E` contained in `H`. -/
def IsHomogeneousSet {V κ : Type*} {a : ℕ} (E : UniformHypergraph V a) (col : E → κ)
    (H : Finset V) : Prop :=
  ∀ (e₁ e₂ : E), e₁.1.1 ⊆ H → e₂.1.1 ⊆ H → col e₁ = col e₂

/-- Definitional equality for `IsHomogeneousSet`. -/
lemma isHomogeneousSet_def {V κ : Type*} {a : ℕ} (E : UniformHypergraph V a) (col : E → κ)
    (H : Finset V) :
    IsHomogeneousSet E col H =
      (∀ (e₁ e₂ : E), e₁.1.1 ⊆ H → e₂.1.1 ⊆ H → col e₁ = col e₂) := by rfl

@[simp, grind =]
lemma isHomogeneousSet_iff {V κ : Type*} {a : ℕ} {E : UniformHypergraph V a} {col : E → κ}
    {H : Finset V} :
    IsHomogeneousSet E col H ↔
      ∀ (e₁ e₂ : E), e₁.1.1 ⊆ H → e₂.1.1 ⊆ H → col e₁ = col e₂ := by rfl

/-- Downward subset closure of `IsHomogeneousSet`. -/
theorem IsHomogeneousSet.subset {V κ : Type*} {a : ℕ} {E : UniformHypergraph V a} {col : E → κ}
    {H₁ H₂ : Finset V} (h : IsHomogeneousSet E col H₂) (hsub : H₁ ⊆ H₂) :
    IsHomogeneousSet E col H₁ :=
  fun e₁ e₂ h₁ h₂ ↦ h e₁ e₂ (h₁.trans hsub) (h₂.trans hsub)

/-- Specialization of `IsHomogeneousSet` to the complete $a$-uniform hypergraph on `V`: every two
$a$-element subsets of `H` receive the same color under `col`. -/
def IsCompleteHomogeneousSet {V κ : Type*} (a : ℕ)
    (col : {e : Finset V // e.card = a} → κ) (H : Finset V) : Prop :=
  ∀ (e₁ e₂ : {e : Finset V // e.card = a}), e₁.1 ⊆ H → e₂.1 ⊆ H → col e₁ = col e₂

/-- Definitional equality for `IsCompleteHomogeneousSet`. -/
lemma isCompleteHomogeneousSet_def {V κ : Type*} (a : ℕ)
    (col : {e : Finset V // e.card = a} → κ) (H : Finset V) :
    IsCompleteHomogeneousSet a col H =
      (∀ (e₁ e₂ : {e : Finset V // e.card = a}), e₁.1 ⊆ H → e₂.1 ⊆ H → col e₁ = col e₂) := by rfl

@[simp, grind =]
lemma isCompleteHomogeneousSet_iff {V κ : Type*} {a : ℕ}
    {col : {e : Finset V // e.card = a} → κ} {H : Finset V} :
    IsCompleteHomogeneousSet a col H ↔
      ∀ (e₁ e₂ : {e : Finset V // e.card = a}), e₁.1 ⊆ H → e₂.1 ⊆ H → col e₁ = col e₂ := by rfl

/-- Equivalence between `IsHomogeneousSet` on the complete hypergraph `Set.univ` and
`IsCompleteHomogeneousSet`. -/
theorem isHomogeneousSet_univ_iff {V κ : Type*} {a : ℕ}
    (col : {e : Finset V // e.card = a} → κ) (H : Finset V) :
    IsHomogeneousSet (@Set.univ {e : Finset V // e.card = a}) (fun e ↦ col e.1) H ↔
      IsCompleteHomogeneousSet a col H := by
  rw [isHomogeneousSet_iff, isCompleteHomogeneousSet_iff]
  exact ⟨fun h e₁ e₂ h₁ h₂ ↦ h ⟨e₁, trivial⟩ ⟨e₂, trivial⟩ h₁ h₂,
    fun h e₁ e₂ h₁ h₂ ↦ h e₁.1 e₂.1 h₁ h₂⟩

/-- Downward subset closure of `IsCompleteHomogeneousSet`. -/
theorem IsCompleteHomogeneousSet.subset {V κ : Type*} {a : ℕ}
    {col : {e : Finset V // e.card = a} → κ} {H₁ H₂ : Finset V}
    (h : IsCompleteHomogeneousSet a col H₂) (hsub : H₁ ⊆ H₂) :
    IsCompleteHomogeneousSet a col H₁ :=
  fun e₁ e₂ h₁ h₂ ↦ h e₁ e₂ (h₁.trans hsub) (h₂.trans hsub)

/-- Pushforward of `IsCompleteHomogeneousSet` along an injective vertex map `f : V' ↪ V`. -/
theorem IsCompleteHomogeneousSet.of_map {V V' κ : Type*} {a : ℕ}
    {col : {e : Finset V // e.card = a} → κ} {H : Finset V'} (f : V' ↪ V)
    (hH : IsCompleteHomogeneousSet a
      (fun e ↦ col ⟨e.1.map f, (Finset.card_map f).trans e.2⟩) H) :
    IsCompleteHomogeneousSet a col (H.map f) := by
  classical
  intro e₁ e₂ he₁ he₂
  let e₁' : Finset V' := H.filter (fun x ↦ f x ∈ e₁.1)
  let e₂' : Finset V' := H.filter (fun x ↦ f x ∈ e₂.1)
  have hmap₁ : e₁'.map f = e₁.1 := by
    ext y
    simp only [e₁', Finset.mem_map, Finset.mem_filter]
    refine ⟨fun ⟨x, ⟨_, hfx⟩, hy⟩ ↦ hy ▸ hfx, fun hy ↦ ?_⟩
    obtain ⟨x, hxH, rfl⟩ := Finset.mem_map.mp (he₁ hy)
    exact ⟨x, ⟨hxH, hy⟩, rfl⟩
  have hmap₂ : e₂'.map f = e₂.1 := by
    ext y
    simp only [e₂', Finset.mem_map, Finset.mem_filter]
    refine ⟨fun ⟨x, ⟨_, hfx⟩, hy⟩ ↦ hy ▸ hfx, fun hy ↦ ?_⟩
    obtain ⟨x, hxH, rfl⟩ := Finset.mem_map.mp (he₂ hy)
    exact ⟨x, ⟨hxH, hy⟩, rfl⟩
  have hcard₁ : e₁'.card = a := by rw [← Finset.card_map f, hmap₁, e₁.2]
  have hcard₂ : e₂'.card = a := by rw [← Finset.card_map f, hmap₂, e₂.2]
  have heq := hH ⟨e₁', hcard₁⟩ ⟨e₂', hcard₂⟩ (Finset.filter_subset _ H) (Finset.filter_subset _ H)
  exact (congrArg col (Subtype.ext hmap₁.symm)).trans
    (heq.trans (congrArg col (Subtype.ext hmap₂)))

/-- When the color palette `κ` is nonempty, `IsCompleteHomogeneousSet a col H` is equivalent to the
existence of a specific color `i : κ` such that `Finset.IsUniformMono a col i H` holds. -/
theorem isCompleteHomogeneousSet_iff_exists_isUniformMono {V κ : Type*} [Nonempty κ] {a : ℕ}
    {col : {e : Finset V // e.card = a} → κ} {H : Finset V} :
    IsCompleteHomogeneousSet a col H ↔ ∃ i : κ, Finset.IsUniformMono a col i H := by
  simp_rw [Finset.isUniformMono_iff]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ e₁ e₂ h₁ h₂ ↦ (hi e₁.1 e₁.2 h₁).trans (hi e₂.1 e₂.2 h₂).symm⟩
  by_cases hex : ∃ e : {e : Finset V // e.card = a}, e.1 ⊆ H
  · obtain ⟨e₀, he₀⟩ := hex
    exact ⟨col e₀, fun e he heH ↦ h ⟨e, he⟩ e₀ heH he₀⟩
  · obtain ⟨i₀⟩ := ‹Nonempty κ›
    exact ⟨i₀, fun e he heH ↦ (hex ⟨⟨e, he⟩, heH⟩).elim⟩

/-- The $a$-ary hypergraph Ramsey theorem: for all `a, c, k : ℕ`, there exists `n : ℕ` such that
every `Fin c`-coloring of the $a$-element subsets of `Fin n` admits a homogeneous subset of
cardinality `k`. -/
theorem exists_hypergraph_homogeneous_set (a c k : ℕ) :
    ∃ n : ℕ, ∀ col : {e : Finset (Fin n) // e.card = a} → Fin c,
      ∃ H : Finset (Fin n), H.card = k ∧ IsCompleteHomogeneousSet a col H := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · refine ⟨max a k, fun col ↦ ?_⟩
    obtain ⟨e, -, he⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (max a k))))
      (by simp : a ≤ #(Finset.univ : Finset (Fin (max a k))))
    exact Fin.elim0 (col ⟨e, he⟩)
  · have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
    obtain ⟨n, hn⟩ := Finset.exists_isHypergraphRamsey a (fun _ : Fin c ↦ k)
    refine ⟨n, fun col ↦ ?_⟩
    obtain ⟨i, H, hHcard, hHmono⟩ := Finset.isHypergraphRamsey_iff.mp hn col
    exact ⟨H, hHcard, isCompleteHomogeneousSet_iff_exists_isUniformMono.mpr ⟨i, hHmono⟩⟩

/-- Minimal $a$-ary hypergraph Ramsey number $R_{a, c}(k)$, defined as the least `n : ℕ` such that
every `Fin c`-coloring of the $a$-element subsets of `Fin n` admits a homogeneous subset of
cardinality `k`. -/
noncomputable def hypergraphRamseyNumber (a c k : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ col : {e : Finset (Fin n) // e.card = a} → Fin c,
    ∃ H : Finset (Fin n), H.card = k ∧ IsCompleteHomogeneousSet a col H}

/-- Definitional equality for `hypergraphRamseyNumber`. -/
lemma hypergraphRamseyNumber_def (a c k : ℕ) :
    hypergraphRamseyNumber a c k =
      sInf {n : ℕ | ∀ col : {e : Finset (Fin n) // e.card = a} → Fin c,
        ∃ H : Finset (Fin n), H.card = k ∧ IsCompleteHomogeneousSet a col H} := by rfl

/-- Attainment of `hypergraphRamseyNumber a c k`: every `Fin c`-coloring of the $a$-subsets of
`Fin (hypergraphRamseyNumber a c k)` admits a homogeneous subset of cardinality `k`. -/
theorem hypergraphRamseyNumber_spec (a c k : ℕ)
    (col : {e : Finset (Fin (hypergraphRamseyNumber a c k)) // e.card = a} → Fin c) :
    ∃ H : Finset (Fin (hypergraphRamseyNumber a c k)),
      H.card = k ∧ IsCompleteHomogeneousSet a col H := by
  have hmem := Nat.sInf_mem
    (s := {n : ℕ | ∀ col : {e : Finset (Fin n) // e.card = a} → Fin c,
      ∃ H : Finset (Fin n), H.card = k ∧ IsCompleteHomogeneousSet a col H})
    (exists_hypergraph_homogeneous_set a c k)
  exact hmem col

/-- Threshold characterization of `hypergraphRamseyNumber a c k`: `hypergraphRamseyNumber a c k ≤ n`
if and only if every `Fin c`-coloring of the $a$-subsets of `Fin n` admits a homogeneous subset of
size `k`. -/
@[simp, grind =]
theorem hypergraphRamseyNumber_le_iff {a c k n : ℕ} :
    hypergraphRamseyNumber a c k ≤ n ↔
      ∀ col : {e : Finset (Fin n) // e.card = a} → Fin c,
        ∃ H : Finset (Fin n), H.card = k ∧ IsCompleteHomogeneousSet a col H := by
  refine ⟨fun hle col ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  let f : Fin (hypergraphRamseyNumber a c k) ↪ Fin n := Fin.castLEEmb hle
  obtain ⟨H, hHcard, hHhom⟩ := hypergraphRamseyNumber_spec a c k
    (fun e ↦ col ⟨e.1.map f, (Finset.card_map f).trans e.2⟩)
  exact ⟨H.map f, (Finset.card_map f).trans hHcard, hHhom.of_map f⟩

/-- For a nonempty color palette (`0 < c`), the Ramsey threshold `hypergraphRamseyNumber a c k` is
at least `k`. -/
theorem le_hypergraphRamseyNumber {a c k : ℕ} (hc : 0 < c) :
    k ≤ hypergraphRamseyNumber a c k := by
  obtain ⟨H, hHcard, -⟩ := hypergraphRamseyNumber_spec a c k (fun _ ↦ ⟨0, hc⟩)
  simpa [← hHcard] using Finset.card_le_univ H

/-- For `0 < c`, `hypergraphRamseyNumber a c k` coincides with the symmetric multicolor Ramsey
number `Finset.hypergraphRamsey a (fun _ : Fin c ↦ k)`. -/
theorem hypergraphRamseyNumber_eq_hypergraphRamsey {a c k : ℕ} (hc : 0 < c) :
    hypergraphRamseyNumber a c k = Finset.hypergraphRamsey a (fun _ : Fin c ↦ k) := by
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  apply le_antisymm
  · rw [hypergraphRamseyNumber_le_iff]
    intro col
    obtain ⟨i, H, hHcard, hHmono⟩ := Finset.isHypergraphRamsey_iff.mp
      (Finset.isHypergraphRamsey_hypergraphRamsey a (fun _ : Fin c ↦ k)) col
    exact ⟨H, hHcard, isCompleteHomogeneousSet_iff_exists_isUniformMono.mpr ⟨i, hHmono⟩⟩
  · rw [Finset.hypergraphRamsey_le_iff, Finset.isHypergraphRamsey_iff]
    intro col
    obtain ⟨H, hHcard, hHhom⟩ := hypergraphRamseyNumber_spec a c k col
    obtain ⟨i, hHmono⟩ := isCompleteHomogeneousSet_iff_exists_isUniformMono.mp hHhom
    exact ⟨i, H, hHcard, hHmono⟩

end UniformHypergraphs

section BipartiteRamsey

private lemma exists_fiber_card_ge {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Nonempty β] (f : α → β) {m : ℕ} (hm : m * Fintype.card β ≤ Fintype.card α) :
    ∃ b : β, m ≤ #(Finset.univ.filter (fun a ↦ f a = b)) := by
  by_contra! hlt
  have hsum_lt : ∑ b : β, #(Finset.univ.filter (fun a ↦ f a = b)) < ∑ _b : β, m :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun b _ ↦ hlt b)
  have hsum_eq : ∑ b : β, #(Finset.univ.filter (fun a ↦ f a = b)) = Fintype.card α := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image f Finset.univ]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
    rw [Finset.mem_image] at hb
    push Not at hb
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun a ha ↦ hb a ha
  rw [hsum_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm] at hsum_lt
  exact Nat.not_le_of_gt hsum_lt hm

/-- Quantitative induced two-color bipartite Ramsey theorem: for all `a, b : ℕ` and every
`Fin 2`-edge-labeling of `completeBipartiteGraph (Fin (a * 2 ^ (2 * b))) (Fin (2 * b))`, some color
`c : Fin 2` admits an induced monochromatic copy of `completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem hasInducedMonoCopy_completeBipartiteGraph_explicit (a b : ℕ)
    (col : (completeBipartiteGraph (Fin (a * 2 ^ (2 * b))) (Fin (2 * b))).EdgeLabeling (Fin 2)) :
    ∃ c : Fin 2, HasInducedMonoCopy
      (completeBipartiteGraph (Fin (a * 2 ^ (2 * b))) (Fin (2 * b)))
      (completeBipartiteGraph (Fin a) (Fin b)) col c := by
  let col' : Fin (a * 2 ^ (2 * b)) → (Fin (2 * b) → Fin 2) :=
    fun x y ↦ col.get (.inl x) (.inr y) (by simp)
  have hcard_prof : Fintype.card (Fin (2 * b) → Fin 2) = 2 ^ (2 * b) := by simp
  obtain ⟨v, hv⟩ := exists_fiber_card_ge col' (m := a) (by simp [hcard_prof])
  obtain ⟨c, hc⟩ := exists_fiber_card_ge v (m := b) (by simp [Nat.mul_comm])
  obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq hv
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hc
  let fL : Fin a ↪ Fin (a * 2 ^ (2 * b)) := (L.orderEmbOfFin hLcard).toEmbedding
  let fR : Fin b ↪ Fin (2 * b) := (R.orderEmbOfFin hRcard).toEmbedding
  let f : completeBipartiteGraph (Fin a) (Fin b) ↪g
      completeBipartiteGraph (Fin (a * 2 ^ (2 * b))) (Fin (2 * b)) :=
    { toEmbedding := fL.sumMap fR
      map_rel_iff' := fun {u w} ↦ by cases u <;> cases w <;> simp }
  refine ⟨c, HasInducedMonoCopy.of_forall_adj f ?_⟩
  rintro (i | j) (i' | j') hadj
  · simp at hadj
  · have hi : col' (fL i) = v :=
      (Finset.mem_filter.mp (hLsub (L.orderEmbOfFin_mem hLcard i))).2
    have hj : v (fR j') = c :=
      (Finset.mem_filter.mp (hRsub (R.orderEmbOfFin_mem hRcard j'))).2
    have hget : col.get (f (.inl i)) (f (.inr j')) (f.map_adj_iff.mpr hadj) =
        col' (fL i) (fR j') := rfl
    rw [hget, hi, hj]
  · rw [SimpleGraph.EdgeLabeling.get_comm]
    have hi : col' (fL i') = v :=
      (Finset.mem_filter.mp (hLsub (L.orderEmbOfFin_mem hLcard i'))).2
    have hj : v (fR j) = c :=
      (Finset.mem_filter.mp (hRsub (R.orderEmbOfFin_mem hRcard j))).2
    have hget : col.get (f (.inl i')) (f (.inr j)) (f.map_adj_iff.mpr hadj).symm =
        col' (fL i') (fR j) := rfl
    rw [hget, hi, hj]
  · simp at hadj

/-- Quantitative subgraph two-color bipartite Ramsey theorem: every `Fin 2`-edge-labeling of
`completeBipartiteGraph (Fin (a * 2 ^ (2 * b))) (Fin (2 * b))` contains a monochromatic copy of
`completeBipartiteGraph (Fin a) (Fin b)` in one of the two color classes. -/
theorem bipartite_ramsey_explicit (a b : ℕ)
    (col : (completeBipartiteGraph (Fin (a * 2 ^ (2 * b))) (Fin (2 * b))).EdgeLabeling (Fin 2)) :
    ∃ c : Fin 2, completeBipartiteGraph (Fin a) (Fin b) ⊑ col.labelGraph c := by
  obtain ⟨c, hc⟩ := hasInducedMonoCopy_completeBipartiteGraph_explicit a b col
  exact ⟨c, hc.isContained_labelGraph⟩

/-- Existential two-color bipartite Ramsey theorem: for all `a, b : ℕ`, there exist `n, k : ℕ` such
that every `Fin 2`-edge-labeling of `completeBipartiteGraph (Fin n) (Fin k)` contains a
monochromatic copy of `completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem exists_bipartite_ramsey (a b : ℕ) :
    ∃ n k : ℕ, ∀ col : (completeBipartiteGraph (Fin n) (Fin k)).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, completeBipartiteGraph (Fin a) (Fin b) ⊑ col.labelGraph c :=
  ⟨a * 2 ^ (2 * b), 2 * b, bipartite_ramsey_explicit a b⟩

/-- Existential induced two-color bipartite Ramsey theorem for complete bipartite graphs: for all
`a, b : ℕ`, there exist `n, k : ℕ` forcing an induced monochromatic copy of
`completeBipartiteGraph (Fin a) (Fin b)` inside `completeBipartiteGraph (Fin n) (Fin k)`. -/
theorem exists_induced_bipartite_ramsey_completeBipartiteGraph (a b : ℕ) :
    ∃ n k : ℕ, ∀ col : (completeBipartiteGraph (Fin n) (Fin k)).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy
        (completeBipartiteGraph (Fin n) (Fin k))
        (completeBipartiteGraph (Fin a) (Fin b)) col c :=
  ⟨a * 2 ^ (2 * b), 2 * b, hasInducedMonoCopy_completeBipartiteGraph_explicit a b⟩

end BipartiteRamsey

end Papers.arxiv_2401_04922
