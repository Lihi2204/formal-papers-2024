module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Forbidden paths and
   cycles in the undirected underlying graph of a 2-quasi best match graph", arXiv:2408.09997v1,
   https://arxiv.org/abs/2408.09997v1, DOI: https://doi.org/10.13140/RG.2.2.17623.69282. Original
   paper copyright (c) 2022 Annachiara Korchmaros (arXiv posting 2024), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09997.ForbiddenInduced
public import PaperLib.Combinatorics.Digraph.MultipartiteTournament
public import PaperLib.Combinatorics.Digraph.Copy

import Mathlib.Tactic.FinCases

/-!
# Dominating Bicliques, $K \oplus S$ Partitions, and Odd–Even Subgraphs of 2-qBMGs

Formalization of Section 4 ("Dominating sets in 2-qBMGs", lines 297–344) and the
orientation / odd–even digraph background from Section 2 of Annachiara Korchmaros,
*Forbidden paths and cycles in the undirected underlying graph of a 2-quasi best match graph*
(`arXiv:2408.09997v1`), under standard Lean axioms.

## Main declarations

- **Type `(A)` digraphs and 10-vertex example**: `IsTypeA`,
  `IsTypeA.exists_dominating_isBicliqueSet`, `tenVertexExample`, `isTwoQBMG_tenVertexExample`,
  `isTypeA_tenVertexExample`.
- **Vertex partition into connected type `(A)` `2-qBMG`s (`thm:connected-typeA`)**:
  `IsTwoQBMG.exists_typeA_partition`, `IsTwoQBMG.exists_typeA_partition_nontrivial`.
- **Orientations, conditions `(*)`, `(**)`, and acyclicity**: `IsOrientationOfDigraph`,
  `exists_isOrientationOfDigraph`, `ConditionStar`, `AreEquivalentVertices`, `ConditionStarStar`,
  `IsTwoQBMG.isAcyclic_of_conditionStar`, `IsTwoQBMG.isAcyclic_of_conditionStarStar`.
- **Odd–even digraphs and Korchmaros (2021) Proposition 3.9**: `oddEvenDigraph`,
  `oddEvenDigraph_adj_iff_exists`, `isOriented_oddEvenDigraph`, `isAcyclic_oddEvenDigraph`,
  `isBipartiteWith_oddEvenDigraph`, `IsBitransitive.isAcyclic_of_isBipartiteTournament`,
  `IsBitransitive.exists_oddEvenDigraph_iso_of_isBipartiteTournament`.
- **Induced biclique orientations (`prop:delta_bmg`) and dominating odd–even subgraphs**:
  `IsTwoQBMG.isTwoQBMG_induce_of_isOrientationOfDigraph`,
  `IsTwoQBMG.exists_oddEven_subgraph_dominating_biclique`,
  `IsTwoQBMG.exists_oddEven_subgraph_dominating_connBiclique`.

## Source correspondence

- `manuscript.tex` (`arXiv:2408.09997v1`):
  - Section 1 (line 118) & Section 4 (lines 300–308): `IsTypeA`, `tenVertexExample`.
  - Section 4 (, lines 310–324): `IsTwoQBMG.exists_typeA_partition`.
  - Section 2 (, lines 134–141): `IsOrientationOfDigraph`, `ConditionStar`,
    `ConditionStarStar`, `oddEvenDigraph`, and Korchmaros (2021) Proposition 3.9.
  - Section 4 (, lines 326–337):
    `IsTwoQBMG.isTwoQBMG_induce_of_isOrientationOfDigraph`.
  - Section 4 (unlabelled final theorem, lines 338–344):
    `IsTwoQBMG.exists_oddEven_subgraph_dominating_biclique`,
    `IsTwoQBMG.exists_oddEven_subgraph_dominating_connBiclique`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

namespace Papers.arxiv_2408_09997

open Finset Function SimpleGraph

/-! ### 1. Type (A) Digraphs and the 10-Vertex Example -/

section TypeAAndExample

variable {V : Type*}

/-- A digraph `D` is of **type (A)** if its inclusive underlying simple graph is connected and of
type $K \oplus S$ (Fouquet–Giakoumakis–Vanherpe). -/
def IsTypeA (D : Digraph V) : Prop :=
  D.toSimpleGraphInclusive.Connected ∧ D.toSimpleGraphInclusive.IsTypeKS

/-- Definitional expansion of `IsTypeA`. -/
theorem isTypeA_def (D : Digraph V) :
    IsTypeA D = (D.toSimpleGraphInclusive.Connected ∧ D.toSimpleGraphInclusive.IsTypeKS) := by
  rfl

/-- Logical characterization of `IsTypeA`. -/
@[simp, grind =]
theorem isTypeA_iff {D : Digraph V} :
    IsTypeA D ↔
      D.toSimpleGraphInclusive.Connected ∧ D.toSimpleGraphInclusive.IsTypeKS := by rfl

/-- The inclusive underlying simple graph of a type `(A)` digraph is connected. -/
theorem IsTypeA.connected {D : Digraph V} (h : IsTypeA D) :
    D.toSimpleGraphInclusive.Connected := by exact h.1

/-- The inclusive underlying simple graph of a type `(A)` digraph is of type $K \oplus S$. -/
theorem IsTypeA.isTypeKS {D : Digraph V} (h : IsTypeA D) :
    D.toSimpleGraphInclusive.IsTypeKS := by exact h.2

/-- Every type `(A)` digraph on a nontrivial vertex type partitions into a dominating proper
biclique set `K` and an independent set `S`. -/
theorem IsTypeA.exists_dominating_isBicliqueSet [Nontrivial V] {D : Digraph V} (h : IsTypeA D) :
    ∃ K S : Set V, Disjoint K S ∧ K ∪ S = Set.univ ∧
      D.toSimpleGraphInclusive.IsBicliqueSet K ∧ D.toSimpleGraphInclusive.IsDominatingSet K ∧
      D.toSimpleGraphInclusive.IsIndepSet S := by
  exact h.connected.exists_dominating_isBicliqueSet_of_isTypeKS h.isTypeKS

/-- Every type `(A)` digraph partitions into a dominating connected biclique set `K` and an
independent set `S`. -/
theorem IsTypeA.exists_dominating_isConnBicliqueSet {D : Digraph V} (h : IsTypeA D) :
    ∃ K S : Set V, Disjoint K S ∧ K ∪ S = Set.univ ∧
      D.toSimpleGraphInclusive.IsConnBicliqueSet K ∧ D.toSimpleGraphInclusive.IsDominatingSet K ∧
      D.toSimpleGraphInclusive.IsIndepSet S := by
  exact h.connected.exists_dominating_isConnBicliqueSet_of_isTypeKS h.isTypeKS

/-- Explicit 10-vertex `2-qBMG` of type `(A)` on `Fin 10` (`v₁..v₁₀` indexed as `0..9`), with
19 directed arcs and dominating biclique `{0,1,2,3} ∪ {4,5,6,7}` plus stable set `{8,9}`. -/
def tenVertexExample : Digraph (Fin 10) where
  Adj u v :=
    (u = 0 ∧ (v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 9)) ∨
    (u = 1 ∧ (v = 6 ∨ v = 7 ∨ v = 9)) ∨
    (u = 2 ∧ (v = 6 ∨ v = 7)) ∨
    (u = 3 ∧ v = 7) ∨
    (u = 4 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 8)) ∨
    (u = 5 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (u = 6 ∧ v = 3)

/-- Definitional expansion of `tenVertexExample`. -/
theorem tenVertexExample_def :
    tenVertexExample = ⟨fun u v ↦
      (u = 0 ∧ (v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 9)) ∨
      (u = 1 ∧ (v = 6 ∨ v = 7 ∨ v = 9)) ∨
      (u = 2 ∧ (v = 6 ∨ v = 7)) ∨
      (u = 3 ∧ v = 7) ∨
      (u = 4 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 8)) ∨
      (u = 5 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
      (u = 6 ∧ v = 3)⟩ := by
  rfl

/-- Adjacency characterization for `tenVertexExample`. -/
@[simp, grind =]
theorem tenVertexExample_adj (u v : Fin 10) :
    tenVertexExample.Adj u v ↔
      (u = 0 ∧ (v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 9)) ∨
      (u = 1 ∧ (v = 6 ∨ v = 7 ∨ v = 9)) ∨
      (u = 2 ∧ (v = 6 ∨ v = 7)) ∨
      (u = 3 ∧ v = 7) ∨
      (u = 4 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 8)) ∨
      (u = 5 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
      (u = 6 ∧ v = 3) := by
  rfl

private def tenVertexColor (i : Fin 10) : Bool :=
  decide (i.1 ≤ 3 ∨ i.1 = 8)

private theorem tenVertexExample_color {u v : Fin 10} (h : tenVertexExample.Adj u v) :
    tenVertexColor u ≠ tenVertexColor v := by
  simp only [tenVertexExample_adj] at h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem tenVertexExample_n1 {u t w v : Fin 10}
    (hut : tenVertexExample.Adj u t) (htw : tenVertexExample.Adj t w)
    (hvw : tenVertexExample.Adj v w) :
    tenVertexExample.Adj u v ∨ tenVertexExample.Adj v u := by
  simp only [tenVertexExample_adj] at hut htw hvw ⊢
  rcases hut with ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩ |
    ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩ <;>
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
  rcases htw with ⟨h, hw⟩ | ⟨h, hw⟩ | ⟨h, hw⟩ | ⟨h, hw⟩ | ⟨h, hw⟩ | ⟨h, hw⟩ | ⟨h, hw⟩ <;>
  first
  | exact absurd h (by decide)
  | (rcases hw with rfl | rfl | rfl | rfl | rfl <;>
      rcases hvw with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ |
        ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;>
      first | exact absurd hv (by decide) | decide)

private theorem tenVertexExample_n2 {u v w t : Fin 10}
    (huv : tenVertexExample.Adj u v) (hvw : tenVertexExample.Adj v w)
    (hwt : tenVertexExample.Adj w t) : tenVertexExample.Adj u t := by
  simp only [tenVertexExample_adj] at huv hvw hwt ⊢
  rcases huv with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ |
    ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;>
  rcases hv with rfl | rfl | rfl | rfl | rfl <;>
  rcases hvw with ⟨h, hw⟩ | ⟨h, hw⟩ | ⟨h, hw⟩ | ⟨h, hw⟩ | ⟨h, hw⟩ | ⟨h, hw⟩ | ⟨h, hw⟩ <;>
  first
  | exact absurd h (by decide)
  | (rcases hw with rfl | rfl | rfl | rfl | rfl <;>
      rcases hwt with ⟨h', ht⟩ | ⟨h', ht⟩ | ⟨h', ht⟩ | ⟨h', ht⟩ |
        ⟨h', ht⟩ | ⟨h', ht⟩ | ⟨h', ht⟩ <;>
      first
      | exact absurd h' (by decide)
      | (rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide))

private theorem tenVertexExample_n3 {u v w : Fin 10}
    (huw : tenVertexExample.Adj u w) (hvw : tenVertexExample.Adj v w) :
    (∀ y : Fin 10, tenVertexExample.Adj u y → tenVertexExample.Adj v y) ∨
      (∀ y : Fin 10, tenVertexExample.Adj v y → tenVertexExample.Adj u y) := by
  simp only [tenVertexExample_adj] at huw hvw
  rcases huw with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩ |
    ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩ <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl <;>
  rcases hvw with ⟨rfl, hw'⟩ | ⟨rfl, hw'⟩ | ⟨rfl, hw'⟩ | ⟨rfl, hw'⟩ |
    ⟨rfl, hw'⟩ | ⟨rfl, hw'⟩ | ⟨rfl, hw'⟩ <;>
  first
  | exact absurd hw' (by decide)
  | (left; intro y hy; simp only [tenVertexExample_adj] at hy ⊢;
      rcases hy with ⟨h, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩ <;>
      first
      | exact absurd h (by decide)
      | (rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide))
  | (right; intro y hy; simp only [tenVertexExample_adj] at hy ⊢;
      rcases hy with ⟨h, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩ <;>
      first
      | exact absurd h (by decide)
      | (rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide))

/-- `tenVertexExample` is a `2-qBMG`. -/
theorem isTwoQBMG_tenVertexExample : IsTwoQBMG tenVertexExample :=
  isTwoQBMG_of_bool_coloring tenVertexColor (fun _ _ h ↦ tenVertexExample_color h)
    (fun _ _ _ _ ↦ tenVertexExample_n1) (fun _ _ _ _ ↦ tenVertexExample_n2)
    (fun _ _ _ ↦ tenVertexExample_n3)

private theorem tenVertexExample_graph_adj {u v : Fin 10} :
    tenVertexExample.toSimpleGraphInclusive.Adj u v ↔
      tenVertexExample.Adj u v ∨ tenVertexExample.Adj v u :=
  toSimpleGraphInclusive_adj_iff isTwoQBMG_tenVertexExample.isLoopless

/-- `tenVertexExample` is of type `(A)`, witnessed by the dominating biclique
`{0,1,2,3} ∪ {4,5,6,7}` and stable set `{8,9}`. -/
theorem isTypeA_tenVertexExample : IsTypeA tenVertexExample := by
  let G := tenVertexExample.toSimpleGraphInclusive
  have hreach0 : ∀ v : Fin 10, G.Reachable v 0 := by
    intro v
    have hr : ∀ {u w : Fin 10}, tenVertexExample.Adj w u → G.Reachable u w := fun h ↦
      (tenVertexExample_graph_adj.mpr (.inr h)).reachable
    have h40 := hr (u := 4) (w := 0) (by simp)
    have h60 := hr (u := 6) (w := 0) (by simp)
    fin_cases v <;> first
    | exact Reachable.rfl | exact h40 | exact h60
    | exact hr (by simp only [tenVertexExample_adj]; decide)
    | exact (tenVertexExample_graph_adj.mpr
        (.inl (by simp only [tenVertexExample_adj]; decide))).reachable.trans h60
    | exact (hr (by simp only [tenVertexExample_adj]; decide)).trans h60
    | exact (hr (by simp only [tenVertexExample_adj]; decide)).trans h40
  have hconn : G.Connected := ⟨fun u v ↦ (hreach0 u).trans (hreach0 v).symm⟩
  let T : Set (Fin 10) := {0, 1, 2, 3}
  let Z : Set (Fin 10) := {4, 5, 6, 7}
  let K : Set (Fin 10) := T ∪ Z
  let S : Set (Fin 10) := {8, 9}
  have hT_indep : G.IsIndepSet T := fun _ hu _ hv _ hadj ↦ by
    rcases tenVertexExample_graph_adj.mp hadj with h | h <;> exact tenVertexExample_color h (by
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> rfl)
  have hZ_indep : G.IsIndepSet Z := fun _ hu _ hv _ hadj ↦ by
    rcases tenVertexExample_graph_adj.mp hadj with h | h <;> exact tenVertexExample_color h (by
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> rfl)
  have hTZ : G.IsBiclique T Z := by
    refine ⟨⟨0, by simp [T]⟩, ⟨4, by simp [Z]⟩, ?_, hT_indep, hZ_indep, fun t ht z hz ↦ ?_⟩
    · rw [Set.disjoint_left]; rintro x (rfl | rfl | rfl | rfl) h <;> simp [Z] at h
    · rw [tenVertexExample_graph_adj]
      rcases ht with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;> simp
  have hS_indep : G.IsIndepSet S := by
    intro u hu v hv _ hadj
    rcases tenVertexExample_graph_adj.mp hadj with h | h <;>
      (rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at h)
  refine ⟨hconn, Or.inr ⟨K, S, ?_, ?_, hTZ.isBicliqueSet, hS_indep⟩⟩
  · rw [Set.disjoint_left]; rintro x (hx | hx) (rfl | rfl) <;> simp [T, Z] at hx
  · ext x; fin_cases x <;> simp [K, T, Z, S]

end TypeAAndExample

/-! ### 2. Connected Type `(A)` Vertex Partition (`thm:connected-typeA`) -/

section ConnectedTypeAPartition

variable {V : Type*}

/-- Every finite connected `2-qBMG` admits a finite vertex partition into nonempty parts inducing
connected `2-qBMG`s of type `(A)`. -/
theorem IsTwoQBMG.exists_typeA_partition [Finite V] {D : Digraph V} (hD : IsTwoQBMG D)
    (hconn : D.toSimpleGraphInclusive.Connected) :
    ∃ parts : Set (Set V), parts.Finite ∧ parts.PairwiseDisjoint id ∧ ⋃₀ parts = Set.univ ∧
      (∀ P ∈ parts, P.Nonempty) ∧
      ∀ P ∈ parts, IsTwoQBMG (D.induce P) ∧ IsTypeA (D.induce P) := by
  obtain ⟨parts, hfin, hdisj, huniv, hne, hprop⟩ :=
    hD.isBipartite.exists_ks_partition hconn hD.not_hasInducedPath_six hD.not_hasInducedCycle_six
  refine ⟨parts, hfin, hdisj, huniv, hne, fun P hP ↦ ⟨hD.induce P, ?_⟩⟩
  rw [isTypeA_iff, toSimpleGraphInclusive_induce]
  exact hprop P hP

/-- Nontrivial refinement of `IsTwoQBMG.exists_typeA_partition`: when `Nontrivial V`, every part
`P` has cardinality at least `2` and `D.induce P` decomposes into a dominating proper biclique set
and an independent set. -/
theorem IsTwoQBMG.exists_typeA_partition_nontrivial [Finite V] [Nontrivial V] {D : Digraph V}
    (hD : IsTwoQBMG D) (hconn : D.toSimpleGraphInclusive.Connected) :
    ∃ parts : Set (Set V), parts.Finite ∧ parts.PairwiseDisjoint id ∧ ⋃₀ parts = Set.univ ∧
      ∀ P ∈ parts, 2 ≤ P.ncard ∧ IsTwoQBMG (D.induce P) ∧ IsTypeA (D.induce P) ∧
        ∃ K S : Set P, Disjoint K S ∧ K ∪ S = Set.univ ∧
          (D.induce P).toSimpleGraphInclusive.IsBicliqueSet K ∧
          (D.induce P).toSimpleGraphInclusive.IsDominatingSet K ∧
          (D.induce P).toSimpleGraphInclusive.IsIndepSet S := by
  obtain ⟨parts, hfin, hdisj, huniv, hprop⟩ :=
    hD.isBipartite.exists_ks_partition_nontrivial hconn
      hD.not_hasInducedPath_six hD.not_hasInducedCycle_six
  refine ⟨parts, hfin, hdisj, huniv, fun P hP ↦ ?_⟩
  obtain ⟨hcard, hPconn, hPKS⟩ := hprop P hP
  have hPA : IsTypeA (D.induce P) := by
    rw [isTypeA_iff, toSimpleGraphInclusive_induce]; exact ⟨hPconn, hPKS⟩
  have : Nontrivial P := Set.nontrivial_coe_sort.mpr (Set.one_lt_ncard_iff_nontrivial.mp hcard)
  exact ⟨hcard, hD.induce P, hPA, hPA.exists_dominating_isBicliqueSet⟩

end ConnectedTypeAPartition

/-! ### 3. Orientations, Conditions `(*)`, `(**)`, and Acyclicity -/

section OrientationsAndConditions

variable {V : Type*}

/-- A digraph `Γ` is an **orientation** of a digraph `D` if `Γ ≤ D` and `Γ` is an orientation of
the inclusive underlying simple graph `D.toSimpleGraphInclusive` (retaining one arc per symmetric
pair and every asymmetric arc of `D`). -/
def IsOrientationOfDigraph (Γ D : Digraph V) : Prop :=
  Γ ≤ D ∧ Γ.IsOrientationOf D.toSimpleGraphInclusive

/-- Definitional expansion of `IsOrientationOfDigraph`. -/
theorem isOrientationOfDigraph_def (Γ D : Digraph V) :
    IsOrientationOfDigraph Γ D =
      (Γ ≤ D ∧ Γ.IsOrientationOf D.toSimpleGraphInclusive) := by rfl

/-- Logical characterization of `IsOrientationOfDigraph`. -/
@[simp, grind =]
theorem isOrientationOfDigraph_iff {Γ D : Digraph V} :
    IsOrientationOfDigraph Γ D ↔
      Γ ≤ D ∧ Γ.IsOrientationOf D.toSimpleGraphInclusive := by rfl

/-- If `Γ` is an orientation of `D`, then `Γ ≤ D`. -/
theorem IsOrientationOfDigraph.le {Γ D : Digraph V} (h : IsOrientationOfDigraph Γ D) :
    Γ ≤ D := by exact h.1

/-- If `Γ` is an orientation of `D`, then `Γ` is an orientation of `D.toSimpleGraphInclusive`. -/
theorem IsOrientationOfDigraph.isOrientationOf {Γ D : Digraph V}
    (h : IsOrientationOfDigraph Γ D) :
    Γ.IsOrientationOf D.toSimpleGraphInclusive := by exact h.2

/-- Every orientation of a digraph is asymmetric (`IsOriented`). -/
theorem IsOrientationOfDigraph.isOriented {Γ D : Digraph V}
    (h : IsOrientationOfDigraph Γ D) : Γ.IsOriented := by exact h.isOrientationOf.isOriented

/-- Every orientation of a digraph is loopless. -/
theorem IsOrientationOfDigraph.isLoopless {Γ D : Digraph V}
    (h : IsOrientationOfDigraph Γ D) : Γ.IsLoopless := by exact h.isOrientationOf.isLoopless

/-- The inclusive underlying simple graph of an orientation `Γ` of `D` equals
`D.toSimpleGraphInclusive`. -/
theorem IsOrientationOfDigraph.toSimpleGraphInclusive_eq {Γ D : Digraph V}
    (h : IsOrientationOfDigraph Γ D) :
    Γ.toSimpleGraphInclusive = D.toSimpleGraphInclusive := by
  exact h.isOrientationOf.toSimpleGraphInclusive_eq

/-- Restricting an orientation `Γ` of `D` to a subset `S` yields an orientation of
`D.induce S`. -/
theorem IsOrientationOfDigraph.induce {Γ D : Digraph V} (h : IsOrientationOfDigraph Γ D)
    (S : Set V) : IsOrientationOfDigraph (Γ.induce S) (D.induce S) := by
  refine ⟨fun _ _ huv ↦ Digraph.induce_adj.mpr (h.le (Digraph.induce_adj.mp huv)), ?_⟩
  rw [toSimpleGraphInclusive_induce]
  exact h.isOrientationOf.induce S

/-- Every loopless digraph `D` admits an orientation `Γ` (retaining every non-symmetric arc and
directing symmetric pairs via `WellOrderingRel`). -/
theorem exists_isOrientationOfDigraph {D : Digraph V} (hloop : D.IsLoopless) :
    ∃ Γ : Digraph V, IsOrientationOfDigraph Γ D := by
  let Γ : Digraph V := ⟨fun u v ↦ D.Adj u v ∧ (¬ D.Adj v u ∨ WellOrderingRel u v)⟩
  refine ⟨Γ, fun _ _ h ↦ h.1, fun u v ⟨_, hu⟩ ⟨_, hv⟩ ↦ ?_, ?_⟩
  · rcases hu with hnu | hwu
    · exact hnu ‹_›
    · rcases hv with hnv | hwv
      · exact hnv ‹_›
      · exact asymm hwu hwv
  · ext u v
    rw [toSimpleGraphInclusive_adj_iff (D := Γ) (fun x hxx ↦ hloop x hxx.1),
      toSimpleGraphInclusive_adj_iff hloop]
    refine ⟨fun hor ↦ hor.imp And.left And.left, fun hor ↦ ?_⟩
    have step : ∀ {x y : V}, D.Adj x y → Γ.Adj x y ∨ Γ.Adj y x := fun {x y} hxy ↦ by
      by_cases hyx : D.Adj y x
      · rcases trichotomous_of WellOrderingRel x y with hlt | rfl | hgt
        · exact .inl ⟨hxy, .inr hlt⟩
        · exact (hloop x hxy).elim
        · exact .inr ⟨hyx, .inr hgt⟩
      · exact .inl ⟨hxy, .inl hyx⟩
    exact hor.elim step fun hvu ↦ (step hvu).symm

/-- Condition `(*)`: no two distinct symmetric edges of `D` share an endpoint. -/
def ConditionStar (D : Digraph V) : Prop :=
  ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v u → D.Adj u w → D.Adj w u → v = w

/-- Definitional expansion of `ConditionStar`. -/
theorem conditionStar_def (D : Digraph V) :
    ConditionStar D =
      (∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v u → D.Adj u w → D.Adj w u → v = w) := by rfl

/-- Logical characterization of `ConditionStar`. -/
@[simp, grind =]
theorem conditionStar_iff {D : Digraph V} :
    ConditionStar D ↔ ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v u → D.Adj u w → D.Adj w u → v = w := by
  rfl

/-- Condition `(*)` is hereditary under induced subdigraphs. -/
theorem ConditionStar.induce {D : Digraph V} (h : ConditionStar D) (S : Set V) :
    ConditionStar (D.induce S) := by
  intro u v w huv hvu huw hwu
  exact Subtype.ext (h (Digraph.induce_adj.mp huv) (Digraph.induce_adj.mp hvu)
    (Digraph.induce_adj.mp huw) (Digraph.induce_adj.mp hwu))

/-- Two vertices `u, v` of `D` are **equivalent** if they have identical out-neighborhoods and
identical in-neighborhoods. -/
def AreEquivalentVertices (D : Digraph V) (u v : V) : Prop :=
  D.outNeighborSet u = D.outNeighborSet v ∧ D.inNeighborSet u = D.inNeighborSet v

/-- Definitional expansion of `AreEquivalentVertices`. -/
theorem areEquivalentVertices_def (D : Digraph V) (u v : V) :
    AreEquivalentVertices D u v =
      (D.outNeighborSet u = D.outNeighborSet v ∧ D.inNeighborSet u = D.inNeighborSet v) := by rfl

/-- Logical characterization of `AreEquivalentVertices`. -/
@[simp, grind =]
theorem areEquivalentVertices_iff {D : Digraph V} {u v : V} :
    AreEquivalentVertices D u v ↔
      D.outNeighborSet u = D.outNeighborSet v ∧ D.inNeighborSet u = D.inNeighborSet v := by rfl

/-- Condition `(**)`: no two distinct vertices of `D` are equivalent. -/
def ConditionStarStar (D : Digraph V) : Prop :=
  ∀ ⦃u v : V⦄, AreEquivalentVertices D u v → u = v

/-- Definitional expansion of `ConditionStarStar`. -/
theorem conditionStarStar_def (D : Digraph V) :
    ConditionStarStar D = (∀ ⦃u v : V⦄, AreEquivalentVertices D u v → u = v) := by rfl

/-- Logical characterization of `ConditionStarStar`. -/
@[simp, grind =]
theorem conditionStarStar_iff {D : Digraph V} :
    ConditionStarStar D ↔ ∀ ⦃u v : V⦄, AreEquivalentVertices D u v → u = v := by rfl

private theorem exists_min_indexedCycle_of_not_isAcyclic {E : Digraph V} (hnot : ¬ E.IsAcyclic) :
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℕ∞) = E.egirth ∧ Nonempty (E.IndexedCycle t) := by
  have heg_ne : E.egirth ≠ ⊤ := Digraph.egirth_ne_top_iff_not_isAcyclic.mpr hnot
  obtain ⟨v, w, hw, hlen⟩ := Digraph.exists_isCycle_length_eq_egirth_of_ne_top heg_ne
  have ht1 : 1 ≤ w.length := ((TauCeti.ArrowWalk.isCycle_def w).mp hw).1
  exact ⟨w.length, ht1, hlen,
    (Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle ht1).mp ⟨v, w, hw, rfl⟩⟩

private theorem four_le_of_indexedCycle_of_isOriented_of_bool_coloring {E : Digraph V}
    (hE : E.IsOriented) (col : V → Bool) (hcol : ∀ ⦃u v : V⦄, E.Adj u v → col u ≠ col v)
    {t : ℕ} (ht1 : 1 ≤ t) (C : E.IndexedCycle t) : 4 ≤ t := by
  have ht2 : 2 ≤ t := hE.isLoopless.two_le_of_indexedCycle ht1 C
  have hne2 : t ≠ 2 := by
    rintro rfl
    exact hE (C.adj_step 0) (C.adj_step 1)
  have hne3 : t ≠ 3 := by
    rintro rfl
    have hc01 := hcol (C.adj_step 0)
    have hc12 := hcol (C.adj_step 1)
    have hc20 := hcol (C.adj_step 2)
    cases h0 : col (C.vertex 0) <;> cases h1 : col (C.vertex 1) <;>
      cases h2 : col (C.vertex 2) <;> simp_all
  omega

private theorem indexedCycle_sub_two_of_adj {E : Digraph V} {t : ℕ} (ht5 : 5 ≤ t)
    (C : E.IndexedCycle t)
    (had : E.Adj (C.vertex ⟨0, by omega⟩) (C.vertex ⟨3, by omega⟩)) :
    Nonempty (E.IndexedCycle (t - 2)) := by
  let f : Fin (t - 2) → V := fun k ↦
    C.vertex ⟨if k.1 = 0 then 0 else k.1 + 2, by have := k.isLt; split_ifs <;> omega⟩
  have hf0' : ∀ x : Fin (t - 2), x.1 = 0 → f x = C.vertex ⟨0, by omega⟩ := fun x hx ↦
    congrArg C.vertex (Fin.ext (by dsimp [f]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h))
  have hfpos' : ∀ x : Fin (t - 2), x.1 ≠ 0 →
      f x = C.vertex ⟨x.1 + 2, by have := x.isLt; omega⟩ := fun x hx ↦
    congrArg C.vertex (Fin.ext (by dsimp [f]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx))
  have hfinj : Injective f := by
    intro j k hjk
    have hj' := congrArg Fin.val (C.injective hjk)
    have hjl := j.isLt; have hkl := k.isLt
    dsimp only at hj'
    split_ifs at hj' <;> ext <;> omega
  refine ⟨⟨f, hfinj, fun k ↦ ?_⟩⟩
  have hkl := k.isLt
  have hsucc_lt : (k.1 + 1) % (t - 2) < t - 2 := Nat.mod_lt _ (by omega)
  let s : Fin (t - 2) := ⟨(k.1 + 1) % (t - 2), hsucc_lt⟩
  change E.Adj (f k) (f s)
  by_cases hk0 : k.1 = 0
  · have hs1 : s.1 = 1 := by dsimp [s]; rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
    rw [hf0' k hk0, hfpos' s (by rw [hs1]; decide)]
    rwa [show (⟨s.1 + 2, by have := s.isLt; omega⟩ : Fin t) = ⟨3, by omega⟩ from
      Fin.ext (by simp [hs1])]
  · by_cases hklast : k.1 + 1 < t - 2
    · have hs_val : s.1 = k.1 + 1 := Nat.mod_eq_of_lt hklast
      rw [hfpos' k hk0, hfpos' s (by rw [hs_val]; omega)]
      have hstep := C.adj_step ⟨k.1 + 2, by omega⟩
      rwa [show (⟨(k.1 + 2 + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) =
          ⟨s.1 + 2, by have := s.isLt; omega⟩ from
        Fin.ext (by dsimp only; rw [hs_val]; exact Nat.mod_eq_of_lt (by omega))] at hstep
    · have hkv : k.1 = t - 3 := by omega
      have hs0 : s.1 = 0 := by
        dsimp [s]; rw [hkv, show t - 3 + 1 = t - 2 by omega, Nat.mod_self]
      rw [hfpos' k hk0, hf0' s hs0]
      have hstep := C.adj_step ⟨t - 1, by omega⟩
      have hmod0 : (t - 1 + 1) % t = 0 := by rw [show t - 1 + 1 = t by omega, Nat.mod_self]
      rwa [show (⟨(t - 1 + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = ⟨0, by omega⟩ from
        Fin.ext hmod0, show (⟨t - 1, by omega⟩ : Fin t) = ⟨k.1 + 2, by omega⟩ from
        Fin.ext (by dsimp only; rw [hkv]; omega)] at hstep

private theorem twoQBMG_symm_four_cycle_of_not_isAcyclic {D Γ : Digraph V} (hD : IsTwoQBMG D)
    (hΓ : IsOrientationOfDigraph Γ D) (hnot : ¬ Γ.IsAcyclic) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      D.Adj a b ∧ D.Adj b a ∧ D.Adj b c ∧ D.Adj c b ∧
      D.Adj c d ∧ D.Adj d c ∧ D.Adj d a ∧ D.Adj a d := by
  obtain ⟨t, ht1, hlen_t, ⟨C⟩⟩ := exists_min_indexedCycle_of_not_isAcyclic hnot
  obtain ⟨col, hcol⟩ := hD.exists_bool_coloring
  have ht4 : 4 ≤ t := four_le_of_indexedCycle_of_isOriented_of_bool_coloring
    hΓ.isOriented col (fun _ _ h ↦ hcol (hΓ.le h)) ht1 C
  have hstep : ∀ {j k : ℕ} (hj : j < t) (hk : k < t), (j + 1) % t = k →
      Γ.Adj (C.vertex ⟨j, hj⟩) (C.vertex ⟨k, hk⟩) := by
    intro j k hj hk hjk
    have hs := C.adj_step ⟨j, hj⟩
    rwa [show (⟨(j + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ : Fin t) = ⟨k, hk⟩ from
      Fin.ext hjk] at hs
  let i0 : Fin t := ⟨0, by omega⟩; let i1 : Fin t := ⟨1, by omega⟩
  let i2 : Fin t := ⟨2, by omega⟩; let i3 : Fin t := ⟨3, by omega⟩
  let a := C.vertex i0; let b := C.vertex i1; let c := C.vertex i2; let d := C.vertex i3
  have hab : Γ.Adj a b := hstep (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
  have hbc : Γ.Adj b c := hstep (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
  have hcd : Γ.Adj c d := hstep (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
  have had_D : D.Adj a d := hD.isBitransitive (hΓ.le hab) (hΓ.le hbc) (hΓ.le hcd)
  have had_or : Γ.Adj a d ∨ Γ.Adj d a :=
    hΓ.isOrientationOf.adj_or_adj_of_adj
      ((toSimpleGraphInclusive_adj_iff hD.isLoopless).mpr (.inl had_D))
  have hnot_ad : ¬ Γ.Adj a d := by
    intro had
    by_cases ht_eq : t = 4
    · subst ht_eq; exact hΓ.isOriented had (hstep (by omega) (by omega) (by simp))
    · obtain ⟨C'⟩ := indexedCycle_sub_two_of_adj (by omega) C had
      have hle_eg : Γ.egirth ≤ ((t - 2 : ℕ) : ℕ∞) :=
        Digraph.egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mpr
          ⟨t - 2, by omega, le_rfl, ⟨C'⟩⟩
      rw [← hlen_t] at hle_eg
      have hnat : t ≤ t - 2 := Nat.cast_le.mp hle_eg
      omega
  have hda : Γ.Adj d a := had_or.resolve_left hnot_ad
  refine ⟨a, b, c, d,
    C.injective.ne (by simp [i0, i1, Fin.ext_iff]),
    C.injective.ne (by simp [i0, i2, Fin.ext_iff]),
    C.injective.ne (by simp [i0, i3, Fin.ext_iff]),
    C.injective.ne (by simp [i1, i2, Fin.ext_iff]),
    C.injective.ne (by simp [i1, i3, Fin.ext_iff]),
    C.injective.ne (by simp [i2, i3, Fin.ext_iff]),
    hΓ.le hab, hD.isBitransitive (hΓ.le hbc) (hΓ.le hcd) (hΓ.le hda),
    hΓ.le hbc, hD.isBitransitive (hΓ.le hcd) (hΓ.le hda) (hΓ.le hab),
    hΓ.le hcd, hD.isBitransitive (hΓ.le hda) (hΓ.le hab) (hΓ.le hbc),
    hΓ.le hda, had_D⟩

/-- **Korchmaros (2021) Lemma 2.2**: every orientation `Γ` of a `2-qBMG` `D` satisfying condition
`(*)` is acyclic. -/
theorem IsTwoQBMG.isAcyclic_of_conditionStar {D Γ : Digraph V} (hD : IsTwoQBMG D)
    (hstar : ConditionStar D) (hΓ : IsOrientationOfDigraph Γ D) : Γ.IsAcyclic := by
  by_contra hnot
  obtain ⟨a, b, _, d, -, -, -, -, hbd, -, hab, hba, -, -, -, -, hda, had⟩ :=
    twoQBMG_symm_four_cycle_of_not_isAcyclic hD hΓ hnot
  exact hbd (hstar hab hba had hda)

/-- **Korchmaros (2021) Theorem 3.8**: every orientation `Γ` of a `2-qBMG` `D` satisfying
condition `(**)` is acyclic. -/
theorem IsTwoQBMG.isAcyclic_of_conditionStarStar {D Γ : Digraph V} (hD : IsTwoQBMG D)
    (hstarstar : ConditionStarStar D) (hΓ : IsOrientationOfDigraph Γ D) : Γ.IsAcyclic := by
  by_contra hnot
  obtain ⟨a, b, c, _, -, hac, -, -, -, -, hab, hba, hbc, hcb, -, -, -, -⟩ :=
    twoQBMG_symm_four_cycle_of_not_isAcyclic hD hΓ hnot
  have hequiv : AreEquivalentVertices D a c := by
    refine ⟨Set.ext fun x ↦ ?_, Set.ext fun y ↦ ?_⟩
    · exact ⟨fun hax ↦ hD.isBitransitive hcb hba hax, fun hcx ↦ hD.isBitransitive hab hbc hcx⟩
    · exact ⟨fun hya ↦ hD.isBitransitive hya hab hbc, fun hyc ↦ hD.isBitransitive hyc hcb hba⟩
  exact hac (hstarstar hequiv)

end OrientationsAndConditions

/-! ### 4. Odd–Even Digraphs and Korchmaros (2021) Proposition 3.9 -/

section OddEvenDigraphs

/-- The **odd–even digraph** associated to `(A, O)` has vertex set `A : Set ℕ` and an arc `a → b`
whenever `a < b` and both `(a + b) / 2` and `(b - a) / 2` belong to `O`. -/
def oddEvenDigraph (A O : Set ℕ) : Digraph A where
  Adj a b := a.1 < b.1 ∧ (a.1 + b.1) / 2 ∈ O ∧ (b.1 - a.1) / 2 ∈ O

/-- Definitional expansion of `oddEvenDigraph`. -/
theorem oddEvenDigraph_def (A O : Set ℕ) :
    oddEvenDigraph A O =
      ⟨fun a b ↦ a.1 < b.1 ∧ (a.1 + b.1) / 2 ∈ O ∧ (b.1 - a.1) / 2 ∈ O⟩ := by rfl

/-- Adjacency characterization for `oddEvenDigraph`. -/
@[simp, grind =]
theorem oddEvenDigraph_adj (A O : Set ℕ) (a b : A) :
    (oddEvenDigraph A O).Adj a b ↔
      a.1 < b.1 ∧ (a.1 + b.1) / 2 ∈ O ∧ (b.1 - a.1) / 2 ∈ O := by rfl

/-- When `A` consists of even integers and `O` consists of positive odd integers, adjacency in
`oddEvenDigraph A O` is equivalent to exact half-sums and half-differences lying in `O`. -/
theorem oddEvenDigraph_adj_iff_exists {A O : Set ℕ} (hA : ∀ a ∈ A, Even a)
    (hO : ∀ o ∈ O, Odd o ∧ 0 < o) (a b : A) :
    (oddEvenDigraph A O).Adj a b ↔
      ∃ s d : ℕ, s ∈ O ∧ d ∈ O ∧ a.1 + b.1 = 2 * s ∧ a.1 + 2 * d = b.1 := by
  constructor
  · rintro ⟨hlt, hs, hd⟩
    obtain ⟨ka, hka⟩ := hA a.1 a.2; obtain ⟨kb, hkb⟩ := hA b.1 b.2
    exact ⟨(a.1 + b.1) / 2, (b.1 - a.1) / 2, hs, hd, by omega, by omega⟩
  · rintro ⟨s, d, hs, hd, hsum, hdiff⟩
    have hdpos := (hO d hd).2
    refine ⟨by omega, ?_, ?_⟩
    · rwa [show (a.1 + b.1) / 2 = s by omega]
    · rwa [show (b.1 - a.1) / 2 = d by omega]

/-- Every odd–even digraph is oriented (`IsOriented`). -/
theorem isOriented_oddEvenDigraph (A O : Set ℕ) : (oddEvenDigraph A O).IsOriented :=
  fun _ _ hab hba ↦ Nat.lt_asymm hab.1 hba.1

/-- Every odd–even digraph is acyclic. -/
theorem isAcyclic_oddEvenDigraph (A O : Set ℕ) : (oddEvenDigraph A O).IsAcyclic := by
  have hlt : ∀ {a b : A}, Relation.TransGen (oddEvenDigraph A O).Adj a b → a.1 < b.1 := by
    intro a b hab; induction hab with
    | single huv => exact huv.1
    | tail _ hxy ih => exact ih.trans hxy.1
  exact fun a haa ↦ Nat.lt_irrefl a.1 (hlt haa)

/-- When `A` consists of even numbers and `O` consists of odd numbers, `oddEvenDigraph A O` is
bipartite with color classes `{a : A | a.1 % 4 = 0}` and `{a : A | a.1 % 4 = 2}`. -/
theorem isBipartiteWith_oddEvenDigraph {A O : Set ℕ} (hA : ∀ a ∈ A, Even a)
    (hO : ∀ o ∈ O, Odd o) :
    (oddEvenDigraph A O).toSimpleGraphInclusive.IsBipartiteWith
      {a : A | a.1 % 4 = 0} {a : A | a.1 % 4 = 2} := by
  have hadj_mod : ∀ ⦃x y : A⦄, (oddEvenDigraph A O).Adj x y →
      (x.1 % 4 = 0 ∧ y.1 % 4 = 2) ∨ (x.1 % 4 = 2 ∧ y.1 % 4 = 0) := by
    intro x y hxy
    obtain ⟨kx, hkx⟩ := hA x.1 x.2
    obtain ⟨ky, hky⟩ := hA y.1 y.2
    obtain ⟨ko, hko⟩ := hO _ hxy.2.1
    omega
  refine ⟨Set.disjoint_left.mpr fun a h0 h2 ↦ ?_, fun a b hadj ↦ ?_⟩
  · change a.1 % 4 = 0 at h0; change a.1 % 4 = 2 at h2; omega
  · rcases (toSimpleGraphInclusive_adj_iff
        (isAcyclic_oddEvenDigraph A O).isLoopless).mp hadj with hab | hba
    · exact hadj_mod hab
    · rcases hadj_mod hba with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [.inr ⟨h2, h1⟩, .inl ⟨h2, h1⟩]

/-- When `A` consists of even numbers and `O` consists of odd numbers, the inclusive underlying
simple graph of `oddEvenDigraph A O` is bipartite. -/
theorem isBipartite_oddEvenDigraph {A O : Set ℕ} (hA : ∀ a ∈ A, Even a) (hO : ∀ o ∈ O, Odd o) :
    (oddEvenDigraph A O).toSimpleGraphInclusive.IsBipartite :=
  (isBipartiteWith_oddEvenDigraph hA hO).isBipartite

/-- Every bi-transitive bipartite tournament (on an arbitrary vertex type) is acyclic. -/
theorem IsBitransitive.isAcyclic_of_isBipartiteTournament {V : Type*} {D : Digraph V}
    {U W : Set V} (hbit : IsBitransitive D) (hbt : D.IsBipartiteTournament U W) :
    D.IsAcyclic := by
  by_contra hnot
  obtain ⟨t, ht1, hlen_t, ⟨C⟩⟩ := exists_min_indexedCycle_of_not_isAcyclic hnot
  obtain ⟨col, hcol⟩ :=
    isLoopless_and_isBipartite_iff_exists_bool_coloring.mp ⟨hbt.isLoopless, hbt.isBipartite⟩
  have ht4 : 4 ≤ t :=
    four_le_of_indexedCycle_of_isOriented_of_bool_coloring hbt.isOriented col hcol ht1 C
  have had : D.Adj (C.vertex ⟨0, by omega⟩) (C.vertex ⟨3, by omega⟩) := by
    have h01 := C.adj_step ⟨0, by omega⟩
    have h12 := C.adj_step ⟨1, by omega⟩
    have h23 := C.adj_step ⟨2, by omega⟩
    simp only [Nat.mod_eq_of_lt (show 0 + 1 < t by omega),
      Nat.mod_eq_of_lt (show 1 + 1 < t by omega),
      Nat.mod_eq_of_lt (show 2 + 1 < t by omega)] at h01 h12 h23
    exact hbit h01 h12 h23
  by_cases ht_eq : t = 4
  · subst ht_eq
    have hda := C.adj_step ⟨3, by decide⟩
    simp only [show (3 + 1) % 4 = 0 by decide] at hda
    exact hbt.isOriented had hda
  · obtain ⟨C'⟩ := indexedCycle_sub_two_of_adj (by omega) C had
    have hle_eg : D.egirth ≤ ((t - 2 : ℕ) : ℕ∞) :=
      Digraph.egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mpr
        ⟨t - 2, by omega, le_rfl, ⟨C'⟩⟩
    rw [← hlen_t] at hle_eg
    have hnat : t ≤ t - 2 := Nat.cast_le.mp hle_eg
    omega

/-- **Korchmaros (2021) Proposition 3.9**: every finite bi-transitive bipartite tournament is
isomorphic to an odd–even digraph `oddEvenDigraph A O` with `A` a finite set of even natural
numbers and `O` a set of positive odd natural numbers. -/
theorem IsBitransitive.exists_oddEvenDigraph_iso_of_isBipartiteTournament {V : Type*} [Finite V]
    {D : Digraph V} {U W : Set V} (hbit : IsBitransitive D)
    (hbt : D.IsBipartiteTournament U W) :
    ∃ A O : Set ℕ, A.Finite ∧ (∀ a ∈ A, Even a) ∧ (∀ o ∈ O, Odd o ∧ 0 < o) ∧
      Nonempty (D.Iso (oddEvenDigraph A O)) := by
  have hacyc : D.IsAcyclic := hbit.isAcyclic_of_isBipartiteTournament hbt
  cases nonempty_fintype V
  obtain ⟨τ, hτ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  classical
  let code : V → ℕ := fun v ↦ if v ∈ U then 4 * (τ v).1 else 4 * (τ v).1 + 2
  have hcode_inj : Injective code := by
    intro u v huv
    apply τ.injective; apply Fin.ext
    dsimp [code] at huv; split_ifs at huv <;> omega
  let A : Set ℕ := Set.range code
  let O : Set ℕ := {o : ℕ | Odd o ∧ 0 < o}
  refine ⟨A, O, Set.finite_range code, ?_, fun _ h ↦ h, ?_⟩
  · rintro _ ⟨v, rfl⟩; dsimp [code]
    by_cases hv : v ∈ U
    · exact ⟨2 * (τ v).1, by simp [hv]; omega⟩
    · exact ⟨2 * (τ v).1 + 1, by simp [hv]; omega⟩
  · refine ⟨⟨Equiv.ofInjective code hcode_inj, fun {u v} ↦ ?_⟩⟩
    change (oddEvenDigraph A O).Adj ⟨code u, u, rfl⟩ ⟨code v, v, rfl⟩ ↔ D.Adj u v
    rw [oddEvenDigraph_adj]
    constructor
    · rintro ⟨hlt, hs, -⟩
      obtain ⟨ks, hks⟩ := hs.1
      have hdiff_part : (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U) := by
        rcases hbt.mem_or_mem u with hu | hu <;> rcases hbt.mem_or_mem v with hv | hv
        · exfalso; dsimp [code] at hks; simp [hu, hv] at hks; omega
        · exact .inl ⟨hu, hv⟩
        · exact .inr ⟨hu, hv⟩
        · exfalso
          have hu' : u ∉ U := hbt.not_mem_left_of_mem_right hu
          have hv' : v ∉ U := hbt.not_mem_left_of_mem_right hv
          dsimp [code] at hks; simp [hu', hv'] at hks; omega
      refine (hbt.adj_or_adj_iff.mpr hdiff_part).resolve_right fun hvu ↦ ?_
      have hτ_lt : (τ v).1 < (τ u).1 := hτ hvu
      dsimp [code] at hlt; split_ifs at hlt <;> omega
    · intro huv
      have hτ_lt : (τ u).1 < (τ v).1 := hτ huv
      rcases hbt.adj_or_adj_iff.mp (.inl huv) with ⟨huU, hvW⟩ | ⟨huW, hvU⟩
      · have hvU : v ∉ U := hbt.not_mem_left_of_mem_right hvW
        dsimp [code]; simp only [huU, ↓reduceIte, hvU]
        exact ⟨by omega, ⟨⟨(τ u).1 + (τ v).1, by omega⟩, by omega⟩,
          ⟨⟨(τ v).1 - (τ u).1, by omega⟩, by omega⟩⟩
      · have huU : u ∉ U := hbt.not_mem_left_of_mem_right huW
        dsimp [code]; simp only [huU, ↓reduceIte, hvU]
        exact ⟨by omega, ⟨⟨(τ u).1 + (τ v).1, by omega⟩, by omega⟩,
          ⟨⟨(τ v).1 - (τ u).1 - 1, by omega⟩, by omega⟩⟩

/-- Every loopless digraph on a single-element vertex type (`Nonempty V`, `Subsingleton V`) is
isomorphic to `oddEvenDigraph {0} ∅`. -/
theorem exists_oddEvenDigraph_iso_of_subsingleton {V : Type*} [Nonempty V] [Subsingleton V]
    {D : Digraph V} (hloop : D.IsLoopless) :
    ∃ A O : Set ℕ, A.Finite ∧ (∀ a ∈ A, Even a) ∧ (∀ o ∈ O, Odd o ∧ 0 < o) ∧
      Nonempty (D.Iso (oddEvenDigraph A O)) := by
  refine ⟨({0} : Set ℕ), (∅ : Set ℕ), Set.finite_singleton 0, ?_, fun _ h ↦ h.elim, ?_⟩
  · intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact ⟨0, rfl⟩
  · let e : V ≃ ({0} : Set ℕ) :=
      ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ Classical.arbitrary V,
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
    refine ⟨⟨e, fun {u v} ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩⟩
    · exact absurd h.1 (Nat.lt_irrefl _)
    · exact absurd (Subsingleton.elim u v ▸ h) (hloop.not_adj_self v)

end OddEvenDigraphs

/-! ### 5. Induced Biclique Orientations (`prop:delta_bmg`) -/

section InducedBicliqueOrientations

variable {V : Type*}

private theorem isBipartiteTournament_induce_of_isBiclique {D Γ : Digraph V}
    (hΓ : Γ.IsOrientationOf D.toSimpleGraphInclusive) {T Z : Set V}
    (hTZ : D.toSimpleGraphInclusive.IsBiclique T Z) :
    (Γ.induce (T ∪ Z)).IsBipartiteTournament (Subtype.val ⁻¹' T) (Subtype.val ⁻¹' Z) where
  isOriented := hΓ.isOriented.induce (T ∪ Z)
  disjoint := hTZ.disjoint.preimage Subtype.val
  union_eq := by
    ext x; simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]; exact x.2
  left_nonempty := by obtain ⟨t, ht⟩ := hTZ.nonempty_left; exact ⟨⟨t, .inl ht⟩, ht⟩
  right_nonempty := by obtain ⟨z, hz⟩ := hTZ.nonempty_right; exact ⟨⟨z, .inr hz⟩, hz⟩
  adj_or_adj_iff x y := by
    have hgraph : Γ.Adj x.1 y.1 ∨ Γ.Adj y.1 x.1 ↔ D.toSimpleGraphInclusive.Adj x.1 y.1 :=
      ⟨fun hor ↦ hor.elim hΓ.adj_of_adj fun h ↦ (hΓ.adj_of_adj h).symm, hΓ.adj_or_adj_of_adj⟩
    simp only [Digraph.induce_adj, hgraph, Set.mem_preimage]
    refine ⟨fun hadj ↦ ?_, ?_⟩
    · rcases x.2 with hxT | hxZ <;> rcases y.2 with hyT | hyZ
      · exact (hTZ.isIndepSet_left hxT hyT hadj.ne hadj).elim
      · exact .inl ⟨hxT, hyZ⟩
      · exact .inr ⟨hxZ, hyT⟩
      · exact (hTZ.isIndepSet_right hxZ hyZ hadj.ne hadj).elim
    · rintro (⟨hxT, hyZ⟩ | ⟨hxZ, hyT⟩)
      · exact hTZ.adj hxT hyZ
      · exact (hTZ.adj hyT hxZ).symm

private theorem isBitransitive_induce_of_isAcyclic_of_isBicliqueSet {D Γ : Digraph V}
    (hΓ : Γ.IsOrientationOf D.toSimpleGraphInclusive) (hacyc : Γ.IsAcyclic) {S : Set V}
    (hbic : D.toSimpleGraphInclusive.IsBicliqueSet S) : IsBitransitive (Γ.induce S) := by
  obtain ⟨T, Z, rfl, hTZ⟩ := hbic
  have hbt := isBipartiteTournament_induce_of_isBiclique hΓ hTZ
  obtain ⟨l, hl⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp hacyc
  intro u v w t huv hvw hwt
  have hdiff : (u ∈ Subtype.val ⁻¹' T ∧ t ∈ Subtype.val ⁻¹' Z) ∨
      (u ∈ Subtype.val ⁻¹' Z ∧ t ∈ Subtype.val ⁻¹' T) := by
    rcases hbt.mem_or_mem u with hu | hu
    · exact .inl ⟨hu, hbt.mem_right_of_adj_left hwt
        (hbt.mem_left_of_adj_right hvw (hbt.mem_right_of_adj_left huv hu))⟩
    · exact .inr ⟨hu, hbt.mem_left_of_adj_right hwt
        (hbt.mem_right_of_adj_left hvw (hbt.mem_left_of_adj_right huv hu))⟩
  refine (hbt.adj_or_adj_iff.mpr hdiff).resolve_right fun htu ↦ ?_
  have hlt : @LT.lt V l.toLT u.1 t.1 :=
    (@lt_trans V l.toPreorder _ _ _ (hl (Digraph.induce_adj.mp huv))
      (hl (Digraph.induce_adj.mp hvw))).trans (hl (Digraph.induce_adj.mp hwt))
  exact @lt_asymm V l.toPreorder _ _ hlt (hl (Digraph.induce_adj.mp htu))

/-- If `D` is a `2-qBMG` satisfying condition `(*)` or `(**)`, `Γ` is an orientation of `D`, and
`S` is a biclique set in `D.toSimpleGraphInclusive` with no symmetric edges of `D`, then
`Γ.induce S` is a `2-qBMG`. -/
theorem IsTwoQBMG.isTwoQBMG_induce_of_isOrientationOfDigraph {D Γ : Digraph V} (hD : IsTwoQBMG D)
    (hcond : ConditionStar D ∨ ConditionStarStar D) (hΓ : IsOrientationOfDigraph Γ D)
    {S : Set V} (hbic : D.toSimpleGraphInclusive.IsBicliqueSet S)
    (hnosym : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → D.Adj u v → ¬ D.Adj v u) :
    IsTwoQBMG (Γ.induce S) := by
  have hacyc : Γ.IsAcyclic := hcond.elim (hD.isAcyclic_of_conditionStar · hΓ)
    (hD.isAcyclic_of_conditionStarStar · hΓ)
  have hloop : (Γ.induce S).IsLoopless := hΓ.isLoopless.induce S
  have hbip : (Γ.induce S).toSimpleGraphInclusive.IsBipartite := by
    rw [toSimpleGraphInclusive_induce, hΓ.toSimpleGraphInclusive_eq,
      ← toSimpleGraphInclusive_induce]
    exact (hD.induce S).isBipartite
  obtain ⟨T, Z, hS, hTZ⟩ := hbic
  have hbt : (Γ.induce S).IsBipartiteTournament (Subtype.val ⁻¹' T) (Subtype.val ⁻¹' Z) := by
    subst hS; exact isBipartiteTournament_induce_of_isBiclique hΓ.isOrientationOf hTZ
  have hn1 : SatisfiesN1 (Γ.induce S) := by
    rw [satisfiesN1_iff_of_isLoopless_of_isBipartite hloop hbip]
    intro u t w v hut htw hvw
    refine hbt.adj_or_adj_iff.mpr ?_
    rcases hbt.mem_or_mem u with hu | hu
    · exact .inl ⟨hu, hbt.mem_right_of_adj_left' hvw
        (hbt.mem_left_of_adj_right htw (hbt.mem_right_of_adj_left hut hu))⟩
    · exact .inr ⟨hu, hbt.mem_left_of_adj_right' hvw
        (hbt.mem_right_of_adj_left htw (hbt.mem_left_of_adj_right hut hu))⟩
  have hn2 : IsBitransitive (Γ.induce S) :=
    isBitransitive_induce_of_isAcyclic_of_isBicliqueSet hΓ.isOrientationOf hacyc ⟨T, Z, hS, hTZ⟩
  have hn3 : SatisfiesN3 (Γ.induce S) := by
    rw [satisfiesN3_iff_forall]
    intro u v w huw hvw
    have step : ∀ ⦃a b : S⦄, (∀ y : V, D.Adj a.1 y → D.Adj b.1 y) →
        ∀ y : S, (Γ.induce S).Adj a y → (Γ.induce S).Adj b y := fun {a b} hab y hay ↦ by
      have hD_by : D.Adj b.1 y.1 := hab y.1 (hΓ.le (Digraph.induce_adj.mp hay))
      have hG_by : D.toSimpleGraphInclusive.Adj b.1 y.1 :=
        (toSimpleGraphInclusive_adj_iff hD.isLoopless).mpr (.inl hD_by)
      exact Digraph.induce_adj.mpr ((hΓ.isOrientationOf.adj_or_adj_of_adj hG_by).resolve_right
        fun hyb ↦ hnosym b.2 y.2 hD_by (hΓ.le hyb))
    rcases satisfiesN3_iff_forall.mp hD.satisfiesN3
      (hΓ.le (Digraph.induce_adj.mp huw)) (hΓ.le (Digraph.induce_adj.mp hvw)) with huv | hvu
    exacts [.inl (step huv), .inr (step hvu)]
  exact ⟨hloop, hbip, hn1, hn2, hn3⟩

end InducedBicliqueOrientations

/-! ### 6. Dominating Odd–Even Subgraphs in Connected 2-qBMGs Satisfying `(*)` -/

section DominatingOddEvenSubgraph

variable {V : Type*}

/-- Every finite nontrivial connected `2-qBMG` satisfying condition `(*)` contains an odd–even
subdigraph `(A, O)` whose underlying undirected graph is isomorphic to a dominating proper
biclique of `D.toSimpleGraphInclusive`. -/
theorem IsTwoQBMG.exists_oddEven_subgraph_dominating_biclique [Finite V] [Nontrivial V]
    {D : Digraph V} (hD : IsTwoQBMG D) (hconn : D.toSimpleGraphInclusive.Connected)
    (hstar : ConditionStar D) :
    ∃ (A O : Set ℕ) (f : (oddEvenDigraph A O).Copy D),
      A.Finite ∧ (∀ a ∈ A, Even a) ∧ (∀ o ∈ O, Odd o ∧ 0 < o) ∧
      Nonempty ((oddEvenDigraph A O).toSimpleGraphInclusive ≃g
        D.toSimpleGraphInclusive.induce (Set.range f)) ∧
      D.toSimpleGraphInclusive.IsBicliqueSet (Set.range f) ∧
      D.toSimpleGraphInclusive.IsDominatingSet (Set.range f) := by
  obtain ⟨Γ, hΓ⟩ := exists_isOrientationOfDigraph hD.isLoopless
  have hacyc : Γ.IsAcyclic := hD.isAcyclic_of_conditionStar hstar hΓ
  obtain ⟨S, hS_bic, hS_dom⟩ := hD.isBipartite.exists_dominating_isBiclique_of_connected
    hconn hD.not_hasInducedPath_six hD.not_hasInducedCycle_six
  obtain ⟨T, Z, rfl, hTZ⟩ := hS_bic
  have hbt := isBipartiteTournament_induce_of_isBiclique hΓ.isOrientationOf hTZ
  have hbit := isBitransitive_induce_of_isAcyclic_of_isBicliqueSet
    hΓ.isOrientationOf hacyc hTZ.isBicliqueSet
  obtain ⟨A, O, hA_fin, hA_even, hO_odd, ⟨φ⟩⟩ :=
    hbit.exists_oddEvenDigraph_iso_of_isBipartiteTournament hbt
  let f : (oddEvenDigraph A O).Copy D :=
    (Digraph.Copy.ofLE hΓ.le).comp
      ((Digraph.Copy.induce Γ (T ∪ Z)).comp (Digraph.Copy.ofIso φ.symm))
  have hrange : Set.range f = T ∪ Z := by
    ext v; refine ⟨?_, fun hv ↦ ⟨φ ⟨v, hv⟩, by dsimp [f]; simp⟩⟩
    rintro ⟨a, rfl⟩; exact (φ.symm a).2
  let e : A ≃ Set.range f :=
    ⟨fun a ↦ ⟨f a, a, rfl⟩, fun x ↦ φ ⟨x.1, hrange ▸ x.2⟩,
      fun a ↦ by dsimp [f]; simp, fun x ↦ Subtype.ext (by dsimp [f]; simp)⟩
  let gIso : (oddEvenDigraph A O).toSimpleGraphInclusive ≃g
      D.toSimpleGraphInclusive.induce (Set.range f) :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        have h := (toSimpleGraphInclusiveIso φ.symm).map_rel_iff (a := a) (b := b)
        simp only [toSimpleGraphInclusiveIso_apply] at h
        rw [toSimpleGraphInclusive_induce, hΓ.toSimpleGraphInclusive_eq] at h
        simpa [SimpleGraph.induce_adj, e, f] using h }
  exact ⟨A, O, f, hA_fin, hA_even, hO_odd, ⟨gIso⟩, hrange ▸ hTZ.isBicliqueSet, hrange ▸ hS_dom⟩

/-- General nonempty version of `IsTwoQBMG.exists_oddEven_subgraph_dominating_biclique`: every
finite nonempty connected `2-qBMG` satisfying condition `(*)` contains an odd–even subdigraph
whose underlying undirected graph induces a dominating connected biclique set of
`D.toSimpleGraphInclusive`. -/
theorem IsTwoQBMG.exists_oddEven_subgraph_dominating_connBiclique [Finite V]
    {D : Digraph V} (hD : IsTwoQBMG D) (hconn : D.toSimpleGraphInclusive.Connected)
    (hstar : ConditionStar D) :
    ∃ (A O : Set ℕ) (f : (oddEvenDigraph A O).Copy D),
      A.Finite ∧ (∀ a ∈ A, Even a) ∧ (∀ o ∈ O, Odd o ∧ 0 < o) ∧
      Nonempty ((oddEvenDigraph A O).toSimpleGraphInclusive ≃g
        D.toSimpleGraphInclusive.induce (Set.range f)) ∧
      D.toSimpleGraphInclusive.IsConnBicliqueSet (Set.range f) ∧
      D.toSimpleGraphInclusive.IsDominatingSet (Set.range f) := by
  by_cases hnt : Nontrivial V
  · obtain ⟨A, O, f, hA_fin, hA_even, hO_odd, hiso, hbic, hdom⟩ :=
      hD.exists_oddEven_subgraph_dominating_biclique hconn hstar
    exact ⟨A, O, f, hA_fin, hA_even, hO_odd, hiso, hbic.isConnBicliqueSet, hdom⟩
  · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have : Nonempty V := hconn.nonempty
    obtain ⟨A, O, hA_fin, hA_even, hO_odd, ⟨φ⟩⟩ :=
      exists_oddEvenDigraph_iso_of_subsingleton hD.isLoopless
    let f : (oddEvenDigraph A O).Copy D := Digraph.Copy.ofIso φ.symm
    have hsubA : Subsingleton A := φ.symm.injective.subsingleton
    have hrange : Set.range f = Set.univ :=
      Set.eq_univ_of_forall fun v ↦ ⟨φ v, by dsimp [f]; simp⟩
    let e : A ≃ Set.range f :=
      ⟨fun a ↦ ⟨f a, a, rfl⟩, fun x ↦ φ x.1, fun _ ↦ Subsingleton.elim _ _,
        fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    let gIso : (oddEvenDigraph A O).toSimpleGraphInclusive ≃g
        D.toSimpleGraphInclusive.induce (Set.range f) :=
      { toEquiv := e
        map_rel_iff' := fun {a b} ↦ by simp [Subsingleton.elim a b] }
    refine ⟨A, O, f, hA_fin, hA_even, hO_odd, ⟨gIso⟩, ?_, ?_⟩
    · rw [hrange]
      obtain ⟨v₀⟩ := hconn.nonempty
      rw [show (Set.univ : Set V) = {v₀} from
        Set.eq_singleton_iff_unique_mem.mpr ⟨Set.mem_univ _, fun x _ ↦ hsub.elim x v₀⟩]
      exact isConnBicliqueSet_singleton _ v₀
    · rw [hrange, isDominatingSet_iff]
      intro _ h; exact (h (Set.mem_univ _)).elim

end DominatingOddEvenSubgraph

end Papers.arxiv_2408_09997
