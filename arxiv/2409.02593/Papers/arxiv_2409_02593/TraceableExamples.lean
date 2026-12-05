module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rao Li, "The First Zagreb Index Conditions
   for Some Hamiltonian Properties of Graphs", arXiv:2409.02593,
   https://arxiv.org/abs/2409.02593v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.NormNum
import Papers.arxiv_2409_02593.HamiltonianLemmas
import Papers.arxiv_2409_02593.ZagrebBound

/-!
# Intended-Domain Witnesses and Sharpness Examples for Traceable Graphs

This module formalizes under standard Lean axioms reusable bipartite non-traceability obstructions
and concrete non-degenerate intended-domain benchmark graphs ($k = 4 \ge 1$, $n = 10 \ge 9$)
demonstrating both branches of the first Zagreb index criterion for traceability:

1. **Bipartite non-traceability obstruction and complete bipartite connectivity**:
   * Every bipartite simple graph `G` with vertex classes `A` and `B` satisfying `#A + 2 ≤ #B` has
     no Hamiltonian path (`¬ G.HasHamiltonianPath`), and in particular
     `completeBipartiteGraph (Fin r) (Fin s)` is non-traceable whenever `r + 2 ≤ s`.
   * Whenever `1 ≤ k`, `k ≤ r`, and `k ≤ s`, `completeBipartiteGraph (Fin r) (Fin s)` is
     `k`-vertex-connected.
2. **Extremal non-traceable witness $K_{4, 6}$ at $k = 4$, $n = 10$**:
   On `Fin 4 ⊕ Fin 6`, `completeBipartiteGraph (Fin 4) (Fin 6)` is $4$-vertex-connected on
   $10 \ge 9$ vertices (`δ = 4`, `Δ = 6`, `e = 24`), achieves equality in the traceable first
   Zagreb index threshold at $k = 4$ ($M_1(K_{4, 6}) = 240 = 240$), and has no Hamiltonian path.
3. **Non-complete, non-$K_{4, 6}$ traceable witness $K_{10} - e$ at $k = 4$, $n = 10$**:
   On `Fin 10`, the edge-deleted complete graph
   `completeTenSubEdge := (⊤ : SimpleGraph (Fin 10)) \ SimpleGraph.edge 0 1` is
   $4$-vertex-connected on $10 \ge 9$ vertices (`δ = 8`, `Δ = 9`, `e = 44`), strictly exceeds the
   traceable first Zagreb index threshold at $k = 4$ ($M_1(K_{10} - e) = 776 > 687$), is neither
   complete nor isomorphic to $K_{4, 6}$, and admits the explicit Hamiltonian path
   `[0, 2, 1, 3, 4, 5, 6, 7, 8, 9]`.

## Main declarations

* `Papers.arxiv_2409_02593.not_hasHamiltonianPath_of_isBipartiteWith`: bipartite graphs with
  part-size imbalance `#A + 2 ≤ #B` have no Hamiltonian path.
* `Papers.arxiv_2409_02593.not_hasHamiltonianPath_completeBipartiteGraph`:
  `completeBipartiteGraph (Fin r) (Fin s)` has no Hamiltonian path when `r + 2 ≤ s`.
* `Papers.arxiv_2409_02593.isVertexConnected_completeBipartiteGraph`:
  `completeBipartiteGraph (Fin r) (Fin s)` is `k`-vertex-connected when `1 ≤ k`, `k ≤ r`, and
  `k ≤ s`.
* `Papers.arxiv_2409_02593.exists_completeBipartiteGraph_four_six_traceableZagreb_example`:
  extremal non-traceable $K_{4, 6}$ witness at $k = 4$, $n = 10$.
* `Papers.arxiv_2409_02593.completeTenSubEdge`,
  `Papers.arxiv_2409_02593.completeTenSubEdge_def`,
  `Papers.arxiv_2409_02593.completeTenSubEdge_adj`,
  `Papers.arxiv_2409_02593.instDecidableRelCompleteTenSubEdge`:
  the edge-deleted complete graph $K_{10} - e$ on `Fin 10` and its adjacency API.
* `Papers.arxiv_2409_02593.completeTenSubEdge_traceableZagreb_example`:
  non-complete, non-$K_{4, 6}$ traceable $K_{10} - e$ witness at $k = 4$, $n = 10$.

## Source correspondence

* `arXiv:2409.02593v1`, Section 1, Theorem 2 (`main.tex`,
  lines 54–56) and Section 3, Proof of Theorem 2 (`main.tex`,
  lines 143–191), intended-domain non-vacuity and sharpness witnesses for both branches of the
  dichotomy:
  `Papers.arxiv_2409_02593.not_hasHamiltonianPath_of_isBipartiteWith`,
  `Papers.arxiv_2409_02593.not_hasHamiltonianPath_completeBipartiteGraph`,
  `Papers.arxiv_2409_02593.isVertexConnected_completeBipartiteGraph`,
  `Papers.arxiv_2409_02593.exists_completeBipartiteGraph_four_six_traceableZagreb_example`,
  `Papers.arxiv_2409_02593.completeTenSubEdge`,
  `Papers.arxiv_2409_02593.completeTenSubEdge_traceableZagreb_example`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2409_02593

/-! ### 1. Bipartite Non-Traceability Obstruction and Complete Bipartite Connectivity -/

section BipartiteObstruction

/-- If a finite simple graph `G` is bipartite with vertex classes `A` and `B` satisfying
`#A + 2 ≤ #B`, then `G` has no Hamiltonian path. -/
theorem not_hasHamiltonianPath_of_isBipartiteWith {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V}
    (hBip : G.IsBipartiteWith (A : Set V) (B : Set V)) (hcard : #A + 2 ≤ #B) :
    ¬ G.HasHamiltonianPath := by
  cases nonempty_fintype V
  have hB_pos : 0 < #B := by omega
  have hV2 : 1 < Fintype.card V := by
    have hle : #B ≤ Fintype.card V := Finset.card_le_univ B
    omega
  rw [hasHamiltonianPath_iff_apexCone_isHamiltonian hV2]
  have hopt : 3 ≤ Fintype.card (Option V) := by
    rw [Fintype.card_option]
    omega
  let S : Finset (Option V) := B.image Option.some
  let T : Finset (Option V) := insert none (A.image Option.some)
  have hS_ne : S.Nonempty := (Finset.card_pos.mp hB_pos).image Option.some
  refine SimpleGraph.not_isHamiltonian_of_neighbor_subset hopt hS_ne
    (T := T) (fun u hu v hadj ↦ ?_) (Or.inl ?_)
  · obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hu
    cases v with
    | none => exact Finset.mem_insert_self none _
    | some y =>
      have hxy : G.Adj x y := hadj
      have hyA : y ∈ A := Finset.mem_coe.mp (hBip.mem_of_mem_adj' hxB hxy.symm)
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Option.some hyA)
  · have hS_card : #S = #B := Finset.card_image_of_injective B (Option.some_injective V)
    have hnot : (none : Option V) ∉ A.image Option.some := by simp
    have hT_card : #T = #A + 1 := by
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective A (Option.some_injective V), add_comm]
    omega

/-- Complete bipartite graphs `completeBipartiteGraph (Fin r) (Fin s)` with `r + 2 ≤ s` have no
Hamiltonian path. -/
theorem not_hasHamiltonianPath_completeBipartiteGraph {r s : ℕ} (hrs : r + 2 ≤ s) :
    ¬ (completeBipartiteGraph (Fin r) (Fin s)).HasHamiltonianPath := by
  let A : Finset (Fin r ⊕ Fin s) := Finset.univ.image Sum.inl
  let B : Finset (Fin r ⊕ Fin s) := Finset.univ.image Sum.inr
  have hdisj : Disjoint (A : Set (Fin r ⊕ Fin s)) (B : Set (Fin r ⊕ Fin s)) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hvA
    obtain ⟨j, -, h⟩ := Finset.mem_image.mp hvB
    exact Sum.inl_ne_inr h.symm
  have hBip : (completeBipartiteGraph (Fin r) (Fin s)).IsBipartiteWith
      (A : Set (Fin r ⊕ Fin s)) (B : Set (Fin r ⊕ Fin s)) := by
    refine ⟨hdisj, fun u v huv ↦ ?_⟩
    cases u <;> cases v <;> simp_all [A, B]
  have hA : #A = r := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hB : #B = s := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  exact not_hasHamiltonianPath_of_isBipartiteWith hBip (by omega)

/-- For `1 ≤ k`, `k ≤ r`, and `k ≤ s`, the complete bipartite graph
`completeBipartiteGraph (Fin r) (Fin s)` is `k`-vertex-connected. -/
theorem isVertexConnected_completeBipartiteGraph {r s k : ℕ}
    (hk : 1 ≤ k) (hr : k ≤ r) (hs : k ≤ s) :
    (completeBipartiteGraph (Fin r) (Fin s)).IsVertexConnected k := by
  let G := completeBipartiteGraph (Fin r) (Fin s)
  rw [isVertexConnected_def]
  refine ⟨?_, fun u v ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast (show k + 1 ≤ r + s by omega)
  · rw [isVertexReachable_iff_exists_walk]
    intro S hS hu hv
    have hS_fin : S.Finite := Set.toFinite S
    have hS_lt : #hS_fin.toFinset < k := by
      rw [hS_fin.encard_eq_coe_toFinset_card] at hS
      exact_mod_cast hS
    rcases eq_or_ne u v with rfl | hne
    · exact ⟨.nil, by simp [hu]⟩
    · cases u with
      | inl i =>
        cases v with
        | inr j =>
          exact ⟨(show G.Adj (.inl i) (.inr j) by simp [G]).toWalk, by simp [hu, hv]⟩
        | inl i' =>
          let B : Finset (Fin r ⊕ Fin s) := Finset.univ.image Sum.inr
          have hB_card : #B = s := by
            rw [Finset.card_image_of_injective _ Sum.inr_injective,
              Finset.card_univ, Fintype.card_fin]
          obtain ⟨w, hwB, hwS⟩ :=
            Finset.exists_mem_notMem_of_card_lt_card (show #hS_fin.toFinset < #B by omega)
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hwB
          have hjS : (Sum.inr j : Fin r ⊕ Fin s) ∉ S :=
            fun h ↦ hwS (hS_fin.mem_toFinset.mpr h)
          let p : G.Walk (.inl i) (.inl i') :=
            Walk.cons (show G.Adj (.inl i) (.inr j) by simp [G])
              (Walk.cons (show G.Adj (.inr j) (.inl i') by simp [G]) .nil)
          refine ⟨p, fun x hx ↦ ?_⟩
          simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      | inr j =>
        cases v with
        | inl i =>
          exact ⟨(show G.Adj (.inr j) (.inl i) by simp [G]).toWalk, by simp [hu, hv]⟩
        | inr j' =>
          let A : Finset (Fin r ⊕ Fin s) := Finset.univ.image Sum.inl
          have hA_card : #A = r := by
            rw [Finset.card_image_of_injective _ Sum.inl_injective,
              Finset.card_univ, Fintype.card_fin]
          obtain ⟨w, hwA, hwS⟩ :=
            Finset.exists_mem_notMem_of_card_lt_card (show #hS_fin.toFinset < #A by omega)
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hwA
          have hiS : (Sum.inl i : Fin r ⊕ Fin s) ∉ S :=
            fun h ↦ hwS (hS_fin.mem_toFinset.mpr h)
          let p : G.Walk (.inr j) (.inr j') :=
            Walk.cons (show G.Adj (.inr j) (.inl i) by simp [G])
              (Walk.cons (show G.Adj (.inl i) (.inr j') by simp [G]) .nil)
          refine ⟨p, fun x hx ↦ ?_⟩
          simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption

end BipartiteObstruction

/-! ### 2. Extremal Non-Traceable Witness $K_{4, 6}$ at $k = 4$, $n = 10$ -/

section ExtremalBipartiteExample

@[instance_reducible]
private def decidableRelCompleteBipartiteGraph (α β : Type*) :
    DecidableRel (completeBipartiteGraph α β).Adj :=
  fun u v ↦ decidable_of_iff (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft) (by simp)

private lemma completeBipartiteGraph_four_six_traceableZagreb_example
    [DecidableRel (completeBipartiteGraph (Fin 4) (Fin 6)).Adj] :
    let G := completeBipartiteGraph (Fin 4) (Fin 6)
    G.IsVertexConnected (4 : ℕ) ∧
      Fintype.card (Fin 4 ⊕ Fin 6) = 10 ∧
      9 ≤ Fintype.card (Fin 4 ⊕ Fin 6) ∧
      4 + 2 < Fintype.card (Fin 4 ⊕ Fin 6) ∧
      G.minDegree = 4 ∧
      G.maxDegree = 6 ∧
      #G.edgeFinset = 24 ∧
      G.firstZagrebIndex = 240 ∧
      ((Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
            ((G.minDegree : ℝ) + (Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2)) ^ 2 /
          (4 * (G.minDegree : ℝ) * ((Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2) *
            ((4 : ℝ) + 2)) = G.firstZagrebIndex ∧
      ((Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
            ((G.minDegree : ℝ) + (Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2)) ^ 2 /
          (4 * (G.minDegree : ℝ) * ((Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2) *
            ((4 : ℝ) + 2)) ≤ G.firstZagrebIndex ∧
      ¬ G.HasHamiltonianPath := by
  dsimp only
  let G := completeBipartiteGraph (Fin 4) (Fin 6)
  obtain ⟨hcard, hedges, hmin, hmax, hβ⟩ :=
    invariants_of_iso_completeBipartiteGraph (G := G) (by omega : 0 < 4) (by omega : 0 < 6)
      ⟨SimpleGraph.Iso.refl⟩
  have hcard10 : Fintype.card (Fin 4 ⊕ Fin 6) = 10 := by omega
  have hmin4 : G.minDegree = 4 := by rw [hmin]; omega
  have hmax6 : G.maxDegree = 6 := by rw [hmax]; omega
  have hedges24 : #G.edgeFinset = 24 := by rw [hedges]
  have hβ6 : G.indepNum = 6 := by rw [hβ]; omega
  have hδ : 1 ≤ G.minDegree := by omega
  have hiso :
      Nonempty
        (G ≃g completeBipartiteGraph (Fin G.indepNum)
          (Fin (Fintype.card (Fin 4 ⊕ Fin 6) - G.indepNum))) :=
    ⟨(SimpleGraph.completeBipartiteGraphSwapIso (Fin 4) (Fin 6)).trans
      (SimpleGraph.completeBipartiteGraphCongr (finCongr hβ6.symm)
        (finCongr (by rw [hcard10, hβ6])))⟩
  have heq_bound := (firstZagrebIndex_eq_bound_iff hδ).mpr (Or.inl hiso)
  have hM1 : G.firstZagrebIndex = 240 := by
    rw [heq_bound, hcard10, hβ6, hmin4, hmax6, hedges24]
    norm_num
  have hM_eq :
      ((Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
            ((G.minDegree : ℝ) + (Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2)) ^ 2 /
          (4 * (G.minDegree : ℝ) * ((Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2) *
            ((4 : ℝ) + 2)) = G.firstZagrebIndex := by
    rw [hM1, hcard10, hmin4, hmax6, hedges24]
    norm_num
  exact ⟨isVertexConnected_completeBipartiteGraph (by omega) le_rfl (by omega), hcard10,
    by omega, by omega, hmin4, hmax6, hedges24, hM1, hM_eq, hM_eq.le,
    not_hasHamiltonianPath_completeBipartiteGraph (by omega)⟩

/-- **Extremal non-traceable witness on `completeBipartiteGraph (Fin 4) (Fin 6)` ($K_{4, 6}$) at
`k = 4`**: equipping $K_{4, 6}$ with its canonical decidable adjacency relation, $K_{4, 6}$ has
order `10 ≥ 9` (`4 + 2 < 10`), is $4$-vertex-connected (`δ = 4`, `Δ = 6`, `e = 24`), achieves
equality (`240 = 240`) in the traceable first Zagreb index lower bound at `k = 4`, and has no
Hamiltonian path. -/
theorem exists_completeBipartiteGraph_four_six_traceableZagreb_example :
    ∃ _ : DecidableRel (completeBipartiteGraph (Fin 4) (Fin 6)).Adj,
      let G := completeBipartiteGraph (Fin 4) (Fin 6)
      G.IsVertexConnected (4 : ℕ) ∧
        Fintype.card (Fin 4 ⊕ Fin 6) = 10 ∧
        9 ≤ Fintype.card (Fin 4 ⊕ Fin 6) ∧
        4 + 2 < Fintype.card (Fin 4 ⊕ Fin 6) ∧
        G.minDegree = 4 ∧
        G.maxDegree = 6 ∧
        #G.edgeFinset = 24 ∧
        G.firstZagrebIndex = 240 ∧
        ((Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2) * (G.maxDegree : ℝ) ^ 2 +
            ((#G.edgeFinset : ℝ) *
              ((G.minDegree : ℝ) + (Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2)) ^ 2 /
            (4 * (G.minDegree : ℝ) * ((Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2) *
              ((4 : ℝ) + 2)) = G.firstZagrebIndex ∧
        ((Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2) * (G.maxDegree : ℝ) ^ 2 +
            ((#G.edgeFinset : ℝ) *
              ((G.minDegree : ℝ) + (Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2)) ^ 2 /
            (4 * (G.minDegree : ℝ) * ((Fintype.card (Fin 4 ⊕ Fin 6) : ℝ) - (4 : ℝ) - 2) *
              ((4 : ℝ) + 2)) ≤ G.firstZagrebIndex ∧
        ¬ G.HasHamiltonianPath := by
  let inst : DecidableRel (completeBipartiteGraph (Fin 4) (Fin 6)).Adj :=
    decidableRelCompleteBipartiteGraph (Fin 4) (Fin 6)
  exact ⟨inst, @completeBipartiteGraph_four_six_traceableZagreb_example inst⟩

end ExtremalBipartiteExample

/-! ### 3. Non-Complete, Non-$K_{4, 6}$ Traceable Witness $K_{10} - e$ at $k = 4$, $n = 10$ -/

section CompleteTenSubEdgeExample

/-- The edge-deleted complete graph $K_{10} - e$ on `Fin 10`, obtained by deleting the edge
between `0` and `1` from `⊤ : SimpleGraph (Fin 10)`. -/
def completeTenSubEdge : SimpleGraph (Fin 10) :=
  (⊤ : SimpleGraph (Fin 10)) \ SimpleGraph.edge 0 1

/-- Definitional expansion of `completeTenSubEdge`. -/
theorem completeTenSubEdge_def :
    completeTenSubEdge = (⊤ : SimpleGraph (Fin 10)) \ SimpleGraph.edge 0 1 := by rfl

/-- Adjacency characterization for `completeTenSubEdge`: two vertices of `Fin 10` are adjacent if
and only if they are distinct and do not form the deleted pair `{0, 1}`. -/
@[simp]
theorem completeTenSubEdge_adj (u v : Fin 10) :
    completeTenSubEdge.Adj u v ↔ u ≠ v ∧ ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) := by
  rw [completeTenSubEdge_def, sdiff_adj, top_adj, edge_adj]
  tauto

/-- Canonical decidable adjacency instance on `completeTenSubEdge`. -/
instance instDecidableRelCompleteTenSubEdge : DecidableRel completeTenSubEdge.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))
    (completeTenSubEdge_adj u v).symm

private lemma card_edgeFinset_congr {V : Type*} (G : SimpleGraph V)
    (inst₁ inst₂ : Fintype G.edgeSet) :
    #(@SimpleGraph.edgeFinset V G inst₁) = #(@SimpleGraph.edgeFinset V G inst₂) := by
  congr 2
  exact Subsingleton.elim inst₁ inst₂

private lemma degree_completeTenSubEdge_zero : completeTenSubEdge.degree 0 = 8 := by
  have h1 : (1 : Fin 10) ∈ (Finset.univ : Finset (Fin 10)).erase 0 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 1⟩
  have hnb : completeTenSubEdge.neighborFinset 0 = ((Finset.univ.erase 0).erase 1) := by
    ext x
    rw [completeTenSubEdge.mem_neighborFinset, completeTenSubEdge_adj,
      Finset.mem_erase, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    tauto
  rw [← completeTenSubEdge.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem h1,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]

private lemma degree_completeTenSubEdge_one : completeTenSubEdge.degree 1 = 8 := by
  have h0 : (0 : Fin 10) ∈ (Finset.univ : Finset (Fin 10)).erase 1 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 0⟩
  have hnb : completeTenSubEdge.neighborFinset 1 = ((Finset.univ.erase 1).erase 0) := by
    ext x
    rw [completeTenSubEdge.mem_neighborFinset, completeTenSubEdge_adj,
      Finset.mem_erase, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    tauto
  rw [← completeTenSubEdge.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem h0,
    Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, Fintype.card_fin]

private lemma degree_completeTenSubEdge_of_ne {u : Fin 10} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    completeTenSubEdge.degree u = 9 := by
  have hnb : completeTenSubEdge.neighborFinset u = Finset.univ.erase u := by
    ext x
    rw [completeTenSubEdge.mem_neighborFinset, completeTenSubEdge_adj, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    tauto
  rw [← completeTenSubEdge.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

private lemma sum_univ_fin_ten_split {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ u : Fin 10, f u = f 0 + (f 1 + ∑ u ∈ (Finset.univ.erase 0).erase 1, f u) := by
  have h1 : (1 : Fin 10) ∈ (Finset.univ : Finset (Fin 10)).erase 0 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 1⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0),
    ← Finset.add_sum_erase _ f h1]

private lemma card_erase_zero_one_fin_ten :
    #(((Finset.univ : Finset (Fin 10)).erase 0).erase 1) = 8 := by
  have h1 : (1 : Fin 10) ∈ (Finset.univ : Finset (Fin 10)).erase 0 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 1⟩
  rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, Fintype.card_fin]

private lemma minDegree_completeTenSubEdge : completeTenSubEdge.minDegree = 8 := by
  refine le_antisymm ?_ (completeTenSubEdge.le_minDegree_of_forall_le_degree 8 fun u ↦ ?_)
  · exact (completeTenSubEdge.minDegree_le_degree 0).trans_eq degree_completeTenSubEdge_zero
  · by_cases hu0 : u = 0
    · rw [hu0, degree_completeTenSubEdge_zero]
    · by_cases hu1 : u = 1
      · rw [hu1, degree_completeTenSubEdge_one]
      · rw [degree_completeTenSubEdge_of_ne hu0 hu1]; omega

private lemma maxDegree_completeTenSubEdge : completeTenSubEdge.maxDegree = 9 := by
  have hd2 : completeTenSubEdge.degree 2 = 9 :=
    degree_completeTenSubEdge_of_ne (by decide) (by decide)
  refine le_antisymm (completeTenSubEdge.maxDegree_le_of_forall_degree_le 9 fun u ↦ ?_)
    (hd2.symm.le.trans (completeTenSubEdge.degree_le_maxDegree 2))
  by_cases hu0 : u = 0
  · rw [hu0, degree_completeTenSubEdge_zero]; omega
  · by_cases hu1 : u = 1
    · rw [hu1, degree_completeTenSubEdge_one]; omega
    · rw [degree_completeTenSubEdge_of_ne hu0 hu1]

private lemma card_edgeFinset_completeTenSubEdge : #completeTenSubEdge.edgeFinset = 44 := by
  have hsum : ∑ u : Fin 10, completeTenSubEdge.degree u = 88 := by
    rw [sum_univ_fin_ten_split, degree_completeTenSubEdge_zero, degree_completeTenSubEdge_one]
    have hrest :
        ∑ u ∈ (Finset.univ.erase (0 : Fin 10)).erase 1, completeTenSubEdge.degree u = 72 := by
      calc ∑ u ∈ (Finset.univ.erase (0 : Fin 10)).erase 1, completeTenSubEdge.degree u
          = ∑ _u ∈ (Finset.univ.erase (0 : Fin 10)).erase 1, 9 := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hu1 := Finset.mem_erase.mp hu
            have hu0 := Finset.mem_erase.mp hu1.2
            exact degree_completeTenSubEdge_of_ne hu0.1 hu1.1
        _ = 72 := by rw [Finset.sum_const, card_erase_zero_one_fin_ten, smul_eq_mul]
    rw [hrest]
    rfl
  have htwice := completeTenSubEdge.sum_degrees_eq_twice_card_edges
  have hstd :
      #(@SimpleGraph.edgeFinset (Fin 10) completeTenSubEdge completeTenSubEdge.fintypeEdgeSet) =
        44 := by
    omega
  exact (card_edgeFinset_congr completeTenSubEdge _ completeTenSubEdge.fintypeEdgeSet).trans hstd

private lemma firstZagrebIndex_completeTenSubEdge :
    completeTenSubEdge.firstZagrebIndex = 776 := by
  rw [completeTenSubEdge.firstZagrebIndex_eq_sum_degree_sq, sum_univ_fin_ten_split,
    degree_completeTenSubEdge_zero, degree_completeTenSubEdge_one]
  have hrest :
      ∑ u ∈ (Finset.univ.erase (0 : Fin 10)).erase 1,
          (completeTenSubEdge.degree u : ℝ) ^ 2 = 8 * (9 : ℝ) ^ 2 := by
    calc ∑ u ∈ (Finset.univ.erase (0 : Fin 10)).erase 1, (completeTenSubEdge.degree u : ℝ) ^ 2
        = ∑ _u ∈ (Finset.univ.erase (0 : Fin 10)).erase 1, (9 : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hu1 := Finset.mem_erase.mp hu
          have hu0 := Finset.mem_erase.mp hu1.2
          rw [degree_completeTenSubEdge_of_ne hu0.1 hu1.1]
          norm_num
      _ = 8 * (9 : ℝ) ^ 2 := by
          rw [Finset.sum_const, card_erase_zero_one_fin_ten, nsmul_eq_mul]
          norm_num
  rw [hrest]
  norm_num

private lemma isVertexConnected_four_completeTenSubEdge :
    completeTenSubEdge.IsVertexConnected (4 : ℕ) := by
  rw [isVertexConnected_def]
  refine ⟨?_, fun u v ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide
  · rw [isVertexReachable_iff_exists_walk]
    intro S hS hu hv
    rcases eq_or_ne u v with rfl | hne
    · exact ⟨.nil, by simp [hu]⟩
    · by_cases hadj : completeTenSubEdge.Adj u v
      · exact ⟨hadj.toWalk, by simp [hu, hv]⟩
      · have hpair : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
          rw [completeTenSubEdge_adj] at hadj
          tauto
        have hS_fin : S.Finite := Set.toFinite S
        have hS_lt : #hS_fin.toFinset < 4 := by
          rw [hS_fin.encard_eq_coe_toFinset_card] at hS
          exact_mod_cast hS
        let W : Finset (Fin 10) := (Finset.univ.erase 0).erase 1
        have hW_card : #W = 8 := card_erase_zero_one_fin_ten
        obtain ⟨w, hwW, hwS_fin⟩ :=
          Finset.exists_mem_notMem_of_card_lt_card (show #hS_fin.toFinset < #W by omega)
        have hw1 := Finset.mem_erase.mp hwW
        have hw0 := Finset.mem_erase.mp hw1.2
        have hwS : w ∉ S := fun h ↦ hwS_fin (hS_fin.mem_toFinset.mpr h)
        have huw : completeTenSubEdge.Adj u w := by
          rw [completeTenSubEdge_adj]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hw0.1.symm, by have := hw1.1; tauto⟩
          · exact ⟨hw1.1.symm, by have := hw0.1; tauto⟩
        have hwv : completeTenSubEdge.Adj w v := by
          rw [completeTenSubEdge_adj]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hw1.1, by have := hw0.1; tauto⟩
          · exact ⟨hw0.1, by have := hw1.1; tauto⟩
        let p : completeTenSubEdge.Walk u v := Walk.cons huw (Walk.cons hwv .nil)
        refine ⟨p, fun x hx ↦ ?_⟩
        simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption

private lemma hasHamiltonianPath_completeTenSubEdge :
    completeTenSubEdge.HasHamiltonianPath := by
  have h02 : completeTenSubEdge.Adj 0 2 := (completeTenSubEdge_adj 0 2).mpr (by decide)
  have h21 : completeTenSubEdge.Adj 2 1 := (completeTenSubEdge_adj 2 1).mpr (by decide)
  have h13 : completeTenSubEdge.Adj 1 3 := (completeTenSubEdge_adj 1 3).mpr (by decide)
  have h34 : completeTenSubEdge.Adj 3 4 := (completeTenSubEdge_adj 3 4).mpr (by decide)
  have h45 : completeTenSubEdge.Adj 4 5 := (completeTenSubEdge_adj 4 5).mpr (by decide)
  have h56 : completeTenSubEdge.Adj 5 6 := (completeTenSubEdge_adj 5 6).mpr (by decide)
  have h67 : completeTenSubEdge.Adj 6 7 := (completeTenSubEdge_adj 6 7).mpr (by decide)
  have h78 : completeTenSubEdge.Adj 7 8 := (completeTenSubEdge_adj 7 8).mpr (by decide)
  have h89 : completeTenSubEdge.Adj 8 9 := (completeTenSubEdge_adj 8 9).mpr (by decide)
  let p : completeTenSubEdge.Walk 0 9 :=
    Walk.cons h02 (Walk.cons h21 (Walk.cons h13 (Walk.cons h34 (Walk.cons h45
      (Walk.cons h56 (Walk.cons h67 (Walk.cons h78 (Walk.cons h89 .nil))))))))
  have hp_supp : p.support = [0, 2, 1, 3, 4, 5, 6, 7, 8, 9] := rfl
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, hp_supp]
    decide
  have hp_len : p.length = Fintype.card (Fin 10) - 1 := by
    rw [Fintype.card_fin]
    rfl
  exact ⟨0, 9, p, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp_path, hp_len⟩⟩

/-- **Non-complete, non-$K_{4, 6}$ traceable witness on `Fin 10` ($K_{10} - e$) at `k = 4`**:
`completeTenSubEdge` has order `10 ≥ 9` (`4 + 2 < 10`), is $4$-vertex-connected (`δ = 8`,
`Δ = 9`, `e = 44`), strictly exceeds the traceable first Zagreb index lower bound at `k = 4`
(`687 < 776`), is neither complete nor isomorphic to `completeBipartiteGraph (Fin 4) (Fin 6)`,
and has a Hamiltonian path. -/
theorem completeTenSubEdge_traceableZagreb_example :
    completeTenSubEdge.IsVertexConnected (4 : ℕ) ∧
      Fintype.card (Fin 10) = 10 ∧
      9 ≤ Fintype.card (Fin 10) ∧
      4 + 2 < Fintype.card (Fin 10) ∧
      completeTenSubEdge.minDegree = 8 ∧
      completeTenSubEdge.maxDegree = 9 ∧
      #completeTenSubEdge.edgeFinset = 44 ∧
      completeTenSubEdge.firstZagrebIndex = 776 ∧
      ((Fintype.card (Fin 10) : ℝ) - (4 : ℝ) - 2) * (completeTenSubEdge.maxDegree : ℝ) ^ 2 +
          ((#completeTenSubEdge.edgeFinset : ℝ) *
            ((completeTenSubEdge.minDegree : ℝ) +
              (Fintype.card (Fin 10) : ℝ) - (4 : ℝ) - 2)) ^ 2 /
          (4 * (completeTenSubEdge.minDegree : ℝ) *
            ((Fintype.card (Fin 10) : ℝ) - (4 : ℝ) - 2) * ((4 : ℝ) + 2)) <
        completeTenSubEdge.firstZagrebIndex ∧
      ((Fintype.card (Fin 10) : ℝ) - (4 : ℝ) - 2) * (completeTenSubEdge.maxDegree : ℝ) ^ 2 +
          ((#completeTenSubEdge.edgeFinset : ℝ) *
            ((completeTenSubEdge.minDegree : ℝ) +
              (Fintype.card (Fin 10) : ℝ) - (4 : ℝ) - 2)) ^ 2 /
          (4 * (completeTenSubEdge.minDegree : ℝ) *
            ((Fintype.card (Fin 10) : ℝ) - (4 : ℝ) - 2) * ((4 : ℝ) + 2)) ≤
        completeTenSubEdge.firstZagrebIndex ∧
      completeTenSubEdge ≠ ⊤ ∧
      IsEmpty (completeTenSubEdge ≃g completeBipartiteGraph (Fin 4) (Fin 6)) ∧
      completeTenSubEdge.HasHamiltonianPath := by
  have hcard10 : Fintype.card (Fin 10) = 10 := Fintype.card_fin 10
  have hM_lt :
      ((Fintype.card (Fin 10) : ℝ) - (4 : ℝ) - 2) * (completeTenSubEdge.maxDegree : ℝ) ^ 2 +
          ((#completeTenSubEdge.edgeFinset : ℝ) *
            ((completeTenSubEdge.minDegree : ℝ) +
              (Fintype.card (Fin 10) : ℝ) - (4 : ℝ) - 2)) ^ 2 /
          (4 * (completeTenSubEdge.minDegree : ℝ) *
            ((Fintype.card (Fin 10) : ℝ) - (4 : ℝ) - 2) * ((4 : ℝ) + 2)) <
        completeTenSubEdge.firstZagrebIndex := by
    rw [firstZagrebIndex_completeTenSubEdge, minDegree_completeTenSubEdge,
      maxDegree_completeTenSubEdge, card_edgeFinset_completeTenSubEdge, hcard10]
    norm_num
  have hne_top : completeTenSubEdge ≠ ⊤ := by
    intro htop
    have hadj : completeTenSubEdge.Adj 0 1 := by
      rw [htop]
      decide
    rw [completeTenSubEdge_adj] at hadj
    exact absurd hadj (by decide)
  have hempty : IsEmpty (completeTenSubEdge ≃g completeBipartiteGraph (Fin 4) (Fin 6)) := by
    refine ⟨fun e ↦ ?_⟩
    obtain ⟨-, hedges_bip, -, -, -⟩ :=
      invariants_of_iso_completeBipartiteGraph (G := completeTenSubEdge)
        (by omega : 0 < 4) (by omega : 0 < 6) ⟨e⟩
    have hedges44 : #completeTenSubEdge.edgeFinset = 44 := card_edgeFinset_completeTenSubEdge
    omega
  exact ⟨isVertexConnected_four_completeTenSubEdge, hcard10, by omega, by omega,
    minDegree_completeTenSubEdge, maxDegree_completeTenSubEdge, card_edgeFinset_completeTenSubEdge,
    firstZagrebIndex_completeTenSubEdge, hM_lt, hM_lt.le, hne_top, hempty,
    hasHamiltonianPath_completeTenSubEdge⟩

end CompleteTenSubEdgeExample

end Papers.arxiv_2409_02593

end
