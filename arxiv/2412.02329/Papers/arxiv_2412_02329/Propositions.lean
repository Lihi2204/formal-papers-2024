module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Azogagh, Zelma Aubin Birba, Josée
   Desharnais, Sébastien Gambs, Marc-Olivier Killijian, Nadia Tawbi, "GRAND : Graph
   Reconstruction from potential partial Adjacency and Neighborhood Data", arXiv:2412.02329,
   https://arxiv.org/abs/2412.02329. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02329.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Topological Propositions 1–6 and Sharp Repairs (`arXiv:2412.02329`)

This module formalizes all six topological propositions of Section 3.3.1 together with the
inference rules underlying Algorithms 1–7 in
Section 4.1 of Azogagh et al., *"GRAND : Graph Reconstruction from potential partial Adjacency and
Neighborhood Data"* (`arXiv:2412.02329`).

## Main results

* **Proposition 1**: `sum_row_commonNeighborsMatrix_eq_sum_neighbor_degree`,
  non-characterization witness `exists_row_sum_matrix_not_commonNeighborsMatrix`, unique-subset
  recovery `unique_degree_combination_eq_neighborFinset`, counterexample
  `counterexample_degreeCombination_pruning_bound` to the literal `G²(v, v) > s - d` pruning bound
  (Section 4.1, line 435 & Algorithm 1 line 455), and sharp repair
  `not_adj_of_row_sum_sub_degree_add_one_lt_degree`.
* **Proposition 2**: `not_adj_of_card_knownNeighbors_eq_degree` (Eq. 3),
  `not_adj_of_card_commonKnownNeighbors_eq` (Eq. 4), and
  `not_adj_of_commonNeighborsMatrix_eq_zero` (Section 4.1, line 522).
* **Proposition 3**: `adj_of_missing_neighbors_eq_card_unknown` (Part 1),
  counterexample `counterexample_prop3_commonNeighborhood` to literal Part 2 (lines 340–346) on
  the connected star `K_{1,3}`, and three sharp repairs:
  `adj_of_commonNeighbors_eq_card_known_add_unknown` (matching Algorithm 5 line 607),
  `adj_of_missing_commonNeighbors_eq_card_unknown_of_subset`, and
  `adj_of_missing_commonNeighbors_eq_card_candidates`.
* **Proposition 4**: `card_triangles_on_edge_eq_commonNeighborsMatrix`,
  `commonNeighbor_pos_of_adj_of_mem_commonNeighbors`, and `adj_of_card_triangleCandidates_eq`.
* **Proposition 5**:
  `isCompleteBetween_of_complete_neighborhood_and_commonNeighbors`,
  `copy_completeBipartiteGraph_of_prop5`, sharpness witness
  `diamondGraph_biclique_not_induced_bipartite`, counterexample
  `counterexample_bicliqueAttack_else_branch` to Algorithm 7's literal `V \ Γ⋆(u)` else-branch
  (line 696), and sharp repair `not_adj_of_missing_degree_eq_missing_commonNeighbors`.
* **Proposition 6**: `commonNeighborGraph_not_connected_iff`
  (for arbitrary `[Nontrivial V]`, finite or infinite, reusing König's odd-walk characterization
  `SimpleGraph.isBipartite_iff_forall_walk_even` from `PaperLib.Combinatorics.SimpleGraph.OddGirth`)
  and `commonNeighborGraph_not_connected_iff_nontrivialBipartition`.
-/

public section

namespace Papers.arxiv_2412_02329

section Proposition1

variable {V : Type*} [Fintype V]

/-- **Proposition 1** (`\label{prop:1}`, Section 3.3.1, Eq. 2):
for every vertex `u` in a finite simple graph `G`, the sum of the `u`-th row of `G²` equals the
sum of the degrees of all neighbors of `u`:
`∑ v ∈ V, G²(u, v) = ∑ w ∈ Γ(u), |Γ(w)|`. -/
theorem sum_row_commonNeighborsMatrix_eq_sum_neighbor_degree
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∑ v : V, commonNeighborsMatrix G u v = ∑ w ∈ G.neighborFinset u, G.degree w := by
  classical
  have h1 : ∀ v : V, commonNeighborsMatrix G u v =
      ∑ w ∈ G.neighborFinset u, if w ∈ G.neighborFinset v then 1 else 0 := by
    intro v
    rw [commonNeighborsMatrix_apply, ← Finset.filter_mem_eq_inter, Finset.sum_boole, Nat.cast_id]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h2 : (∑ v : V, if w ∈ G.neighborFinset v then 1 else 0) =
      (Finset.univ.filter fun v : V ↦ G.Adj w v).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
  rw [h2, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

/-- Remark after Proposition 1 (line 308): the row-sum identity of Proposition 1 is not a complete
characterization of common neighbors matrices. For instance, the `3 × 3` identity matrix `I₃` has
diagonal `1` and row sum `1 = 1 · 1`, yet cannot be `G²` for any simple graph `G` on `Fin 3`
(since the sum of vertex degrees `3` would be odd). -/
theorem exists_row_sum_matrix_not_commonNeighborsMatrix :
    ∃ M : Matrix (Fin 3) (Fin 3) ℕ,
      M.IsSymm ∧
      (∀ u : Fin 3, ∃ S : Finset (Fin 3),
        u ∉ S ∧ S.card = M u u ∧ ∑ v : Fin 3, M u v = ∑ w ∈ S, M w w) ∧
      ∀ (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj], commonNeighborsMatrix G ≠ M := by
  refine ⟨1, Matrix.isSymm_one, ?_, ?_⟩
  · intro u
    obtain ⟨w, hw⟩ := exists_ne u
    refine ⟨{w}, by simp [hw.symm], ?_, ?_⟩
    · simp
    · simp [Matrix.one_apply]
  · intro G _ hEq
    have hsum : ∑ u : Fin 3, G.degree u = 3 := by
      have hdeg : ∀ u : Fin 3, G.degree u = 1 := fun u ↦ by
        have hdu := congrFun (congrFun hEq u) u
        simpa [commonNeighborsMatrix_diag] using hdu
      simp [hdeg]
    have heven : Even (∑ u : Fin 3, G.degree u) := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
      exact even_two_mul _
    rw [hsum] at heven
    rcases heven with ⟨k, hk⟩
    omega

/-- Unique-subset inference from Proposition 1 (Section 4.1, line 434):
if `S` is the unique subset of a candidate pool `cand` (containing `Γ(u)`) of size `deg(u)`
whose degree sum equals the `u`-th row sum of `G²`, then `S = Γ(u)`. -/
theorem unique_degree_combination_eq_neighborFinset
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} {cand S : Finset V}
    (hcand : G.neighborFinset u ⊆ cand)
    (huniq : ∀ C ⊆ cand, C.card = G.degree u →
      (∑ w ∈ C, G.degree w = ∑ v : V, commonNeighborsMatrix G u v) → C = S) :
    S = G.neighborFinset u :=
  (huniq (G.neighborFinset u) hcand (G.card_neighborFinset_eq_degree u)
    (sum_row_commonNeighborsMatrix_eq_sum_neighbor_degree G u).symm).symm

/-- Sharp degree bound for neighbors from Proposition 1 (repair of Section 4.1, line 435 and
Algorithm 1 line 455): every neighbor `v ∈ Γ(u)` satisfies
`deg(v) + deg(u) ≤ (∑ x, G²(u, x)) + 1`, i.e., `deg(v) ≤ s - d + 1`. -/
theorem degree_add_degree_le_row_sum_add_one
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    G.degree v + G.degree u ≤ (∑ x : V, commonNeighborsMatrix G u x) + 1 := by
  classical
  rw [sum_row_commonNeighborsMatrix_eq_sum_neighbor_degree]
  have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  have hsplit := Finset.add_sum_erase (G.neighborFinset u) (fun w ↦ G.degree w) hv_mem
  have hge1 : ∀ w ∈ (G.neighborFinset u).erase v, 1 ≤ G.degree w := by
    intro w hw
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_of_mem_erase hw)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset w u).mpr huw.symm⟩
  have hsum_erase : (G.neighborFinset u).card - 1 ≤
      ∑ w ∈ (G.neighborFinset u).erase v, G.degree w := by
    calc (G.neighborFinset u).card - 1
        = ((G.neighborFinset u).erase v).card := (Finset.card_erase_of_mem hv_mem).symm
      _ = ∑ _w ∈ (G.neighborFinset u).erase v, 1 := by simp
      _ ≤ ∑ w ∈ (G.neighborFinset u).erase v, G.degree w := Finset.sum_le_sum hge1
  have hpos : 1 ≤ (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hsum_erase hpos
  omega

/-- Sharp non-edge pruning rule from Proposition 1 (repair of Section 4.1, line 435 and Algorithm 1
line 455): if `deg(v) > (∑ x, G²(u, x)) - deg(u) + 1`, then `(u, v) ∉ E`. -/
theorem not_adj_of_row_sum_sub_degree_add_one_lt_degree
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hlt : (∑ x : V, commonNeighborsMatrix G u x) - G.degree u + 1 < G.degree v) :
    ¬ G.Adj u v := by
  intro huv
  have hbound := degree_add_degree_le_row_sum_add_one G huv
  have hge : G.degree u ≤ ∑ x : V, commonNeighborsMatrix G u x := by
    have hmem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
    have hle := Finset.single_le_sum (f := fun x ↦ commonNeighborsMatrix G u x)
      (fun _ _ ↦ Nat.zero_le _) hmem
    simpa [commonNeighborsMatrix_diag] using hle
  omega

/-- Counterexample to the literal pruning bound of Section 4.1 (line 435: `G²(v, v) > s - d`
implies `(u, v) ∉ E`) and Algorithm 1 (line 455: `candidate = {v | G²(v, v) < s - d}`):
in the connected path `P₃` (`0 - 1 - 2`), vertices `u = 0` and `v = 1` are adjacent, yet
`s = ∑ x, G²(0, x) = 2`, `d = G²(0, 0) = 1`, `s - d = 1`, and `G²(1, 1) = 2 > s - d`
(and even in `K₂`, `s = 1, d = 1, s - d = 0, G²(1, 1) = 1 > 0`). -/
theorem counterexample_degreeCombination_pruning_bound :
    path3Graph.Adj 0 1 ∧
    (∑ x : Fin 3, commonNeighborsMatrix path3Graph 0 x) -
      commonNeighborsMatrix path3Graph 0 0 < commonNeighborsMatrix path3Graph 1 1 ∧
    (⊤ : SimpleGraph (Fin 2)).Adj 0 1 ∧
    (∑ x : Fin 2, commonNeighborsMatrix (⊤ : SimpleGraph (Fin 2)) 0 x) -
      commonNeighborsMatrix (⊤ : SimpleGraph (Fin 2)) 0 0 <
        commonNeighborsMatrix (⊤ : SimpleGraph (Fin 2)) 1 1 := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · decide
  · decide

end Proposition1

section Proposition2

variable {V : Type*} [Fintype V]

/-- **Proposition 2, Part 1** (`\label{prop:2}`, Section 3.3.1, Eq. 3):
if `G⋆` is consistent with `G` and `|Γ⋆(u)| = |Γ(u)|`, then the neighborhood of `u` in `G⋆` is
complete: `∀ v ∈ V \ Γ⋆(u), (u, v) ∉ E`. -/
theorem not_adj_of_card_knownNeighbors_eq_degree
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (hcons : Gstar.Consistent G) {u : V}
    (hdeg : (Gstar.knownNeighbors u).card = G.degree u) :
    ∀ v : V, v ∉ Gstar.knownNeighbors u → ¬ G.Adj u v := by
  have heq : Gstar.knownNeighbors u = G.neighborFinset u :=
    Finset.eq_of_subset_of_card_le (hcons.knownNeighbors_subset u)
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg])
  intro v hv hadj
  exact hv (heq ▸ (G.mem_neighborFinset u v).mpr hadj)

/-- **Proposition 2, Part 2** (`\label{prop:2}`, Section 3.3.1, Eq. 4):
if `G⋆` is consistent with `G` and `|Γ⋆(u) ∩ Γ⋆(v)| = |Γ(u) ∩ Γ(v)|`, then the common
neighborhood of `u` and `v` is complete: `∀ w ∈ Γ⋆(u) \ Γ⋆(v), (w, v) ∉ E`. -/
theorem not_adj_of_card_commonKnownNeighbors_eq [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (hcons : Gstar.Consistent G) {u v : V}
    (hcard : (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v).card =
      commonNeighborsMatrix G u v) :
    ∀ w ∈ Gstar.knownNeighbors u \ Gstar.knownNeighbors v, ¬ G.Adj w v := by
  have heq : Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v =
      G.neighborFinset u ∩ G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le (hcons.commonKnownNeighbors_subset u v)
      (by rw [← commonNeighborsMatrix_apply, hcard])
  intro w hw hadj
  rw [Finset.mem_sdiff] at hw
  have hwu : w ∈ G.neighborFinset u := hcons.knownNeighbors_subset u hw.1
  have hwv : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadj.symm
  have hmem : w ∈ Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v :=
    heq ▸ Finset.mem_inter.mpr ⟨hwu, hwv⟩
  exact hw.2 (Finset.mem_inter.mp hmem).2

/-- Special case of Proposition 2, Part 2 (Section 4.1, line 522):
if `G²(u, v) = 0`, then no known neighbor `w ∈ Γ⋆(u)` is adjacent to `v` in `G`. -/
theorem not_adj_of_commonNeighborsMatrix_eq_zero
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (hcons : Gstar.Consistent G) {u v : V}
    (hzero : commonNeighborsMatrix G u v = 0) :
    ∀ w ∈ Gstar.knownNeighbors u, ¬ G.Adj w v := by
  classical
  have hcard : (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v).card = 0 := by
    have hle := hcons.card_commonKnownNeighbors_le u v
    omega
  intro w hw
  have hnotv : w ∉ Gstar.knownNeighbors v := fun hwv ↦ by
    have hpos : 0 < (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v).card :=
      Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw, hwv⟩⟩
    omega
  exact not_adj_of_card_commonKnownNeighbors_eq hcons (hcard.trans hzero.symm) w
    (Finset.mem_sdiff.mpr ⟨hw, hnotv⟩)

end Proposition2

section Proposition3

variable {V : Type*} [Fintype V]

/-- **Proposition 3, Part 1** (`\label{prop:3}`, Section 3.3.1, lines 333–338):
if `G⋆` is consistent with `G`, `u` is missing `k` neighbors (`|Γ(u)| - |Γ⋆(u)| = k`), and there
are exactly `k` vertices `w` with `G⋆(u, w) = ?`, then all `k` unknown edges `(u, w)` exist in
`G`. -/
theorem adj_of_missing_neighbors_eq_card_unknown
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (hcons : Gstar.Consistent G) {u : V} {k : ℕ}
    (hmiss : G.degree u - (Gstar.knownNeighbors u).card = k)
    (hunk : (Gstar.unknownNeighbors u).card = k) :
    ∀ w ∈ Gstar.unknownNeighbors u, G.Adj u w := by
  classical
  have hsub : G.neighborFinset u \ Gstar.knownNeighbors u ⊆ Gstar.unknownNeighbors u := by
    intro w hw
    rw [Finset.mem_sdiff] at hw
    have hunion := hcons.neighborFinset_subset_known_union_unknown u hw.1
    rcases Finset.mem_union.mp hunion with hk | hu
    · exact absurd hk hw.2
    · exact hu
  have hcard_sdiff : (G.neighborFinset u \ Gstar.knownNeighbors u).card = k := by
    rw [Finset.card_sdiff_of_subset (hcons.knownNeighbors_subset u),
      SimpleGraph.card_neighborFinset_eq_degree, hmiss]
  have heq : G.neighborFinset u \ Gstar.knownNeighbors u = Gstar.unknownNeighbors u :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_sdiff, hunk])
  intro w hw
  rw [← heq, Finset.mem_sdiff] at hw
  exact (G.mem_neighborFinset u w).mp hw.1

/-- Connected star graph `K_{1,3}` on `Fin 4` (hub `2`, leaves `0, 1, 3`), used as the
counterexample graph for Proposition 3, Part 2. -/
private def starK13Graph : SimpleGraph (Fin 4) where
  Adj u v := (u = 2 ∧ v ≠ 2) ∨ (v = 2 ∧ u ≠ 2)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

private instance instDecidableRelStarK13Adj : DecidableRel starK13Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 2 ∧ v ≠ 2) ∨ (v = 2 ∧ u ≠ 2)))

/-- Partial reconstruction of `K_{1,3}` where `(0, 2)` and `(2, 3)` are known `present`,
`(1, 2)` and `(0, 3)` are `unknown`, and all other pairs are `absent`. -/
private def starK13Partial : PartialGraph (Fin 4) where
  entry u v :=
    if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then .present
    else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then .unknown
    else .absent
  symm u v := by fin_cases u <;> fin_cases v <;> decide
  loopless u := by fin_cases u <;> decide

/-- Counterexample disproving the literal statement of **Proposition 3, Part 2**
(`\label{prop:3}`, Section 3.3.1, lines 340–346, and prose line 593):
on the connected star `K_{1,3}` with consistent partial reconstruction `starK13Partial`,
vertices `u = 0` and `v = 1` are missing `k = 1` common neighbor (`2`, which has `G⋆(0, 2) = 1`
and `G⋆(1, 2) = ?`), and `u = 0` has exactly `k = 1` unknown edge (`w = 3`, with `w ≠ 0, 1`),
yet neither `(0, 3)` nor `(1, 3)` is an edge of `K_{1,3}`. -/
theorem counterexample_prop3_commonNeighborhood :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (Gstar : PartialGraph (Fin 4))
      (u v w : Fin 4) (k : ℕ),
      G.Connected ∧
      Gstar.Consistent G ∧
      u ≠ v ∧ w ≠ u ∧ w ≠ v ∧
      commonNeighborsMatrix G u v - (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v).card = k ∧
      (Gstar.unknownNeighbors u).card = k ∧
      w ∈ Gstar.unknownNeighbors u ∧
      ¬ G.Adj u w ∧ ¬ G.Adj v w := by
  refine ⟨starK13Graph, inferInstance, starK13Partial, 0, 1, 3, 1, ?_, ?_,
    by decide, by decide, by decide, ?_, ?_, ?_, by decide, by decide⟩
  · refine ⟨fun a b ↦ ?_⟩
    have h2 : ∀ x : Fin 4, starK13Graph.Reachable 2 x := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Adj.reachable (by decide : starK13Graph.Adj 2 0)
      · exact SimpleGraph.Adj.reachable (by decide : starK13Graph.Adj 2 1)
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by decide : starK13Graph.Adj 2 3)
    exact (h2 a).symm.trans (h2 b)
  · rw [PartialGraph.consistent_iff]
    constructor <;> intro a b h <;> fin_cases a <;> fin_cases b <;>
      simp [starK13Partial, starK13Graph] at h ⊢
  · decide
  · decide
  · decide

/-- **Sharp Repair A of Proposition 3, Part 2** (matching the exact condition implemented in
Algorithm 5, `NeighborCompletionAttack`, line 607):
if `G⋆` is consistent with `G` and `G²(u, v) = |Γ⋆(u)| + |U_?(u)|`, then every `w ∈ Γ⋆(u) ∪ U_?(u)`
(and in particular every `w ∈ U_?(u)`) is a common neighbor of `u` and `v` in `G`. -/
theorem adj_of_commonNeighbors_eq_card_known_add_unknown [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (hcons : Gstar.Consistent G) {u v : V}
    (heq : commonNeighborsMatrix G u v =
      (Gstar.knownNeighbors u).card + (Gstar.unknownNeighbors u).card) :
    ∀ w ∈ Gstar.knownNeighbors u ∪ Gstar.unknownNeighbors u, G.Adj u w ∧ G.Adj v w := by
  have hsub : G.neighborFinset u ∩ G.neighborFinset v ⊆
      Gstar.knownNeighbors u ∪ Gstar.unknownNeighbors u :=
    Finset.inter_subset_left.trans (hcons.neighborFinset_subset_known_union_unknown u)
  have hcard_union : (Gstar.knownNeighbors u ∪ Gstar.unknownNeighbors u).card =
      (Gstar.knownNeighbors u).card + (Gstar.unknownNeighbors u).card :=
    Finset.card_union_of_disjoint (Gstar.disjoint_knownNeighbors_unknownNeighbors u)
  have hset : G.neighborFinset u ∩ G.neighborFinset v =
      Gstar.knownNeighbors u ∪ Gstar.unknownNeighbors u :=
    Finset.eq_of_subset_of_card_le hsub (by rw [← commonNeighborsMatrix_apply, hcard_union, heq])
  intro w hw
  rw [← hset, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
    SimpleGraph.mem_neighborFinset] at hw
  exact hw

/-- **Sharp Repair B of Proposition 3, Part 2** (adding the missing hypothesis `Γ⋆(u) ⊆ Γ⋆(v)`):
when all currently known neighbors of `u` are also known neighbors of `v`, literal Proposition 3,
Part 2 holds verbatim. -/
theorem adj_of_missing_commonNeighbors_eq_card_unknown_of_subset [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (hcons : Gstar.Consistent G) {u v : V} {k : ℕ}
    (hsub : Gstar.knownNeighbors u ⊆ Gstar.knownNeighbors v)
    (hmiss : commonNeighborsMatrix G u v -
      (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v).card = k)
    (hunk : (Gstar.unknownNeighbors u).card = k) :
    ∀ w ∈ Gstar.unknownNeighbors u, G.Adj u w ∧ G.Adj v w := by
  have hinter : Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v = Gstar.knownNeighbors u :=
    Finset.inter_eq_left.mpr hsub
  have hle : (Gstar.knownNeighbors u).card ≤ commonNeighborsMatrix G u v := by
    rw [← hinter]
    exact hcons.card_commonKnownNeighbors_le u v
  have heq : commonNeighborsMatrix G u v =
      (Gstar.knownNeighbors u).card + (Gstar.unknownNeighbors u).card := by
    rw [hinter] at hmiss
    omega
  intro w hw
  exact adj_of_commonNeighbors_eq_card_known_add_unknown hcons heq w (Finset.mem_union_right _ hw)

/-- The exact set of candidate vertices for a missing common neighbor of `u` and `v` in `G⋆`:
vertices `w` where neither `(u, w)` nor `(v, w)` is known `absent`, and not both are already known
`present`. -/
@[expose] def missingCommonNeighborCandidates (Gstar : PartialGraph V) (u v : V) : Finset V :=
  Finset.univ.filter fun w ↦
    Gstar.entry u w ≠ .absent ∧ Gstar.entry v w ≠ .absent ∧
      ¬ (Gstar.entry u w = .present ∧ Gstar.entry v w = .present)

/-- **Sharp Repair C of Proposition 3, Part 2** (exact missing-common-neighbor candidate set):
if `u` and `v` are missing `k` common neighbors and `missingCommonNeighborCandidates Gstar u v`
has size `k`, then every candidate `w` is a common neighbor of `u` and `v` in `G`. -/
theorem adj_of_missing_commonNeighbors_eq_card_candidates [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (hcons : Gstar.Consistent G) {u v : V} {k : ℕ}
    (hmiss : commonNeighborsMatrix G u v -
      (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v).card = k)
    (hcand : (missingCommonNeighborCandidates Gstar u v).card = k) :
    ∀ w ∈ missingCommonNeighborCandidates Gstar u v, G.Adj u w ∧ G.Adj v w := by
  have hsub : (G.neighborFinset u ∩ G.neighborFinset v) \
      (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v) ⊆
        missingCommonNeighborCandidates Gstar u v := by
    intro w hw
    rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      SimpleGraph.mem_neighborFinset, Finset.mem_inter, PartialGraph.mem_knownNeighbors,
      PartialGraph.mem_knownNeighbors] at hw
    rw [missingCommonNeighborCandidates, Finset.mem_filter]
    refine ⟨Finset.mem_univ w, fun h ↦ hcons.not_adj_of_absent h hw.1.1,
      fun h ↦ hcons.not_adj_of_absent h hw.1.2, hw.2⟩
  have hcard_sdiff : ((G.neighborFinset u ∩ G.neighborFinset v) \
      (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v)).card = k := by
    rw [Finset.card_sdiff_of_subset (hcons.commonKnownNeighbors_subset u v),
      ← commonNeighborsMatrix_apply, hmiss]
  have heq : (G.neighborFinset u ∩ G.neighborFinset v) \
      (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v) =
        missingCommonNeighborCandidates Gstar u v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_sdiff, hcand])
  intro w hw
  rw [← heq, Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
    SimpleGraph.mem_neighborFinset] at hw
  exact hw.1

end Proposition3

section Proposition4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Proposition 4** (`\label{prop:triangle}`, Section 3.3.1, lines 352–362):
if `G⋆` is consistent with `G`, `(u, v) ∈ E⋆₁` (`G⋆(u, v) = 1`), and `G²(u, v) > 0`, then:
1. `u` and `v` lie in exactly `k = G²(u, v)` triangles `{u, v, w}` of `G`;
2. every common neighbor `w ∈ Γ(u) ∩ Γ(v)` forms a triangle with `u, v` and satisfies
   `w ≠ u`, `w ≠ v`, `G²(u, w) > 0`, and `G²(v, w) > 0`. -/
theorem prop4_triangles
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (hcons : Gstar.Consistent G) {u v : V}
    (huv_known : Gstar.entry u v = .present)
    (hpos : 0 < commonNeighborsMatrix G u v) :
    (Finset.univ.filter fun w : V ↦ G.Adj u w ∧ G.Adj v w).card = commonNeighborsMatrix G u v ∧
    0 < (Finset.univ.filter fun w : V ↦ G.Adj u w ∧ G.Adj v w).card ∧
    ∀ w ∈ G.neighborFinset u ∩ G.neighborFinset v,
      u ≠ v ∧ w ≠ u ∧ w ≠ v ∧ G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧
      0 < commonNeighborsMatrix G u w ∧ 0 < commonNeighborsMatrix G v w := by
  have huv : G.Adj u v := hcons.adj_of_present huv_known
  have hfilt : (Finset.univ.filter fun w : V ↦ G.Adj u w ∧ G.Adj v w) =
      G.neighborFinset u ∩ G.neighborFinset v := by
    ext w
    simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  have hcard : (Finset.univ.filter fun w : V ↦ G.Adj u w ∧ G.Adj v w).card =
      commonNeighborsMatrix G u v := by
    rw [hfilt, commonNeighborsMatrix_apply]
  refine ⟨hcard, hcard ▸ hpos, fun w hw ↦ ?_⟩
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
  refine ⟨huv.ne, hw.1.ne', hw.2.ne', huv, hw.1, hw.2, ?_, ?_⟩
  · rw [commonNeighborsMatrix_apply, Finset.card_pos]
    exact ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv,
      (G.mem_neighborFinset w v).mpr hw.2.symm⟩⟩
  · rw [commonNeighborsMatrix_apply, Finset.card_pos]
    exact ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm,
      (G.mem_neighborFinset w u).mpr hw.1.symm⟩⟩

/-- Candidate triangle third-vertices for a known edge `(u, v)` in Algorithm 6
(`TriangleAttack`, lines 640–644): `{w | w ≠ u ∧ w ≠ v ∧ M(u, w) > 0 ∧ M(v, w) > 0}`. -/
@[expose] def triangleCandidates (M : Matrix V V ℕ) (u v : V) : Finset V :=
  Finset.univ.filter fun w ↦ w ≠ u ∧ w ≠ v ∧ 0 < M u w ∧ 0 < M v w

/-- Soundness of Algorithm 6 (`TriangleAttack`, lines 645–650):
if `G⋆` is consistent with `G`, `G⋆(u, v) = 1`, and `|S| = G²(u, v)` where
`S = triangleCandidates (commonNeighborsMatrix G) u v`, then every `w ∈ S` is adjacent to both
`u` and `v` in `G`. -/
theorem adj_of_card_triangleCandidates_eq
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (hcons : Gstar.Consistent G) {u v : V}
    (huv_known : Gstar.entry u v = .present)
    (hcard : (triangleCandidates (commonNeighborsMatrix G) u v).card =
      commonNeighborsMatrix G u v) :
    ∀ w ∈ triangleCandidates (commonNeighborsMatrix G) u v, G.Adj u w ∧ G.Adj v w := by
  have huv : G.Adj u v := hcons.adj_of_present huv_known
  have hsub : G.neighborFinset u ∩ G.neighborFinset v ⊆
      triangleCandidates (commonNeighborsMatrix G) u v := by
    intro w hw
    have hpos : 0 < commonNeighborsMatrix G u v := by
      rw [commonNeighborsMatrix_apply]
      exact Finset.card_pos.mpr ⟨w, hw⟩
    have hprop := (prop4_triangles hcons huv_known hpos).2.2 w hw
    rw [triangleCandidates, Finset.mem_filter]
    exact ⟨Finset.mem_univ w, hprop.2.1, hprop.2.2.1, hprop.2.2.2.2.2.2.1, hprop.2.2.2.2.2.2.2⟩
  have heq : G.neighborFinset u ∩ G.neighborFinset v =
      triangleCandidates (commonNeighborsMatrix G) u v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [← commonNeighborsMatrix_apply, hcard])
  intro w hw
  rw [← heq, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
  exact hw

end Proposition4

section Proposition5

variable {V : Type*} [Fintype V]

/-- **Proposition 5** (`\label{prop:rectangle}`, Section 3.3.1, lines 366–374):
if `u₁` has neighborhood `Γ(u₁) = W` (of size `q`), and every `u ∈ U` shares `q` common neighbors
with `u₁`, then `U` and `W` are disjoint and form a complete bipartite subgraph (bi-clique) in `G`:
`G.IsCompleteBetween (U : Set V) (W : Set V)`. (See `adj_of_biclique_branch` for the partial-graph
correspondence using `Gstar.Consistent G` and `|Γ⋆(u₁)| = G²(u₁, u₁)`.) -/
theorem isCompleteBetween_of_complete_neighborhood_and_commonNeighbors
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {U W : Finset V} {u₁ : V}
    (hcomplete : G.neighborFinset u₁ = W)
    (hcommon : ∀ u ∈ U, commonNeighborsMatrix G u u₁ = W.card) :
    G.IsCompleteBetween (U : Set V) (W : Set V) ∧ Disjoint U W := by
  classical
  have hcomp : G.IsCompleteBetween (U : Set V) (W : Set V) := by
    intro u hu w hw
    have hsub : G.neighborFinset u ∩ G.neighborFinset u₁ ⊆ W := by
      rw [← hcomplete]
      exact Finset.inter_subset_right
    have heq : G.neighborFinset u ∩ G.neighborFinset u₁ = W :=
      Finset.eq_of_subset_of_card_le hsub (by rw [← commonNeighborsMatrix_apply, hcommon u hu])
    have hw_inter : w ∈ G.neighborFinset u ∩ G.neighborFinset u₁ := heq ▸ hw
    exact (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw_inter).1
  refine ⟨hcomp, ?_⟩
  rw [Finset.disjoint_left]
  intro x hxU hxW
  exact G.loopless.irrefl x (hcomp hxU hxW)

/-- Explicit subgraph copy `K_{|U|, |W|} ⊑ G` yielded by Proposition 5 via Mathlib's
`SimpleGraph.Copy.completeBipartiteGraph`. -/
noncomputable def copy_completeBipartiteGraph_of_prop5
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {U W : Finset V} {u₁ : V}
    (hcomplete : G.neighborFinset u₁ = W)
    (hcommon : ∀ u ∈ U, commonNeighborsMatrix G u u₁ = W.card) :
    SimpleGraph.Copy (completeBipartiteGraph (Fin U.card) (Fin W.card)) G :=
  SimpleGraph.Copy.completeBipartiteGraph U W (by simp) (by simp)
    (isCompleteBetween_of_complete_neighborhood_and_commonNeighbors hcomplete hcommon).1

/-- The diamond graph (`K₄` minus edge `(0, 1)`) on `Fin 4`. -/
private def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))))

/-- Sharpness witness for Proposition 5: in the diamond graph (`K₄` minus edge `(0, 1)`),
`U = {0, 1}` and `W = {2, 3}` satisfy all hypotheses of Proposition 5 and form a complete
bipartite subgraph `K_{2,2}`, while edge `(2, 3)` exists inside `W` (so the induced subgraph on
`U ∪ W` is not bipartite). -/
theorem diamondGraph_biclique_not_induced_bipartite :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (U W : Finset (Fin 4)),
      G.neighborFinset 0 = W ∧
      (∀ u ∈ U, commonNeighborsMatrix G u 0 = W.card) ∧
      G.IsCompleteBetween (U : Set (Fin 4)) (W : Set (Fin 4)) ∧
      ∃ w₁ ∈ W, ∃ w₂ ∈ W, G.Adj w₁ w₂ := by
  refine ⟨diamondGraph, inferInstance, {0, 1}, {2, 3}, ?_, ?_, ?_,
    2, by decide, 3, by decide, by decide⟩
  · decide
  · intro u hu
    fin_cases u <;> simp at hu <;> decide
  · intro u hu w hw
    fin_cases u <;> fin_cases w <;> simp at hu hw <;> decide

/-- Soundness of the `if`-branch of Algorithm 7 (`BicliqueAttack`, lines 683–689):
if `G⋆` is consistent with `G`, `|Γ⋆(u)| = G²(u, u)`, and `G²(u, v) = G²(u, u)`, then every
`w ∈ Γ⋆(u)` is adjacent to `v` in `G`. -/
theorem adj_of_biclique_branch
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (hcons : Gstar.Consistent G) {u v : V}
    (hdeg_u : (Gstar.knownNeighbors u).card = commonNeighborsMatrix G u u)
    (hcommon : commonNeighborsMatrix G u v = commonNeighborsMatrix G u u) :
    ∀ w ∈ Gstar.knownNeighbors u, G.Adj v w := by
  classical
  rw [commonNeighborsMatrix_diag] at hdeg_u hcommon
  have hNu : Gstar.knownNeighbors u = G.neighborFinset u :=
    Finset.eq_of_subset_of_card_le (hcons.knownNeighbors_subset u)
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_u])
  have hsub : G.neighborFinset v ∩ G.neighborFinset u ⊆ G.neighborFinset u :=
    Finset.inter_subset_right
  have heq : G.neighborFinset v ∩ G.neighborFinset u = G.neighborFinset u :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [← commonNeighborsMatrix_apply, commonNeighborsMatrix_symm, hcommon,
        SimpleGraph.card_neighborFinset_eq_degree])
  intro w hw
  rw [hNu, ← heq, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
  exact hw.1

/-- **Sharp repair of Algorithm 7's `else`-branch** (`BicliqueAttack`, lines 691–699, and prose
line 667): if `G⋆` is consistent with `G`, `|Γ⋆(u)| = G²(u, u)`, and the missing degree of `v`
equals the missing common-neighbor count between `u` and `v`, then every vertex `w` outside
`Γ⋆(u) ∪ Γ⋆(v)` is non-adjacent to `v` in `G`. -/
theorem not_adj_of_missing_degree_eq_missing_commonNeighbors [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (hcons : Gstar.Consistent G) {u v : V}
    (hdeg_u : (Gstar.knownNeighbors u).card = commonNeighborsMatrix G u u)
    (hmiss : G.degree v - (Gstar.knownNeighbors v).card =
      commonNeighborsMatrix G u v - (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v).card) :
    ∀ w : V, w ∉ Gstar.knownNeighbors u → w ∉ Gstar.knownNeighbors v → ¬ G.Adj v w := by
  rw [commonNeighborsMatrix_diag] at hdeg_u
  have hNu : Gstar.knownNeighbors u = G.neighborFinset u :=
    Finset.eq_of_subset_of_card_le (hcons.knownNeighbors_subset u)
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_u])
  have hsub : (G.neighborFinset u ∩ G.neighborFinset v) \
      (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v) ⊆
        G.neighborFinset v \ Gstar.knownNeighbors v := by
    intro w hw
    rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_inter] at hw
    rw [Finset.mem_sdiff]
    refine ⟨hw.1.2, fun hwv ↦ hw.2 ⟨hNu ▸ hw.1.1, hwv⟩⟩
  have hcard_left : ((G.neighborFinset u ∩ G.neighborFinset v) \
      (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v)).card =
      commonNeighborsMatrix G u v - (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v).card := by
    rw [Finset.card_sdiff_of_subset (hcons.commonKnownNeighbors_subset u v),
      ← commonNeighborsMatrix_apply]
  have hcard_right : (G.neighborFinset v \ Gstar.knownNeighbors v).card =
      G.degree v - (Gstar.knownNeighbors v).card := by
    rw [Finset.card_sdiff_of_subset (hcons.knownNeighbors_subset v),
      SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (G.neighborFinset u ∩ G.neighborFinset v) \
      (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v) =
        G.neighborFinset v \ Gstar.knownNeighbors v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_left, hcard_right, hmiss])
  intro w hwu hwv hadj
  have hmem : w ∈ G.neighborFinset v \ Gstar.knownNeighbors v :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).mpr hadj, hwv⟩
  rw [← heq, Finset.mem_sdiff, Finset.mem_inter] at hmem
  exact hwu (hNu ▸ hmem.1.1)

/-- 5-vertex connected tree on `Fin 5` with edges `(0, 1), (0, 2), (3, 1), (3, 4)`, used as the
counterexample to Algorithm 7's literal `V \ Γ⋆(u)` else-branch. -/
private def tree5Graph : SimpleGraph (Fin 5) where
  Adj a b :=
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
    (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨
    (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

private instance instDecidableRelTree5Adj : DecidableRel tree5Graph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
    (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨
    (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)))

private def tree5Partial : PartialGraph (Fin 5) where
  entry a b :=
    if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
       (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
       (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) then .present
    else if (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3) then .unknown
    else .absent
  symm a b := by fin_cases a <;> fin_cases b <;> decide
  loopless a := by fin_cases a <;> decide

/-- Counterexample disproving the literal `else`-branch of **Algorithm 7** (`BicliqueAttack`,
lines 691–699, and prose line 667): on the connected 5-vertex tree `tree5Graph` with consistent
`tree5Partial`, vertex `u = 0` has completely known neighborhood `Γ⋆(0) = {1, 2} = Γ(0)`,
vertex `v = 3` satisfies `G²(0, 3) = 1 ≠ 2 = G²(0, 0)` and
`m_G = 2 - 1 = 1 = 1 - 0 = m_{G²}`, yet `w = 4 ∈ V \ Γ⋆(0)` IS adjacent to `v = 3` in `G`
(it is already in `Γ⋆(3)`), so setting `G⋆(v, w) ← 0` for all `w ∈ V \ Γ⋆(u)` overwrites a true
edge with `0`. -/
theorem counterexample_bicliqueAttack_else_branch :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (Gstar : PartialGraph (Fin 5))
      (u v w : Fin 5),
      G.Connected ∧
      Gstar.Consistent G ∧
      (Gstar.knownNeighbors u).card = commonNeighborsMatrix G u u ∧
      commonNeighborsMatrix G u v ≠ commonNeighborsMatrix G u u ∧
      G.degree v - (Gstar.knownNeighbors v).card =
        commonNeighborsMatrix G u v - (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v).card ∧
      w ∉ Gstar.knownNeighbors u ∧
      G.Adj v w := by
  refine ⟨tree5Graph, inferInstance, tree5Partial, 0, 3, 4, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · refine ⟨fun a b ↦ ?_⟩
    have h1 : ∀ x : Fin 5, tree5Graph.Reachable 1 x := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Adj.reachable (by decide : tree5Graph.Adj 1 0)
      · exact SimpleGraph.Reachable.refl _
      · exact (SimpleGraph.Adj.reachable (by decide : tree5Graph.Adj 1 0)).trans
          (SimpleGraph.Adj.reachable (by decide : tree5Graph.Adj 0 2))
      · exact SimpleGraph.Adj.reachable (by decide : tree5Graph.Adj 1 3)
      · exact (SimpleGraph.Adj.reachable (by decide : tree5Graph.Adj 1 3)).trans
          (SimpleGraph.Adj.reachable (by decide : tree5Graph.Adj 3 4))
    exact (h1 a).symm.trans (h1 b)
  · rw [PartialGraph.consistent_iff]
    constructor <;> intro a b h <;> fin_cases a <;> fin_cases b <;>
      simp [tree5Partial, tree5Graph] at h ⊢
  · decide
  · decide
  · decide
  · decide

end Proposition5

section Proposition6

variable {V : Type*}

/-- Helper: every walk in `commonNeighborGraph G` lifts to an even-length walk in `G`. -/
private theorem exists_even_walk_of_commonNeighborGraph_walk {G : SimpleGraph V} {u v : V}
    (p : (commonNeighborGraph G).Walk u v) :
    ∃ q : G.Walk u v, Even q.length := by
  induction p with
  | nil => exact ⟨.nil, ⟨0, rfl⟩⟩
  | @cons a b c hab _ ih =>
    obtain ⟨_, m, ham, hmb⟩ := hab
    obtain ⟨q, hq⟩ := ih
    refine ⟨SimpleGraph.Walk.cons ham (SimpleGraph.Walk.cons hmb q), ?_⟩
    simpa [SimpleGraph.Walk.length_cons, Nat.add_assoc] using hq.add even_two

/-- Helper: every even-length walk in `G` projects to reachability in `commonNeighborGraph G`. -/
private theorem commonNeighborGraph_reachable_of_even_walk {G : SimpleGraph V} {u v : V}
    (q : G.Walk u v) (heven : Even q.length) :
    (commonNeighborGraph G).Reachable u v := by
  match q with
  | .nil => exact SimpleGraph.Reachable.refl _
  | .cons _ .nil =>
    simp [SimpleGraph.Walk.length_cons] at heven
  | .cons (v := b) (w := c) hab (.cons (v := d) hbd q'') =>
    have hlen : Even q''.length := by
      simp only [SimpleGraph.Walk.length_cons] at heven
      rcases heven with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    have hreach_dc : (commonNeighborGraph G).Reachable d c :=
      commonNeighborGraph_reachable_of_even_walk q'' hlen
    by_cases had : u = d
    · subst had; exact hreach_dc
    · have hadj : (commonNeighborGraph G).Adj u d := ⟨had, b, hab, hbd⟩
      exact hadj.reachable.trans hreach_dc
termination_by q.length
decreasing_by
  simp [SimpleGraph.Walk.length_cons]

/-- Helper: in a bipartite graph with bipartition `(s, t)`, even-length walks preserve the side
of the bipartition while odd-length walks switch sides. -/
private theorem isBipartiteWith_walk_parity {G : SimpleGraph V} {s t : Set V}
    (hst : G.IsBipartiteWith s t) {x y : V} (r : G.Walk x y) :
    (Even r.length → (x ∈ s → y ∈ s) ∧ (x ∈ t → y ∈ t)) ∧
    (Odd r.length → (x ∈ s → y ∈ t) ∧ (x ∈ t → y ∈ s)) := by
  induction r with
  | nil =>
    exact ⟨fun _ ↦ ⟨id, id⟩, fun h ↦ absurd h (by simp)⟩
  | @cons x₁ x₂ x₃ h₁₂ r' ih =>
    constructor
    · intro heven
      have hodd : Odd r'.length := by
        simp only [SimpleGraph.Walk.length_cons] at heven
        rcases heven with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      exact ⟨fun hx₁ ↦ (ih.2 hodd).2 (hst.mem_of_mem_adj hx₁ h₁₂),
        fun hx₁ ↦ (ih.2 hodd).1 (hst.mem_of_mem_adj' hx₁ h₁₂.symm)⟩
    · intro hodd
      have heven : Even r'.length := by
        simp only [SimpleGraph.Walk.length_cons] at hodd
        rcases hodd with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      exact ⟨fun hx₁ ↦ (ih.1 heven).2 (hst.mem_of_mem_adj hx₁ h₁₂),
        fun hx₁ ↦ (ih.1 heven).1 (hst.mem_of_mem_adj' hx₁ h₁₂.symm)⟩

/-- **Proposition 6** (`\label{prop:disconnectedness}`, Section 3.3.1, lines 380–383):
for any simple graph `G` on a vertex set `V` with at least two vertices (`[Nontrivial V]`,
finite or infinite), the common-neighbor support graph `G²` (`commonNeighborGraph G`) is
disconnected if and only if `G` is either disconnected or bipartite. -/
theorem commonNeighborGraph_not_connected_iff [Nontrivial V] (G : SimpleGraph V) :
    ¬ (commonNeighborGraph G).Connected ↔ ¬ G.Connected ∨ G.IsBipartite := by
  constructor
  · intro hnotconn
    by_cases hGconn : G.Connected
    · right
      rw [SimpleGraph.isBipartite_iff_forall_walk_even]
      by_contra hnotbip
      push Not at hnotbip
      obtain ⟨x₀, c, hodd⟩ := hnotbip
      apply hnotconn
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨p⟩ := hGconn u v
      by_cases hp : Even p.length
      · exact commonNeighborGraph_reachable_of_even_walk p hp
      · obtain ⟨q⟩ := hGconn u x₀
        let w : G.Walk u v := (q.append c).append (q.reverse.append p)
        have hw_even : Even w.length := by
          have hlen : w.length = q.length + c.length + (q.length + p.length) := by
            simp [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          rw [hlen]
          have hp_odd : Odd p.length := Nat.not_even_iff_odd.mp hp
          rcases hodd with ⟨a, ha⟩
          rcases hp_odd with ⟨b, hb⟩
          exact ⟨q.length + a + b + 1, by omega⟩
        exact commonNeighborGraph_reachable_of_even_walk w hw_even
    · exact Or.inl hGconn
  · rintro (hGnotconn | hGbip) hHconn
    · apply hGnotconn
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨p⟩ := hHconn u v
      obtain ⟨q, _⟩ := exists_even_walk_of_commonNeighborGraph_walk p
      exact ⟨q⟩
    · obtain ⟨u, v, huv⟩ := exists_pair_ne V
      obtain ⟨s, t, hst⟩ := hGbip.exists_isBipartiteWith
      by_cases hGconn : G.Connected
      · obtain ⟨p⟩ := hGconn u v
        have hcol_nonempty : ∃ a b : V, a ∈ s ∧ b ∈ t := by
          cases p with
          | nil => exact absurd rfl huv
          | @cons _ y _ hxy _ =>
            rcases hst.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact ⟨u, y, hx, hy⟩
            · exact ⟨y, u, hy, hx⟩
        obtain ⟨a, b, ha, hb⟩ := hcol_nonempty
        obtain ⟨qH⟩ := hHconn a b
        obtain ⟨q, hq_even⟩ := exists_even_walk_of_commonNeighborGraph_walk qH
        have hbs : b ∈ s := ((isBipartiteWith_walk_parity hst q).1 hq_even).1 ha
        exact Set.disjoint_left.mp hst.disjoint hbs hb
      · apply hGconn
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨p⟩ := hHconn a b
        obtain ⟨q, _⟩ := exists_even_walk_of_commonNeighborGraph_walk p
        exact ⟨q⟩

/-- Arbitrary-cardinality variant of Proposition 6 (holding even when `|V| ≤ 1`):
`commonNeighborGraph G` is disconnected iff `G` is disconnected or admits a nontrivial
bipartition `(s, t)` with both parts nonempty. -/
theorem commonNeighborGraph_not_connected_iff_nontrivialBipartition (G : SimpleGraph V) :
    ¬ (commonNeighborGraph G).Connected ↔
      ¬ G.Connected ∨ ∃ s t : Set V, s.Nonempty ∧ t.Nonempty ∧ G.IsBipartiteWith s t := by
  by_cases hnt : Nontrivial V
  · rw [commonNeighborGraph_not_connected_iff G]
    constructor
    · rintro (h | hbip)
      · exact Or.inl h
      · by_cases hG : G.Connected
        · right
          obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
          obtain ⟨u, v, huv⟩ := exists_pair_ne V
          obtain ⟨p⟩ := hG u v
          cases p with
          | nil => exact absurd rfl huv
          | @cons _ y _ hxy _ =>
            rcases hst.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact ⟨s, t, ⟨u, hx⟩, ⟨y, hy⟩, hst⟩
            · exact ⟨s, t, ⟨y, hy⟩, ⟨u, hx⟩, hst⟩
        · exact Or.inl hG
    · rintro (h | ⟨s, t, _, _, hst⟩)
      · exact Or.inl h
      · exact Or.inr hst.isBipartite
  · rw [not_nontrivial_iff_subsingleton] at hnt
    by_cases hne : Nonempty V
    · have hconnH : (commonNeighborGraph G).Connected := ⟨fun u v ↦ by
        rw [Subsingleton.elim u v]⟩
      have hconnG : G.Connected := ⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩
      constructor
      · intro h; exact absurd hconnH h
      · rintro (h | ⟨s, t, ⟨x, hx⟩, ⟨y, hy⟩, hst⟩)
        · exact absurd hconnG h
        · rw [Subsingleton.elim y x] at hy
          exact absurd hy (Set.disjoint_left.mp hst.disjoint hx)
    · have hnotH : ¬ (commonNeighborGraph G).Connected := fun h ↦ hne h.nonempty
      have hnotG : ¬ G.Connected := fun h ↦ hne h.nonempty
      exact ⟨fun _ ↦ Or.inl hnotG, fun _ ↦ hnotH⟩

end Proposition6

end Papers.arxiv_2412_02329
