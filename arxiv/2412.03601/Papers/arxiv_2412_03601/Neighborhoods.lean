module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Tuzhilin, "Relations between
   average shortest path length and another centralities in graphs", arXiv:2412.03601 (v1),
   https://arxiv.org/abs/2412.03601, DOI: https://doi.org/10.31857/S0005231025050072. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.03601/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import «Papers».arxiv_2412_03601.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neighborhood Mean Distances, Clustering, and Induced Subgraph Bounds (`arXiv:2412.03601v1`)

This module formalizes the neighborhood mean-distance identities and induced-subgraph
monotonicity theorems from Section 3 (lines `112–190`) of Mikhail Tuzhilin, *"Relations between
average shortest path length and another centralities in graphs"* (`arXiv:2412.03601v1`):

* **Lemma 1** (`\label{lm1}`, lines `112–126`): `L(N(i)) = 2 - c_i` whenever `2 ≤ G.degree i`
  (`openNeighborhoodMeanDist_eq_two_sub_vertexClusteringCoeff`).
* **Corollary 1** (lines `130–132`): `C_{WS}(G) = 2 - (1/n) ∑_i L(N(i))` when every vertex has
  degree at least `2` (`localClusteringCoeff_eq_two_sub_avg_openNeighborhoodMeanDist`).
* **Lemma 2** (lines `136–144`): `L(N'(i)) = ((d_i - 1) * L(N(i)) + 2) / (d_i + 1)` whenever
  `1 ≤ G.degree i` (`closedNeighborhoodMeanDist_eq`).
* **Theorem 1** (lines `149–163`): one-vertex deletion bound `L(G') ≥ (n / (n + 1)) * L(G)` with
  ambient distance (`one_vertex_deletion_meanDist_le`, `deleteVertex_meanDist_le`) and equality
  when the deleted graph consists of `n ≥ 2` isolated vertices
  (`deleteVertex_meanDist_eq_of_edgeless`).
* **Corollary 2** (lines `167–174`): one-vertex deletion inside an ambient connected graph `H`
  (`ambient_one_vertex_deletion_meanDist_le`) and isolated-vertex equality when `3 ≤ |S|` and
  `H.induce S` is connected (`ambient_one_vertex_deletion_meanDist_eq_of_edgeless`), plus
  counterexamples for non-induced `G' ⊂ H` (`not_cor2_eq_noninduced`) and `n = 1`
  (`not_thm1_cor2_eq_card_one`).
* **Corollary 3** (`\label{cor1}`, lines `176–178`): `L(N'(i)) ≥ (d_i / (d_i + 1)) * L(N(i))`
  (`closedNeighborhoodMeanDist_ge_ratio_mul_openNeighborhoodMeanDist`), plus equality sharpness
  when `N(i)` is edgeless (`closedNeighborhoodMeanDist_eq_ratio_of_edgeless_openNeighborhood`).
* **Theorem 2** (lines `182–190`): general induced-subset bound `L(G') ≥ (n / (n + k)) * L(G)`
  for an induced subgraph `G ⊂ G'` on `n` vertices inside `n + k` vertices
  (`induced_subset_meanDist_le`, `induced_subset_univ_meanDist_le`), plus counterexamples to
  literal `G' ⊂ G` and intrinsic `L(G)` (`not_thm2_literal_swapped_inclusion`,
  `not_thm2_intrinsic_meanDist`, `not_thm1_cor2_intrinsic_meanDist`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.03601v1`), lines `112–190`. See
`README.md#formalization-notes` for discussion of the ambient-distance convention, isolated-vertex
equality conditions, and Theorem 2 inclusion/proof adjustments.
-/

public section

namespace Papers.arxiv_2412_03601

open SimpleGraph

section NeighborhoodMeanDist

variable {V : Type*}

private lemma dist_eq_two_of_mem_neighbor_not_adj {G : SimpleGraph V} {i s t : V}
    (hs : G.Adj i s) (ht : G.Adj i t) (hne : s ≠ t) (hna : ¬ G.Adj s t) :
    G.dist s t = 2 := by
  have hed : G.edist s t = 2 := edist_eq_two_iff.mpr ⟨hne, hna, i, hs.symm, ht.symm⟩
  rw [SimpleGraph.dist, hed]
  rfl

private lemma sum_openNeighborhood_dist_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) [Fintype (openNeighborhoodGraph G i).edgeSet] :
    (∑ s ∈ openNeighborhoodFinset G i, ∑ t ∈ openNeighborhoodFinset G i, (G.dist s t : ℝ)) =
      2 * ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1)) -
        2 * ((openNeighborhoodGraph G i).edgeFinset.card : ℝ) := by
  classical
  have heq : (∑ s ∈ openNeighborhoodFinset G i, ∑ t ∈ openNeighborhoodFinset G i,
        (G.dist s t : ℝ)) =
      ∑ s ∈ openNeighborhoodFinset G i, ∑ t ∈ openNeighborhoodFinset G i,
        if s = t then (0 : ℝ) else if G.Adj s t then 1 else 2 := by
    refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun t ht ↦ ?_
    rw [mem_openNeighborhoodFinset] at hs ht
    split_ifs with hst hadj
    · subst hst; simp
    · rw [dist_eq_one_iff_adj.mpr hadj, Nat.cast_one]
    · rw [dist_eq_two_of_mem_neighbor_not_adj hs ht hst hadj, Nat.cast_ofNat]
  rw [heq]
  have hrewrite : (∑ s ∈ openNeighborhoodFinset G i, ∑ t ∈ openNeighborhoodFinset G i,
        if s = t then (0 : ℝ) else if G.Adj s t then (1 : ℝ) else 2) =
      (∑ s ∈ openNeighborhoodFinset G i, ∑ t ∈ openNeighborhoodFinset G i,
          if s = t then (0 : ℝ) else 2) -
        ∑ s ∈ openNeighborhoodFinset G i, ∑ t ∈ openNeighborhoodFinset G i,
          if s ≠ t ∧ G.Adj s t then (1 : ℝ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hst : s = t
    · subst hst; simp
    · by_cases hadj : G.Adj s t <;> simp [hst, hadj]; norm_num
  rw [hrewrite]
  have htwo : (∑ s ∈ openNeighborhoodFinset G i, ∑ t ∈ openNeighborhoodFinset G i,
        if s = t then (0 : ℝ) else (2 : ℝ)) =
      2 * ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1)) := by
    have hrow : ∀ s ∈ openNeighborhoodFinset G i,
        (∑ t ∈ openNeighborhoodFinset G i, if s = t then (0 : ℝ) else (2 : ℝ)) =
          2 * ((G.degree i : ℝ) - 1) := fun s hs ↦ by
      rw [← Finset.add_sum_erase (openNeighborhoodFinset G i) _ hs,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), zero_add]
      have hconst : (∑ t ∈ (openNeighborhoodFinset G i).erase s,
            if s = t then (0 : ℝ) else (2 : ℝ)) =
          ∑ _t ∈ (openNeighborhoodFinset G i).erase s, (2 : ℝ) :=
        Finset.sum_congr rfl fun t ht ↦ by simp [(Finset.ne_of_mem_erase ht).symm]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem hs, card_openNeighborhoodFinset,
        nsmul_eq_mul]
      cases hdeg : G.degree i with
      | zero =>
        exfalso
        have hpos : 0 < (openNeighborhoodFinset G i).card := Finset.card_pos.mpr ⟨s, hs⟩
        rw [card_openNeighborhoodFinset, hdeg] at hpos
        omega
      | succ d => push_cast; ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, card_openNeighborhoodFinset, nsmul_eq_mul]
    ring
  have hedges : (∑ s ∈ openNeighborhoodFinset G i, ∑ t ∈ openNeighborhoodFinset G i,
        if s ≠ t ∧ G.Adj s t then (1 : ℝ) else 0) =
      2 * ((openNeighborhoodGraph G i).edgeFinset.card : ℝ) := by
    have htri := G.triangleCountAt_eq_two_mul_card_edgeFinset_induce i
    have htri_sum := G.triangleCountAt_eq_sum_neighborFinset i
    have hcard_eq : (G.induce (G.neighborSet i)).edgeFinset.card =
        (openNeighborhoodGraph G i).edgeFinset.card := by
      have he : ∀ e, e ∈ (G.induce (G.neighborSet i)).edgeSet ↔
          e ∈ (openNeighborhoodGraph G i).edgeSet := fun e ↦ by
        rw [openNeighborhoodGraph_def]
      rw [edgeFinset, edgeFinset, Set.toFinset_card, Set.toFinset_card]
      exact Fintype.card_congr
        { toFun := fun e ↦ ⟨e.1, (he e.1).mp e.2⟩
          invFun := fun e ↦ ⟨e.1, (he e.1).mpr e.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_eq] at htri
    have hsum_nat : (∑ s ∈ openNeighborhoodFinset G i, ∑ t ∈ openNeighborhoodFinset G i,
          if s ≠ t ∧ G.Adj s t then 1 else 0) = G.triangleCountAt i := by
      rw [htri_sum, openNeighborhoodFinset_def]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hadj : G.Adj s t
      · simp [hadj, hadj.ne]
      · simp [hadj]
    have hcast : ((∑ s ∈ openNeighborhoodFinset G i, ∑ t ∈ openNeighborhoodFinset G i,
          if s ≠ t ∧ G.Adj s t then 1 else 0 : ℕ) : ℝ) =
        2 * ((openNeighborhoodGraph G i).edgeFinset.card : ℝ) := by
      rw [hsum_nat, htri]
      push_cast
      ring
    push_cast at hcast
    exact hcast
  rw [htwo, hedges]

/-- **Lemma 1** (`\label{lm1}`): For every vertex `i` of degree at least `2` in a finite simple
graph `G`, the ambient average shortest-path length on the open neighborhood `N(i)` satisfies
`L(N(i)) = 2 - c_i`. -/
theorem openNeighborhoodMeanDist_eq_two_sub_vertexClusteringCoeff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i : V} (hdeg : 2 ≤ G.degree i) :
    openNeighborhoodMeanDist G i = 2 - G.vertexClusteringCoeff i := by
  classical
  rw [openNeighborhoodMeanDist_def, subsetMeanDist_def, card_openNeighborhoodFinset,
    sum_openNeighborhood_dist_eq, vertexClusteringCoeff_eq_two_mul_edges_div]
  have hd : (2 : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hdeg
  have hden : (G.degree i : ℝ) * ((G.degree i : ℝ) - 1) ≠ 0 := by nlinarith
  have hd1 : (G.degree i : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hden, hd1]

/-- **Corollary 1**: If every vertex of a finite nonempty graph `G` has degree at least `2`, then
the average Watts–Strogatz clustering coefficient satisfies
`C_{WS}(G) = 2 - (1 / n) ∑_i L(N(i))`. -/
theorem localClusteringCoeff_eq_two_sub_avg_openNeighborhoodMeanDist [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ i : V, 2 ≤ G.degree i) :
    G.localClusteringCoeff =
      2 - (∑ i : V, openNeighborhoodMeanDist G i) / (Fintype.card V : ℝ) := by
  rw [localClusteringCoeff_def]
  have hpt : ∀ i : V, G.vertexClusteringCoeff i = 2 - openNeighborhoodMeanDist G i := fun i ↦ by
    linarith [openNeighborhoodMeanDist_eq_two_sub_vertexClusteringCoeff G (hdeg i)]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [hn]

/-- **Lemma 2**: For every vertex `i` of degree at least `1` in a finite simple graph `G`, the
ambient average shortest-path length on `N'(i)` and `N(i)` are related by
`L(N'(i)) = ((d_i - 1) * L(N(i)) + 2) / (d_i + 1)`. -/
theorem closedNeighborhoodMeanDist_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {i : V} (hdeg : 1 ≤ G.degree i) :
    closedNeighborhoodMeanDist G i =
      (((G.degree i : ℝ) - 1) * openNeighborhoodMeanDist G i + 2) / ((G.degree i : ℝ) + 1) := by
  classical
  have hi_not : i ∉ openNeighborhoodFinset G i := by
    rw [mem_openNeighborhoodFinset]; exact G.loopless.irrefl i
  have hsum_closed : ∑ s ∈ closedNeighborhoodFinset G i, ∑ t ∈ closedNeighborhoodFinset G i,
        (G.dist s t : ℝ) =
      2 * (G.degree i : ℝ) +
        ∑ s ∈ openNeighborhoodFinset G i, ∑ t ∈ openNeighborhoodFinset G i, (G.dist s t : ℝ) := by
    have hsplit : closedNeighborhoodFinset G i = insert i (openNeighborhoodFinset G i) := by
      ext u; simp
    rw [hsplit, Finset.sum_insert hi_not]
    have hrow1 : ∑ t ∈ insert i (openNeighborhoodFinset G i), (G.dist i t : ℝ) =
        (G.degree i : ℝ) := by
      rw [Finset.sum_insert hi_not, dist_self, Nat.cast_zero, zero_add]
      have h1 : ∀ t ∈ openNeighborhoodFinset G i, (G.dist i t : ℝ) = 1 := fun t ht ↦ by
        rw [mem_openNeighborhoodFinset] at ht
        rw [dist_eq_one_iff_adj.mpr ht, Nat.cast_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, card_openNeighborhoodFinset, nsmul_eq_mul,
        mul_one]
    have hrow2 : ∑ s ∈ openNeighborhoodFinset G i,
          ∑ t ∈ insert i (openNeighborhoodFinset G i), (G.dist s t : ℝ) =
        (G.degree i : ℝ) +
          ∑ s ∈ openNeighborhoodFinset G i,
            ∑ t ∈ openNeighborhoodFinset G i, (G.dist s t : ℝ) := by
      simp_rw [Finset.sum_insert hi_not, Finset.sum_add_distrib]
      have h2 : ∑ s ∈ openNeighborhoodFinset G i, (G.dist s i : ℝ) = (G.degree i : ℝ) := by
        have hpt : ∀ s ∈ openNeighborhoodFinset G i, (G.dist s i : ℝ) = 1 := fun s hs ↦ by
          rw [mem_openNeighborhoodFinset] at hs
          rw [dist_eq_one_iff_adj.mpr hs.symm, Nat.cast_one]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, card_openNeighborhoodFinset, nsmul_eq_mul,
          mul_one]
      rw [h2]
    rw [hrow1, hrow2]
    ring
  rw [closedNeighborhoodMeanDist_def, subsetMeanDist_def, openNeighborhoodMeanDist_def,
    subsetMeanDist_def, card_closedNeighborhoodFinset, card_openNeighborhoodFinset, hsum_closed]
  have hd : (1 : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hdeg
  rcases eq_or_lt_of_le hd with hd1 | hd1
  · have hdeg1 : G.degree i = 1 := by exact_mod_cast hd1.symm
    rw [hdeg1]
    have hcard1 : (openNeighborhoodFinset G i).card = 1 := by
      rw [card_openNeighborhoodFinset, hdeg1]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
    simp [hu]
    norm_num
  · have hd_pos : (0 : ℝ) < (G.degree i : ℝ) := by linarith
    have hd_sub_pos : (0 : ℝ) < (G.degree i : ℝ) - 1 := by linarith
    have hd_add_pos : (0 : ℝ) < (G.degree i : ℝ) + 1 := by linarith
    push_cast
    field_simp [hd_pos.ne', hd_sub_pos.ne', hd_add_pos.ne']
    ring

private lemma sum_dist_le_card_mul_sum_dist_vert {G : SimpleGraph V} (hG : G.Connected)
    (v : V) (T : Finset V) :
    ∑ s ∈ T, ∑ t ∈ T, (G.dist s t : ℝ) ≤
      2 * ((T.card : ℝ) - 1) * ∑ t ∈ T, (G.dist v t : ℝ) := by
  classical
  by_cases hT : T.card ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; simp
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1; simp
  · have htri : ∀ s ∈ T, ∀ t ∈ T,
        (G.dist s t : ℝ) ≤
          (if s = t then (0 : ℝ) else (G.dist s v : ℝ) + (G.dist v t : ℝ)) := by
      intro s _ t _
      split_ifs with hst
      · subst hst; simp
      · exact_mod_cast (hG s v).dist_triangle_left t
    have hsum1 : ∑ s ∈ T, ∑ t ∈ T, (G.dist s t : ℝ) ≤
        ∑ s ∈ T, ∑ t ∈ T,
          if s = t then (0 : ℝ) else (G.dist s v : ℝ) + (G.dist v t : ℝ) :=
      Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun t ht ↦ htri s hs t ht
    have hsplit : (∑ s ∈ T, ∑ t ∈ T,
          if s = t then (0 : ℝ) else (G.dist s v : ℝ) + (G.dist v t : ℝ)) =
        2 * ((T.card : ℝ) - 1) * ∑ t ∈ T, (G.dist v t : ℝ) := by
      have hrewrite : ∀ s ∈ T, (∑ t ∈ T,
            if s = t then (0 : ℝ) else (G.dist s v : ℝ) + (G.dist v t : ℝ)) =
          ∑ t ∈ T.erase s, ((G.dist s v : ℝ) + (G.dist v t : ℝ)) := fun s hs ↦ by
        rw [← Finset.add_sum_erase T _ hs,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), zero_add]
        refine Finset.sum_congr rfl fun t ht ↦ by simp [(Finset.ne_of_mem_erase ht).symm]
      rw [Finset.sum_congr rfl hrewrite]
      have hrow : ∀ s ∈ T, ∑ t ∈ T.erase s, ((G.dist s v : ℝ) + (G.dist v t : ℝ)) =
          ((T.card : ℝ) - 1) * (G.dist s v : ℝ) +
            ((∑ t ∈ T, (G.dist v t : ℝ)) - (G.dist v s : ℝ)) := fun s hs ↦ by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hs, nsmul_eq_mul,
          Nat.cast_sub (Finset.one_le_card.mpr ⟨s, hs⟩), Nat.cast_one,
          Finset.sum_erase_eq_sub hs]
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcomm : ∑ s ∈ T, (G.dist s v : ℝ) = ∑ t ∈ T, (G.dist v t : ℝ) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [dist_comm]
      rw [hcomm]
      ring
    exact hsum1.trans_eq hsplit

private lemma subsetMeanDist_erase_le [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (S : Finset V) {v : V} (hv : v ∈ S) :
    ((S.erase v).card : ℝ) / (S.card : ℝ) * G.subsetMeanDist (S.erase v) ≤
      G.subsetMeanDist S := by
  let T := S.erase v
  have hScard : S.card = T.card + 1 := (Finset.card_erase_add_one hv).symm
  by_cases hT : T.card ≤ 1
  · rw [G.subsetMeanDist_of_card_le_one hT, mul_zero]
    exact G.subsetMeanDist_nonneg S
  · have hT2 : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ T.card)
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by rw [hScard]; positivity
    have hTpos : (0 : ℝ) < (T.card : ℝ) := by linarith
    have hTsubpos : (0 : ℝ) < (T.card : ℝ) - 1 := by linarith
    have hsumS : ∑ s ∈ S, ∑ t ∈ S, (G.dist s t : ℝ) =
        2 * ∑ t ∈ T, (G.dist v t : ℝ) + ∑ s ∈ T, ∑ t ∈ T, (G.dist s t : ℝ) := by
      have hSins : S = insert v T := (Finset.insert_erase hv).symm
      have hvT : v ∉ T := Finset.notMem_erase v S
      rw [hSins, Finset.sum_insert hvT]
      have hrows : ∑ s ∈ T, ∑ t ∈ insert v T, (G.dist s t : ℝ) =
          (∑ s ∈ T, (G.dist s v : ℝ)) + ∑ s ∈ T, ∑ t ∈ T, (G.dist s t : ℝ) := by
        simp_rw [Finset.sum_insert hvT, Finset.sum_add_distrib]
      rw [Finset.sum_insert hvT, dist_self, Nat.cast_zero, zero_add, hrows]
      have hcomm : ∑ s ∈ T, (G.dist s v : ℝ) = ∑ t ∈ T, (G.dist v t : ℝ) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [dist_comm]
      linarith
    have htri := sum_dist_le_card_mul_sum_dist_vert hG v T
    have hSden : (S.card : ℝ) * ((S.card : ℝ) - 1) = ((T.card : ℝ) + 1) * (T.card : ℝ) := by
      rw [hScard]; push_cast; ring
    have hstar_le : ∑ s ∈ T, ∑ t ∈ T, (G.dist s t : ℝ) ≤
        ((T.card : ℝ) - 1) * (2 * ∑ t ∈ T, (G.dist v t : ℝ)) := by
      linarith
    have hmain : ((T.card : ℝ) ^ 2 * ∑ s ∈ T, ∑ t ∈ T, (G.dist s t : ℝ)) ≤
        ((T.card : ℝ) * ((T.card : ℝ) - 1)) * ∑ s ∈ S, ∑ t ∈ S, (G.dist s t : ℝ) := by
      have h2 : ((T.card : ℝ) - 1) * (2 * ∑ t ∈ T, (G.dist v t : ℝ)) +
          ((T.card : ℝ) - 1) * ∑ s ∈ T, ∑ t ∈ T, (G.dist s t : ℝ) =
          ((T.card : ℝ) - 1) * ∑ s ∈ S, ∑ t ∈ S, (G.dist s t : ℝ) := by
        rw [hsumS]; ring
      nlinarith
    have hSval : (S.card : ℝ) = (T.card : ℝ) + 1 := by rw [hScard]; push_cast; ring
    rw [subsetMeanDist_def, subsetMeanDist_def, hSden]
    change (T.card : ℝ) / (S.card : ℝ) *
        ((∑ s ∈ T, ∑ t ∈ T, (G.dist s t : ℝ)) / ((T.card : ℝ) * ((T.card : ℝ) - 1))) ≤
      (∑ s ∈ S, ∑ t ∈ S, (G.dist s t : ℝ)) / (((T.card : ℝ) + 1) * (T.card : ℝ))
    rw [hSval, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

private lemma subsetMeanDist_le_of_subset {G : SimpleGraph V} (hG : G.Connected)
    {R S : Finset V} (hRS : R ⊆ S) :
    (R.card : ℝ) / (S.card : ℝ) * G.subsetMeanDist R ≤ G.subsetMeanDist S := by
  classical
  suffices h : ∀ (k : ℕ) (S : Finset V), R ⊆ S → S.card = R.card + k →
      (R.card : ℝ) / (S.card : ℝ) * G.subsetMeanDist R ≤ G.subsetMeanDist S by
    exact h (S.card - R.card) S hRS (Nat.add_sub_of_le (Finset.card_le_card hRS)).symm
  intro k
  induction k with
  | zero =>
    intro S hRS hcard
    have heq : R = S := Finset.eq_of_subset_of_card_le hRS (by omega)
    subst heq
    by_cases hR0 : R.card = 0
    · simp [hR0, G.subsetMeanDist_nonneg R]
    · have hpos : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR0
      rw [div_self hpos, one_mul]
  | succ m ih =>
    intro S hRS hcard
    have hss : R ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hRS, by rintro rfl; omega⟩
    obtain ⟨v, hvS, _⟩ := Finset.exists_of_ssubset hss
    have hRsub : R ⊆ S.erase v := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun hxv ↦ ?_, hRS hx⟩
      subst hxv; contradiction
    have hcard_erase : (S.erase v).card = R.card + m := by
      have := Finset.card_erase_add_one hvS; omega
    have hih := ih (S.erase v) hRsub hcard_erase
    have herase := subsetMeanDist_erase_le hG S hvS
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hepos : (0 : ℝ) ≤ ((S.erase v).card : ℝ) / (S.card : ℝ) := by positivity
    by_cases he0 : (S.erase v).card = 0
    · have hR0 : R.card = 0 := by omega
      simp [hR0, G.subsetMeanDist_nonneg S]
    · have hepos' : (0 : ℝ) < ((S.erase v).card : ℝ) := Nat.cast_pos.mpr (by omega)
      calc (R.card : ℝ) / (S.card : ℝ) * G.subsetMeanDist R
          = ((S.erase v).card : ℝ) / (S.card : ℝ) *
              ((R.card : ℝ) / ((S.erase v).card : ℝ) * G.subsetMeanDist R) := by
            field_simp [hepos'.ne', hSpos.ne']
        _ ≤ ((S.erase v).card : ℝ) / (S.card : ℝ) * G.subsetMeanDist (S.erase v) :=
            mul_le_mul_of_nonneg_left hih hepos
        _ ≤ G.subsetMeanDist S := herase

private lemma card_univ_erase_eq [Fintype V] [DecidableEq V] (v : V) :
    (Finset.univ.erase v : Finset V).card = Fintype.card {u : V // u ≠ v} := by
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      invFun := fun y ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ y.1⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Theorem 1** (one-vertex deletion bound): Deleting one vertex from a finite connected
simple graph `G'` reduces the ambient mean distance of the deleted-vertex subset `S.erase v` by
at most the factor `(|S| - 1) / |S|`. -/
theorem one_vertex_deletion_meanDist_le [DecidableEq V] {G' : SimpleGraph V} (hG' : G'.Connected)
    (S : Finset V) {v : V} (hv : v ∈ S) :
    ((S.erase v).card : ℝ) / (S.card : ℝ) * G'.subsetMeanDist (S.erase v) ≤
      G'.subsetMeanDist S :=
  subsetMeanDist_erase_le hG' S hv

/-- Graph-level specialization of **Theorem 1**: for a connected finite graph `G'` on `n + 1`
vertices (`n = Fintype.card {u : V // u ≠ v}`) and deleted vertex `v : V`, the ambient mean
distance on `Finset.univ.erase v` satisfies `(n / (n + 1)) * L_amb(G' \ {v}) ≤ L(G')`. -/
theorem deleteVertex_meanDist_le [Fintype V] [DecidableEq V] {G' : SimpleGraph V}
    (hG' : G'.Connected) (v : V) :
    ((Fintype.card {u : V // u ≠ v} : ℝ) / (Fintype.card V : ℝ)) *
        G'.subsetMeanDist (Finset.univ.erase v) ≤ G'.meanDist := by
  have h := subsetMeanDist_erase_le hG' (Finset.univ : Finset V) (Finset.mem_univ v)
  rw [Finset.card_univ, subsetMeanDist_univ_eq_meanDist] at h
  rwa [← card_univ_erase_eq v]

/-- Equality remark for **Theorem 1** (`main.tex:162`): when `3 ≤ |V|` and deleting `v` from a
connected graph `G'` leaves `n ≥ 2` isolated vertices (`∀ s t ≠ v, ¬ G'.Adj s t`), equality
holds in `deleteVertex_meanDist_le`. -/
theorem deleteVertex_meanDist_eq_of_edgeless [Fintype V] [DecidableEq V] {G' : SimpleGraph V}
    (hG' : G'.Connected) (hcard : 3 ≤ Fintype.card V) {v : V}
    (hiso : ∀ s t : V, s ≠ v → t ≠ v → ¬ G'.Adj s t) :
    ((Fintype.card {u : V // u ≠ v} : ℝ) / (Fintype.card V : ℝ)) *
        G'.subsetMeanDist (Finset.univ.erase v) = G'.meanDist := by
  let T : Finset V := Finset.univ.erase v
  have hTcard_add : T.card + 1 = Fintype.card V := by
    simpa [T] using Finset.card_erase_add_one (Finset.mem_univ v)
  have hTcard_ge : 2 ≤ T.card := by omega
  have hT_eq : T.card = Fintype.card {u : V // u ≠ v} := card_univ_erase_eq v
  have hadj_v : ∀ s : V, s ≠ v → G'.Adj v s := fun s hs ↦ by
    obtain ⟨w⟩ := hG' s v
    cases w with
    | nil => exact (hs rfl).elim
    | @cons _ u _ hadj _ =>
      by_cases huv : u = v
      · subst huv; exact hadj.symm
      · exact (hiso s u hs huv hadj).elim
  have hdist_v : ∀ s ∈ T, (G'.dist v s : ℝ) = 1 := fun s hs ↦ by
    have hsv : s ≠ v := (Finset.mem_erase.mp hs).1
    rw [dist_eq_one_iff_adj.mpr (hadj_v s hsv), Nat.cast_one]
  have hsum_T : ∑ s ∈ T, ∑ t ∈ T, (G'.dist s t : ℝ) =
      2 * ((T.card : ℝ) * ((T.card : ℝ) - 1)) := by
    have hpt : ∀ s ∈ T, ∑ t ∈ T, (G'.dist s t : ℝ) = 2 * ((T.card : ℝ) - 1) := fun s hs ↦ by
      have hsv : s ≠ v := (Finset.mem_erase.mp hs).1
      rw [← Finset.add_sum_erase T _ hs, dist_self, Nat.cast_zero, zero_add]
      have hrow : ∀ t ∈ T.erase s, (G'.dist s t : ℝ) = 2 := fun t ht ↦ by
        have hts : t ≠ s := (Finset.mem_erase.mp ht).1
        have htv : t ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ht)).1
        rw [dist_eq_two_of_mem_neighbor_not_adj (hadj_v s hsv) (hadj_v t htv) hts.symm
          (hiso s t hsv htv), Nat.cast_ofNat]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_erase_of_mem hs, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ T.card), Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    ring
  have hT2 : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hTcard_ge
  have hT_sub : (T.card : ℝ) * ((T.card : ℝ) - 1) ≠ 0 := by nlinarith
  have hsub_eq : G'.subsetMeanDist (Finset.univ.erase v) = 2 := by
    change G'.subsetMeanDist T = 2
    rw [subsetMeanDist_def, hsum_T, mul_div_cancel_right₀ _ hT_sub]
  have hsum_univ : ∑ s : V, ∑ t : V, (G'.dist s t : ℝ) =
      2 * (T.card : ℝ) * (T.card : ℝ) := by
    have hv_not : v ∉ T := Finset.notMem_erase v Finset.univ
    have huniv : (Finset.univ : Finset V) = insert v T := by
      simp [T]
    change ∑ s ∈ Finset.univ, ∑ t ∈ Finset.univ, (G'.dist s t : ℝ) = _
    rw [huniv, Finset.sum_insert hv_not, Finset.sum_insert hv_not, SimpleGraph.dist_self,
      Nat.cast_zero, zero_add, Finset.sum_congr rfl hdist_v, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    have hrows : ∑ s ∈ T, ∑ t ∈ insert v T, (G'.dist s t : ℝ) =
        (T.card : ℝ) + ∑ s ∈ T, ∑ t ∈ T, (G'.dist s t : ℝ) := by
      simp_rw [Finset.sum_insert hv_not, Finset.sum_add_distrib]
      have hcomm : ∑ s ∈ T, (G'.dist s v : ℝ) = (T.card : ℝ) := by
        have h1 : ∀ s ∈ T, (G'.dist s v : ℝ) = 1 := fun s hs ↦ by
          rw [dist_comm]; exact hdist_v s hs
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcomm]
    rw [hrows, hsum_T]
    ring
  have hcardV : (Fintype.card V : ℝ) = (T.card : ℝ) + 1 := by
    rw [← hTcard_add]; push_cast; ring
  have hmean_eq : G'.meanDist = 2 * (T.card : ℝ) / ((T.card : ℝ) + 1) := by
    rw [meanDist_eq_sum_univ_div, hsum_univ, hcardV]
    have hTpos : (T.card : ℝ) ≠ 0 := by linarith
    have hT1pos : (T.card : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hTpos, hT1pos]
    ring
  rw [← hT_eq, hsub_eq, hcardV, hmean_eq]
  ring

/-- **Corollary 2**: One-vertex deletion inside an ambient connected simple graph `H` satisfies
`(|T| / |S|) * L_H(T) ≤ L_H(S)` whenever `T = S.erase v` (`v ∈ S`). -/
theorem ambient_one_vertex_deletion_meanDist_le [DecidableEq V] {H : SimpleGraph V}
    (hH : H.Connected) (S : Finset V) {v : V} (hv : v ∈ S) :
    ((S.erase v).card : ℝ) / (S.card : ℝ) * H.subsetMeanDist (S.erase v) ≤
      H.subsetMeanDist S :=
  subsetMeanDist_erase_le hH S hv

/-- Equality remark for **Corollary 2** (`main.tex:173`): when `3 ≤ |S|` (`n ≥ 2`), the induced
subgraph `H.induce S` is connected, and deleting `v ∈ S` leaves `n` isolated vertices in `S`
(`∀ s ∈ S.erase v, ∀ t ∈ S.erase v, ¬ H.Adj s t`), equality holds in
`ambient_one_vertex_deletion_meanDist_le` under ambient distance in `H`. -/
theorem ambient_one_vertex_deletion_meanDist_eq_of_edgeless [DecidableEq V] {H : SimpleGraph V}
    (S : Finset V) (hS : 3 ≤ S.card) (hconn : (H.induce (S : Set V)).Connected)
    {v : V} (hv : v ∈ S) (hiso : ∀ s ∈ S.erase v, ∀ t ∈ S.erase v, ¬ H.Adj s t) :
    ((S.erase v).card : ℝ) / (S.card : ℝ) * H.subsetMeanDist (S.erase v) =
      H.subsetMeanDist S := by
  let T : Finset V := S.erase v
  have hTcard_add : T.card + 1 = S.card := Finset.card_erase_add_one hv
  have hTcard_ge : 2 ≤ T.card := by omega
  have hvS : v ∈ (S : Set V) := hv
  have hadj_v : ∀ s ∈ T, H.Adj v s := fun s hs ↦ by
    have hsS : s ∈ (S : Set V) := Finset.mem_coe.mpr (Finset.mem_of_mem_erase hs)
    have hsv : s ≠ v := (Finset.mem_erase.mp hs).1
    obtain ⟨w⟩ := hconn ⟨s, hsS⟩ ⟨v, hvS⟩
    generalize ha : (⟨s, hsS⟩ : (S : Set V)) = a at w
    generalize hb : (⟨v, hvS⟩ : (S : Set V)) = b at w
    cases w with
    | nil => exact (hsv (congrArg Subtype.val (ha.trans hb.symm))).elim
    | @cons _ u _ hadj _ =>
      have hadj' : H.Adj s u.1 := by
        simpa [congrArg Subtype.val ha.symm] using hadj
      by_cases huv : u.1 = v
      · rw [huv] at hadj'; exact hadj'.symm
      · have huT : u.1 ∈ T := Finset.mem_erase.mpr ⟨huv, Finset.mem_coe.mp u.2⟩
        exact (hiso s hs u.1 huT hadj').elim
  have hdist_v : ∀ s ∈ T, (H.dist v s : ℝ) = 1 := fun s hs ↦ by
    rw [dist_eq_one_iff_adj.mpr (hadj_v s hs), Nat.cast_one]
  have hsum_T : ∑ s ∈ T, ∑ t ∈ T, (H.dist s t : ℝ) =
      2 * ((T.card : ℝ) * ((T.card : ℝ) - 1)) := by
    have hpt : ∀ s ∈ T, ∑ t ∈ T, (H.dist s t : ℝ) = 2 * ((T.card : ℝ) - 1) := fun s hs ↦ by
      rw [← Finset.add_sum_erase T _ hs, dist_self, Nat.cast_zero, zero_add]
      have hrow : ∀ t ∈ T.erase s, (H.dist s t : ℝ) = 2 := fun t ht ↦ by
        have hts : t ≠ s := (Finset.mem_erase.mp ht).1
        have htT : t ∈ T := Finset.mem_of_mem_erase ht
        rw [dist_eq_two_of_mem_neighbor_not_adj (hadj_v s hs) (hadj_v t htT) hts.symm
          (hiso s hs t htT), Nat.cast_ofNat]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_erase_of_mem hs, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ T.card), Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    ring
  have hT2 : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hTcard_ge
  have hT_sub : (T.card : ℝ) * ((T.card : ℝ) - 1) ≠ 0 := by nlinarith
  have hsub_eq : H.subsetMeanDist T = 2 := by
    rw [subsetMeanDist_def, hsum_T, mul_div_cancel_right₀ _ hT_sub]
  have hsum_S : ∑ s ∈ S, ∑ t ∈ S, (H.dist s t : ℝ) =
      2 * (T.card : ℝ) * (T.card : ℝ) := by
    have hv_not : v ∉ T := Finset.notMem_erase v S
    have hSins : S = insert v T := (Finset.insert_erase hv).symm
    rw [hSins, Finset.sum_insert hv_not, Finset.sum_insert hv_not, SimpleGraph.dist_self,
      Nat.cast_zero, zero_add, Finset.sum_congr rfl hdist_v, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    have hrows : ∑ s ∈ T, ∑ t ∈ insert v T, (H.dist s t : ℝ) =
        (T.card : ℝ) + ∑ s ∈ T, ∑ t ∈ T, (H.dist s t : ℝ) := by
      simp_rw [Finset.sum_insert hv_not, Finset.sum_add_distrib]
      have hcomm : ∑ s ∈ T, (H.dist s v : ℝ) = (T.card : ℝ) := by
        have h1 : ∀ s ∈ T, (H.dist s v : ℝ) = 1 := fun s hs ↦ by
          rw [dist_comm]; exact hdist_v s hs
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcomm]
    rw [hrows, hsum_T]
    ring
  have hS_sub : (S.card : ℝ) * ((S.card : ℝ) - 1) ≠ 0 := by
    have hS3 : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
    nlinarith
  have hcardS : (S.card : ℝ) = (T.card : ℝ) + 1 := by
    rw [← hTcard_add]; push_cast; ring
  have hS_eq : H.subsetMeanDist S = 2 * (T.card : ℝ) / ((T.card : ℝ) + 1) := by
    rw [subsetMeanDist_def, hsum_S]
    have hTpos : (T.card : ℝ) ≠ 0 := by linarith
    have hT1pos : (T.card : ℝ) + 1 ≠ 0 := by linarith
    rw [hcardS]
    field_simp [hTpos, hT1pos]
    ring
  change (T.card : ℝ) / (S.card : ℝ) * H.subsetMeanDist T = H.subsetMeanDist S
  rw [hsub_eq, hcardS, hS_eq]
  ring

/-- **Corollary 3** (`\label{cor1}`): In any finite connected graph `G`, for every vertex `i`,
`L(N'(i)) ≥ (d_i / (d_i + 1)) * L(N(i))`. -/
theorem closedNeighborhoodMeanDist_ge_ratio_mul_openNeighborhoodMeanDist [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (i : V) [DecidableRel G.Adj] :
    ((G.degree i : ℝ) / ((G.degree i : ℝ) + 1)) * openNeighborhoodMeanDist G i ≤
      closedNeighborhoodMeanDist G i := by
  classical
  have hi_not : i ∉ openNeighborhoodFinset G i := by
    rw [mem_openNeighborhoodFinset]; exact G.loopless.irrefl i
  have hsplit : closedNeighborhoodFinset G i = insert i (openNeighborhoodFinset G i) := by
    ext u; simp
  have hsub : (closedNeighborhoodFinset G i).erase i = openNeighborhoodFinset G i := by
    rw [hsplit, Finset.erase_insert hi_not]
  have hstep := subsetMeanDist_erase_le hG (closedNeighborhoodFinset G i)
    (mem_closedNeighborhoodFinset.mpr (Or.inl rfl))
  rwa [hsub, card_openNeighborhoodFinset, card_closedNeighborhoodFinset, Nat.cast_add,
    Nat.cast_one] at hstep

/-- Equality sharpness for **Theorem 1** / **Corollary 3** when the neighbors of `i` have no
internal edges (`E(N(i)) = ∅`) and `d_i ≥ 2`: both `L(N(i)) = 2` and
`L(N'(i)) = (2 * d_i) / (d_i + 1) = (d_i / (d_i + 1)) * L(N(i))`. -/
theorem closedNeighborhoodMeanDist_eq_ratio_of_edgeless_openNeighborhood [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i : V} (hdeg : 2 ≤ G.degree i)
    (hno : ∀ u v, G.Adj i u → G.Adj i v → ¬ G.Adj u v) :
    closedNeighborhoodMeanDist G i =
      ((G.degree i : ℝ) / ((G.degree i : ℝ) + 1)) * openNeighborhoodMeanDist G i := by
  have hc : G.vertexClusteringCoeff i = 0 := by
    rw [vertexClusteringCoeff_def]
    have htri0 : G.triangleCountAt i = 0 := by
      rw [triangleCountAt_def]
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      split_ifs with h
      · exact (hno u w h.1.symm h.2.1 h.2.2.symm).elim
      · rfl
    rw [htri0, Nat.cast_zero, zero_div]
  have hopen : openNeighborhoodMeanDist G i = 2 := by
    rw [openNeighborhoodMeanDist_eq_two_sub_vertexClusteringCoeff G hdeg, hc, sub_zero]
  rw [closedNeighborhoodMeanDist_eq G (by omega : 1 ≤ G.degree i), hopen]
  ring

/-- **Theorem 2**: For any vertex subset `R ⊆ S` of cardinality `n = |R|` inside `|S| = n + k`
in a finite connected simple graph `G'` (so `G = G'.induce R` inside `G'.induce S`), the ambient
mean distances satisfy `L(G'.induce S) ≥ (n / (n + k)) * L(G'.induce R)`. -/
theorem induced_subset_meanDist_le {G' : SimpleGraph V} (hG' : G'.Connected)
    {R S : Finset V} (hRS : R ⊆ S) :
    (R.card : ℝ) / (S.card : ℝ) * G'.subsetMeanDist R ≤ G'.subsetMeanDist S :=
  subsetMeanDist_le_of_subset hG' hRS

/-- Specialization of **Theorem 2** when `S = Finset.univ` (`G' = (V, E)` of size `n + k` and
`R` is an induced `n`-vertex subset): `(|R| / |V|) * L_amb(R) ≤ L(G')`. -/
theorem induced_subset_univ_meanDist_le [Fintype V] {G' : SimpleGraph V} (hG' : G'.Connected)
    (R : Finset V) :
    (R.card : ℝ) / (Fintype.card V : ℝ) * G'.subsetMeanDist R ≤ G'.meanDist := by
  have h := subsetMeanDist_le_of_subset hG' (Finset.subset_univ R)
  rwa [Finset.card_univ, subsetMeanDist_univ_eq_meanDist] at h

private lemma meanDist_pathGraph_three : (pathGraph 3).meanDist = 4 / 3 := by
  rw [meanDist_eq_sum_univ_div, Fintype.card_fin]
  have hnat : ∑ u : Fin 3, ∑ v : Fin 3, Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) = 8 := by
    decide
  have hcast : ((∑ u : Fin 3, ∑ v : Fin 3, Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) : ℕ) : ℝ) =
      (8 : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  have hsum : ∑ u : Fin 3, ∑ v : Fin 3, ((pathGraph 3).dist u v : ℝ) = 8 := by
    simp_rw [dist_pathGraph]
    exact hcast
  rw [hsum]
  norm_num

private lemma meanDist_pathGraph_seven : (pathGraph 7).meanDist = 8 / 3 := by
  rw [meanDist_eq_sum_univ_div, Fintype.card_fin]
  have hnat : ∑ u : Fin 7, ∑ v : Fin 7, Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) = 112 := by
    decide
  have hcast : ((∑ u : Fin 7, ∑ v : Fin 7, Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) : ℕ) : ℝ) =
      (112 : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  have hsum : ∑ u : Fin 7, ∑ v : Fin 7, ((pathGraph 7).dist u v : ℝ) = 112 := by
    simp_rw [dist_pathGraph]
    exact hcast
  rw [hsum]
  norm_num

/-- Counterexample refuting the literal swapped inclusion `G' ⊂ G` in **Theorem 2**
(`main.tex:183`): taking `G' = K_2` (`⊤ : SimpleGraph (Fin 2)`) as an induced connected
subgraph of `G = P_3` (`pathGraph 3`), we have `(3 / 2) * L(P_3) = 2 > 1 = L(K_2)`. -/
theorem not_thm2_literal_swapped_inclusion :
    Nonempty ((⊤ : SimpleGraph (Fin 2)) ↪g pathGraph 3) ∧
      (⊤ : SimpleGraph (Fin 2)).Connected ∧ (pathGraph 3).Connected ∧
      (⊤ : SimpleGraph (Fin 2)).meanDist < (3 / 2 : ℝ) * (pathGraph 3).meanDist := by
  refine ⟨⟨⟨⟨Fin.castSucc, Fin.castSucc_injective 2⟩, fun {a b} ↦ ?_⟩⟩, connected_top,
    connected_pathGraph_add_one 2, ?_⟩
  · fin_cases a <;> fin_cases b <;> decide
  · rw [meanDist_top, meanDist_pathGraph_three]
    norm_num

/-- Counterexample showing that **Theorem 2** (`main.tex:182–186`) fails for intrinsic mean
distance `L(G)` even when the induced subgraph `G` is connected: `P_7` (`pathGraph 7`) embeds as
a connected induced subgraph of `C_8` (`cycleGraph 8`), yet
`(7 / 8) * L(P_7) = 7 / 3 > 16 / 7 = L(C_8)`. -/
theorem not_thm2_intrinsic_meanDist :
    Nonempty (pathGraph 7 ↪g cycleGraph 8) ∧
      (pathGraph 7).Connected ∧ (cycleGraph 8).Connected ∧
      (cycleGraph 8).meanDist < (7 / 8 : ℝ) * (pathGraph 7).meanDist := by
  refine ⟨⟨⟨⟨Fin.castSucc, Fin.castSucc_injective 7⟩, fun {a b} ↦ ?_⟩⟩,
    connected_pathGraph_add_one 6, connected_cycleGraph_add_one, ?_⟩
  · revert a b; decide
  · have hcyc : (cycleGraph 8).meanDist = 16 / 7 := by
      rw [show (8 : ℕ) = 2 * 4 from rfl, meanDist_cycleGraph_two_mul (n := 4) (by norm_num)]
      norm_num
    rw [hcyc, meanDist_pathGraph_seven]
    norm_num

private noncomputable def cycleEightEraseSevenIsoPathSeven :
    ((cycleGraph 8).induce
        ((Finset.univ.erase (7 : Fin 8) : Finset (Fin 8)) : Set (Fin 8))) ≃g
      pathGraph 7 := by
  have hmem : ∀ i : Fin 7, i.castSucc ∈
      ((Finset.univ.erase (7 : Fin 8) : Finset (Fin 8)) : Set (Fin 8)) := fun i ↦
    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Fin.ne_of_lt i.isLt, Finset.mem_univ _⟩)
  have hinv : ∀ x : ((Finset.univ.erase (7 : Fin 8) : Finset (Fin 8)) : Set (Fin 8)),
      x.1.val < 7 := fun x ↦ by
    have hne : x.1 ≠ 7 := (Finset.mem_erase.mp (Finset.mem_coe.mp x.2)).1
    have hlt : x.1.val < 8 := x.1.isLt
    have hne' : x.1.val ≠ 7 := fun h ↦ hne (Fin.ext h)
    omega
  refine
    { toFun := fun x ↦ ⟨x.1.val, hinv x⟩
      invFun := fun i ↦ ⟨i.castSucc, hmem i⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl
      map_rel_iff' := by
        intro x y
        change (pathGraph 7).Adj ⟨x.1.val, hinv x⟩ ⟨y.1.val, hinv y⟩ ↔
          (cycleGraph 8).Adj x.1 y.1
        have h : ∀ a b : Fin 7, (pathGraph 7).Adj a b ↔
            (cycleGraph 8).Adj a.castSucc b.castSucc := by
          decide
        have hx : (⟨x.1.val, hinv x⟩ : Fin 7).castSucc = x.1 := Fin.ext rfl
        have hy : (⟨y.1.val, hinv y⟩ : Fin 7).castSucc = y.1 := Fin.ext rfl
        simpa [hx, hy] using h ⟨x.1.val, hinv x⟩ ⟨y.1.val, hinv y⟩ }

/-- Counterexample showing that the `"if ... is not connected"` qualification in **Theorem 1**
(`main.tex:152`) and **Corollary 2** (`main.tex:170`) is false for intrinsic mean distance:
deleting vertex `7` from `C_8` (`cycleGraph 8`) produces an induced subgraph isomorphic to
connected `P_7` (`pathGraph 7`), yet `(cycleGraph 8).meanDist = 16 / 7 < 7 / 3 = (7 / 8) * L(P_7)`.
-/
theorem not_thm1_cor2_intrinsic_meanDist :
    Nonempty
        (((cycleGraph 8).induce
            ((Finset.univ.erase (7 : Fin 8) : Finset (Fin 8)) : Set (Fin 8))) ≃g
          pathGraph 7) ∧
      ((cycleGraph 8).induce
          ((Finset.univ.erase (7 : Fin 8) : Finset (Fin 8)) : Set (Fin 8))).Connected ∧
      (cycleGraph 8).Connected ∧
      (cycleGraph 8).meanDist <
        (7 / 8 : ℝ) *
          ((cycleGraph 8).induce
            ((Finset.univ.erase (7 : Fin 8) : Finset (Fin 8)) : Set (Fin 8))).meanDist := by
  let e := cycleEightEraseSevenIsoPathSeven
  have hconn : ((cycleGraph 8).induce
      ((Finset.univ.erase (7 : Fin 8) : Finset (Fin 8)) : Set (Fin 8))).Connected := by
    have : Nonempty ((Finset.univ.erase (7 : Fin 8) : Finset (Fin 8)) : Set (Fin 8)) :=
      ⟨e.symm 0⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨w⟩ := (connected_pathGraph_add_one 6) (e x) (e y)
    exact ⟨(w.map e.symm.toHom).copy (e.left_inv x) (e.left_inv y)⟩
  have hmean : ((cycleGraph 8).induce
      ((Finset.univ.erase (7 : Fin 8) : Finset (Fin 8)) : Set (Fin 8))).meanDist =
      (pathGraph 7).meanDist :=
    e.meanDist_eq
  refine ⟨⟨e⟩, hconn, connected_cycleGraph_add_one, ?_⟩
  rw [hmean]
  exact not_thm2_intrinsic_meanDist.2.2.2

/-- Counterexample refuting the isolated-vertex equality remark in **Corollary 2**
(`main.tex:173`) when `G' ⊂ H` is a non-induced connected spanning subgraph: taking `G' = P_3`
inside `H = K_3` (`⊤ : SimpleGraph (Fin 3)`) and deleting the center `1` leaves `n = 2` isolated
vertices `{0, 2}` in `G'`, yet `(2 / 3) * L_H({0, 2}) = 2 / 3 < 1 = L_H(V(G'))`. -/
theorem not_cor2_eq_noninduced :
    pathGraph 3 ≤ (⊤ : SimpleGraph (Fin 3)) ∧
      (pathGraph 3).Connected ∧ (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (∀ s ∈ Finset.univ.erase (1 : Fin 3), ∀ t ∈ Finset.univ.erase (1 : Fin 3),
        ¬ (pathGraph 3).Adj s t) ∧
      ((Finset.univ.erase (1 : Fin 3)).card : ℝ) / ((Finset.univ : Finset (Fin 3)).card : ℝ) *
          (⊤ : SimpleGraph (Fin 3)).subsetMeanDist (Finset.univ.erase (1 : Fin 3)) <
        (⊤ : SimpleGraph (Fin 3)).subsetMeanDist (Finset.univ : Finset (Fin 3)) := by
  refine ⟨fun u v h ↦ h.ne, connected_pathGraph_add_one 2, connected_top, fun s hs t ht ↦ ?_,
    ?_⟩
  · revert s t hs ht; decide
  · have hcardE : (Finset.univ.erase (1 : Fin 3)).card = 2 := by decide
    have hcardU : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    have hsub : (⊤ : SimpleGraph (Fin 3)).subsetMeanDist (Finset.univ.erase (1 : Fin 3)) = 1 := by
      have hset : Finset.univ.erase (1 : Fin 3) = ({0, 2} : Finset (Fin 3)) := by decide
      rw [hset, subsetMeanDist_def]
      have hsum : ∑ s ∈ ({0, 2} : Finset (Fin 3)),
          ∑ t ∈ ({0, 2} : Finset (Fin 3)), ((⊤ : SimpleGraph (Fin 3)).dist s t : ℝ) = 2 := by
        have h02 : ((⊤ : SimpleGraph (Fin 3)).dist 0 2 : ℝ) = 1 := by
          rw [dist_eq_one_iff_adj.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2),
            Nat.cast_one]
        have h20 : ((⊤ : SimpleGraph (Fin 3)).dist 2 0 : ℝ) = 1 := by
          rw [dist_comm, h02]
        rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
          dist_self, dist_self, Nat.cast_zero, h02, h20]
        norm_num
      have hc2 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
      rw [hsum, hc2]
      norm_num
    rw [hcardE, hcardU, hsub, subsetMeanDist_univ_eq_meanDist, meanDist_top]
    norm_num

/-- Counterexample refuting the isolated-vertex equality remark at `n = 1` in **Theorem 1**
(`main.tex:162`) and **Corollary 2** (`main.tex:173`): deleting `1` from `K_2`
(`⊤ : SimpleGraph (Fin 2)`) leaves `n = 1` isolated vertex `{0}`, yet `(1 / 2) * 0 = 0 < 1`. -/
theorem not_thm1_cor2_eq_card_one :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      (∀ s ∈ Finset.univ.erase (1 : Fin 2), ∀ t ∈ Finset.univ.erase (1 : Fin 2),
        ¬ (⊤ : SimpleGraph (Fin 2)).Adj s t) ∧
      ((Finset.univ.erase (1 : Fin 2)).card : ℝ) / ((Finset.univ : Finset (Fin 2)).card : ℝ) *
          (⊤ : SimpleGraph (Fin 2)).subsetMeanDist (Finset.univ.erase (1 : Fin 2)) <
        (⊤ : SimpleGraph (Fin 2)).meanDist := by
  refine ⟨connected_top, fun s hs t ht ↦ ?_, ?_⟩
  · revert s t hs ht; decide
  · have hle : (Finset.univ.erase (1 : Fin 2)).card ≤ 1 := by decide
    rw [subsetMeanDist_of_card_le_one hle, mul_zero, meanDist_top]
    norm_num

end NeighborhoodMeanDist

end Papers.arxiv_2412_03601
