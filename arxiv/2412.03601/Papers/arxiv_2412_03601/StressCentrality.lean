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

public import «Papers».arxiv_2412_03601.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean Distance, Stress Centrality, and Clustering Coefficient Relations

This module formalizes the stress-centrality relations from Section 3 of Mikhail Tuzhilin,
*"Relations between average shortest path length and another centralities in graphs"*
(`arXiv:2412.03601v1`), using the canonical `SimpleGraph.meanDist`,
`SimpleGraph.stressCentrality`, `SimpleGraph.vertexClusteringCoeff`,
`SimpleGraph.localClusteringCoeff`, `SimpleGraph.pendantCount`, and `SimpleGraph.IsGeodetic`
APIs under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2412.03601».isGeodetic_meanDist_eq_one_add_avg_stressCentrality` (Theorem 4):
  for a finite geodetic graph on `n ≥ 2` vertices,
  `L(G) = 1 + (∑ i, Str(i)) / (n * (n - 1))`.
* `Papers.«arxiv-2412.03601».connected_meanDist_le_one_add_avg_stressCentrality` (Corollary 4):
  for every finite connected graph, `L(G) ≤ 1 + (∑ i, Str(i)) / (n * (n - 1))`.
* `Papers.«arxiv-2412.03601».one_sub_vertexClusteringCoeff_le_stress_div` and
  `Papers.«arxiv-2412.03601».one_sub_vertexClusteringCoeff_eq_stress_div_of_diam_eq_two`:
  vertexwise bound `1 - c_i ≤ Str(i) / (d_i * (d_i - 1))` for `d_i ≥ 2`, with equality when
  `G.diam = 2`.
* `Papers.«arxiv-2412.03601».localClusteringCoeff_ge_one_sub_avg_stress_of_no_pendant` and
  `Papers.«arxiv-2412.03601».localClusteringCoeff_eq_one_sub_avg_stress_of_diam_eq_two`
  (Theorem 5): average clustering bound `C_WS(G) ≥ 1 - (1 / n) * ∑ i, Str(i) / (d_i * (d_i - 1))`
  for pendant-free graphs on `n ≥ 2` vertices, with equality when `G.diam = 2`.
* `Papers.«arxiv-2412.03601».localClusteringCoeff_ge_one_sub_avg_stress_sub_pendantRatio`
  (Corollary 5): general connected graph bound subtracting `pendantCount / n`.
* `Papers.«arxiv-2412.03601».cycleGraph_five_stress_clustering_witness`: concrete `cycleGraph 5`
  witness satisfying all hypotheses and achieving equality in Theorems 4 and 5.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.03601v1`), Section 3:
Theorem 4 (`\label{thm1}`, lines `245–265`), Corollary 4 (lines `267–272`), Theorem 5
(`\label{thm2}`, lines `277–296`), and Corollary 5 (lines `298–306`).
-/

public section

namespace Papers.arxiv_2412_03601

open SimpleGraph

section GeodesicStressMeanDist

variable {V : Type*}

private lemma card_internal_support_of_isPath {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (hne : u ≠ v) [DecidableEq V] :
    (p.support.toFinset.filter fun i ↦ i ≠ u ∧ i ≠ v).card + 1 = p.length := by
  have hcard : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support]
  have hu : u ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have hv : v ∈ p.support.toFinset := List.mem_toFinset.mpr p.end_mem_support
  have hfilt : p.support.toFinset.filter (fun i ↦ i ≠ u ∧ i ≠ v) =
      (p.support.toFinset.erase u).erase v := by
    ext i; simp [and_comm, and_left_comm, and_assoc]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hv⟩),
    Finset.card_erase_of_mem hu, hcard]
  have hpos : 1 ≤ p.length := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  omega

private lemma dist_sub_one_le_sum_geodesicCountThrough [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {s t : V} (hst : s ≠ t) :
    G.dist s t - 1 ≤ ∑ i : V, if i ≠ s ∧ i ≠ t then G.geodesicCountThrough s t i else 0 := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist s t
  have hgeod : p.IsGeodesic := Walk.isGeodesic_iff.mpr hp
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  let S := p.support.toFinset.filter fun i ↦ i ≠ s ∧ i ≠ t
  have hcard : S.card = G.dist s t - 1 := by
    have hc := card_internal_support_of_isPath p hpath hst
    dsimp only [S]; omega
  have hle : ∑ _i ∈ S, 1 ≤
      ∑ i : V, if i ≠ s ∧ i ≠ t then G.geodesicCountThrough s t i else 0 := by
    calc ∑ _i ∈ S, 1
        ≤ ∑ i ∈ S, if i ≠ s ∧ i ≠ t then G.geodesicCountThrough s t i else 0 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hmem : i ∈ p.support := List.mem_toFinset.mp (Finset.mem_filter.mp hi).1
          have hne : i ≠ s ∧ i ≠ t := (Finset.mem_filter.mp hi).2
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hne).elim), geodesicCountThrough_def]
          exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
            ⟨(G.mem_geodesicWalksFinset_iff p).mpr hgeod, hmem⟩⟩
      _ ≤ ∑ i : V, if i ≠ s ∧ i ≠ t then G.geodesicCountThrough s t i else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  simpa [S, hcard] using hle

private lemma dist_sub_one_eq_sum_geodesicCountThrough [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsGeodetic) {s t : V} (hst : s ≠ t) :
    G.dist s t - 1 = ∑ i : V, if i ≠ s ∧ i ≠ t then G.geodesicCountThrough s t i else 0 := by
  let p := (hG.2 s t).choose
  have hp : p.IsGeodesic := (hG.2 s t).choose_spec.1
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  let S := p.support.toFinset.filter fun i ↦ i ≠ s ∧ i ≠ t
  have hcard : S.card = G.dist s t - 1 := by
    have hc := card_internal_support_of_isPath p hpath hst
    have hlen : p.length = G.dist s t := Walk.isGeodesic_iff.mp hp
    dsimp only [S]; omega
  have hsum : (∑ i : V, if i ≠ s ∧ i ≠ t then G.geodesicCountThrough s t i else 0) =
      ∑ _i ∈ S, 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hmem : i ∈ p.support := List.mem_toFinset.mp (Finset.mem_filter.mp hi).1
      have hne : i ≠ s ∧ i ≠ t := (Finset.mem_filter.mp hi).2
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hne).elim), hG.geodesicCountThrough_eq_ite s t i]
      change (if i ∈ p.support then 1 else 0) = 1
      exact ite_eq_left_iff.mpr (fun h ↦ (h hmem).elim)
    · intro i _ hiS
      by_cases hne : i ≠ s ∧ i ≠ t
      · have hnot : i ∉ p.support := fun hmem ↦ hiS (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr hmem, hne⟩)
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hne).elim), hG.geodesicCountThrough_eq_ite s t i]
        change (if i ∈ p.support then 1 else 0) = 0
        exact ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, hcard]

private lemma sum_offDiag_geodesicCountThrough_eq_sum_stressCentrality [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) :
    (∑ p ∈ (Finset.univ : Finset V).offDiag,
        ∑ i : V, if i ≠ p.1 ∧ i ≠ p.2 then (G.geodesicCountThrough p.1 p.2 i : ℝ) else 0) =
      ∑ i : V, (G.stressCentrality i : ℝ) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stressCentrality_def]
  push_cast
  have hoff : (Finset.univ : Finset V).offDiag =
      (Finset.univ : Finset (V × V)).filter fun p ↦ p.1 ≠ p.2 := by
    ext p; simp
  rw [hoff, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [ne_comm (a := i)]
  by_cases hst : s = t <;> simp [hst]

private lemma card_offDiag_univ_cast [Fintype V] :
    ((Finset.univ : Finset V).offDiag.card : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ]
  cases h : Fintype.card V with
  | zero => simp
  | succ n =>
    rw [Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring

/-- **Theorem 4** (`arXiv:2412.03601v1`, Section 3, Theorem 4): for a finite geodetic graph `G`
on `n ≥ 2` vertices, `G.meanDist = 1 + (∑ i, Str(i)) / (n * (n - 1))`. -/
theorem isGeodetic_meanDist_eq_one_add_avg_stressCentrality [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hG : G.IsGeodetic) :
    G.meanDist = 1 + (∑ i : V, (G.stressCentrality i : ℝ)) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  classical
  have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hden_ne : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ≠ 0 := by nlinarith only [hn]
  have hsum : ∑ p ∈ (Finset.univ : Finset V).offDiag, (G.dist p.1 p.2 : ℝ) =
      (Finset.univ : Finset V).offDiag.card + ∑ i : V, (G.stressCentrality i : ℝ) := by
    rw [← sum_offDiag_geodesicCountThrough_eq_sum_stressCentrality G]
    have hpt : ∀ p ∈ (Finset.univ : Finset V).offDiag, (G.dist p.1 p.2 : ℝ) = 1 +
        ∑ i : V, if i ≠ p.1 ∧ i ≠ p.2 then (G.geodesicCountThrough p.1 p.2 i : ℝ) else 0 := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hpos : 1 ≤ G.dist p.1 p.2 := hG.connected.pos_dist_of_ne hne
      have heqR : ((G.dist p.1 p.2 - 1 : ℕ) : ℝ) =
          ∑ i : V, if i ≠ p.1 ∧ i ≠ p.2 then (G.geodesicCountThrough p.1 p.2 i : ℝ) else 0 :=
        by exact_mod_cast dist_sub_one_eq_sum_geodesicCountThrough hG hne
      rw [Nat.cast_sub hpos, Nat.cast_one] at heqR
      linarith
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [meanDist_def, hsum, card_offDiag_univ_cast, add_div, div_self hden_ne]

/-- **Corollary 4** (`arXiv:2412.03601v1`, Section 3, Corollary 4): for any finite connected
simple graph `G`, `G.meanDist ≤ 1 + (∑ i, Str(i)) / (n * (n - 1))`. -/
theorem connected_meanDist_le_one_add_avg_stressCentrality [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.meanDist ≤ 1 + (∑ i : V, (G.stressCentrality i : ℝ)) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  classical
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hlt | hcard
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [meanDist_of_subsingleton]
    have hnonneg : 0 ≤ (∑ i : V, (G.stressCentrality i : ℝ)) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
      have h01 : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]
    linarith
  · have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    have hden_pos : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      nlinarith only [hn]
    have hpt : ∀ p ∈ (Finset.univ : Finset V).offDiag, (G.dist p.1 p.2 : ℝ) ≤ 1 +
        ∑ i : V, if i ≠ p.1 ∧ i ≠ p.2 then (G.geodesicCountThrough p.1 p.2 i : ℝ) else 0 := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hpos : 1 ≤ G.dist p.1 p.2 := hG.pos_dist_of_ne hne
      have hleR : ((G.dist p.1 p.2 - 1 : ℕ) : ℝ) ≤
          ∑ i : V, if i ≠ p.1 ∧ i ≠ p.2 then (G.geodesicCountThrough p.1 p.2 i : ℝ) else 0 := by
        exact_mod_cast dist_sub_one_le_sum_geodesicCountThrough hG hne
      rw [Nat.cast_sub hpos, Nat.cast_one] at hleR
      linarith
    have hsum : ∑ p ∈ (Finset.univ : Finset V).offDiag, (G.dist p.1 p.2 : ℝ) ≤
        (Finset.univ : Finset V).offDiag.card + ∑ i : V, (G.stressCentrality i : ℝ) := by
      have hs := Finset.sum_le_sum hpt
      rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        sum_offDiag_geodesicCountThrough_eq_sum_stressCentrality] at hs
    rw [meanDist_def]
    calc (∑ p ∈ (Finset.univ : Finset V).offDiag, (G.dist p.1 p.2 : ℝ)) /
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
        ≤ ((Finset.univ : Finset V).offDiag.card + ∑ i : V, (G.stressCentrality i : ℝ)) /
            ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hsum hden_pos.le
      _ = 1 + (∑ i : V, (G.stressCentrality i : ℝ)) /
            ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
          rw [card_offDiag_univ_cast, add_div, div_self hden_pos.ne']

end GeodesicStressMeanDist

section StressClustering

variable {V : Type*}

private lemma sum_neighbor_nonadj_add_triangleCountAt [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] (i : V) :
    (∑ j ∈ G.neighborFinset i, ∑ k ∈ G.neighborFinset i,
        if j ≠ k ∧ ¬ G.Adj j k then 1 else 0) + G.triangleCountAt i =
      G.degree i * (G.degree i - 1) := by
  rw [triangleCountAt_eq_sum_neighborFinset, ← Finset.sum_add_distrib]
  have hrow : ∀ j ∈ G.neighborFinset i,
      (∑ k ∈ G.neighborFinset i, if j ≠ k ∧ ¬ G.Adj j k then 1 else 0) +
        (∑ k ∈ G.neighborFinset i, if G.Adj j k then 1 else 0) = G.degree i - 1 := by
    intro j hj
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ k ∈ G.neighborFinset i,
        (if j ≠ k ∧ ¬ G.Adj j k then (1 : ℕ) else 0) + (if G.Adj j k then 1 else 0) =
          if k ≠ j then 1 else 0 := by
      intro k _
      by_cases hkj : k = j
      · subst hkj; simp
      · by_cases hadj : G.Adj j k <;> simp [hadj, hkj, Ne.symm hkj]
    have her : (G.neighborFinset i).filter (fun k ↦ k ≠ j) = (G.neighborFinset i).erase j := by
      ext k; simp [and_comm]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, her, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_erase_of_mem hj, card_neighborFinset_eq_degree]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]

private lemma sum_neighbor_nonadj_eq_sum_univ [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] (i : V) :
    (∑ j ∈ G.neighborFinset i, ∑ k ∈ G.neighborFinset i,
        if j ≠ k ∧ ¬ G.Adj j k then 1 else 0) =
      ∑ s : V, ∑ t : V, if G.Adj i s ∧ G.Adj i t ∧ s ≠ t ∧ ¬ G.Adj s t then 1 else 0 := by
  have ha : (∑ s : V, ∑ t : V,
        if G.Adj i s ∧ G.Adj i t ∧ s ≠ t ∧ ¬ G.Adj s t then 1 else 0) =
      ∑ s : V, if s ∈ G.neighborFinset i then
        ∑ t ∈ G.neighborFinset i, if s ≠ t ∧ ¬ G.Adj s t then 1 else 0 else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s ∈ G.neighborFinset i
    · have his : G.Adj i s := (G.mem_neighborFinset i s).mp hs
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hs).elim)]
      rw [← Finset.sum_filter (s := Finset.univ),
        ← Finset.sum_filter (s := G.neighborFinset i)]
      congr 1
      ext t
      simp [his, G.mem_neighborFinset]
    · have hnis : ¬ G.Adj i s := fun h ↦ hs ((G.mem_neighborFinset i s).mpr h)
      simp [hs, hnis]
  rw [ha, ← Finset.sum_filter]
  have hf : Finset.univ.filter (fun s ↦ s ∈ G.neighborFinset i) = G.neighborFinset i := by
    ext s; simp
  rw [hf]

private lemma nonadj_neighbor_pair_geodesicCountThrough_eq_one [Fintype V]
    {G : SimpleGraph V} {i j k : V} (hij : G.Adj i j) (hik : G.Adj i k) (hjk : j ≠ k)
    (hna : ¬ G.Adj j k) : G.geodesicCountThrough j k i = 1 := by
  classical
  let w₀ : G.Walk j k := Walk.cons hij.symm (Walk.cons hik Walk.nil)
  have hd_le : G.dist j k ≤ 2 := G.dist_le w₀
  have hne0 : G.dist j k ≠ 0 := fun h0 ↦ by
    obtain ⟨p, hp⟩ := w₀.reachable.exists_walk_length_eq_dist
    rw [h0] at hp
    cases p with
    | nil => exact hjk rfl
    | cons _ _ => simp at hp
  have hne1 : G.dist j k ≠ 1 := fun h1 ↦ hna (G.dist_eq_one_iff_adj.mp h1)
  have hd : G.dist j k = 2 := by omega
  have hw₀_geod : w₀.IsGeodesic := Walk.isGeodesic_iff.mpr (by simp [w₀, hd])
  have hw₀_mem : i ∈ w₀.support := by simp [w₀]
  have hset : (G.geodesicWalksFinset j k).filter (fun p ↦ i ∈ p.support) = {w₀} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
      ⟨(G.mem_geodesicWalksFinset_iff w₀).mpr hw₀_geod, hw₀_mem⟩, fun p hp ↦ ?_⟩
    rw [Finset.mem_filter, mem_geodesicWalksFinset_iff, Walk.isGeodesic_iff] at hp
    have hlen : p.length = 2 := hp.1.trans hd
    cases p with
    | nil => simp at hlen
    | @cons _ m _ h₁ q =>
      cases q with
      | nil => simp at hlen
      | cons h₂ r =>
        cases r with
        | nil =>
          have hm : m = i := by
            have hsup := hp.2
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hsup
            rcases hsup with rfl | rfl | rfl
            · exact (hij.ne rfl).elim
            · rfl
            · exact (hik.ne rfl).elim
          subst hm; rfl
        | cons _ _ => simp at hlen
  rw [geodesicCountThrough_def, hset, Finset.card_singleton]

private lemma geodesicCountThrough_eq_zero_of_diam_eq_two [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hdiam : G.diam = 2) {i s t : V} (hst : s ≠ t) (hsi : s ≠ i)
    (hti : t ≠ i) (hnot : ¬ (G.Adj i s ∧ G.Adj i t ∧ ¬ G.Adj s t)) :
    G.geodesicCountThrough s t i = 0 := by
  classical
  have : Nonempty V := ⟨s⟩
  rw [geodesicCountThrough_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hmem
  have hp_geod : p.IsGeodesic := (G.mem_geodesicWalksFinset_iff p).mp hp
  have hle : G.dist s t ≤ 2 := hdiam ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hG)
  have hlen : p.length = G.dist s t := Walk.isGeodesic_iff.mp hp_geod
  cases p with
  | nil => exact (hst rfl).elim
  | @cons _ m _ h₁ q =>
    cases q with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hsi rfl
      · exact hti rfl
    | cons h₂ r =>
      cases r with
      | nil =>
        have hdist2 : G.dist s t = 2 := by simpa using hlen.symm
        have hna : ¬ G.Adj s t := fun hadj ↦ by
          have := G.dist_eq_one_iff_adj.mpr hadj; omega
        have hm : m = i := by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact (hsi rfl).elim
          · rfl
          · exact (hti rfl).elim
        subst hm
        exact hnot ⟨h₁.symm, h₂, hna⟩
      | cons _ _ =>
        simp only [Walk.length_cons] at hlen; omega

private lemma sum_neighbor_nonadj_le_stressCentrality [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] (i : V) :
    (∑ j ∈ G.neighborFinset i, ∑ k ∈ G.neighborFinset i,
        if j ≠ k ∧ ¬ G.Adj j k then 1 else 0) ≤ G.stressCentrality i := by
  rw [stressCentrality_def, sum_neighbor_nonadj_eq_sum_univ]
  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
  by_cases h : G.Adj i s ∧ G.Adj i t ∧ s ≠ t ∧ ¬ G.Adj s t
  · have hne : s ≠ t ∧ s ≠ i ∧ t ≠ i := ⟨h.2.2.1, h.1.ne.symm, h.2.1.ne.symm⟩
    rw [ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim),
      ite_eq_left_iff.mpr (fun h' ↦ (h' hne).elim),
      nonadj_neighbor_pair_geodesicCountThrough_eq_one h.1 h.2.1 h.2.2.1 h.2.2.2]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]
    exact Nat.zero_le _

private lemma stressCentrality_eq_sum_neighbor_nonadj_of_diam_eq_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V] (hG : G.Connected)
    (hdiam : G.diam = 2) (i : V) :
    G.stressCentrality i = ∑ j ∈ G.neighborFinset i, ∑ k ∈ G.neighborFinset i,
      if j ≠ k ∧ ¬ G.Adj j k then 1 else 0 := by
  have hge := sum_neighbor_nonadj_le_stressCentrality G i
  have hle : G.stressCentrality i ≤
      ∑ j ∈ G.neighborFinset i, ∑ k ∈ G.neighborFinset i,
        if j ≠ k ∧ ¬ G.Adj j k then 1 else 0 := by
    rw [stressCentrality_def, sum_neighbor_nonadj_eq_sum_univ]
    refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
    by_cases hne : s ≠ t ∧ s ≠ i ∧ t ≠ i
    · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hne).elim)]
      by_cases h : G.Adj i s ∧ G.Adj i t ∧ s ≠ t ∧ ¬ G.Adj s t
      · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim),
          nonadj_neighbor_pair_geodesicCountThrough_eq_one h.1 h.2.1 h.2.2.1 h.2.2.2]
      · have hnot : ¬ (G.Adj i s ∧ G.Adj i t ∧ ¬ G.Adj s t) :=
          fun h' ↦ h ⟨h'.1, h'.2.1, hne.1, h'.2.2⟩
        rw [geodesicCountThrough_eq_zero_of_diam_eq_two hG hdiam hne.1 hne.2.1 hne.2.2 hnot]
        exact Nat.zero_le _
    · rw [ite_eq_right_iff.mpr (fun h' ↦ (hne h').elim)]
      exact Nat.zero_le _
  exact le_antisymm hle hge

private lemma degree_mul_pred_cast [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    ((G.degree i * (G.degree i - 1) : ℕ) : ℝ) =
      (G.degree i : ℝ) * ((G.degree i : ℝ) - 1) := by
  cases G.degree i with
  | zero => simp
  | succ d => push_cast; ring

/-- Vertexwise stress-clustering inequality: for any vertex `i` with `2 ≤ G.degree i`,
`1 - c_i ≤ Str(i) / (d_i * (d_i - 1))`. -/
theorem one_sub_vertexClusteringCoeff_le_stress_div [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i : V} (hdeg : 2 ≤ G.degree i) :
    1 - G.vertexClusteringCoeff i ≤
      (G.stressCentrality i : ℝ) / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1)) := by
  classical
  have hd : (2 : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hdeg
  have hden_pos : 0 < (G.degree i : ℝ) * ((G.degree i : ℝ) - 1) := by nlinarith only [hd]
  have hsum_nat := sum_neighbor_nonadj_add_triangleCountAt G i
  have hle_nat := sum_neighbor_nonadj_le_stressCentrality G i
  have hbound : (G.degree i : ℝ) * ((G.degree i : ℝ) - 1) - (G.triangleCountAt i : ℝ) ≤
      (G.stressCentrality i : ℝ) := by
    have h2 : ((G.degree i * (G.degree i - 1) : ℕ) : ℝ) ≤
        (G.stressCentrality i : ℝ) + (G.triangleCountAt i : ℝ) := by
      exact_mod_cast (by omega : G.degree i * (G.degree i - 1) ≤
        G.stressCentrality i + G.triangleCountAt i)
    rw [degree_mul_pred_cast] at h2
    linarith
  rw [vertexClusteringCoeff_def, degree_mul_pred_cast, one_sub_div hden_pos.ne']
  exact div_le_div_of_nonneg_right hbound hden_pos.le

/-- Vertexwise stress-clustering equality for diameter-2 connected graphs: for any vertex `i` with
`2 ≤ G.degree i` in a connected graph `G` with `G.diam = 2`,
`1 - c_i = Str(i) / (d_i * (d_i - 1))`. -/
theorem one_sub_vertexClusteringCoeff_eq_stress_div_of_diam_eq_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hdiam : G.diam = 2)
    {i : V} (hdeg : 2 ≤ G.degree i) :
    1 - G.vertexClusteringCoeff i =
      (G.stressCentrality i : ℝ) / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1)) := by
  classical
  have hd : (2 : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hdeg
  have hden_pos : 0 < (G.degree i : ℝ) * ((G.degree i : ℝ) - 1) := by nlinarith only [hd]
  have hsum_nat := sum_neighbor_nonadj_add_triangleCountAt G i
  have heq_nat := stressCentrality_eq_sum_neighbor_nonadj_of_diam_eq_two hG hdiam i
  have heq : (G.degree i : ℝ) * ((G.degree i : ℝ) - 1) - (G.triangleCountAt i : ℝ) =
      (G.stressCentrality i : ℝ) := by
    have h2 : ((G.degree i * (G.degree i - 1) : ℕ) : ℝ) =
        (G.stressCentrality i : ℝ) + (G.triangleCountAt i : ℝ) := by
      exact_mod_cast (by omega : G.degree i * (G.degree i - 1) =
        G.stressCentrality i + G.triangleCountAt i)
    rw [degree_mul_pred_cast] at h2
    linarith
  rw [vertexClusteringCoeff_def, degree_mul_pred_cast, one_sub_div hden_pos.ne', heq]

private lemma one_le_degree_of_connected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hG : G.Connected) (i : V) : 1 ≤ G.degree i := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨p⟩ := hG i j
  cases p with
  | nil => exact (hji rfl).elim
  | @cons _ w _ hadj _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset i w).mpr hadj⟩

private lemma two_le_card_of_connected_of_diam_eq_two [Fintype V] {G : SimpleGraph V}
    (hdiam : G.diam = 2) : 2 ≤ Fintype.card V := by
  by_contra hlt
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hed : G.ediam = 0 := le_antisymm (ediam_le_of_edist_le fun u v ↦ by
    rw [Subsingleton.elim u v, SimpleGraph.edist_self]) bot_le
  have hd0 : G.diam = 0 := by rw [diam, hed]; rfl
  omega

/-- **Theorem 5** (`arXiv:2412.03601v1`, Section 3, Theorem 5): for a finite connected graph `G`
on `n ≥ 2` vertices with no pendant vertices,
`1 - (∑ i, Str(i) / (d_i * (d_i - 1))) / n ≤ C_WS(G)`. -/
theorem localClusteringCoeff_ge_one_sub_avg_stress_of_no_pendant [Fintype V]
    {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V) (hG : G.Connected) [DecidableRel G.Adj]
    (hnopend : ∀ i : V, ¬ G.IsPendant i) :
    1 - (∑ i : V, (G.stressCentrality i : ℝ) /
        ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / (Fintype.card V : ℝ) ≤
      G.localClusteringCoeff := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ i : V, 1 - (G.stressCentrality i : ℝ) /
      ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1)) ≤ G.vertexClusteringCoeff i := by
    intro i
    have h1 := one_le_degree_of_connected hcard hG i
    have hne1 : G.degree i ≠ 1 := fun heq ↦ hnopend i ((G.isPendant_iff).mpr heq)
    linarith [one_sub_vertexClusteringCoeff_le_stress_div G (by omega : 2 ≤ G.degree i)]
  have hsum : (Fintype.card V : ℝ) - ∑ i : V, (G.stressCentrality i : ℝ) /
      ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1)) ≤ ∑ i : V, G.vertexClusteringCoeff i := by
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i
    simpa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] using hs
  rw [localClusteringCoeff_def]
  calc 1 - (∑ i : V, (G.stressCentrality i : ℝ) /
        ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / (Fintype.card V : ℝ)
      = ((Fintype.card V : ℝ) - ∑ i : V, (G.stressCentrality i : ℝ) /
          ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / (Fintype.card V : ℝ) := by
        rw [sub_div, div_self hn_pos.ne']
    _ ≤ (∑ i : V, G.vertexClusteringCoeff i) / (Fintype.card V : ℝ) :=
        div_le_div_of_nonneg_right hsum hn_pos.le

/-- **Theorem 5 equality case** (`arXiv:2412.03601v1`, Section 3, Theorem 5 remark): for a finite
connected pendant-free graph `G` with `G.diam = 2`,
`C_WS(G) = 1 - (∑ i, Str(i) / (d_i * (d_i - 1))) / n`. -/
theorem localClusteringCoeff_eq_one_sub_avg_stress_of_diam_eq_two [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) [DecidableRel G.Adj] (hdiam : G.diam = 2)
    (hnopend : ∀ i : V, ¬ G.IsPendant i) :
    G.localClusteringCoeff =
      1 - (∑ i : V, (G.stressCentrality i : ℝ) /
        ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / (Fintype.card V : ℝ) := by
  have hcard : 2 ≤ Fintype.card V := two_le_card_of_connected_of_diam_eq_two hdiam
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ i : V, G.vertexClusteringCoeff i = 1 - (G.stressCentrality i : ℝ) /
      ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1)) := by
    intro i
    have h1 := one_le_degree_of_connected hcard hG i
    have hne1 : G.degree i ≠ 1 := fun heq ↦ hnopend i ((G.isPendant_iff).mpr heq)
    linarith [one_sub_vertexClusteringCoeff_eq_stress_div_of_diam_eq_two hG hdiam
      (by omega : 2 ≤ G.degree i)]
  rw [localClusteringCoeff_def, Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sub_div, div_self hn_pos.ne']

/-- **Corollary 5** (`arXiv:2412.03601v1`, Section 3, Corollary 5): for any finite connected
simple graph `G` on `n ≥ 2` vertices (using `x / 0 = 0` at pendant vertices),
`1 - (∑ i, Str(i) / (d_i * (d_i - 1))) / n - pendantCount / n ≤ C_WS(G)`. -/
theorem localClusteringCoeff_ge_one_sub_avg_stress_sub_pendantRatio [Fintype V]
    {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V) (hG : G.Connected) [DecidableRel G.Adj] :
    1 - (∑ i : V, (G.stressCentrality i : ℝ) /
        ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / (Fintype.card V : ℝ) -
      (G.pendantCount : ℝ) / (Fintype.card V : ℝ) ≤ G.localClusteringCoeff := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ i : V, 1 - (G.stressCentrality i : ℝ) /
      ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1)) -
      (if G.IsPendant i then (1 : ℝ) else 0) ≤ G.vertexClusteringCoeff i := by
    intro i
    by_cases hp : G.IsPendant i
    · have hdeg1 : G.degree i = 1 := (G.isPendant_iff).mp hp
      have hc0 : G.vertexClusteringCoeff i = 0 :=
        G.vertexClusteringCoeff_eq_zero_of_degree_le_one (by omega)
      simp [hdeg1, hc0]
    · have h1 := one_le_degree_of_connected hcard hG i
      have hne1 : G.degree i ≠ 1 := fun heq ↦ hp ((G.isPendant_iff).mpr heq)
      have hle := one_sub_vertexClusteringCoeff_le_stress_div G (by omega : 2 ≤ G.degree i)
      simp only [hp, ↓reduceIte, sub_zero]
      linarith
  have hpend : (∑ i : V, if G.IsPendant i then (1 : ℝ) else 0) = (G.pendantCount : ℝ) := by
    rw [pendantCount_def, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum : (Fintype.card V : ℝ) - (∑ i : V, (G.stressCentrality i : ℝ) /
      ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) - (G.pendantCount : ℝ) ≤
      ∑ i : V, G.vertexClusteringCoeff i := by
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hpend] at hs
    exact hs
  rw [localClusteringCoeff_def]
  calc 1 - (∑ i : V, (G.stressCentrality i : ℝ) /
        ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / (Fintype.card V : ℝ) -
      (G.pendantCount : ℝ) / (Fintype.card V : ℝ)
      = ((Fintype.card V : ℝ) - (∑ i : V, (G.stressCentrality i : ℝ) /
          ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) - (G.pendantCount : ℝ)) /
          (Fintype.card V : ℝ) := by
        rw [sub_div, sub_div, div_self hn_pos.ne']
    _ ≤ (∑ i : V, G.vertexClusteringCoeff i) / (Fintype.card V : ℝ) :=
        div_le_div_of_nonneg_right hsum hn_pos.le

end StressClustering

section CycleFiveWitness

/-- Concrete witness on `cycleGraph 5` (`Fin 5`): geodetic, `diam = 2`, pendant-free,
`localClusteringCoeff = 0`, `meanDist = 3 / 2`, and achieving equality in Theorems 4 and 5. -/
theorem cycleGraph_five_stress_clustering_witness :
    (cycleGraph 5).IsGeodetic ∧ (cycleGraph 5).diam = 2 ∧
      (∀ i : Fin 5, ¬ (cycleGraph 5).IsPendant i) ∧
      (cycleGraph 5).pendantCount = 0 ∧
      (cycleGraph 5).localClusteringCoeff = 0 ∧
      (cycleGraph 5).meanDist = 3 / 2 ∧
      (cycleGraph 5).meanDist = 1 + (∑ i : Fin 5, ((cycleGraph 5).stressCentrality i : ℝ)) /
        ((Fintype.card (Fin 5) : ℝ) * ((Fintype.card (Fin 5) : ℝ) - 1)) ∧
      (cycleGraph 5).localClusteringCoeff =
        1 - (∑ i : Fin 5, ((cycleGraph 5).stressCentrality i : ℝ) /
          (((cycleGraph 5).degree i : ℝ) * (((cycleGraph 5).degree i : ℝ) - 1))) /
          (Fintype.card (Fin 5) : ℝ) := by
  classical
  have hgeod : (cycleGraph 5).IsGeodetic := isGeodetic_cycleGraph_five
  have hdiam : (cycleGraph 5).diam = 2 := diam_cycleGraph_five
  have hdeg2 : ∀ i : Fin 5, (cycleGraph 5).degree i = 2 := fun i ↦ by
    rw [← card_neighborFinset_eq_degree]; revert i; decide
  have hnopend : ∀ i : Fin 5, ¬ (cycleGraph 5).IsPendant i := fun i hp ↦ by
    have := hdeg2 i; have := (cycleGraph 5).isPendant_iff.mp hp; omega
  have hpend0 : (cycleGraph 5).pendantCount = 0 := by
    rw [pendantCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ ↦ hnopend i
  have htri0 : ∀ i : Fin 5, (cycleGraph 5).triangleCountAt i = 0 := fun i ↦ by
    rw [triangleCountAt_def]; revert i; decide
  have hclust0 : (cycleGraph 5).localClusteringCoeff = 0 := by
    rw [localClusteringCoeff_def]
    have hvc : ∀ i : Fin 5, (cycleGraph 5).vertexClusteringCoeff i = 0 := fun i ↦ by
      rw [vertexClusteringCoeff_def, htri0 i, Nat.cast_zero, zero_div]
    simp [hvc]
  have hdist01 : (cycleGraph 5).dist 0 1 = 1 := (cycleGraph 5).dist_eq_one_iff_adj.mpr (by decide)
  have hdist04 : (cycleGraph 5).dist 0 4 = 1 := (cycleGraph 5).dist_eq_one_iff_adj.mpr (by decide)
  have hdist2 : ∀ v m : Fin 5, (cycleGraph 5).Adj 0 m → (cycleGraph 5).Adj m v → 0 ≠ v →
      ¬ (cycleGraph 5).Adj 0 v → (cycleGraph 5).dist 0 v = 2 := fun v m h0m hmv hne hna ↦ by
    have hle : (cycleGraph 5).dist 0 v ≤ 2 :=
      (cycleGraph 5).dist_le (Walk.cons h0m (Walk.cons hmv .nil))
    have hpos : 0 < (cycleGraph 5).dist 0 v := hgeod.connected.pos_dist_of_ne hne
    have hne1 : (cycleGraph 5).dist 0 v ≠ 1 := fun h1 ↦
      hna ((cycleGraph 5).dist_eq_one_iff_adj.mp h1)
    omega
  have hdist02 : (cycleGraph 5).dist 0 2 = 2 :=
    hdist2 2 1 (by decide) (by decide) (by decide) (by decide)
  have hdist03 : (cycleGraph 5).dist 0 3 = 2 :=
    hdist2 3 4 (by decide) (by decide) (by decide) (by decide)
  have hmean : (cycleGraph 5).meanDist = 3 / 2 := by
    rw [(cycleGraph_isVertexTransitive 5).meanDist_eq_sum_dist_div (by decide) (0 : Fin 5)]
    rw [Fin.sum_univ_five]
    simp only [SimpleGraph.dist_self, hdist01, hdist02, hdist03, hdist04, Fintype.card_fin]
    norm_num
  exact ⟨hgeod, hdiam, hnopend, hpend0, hclust0, hmean,
    isGeodetic_meanDist_eq_one_add_avg_stressCentrality (G := cycleGraph 5) (by decide) hgeod,
    localClusteringCoeff_eq_one_sub_avg_stress_of_diam_eq_two (G := cycleGraph 5)
      hgeod.connected hdiam hnopend⟩

end CycleFiveWitness

end Papers.arxiv_2412_03601
