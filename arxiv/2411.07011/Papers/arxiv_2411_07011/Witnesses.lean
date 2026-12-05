module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Dufoulon, Gopal Pandurangan, Peter
   Robinson, Michele Scquizzato, "The Singular Optimality of Distributed Computation in LOCAL",
   arXiv:2411.07011, https://arxiv.org/abs/2411.07011. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07011.RandomizedLeader
public import Papers.arxiv_2411_07011.DeterministicBFS
public import Papers.arxiv_2411_07011.DeterministicLeader
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Non-Degenerate Intended-Domain Witnesses (`cycleGraph 4`)

This module provides unconditional, non-degenerate joint-hypothesis witnesses on the 4-cycle
`SimpleGraph.cycleGraph 4` (`n = 4`, diameter `D = 2`, injective vertex IDs `Fin.val`), verifying
that every headline structure and theorem in `Papers.arxiv_2411_07011` is jointly satisfiable on
a nontrivial connected graph with nontrivial clusters and nonempty outer boundaries.

## Main results

- `Papers.arxiv_2411_07011.witness_sparseNeighborhoodCover`
- `Papers.arxiv_2411_07011.witness_all_main_theorems`
-/

public section

namespace Papers.arxiv_2411_07011

section NonDegenerateWitnesses

/-- The 4-cycle on `Fin 4`, used as a non-degenerate connected intended-domain witness
(`n = 4`, diameter `D = 2`, girth `4`, proper radius-1 balls with nonempty outer boundary). -/
abbrev witnessC4 : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4

private lemma witnessC4_adj_01 : witnessC4.Adj 0 1 := by decide
private lemma witnessC4_adj_12 : witnessC4.Adj 1 2 := by decide
private lemma witnessC4_adj_23 : witnessC4.Adj 2 3 := by decide
private lemma witnessC4_adj_30 : witnessC4.Adj 3 0 := by decide

private lemma witnessC4_dist_le_two (u v : Fin 4) : witnessC4.dist u v ≤ 2 := by
  fin_cases u <;> fin_cases v
  · simp
  · exact (witnessC4.dist_le (SimpleGraph.Walk.cons witnessC4_adj_01 .nil)).trans (by decide)
  · exact witnessC4.dist_le (SimpleGraph.Walk.cons witnessC4_adj_01
      (SimpleGraph.Walk.cons witnessC4_adj_12 .nil))
  · exact (witnessC4.dist_le (SimpleGraph.Walk.cons witnessC4_adj_30.symm .nil)).trans (by decide)
  · exact (witnessC4.dist_le (SimpleGraph.Walk.cons witnessC4_adj_01.symm .nil)).trans (by decide)
  · simp
  · exact (witnessC4.dist_le (SimpleGraph.Walk.cons witnessC4_adj_12 .nil)).trans (by decide)
  · exact witnessC4.dist_le (SimpleGraph.Walk.cons witnessC4_adj_12
      (SimpleGraph.Walk.cons witnessC4_adj_23 .nil))
  · exact witnessC4.dist_le (SimpleGraph.Walk.cons witnessC4_adj_12.symm
      (SimpleGraph.Walk.cons witnessC4_adj_01.symm .nil))
  · exact (witnessC4.dist_le (SimpleGraph.Walk.cons witnessC4_adj_12.symm .nil)).trans (by decide)
  · simp
  · exact (witnessC4.dist_le (SimpleGraph.Walk.cons witnessC4_adj_23 .nil)).trans (by decide)
  · exact (witnessC4.dist_le (SimpleGraph.Walk.cons witnessC4_adj_30 .nil)).trans (by decide)
  · exact witnessC4.dist_le (SimpleGraph.Walk.cons witnessC4_adj_23.symm
      (SimpleGraph.Walk.cons witnessC4_adj_12.symm .nil))
  · exact (witnessC4.dist_le (SimpleGraph.Walk.cons witnessC4_adj_23.symm .nil)).trans (by decide)
  · simp

private lemma witnessC4_connected : witnessC4.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact ⟨SimpleGraph.Walk.cons witnessC4_adj_01 .nil⟩
  · exact ⟨SimpleGraph.Walk.cons witnessC4_adj_01 (SimpleGraph.Walk.cons witnessC4_adj_12 .nil)⟩
  · exact ⟨SimpleGraph.Walk.cons witnessC4_adj_30.symm .nil⟩
  · exact ⟨SimpleGraph.Walk.cons witnessC4_adj_01.symm .nil⟩
  · exact SimpleGraph.Reachable.refl _
  · exact ⟨SimpleGraph.Walk.cons witnessC4_adj_12 .nil⟩
  · exact ⟨SimpleGraph.Walk.cons witnessC4_adj_12 (SimpleGraph.Walk.cons witnessC4_adj_23 .nil)⟩
  · exact ⟨SimpleGraph.Walk.cons witnessC4_adj_12.symm
      (SimpleGraph.Walk.cons witnessC4_adj_01.symm .nil)⟩
  · exact ⟨SimpleGraph.Walk.cons witnessC4_adj_12.symm .nil⟩
  · exact SimpleGraph.Reachable.refl _
  · exact ⟨SimpleGraph.Walk.cons witnessC4_adj_23 .nil⟩
  · exact ⟨SimpleGraph.Walk.cons witnessC4_adj_30 .nil⟩
  · exact ⟨SimpleGraph.Walk.cons witnessC4_adj_23.symm
      (SimpleGraph.Walk.cons witnessC4_adj_12.symm .nil)⟩
  · exact ⟨SimpleGraph.Walk.cons witnessC4_adj_23.symm .nil⟩
  · exact SimpleGraph.Reachable.refl _

/-- Non-degenerate radius-1 BFS cluster tree rooted at `0` in `witnessC4`, having `3` internal
vertices (`{0, 1, 3}`) and nonempty outer boundary (`{2}`). -/
noncomputable def witnessClusterTree : ClusterTree witnessC4 :=
  bfsClusterTree witnessC4 Fin.val 0 1

/-- Non-degenerate `(2, 1)`-sparse neighborhood cover of `witnessC4` formed by the four radius-1
BFS trees (`depth ≤ 1`, `overlap ≤ 4`, each 1-ball covered). -/
noncomputable def witness_sparseNeighborhoodCover :
    SparseNeighborhoodCover witnessC4 2 1 1 4 where
  numClusters := 4
  cluster i := bfsClusterTree witnessC4 Fin.val i 1
  depth_le i := le_of_eq (bfsClusterTree_verts_and_level witnessC4 Fin.val i 1).2.1
  overlap_le v := by
    calc
      (Finset.univ.filter fun i : Fin 4 ↦
          v ∈ (bfsClusterTree witnessC4 Fin.val i 1).verts).card
          ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
      _ = 4 := by decide
  covers_ball v := by
    refine ⟨v, ?_⟩
    rw [(bfsClusterTree_verts_and_level witnessC4 Fin.val v 1).1]

/-- Joint non-vacuity witness on `witnessC4` (`n = 4`, `D = 2`, `id = Fin.val`) simultaneously
instantiating all ten theorem-level results (`prop_broadcastConvergecast`,
`prop_outsideCommunication`, `prop_bfsExploration`, `lem_smallMaxDegreeOfCover`,
`lem_neighborhoodCover`, `thm_randomizedBFS`, `cor_randomizedLeader`, `lem_haeupler`,
`thm_deterministicResult`, `cor_deterministicLeader`) alongside `witness_sparseNeighborhoodCover`.
-/
theorem witness_all_main_theorems :
    let G := witnessC4
    let id : Fin 4 → ℕ := Fin.val
    let n := Fintype.card (Fin 4)
    let τ := witnessClusterTree
    (2 ≤ n ∧ G.Connected ∧ Function.Injective id ∧
      (∀ u v : Fin 4, G.dist u v ≤ 2) ∧ τ.depth ≤ 1 ∧ τ.outerBoundary.Nonempty) ∧
    (∃ (_ : SparseNeighborhoodCover G 2 1 1 4),
      ((∀ u ∈ τ.verts,
          (clusterBroadcastProtocol ℕ).run G id
            (fun v ↦ (τ.localView id v, if v = 0 then some 42 else none)) 1 u = some 42)) ∧
      ((∀ u ∈ (τ.augment id).verts,
          (clusterBroadcastProtocol ℕ).run G id
            (fun v ↦ ((τ.augment id).localView id v, if v = 0 then some 42 else none)) 2 u =
              some 42)) ∧
      ((bfsClusterTree G id 0 1).verts = G.metricBallFinset 0 1) ∧
      (∃ C_deg : ℝ, 0 < C_deg ∧
        ((coverCoinsPMF (Fin 4) (coverPhases 2 n) 1).toOuterMeasure
          { coins | ∀ v : Fin 4,
              (coverVertexDegree G id (coverPhases 2 n) 2 coins v : ℝ) ≤
                C_deg * (2 : ℝ) * (n : ℝ) ^ (1 / (2 : ℝ)) * Real.log n }).toReal ≥
          1 - (n : ℝ) ^ (-(1 : ℝ))) ∧
      (∃ C_time C_depth : ℕ, ∃ C_deg C_msg : ℝ,
        0 < C_time ∧ 0 < C_depth ∧ 0 < C_deg ∧ 0 < C_msg ∧
        coverConstructionRounds (coverPhases 2 n) 2 ≤ C_time * 2 ^ 3 * 2 ^ 2) ∧
      (∃ C_time C_msg : ℝ, 0 < C_time ∧ 0 < C_msg ∧
        ((coverConstructionRounds (Nat.clog 2 n) 2 + 2 * bfsPhaseLen (4 * Nat.clog 2 n) : ℕ) : ℝ) ≤
          C_time * ((2 : ℝ) * Real.log n + (Real.log n) ^ 3)) ∧
      (∃ C_time C_msg : ℝ, 0 < C_time ∧ 0 < C_msg ∧
        ((leaderCoinsPMF (Fin 4) (Nat.clog 2 n) 1).toOuterMeasure
          { coins : (Fin (Nat.clog 2 n) → Fin 4 → Bool) × (Fin 4 → Bool) |
            let inp : Fin 4 → (Fin (Nat.clog 2 n) → Bool) × Bool :=
              fun v ↦ (fun i ↦ coins.1 i v, coins.2 v)
            let T := coverConstructionRounds (Nat.clog 2 n) 2 + 2 * bfsPhaseLen (4 * Nat.clog 2 n)
            let out := (randomizedLeaderProtocol (Nat.clog 2 n)).run G id inp T
            Cslib.Distributed.LocalGraph.ElectsUniqueLeader out ∧
            (((randomizedLeaderProtocol (Nat.clog 2 n)).totalMessages G id inp T : ℝ) ≤
              C_msg * (n : ℝ) * (Real.log n) ^ 4) }).toReal ≥ 1 - (n : ℝ) ^ (-(1 : ℝ))) ∧
      (∃ C_stretch : ℝ, 0 < C_stretch ∧
        G.IsMultSpanner (C_stretch * Real.log n)
          (edgeOutputGraph id
            (haeuplerGossipProtocol.run G id (fun _ ↦ ()) (haeuplerRounds (haeuplerIters n))))) ∧
      SimpleGraph.IsBFSTree G
        (parentGraph id
          ((deterministicBFSProtocol (haeuplerIters n)).run G id (fun v ↦ decide (v = 0))
            (2 * haeuplerRounds (haeuplerIters n) + (6 * haeuplerIters n * 2 + 3)))) 0 ∧
      Cslib.Distributed.LocalGraph.ElectsUniqueLeader
        ((deterministicLeaderProtocol (haeuplerIters n)).run G id (fun _ ↦ ())
          (2 * haeuplerRounds (haeuplerIters n) +
            haeuplerIters n * (4 * (2 * haeuplerIters n * 2) + 5)))) := by
  have hn : 2 ≤ Fintype.card (Fin 4) := by decide
  have hconn : witnessC4.Connected := witnessC4_connected
  have hid : Function.Injective (Fin.val : Fin 4 → ℕ) := Fin.val_injective
  have hD : ∀ u v : Fin 4, witnessC4.dist u v ≤ 2 := witnessC4_dist_le_two
  have hspec0 := bfsClusterTree_verts_and_level witnessC4 Fin.val 0 1
  have hbfs1 := prop_bfsExploration witnessC4 hid 0 1
  have hdepth : witnessClusterTree.depth ≤ 1 := le_of_eq hspec0.2.1
  have hroot0 : witnessClusterTree.root = 0 := hspec0.2.2.1
  have hob : witnessClusterTree.outerBoundary.Nonempty := by
    refine ⟨2, ?_⟩
    rw [ClusterTree.mem_outerBoundary_iff]
    refine ⟨?_, 1, ?_, witnessC4_adj_12⟩
    · change (2 : Fin 4) ∉ (bfsClusterTree witnessC4 Fin.val 0 1).verts
      rw [hspec0.1, SimpleGraph.mem_metricBallFinset_iff]
      intro hed
      have hne : (0 : Fin 4) ≠ 2 := by decide
      have hnadj : ¬ witnessC4.Adj 0 2 := by decide
      have hdist_le : witnessC4.dist 0 2 ≤ 1 := ENat.toNat_le_of_le_natCast hed
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdist_le with h0 | h1
      · rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable] at h0
        exact h0.elim hne fun hnr ↦ hnr (hconn 0 2)
      · exact hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
    · change (1 : Fin 4) ∈ (bfsClusterTree witnessC4 Fin.val 0 1).verts
      rw [hspec0.1, SimpleGraph.mem_metricBallFinset_iff]
      exact witnessC4.edist_le (SimpleGraph.Walk.cons witnessC4_adj_01 .nil)
  have hbc := prop_broadcastConvergecast witnessClusterTree hid hdepth (42 : ℕ)
    (fun v ↦ if v = 0 then some 42 else none) (by simp [hroot0]) Fin.val
  have hout := prop_outsideCommunication witnessClusterTree hid hdepth (42 : ℕ)
    (fun v ↦ if v = 0 then some 42 else none) (by simp [hroot0]) Fin.val
  obtain ⟨C_deg, hCdeg_pos, hlem5⟩ := lem_smallMaxDegreeOfCover 1
  obtain ⟨C_t6, C_d6, C_deg6, C_m6, h6a, h6b, h6c, h6d, hlem6⟩ := lem_neighborhoodCover 1
  obtain ⟨C_t7, C_m7, h7a, h7b, hthm7⟩ := thm_randomizedBFS 1
  obtain ⟨C_t8, C_m8, h8a, h8b, hcor8⟩ := cor_randomizedLeader 1
  obtain ⟨_, C_str9, _, _, hstr9_pos, _, hlem9⟩ := lem_haeupler
  obtain ⟨_, _, _, _, hthm10⟩ := thm_deterministicResult
  obtain ⟨_, _, _, _, hcor11⟩ := cor_deterministicLeader
  refine ⟨⟨hn, hconn, hid, hD, hdepth, hob⟩, witness_sparseNeighborhoodCover,
    hbc.1.1, hout.2.1.1, hbfs1.2.1,
    ⟨C_deg, hCdeg_pos, by simpa using hlem5 witnessC4 hn Fin.val 2 2 (by norm_num)⟩,
    ⟨C_t6, C_d6, C_deg6, C_m6, h6a, h6b, h6c, h6d,
      (hlem6 witnessC4 hn hid 2 2 (by norm_num) (by norm_num)).1⟩,
    ⟨C_t7, C_m7, h7a, h7b, (hthm7 witnessC4 hn hconn hid 0 2 (hD 0)).1⟩,
    ⟨C_t8, C_m8, h8a, h8b, by simpa using (hcor8 witnessC4 hn hconn hid 2 hD).2⟩,
    ⟨C_str9, hstr9_pos, (hlem9 witnessC4 hn Fin.val hid).2.2.1⟩,
    (hthm10 witnessC4 hn hconn hid 0 2 (hD 0)).2.1,
    (hcor11 witnessC4 hn hconn hid 2 hD).2.1⟩

end NonDegenerateWitnesses

end Papers.arxiv_2411_07011
