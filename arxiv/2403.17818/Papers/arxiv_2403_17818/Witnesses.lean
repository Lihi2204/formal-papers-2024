module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hünkar Can Tunç, Ameya Prashant Deshmukh,
   Berk Çirisci, Constantin Enea, Andreas Pavlogiannis, "CSSTs: A Dynamic Data Structure for
   Partial Orders in Concurrent Execution Analysis", arXiv:2403.17818,
   https://arxiv.org/abs/2403.17818. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2403_17818.ChainDAG
public import Papers.arxiv_2403_17818.IncrementalCSST
public import Papers.arxiv_2403_17818.SparseSegmentTree
public import Papers.arxiv_2403_17818.SuffixMinArray

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Non-Degenerate Intended-Domain Witnesses and Space Lower Bound

This module provides:
1. An unconditional non-degenerate intended-domain witness (`ds_inc_nondegenerate_witness`) on a
   3-chain, 11-node chain DAG with cross-chain density `2`, multi-hop transitive reachability,
   negative reachability, and a non-trivial 2-node SST — confirming joint satisfiability of all
   hypotheses of `thm_ds_incremental` and `thm_ds_incremental_asymptotic`.
2. A tight `Ω(d · k²)` space lower-bound family (`ds_inc_total_space_omega_k_sq` and
   `ds_inc_not_linear_in_k_times_maxDensity`) clarifying the `O(d k)` space remark in
   `main.tex` (lines 236–239): total SST space is `O(D_total · k)`
   in terms of `D_total = ∑ t, chainCrossDensity G t`, and `Θ(d · k²)` in terms of the per-chain
   maximum `d = crossChainDensity G`.
-/

public section

namespace Papers.arxiv_2403_17818

/-! ### Non-Degenerate 3-Chain, 11-Node Intended-Domain Witness -/

/-- Chain lengths `[4, 3, 4]` (3 chains, 11 total nodes) for the concrete non-degenerate witness. -/
@[expose]
def witnessChainLen : Fin 3 → ℕ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 4

private theorem witnessChainLen_totalNodes : totalNodes witnessChainLen = 11 := by
  rw [totalNodes_eq_sum, Fin.sum_univ_three]
  rfl

/-- Concrete unconditional non-degenerate witness demonstrating joint satisfiability of all
hypotheses of `ds_inc_soundness`, `ds_inc_completeness`, `ds_inc_sparsity`, `thm_ds_incremental`,
and `thm_ds_incremental_asymptotic` on a 3-chain, 11-node chain DAG with cross-chain density `2`,
multi-hop transitive reachability, negative reachability, and a 2-node SST. -/
theorem ds_inc_nondegenerate_witness :
    ∃ (G : ChainDAG witnessChainLen) (S : IncrementalCSST witnessChainLen),
      ReachablePair witnessChainLen G S ∧
      totalNodes witnessChainLen = 11 ∧
      G.crossChainDensity = 2 ∧
      G.Reach ⟨⟨0, by omega⟩, ⟨0, show 0 < 4 by omega⟩⟩
        ⟨⟨2, by omega⟩, ⟨3, show 3 < 4 by omega⟩⟩ ∧
      S.reachable ⟨⟨0, by omega⟩, ⟨0, show 0 < 4 by omega⟩⟩
        ⟨⟨2, by omega⟩, ⟨3, show 3 < 4 by omega⟩⟩ = true ∧
      ¬ G.Reach ⟨⟨2, by omega⟩, ⟨0, show 0 < 4 by omega⟩⟩
        ⟨⟨0, by omega⟩, ⟨3, show 3 < 4 by omega⟩⟩ ∧
      S.reachable ⟨⟨2, by omega⟩, ⟨0, show 0 < 4 by omega⟩⟩
        ⟨⟨0, by omega⟩, ⟨3, show 3 < 4 by omega⟩⟩ = false ∧
      arrayDensity
        (S.array ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 2 by omega))) = 2 ∧
      (S.trees ⟨0, by omega⟩ ⟨2, by omega⟩
        (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 2 by omega))).nodeCount = 2 := by
  let c0 : Fin 3 := ⟨0, by omega⟩
  let c1 : Fin 3 := ⟨1, by omega⟩
  let c2 : Fin 3 := ⟨2, by omega⟩
  let u₁ : ChainNode witnessChainLen := ⟨c0, ⟨1, show 1 < 4 by omega⟩⟩
  let v₁ : ChainNode witnessChainLen := ⟨c1, ⟨0, show 0 < 3 by omega⟩⟩
  let u₂ : ChainNode witnessChainLen := ⟨c1, ⟨2, show 2 < 3 by omega⟩⟩
  let v₂ : ChainNode witnessChainLen := ⟨c2, ⟨0, show 0 < 4 by omega⟩⟩
  let u₃ : ChainNode witnessChainLen := ⟨c0, ⟨3, show 3 < 4 by omega⟩⟩
  let v₃ : ChainNode witnessChainLen := ⟨c2, ⟨2, show 2 < 4 by omega⟩⟩
  let G₀ := ChainDAG.empty witnessChainLen
  let S₀ := IncrementalCSST.empty witnessChainLen
  have hne₁ : u₁.1 ≠ v₁.1 := Fin.ne_of_val_ne (by dsimp only [u₁, v₁, c0, c1]; omega)
  have hacyc₁ : ¬ G₀.Reach v₁ u₁ := by
    intro h
    have hv := congrArg Fin.val ((ChainDAG.reach_empty_iff).mp h).1
    dsimp only [v₁, u₁, c0, c1] at hv
    omega
  let G₁ := G₀.insertEdge u₁ v₁ hne₁ hacyc₁
  let S₁ := S₀.insertEdge u₁ v₁
  have hne₂ : u₂.1 ≠ v₂.1 := Fin.ne_of_val_ne (by dsimp only [u₂, v₂, c1, c2]; omega)
  have hacyc₂ : ¬ G₁.Reach v₂ u₂ := by
    intro h
    rcases (G₀.reach_insertEdge_iff hne₁ hacyc₁).mp h with h0 | ⟨h20, _⟩
    · have hv := congrArg Fin.val ((ChainDAG.reach_empty_iff).mp h0).1
      dsimp only [v₂, u₂, c1, c2] at hv
      omega
    · have hv := congrArg Fin.val ((ChainDAG.reach_empty_iff).mp h20).1
      dsimp only [v₂, u₁, c0, c2] at hv
      omega
  let G₂ := G₁.insertEdge u₂ v₂ hne₂ hacyc₂
  let S₂ := S₁.insertEdge u₂ v₂
  have hne₃ : u₃.1 ≠ v₃.1 := Fin.ne_of_val_ne (by dsimp only [u₃, v₃, c0, c2]; omega)
  have hacyc₃ : ¬ G₂.Reach v₃ u₃ := by
    intro h
    rcases (G₁.reach_insertEdge_iff hne₂ hacyc₂).mp h with h1 | ⟨h21, _⟩
    · rcases (G₀.reach_insertEdge_iff hne₁ hacyc₁).mp h1 with h0 | ⟨h20, _⟩
      · have hv := congrArg Fin.val ((ChainDAG.reach_empty_iff).mp h0).1
        dsimp only [v₃, u₃, c0, c2] at hv
        omega
      · have hv := congrArg Fin.val ((ChainDAG.reach_empty_iff).mp h20).1
        dsimp only [v₃, u₁, c0, c2] at hv
        omega
    · rcases (G₀.reach_insertEdge_iff hne₁ hacyc₁).mp h21 with h0 | ⟨h20, _⟩
      · have hv := congrArg Fin.val ((ChainDAG.reach_empty_iff).mp h0).1
        dsimp only [v₃, u₂, c1, c2] at hv
        omega
      · have hv := congrArg Fin.val ((ChainDAG.reach_empty_iff).mp h20).1
        dsimp only [v₃, u₁, c0, c2] at hv
        omega
  let G₃ := G₂.insertEdge u₃ v₃ hne₃ hacyc₃
  let S₃ := S₂.insertEdge u₃ v₃
  have hP₃ : ReachablePair witnessChainLen G₃ S₃ :=
    ReachablePair.insert (ReachablePair.insert (ReachablePair.insert
      ReachablePair.init u₁ v₁ hne₁ hacyc₁) u₂ v₂ hne₂ hacyc₂) u₃ v₃ hne₃ hacyc₃
  have hreach_01_20 : G₃.Reach u₁ v₂ := by
    have h1 : G₃.Reach u₁ v₁ :=
      G₂.reach_of_reach_before_insert hne₃ hacyc₃
        (G₁.reach_of_reach_before_insert hne₂ hacyc₂ (G₀.reach_inserted_edge hne₁ hacyc₁))
    have h2 : G₃.Reach v₁ u₂ := G₃.reach_intra_of_le (Fin.mk_le_mk.mpr (by omega))
    have h3 : G₃.Reach u₂ v₂ :=
      G₂.reach_of_reach_before_insert hne₃ hacyc₃ (G₁.reach_inserted_edge hne₂ hacyc₂)
    exact G₃.reach_trans h1 (G₃.reach_trans h2 h3)
  have hreach_pos : G₃.Reach ⟨c0, ⟨0, show 0 < 4 by omega⟩⟩ ⟨c2, ⟨3, show 3 < 4 by omega⟩⟩ := by
    have ha : G₃.Reach ⟨c0, ⟨0, show 0 < 4 by omega⟩⟩ u₁ :=
      G₃.reach_intra_of_le (Fin.mk_le_mk.mpr (by omega))
    have hb : G₃.Reach v₂ ⟨c2, ⟨3, show 3 < 4 by omega⟩⟩ :=
      G₃.reach_intra_of_le (Fin.mk_le_mk.mpr (by omega))
    exact G₃.reach_trans ha (G₃.reach_trans hreach_01_20 hb)
  have hcross₃ : G₃.crossEdges = insert (u₃, v₃) (insert (u₂, v₂) (insert (u₁, v₁) ∅)) := by
    dsimp only [G₃, G₂, G₁, G₀]
    rw [ChainDAG.crossEdges_insertEdge, ChainDAG.crossEdges_insertEdge,
      ChainDAG.crossEdges_insertEdge, ChainDAG.crossEdges_empty]
  have hnot_neg : ¬ G₃.Reach ⟨c2, ⟨0, show 0 < 4 by omega⟩⟩ ⟨c0, ⟨3, show 3 < 4 by omega⟩⟩ := by
    intro h
    have hstep : ∀ x y : ChainNode witnessChainLen, G₃.Reach x y → x.1.val ≤ y.1.val := by
      intro x y hxy
      refine G₃.reach_induction (P := fun a b ↦ a.1.val ≤ b.1.val) (fun _ ↦ le_rfl) ?_ hxy
      intro _ _ _ _ hedge ih
      rcases (G₃.edge_iff).mp hedge with ⟨hch, _⟩ | hmem
      · rw [← hch]; exact ih
      · rw [hcross₃] at hmem
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
        rcases hmem with heq | heq | heq
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; dsimp only [u₃, v₃, c0, c2] at ih ⊢; omega
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; dsimp only [u₂, v₂, c1, c2] at ih ⊢; omega
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; dsimp only [u₁, v₁, c0, c1] at ih ⊢; omega
    have hle := hstep _ _ h
    dsimp only [c0, c2] at hle
    omega
  have hnot_u3_v2 : ¬ G₃.Reach u₃ v₂ := by
    intro h
    rcases (G₂.reach_insertEdge_iff hne₃ hacyc₃).mp h with h2 | ⟨_, hv3v2⟩
    · rcases (G₁.reach_insertEdge_iff hne₂ hacyc₂).mp h2 with h1 | ⟨hu3u2, _⟩
      · rcases (G₀.reach_insertEdge_iff hne₁ hacyc₁).mp h1 with h0 | ⟨hu3u1, _⟩
        · have hv := congrArg Fin.val ((ChainDAG.reach_empty_iff).mp h0).1
          dsimp only [u₃, v₂, c0, c2] at hv
          omega
        · have hle := ((ChainDAG.reach_empty_iff).mp hu3u1).2
          dsimp only [u₃, u₁] at hle
          omega
      · rcases (G₀.reach_insertEdge_iff hne₁ hacyc₁).mp hu3u2 with h0 | ⟨hu3u1, _⟩
        · have hv := congrArg Fin.val ((ChainDAG.reach_empty_iff).mp h0).1
          dsimp only [u₃, u₂, c0, c1] at hv
          omega
        · have hle := ((ChainDAG.reach_empty_iff).mp hu3u1).2
          dsimp only [u₃, u₁] at hle
          omega
    · have hle : v₃.2.val ≤ v₂.2.val := (G₂.reach_same_chain_iff).mp hv3v2
      dsimp only [v₃, v₂] at hle
      omega
  let p0_1 : Fin (witnessChainLen c0) := ⟨1, show 1 < 4 by omega⟩
  let p0_3 : Fin (witnessChainLen c0) := ⟨3, show 3 < 4 by omega⟩
  let p1_2 : Fin (witnessChainLen c1) := ⟨2, show 2 < 3 by omega⟩
  have hout0 : G₃.crossOutNodes c0 = ({p0_1, p0_3} : Finset (Fin (witnessChainLen c0))) := by
    ext j
    rw [G₃.mem_crossOutNodes_iff]
    constructor
    · rintro ⟨t', j', _, hmem⟩
      rw [hcross₃] at hmem
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
      rcases hmem with heq | heq | heq
      · have h1 := congrArg Prod.fst heq
        dsimp only [u₃] at h1
        have hj : j = p0_3 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
        simp [hj]
      · have hv := congrArg (fun p ↦ p.1.1.val) heq
        dsimp only [u₂, c0, c1] at hv
        omega
      · have h1 := congrArg Prod.fst heq
        dsimp only [u₁] at h1
        have hj : j = p0_1 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
        simp [hj]
    · intro hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · refine ⟨c1, ⟨0, show 0 < 3 by omega⟩,
          Fin.ne_of_val_ne (by dsimp only [c0, c1]; omega), ?_⟩
        rw [hcross₃]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · refine ⟨c2, ⟨2, show 2 < 4 by omega⟩,
          Fin.ne_of_val_ne (by dsimp only [c0, c2]; omega), ?_⟩
        rw [hcross₃]
        exact Finset.mem_insert_self _ _
  have hout1 : G₃.crossOutNodes c1 = ({p1_2} : Finset (Fin (witnessChainLen c1))) := by
    ext j
    rw [G₃.mem_crossOutNodes_iff]
    constructor
    · rintro ⟨t', j', _, hmem⟩
      rw [hcross₃] at hmem
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
      rcases hmem with heq | heq | heq
      · have hv := congrArg (fun p ↦ p.1.1.val) heq
        dsimp only [u₃, c0, c1] at hv
        omega
      · have h1 := congrArg Prod.fst heq
        dsimp only [u₂] at h1
        have hj : j = p1_2 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
        simp [hj]
      · have hv := congrArg (fun p ↦ p.1.1.val) heq
        dsimp only [u₁, c0, c1] at hv
        omega
    · intro hj
      simp only [Finset.mem_singleton] at hj
      subst hj
      refine ⟨c2, ⟨0, show 0 < 4 by omega⟩,
        Fin.ne_of_val_ne (by dsimp only [c1, c2]; omega), ?_⟩
      rw [hcross₃]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hout2 : G₃.crossOutNodes c2 = ∅ := by
    ext j
    rw [G₃.mem_crossOutNodes_iff]
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    intro t' j' _ hmem
    rw [hcross₃] at hmem
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
    rcases hmem with heq | heq | heq
    · have hv := congrArg (fun p ↦ p.1.1.val) heq
      dsimp only [u₃, c0, c2] at hv
      omega
    · have hv := congrArg (fun p ↦ p.1.1.val) heq
      dsimp only [u₂, c1, c2] at hv
      omega
    · have hv := congrArg (fun p ↦ p.1.1.val) heq
      dsimp only [u₁, c0, c2] at hv
      omega
  have hcard_pair0 : ({p0_1, p0_3} : Finset (Fin (witnessChainLen c0))).card = 2 :=
    Finset.card_pair (Fin.ne_of_val_ne (by dsimp only [p0_1, p0_3]; omega))
  have hd_eq : G₃.crossChainDensity = 2 := by
    apply le_antisymm
    · refine (G₃.crossChainDensity_le_iff 2).mpr fun t ↦ ?_
      rw [G₃.chainCrossDensity_eq_card]
      fin_cases t
      · change (G₃.crossOutNodes c0).card ≤ 2
        rw [hout0, hcard_pair0]
      · change (G₃.crossOutNodes c1).card ≤ 2
        rw [hout1, Finset.card_singleton]
        omega
      · change (G₃.crossOutNodes c2).card ≤ 2
        rw [hout2, Finset.card_empty]
        omega
    · have h0 := G₃.chainCrossDensity_le_crossChainDensity c0
      rw [G₃.chainCrossDensity_eq_card, hout0, hcard_pair0] at h0
      exact h0
  have hne02 : c0 ≠ c2 := Fin.ne_of_val_ne (by dsimp only [c0, c2]; omega)
  have hdens02 : arrayDensity (S₃.array c0 c2 hne02) = 2 := by
    apply le_antisymm
    · have hs := ds_inc_sparsity hP₃ hne02
      rw [hd_eq] at hs
      exact hs
    · have h3_fin : S₃.array c0 c2 hne02 p0_3 ≠ ⊤ := by
        obtain ⟨j', hj'ge, hj'le⟩ :=
          ds_inc_completeness hP₃ hne02 p0_3 ⟨2, show 2 < 4 by omega⟩
            (G₂.reach_inserted_edge hne₃ hacyc₃)
        have hj'val : 3 ≤ j'.val := hj'ge
        have hj'lt : j'.val < 4 := j'.isLt
        have hj'eq : j' = p0_3 := Fin.ext (by dsimp only [p0_3]; omega)
        subst hj'eq
        exact ne_of_lt (lt_of_le_of_lt hj'le (ENat.natCast_lt_top 2))
      have h1_fin : S₃.array c0 c2 hne02 p0_1 ≠ ⊤ := by
        obtain ⟨j', _, hj'le⟩ :=
          ds_inc_completeness hP₃ hne02 p0_1 ⟨0, show 0 < 4 by omega⟩
            hreach_01_20
        have hj'fin : S₃.array c0 c2 hne02 j' ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt hj'le (ENat.natCast_lt_top 0))
        have hj'mem := hP₃.invariant.sparse hne02 j' hj'fin
        rw [hout0, Finset.mem_insert, Finset.mem_singleton] at hj'mem
        rcases hj'mem with rfl | rfl
        · exact hj'fin
        · exfalso
          have hzero : S₃.array c0 c2 hne02 p0_3 = ((0 : ℕ) : ℕ∞) := by
            apply le_antisymm hj'le
            rw [← ENat.natCast_toNat hj'fin]
            exact ENat.natCast_le_natCast.mpr (Nat.zero_le _)
          exact hnot_u3_v2 (ds_inc_soundness hP₃ hne02 p0_3 ⟨0, show 0 < 4 by omega⟩ hzero)
      have hsub :
          ({p0_1, p0_3} : Finset (Fin (witnessChainLen c0))).card ≤
            arrayDensity (S₃.array c0 c2 hne02) := by
        refine card_le_arrayDensity_of_subset fun j hj ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact h1_fin
        · exact h3_fin
      rw [hcard_pair0] at hsub
      exact hsub
  refine ⟨G₃, S₃, hP₃, witnessChainLen_totalNodes, hd_eq, hreach_pos,
    (ds_inc_reachable_correct hP₃ _ _).mpr hreach_pos, hnot_neg,
    Bool.eq_false_iff.mpr (fun ht ↦ hnot_neg ((ds_inc_reachable_correct hP₃ _ _).mp ht)),
    hdens02, ?_⟩
  change (S₃.trees c0 c2 hne02).nodeCount = 2
  rw [(S₃.trees c0 c2 hne02).nodeCount_eq_arrayDensity, ← S₃.array_eq_toArray]
  exact hdens02

/-! ### Quadratic-in-`k` Space Lower Bound Family (`main.tex:236-239`) -/

private def IsHorizontal {k d : ℕ}
    (e : ChainNode (fun _ : Fin k ↦ d) × ChainNode (fun _ : Fin k ↦ d)) : Prop :=
  e.1.1.val + 1 = e.2.1.val ∧ e.1.2.val = e.2.2.val

private theorem reach_mono_of_horizontal {k d : ℕ} {G : ChainDAG (fun _ : Fin k ↦ d)}
    (hH : ∀ e ∈ G.crossEdges, IsHorizontal e)
    {x y : ChainNode (fun _ : Fin k ↦ d)} (hreach : G.Reach x y) :
    x.1.val ≤ y.1.val ∧ x.2.val ≤ y.2.val := by
  refine G.reach_induction (P := fun a b ↦ a.1.val ≤ b.1.val ∧ a.2.val ≤ b.2.val)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) ?_ hreach
  intro _ _ _ _ hedge ih
  rcases (G.edge_iff).mp hedge with ⟨hch, hstep⟩ | hmem
  · rw [← hch]; exact ⟨ih.1, by omega⟩
  · rcases hH _ hmem with ⟨h1, h2⟩
    dsimp only at h1 h2
    exact ⟨by omega, by omega⟩

private def horizontalEdges (k d : ℕ) :
    List (ChainNode (fun _ : Fin k ↦ d) × ChainNode (fun _ : Fin k ↦ d)) :=
  (List.finRange k).flatMap fun t ↦
    if h : t.val + 1 < k then
      (List.finRange d).map fun r ↦ (⟨t, r⟩, ⟨⟨t.val + 1, h⟩, r⟩)
    else []

private theorem mem_horizontalEdges_of_lt {k d : ℕ} (t : Fin k) (ht : t.val + 1 < k) (r : Fin d) :
    (⟨t, r⟩, ⟨⟨t.val + 1, ht⟩, r⟩) ∈ horizontalEdges k d := by
  simp only [horizontalEdges, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨t, ?_⟩
  simp only [ht, ↓reduceDIte, List.mem_map]
  exact ⟨r, List.mem_finRange r, rfl⟩

private theorem isHorizontal_of_mem_horizontalEdges {k d : ℕ}
    {e : ChainNode (fun _ : Fin k ↦ d) × ChainNode (fun _ : Fin k ↦ d)}
    (he : e ∈ horizontalEdges k d) : IsHorizontal e := by
  simp only [horizontalEdges, List.mem_flatMap, List.mem_finRange, true_and] at he
  rcases he with ⟨t, ht_mem⟩
  split_ifs at ht_mem with h
  · rw [List.mem_map] at ht_mem
    rcases ht_mem with ⟨r, _, rfl⟩
    exact ⟨rfl, rfl⟩
  · simp at ht_mem

private theorem buildHorizontalFamily {k d : ℕ} :
    ∀ (es : List (ChainNode (fun _ : Fin k ↦ d) × ChainNode (fun _ : Fin k ↦ d))),
      (∀ e ∈ es, IsHorizontal e) →
      ∃ (G : ChainDAG (fun _ : Fin k ↦ d)) (S : IncrementalCSST (fun _ : Fin k ↦ d)),
        ReachablePair (fun _ : Fin k ↦ d) G S ∧
        (∀ e ∈ G.crossEdges, IsHorizontal e) ∧
        (∀ e, e ∈ G.crossEdges ↔ e ∈ es) := by
  intro es
  induction es with
  | nil =>
    intro _
    exact ⟨ChainDAG.empty _, IncrementalCSST.empty _, ReachablePair.init,
      fun e he ↦ by simp [ChainDAG.crossEdges_empty] at he,
      fun e ↦ by simp [ChainDAG.crossEdges_empty]⟩
  | cons e rest ih =>
    intro hH
    obtain ⟨G, S, hP, hHG, hmemG⟩ := ih fun e' he' ↦ hH e' (List.mem_cons_of_mem e he')
    have heH : IsHorizontal e := hH e List.mem_cons_self
    have hne : e.1.1 ≠ e.2.1 := fun heq ↦ by
      have hval := congrArg Fin.val heq
      have := heH.1
      omega
    have hacyc : ¬ G.Reach e.2 e.1 := by
      intro hback
      have hmono := (reach_mono_of_horizontal hHG hback).1
      have := heH.1
      omega
    refine ⟨G.insertEdge e.1 e.2 hne hacyc, S.insertEdge e.1 e.2,
      ReachablePair.insert hP e.1 e.2 hne hacyc, ?_, ?_⟩
    · intro e' he'
      rw [ChainDAG.crossEdges_insertEdge] at he'
      rcases Finset.mem_insert.mp he' with rfl | hold
      · exact heH
      · exact hHG e' hold
    · intro e'
      rw [ChainDAG.crossEdges_insertEdge, Finset.mem_insert, List.mem_cons, hmemG]

/-- **Tight quadratic space lower bound (`main.tex:236-239`)**: for every `k ≥ 2` and `d : ℕ`,
there exists a reachable Incremental CSST state `(G, S)` on `k` chains with per-chain maximum
cross-chain density `d` whose total allocated SST node count across all `k(k - 1)` trees is at
least `k * (k - 1) / 2 * d`. -/
theorem ds_inc_total_space_omega_k_sq {k d : ℕ} (hk : 2 ≤ k) :
    ∃ (G : ChainDAG (fun _ : Fin k ↦ d)) (S : IncrementalCSST (fun _ : Fin k ↦ d)),
      ReachablePair (fun _ : Fin k ↦ d) G S ∧
      G.crossChainDensity = d ∧
      k * (k - 1) / 2 * d ≤ S.totalTreeNodes := by
  obtain ⟨G, S, hP, hHG, hmemG⟩ :=
    buildHorizontalFamily (horizontalEdges k d) (fun _ he ↦ isHorizontal_of_mem_horizontalEdges he)
  have hd_eq : G.crossChainDensity = d := by
    apply le_antisymm
    · refine (G.crossChainDensity_le_iff d).mpr fun t ↦ ?_
      rw [G.chainCrossDensity_eq_card]
      exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
    · let t0 : Fin k := ⟨0, by omega⟩
      have hle := G.chainCrossDensity_le_crossChainDensity t0
      rw [G.chainCrossDensity_eq_card] at hle
      have hall : G.crossOutNodes t0 = Finset.univ := by
        ext r
        simp only [Finset.mem_univ, iff_true]
        rw [G.mem_crossOutNodes_iff]
        have hlt : t0.val + 1 < k := by dsimp only [t0]; omega
        refine ⟨⟨t0.val + 1, hlt⟩, r, fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [t0] at hv; omega, ?_⟩
        exact (hmemG _).mpr (mem_horizontalEdges_of_lt t0 hlt r)
      rw [hall, Finset.card_univ, Fintype.card_fin] at hle
      exact hle
  have hreach_horiz : ∀ (t₁ t₂ : Fin k), t₁ < t₂ → ∀ r : Fin d,
      G.Reach ⟨t₁, r⟩ ⟨t₂, r⟩ := by
    intro t₁ t₂ hlt r
    have haux : ∀ m : ℕ, ∀ (a b : Fin k), b.val = a.val + m → G.Reach ⟨a, r⟩ ⟨b, r⟩ := by
      intro m
      induction m with
      | zero =>
        intro a b hab
        have hEq : a = b := Fin.ext (by omega)
        subst hEq
        exact G.reach_refl _
      | succ m ih =>
        intro a b hab
        have hlt_a : a.val + m < k := by omega
        let mid : Fin k := ⟨a.val + m, hlt_a⟩
        have h₁ : G.Reach ⟨a, r⟩ ⟨mid, r⟩ := ih a mid rfl
        have hmid_lt : mid.val + 1 < k := by dsimp only [mid]; omega
        have hb_eq : (⟨mid.val + 1, hmid_lt⟩ : Fin k) = b := Fin.ext (by dsimp only [mid]; omega)
        have hedge : (⟨mid, r⟩, ⟨b, r⟩) ∈ G.crossEdges := by
          rw [← hb_eq, hmemG]
          exact mem_horizontalEdges_of_lt mid hmid_lt r
        exact G.reach_trans h₁ (G.reach_of_edge (G.edge_of_cross hedge))
    exact haux (t₂.val - t₁.val) t₁ t₂ (by omega)
  have hnodeCount_ge : ∀ (t₁ t₂ : Fin k) (hlt : t₁ < t₂),
      d ≤ (S.trees t₁ t₂ (ne_of_lt hlt)).nodeCount := by
    intro t₁ t₂ hlt
    rw [(S.trees t₁ t₂ (ne_of_lt hlt)).nodeCount_eq_arrayDensity, ← S.array_eq_toArray]
    have hcard : (Finset.univ : Finset (Fin d)).card ≤
        arrayDensity (S.array t₁ t₂ (ne_of_lt hlt)) := by
      refine card_le_arrayDensity_of_subset fun r _ ↦ ?_
      obtain ⟨r', hr'ge, hr'le⟩ :=
        ds_inc_completeness hP (ne_of_lt hlt) r r (hreach_horiz t₁ t₂ hlt r)
      have hr'fin : S.array t₁ t₂ (ne_of_lt hlt) r' ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt hr'le (ENat.natCast_lt_top r.val))
      have hcoe : S.array t₁ t₂ (ne_of_lt hlt) r' =
          ((S.array t₁ t₂ (ne_of_lt hlt) r').toNat : ℕ∞) := (ENat.natCast_toNat hr'fin).symm
      obtain ⟨_, hreach'⟩ := hP.invariant.sound (ne_of_lt hlt) r' _ hcoe
      have hmono := (reach_mono_of_horizontal hHG hreach').2
      dsimp only at hmono
      have htoNat_le : (S.array t₁ t₂ (ne_of_lt hlt) r').toNat ≤ r.val := by
        rw [hcoe] at hr'le
        exact ENat.natCast_le_natCast.mp hr'le
      have hr'val : r.val ≤ r'.val := hr'ge
      have hr'_eq : r' = r := Fin.ext (by omega)
      subst hr'_eq
      exact hr'fin
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  have hlower_pairs :
      ((Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 < p.2).card * d ≤
        S.totalTreeNodes := by
    rw [S.totalTreeNodes_eq_sum]
    have hprod_sum :
        ((Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 < p.2).card * d =
          ∑ t₁ : Fin k, ∑ t₂ : Fin k, if t₁ < t₂ then d else 0 := by
      rw [← Fintype.sum_prod_type (f := fun p : Fin k × Fin k ↦ if p.1 < p.2 then d else 0)]
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    rw [hprod_sum]
    refine Finset.sum_le_sum fun t₁ _ ↦ Finset.sum_le_sum fun t₂ _ ↦ ?_
    split_ifs with hlt hne
    · exact hnodeCount_ge t₁ t₂ hlt
    · exact (hne (ne_of_lt hlt)).elim
    · exact Nat.zero_le _
    · exact le_rfl
  have hcard_lt :
      ((Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 < p.2).card = k * (k - 1) / 2 := by
    let Slt := (Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 < p.2
    let Sgt := (Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ p.2 < p.1
    let Sne := (Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 ≠ p.2
    have hdisj : Disjoint Slt Sgt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 : p.1 < p.2 := (Finset.mem_filter.mp hp1).2
      have h2 : p.2 < p.1 := (Finset.mem_filter.mp hp2).2
      exact lt_asymm h1 h2
    have hunion : Slt ∪ Sgt = Sne := by
      ext p
      simp only [Slt, Sgt, Sne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h)
        · exact ne_of_lt h
        · exact ne_of_gt h
      · intro h
        rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
        · exact Or.inl h1
        · exact (h h2).elim
        · exact Or.inr h3
    have hswap : Slt.card = Sgt.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p hp
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
          rfl⟩
    have hne_card : Sne.card = k * (k - 1) := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k × Fin k))) (p := fun p : Fin k × Fin k ↦ p.1 ≠ p.2)
      have huniv : (Finset.univ : Finset (Fin k × Fin k)).card = k * k := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hdiag : ((Finset.univ : Finset (Fin k × Fin k)).filter
          (fun p ↦ ¬ p.1 ≠ p.2)).card = k := by
        have hbij : ((Finset.univ : Finset (Fin k × Fin k)).filter
            (fun p ↦ ¬ p.1 ≠ p.2)).card = (Finset.univ : Finset (Fin k)).card := by
          symm
          refine Finset.card_bij (fun t _ ↦ (t, t)) (fun _ _ ↦ by simp)
            (fun _ _ _ _ h ↦ congrArg Prod.fst h) ?_
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
          exact ⟨p.1, Finset.mem_univ p.1, Prod.ext rfl hp⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [huniv, hdiag] at hsum
      have hmul : k * k = k * (k - 1) + k := by
        cases k with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel, Nat.mul_succ]
      change Sne.card + k = k * k at hsum
      omega
    have h2 : Slt.card + Slt.card = k * (k - 1) := by
      calc
        Slt.card + Slt.card = Slt.card + Sgt.card := by rw [hswap]
        _ = (Slt ∪ Sgt).card := (Finset.card_union_of_disjoint hdisj).symm
        _ = Sne.card := by rw [hunion]
        _ = k * (k - 1) := hne_card
    change Slt.card = k * (k - 1) / 2
    omega
  rw [hcard_lt] at hlower_pairs
  exact ⟨G, S, hP, hd_eq, hlower_pairs⟩

/-- No uniform linear bound `C · d · k` bounds `S.totalTreeNodes` across all `k` and per-chain
maximum cross-chain density `d`: for every `C : ℕ`, taking `k = 2 * C + 2` and `d = 1` violates
`S.totalTreeNodes ≤ C * d * k` (witnessing the `O(D_total · k)` vs `Θ(d · k²)` distinction in
`main.tex:236-239`). -/
theorem ds_inc_not_linear_in_k_times_maxDensity (C : ℕ) :
    ∃ (k d : ℕ) (G : ChainDAG (fun _ : Fin k ↦ d)) (S : IncrementalCSST (fun _ : Fin k ↦ d)),
      ReachablePair (fun _ : Fin k ↦ d) G S ∧
      G.crossChainDensity = d ∧
      C * G.crossChainDensity * k < S.totalTreeNodes := by
  let k := 2 * C + 2
  obtain ⟨G, S, hP, hd, hlb⟩ :=
    ds_inc_total_space_omega_k_sq (k := k) (d := 1) (by omega)
  refine ⟨k, 1, G, S, hP, hd, ?_⟩
  rw [hd]
  have hdiv : k * (k - 1) / 2 = (C + 1) * (2 * C + 1) := by
    have heq : k * (k - 1) = 2 * ((C + 1) * (2 * C + 1)) := by
      dsimp only [k]
      have h1 : 2 * C + 2 - 1 = 2 * C + 1 := by omega
      rw [h1]
      have h2 : 2 * C + 2 = 2 * (C + 1) := by omega
      rw [h2, Nat.mul_assoc]
    rw [heq, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv, Nat.mul_one] at hlb
  have hlt : C * 1 * k < (C + 1) * (2 * C + 1) := by
    dsimp only [k]
    rw [Nat.mul_one]
    have h1 : (C + 1) * (2 * C + 1) = C * (2 * C + 2) + (C + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  exact lt_of_lt_of_le hlt hlb

end Papers.arxiv_2403_17818

end
