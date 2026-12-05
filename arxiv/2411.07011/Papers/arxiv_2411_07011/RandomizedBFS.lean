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

public import Papers.arxiv_2411_07011.BFSOnCoverPhase
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singularly-Optimal Randomized BFS in `KT1` LOCAL (`sec:singularlyOptimalBFS`)

This module completes **Section 3 (`main.tex:393-411`)** of Dufoulon–Pandurangan–Robinson–
Scquizzato:

1. **Per-Phase Message Analysis & Multi-Phase Specification (`bfsOnCoverProtocol_spec`)**: Bounds
   the messages sent in each of the five sub-stages of `bfsOnCoverProtocol d` and proves that after
   `P` phases (`P * (4 * d + 1)` rounds, with `∀ u, G.dist root u ≤ P`) the protocol outputs a
   valid `SimpleGraph.IsBFSTree` using at most `n + 4 * (2 * d + 1) * n * overlapBound` messages.
2. **Section 3 Main Theorem (`thm_randomizedBFS`, `main.tex:403-405`)**: Composes
   `coverConstructionProtocol` (`κ = Nat.clog 2 n`, `W = 2`) with `bfsOnCoverProtocol (4 * κ)` to
   construct a valid BFS tree with probability at least `1 - n ^ (-c)` in
   `O(D * log n + (log n)^3)` rounds and `O(n * (log n)^3)` messages.

## Main definitions

- `Papers.arxiv_2411_07011.randomizedBFSProtocol`

## Main results

- `Papers.arxiv_2411_07011.bfsOnCoverProtocol_spec`
- `Papers.arxiv_2411_07011.thm_randomizedBFS`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

/-! ### Per-Phase Message Bounds and Multi-Phase Specification -/

section BFSOnCoverSpec

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Single-phase message bound for `bfsOnCoverProtocol d`:
Type-1 (`join`) messages are bounded by `|{w | G.dist root w = p + 1}|`, and Type-2 (cover-tree)
messages across Stages 1, 2a, 2b, and 2c are bounded by `4 * ∑_{j ∈ pinged} |C_j|`. -/
private theorem bfsOnCover_phase_messages {κ d overlapBound : ℕ}
    (cov : SparseNeighborhoodCover G κ 2 d overlapBound)
    (tagOf : Fin cov.numClusters → ℕ) (htagInj : Function.Injective tagOf)
    (covOut : V → CoverOutput) {id : V → ℕ}
    (hcov1 : ∀ u : V,
      (covOut u).1 = (Finset.univ.filter fun j ↦ u ∈ (cov.cluster j).verts).image tagOf)
    (hcov2 : ∀ (u : V) (j : Fin cov.numClusters),
      (covOut u).2 (tagOf j) = (cov.cluster j).localView id u)
    (hid : Function.Injective id) (hconn : G.Connected) (root : V) (p : ℕ)
    (hstart : PhaseStartInv cov covOut id root p
      ((bfsOnCoverProtocol d).state G id (fun v ↦ (covOut v, decide (v = root)))
        (p * bfsPhaseLen d))) :
    let inp : V → CoverOutput × Bool := fun v ↦ (covOut v, decide (v = root))
    let base := p * bfsPhaseLen d
    (∑ s ∈ Finset.range (bfsPhaseLen d),
      (bfsOnCoverProtocol d).roundMessages G id inp (base + s)) ≤
      (Finset.univ.filter fun w : V ↦ G.dist root w = p + 1).card +
      4 * ∑ j ∈ pingedClusters cov root p, (cov.cluster j).verts.card := by
  dsimp only
  have hmod_all : ∀ s < bfsPhaseLen d, (p * bfsPhaseLen d + s) % bfsPhaseLen d = s :=
    bfsPhase_mod d p
  have himmut := bfsOnCover_immut cov covOut id root p hstart
  rcases bfsOnCover_stage1 cov tagOf htagInj covOut hcov1 hcov2 hid root p hstart with
    ⟨_, hping_sound, _, _, _⟩
  rcases bfsOnCover_stage2a cov tagOf htagInj covOut hcov1 hcov2 hid root p hstart with
    ⟨hawake_invar, hawake_const_ge_2d, hawake_at_2d, _⟩
  rcases bfsOnCover_stage2b cov tagOf htagInj covOut hcov1 hcov2 hid root p hstart with
    ⟨hconv_mono, _, _, _⟩
  have hbcast_invar := bfsOnCover_stage2c cov tagOf htagInj covOut hcov1 hcov2 hid root p hstart
  have hlex_iff :=
    (bfsOnCover_stage3 cov tagOf htagInj covOut hcov1 hcov2 hid hconn root p hstart).1
  dsimp only at *
  set inp : V → CoverOutput × Bool := fun v ↦ (covOut v, decide (v = root))
  set st := (bfsOnCoverProtocol d).state G id inp
  set base := p * bfsPhaseLen d
  have hst_succ : ∀ r v, st (r + 1) v =
      (bfsOnCoverProtocol d).recv r (st r v) ((bfsOnCoverProtocol d).inbox G id r (st r) v) :=
    fun r v ↦ KT1Protocol.state_succ _ G id inp r v
  have hmem_clusters_iff : ∀ u t,
      t ∈ (covOut u).1 ↔ ∃ j : Fin cov.numClusters, tagOf j = t ∧ u ∈ (cov.cluster j).verts := by
    intro u t
    rw [hcov1 u, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, heq⟩ ↦ ⟨j, heq, hj⟩, fun ⟨j, heq, hj⟩ ↦ ⟨j, hj, heq⟩⟩
  have hsplit : (∑ s ∈ Finset.range (bfsPhaseLen d),
      (bfsOnCoverProtocol d).roundMessages G id inp (base + s)) =
      (∑ k ∈ Finset.range d, (bfsOnCoverProtocol d).roundMessages G id inp (base + k)) +
      (∑ k ∈ Finset.range d, (bfsOnCoverProtocol d).roundMessages G id inp (base + (d + k))) +
      (∑ k ∈ Finset.range d, (bfsOnCoverProtocol d).roundMessages G id inp (base + (2 * d + k))) +
      (∑ k ∈ Finset.range d, (bfsOnCoverProtocol d).roundMessages G id inp (base + (3 * d + k))) +
      (bfsOnCoverProtocol d).roundMessages G id inp (base + 4 * d) := by
    have hL : bfsPhaseLen d = 4 * d + 1 := bfsPhaseLen_eq d
    rw [hL, Finset.sum_range_succ,
      show 4 * d = 3 * d + d by ring, Finset.sum_range_add,
      show 3 * d = 2 * d + d by ring, Finset.sum_range_add,
      show 2 * d = d + d by ring, Finset.sum_range_add]
  rw [hsplit]
  -- Stage 1 messages ≤ ∑_{j ∈ pinged} |C_j|:
  have hm1 : (∑ k ∈ Finset.range d,
      (bfsOnCoverProtocol d).roundMessages G id inp (base + k)) ≤
      ∑ j ∈ pingedClusters cov root p, (cov.cluster j).verts.card := by
    simp only [KT1Protocol.roundMessages_eq]
    rw [Finset.sum_comm]
    have hbound_u : ∀ u : V,
        (∑ k ∈ Finset.range d, ((G.neighborFinset u).filter fun w ↦
          ((bfsOnCoverProtocol d).send (base + k) (st (base + k) u) (id w)).isSome).card) ≤
        ∑ j ∈ pingedClusters cov root p, if u ∈ (cov.cluster j).verts then 1 else 0 := by
      intro u
      have hstep_k : ∀ k ∈ Finset.range d,
          ((G.neighborFinset u).filter fun w ↦
            ((bfsOnCoverProtocol d).send (base + k) (st (base + k) u) (id w)).isSome).card ≤
          ∑ j ∈ pingedClusters cov root p,
            if u ∈ (cov.cluster j).verts ∧
              (st (base + k) u).hasPing (tagOf j) = true ∧
              tagOf j ∉ (st (base + k) u).pingSent then 1 else 0 := by
        intro k hk
        have hlt : k < d := Finset.mem_range.mp hk
        have hltL : k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
        have hmod := hmod_all k hltL
        have him := himmut k (by omega) u
        have hsub : ((G.neighborFinset u).filter fun w ↦
            ((bfsOnCoverProtocol d).send (base + k) (st (base + k) u) (id w)).isSome) ⊆
            (pingedClusters cov root p).biUnion fun j ↦
              if u ∈ (cov.cluster j).verts ∧
                  (st (base + k) u).hasPing (tagOf j) = true ∧
                  tagOf j ∉ (st (base + k) u).pingSent then
                (G.neighborFinset u).filter fun w ↦
                  ((cov.cluster j).parent u).map id = some (id w)
              else ∅ := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwN, hsome⟩
          simp only [bfsOnCoverProtocol_send] at hsome
          split_ifs at hsome with h0
          · simp at hsome
          · have hne0 : bfsOnCoverSendMsgs d (base + k) (st (base + k) u) (id w) ≠ 0 :=
              fun h ↦ h0 (by simp [h])
            obtain ⟨msg, hmsg⟩ := Multiset.exists_mem_of_ne_zero hne0
            rw [bfsOnCoverSendMsgs_stage1 (by omega), Multiset.mem_filterMap] at hmsg
            rcases hmsg with ⟨t, ht, hopt⟩
            split_ifs at hopt with hcond
            have ht' := Finset.mem_val.mp ht
            rw [him.2.2.1, hmem_clusters_iff] at ht'
            rcases ht' with ⟨j, rfl, huj⟩
            have hj := (hping_sound k (by omega) u j hcond.1).2
            refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
            have hall : u ∈ (cov.cluster j).verts ∧
                (st (base + k) u).hasPing (tagOf j) = true ∧
                tagOf j ∉ (st (base + k) u).pingSent := ⟨huj, hcond.1, hcond.2.1⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, Finset.mem_filter]
            refine ⟨hwN, ?_⟩
            have := hcond.2.2
            rwa [him.2.2.2.1, hcov2 u j, ClusterTree.localView_parentId] at this
        refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs
        · cases hpar : (cov.cluster j).parent u with
          | none => simp
          | some q =>
            have hsubq : ((G.neighborFinset u).filter fun w ↦
                Option.map id (some q) = some (id w)) ⊆ {q} := by
              intro w hw
              have := (Finset.mem_filter.mp hw).2
              simp only [Option.map_some, Option.some.injEq] at this
              exact Finset.mem_singleton.mpr (hid this).symm
            exact (Finset.card_le_card hsubq).trans (by simp)
        · simp
      refine (Finset.sum_le_sum hstep_k).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases huj : u ∈ (cov.cluster j).verts
      · simp only [huj, true_and, ↓reduceIte]
        refine sum_ite_atMostOnce d 1 _ fun s₁ s₂ hs₁ hs₂ h1 h2 ↦ ?_
        by_contra hne
        have hmono_ps : ∀ a b, a < b → b < d →
            (st (base + a) u).hasPing (tagOf j) = true →
            tagOf j ∈ (st (base + b) u).pingSent := by
          intro a b hab hb hhp
          have hstep1 : tagOf j ∈ (st (base + (a + 1)) u).pingSent := by
            have hltL : a < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
            have hmod := hmod_all a hltL
            have him := himmut a (by omega) u
            rw [← Nat.add_assoc, hst_succ, bfsOnCoverProtocol_recv_stage1 (by omega)]
            simp only [Finset.mem_union, Finset.mem_filter]
            exact Or.inr ⟨by rw [him.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, huj⟩, hhp⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
          clear hab
          induction m with
          | zero => exact hstep1
          | succ m ihm =>
            have hltmL : a + 1 + m < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
            have hmod := hmod_all (a + 1 + m) hltmL
            rw [show base + (a + 1 + (m + 1)) = base + (a + 1 + m) + 1 by omega,
              hst_succ, bfsOnCoverProtocol_recv_stage1 (by omega)]
            exact Finset.mem_union_left _ (ihm (by omega))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h2.2 (hmono_ps s₁ s₂ hlt hs₂ h1.1)
        · exact h1.2 (hmono_ps s₂ s₁ hgt hs₁ h2.1)
      · simp [huj]
    refine (Finset.sum_le_sum fun u _ ↦ hbound_u u).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp
  -- Stage 2a messages ≤ ∑_{j ∈ pinged} |C_j|:
  have hm2a : (∑ k ∈ Finset.range d,
      (bfsOnCoverProtocol d).roundMessages G id inp (base + (d + k))) ≤
      ∑ j ∈ pingedClusters cov root p, (cov.cluster j).verts.card := by
    simp only [KT1Protocol.roundMessages_eq]
    rw [Finset.sum_comm]
    have hbound_u : ∀ u : V,
        (∑ k ∈ Finset.range d, ((G.neighborFinset u).filter fun w ↦
          ((bfsOnCoverProtocol d).send (base + (d + k)) (st (base + (d + k)) u)
            (id w)).isSome).card) ≤
        ∑ j ∈ pingedClusters cov root p,
          if u ∈ (cov.cluster j).verts then ((cov.cluster j).children u).card else 0 := by
      intro u
      have hstep_k : ∀ k ∈ Finset.range d,
          ((G.neighborFinset u).filter fun w ↦
            ((bfsOnCoverProtocol d).send (base + (d + k)) (st (base + (d + k)) u)
              (id w)).isSome).card ≤
          ∑ j ∈ pingedClusters cov root p,
            if u ∈ (cov.cluster j).verts ∧
              (st (base + (d + k)) u).isAwake (tagOf j) = true ∧
              tagOf j ∉ (st (base + (d + k)) u).wakeSent then
              ((cov.cluster j).children u).card else 0 := by
        intro k hk
        have hlt : k < d := Finset.mem_range.mp hk
        have hltL : d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
        have hmod := hmod_all (d + k) hltL
        have him := himmut (d + k) (by omega) u
        have hsub : ((G.neighborFinset u).filter fun w ↦
            ((bfsOnCoverProtocol d).send (base + (d + k)) (st (base + (d + k)) u)
              (id w)).isSome) ⊆
            (pingedClusters cov root p).biUnion fun j ↦
              if u ∈ (cov.cluster j).verts ∧
                  (st (base + (d + k)) u).isAwake (tagOf j) = true ∧
                  tagOf j ∉ (st (base + (d + k)) u).wakeSent then
                (cov.cluster j).children u
              else ∅ := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨_, hsome⟩
          simp only [bfsOnCoverProtocol_send] at hsome
          split_ifs at hsome with h0
          · simp at hsome
          · have hne0 : bfsOnCoverSendMsgs d (base + (d + k)) (st (base + (d + k)) u) (id w) ≠ 0 :=
              fun h ↦ h0 (by simp [h])
            obtain ⟨msg, hmsg⟩ := Multiset.exists_mem_of_ne_zero hne0
            rw [bfsOnCoverSendMsgs_stage2a (by omega) (by omega), Multiset.mem_filterMap] at hmsg
            rcases hmsg with ⟨t, ht, hopt⟩
            split_ifs at hopt with hcond
            have ht' := Finset.mem_val.mp ht
            rw [him.2.2.1, hmem_clusters_iff] at ht'
            rcases ht' with ⟨j, rfl, huj⟩
            have hj := (hawake_invar k (by omega) u j).2.1 hcond.1 |>.2
            refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
            have hall : u ∈ (cov.cluster j).verts ∧
                (st (base + (d + k)) u).isAwake (tagOf j) = true ∧
                tagOf j ∉ (st (base + (d + k)) u).wakeSent := ⟨huj, hcond.1, hcond.2.1⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
            have hcid := hcond.2.2
            rw [him.2.2.2.1, hcov2 u j, ClusterTree.localView_childIds, Finset.mem_image] at hcid
            rcases hcid with ⟨w', hw', hwid⟩
            exact hid hwid ▸ hw'
        refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs <;> simp
      refine (Finset.sum_le_sum hstep_k).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases huj : u ∈ (cov.cluster j).verts
      · simp only [huj, true_and, ↓reduceIte]
        refine sum_ite_atMostOnce d _ _ fun s₁ s₂ hs₁ hs₂ h1 h2 ↦ ?_
        by_contra hne
        have hmono_ws : ∀ a b, a < b → b < d →
            (st (base + (d + a)) u).isAwake (tagOf j) = true →
            tagOf j ∈ (st (base + (d + b)) u).wakeSent := by
          intro a b hab hb haw
          have hstep1 : tagOf j ∈ (st (base + (d + (a + 1))) u).wakeSent := by
            have hltL : d + a < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
            have hmod := hmod_all (d + a) hltL
            have him := himmut (d + a) (by omega) u
            rw [show base + (d + (a + 1)) = base + (d + a) + 1 by omega,
              hst_succ, bfsOnCoverProtocol_recv_stage2a (by omega) (by omega)]
            simp only [Finset.mem_union, Finset.mem_filter]
            exact Or.inr ⟨by rw [him.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, huj⟩, haw⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
          clear hab
          induction m with
          | zero => exact hstep1
          | succ m ihm =>
            have hltL : d + (a + 1 + m) < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
            have hmod := hmod_all (d + (a + 1 + m)) hltL
            rw [show base + (d + (a + 1 + (m + 1))) = base + (d + (a + 1 + m)) + 1 by omega,
              hst_succ, bfsOnCoverProtocol_recv_stage2a (by omega) (by omega)]
            exact Finset.mem_union_left _ (ihm (by omega))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h2.2 (hmono_ws s₁ s₂ hlt hs₂ h1.1)
        · exact h1.2 (hmono_ws s₂ s₁ hgt hs₁ h2.1)
      · simp [huj]
    refine (Finset.sum_le_sum fun u _ ↦ hbound_u u).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_filter, show Finset.univ.filter (fun u ↦ u ∈ (cov.cluster j).verts) =
      (cov.cluster j).verts by ext u; simp, (cov.cluster j).sum_card_children]
    exact Nat.sub_le _ _
  -- Stage 2b messages ≤ ∑_{j ∈ pinged} |C_j|:
  have hm2b : (∑ k ∈ Finset.range d,
      (bfsOnCoverProtocol d).roundMessages G id inp (base + (2 * d + k))) ≤
      ∑ j ∈ pingedClusters cov root p, (cov.cluster j).verts.card := by
    simp only [KT1Protocol.roundMessages_eq]
    rw [Finset.sum_comm]
    have hbound_u : ∀ u : V,
        (∑ k ∈ Finset.range d, ((G.neighborFinset u).filter fun w ↦
          ((bfsOnCoverProtocol d).send (base + (2 * d + k)) (st (base + (2 * d + k)) u)
            (id w)).isSome).card) ≤
        ∑ j ∈ pingedClusters cov root p, if u ∈ (cov.cluster j).verts then 1 else 0 := by
      intro u
      have hstep_k : ∀ k ∈ Finset.range d,
          ((G.neighborFinset u).filter fun w ↦
            ((bfsOnCoverProtocol d).send (base + (2 * d + k)) (st (base + (2 * d + k)) u)
              (id w)).isSome).card ≤
          ∑ j ∈ pingedClusters cov root p,
            if u ∈ (cov.cluster j).verts ∧
              (st (base + (2 * d + k)) u).isAwake (tagOf j) = true ∧
              ((st (base + (2 * d + k)) u).treeView (tagOf j)).childIds ⊆
                (st (base + (2 * d + k)) u).convHeard (tagOf j) ∧
              tagOf j ∉ (st (base + (2 * d + k)) u).convSent then 1 else 0 := by
        intro k hk
        have hlt : k < d := Finset.mem_range.mp hk
        have hltL : 2 * d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
        have hmod := hmod_all (2 * d + k) hltL
        have him := himmut (2 * d + k) (by omega) u
        have hsub : ((G.neighborFinset u).filter fun w ↦
            ((bfsOnCoverProtocol d).send (base + (2 * d + k)) (st (base + (2 * d + k)) u)
              (id w)).isSome) ⊆
            (pingedClusters cov root p).biUnion fun j ↦
              if u ∈ (cov.cluster j).verts ∧
                  (st (base + (2 * d + k)) u).isAwake (tagOf j) = true ∧
                  ((st (base + (2 * d + k)) u).treeView (tagOf j)).childIds ⊆
                    (st (base + (2 * d + k)) u).convHeard (tagOf j) ∧
                  tagOf j ∉ (st (base + (2 * d + k)) u).convSent then
                (G.neighborFinset u).filter fun w ↦
                  ((cov.cluster j).parent u).map id = some (id w)
              else ∅ := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwN, hsome⟩
          simp only [bfsOnCoverProtocol_send] at hsome
          split_ifs at hsome with h0
          · simp at hsome
          · have hne0 : bfsOnCoverSendMsgs d (base + (2 * d + k)) (st (base + (2 * d + k)) u)
                (id w) ≠ 0 := fun h ↦ h0 (by simp [h])
            obtain ⟨msg, hmsg⟩ := Multiset.exists_mem_of_ne_zero hne0
            rw [bfsOnCoverSendMsgs_stage2b (by omega) (by omega), Multiset.mem_filterMap] at hmsg
            rcases hmsg with ⟨t, ht, hopt⟩
            split_ifs at hopt with hcond
            have ht' := Finset.mem_val.mp ht
            rw [him.2.2.1, hmem_clusters_iff] at ht'
            rcases ht' with ⟨j, rfl, huj⟩
            have hj := hcond.1
            rw [(hawake_const_ge_2d (2 * d + k) (by omega) (by omega) u).2, hawake_at_2d] at hj
            refine Finset.mem_biUnion.mpr ⟨j, hj.2, ?_⟩
            have hall : u ∈ (cov.cluster j).verts ∧
                (st (base + (2 * d + k)) u).isAwake (tagOf j) = true ∧
                ((st (base + (2 * d + k)) u).treeView (tagOf j)).childIds ⊆
                  (st (base + (2 * d + k)) u).convHeard (tagOf j) ∧
                tagOf j ∉ (st (base + (2 * d + k)) u).convSent :=
              ⟨huj, hcond.1, hcond.2.2.1, hcond.2.1⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, Finset.mem_filter]
            refine ⟨hwN, ?_⟩
            have := hcond.2.2.2
            rwa [him.2.2.2.1, hcov2 u j, ClusterTree.localView_parentId] at this
        refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs
        · cases hpar : (cov.cluster j).parent u with
          | none => simp
          | some q =>
            have hsubq : ((G.neighborFinset u).filter fun w ↦
                Option.map id (some q) = some (id w)) ⊆ {q} := by
              intro w hw
              have := (Finset.mem_filter.mp hw).2
              simp only [Option.map_some, Option.some.injEq] at this
              exact Finset.mem_singleton.mpr (hid this).symm
            exact (Finset.card_le_card hsubq).trans (by simp)
        · simp
      refine (Finset.sum_le_sum hstep_k).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases huj : u ∈ (cov.cluster j).verts
      · simp only [huj, true_and, ↓reduceIte]
        refine sum_ite_atMostOnce d 1 _ fun s₁ s₂ hs₁ hs₂ h1 h2 ↦ ?_
        by_contra hne
        have hmono_cs : ∀ a b, a < b → b < d →
            (st (base + (2 * d + a)) u).isAwake (tagOf j) = true →
            ((st (base + (2 * d + a)) u).treeView (tagOf j)).childIds ⊆
              (st (base + (2 * d + a)) u).convHeard (tagOf j) →
            tagOf j ∈ (st (base + (2 * d + b)) u).convSent := by
          intro a b hab hb haw hsub
          have hstep1 : tagOf j ∈ (st (base + (2 * d + (a + 1))) u).convSent := by
            have hltL : 2 * d + a < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
            have hmod := hmod_all (2 * d + a) hltL
            have him := himmut (2 * d + a) (by omega) u
            rw [show base + (2 * d + (a + 1)) = base + (2 * d + a) + 1 by omega,
              hst_succ, bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)]
            simp only [Finset.mem_union, Finset.mem_filter]
            exact Or.inr ⟨by rw [him.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, huj⟩, haw, hsub⟩
          exact (hconv_mono (a + 1) b (Nat.succ_le_of_lt hab) (by omega) u (tagOf j)).2.2 hstep1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h2.2.2 (hmono_cs s₁ s₂ hlt hs₂ h1.1 h1.2.1)
        · exact h1.2.2 (hmono_cs s₂ s₁ hgt hs₁ h2.1 h2.2.1)
      · simp [huj]
    refine (Finset.sum_le_sum fun u _ ↦ hbound_u u).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp
  -- Stage 2c messages ≤ ∑_{j ∈ pinged} |C_j|:
  have hm2c : (∑ k ∈ Finset.range d,
      (bfsOnCoverProtocol d).roundMessages G id inp (base + (3 * d + k))) ≤
      ∑ j ∈ pingedClusters cov root p, (cov.cluster j).verts.card := by
    simp only [KT1Protocol.roundMessages_eq]
    rw [Finset.sum_comm]
    have hbound_u : ∀ u : V,
        (∑ k ∈ Finset.range d, ((G.neighborFinset u).filter fun w ↦
          ((bfsOnCoverProtocol d).send (base + (3 * d + k)) (st (base + (3 * d + k)) u)
            (id w)).isSome).card) ≤
        ∑ j ∈ pingedClusters cov root p,
          if u ∈ (cov.cluster j).verts then ((cov.cluster j).children u).card else 0 := by
      intro u
      have hstep_k : ∀ k ∈ Finset.range d,
          ((G.neighborFinset u).filter fun w ↦
            ((bfsOnCoverProtocol d).send (base + (3 * d + k)) (st (base + (3 * d + k)) u)
              (id w)).isSome).card ≤
          ∑ j ∈ pingedClusters cov root p,
            if u ∈ (cov.cluster j).verts ∧
              ((st (base + (3 * d + k)) u).knownTable (tagOf j)).isSome ∧
              tagOf j ∉ (st (base + (3 * d + k)) u).bcastSent then
              ((cov.cluster j).children u).card else 0 := by
        intro k hk
        have hlt : k < d := Finset.mem_range.mp hk
        have hltL : 3 * d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
        have hmod := hmod_all (3 * d + k) hltL
        have him := himmut (3 * d + k) (by omega) u
        have hsub : ((G.neighborFinset u).filter fun w ↦
            ((bfsOnCoverProtocol d).send (base + (3 * d + k)) (st (base + (3 * d + k)) u)
              (id w)).isSome) ⊆
            (pingedClusters cov root p).biUnion fun j ↦
              if u ∈ (cov.cluster j).verts ∧
                  ((st (base + (3 * d + k)) u).knownTable (tagOf j)).isSome ∧
                  tagOf j ∉ (st (base + (3 * d + k)) u).bcastSent then
                (cov.cluster j).children u
              else ∅ := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨_, hsome⟩
          simp only [bfsOnCoverProtocol_send] at hsome
          split_ifs at hsome with h0
          · simp at hsome
          · have hne0 : bfsOnCoverSendMsgs d (base + (3 * d + k)) (st (base + (3 * d + k)) u)
                (id w) ≠ 0 := fun h ↦ h0 (by simp [h])
            obtain ⟨msg, hmsg⟩ := Multiset.exists_mem_of_ne_zero hne0
            rw [bfsOnCoverSendMsgs_stage2c (by omega) (by omega), Multiset.mem_filterMap] at hmsg
            rcases hmsg with ⟨t, ht, hopt⟩
            have ht' := Finset.mem_val.mp ht
            rw [him.2.2.1, hmem_clusters_iff] at ht'
            rcases ht' with ⟨j, rfl, huj⟩
            cases hkt : (st (base + (3 * d + k)) u).knownTable (tagOf j) with
            | none => simp [hkt] at hopt
            | some tbl =>
              simp only [hkt] at hopt
              split_ifs at hopt with hcond
              have hj := ((hbcast_invar k (by omega) u j).2.1 tbl hkt).2.1
              refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
              have hall : u ∈ (cov.cluster j).verts ∧
                  ((st (base + (3 * d + k)) u).knownTable (tagOf j)).isSome ∧
                  tagOf j ∉ (st (base + (3 * d + k)) u).bcastSent :=
                ⟨huj, by simp [hkt], hcond.1⟩
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
              have hcid := hcond.2
              rw [him.2.2.2.1, hcov2 u j, ClusterTree.localView_childIds, Finset.mem_image] at hcid
              rcases hcid with ⟨w', hw', hwid⟩
              exact hid hwid ▸ hw'
        refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs <;> simp
      refine (Finset.sum_le_sum hstep_k).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases huj : u ∈ (cov.cluster j).verts
      · simp only [huj, true_and, ↓reduceIte]
        refine sum_ite_atMostOnce d _ _ fun s₁ s₂ hs₁ hs₂ h1 h2 ↦ ?_
        by_contra hne
        have hmono_bs : ∀ a b, a < b → b < d →
            ((st (base + (3 * d + a)) u).knownTable (tagOf j)).isSome →
            tagOf j ∈ (st (base + (3 * d + b)) u).bcastSent := by
          intro a b hab hb hsome
          have hstep1 : tagOf j ∈ (st (base + (3 * d + (a + 1))) u).bcastSent := by
            have hltL : 3 * d + a < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
            have hmod := hmod_all (3 * d + a) hltL
            have him := himmut (3 * d + a) (by omega) u
            rw [show base + (3 * d + (a + 1)) = base + (3 * d + a) + 1 by omega,
              hst_succ, bfsOnCoverProtocol_recv_stage2c (by omega) (by omega)]
            simp only [Finset.mem_union, Finset.mem_filter]
            exact Or.inr ⟨by rw [him.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, huj⟩, hsome⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
          clear hab
          induction m with
          | zero => exact hstep1
          | succ m ihm =>
            have hltL : 3 * d + (a + 1 + m) < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
            have hmod := hmod_all (3 * d + (a + 1 + m)) hltL
            rw [show base + (3 * d + (a + 1 + (m + 1))) = base + (3 * d + (a + 1 + m)) + 1 by omega,
              hst_succ, bfsOnCoverProtocol_recv_stage2c (by omega) (by omega)]
            exact Finset.mem_union_left _ (ihm (by omega))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h2.2 (hmono_bs s₁ s₂ hlt hs₂ h1.1)
        · exact h1.2 (hmono_bs s₂ s₁ hgt hs₁ h2.1)
      · simp [huj]
    refine (Finset.sum_le_sum fun u _ ↦ hbound_u u).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_filter, show Finset.univ.filter (fun u ↦ u ∈ (cov.cluster j).verts) =
      (cov.cluster j).verts by ext u; simp, (cov.cluster j).sum_card_children]
    exact Nat.sub_le _ _
  -- Stage 3 messages ≤ |{w | G.dist root w = p + 1}|:
  have h4d_mod : (base + 4 * d) % bfsPhaseLen d = 4 * d :=
    hmod_all (4 * d) (by rw [bfsPhaseLen_eq]; omega)
  have hm3 : (bfsOnCoverProtocol d).roundMessages G id inp (base + 4 * d) ≤
      (Finset.univ.filter fun w : V ↦ G.dist root w = p + 1).card := by
    rw [KT1Protocol.roundMessages_eq]
    have hsend_iff : ∀ u w, G.Adj u w →
        (((bfsOnCoverProtocol d).send (base + 4 * d) (st (base + 4 * d) u) (id w)).isSome ↔
          G.dist root u = p ∧ G.dist root w = p + 1 ∧
          ∀ u' : V, G.Adj u' w → G.dist root u' = p → id u ≤ id u') := by
      intro u w hadj
      rw [bfsOnCoverProtocol_send, bfsOnCoverSendMsgs_stage3 h4d_mod]
      by_cases hlex : (st (base + 4 * d) u).isLexMinOutgoing (id w) = true
      · simp only [hlex, ↓reduceIte, Multiset.card_singleton, one_ne_zero, Option.isSome_some,
          true_iff]
        exact (hlex_iff u w hadj).mp hlex
      · simp [hlex, ← hlex_iff u w hadj]
    calc
      ∑ u : V, ((G.neighborFinset u).filter fun w ↦
          ((bfsOnCoverProtocol d).send (base + 4 * d) (st (base + 4 * d) u) (id w)).isSome).card
          = ∑ u : V, ∑ w : V,
              if G.Adj u w ∧ ((bfsOnCoverProtocol d).send (base + 4 * d)
                (st (base + 4 * d) u) (id w)).isSome then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.card_filter]
            calc
              ∑ w ∈ G.neighborFinset u,
                  (if ((bfsOnCoverProtocol d).send (base + 4 * d)
                    (st (base + 4 * d) u) (id w)).isSome = true then 1 else 0)
                  = ∑ w ∈ Finset.univ.filter (fun w ↦ G.Adj u w),
                      (if ((bfsOnCoverProtocol d).send (base + 4 * d)
                        (st (base + 4 * d) u) (id w)).isSome = true then 1 else 0) := by
                    refine Finset.sum_congr (by ext w; simp [SimpleGraph.mem_neighborFinset])
                      fun _ _ ↦ rfl
              _ = ∑ w : V,
                    if G.Adj u w ∧ ((bfsOnCoverProtocol d).send (base + 4 * d)
                      (st (base + 4 * d) u) (id w)).isSome then 1 else 0 := by
                    rw [Finset.sum_filter]
                    refine Finset.sum_congr rfl fun w _ ↦ ?_
                    by_cases ha : G.Adj u w <;> simp [ha]
      _ = ∑ w : V, ∑ u : V,
            if G.Adj u w ∧ ((bfsOnCoverProtocol d).send (base + 4 * d)
              (st (base + 4 * d) u) (id w)).isSome then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ w : V, if G.dist root w = p + 1 then 1 else 0 := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            by_cases hdw : G.dist root w = p + 1
            · simp only [hdw, ↓reduceIte]
              rw [← Finset.card_filter]
              by_cases hne : (Finset.univ.filter fun u : V ↦ G.Adj u w ∧
                  ((bfsOnCoverProtocol d).send (base + 4 * d)
                    (st (base + 4 * d) u) (id w)).isSome).Nonempty
              · rcases hne with ⟨u₀, hu₀⟩
                have hsub : (Finset.univ.filter fun u : V ↦ G.Adj u w ∧
                    ((bfsOnCoverProtocol d).send (base + 4 * d)
                      (st (base + 4 * d) u) (id w)).isSome) ⊆ {u₀} := by
                  intro u hu
                  rcases (Finset.mem_filter.mp hu₀).2 with ⟨h0a, h0s⟩
                  rcases (Finset.mem_filter.mp hu).2 with ⟨ha, hs⟩
                  have h0 := (hsend_iff u₀ w h0a).mp h0s
                  have h1 := (hsend_iff u w ha).mp hs
                  exact Finset.mem_singleton.mpr
                    (hid (le_antisymm (h1.2.2 u₀ h0a h0.1) (h0.2.2 u ha h1.1)))
                exact (Finset.card_le_card hsub).trans (by simp)
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
            · simp only [hdw, ↓reduceIte]
              have hz : (∑ u : V, if G.Adj u w ∧ ((bfsOnCoverProtocol d).send (base + 4 * d)
                  (st (base + 4 * d) u) (id w)).isSome then 1 else 0) = 0 := by
                refine Finset.sum_eq_zero fun u _ ↦ ?_
                split_ifs with h
                · exact absurd ((hsend_iff u w h.1).mp h.2).2.1 hdw
                · rfl
              omega
      _ = (Finset.univ.filter fun w : V ↦ G.dist root w = p + 1).card := by simp
  omega

/-- Multi-phase specification of `bfsOnCoverProtocol d`:
On any connected graph `G` with a `(κ, 2)`-sparse neighborhood cover `cov` of depth `≤ d` and
vertex overlap `≤ overlapBound`, after `P` phases (`P * (4 * d + 1)` rounds) with
`∀ u, G.dist root u ≤ P`:
1. The output parent pointers define a valid BFS tree
   `SimpleGraph.IsBFSTree G (parentGraph id out) root`.
2. Every non-root vertex outputs `some _` (for leader-election tag discovery).
3. Total messages are at most `|V| + 4 * (2 * d + 1) * |V| * overlapBound` (independent of `P`). -/
theorem bfsOnCoverProtocol_spec {κ d overlapBound : ℕ}
    (cov : SparseNeighborhoodCover G κ 2 d overlapBound)
    (tagOf : Fin cov.numClusters → ℕ) (htagInj : Function.Injective tagOf)
    (covOut : V → CoverOutput) {id : V → ℕ}
    (hcov1 : ∀ u : V,
      (covOut u).1 = (Finset.univ.filter fun j ↦ u ∈ (cov.cluster j).verts).image tagOf)
    (hcov2 : ∀ (u : V) (j : Fin cov.numClusters),
      (covOut u).2 (tagOf j) = (cov.cluster j).localView id u)
    (hid : Function.Injective id) (hconn : G.Connected) (root : V)
    {P : ℕ} (hP : ∀ u : V, G.dist root u ≤ P) :
    let inp : V → CoverOutput × Bool := fun v ↦ (covOut v, decide (v = root))
    let T := P * bfsPhaseLen d
    let out := (bfsOnCoverProtocol d).run G id inp T
    SimpleGraph.IsBFSTree G (parentGraph id out) root ∧
    (∀ u : V, u ≠ root → (out u).isSome) ∧
    (bfsOnCoverProtocol d).totalMessages G id inp T ≤
      Fintype.card V + 4 * (2 * d + 1) * Fintype.card V * overlapBound := by
  intro inp T out
  have hinit : PhaseStartInv cov covOut id root 0
      ((bfsOnCoverProtocol d).state G id inp (0 * bfsPhaseLen d)) := by
    rw [phaseStartInv_iff]
    intro u
    rw [zero_mul, KT1Protocol.state_zero, bfsOnCoverProtocol_init]
    have hdist0 : G.dist root u = 0 ↔ u = root := by
      rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
      exact ⟨fun h ↦ h.elim Eq.symm (fun hnr ↦ absurd (hconn root u) hnr),
        fun h ↦ Or.inl h.symm⟩
    have hle0 : G.dist root u ≤ 0 ↔ u = root := by
      rw [Nat.le_zero]; exact hdist0
    refine ⟨rfl, rfl, rfl, rfl,
      by apply Bool.eq_iff_iff.mpr; simp [inp, hle0],
      by apply Bool.eq_iff_iff.mpr; simp [inp, hdist0],
      fun _ ↦ rfl, fun hne hle ↦ absurd (hle0.mp hle) hne, fun _ ↦ rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hind : ∀ m : ℕ,
      PhaseStartInv cov covOut id root m
        ((bfsOnCoverProtocol d).state G id inp (m * bfsPhaseLen d)) ∧
      (bfsOnCoverProtocol d).totalMessages G id inp (m * bfsPhaseLen d) ≤
        (∑ p ∈ Finset.range m, (Finset.univ.filter fun w : V ↦ G.dist root w = p + 1).card) +
        4 * ∑ p ∈ Finset.range m, ∑ j ∈ pingedClusters cov root p, (cov.cluster j).verts.card := by
    intro m
    induction m with
    | zero => exact ⟨hinit, by simp⟩
    | succ m ih =>
      have hst3 :=
        (bfsOnCover_stage3 cov tagOf htagInj covOut hcov1 hcov2 hid hconn root m ih.1).2
      have hmsg :=
        bfsOnCover_phase_messages cov tagOf htagInj covOut hcov1 hcov2 hid hconn root m ih.1
      have hmul : (m + 1) * bfsPhaseLen d = m * bfsPhaseLen d + bfsPhaseLen d := by ring
      refine ⟨hmul.symm ▸ hst3, ?_⟩
      rw [hmul, KT1Protocol.totalMessages_eq, Finset.sum_range_add, ← KT1Protocol.totalMessages_eq,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hih2 := ih.2
      dsimp only [inp] at hih2 hmsg ⊢
      omega
  rcases hind P with ⟨hinvP, hmsgP⟩
  have hinvP' := (phaseStartInv_iff cov covOut id root P _).mp hinvP
  have htree : SimpleGraph.IsBFSTree G (parentGraph id out) root := by
    apply isBFSTree_parentGraph_of_levels hid hconn
    · dsimp only [out, T]
      rw [KT1Protocol.run_eq, bfsOnCoverProtocol_output]
      exact (hinvP' root).2.2.2.2.2.2.1 rfl
    · intro u hne
      dsimp only [out, T]
      rw [KT1Protocol.run_eq, bfsOnCoverProtocol_output]
      exact (hinvP' u).2.2.2.2.2.2.2.1 hne (hP u)
  have hsome : ∀ u : V, u ≠ root → (out u).isSome := by
    intro u hne
    obtain ⟨q, hq, _, _⟩ := (hinvP' u).2.2.2.2.2.2.2.1 hne (hP u)
    dsimp only [out, T]
    rw [KT1Protocol.run_eq, bfsOnCoverProtocol_output, hq]
    rfl
  have htype1 : (∑ p ∈ Finset.range P,
      (Finset.univ.filter fun w : V ↦ G.dist root w = p + 1).card) ≤ Fintype.card V := by
    calc
      ∑ p ∈ Finset.range P, (Finset.univ.filter fun w : V ↦ G.dist root w = p + 1).card
          = ((Finset.range P).biUnion fun p ↦
              Finset.univ.filter fun w : V ↦ G.dist root w = p + 1).card := by
            rw [Finset.card_biUnion]
            intro p₁ _ p₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            have h1 := (Finset.mem_filter.mp hw1).2
            have h2 := (Finset.mem_filter.mp hw2).2
            omega
      _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
      _ = Fintype.card V := Finset.card_univ
  have hping_card : ∀ j : Fin cov.numClusters,
      ((Finset.range P).filter fun p ↦ j ∈ pingedClusters cov root p).card ≤ 2 * d + 1 := by
    intro j
    by_cases hne : ((Finset.range P).filter fun p ↦ j ∈ pingedClusters cov root p).Nonempty
    · let pmin := ((Finset.range P).filter fun p ↦ j ∈ pingedClusters cov root p).min' hne
      have hpmin_mem := Finset.min'_mem _ hne
      rcases (mem_pingedClusters_iff cov root pmin j).mp (Finset.mem_filter.mp hpmin_mem).2 with
        ⟨u₁, hu₁, hd₁⟩
      have hsub : ((Finset.range P).filter fun p ↦ j ∈ pingedClusters cov root p) ⊆
          Finset.Icc pmin (pmin + 2 * d) := by
        intro p hp
        rw [Finset.mem_Icc]
        refine ⟨Finset.min'_le _ p hp, ?_⟩
        rcases (mem_pingedClusters_iff cov root p j).mp (Finset.mem_filter.mp hp).2 with
          ⟨u₂, hu₂, hd₂⟩
        have hdist12 : G.dist u₁ u₂ ≤ 2 * d :=
          ((cov.cluster j).dist_le_two_mul_depth hu₁ hu₂).trans
            (Nat.mul_le_mul_left 2 (cov.depth_le j))
        have htri : G.edist root u₂ ≤ G.edist root u₁ + G.edist u₁ u₂ := G.edist_triangle
        rw [← (hconn root u₂).coe_dist_eq_edist, ← (hconn root u₁).coe_dist_eq_edist,
          ← (hconn u₁ u₂).coe_dist_eq_edist, hd₁, hd₂] at htri
        have : p ≤ pmin + G.dist u₁ u₂ := by exact_mod_cast htri
        omega
      exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc]; omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hsum_clusters : (∑ j : Fin cov.numClusters, (cov.cluster j).verts.card) ≤
      Fintype.card V * overlapBound := by
    calc
      ∑ j : Fin cov.numClusters, (cov.cluster j).verts.card
          = ∑ j : Fin cov.numClusters, ∑ v : V, if v ∈ (cov.cluster j).verts then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ by simp
      _ = ∑ v : V, ∑ j : Fin cov.numClusters, if v ∈ (cov.cluster j).verts then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ v : V, (Finset.univ.filter fun j : Fin cov.numClusters ↦
            v ∈ (cov.cluster j).verts).card := by
            refine Finset.sum_congr rfl fun v _ ↦ by simp
      _ ≤ ∑ _v : V, overlapBound := Finset.sum_le_sum fun v _ ↦ cov.overlap_le v
      _ = Fintype.card V * overlapBound := by simp
  have htype2 : (∑ p ∈ Finset.range P,
      ∑ j ∈ pingedClusters cov root p, (cov.cluster j).verts.card) ≤
      (2 * d + 1) * Fintype.card V * overlapBound := by
    calc
      ∑ p ∈ Finset.range P, ∑ j ∈ pingedClusters cov root p, (cov.cluster j).verts.card
          = ∑ p ∈ Finset.range P, ∑ j : Fin cov.numClusters,
              if j ∈ pingedClusters cov root p then (cov.cluster j).verts.card else 0 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
      _ = ∑ j : Fin cov.numClusters, ∑ p ∈ Finset.range P,
            if j ∈ pingedClusters cov root p then (cov.cluster j).verts.card else 0 :=
            Finset.sum_comm
      _ = ∑ j : Fin cov.numClusters,
            ((Finset.range P).filter fun p ↦ j ∈ pingedClusters cov root p).card *
              (cov.cluster j).verts.card := by
            refine Finset.sum_congr rfl fun j _ ↦ by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j : Fin cov.numClusters, (2 * d + 1) * (cov.cluster j).verts.card :=
            Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (hping_card j)
      _ = (2 * d + 1) * ∑ j : Fin cov.numClusters, (cov.cluster j).verts.card := by
            rw [Finset.mul_sum]
      _ ≤ (2 * d + 1) * (Fintype.card V * overlapBound) :=
            Nat.mul_le_mul_left _ hsum_clusters
      _ = (2 * d + 1) * Fintype.card V * overlapBound := by ring
  refine ⟨htree, hsome, ?_⟩
  have h4 : 4 * ((2 * d + 1) * Fintype.card V * overlapBound) =
      4 * (2 * d + 1) * Fintype.card V * overlapBound := by ring
  dsimp only [T]
  omega

end BFSOnCoverSpec

/-! ### Section 3 Main Theorem (`main.tex:403-405`) -/

section RandomizedBFSTheorem

/-- Full randomized BFS protocol (`BFSConstruction`, `main.tex:396-411`) parameterized by
`κ' = Nat.clog 2 n`: first constructs a `(κ', 2)`-sparse neighborhood cover of depth `≤ 4 * κ'`,
then runs `bfsOnCoverProtocol (4 * κ')`. -/
noncomputable def randomizedBFSProtocol (κ' : ℕ) :=
  ((coverConstructionProtocol κ' 2).carry Bool).seq (coverConstructionRounds κ' 2)
    (bfsOnCoverProtocol (4 * κ'))

/-- Helper numeric bound: for `2 ≤ n`, `Nat.clog 2 n ≤ 4 * Real.log n`. -/
lemma clog_two_le_four_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 4 * Real.log n := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := log_two_ge_half
  have hclog_le : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_succ_log_self (by decide) n).le
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n) := by positivity
    have hle := Real.log_le_log hpos hpow
    rwa [Real.log_pow] at hle
  have hlog_n : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hcast : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hclog_le
  nlinarith

/-- Helper: `n ^ (1 / Nat.clog 2 n) ≤ 2` for `2 ≤ n`. -/
lemma rpow_inv_clog_two_le_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 / (Nat.clog 2 n : ℝ)) ≤ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hc_pos : 0 < Nat.clog 2 n := by
    have h1 : 1 = Nat.clog 2 2 := by decide
    have := Nat.clog_mono_right 2 hn
    omega
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by decide) n
  calc
    (n : ℝ) ^ (1 / (Nat.clog 2 n : ℝ))
        ≤ ((2 : ℝ) ^ (Nat.clog 2 n : ℝ)) ^ (1 / (Nat.clog 2 n : ℝ)) :=
          Real.rpow_le_rpow hn_pos.le hpow (by positivity)
    _ = (2 : ℝ) ^ ((Nat.clog 2 n : ℝ) * (1 / (Nat.clog 2 n : ℝ))) := by
          rw [← Real.rpow_mul (by norm_num)]
    _ = (2 : ℝ) ^ (1 : ℝ) := by
          congr 1; exact mul_one_div_cancel (by positivity)
    _ = 2 := Real.rpow_one 2

/-- **Section 3 Theorem (`main.tex:403-405`)**:
For every polynomial high-probability exponent `c : ℕ`, there exist universal constants
`C_time, C_msg > 0` such that `randomizedBFSProtocol` is a distributed randomized Monte Carlo
algorithm in `KT1` LOCAL that, on every finite connected graph `G` (`n ≥ 2`, diameter `≤ D`) with
injective IDs and designated root `root`, terminates in at most
`C_time * (D * log n + (log n)^3)` rounds and with probability at least `1 - n ^ (-c)` outputs a
valid BFS tree `SimpleGraph.IsBFSTree G (parentGraph id out) root` using at most
`C_msg * n * (log n)^3` messages. -/
theorem thm_randomizedBFS (c : ℕ) :
    ∃ C_time C_msg : ℝ, 0 < C_time ∧ 0 < C_msg ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hn : 2 ≤ Fintype.card V) (_hconn : G.Connected)
        {id : V → ℕ} (_hid : Function.Injective id)
        (root : V) (D : ℕ) (_hD : ∀ u : V, G.dist root u ≤ D),
        let n := Fintype.card V
        let κ := Nat.clog 2 n
        let T := coverConstructionRounds κ 2 + D * bfsPhaseLen (4 * κ)
        (T : ℝ) ≤ C_time * ((D : ℝ) * Real.log n + (Real.log n) ^ 3) ∧
        ((coverCoinsPMF V κ c).toOuterMeasure
          { coins : Fin κ → V → Bool |
            let inp : V → (Fin κ → Bool) × Bool := fun v ↦ (fun i ↦ coins i v, decide (v = root))
            let out := (randomizedBFSProtocol κ).run G id inp T
            SimpleGraph.IsBFSTree G (parentGraph id out) root ∧
            (((randomizedBFSProtocol κ).totalMessages G id inp T : ℝ) ≤
              C_msg * (n : ℝ) * (Real.log n) ^ 3) }).toReal ≥
          1 - (n : ℝ) ^ (-(c : ℝ)) := by
  have ha_pos : 0 < coverAlpha c := coverAlpha_pos c
  refine ⟨2048, 6200 * coverAlpha c, by norm_num, by positivity, ?_⟩
  intro V _ _ G _ hn hconn id hid root D hD n κ T
  have hκ_pos : 1 ≤ κ := by
    have h1 : 1 = Nat.clog 2 2 := by decide
    rw [h1]; exact Nat.clog_mono_right 2 hn
  have hκ_phases : coverPhases κ n = κ := by
    rw [coverPhases_eq]; exact min_self _
  have hκ_le_n : κ ≤ n := hκ_phases ▸ coverPhases_le_n κ n
  have hκ_log : (κ : ℝ) ≤ 4 * Real.log n := clog_two_le_four_mul_log hn
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    log_two_ge_half.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlog_pos : 0 < Real.log n := by linarith
  have hκ_ge1 : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ_pos
  have hrpow2 : (n : ℝ) ^ (1 / (κ : ℝ)) ≤ 2 := rpow_inv_clog_two_le_two hn
  refine ⟨?_, ?_⟩
  · have hcov_r : coverConstructionRounds κ 2 ≤ 32 * κ ^ 3 := by
      have := coverConstructionRounds_le κ 2; linarith
    have hT_nat : T ≤ 32 * κ ^ 3 + D * (17 * κ) := by
      dsimp only [T]
      rw [bfsPhaseLen_eq]
      have hmul : D * (4 * (4 * κ) + 1) ≤ D * (17 * κ) := Nat.mul_le_mul_left D (by omega)
      omega
    have hT_real : (T : ℝ) ≤ 32 * (κ : ℝ) ^ 3 + (D : ℝ) * (17 * (κ : ℝ)) := by
      exact_mod_cast hT_nat
    have hκ3 : (κ : ℝ) ^ 3 ≤ 64 * (Real.log n) ^ 3 := by
      have h1 : (κ : ℝ) ^ 3 ≤ (4 * Real.log n) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hκ_log 3
      linarith [show (4 * Real.log n) ^ 3 = 64 * (Real.log n) ^ 3 by ring]
    have hD_term : (D : ℝ) * (17 * (κ : ℝ)) ≤ 68 * ((D : ℝ) * Real.log n) := by
      have : 17 * (κ : ℝ) ≤ 68 * Real.log n := by linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) D]
    nlinarith [pow_nonneg hlog_pos.le 3]
  · let E : Set (Fin κ → V → Bool) :=
      { coins : Fin κ → V → Bool |
        let inp : V → (Fin κ → Bool) × Bool := fun v ↦ (fun i ↦ coins i v, decide (v = root))
        let out := (randomizedBFSProtocol κ).run G id inp T
        SimpleGraph.IsBFSTree G (parentGraph id out) root ∧
        (((randomizedBFSProtocol κ).totalMessages G id inp T : ℝ) ≤
          6200 * coverAlpha c * (n : ℝ) * (Real.log n) ^ 3) }
    have hsub : coverGoodEvent G id κ 2 c ⊆ E := by
      intro coins hgood
      have hspec_cov := coverConstructionProtocol_spec (G := G) hid (by norm_num : 1 ≤ 2) coins
      let pairs := coverActivePairs G κ 2 coins
      let e : pairs ≃ Fin pairs.card := pairs.equivFin
      let overlapNat := Nat.floor (8 * coverAlpha c * (κ : ℝ) * Real.log n)
      have hdeg_le : ∀ v : V, (coverVertexDegree G id κ 2 coins v : ℝ) ≤
          8 * coverAlpha c * (κ : ℝ) * Real.log n := by
        intro v
        have h1 : (coverVertexDegree G id κ 2 coins v : ℝ) ≤
            4 * coverAlpha c * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n :=
          coverVertexDegree_le_of_goodEvent_of_eq G id hκ_pos hn hκ_phases hgood v
        have hmul : 4 * coverAlpha c * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n ≤
            4 * coverAlpha c * (κ : ℝ) * 2 * Real.log n := by
          have : 0 ≤ 4 * coverAlpha c * (κ : ℝ) * Real.log n := by positivity
          nlinarith
        linarith
      let cov : SparseNeighborhoodCover G κ 2 (4 * κ) overlapNat :=
        { numClusters := pairs.card
          cluster := fun idx ↦ coverClusterTree G id κ 2 coins (e.symm idx).1.1 (e.symm idx).1.2
          depth_le := fun idx ↦ by
            rw [coverClusterTree_depth]
            have := coverRadius_le κ 2 (e.symm idx).1.1.val
            omega
          overlap_le := fun v ↦ by
            have hcard_eq : (Finset.univ.filter fun idx : Fin pairs.card ↦
                v ∈ (coverClusterTree G id κ 2 coins (e.symm idx).1.1
                  (e.symm idx).1.2).verts).card = coverVertexDegree G id κ 2 coins v := by
              let S_v := pairs.filter fun q ↦ v ∈ (coverClusterTree G id κ 2 coins q.1 q.2).verts
              have h1 : (Finset.univ.filter fun idx : Fin pairs.card ↦
                  v ∈ (coverClusterTree G id κ 2 coins (e.symm idx).1.1
                    (e.symm idx).1.2).verts).card = S_v.card := by
                refine Finset.card_bij (fun idx _ ↦ (e.symm idx).1)
                  (fun idx hidx ↦
                    Finset.mem_filter.mpr ⟨(e.symm idx).2, (Finset.mem_filter.mp hidx).2⟩)
                  (fun a _ b _ h ↦ e.symm.injective (Subtype.ext h))
                  (fun q hq ↦ ⟨e ⟨q, (Finset.mem_filter.mp hq).1⟩,
                    Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hq).2⟩,
                    by simp⟩)
              rw [h1]
              have hS : S_v = Finset.univ.biUnion fun i : Fin κ ↦
                  ((coverPhaseSources G κ 2 coins i).filter fun s ↦
                    v ∈ (coverClusterTree G id κ 2 coins i s).verts).image fun s ↦ (i, s) := by
                ext ⟨i, s⟩
                simp only [S_v, pairs, coverActivePairs_eq, Finset.mem_filter, Finset.mem_biUnion,
                  Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
                constructor
                · rintro ⟨⟨j, s', hs', rfl, rfl⟩, hv⟩
                  exact ⟨j, s', ⟨hs', hv⟩, rfl, rfl⟩
                · rintro ⟨j, s', ⟨hs', hv⟩, rfl, rfl⟩
                  exact ⟨⟨j, s', hs', rfl, rfl⟩, hv⟩
              rw [hS, Finset.card_biUnion]
              · rw [coverVertexDegree_eq]
                exact Finset.sum_congr rfl fun i _ ↦
                  Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).2
              · intro i _ j _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro q hqi hqj
                rcases Finset.mem_image.mp hqi with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp hqj with ⟨_, _, heq⟩
                exact hne (Prod.mk.inj heq).1.symm
            rw [hcard_eq]
            exact Nat.le_floor (hdeg_le v)
          covers_ball := fun v ↦ by
            have hlt : κ - 1 < κ := by omega
            have hlast : ∀ u : V, coins ⟨κ - 1, hlt⟩ u = true :=
              coverGoodEvent_last hgood ⟨κ - 1, hlt⟩ (by dsimp only; omega)
            obtain ⟨i, s, hsS, hball⟩ := cover_covers_ball G id hκ_pos hlast v
            have hmem : (i, s) ∈ pairs := by
              rw [show pairs = _ from coverActivePairs_eq G κ 2 coins]
              exact Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨s, hsS, rfl⟩⟩
            exact ⟨e ⟨(i, s), hmem⟩, by simpa using hball⟩ }
      let tagOf : Fin cov.numClusters → ℕ :=
        fun j ↦ Nat.pair (e.symm j).1.1.val (id (e.symm j).1.2)
      have htagInj : Function.Injective tagOf := fun a b hab ↦ by
        have hp := Nat.pair_eq_pair.mp hab
        exact e.symm.injective (Subtype.ext (Prod.ext (Fin.ext hp.1) (hid hp.2)))
      let covOut : V → CoverOutput :=
        (coverConstructionProtocol κ 2).run G id (fun v i ↦ coins i v) (coverConstructionRounds κ 2)
      have hcov1 : ∀ u : V,
          (covOut u).1 = (Finset.univ.filter fun j ↦ u ∈ (cov.cluster j).verts).image tagOf := by
        intro u
        rw [(hspec_cov.1 u).1]
        ext tag
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_filter]
        constructor
        · rintro ⟨i, s, ⟨hsS, huC⟩, rfl⟩
          have hmem : (i, s) ∈ pairs := by
            rw [show pairs = _ from coverActivePairs_eq G κ 2 coins]
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨s, hsS, rfl⟩⟩
          exact ⟨e ⟨(i, s), hmem⟩, by simpa [cov, e] using huC, by simp [tagOf, e]⟩
        · rintro ⟨j, huj, rfl⟩
          have hjmem : (e.symm j).1 ∈ Finset.univ.biUnion fun i : Fin κ ↦
              (coverPhaseSources G κ 2 coins i).image fun s ↦ (i, s) :=
            coverActivePairs_eq G κ 2 coins ▸ (e.symm j).2
          rcases Finset.mem_biUnion.mp hjmem with ⟨i, _, himg⟩
          rcases Finset.mem_image.mp himg with ⟨s, hsS, heq⟩
          have h1 : (e.symm j).1.1 = i := (congrArg Prod.fst heq).symm
          have h2 : (e.symm j).1.2 = s := (congrArg Prod.snd heq).symm
          exact ⟨i, s, ⟨hsS, by simpa [cov, h1, h2] using huj⟩,
            by dsimp only [tagOf]; rw [h1, h2]⟩
      have hcov2 : ∀ (u : V) (j : Fin cov.numClusters),
          (covOut u).2 (tagOf j) = (cov.cluster j).localView id u := by
        intro u j
        have hjmem : (e.symm j).1 ∈ Finset.univ.biUnion fun i : Fin κ ↦
            (coverPhaseSources G κ 2 coins i).image fun s ↦ (i, s) :=
          coverActivePairs_eq G κ 2 coins ▸ (e.symm j).2
        rcases Finset.mem_biUnion.mp hjmem with ⟨i, _, himg⟩
        rcases Finset.mem_image.mp himg with ⟨s, hsS, heq⟩
        have h1 : (e.symm j).1.1 = i := (congrArg Prod.fst heq).symm
        have h2 : (e.symm j).1.2 = s := (congrArg Prod.snd heq).symm
        dsimp only [tagOf, cov]
        rw [h1, h2]
        exact (hspec_cov.1 u).2 i s hsS
      have hbfs := bfsOnCoverProtocol_spec cov tagOf htagInj covOut hcov1 hcov2 hid hconn root hD
      let inp : V → (Fin κ → Bool) × Bool := fun v ↦ (fun i ↦ coins i v, decide (v = root))
      have hstage1_run : ((coverConstructionProtocol κ 2).carry Bool).run G id inp
          (coverConstructionRounds κ 2) = fun v ↦ (covOut v, decide (v = root)) := by
        funext v; rw [KT1Protocol.carry_run]
      have hrun_eq : (randomizedBFSProtocol κ).run G id inp T =
          (bfsOnCoverProtocol (4 * κ)).run G id (fun v ↦ (covOut v, decide (v = root)))
            (D * bfsPhaseLen (4 * κ)) := by
        funext u
        dsimp only [randomizedBFSProtocol, T]
        rw [KT1Protocol.seq_run, hstage1_run]
      refine ⟨hrun_eq ▸ hbfs.1, ?_⟩
      have hmsg_split : (randomizedBFSProtocol κ).totalMessages G id inp T =
          (coverConstructionProtocol κ 2).totalMessages G id (fun v i ↦ coins i v)
            (coverConstructionRounds κ 2) +
          (bfsOnCoverProtocol (4 * κ)).totalMessages G id (fun v ↦ (covOut v, decide (v = root)))
            (D * bfsPhaseLen (4 * κ)) := by
        dsimp only [randomizedBFSProtocol, T]
        rw [KT1Protocol.seq_totalMessages, KT1Protocol.carry_totalMessages, hstage1_run]
      rw [hmsg_split]
      have hcov_msg_nat :
          (coverConstructionProtocol κ 2).totalMessages G id (fun v i ↦ coins i v)
            (coverConstructionRounds κ 2) ≤
            12 * κ * ∑ v : V, coverVertexDegree G id κ 2 coins v := by
        refine hspec_cov.2.trans ?_
        rw [← sum_coverClusterTree_card_eq_sum_vertexDegree G id κ 2 coins, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hr : coverRadius κ 2 i.val ≤ 4 * κ := by
          have := coverRadius_le κ 2 i.val; omega
        have h2r : 2 * (coverRadius κ 2 i.val + 1) ≤ 12 * κ := by omega
        have : 2 * (coverClusterTree G id κ 2 coins i s).verts.card *
            (coverRadius κ 2 i.val + 1) =
            2 * (coverRadius κ 2 i.val + 1) *
              (coverClusterTree G id κ 2 coins i s).verts.card := by
          ring
        rw [this]
        exact Nat.mul_le_mul_right _ h2r
      have hcov_msg_real :
          ((coverConstructionProtocol κ 2).totalMessages G id (fun v i ↦ coins i v)
            (coverConstructionRounds κ 2) : ℝ) ≤
            96 * coverAlpha c * (n : ℝ) * (κ : ℝ) ^ 2 * Real.log n := by
        have h1 : ((coverConstructionProtocol κ 2).totalMessages G id (fun v i ↦ coins i v)
            (coverConstructionRounds κ 2) : ℝ) ≤
            12 * (κ : ℝ) * ∑ v : V, (coverVertexDegree G id κ 2 coins v : ℝ) := by
          exact_mod_cast hcov_msg_nat
        have hsum : (∑ v : V, (coverVertexDegree G id κ 2 coins v : ℝ)) ≤
            (n : ℝ) * (8 * coverAlpha c * (κ : ℝ) * Real.log n) := by
          calc
            ∑ v : V, (coverVertexDegree G id κ 2 coins v : ℝ)
                ≤ ∑ _v : V, (8 * coverAlpha c * (κ : ℝ) * Real.log n) :=
                  Finset.sum_le_sum fun v _ ↦ hdeg_le v
            _ = (n : ℝ) * (8 * coverAlpha c * (κ : ℝ) * Real.log n) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc
          ((coverConstructionProtocol κ 2).totalMessages G id (fun v i ↦ coins i v)
              (coverConstructionRounds κ 2) : ℝ)
              ≤ 12 * (κ : ℝ) * ((n : ℝ) * (8 * coverAlpha c * (κ : ℝ) * Real.log n)) :=
                h1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
          _ = 96 * coverAlpha c * (n : ℝ) * (κ : ℝ) ^ 2 * Real.log n := by ring
      have hbfs_msg_real :
          ((bfsOnCoverProtocol (4 * κ)).totalMessages G id (fun v ↦ (covOut v, decide (v = root)))
            (D * bfsPhaseLen (4 * κ)) : ℝ) ≤
            (n : ℝ) + 4 * (2 * (4 * (κ : ℝ)) + 1) * (n : ℝ) *
              (8 * coverAlpha c * (κ : ℝ) * Real.log n) := by
        have h1 : ((bfsOnCoverProtocol (4 * κ)).totalMessages G id
            (fun v ↦ (covOut v, decide (v = root))) (D * bfsPhaseLen (4 * κ)) : ℝ) ≤
            (n : ℝ) + 4 * (2 * (4 * (κ : ℝ)) + 1) * (n : ℝ) * (overlapNat : ℝ) := by
          exact_mod_cast hbfs.2.2
        have hov : (overlapNat : ℝ) ≤ 8 * coverAlpha c * (κ : ℝ) * Real.log n :=
          Nat.floor_le (by positivity)
        have hcoeff : 0 ≤ 4 * (2 * (4 * (κ : ℝ)) + 1) * (n : ℝ) := by positivity
        nlinarith
      have hκ2 : (κ : ℝ) ^ 2 ≤ 16 * (Real.log n) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hκ_log 2
        linarith [show (4 * Real.log n) ^ 2 = 16 * (Real.log n) ^ 2 by ring]
      have hca_ge1 : (1 : ℝ) ≤ coverAlpha c := by
        linarith [coverAlpha_ge_twelve c]
      have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1_le_log3 : (1 : ℝ) ≤ 8 * (Real.log n) ^ 3 := by
        have : (1 / 2 : ℝ) ^ 3 ≤ (Real.log n) ^ 3 := pow_le_pow_left₀ (by norm_num) hlog_ge 3
        linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
      have hterm_bfs :
          4 * (2 * (4 * (κ : ℝ)) + 1) * (n : ℝ) * (8 * coverAlpha c * (κ : ℝ) * Real.log n) ≤
            288 * coverAlpha c * (n : ℝ) * (κ : ℝ) ^ 2 * Real.log n := by
        have h9 : 2 * (4 * (κ : ℝ)) + 1 ≤ 9 * (κ : ℝ) := by linarith
        have hpos_rhs : 0 ≤ (n : ℝ) * (8 * coverAlpha c * (κ : ℝ) * Real.log n) := by positivity
        calc
          4 * (2 * (4 * (κ : ℝ)) + 1) * (n : ℝ) * (8 * coverAlpha c * (κ : ℝ) * Real.log n)
              = 4 * (2 * (4 * (κ : ℝ)) + 1) *
                  ((n : ℝ) * (8 * coverAlpha c * (κ : ℝ) * Real.log n)) := by ring
          _ ≤ 4 * (9 * (κ : ℝ)) * ((n : ℝ) * (8 * coverAlpha c * (κ : ℝ) * Real.log n)) :=
                mul_le_mul_of_nonneg_right (by linarith) hpos_rhs
          _ = 288 * coverAlpha c * (n : ℝ) * (κ : ℝ) ^ 2 * Real.log n := by ring
      have hcomb :
          96 * coverAlpha c * (n : ℝ) * (κ : ℝ) ^ 2 * Real.log n +
          288 * coverAlpha c * (n : ℝ) * (κ : ℝ) ^ 2 * Real.log n ≤
            6144 * coverAlpha c * (n : ℝ) * (Real.log n) ^ 3 := by
        have hpos : 0 ≤ 384 * coverAlpha c * (n : ℝ) * Real.log n := by positivity
        have hmul := mul_le_mul_of_nonneg_left hκ2 hpos
        linarith
      push_cast
      have hfinal_n : (n : ℝ) ≤ 8 * coverAlpha c * (n : ℝ) * (Real.log n) ^ 3 := by
        have h1 : (n : ℝ) * 1 ≤ (n : ℝ) * (8 * (Real.log n) ^ 3) :=
          mul_le_mul_of_nonneg_left h1_le_log3 hn_pos
        have h2 : 8 * (n : ℝ) * (Real.log n) ^ 3 * 1 ≤
            8 * (n : ℝ) * (Real.log n) ^ 3 * coverAlpha c :=
          mul_le_mul_of_nonneg_left hca_ge1 (by positivity)
        linarith
      linarith
    have hfail : ((coverCoinsPMF V κ c).toOuterMeasure Eᶜ).toReal ≤ (n : ℝ) ^ (-(c : ℝ)) :=
      (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((coverCoinsPMF V κ c).toOuterMeasure.mono (Set.compl_subset_compl.mpr hsub))).trans
        (cover_whp_goodEvent G id hn hκ_le_n)
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (coverCoinsPMF V κ c) E
    linarith

end RandomizedBFSTheorem

end Papers.arxiv_2411_07011
