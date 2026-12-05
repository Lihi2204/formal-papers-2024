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

public import Papers.arxiv_2411_07011.BFSOnCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BFS-on-Cover Protocol Stages 2b, 2c, and 3 (`sec:singularlyOptimalBFS`)

This module proves the Stage 2b (convergecast of cluster `(id, inBFS, nbrIds)` tables), Stage 2c
(downward broadcast of aggregated cluster tables), and Stage 3 (lexicographically-first minimal
outgoing edge selection and phase transition) invariants of `bfsOnCoverProtocol d`.

## Main results

- `Papers.arxiv_2411_07011.bfsOnCover_stage2b`
- `Papers.arxiv_2411_07011.bfsOnCover_stage2c`
- `Papers.arxiv_2411_07011.bfsOnCover_stage3`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

section BFSOnCoverLateStages

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma bfsOnCover_state_succ (d : ℕ) (id : V → ℕ) (inp : V → CoverOutput × Bool)
    (r : ℕ) (v : V) :
    (bfsOnCoverProtocol d).state G id inp (r + 1) v =
      (bfsOnCoverProtocol d).recv r ((bfsOnCoverProtocol d).state G id inp r v)
        ((bfsOnCoverProtocol d).inbox G id r ((bfsOnCoverProtocol d).state G id inp r) v) :=
  KT1Protocol.state_succ _ G id inp r v

/-- Stage 2b (`2 * d ≤ s ≤ 3 * d`): monotonicity of `convAcc`/`convHeard`/`convSent`, exact
convergecast table at every pinged cluster root at round `base + 3 * d`, emptiness of Stage 2c
fields at `base + 3 * d`, and constancy of `convAcc` during Stage 2c. -/
theorem bfsOnCover_stage2b {κ d overlapBound : ℕ}
    (cov : SparseNeighborhoodCover G κ 2 d overlapBound)
    (tagOf : Fin cov.numClusters → ℕ) (htagInj : Function.Injective tagOf)
    (covOut : V → CoverOutput) {id : V → ℕ}
    (hcov1 : ∀ u : V,
      (covOut u).1 = (Finset.univ.filter fun j ↦ u ∈ (cov.cluster j).verts).image tagOf)
    (hcov2 : ∀ (u : V) (j : Fin cov.numClusters),
      (covOut u).2 (tagOf j) = (cov.cluster j).localView id u)
    (hid : Function.Injective id) (root : V) (p : ℕ)
    (hstart : PhaseStartInv cov covOut id root p
      ((bfsOnCoverProtocol d).state G id (fun v ↦ (covOut v, decide (v = root)))
        (p * bfsPhaseLen d))) :
    let inp : V → CoverOutput × Bool := fun v ↦ (covOut v, decide (v = root))
    let st := (bfsOnCoverProtocol d).state G id inp
    let base := p * bfsPhaseLen d
    (∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ d → ∀ u t,
      (st (base + (2 * d + k₁)) u).convAcc t ⊆ (st (base + (2 * d + k₂)) u).convAcc t ∧
      (st (base + (2 * d + k₁)) u).convHeard t ⊆ (st (base + (2 * d + k₂)) u).convHeard t ∧
      (st (base + (2 * d + k₁)) u).convSent ⊆ (st (base + (2 * d + k₂)) u).convSent) ∧
    (∀ j ∈ pingedClusters cov root p,
      (st (base + 3 * d) (cov.cluster j).root).currentAcc (tagOf j) =
        (cov.cluster j).verts.image (bfsNodeEntry G id root p)) ∧
    (∀ u, (st (base + 3 * d) u).bcastTable = (fun _ ↦ none) ∧
      (st (base + 3 * d) u).bcastSent = ∅) ∧
    (∀ k ≤ d, ∀ u, (st (base + (3 * d + k)) u).convAcc = (st (base + 3 * d) u).convAcc) := by
  dsimp only
  have hmod_all : ∀ s < bfsPhaseLen d, (p * bfsPhaseLen d + s) % bfsPhaseLen d = s :=
    bfsPhase_mod d p
  have himmut := bfsOnCover_immut cov covOut id root p hstart
  rcases bfsOnCover_stage2a cov tagOf htagInj covOut hcov1 hcov2 hid root p hstart with
    ⟨_, hawake_const_ge_2d, hawake_at_2d, hstage2a_empty_rest⟩
  dsimp only at *
  set st := (bfsOnCoverProtocol d).state G id (fun v ↦ (covOut v, decide (v = root)))
  set base := p * bfsPhaseLen d
  have hst_succ : ∀ r v, st (r + 1) v =
      (bfsOnCoverProtocol d).recv r (st r v) ((bfsOnCoverProtocol d).inbox G id r (st r) v) :=
    bfsOnCover_state_succ (G := G) d id _
  have hmem_clusters_iff := mem_coverOut_clusters_iff hcov1
  have hown_eq : ∀ s ≤ 4 * d, ∀ v,
      (st (base + s) v).ownEntry = bfsNodeEntry G id root p v := fun s hs v ↦ by
    have him := himmut s hs v
    simp [BFSOnCoverState.ownEntry_eq, bfsNodeEntry_eq, him.1, him.2.1, him.2.2.2.2.1]
  have hconv_mono : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ d → ∀ u t,
      (st (base + (2 * d + k₁)) u).convAcc t ⊆ (st (base + (2 * d + k₂)) u).convAcc t ∧
      (st (base + (2 * d + k₁)) u).convHeard t ⊆ (st (base + (2 * d + k₂)) u).convHeard t ∧
      (st (base + (2 * d + k₁)) u).convSent ⊆ (st (base + (2 * d + k₂)) u).convSent := by
    intro k₁ k₂ hle hk₂ u t
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction m with
    | zero => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _⟩
    | succ m ihm =>
      have prev := ihm (by omega)
      have hltL : 2 * d + (k₁ + m) < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
      have hmod := hmod_all (2 * d + (k₁ + m)) hltL
      rw [show base + (2 * d + (k₁ + (m + 1))) = base + (2 * d + (k₁ + m)) + 1 by omega,
        hst_succ, bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)]
      exact ⟨prev.1.trans Finset.subset_union_left, prev.2.1.trans Finset.subset_union_left,
        prev.2.2.trans Finset.subset_union_left⟩
  have hconv_spec : ∀ j ∈ pingedClusters cov root p,
      let τ := cov.cluster j
      (st (base + 3 * d) τ.root).currentAcc (tagOf j) =
        τ.verts.image (bfsNodeEntry G id root p) := by
    intro j hj τ
    have hsend_implies_heard : ∀ k ≤ d, ∀ u c, c ∈ τ.children u →
        tagOf j ∈ (st (base + (2 * d + k)) c).convSent →
        id c ∈ (st (base + (2 * d + k)) u).convHeard (tagOf j) := by
      intro k
      induction k with
      | zero => intro _ u c _ h; simp [(hstage2a_empty_rest c).2.2.1] at h
      | succ k ihk =>
        intro hk u c hc hmem
        have hltL : 2 * d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
        have hmod := hmod_all (2 * d + k) hltL
        rw [show base + (2 * d + (k + 1)) = base + (2 * d + k) + 1 by omega,
          hst_succ, bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)] at hmem
        simp only [Finset.mem_union, Finset.mem_filter] at hmem
        rcases hmem with hold | ⟨hmyc, haw, hsub⟩
        · exact (hconv_mono k (k + 1) (Nat.le_succ k) hk u (tagOf j)).2.1
            (ihk (by omega) u c hc hold)
        · by_cases halready : tagOf j ∈ (st (base + (2 * d + k)) c).convSent
          · exact (hconv_mono k (k + 1) (Nat.le_succ k) hk u (tagOf j)).2.1
              (ihk (by omega) u c hc halready)
          · have ⟨hc_mem, hc_par⟩ := (τ.mem_children_iff u c).mp hc
            have hadj := (τ.child_adj_and_level hc).1
            have hc_ne : c ≠ τ.root := by rintro rfl; rw [τ.parent_root] at hc_par; cases hc_par
            obtain ⟨u', hu'_mem, hu'_eq, _, _⟩ := τ.parent_spec c hc_mem hc_ne
            rw [hc_par] at hu'_eq
            cases Option.some.inj hu'_eq
            have him_c := himmut (2 * d + k) (by omega) c
            have him_u := himmut (2 * d + k) (by omega) u
            have hsend : BFSOnCoverMsg.conv (tagOf j)
                ((st (base + (2 * d + k)) c).currentAcc (tagOf j)) ∈
                bfsOnCoverSendMsgs d (base + (2 * d + k)) (st (base + (2 * d + k)) c) (id u) := by
              rw [bfsOnCoverSendMsgs_stage2b (by omega) (by omega), Multiset.mem_filterMap]
              refine ⟨tagOf j, Finset.mem_val.mpr hmyc, ?_⟩
              have hpid : ((st (base + (2 * d + k)) c).treeView (tagOf j)).parentId =
                  some (id u) := by
                rw [him_c.2.2.2.1, hcov2 c j, ClusterTree.localView_parentId, hc_par]; rfl
              simp [haw, halready, hsub, hpid]
            have hflat := (mem_flattenBFSMsgs_inbox_iff hid d (base + (2 * d + k))
              (st (base + (2 * d + k))) u (id c) _).mpr ⟨c, hadj, rfl, hsend⟩
            rw [show base + (2 * d + (k + 1)) = base + (2 * d + k) + 1 by omega,
              hst_succ, bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)]
            simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_filterMap]
            refine Or.inr ⟨(id c, _), hflat, ?_⟩
            have hu_my : tagOf j ∈ (st (base + (2 * d + k)) u).myClusters := by
              rw [him_u.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, hu'_mem⟩
            have hc_kid : id c ∈ ((st (base + (2 * d + k)) u).treeView (tagOf j)).childIds := by
              rw [him_u.2.2.2.1, hcov2 u j, ClusterTree.localView_childIds]
              exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
            simp [hu_my, hc_kid]
    have hind_h : ∀ h : ℕ, ∀ u ∈ τ.verts, d - τ.level u ≤ h →
        (∀ k ≤ d,
          (st (base + (2 * d + k)) u).currentAcc (tagOf j) ⊆
            (bfsSubtree τ (d - τ.level u) u).image (bfsNodeEntry G id root p) ∧
          (st (base + (2 * d + k)) u).convHeard (tagOf j) ⊆ (τ.children u).image id ∧
          ((τ.children u).image id ⊆ (st (base + (2 * d + k)) u).convHeard (tagOf j) →
            (st (base + (2 * d + k)) u).currentAcc (tagOf j) =
              (bfsSubtree τ (d - τ.level u) u).image (bfsNodeEntry G id root p))) ∧
        (∀ k ≤ d, h ≤ k →
          (τ.children u).image id ⊆ (st (base + (2 * d + k)) u).convHeard (tagOf j) ∧
          (st (base + (2 * d + k)) u).currentAcc (tagOf j) =
            (bfsSubtree τ (d - τ.level u) u).image (bfsNodeEntry G id root p) ∧
          (k < d → tagOf j ∈ (st (base + (2 * d + (k + 1))) u).convSent)) := by
      intro h
      induction h with
      | zero =>
        intro u hu hle
        have hno_kid : τ.children u = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          have hcl := (τ.child_adj_and_level hc).2
          have hc_le :=
            (τ.level_le_depth c ((τ.mem_children_iff u c).mp hc).1).trans (cov.depth_le j)
          omega
        have hsub0 : bfsSubtree τ (d - τ.level u) u = {u} := by
          have : d - τ.level u = 0 := by omega
          simp [this, bfsSubtree_zero, hu]
        have hacc0 : ∀ k ≤ d,
            (st (base + (2 * d + k)) u).convAcc (tagOf j) = ∅ ∧
            (st (base + (2 * d + k)) u).convHeard (tagOf j) = ∅ := by
          intro k
          induction k with
          | zero => intro _; simp [(hstage2a_empty_rest u).1, (hstage2a_empty_rest u).2.1]
          | succ k ihk =>
            intro hk
            have hltL : 2 * d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
            have hmod := hmod_all (2 * d + k) hltL
            have him := himmut (2 * d + k) (by omega) u
            have hkids0 : ((st (base + (2 * d + k)) u).treeView (tagOf j)).childIds = ∅ := by
              rw [him.2.2.2.1, hcov2 u j, ClusterTree.localView_childIds, hno_kid,
                Finset.image_empty]
            rw [show base + (2 * d + (k + 1)) = base + (2 * d + k) + 1 by omega,
              hst_succ, bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)]
            simp only [(ihk (by omega)).1, (ihk (by omega)).2, Finset.empty_union]
            constructor
            · rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              rcases Finset.mem_biUnion.mp hx with ⟨tbl, htbl, _⟩
              rw [Multiset.mem_toFinset, Multiset.mem_filterMap] at htbl
              rcases htbl with ⟨⟨sid, msg⟩, _, hopt⟩
              cases msg <;> simp [hkids0] at hopt
            · rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              rw [Multiset.mem_toFinset, Multiset.mem_filterMap] at hx
              rcases hx with ⟨⟨sid, msg⟩, _, hopt⟩
              cases msg <;> simp [hkids0] at hopt
        refine ⟨fun k hk ↦ ?_, fun k hk _ ↦ ?_⟩
        · simp [BFSOnCoverState.currentAcc_eq, hown_eq (2 * d + k) (by omega) u,
            (hacc0 k hk).1, (hacc0 k hk).2, hsub0, hno_kid]
        · refine ⟨by simp [hno_kid], by simp [BFSOnCoverState.currentAcc_eq,
            hown_eq (2 * d + k) (by omega) u, (hacc0 k hk).1, hsub0], fun hklt ↦ ?_⟩
          have hltL : 2 * d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
          have hmod := hmod_all (2 * d + k) hltL
          have him := himmut (2 * d + k) (by omega) u
          rw [show base + (2 * d + (k + 1)) = base + (2 * d + k) + 1 by omega,
            hst_succ, bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)]
          simp only [Finset.mem_union, Finset.mem_filter]
          refine Or.inr ⟨by rw [him.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, hu⟩,
            by rw [(hawake_const_ge_2d (2 * d + k) (by omega) (by omega) u).2, hawake_at_2d]
               exact ⟨hu, hj⟩,
            by rw [him.2.2.2.1, hcov2 u j, ClusterTree.localView_childIds, hno_kid,
                 Finset.image_empty]
               exact Finset.empty_subset _⟩
      | succ h ih =>
        intro u hu hle
        have hchild_ih : ∀ c ∈ τ.children u,
            (∀ k ≤ d,
              (st (base + (2 * d + k)) c).currentAcc (tagOf j) ⊆
                (bfsSubtree τ (d - τ.level c) c).image (bfsNodeEntry G id root p) ∧
              (st (base + (2 * d + k)) c).convHeard (tagOf j) ⊆ (τ.children c).image id ∧
              ((τ.children c).image id ⊆ (st (base + (2 * d + k)) c).convHeard (tagOf j) →
                (st (base + (2 * d + k)) c).currentAcc (tagOf j) =
                  (bfsSubtree τ (d - τ.level c) c).image (bfsNodeEntry G id root p))) ∧
            (∀ k ≤ d, h ≤ k →
              (τ.children c).image id ⊆ (st (base + (2 * d + k)) c).convHeard (tagOf j) ∧
              (st (base + (2 * d + k)) c).currentAcc (tagOf j) =
                (bfsSubtree τ (d - τ.level c) c).image (bfsNodeEntry G id root p) ∧
              (k < d → tagOf j ∈ (st (base + (2 * d + (k + 1))) c).convSent)) := by
          intro c hc
          exact ih c ((τ.mem_children_iff u c).mp hc).1 (by
            have := (τ.child_adj_and_level hc).2; omega)
        have hsub_exp : bfsSubtree τ (d - τ.level u) u =
            insert u ((τ.children u).biUnion fun c ↦ bfsSubtree τ (d - τ.level c) c) := by
          by_cases h0 : d - τ.level u = 0
          · have hno_kid : τ.children u = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro c hc
              have := (τ.child_adj_and_level hc).2
              have :=
                (τ.level_le_depth c ((τ.mem_children_iff u c).mp hc).1).trans (cov.depth_le j)
              omega
            simp [h0, bfsSubtree_zero, hu, hno_kid]
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
            rw [hm]
            simp only [bfsSubtree_succ, hu, ↓reduceIte]
            congr 1
            refine Finset.biUnion_congr rfl fun c hc ↦ ?_
            have := (τ.child_adj_and_level hc).2
            have :=
              (τ.level_le_depth c ((τ.mem_children_iff u c).mp hc).1).trans (cov.depth_le j)
            rw [show d - τ.level c = m by omega]
        have hpart1 : ∀ k ≤ d,
            (st (base + (2 * d + k)) u).currentAcc (tagOf j) ⊆
              (bfsSubtree τ (d - τ.level u) u).image (bfsNodeEntry G id root p) ∧
            (st (base + (2 * d + k)) u).convHeard (tagOf j) ⊆ (τ.children u).image id ∧
            (∀ c ∈ τ.children u, id c ∈ (st (base + (2 * d + k)) u).convHeard (tagOf j) →
              (bfsSubtree τ (d - τ.level c) c).image (bfsNodeEntry G id root p) ⊆
                (st (base + (2 * d + k)) u).currentAcc (tagOf j)) := by
          intro k
          induction k with
          | zero =>
            intro _
            have hrest := hstage2a_empty_rest u
            refine ⟨?_, by simp [hrest.2.1], fun c _ hm ↦ by simp [hrest.2.1] at hm⟩
            intro x hx
            simp only [Nat.add_zero, BFSOnCoverState.currentAcc_eq,
              hown_eq (2 * d) (by omega) u, hrest.1, Finset.mem_insert,
              Finset.notMem_empty, or_false] at hx
            subst hx
            rw [hsub_exp]
            exact Finset.mem_image.mpr ⟨u, Finset.mem_insert_self _ _, rfl⟩
          | succ k ihk =>
            intro hk
            have ihk' := ihk (by omega)
            have hltL : 2 * d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
            have hmod := hmod_all (2 * d + k) hltL
            have him_u := himmut (2 * d + k) (by omega) u
            have hmsg_eq : ∀ sid tbl,
                (sid, BFSOnCoverMsg.conv (tagOf j) tbl) ∈
                  flattenBFSMsgs ((bfsOnCoverProtocol d).inbox G id (base + (2 * d + k))
                    (st (base + (2 * d + k))) u) →
                sid ∈ ((st (base + (2 * d + k)) u).treeView (tagOf j)).childIds →
                ∃ c ∈ τ.children u, id c = sid ∧
                  tbl = (bfsSubtree τ (d - τ.level c) c).image (bfsNodeEntry G id root p) := by
              intro sid tbl hflat hkid
              rw [him_u.2.2.2.1, hcov2 u j, ClusterTree.localView_childIds] at hkid
              rcases Finset.mem_image.mp hkid with ⟨c, hc, rfl⟩
              rw [mem_flattenBFSMsgs_inbox_iff hid] at hflat
              rcases hflat with ⟨w, _, hwid, hmsg⟩
              cases hid hwid
              rw [bfsOnCoverSendMsgs_stage2b (by omega) (by omega), Multiset.mem_filterMap] at hmsg
              rcases hmsg with ⟨t', _, hopt'⟩
              split_ifs at hopt' with hcond'
              rcases BFSOnCoverMsg.conv.inj (Option.some.inj hopt') with ⟨rfl, rfl⟩
              have him_c := himmut (2 * d + k) (by omega) c
              have hsub_c : (τ.children c).image id ⊆
                  (st (base + (2 * d + k)) c).convHeard (tagOf j) := by
                have := hcond'.2.2.1
                rwa [him_c.2.2.2.1, hcov2 c j, ClusterTree.localView_childIds] at this
              exact ⟨c, hc, rfl, ((hchild_ih c hc).1 k (by omega)).2.2 hsub_c⟩
            refine ⟨?_, ?_, ?_⟩
            · intro x hx
              simp only [BFSOnCoverState.currentAcc_eq, hown_eq (2 * d + (k + 1)) (by omega) u,
                Finset.mem_insert] at hx
              rcases hx with rfl | hx_acc
              · rw [hsub_exp]; exact Finset.mem_image.mpr ⟨u, Finset.mem_insert_self _ _, rfl⟩
              · rw [show base + (2 * d + (k + 1)) = base + (2 * d + k) + 1 by omega,
                  hst_succ, bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)]
                  at hx_acc
                simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset,
                  Multiset.mem_filterMap, id_eq] at hx_acc
                rcases hx_acc with hold | ⟨tbl, ⟨⟨sid, msg⟩, hflat, hopt⟩, hxt⟩
                · exact ihk'.1
                    (by rw [BFSOnCoverState.currentAcc_eq]; exact Finset.mem_insert_of_mem hold)
                · cases msg with
                  | conv t' tbl' =>
                    dsimp only at hopt
                    split_ifs at hopt with hcond
                    cases Option.some.inj hopt
                    rcases hcond with ⟨rfl, _, hkid⟩
                    obtain ⟨c, hc, _, rfl⟩ := hmsg_eq sid tbl hflat hkid
                    rcases Finset.mem_image.mp hxt with ⟨v, hv, rfl⟩
                    rw [hsub_exp]
                    exact Finset.mem_image.mpr
                      ⟨v, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hv⟩), rfl⟩
                  | ping _ => cases hopt
                  | wake _ => cases hopt
                  | bcast _ _ => cases hopt
                  | join => cases hopt
            · intro sid hsid
              rw [show base + (2 * d + (k + 1)) = base + (2 * d + k) + 1 by omega,
                hst_succ, bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)]
                at hsid
              simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_filterMap] at hsid
              rcases hsid with hold | ⟨⟨sid', msg⟩, _, hopt⟩
              · exact ihk'.2.1 hold
              · cases msg with
                | conv t' _ =>
                  dsimp only at hopt
                  split_ifs at hopt with hcond
                  cases Option.some.inj hopt
                  have := hcond.2.2
                  rwa [him_u.2.2.2.1, hcov2 u j, ClusterTree.localView_childIds] at this
                | ping _ => cases hopt
                | wake _ => cases hopt
                | bcast _ _ => cases hopt
                | join => cases hopt
            · intro c hc hmem
              rw [show base + (2 * d + (k + 1)) = base + (2 * d + k) + 1 by omega,
                hst_succ, bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)]
                at hmem
              simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_filterMap] at hmem
              rcases hmem with hold | ⟨⟨sid, msg⟩, hflat, hopt⟩
              · intro x hx
                have hx0 := ihk'.2.2 c hc hold hx
                simp only [BFSOnCoverState.currentAcc_eq, hown_eq (2 * d + k) (by omega) u,
                  hown_eq (2 * d + (k + 1)) (by omega) u, Finset.mem_insert] at hx0 ⊢
                exact hx0.imp (fun h ↦ h) fun hacc ↦
                  (hconv_mono k (k + 1) (Nat.le_succ k) hk u (tagOf j)).1 hacc
              · cases msg with
                | conv t' tbl =>
                  dsimp only at hopt
                  split_ifs at hopt with hcond
                  cases Option.some.inj hopt
                  rcases hcond with ⟨rfl, hmyu, hkid⟩
                  obtain ⟨c', hc', heqc, htbl⟩ := hmsg_eq (id c) tbl hflat hkid
                  cases hid heqc
                  intro x hx
                  rw [BFSOnCoverState.currentAcc_eq]
                  apply Finset.mem_insert_of_mem
                  rw [show base + (2 * d + (k + 1)) = base + (2 * d + k) + 1 by omega,
                    hst_succ, bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)]
                  simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset,
                    Multiset.mem_filterMap, id_eq]
                  exact Or.inr ⟨tbl, ⟨(id c, BFSOnCoverMsg.conv (tagOf j) tbl), hflat,
                    by simp [hmyu, hkid]⟩, htbl ▸ hx⟩
                | ping _ => cases hopt
                | wake _ => cases hopt
                | bcast _ _ => cases hopt
                | join => cases hopt
        have hready_eq : ∀ k ≤ d,
            (τ.children u).image id ⊆ (st (base + (2 * d + k)) u).convHeard (tagOf j) →
            (st (base + (2 * d + k)) u).currentAcc (tagOf j) =
              (bfsSubtree τ (d - τ.level u) u).image (bfsNodeEntry G id root p) := by
          intro k hk hsub
          apply Finset.Subset.antisymm (hpart1 k hk).1
          intro x hx
          rw [hsub_exp] at hx
          rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
          rcases Finset.mem_insert.mp hv with rfl | hv_bi
          · rw [BFSOnCoverState.currentAcc_eq, hown_eq (2 * d + k) (by omega) v]
            exact Finset.mem_insert_self _ _
          · rcases Finset.mem_biUnion.mp hv_bi with ⟨c, hc, hvc⟩
            exact (hpart1 k hk).2.2 c hc (hsub (Finset.mem_image.mpr ⟨c, hc, rfl⟩))
              (Finset.mem_image.mpr ⟨v, hvc, rfl⟩)
        refine ⟨fun k hk ↦ ⟨(hpart1 k hk).1, (hpart1 k hk).2.1, hready_eq k hk⟩,
          fun k hk hhk ↦ ?_⟩
        have hheard_all : (τ.children u).image id ⊆
            (st (base + (2 * d + k)) u).convHeard (tagOf j) := by
          intro sid hsid
          rcases Finset.mem_image.mp hsid with ⟨c, hc, rfl⟩
          have hcsent : tagOf j ∈ (st (base + (2 * d + (h + 1))) c).convSent :=
            ((hchild_ih c hc).2 h (by omega) le_rfl).2.2 (by omega)
          have hcsent_k := (hconv_mono (h + 1) k hhk hk c (tagOf j)).2.2 hcsent
          exact hsend_implies_heard k hk u c hc hcsent_k
        refine ⟨hheard_all, hready_eq k hk hheard_all, fun hklt ↦ ?_⟩
        have hltL : 2 * d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
        have hmod := hmod_all (2 * d + k) hltL
        have him := himmut (2 * d + k) (by omega) u
        rw [show base + (2 * d + (k + 1)) = base + (2 * d + k) + 1 by omega,
          hst_succ, bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)]
        simp only [Finset.mem_union, Finset.mem_filter]
        refine Or.inr ⟨by rw [him.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, hu⟩,
          by rw [(hawake_const_ge_2d (2 * d + k) (by omega) (by omega) u).2, hawake_at_2d]
             exact ⟨hu, hj⟩,
          by rwa [him.2.2.2.1, hcov2 u j, ClusterTree.localView_childIds]⟩
    have hspec_root := (hind_h d τ.root τ.root_mem (by simp [τ.level_root])).2 d le_rfl le_rfl
    simpa [show 2 * d + d = 3 * d by ring, τ.level_root,
      bfsSubtree_root_eq_verts τ (cov.depth_le j)] using hspec_root.2.1
  have hstage2b_empty_bcast : ∀ u,
      (st (base + 3 * d) u).bcastTable = (fun _ ↦ none) ∧
      (st (base + 3 * d) u).bcastSent = ∅ := by
    suffices ∀ k ≤ d, ∀ u,
        (st (base + (2 * d + k)) u).bcastTable = (fun _ ↦ none) ∧
        (st (base + (2 * d + k)) u).bcastSent = ∅ by
      simpa [show 2 * d + d = 3 * d by ring] using this d le_rfl
    intro k
    induction k with
    | zero =>
      intro _ u; exact ⟨(hstage2a_empty_rest u).2.2.2.1, (hstage2a_empty_rest u).2.2.2.2⟩
    | succ k ihk =>
      intro hk u
      have hltL : 2 * d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
      have hmod := hmod_all (2 * d + k) hltL
      rw [show base + (2 * d + (k + 1)) = base + (2 * d + k) + 1 by omega,
        hst_succ, bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)]
      exact ihk (by omega) u
  have hconvAcc_const_2c : ∀ k ≤ d, ∀ u,
      (st (base + (3 * d + k)) u).convAcc = (st (base + 3 * d) u).convAcc := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ihk =>
      intro hk u
      have hltL : 3 * d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
      have hmod := hmod_all (3 * d + k) hltL
      rw [show base + (3 * d + (k + 1)) = base + (3 * d + k) + 1 by omega,
        hst_succ, bfsOnCoverProtocol_recv_stage2c (by omega) (by omega)]
      exact ihk (by omega) u
  exact ⟨hconv_mono, hconv_spec, hstage2b_empty_bcast, hconvAcc_const_2c⟩

/-- Stage 2c (`3 * d ≤ s ≤ 4 * d`): soundness and completeness of the broadcasted cluster tables
down every pinged cluster tree. -/
theorem bfsOnCover_stage2c {κ d overlapBound : ℕ}
    (cov : SparseNeighborhoodCover G κ 2 d overlapBound)
    (tagOf : Fin cov.numClusters → ℕ) (htagInj : Function.Injective tagOf)
    (covOut : V → CoverOutput) {id : V → ℕ}
    (hcov1 : ∀ u : V,
      (covOut u).1 = (Finset.univ.filter fun j ↦ u ∈ (cov.cluster j).verts).image tagOf)
    (hcov2 : ∀ (u : V) (j : Fin cov.numClusters),
      (covOut u).2 (tagOf j) = (cov.cluster j).localView id u)
    (hid : Function.Injective id) (root : V) (p : ℕ)
    (hstart : PhaseStartInv cov covOut id root p
      ((bfsOnCoverProtocol d).state G id (fun v ↦ (covOut v, decide (v = root)))
        (p * bfsPhaseLen d))) :
    let inp : V → CoverOutput × Bool := fun v ↦ (covOut v, decide (v = root))
    let st := (bfsOnCoverProtocol d).state G id inp
    let base := p * bfsPhaseLen d
    ∀ k ≤ d, ∀ u j,
      (tagOf j ∈ (st (base + (3 * d + k)) u).bcastSent →
        u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p) ∧
      (∀ tbl, (st (base + (3 * d + k)) u).knownTable (tagOf j) = some tbl →
        u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p ∧
        tbl = (cov.cluster j).verts.image (bfsNodeEntry G id root p)) ∧
      (j ∈ pingedClusters cov root p → u ∈ (cov.cluster j).verts →
        (cov.cluster j).level u ≤ k →
        (st (base + (3 * d + k)) u).knownTable (tagOf j) =
          some ((cov.cluster j).verts.image (bfsNodeEntry G id root p))) := by
  dsimp only
  have hmod_all : ∀ s < bfsPhaseLen d, (p * bfsPhaseLen d + s) % bfsPhaseLen d = s :=
    bfsPhase_mod d p
  have himmut := bfsOnCover_immut cov covOut id root p hstart
  rcases bfsOnCover_stage2a cov tagOf htagInj covOut hcov1 hcov2 hid root p hstart with
    ⟨_, hawake_const_ge_2d, hawake_at_2d, _⟩
  rcases bfsOnCover_stage2b cov tagOf htagInj covOut hcov1 hcov2 hid root p hstart with
    ⟨_, hconv_spec, hstage2b_empty_bcast, hconvAcc_const_2c⟩
  dsimp only at *
  set st := (bfsOnCoverProtocol d).state G id (fun v ↦ (covOut v, decide (v = root)))
  set base := p * bfsPhaseLen d
  have hst_succ : ∀ r v, st (r + 1) v =
      (bfsOnCoverProtocol d).recv r (st r v) ((bfsOnCoverProtocol d).inbox G id r (st r) v) :=
    bfsOnCover_state_succ (G := G) d id _
  have hmem_clusters_iff := mem_coverOut_clusters_iff hcov1
  have hown_eq : ∀ s ≤ 4 * d, ∀ v,
      (st (base + s) v).ownEntry = bfsNodeEntry G id root p v := fun s hs v ↦ by
    have him := himmut s hs v
    simp [BFSOnCoverState.ownEntry_eq, bfsNodeEntry_eq, him.1, him.2.1, him.2.2.2.2.1]
  have hbt_mono : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ d → ∀ u t tbl,
      (st (base + (3 * d + k₁)) u).bcastTable t = some tbl →
      (st (base + (3 * d + k₂)) u).bcastTable t = some tbl := by
    intro k₁ k₂ hle hk₂ u t tbl htbl
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction m with
    | zero => exact htbl
    | succ m ihm =>
      have hprev := ihm (by omega)
      have hltL : 3 * d + (k₁ + m) < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
      have hmod := hmod_all (3 * d + (k₁ + m)) hltL
      rw [show base + (3 * d + (k₁ + (m + 1))) = base + (3 * d + (k₁ + m)) + 1 by omega,
        hst_succ, bfsOnCoverProtocol_recv_stage2c (by omega) (by omega)]
      simp only [hprev]
  have hkt_root : ∀ k ≤ d, ∀ j, j ∈ pingedClusters cov root p →
      (st (base + (3 * d + k)) (cov.cluster j).root).knownTable (tagOf j) =
        some ((cov.cluster j).verts.image (bfsNodeEntry G id root p)) := by
    intro k hk j hj
    have him := himmut (3 * d + k) (by omega) (cov.cluster j).root
    have haw : (st (base + (3 * d + k)) (cov.cluster j).root).isAwake (tagOf j) = true := by
      rw [(hawake_const_ge_2d (3 * d + k) (by omega) (by omega) _).2, hawake_at_2d]
      exact ⟨(cov.cluster j).root_mem, hj⟩
    have hmy : tagOf j ∈ (st (base + (3 * d + k)) (cov.cluster j).root).myClusters := by
      rw [him.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, (cov.cluster j).root_mem⟩
    have hrt :
        ((st (base + (3 * d + k)) (cov.cluster j).root).treeView (tagOf j)).isRoot = true := by
      rw [him.2.2.2.1, hcov2 _ j, ClusterTree.localView_isRoot]; simp
    have hca : (st (base + (3 * d + k)) (cov.cluster j).root).currentAcc (tagOf j) =
        (cov.cluster j).verts.image (bfsNodeEntry G id root p) := by
      rw [BFSOnCoverState.currentAcc_eq, hown_eq (3 * d + k) (by omega), hconvAcc_const_2c k hk]
      have := hconv_spec j hj
      rwa [BFSOnCoverState.currentAcc_eq, hown_eq (3 * d) (by omega)] at this
    simp [BFSOnCoverState.knownTable_eq, hmy, hrt, haw, hca]
  intro k
  induction k with
  | zero =>
    intro _ u j
    have hrest := hstage2b_empty_bcast u
    have him := himmut (3 * d) (by omega) u
    refine ⟨fun h ↦ by simp [hrest.2] at h, fun tbl hkt ↦ ?_, fun hj hu hlev ↦ ?_⟩
    · rw [BFSOnCoverState.knownTable_eq] at hkt
      split_ifs at hkt with hcond
      · have haw := hcond.2.2
        rw [Nat.add_zero] at haw
        rw [(hawake_const_ge_2d (3 * d) (by omega) (by omega) u).2, hawake_at_2d] at haw
        have hur : u = (cov.cluster j).root := by
          have hrt := hcond.2.1
          rw [Nat.add_zero, him.2.2.2.1, hcov2 u j, ClusterTree.localView_isRoot,
            decide_eq_true_eq] at hrt
          exact hrt
        subst hur
        have h1 := hkt_root 0 (Nat.zero_le d) j haw.2
        have h2 :
            (st (base + (3 * d + 0)) (cov.cluster j).root).knownTable (tagOf j) = some tbl := by
          rw [BFSOnCoverState.knownTable_eq]
          simp only [hcond, and_self, ↓reduceIte]
          exact hkt
        rw [h1] at h2
        exact ⟨haw.1, haw.2, (Option.some.inj h2).symm⟩
      · simp [hrest.1] at hkt
    · have hur : u = (cov.cluster j).root := by
        by_contra hne
        obtain ⟨_, _, _, _, h⟩ := (cov.cluster j).parent_spec u hu hne; omega
      subst hur
      exact hkt_root 0 (Nat.zero_le d) j hj
  | succ k ih =>
    intro hk u j
    have ih' := ih (by omega)
    have hltL : 3 * d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
    have hmod := hmod_all (3 * d + k) hltL
    have him := himmut (3 * d + k) (by omega) u
    have him1 := himmut (3 * d + (k + 1)) (by omega) u
    have hbs : tagOf j ∈ (st (base + (3 * d + (k + 1))) u).bcastSent →
        u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p := by
      rw [show base + (3 * d + (k + 1)) = base + (3 * d + k) + 1 by omega,
        hst_succ, bfsOnCoverProtocol_recv_stage2c (by omega) (by omega)]
      simp only [Finset.mem_union, Finset.mem_filter]
      rintro (hold | ⟨_, hsome⟩)
      · exact (ih' u j).1 hold
      · obtain ⟨tbl, htbl⟩ := Option.isSome_iff_exists.mp hsome
        have h := (ih' u j).2.1 tbl htbl
        exact ⟨h.1, h.2.1⟩
    have hkt_sound : ∀ tbl, (st (base + (3 * d + (k + 1))) u).knownTable (tagOf j) = some tbl →
        u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p ∧
        tbl = (cov.cluster j).verts.image (bfsNodeEntry G id root p) := by
      intro tbl hkt
      rw [BFSOnCoverState.knownTable_eq] at hkt
      split_ifs at hkt with hcond
      · have haw := hcond.2.2
        rw [(hawake_const_ge_2d (3 * d + (k + 1)) (by omega) (by omega) u).2, hawake_at_2d]
          at haw
        have hur : u = (cov.cluster j).root := by
          have hrt := hcond.2.1
          rw [him1.2.2.2.1, hcov2 u j, ClusterTree.localView_isRoot, decide_eq_true_eq] at hrt
          exact hrt
        subst hur
        have h1 := hkt_root (k + 1) hk j haw.2
        have h2 : (st (base + (3 * d + (k + 1))) (cov.cluster j).root).knownTable (tagOf j) =
            some tbl := by
          rw [BFSOnCoverState.knownTable_eq]
          simp only [hcond, and_self, ↓reduceIte]
          exact hkt
        rw [h1] at h2
        exact ⟨haw.1, haw.2, (Option.some.inj h2).symm⟩
      · rw [show base + (3 * d + (k + 1)) = base + (3 * d + k) + 1 by omega,
          hst_succ, bfsOnCoverProtocol_recv_stage2c (by omega) (by omega)] at hkt
        cases hprev : (st (base + (3 * d + k)) u).bcastTable (tagOf j) with
        | some tbl0 =>
          simp only [hprev, Option.some.injEq] at hkt
          subst hkt
          have hkt0 : (st (base + (3 * d + k)) u).knownTable (tagOf j) = some tbl0 := by
            rw [BFSOnCoverState.knownTable_eq]
            have hnotc : ¬ (tagOf j ∈ (st (base + (3 * d + k)) u).myClusters ∧
                ((st (base + (3 * d + k)) u).treeView (tagOf j)).isRoot = true ∧
                (st (base + (3 * d + k)) u).isAwake (tagOf j) = true) := by
              intro hc
              apply hcond
              refine ⟨by rw [him1.2.2.1, ← him.2.2.1]; exact hc.1,
                by rw [him1.2.2.2.1, ← him.2.2.2.1]; exact hc.2.1, ?_⟩
              rw [(hawake_const_ge_2d (3 * d + (k + 1)) (by omega) (by omega) u).2]
              rw [(hawake_const_ge_2d (3 * d + k) (by omega) (by omega) u).2] at hc
              exact hc.2.2
            simp [hnotc, hprev]
          exact (ih' u j).2.1 tbl0 hkt0
        | none =>
          simp only [hprev] at hkt
          have hmem_l : tbl ∈ ((flattenBFSMsgs ((bfsOnCoverProtocol d).inbox G id
              (base + (3 * d + k)) (st (base + (3 * d + k))) u)).filterMap fun pm ↦
                match pm.2 with
                | BFSOnCoverMsg.bcast t' tbl' =>
                  if t' = tagOf j ∧ tagOf j ∈ (st (base + (3 * d + k)) u).myClusters ∧
                      ((st (base + (3 * d + k)) u).treeView (tagOf j)).parentId = some pm.1 then
                    some tbl'
                  else none
                | _ => none).toList := List.mem_of_head? hkt
          rw [Multiset.mem_toList, Multiset.mem_filterMap] at hmem_l
          rcases hmem_l with ⟨⟨sid, msg⟩, hflat, hopt⟩
          cases msg with
          | bcast t' tbl' =>
            dsimp only at hopt
            split_ifs at hopt with hc
            cases Option.some.inj hopt
            rcases hc with ⟨rfl, hmyu, _⟩
            rw [mem_flattenBFSMsgs_inbox_iff hid] at hflat
            rcases hflat with ⟨w, _, rfl, hmsg⟩
            rw [bfsOnCoverSendMsgs_stage2c (by omega) (by omega), Multiset.mem_filterMap] at hmsg
            rcases hmsg with ⟨t'', _, hopt'⟩
            cases hktw : (st (base + (3 * d + k)) w).knownTable t'' with
            | none => simp [hktw] at hopt'
            | some tblw =>
              simp only [hktw] at hopt'
              split_ifs at hopt'
              rcases BFSOnCoverMsg.bcast.inj (Option.some.inj hopt') with ⟨rfl, rfl⟩
              have hw := (ih' w j).2.1 tblw hktw
              rw [him.2.2.1, hmem_clusters_iff] at hmyu
              rcases hmyu with ⟨j', hj', huj'⟩
              cases htagInj hj'
              exact ⟨huj', hw.2.1, hw.2.2⟩
          | ping _ => cases hopt
          | wake _ => cases hopt
          | conv _ _ => cases hopt
          | join => cases hopt
    refine ⟨hbs, hkt_sound, fun hj hu hlev ↦ ?_⟩
    by_cases hur : u = (cov.cluster j).root
    · subst hur; exact hkt_root (k + 1) hk j hj
    · obtain ⟨q, hq_mem, hq_eq, hadj, hq_lev⟩ := (cov.cluster j).parent_spec u hu hur
      have hq_kt : (st (base + (3 * d + k)) q).knownTable (tagOf j) =
          some ((cov.cluster j).verts.image (bfsNodeEntry G id root p)) :=
        (ih' q j).2.2 hj hq_mem (by omega)
      have hbt_of_sent : ∀ m ≤ k + 1, tagOf j ∈ (st (base + (3 * d + m)) q).bcastSent →
          ∃ tbl, (st (base + (3 * d + m)) u).bcastTable (tagOf j) = some tbl := by
        intro m
        induction m with
        | zero => intro _ h; simp [(hstage2b_empty_bcast q).2] at h
        | succ m ihm =>
          intro hm hmem
          have hlL : 3 * d + m < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
          have hmodm := hmod_all (3 * d + m) hlL
          rw [show base + (3 * d + (m + 1)) = base + (3 * d + m) + 1 by omega,
            hst_succ, bfsOnCoverProtocol_recv_stage2c (by omega) (by omega)] at hmem
          simp only [Finset.mem_union, Finset.mem_filter] at hmem
          rcases hmem with hold | ⟨hmyq, hsome⟩
          · obtain ⟨tbl, htbl⟩ := ihm (by omega) hold
            exact ⟨tbl, hbt_mono m (m + 1) (Nat.le_succ m) (by omega) u (tagOf j) tbl htbl⟩
          · by_cases halready : tagOf j ∈ (st (base + (3 * d + m)) q).bcastSent
            · obtain ⟨tbl, htbl⟩ := ihm (by omega) halready
              exact ⟨tbl, hbt_mono m (m + 1) (Nat.le_succ m) (by omega) u (tagOf j) tbl htbl⟩
            · obtain ⟨tbl, htbl⟩ := Option.isSome_iff_exists.mp hsome
              have him_qm := himmut (3 * d + m) (by omega) q
              have him_um := himmut (3 * d + m) (by omega) u
              have hsend : BFSOnCoverMsg.bcast (tagOf j) tbl ∈
                  bfsOnCoverSendMsgs d (base + (3 * d + m)) (st (base + (3 * d + m)) q) (id u) := by
                rw [bfsOnCoverSendMsgs_stage2c (by omega) (by omega), Multiset.mem_filterMap]
                refine ⟨tagOf j, Finset.mem_val.mpr hmyq, ?_⟩
                have huid : id u ∈ ((st (base + (3 * d + m)) q).treeView (tagOf j)).childIds := by
                  rw [him_qm.2.2.2.1, hcov2 q j, ClusterTree.localView_childIds]
                  exact Finset.mem_image.mpr
                    ⟨u, ((cov.cluster j).mem_children_iff q u).mpr ⟨hu, hq_eq⟩, rfl⟩
                simp [htbl, halready, huid]
              have hflat := (mem_flattenBFSMsgs_inbox_iff hid d (base + (3 * d + m))
                (st (base + (3 * d + m))) u (id q) _).mpr ⟨q, hadj.symm, rfl, hsend⟩
              rw [show base + (3 * d + (m + 1)) = base + (3 * d + m) + 1 by omega,
                hst_succ, bfsOnCoverProtocol_recv_stage2c (by omega) (by omega)]
              dsimp only
              cases hprev_u : (st (base + (3 * d + m)) u).bcastTable (tagOf j) with
              | some tbl0 => exact ⟨tbl0, rfl⟩
              | none =>
                dsimp only
                refine Option.ne_none_iff_exists'.mp ?_
                rw [ne_eq, List.head?_eq_none_iff]
                intro hemp
                have hmem_l : tbl ∈ ([] : List (Finset (ℕ × Bool × Finset ℕ))) := by
                  rw [← hemp, Multiset.mem_toList, Multiset.mem_filterMap]
                  refine ⟨(id q, BFSOnCoverMsg.bcast (tagOf j) tbl), hflat, ?_⟩
                  have humy : tagOf j ∈ (st (base + (3 * d + m)) u).myClusters := by
                    rw [him_um.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, hu⟩
                  have hupid : ((st (base + (3 * d + m)) u).treeView (tagOf j)).parentId =
                      some (id q) := by
                    rw [him_um.2.2.2.1, hcov2 u j, ClusterTree.localView_parentId, hq_eq]; rfl
                  simp [humy, hupid]
                cases hmem_l
      have hq_sent : tagOf j ∈ (st (base + (3 * d + (k + 1))) q).bcastSent := by
        have him_q := himmut (3 * d + k) (by omega) q
        rw [show base + (3 * d + (k + 1)) = base + (3 * d + k) + 1 by omega,
          hst_succ, bfsOnCoverProtocol_recv_stage2c (by omega) (by omega)]
        simp only [Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨by rw [him_q.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, hq_mem⟩,
          by simp [hq_kt]⟩
      obtain ⟨tbl, htbl⟩ := hbt_of_sent (k + 1) le_rfl hq_sent
      have hnot_rt : ((st (base + (3 * d + (k + 1))) u).treeView (tagOf j)).isRoot = false := by
        rw [him1.2.2.2.1, hcov2 u j, ClusterTree.localView_isRoot]; simp [hur]
      have hkt_u : (st (base + (3 * d + (k + 1))) u).knownTable (tagOf j) = some tbl := by
        simp [BFSOnCoverState.knownTable_eq, hnot_rt, htbl]
      have hsound := hkt_sound tbl hkt_u
      rwa [hsound.2.2] at hkt_u

/-- Stage 3 (`s = 4 * d`): exact characterization of `isLexMinOutgoing` at round `base + 4 * d`
and preservation of `PhaseStartInv` from phase `p` to phase `p + 1`. -/
theorem bfsOnCover_stage3 {κ d overlapBound : ℕ}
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
    let st := (bfsOnCoverProtocol d).state G id inp
    let base := p * bfsPhaseLen d
    (∀ u w : V, G.Adj u w →
      ((st (base + 4 * d) u).isLexMinOutgoing (id w) = true ↔
        G.dist root u = p ∧ G.dist root w = p + 1 ∧
        ∀ u' : V, G.Adj u' w → G.dist root u' = p → id u ≤ id u')) ∧
    PhaseStartInv cov covOut id root (p + 1) (st (base + bfsPhaseLen d)) := by
  dsimp only
  have hmod_all := bfsPhase_mod d p
  have himmut := bfsOnCover_immut cov covOut id root p hstart
  have hbcast_invar := bfsOnCover_stage2c cov tagOf htagInj covOut hcov1 hcov2 hid root p hstart
  dsimp only at himmut hbcast_invar
  set st := (bfsOnCoverProtocol d).state G id (fun v ↦ (covOut v, decide (v = root)))
  set base := p * bfsPhaseLen d
  have hmem_clusters_iff := mem_coverOut_clusters_iff hcov1
  have hunion_sound : ∀ u e, e ∈ (st (base + 4 * d) u).unionTable →
      ∃ x : V, e = bfsNodeEntry G id root p x := by
    intro u e he
    rw [BFSOnCoverState.unionTable_eq] at he
    rcases Finset.mem_biUnion.mp he with ⟨t, ht, het⟩
    have him := himmut (4 * d) le_rfl u
    rw [him.2.2.1, hmem_clusters_iff] at ht
    rcases ht with ⟨j, rfl, _⟩
    cases hkt : (st (base + 4 * d) u).knownTable (tagOf j) with
    | none => simp [hkt] at het
    | some tbl =>
      simp only [hkt, Option.getD_some] at het
      have h34 : 3 * d + d = 4 * d := by ring
      rw [← h34] at hkt
      rw [(hbcast_invar d le_rfl u j).2.1 tbl hkt |>.2.2] at het
      rcases Finset.mem_image.mp het with ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
  have hunion_ball2 : ∀ u, G.dist root u = p → ∀ x ∈ G.metricBallFinset u 2,
      bfsNodeEntry G id root p x ∈ (st (base + 4 * d) u).unionTable := by
    intro u hdist x hx
    obtain ⟨j, hball⟩ := cov.covers_ball u
    have hu_mem : u ∈ (cov.cluster j).verts :=
      hball (by simp [SimpleGraph.mem_metricBallFinset_iff])
    have hx_mem : x ∈ (cov.cluster j).verts := hball hx
    have hj_ping : j ∈ pingedClusters cov root p :=
      (mem_pingedClusters_iff cov root p j).mpr ⟨u, hu_mem, hdist⟩
    have h34 : 3 * d + d = 4 * d := by ring
    have hkt : (st (base + 4 * d) u).knownTable (tagOf j) =
        some ((cov.cluster j).verts.image (bfsNodeEntry G id root p)) := by
      rw [← h34]
      exact (hbcast_invar d le_rfl u j).2.2 hj_ping hu_mem
        (((cov.cluster j).level_le_depth u hu_mem).trans (cov.depth_le j))
    have him := himmut (4 * d) le_rfl u
    rw [BFSOnCoverState.unionTable_eq]
    refine Finset.mem_biUnion.mpr
      ⟨tagOf j, by rw [him.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, hu_mem⟩, ?_⟩
    rw [hkt, Option.getD_some]
    exact Finset.mem_image.mpr ⟨x, hx_mem, rfl⟩
  have hlex_iff : ∀ u w : V, G.Adj u w →
      ((st (base + 4 * d) u).isLexMinOutgoing (id w) = true ↔
        G.dist root u = p ∧ G.dist root w = p + 1 ∧
        ∀ u' : V, G.Adj u' w → G.dist root u' = p → id u ≤ id u') := by
    intro u w hadj
    have him := himmut (4 * d) le_rfl u
    have hw_nbr : id w ∈ (st (base + 4 * d) u).nbrIds := by
      rw [him.2.1, KT1Protocol.neighborIds_eq]
      exact Finset.mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset G u w).mpr hadj, rfl⟩
    simp only [BFSOnCoverState.isLexMinOutgoing_eq, him.1, him.2.2.2.2.2.1, hw_nbr, decide_true,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hdu, eW, heW_mem, heW_id, heW_false, hmin⟩
      obtain ⟨w', rfl⟩ := hunion_sound u eW heW_mem
      rw [bfsNodeEntry_eq] at heW_id
      cases hid heW_id
      simp only [bfsNodeEntry_eq, decide_eq_false_iff_not, not_le] at heW_false
      have hdw_le : G.dist root w ≤ p + 1 := by
        have htri : G.edist root w ≤ G.edist root u + 1 :=
          G.edist_triangle.trans (by rw [G.edist_eq_one_iff_adj.mpr hadj])
        rw [← (hconn root u).coe_dist_eq_edist, ← (hconn root w).coe_dist_eq_edist, hdu] at htri
        exact_mod_cast htri
      have hdw : G.dist root w = p + 1 := by omega
      refine ⟨hdu, hdw, fun u' hu'w hdu' ↦ ?_⟩
      have hu'_ball : u' ∈ G.metricBallFinset u 2 := by
        rw [SimpleGraph.mem_metricBallFinset_iff]
        calc
          G.edist u u' ≤ G.edist u w + G.edist w u' := G.edist_triangle
          _ = 1 + 1 := by
                rw [G.edist_eq_one_iff_adj.mpr hadj, G.edist_eq_one_iff_adj.mpr hu'w.symm]
          _ = (2 : ℕ) := by norm_num
      have he_mem := hunion_ball2 u hdu u' hu'_ball
      have he_nbr : (bfsNodeEntry G id root p u').1 ∈ (bfsNodeEntry G id root p w).2.2 := by
        simp only [bfsNodeEntry_eq, KT1Protocol.neighborIds_eq]
        exact Finset.mem_image.mpr ⟨u', (SimpleGraph.mem_neighborFinset G w u').mpr hu'w.symm, rfl⟩
      have h := hmin (bfsNodeEntry G id root p u') he_mem he_nbr (by simp [bfsNodeEntry_eq, hdu'])
      rwa [bfsNodeEntry_eq] at h
    · rintro ⟨hdu, hdw, hmin⟩
      refine ⟨hdu, bfsNodeEntry G id root p w, hunion_ball2 u hdu w (by
          rw [SimpleGraph.mem_metricBallFinset_iff, G.edist_eq_one_iff_adj.mpr hadj]; norm_num),
        by simp [bfsNodeEntry_eq], by simp [bfsNodeEntry_eq, hdw], ?_⟩
      intro e he henbr hebfs
      obtain ⟨u', rfl⟩ := hunion_sound u e he
      simp only [bfsNodeEntry_eq, KT1Protocol.neighborIds_eq, Finset.mem_image,
        SimpleGraph.mem_neighborFinset, decide_eq_true_eq] at henbr hebfs
      rcases henbr with ⟨x, hwx, hxu'⟩
      cases hid hxu'
      have hdu'_ge : p ≤ G.dist root u' := by
        have htri : G.edist root w ≤ G.edist root u' + 1 :=
          G.edist_triangle.trans (by rw [G.edist_eq_one_iff_adj.mpr hwx.symm])
        rw [← (hconn root u').coe_dist_eq_edist, ← (hconn root w).coe_dist_eq_edist, hdw] at htri
        have : p + 1 ≤ G.dist root u' + 1 := by exact_mod_cast htri
        omega
      rw [bfsNodeEntry_eq]
      exact hmin u' hwx.symm (by omega)
  have h4d_mod : (base + 4 * d) % bfsPhaseLen d = 4 * d :=
    hmod_all (4 * d) (by rw [bfsPhaseLen_eq]; omega)
  refine ⟨hlex_iff, ?_⟩
  rw [phaseStartInv_iff]
  intro w
  have hnext_eq : st (base + bfsPhaseLen d) w =
      (bfsOnCoverProtocol d).recv (base + 4 * d) (st (base + 4 * d) w)
        ((bfsOnCoverProtocol d).inbox G id (base + 4 * d) (st (base + 4 * d)) w) := by
    have : base + bfsPhaseLen d = base + 4 * d + 1 := by rw [bfsPhaseLen_eq]; omega
    rw [this]
    exact bfsOnCover_state_succ (G := G) d id _ (base + 4 * d) w
  have hjoin_senders : ∀ sid,
      sid ∈ ((flattenBFSMsgs ((bfsOnCoverProtocol d).inbox G id (base + 4 * d)
          (st (base + 4 * d)) w)).filterMap fun pm ↦
            match pm.2 with | BFSOnCoverMsg.join => some pm.1 | _ => none).toFinset ↔
        ∃ u : V, G.Adj u w ∧ id u = sid ∧ G.dist root u = p ∧ G.dist root w = p + 1 ∧
          ∀ u' : V, G.Adj u' w → G.dist root u' = p → id u ≤ id u' := by
    intro sid
    simp only [Multiset.mem_toFinset, Multiset.mem_filterMap]
    constructor
    · rintro ⟨⟨sid', msg⟩, hflat, hopt⟩
      cases msg with
      | join =>
        cases Option.some.inj hopt
        rw [mem_flattenBFSMsgs_inbox_iff hid] at hflat
        rcases hflat with ⟨u, hadj, rfl, hmsg⟩
        rw [bfsOnCoverSendMsgs_stage3 h4d_mod] at hmsg
        split_ifs at hmsg with hlex
        · exact ⟨u, hadj.symm, rfl, (hlex_iff u w hadj.symm).mp hlex⟩
        · exact absurd hmsg (Multiset.notMem_zero _)
      | ping _ => cases hopt
      | wake _ => cases hopt
      | conv _ _ => cases hopt
      | bcast _ _ => cases hopt
    · rintro ⟨u, hadj, rfl, hdu, hdw, hmin⟩
      have hlex := (hlex_iff u w hadj).mpr ⟨hdu, hdw, hmin⟩
      have hmsg : BFSOnCoverMsg.join ∈
          bfsOnCoverSendMsgs d (base + 4 * d) (st (base + 4 * d) u) (id w) := by
        rw [bfsOnCoverSendMsgs_stage3 h4d_mod]
        simp [hlex]
      have hflat := (mem_flattenBFSMsgs_inbox_iff hid d (base + 4 * d)
        (st (base + 4 * d)) w (id u) _).mpr ⟨u, hadj.symm, rfl, hmsg⟩
      exact ⟨(id u, BFSOnCoverMsg.join), hflat, rfl⟩
  have him_w := himmut (4 * d) le_rfl w
  have hstart_w := (phaseStartInv_iff cov covOut id root p _).mp hstart w
  rw [hnext_eq, bfsOnCoverProtocol_recv_stage3 h4d_mod]
  dsimp only
  split_ifs with hcond
  · rcases hcond with ⟨hnotIn, hne⟩
    have hmin_mem := Finset.min'_mem _ hne
    rcases (hjoin_senders _).mp hmin_mem with ⟨u₀, hu₀w, hu₀_id, hdu₀, hdw, _⟩
    have hle_p1 : G.dist root w ≤ p + 1 := by omega
    have hne_rt : w ≠ root := by rintro rfl; simp at hdw
    refine ⟨by rw [BFSOnCoverState.resetPhase_eq]; exact him_w.1,
      by rw [BFSOnCoverState.resetPhase_eq]; exact him_w.2.1,
      by rw [BFSOnCoverState.resetPhase_eq]; exact him_w.2.2.1,
      by rw [BFSOnCoverState.resetPhase_eq]; exact him_w.2.2.2.1,
      by simp [BFSOnCoverState.resetPhase_eq, hle_p1],
      by simp [BFSOnCoverState.resetPhase_eq, hdw],
      fun hr ↦ absurd hr hne_rt,
      fun _ _ ↦ ⟨u₀, by simp [BFSOnCoverState.resetPhase_eq, hu₀_id], hu₀w, by omega⟩,
      fun hgt ↦ by omega,
      by simp [BFSOnCoverState.resetPhase_eq], by simp [BFSOnCoverState.resetPhase_eq],
      by simp [BFSOnCoverState.resetPhase_eq], by simp [BFSOnCoverState.resetPhase_eq],
      by simp [BFSOnCoverState.resetPhase_eq], by simp [BFSOnCoverState.resetPhase_eq],
      by simp [BFSOnCoverState.resetPhase_eq], by simp [BFSOnCoverState.resetPhase_eq],
      by simp [BFSOnCoverState.resetPhase_eq]⟩
  · have hnot_p1 : G.dist root w ≠ p + 1 := by
      intro hdw
      apply hcond
      refine ⟨by rw [him_w.2.2.2.2.1]; simp [hdw], ?_⟩
      obtain ⟨walk, hlen⟩ := (hconn root w).exists_walk_length_eq_dist
      have hwnil : ¬ walk.Nil := by
        intro hnil
        have := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil
        omega
      let u₁ := walk.penultimate
      have hu₁w : G.Adj u₁ w := walk.adj_penultimate hwnil
      have hdu₁ : G.dist root u₁ = p := by
        have h1 : G.dist root u₁ ≤ p := by
          dsimp only [u₁]
          have := G.dist_le walk.dropLast
          have hcat := congrArg SimpleGraph.Walk.length (walk.concat_dropLast hu₁w)
          rw [SimpleGraph.Walk.length_concat, hlen, hdw] at hcat
          omega
        have htri : G.edist root w ≤ G.edist root u₁ + 1 :=
          G.edist_triangle.trans (by rw [G.edist_eq_one_iff_adj.mpr hu₁w])
        rw [← (hconn root u₁).coe_dist_eq_edist, ← (hconn root w).coe_dist_eq_edist, hdw] at htri
        have : p + 1 ≤ G.dist root u₁ + 1 := by exact_mod_cast htri
        omega
      let cands : Finset V := Finset.univ.filter fun u ↦ G.Adj u w ∧ G.dist root u = p
      have hcands_ne : cands.Nonempty := ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁w, hdu₁⟩⟩
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := Finset.exists_min_image cands id hcands_ne
      rcases (Finset.mem_filter.mp hu₀_mem).2 with ⟨hu₀w, hdu₀⟩
      exact ⟨id u₀, (hjoin_senders (id u₀)).mpr ⟨u₀, hu₀w, rfl, hdu₀, hdw,
        fun u' hu'w hdu' ↦ hu₀_min u' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'w, hdu'⟩)⟩⟩
    refine ⟨by rw [BFSOnCoverState.resetPhase_eq]; exact him_w.1,
      by rw [BFSOnCoverState.resetPhase_eq]; exact him_w.2.1,
      by rw [BFSOnCoverState.resetPhase_eq]; exact him_w.2.2.1,
      by rw [BFSOnCoverState.resetPhase_eq]; exact him_w.2.2.2.1,
      by rw [BFSOnCoverState.resetPhase_eq, him_w.2.2.2.2.1]
         apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega,
      by simp [BFSOnCoverState.resetPhase_eq, hnot_p1],
      fun hr ↦ by
        rw [BFSOnCoverState.resetPhase_eq, him_w.2.2.2.2.2.2]; exact hstart_w.2.2.2.2.2.2.1 hr,
      fun hne hle ↦ by
        rw [BFSOnCoverState.resetPhase_eq, him_w.2.2.2.2.2.2]
        exact hstart_w.2.2.2.2.2.2.2.1 hne (by omega),
      fun hgt ↦ by
        rw [BFSOnCoverState.resetPhase_eq, him_w.2.2.2.2.2.2]
        exact hstart_w.2.2.2.2.2.2.2.2.1 (by omega),
      by simp [BFSOnCoverState.resetPhase_eq], by simp [BFSOnCoverState.resetPhase_eq],
      by simp [BFSOnCoverState.resetPhase_eq], by simp [BFSOnCoverState.resetPhase_eq],
      by simp [BFSOnCoverState.resetPhase_eq], by simp [BFSOnCoverState.resetPhase_eq],
      by simp [BFSOnCoverState.resetPhase_eq], by simp [BFSOnCoverState.resetPhase_eq],
      by simp [BFSOnCoverState.resetPhase_eq]⟩

end BFSOnCoverLateStages

end Papers.arxiv_2411_07011
