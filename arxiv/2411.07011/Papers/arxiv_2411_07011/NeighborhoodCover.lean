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

public import Papers.arxiv_2411_07011.NeighborhoodCoverProb
public import Papers.arxiv_2411_07011.ProtocolCombinators
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributed Sparse Neighborhood Cover Construction (`lem:neighborhoodCover`)

This module implements Elkin's message-efficient randomized sparse neighborhood cover construction
(`CoverConstruction`, `main.tex:369-390`) as a genuine `KT1Protocol` in the `KT1` LOCAL model and
proves **Lemma `lem:neighborhoodCover` (`main.tex:382-385`)**:

1. **Single-cluster phase protocol (`phaseClusterProtocol`)**: runs `bfsExplorationProtocol D`
   (`D^2` rounds), records deletion membership `inDel`, extends `extra = 2 * W` more layers via
   `augmentedTreeProtocol` to radius `r = D + 2 * W`, convergecasts deleted-vertex IDs to the
   source, and broadcasts them across the cluster (`r^2 + 2 * r` rounds, `≤ 2 * |C| * (r + 1)`
   messages, passive outside).
2. **Full cover construction (`coverConstructionProtocol`)**: executes `κ' = coverPhases κ n`
   sequential phases of multiplexed `phaseClusterProtocol`, maintaining each vertex's exact active
   status, active-neighbor mask, cluster tag set, and local cluster tree views without ever sending
   messages across deleted vertices.
3. **Lemma `lem:neighborhoodCover`**: runs in `≤ 8 * κ^3 * W^2` (`O(κ^3 W^2)`) deterministic rounds,
   and with probability `≥ 1 - n ^ (-c)` constructs a valid `SparseNeighborhoodCover` (with exact
   1-to-1 local view consistency at every vertex) using
   `O(n * κ * n ^ (1 / κ) * log n * κ * W)` messages.

## Main definitions

- `Papers.arxiv_2411_07011.CoverOutput`
- `Papers.arxiv_2411_07011.coverConstructionRounds`
- `Papers.arxiv_2411_07011.coverConstructionProtocol`
- `Papers.arxiv_2411_07011.coverFromCoins`

## Main results

- `Papers.arxiv_2411_07011.coverConstructionProtocol_spec`
- `Papers.arxiv_2411_07011.lem_neighborhoodCover`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

/-! ### Single-Cluster Phase Protocol (`phaseClusterProtocol`) -/

section PhaseCluster

/-- Round count for `extra` additional BFS augmentation layers starting from depth `D`. -/
def augmentCarryRounds (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => augmentCarryRounds D k + (2 * (D + k) + 1)

lemma add_augmentCarryRounds (D extra : ℕ) :
    D * D + augmentCarryRounds D extra = (D + extra) * (D + extra) := by
  induction extra with
  | zero => simp [augmentCarryRounds]
  | succ k ih =>
    simp only [augmentCarryRounds]
    linarith

/-- Iterated `augmentedTreeProtocol` carrying a `Bool` tag (deletion-ball membership). -/
noncomputable def augmentCarryAux (D : ℕ) :
    (extra : ℕ) → Σ (S M : Type), KT1Protocol (AugmentInput × Bool) S M (AugmentInput × Bool)
  | 0 => ⟨AugmentInput × Bool, Empty, idleProtocol (AugmentInput × Bool)⟩
  | k + 1 =>
    let prev := augmentCarryAux D k
    let step := (augmentedTreeProtocol (D + k)).carry Bool
    ⟨_, _, prev.2.2.seq (augmentCarryRounds D k) step⟩

/-- Protocol running `extra` augmentation phases from depth `D` while carrying a `Bool`. -/
noncomputable def augmentCarryProtocol (D extra : ℕ) :
    KT1Protocol (AugmentInput × Bool) (augmentCarryAux D extra).1 (augmentCarryAux D extra).2.1
      (AugmentInput × Bool) :=
  (augmentCarryAux D extra).2.2

/-- Total round complexity of `phaseClusterProtocol D extra` (`r = D + extra`): `r^2 + 2 * r`. -/
def phaseClusterRounds (D extra : ℕ) : ℕ :=
  (D + extra) * (D + extra) + (D + extra) + (D + extra)

private noncomputable def phaseClusterStageAB (D extra : ℕ) :=
  ((bfsExplorationProtocol D).mapOutput fun a ↦ (a, a.1.inCluster)).seq (D * D)
    (augmentCarryProtocol D extra)

private noncomputable def phaseClusterStageC :=
  (((clusterConvergecastProtocol Bool).carry ClusterTreeLocal).preMap
    (fun _ _ (x : AugmentInput × Bool) ↦ ((x.1.1, x.2), x.1.1))).mapOutput
      fun (acc, loc) ↦
        (loc, if loc.isRoot then
            some ((acc.filter fun (p : ℕ × Bool) ↦ p.2 = true).image Prod.fst)
          else none)

private noncomputable def phaseClusterStageD :=
  (((clusterBroadcastProtocol (Finset ℕ)).carry ClusterTreeLocal).preMap
    (fun _ _ (x : ClusterTreeLocal × Option (Finset ℕ)) ↦ ((x.1, x.2), x.1))).mapOutput
      fun (opt, loc) ↦ (loc, opt.getD ∅)

/-- Single-cluster protocol for a cover phase with deletion radius `D` and extra radius `extra`:
builds the `(D + extra)`-hop BFS tree in the active subgraph, records `D`-ball membership,
convergecasts deleted vertex IDs to the root, and broadcasts them to all cluster members. -/
noncomputable def phaseClusterProtocol (D extra : ℕ) :=
  ((phaseClusterStageAB D extra).seq ((D + extra) * (D + extra)) phaseClusterStageC).seq
    ((D + extra) * (D + extra) + (D + extra)) phaseClusterStageD

section PhaseClusterProofs

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma broadcast_outside_run {α : Type*} (τ : ClusterTree G) (id : V → ℕ)
    (payload : V → Option α) (d : ℕ) {u : V} (hu : u ∉ τ.verts) :
    (clusterBroadcastProtocol α).run G id (fun v ↦ (τ.localView id v, payload v)) d u = none := by
  have hst : ∀ r, ((clusterBroadcastProtocol α).state G id
      (fun v ↦ (τ.localView id v, payload v)) r u) =
      (clusterBroadcastProtocol α).init (id u) (KT1Protocol.neighborIds G id u)
        (τ.localView id u, payload u) := by
    intro r
    induction r with
    | zero => rw [KT1Protocol.state_zero]
    | succ r ih =>
      rw [KT1Protocol.state_succ, ih]
      simp [clusterBroadcastProtocol_init, clusterBroadcastProtocol_recv, hu]
  rw [KT1Protocol.run_eq, hst d]
  simp [clusterBroadcastProtocol_init, clusterBroadcastProtocol_output, hu]

private lemma bfsClusterTree_verts_subset_active {A : Finset V} {r : V} (hr : r ∈ A)
    (id : V → ℕ) (k : ℕ) :
    (bfsClusterTree (restrictGraph G A) id r k).verts ⊆ A := by
  intro v hv
  rw [(bfsClusterTree_verts_and_level _ id r k).1, SimpleGraph.mem_metricBallFinset_iff] at hv
  by_cases hvr : v = r
  · exact hvr ▸ hr
  · have hreach := (restrictGraph G A).reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hv)
    obtain ⟨w⟩ := hreach
    have hnil : ¬ w.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hvr)
    exact ((restrictGraph_adj_iff G A _ _).mp (w.adj_penultimate hnil)).2.2

private lemma augmentCarryProtocol_spec {A : Finset V} {s : V} (hs : s ∈ A)
    {id : V → ℕ} (hid : Function.Injective id)
    (mask : V → Option (Finset ℕ))
    (hmask : ∀ v ∈ A, match mask v with
      | none => (G.neighborFinset v).image id = ((restrictGraph G A).neighborFinset v).image id
      | some m => (G.neighborFinset v).image id ∩ m =
          ((restrictGraph G A).neighborFinset v).image id)
    (tag : V → Bool) (D extra : ℕ) :
    let H := restrictGraph G A
    let inp : V → AugmentInput × Bool :=
      fun v ↦ (((bfsClusterTree H id s D).localView id v, mask v), tag v)
    (∀ u : V, (augmentCarryProtocol D extra).run G id inp (augmentCarryRounds D extra) u =
      (((bfsClusterTree H id s (D + extra)).localView id u, mask u), tag u)) ∧
    (augmentCarryProtocol D extra).totalMessages G id inp (augmentCarryRounds D extra) ≤
      2 * (H.metricBallFinset s (D + extra)).card * extra := by
  intro H inp
  induction extra with
  | zero =>
    refine ⟨fun u ↦ ?_, by simp [augmentCarryRounds]⟩
    simp [augmentCarryProtocol, augmentCarryAux, idleProtocol_output, idleProtocol_init,
      KT1Protocol.run_eq, KT1Protocol.state_zero, augmentCarryRounds, inp]
  | succ k ih =>
    rcases ih with ⟨ih_run, ih_msg⟩
    have hτ := bfsClusterTree_verts_and_level H id s (D + k)
    have hstep := augmentedTreeProtocol_spec (G := G) (A := A) (bfsClusterTree H id s (D + k))
      hid hτ.2.1.le mask (fun v hv ↦ hmask v (bfsClusterTree_verts_subset_active hs id (D + k) hv))
    have hrun_eq : (augmentCarryProtocol D k).run G id inp (augmentCarryRounds D k) =
        fun v ↦ (((bfsClusterTree H id s (D + k)).localView id v, mask v), tag v) := funext ih_run
    have hstep_run : ∀ u, ((augmentedTreeProtocol (D + k)).carry Bool).run G id
        (fun v ↦ (((bfsClusterTree H id s (D + k)).localView id v, mask v), tag v))
        (2 * (D + k) + 1) u =
        (((bfsClusterTree H id s (D + k + 1)).localView id u, mask u), tag u) := by
      intro u
      rw [KT1Protocol.carry_run]
      refine Prod.ext ?_ rfl
      rw [bfsClusterTree_succ]
      exact hstep.1 u
    refine ⟨fun u ↦ ?_, ?_⟩
    · change ((augmentCarryProtocol D k).seq (augmentCarryRounds D k)
        ((augmentedTreeProtocol (D + k)).carry Bool)).run G id inp
        (augmentCarryRounds D k + (2 * (D + k) + 1)) u = _
      rw [KT1Protocol.seq_run, hrun_eq]
      exact hstep_run u
    · change ((augmentCarryProtocol D k).seq (augmentCarryRounds D k)
        ((augmentedTreeProtocol (D + k)).carry Bool)).totalMessages G id inp
        (augmentCarryRounds D k + (2 * (D + k) + 1)) ≤ _
      rw [KT1Protocol.seq_totalMessages, hrun_eq, KT1Protocol.carry_totalMessages]
      have hcard_mono :
          (H.metricBallFinset s (D + k)).card ≤ (H.metricBallFinset s (D + (k + 1))).card :=
        Finset.card_le_card (H.metricBallFinset_mono (by omega))
      have hcard_aug :
          (bfsClusterTree H id s (D + k)).verts.card +
            (bfsClusterTree H id s (D + k)).outerBoundary.card =
          (H.metricBallFinset s (D + (k + 1))).card := by
        rw [← (bfsClusterTree H id s (D + k)).card_augment_verts id, ← bfsClusterTree_succ]
        exact congrArg Finset.card (bfsClusterTree_verts_and_level H id s (D + k + 1)).1
      have hverts_le :
          (bfsClusterTree H id s (D + k)).verts.card ≤
            (H.metricBallFinset s (D + (k + 1))).card := by
        rw [hτ.1]; exact hcard_mono
      have hstep_msg : (augmentedTreeProtocol (D + k)).totalMessages G id
          (fun v ↦ ((bfsClusterTree H id s (D + k)).localView id v, mask v))
          (2 * (D + k) + 1) ≤ 2 * (H.metricBallFinset s (D + (k + 1))).card := by
        have := hstep.2; omega
      have hmul : 2 * (H.metricBallFinset s (D + k)).card * k ≤
          2 * (H.metricBallFinset s (D + (k + 1))).card * k :=
        Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hcard_mono)
      have hlin : 2 * (H.metricBallFinset s (D + (k + 1))).card * k +
          2 * (H.metricBallFinset s (D + (k + 1))).card =
          2 * (H.metricBallFinset s (D + (k + 1))).card * (k + 1) := by ring
      dsimp only at *
      omega

/-- Exact specification of `phaseClusterProtocol D extra`: computes the `(D + extra)`-hop BFS
cluster tree in `H = restrictGraph G A` and informs every cluster member of the exact set of IDs
in the `D`-hop deletion ball, in `(D + extra)^2 + 2 * (D + extra)` rounds and at most
`2 * |B_H(s, D + extra)| * (D + extra + 1)` messages. -/
theorem phaseClusterProtocol_spec {A : Finset V} {s : V} (hs : s ∈ A)
    {id : V → ℕ} (hid : Function.Injective id)
    (mask : V → Option (Finset ℕ))
    (hmask : ∀ v ∈ A, match mask v with
      | none => (G.neighborFinset v).image id = ((restrictGraph G A).neighborFinset v).image id
      | some m => (G.neighborFinset v).image id ∩ m =
          ((restrictGraph G A).neighborFinset v).image id)
    (D extra : ℕ) :
    let H := restrictGraph G A
    let r := D + extra
    let inp : V → AugmentInput := fun v ↦
      (if v = s then ClusterTreeLocal.singletonRoot else ClusterTreeLocal.outside, mask v)
    (∀ u : V, (phaseClusterProtocol D extra).run G id inp (phaseClusterRounds D extra) u =
      ((bfsClusterTree H id s r).localView id u,
        if u ∈ H.metricBallFinset s r then (H.metricBallFinset s D).image id else ∅)) ∧
    (phaseClusterProtocol D extra).totalMessages G id inp (phaseClusterRounds D extra) ≤
      2 * (H.metricBallFinset s r).card * (r + 1) := by
  intro H r inp
  have hA := bfsExplorationProtocol_spec (G := G) (A := A) hs hid mask hmask D
  let tag : V → Bool := fun v ↦ ((bfsClusterTree H id s D).localView id v).inCluster
  have hB := augmentCarryProtocol_spec (G := G) (A := A) hs hid mask hmask tag D extra
  have hAB_run : (phaseClusterStageAB D extra).run G id inp (r * r) =
      fun v ↦ (((bfsClusterTree H id s r).localView id v, mask v), tag v) := by
    funext u
    have hr_sq : r * r = D * D + augmentCarryRounds D extra :=
      (add_augmentCarryRounds D extra).symm
    rw [hr_sq]
    change (((bfsExplorationProtocol D).mapOutput fun a ↦ (a, a.1.inCluster)).seq (D * D)
      (augmentCarryProtocol D extra)).run G id inp (D * D + augmentCarryRounds D extra) u = _
    rw [KT1Protocol.seq_run]
    have hpre : ((bfsExplorationProtocol D).mapOutput fun a ↦ (a, a.1.inCluster)).run G id inp
        (D * D) = fun v ↦ (((bfsClusterTree H id s D).localView id v, mask v), tag v) := by
      funext v
      rw [KT1Protocol.mapOutput_run, hA.1 v]
    rw [hpre]
    exact hB.1 u
  have hAB_msg : (phaseClusterStageAB D extra).totalMessages G id inp (r * r) ≤
      2 * (H.metricBallFinset s r).card * r := by
    have hr_sq : r * r = D * D + augmentCarryRounds D extra :=
      (add_augmentCarryRounds D extra).symm
    rw [hr_sq]
    change (((bfsExplorationProtocol D).mapOutput fun a ↦ (a, a.1.inCluster)).seq (D * D)
      (augmentCarryProtocol D extra)).totalMessages G id inp
      (D * D + augmentCarryRounds D extra) ≤ _
    rw [KT1Protocol.seq_totalMessages, KT1Protocol.mapOutput_totalMessages]
    have hpre : ((bfsExplorationProtocol D).mapOutput fun a ↦ (a, a.1.inCluster)).run G id inp
        (D * D) = fun v ↦ (((bfsClusterTree H id s D).localView id v, mask v), tag v) := by
      funext v
      rw [KT1Protocol.mapOutput_run, hA.1 v]
    rw [hpre]
    have hcard_mono : (H.metricBallFinset s D).card ≤ (H.metricBallFinset s r).card :=
      Finset.card_le_card (H.metricBallFinset_mono (Nat.le_add_right D extra))
    have hmul : 2 * (H.metricBallFinset s D).card * D ≤ 2 * (H.metricBallFinset s r).card * D :=
      Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hcard_mono)
    have hlin : 2 * (H.metricBallFinset s r).card * D +
        2 * (H.metricBallFinset s r).card * extra = 2 * (H.metricBallFinset s r).card * r := by
      dsimp only [r]; ring
    have hA2 : (bfsExplorationProtocol D).totalMessages G id inp (D * D) ≤
        2 * (H.metricBallFinset s D).card * D := hA.2
    have hB2 : (augmentCarryProtocol D extra).totalMessages G id
        (fun v ↦ (((bfsClusterTree H id s D).localView id v, mask v), tag v))
        (augmentCarryRounds D extra) ≤ 2 * (H.metricBallFinset s r).card * extra := hB.2
    omega
  let τ : ClusterTree G := (bfsClusterTree H id s r).liftOfLe (restrictGraph_le G A)
  have hτ_loc : ∀ v, (bfsClusterTree H id s r).localView id v = τ.localView id v :=
    fun v ↦ (ClusterTree.localView_liftOfLe _ _ id v).symm
  have hτ_verts : τ.verts = H.metricBallFinset s r := by
    dsimp only [τ]
    rw [ClusterTree.liftOfLe_verts]
    exact (bfsClusterTree_verts_and_level H id s r).1
  have hτ_depth : τ.depth = r := by
    dsimp only [τ]
    rw [ClusterTree.liftOfLe_depth]
    exact (bfsClusterTree_verts_and_level H id s r).2.1
  let delIds : Finset ℕ := (H.metricBallFinset s D).image id
  have hC_root_del :
      (((τ.verts.image fun v ↦ (id v, tag v)).filter fun (p : ℕ × Bool) ↦ p.2 = true).image
        Prod.fst) = delIds := by
    ext k
    constructor
    · intro hk
      rcases Finset.mem_image.mp hk with ⟨⟨k', b⟩, hb, rfl⟩
      rcases Finset.mem_filter.mp hb with ⟨himg, rfl⟩
      rcases Finset.mem_image.mp himg with ⟨v, _, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, htag⟩
      have hvD : v ∈ H.metricBallFinset s D := by
        simpa only [tag, ClusterTree.localView_inCluster, decide_eq_true_eq,
          (bfsClusterTree_verts_and_level H id s D).1] using htag
      exact Finset.mem_image.mpr ⟨v, hvD, rfl⟩
    · intro hk
      rcases Finset.mem_image.mp hk with ⟨v, hvD, rfl⟩
      have hv_r : v ∈ τ.verts := by
        rw [hτ_verts]
        exact H.metricBallFinset_mono (Nat.le_add_right D extra) hvD
      have htag : tag v = true := by
        simp only [tag, ClusterTree.localView_inCluster, decide_eq_true_eq,
          (bfsClusterTree_verts_and_level H id s D).1]
        exact hvD
      exact Finset.mem_image.mpr
        ⟨(id v, true), Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨v, hv_r, by rw [htag]⟩, rfl⟩, rfl⟩
  let outC : V → ClusterTreeLocal × Option (Finset ℕ) :=
    phaseClusterStageC.run G id
      (fun v ↦ (((bfsClusterTree H id s r).localView id v, mask v), tag v)) r
  have houtC_fst : ∀ v, (outC v).1 = τ.localView id v := by
    intro v
    simp only [outC, phaseClusterStageC, KT1Protocol.mapOutput_run, KT1Protocol.preMap_run,
      KT1Protocol.carry_run, hτ_loc v]
  have houtC_root : (outC τ.root).2 = some delIds := by
    simp only [outC, phaseClusterStageC, KT1Protocol.mapOutput_run, KT1Protocol.preMap_run,
      KT1Protocol.carry_run, hτ_loc]
    have hconv := clusterConvergecast_run (G := G) τ hid tag hτ_depth.le
    rw [hconv]
    simp [ClusterTree.localView_isRoot, hC_root_del]
  have hC_msg : phaseClusterStageC.totalMessages G id
      (fun v ↦ (((bfsClusterTree H id s r).localView id v, mask v), tag v)) r ≤
      (H.metricBallFinset s r).card := by
    simp only [phaseClusterStageC, KT1Protocol.mapOutput_totalMessages,
      KT1Protocol.preMap_totalMessages, KT1Protocol.carry_totalMessages, hτ_loc]
    exact (clusterConvergecast_totalMessages_le (G := G) τ hid tag r).trans
      (by rw [hτ_verts]; exact Nat.sub_le _ _)
  have hD_run : ∀ u, phaseClusterStageD.run G id outC r u =
      (τ.localView id u, if u ∈ τ.verts then delIds else ∅) := by
    intro u
    simp only [phaseClusterStageD, KT1Protocol.mapOutput_run, KT1Protocol.preMap_run,
      KT1Protocol.carry_run, houtC_fst]
    by_cases hu : u ∈ τ.verts
    · have hb := clusterBroadcast_run (G := G) τ hid delIds (fun v ↦ (outC v).2) houtC_root
        hτ_depth.le hu
      rw [hb]
      simp [hu]
    · have hb := broadcast_outside_run (G := G) τ id (fun v ↦ (outC v).2) r hu
      rw [hb]
      simp [hu]
  have hD_msg : phaseClusterStageD.totalMessages G id outC r ≤ (H.metricBallFinset s r).card := by
    simp only [phaseClusterStageD, KT1Protocol.mapOutput_totalMessages,
      KT1Protocol.preMap_totalMessages, KT1Protocol.carry_totalMessages, houtC_fst]
    exact (clusterBroadcast_totalMessages_le (G := G) τ hid delIds (fun v ↦ (outC v).2)
      houtC_root r).trans (by rw [hτ_verts]; exact Nat.sub_le _ _)
  have hABC_run : ((phaseClusterStageAB D extra).seq (r * r) phaseClusterStageC).run G id inp
      (r * r + r) = outC := by
    funext v
    rw [KT1Protocol.seq_run, hAB_run]
  refine ⟨fun u ↦ ?_, ?_⟩
  · change (((phaseClusterStageAB D extra).seq (r * r) phaseClusterStageC).seq (r * r + r)
      phaseClusterStageD).run G id inp (r * r + r + r) u = _
    rw [KT1Protocol.seq_run, hABC_run]
    simpa only [hτ_loc u, hτ_verts] using hD_run u
  · change (((phaseClusterStageAB D extra).seq (r * r) phaseClusterStageC).seq (r * r + r)
      phaseClusterStageD).totalMessages G id inp (r * r + r + r) ≤ _
    rw [KT1Protocol.seq_totalMessages, KT1Protocol.seq_totalMessages, hABC_run, hAB_run]
    have hlin : 2 * (H.metricBallFinset s r).card * r + (H.metricBallFinset s r).card +
        (H.metricBallFinset s r).card = 2 * (H.metricBallFinset s r).card * (r + 1) := by ring
    omega

private lemma augmentCarry_isPassive (D extra : ℕ) (mask : Option (Finset ℕ)) :
    (augmentCarryProtocol D extra).IsPassive ((ClusterTreeLocal.outside, mask), false) ∧
    ∀ m n, (augmentCarryProtocol D extra).output
      ((augmentCarryProtocol D extra).init m n ((ClusterTreeLocal.outside, mask), false)) =
      ((ClusterTreeLocal.outside, mask), false) := by
  induction extra with
  | zero =>
    refine ⟨?_, fun m n ↦ ?_⟩
    · rw [KT1Protocol.isPassive_iff]
      intro m n r
      refine ⟨fun dst ↦ ?_, ?_⟩
      · change (idleProtocol _).send r _ dst = none
        exact idleProtocol_send _ _ _ _
      · change (idleProtocol _).recv r _ 0 = _
        exact idleProtocol_recv _ _ _ _
    · change (idleProtocol _).output ((idleProtocol _).init m n _) = _
      rw [idleProtocol_output, idleProtocol_init]
  | succ k ih =>
    have haug := augmentedTreeProtocol_isPassive (D + k) mask
    refine ⟨KT1Protocol.seq_isPassive (augmentCarryProtocol D k) (augmentCarryRounds D k)
        ((augmentedTreeProtocol (D + k)).carry Bool) ((ClusterTreeLocal.outside, mask), false)
        ih.1 (fun m n ↦ by
          rw [ih.2 m n]
          exact KT1Protocol.carry_isPassive _ Bool haug.1 false), fun m n ↦ ?_⟩
    change ((augmentCarryProtocol D k).seq (augmentCarryRounds D k)
      ((augmentedTreeProtocol (D + k)).carry Bool)).output
      (((augmentCarryProtocol D k).seq (augmentCarryRounds D k)
        ((augmentedTreeProtocol (D + k)).carry Bool)).init m n
        ((ClusterTreeLocal.outside, mask), false)) = _
    rw [KT1Protocol.seq_init, KT1Protocol.seq_output, ih.2 m n, KT1Protocol.carry_init,
      KT1Protocol.carry_output, haug.2 m n]

/-- `phaseClusterProtocol D extra` is passive on `(ClusterTreeLocal.outside, mask)` and outputs
`(ClusterTreeLocal.outside, ∅)` from its initial passive state. -/
theorem phaseClusterProtocol_isPassive (D extra : ℕ) (mask : Option (Finset ℕ)) :
    (phaseClusterProtocol D extra).IsPassive (ClusterTreeLocal.outside, mask) ∧
    ∀ m n, (phaseClusterProtocol D extra).output
      ((phaseClusterProtocol D extra).init m n (ClusterTreeLocal.outside, mask)) =
      (ClusterTreeLocal.outside, ∅) := by
  have hAB_pass : (phaseClusterStageAB D extra).IsPassive (ClusterTreeLocal.outside, mask) := by
    refine KT1Protocol.seq_isPassive _ (D * D) _ (ClusterTreeLocal.outside, mask)
      (KT1Protocol.mapOutput_isPassive _ _ _ (bfsExplorationProtocol_isPassive D mask)) ?_
    intro m n
    rw [KT1Protocol.mapOutput_init, KT1Protocol.mapOutput_output,
      bfsExplorationProtocol_passive_output D mask m n]
    simpa only [ClusterTreeLocal.outside_inCluster] using (augmentCarry_isPassive D extra mask).1
  have hAB_out : ∀ m n, (phaseClusterStageAB D extra).output
      ((phaseClusterStageAB D extra).init m n (ClusterTreeLocal.outside, mask)) =
      ((ClusterTreeLocal.outside, mask), false) := by
    intro m n
    dsimp only [phaseClusterStageAB]
    rw [KT1Protocol.seq_init, KT1Protocol.seq_output, KT1Protocol.mapOutput_init,
      KT1Protocol.mapOutput_output, bfsExplorationProtocol_passive_output D mask m n]
    simpa only [ClusterTreeLocal.outside_inCluster] using
      (augmentCarry_isPassive D extra mask).2 m n
  have hC_pass : phaseClusterStageC.IsPassive ((ClusterTreeLocal.outside, mask), false) := by
    refine KT1Protocol.mapOutput_isPassive _ _ _ (KT1Protocol.preMap_isPassive _ _ _ fun _ _ ↦ ?_)
    refine KT1Protocol.carry_isPassive _ ClusterTreeLocal ?_ ClusterTreeLocal.outside
    rw [KT1Protocol.isPassive_iff]
    intro m n r
    exact ⟨fun dst ↦ by simp [clusterConvergecastProtocol_init, clusterConvergecastProtocol_send],
      by simp [clusterConvergecastProtocol_init, clusterConvergecastProtocol_recv]⟩
  have hC_out : ∀ m n, phaseClusterStageC.output
      (phaseClusterStageC.init m n ((ClusterTreeLocal.outside, mask), false)) =
      (ClusterTreeLocal.outside, none) := by
    intro m n
    simp [phaseClusterStageC, KT1Protocol.mapOutput_init, KT1Protocol.mapOutput_output,
      KT1Protocol.preMap_init, KT1Protocol.preMap_output, KT1Protocol.carry_init,
      KT1Protocol.carry_output]
  have hD_pass : phaseClusterStageD.IsPassive (ClusterTreeLocal.outside, none) := by
    refine KT1Protocol.mapOutput_isPassive _ _ _ (KT1Protocol.preMap_isPassive _ _ _ fun _ _ ↦ ?_)
    refine KT1Protocol.carry_isPassive _ ClusterTreeLocal ?_ ClusterTreeLocal.outside
    rw [KT1Protocol.isPassive_iff]
    intro m n r
    exact ⟨fun dst ↦ by simp [clusterBroadcastProtocol_init, clusterBroadcastProtocol_send],
      by simp [clusterBroadcastProtocol_init, clusterBroadcastProtocol_recv]⟩
  have hD_out : ∀ m n, phaseClusterStageD.output
      (phaseClusterStageD.init m n (ClusterTreeLocal.outside, none)) =
      (ClusterTreeLocal.outside, ∅) := by
    intro m n
    simp [phaseClusterStageD, KT1Protocol.mapOutput_init, KT1Protocol.mapOutput_output,
      KT1Protocol.preMap_init, KT1Protocol.preMap_output, KT1Protocol.carry_init,
      KT1Protocol.carry_output, clusterBroadcastProtocol_init, clusterBroadcastProtocol_output]
  have hABC_pass :
      ((phaseClusterStageAB D extra).seq ((D + extra) * (D + extra)) phaseClusterStageC).IsPassive
        (ClusterTreeLocal.outside, mask) :=
    KT1Protocol.seq_isPassive _ _ _ _ hAB_pass (fun m n ↦ by rw [hAB_out m n]; exact hC_pass)
  have hABC_out : ∀ m n,
      ((phaseClusterStageAB D extra).seq ((D + extra) * (D + extra)) phaseClusterStageC).output
        (((phaseClusterStageAB D extra).seq ((D + extra) * (D + extra)) phaseClusterStageC).init
          m n (ClusterTreeLocal.outside, mask)) =
      (ClusterTreeLocal.outside, none) := by
    intro m n
    rw [KT1Protocol.seq_init, KT1Protocol.seq_output, hAB_out m n, hC_out m n]
  refine ⟨KT1Protocol.seq_isPassive _ _ _ _ hABC_pass
      (fun m n ↦ by rw [hABC_out m n]; exact hD_pass), fun m n ↦ ?_⟩
  dsimp only [phaseClusterProtocol]
  rw [KT1Protocol.seq_init, KT1Protocol.seq_output, hABC_out m n, hD_out m n]

end PhaseClusterProofs

end PhaseCluster

/-! ### Full Multi-Phase Cover Construction (`CoverConstruction`, `lem:neighborhoodCover`) -/

section CoverConstruction

/-- Local node output of `coverConstructionProtocol`: the finite set of cluster tags
`Nat.pair phaseIdx sourceId` containing this vertex, together with its local tree view for every
cluster tag (`ClusterTreeLocal.outside` for non-member tags). -/
abbrev CoverOutput := Finset ℕ × (ℕ → ClusterTreeLocal)

/-- Internal inter-phase state carried across phases of `coverConstructionProtocol`. -/
@[ext]
structure CoverPhaseState (κ' : ℕ) where
  /-- Node's private random coin vector across all `κ'` phases. -/
  coins : Fin κ' → Bool
  /-- Whether the node is still active (uncovered). -/
  active : Bool
  /-- Local set of currently active neighbor IDs. -/
  activeMask : Finset ℕ
  /-- Set of cluster tags `Nat.pair i sourceId` joined so far. -/
  myClusters : Finset ℕ
  /-- Per-cluster local view map. -/
  treeView : ℕ → ClusterTreeLocal

/-- Single phase `i : Fin κ'` of `CoverConstruction`: runs multiplexed `phaseClusterProtocol` for
all active vertices flipping `coins i = true`, then updates active status, active-neighbor mask,
cluster memberships, and local tree views. -/
noncomputable def coverPhaseProtocol (κ' W : ℕ) (i : Fin κ') :=
  ((((phaseClusterProtocol (coverDeleteRadius κ' W i.val) (2 * W)).multiplexWithTags).carry
    (CoverPhaseState κ')).preMap fun myId _ (st : CoverPhaseState κ') ↦
      ((if st.active && st.coins i then {myId} else ∅,
        fun _ ↦ (ClusterTreeLocal.singletonRoot, some st.activeMask),
        (ClusterTreeLocal.outside, some st.activeMask)),
       st)).postMap fun myId _ (res : (Finset ℕ × (ℕ → ClusterTreeLocal × Finset ℕ)) ×
      CoverPhaseState κ') ↦
        let known := res.1.1
        let out := res.1.2
        let st := res.2
        let delSeen : Finset ℕ := known.biUnion fun k ↦ (out k).2
        let joined : Finset ℕ := known.filter fun k ↦ (out k).1.inCluster
        let joinedTags : Finset ℕ := joined.image fun k ↦ Nat.pair i.val k
        ({ coins := st.coins
           active := st.active && !(decide (myId ∈ delSeen))
           activeMask := st.activeMask \ delSeen
           myClusters := st.myClusters ∪ joinedTags
           treeView := fun tag ↦
             if tag ∈ joinedTags then (out (Nat.unpair tag).2).1
             else st.treeView tag } : CoverPhaseState κ')

/-- Round duration of phase `i : Fin κ'` of `CoverConstruction`. -/
def coverPhaseRounds (κ' W : ℕ) (i : Fin κ') : ℕ :=
  phaseClusterRounds (coverDeleteRadius κ' W i.val) (2 * W)

/-- Cumulative rounds of the first `t` phases (`0 ≤ t ≤ κ'`) of `CoverConstruction`. -/
def coverPrefixRounds (κ' W : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    if ht : t < κ' then coverPrefixRounds κ' W t + coverPhaseRounds κ' W ⟨t, ht⟩
    else coverPrefixRounds κ' W t

/-- Total deterministic round count of `coverConstructionProtocol κ' W`. -/
def coverConstructionRounds (κ' W : ℕ) : ℕ := coverPrefixRounds κ' W κ'

/-- Sequential composition of the first `t` phases of `CoverConstruction`. -/
noncomputable def coverPrefixAux (κ' W : ℕ) :
    (t : ℕ) → Σ (S M : Type), KT1Protocol (CoverPhaseState κ') S M (CoverPhaseState κ')
  | 0 => ⟨CoverPhaseState κ', Empty, idleProtocol (CoverPhaseState κ')⟩
  | t + 1 =>
    let prev := coverPrefixAux κ' W t
    if ht : t < κ' then
      ⟨_, _, prev.2.2.seq (coverPrefixRounds κ' W t) (coverPhaseProtocol κ' W ⟨t, ht⟩)⟩
    else prev

/-- Full `KT1` LOCAL protocol `CoverConstruction` (`main.tex:369-385`): takes each vertex's private
random coin vector `Fin κ' → Bool` and outputs its local cover view `CoverOutput`. -/
noncomputable def coverConstructionProtocol (κ' W : ℕ) :=
  (((coverPrefixAux κ' W κ').2.2).preMap fun _ nbrs (coins : Fin κ' → Bool) ↦
    ({ coins := coins
       active := true
       activeMask := nbrs
       myClusters := ∅
       treeView := fun _ ↦ ClusterTreeLocal.outside } : CoverPhaseState κ')).mapOutput
    fun st ↦ ((st.myClusters, st.treeView) : CoverOutput)

/-- Deterministic round upper bound `coverConstructionRounds κ' W ≤ 8 * κ'^3 * W^2`. -/
theorem coverConstructionRounds_le (κ' W : ℕ) :
    coverConstructionRounds κ' W ≤ 8 * κ' ^ 3 * W ^ 2 := by
  have hphase : ∀ i : Fin κ', coverPhaseRounds κ' W i ≤ 8 * κ' ^ 2 * W ^ 2 := by
    intro i
    dsimp only [coverPhaseRounds, phaseClusterRounds]
    rw [← coverRadius_eq_delete_add i.isLt]
    have hr : coverRadius κ' W i.val ≤ 2 * κ' * W := coverRadius_le κ' W i.val
    have hκ'_pos : 1 ≤ κ' := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
    have hsq : coverRadius κ' W i.val * coverRadius κ' W i.val ≤ (2 * κ' * W) * (2 * κ' * W) :=
      Nat.mul_le_mul hr hr
    have hle_sq : 2 * κ' * W ≤ 2 * κ' ^ 2 * W ^ 2 := by nlinarith
    have h4 : (2 * κ' * W) * (2 * κ' * W) = 4 * κ' ^ 2 * W ^ 2 := by ring
    rw [h4] at hsq
    have h8 : 4 * κ' ^ 2 * W ^ 2 + 2 * κ' ^ 2 * W ^ 2 + 2 * κ' ^ 2 * W ^ 2 =
        8 * κ' ^ 2 * W ^ 2 := by ring
    omega
  have hpref : ∀ t ≤ κ', coverPrefixRounds κ' W t ≤ t * (8 * κ' ^ 2 * W ^ 2) := by
    intro t
    induction t with
    | zero => intro _; simp [coverPrefixRounds]
    | succ t ih =>
      intro ht
      have hlt : t < κ' := by omega
      simp only [coverPrefixRounds, hlt, ↓reduceDIte]
      have h1 := ih (Nat.le_of_succ_le ht)
      have h2 := hphase ⟨t, hlt⟩
      nlinarith
  have := hpref κ' le_rfl
  calc
    coverConstructionRounds κ' W ≤ κ' * (8 * κ' ^ 2 * W ^ 2) := this
    _ = 8 * κ' ^ 3 * W ^ 2 := by ring

section CoverConstructionProofs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expected cluster tag set and local views at vertex `u` after `t` phases (`0 ≤ t ≤ κ'`). -/
private noncomputable def expectedMyClusters (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (κ' W : ℕ) (coins : Fin κ' → V → Bool) (t : ℕ) (u : V) : Finset ℕ :=
  ((Finset.univ : Finset (Fin κ')).filter fun j ↦ j.val < t).biUnion fun j ↦
    ((coverPhaseSources G κ' W coins j).filter fun s ↦
      u ∈ (coverClusterTree G id κ' W coins j s).verts).image fun s ↦ Nat.pair j.val (id s)

private noncomputable def expectedTreeView (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (κ' W : ℕ) (coins : Fin κ' → V → Bool) (t : ℕ) (u : V) (tag : ℕ) :
    ClusterTreeLocal :=
  let p := Nat.unpair tag
  if hp : p.1 < κ' ∧ p.1 < t then
    let j : Fin κ' := ⟨p.1, hp.1⟩
    if h : ∃ s ∈ coverPhaseSources G κ' W coins j,
        id s = p.2 ∧ u ∈ (coverClusterTree G id κ' W coins j s).verts then
      (coverClusterTree G id κ' W coins j h.choose).localView id u
    else ClusterTreeLocal.outside
  else ClusterTreeLocal.outside

/-- Invariant relating protocol state after `t` phases to `coverActiveVerts` and `coverClusterTree`.
-/
private def CoverStateMatches (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (κ' W : ℕ) (coins : Fin κ' → V → Bool) (t : ℕ)
    (st : V → CoverPhaseState κ') : Prop :=
  ∀ u : V,
    (st u).coins = (fun i ↦ coins i u) ∧
    (st u).active = decide (u ∈ coverActiveVerts G κ' W coins t) ∧
    (u ∈ coverActiveVerts G κ' W coins t →
      (G.neighborFinset u).image id ∩ (st u).activeMask =
        ((restrictGraph G (coverActiveVerts G κ' W coins t)).neighborFinset u).image id) ∧
    (st u).myClusters = expectedMyClusters G id κ' W coins t u ∧
    (st u).treeView = expectedTreeView G id κ' W coins t u

private lemma coverPhaseProtocol_step {G : SimpleGraph V} [DecidableRel G.Adj]
    {id : V → ℕ} (hid : Function.Injective id)
    {κ' W : ℕ} (hW : 1 ≤ W) (coins : Fin κ' → V → Bool) (i : Fin κ')
    (st : V → CoverPhaseState κ')
    (hmatch : CoverStateMatches G id κ' W coins i.val st) :
    CoverStateMatches G id κ' W coins (i.val + 1)
      ((coverPhaseProtocol κ' W i).run G id st (coverPhaseRounds κ' W i)) ∧
    (coverPhaseProtocol κ' W i).totalMessages G id st (coverPhaseRounds κ' W i) ≤
      ∑ s ∈ coverPhaseSources G κ' W coins i,
        2 * (coverClusterTree G id κ' W coins i s).verts.card *
          (coverRadius κ' W i.val + 1) := by
  let A := coverActiveVerts G κ' W coins i.val
  let H := coverPhaseGraph G κ' W coins i
  have hH_eq : H = restrictGraph G A := coverPhaseGraph_eq G κ' W coins i
  let S := coverPhaseSources G κ' W coins i
  let D := coverDeleteRadius κ' W i.val
  let extra := 2 * W
  let r := D + extra
  have hr_eq : r = coverRadius κ' W i.val := (coverRadius_eq_delete_add i.isLt).symm
  let P := phaseClusterProtocol D extra
  let muxIn : V → Finset ℕ × (ℕ → AugmentInput) × AugmentInput := fun v ↦
    (if (st v).active && (st v).coins i then {id v} else ∅,
     fun _ ↦ (ClusterTreeLocal.singletonRoot, some (st v).activeMask),
     (ClusterTreeLocal.outside, some (st v).activeMask))
  have hpass : ∀ v, P.IsPassive (muxIn v).2.2 := fun v ↦
    (phaseClusterProtocol_isPassive D extra (some (st v).activeMask)).1
  have hpass_out : ∀ v, P.output (P.init (id v) (KT1Protocol.neighborIds G id v) (muxIn v).2.2) =
      (ClusterTreeLocal.outside, ∅) := fun v ↦
    (phaseClusterProtocol_isPassive D extra (some (st v).activeMask)).2 _ _
  have hinitTags : ∀ v k, k ∈ (muxIn v).1 ↔ v ∈ S ∧ k = id v := by
    intro v k
    have hact := (hmatch v).2.1
    have hcoin := congrFun (hmatch v).1 i
    simp only [muxIn, hact, hcoin, S, coverPhaseSources_eq, Finset.mem_filter]
    by_cases hv : v ∈ coverActiveVerts G κ' W coins i.val ∧ coins i v = true
    · simp [hv.1, hv.2]
    · have hfalse : (decide (v ∈ coverActiveVerts G κ' W coins i.val) && coins i v) = false := by
        cases hc : coins i v <;> simp_all
      simp [hfalse, hv]
  have htag_sub : ∀ v, (muxIn v).1 ⊆ S.image id := by
    intro v k hk
    rcases (hinitTags v k).mp hk with ⟨hvS, rfl⟩
    exact Finset.mem_image.mpr ⟨v, hvS, rfl⟩
  have hmask : ∀ v ∈ A, match (some (st v).activeMask) with
      | none => (G.neighborFinset v).image id = ((restrictGraph G A).neighborFinset v).image id
      | some m => (G.neighborFinset v).image id ∩ m =
          ((restrictGraph G A).neighborFinset v).image id :=
    fun v hv ↦ (hmatch v).2.2.1 hv
  have hout_src : ∀ s ∈ S, ∀ u,
      (P.multiplexWithTags.run G id muxIn (phaseClusterRounds D extra) u).2 (id s) =
        ((coverClusterTree G id κ' W coins i s).localView id u,
          if u ∈ (coverClusterTree G id κ' W coins i s).verts
          then (H.metricBallFinset s D).image id else ∅) := by
    intro s hsS u
    rw [KT1Protocol.multiplexWithTags_run_snd P G id muxIn hpass]
    have hsA : s ∈ A := by
      dsimp only [S] at hsS
      rw [coverPhaseSources_eq] at hsS
      exact (Finset.mem_filter.mp hsS).1
    have hinp_eq :
        (fun v ↦ if id s ∈ (muxIn v).1 then (muxIn v).2.1 (id s) else (muxIn v).2.2) =
        (fun v ↦ (if v = s then ClusterTreeLocal.singletonRoot else ClusterTreeLocal.outside,
          some (st v).activeMask)) := by
      funext v
      by_cases hvs : v = s
      · subst hvs
        have hmem : id v ∈ (muxIn v).1 := (hinitTags v (id v)).mpr ⟨hsS, rfl⟩
        simp only [hmem, ↓reduceIte]
        rfl
      · have hnot : id s ∉ (muxIn v).1 := fun h ↦ hvs (hid ((hinitTags v (id s)).mp h).2).symm
        simp only [hvs, hnot, ↓reduceIte]
        rfl
    rw [hinp_eq]
    have hspec := (phaseClusterProtocol_spec (G := G) (A := A) hsA hid
      (fun v ↦ some (st v).activeMask) hmask D extra).1 u
    rw [hspec]
    have hverts : (coverClusterTree G id κ' W coins i s).verts =
        (restrictGraph G A).metricBallFinset s r := by
      rw [coverClusterTree_verts, hr_eq, ← hH_eq]
    have hloc : (bfsClusterTree (restrictGraph G A) id s r).localView id u =
        (coverClusterTree G id κ' W coins i s).localView id u := by
      rw [coverClusterTree_localView_eq, ← hr_eq]
      have htree_eq : ∀ {G₁ G₂ : SimpleGraph V} [inst₁ : DecidableRel G₁.Adj]
          [inst₂ : DecidableRel G₂.Adj],
          G₁ = G₂ → (bfsClusterTree G₁ id s r).localView id u =
            (bfsClusterTree G₂ id s r).localView id u := by
        intro G₁ G₂ inst₁ inst₂ hG
        subst hG
        cases Subsingleton.elim inst₁ inst₂
        rfl
      exact htree_eq hH_eq.symm
    rw [hloc, hverts, ← hH_eq]
  have hout_other : ∀ k, k ∉ S.image id → ∀ u,
      (P.multiplexWithTags.run G id muxIn (phaseClusterRounds D extra) u).2 k =
        (ClusterTreeLocal.outside, ∅) := by
    intro k hk u
    rw [KT1Protocol.multiplexWithTags_run_snd P G id muxIn hpass]
    have hinp_eq :
        (fun v ↦ if k ∈ (muxIn v).1 then (muxIn v).2.1 k else (muxIn v).2.2) =
        (fun v ↦ (muxIn v).2.2) := by
      funext v
      have hnot : k ∉ (muxIn v).1 := fun h ↦ hk (htag_sub v h)
      simp [hnot]
    rw [hinp_eq, KT1Protocol.run_eq, P.passive_all_run G id (fun v ↦ (muxIn v).2.2) hpass _ u,
      hpass_out u]
  have hknown_of_mem : ∀ s ∈ S, ∀ u, u ∈ (coverClusterTree G id κ' W coins i s).verts →
      id s ∈ (P.multiplexWithTags.run G id muxIn (phaseClusterRounds D extra) u).1 := by
    intro s hsS u hu
    apply P.multiplexWithTags_mem_knownTags_of_output_ne G id muxIn hpass _ u (id s)
    intro heq
    have h1 := hout_src s hsS u
    rw [KT1Protocol.multiplexWithTags_run_snd P G id muxIn hpass] at h1
    rw [h1, hpass_out u] at heq
    have h2 := congrArg (fun p : ClusterTreeLocal × Finset ℕ ↦ p.1.inCluster) heq
    simp [hu] at h2
  let muxOut := P.multiplexWithTags.run G id muxIn (phaseClusterRounds D extra)
  have hrun_eq : ∀ u, (coverPhaseProtocol κ' W i).run G id st (coverPhaseRounds κ' W i) u =
      let known := (muxOut u).1
      let out := (muxOut u).2
      let delSeen : Finset ℕ := known.biUnion fun k ↦ (out k).2
      let joined : Finset ℕ := known.filter fun k ↦ (out k).1.inCluster
      let joinedTags : Finset ℕ := joined.image fun k ↦ Nat.pair i.val k
      { coins := (st u).coins
        active := (st u).active && !(decide (id u ∈ delSeen))
        activeMask := (st u).activeMask \ delSeen
        myClusters := (st u).myClusters ∪ joinedTags
        treeView := fun tag ↦
          if tag ∈ joinedTags then (out (Nat.unpair tag).2).1
          else (st u).treeView tag } := by
    intro u
    simp only [coverPhaseProtocol, KT1Protocol.postMap_run, KT1Protocol.preMap_run,
      KT1Protocol.carry_run, coverPhaseRounds, muxOut, P, D, extra, muxIn]
  have hjoined_eq : ∀ u,
      ((muxOut u).1.filter fun k ↦ ((muxOut u).2 k).1.inCluster) =
      (S.filter fun s ↦ u ∈ (coverClusterTree G id κ' W coins i s).verts).image id := by
    intro u
    ext k
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, hin⟩
      by_cases hkS : k ∈ S.image id
      · rcases Finset.mem_image.mp hkS with ⟨s, hsS, rfl⟩
        rw [hout_src s hsS u] at hin
        simp only [ClusterTree.localView_inCluster, decide_eq_true_eq] at hin
        exact ⟨s, ⟨hsS, hin⟩, rfl⟩
      · rw [hout_other k hkS u] at hin
        simp at hin
    · rintro ⟨s, ⟨hsS, huC⟩, rfl⟩
      refine ⟨hknown_of_mem s hsS u huC, ?_⟩
      rw [hout_src s hsS u]
      simp [huC]
  have hdelSeen_sub : ∀ u y,
      y ∈ (muxOut u).1.biUnion (fun k ↦ ((muxOut u).2 k).2) →
      ∃ s ∈ S, y ∈ (H.metricBallFinset s D).image id := by
    intro u y hy
    rcases Finset.mem_biUnion.mp hy with ⟨k, _, hyk⟩
    by_cases hkS : k ∈ S.image id
    · rcases Finset.mem_image.mp hkS with ⟨s, hsS, rfl⟩
      rw [hout_src s hsS u] at hyk
      split_ifs at hyk
      · exact ⟨s, hsS, hyk⟩
      · exact absurd hyk (Finset.notMem_empty y)
    · rw [hout_other k hkS u] at hyk
      exact absurd hyk (Finset.notMem_empty y)
  have hdelSeen_of_dist : ∀ u w, H.edist u w ≤ 1 →
      (∃ s ∈ S, w ∈ H.metricBallFinset s D) →
      id w ∈ (muxOut u).1.biUnion (fun k ↦ ((muxOut u).2 k).2) := by
    intro u w huw ⟨s, hsS, hws⟩
    have huC : u ∈ (coverClusterTree G id κ' W coins i s).verts := by
      rw [coverClusterTree_verts, SimpleGraph.mem_metricBallFinset_iff]
      rw [SimpleGraph.mem_metricBallFinset_iff] at hws
      have hswu : H.edist s u ≤ (D : ℕ∞) + 1 := by
        calc
          H.edist s u ≤ H.edist s w + H.edist w u := SimpleGraph.edist_triangle
          _ = H.edist s w + H.edist u w := by rw [SimpleGraph.edist_comm (u := w) (v := u)]
          _ ≤ (D : ℕ∞) + 1 := add_le_add hws huw
      have hle : D + 1 ≤ coverRadius κ' W i.val := by
        rw [coverRadius_eq_delete_add i.isLt]; dsimp only [D]; omega
      exact hswu.trans (by exact_mod_cast hle)
    refine Finset.mem_biUnion.mpr ⟨id s, hknown_of_mem s hsS u huC, ?_⟩
    rw [hout_src s hsS u]
    simp only [huC, ↓reduceIte]
    exact Finset.mem_image.mpr ⟨w, hws, rfl⟩
  have hA_next_iff : ∀ u, u ∈ coverActiveVerts G κ' W coins (i.val + 1) ↔
      u ∈ A ∧ ¬ ∃ s ∈ S, u ∈ H.metricBallFinset s D := by
    intro u
    rw [coverActiveVerts_succ_lt G κ' W coins i.isLt]
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, not_exists, not_and]
    rfl
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hrun_eq u]
    have hact_u : ((st u).active &&
        !(decide (id u ∈ (muxOut u).1.biUnion fun k ↦ ((muxOut u).2 k).2))) =
        decide (u ∈ coverActiveVerts G κ' W coins (i.val + 1)) := by
      have hdel_iff : id u ∈ (muxOut u).1.biUnion (fun k ↦ ((muxOut u).2 k).2) ↔
          ∃ s ∈ S, u ∈ H.metricBallFinset s D := by
        constructor
        · intro hmem
          rcases hdelSeen_sub u (id u) hmem with ⟨s, hsS, hu_img⟩
          rcases Finset.mem_image.mp hu_img with ⟨w, hw, hwid⟩
          exact ⟨s, hsS, hid hwid ▸ hw⟩
        · exact hdelSeen_of_dist u u (by simp)
      rw [(hmatch u).2.1]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        hA_next_iff u, hdel_iff]
      rfl
    have hmask_u : u ∈ coverActiveVerts G κ' W coins (i.val + 1) →
        (G.neighborFinset u).image id ∩
          ((st u).activeMask \ (muxOut u).1.biUnion fun k ↦ ((muxOut u).2 k).2) =
        ((restrictGraph G (coverActiveVerts G κ' W coins (i.val + 1))).neighborFinset u).image
          id := by
      intro hu_next
      rcases (hA_next_iff u).mp hu_next with ⟨huA, _⟩
      have hprev := (hmatch u).2.2.1 huA
      ext y
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image,
        SimpleGraph.mem_neighborFinset, restrictGraph_adj_iff]
      constructor
      · rintro ⟨⟨w, hwu, rfl⟩, hwin, hw_notdel⟩
        have hwH : id w ∈ ((restrictGraph G A).neighborFinset u).image id := by
          rw [← hprev]
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset G u w).mpr hwu, rfl⟩, hwin⟩
        rcases Finset.mem_image.mp hwH with ⟨w', hw'N, heq⟩
        have hww' : w' = w := hid heq
        rw [hww'] at hw'N
        rw [SimpleGraph.mem_neighborFinset, restrictGraph_adj_iff] at hw'N
        have hw_next : w ∈ coverActiveVerts G κ' W coins (i.val + 1) := by
          rw [hA_next_iff w]
          refine ⟨hw'N.2.2, fun hex ↦ hw_notdel ?_⟩
          have hadjH : H.Adj u w := (coverPhaseGraph_adj_iff G κ' W coins i u w).mpr hw'N
          exact hdelSeen_of_dist u w (by rw [H.edist_eq_one_iff_adj.mpr hadjH]) hex
        exact ⟨w, ⟨hwu, hu_next, hw_next⟩, rfl⟩
      · rintro ⟨w, ⟨hwu, _, hw_next⟩, rfl⟩
        rcases (hA_next_iff w).mp hw_next with ⟨hwA, hw_nodel⟩
        have hwH : id w ∈ (G.neighborFinset u).image id ∩ (st u).activeMask := by
          rw [hprev]
          exact Finset.mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ u w).mpr
            ((restrictGraph_adj_iff G A u w).mpr ⟨hwu, huA, hwA⟩), rfl⟩
        refine ⟨⟨w, hwu, rfl⟩, (Finset.mem_inter.mp hwH).2, fun hdel ↦ hw_nodel ?_⟩
        rcases hdelSeen_sub u (id w) hdel with ⟨s, hsS, hw_img⟩
        rcases Finset.mem_image.mp hw_img with ⟨w', hw', hwid⟩
        exact ⟨s, hsS, hid hwid ▸ hw'⟩
    have hclust_u :
        (st u).myClusters ∪
          (((muxOut u).1.filter fun k ↦ ((muxOut u).2 k).1.inCluster).image
            fun k ↦ Nat.pair i.val k) =
        expectedMyClusters G id κ' W coins (i.val + 1) u := by
      rw [(hmatch u).2.2.2.1, hjoined_eq u]
      dsimp only [expectedMyClusters]
      have hfilt : ((Finset.univ : Finset (Fin κ')).filter fun j ↦ j.val < i.val + 1) =
          insert i ((Finset.univ : Finset (Fin κ')).filter fun j ↦ j.val < i.val) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          by_cases heq : j.val = i.val
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (by omega)
        · rintro (rfl | hlt) <;> omega
      rw [hfilt, Finset.biUnion_insert, Finset.union_comm, Finset.image_image]
      rfl
    have htree_u :
        (fun tag ↦
          if tag ∈ ((muxOut u).1.filter fun k ↦ ((muxOut u).2 k).1.inCluster).image
              fun k ↦ Nat.pair i.val k then
            ((muxOut u).2 (Nat.unpair tag).2).1
          else (st u).treeView tag) =
        expectedTreeView G id κ' W coins (i.val + 1) u := by
      funext tag
      rw [hjoined_eq u, (hmatch u).2.2.2.2]
      dsimp only [expectedTreeView]
      have htag_mem :
          (tag ∈ ((S.filter fun s ↦
              u ∈ (coverClusterTree G id κ' W coins i s).verts).image id).image
            fun k ↦ Nat.pair i.val k) ↔
          ((Nat.unpair tag).1 = i.val ∧ ∃ s ∈ S, id s = (Nat.unpair tag).2 ∧
            u ∈ (coverClusterTree G id κ' W coins i s).verts) := by
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨_, ⟨s, ⟨hsS, huC⟩, rfl⟩, rfl⟩
          exact ⟨by simp, s, hsS, by simp, huC⟩
        · rintro ⟨hp1, s, hsS, hp2, huC⟩
          refine ⟨id s, ⟨s, ⟨hsS, huC⟩, rfl⟩, ?_⟩
          rw [← hp1, hp2]
          exact Nat.pair_unpair tag
      by_cases hm :
          tag ∈ ((S.filter fun s ↦
            u ∈ (coverClusterTree G id κ' W coins i s).verts).image id).image
            fun k ↦ Nat.pair i.val k
      · rcases htag_mem.mp hm with ⟨hp1, s, hsS, hp2, huC⟩
        simp only [hm, ↓reduceIte]
        split_ifs with hcond hex
        · have hj : (⟨(Nat.unpair tag).1, hcond.1⟩ : Fin κ') = i := Fin.ext hp1
          have hchoose_eq : hex.choose = s := hid (hex.choose_spec.2.1.trans hp2.symm)
          have hlhs : ((muxOut u).2 (Nat.unpair tag).2).1 =
              (coverClusterTree G id κ' W coins i s).localView id u := by
            rw [← hp2, hout_src s hsS u]
          rw [hlhs, hchoose_eq, hj]
        · exfalso
          have hj : (⟨(Nat.unpair tag).1, hcond.1⟩ : Fin κ') = i := Fin.ext hp1
          exact hex ⟨s, hj.symm ▸ hsS, hp2, hj.symm ▸ huC⟩
        · exfalso
          exact hcond ⟨hp1 ▸ i.isLt, by omega⟩
      · simp only [hm, ↓reduceIte]
        by_cases h1 : (Nat.unpair tag).1 < κ' ∧ (Nat.unpair tag).1 < i.val
        · have h2 : (Nat.unpair tag).1 < κ' ∧ (Nat.unpair tag).1 < i.val + 1 := ⟨h1.1, by omega⟩
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
        · rw [dite_eq_right_of_eq_false (eq_false h1)]
          by_cases h2 : (Nat.unpair tag).1 < κ' ∧ (Nat.unpair tag).1 < i.val + 1
          · rw [dite_eq_left_of_eq_true (eq_true h2)]
            have hp1_eq : (Nat.unpair tag).1 = i.val := by omega
            have hj : (⟨(Nat.unpair tag).1, h2.1⟩ : Fin κ') = i := Fin.ext hp1_eq
            have hno : ¬ ∃ s ∈ coverPhaseSources G κ' W coins ⟨(Nat.unpair tag).1, h2.1⟩,
                id s = (Nat.unpair tag).2 ∧
                u ∈ (coverClusterTree G id κ' W coins ⟨(Nat.unpair tag).1, h2.1⟩ s).verts := by
              rintro ⟨s, hs, hsid, huC⟩
              apply hm
              rw [htag_mem]
              refine ⟨hp1_eq, s, ?_, hsid, hj ▸ huC⟩
              dsimp only [S]
              rwa [← hj]
            rw [dite_eq_right_of_eq_false (eq_false hno)]
          · rw [dite_eq_right_of_eq_false (eq_false h2)]
    exact ⟨(hmatch u).1, hact_u, hmask_u, hclust_u, htree_u⟩
  · simp only [coverPhaseProtocol, KT1Protocol.postMap_totalMessages,
      KT1Protocol.preMap_totalMessages, KT1Protocol.carry_totalMessages, coverPhaseRounds]
    have hmux := P.multiplexWithTags_totalMessages_le G id muxIn hpass (S.image id) htag_sub
      (phaseClusterRounds D extra)
    refine hmux.trans ?_
    rw [Finset.sum_image (fun a _ b _ h ↦ hid h)]
    refine Finset.sum_le_sum fun s hsS ↦ ?_
    have hsA : s ∈ A := by
      dsimp only [S] at hsS
      rw [coverPhaseSources_eq] at hsS
      exact (Finset.mem_filter.mp hsS).1
    have hinp_eq :
        (fun v ↦ if id s ∈ (muxIn v).1 then (muxIn v).2.1 (id s) else (muxIn v).2.2) =
        (fun v ↦ (if v = s then ClusterTreeLocal.singletonRoot else ClusterTreeLocal.outside,
          some (st v).activeMask)) := by
      funext v
      by_cases hvs : v = s
      · subst hvs
        have hmem : id v ∈ (muxIn v).1 := (hinitTags v (id v)).mpr ⟨hsS, rfl⟩
        simp only [hmem, ↓reduceIte]
        rfl
      · have hnot : id s ∉ (muxIn v).1 := fun h ↦ hvs (hid ((hinitTags v (id s)).mp h).2).symm
        simp only [hvs, hnot, ↓reduceIte]
        rfl
    rw [hinp_eq]
    have hspec := (phaseClusterProtocol_spec (G := G) (A := A) hsA hid
      (fun v ↦ some (st v).activeMask) hmask D extra).2
    have hverts : (coverClusterTree G id κ' W coins i s).verts =
        (restrictGraph G A).metricBallFinset s r := by
      rw [coverClusterTree_verts, hr_eq, ← hH_eq]
    rw [hverts, ← hr_eq]
    exact hspec

private lemma coverPrefixAux_succ_lt (κ' W t : ℕ) (ht : t < κ') :
    coverPrefixAux κ' W (t + 1) =
      ⟨_, _, (coverPrefixAux κ' W t).2.2.seq (coverPrefixRounds κ' W t)
        (coverPhaseProtocol κ' W ⟨t, ht⟩)⟩ := by
  simp [coverPrefixAux, ht]

omit [DecidableEq V] in
private lemma coverPrefixAux_succ_run (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (κ' W t : ℕ) (ht : t < κ')
    (x : V → CoverPhaseState κ') (r : ℕ) (u : V) :
    (coverPrefixAux κ' W (t + 1)).2.2.run G id x (coverPrefixRounds κ' W t + r) u =
      (coverPhaseProtocol κ' W ⟨t, ht⟩).run G id
        ((coverPrefixAux κ' W t).2.2.run G id x (coverPrefixRounds κ' W t)) r u := by
  have h := coverPrefixAux_succ_lt κ' W t ht
  revert h
  generalize coverPrefixAux κ' W (t + 1) = z
  rintro rfl
  exact KT1Protocol.seq_run _ _ _ G id x r u

omit [DecidableEq V] in
private lemma coverPrefixAux_succ_totalMessages (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (κ' W t : ℕ) (ht : t < κ')
    (x : V → CoverPhaseState κ') (r : ℕ) :
    (coverPrefixAux κ' W (t + 1)).2.2.totalMessages G id x (coverPrefixRounds κ' W t + r) =
      (coverPrefixAux κ' W t).2.2.totalMessages G id x (coverPrefixRounds κ' W t) +
      (coverPhaseProtocol κ' W ⟨t, ht⟩).totalMessages G id
        ((coverPrefixAux κ' W t).2.2.run G id x (coverPrefixRounds κ' W t)) r := by
  have h := coverPrefixAux_succ_lt κ' W t ht
  revert h
  generalize coverPrefixAux κ' W (t + 1) = z
  rintro rfl
  exact KT1Protocol.seq_totalMessages _ _ _ G id x r

/-- Full deterministic execution specification of `coverConstructionProtocol κ' W` on any fixed
coin realization `coins : Fin κ' → V → Bool`:
1. Every vertex outputs the exact finite set of cluster tags `Nat.pair i (id s)` containing it and
   the exact local tree view `(coverClusterTree ... i s).localView id u` for every cluster.
2. Total messages are bounded by `∑ i, ∑ s ∈ S_i, 2 * |C_{i,s}| * (r_i + 1)`. -/
theorem coverConstructionProtocol_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {id : V → ℕ} (hid : Function.Injective id)
    {κ' W : ℕ} (hW : 1 ≤ W) (coins : Fin κ' → V → Bool) :
    let inp : V → Fin κ' → Bool := fun v i ↦ coins i v
    let out := (coverConstructionProtocol κ' W).run G id inp (coverConstructionRounds κ' W)
    (∀ u : V,
      (out u).1 = ((Finset.univ : Finset (Fin κ')).biUnion fun i ↦
        ((coverPhaseSources G κ' W coins i).filter fun s ↦
          u ∈ (coverClusterTree G id κ' W coins i s).verts).image fun s ↦ Nat.pair i.val (id s)) ∧
      (∀ (i : Fin κ') (s : V), s ∈ coverPhaseSources G κ' W coins i →
        (out u).2 (Nat.pair i.val (id s)) =
          (coverClusterTree G id κ' W coins i s).localView id u)) ∧
    (coverConstructionProtocol κ' W).totalMessages G id inp (coverConstructionRounds κ' W) ≤
      ∑ i : Fin κ', ∑ s ∈ coverPhaseSources G κ' W coins i,
        2 * (coverClusterTree G id κ' W coins i s).verts.card * (coverRadius κ' W i.val + 1) := by
  intro inp out
  let initSt : V → CoverPhaseState κ' := fun v ↦
    { coins := fun i ↦ coins i v
      active := true
      activeMask := KT1Protocol.neighborIds G id v
      myClusters := ∅
      treeView := fun _ ↦ ClusterTreeLocal.outside }
  have hinit_match : CoverStateMatches G id κ' W coins 0 initSt := by
    intro u
    refine ⟨rfl, by simp [initSt, coverActiveVerts_zero], fun _ ↦ ?_,
      by simp [initSt, expectedMyClusters], by funext tag; simp [initSt, expectedTreeView]⟩
    have hnbr : (restrictGraph G (coverActiveVerts G κ' W coins 0)).neighborFinset u =
        G.neighborFinset u := by
      ext w
      simp [SimpleGraph.mem_neighborFinset, restrictGraph_adj_iff, coverActiveVerts_zero]
    rw [hnbr]
    simp [initSt, KT1Protocol.neighborIds_eq]
  have hind : ∀ t ≤ κ',
      CoverStateMatches G id κ' W coins t
        ((coverPrefixAux κ' W t).2.2.run G id initSt (coverPrefixRounds κ' W t)) ∧
      (coverPrefixAux κ' W t).2.2.totalMessages G id initSt (coverPrefixRounds κ' W t) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin κ')).filter (fun j ↦ j.val < t),
          ∑ s ∈ coverPhaseSources G κ' W coins i,
            2 * (coverClusterTree G id κ' W coins i s).verts.card *
              (coverRadius κ' W i.val + 1) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨?_, by simp [coverPrefixRounds]⟩
      have hrun0 : (coverPrefixAux κ' W 0).2.2.run G id initSt
          (coverPrefixRounds κ' W 0) = initSt := by
        funext u
        simp [coverPrefixAux, coverPrefixRounds, idleProtocol_output, idleProtocol_init,
          KT1Protocol.run_eq, KT1Protocol.state_zero]
      rwa [hrun0]
    | succ t ih =>
      intro ht
      have hlt : t < κ' := by omega
      rcases ih (Nat.le_of_succ_le ht) with ⟨ih_match, ih_msg⟩
      have hstep := coverPhaseProtocol_step (G := G) hid hW coins ⟨t, hlt⟩ _ ih_match
      have hrds : coverPrefixRounds κ' W (t + 1) =
          coverPrefixRounds κ' W t + coverPhaseRounds κ' W ⟨t, hlt⟩ := by
        simp [coverPrefixRounds, hlt]
      have hfilt : ((Finset.univ : Finset (Fin κ')).filter fun j ↦ j.val < t + 1) =
          insert ⟨t, hlt⟩ ((Finset.univ : Finset (Fin κ')).filter fun j ↦ j.val < t) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hj
          by_cases heq : j.val = t
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (by omega)
        · rintro (rfl | hj)
          · exact Nat.lt_succ_self t
          · omega
      have hnotmem : (⟨t, hlt⟩ : Fin κ') ∉
          (Finset.univ : Finset (Fin κ')).filter (fun j ↦ j.val < t) := by
        simp
      refine ⟨?_, ?_⟩
      · have hrun_eq : (coverPrefixAux κ' W (t + 1)).2.2.run G id initSt
            (coverPrefixRounds κ' W (t + 1)) =
            (coverPhaseProtocol κ' W ⟨t, hlt⟩).run G id
              ((coverPrefixAux κ' W t).2.2.run G id initSt (coverPrefixRounds κ' W t))
              (coverPhaseRounds κ' W ⟨t, hlt⟩) := by
          funext u
          rw [hrds]
          exact coverPrefixAux_succ_run G id κ' W t hlt initSt _ u
        rw [hrun_eq]
        exact hstep.1
      · have hmsg_eq : (coverPrefixAux κ' W (t + 1)).2.2.totalMessages G id initSt
            (coverPrefixRounds κ' W (t + 1)) =
            (coverPrefixAux κ' W t).2.2.totalMessages G id initSt (coverPrefixRounds κ' W t) +
            (coverPhaseProtocol κ' W ⟨t, hlt⟩).totalMessages G id
              ((coverPrefixAux κ' W t).2.2.run G id initSt (coverPrefixRounds κ' W t))
              (coverPhaseRounds κ' W ⟨t, hlt⟩) := by
          rw [hrds]
          exact coverPrefixAux_succ_totalMessages G id κ' W t hlt initSt _
        rw [hmsg_eq, hfilt, Finset.sum_insert hnotmem]
        exact (Nat.add_le_add ih_msg hstep.2).trans_eq (Nat.add_comm _ _)
  rcases hind κ' le_rfl with ⟨hmatch_end, hmsg_end⟩
  have hfilt_all : ((Finset.univ : Finset (Fin κ')).filter fun j ↦ j.val < κ') = Finset.univ := by
    ext j; simp
  refine ⟨fun u ↦ ?_, ?_⟩
  · have hout_eq : out u =
        (((coverPrefixAux κ' W κ').2.2.run G id initSt (coverPrefixRounds κ' W κ') u).myClusters,
         ((coverPrefixAux κ' W κ').2.2.run G id initSt
           (coverPrefixRounds κ' W κ') u).treeView) := by
      dsimp only [out, coverConstructionProtocol, coverConstructionRounds]
      rw [KT1Protocol.mapOutput_run, KT1Protocol.preMap_run]
    rw [hout_eq]
    refine ⟨?_, fun i s hsS ↦ ?_⟩
    · rw [(hmatch_end u).2.2.2.1]
      simp [expectedMyClusters]
    · rw [(hmatch_end u).2.2.2.2]
      dsimp only [expectedTreeView]
      simp only [Nat.unpair_pair, i.isLt, and_self, ↓reduceDIte]
      by_cases huC : u ∈ (coverClusterTree G id κ' W coins i s).verts
      · have hex : ∃ s' ∈ coverPhaseSources G κ' W coins i,
            id s' = id s ∧ u ∈ (coverClusterTree G id κ' W coins i s').verts :=
          ⟨s, hsS, rfl, huC⟩
        simp only [hex, ↓reduceDIte]
        have hch : hex.choose = s := hid hex.choose_spec.2.1
        rw [hch]
      · have hno : ¬ ∃ s' ∈ coverPhaseSources G κ' W coins i,
            id s' = id s ∧ u ∈ (coverClusterTree G id κ' W coins i s').verts := by
          rintro ⟨s', _, heq, huC'⟩
          exact huC (hid heq ▸ huC')
        simp only [hno, ↓reduceDIte]
        symm
        ext
        · simp [huC]
        · have : u ≠ (coverClusterTree G id κ' W coins i s).root :=
            fun h ↦ huC (h ▸ (coverClusterTree G id κ' W coins i s).root_mem)
          simp [this]
        · simp [(coverClusterTree G id κ' W coins i s).parent_of_notMem u huC]
        · simp only [ClusterTree.localView_childIds, ClusterTreeLocal.outside_childIds,
            Finset.notMem_empty, iff_false, Finset.mem_image, not_exists, not_and]
          rintro c hc _
          have ⟨hc_mem, hc_par⟩ :=
            ((coverClusterTree G id κ' W coins i s).mem_children_iff u c).mp hc
          have hc_ne : c ≠ (coverClusterTree G id κ' W coins i s).root := by
            rintro rfl
            rw [(coverClusterTree G id κ' W coins i s).parent_root] at hc_par
            cases hc_par
          obtain ⟨p, hp_mem, hp_eq, _, _⟩ :=
            (coverClusterTree G id κ' W coins i s).parent_spec c hc_mem hc_ne
          rw [hc_par] at hp_eq
          exact huC (Option.some.inj hp_eq ▸ hp_mem)
  · dsimp only [coverConstructionProtocol, coverConstructionRounds]
    rw [KT1Protocol.mapOutput_totalMessages, KT1Protocol.preMap_totalMessages]
    rw [hfilt_all] at hmsg_end
    exact hmsg_end

/-- Index set of `(phase, source)` pairs forming the constructed cover. -/
noncomputable def coverActivePairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) : Finset (Fin κ' × V) :=
  Finset.univ.biUnion fun i : Fin κ' ↦ (coverPhaseSources G κ' W coins i).image fun s ↦ (i, s)

lemma coverActivePairs_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) :
    coverActivePairs G κ' W coins =
      Finset.univ.biUnion fun i : Fin κ' ↦
        (coverPhaseSources G κ' W coins i).image fun s ↦ (i, s) := by rfl

/-- Construct the concrete `SparseNeighborhoodCover` object from any coin realization in
`coverGoodEvent`. -/
noncomputable def coverFromCoins (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    {κ W c : ℕ} (hκ : 1 ≤ κ) (hn : 2 ≤ Fintype.card V)
    (coins : Fin (coverPhases κ (Fintype.card V)) → V → Bool)
    (hgood : coins ∈ coverGoodEvent G id (coverPhases κ (Fintype.card V)) W c) :
    SparseNeighborhoodCover G κ W (2 * κ * W)
      (Nat.floor (4 * coverAlpha c * (κ : ℝ) * (Fintype.card V : ℝ) ^ (1 / (κ : ℝ)) *
        Real.log (Fintype.card V))) := by
  let n := Fintype.card V
  let κ' := coverPhases κ n
  let pairs := coverActivePairs G κ' W coins
  let e : pairs ≃ Fin pairs.card := pairs.equivFin
  refine
    { numClusters := pairs.card
      cluster := fun idx ↦ coverClusterTree G id κ' W coins (e.symm idx).1.1 (e.symm idx).1.2
      depth_le := fun idx ↦ ?_
      overlap_le := fun v ↦ ?_
      covers_ball := fun v ↦ ?_ }
  · rw [coverClusterTree_depth]
    exact (coverRadius_le κ' W _).trans
      (Nat.mul_le_mul_right W (Nat.mul_le_mul_left 2 (coverPhases_le_kappa κ n)))
  · have hdeg_eq :
        (Finset.univ.filter fun idx : Fin pairs.card ↦
          v ∈ (coverClusterTree G id κ' W coins (e.symm idx).1.1 (e.symm idx).1.2).verts).card =
        coverVertexDegree G id κ' W coins v := by
      let S_v : Finset (Fin κ' × V) :=
        pairs.filter fun p ↦ v ∈ (coverClusterTree G id κ' W coins p.1 p.2).verts
      have hcard1 :
          (Finset.univ.filter fun idx : Fin pairs.card ↦
            v ∈ (coverClusterTree G id κ' W coins (e.symm idx).1.1 (e.symm idx).1.2).verts).card =
          S_v.card := by
        refine Finset.card_bij (fun idx _ ↦ (e.symm idx).1) ?_ ?_ ?_
        · intro idx hidx
          exact Finset.mem_filter.mpr ⟨(e.symm idx).2, (Finset.mem_filter.mp hidx).2⟩
        · intro a _ b _ heq
          exact e.symm.injective (Subtype.ext heq)
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp_mem, hp_v⟩
          refine ⟨e ⟨p, hp_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [hp_v]
          · simp
      rw [hcard1]
      have hS_v_eq : S_v = Finset.univ.biUnion fun i : Fin κ' ↦
          ((coverPhaseSources G κ' W coins i).filter fun s ↦
            v ∈ (coverClusterTree G id κ' W coins i s).verts).image fun s ↦ (i, s) := by
        ext ⟨i, s⟩
        simp only [S_v, pairs, coverActivePairs, Finset.mem_filter, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨j, s', hs', rfl, rfl⟩, hv⟩
          exact ⟨j, s', ⟨hs', hv⟩, rfl, rfl⟩
        · rintro ⟨j, s', ⟨hs', hv⟩, rfl, rfl⟩
          exact ⟨⟨j, s', hs', rfl, rfl⟩, hv⟩
      rw [hS_v_eq, Finset.card_biUnion]
      · rw [coverVertexDegree_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).2
      · intro i _ j _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hpi hpj
        rcases Finset.mem_image.mp hpi with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hpj with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [hdeg_eq]
    exact Nat.le_floor (coverVertexDegree_le_of_goodEvent G id hκ hn hgood v)
  · have hκ'_pos : 1 ≤ κ' := coverPhases_pos hκ hn
    have hlt : κ' - 1 < κ' := by omega
    have hlast_eq : (⟨κ' - 1, hlt⟩ : Fin κ').val + 1 = κ' := by dsimp only; omega
    have hlast : ∀ u : V, coins ⟨κ' - 1, hlt⟩ u = true :=
      coverGoodEvent_last hgood ⟨κ' - 1, hlt⟩ hlast_eq
    obtain ⟨i, s, hsS, hball⟩ := cover_covers_ball G id hκ'_pos hlast v
    have hmem : (i, s) ∈ pairs :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨s, hsS, rfl⟩⟩
    refine ⟨e ⟨(i, s), hmem⟩, ?_⟩
    simpa using hball

lemma coverFromCoins_numClusters (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    {κ W c : ℕ} (hκ : 1 ≤ κ) (hn : 2 ≤ Fintype.card V)
    (coins : Fin (coverPhases κ (Fintype.card V)) → V → Bool)
    (hgood : coins ∈ coverGoodEvent G id (coverPhases κ (Fintype.card V)) W c) :
    (coverFromCoins G id hκ hn coins hgood).numClusters =
      (coverActivePairs G (coverPhases κ (Fintype.card V)) W coins).card := by rfl

lemma coverFromCoins_cluster (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    {κ W c : ℕ} (hκ : 1 ≤ κ) (hn : 2 ≤ Fintype.card V)
    (coins : Fin (coverPhases κ (Fintype.card V)) → V → Bool)
    (hgood : coins ∈ coverGoodEvent G id (coverPhases κ (Fintype.card V)) W c)
    (idx : Fin (coverFromCoins G id hκ hn coins hgood).numClusters) :
    (coverFromCoins G id hκ hn coins hgood).cluster idx =
      coverClusterTree G id (coverPhases κ (Fintype.card V)) W coins
        (((coverActivePairs G (coverPhases κ (Fintype.card V)) W coins).equivFin.symm
          (idx.cast (coverFromCoins_numClusters G id hκ hn coins hgood))).1.1)
        (((coverActivePairs G (coverPhases κ (Fintype.card V)) W coins).equivFin.symm
          (idx.cast (coverFromCoins_numClusters G id hκ hn coins hgood))).1.2) := by
  rfl

/-- Double counting: summing cluster sizes over all phases and sources equals summing vertex
cover degrees over all vertices. -/
lemma sum_coverClusterTree_card_eq_sum_vertexDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (κ' W : ℕ) (coins : Fin κ' → V → Bool) :
    (∑ i : Fin κ', ∑ s ∈ coverPhaseSources G κ' W coins i,
      (coverClusterTree G id κ' W coins i s).verts.card) =
    ∑ v : V, coverVertexDegree G id κ' W coins v := by
  have hphase : ∀ i : Fin κ',
      (∑ s ∈ coverPhaseSources G κ' W coins i,
        (coverClusterTree G id κ' W coins i s).verts.card) =
      ∑ v : V, ((coverPhaseSources G κ' W coins i).filter fun s ↦
        v ∈ (coverClusterTree G id κ' W coins i s).verts).card := by
    intro i
    calc
      ∑ s ∈ coverPhaseSources G κ' W coins i, (coverClusterTree G id κ' W coins i s).verts.card
          = ∑ s ∈ coverPhaseSources G κ' W coins i,
              ∑ v : V, if v ∈ (coverClusterTree G id κ' W coins i s).verts then 1 else 0 := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp
      _ = ∑ v : V, ∑ s ∈ coverPhaseSources G κ' W coins i,
            if v ∈ (coverClusterTree G id κ' W coins i s).verts then 1 else 0 := Finset.sum_comm
      _ = ∑ v : V, ((coverPhaseSources G κ' W coins i).filter fun s ↦
            v ∈ (coverClusterTree G id κ' W coins i s).verts).card := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp
  simp_rw [hphase]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ (coverVertexDegree_eq G id κ' W coins v).symm

/-- **Lemma `lem:neighborhoodCover` (`main.tex:382-385`)**:
For every polynomial high-probability exponent `c : ℕ`, there exist universal constants
`C_time, C_depth, C_deg, C_msg > 0` such that `coverConstructionProtocol` is a distributed
randomized Monte Carlo algorithm in `KT1` LOCAL that runs in at most `C_time * κ^3 * W^2` rounds
and, with probability at least `1 - n ^ (-c)`, constructs a valid `(κ, W)`-sparse neighborhood
cover `C` (of depth `≤ C_depth * κ * W`, vertex overlap `≤ C_deg * κ * n^(1/κ) * log n`, matching
every node's local protocol output `CoverOutput` 1-to-1) using at most
`C_msg * n * κ * n^(1/κ) * log n * (κ * W)` messages. -/
theorem lem_neighborhoodCover (c : ℕ) :
    ∃ C_time C_depth : ℕ, ∃ C_deg C_msg : ℝ,
      0 < C_time ∧ 0 < C_depth ∧ 0 < C_deg ∧ 0 < C_msg ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hn : 2 ≤ Fintype.card V)
        {id : V → ℕ} (_hid : Function.Injective id)
        (κ W : ℕ) (_hκ : 1 ≤ κ) (_hW : 1 ≤ W),
        let n := Fintype.card V
        let κ' := coverPhases κ n
        let T := coverConstructionRounds κ' W
        T ≤ C_time * κ ^ 3 * W ^ 2 ∧
        ((coverCoinsPMF V κ' c).toOuterMeasure
          { coins : Fin κ' → V → Bool |
            let inp : V → Fin κ' → Bool := fun v i ↦ coins i v
            let out := (coverConstructionProtocol κ' W).run G id inp T
            (∃ (cov : SparseNeighborhoodCover G κ W (C_depth * κ * W)
                (Nat.floor (C_deg * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n)))
              (tagOf : Fin cov.numClusters → ℕ),
                Function.Injective tagOf ∧
                (∀ u : V, (out u).1 =
                  (Finset.univ.filter fun j ↦ u ∈ (cov.cluster j).verts).image tagOf) ∧
                (∀ (u : V) (j : Fin cov.numClusters),
                  (out u).2 (tagOf j) = (cov.cluster j).localView id u)) ∧
            (((coverConstructionProtocol κ' W).totalMessages G id inp T : ℝ) ≤
              C_msg * (n : ℝ) * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n *
                ((κ : ℝ) * (W : ℝ))) }).toReal ≥
          1 - (n : ℝ) ^ (-(c : ℝ)) := by
  have ha_pos : 0 < coverAlpha c := coverAlpha_pos c
  refine ⟨8, 2, 4 * coverAlpha c, 24 * coverAlpha c, by norm_num, by norm_num,
    by positivity, by positivity, ?_⟩
  intro V _ _ G _ hn id hid κ W hκ hW n κ' T
  refine ⟨?_, ?_⟩
  · have h1 := coverConstructionRounds_le κ' W
    have hκ'_le : κ' ≤ κ := coverPhases_le_kappa κ n
    have hpow : κ' ^ 3 ≤ κ ^ 3 := Nat.pow_le_pow_left hκ'_le 3
    calc
      T ≤ 8 * κ' ^ 3 * W ^ 2 := h1
      _ ≤ 8 * κ ^ 3 * W ^ 2 := by nlinarith
  · let E : Set (Fin κ' → V → Bool) :=
      { coins : Fin κ' → V → Bool |
        let inp : V → Fin κ' → Bool := fun v i ↦ coins i v
        let out := (coverConstructionProtocol κ' W).run G id inp T
        (∃ (cov : SparseNeighborhoodCover G κ W (2 * κ * W)
            (Nat.floor (4 * coverAlpha c * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n)))
          (tagOf : Fin cov.numClusters → ℕ),
            Function.Injective tagOf ∧
            (∀ u : V, (out u).1 =
              (Finset.univ.filter fun j ↦ u ∈ (cov.cluster j).verts).image tagOf) ∧
            (∀ (u : V) (j : Fin cov.numClusters),
              (out u).2 (tagOf j) = (cov.cluster j).localView id u)) ∧
        (((coverConstructionProtocol κ' W).totalMessages G id inp T : ℝ) ≤
          24 * coverAlpha c * (n : ℝ) * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n *
            ((κ : ℝ) * (W : ℝ))) }
    have hsub : coverGoodEvent G id κ' W c ⊆ E := by
      intro coins hgood
      have hspec := coverConstructionProtocol_spec (G := G) hid hW coins
      let cov := coverFromCoins G id hκ hn coins hgood
      let pairs := coverActivePairs G κ' W coins
      let e : pairs ≃ Fin pairs.card := pairs.equivFin
      let castIdx : Fin cov.numClusters ≃ Fin pairs.card :=
        finCongr (coverFromCoins_numClusters G id hκ hn coins hgood)
      let tagOf : Fin cov.numClusters → ℕ :=
        fun j ↦ Nat.pair (e.symm (castIdx j)).1.1.val (id (e.symm (castIdx j)).1.2)
      have hclust_eq : ∀ j : Fin cov.numClusters,
          cov.cluster j =
            coverClusterTree G id κ' W coins (e.symm (castIdx j)).1.1 (e.symm (castIdx j)).1.2 :=
        fun j ↦ coverFromCoins_cluster G id hκ hn coins hgood j
      refine ⟨⟨cov, tagOf, ?_, ?_, ?_⟩, ?_⟩
      · intro a b hab
        have hpair := Nat.pair_eq_pair.mp hab
        have h1 : (e.symm (castIdx a)).1.1 = (e.symm (castIdx b)).1.1 := Fin.ext hpair.1
        have h2 : (e.symm (castIdx a)).1.2 = (e.symm (castIdx b)).1.2 := hid hpair.2
        exact castIdx.injective (e.symm.injective (Subtype.ext (Prod.ext h1 h2)))
      · intro u
        rw [(hspec.1 u).1]
        ext tag
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_filter]
        constructor
        · rintro ⟨i, s, ⟨hsS, huC⟩, rfl⟩
          have hmem : (i, s) ∈ pairs :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨s, hsS, rfl⟩⟩
          refine ⟨castIdx.symm (e ⟨(i, s), hmem⟩), ?_, ?_⟩
          · rw [hclust_eq]
            simpa [castIdx, e] using huC
          · simp [tagOf, castIdx, e]
        · rintro ⟨j, huj, rfl⟩
          have hj_mem : (e.symm (castIdx j)).1 ∈ pairs := (e.symm (castIdx j)).2
          rcases Finset.mem_biUnion.mp hj_mem with ⟨i, _, himg⟩
          rcases Finset.mem_image.mp himg with ⟨s, hsS, heq⟩
          have h1 : (e.symm (castIdx j)).1.1 = i := (congrArg Prod.fst heq).symm
          have h2 : (e.symm (castIdx j)).1.2 = s := (congrArg Prod.snd heq).symm
          refine ⟨i, s, ⟨hsS, ?_⟩, ?_⟩
          · rw [hclust_eq, h1, h2] at huj
            exact huj
          · dsimp only [tagOf]
            rw [h1, h2]
      · intro u j
        have hj_mem : (e.symm (castIdx j)).1 ∈ pairs := (e.symm (castIdx j)).2
        rcases Finset.mem_biUnion.mp hj_mem with ⟨i, _, himg⟩
        rcases Finset.mem_image.mp himg with ⟨s, hsS, heq⟩
        have h1 : (e.symm (castIdx j)).1.1 = i := (congrArg Prod.fst heq).symm
        have h2 : (e.symm (castIdx j)).1.2 = s := (congrArg Prod.snd heq).symm
        rw [hclust_eq]
        dsimp only [tagOf]
        rw [h1, h2]
        exact (hspec.1 u).2 i s hsS
      · have hmsg_nat :
            (coverConstructionProtocol κ' W).totalMessages G id (fun v i ↦ coins i v) T ≤
              6 * κ * W * ∑ v : V, coverVertexDegree G id κ' W coins v := by
          refine hspec.2.trans ?_
          rw [← sum_coverClusterTree_card_eq_sum_vertexDegree G id κ' W coins, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have hrad : coverRadius κ' W i.val ≤ 2 * κ * W :=
            (coverRadius_le κ' W i.val).trans
              (Nat.mul_le_mul_right W (Nat.mul_le_mul_left 2 (coverPhases_le_kappa κ n)))
          have hκW : 1 ≤ κ * W := Nat.mul_pos (by omega) (by omega)
          have h2r : 2 * (coverRadius κ' W i.val + 1) ≤ 6 * κ * W := by nlinarith
          have : 2 * (coverClusterTree G id κ' W coins i s).verts.card *
              (coverRadius κ' W i.val + 1) =
              2 * (coverRadius κ' W i.val + 1) *
                (coverClusterTree G id κ' W coins i s).verts.card := by ring
          rw [this]
          exact Nat.mul_le_mul_right _ h2r
        have hmsg_real :
            ((coverConstructionProtocol κ' W).totalMessages G id (fun v i ↦ coins i v) T : ℝ) ≤
              6 * (κ : ℝ) * (W : ℝ) * ∑ v : V, (coverVertexDegree G id κ' W coins v : ℝ) := by
          exact_mod_cast hmsg_nat
        have hsum_deg :
            (∑ v : V, (coverVertexDegree G id κ' W coins v : ℝ)) ≤
              (n : ℝ) * (4 * coverAlpha c * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n) := by
          calc
            ∑ v : V, (coverVertexDegree G id κ' W coins v : ℝ)
                ≤ ∑ _v : V, (4 * coverAlpha c * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n) :=
                  Finset.sum_le_sum fun v _ ↦ coverVertexDegree_le_of_goodEvent G id hκ hn hgood v
            _ = (n : ℝ) * (4 * coverAlpha c * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc
          ((coverConstructionProtocol κ' W).totalMessages G id (fun v i ↦ coins i v) T : ℝ)
              ≤ 6 * (κ : ℝ) * (W : ℝ) * ∑ v : V, (coverVertexDegree G id κ' W coins v : ℝ) :=
                hmsg_real
          _ ≤ 6 * (κ : ℝ) * (W : ℝ) *
                ((n : ℝ) * (4 * coverAlpha c * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n)) :=
                mul_le_mul_of_nonneg_left hsum_deg (by positivity)
          _ = 24 * coverAlpha c * (n : ℝ) * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n *
                ((κ : ℝ) * (W : ℝ)) := by ring
    have hfail : ((coverCoinsPMF V κ' c).toOuterMeasure Eᶜ).toReal ≤ (n : ℝ) ^ (-(c : ℝ)) :=
      (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((coverCoinsPMF V κ' c).toOuterMeasure.mono (Set.compl_subset_compl.mpr hsub))).trans
        (cover_whp_goodEvent G id hn (coverPhases_le_n κ n))
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (coverCoinsPMF V κ' c) E
    linarith

end CoverConstructionProofs

end CoverConstruction

end Papers.arxiv_2411_07011
