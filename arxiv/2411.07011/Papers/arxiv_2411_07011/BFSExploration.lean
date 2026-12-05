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

public import Papers.arxiv_2411_07011.ClusterPrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Outside Communication & Naive BFS Exploration (`main.tex:327-350`)

This module formalizes Proposition `prop:outsideCommunication` (`main.tex:331-334`) and
Proposition `prop:BFSExploration` (`main.tex:341-344`) of `arXiv:2411.07011`:

1. **Proposition 2 (`prop:outsideCommunication`, `main.tex:331-334`)**:
   - `augmentedTreeProtocol d`: computes the lexicographically-first augmented cluster tree
     `τ.augment id` (spanning `C ∪ B`) in `2 * d + 1` rounds (`≤ 3 * d` for `d ≥ 1`) using at most
     `2 * |C| + |B|` messages, and supports broadcast/convergecast over `C ∪ B` in `d + 1` rounds
     and `|C| + |B|` messages.
2. **Proposition 3 (`prop:BFSExploration`, `main.tex:341-344`)**:
   - `bfsExplorationProtocol h`: builds the exact `h`-hop BFS cluster tree
     `bfsClusterTree H id r h` (on `G` or on any induced active subgraph `H = restrictGraph G A`)
     in `h ^ 2` rounds and at most `2 * |C| * h` messages (`O(h^2)` rounds, `O(|C| · h)` messages).
   - `bfsExplorationProtocol_isPassive`: passivity on `(ClusterTreeLocal.outside, mask)` enabling
     concurrent multiplexing via `KT1Protocol.multiplex`.

## Main definitions

- `Papers.arxiv_2411_07011.computeLexMinOutgoing`
- `Papers.arxiv_2411_07011.augmentedTreeProtocol`
- `Papers.arxiv_2411_07011.bfsClusterTree`
- `Papers.arxiv_2411_07011.bfsExplorationProtocol`

## Main results

- `Papers.arxiv_2411_07011.augmentedTreeProtocol_spec`
- `Papers.arxiv_2411_07011.prop_outsideCommunication`
- `Papers.arxiv_2411_07011.bfsClusterTree_verts_and_level`
- `Papers.arxiv_2411_07011.bfsExplorationProtocol_spec`
- `Papers.arxiv_2411_07011.prop_bfsExploration`
- `Papers.arxiv_2411_07011.bfsExplorationProtocol_isPassive`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

/-! ### Proposition 2: Outside Communication & Augmented Cluster Tree -/

section OutsideCommunication

/-- Given the convergecast table `tbl : Finset (ℕ × Finset ℕ)` of `(uId, activeNbrs uId)` over a
cluster `C`, compute the lexicographically-first minimal outgoing edge set `minOutgoing`: a finset
of `(parentId, childId)` pairs linking each outer boundary vertex ID `wId` to its minimum-ID
adjacent cluster vertex ID `uId` (`main.tex:329`). -/
def computeLexMinOutgoing (tbl : Finset (ℕ × Finset ℕ)) : Finset (ℕ × ℕ) :=
  let clusterIds : Finset ℕ := tbl.image Prod.fst
  let boundaryIds : Finset ℕ := (tbl.biUnion Prod.snd) \ clusterIds
  boundaryIds.filterMap (fun wId ↦
    let cands : Finset ℕ := (tbl.filter fun e ↦ wId ∈ e.2).image Prod.fst
    if h : cands.Nonempty then some (cands.min' h, wId) else none)
    (by
      intro a b c ha hb
      simp only [Option.mem_def] at ha hb
      split_ifs at ha with h1
      split_ifs at hb with h2
      exact congrArg Prod.snd (Option.some.inj (ha.trans hb.symm)))

/-- Input to `augmentedTreeProtocol d`: a node's local cluster-tree view together with an optional
restricted set of active neighbor IDs (`none` uses the full `KT1` neighborhood `nbrIds`;
`some mask` restricts to `nbrIds ∩ mask`, used for induced-subgraph explorations). -/
abbrev AugmentInput := ClusterTreeLocal × Option (Finset ℕ)

/-- Stage 1 of `augmentedTreeProtocol d`: convergecast `(myId, activeNbrIds)` over the cluster
tree of depth `≤ d`, preserving each node's `ClusterTreeLocal` and `Option (Finset ℕ)` mask. -/
def augmentStage1 :
    KT1Protocol AugmentInput
      (ClusterTreeLocal × Option (Finset ℕ) × ConvergecastState (Finset ℕ))
      (Finset (ℕ × Finset ℕ))
      (ClusterTreeLocal × Option (Finset ℕ) × Option (Finset (ℕ × ℕ))) where
  init myId nbrs x :=
    let activeNbrs := match x.2 with
      | none => nbrs
      | some mask => nbrs ∩ mask
    (x.1, x.2, (clusterConvergecastProtocol (Finset ℕ)).init myId nbrs (x.1, activeNbrs))
  send r s dst := (clusterConvergecastProtocol (Finset ℕ)).send r s.2.2 dst
  recv r s ms := (s.1, s.2.1, (clusterConvergecastProtocol (Finset ℕ)).recv r s.2.2 ms)
  output s :=
    let tbl := (clusterConvergecastProtocol (Finset ℕ)).output s.2.2
    (s.1, s.2.1, if s.1.inCluster && s.1.isRoot then some (computeLexMinOutgoing tbl) else none)

theorem augmentStage1_init (myId : ℕ) (nbrs : Finset ℕ) (x : AugmentInput) :
    augmentStage1.init myId nbrs x =
      let activeNbrs := match x.2 with
        | none => nbrs
        | some mask => nbrs ∩ mask
      (x.1, x.2, (clusterConvergecastProtocol (Finset ℕ)).init myId nbrs (x.1, activeNbrs)) := by
  rfl

theorem augmentStage1_send (r : ℕ)
    (s : ClusterTreeLocal × Option (Finset ℕ) × ConvergecastState (Finset ℕ)) (dst : ℕ) :
    augmentStage1.send r s dst = (clusterConvergecastProtocol (Finset ℕ)).send r s.2.2 dst := by
  rfl

theorem augmentStage1_recv (r : ℕ)
    (s : ClusterTreeLocal × Option (Finset ℕ) × ConvergecastState (Finset ℕ))
    (ms : Multiset (ℕ × Finset (ℕ × Finset ℕ))) :
    augmentStage1.recv r s ms =
      (s.1, s.2.1, (clusterConvergecastProtocol (Finset ℕ)).recv r s.2.2 ms) := by
  rfl

theorem augmentStage1_output
    (s : ClusterTreeLocal × Option (Finset ℕ) × ConvergecastState (Finset ℕ)) :
    augmentStage1.output s =
      let tbl := (clusterConvergecastProtocol (Finset ℕ)).output s.2.2
      (s.1, s.2.1,
        if s.1.inCluster && s.1.isRoot then some (computeLexMinOutgoing tbl) else none) := by
  rfl

/-- Stage 2 of `augmentedTreeProtocol d`: broadcast `minOutgoing` from the root over `C`, keeping
each node's `ClusterTreeLocal` and `Option (Finset ℕ)`. -/
noncomputable def augmentStage2 :
    KT1Protocol (ClusterTreeLocal × Option (Finset ℕ) × Option (Finset (ℕ × ℕ)))
      (ClusterTreeLocal × Option (Finset ℕ) × BroadcastState (Finset (ℕ × ℕ)))
      (Finset (ℕ × ℕ))
      (ClusterTreeLocal × Option (Finset ℕ) × Option (Finset (ℕ × ℕ))) where
  init myId nbrs x :=
    (x.1, x.2.1, (clusterBroadcastProtocol (Finset (ℕ × ℕ))).init myId nbrs (x.1, x.2.2))
  send r s dst := (clusterBroadcastProtocol (Finset (ℕ × ℕ))).send r s.2.2 dst
  recv r s ms := (s.1, s.2.1, (clusterBroadcastProtocol (Finset (ℕ × ℕ))).recv r s.2.2 ms)
  output s := (s.1, s.2.1, (clusterBroadcastProtocol (Finset (ℕ × ℕ))).output s.2.2)

theorem augmentStage2_init (myId : ℕ) (nbrs : Finset ℕ)
    (x : ClusterTreeLocal × Option (Finset ℕ) × Option (Finset (ℕ × ℕ))) :
    augmentStage2.init myId nbrs x =
      (x.1, x.2.1,
        (clusterBroadcastProtocol (Finset (ℕ × ℕ))).init myId nbrs (x.1, x.2.2)) := by
  rfl

theorem augmentStage2_send (r : ℕ)
    (s : ClusterTreeLocal × Option (Finset ℕ) × BroadcastState (Finset (ℕ × ℕ))) (dst : ℕ) :
    augmentStage2.send r s dst = (clusterBroadcastProtocol (Finset (ℕ × ℕ))).send r s.2.2 dst := by
  rfl

theorem augmentStage2_recv (r : ℕ)
    (s : ClusterTreeLocal × Option (Finset ℕ) × BroadcastState (Finset (ℕ × ℕ)))
    (ms : Multiset (ℕ × Finset (ℕ × ℕ))) :
    augmentStage2.recv r s ms =
      (s.1, s.2.1, (clusterBroadcastProtocol (Finset (ℕ × ℕ))).recv r s.2.2 ms) := by
  rfl

theorem augmentStage2_output
    (s : ClusterTreeLocal × Option (Finset ℕ) × BroadcastState (Finset (ℕ × ℕ))) :
    augmentStage2.output s =
      (s.1, s.2.1, (clusterBroadcastProtocol (Finset (ℕ × ℕ))).output s.2.2) := by
  rfl

/-- Stage 3 of `augmentedTreeProtocol d`: 1-round notification of outer boundary nodes, preserving
each node's `Option (Finset ℕ)` active-neighbor mask. -/
noncomputable def augmentStage3 :
    KT1Protocol (ClusterTreeLocal × Option (Finset ℕ) × Option (Finset (ℕ × ℕ)))
      (ℕ × ClusterTreeLocal × Option (Finset ℕ) × Option (Finset (ℕ × ℕ)))
      Unit
      AugmentInput where
  init myId _ x := (myId, x.1, x.2.1, x.2.2)
  send r s dst :=
    if r = 0 && s.2.1.inCluster then
      match s.2.2.2 with
      | some edges => if (s.1, dst) ∈ edges then some () else none
      | none => none
    else none
  recv r s ms :=
    if r = 0 then
      if s.2.1.inCluster then
        let newChildren : Finset ℕ :=
          match s.2.2.2 with
          | some edges => (edges.filter fun e ↦ e.1 = s.1).image Prod.snd
          | none => ∅
        (s.1, { s.2.1 with childIds := s.2.1.childIds ∪ newChildren }, s.2.2.1, s.2.2.2)
      else
        match (ms.map Prod.fst).toList.head? with
        | some pId =>
            (s.1, { inCluster := true, isRoot := false, parentId := some pId, childIds := ∅ },
              s.2.2.1, none)
        | none => s
    else s
  output s := (s.2.1, s.2.2.1)

theorem augmentStage3_init (myId : ℕ) (nbrs : Finset ℕ)
    (x : ClusterTreeLocal × Option (Finset ℕ) × Option (Finset (ℕ × ℕ))) :
    augmentStage3.init myId nbrs x = (myId, x.1, x.2.1, x.2.2) := by rfl

theorem augmentStage3_send (r : ℕ)
    (s : ℕ × ClusterTreeLocal × Option (Finset ℕ) × Option (Finset (ℕ × ℕ))) (dst : ℕ) :
    augmentStage3.send r s dst =
      if r = 0 && s.2.1.inCluster then
        match s.2.2.2 with
        | some edges => if (s.1, dst) ∈ edges then some () else none
        | none => none
      else none := by rfl

theorem augmentStage3_recv (r : ℕ)
    (s : ℕ × ClusterTreeLocal × Option (Finset ℕ) × Option (Finset (ℕ × ℕ)))
    (ms : Multiset (ℕ × Unit)) :
    augmentStage3.recv r s ms =
      if r = 0 then
        if s.2.1.inCluster then
          let newChildren : Finset ℕ :=
            match s.2.2.2 with
            | some edges => (edges.filter fun e ↦ e.1 = s.1).image Prod.snd
            | none => ∅
          (s.1, { s.2.1 with childIds := s.2.1.childIds ∪ newChildren }, s.2.2.1, s.2.2.2)
        else
          match (ms.map Prod.fst).toList.head? with
          | some pId =>
              (s.1, { inCluster := true, isRoot := false, parentId := some pId, childIds := ∅ },
                s.2.2.1, none)
          | none => s
      else s := by rfl

theorem augmentStage3_output
    (s : ℕ × ClusterTreeLocal × Option (Finset ℕ) × Option (Finset (ℕ × ℕ))) :
    augmentStage3.output s = (s.2.1, s.2.2.1) := by rfl

/-- The `KT1` LOCAL protocol computing the augmented cluster tree `τ.augment id` over `C ∪ B` in
`2 * d + 1` rounds (`main.tex:328-334`). -/
noncomputable def augmentedTreeProtocol (d : ℕ) :=
  (augmentStage1.seq d augmentStage2).seq (d + d) augmentStage3

section OutsideProofs

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact characterization of `computeLexMinOutgoing` on the convergecast table of `τ` in an
induced subgraph `H ≤ G` (where every `u ∈ τ.verts` reports `H.neighborFinset u`). -/
lemma computeLexMinOutgoing_spec {H : SimpleGraph V} [DecidableRel H.Adj]
    (τ : ClusterTree H) {id : V → ℕ} (hid : Function.Injective id) :
    let tbl := τ.verts.image (fun v ↦ (id v, (H.neighborFinset v).image id))
    ∀ a b : ℕ, (a, b) ∈ computeLexMinOutgoing tbl ↔
      ∃ w ∈ τ.outerBoundary, id w = b ∧ (τ.lexFirstParent id w).map id = some a := by
  intro tbl a b
  have hcluster : tbl.image Prod.fst = τ.verts.image id := by
    ext k
    simp only [tbl, Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨_, _, ⟨v, hv, heq⟩, rfl⟩
      simp only [Prod.mk.injEq] at heq
      exact ⟨v, hv, heq.1⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨id v, (H.neighborFinset v).image id, ⟨v, hv, rfl⟩, rfl⟩
  have hboundary : (tbl.biUnion Prod.snd) \ (tbl.image Prod.fst) = τ.outerBoundary.image id := by
    rw [hcluster]
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, tbl, Finset.mem_image, Prod.exists,
      ClusterTree.mem_outerBoundary_iff]
    constructor
    · rintro ⟨⟨_, _, ⟨u, hu, heq⟩, hk⟩, hnotC⟩
      simp only [Prod.mk.injEq] at heq
      rw [← heq.2] at hk
      rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
      refine ⟨w, ⟨fun hwC ↦ hnotC ⟨w, hwC, rfl⟩, u, hu,
        (SimpleGraph.mem_neighborFinset H u w).mp hw⟩, rfl⟩
    · rintro ⟨w, ⟨hwNotC, u, hu, hadj⟩, rfl⟩
      refine ⟨⟨id u, (H.neighborFinset u).image id, ⟨u, hu, rfl⟩,
        Finset.mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset H u w).mpr hadj, rfl⟩⟩, ?_⟩
      rintro ⟨v, hvC, heq⟩
      cases hid heq
      exact hwNotC hvC
  unfold computeLexMinOutgoing
  dsimp only
  rw [Finset.mem_filterMap, hboundary]
  constructor
  · rintro ⟨wId, hwId_mem, hopt⟩
    rcases Finset.mem_image.mp hwId_mem with ⟨w, hwB, rfl⟩
    split_ifs at hopt with hne
    rcases Prod.mk.inj (Option.some.inj hopt) with ⟨ha_eq, hba⟩
    refine ⟨w, hwB, hba, ?_⟩
    obtain ⟨p, hp_mem, hp_eq, hp_adj, hp_min⟩ := τ.lexFirstParent_spec id hwB
    rw [hp_eq, Option.map_some]
    congr 1
    have hp_in_cands : id p ∈ (tbl.filter fun e ↦ id w ∈ e.2).image Prod.fst :=
      Finset.mem_image.mpr ⟨(id p, (H.neighborFinset p).image id),
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩,
          Finset.mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset H p w).mpr hp_adj, rfl⟩⟩, rfl⟩
    have hmin_mem := Finset.min'_mem _ hne
    rcases Finset.mem_image.mp hmin_mem with ⟨⟨uId, nbrs⟩, he, heq_u⟩
    rcases Finset.mem_filter.mp he with ⟨he_tbl, hw_in_nbrs⟩
    rcases Finset.mem_image.mp he_tbl with ⟨u, hu_v, heq_pair⟩
    simp only [Prod.mk.injEq] at heq_pair
    rcases heq_pair with ⟨rfl, rfl⟩
    rcases Finset.mem_image.mp hw_in_nbrs with ⟨w', hw'_nbr, hw'_eq⟩
    have hw_eq : w' = w := hid hw'_eq
    subst hw_eq
    have hle1 : id p ≤ a := by
      rw [← ha_eq, ← heq_u]
      exact hp_min u hu_v ((SimpleGraph.mem_neighborFinset H u w').mp hw'_nbr)
    have hle2 : a ≤ id p := ha_eq ▸ Finset.min'_le _ _ hp_in_cands
    omega
  · rintro ⟨w, hwB, rfl, hpar⟩
    refine ⟨id w, Finset.mem_image.mpr ⟨w, hwB, rfl⟩, ?_⟩
    obtain ⟨p, hp_mem, hp_eq, hp_adj, hp_min⟩ := τ.lexFirstParent_spec id hwB
    rw [hp_eq, Option.map_some] at hpar
    have hap : id p = a := Option.some.inj hpar
    have hp_in_cands : id p ∈ (tbl.filter fun e ↦ id w ∈ e.2).image Prod.fst :=
      Finset.mem_image.mpr ⟨(id p, (H.neighborFinset p).image id),
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩,
          Finset.mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset H p w).mpr hp_adj, rfl⟩⟩, rfl⟩
    have hne : ((tbl.filter fun e ↦ id w ∈ e.2).image Prod.fst).Nonempty := ⟨id p, hp_in_cands⟩
    simp only [hne, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, and_true]
    rw [← hap]
    apply le_antisymm
    · exact Finset.min'_le _ _ hp_in_cands
    · have hmin_mem := Finset.min'_mem _ hne
      rcases Finset.mem_image.mp hmin_mem with ⟨⟨uId, nbrs⟩, he, heq_u⟩
      rcases Finset.mem_filter.mp he with ⟨he_tbl, hw_in_nbrs⟩
      rcases Finset.mem_image.mp he_tbl with ⟨u, hu_v, heq_pair⟩
      simp only [Prod.mk.injEq] at heq_pair
      rcases heq_pair with ⟨rfl, rfl⟩
      rcases Finset.mem_image.mp hw_in_nbrs with ⟨w', hw'_nbr, hw'_eq⟩
      have hw_eq : w' = w := hid hw'_eq
      subst hw_eq
      rw [← heq_u]
      exact hp_min u hu_v ((SimpleGraph.mem_neighborFinset H u w').mp hw'_nbr)

omit [DecidableEq V] in
private theorem augmentStage1_state (id : V → ℕ) (x : V → AugmentInput) (r : ℕ) (u : V) :
    let actNbr : V → Finset ℕ := fun v ↦ match (x v).2 with
      | none => KT1Protocol.neighborIds G id v
      | some mask => KT1Protocol.neighborIds G id v ∩ mask
    augmentStage1.state G id x r u =
      ((x u).1, (x u).2,
        (clusterConvergecastProtocol (Finset ℕ)).state G id (fun v ↦ ((x v).1, actNbr v)) r u) := by
  intro actNbr
  induction r generalizing u with
  | zero =>
    rw [KT1Protocol.state_zero, KT1Protocol.state_zero]
    rfl
  | succ r ih =>
    rw [KT1Protocol.state_succ, KT1Protocol.state_succ, funext ih, augmentStage1_recv]
    have hinbox : augmentStage1.inbox G id r
        (fun w ↦ ((x w).1, (x w).2, (clusterConvergecastProtocol (Finset ℕ)).state G id
          (fun v ↦ ((x v).1, actNbr v)) r w)) u =
        (clusterConvergecastProtocol (Finset ℕ)).inbox G id r
          ((clusterConvergecastProtocol (Finset ℕ)).state G id (fun v ↦ ((x v).1, actNbr v)) r)
          u := by
      simp only [KT1Protocol.inbox_eq, augmentStage1_send]
    rw [hinbox]

omit [DecidableEq V] in
private theorem augmentStage1_roundMessages (id : V → ℕ) (x : V → AugmentInput) (r : ℕ) :
    let actNbr : V → Finset ℕ := fun v ↦ match (x v).2 with
      | none => KT1Protocol.neighborIds G id v
      | some mask => KT1Protocol.neighborIds G id v ∩ mask
    augmentStage1.roundMessages G id x r =
      (clusterConvergecastProtocol (Finset ℕ)).roundMessages G id
        (fun v ↦ ((x v).1, actNbr v)) r := by
  intro actNbr
  simp only [KT1Protocol.roundMessages_eq]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1; ext w
  rw [Finset.mem_filter, Finset.mem_filter, augmentStage1_state]
  rfl

omit [DecidableEq V] in
private theorem augmentStage2_state (id : V → ℕ)
    (x : V → ClusterTreeLocal × Option (Finset ℕ) × Option (Finset (ℕ × ℕ))) (r : ℕ) (u : V) :
    augmentStage2.state G id x r u =
      ((x u).1, (x u).2.1,
        (clusterBroadcastProtocol (Finset (ℕ × ℕ))).state G id
          (fun v ↦ ((x v).1, (x v).2.2)) r u) := by
  induction r generalizing u with
  | zero =>
    rw [KT1Protocol.state_zero, KT1Protocol.state_zero]
    rfl
  | succ r ih =>
    rw [KT1Protocol.state_succ, KT1Protocol.state_succ, funext ih, augmentStage2_recv]
    have hinbox : augmentStage2.inbox G id r
        (fun w ↦ ((x w).1, (x w).2.1, (clusterBroadcastProtocol (Finset (ℕ × ℕ))).state G id
          (fun v ↦ ((x v).1, (x v).2.2)) r w)) u =
        (clusterBroadcastProtocol (Finset (ℕ × ℕ))).inbox G id r
          ((clusterBroadcastProtocol (Finset (ℕ × ℕ))).state G id (fun v ↦ ((x v).1, (x v).2.2)) r)
          u := by
      simp only [KT1Protocol.inbox_eq, augmentStage2_send]
    rw [hinbox]

omit [DecidableEq V] in
private theorem augmentStage2_roundMessages (id : V → ℕ)
    (x : V → ClusterTreeLocal × Option (Finset ℕ) × Option (Finset (ℕ × ℕ))) (r : ℕ) :
    augmentStage2.roundMessages G id x r =
      (clusterBroadcastProtocol (Finset (ℕ × ℕ))).roundMessages G id
        (fun v ↦ ((x v).1, (x v).2.2)) r := by
  simp only [KT1Protocol.roundMessages_eq]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1; ext w
  rw [Finset.mem_filter, Finset.mem_filter, augmentStage2_state]
  rfl

/-- General correctness and complexity of `augmentedTreeProtocol d` on an active subgraph
`H = restrictGraph G A` (taking `A = Finset.univ` and `mask = none` gives the full graph `G`). -/
theorem augmentedTreeProtocol_spec {A : Finset V} (τ : ClusterTree (restrictGraph G A))
    {id : V → ℕ} (hid : Function.Injective id)
    {d : ℕ} (hd : τ.depth ≤ d)
    (mask : V → Option (Finset ℕ))
    (hmask : ∀ v ∈ τ.verts, match mask v with
      | none => (G.neighborFinset v).image id = ((restrictGraph G A).neighborFinset v).image id
      | some m => (G.neighborFinset v).image id ∩ m =
          ((restrictGraph G A).neighborFinset v).image id) :
    let inp : V → AugmentInput := fun v ↦ (τ.localView id v, mask v)
    (∀ u : V, (augmentedTreeProtocol d).run G id inp (2 * d + 1) u =
        ((τ.augment id).localView id u, mask u)) ∧
    (augmentedTreeProtocol d).totalMessages G id inp (2 * d + 1) ≤
      2 * τ.verts.card + τ.outerBoundary.card := by
  intro inp
  let H := restrictGraph G A
  let τG : ClusterTree G := τ.liftOfLe (restrictGraph_le G A)
  have hτG_depth : τG.depth ≤ d := by simpa [τG] using hd
  have hτG_verts : τG.verts = τ.verts := ClusterTree.liftOfLe_verts _ _
  have hτG_root : τG.root = τ.root := ClusterTree.liftOfLe_root _ _
  have hτG_lv : ∀ v, τG.localView id v = τ.localView id v :=
    fun v ↦ τ.localView_liftOfLe (restrictGraph_le G A) id v
  let actNbr : V → Finset ℕ := fun v ↦ match mask v with
    | none => KT1Protocol.neighborIds G id v
    | some m => KT1Protocol.neighborIds G id v ∩ m
  have hactNbr_eq : ∀ v ∈ τ.verts, actNbr v = (H.neighborFinset v).image id := by
    intro v hv
    have hm := hmask v hv
    simp only [actNbr, KT1Protocol.neighborIds_eq]
    cases hmv : mask v with
    | none => simpa [hmv] using hm
    | some m => simpa [hmv] using hm
  let edges : Finset (ℕ × ℕ) :=
    computeLexMinOutgoing (τ.verts.image fun v ↦ (id v, (H.neighborFinset v).image id))
  have hstage1_out : ∀ v, augmentStage1.run G id inp d v =
      (τ.localView id v, mask v, if v = τ.root then some edges else none) := by
    intro v
    rw [KT1Protocol.run_eq, augmentStage1_state]
    simp only [augmentStage1_output, inp]
    by_cases hvr : v = τ.root
    · subst hvr
      have hconv := clusterConvergecast_run τG hid actNbr hτG_depth
      have hroot_mem : τ.root ∈ τ.verts := τ.root_mem
      have htbl_eq : τ.verts.image (fun u ↦ (id u, actNbr u)) =
          τ.verts.image (fun u ↦ (id u, (H.neighborFinset u).image id)) :=
        Finset.image_congr fun u hu ↦ by rw [hactNbr_eq u hu]
      simp only [KT1Protocol.run_eq, hτG_lv, hτG_root, hτG_verts] at hconv
      simp only [ClusterTree.localView_inCluster, ClusterTree.localView_isRoot, hroot_mem,
        decide_true, Bool.and_self, ↓reduceIte]
      change (τ.localView id τ.root, mask τ.root,
          some (computeLexMinOutgoing ((clusterConvergecastProtocol (Finset ℕ)).output
            ((clusterConvergecastProtocol (Finset ℕ)).state G id
              (fun v ↦ (τ.localView id v, actNbr v)) d τ.root)))) =
        (τ.localView id τ.root, mask τ.root, some edges)
      rw [hconv, htbl_eq]
    · simp [hvr]
  have hstage1_msg : augmentStage1.totalMessages G id inp d ≤ τ.verts.card - 1 := by
    rw [KT1Protocol.totalMessages_eq]
    have hrm : ∀ r, augmentStage1.roundMessages G id inp r =
        (clusterConvergecastProtocol (Finset ℕ)).roundMessages G id
          (fun v ↦ (τG.localView id v, actNbr v)) r := fun r ↦ by
      have h := augmentStage1_roundMessages (G := G) id inp r
      simpa [inp, actNbr, hτG_lv] using h
    simp_rw [hrm]
    rw [← KT1Protocol.totalMessages_eq, ← hτG_verts]
    exact clusterConvergecast_totalMessages_le τG hid actNbr d
  have hstage2_out : ∀ v ∈ τ.verts,
      augmentStage2.run G id (augmentStage1.run G id inp d) d v =
        (τ.localView id v, mask v, some edges) := by
    intro v hv
    rw [KT1Protocol.run_eq, augmentStage2_state]
    simp only [augmentStage2_output, hstage1_out]
    have hbcast := clusterBroadcast_run τG hid edges
      (fun w ↦ if w = τ.root then some edges else none) (by simp [hτG_root]) hτG_depth
      (hτG_verts.symm ▸ hv)
    rw [KT1Protocol.run_eq] at hbcast
    simpa [hτG_lv] using hbcast
  have hstage2_out_out : ∀ v, v ∉ τ.verts →
      augmentStage2.run G id (augmentStage1.run G id inp d) d v =
        (τ.localView id v, mask v, none) := by
    intro v hv
    rw [KT1Protocol.run_eq, augmentStage2_state]
    simp only [augmentStage2_output, hstage1_out]
    have hout := broadcast_state_outside τG id (fun w ↦ if w = τ.root then some edges else none)
      d (hτG_verts.symm ▸ hv)
    simpa [hτG_lv, clusterBroadcastProtocol_output] using congrArg BroadcastState.val hout
  have hstage2_msg :
      augmentStage2.totalMessages G id (augmentStage1.run G id inp d) d ≤ τ.verts.card - 1 := by
    rw [KT1Protocol.totalMessages_eq]
    have hrm : ∀ r, augmentStage2.roundMessages G id (augmentStage1.run G id inp d) r =
        (clusterBroadcastProtocol (Finset (ℕ × ℕ))).roundMessages G id
          (fun v ↦ (τG.localView id v, if v = τ.root then some edges else none)) r := fun r ↦ by
      rw [augmentStage2_roundMessages]
      congr 1; funext v; simp only [hstage1_out, hτG_lv]
    simp_rw [hrm]
    rw [← KT1Protocol.totalMessages_eq, ← hτG_verts]
    exact clusterBroadcast_totalMessages_le τG hid edges
      (fun w ↦ if w = τ.root then some edges else none) (by simp [hτG_root]) d
  let out2 := (augmentStage1.seq d augmentStage2).run G id inp (d + d)
  have hout2_eq : ∀ v, out2 v = augmentStage2.run G id (augmentStage1.run G id inp d) d v :=
    fun v ↦ KT1Protocol.seq_run augmentStage1 d augmentStage2 G id inp d v
  have hedges_spec := computeLexMinOutgoing_spec τ hid
  have hstage3_out : ∀ u, augmentStage3.run G id out2 1 u =
      ((τ.augment id).localView id u, mask u) := by
    intro u
    rw [KT1Protocol.run_eq, KT1Protocol.state_succ, KT1Protocol.state_zero]
    by_cases huC : u ∈ τ.verts
    · have hout2_u : out2 u = (τ.localView id u, mask u, some edges) := by
        rw [hout2_eq, hstage2_out u huC]
      simp only [augmentStage3_output, augmentStage3_recv, augmentStage3_init, hout2_u,
        ClusterTree.localView_inCluster, huC, decide_true, ↓reduceIte, Prod.mk.injEq, and_true]
      ext
      · simp [huC]
      · simp
      · simp [ClusterTree.augment_parent, huC]
      · simp only [ClusterTree.localView_childIds, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, Prod.exists, ClusterTree.mem_children_iff, ClusterTree.augment_verts,
          ClusterTree.augment_parent]
        constructor
        · rintro (⟨c, ⟨hcC, hcPar⟩, rfl⟩ | ⟨a, b, ⟨hab, ha_eq⟩, rfl⟩)
          · exact ⟨c, ⟨Or.inl hcC, by simp [hcC, hcPar]⟩, rfl⟩
          · rw [ha_eq] at hab
            obtain ⟨w, hwB, rfl, hlex⟩ := (hedges_spec (id u) b).mp hab
            have hwNotC : w ∉ τ.verts := ((τ.mem_outerBoundary_iff w).mp hwB).1
            obtain ⟨p, _, hp_eq, _, _⟩ := τ.lexFirstParent_spec id hwB
            rw [hp_eq, Option.map_some] at hlex
            cases hid (Option.some.inj hlex)
            exact ⟨w, ⟨Or.inr hwB, by simp [hwNotC, hwB, hp_eq]⟩, rfl⟩
        · rintro ⟨w, ⟨hwU, hwPar⟩, rfl⟩
          rcases hwU with hwC | hwB
          · simp only [hwC, ↓reduceIte] at hwPar
            exact Or.inl ⟨w, ⟨hwC, hwPar⟩, rfl⟩
          · have hwNotC : w ∉ τ.verts := ((τ.mem_outerBoundary_iff w).mp hwB).1
            simp only [hwNotC, ↓reduceIte, hwB] at hwPar
            refine Or.inr ⟨id u, id w, ⟨?_, rfl⟩, rfl⟩
            exact (hedges_spec (id u) (id w)).mpr ⟨w, hwB, rfl, by simp [hwPar]⟩
    · have hout2_u : out2 u = (τ.localView id u, mask u, none) := by
        rw [hout2_eq, hstage2_out_out u huC]
      have hinbox_map :
          ((augmentStage3.inbox G id 0 (augmentStage3.state G id out2 0) u).map Prod.fst) =
          if u ∈ τ.outerBoundary then
            match (τ.lexFirstParent id u).map id with
            | some pId => {pId}
            | none => 0
          else 0 := by
        by_cases huB : u ∈ τ.outerBoundary
        · obtain ⟨p, hp_mem, hp_eq, hp_adj, _⟩ := τ.lexFirstParent_spec id huB
          have hp_adjG : G.Adj u p := (restrictGraph_le G A hp_adj).symm
          have hmem_iff : ∀ k, k ∈ (augmentStage3.inbox G id 0
              (augmentStage3.state G id out2 0) u).map Prod.fst ↔ k = id p := by
            intro k
            simp only [Multiset.mem_map, Prod.exists]
            constructor
            · rintro ⟨k', ⟨⟩, hin, rfl⟩
              rw [KT1Protocol.mem_inbox_iff] at hin
              rcases hin with ⟨w, _, rfl, hsend⟩
              rw [KT1Protocol.state_zero] at hsend
              by_cases hwC : w ∈ τ.verts
              · have hout2_w : out2 w = (τ.localView id w, mask w, some edges) := by
                  rw [hout2_eq, hstage2_out w hwC]
                simp only [augmentStage3_send, augmentStage3_init, hout2_w,
                  ClusterTree.localView_inCluster, hwC, decide_true, Bool.and_self,
                  ↓reduceIte] at hsend
                split_ifs at hsend with hedge
                obtain ⟨u', hu'B, hu'_id, hlex⟩ := (hedges_spec (id w) (id u)).mp hedge
                cases hid hu'_id
                rw [hp_eq, Option.map_some] at hlex
                exact (Option.some.inj hlex).symm
              · have hout2_w : out2 w = (τ.localView id w, mask w, none) := by
                  rw [hout2_eq, hstage2_out_out w hwC]
                simp [augmentStage3_send, augmentStage3_init, hout2_w, hwC] at hsend
            · rintro rfl
              refine ⟨id p, (), ?_, rfl⟩
              rw [KT1Protocol.mem_inbox_iff_of_injective _ G hid, KT1Protocol.state_zero]
              have hout2_p : out2 p = (τ.localView id p, mask p, some edges) := by
                rw [hout2_eq, hstage2_out p hp_mem]
              refine ⟨hp_adjG, ?_⟩
              have hedge : (id p, id u) ∈ edges :=
                (hedges_spec (id p) (id u)).mpr ⟨u, huB, rfl, by simp [hp_eq]⟩
              simp [augmentStage3_send, augmentStage3_init, hout2_p, hp_mem, hedge]
          have hnodup : ((augmentStage3.inbox G id 0
              (augmentStage3.state G id out2 0) u).map Prod.fst).Nodup := by
            simp only [KT1Protocol.inbox_eq, Multiset.map_filterMap]
            have hle : ((G.neighborFinset u).val.filterMap fun w ↦
                Option.map Prod.fst (Option.map (fun m ↦ (id w, m))
                  (augmentStage3.send 0 (augmentStage3.state G id out2 0 w) (id u)))) ≤
                (G.neighborFinset u).val.map id := by
              induction (G.neighborFinset u).val using Multiset.induction_on with
              | empty => exact le_rfl
              | cons a t ih_l =>
                simp only [Multiset.filterMap_cons, Multiset.map_cons]
                cases augmentStage3.send 0 (augmentStage3.state G id out2 0 a) (id u)
                · simp only [Option.map_none, Option.getD_none, zero_add]
                  exact ih_l.trans (Multiset.le_cons_self _ _)
                · simp only [Option.map_some, Option.getD_some, Multiset.singleton_add]
                  exact Multiset.cons_le_cons (id a) ih_l
            have hnd_img : ((G.neighborFinset u).val.map id).Nodup := by
              have : ((G.neighborFinset u).image id).val = (G.neighborFinset u).val.map id := by
                rw [Finset.image_val, Multiset.dedup_eq_self.mpr
                  (Multiset.Nodup.map hid (Finset.nodup _))]
              rw [← this]
              exact Finset.nodup _
            exact Multiset.nodup_of_le hle hnd_img
          have hset_eq : ((augmentStage3.inbox G id 0
              (augmentStage3.state G id out2 0) u).map Prod.fst) = {id p} := by
            rw [Multiset.ext]
            intro k
            rw [Multiset.nodup_iff_count_le_one] at hnodup
            by_cases hk : k = id p
            · subst hk
              have hpos : 0 < Multiset.count (id p) _ :=
                Multiset.count_pos.mpr ((hmem_iff (id p)).mpr rfl)
              have hle1 := hnodup (id p)
              simp only [Multiset.count_singleton_self]
              omega
            · have hnot : k ∉ _ := fun hm ↦ hk ((hmem_iff k).mp hm)
              rw [Multiset.count_eq_zero.mpr hnot]
              simp [hk]
          simp [huB, hp_eq, hset_eq]
        · have hempty : ((augmentStage3.inbox G id 0
              (augmentStage3.state G id out2 0) u).map Prod.fst) = 0 := by
            rw [Multiset.eq_zero_iff_forall_notMem]
            intro k hk
            rcases Multiset.mem_map.mp hk with ⟨⟨k', ⟨⟩⟩, hin, rfl⟩
            rw [KT1Protocol.mem_inbox_iff] at hin
            rcases hin with ⟨w, _, rfl, hsend⟩
            rw [KT1Protocol.state_zero] at hsend
            by_cases hwC : w ∈ τ.verts
            · have hout2_w : out2 w = (τ.localView id w, mask w, some edges) := by
                rw [hout2_eq, hstage2_out w hwC]
              simp only [augmentStage3_send, augmentStage3_init, hout2_w,
                ClusterTree.localView_inCluster, hwC, decide_true, Bool.and_self,
                ↓reduceIte] at hsend
              split_ifs at hsend with hedge
              obtain ⟨u', hu'B, hu'_id, _⟩ := (hedges_spec (id w) (id u)).mp hedge
              cases hid hu'_id
              exact huB hu'B
            · have hout2_w : out2 w = (τ.localView id w, mask w, none) := by
                rw [hout2_eq, hstage2_out_out w hwC]
              simp [augmentStage3_send, augmentStage3_init, hout2_w, hwC] at hsend
          simp [huB, hempty]
      have hne_root : u ≠ τ.root := fun h ↦ huC (h ▸ τ.root_mem)
      have hno_child : (τ.augment id).children u = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        rw [ClusterTree.mem_children_iff, ClusterTree.augment_verts,
          ClusterTree.augment_parent] at hc
        rcases Finset.mem_union.mp hc.1 with hcC | hcB
        · simp only [hcC, ↓reduceIte] at hc
          have hcne : c ≠ τ.root := by
            rintro rfl; rw [τ.parent_root] at hc; cases hc.2
          obtain ⟨q, hqC, hq_eq, _, _⟩ := τ.parent_spec c hcC hcne
          rw [hq_eq] at hc
          exact huC (Option.some.inj hc.2 ▸ hqC)
        · have hcNotC : c ∉ τ.verts := ((τ.mem_outerBoundary_iff c).mp hcB).1
          simp only [hcNotC, ↓reduceIte, hcB] at hc
          obtain ⟨q, hqC, hq_eq, _, _⟩ := τ.lexFirstParent_spec id hcB
          rw [hq_eq] at hc
          exact huC (Option.some.inj hc.2 ▸ hqC)
      by_cases huB : u ∈ τ.outerBoundary
      · obtain ⟨p, _, hp_eq, _, _⟩ := τ.lexFirstParent_spec id huB
        simp only [augmentStage3_output, augmentStage3_recv, augmentStage3_init, hout2_u,
          ClusterTree.localView_inCluster, huC, decide_false, Bool.false_eq_true, ↓reduceIte,
          hinbox_map, huB, hp_eq, Option.map_some, Multiset.toList_singleton, List.head?_cons,
          Prod.mk.injEq, and_true]
        ext <;> simp [ClusterTree.augment_parent, huC, huB, hne_root, hp_eq, hno_child]
      · have hno_child_old : τ.children u = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          rw [ClusterTree.mem_children_iff] at hc
          have hcne : c ≠ τ.root := by
            rintro rfl; rw [τ.parent_root] at hc; cases hc.2
          obtain ⟨q, hqC, hq_eq, _, _⟩ := τ.parent_spec c hc.1 hcne
          rw [hq_eq] at hc
          exact huC (Option.some.inj hc.2 ▸ hqC)
        simp only [augmentStage3_output, augmentStage3_recv, augmentStage3_init, hout2_u,
          ClusterTree.localView_inCluster, huC, decide_false, Bool.false_eq_true, ↓reduceIte,
          hinbox_map, huB, Multiset.toList_zero, List.head?_nil, Prod.mk.injEq, and_true]
        ext <;> simp [ClusterTree.augment_parent, huC, huB, hne_root, hno_child, hno_child_old,
          τ.parent_of_notMem u huC]
  have hstage3_msg : augmentStage3.totalMessages G id out2 1 ≤ τ.outerBoundary.card := by
    rw [KT1Protocol.totalMessages_succ, KT1Protocol.totalMessages_zero, zero_add]
    simp only [KT1Protocol.roundMessages_eq]
    have hbound : ∑ u : V, ((G.neighborFinset u).filter fun w ↦
        (augmentStage3.send 0 (augmentStage3.state G id out2 0 u) (id w)).isSome).card ≤
        ∑ u : V, (τ.outerBoundary.filter fun w ↦ τ.lexFirstParent id w = some u).card := by
      refine Finset.sum_le_sum fun u _ ↦ Finset.card_le_card fun w hw ↦ ?_
      rcases Finset.mem_filter.mp hw with ⟨_, hsome⟩
      rw [KT1Protocol.state_zero] at hsome
      by_cases huC : u ∈ τ.verts
      · have hout2_u : out2 u = (τ.localView id u, mask u, some edges) := by
          rw [hout2_eq, hstage2_out u huC]
        simp only [augmentStage3_send, augmentStage3_init, hout2_u,
          ClusterTree.localView_inCluster, huC, decide_true, Bool.and_self, ↓reduceIte] at hsome
        split_ifs at hsome with hedge
        · obtain ⟨w', hw'B, hw'_id, hlex⟩ := (hedges_spec (id u) (id w)).mp hedge
          cases hid hw'_id
          obtain ⟨p, _, hp_eq, _, _⟩ := τ.lexFirstParent_spec id hw'B
          rw [hp_eq, Option.map_some] at hlex
          cases hid (Option.some.inj hlex)
          exact Finset.mem_filter.mpr ⟨hw'B, hp_eq⟩
        · simp at hsome
      · have hout2_u : out2 u = (τ.localView id u, mask u, none) := by
          rw [hout2_eq, hstage2_out_out u huC]
        simp [augmentStage3_send, augmentStage3_init, hout2_u, huC] at hsome
    have hpart_sum : ∑ u : V, (τ.outerBoundary.filter fun w ↦ τ.lexFirstParent id w = some u).card =
        τ.outerBoundary.card := by
      have hbi : (Finset.univ : Finset V).biUnion
          (fun u ↦ τ.outerBoundary.filter fun w ↦ τ.lexFirstParent id w = some u) =
          τ.outerBoundary := by
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨_, hw, _⟩; exact hw
        · intro hw
          obtain ⟨p, _, hp_eq, _, _⟩ := τ.lexFirstParent_spec id hw
          exact ⟨p, hw, hp_eq⟩
      have hdisj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint
          (fun u ↦ τ.outerBoundary.filter fun w ↦ τ.lexFirstParent id w = some u) := by
        intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [Finset.mem_filter] at hw1 hw2
        rw [hw1.2] at hw2
        exact hne (Option.some.inj hw2.2)
      rw [← Finset.card_biUnion hdisj, hbi]
    exact hbound.trans hpart_sum.le
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [show 2 * d + 1 = (d + d) + 1 by omega]
    unfold augmentedTreeProtocol
    rw [KT1Protocol.seq_run]
    exact hstage3_out u
  · rw [show 2 * d + 1 = (d + d) + 1 by omega]
    unfold augmentedTreeProtocol
    rw [KT1Protocol.seq_totalMessages, KT1Protocol.seq_totalMessages]
    have h1 := hstage1_msg
    have h2 := hstage2_msg
    have h3 : augmentStage3.totalMessages G id
        ((augmentStage1.seq d augmentStage2).run G id inp (d + d)) 1 ≤ τ.outerBoundary.card :=
      hstage3_msg
    omega

/-- **Proposition 2 (`prop:outsideCommunication`, `main.tex:331-334`)**:
For any cluster tree `τ` of depth `d` (`τ.depth ≤ d`) in `G` with outer boundary `B`:
1. `augmentedTreeProtocol d` computes `τ.augment id` in `2 * d + 1` rounds (`≤ 3 * d` for `d ≥ 1`,
   `≤ 3 * (d + 1)` for all `d`) and at most `2 * |C| + |B|` messages;
2. Broadcast and convergecast over the augmented tree `τ.augment id` take `d + 1` rounds
   (`≤ 2 * d` for `d ≥ 1`) and at most `|C| + |B|` messages. -/
theorem prop_outsideCommunication (τ : ClusterTree G) {id : V → ℕ}
    (hid : Function.Injective id) {d : ℕ} (hd : τ.depth ≤ d)
    {α : Type*} [DecidableEq α] (m₀ : α) (bPayload : V → Option α)
    (hroot : bPayload τ.root = some m₀) (cVal : V → α) :
    let inp : V → AugmentInput := fun v ↦ (τ.localView id v, none)
    ((∀ u : V, (augmentedTreeProtocol d).run G id inp (2 * d + 1) u =
        ((τ.augment id).localView id u, none)) ∧
      (augmentedTreeProtocol d).totalMessages G id inp (2 * d + 1) ≤
        2 * τ.verts.card + τ.outerBoundary.card) ∧
    ((∀ u ∈ (τ.augment id).verts,
        (clusterBroadcastProtocol α).run G id
          (fun v ↦ ((τ.augment id).localView id v, bPayload v)) (d + 1) u = some m₀) ∧
      (clusterBroadcastProtocol α).totalMessages G id
        (fun v ↦ ((τ.augment id).localView id v, bPayload v)) (d + 1) ≤
          τ.verts.card + τ.outerBoundary.card) ∧
    ((clusterConvergecastProtocol α).run G id
        (fun v ↦ ((τ.augment id).localView id v, cVal v)) (d + 1) τ.root =
        (τ.augment id).verts.image (fun v ↦ (id v, cVal v)) ∧
      (clusterConvergecastProtocol α).totalMessages G id
        (fun v ↦ ((τ.augment id).localView id v, cVal v)) (d + 1) ≤
          τ.verts.card + τ.outerBoundary.card) := by
  have huniv : restrictGraph G Finset.univ = G := restrictGraph_univ G
  set τ' := τ.liftOfLe (show G ≤ restrictGraph G Finset.univ by rw [huniv])
  have hnbr_univ :
      ∀ v : V, (restrictGraph G Finset.univ).neighborFinset v = G.neighborFinset v := by
    intro v; ext w; simp [SimpleGraph.mem_neighborFinset, restrictGraph_adj_iff]
  have hspec := augmentedTreeProtocol_spec (G := G) (A := Finset.univ)
    τ' hid (by simpa [τ'] using hd) (fun _ ↦ none) (fun v _ ↦ by rw [hnbr_univ])
  have hbd_eq : τ'.outerBoundary = τ.outerBoundary := by
    ext w
    simp [ClusterTree.mem_outerBoundary_iff, τ', restrictGraph_adj_iff]
  have hlex_eq : ∀ w ∈ τ.outerBoundary, τ'.lexFirstParent id w = τ.lexFirstParent id w := by
    intro w hw
    obtain ⟨u, hu, heq, hadj, hmin⟩ := τ.lexFirstParent_spec id hw
    rw [heq]
    exact τ'.lexFirstParent_unique hid (by simpa [τ'] using hu) (by rw [huniv]; exact hadj)
      (fun u' hu' hadj' ↦ hmin u' (by simpa [τ'] using hu') (by rw [huniv] at hadj'; exact hadj'))
  have hpar_eq : ∀ v, (τ'.augment id).parent v = (τ.augment id).parent v := by
    intro v
    rw [ClusterTree.augment_parent, ClusterTree.augment_parent]
    have hv' : τ'.verts = τ.verts := ClusterTree.liftOfLe_verts _ _
    have hp' : τ'.parent v = τ.parent v := ClusterTree.liftOfLe_parent _ _ _
    rw [hv', hp', hbd_eq]
    by_cases hvC : v ∈ τ.verts
    · simp [hvC]
    · by_cases hvB : v ∈ τ.outerBoundary
      · simp [hvC, hvB, hlex_eq v hvB]
      · simp [hvC, hvB]
  have haug_lv : ∀ u, (τ'.augment id).localView id u = (τ.augment id).localView id u := by
    intro u
    ext
    · simp [τ', hbd_eq]
    · simp [τ']
    · simp [hpar_eq]
    · simp only [ClusterTree.localView_childIds, Finset.mem_image, ClusterTree.mem_children_iff,
        ClusterTree.augment_verts, τ', ClusterTree.liftOfLe_verts, hbd_eq, hpar_eq]
  have hτ'_lv : (fun v ↦ (τ'.localView id v, (none : Option (Finset ℕ)))) =
      (fun v ↦ (τ.localView id v, none)) :=
    funext fun v ↦ by rw [ClusterTree.localView_liftOfLe]
  have hdepth_aug : (τ.augment id).depth ≤ d + 1 := by
    rw [ClusterTree.augment_depth]
    exact Nat.succ_le_succ hd
  have hroot_aug : bPayload (τ.augment id).root = some m₀ := by
    rw [ClusterTree.augment_root]
    exact hroot
  have hprop1 := prop_broadcastConvergecast (τ.augment id) hid hdepth_aug m₀ bPayload hroot_aug cVal
  rw [τ.card_augment_verts id, ClusterTree.augment_root] at hprop1
  have hspec1 := hspec.1
  have hspec2 := hspec.2
  simp only [hτ'_lv] at hspec1 hspec2
  exact ⟨⟨fun u ↦ by rw [hspec1 u, haug_lv u], by simpa [hbd_eq, τ'] using hspec2⟩,
    hprop1.1, hprop1.2⟩

end OutsideProofs

end OutsideCommunication

/-! ### Proposition 3: Naive BFS Exploration (`prop:BFSExploration`, `main.tex:336-348`) -/

section BFSExploration

/-- The `h`-hop BFS cluster tree rooted at `r` inside a simple graph `H`, constructed iteratively
by `h` applications of `ClusterTree.augment id`. -/
noncomputable def bfsClusterTree {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (id : V → ℕ) (r : V) : ℕ → ClusterTree H
  | 0 => ClusterTree.singleton H r
  | h + 1 => (bfsClusterTree H id r h).augment id

/-- Inductive properties of `bfsClusterTree H id r h`: its vertex set is the exact `h`-hop metric
ball `H.metricBallFinset r h`, its depth is `h`, and `level v = H.dist r v` for all vertices in the
ball. -/
theorem bfsClusterTree_verts_and_level {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (id : V → ℕ) (r : V) (h : ℕ) :
    (bfsClusterTree H id r h).verts = H.metricBallFinset r h ∧
    (bfsClusterTree H id r h).depth = h ∧
    (bfsClusterTree H id r h).root = r ∧
    (∀ v ∈ (bfsClusterTree H id r h).verts, (bfsClusterTree H id r h).level v = H.dist r v) := by
  induction h with
  | zero =>
    refine ⟨?_, by simp [bfsClusterTree], by simp [bfsClusterTree], ?_⟩
    · ext v
      simp only [bfsClusterTree, ClusterTree.singleton_verts, Finset.mem_singleton,
        SimpleGraph.mem_metricBallFinset_iff, Nat.cast_zero, nonpos_iff_eq_zero,
        SimpleGraph.edist_eq_zero_iff]
      exact eq_comm
    · intro v hv
      simp only [bfsClusterTree, ClusterTree.singleton_verts, Finset.mem_singleton] at hv
      subst hv
      simp [bfsClusterTree]
  | succ h ih =>
    rcases ih with ⟨hverts, hdepth, hroot, hlev⟩
    have hball_succ : H.metricBallFinset r (h + 1) =
        (bfsClusterTree H id r h).verts ∪ (bfsClusterTree H id r h).outerBoundary := by
      ext w
      rw [Finset.mem_union, ClusterTree.mem_outerBoundary_iff, hverts,
        SimpleGraph.mem_metricBallFinset_iff, SimpleGraph.mem_metricBallFinset_iff]
      constructor
      · intro hw
        by_cases hle : H.edist r w ≤ h
        · exact Or.inl hle
        · refine Or.inr ⟨hle, ?_⟩
          have heq : H.edist r w = (h + 1 : ℕ) := by
            have hlt : (h : ℕ∞) < H.edist r w := lt_of_not_ge hle
            have hle1 : H.edist r w ≤ ((h + 1 : ℕ) : ℕ∞) := by simpa using hw
            have hsucc : ((h + 1 : ℕ) : ℕ∞) ≤ H.edist r w := by
              cases hval : H.edist r w with
              | top => exact le_top
              | coe k =>
                rw [hval] at hlt
                have hk : h < k := Nat.cast_lt.mp hlt
                exact Nat.cast_le.mpr hk
            exact le_antisymm hle1 hsucc
          obtain ⟨p, hp⟩ := H.exists_walk_of_edist_eq_coe heq
          have hnil : ¬ p.Nil := by
            intro hnil
            have := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil
            omega
          have hadj : H.Adj p.penultimate w := p.adj_penultimate hnil
          have hcon := p.concat_dropLast hadj
          have hlen_dl : p.dropLast.length = h := by
            have := congrArg SimpleGraph.Walk.length hcon
            rw [SimpleGraph.Walk.length_concat, hp] at this
            omega
          refine ⟨p.penultimate, ?_, hadj⟩
          rw [SimpleGraph.mem_metricBallFinset_iff]
          exact hlen_dl ▸ H.edist_le p.dropLast
      · rintro (hle | ⟨_, u, hu, hadj⟩)
        · exact hle.trans (Nat.cast_le.mpr (Nat.le_succ h))
        · rw [SimpleGraph.mem_metricBallFinset_iff] at hu
          calc
            H.edist r w ≤ H.edist r u + H.edist u w := H.edist_triangle
            _ ≤ (h : ℕ∞) + 1 := add_le_add hu (by rw [H.edist_eq_one_iff_adj.mpr hadj])
            _ = ((h + 1 : ℕ) : ℕ∞) := by simp
    refine ⟨by simpa [bfsClusterTree] using hball_succ.symm, by simp [bfsClusterTree, hdepth],
      by simp [bfsClusterTree, hroot], ?_⟩
    intro v hv
    simp only [bfsClusterTree, ClusterTree.augment_verts, ClusterTree.augment_level] at hv ⊢
    rcases Finset.mem_union.mp hv with hvC | hvB
    · simp [hvC, hlev v hvC]
    · have hvNotC : v ∉ (bfsClusterTree H id r h).verts :=
        ((ClusterTree.mem_outerBoundary_iff _ v).mp hvB).1
      obtain ⟨p, hp_mem, hp_eq, hp_adj, _⟩ := (bfsClusterTree H id r h).lexFirstParent_spec id hvB
      simp only [hvNotC, ↓reduceIte, hp_eq, hlev p hp_mem]
      have hp_edist : H.edist r p ≤ h := by
        rw [hverts, SimpleGraph.mem_metricBallFinset_iff] at hp_mem
        exact hp_mem
      have hv_gt : ¬ H.edist r v ≤ h := by
        rwa [hverts, SimpleGraph.mem_metricBallFinset_iff] at hvNotC
      have hp_reach : H.Reachable r p :=
        H.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top h) hp_edist)
      have hv_reach : H.Reachable r v := hp_reach.trans hp_adj.reachable
      have hp_d_le : H.dist r p ≤ h := by
        have := hp_reach.coe_dist_eq_edist
        exact Nat.cast_le.mp (this.symm ▸ hp_edist)
      have hv_d_gt : h < H.dist r v := by
        have := hv_reach.coe_dist_eq_edist
        rw [← this] at hv_gt
        exact Nat.lt_of_not_ge (fun hle ↦ hv_gt (Nat.cast_le.mpr hle))
      have hv_d_le : H.dist r v ≤ H.dist r p + 1 := by
        have htri : H.edist r v ≤ H.edist r p + 1 :=
          H.edist_triangle.trans (by rw [H.edist_eq_one_iff_adj.mpr hp_adj])
        rw [← hp_reach.coe_dist_eq_edist, ← hv_reach.coe_dist_eq_edist] at htri
        exact_mod_cast htri
      omega

/-- The `0`-round idle protocol returning its input unchanged. -/
def idleProtocol (I : Type*) : KT1Protocol I I Empty I where
  init _ _ x := x
  send _ _ _ := none
  recv _ s _ := s
  output s := s

theorem idleProtocol_init (I : Type*) (myId : ℕ) (nbrs : Finset ℕ) (x : I) :
    (idleProtocol I).init myId nbrs x = x := by rfl

theorem idleProtocol_send (I : Type*) (r : ℕ) (s : I) (dst : ℕ) :
    (idleProtocol I).send r s dst = none := by rfl

theorem idleProtocol_recv (I : Type*) (r : ℕ) (s : I) (ms : Multiset (ℕ × Empty)) :
    (idleProtocol I).recv r s ms = s := by rfl

theorem idleProtocol_output (I : Type*) (s : I) :
    (idleProtocol I).output s = s := by rfl

/-- `BFSExploration` protocol of depth `h`: iterates `h` phases of `augmentedTreeProtocol`, taking
exactly `h ^ 2` rounds (`main.tex:338-348`). -/
noncomputable def bfsExplorationAux :
    (h : ℕ) → Σ (S M : Type), KT1Protocol AugmentInput S M AugmentInput
  | 0 => ⟨AugmentInput, Empty, idleProtocol AugmentInput⟩
  | h + 1 =>
    let prev := bfsExplorationAux h
    let step := augmentedTreeProtocol h
    ⟨_, _, prev.2.2.seq (h * h) step⟩

/-- The `h`-hop `BFSExploration` `KT1` LOCAL protocol (`main.tex:338-348`). -/
noncomputable def bfsExplorationProtocol (h : ℕ) :
    KT1Protocol AugmentInput (bfsExplorationAux h).1 (bfsExplorationAux h).2.1 AugmentInput :=
  (bfsExplorationAux h).2.2

section BFSExplorationProofs

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- General correctness and complexity of `bfsExplorationProtocol h` on an active subgraph
`H = restrictGraph G A` (with `r ∈ A`): runs in `h ^ 2` rounds and uses at most
`2 * |H.metricBallFinset r h| * h` messages. -/
theorem bfsExplorationProtocol_spec {A : Finset V} {r : V} (hr : r ∈ A)
    {id : V → ℕ} (hid : Function.Injective id)
    (mask : V → Option (Finset ℕ))
    (hmask : ∀ v ∈ A, match mask v with
      | none => (G.neighborFinset v).image id = ((restrictGraph G A).neighborFinset v).image id
      | some m => (G.neighborFinset v).image id ∩ m =
          ((restrictGraph G A).neighborFinset v).image id)
    (h : ℕ) :
    let H := restrictGraph G A
    let inp : V → AugmentInput := fun v ↦
      (if v = r then ClusterTreeLocal.singletonRoot else ClusterTreeLocal.outside, mask v)
    (∀ u : V, (bfsExplorationProtocol h).run G id inp (h * h) u =
        ((bfsClusterTree H id r h).localView id u, mask u)) ∧
    (bfsExplorationProtocol h).totalMessages G id inp (h * h) ≤
      2 * (H.metricBallFinset r h).card * h := by
  intro H inp
  have hvertsA : ∀ k, (bfsClusterTree H id r k).verts ⊆ A := by
    intro k v hv
    rw [(bfsClusterTree_verts_and_level H id r k).1, SimpleGraph.mem_metricBallFinset_iff] at hv
    by_cases hvr : v = r
    · exact hvr ▸ hr
    · have hreach : H.Reachable r v :=
        H.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hv)
      obtain ⟨w⟩ := hreach
      have hnil : ¬ w.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hvr)
      exact ((restrictGraph_adj_iff G A _ _).mp (w.adj_penultimate hnil)).2.2
  induction h with
  | zero =>
    refine ⟨fun u ↦ ?_, by simp⟩
    simp [bfsExplorationProtocol, bfsExplorationAux, idleProtocol_output, idleProtocol_init,
      KT1Protocol.run_eq, KT1Protocol.state_zero, bfsClusterTree, ClusterTree.localView_singleton,
      inp]
  | succ h ih =>
    rcases ih with ⟨ih_run, ih_msg⟩
    have hsq : (h + 1) * (h + 1) = h * h + (2 * h + 1) := by ring
    have hτ := bfsClusterTree_verts_and_level H id r h
    have hstep := augmentedTreeProtocol_spec (G := G) (A := A) (bfsClusterTree H id r h)
      hid hτ.2.1.le mask (fun v hv ↦ hmask v (hvertsA h hv))
    have hrun_eq : (bfsExplorationProtocol h).run G id inp (h * h) =
        fun v ↦ ((bfsClusterTree H id r h).localView id v, mask v) := funext ih_run
    refine ⟨fun u ↦ ?_, ?_⟩
    · rw [hsq]
      change ((bfsExplorationProtocol h).seq (h * h) (augmentedTreeProtocol h)).run G id inp
        (h * h + (2 * h + 1)) u = _
      rw [KT1Protocol.seq_run, hrun_eq]
      exact hstep.1 u
    · rw [hsq]
      change ((bfsExplorationProtocol h).seq (h * h) (augmentedTreeProtocol h)).totalMessages G id
        inp (h * h + (2 * h + 1)) ≤ _
      rw [KT1Protocol.seq_totalMessages, hrun_eq]
      have hcard_mono : (H.metricBallFinset r h).card ≤ (H.metricBallFinset r (h + 1)).card :=
        Finset.card_le_card (H.metricBallFinset_mono (Nat.le_succ h))
      have hcard_aug :
          (bfsClusterTree H id r h).verts.card + (bfsClusterTree H id r h).outerBoundary.card =
          (H.metricBallFinset r (h + 1)).card := by
        rw [← (bfsClusterTree H id r h).card_augment_verts id]
        exact congrArg Finset.card (bfsClusterTree_verts_and_level H id r (h + 1)).1
      have hverts_le : (bfsClusterTree H id r h).verts.card ≤
          (H.metricBallFinset r (h + 1)).card := by
        rw [hτ.1]; exact hcard_mono
      have hstep_msg : (augmentedTreeProtocol h).totalMessages G id
          (fun v ↦ ((bfsClusterTree H id r h).localView id v, mask v)) (2 * h + 1) ≤
          2 * (H.metricBallFinset r (h + 1)).card := by
        have := hstep.2
        omega
      have hmul : 2 * (H.metricBallFinset r h).card * h ≤
          2 * (H.metricBallFinset r (h + 1)).card * h :=
        Nat.mul_le_mul_right h (Nat.mul_le_mul_left 2 hcard_mono)
      have hlin : 2 * (H.metricBallFinset r (h + 1)).card * h +
          2 * (H.metricBallFinset r (h + 1)).card =
          2 * (H.metricBallFinset r (h + 1)).card * (h + 1) := by ring
      omega

end BFSExplorationProofs

section BFSExplorationPublic

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma bfsClusterTree_congr_univ (G : SimpleGraph V) [DecidableRel G.Adj]
    {id : V → ℕ} (hid : Function.Injective id) (r : V) :
    ∀ k, (bfsClusterTree (restrictGraph G Finset.univ) id r k).verts =
        (bfsClusterTree G id r k).verts ∧
      (bfsClusterTree (restrictGraph G Finset.univ) id r k).root =
        (bfsClusterTree G id r k).root ∧
      (∀ v, (bfsClusterTree (restrictGraph G Finset.univ) id r k).parent v =
        (bfsClusterTree G id r k).parent v) := by
  have huniv : restrictGraph G Finset.univ = G := restrictGraph_univ G
  intro k
  induction k with
  | zero =>
    exact ⟨by simp [bfsClusterTree], by simp [bfsClusterTree], fun _ ↦ by simp [bfsClusterTree]⟩
  | succ k ih =>
    rcases ih with ⟨hverts, hroot, hpar⟩
    set τ₁ := bfsClusterTree (restrictGraph G Finset.univ) id r k
    set τ₂ := bfsClusterTree G id r k
    have hbd : τ₁.outerBoundary = τ₂.outerBoundary := by
      ext w
      simp [ClusterTree.mem_outerBoundary_iff, hverts, restrictGraph_adj_iff]
    have hlex : ∀ w ∈ τ₂.outerBoundary, τ₁.lexFirstParent id w = τ₂.lexFirstParent id w := by
      intro w hw
      obtain ⟨u, hu, heq, hadj, hmin⟩ := τ₂.lexFirstParent_spec id hw
      rw [heq]
      exact τ₁.lexFirstParent_unique hid (hverts.symm ▸ hu) (by rw [huniv]; exact hadj)
        (fun u' hu' hadj' ↦ hmin u' (hverts ▸ hu') (by rw [huniv] at hadj'; exact hadj'))
    refine ⟨?_, ?_, fun v ↦ ?_⟩
    · simp [bfsClusterTree, τ₁, τ₂, hverts, hbd]
    · simp [bfsClusterTree, τ₁, τ₂, hroot]
    · change (τ₁.augment id).parent v = (τ₂.augment id).parent v
      rw [ClusterTree.augment_parent, ClusterTree.augment_parent, hverts, hpar, hbd]
      by_cases hvC : v ∈ τ₂.verts
      · simp [hvC]
      · by_cases hvB : v ∈ τ₂.outerBoundary
        · simp [hvC, hvB, hlex v hvB]
        · simp [hvC, hvB]

/-- **Proposition 3 (`prop:BFSExploration`, `main.tex:341-344`)**:
For any graph `G`, root `r`, and depth `h`, `bfsExplorationProtocol h` constructs the exact
`h`-hop BFS cluster `C = G.metricBallFinset r h` (and its BFS tree `bfsClusterTree G id r h` of
depth `h`) in `h ^ 2` rounds (`O(h^2)`) using at most `2 * |C| * h` messages (`O(|C| · h)`). -/
theorem prop_bfsExploration (G : SimpleGraph V) [DecidableRel G.Adj]
    {id : V → ℕ} (hid : Function.Injective id) (r : V) (h : ℕ) :
    let inp : V → AugmentInput := fun v ↦
      (if v = r then ClusterTreeLocal.singletonRoot else ClusterTreeLocal.outside, none)
    let C := G.metricBallFinset r h
    (∀ u : V, (bfsExplorationProtocol h).run G id inp (h * h) u =
        ((bfsClusterTree G id r h).localView id u, none)) ∧
    (bfsClusterTree G id r h).verts = C ∧
    (∀ v ∈ C, (bfsClusterTree G id r h).level v = G.dist r v) ∧
    (bfsExplorationProtocol h).totalMessages G id inp (h * h) ≤ 2 * C.card * h := by
  have huniv : restrictGraph G Finset.univ = G := restrictGraph_univ G
  have hnbr_univ :
      ∀ v : V, (restrictGraph G Finset.univ).neighborFinset v = G.neighborFinset v := by
    intro v; ext w; simp [SimpleGraph.mem_neighborFinset, restrictGraph_adj_iff]
  have hspec := bfsExplorationProtocol_spec (G := G) (A := Finset.univ) (Finset.mem_univ r)
    hid (fun _ ↦ none) (fun v _ ↦ by rw [hnbr_univ]) h
  have hcongr := bfsClusterTree_congr_univ G hid r h
  have hτ_eq : ∀ u, (bfsClusterTree (restrictGraph G Finset.univ) id r h).localView id u =
      (bfsClusterTree G id r h).localView id u := by
    intro u
    ext
    · simp [hcongr.1]
    · simp [hcongr.2.1]
    · simp [hcongr.2.2]
    · simp only [ClusterTree.localView_childIds, Finset.mem_image, ClusterTree.mem_children_iff,
        hcongr.1, hcongr.2.2]
  have hC_eq : (restrictGraph G Finset.univ).metricBallFinset r h = G.metricBallFinset r h := by
    rw [huniv]
  have hbl := bfsClusterTree_verts_and_level G id r h
  refine ⟨fun u ↦ by rw [hspec.1 u, hτ_eq u], hbl.1, fun v hv ↦ hbl.2.2.2 v (hbl.1.symm ▸ hv),
    by simpa [hC_eq] using hspec.2⟩

/-- `bfsClusterTree` step equation lemma. -/
theorem bfsClusterTree_succ
    (H : SimpleGraph V) [DecidableRel H.Adj] (id : V → ℕ) (r : V) (k : ℕ) :
    bfsClusterTree H id r (k + 1) = (bfsClusterTree H id r k).augment id := by rfl

/-- `augmentedTreeProtocol d` is passive on `(ClusterTreeLocal.outside, mask)` and preserves it at
initial output. -/
theorem augmentedTreeProtocol_isPassive (d : ℕ) (mask : Option (Finset ℕ)) :
    (augmentedTreeProtocol d).IsPassive (ClusterTreeLocal.outside, mask) ∧
    ∀ m n, (augmentedTreeProtocol d).output
      ((augmentedTreeProtocol d).init m n (ClusterTreeLocal.outside, mask)) =
      (ClusterTreeLocal.outside, mask) := by
  have h1 : augmentStage1.IsPassive (ClusterTreeLocal.outside, mask) := by
    rw [KT1Protocol.isPassive_iff]
    intro m n k
    exact ⟨fun dst ↦ by simp [augmentStage1_init, augmentStage1_send,
        clusterConvergecastProtocol_init, clusterConvergecastProtocol_send],
      by simp [augmentStage1_init, augmentStage1_recv, clusterConvergecastProtocol_init,
        clusterConvergecastProtocol_recv]⟩
  have h2 : augmentStage2.IsPassive (ClusterTreeLocal.outside, mask, none) := by
    rw [KT1Protocol.isPassive_iff]
    intro m n k
    exact ⟨fun dst ↦ by simp [augmentStage2_init, augmentStage2_send,
        clusterBroadcastProtocol_init, clusterBroadcastProtocol_send],
      by simp [augmentStage2_init, augmentStage2_recv, clusterBroadcastProtocol_init,
        clusterBroadcastProtocol_recv]⟩
  have h3 : augmentStage3.IsPassive (ClusterTreeLocal.outside, mask, none) := by
    rw [KT1Protocol.isPassive_iff]
    intro m n k
    exact ⟨fun dst ↦ by simp [augmentStage3_init, augmentStage3_send],
      by simp [augmentStage3_init, augmentStage3_recv]⟩
  have h12 := KT1Protocol.seq_isPassive augmentStage1 d augmentStage2
    (ClusterTreeLocal.outside, mask) h1
    (fun m n ↦ by simpa [augmentStage1_init, augmentStage1_output] using h2)
  refine ⟨KT1Protocol.seq_isPassive (augmentStage1.seq d augmentStage2) (d + d) augmentStage3
      (ClusterTreeLocal.outside, mask) h12
      (fun m n ↦ by simpa [KT1Protocol.seq_init, KT1Protocol.seq_output, augmentStage1_init,
        augmentStage1_output, augmentStage2_init, augmentStage2_output,
        clusterBroadcastProtocol_init, clusterBroadcastProtocol_output] using h3), fun m n ↦ ?_⟩
  simp [augmentedTreeProtocol, KT1Protocol.seq_init, KT1Protocol.seq_output,
    augmentStage1_init, augmentStage1_output, augmentStage2_init, augmentStage2_output,
    augmentStage3_init, augmentStage3_output]

/-- Initial passive output of `bfsExplorationProtocol h`. -/
theorem bfsExplorationProtocol_passive_output (h : ℕ) (mask : Option (Finset ℕ)) (m : ℕ)
    (n : Finset ℕ) :
    (bfsExplorationProtocol h).output
      ((bfsExplorationProtocol h).init m n (ClusterTreeLocal.outside, mask)) =
      (ClusterTreeLocal.outside, mask) := by
  induction h with
  | zero => rfl
  | succ k ih =>
    have hstep : bfsExplorationProtocol (k + 1) =
        (bfsExplorationProtocol k).seq (k * k) (augmentedTreeProtocol k) := rfl
    rw [hstep, KT1Protocol.seq_init, KT1Protocol.seq_output, ih]
    exact (augmentedTreeProtocol_isPassive k mask).2 m n

/-- `bfsExplorationProtocol h` is passive on `(ClusterTreeLocal.outside, mask)` for every fixed
neighbor mask `mask : Option (Finset ℕ)`. -/
theorem bfsExplorationProtocol_isPassive (h : ℕ) (mask : Option (Finset ℕ)) :
    (bfsExplorationProtocol h).IsPassive (ClusterTreeLocal.outside, mask) := by
  induction h with
  | zero =>
    rw [KT1Protocol.isPassive_iff]
    intro myId nbrs r
    exact ⟨fun _ ↦ rfl, rfl⟩
  | succ h ih =>
    exact KT1Protocol.seq_isPassive (bfsExplorationProtocol h) (h * h)
      (augmentedTreeProtocol h) (ClusterTreeLocal.outside, mask) ih
      (fun m n ↦ by
        rw [bfsExplorationProtocol_passive_output h mask m n]
        exact (augmentedTreeProtocol_isPassive h mask).1)

end BFSExplorationPublic

end BFSExploration

end Papers.arxiv_2411_07011
