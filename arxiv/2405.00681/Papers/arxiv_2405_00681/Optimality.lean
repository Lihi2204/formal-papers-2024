module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc N. M. Hoang, Vu Tuan Truong, Hung Duy
   Le, Long Bao Le, "Delay and Overhead Efficient Transmission Scheduling for Federated Learning
   in UAV Swarms", arXiv:2405.00681 (v1), https://arxiv.org/abs/2405.00681v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00681.Scheduler

/-!
# `NodeAction` Execution, Recursive Aggregation, and Proposition 1 Optimality

This module formalizes Section III-C (Part 2: `NodeAction` and Proposition 1 `\label{the1}`) and
the Appendix A proof of Proposition 1 of Duc N. M. Hoang, Vu Tuan
Truong, Hung Duy Le, and Long Bao Le, *"Delay and Overhead Efficient Transmission Scheduling for
Federated Learning in UAV Swarms"* (`arXiv:2405.00681v1`):

1. **Algorithm 1 Part 2: Function `NodeAction` (Section III-C, lines
   343–347, 373–394, and Appendix A, lines 516–518)**:
   - Each node $v$'s active transmission slot $t_v = \epsilon(\mathcal{G}) - d_{\mathcal{G}}(v,
     v_c) + 1$ (`nodeActiveSlot`) and receiving neighbor set
     $\mathcal{R}_v = \{u \in \mathcal{V} \mid \mathbf{A}^{(t_v - 1)}_{u, v} = 1\}$
     (`receivingSet`).
   - Exact characterization of $\mathcal{R}_v$ as the higher-tier tree neighbors
     $\mathcal{V}_{d(v, v_c) + 1} \cap \mathcal{N}_{\mathcal{I}}(v)$
     (`mem_receivingSet_iff_adj_and_dist`, `receivingSet_eq_tier_inter_neighborFinset`),
     coinciding with the rooted-tree children `hI.isTree.childrenFinset v_c v`
     (`receivingSet_eq_childrenFinset`), and satisfying $\mathcal{R}_{v_c} = \mathcal{V}_1$ at the
     root (`receivingSet_root_eq_tier_one`) and $\mathcal{R}_v = \emptyset$ at maximum-tier nodes
     $d_{\mathcal{G}}(v, v_c) = \epsilon(\mathcal{G})$
     (`receivingSet_eq_empty_of_dist_eq_graphEccentricity`).
   - Send-step synchronization (Algorithm 1, lines 387–392): every non-root node $v \neq v_c$ has
     a unique recipient $u$ at its active slot $t_v$ (`nodeAction_send_iff`,
     `nodeAction_send_unique`), namely its tree parent, whose active slot is $t_v + 1$
     (`nodeActiveSlot_rootParent_eq_succ`), while the root never transmits
     (`nodeAction_root_no_send`) and inactive nodes transmit nothing
     (`nodeAction_inactive_no_send`).
2. **Time-Slotted `NodeAction` Execution and Proposition 1 (`\label{the1}`, Section III-C, lines
   398–405, and Appendix A, lines 516–521)**:
   - Synchronous time-slotted execution of `NodeAction` (`nodeActionState`), implementing
     Algorithm 1 lines 374–386 directly from `nodeActiveSlot` and `transmissionMatrix`.
   - Subtree-sum model `aggregatedModel` over `subtreeFinset`, its bottom-up recurrence
     (`aggregatedModel_eq_add_sum_receivingSet`), uniqueness (`eq_aggregatedModel_of_rec`),
     exact equivalence with `nodeActionState` (`nodeActionState_eq_aggregatedModel`), and root
     aggregation formula `rootAggregatedModel`.
   - **Proposition 1**:
     - `R1` (`proposition1_R1`, `proposition1_R1_rootAggregatedModel`): after the $\eta$
       transmission slots, `NodeAction` at $v_c$ (slot $\eta + 1$) produces
       `globalModelUpdate weights localUpdate` (Eq. (2)).
     - `R2` (`proposition1_R2`): `(numTimeSlots I : ℝ) * Δt = minTransmissionTime G Δt`
       (minimum transmission time $T^* = \epsilon(\mathcal{G})\Delta t$).
     - `R3` (`proposition1_R3`): `totalTransmissions G I v_c = minTransmittedMessages V`
       (minimum number of transmitted messages $N^* = |\mathcal{V}| - 1$).
     - Combined statement `proposition1_scheduler_optimality` and its canonical end-to-end
       instantiation `proposition1_canonical_scheduler`.

## Main declarations

- `Papers.arxiv_2405_00681.nodeActiveSlot`
- `Papers.arxiv_2405_00681.receivingSet`
- `Papers.arxiv_2405_00681.mem_receivingSet_iff_adj_and_dist`
- `Papers.arxiv_2405_00681.receivingSet_eq_childrenFinset`
- `Papers.arxiv_2405_00681.receivingSet_root_eq_tier_one`
- `Papers.arxiv_2405_00681.nodeAction_send_iff`
- `Papers.arxiv_2405_00681.nodeAction_send_unique`
- `Papers.arxiv_2405_00681.nodeActionState`
- `Papers.arxiv_2405_00681.subtreeFinset`
- `Papers.arxiv_2405_00681.aggregatedModel`
- `Papers.arxiv_2405_00681.aggregatedModel_eq_add_sum_receivingSet`
- `Papers.arxiv_2405_00681.eq_aggregatedModel_of_rec`
- `Papers.arxiv_2405_00681.nodeActionState_eq_aggregatedModel`
- `Papers.arxiv_2405_00681.rootAggregatedModel`
- `Papers.arxiv_2405_00681.proposition1_R1`
- `Papers.arxiv_2405_00681.proposition1_R2`
- `Papers.arxiv_2405_00681.proposition1_R3`
- `Papers.arxiv_2405_00681.proposition1_scheduler_optimality`
- `Papers.arxiv_2405_00681.proposition1_canonical_scheduler`

## Source correspondence

- Section III-C (`main.tex`, lines 343–409):
  - Algorithm 1 `NodeAction` (lines 373–394): `nodeActiveSlot`,
    `receivingSet`, `nodeAction_send_iff`, `nodeAction_send_unique`, `nodeActionState`,
    `aggregatedModel`, `aggregatedModel_eq_add_sum_receivingSet`,
    `nodeActionState_eq_aggregatedModel`.
  - Proposition 1 (`\label{the1}`, lines 398–405) & Appendix A (`\label{sec:theorem_proof}`,
    lines 516–521): `proposition1_R1`, `proposition1_R1_rootAggregatedModel`, `proposition1_R2`,
    `proposition1_R3`, `proposition1_scheduler_optimality`, `proposition1_canonical_scheduler`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_00681

open SimpleGraph
open scoped BigOperators

/-! ### 1. Algorithm 1 Part 2: `NodeAction`, Receiving Sets & Sending -/

section NodeActionReceivingSet

variable {V : Type*}

/-- The active time slot $t_v = \epsilon(\mathcal{G}) - d_{\mathcal{G}}(v, v_c) + 1$ at which
node $v$ executes `NodeAction` in Algorithm 1 (Section III-C, line 375). -/
noncomputable def nodeActiveSlot (G : SimpleGraph V) (v_c v : V) : ℕ :=
  graphEccentricity G - G.dist v v_c + 1

theorem nodeActiveSlot_def (G : SimpleGraph V) (v_c v : V) :
    nodeActiveSlot G v_c v = graphEccentricity G - G.dist v v_c + 1 := rfl

@[simp]
theorem nodeActiveSlot_root (G : SimpleGraph V) (v_c : V) :
    nodeActiveSlot G v_c v_c = graphEccentricity G + 1 := by
  simp [nodeActiveSlot_def]

/-- For every non-root node $v \neq v_c$ in a finite connected graph $\mathcal{G}$ with optimal
root $v_c \in \mathrm{center}(\mathcal{G})$, its active slot lies in the schedule horizon
$1 \le t_v \le \epsilon(\mathcal{G})$. -/
theorem nodeActiveSlot_mem_Icc [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {v_c v : V} (hv_c : v_c ∈ G.center) (hv : v ≠ v_c) :
    nodeActiveSlot G v_c v ∈ Finset.Icc 1 (graphEccentricity G) := by
  have hpos : 0 < G.dist v v_c := hG.pos_dist_of_ne hv
  have hle : G.dist v v_c ≤ graphEccentricity G :=
    dist_le_graphEccentricity_of_mem_center hG hv_c v
  rw [Finset.mem_Icc, nodeActiveSlot_def]
  omega

/-- For every non-root node $v \neq v_c$, its tree parent in a breadth-first tree $\mathcal{I}$
becomes active in the very next time slot $t_{\mathrm{parent}(v)} = t_v + 1$. -/
theorem nodeActiveSlot_rootParent_eq_succ [Finite V] {G I : SimpleGraph V} {v_c v : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) (hv : v ≠ v_c) :
    nodeActiveSlot G v_c (hI.isTree.rootParent v_c v) = nodeActiveSlot G v_c v + 1 := by
  have hstep : G.dist (hI.isTree.rootParent v_c v) v_c + 1 = G.dist v v_c := by
    rw [← hI.dist_eq, ← hI.dist_eq]
    exact hI.isTree.dist_rootParent_add_one hv
  have hle : G.dist v v_c ≤ graphEccentricity G :=
    dist_le_graphEccentricity_of_mem_center hI.connected hv_c v
  rw [nodeActiveSlot_def, nodeActiveSlot_def]
  omega

/-- **Algorithm 1, lines 24–29 (`NodeAction` send step, Section III-C, lines 387–392)**: At its
active slot $t_v = \epsilon(\mathcal{G}) - d_{\mathcal{G}}(v, v_c) + 1$, a non-root node
$v \neq v_c$ is scheduled to send $\mathbf{w}_v^{\mathsf{aggr}}$ to $u$ if and only if $u$ is its
unique tree parent `hI.isTree.rootParent v_c v`. -/
theorem nodeAction_send_iff [Finite V] {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) {v : V} (hv : v ≠ v_c) (u : V) :
    transmissionMatrix G I v_c (nodeActiveSlot G v_c v) v u = 1 ↔
      u = hI.isTree.rootParent v_c v := by
  rw [transmissionMatrix_eq_one_iff_rootParent hI, (hI.numTimeSlots_eq hv_c).1, nodeActiveSlot_def]
  have hpos : 0 < G.dist v v_c := hI.connected.pos_dist_of_ne hv
  have hle : G.dist v v_c ≤ graphEccentricity G :=
    dist_le_graphEccentricity_of_mem_center hI.connected hv_c v
  have h1 : 1 ≤ graphEccentricity G - G.dist v v_c + 1 := by omega
  have h2 : graphEccentricity G - G.dist v v_c + 1 ≤ graphEccentricity G := by omega
  have h3 : G.dist v v_c =
      graphEccentricity G - (graphEccentricity G - G.dist v v_c + 1) + 1 := by omega
  exact ⟨fun h ↦ h.2.2.2, fun hu ↦ ⟨h1, h2, h3, hu⟩⟩

/-- Every non-root node $v \neq v_c$ has a unique recipient in `NodeAction`'s send loop at its
active slot $t_v$ (Algorithm 1, lines 387–392). -/
theorem nodeAction_send_unique [Finite V] {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) {v : V} (hv : v ≠ v_c) :
    ∃! u : V, transmissionMatrix G I v_c (nodeActiveSlot G v_c v) v u = 1 :=
  ⟨hI.isTree.rootParent v_c v, (nodeAction_send_iff hI hv_c hv _).mpr rfl,
    fun u hu ↦ (nodeAction_send_iff hI hv_c hv u).mp hu⟩

/-- At its active slot $t_{v_c} = \epsilon(\mathcal{G}) + 1$, the root node $v_c$ performs no
outgoing transmission. -/
theorem nodeAction_root_no_send (G I : SimpleGraph V) (v_c u : V) :
    transmissionMatrix G I v_c (nodeActiveSlot G v_c v_c) v_c u = 0 :=
  transmissionMatrix_root_row G I v_c _ u

/-- At any time slot $t \neq t_v$, node $v$ is inactive and has no scheduled outgoing
transmissions in $\mathbf{A}^{(t)}$. -/
theorem nodeAction_inactive_no_send [Finite V] {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) {t : ℕ} {v : V}
    (ht : t ≠ nodeActiveSlot G v_c v) (u : V) :
    transmissionMatrix G I v_c t v u = 0 := by
  have hle := transmissionMatrix_le_one G I v_c t v u
  have hne : transmissionMatrix G I v_c t v u ≠ 1 := by
    intro h1
    rcases (transmissionMatrix_eq_one_iff_rootParent hI t v u).mp h1 with ⟨_, ht2, hdist, _⟩
    rw [(hI.numTimeSlots_eq hv_c).1] at ht2 hdist
    rw [nodeActiveSlot_def] at ht
    omega
  omega

variable [Fintype V]

/-- The receiving set $\mathcal{R}_v = \{u \in \mathcal{V} \mid \mathbf{A}^{(t_v - 1)}_{u, v} = 1\}$
constructed in lines 17–21 of Algorithm 1 `NodeAction` at node $v$'s active slot
$t_v = \epsilon(\mathcal{G}) - d_{\mathcal{G}}(v, v_c) + 1$
(Section III-C, lines 343–345, 378–383). -/
noncomputable def receivingSet (G I : SimpleGraph V) (v_c v : V) : Finset V :=
  Finset.univ.filter fun u ↦
    transmissionMatrix G I v_c (nodeActiveSlot G v_c v - 1) u v = 1

@[simp]
theorem mem_receivingSet_iff (G I : SimpleGraph V) (v_c v u : V) :
    u ∈ receivingSet G I v_c v ↔
      transmissionMatrix G I v_c (nodeActiveSlot G v_c v - 1) u v = 1 := by
  simp [receivingSet]

/-- When $v_c \in \mathrm{center}(\mathcal{G})$ and $\mathcal{I}$ is a breadth-first tree rooted at
$v_c$, a node $u$ belongs to $\mathcal{R}_v$ if and only if $u$ is adjacent to $v$ in $\mathcal{I}$
and lies one tier higher than $v$: $d_{\mathcal{G}}(u, v_c) = d_{\mathcal{G}}(v, v_c) + 1$
(Section III-C, line 343, and Appendix A, line 517). -/
theorem mem_receivingSet_iff_adj_and_dist {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) (v u : V) :
    u ∈ receivingSet G I v_c v ↔ I.Adj u v ∧ G.dist u v_c = G.dist v v_c + 1 := by
  rw [mem_receivingSet_iff, transmissionMatrix_eq_one_iff, mem_tierFinset_iff, mem_tierFinset_iff,
    nodeActiveSlot_def, (hI.numTimeSlots_eq hv_c).1]
  set η := graphEccentricity G
  have hle_u : G.dist u v_c ≤ η := dist_le_graphEccentricity_of_mem_center hI.connected hv_c u
  have hle_v : G.dist v v_c ≤ η := dist_le_graphEccentricity_of_mem_center hI.connected hv_c v
  constructor
  · rintro ⟨_, _, hdu, hadj, hdv⟩
    exact ⟨hadj, by omega⟩
  · rintro ⟨hadj, hdu⟩
    refine ⟨by omega, by omega, by omega, hadj, by omega⟩

/-- For any node $v$ at tier $k = d_{\mathcal{G}}(v, v_c)$, its receiving set $\mathcal{R}_v$ is
precisely $\mathcal{V}_{k+1} \cap \mathcal{N}_{\mathcal{I}}(v)$ (Appendix A, line 517). -/
theorem receivingSet_eq_tier_inter_neighborFinset {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) (v : V)
    [DecidableEq V] [DecidableRel I.Adj] :
    receivingSet G I v_c v =
      tierFinset G v_c (G.dist v v_c + 1) ∩ I.neighborFinset v := by
  ext u
  rw [mem_receivingSet_iff_adj_and_dist hI hv_c, Finset.mem_inter, mem_tierFinset_iff,
    mem_neighborFinset, adj_comm, and_comm]

/-- In a breadth-first tree $\mathcal{I}$ rooted at $v_c \in \mathrm{center}(\mathcal{G})$,
$u \in \mathcal{R}_v$ if and only if $u$ is a child of $v$ (`hI.isTree.IsChild v_c v u`). -/
theorem mem_receivingSet_iff_isChild {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) (v u : V) :
    u ∈ receivingSet G I v_c v ↔ hI.isTree.IsChild v_c v u := by
  rw [mem_receivingSet_iff_adj_and_dist hI hv_c, hI.isTree.isChild_iff_adj_and_dist_eq, adj_comm,
    dist_comm (u := v_c) (v := u), dist_comm (u := v_c) (v := v), hI.dist_eq u, hI.dist_eq v]

/-- In a breadth-first tree $\mathcal{I}$ rooted at $v_c \in \mathrm{center}(\mathcal{G})$,
$u \in \mathcal{R}_v$ if and only if $u \neq v_c$ and $v$ is the tree parent
`hI.isTree.rootParent v_c u` of $u$. -/
theorem mem_receivingSet_iff_rootParent {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) (v u : V) :
    u ∈ receivingSet G I v_c v ↔ u ≠ v_c ∧ hI.isTree.rootParent v_c u = v := by
  rw [mem_receivingSet_iff_adj_and_dist hI hv_c]
  constructor
  · rintro ⟨hadj, hdist⟩
    have hne : u ≠ v_c := by
      rintro rfl
      rw [dist_self] at hdist
      omega
    refine ⟨hne, ?_⟩
    rw [hI.isTree.rootParent_eq_iff]
    exact Or.inr ⟨hne, hadj, by rw [hI.dist_eq u, hI.dist_eq v]; omega⟩
  · rintro ⟨hne, rfl⟩
    refine ⟨hI.isTree.adj_rootParent_of_ne hne, ?_⟩
    rw [← hI.dist_eq, ← hI.dist_eq]
    exact (hI.isTree.dist_rootParent_add_one hne).symm

/-- In a breadth-first tree $\mathcal{I}$ rooted at $v_c \in \mathrm{center}(\mathcal{G})$, the
receiving set $\mathcal{R}_v$ coincides with `hI.isTree.childrenFinset v_c v` from
`PaperLib.Combinatorics.SimpleGraph.RootedTree`. -/
theorem receivingSet_eq_childrenFinset {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) [I.LocallyFinite] (v : V) :
    receivingSet G I v_c v = hI.isTree.childrenFinset v_c v := by
  ext u
  rw [mem_receivingSet_iff_isChild hI hv_c, hI.isTree.mem_childrenFinset_iff]

/-- At the optimal root $v_c \in \mathrm{center}(\mathcal{G})$, the receiving set
$\mathcal{R}_{v_c}$ equals the tier-$1$ node set $\mathcal{V}_1$ (Appendix A, line 516). -/
theorem receivingSet_root_eq_tier_one {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) :
    receivingSet G I v_c v_c = tierFinset G v_c 1 := by
  ext u
  rw [mem_receivingSet_iff_adj_and_dist hI hv_c, mem_tierFinset_iff, dist_self, zero_add]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [← hI.dist_eq u] at h
  exact dist_eq_one_iff_adj.mp h

/-- Any node $v$ at the maximum tier $d_{\mathcal{G}}(v, v_c) = \epsilon(\mathcal{G})$ has no
higher-tier neighbors, so $\mathcal{R}_v = \emptyset$ (Section III-C, line 413). -/
theorem receivingSet_eq_empty_of_dist_eq_graphEccentricity {G I : SimpleGraph V} {v_c v : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center)
    (hv : G.dist v v_c = graphEccentricity G) :
    receivingSet G I v_c v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_receivingSet_iff_adj_and_dist hI hv_c] at hu
  have hle := dist_le_graphEccentricity_of_mem_center hI.connected hv_c u
  omega

/-- Every non-root node $v \neq v_c$ belongs to the receiving set of its tree parent, which
receives $v$'s transmission at slot $t_{\mathrm{parent}(v)} = t_v + 1$. -/
theorem mem_receivingSet_rootParent {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) {v : V} (hv : v ≠ v_c) :
    v ∈ receivingSet G I v_c (hI.isTree.rootParent v_c v) :=
  (mem_receivingSet_iff_rootParent hI hv_c _ _).mpr ⟨hv, rfl⟩

end NodeActionReceivingSet

/-! ### 2. Time-Slotted `NodeAction` Execution and Proof of Proposition 1 -/

section RecursiveAggregationAndProposition1

variable {V : Type*} [Fintype V]

/-- Synchronous time-slotted execution of Algorithm 1 `NodeAction` (Section III-C, lines 374–386):
at each slot $t + 1$, every node $v$ checks whether $t + 1 = t_v = \epsilon(\mathcal{G}) -
d_{\mathcal{G}}(v, v_c) + 1$; if so, it aggregates $\lambda_v \mathbf{w}_v +
\sum_{u : \mathbf{A}^{(t)}_{u, v} = 1} \mathbf{w}_u^{(t)}$ from messages sent in slot $t$,
and otherwise retains its previous state. -/
noncomputable def nodeActionState {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (G I : SimpleGraph V) (v_c : V) (weights : V → ℝ) (localUpdate : V → W) :
    ℕ → V → W
  | 0, _ => 0
  | t + 1, v =>
    if t + 1 = nodeActiveSlot G v_c v then
      weights v • localUpdate v +
        ∑ u ∈ Finset.univ.filter (fun u ↦ transmissionMatrix G I v_c t u v = 1),
          nodeActionState G I v_c weights localUpdate t u
    else
      nodeActionState G I v_c weights localUpdate t v

/-- Once node $v$ executes `NodeAction` at its active slot $t_v$, its aggregated state remains
constant for all subsequent slots $t \ge t_v$. -/
theorem nodeActionState_eq_of_ge {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (G I : SimpleGraph V) (v_c : V) (weights : V → ℝ) (localUpdate : V → W)
    {t : ℕ} {v : V} (ht : nodeActiveSlot G v_c v ≤ t) :
    nodeActionState G I v_c weights localUpdate t v =
      nodeActionState G I v_c weights localUpdate (nodeActiveSlot G v_c v) v := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hne : k + 1 ≠ nodeActiveSlot G v_c v := by omega
    change (if k + 1 = nodeActiveSlot G v_c v then _ else _) = _
    simp only [hne, ↓reduceIte]
    exact ih

/-- At its active slot $t_v$, `nodeActionState` satisfies the exact bottom-up aggregation
recurrence of Algorithm 1 line 23 (Section III-C, line 385):
$\mathbf{w}_v^{\mathsf{aggr}} = \lambda_v \mathbf{w}_v +
\sum_{u \in \mathcal{R}_v} \mathbf{w}_u^{\mathsf{aggr}}$. -/
theorem nodeActionState_active_rec {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center)
    (weights : V → ℝ) (localUpdate : V → W) (v : V) :
    nodeActionState G I v_c weights localUpdate (nodeActiveSlot G v_c v) v =
      weights v • localUpdate v +
        ∑ u ∈ receivingSet G I v_c v,
          nodeActionState G I v_c weights localUpdate (nodeActiveSlot G v_c u) u := by
  set t₀ := graphEccentricity G - G.dist v v_c
  have hslot : nodeActiveSlot G v_c v = t₀ + 1 := rfl
  rw [hslot]
  change (if t₀ + 1 = nodeActiveSlot G v_c v then _ else _) = _
  simp only [hslot, ↓reduceIte]
  have hfilt :
      (Finset.univ.filter fun u ↦ transmissionMatrix G I v_c t₀ u v = 1) =
        receivingSet G I v_c v := by
    ext u
    simp [receivingSet, hslot]
  rw [hfilt]
  refine congrArg (weights v • localUpdate v + ·) (Finset.sum_congr rfl fun u hu ↦ ?_)
  have hdu : G.dist u v_c = G.dist v v_c + 1 :=
    (mem_receivingSet_iff_adj_and_dist hI hv_c v u).mp hu |>.2
  have hle_u : G.dist u v_c ≤ graphEccentricity G :=
    dist_le_graphEccentricity_of_mem_center hI.connected hv_c u
  have huslot : t₀ = nodeActiveSlot G v_c u := by
    rw [nodeActiveSlot_def]
    omega
  rw [huslot]

/-- The finite rooted subtree (sector) below node $v$ in a tree $\mathcal{I}$ rooted at $v_c$,
consisting of all nodes $w \in \mathcal{V}$ whose unique path in $\mathcal{I}$ to $v_c$ passes
through $v$. -/
noncomputable def subtreeFinset {I : SimpleGraph V} (hT : I.IsTree) (v_c v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ w ∈ hT.sector v_c v

@[simp]
theorem mem_subtreeFinset_iff {I : SimpleGraph V} (hT : I.IsTree) (v_c v w : V) :
    w ∈ subtreeFinset hT v_c v ↔ hT.IsAncestor v_c v w := by
  classical
  simp [subtreeFinset]

theorem self_mem_subtreeFinset {I : SimpleGraph V} (hT : I.IsTree) (v_c v : V) :
    v ∈ subtreeFinset hT v_c v := by
  simp

/-- At the root node $v_c$, the rooted subtree is the entire swarm vertex set $\mathcal{V}$. -/
@[simp]
theorem subtreeFinset_root {I : SimpleGraph V} (hT : I.IsTree) (v_c : V) :
    subtreeFinset hT v_c v_c = Finset.univ := by
  ext w
  simp

/-- A parent node $v$ never belongs to the subtree of any node $u \in \mathcal{R}_v$. -/
theorem notMem_subtreeFinset_of_mem_receivingSet {G I : SimpleGraph V} {v_c v u : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center)
    (hu : u ∈ receivingSet G I v_c v) :
    v ∉ subtreeFinset hI.isTree v_c u := by
  rw [mem_subtreeFinset_iff]
  exact hI.isTree.notMem_sector_of_isChild
    ((mem_receivingSet_iff_isChild hI hv_c v u).mp hu)

/-- Distinct children $u_1, u_2 \in \mathcal{R}_v$ have disjoint subtrees. -/
theorem disjoint_subtreeFinset_of_mem_receivingSet {G I : SimpleGraph V} {v_c v u₁ u₂ : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center)
    (hu₁ : u₁ ∈ receivingSet G I v_c v) (hu₂ : u₂ ∈ receivingSet G I v_c v)
    (hne : u₁ ≠ u₂) :
    Disjoint (subtreeFinset hI.isTree v_c u₁) (subtreeFinset hI.isTree v_c u₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_subtreeFinset_iff] at hw₁ hw₂
  exact Set.disjoint_left.mp
    (hI.isTree.disjoint_sector_of_isChild_ne
      ((mem_receivingSet_iff_isChild hI hv_c v u₁).mp hu₁)
      ((mem_receivingSet_iff_isChild hI hv_c v u₂).mp hu₂) hne) hw₁ hw₂

/-- The subtree below $v$ decomposes into $\{v\}$ and the disjoint union of the subtrees of all
$u \in \mathcal{R}_v$. -/
theorem subtreeFinset_eq_insert_biUnion_receivingSet [DecidableEq V] {G I : SimpleGraph V}
    {v_c : V} (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) (v : V) :
    subtreeFinset hI.isTree v_c v =
      insert v ((receivingSet G I v_c v).biUnion (subtreeFinset hI.isTree v_c)) := by
  ext w
  simp only [mem_subtreeFinset_iff, Finset.mem_insert, Finset.mem_biUnion,
    mem_receivingSet_iff_isChild hI hv_c]
  have hsec := Set.ext_iff.mp (hI.isTree.sector_eq_insert_biUnion_children v_c v) w
  simpa [IsTree.mem_sector_iff, IsTree.mem_children_iff] using hsec

/-- The locally aggregated model parameter vector $\mathbf{w}_v^{\mathsf{aggr}}$ over the rooted
subtree below node $v$ (Section III-C, lines 344–345, 385, and Appendix A, lines 516–518). -/
noncomputable def aggregatedModel {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {I : SimpleGraph V} (hT : I.IsTree) (v_c : V)
    (weights : V → ℝ) (localUpdate : V → W) (v : V) : W :=
  ∑ w ∈ subtreeFinset hT v_c v, weights w • localUpdate w

theorem aggregatedModel_def {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {I : SimpleGraph V} (hT : I.IsTree) (v_c : V)
    (weights : V → ℝ) (localUpdate : V → W) (v : V) :
    aggregatedModel hT v_c weights localUpdate v =
      ∑ w ∈ subtreeFinset hT v_c v, weights w • localUpdate w := rfl

/-- **Algorithm 1, line 23 (`NodeAction` local aggregation recurrence, Section III-C, line 385,
and Appendix A, line 517)**: For every node $v \in \mathcal{V}$, the locally aggregated model
satisfies
$\mathbf{w}_v^{\mathsf{aggr}} = \lambda_v \mathbf{w}_v +
\sum_{u \in \mathcal{R}_v} \mathbf{w}_u^{\mathsf{aggr}}$. -/
theorem aggregatedModel_eq_add_sum_receivingSet {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center)
    (weights : V → ℝ) (localUpdate : V → W) (v : V) :
    aggregatedModel hI.isTree v_c weights localUpdate v =
      weights v • localUpdate v +
        ∑ u ∈ receivingSet G I v_c v,
          aggregatedModel hI.isTree v_c weights localUpdate u := by
  classical
  rw [aggregatedModel_def, subtreeFinset_eq_insert_biUnion_receivingSet hI hv_c v]
  have hv_notMem :
      v ∉ (receivingSet G I v_c v).biUnion (subtreeFinset hI.isTree v_c) := by
    rw [Finset.mem_biUnion]
    rintro ⟨u, hu, hvu⟩
    exact notMem_subtreeFinset_of_mem_receivingSet hI hv_c hu hvu
  have hdisj :
      ((receivingSet G I v_c v : Finset V) : Set V).PairwiseDisjoint
        (subtreeFinset hI.isTree v_c) :=
    fun u₁ hu₁ u₂ hu₂ hne ↦ disjoint_subtreeFinset_of_mem_receivingSet hI hv_c hu₁ hu₂ hne
  rw [Finset.sum_insert hv_notMem, Finset.sum_biUnion hdisj]
  rfl

/-- **Appendix A, tier-form local aggregation identity (line 517)**: For every node
$v \in \mathcal{V}$ at tier $k = d_{\mathcal{G}}(v, v_c)$,
$\mathbf{w}_v^{\mathsf{aggr}} = \lambda_v \mathbf{w}_v +
\sum_{u \in \mathcal{V}_{k+1} \cap \mathcal{N}_{\mathcal{I}}(v)} \mathbf{w}_u^{\mathsf{aggr}}$. -/
theorem aggregatedModel_eq_add_sum_tier_inter_neighborFinset
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center)
    (weights : V → ℝ) (localUpdate : V → W) (v : V)
    [DecidableEq V] [DecidableRel I.Adj] :
    aggregatedModel hI.isTree v_c weights localUpdate v =
      weights v • localUpdate v +
        ∑ u ∈ tierFinset G v_c (G.dist v v_c + 1) ∩ I.neighborFinset v,
          aggregatedModel hI.isTree v_c weights localUpdate u := by
  rw [← receivingSet_eq_tier_inter_neighborFinset hI hv_c v]
  exact aggregatedModel_eq_add_sum_receivingSet hI hv_c weights localUpdate v

/-- For any node $v$ at the maximum tier $d_{\mathcal{G}}(v, v_c) = \epsilon(\mathcal{G})$,
its locally aggregated update is simply its weighted local update $\lambda_v \mathbf{w}_v$
(Section III-C, line 413). -/
theorem aggregatedModel_of_dist_eq_graphEccentricity {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {G I : SimpleGraph V} {v_c v : V} (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center)
    (hv : G.dist v v_c = graphEccentricity G)
    (weights : V → ℝ) (localUpdate : V → W) :
    aggregatedModel hI.isTree v_c weights localUpdate v = weights v • localUpdate v := by
  rw [aggregatedModel_eq_add_sum_receivingSet hI hv_c weights localUpdate v,
    receivingSet_eq_empty_of_dist_eq_graphEccentricity hI hv_c hv, Finset.sum_empty, add_zero]

/-- Any family of vectors `aggr : V → W` satisfying the bottom-up `NodeAction` aggregation
recurrence $\mathbf{w}_v^{\mathsf{aggr}} = \lambda_v \mathbf{w}_v +
\sum_{u \in \mathcal{R}_v} \mathbf{w}_u^{\mathsf{aggr}}$ for all $v \in \mathcal{V}$ is uniquely
equal to `aggregatedModel hI.isTree v_c weights localUpdate`. -/
theorem eq_aggregatedModel_of_rec {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center)
    (weights : V → ℝ) (localUpdate : V → W) (aggr : V → W)
    (hrec : ∀ v : V, aggr v = weights v • localUpdate v + ∑ u ∈ receivingSet G I v_c v, aggr u) :
    ∀ v : V, aggr v = aggregatedModel hI.isTree v_c weights localUpdate v := by
  set η := graphEccentricity G
  suffices ∀ m v, η - G.dist v v_c = m →
      aggr v = aggregatedModel hI.isTree v_c weights localUpdate v from
    fun v ↦ this (η - G.dist v v_c) v rfl
  intro m
  induction m with
  | zero =>
    intro v hm
    have hle : G.dist v v_c ≤ η := dist_le_graphEccentricity_of_mem_center hI.connected hv_c v
    have hdist : G.dist v v_c = η := by omega
    simp [hrec v, aggregatedModel_eq_add_sum_receivingSet hI hv_c weights localUpdate v,
      receivingSet_eq_empty_of_dist_eq_graphEccentricity hI hv_c hdist]
  | succ m ih =>
    intro v hm
    rw [hrec v, aggregatedModel_eq_add_sum_receivingSet hI hv_c weights localUpdate v]
    refine congrArg (weights v • localUpdate v + ·) (Finset.sum_congr rfl fun u hu ↦ ?_)
    have hdu : G.dist u v_c = G.dist v v_c + 1 :=
      (mem_receivingSet_iff_adj_and_dist hI hv_c v u).mp hu |>.2
    exact ih u (by omega)

/-- Exact equivalence between the time-slotted execution of Algorithm 1 `NodeAction` at each
node's active slot $t_v$ and the subtree-sum model `aggregatedModel`. -/
theorem nodeActionState_eq_aggregatedModel {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center)
    (weights : V → ℝ) (localUpdate : V → W) (v : V) :
    nodeActionState G I v_c weights localUpdate (nodeActiveSlot G v_c v) v =
      aggregatedModel hI.isTree v_c weights localUpdate v :=
  eq_aggregatedModel_of_rec hI hv_c weights localUpdate
    (fun u ↦ nodeActionState G I v_c weights localUpdate (nodeActiveSlot G v_c u) u)
    (nodeActionState_active_rec hI hv_c weights localUpdate) v

/-- The globally aggregated model computed by the root UAV $v_c$ at the end of step 4:
$\mathbf{w}^{(r)} = \lambda_{v_c} \mathbf{w}_{v_c} +
\sum_{v \in \mathcal{V}_1} \mathbf{w}_v^{\mathsf{aggr}}$ (Section III-C, line 413, and Appendix A,
line 516). -/
noncomputable def rootAggregatedModel {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {I : SimpleGraph V} (hT : I.IsTree) (v_c : V)
    (weights : V → ℝ) (localUpdate : V → W) : W :=
  weights v_c • localUpdate v_c +
    ∑ v ∈ tierFinset I v_c 1, aggregatedModel hT v_c weights localUpdate v

theorem rootAggregatedModel_def {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {I : SimpleGraph V} (hT : I.IsTree) (v_c : V)
    (weights : V → ℝ) (localUpdate : V → W) :
    rootAggregatedModel hT v_c weights localUpdate =
      weights v_c • localUpdate v_c +
        ∑ v ∈ tierFinset I v_c 1, aggregatedModel hT v_c weights localUpdate v := rfl

/-- The root aggregation formula coincides with `aggregatedModel` evaluated at the root $v_c$. -/
theorem rootAggregatedModel_eq_aggregatedModel_root {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center)
    (weights : V → ℝ) (localUpdate : V → W) :
    rootAggregatedModel hI.isTree v_c weights localUpdate =
      aggregatedModel hI.isTree v_c weights localUpdate v_c := by
  rw [rootAggregatedModel_def,
    aggregatedModel_eq_add_sum_receivingSet hI hv_c weights localUpdate v_c,
    receivingSet_root_eq_tier_one hI hv_c, hI.tierFinset_eq 1]

/-- **Proposition 1, property `R1` (closed-form root aggregation, Appendix A,
lines 516–518)**:
$\lambda_{v_c} \mathbf{w}_{v_c} + \sum_{v \in \mathcal{V}_1} \mathbf{w}_v^{\mathsf{aggr}} =
\sum_{v \in \mathcal{V}} \lambda_v \mathbf{w}_v$. -/
theorem proposition1_R1_rootAggregatedModel {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center)
    (weights : V → ℝ) (localUpdate : V → W) :
    rootAggregatedModel hI.isTree v_c weights localUpdate =
      globalModelUpdate weights localUpdate := by
  rw [rootAggregatedModel_eq_aggregatedModel_root hI hv_c, aggregatedModel_def,
    subtreeFinset_root, globalModelUpdate_def]

/-- **Proposition 1, property `R1` (`\label{the1}`, Section III-C, line 401, and Appendix A,
lines 516–518)**: At the end of global round $r$ (slot $\eta + 1$, immediately following the
$\eta = \epsilon(\mathcal{I})$ scheduled transmission slots), executing `NodeAction` in
Algorithm 1 produces at the root node $v_c$ a globally aggregated model equal to Eq. (2):
$\sum_{v \in \mathcal{V}} \lambda_v \mathbf{w}_v$. -/
theorem proposition1_R1 {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center)
    (weights : V → ℝ) (localUpdate : V → W) :
    nodeActionState G I v_c weights localUpdate (numTimeSlots I + 1) v_c =
      globalModelUpdate weights localUpdate := by
  have hslot : numTimeSlots I + 1 = nodeActiveSlot G v_c v_c := by
    rw [nodeActiveSlot_root, (hI.numTimeSlots_eq hv_c).1]
  rw [hslot, nodeActionState_eq_aggregatedModel hI hv_c, aggregatedModel_def,
    subtreeFinset_root, globalModelUpdate_def]

omit [Fintype V] in
/-- **Proposition 1, property `R2` (`\label{the1}`, Section III-C, line 402, and Appendix A,
line 519)**: When $v_c \in \mathrm{center}(\mathcal{G})$ and $\mathcal{I}$ is a breadth-first
tree of $\mathcal{G}$ rooted at $v_c$, Algorithm 1 achieves the minimum transmission time
$T_{\mathsf{trans}} = \eta \Delta t = \epsilon(\mathcal{I})\Delta t =
\epsilon(\mathcal{G})\Delta t = T^*$. -/
theorem proposition1_R2 {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) (Δt : ℝ) :
    (numTimeSlots I : ℝ) * Δt = minTransmissionTime G Δt := by
  rw [numTimeSlots_def, minTransmissionTime_def, hI.graphEccentricity_eq hv_c]

/-- **Proposition 1, property `R3` (`\label{the1}`, Section III-C, line 403, and Appendix A,
line 520)**: When $v_c \in \mathrm{center}(\mathcal{G})$ and $\mathcal{I}$ is a breadth-first
tree of $\mathcal{G}$ rooted at $v_c$, Algorithm 1 schedules the minimum number of transmitted
messages
$N_{\mathsf{trans}} = \sum_{t=1}^{\eta} \sum_{i, j \in \mathcal{V}} [\mathbf{A}^{(t)}_{i, j} = 1]
= |\mathcal{V}| - 1 = N^*$. -/
theorem proposition1_R3 {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) :
    totalTransmissions G I v_c = minTransmittedMessages V :=
  totalTransmissions_eq_minTransmittedMessages hI hv_c

/-- **Proposition 1 (`\label{the1}`, Section III-C, lines 398–405, and Appendix A, lines
505–521)**: At the end of global round $r$, for any breadth-first tree $\mathcal{I}$ of
$\mathcal{G}$ rooted at an optimal root node $v_c \in \mathrm{center}(\mathcal{G})$, the
transmission scheduling scheme in Algorithm 1 simultaneously achieves:
- `R1`: a globally aggregated model computed by `NodeAction` equal to Eq. (2) (`globalModelUpdate`),
- `R2`: the minimum transmission time $T^* = \epsilon(\mathcal{G})\Delta t$ (`minTransmissionTime`),
- `R3`: the minimum number of transmitted messages $N^* = |\mathcal{V}| - 1$
  (`minTransmittedMessages`). -/
theorem proposition1_scheduler_optimality
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center)
    (weights : V → ℝ) (localUpdate : V → W) (Δt : ℝ) :
    nodeActionState G I v_c weights localUpdate (numTimeSlots I + 1) v_c =
        globalModelUpdate weights localUpdate ∧
      (numTimeSlots I : ℝ) * Δt = minTransmissionTime G Δt ∧
      totalTransmissions G I v_c = minTransmittedMessages V :=
  ⟨proposition1_R1 hI hv_c weights localUpdate,
    proposition1_R2 hI hv_c Δt,
    proposition1_R3 hI hv_c⟩

/-- Canonical end-to-end instantiation of Proposition 1 on any finite connected
swarm graph $\mathcal{G}$ using the selected optimal root
$v_c = \mathrm{selectRootNode}(\mathcal{G}) \in \mathrm{center}(\mathcal{G})$ and its canonical
breadth-first spanning tree $\mathcal{I} = \mathrm{bfsTree}(hG, v_c)$. -/
theorem proposition1_canonical_scheduler
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {G : SimpleGraph V} (hG : G.Connected)
    (weights : V → ℝ) (localUpdate : V → W) (Δt : ℝ) :
    have : Nonempty V := hG.nonempty
    let v_c := selectRootNode G
    let I := bfsTree hG v_c
    nodeActionState G I v_c weights localUpdate (numTimeSlots I + 1) v_c =
        globalModelUpdate weights localUpdate ∧
      (numTimeSlots I : ℝ) * Δt = minTransmissionTime G Δt ∧
      totalTransmissions G I v_c = minTransmittedMessages V := by
  have : Nonempty V := hG.nonempty
  exact proposition1_scheduler_optimality
    (isBfsTree_bfsTree hG (selectRootNode G))
    (selectRootNode_mem_center G)
    weights localUpdate Δt

end RecursiveAggregationAndProposition1

end Papers.arxiv_2405_00681
