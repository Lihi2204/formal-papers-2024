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

public import Papers.arxiv_2405_00681.Optimality

/-!
# Concrete 8-UAV Swarm Verification and Optimal-Root Sharpness Witness

This module provides concrete intended-domain witnesses and sharpness checks for the scheduling
framework of Duc N. M. Hoang, Vu Tuan Truong, Hung Duy Le, and Long Bao Le, *"Delay and Overhead
Efficient Transmission Scheduling for Federated Learning in UAV Swarms"* (`arXiv:2405.00681v1`):

1. **Concrete 8-UAV Swarm Verification (Section II-D, lines 261–267, and Section III-C, line
   413)**:
   - Formalization of the 8-node UAV swarm topology $\mathcal{G}_{\mathsf{ex}}$
     (`exampleSwarmGraph`, reconstructed from the compiled text describing Figs. 2 and 3; the
     external PDF figure files are not included in the TeX source archive) and breadth-first tree
     $\mathcal{I}_{\mathsf{ex}}$ (`exampleBfsTree`) on `Fin 8` ($0 = v_c, 1 = v_1, \dots,
     7 = v_7$).
   - Verifies $\mathcal{V}_1 = \{v_1, v_4, v_6, v_7\}$, $\mathcal{V}_2 = \{v_2, v_3, v_5\}$,
     $v_c \in \mathrm{center}(\mathcal{G}_{\mathsf{ex}})$,
     $\epsilon(\mathcal{G}_{\mathsf{ex}}) = \epsilon(\mathcal{I}_{\mathsf{ex}}) = 2$,
     $T_{\mathsf{trans}} = 2\Delta t$, $N_{\mathsf{trans}} = 7$ (strictly below the SPF unicast
     count $10$), and end-to-end execution of Algorithm 1 `NodeAction`
     (`exampleSwarm_proposition1`).
2. **Sharpness of Optimal Root Selection ($v_c \in \mathrm{center}(\mathcal{G})$)**:
   - On the 3-node path $P_3$ (`pathThreeGraph` on `Fin 3`), choosing the non-central endpoint
     $v_c = 0 \notin \mathrm{center}(P_3)$ still yields a valid breadth-first tree
     $\mathcal{I} = P_3$, but Algorithm 1 sets $\eta = \epsilon(\mathcal{I}) = 1 < 2 =
     \epsilon(0)$, so node $2$ is never scheduled: `totalTransmissions` drops to $1 \neq 2 = N^*$
     and `nodeActionState` omits node $2$'s update (`pathThree_noncenter_fails_R1_R3`).

## Main declarations

- `Papers.arxiv_2405_00681.exampleParentMap`
- `Papers.arxiv_2405_00681.exampleBfsTree`
- `Papers.arxiv_2405_00681.exampleSwarmGraph`
- `Papers.arxiv_2405_00681.isBfsTree_exampleBfsTree`
- `Papers.arxiv_2405_00681.mem_center_exampleSwarmGraph`
- `Papers.arxiv_2405_00681.tierFinset_example_one`
- `Papers.arxiv_2405_00681.tierFinset_example_two`
- `Papers.arxiv_2405_00681.graphEccentricity_exampleSwarmGraph`
- `Papers.arxiv_2405_00681.totalTransmissions_exampleBfsTree`
- `Papers.arxiv_2405_00681.spfTransmissions_exampleSwarmGraph`
- `Papers.arxiv_2405_00681.exampleSwarm_proposition1`
- `Papers.arxiv_2405_00681.pathThreeGraph`
- `Papers.arxiv_2405_00681.pathThree_noncenter_fails_R1_R3`

## Source correspondence

- Section II-D (`main.tex`, lines 261–267) and Section III-C
  (lines 411–414): 8-UAV swarm verification (`exampleSwarmGraph`, `exampleBfsTree`,
  `exampleSwarm_proposition1`, `spfTransmissions_exampleSwarmGraph`).
- Section III-A & Appendix A (lines 306–319, 509–521): sharpness of $v_c \in
  \mathrm{center}(\mathcal{G})$ (`pathThreeGraph`, `pathThree_noncenter_fails_R1_R3`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_00681

open SimpleGraph
open scoped BigOperators

/-! ### 1. Concrete 8-UAV Swarm Verification -/

section EightUavExample

/-- The parent map of the 8-UAV breadth-first tree $\mathcal{I}_{\mathsf{ex}}$ rooted at
$v_c = 0$ (Section II-D, lines 261–267, and Section III-C, line 413), where vertex $0$ is $v_c$
and vertices $1, \dots, 7$ are $v_1, \dots, v_7$:
- $0 \mapsto 0$,
- Tier-1 nodes $\{1, 4, 6, 7\} \mapsto 0$,
- Tier-2 nodes $\{2, 3\} \mapsto 1$ and $5 \mapsto 6$. -/
def exampleParentMap : Fin 8 → Fin 8
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 6
  | 6 => 0
  | 7 => 0

/-- The 8-UAV breadth-first spanning tree $\mathcal{I}_{\mathsf{ex}}$
(Section III-C, line 413). -/
def exampleBfsTree : SimpleGraph (Fin 8) :=
  graphOfParentMap exampleParentMap

instance instDecidableRelExampleBfsTree : DecidableRel exampleBfsTree.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (exampleParentMap u = v ∨ exampleParentMap v = u)))

/-- $\mathcal{I}_{\mathsf{ex}}$ is a tree on `Fin 8`. -/
theorem isTree_exampleBfsTree : exampleBfsTree.IsTree :=
  isTree_graphOfParentMap (r := (0 : Fin 8)) rfl fun v ↦ ⟨2, by revert v; decide⟩

/-- Undirected adjacency relation of the 8-UAV swarm network $\mathcal{G}_{\mathsf{ex}}$
reconstructed from Section II-D (lines 264, 266) and Section III-C (line 413), containing the
tree edges of $\mathcal{I}_{\mathsf{ex}}$ together with the non-tree edges $\{v_4, v_6\} = \{4, 6\}$
(from the non-shortest path $(v_5, v_6, v_4, v_c)$ in line 264) and $\{v_2, v_3\} = \{2, 3\}$. -/
def exampleSwarmAdj (u v : Fin 8) : Bool :=
  (u != v && (exampleParentMap u == v || exampleParentMap v == u)) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 4 && v == 6) || (u == 6 && v == 4)

/-- The 8-UAV swarm communication graph $\mathcal{G}_{\mathsf{ex}}$
(Section II-D, lines 261–267, and Section III-C, line 413). -/
def exampleSwarmGraph : SimpleGraph (Fin 8) where
  Adj u v := exampleSwarmAdj u v = true
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro u; revert u; decide⟩

instance instDecidableRelExampleSwarmGraph : DecidableRel exampleSwarmGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (exampleSwarmAdj u v = true))

/-- $\mathcal{I}_{\mathsf{ex}}$ is a subgraph of $\mathcal{G}_{\mathsf{ex}}$. -/
theorem exampleBfsTree_le_exampleSwarmGraph : exampleBfsTree ≤ exampleSwarmGraph := by
  have h : ∀ u v : Fin 8, exampleBfsTree.Adj u v → exampleSwarmGraph.Adj u v := by decide
  exact fun {u v} hadj ↦ h u v hadj

/-- The 8-UAV swarm graph $\mathcal{G}_{\mathsf{ex}}$ is connected. -/
theorem exampleSwarmGraph_connected : exampleSwarmGraph.Connected :=
  isTree_exampleBfsTree.connected.mono exampleBfsTree_le_exampleSwarmGraph

/-- Exact hop distances $d(u, v_c)$ to the root $v_c = 0$ in both $\mathcal{I}_{\mathsf{ex}}$ and
$\mathcal{G}_{\mathsf{ex}}$:
- $d(0, 0) = 0$,
- $d(v, 0) = 1$ for $v \in \mathcal{V}_1 = \{1, 4, 6, 7\}$,
- $d(v, 0) = 2$ for $v \in \mathcal{V}_2 = \{2, 3, 5\}$. -/
def exampleTierMap : Fin 8 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 1

private theorem exampleTierMap_step :
    ∀ x y : Fin 8, exampleSwarmGraph.Adj x y → exampleTierMap x ≤ exampleTierMap y + 1 := by
  decide

private theorem exampleSwarmGraph_dist_root_ge (u : Fin 8) :
    exampleTierMap u ≤ exampleSwarmGraph.dist u 0 := by
  obtain ⟨p, _, hp⟩ := (exampleSwarmGraph_connected u 0).exists_path_of_dist
  rw [← hp]
  have hwalk : ∀ {a b : Fin 8} (w : exampleSwarmGraph.Walk a b),
      exampleTierMap a ≤ w.length + exampleTierMap b := by
    intro a b w
    induction w with
    | nil => omega
    | @cons x y z hxy rest ih =>
      have hstep := exampleTierMap_step x y hxy
      rw [Walk.length_cons]
      omega
  simpa [exampleTierMap] using hwalk p

private theorem exampleBfsTree_adj_parent :
    ∀ u : Fin 8, u ≠ 0 → exampleBfsTree.Adj u (exampleParentMap u) := by
  decide

private theorem exampleBfsTree_dist_le_of_iterate :
    ∀ (k : ℕ) (u : Fin 8), exampleParentMap^[k] u = 0 → exampleBfsTree.dist u 0 ≤ k
  | 0, u, hu => by
    change u = 0 at hu
    rw [hu, dist_self]
  | k + 1, u, hu => by
    rw [Function.iterate_succ_apply] at hu
    by_cases h0 : u = 0
    · rw [h0, dist_self]
      omega
    · have hadj : exampleBfsTree.Adj u (exampleParentMap u) := exampleBfsTree_adj_parent u h0
      obtain ⟨w, _, hw⟩ :=
        (isTree_exampleBfsTree.connected (exampleParentMap u) 0).exists_path_of_dist
      calc
        exampleBfsTree.dist u 0 ≤ (Walk.cons hadj w).length := dist_le _
        _ = exampleBfsTree.dist (exampleParentMap u) 0 + 1 := by rw [Walk.length_cons, hw]
        _ ≤ k + 1 := Nat.add_le_add_right (exampleBfsTree_dist_le_of_iterate k _ hu) 1

private theorem exampleParentMap_iterate_tier :
    ∀ u : Fin 8, exampleParentMap^[exampleTierMap u] u = 0 := by
  decide

private theorem exampleBfsTree_dist_root_le (u : Fin 8) :
    exampleBfsTree.dist u 0 ≤ exampleTierMap u :=
  exampleBfsTree_dist_le_of_iterate (exampleTierMap u) u (exampleParentMap_iterate_tier u)

theorem exampleBfsTree_dist_root (u : Fin 8) :
    exampleBfsTree.dist u 0 = exampleTierMap u := by
  apply le_antisymm (exampleBfsTree_dist_root_le u)
  obtain ⟨p, _, hp⟩ := (isTree_exampleBfsTree.connected u 0).exists_path_of_dist
  calc
    exampleTierMap u ≤ exampleSwarmGraph.dist u 0 := exampleSwarmGraph_dist_root_ge u
    _ ≤ (p.map (Hom.ofLE exampleBfsTree_le_exampleSwarmGraph)).length := dist_le _
    _ = exampleBfsTree.dist u 0 := by rw [Walk.length_map, hp]

theorem exampleSwarmGraph_dist_root (u : Fin 8) :
    exampleSwarmGraph.dist u 0 = exampleTierMap u := by
  apply le_antisymm
  · obtain ⟨p, _, hp⟩ := (isTree_exampleBfsTree.connected u 0).exists_path_of_dist
    calc
      exampleSwarmGraph.dist u 0
        ≤ (p.map (Hom.ofLE exampleBfsTree_le_exampleSwarmGraph)).length := dist_le _
      _ = exampleBfsTree.dist u 0 := by rw [Walk.length_map, hp]
      _ = exampleTierMap u := exampleBfsTree_dist_root u
  · exact exampleSwarmGraph_dist_root_ge u

/-- $\mathcal{I}_{\mathsf{ex}}$ is a valid breadth-first tree of $\mathcal{G}_{\mathsf{ex}}$
rooted at $v_c = 0$. -/
theorem isBfsTree_exampleBfsTree : IsBfsTree exampleSwarmGraph 0 exampleBfsTree where
  le := exampleBfsTree_le_exampleSwarmGraph
  isTree := isTree_exampleBfsTree
  dist_eq u := (exampleBfsTree_dist_root u).trans (exampleSwarmGraph_dist_root u).symm

/-- In Section III-C (line 413), the tier-1 vertex set is
$\mathcal{V}_1 = \{v_1, v_4, v_6, v_7\} = \{1, 4, 6, 7\}$. -/
theorem tierFinset_example_one :
    tierFinset exampleSwarmGraph 0 1 = ({1, 4, 6, 7} : Finset (Fin 8)) := by
  ext u
  rw [mem_tierFinset_iff, exampleSwarmGraph_dist_root]
  revert u
  decide

/-- In Section III-C (line 413), the tier-2 vertex set is
$\mathcal{V}_2 = \{v_2, v_3, v_5\} = \{2, 3, 5\}$. -/
theorem tierFinset_example_two :
    tierFinset exampleSwarmGraph 0 2 = ({2, 3, 5} : Finset (Fin 8)) := by
  ext u
  rw [mem_tierFinset_iff, exampleSwarmGraph_dist_root]
  revert u
  decide

/-- The root UAV $v_c = 0$ has eccentricity $\epsilon(v_c) = 2$ in $\mathcal{G}_{\mathsf{ex}}$
(Section III-C, line 413). -/
theorem nodeEccentricity_exampleSwarmGraph_root :
    nodeEccentricity exampleSwarmGraph 0 = 2 := by
  apply le_antisymm
  · rw [nodeEccentricity_le_iff exampleSwarmGraph_connected]
    intro u
    rw [dist_comm, exampleSwarmGraph_dist_root]
    revert u
    decide
  · calc
      2 = exampleSwarmGraph.dist 0 2 := by
        rw [dist_comm, exampleSwarmGraph_dist_root]
        rfl
      _ ≤ nodeEccentricity exampleSwarmGraph 0 :=
        dist_le_nodeEccentricity exampleSwarmGraph_connected 0 2

private theorem two_le_dist_of_ne_of_not_adj {v u : Fin 8} (hne : v ≠ u)
    (hnadj : ¬exampleSwarmGraph.Adj v u) :
    2 ≤ exampleSwarmGraph.dist v u := by
  have h0 : exampleSwarmGraph.dist v u ≠ 0 :=
    fun h ↦ hne (exampleSwarmGraph_connected.dist_eq_zero_iff.mp h)
  have h1 : exampleSwarmGraph.dist v u ≠ 1 :=
    fun h ↦ hnadj (dist_eq_one_iff_adj.mp h)
  omega

private theorem exampleSwarmGraph_nonadj_witness :
    ∀ v : Fin 8,
      (v ≠ 5 ∧ ¬exampleSwarmGraph.Adj v 5) ∨ (v ≠ 2 ∧ ¬exampleSwarmGraph.Adj v 2) := by
  decide

/-- Every UAV $v \in \mathcal{V}$ in $\mathcal{G}_{\mathsf{ex}}$ has eccentricity at least $2$, so
$v_c = 0 \in \mathrm{center}(\mathcal{G}_{\mathsf{ex}})$ is an optimal root node. -/
theorem mem_center_exampleSwarmGraph : (0 : Fin 8) ∈ exampleSwarmGraph.center := by
  rw [mem_center_iff_forall_nodeEccentricity_le exampleSwarmGraph_connected]
  intro v
  rw [nodeEccentricity_exampleSwarmGraph_root]
  rcases exampleSwarmGraph_nonadj_witness v with ⟨hne, hnadj⟩ | ⟨hne, hnadj⟩
  · exact (two_le_dist_of_ne_of_not_adj hne hnadj).trans
      (dist_le_nodeEccentricity exampleSwarmGraph_connected v 5)
  · exact (two_le_dist_of_ne_of_not_adj hne hnadj).trans
      (dist_le_nodeEccentricity exampleSwarmGraph_connected v 2)

/-- In Section III-C (line 413), the minimum graph eccentricity of the 8-UAV swarm is
$\epsilon(\mathcal{G}_{\mathsf{ex}}) = \epsilon(\mathcal{I}_{\mathsf{ex}}) = 2$. -/
theorem graphEccentricity_exampleSwarmGraph :
    graphEccentricity exampleSwarmGraph = 2 ∧
      graphEccentricity exampleBfsTree = 2 := by
  have hG : graphEccentricity exampleSwarmGraph = 2 := by
    rw [← (mem_center_iff_nodeEccentricity_eq exampleSwarmGraph_connected 0).mp
      mem_center_exampleSwarmGraph, nodeEccentricity_exampleSwarmGraph_root]
  have hI : graphEccentricity exampleBfsTree = 2 := by
    rw [isBfsTree_exampleBfsTree.graphEccentricity_eq mem_center_exampleSwarmGraph, hG]
  exact ⟨hG, hI⟩

/-- In Section III-C (line 413), the total number of scheduled transmissions is
$N_{\mathsf{trans}} = |\mathcal{V}| - 1 = 7$ messages. -/
theorem totalTransmissions_exampleBfsTree :
    totalTransmissions exampleSwarmGraph exampleBfsTree 0 = 7 := by
  rw [proposition1_R3 isBfsTree_exampleBfsTree mem_center_exampleSwarmGraph,
    minTransmittedMessages_def, Fintype.card_fin]

/-- In the 8-UAV swarm, independent Shortest Path First (SPF) unicast requires $10$ transmissions
(strictly exceeding $N^* = 7$). -/
theorem spfTransmissions_exampleSwarmGraph :
    spfTransmissions exampleSwarmGraph 0 = 10 := by
  rw [spfTransmissions_def]
  have hcongr : ∑ v : Fin 8, exampleSwarmGraph.dist v 0 = ∑ v : Fin 8, exampleTierMap v :=
    Finset.sum_congr rfl fun v _ ↦ exampleSwarmGraph_dist_root v
  rw [hcongr]
  decide

/-- Concrete verification of Proposition 1 on the 8-UAV swarm
(Section III-C, line 413):
- `R1`: executing Algorithm 1 `NodeAction` produces at $v_c = 0$ (after $2$ transmission slots) the
  exact global model update $\sum_{v \in \mathcal{V}} \lambda_v \mathbf{w}_v$,
- `R2`: the transmission delay is $T_{\mathsf{trans}} = 2\Delta t = T^*$,
- `R3`: the communication overhead is $N_{\mathsf{trans}} = 7 = N^*$. -/
theorem exampleSwarm_proposition1 {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (weights : Fin 8 → ℝ) (localUpdate : Fin 8 → W) (Δt : ℝ) :
    nodeActionState exampleSwarmGraph exampleBfsTree 0 weights localUpdate 3 0 =
        globalModelUpdate weights localUpdate ∧
      (numTimeSlots exampleBfsTree : ℝ) * Δt = 2 * Δt ∧
      totalTransmissions exampleSwarmGraph exampleBfsTree 0 = 7 := by
  obtain ⟨hR1, hR2, _⟩ :=
    proposition1_scheduler_optimality isBfsTree_exampleBfsTree
      mem_center_exampleSwarmGraph weights localUpdate Δt
  have hslots : numTimeSlots exampleBfsTree = 2 := graphEccentricity_exampleSwarmGraph.2
  refine ⟨?_, ?_, totalTransmissions_exampleBfsTree⟩
  · simpa [hslots] using hR1
  · rw [hR2, minTransmissionTime_def, graphEccentricity_exampleSwarmGraph.1, Nat.cast_ofNat]

end EightUavExample

/-! ### 2. Sharpness of Optimal Root Selection ($v_c \in \mathrm{center}(\mathcal{G})$) -/

section OptimalRootSharpness

/-- Parent map of the 3-node path $P_3$ ($0 - 1 - 2$) rooted at endpoint $0$. -/
def pathThreeParentMap : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- The 3-node path graph $P_3$ ($0 - 1 - 2$) on `Fin 3`. -/
def pathThreeGraph : SimpleGraph (Fin 3) :=
  graphOfParentMap pathThreeParentMap

instance instDecidableRelPathThreeGraph : DecidableRel pathThreeGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (pathThreeParentMap u = v ∨ pathThreeParentMap v = u)))

theorem isTree_pathThreeGraph : pathThreeGraph.IsTree :=
  isTree_graphOfParentMap (r := (0 : Fin 3)) rfl fun v ↦ ⟨2, by revert v; decide⟩

/-- $P_3$ is a valid breadth-first tree of itself rooted at the non-central endpoint $0$. -/
theorem isBfsTree_pathThreeGraph_zero : IsBfsTree pathThreeGraph 0 pathThreeGraph where
  le := le_rfl
  isTree := isTree_pathThreeGraph
  dist_eq _ := rfl

private theorem pathThreeGraph_dist_one (u : Fin 3) :
    pathThreeGraph.dist 1 u ≤ 1 := by
  fin_cases u
  · exact (dist_eq_one_iff_adj.mpr (by decide)).le
  · simp
  · exact (dist_eq_one_iff_adj.mpr (by decide)).le

private theorem pathThreeGraph_dist_zero_two : pathThreeGraph.dist 0 2 = 2 := by
  have hle : pathThreeGraph.dist 0 2 ≤ 2 := by
    have h01 : pathThreeGraph.Adj 0 1 := by decide
    have h12 : pathThreeGraph.Adj 1 2 := by decide
    exact dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))
  have h0 : pathThreeGraph.dist 0 2 ≠ 0 :=
    fun h ↦ by
      have := isTree_pathThreeGraph.connected.dist_eq_zero_iff.mp h
      contradiction
  have h1 : pathThreeGraph.dist 0 2 ≠ 1 :=
    fun h ↦ by
      have hadj : pathThreeGraph.Adj 0 2 := dist_eq_one_iff_adj.mp h
      revert hadj
      decide
  omega

private theorem pathThreeGraph_dist_root (u : Fin 3) :
    pathThreeGraph.dist u 0 = u.val := by
  fin_cases u
  · simp
  · exact dist_eq_one_iff_adj.mpr (by decide)
  · rw [dist_comm]
    exact pathThreeGraph_dist_zero_two

/-- The minimum graph eccentricity of $P_3$ is $\epsilon(P_3) = 1$, achieved at the midpoint $1$,
while the endpoint $0$ has eccentricity $\epsilon(0) = 2$ and hence
$0 \notin \mathrm{center}(P_3)$. -/
theorem graphEccentricity_pathThreeGraph :
    graphEccentricity pathThreeGraph = 1 ∧ (0 : Fin 3) ∉ pathThreeGraph.center := by
  have hconn := isTree_pathThreeGraph.connected
  have hecc1 : nodeEccentricity pathThreeGraph 1 = 1 := by
    apply le_antisymm
    · exact (nodeEccentricity_le_iff hconn 1 1).mpr pathThreeGraph_dist_one
    · have hadj : pathThreeGraph.Adj 1 0 := by decide
      calc
        1 = pathThreeGraph.dist 1 0 := (dist_eq_one_iff_adj.mpr hadj).symm
        _ ≤ nodeEccentricity pathThreeGraph 1 := dist_le_nodeEccentricity hconn 1 0
  have hrad_ge : 1 ≤ graphEccentricity pathThreeGraph := by
    by_contra hlt
    have h0 : graphEccentricity pathThreeGraph = 0 := by omega
    have hrad0 : pathThreeGraph.radius = 0 := by
      rw [← graphEccentricity_coe_eq_radius hconn, h0, Nat.cast_zero]
    have hsub : Subsingleton (Fin 3) := (radius_eq_zero_iff.mp hrad0).2
    exact absurd (Subsingleton.elim (0 : Fin 3) 1) (by decide)
  have hrad : graphEccentricity pathThreeGraph = 1 :=
    le_antisymm ((graphEccentricity_le_nodeEccentricity hconn 1).trans hecc1.le) hrad_ge
  have hnot : (0 : Fin 3) ∉ pathThreeGraph.center := by
    rw [mem_center_iff_nodeEccentricity_eq hconn, hrad]
    have hge : 2 ≤ nodeEccentricity pathThreeGraph 0 := by
      calc
        2 = pathThreeGraph.dist 0 2 := pathThreeGraph_dist_zero_two.symm
        _ ≤ nodeEccentricity pathThreeGraph 0 := dist_le_nodeEccentricity hconn 0 2
    omega
  exact ⟨hrad, hnot⟩

/-- **Sharpness of optimal root selection ($v_c \in \mathrm{center}(\mathcal{G})$)**: On $P_3$
rooted at the non-central endpoint $0 \notin \mathrm{center}(P_3)$, although $P_3$ is a valid
breadth-first tree of itself, Algorithm 1 sets $\eta = \epsilon(P_3) = 1 < 2 = \epsilon(0)$ and
consequently fails both `R3` (scheduling only $1 \neq 2 = N^*$ transmission) and `R1` (omitting
vertex $2$'s local update from the aggregated state at $0$). -/
theorem pathThree_noncenter_fails_R1_R3 :
    let weights : Fin 3 → ℝ := fun _ ↦ 1
    let localUpdate : Fin 3 → ℝ := fun v ↦ if v = 2 then 1 else 0
    IsBfsTree pathThreeGraph 0 pathThreeGraph ∧
      (0 : Fin 3) ∉ pathThreeGraph.center ∧
      totalTransmissions pathThreeGraph pathThreeGraph 0 ≠ minTransmittedMessages (Fin 3) ∧
      nodeActionState pathThreeGraph pathThreeGraph 0 weights localUpdate
        (numTimeSlots pathThreeGraph + 1) 0 ≠ globalModelUpdate weights localUpdate := by
  intro weights localUpdate
  have hrad : numTimeSlots pathThreeGraph = 1 := graphEccentricity_pathThreeGraph.1
  have hR3 : totalTransmissions pathThreeGraph pathThreeGraph 0 = 1 := by
    rw [totalTransmissions_def, hrad]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hslot := slotTransmissions_eq_card_tier isBfsTree_pathThreeGraph_zero
      (t := 1) le_rfl (by omega)
    rw [hslot, hrad]
    have htier : tierFinset pathThreeGraph 0 1 = ({1} : Finset (Fin 3)) := by
      ext u
      rw [mem_tierFinset_iff, pathThreeGraph_dist_root]
      fin_cases u <;> decide
    simp [htier]
  have hslot0 : nodeActiveSlot pathThreeGraph 0 0 = 2 := by
    rw [nodeActiveSlot_root, graphEccentricity_pathThreeGraph.1]
  have hslot1 : nodeActiveSlot pathThreeGraph 0 1 = 1 := by
    rw [nodeActiveSlot_def, graphEccentricity_pathThreeGraph.1, pathThreeGraph_dist_root]
    rfl
  have hA1 : ∀ u : Fin 3,
      transmissionMatrix pathThreeGraph pathThreeGraph 0 1 u 0 = 1 ↔ u = 1 := by
    intro u
    rw [transmissionMatrix_eq_one_iff_rootParent isBfsTree_pathThreeGraph_zero, hrad,
      pathThreeGraph_dist_root]
    fin_cases u
    · simp
    · simp only [le_refl, Nat.sub_self, zero_add, true_and]
      have hp : isTree_pathThreeGraph.rootParent 0 1 = 0 := by
        rw [isTree_pathThreeGraph.rootParent_eq_iff]
        refine Or.inr ⟨by decide, by decide, ?_⟩
        rw [pathThreeGraph_dist_root, pathThreeGraph_dist_root]
        decide
      simp [hp]
    · simp
  have hstate1 :
      nodeActionState pathThreeGraph pathThreeGraph 0 weights localUpdate 1 1 = 0 := by
    change (if 1 = nodeActiveSlot pathThreeGraph 0 1 then _ else _) = _
    simp only [hslot1, ↓reduceIte]
    simp [weights, localUpdate]
  have hstate2 :
      nodeActionState pathThreeGraph pathThreeGraph 0 weights localUpdate 2 0 = 0 := by
    change (if 2 = nodeActiveSlot pathThreeGraph 0 0 then _ else _) = _
    simp only [hslot0, ↓reduceIte]
    have hfilt :
        (Finset.univ.filter fun u : Fin 3 ↦
          transmissionMatrix pathThreeGraph pathThreeGraph 0 1 u 0 = 1) = {1} := by
      ext u
      simp [hA1 u]
    rw [hfilt, Finset.sum_singleton, hstate1]
    simp [weights, localUpdate]
  have hglob : globalModelUpdate weights localUpdate = 1 := by
    simp [globalModelUpdate_def, weights, localUpdate]
  refine ⟨isBfsTree_pathThreeGraph_zero, graphEccentricity_pathThreeGraph.2, ?_, ?_⟩
  · rw [hR3, minTransmittedMessages_def, Fintype.card_fin]
    decide
  · rw [hrad, hstate2, hglob]
    norm_num

end OptimalRootSharpness

end Papers.arxiv_2405_00681
