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

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2405_00681.Model

/-!
# Breadth-First Spanning Trees, Node Tiers, and Algorithm 1 `Scheduler`

This module formalizes Section III-C (Part 1: `Scheduler`), Section III-D (Complexity Analysis),
and Appendix A Lemma 1 of Duc N. M. Hoang, Vu Tuan Truong, Hung Duy Le, and
Long Bao Le, *"Delay and Overhead Efficient Transmission Scheduling for Federated Learning in UAV
Swarms"* (`arXiv:2405.00681v1`):

1. **Node Tiers $\mathcal{V}_k$ (Section III-C, lines 337–338, and Appendix A, lines 518–520)**:
   - The tier $k = d(v, v_c)$ of a UAV $v$ relative to root $v_c$ (`nodeTier`) and the finite set
     $\mathcal{V}_k = \{v \in \mathcal{V} \mid d(v, v_c) = k\}$ (`tierFinset`).
   - Pairwise disjointness of tiers, decomposition of the swarm vertex set
     $\mathcal{V} = \bigcup_{k=1}^{\epsilon(v_c)} \mathcal{V}_k \cup \{v_c\}$
     (`biUnion_Icc_tierFinset_union_singleton`), and the non-root cardinality sum
     $\sum_{k=1}^{\epsilon(v_c)} |\mathcal{V}_k| = |\mathcal{V}| - 1$ (`sum_Icc_card_tierFinset`).
2. **Breadth-First Spanning Trees and Lemma 1 (`\label{lem3}`, Appendix A, lines 509–514)**:
   - Breadth-first tree specification `IsBfsTree G v_c I` (a spanning tree $\mathcal{I} \le
     \mathcal{G}$ preserving shortest-path distances $d_{\mathcal{I}}(u, v_c) = d_{\mathcal{G}}(u,
     v_c)$ to the root $v_c$) and its canonical construction `bfsTree` via `bfsParent` and
     `SimpleGraph.graphOfParentMap`.
   - **Lemma 1**: Every breadth-first tree $\mathcal{I}$ of $\mathcal{G}$ rooted
     at an optimal root $v_c \in \mathrm{center}(\mathcal{G})$ is a minimum spanning tree of
     $\mathcal{G}$ with $|\mathcal{E}_{\mathcal{I}}| = |\mathcal{V}| - 1$
     (`IsBfsTree.card_edgeFinset`, `IsBfsTree.card_edgeFinset_le_of_connected`) and has the same
     minimum graph eccentricity as $\mathcal{G}$, i.e., `I.radius = G.radius` and
     $\epsilon(\mathcal{I}) = \epsilon(\mathcal{G})$ (`IsBfsTree.radius_eq`,
     `IsBfsTree.graphEccentricity_eq`, `lemma1_bfsTree`, `lemma1_canonical_bfsTree`).
3. **Algorithm 1 `Scheduler` Transmission Matrices $\mathbf{A}^{(t)}$
   (Section III-C, lines 335–371, and Appendix A, lines 515, 520)**:
   - Schedule horizon $\eta = \epsilon(\mathcal{I})$ (`numTimeSlots`) and time-slot transmission
     matrix $\mathbf{A}^{(t)} \in \{0, 1\}^{|\mathcal{V}| \times |\mathcal{V}|}$
     (`transmissionMatrix`) defined directly with $\eta = \epsilon(\mathcal{I})$ and tiers
     $\mathcal{V}_k$ of $\mathcal{G}$, plus the full schedule tuple
     $\mathcal{A} = (\mathbf{A}^{(1)}, \dots, \mathbf{A}^{(\eta)})$ (`schedulerSchedule`).
   - Exact parent characterization in $\mathcal{I}$ (`transmissionMatrix_eq_one_iff_rootParent`),
     showing that each tier-$(\eta - t + 1)$ node has a unique lower-tier parent in
     $\mathcal{V}_{\eta - t}$ (`row_sum_transmissionMatrix`), so $\mathbf{A}^{(t)}$ has
     exactly $|\mathcal{V}_{\eta - t + 1}|$ entries equal to $1$ (`slotTransmissions_eq_card_tier`)
     and the total scheduled transmissions across $1 \le t \le \eta$ equal $|\mathcal{V}| - 1 = N^*$
     when $v_c \in \mathrm{center}(\mathcal{G})$ (`totalTransmissions_eq_minTransmittedMessages`).
   - Complexity bounds for `Scheduler` (Section III-D, lines 422–429):
     $\eta \le |\mathcal{V}|$ (`numTimeSlots_le_card`) and $\eta |\mathcal{V}|^2 \le
     |\mathcal{V}|^3$ (`schedulerMatrixEntries_le_cube`).

## Main declarations

- `Papers.arxiv_2405_00681.nodeTier`
- `Papers.arxiv_2405_00681.tierFinset`
- `Papers.arxiv_2405_00681.biUnion_Icc_tierFinset_union_singleton`
- `Papers.arxiv_2405_00681.sum_Icc_card_tierFinset`
- `Papers.arxiv_2405_00681.IsBfsTree`
- `Papers.arxiv_2405_00681.bfsParent`
- `Papers.arxiv_2405_00681.bfsTree`
- `Papers.arxiv_2405_00681.isBfsTree_bfsTree`
- `Papers.arxiv_2405_00681.IsBfsTree.radius_eq`
- `Papers.arxiv_2405_00681.IsBfsTree.graphEccentricity_eq`
- `Papers.arxiv_2405_00681.lemma1_bfsTree`
- `Papers.arxiv_2405_00681.lemma1_canonical_bfsTree`
- `Papers.arxiv_2405_00681.numTimeSlots`
- `Papers.arxiv_2405_00681.transmissionMatrix`
- `Papers.arxiv_2405_00681.schedulerSchedule`
- `Papers.arxiv_2405_00681.transmissionMatrix_eq_one_iff_rootParent`
- `Papers.arxiv_2405_00681.slotTransmissions`
- `Papers.arxiv_2405_00681.slotTransmissions_eq_card_tier`
- `Papers.arxiv_2405_00681.totalTransmissions`
- `Papers.arxiv_2405_00681.totalTransmissions_eq_minTransmittedMessages`

## Source correspondence

- Section III-C (`main.tex`, lines 333–371):
  - Node tier $k = d(v, v_c)$ and tier sets $\mathcal{V}_k$: `nodeTier`, `tierFinset`.
  - Algorithm 1 `Scheduler`: `numTimeSlots`, `transmissionMatrix`,
    `schedulerSchedule`.
- Section III-D (`main.tex`, lines 422–429):
  - Horizon bound $\eta \le |\mathcal{V}|$ and matrix initialization size $\eta |\mathcal{V}|^2 \le
    |\mathcal{V}|^3$: `nodeEccentricity_le_card`, `numTimeSlots_le_card`,
    `schedulerMatrixEntries_le_cube`.
- Appendix A (`main.tex`, lines 505–521):
  - Lemma 1 (`\label{lem3}`, lines 509–514): `IsBfsTree.toSpanningTree`,
    `IsBfsTree.card_edgeFinset`, `IsBfsTree.card_edgeFinset_le_of_connected`,
    `IsBfsTree.radius_eq`, `IsBfsTree.graphEccentricity_eq`, `lemma1_bfsTree`,
    `lemma1_canonical_bfsTree`.
  - Per-slot and total scheduled transmissions (lines 515, 520):
    `transmissionMatrix_eq_one_iff_rootParent`, `slotTransmissions_eq_card_tier`,
    `totalTransmissions_eq_sum_graphEccentricity`, `totalTransmissions_eq_minTransmittedMessages`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_00681

open SimpleGraph
open scoped BigOperators

/-! ### 1. Node Tiers $\mathcal{V}_k$ and Vertex Partition -/

section NodeTiers

variable {V : Type*}

/-- The tier $k = d(v, v_c)$ of node $v \in \mathcal{V}$, defined as its hop distance to the root
UAV $v_c$ (Section III-C, line 337). -/
noncomputable def nodeTier (G : SimpleGraph V) (v_c v : V) : ℕ :=
  G.dist v v_c

theorem nodeTier_def (G : SimpleGraph V) (v_c v : V) :
    nodeTier G v_c v = G.dist v v_c := rfl

@[simp]
theorem nodeTier_self (G : SimpleGraph V) (v_c : V) :
    nodeTier G v_c v_c = 0 :=
  dist_self

theorem nodeTier_le_nodeEccentricity [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (v_c v : V) :
    nodeTier G v_c v ≤ nodeEccentricity G v_c :=
  dist_le_nodeEccentricity_left hG v v_c

variable [Fintype V]

/-- The set $\mathcal{V}_k = \{v \in \mathcal{V} \mid d(v, v_c) = k\}$ of all nodes at tier $k$
relative to root $v_c$ (Section III-C, line 338). -/
noncomputable def tierFinset (G : SimpleGraph V) (v_c : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v ↦ G.dist v v_c = k)

@[simp]
theorem mem_tierFinset_iff (G : SimpleGraph V) (v_c : V) (k : ℕ) (v : V) :
    v ∈ tierFinset G v_c k ↔ G.dist v v_c = k := by
  simp [tierFinset]

/-- Every node $v \in \mathcal{V}$ belongs to the tier of its own hop distance $d(v, v_c)$. -/
theorem mem_tierFinset_self (G : SimpleGraph V) (v_c v : V) :
    v ∈ tierFinset G v_c (G.dist v v_c) := by
  simp

/-- On a connected graph, tier $0$ consists solely of the root node $\{v_c\}$. -/
theorem tierFinset_zero {G : SimpleGraph V} (hG : G.Connected) (v_c : V) :
    tierFinset G v_c 0 = {v_c} := by
  classical
  ext v
  simp [hG.dist_eq_zero_iff]

/-- On a connected graph, any tier $k > \epsilon(v_c)$ is empty. -/
theorem tierFinset_eq_empty_of_gt {G : SimpleGraph V} (hG : G.Connected) (v_c : V) {k : ℕ}
    (hk : nodeEccentricity G v_c < k) :
    tierFinset G v_c k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_tierFinset_iff] at hv
  have hle := dist_le_nodeEccentricity_left hG v v_c
  omega

/-- Distinct tiers $\mathcal{V}_{k_1}$ and $\mathcal{V}_{k_2}$ ($k_1 \neq k_2$) are disjoint. -/
theorem disjoint_tierFinset (G : SimpleGraph V) (v_c : V) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (tierFinset G v_c k₁) (tierFinset G v_c k₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_tierFinset_iff] at hv₁ hv₂
  exact hne (hv₁.symm.trans hv₂)

/-- On a connected graph, the non-root vertices are partitioned by the positive tiers
$1 \le k \le \epsilon(v_c)$:
$\bigcup_{k=1}^{\epsilon(v_c)} \mathcal{V}_k = \mathcal{V} \setminus \{v_c\}$. -/
theorem biUnion_Icc_tierFinset_eq_erase [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (v_c : V) :
    (Finset.Icc 1 (nodeEccentricity G v_c)).biUnion (tierFinset G v_c) =
      Finset.univ.erase v_c := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_tierFinset_iff, Finset.mem_erase,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨k, ⟨hk1, _⟩, rfl⟩
    rintro rfl
    rw [dist_self] at hk1
    omega
  · intro hne
    refine ⟨G.dist v v_c, ⟨hG.pos_dist_of_ne hne, dist_le_nodeEccentricity_left hG v v_c⟩, rfl⟩

/-- Decomposition of the swarm vertex set into tiers $1 \le k \le \epsilon(v_c)$ and $\{v_c\}$:
$\mathcal{V} = \bigcup_{k=1}^{\epsilon(v_c)} \mathcal{V}_k \cup \{v_c\}$
(Appendix A, line 518). -/
theorem biUnion_Icc_tierFinset_union_singleton [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (v_c : V) :
    (Finset.Icc 1 (nodeEccentricity G v_c)).biUnion (tierFinset G v_c) ∪ {v_c} =
      Finset.univ := by
  rw [biUnion_Icc_tierFinset_eq_erase hG v_c]
  ext v
  by_cases hv : v = v_c <;> simp [hv]

/-- On a connected graph, the sum of the cardinalities of the positive tiers
$\mathcal{V}_1, \dots, \mathcal{V}_{\epsilon(v_c)}$ equals $|\mathcal{V}| - 1 = N^*$
(Appendix A, line 520). -/
theorem sum_Icc_card_tierFinset {G : SimpleGraph V} (hG : G.Connected) (v_c : V) :
    ∑ k ∈ Finset.Icc 1 (nodeEccentricity G v_c), (tierFinset G v_c k).card =
      Fintype.card V - 1 := by
  classical
  have hdisj :
      ((Finset.Icc 1 (nodeEccentricity G v_c) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (tierFinset G v_c) :=
    fun _ _ _ _ hne ↦ disjoint_tierFinset G v_c hne
  rw [← Finset.card_biUnion hdisj, biUnion_Icc_tierFinset_eq_erase hG v_c,
    Finset.card_erase_of_mem (Finset.mem_univ v_c), Finset.card_univ]

end NodeTiers

/-! ### 2. Breadth-First Spanning Trees and Appendix A Lemma 1 -/

section BreadthFirstTree

variable {V : Type*}

/-- A subgraph $\mathcal{I} \le \mathcal{G}$ is a breadth-first tree of $\mathcal{G}$ rooted at
$v_c$ if $\mathcal{I}$ is a spanning tree of $\mathcal{G}$ and every unique path in $\mathcal{I}$
from any node $u \in \mathcal{V}$ to $v_c$ is a shortest path in $\mathcal{G}$, i.e.,
$d_{\mathcal{I}}(u, v_c) = d_{\mathcal{G}}(u, v_c)$ for all $u \in \mathcal{V}$
(Section III-C, line 335, and Appendix A, Lemma 1 `\label{lem3}`, lines 509–514). -/
structure IsBfsTree (G : SimpleGraph V) (v_c : V) (I : SimpleGraph V) : Prop where
  /-- $\mathcal{I}$ is a subgraph of $\mathcal{G}$. -/
  le : I ≤ G
  /-- $\mathcal{I}$ is a tree on $\mathcal{V}$. -/
  isTree : I.IsTree
  /-- Distances to the root $v_c$ in $\mathcal{I}$ equal shortest-path distances in
  $\mathcal{G}$. -/
  dist_eq : ∀ u : V, I.dist u v_c = G.dist u v_c

theorem IsBfsTree.dist_root_eq {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) (u : V) :
    I.dist v_c u = G.dist v_c u := by
  rw [dist_comm, hI.dist_eq u, dist_comm]

/-- In any breadth-first tree $\mathcal{I}$ rooted at $v_c$, the node tier of every vertex $v$
with respect to $v_c$ coincides with its tier in $\mathcal{G}$. -/
theorem IsBfsTree.nodeTier_eq {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) (v : V) :
    nodeTier I v_c v = nodeTier G v_c v :=
  hI.dist_eq v

/-- Any breadth-first tree $\mathcal{I}$ of $\mathcal{G}$ witnesses that $\mathcal{G}$ is
connected. -/
theorem IsBfsTree.connected {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) :
    G.Connected :=
  hI.isTree.connected.mono hI.le

/-- Bundled `SimpleGraph.SpanningTree` obtained from a breadth-first tree $\mathcal{I}$ of
$\mathcal{G}$ (Appendix A, Lemma 1, lines 512–513). -/
def IsBfsTree.toSpanningTree {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) :
    G.SpanningTree :=
  ⟨I, hI.le, hI.isTree⟩

/-- In any breadth-first tree $\mathcal{I}$ rooted at $v_c$, extended distances to $v_c$ agree with
those in $\mathcal{G}$. -/
theorem IsBfsTree.edist_eq {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) (u : V) :
    I.edist u v_c = G.edist u v_c := by
  rw [← (hI.isTree.connected u v_c).coe_dist_eq_edist,
    ← (hI.connected u v_c).coe_dist_eq_edist, hI.dist_eq u]

/-- In any breadth-first tree $\mathcal{I}$ rooted at $v_c$, the extended eccentricity of $v_c$ in
$\mathcal{I}$ equals that in $\mathcal{G}$ (Appendix A, line 513). -/
theorem IsBfsTree.eccent_root_eq {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) :
    I.eccent v_c = G.eccent v_c := by
  simp only [eccent_def]
  exact iSup_congr fun u ↦ by rw [edist_comm, hI.edist_eq u, edist_comm]

/-- In any breadth-first tree $\mathcal{I}$ rooted at $v_c$, the natural-number eccentricity of
$v_c$ in $\mathcal{I}$ equals that in $\mathcal{G}$ (Appendix A, line 513). -/
theorem IsBfsTree.nodeEccentricity_root_eq {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) :
    nodeEccentricity I v_c = nodeEccentricity G v_c := by
  rw [nodeEccentricity_def, nodeEccentricity_def, hI.eccent_root_eq]

/-- For every node $v \in \mathcal{V}$, its extended eccentricity in $\mathcal{G}$ is at most its
extended eccentricity in any breadth-first tree $\mathcal{I} \le \mathcal{G}$. -/
theorem IsBfsTree.eccent_le {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) (v : V) :
    G.eccent v ≤ I.eccent v := by
  rw [eccent_le_iff]
  intro u
  obtain ⟨p, _, hp⟩ := (hI.isTree.connected v u).exists_path_of_dist
  have hdist : G.dist v u ≤ I.dist v u := by
    calc
      G.dist v u ≤ (p.map (Hom.ofLE hI.le)).length := dist_le _
      _ = I.dist v u := by rw [Walk.length_map, hp]
  calc
    G.edist v u = (G.dist v u : ℕ∞) := ((hI.connected v u).coe_dist_eq_edist).symm
    _ ≤ (I.dist v u : ℕ∞) := Nat.cast_le.mpr hdist
    _ = I.edist v u := (hI.isTree.connected v u).coe_dist_eq_edist
    _ ≤ I.eccent v := edist_le_eccent

/-- **Lemma 1, part 2 (extended-radius form, Appendix A, lines 510–514)**: When
$v_c \in \mathrm{center}(\mathcal{G})$, any breadth-first tree $\mathcal{I}$ of $\mathcal{G}$
rooted at $v_c$ has the same graph radius as $\mathcal{G}$: `I.radius = G.radius`. -/
theorem IsBfsTree.radius_eq {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) :
    I.radius = G.radius := by
  apply le_antisymm
  · calc
      I.radius ≤ I.eccent v_c := radius_le_eccent
      _ = G.eccent v_c := hI.eccent_root_eq
      _ = G.radius := (mem_center_iff _).mp hv_c
  · rw [radius_eq_iInf_iSup_edist]
    refine le_iInf fun v ↦ ?_
    change G.radius ≤ I.eccent v
    exact radius_le_eccent.trans (hI.eccent_le v)

/-- **Lemma 1, part 2 (`\label{lem3}`, Appendix A, lines 510–514)**: When $v_c \in
\mathrm{center}(\mathcal{G})$, any breadth-first tree $\mathcal{I}$ of $\mathcal{G}$ rooted at
$v_c$ has the same minimum graph eccentricity as $\mathcal{G}$:
$\epsilon(\mathcal{I}) = \epsilon(\mathcal{G})$. -/
theorem IsBfsTree.graphEccentricity_eq {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) :
    graphEccentricity I = graphEccentricity G := by
  rw [graphEccentricity_def, graphEccentricity_def, hI.radius_eq hv_c]

/-- When $v_c \in \mathrm{center}(\mathcal{G})$, $v_c$ is also in the center of any breadth-first
tree $\mathcal{I}$ rooted at $v_c$. -/
theorem IsBfsTree.mem_center {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) :
    v_c ∈ I.center := by
  rw [mem_center_iff, hI.eccent_root_eq, hI.radius_eq hv_c]
  exact (mem_center_iff _).mp hv_c

/-- Canonical breadth-first parent map on a connected graph $\mathcal{G}$ rooted at $v_c$, mapping
each vertex $v \in \mathcal{V}$ to the next vertex along a shortest path from $v$ to $v_c$ in
$\mathcal{G}$ (and fixing $v_c$). -/
noncomputable def bfsParent {G : SimpleGraph V} (hG : G.Connected) (v_c v : V) : V :=
  (hG v v_c).exists_path_of_dist.choose.snd

@[simp]
theorem bfsParent_self {G : SimpleGraph V} (hG : G.Connected) (v_c : V) :
    bfsParent hG v_c v_c = v_c := by
  unfold bfsParent
  have hlen : (hG v_c v_c).exists_path_of_dist.choose.length = 0 := by
    rw [(hG v_c v_c).exists_path_of_dist.choose_spec.2, dist_self]
  cases hp : (hG v_c v_c).exists_path_of_dist.choose with
  | nil => rfl
  | cons _ _ =>
    rw [hp] at hlen
    simp at hlen

/-- Every non-root vertex $v \neq v_c$ is adjacent in $\mathcal{G}$ to `bfsParent hG v_c v`. -/
theorem adj_bfsParent_of_ne {G : SimpleGraph V} (hG : G.Connected) {v_c v : V} (hv : v ≠ v_c) :
    G.Adj v (bfsParent hG v_c v) :=
  (hG v v_c).exists_path_of_dist.choose.adj_snd (Walk.not_nil_of_ne hv)

/-- Moving from $v \neq v_c$ to `bfsParent hG v_c v` decreases the hop distance to $v_c$ in
$\mathcal{G}$ by $1$. -/
theorem dist_bfsParent_add_one {G : SimpleGraph V} (hG : G.Connected) {v_c v : V} (hv : v ≠ v_c) :
    G.dist (bfsParent hG v_c v) v_c + 1 = G.dist v v_c := by
  let p := (hG v v_c).exists_path_of_dist.choose
  have hp_len : p.length = G.dist v v_c := (hG v v_c).exists_path_of_dist.choose_spec.2
  have hnot_nil : ¬p.Nil := Walk.not_nil_of_ne hv
  have htail : p.tail.length + 1 = G.dist v v_c :=
    (p.length_tail_add_one hnot_nil).trans hp_len
  have hle : G.dist (bfsParent hG v_c v) v_c ≤ p.tail.length := dist_le p.tail
  have hadj : G.Adj v (bfsParent hG v_c v) := adj_bfsParent_of_ne hG hv
  have hge : G.dist v v_c ≤ 1 + G.dist (bfsParent hG v_c v) v_c := by
    simpa [dist_eq_one_iff_adj.mpr hadj] using
      hG.dist_triangle (u := v) (v := bfsParent hG v_c v) (w := v_c)
  omega

/-- Every non-root vertex $v \neq v_c$ is distinct from its breadth-first parent. -/
theorem ne_bfsParent_of_ne {G : SimpleGraph V} (hG : G.Connected) {v_c v : V} (hv : v ≠ v_c) :
    v ≠ bfsParent hG v_c v :=
  (adj_bfsParent_of_ne hG hv).ne

/-- Iterating `bfsParent hG v_c` from any vertex $v$ for $d_{\mathcal{G}}(v, v_c)$ steps reaches
the root $v_c$. -/
theorem iterate_bfsParent_dist {G : SimpleGraph V} (hG : G.Connected) (v_c v : V) :
    (bfsParent hG v_c)^[G.dist v v_c] v = v_c := by
  suffices ∀ k u, G.dist u v_c = k → (bfsParent hG v_c)^[k] u = v_c from
    this (G.dist v v_c) v rfl
  intro k
  induction k with
  | zero =>
    intro u hu
    exact hG.dist_eq_zero_iff.mp hu
  | succ k ih =>
    intro u hu
    have hne : u ≠ v_c := by
      rintro rfl
      rw [dist_self] at hu
      omega
    have hstep := dist_bfsParent_add_one hG hne
    rw [Function.iterate_succ_apply]
    exact ih (bfsParent hG v_c u) (by omega)

/-- The canonical breadth-first spanning tree $\mathcal{I}$ of a connected graph $\mathcal{G}$
rooted at $v_c$, constructed as `SimpleGraph.graphOfParentMap (bfsParent hG v_c)`
(Section III-C, line 335; Algorithm 1, line 2; Appendix A, Lemma 1). -/
noncomputable def bfsTree {G : SimpleGraph V} (hG : G.Connected) (v_c : V) : SimpleGraph V :=
  graphOfParentMap (bfsParent hG v_c)

theorem bfsTree_le {G : SimpleGraph V} (hG : G.Connected) (v_c : V) :
    bfsTree hG v_c ≤ G := by
  intro u w hadj
  rcases (graphOfParentMap_adj (bfsParent hG v_c) u w).mp hadj with ⟨hne, hpu | hpw⟩
  · have hu : u ≠ v_c := by
      rintro rfl
      rw [bfsParent_self] at hpu
      exact hne hpu
    rw [← hpu]
    exact adj_bfsParent_of_ne hG hu
  · have hw : w ≠ v_c := by
      rintro rfl
      rw [bfsParent_self] at hpw
      exact hne.symm hpw
    rw [← hpw]
    exact (adj_bfsParent_of_ne hG hw).symm

theorem isTree_bfsTree {G : SimpleGraph V} (hG : G.Connected) (v_c : V) :
    (bfsTree hG v_c).IsTree :=
  isTree_graphOfParentMap (bfsParent_self hG v_c) fun v ↦
    ⟨G.dist v v_c, iterate_bfsParent_dist hG v_c v⟩

/-- `bfsTree hG v_c` is a valid breadth-first tree of $\mathcal{G}$ rooted at $v_c$
(proving CLRS Lemma 20.6 and Theorem 20.5 as invoked in Appendix A Lemma 1). -/
theorem isBfsTree_bfsTree {G : SimpleGraph V} (hG : G.Connected) (v_c : V) :
    IsBfsTree G v_c (bfsTree hG v_c) where
  le := bfsTree_le hG v_c
  isTree := isTree_bfsTree hG v_c
  dist_eq u := by
    apply le_antisymm
    · suffices ∀ k w, G.dist w v_c = k → (bfsTree hG v_c).dist w v_c ≤ k from
        this (G.dist u v_c) u rfl
      intro k
      induction k with
      | zero =>
        intro w hw
        rw [hG.dist_eq_zero_iff.mp hw, dist_self]
      | succ k ih =>
        intro w hw
        have hne : w ≠ v_c := by
          rintro rfl
          rw [dist_self] at hw
          omega
        have hadj_I : (bfsTree hG v_c).Adj w (bfsParent hG v_c w) :=
          ⟨ne_bfsParent_of_ne hG hne, Or.inl rfl⟩
        have hstep := dist_bfsParent_add_one hG hne
        have htri :=
          (isTree_bfsTree hG v_c).connected.dist_triangle
            (u := w) (v := bfsParent hG v_c w) (w := v_c)
        rw [dist_eq_one_iff_adj.mpr hadj_I] at htri
        have hih := ih (bfsParent hG v_c w) (by omega)
        omega
    · obtain ⟨p, _, hp⟩ := ((isTree_bfsTree hG v_c).connected u v_c).exists_path_of_dist
      calc
        G.dist u v_c ≤ (p.map (Hom.ofLE (bfsTree_le hG v_c))).length := dist_le _
        _ = (bfsTree hG v_c).dist u v_c := by rw [Walk.length_map, hp]

variable [Fintype V]

/-- **Lemma 1, part 1 (`\label{lem3}`, Appendix A, line 510)**: Any breadth-first tree
$\mathcal{I}$ of $\mathcal{G}$ has $|\mathcal{E}_{\mathcal{I}}| = |\mathcal{V}| - 1$ edges. -/
theorem IsBfsTree.card_edgeFinset {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I)
    [Fintype I.edgeSet] :
    I.edgeFinset.card = Fintype.card V - 1 := by
  have hcard := hI.isTree.card_edgeFinset
  omega

/-- The edge count $|\mathcal{E}_{\mathcal{I}}|$ of any breadth-first tree $\mathcal{I}$ equals the
minimum transmitted message count $N^* = |\mathcal{V}| - 1$ (Appendix A, line 520). -/
theorem IsBfsTree.card_edgeFinset_eq_minTransmittedMessages {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) [Fintype I.edgeSet] :
    I.edgeFinset.card = minTransmittedMessages V :=
  hI.card_edgeFinset

omit [Fintype V] in
/-- **Lemma 1, minimum spanning tree property (`\label{lem3}`, Appendix A, lines 510–513)**:
Any breadth-first tree $\mathcal{I}$ of $\mathcal{G}$ minimizes the number of edges among all
connected spanning graphs $H$ on $\mathcal{V}$ ($|\mathcal{E}_{\mathcal{I}}| \le
|\mathcal{E}_H|$). -/
theorem IsBfsTree.card_edgeFinset_le_of_connected [Finite V] {G I H : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hH : H.Connected) [Fintype I.edgeSet] [Fintype H.edgeSet] :
    I.edgeFinset.card ≤ H.edgeFinset.card := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let T := bfsTree hH v_c
  have hT : IsBfsTree H v_c T := isBfsTree_bfsTree hH v_c
  have hsub : T.edgeFinset ⊆ H.edgeFinset :=
    Finset.coe_subset.mp (by simpa using edgeSet_mono hT.le)
  rw [hI.card_edgeFinset, ← hT.card_edgeFinset]
  exact Finset.card_le_card hsub

/-- In any breadth-first tree $\mathcal{I}$ rooted at $v_c$, the tier sets $\mathcal{V}_k$ coincide
with those in $\mathcal{G}$. -/
theorem IsBfsTree.tierFinset_eq {G I : SimpleGraph V} {v_c : V} (hI : IsBfsTree G v_c I) (k : ℕ) :
    tierFinset I v_c k = tierFinset G v_c k := by
  ext v
  simp [hI.dist_eq v]

/-- **Lemma 1 (`\label{lem3}`, Appendix A, lines 509–514)**: Any breadth-first tree $\mathcal{I}$
of $\mathcal{G}$ rooted at $v_c \in \mathrm{center}(\mathcal{G})$ is a minimum spanning tree of
$\mathcal{G}$ with $|\mathcal{E}_{\mathcal{I}}| = |\mathcal{V}| - 1$ (minimizing edge count over
all connected graphs on $\mathcal{V}$), and its minimum graph eccentricity equals that of
$\mathcal{G}$ (`I.radius = G.radius` and $\epsilon(\mathcal{I}) = \epsilon(\mathcal{G})$). -/
theorem lemma1_bfsTree {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) [Fintype I.edgeSet] :
    I.IsTree ∧ I ≤ G ∧ I.edgeFinset.card = Fintype.card V - 1 ∧
      (∀ (H : SimpleGraph V), H.Connected → ∀ [Fintype H.edgeSet],
        I.edgeFinset.card ≤ H.edgeFinset.card) ∧
      I.radius = G.radius ∧ graphEccentricity I = graphEccentricity G :=
  ⟨hI.isTree, hI.le, hI.card_edgeFinset,
    fun _ hH _ ↦ hI.card_edgeFinset_le_of_connected hH,
    hI.radius_eq hv_c, hI.graphEccentricity_eq hv_c⟩

/-- End-to-end form of **Lemma 1 (`\label{lem3}`, Appendix A, lines 509–514)** for the canonical
breadth-first tree $\mathcal{I} = \mathrm{bfsTree}(hG, v_c)$ constructed from any connected graph
$\mathcal{G}$ and optimal root $v_c \in \mathrm{center}(\mathcal{G})$. -/
theorem lemma1_canonical_bfsTree {G : SimpleGraph V} (hG : G.Connected) {v_c : V}
    (hv_c : v_c ∈ G.center) [Fintype (bfsTree hG v_c).edgeSet] :
    let I := bfsTree hG v_c
    I.IsTree ∧ I ≤ G ∧ I.edgeFinset.card = Fintype.card V - 1 ∧
      (∀ (H : SimpleGraph V), H.Connected → ∀ [Fintype H.edgeSet],
        I.edgeFinset.card ≤ H.edgeFinset.card) ∧
      I.radius = G.radius ∧ graphEccentricity I = graphEccentricity G :=
  lemma1_bfsTree (isBfsTree_bfsTree hG v_c) hv_c

end BreadthFirstTree

/-! ### 3. Algorithm 1 Part 1: Function `Scheduler` -/

section SchedulerAlgorithm

variable {V : Type*}

/-- In a tree $\mathcal{I}$ rooted at $v_c$, a node $v$ at tier $k + 1$ ($d_{\mathcal{I}}(v, v_c) =
k + 1$) has a unique neighbor $u$ in $\mathcal{I}$ at tier $k$ ($d_{\mathcal{I}}(u, v_c) = k$),
namely its tree parent `hT.rootParent v_c v` (Appendix A, line 515). -/
theorem adj_and_dist_eq_iff_rootParent {I : SimpleGraph V} (hT : I.IsTree) {v_c v u : V} {k : ℕ}
    (hv : I.dist v v_c = k + 1) :
    (I.Adj v u ∧ I.dist u v_c = k) ↔ u = hT.rootParent v_c v := by
  have hne : v ≠ v_c := by
    rintro rfl
    rw [dist_self] at hv
    omega
  constructor
  · rintro ⟨hadj, hu⟩
    symm
    rw [hT.rootParent_eq_iff]
    exact Or.inr ⟨hne, hadj, by omega⟩
  · rintro rfl
    refine ⟨hT.adj_rootParent_of_ne hne, ?_⟩
    have hstep := hT.dist_rootParent_add_one hne
    omega

/-- The number of scheduled transmission time slots $\eta = \epsilon(\mathcal{I})$ in Algorithm 1
`Scheduler` (Section III-C, lines 335, 357). -/
noncomputable def numTimeSlots (I : SimpleGraph V) : ℕ :=
  graphEccentricity I

theorem numTimeSlots_def (I : SimpleGraph V) :
    numTimeSlots I = graphEccentricity I := rfl

/-- When $v_c \in \mathrm{center}(\mathcal{G})$ and $\mathcal{I}$ is a breadth-first tree of
$\mathcal{G}$ rooted at $v_c$, Lemma 1 gives
$\eta = \epsilon(\mathcal{I}) = \epsilon(\mathcal{G}) = \epsilon_{\mathcal{I}}(v_c) =
\epsilon_{\mathcal{G}}(v_c)$. -/
theorem IsBfsTree.numTimeSlots_eq [Finite V] {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) :
    numTimeSlots I = graphEccentricity G ∧
      numTimeSlots I = nodeEccentricity I v_c ∧
      numTimeSlots I = nodeEccentricity G v_c := by
  have h1 : numTimeSlots I = graphEccentricity G := hI.graphEccentricity_eq hv_c
  have h3 : nodeEccentricity G v_c = graphEccentricity G :=
    (mem_center_iff_nodeEccentricity_eq hI.connected v_c).mp hv_c
  have h2 : nodeEccentricity I v_c = graphEccentricity G :=
    hI.nodeEccentricity_root_eq.trans h3
  exact ⟨h1, h1.trans h2.symm, h1.trans h3.symm⟩

/-- The $|\mathcal{V}| \times |\mathcal{V}|$ transmission matrix $\mathbf{A}^{(t)}$ constructed by
Algorithm 1 `Scheduler` at time slot $t$ (Section III-C, lines 335–340, and Algorithm 1, lines
357–369): with $\eta = \epsilon(\mathcal{I})$, $\mathbf{A}^{(t)}_{v, u} = 1$ if
$1 \le t \le \eta$, $v \in \mathcal{V}_{\eta - t + 1}$ (in $\mathcal{G}$),
$u \in \mathcal{N}_{\mathcal{I}}(v)$, and $u \in \mathcal{V}_{\eta - t}$ (in $\mathcal{G}$), and
$0$ otherwise. -/
noncomputable def transmissionMatrix (G I : SimpleGraph V) (v_c : V) (t : ℕ) : Matrix V V ℕ := by
  classical
  let η := numTimeSlots I
  exact Matrix.of fun v u ↦
    if 1 ≤ t ∧ t ≤ η ∧ G.dist v v_c = η - t + 1 ∧ I.Adj v u ∧ G.dist u v_c = η - t then 1
    else 0

theorem transmissionMatrix_apply (G I : SimpleGraph V) [DecidableRel I.Adj] (v_c : V) (t : ℕ)
    (v u : V) :
    transmissionMatrix G I v_c t v u =
      if 1 ≤ t ∧ t ≤ numTimeSlots I ∧
          G.dist v v_c = numTimeSlots I - t + 1 ∧
          I.Adj v u ∧ G.dist u v_c = numTimeSlots I - t then 1
      else 0 := by
  classical
  simp only [transmissionMatrix, Matrix.of_apply]
  congr

/-- Each entry of $\mathbf{A}^{(t)}$ is either $0$ or $1$. -/
theorem transmissionMatrix_le_one (G I : SimpleGraph V) (v_c : V) (t : ℕ) (v u : V) :
    transmissionMatrix G I v_c t v u ≤ 1 := by
  classical
  rw [transmissionMatrix_apply]
  split_ifs <;> omega

/-- At time slot $t = 0$, the transmission matrix $\mathbf{A}^{(0)}$ is identically zero. -/
@[simp]
theorem transmissionMatrix_zero (G I : SimpleGraph V) (v_c : V) (v u : V) :
    transmissionMatrix G I v_c 0 v u = 0 := by
  classical
  rw [transmissionMatrix_apply]
  simp

/-- The root node $v_c$ never transmits in any time slot $t$: $\mathbf{A}^{(t)}_{v_c, u} = 0$. -/
@[simp]
theorem transmissionMatrix_root_row (G I : SimpleGraph V) (v_c : V) (t : ℕ) (u : V) :
    transmissionMatrix G I v_c t v_c u = 0 := by
  classical
  rw [transmissionMatrix_apply]
  split_ifs with h
  · exfalso
    have h0 : G.dist v_c v_c = 0 := dist_self
    rcases h with ⟨_, _, hd, _, _⟩
    omega
  · rfl

/-- The full sequence of transmission matrices $\mathcal{A} = (\mathbf{A}^{(1)}, \dots,
\mathbf{A}^{(\eta)})$ of length $\eta = \epsilon(\mathcal{I})$ returned by `Scheduler` in
Algorithm 1 (Section III-C, lines 335, 357, 370). -/
noncomputable def schedulerSchedule (G I : SimpleGraph V) (v_c : V) :
    Fin (numTimeSlots I) → Matrix V V ℕ :=
  fun s ↦ transmissionMatrix G I v_c (s.1 + 1)

/-- In a breadth-first tree $\mathcal{I}$ of $\mathcal{G}$ rooted at $v_c$,
$\mathbf{A}^{(t)}_{v, u} = 1$ if and only if $1 \le t \le \eta$ ($\eta = \epsilon(\mathcal{I})$),
$d_{\mathcal{G}}(v, v_c) = \eta - t + 1$, and $u$ is the unique tree parent
`hI.isTree.rootParent v_c v` of $v$ (Appendix A, line 515). -/
theorem transmissionMatrix_eq_one_iff_rootParent {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (t : ℕ) (v u : V) :
    transmissionMatrix G I v_c t v u = 1 ↔
      1 ≤ t ∧ t ≤ numTimeSlots I ∧
        G.dist v v_c = numTimeSlots I - t + 1 ∧
        u = hI.isTree.rootParent v_c v := by
  classical
  rw [transmissionMatrix_apply]
  have hiff :
      (if 1 ≤ t ∧ t ≤ numTimeSlots I ∧ G.dist v v_c = numTimeSlots I - t + 1 ∧
          I.Adj v u ∧ G.dist u v_c = numTimeSlots I - t then (1 : ℕ) else 0) = 1 ↔
        1 ≤ t ∧ t ≤ numTimeSlots I ∧ G.dist v v_c = numTimeSlots I - t + 1 ∧
          I.Adj v u ∧ G.dist u v_c = numTimeSlots I - t := by
    split_ifs with h <;> simp [h]
  rw [hiff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hv ↦ ?_
  rw [← hI.dist_eq u]
  exact adj_and_dist_eq_iff_rootParent hI.isTree ((hI.dist_eq v).trans hv)

/-- Value of $\mathbf{A}^{(t)}_{v, u}$ expressed directly via `hI.isTree.rootParent v_c v`. -/
theorem transmissionMatrix_eq_ite_rootParent [DecidableEq V] {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (t : ℕ) (v u : V) :
    transmissionMatrix G I v_c t v u =
      if 1 ≤ t ∧ t ≤ numTimeSlots I ∧
          G.dist v v_c = numTimeSlots I - t + 1 ∧
          u = hI.isTree.rootParent v_c v then 1
      else 0 := by
  split_ifs with h
  · exact (transmissionMatrix_eq_one_iff_rootParent hI t v u).mpr h
  · have hle := transmissionMatrix_le_one G I v_c t v u
    have hne : transmissionMatrix G I v_c t v u ≠ 1 :=
      fun h1 ↦ h ((transmissionMatrix_eq_one_iff_rootParent hI t v u).mp h1)
    omega

variable [Fintype V]

/-- Characterization of scheduled transmissions $\mathbf{A}^{(t)}_{v, u} = 1$ in terms of the tier
sets $\mathcal{V}_{\eta - t + 1}$ and $\mathcal{V}_{\eta - t}$ of $\mathcal{G}$
(Algorithm 1, lines 6–10). -/
theorem transmissionMatrix_eq_one_iff (G I : SimpleGraph V) (v_c : V) (t : ℕ) (v u : V) :
    transmissionMatrix G I v_c t v u = 1 ↔
      1 ≤ t ∧ t ≤ numTimeSlots I ∧
        v ∈ tierFinset G v_c (numTimeSlots I - t + 1) ∧
        I.Adj v u ∧
        u ∈ tierFinset G v_c (numTimeSlots I - t) := by
  classical
  rw [transmissionMatrix_apply, mem_tierFinset_iff, mem_tierFinset_iff]
  split_ifs with h <;> simp [h]

/-- In a breadth-first tree $\mathcal{I}$ of $\mathcal{G}$ rooted at $v_c$, the row sum
$\sum_{u \in \mathcal{V}} \mathbf{A}^{(t)}_{v, u}$ equals $1$ if $1 \le t \le \eta$ and
$d_{\mathcal{G}}(v, v_c) = \eta - t + 1$, and $0$ otherwise. -/
theorem row_sum_transmissionMatrix {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (t : ℕ) (v : V) :
    ∑ u : V, transmissionMatrix G I v_c t v u =
      if 1 ≤ t ∧ t ≤ numTimeSlots I ∧
          G.dist v v_c = numTimeSlots I - t + 1 then 1
      else 0 := by
  classical
  simp only [transmissionMatrix_eq_ite_rootParent hI t v]
  split_ifs with hv
  · rcases hv with ⟨ht1, ht2, hdist⟩
    have hcongr :
        (∑ u : V,
            if 1 ≤ t ∧ t ≤ numTimeSlots I ∧
                G.dist v v_c = numTimeSlots I - t + 1 ∧
                u = hI.isTree.rootParent v_c v then (1 : ℕ) else 0) =
          ∑ u : V, if u = hI.isTree.rootParent v_c v then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [ht1, ht2, hdist]
    rw [hcongr]
    simp
  · refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with hu
    · exact (hv ⟨hu.1, hu.2.1, hu.2.2.1⟩).elim
    · rfl

/-- The number of scheduled message transmissions at time slot $t$:
$\sum_{i, j \in \mathcal{V}} [\mathbf{A}^{(t)}_{i, j} = 1]$ (Appendix A, line 520). -/
noncomputable def slotTransmissions (G I : SimpleGraph V) (v_c : V) (t : ℕ) : ℕ :=
  ∑ v : V, ∑ u : V, transmissionMatrix G I v_c t v u

theorem slotTransmissions_def (G I : SimpleGraph V) (v_c : V) (t : ℕ) :
    slotTransmissions G I v_c t = ∑ v : V, ∑ u : V, transmissionMatrix G I v_c t v u := rfl

/-- **Appendix A, per-slot transmission count (line 515)**: In a breadth-first tree $\mathcal{I}$
of $\mathcal{G}$ rooted at $v_c$, for every time slot $1 \le t \le \eta$
($\eta = \epsilon(\mathcal{I})$), the transmission matrix $\mathbf{A}^{(t)}$ has exactly
$|\mathcal{V}_{\eta - t + 1}|$ entries equal to $1$. -/
theorem slotTransmissions_eq_card_tier {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ numTimeSlots I) :
    slotTransmissions G I v_c t =
      (tierFinset G v_c (numTimeSlots I - t + 1)).card := by
  classical
  rw [slotTransmissions_def]
  have hcongr :
      (∑ v : V, ∑ u : V, transmissionMatrix G I v_c t v u) =
        ∑ v : V,
          if v ∈ tierFinset G v_c (numTimeSlots I - t + 1) then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [row_sum_transmissionMatrix hI t v]
    simp [ht1, ht2]
  rw [hcongr, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The total number of scheduled transmissions
$N_{\mathsf{trans}} = \sum_{t=1}^{\eta} \sum_{i, j \in \mathcal{V}} [\mathbf{A}^{(t)}_{i, j} = 1]$
across all $\eta = \epsilon(\mathcal{I})$ time slots (Appendix A, line 520). -/
noncomputable def totalTransmissions (G I : SimpleGraph V) (v_c : V) : ℕ :=
  ∑ t ∈ Finset.Icc 1 (numTimeSlots I), slotTransmissions G I v_c t

theorem totalTransmissions_def (G I : SimpleGraph V) (v_c : V) :
    totalTransmissions G I v_c =
      ∑ t ∈ Finset.Icc 1 (numTimeSlots I), slotTransmissions G I v_c t := rfl

/-- Under Lemma 1 ($\epsilon(\mathcal{I}) = \epsilon(\mathcal{G})$), the total scheduled
transmissions sum over $1 \le t \le \epsilon(\mathcal{G})$ (Appendix A, line 520). -/
theorem totalTransmissions_eq_sum_graphEccentricity {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) :
    totalTransmissions G I v_c =
      ∑ t ∈ Finset.Icc 1 (graphEccentricity G), slotTransmissions G I v_c t := by
  rw [totalTransmissions_def, numTimeSlots_def, hI.graphEccentricity_eq hv_c]

/-- **Appendix A, total transmission count (line 520)**: For any breadth-first tree $\mathcal{I}$
of $\mathcal{G}$ rooted at an optimal root $v_c \in \mathrm{center}(\mathcal{G})$, the total
number of scheduled transmissions across $1 \le t \le \eta = \epsilon(\mathcal{I}) =
\epsilon(\mathcal{G})$ equals $\sum_{k=1}^{\epsilon(\mathcal{G})} |\mathcal{V}_k| =
|\mathcal{V}| - 1 = N^*$. -/
theorem totalTransmissions_eq_minTransmittedMessages {G I : SimpleGraph V} {v_c : V}
    (hI : IsBfsTree G v_c I) (hv_c : v_c ∈ G.center) :
    totalTransmissions G I v_c = minTransmittedMessages V := by
  have hη : numTimeSlots I = nodeEccentricity G v_c := (hI.numTimeSlots_eq hv_c).2.2
  rw [totalTransmissions_def, minTransmittedMessages_def,
    ← sum_Icc_card_tierFinset hI.connected v_c, ← hη]
  set η := numTimeSlots I
  calc
    ∑ t ∈ Finset.Icc 1 η, slotTransmissions G I v_c t
      = ∑ t ∈ Finset.Icc 1 η, (tierFinset G v_c (η - t + 1)).card := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
        exact slotTransmissions_eq_card_tier hI ht1 ht2
    _ = ∑ k ∈ Finset.Icc 1 η, (tierFinset G v_c k).card := by
        refine Finset.sum_bij (fun t _ ↦ η - t + 1)
          (fun t ht ↦ ?_)
          (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
          (fun k hk ↦ ⟨η - k + 1, ?_, ?_⟩)
          (fun _ _ ↦ rfl)
        · rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rcases Finset.mem_Icc.mp ht₁ with ⟨_, ht₁2⟩
          rcases Finset.mem_Icc.mp ht₂ with ⟨_, ht₂2⟩
          omega
        · rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          omega

end SchedulerAlgorithm

/-! ### 4. Section III-D: Complexity Analysis Bounds -/

section ComplexityBounds

variable {V : Type*} [Fintype V]

/-- On a connected graph $\mathcal{G}$, the shortest-path hop distance $d(u, v)$ between any two
vertices is at most $|\mathcal{V}| - 1$. -/
theorem dist_le_card_sub_one {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    G.dist u v ≤ Fintype.card V - 1 := by
  obtain ⟨p, hp, hlen⟩ := (hG u v).exists_path_of_dist
  have hlt : p.length < Fintype.card V := hp.length_lt
  omega

/-- On a connected graph $\mathcal{G}$, the eccentricity $\epsilon(v)$ of any node is at most
$|\mathcal{V}| - 1$, and hence at most $|\mathcal{V}|$. -/
theorem nodeEccentricity_le_card_sub_one {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    nodeEccentricity G v ≤ Fintype.card V - 1 :=
  (nodeEccentricity_le_iff hG v (Fintype.card V - 1)).mpr (dist_le_card_sub_one hG v)

theorem nodeEccentricity_le_card {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    nodeEccentricity G v ≤ Fintype.card V :=
  (nodeEccentricity_le_card_sub_one hG v).trans (Nat.sub_le _ _)

/-- On a connected graph $\mathcal{I}$, the schedule horizon $\eta = \epsilon(\mathcal{I})$ is
bounded by $|\mathcal{V}|$ (Section III-D, line 425: "because $\eta$ can be bounded by
$|\mathcal{V}|$"). -/
theorem numTimeSlots_le_card {I : SimpleGraph V} (hI : I.Connected) :
    numTimeSlots I ≤ Fintype.card V := by
  have : Nonempty V := hI.nonempty
  calc
    numTimeSlots I = graphEccentricity I := rfl
    _ ≤ nodeEccentricity I (Classical.arbitrary V) :=
      graphEccentricity_le_nodeEccentricity hI _
    _ ≤ Fintype.card V := nodeEccentricity_le_card hI _

/-- The total number of entries $\eta \times |\mathcal{V}|^2$ across the $\eta =
\epsilon(\mathcal{I})$ transmission matrices in $\mathcal{A}$ is at most $|\mathcal{V}|^3$
(Section III-D, line 425: "the initialization of $\mathcal{A}$ can take
$\mathcal{O}(\eta \times |\mathcal{V}|^2)$ and because $\eta$ can be bounded by $|\mathcal{V}|$,
this step may take $\mathcal{O}(|\mathcal{V}|^3)$"). -/
theorem schedulerMatrixEntries_le_cube {I : SimpleGraph V} (hI : I.Connected) :
    numTimeSlots I * Fintype.card V ^ 2 ≤ Fintype.card V ^ 3 := by
  calc
    numTimeSlots I * Fintype.card V ^ 2
      ≤ Fintype.card V * Fintype.card V ^ 2 :=
        Nat.mul_le_mul_right _ (numTimeSlots_le_card hI)
    _ = Fintype.card V ^ 3 := by ring

end ComplexityBounds

end Papers.arxiv_2405_00681
