module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Zhang, Ye Hu, Minchae Jung,
   "Latency Optimization in LEO Satellite Communications with Hybrid Beam Pattern and
   Interference Control", arXiv:2411.09600 (v1), https://arxiv.org/abs/2411.09600v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.PrimalDual.DualDecomposition.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2411_09600.BeamAssociation
public import Papers.arxiv_2411_09600.ChannelAndInterference

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Graph-Based Beam-Frequency Allocation, Dual Decomposition, and Generative Graph Policy

Formalization under standard Lean axioms of the bipartite graph model, two-round message
propagation, Lagrange dual decomposition, and neural graph-generative channel allocation from
Section III-B of Zhang, Hu, and Jung, *"Latency Optimization in LEO Satellite Communications with
Hybrid Beam Pattern and Interference Control"* (`arXiv:2411.09600v1`).

## Main declarations

- **Bipartite beam-channel graph**: `Papers.arxiv_2411_09600.BeamChannelGraph`,
  `Papers.arxiv_2411_09600.emptyGraph`, `Papers.arxiv_2411_09600.hasEdge`,
  `Papers.arxiv_2411_09600.addEdge`, `Papers.arxiv_2411_09600.beamChannelDegree`,
  `Papers.arxiv_2411_09600.edgeFinset`, `Papers.arxiv_2411_09600.edgeCount`,
  `Papers.arxiv_2411_09600.toSimpleGraph`,
  `Papers.arxiv_2411_09600.toSimpleGraph_isBipartite`,
  `Papers.arxiv_2411_09600.beamChannelDegree_eq_degree`,
  `Papers.arxiv_2411_09600.beamChannelDegree_empty`,
  `Papers.arxiv_2411_09600.beamChannelDegree_addEdge_le`, and
  `Papers.arxiv_2411_09600.card_edges_addEdge`.
- **Node features and two-round message passing**:
  `Papers.arxiv_2411_09600.BeamVertexFeature`, `Papers.arxiv_2411_09600.ChannelInitMsg`,
  `Papers.arxiv_2411_09600.BeamPowerMsg`, `Papers.arxiv_2411_09600.ChannelCciMsg`,
  `Papers.arxiv_2411_09600.beamVertexFeatureOfQueue`,
  `Papers.arxiv_2411_09600.aggregateChannelCciMsg`,
  `Papers.arxiv_2411_09600.aggregateChannelCciMsg_eq`, and
  `Papers.arxiv_2411_09600.intraCci_strictMono_add_beam`.
- **Single-link rate strict concavity and Lagrange dual decomposition**:
  `Papers.arxiv_2411_09600.linkRateOfPower`,
  `Papers.arxiv_2411_09600.strictConcaveOn_linkRateOfPower`,
  `Papers.arxiv_2411_09600.concaveOn_fixedInterferenceSumRate`,
  `Papers.arxiv_2411_09600.powerEpfdCoupling`, `Papers.arxiv_2411_09600.powerEpfdRhs`,
  `Papers.arxiv_2411_09600.powerEpfdBlockSet`, `Papers.arxiv_2411_09600.powerEpfdObjective`,
  `Papers.arxiv_2411_09600.powerEpfdAugment`,
  `Papers.arxiv_2411_09600.mem_powerEpfdCoupledSet_iff`,
  `Papers.arxiv_2411_09600.powerEpfd_weak_duality`, and
  `Papers.arxiv_2411_09600.concaveOn_powerEpfdDual`.
- **Sigmoid, degree-masked softmax, and graph generation**:
  `Papers.arxiv_2411_09600.sigmoid`, `Papers.arxiv_2411_09600.sigmoid_pos`,
  `Papers.arxiv_2411_09600.sigmoid_lt_one`, `Papers.arxiv_2411_09600.strictMono_sigmoid`,
  `Papers.arxiv_2411_09600.maskedSoftmax`,
  `Papers.arxiv_2411_09600.maskedSoftmax_nonneg`,
  `Papers.arxiv_2411_09600.maskedSoftmax_eq_zero_of_not_mem`,
  `Papers.arxiv_2411_09600.sum_maskedSoftmax_eq_one`,
  `Papers.arxiv_2411_09600.eligibleBeams`, `Papers.arxiv_2411_09600.literalAlgorithm1`,
  `Papers.arxiv_2411_09600.repairedGraphGeneration`,
  `Papers.arxiv_2411_09600.repairedGraphGeneration_degree_le`, and
  `Papers.arxiv_2411_09600.repairedGraphGeneration_monotone`.
- **Output probability expressions and trajectory normalization**:
  `Papers.arxiv_2411_09600.literalEdgeProb`,
  `Papers.arxiv_2411_09600.literalGraphProb`,
  `Papers.arxiv_2411_09600.indepGraphProb`,
  `Papers.arxiv_2411_09600.indepGraphProb_nonneg`,
  `Papers.arxiv_2411_09600.sum_indepGraphProb_eq_one`,
  `Papers.arxiv_2411_09600.disjointStepEdgeProb`,
  `Papers.arxiv_2411_09600.disjointStepEdgeProb_nonneg`,
  `Papers.arxiv_2411_09600.disjointStepEdgeProb_le_one`,
  `Papers.arxiv_2411_09600.expectedLatency`,
  `Papers.arxiv_2411_09600.expectedLatency_const`, and
  `Papers.arxiv_2411_09600.expectedLatency_mono`.

## Source correspondence (`arXiv:2411.09600v1`)

- Section III-B1 (Graph-based model): bipartite graph `G = (B ∪ M, E)` (`BeamChannelGraph`),
  beam node features `n_b = [u(b), P_{s,b}, Q^t_{u(b),s}, τ^t_{u(b),s}]` (`BeamVertexFeature`),
  channel initialization message `g^0_{m,b} = [ξ_{u(b),s,m}, L_{u(b),s,m}]` (`ChannelInitMsg`),
  beam power message `g^0_{b,m} = [u_b, P_{s,b,m}, G^T_{u,s,b}, G^R_{u,s,b}]` (`BeamPowerMsg`),
  channel CCI message `g^1_{m,b} = [I_{u(b),s,b,m}, O_{u(b),s,b,m}]` (`ChannelCciMsg`), and
  Lagrange dual decomposition of the power-and-EPFD rate maximization subproblem.
- Section III-B2 and Algorithm 1 (Generative graph for beam-frequency allocations): edge-addition
  gate `f_{addedge}` (`sigmoid`), degree-masked beam selection `f_{node}` (`maskedSoftmax`),
  literal single-pass Algorithm 1 (`literalAlgorithm1`), and the repaired nested per-channel
  edge-generation loop (`repairedGraphGeneration`) preserving the channel-aggregation degree
  bound `N`.
- Section III-B3 (Output distribution and training): trajectory edge probability `Pr(e_{m,b} ∈ E)`
  (`literalEdgeProb`, `disjointStepEdgeProb`), graph probability `Pr(G)` (`literalGraphProb`,
  `indepGraphProb`), and expected latency objective `E[τ_s]` (`expectedLatency`).
-/

@[expose] public section

namespace Papers.arxiv_2411_09600

open scoped InnerProductSpace
open PaperLib

/-! ### 1. Bipartite Beam-Channel Graph on `SimpleGraph (Fin B ⊕ Fin M)` -/

section BipartiteBeamChannelGraph

/-- Bipartite incidence representation between `B` spot beams and `M` frequency channels. -/
@[ext]
structure BeamChannelGraph (B M : ℕ) where
  /-- Boolean adjacency matrix indicating whether spot beam `b` uses frequency channel `m`. -/
  adj : Fin B → Fin M → Bool

/-- Edgeless bipartite beam-channel graph with `B` beams and `M` channels. -/
@[simp]
def emptyGraph (B M : ℕ) : BeamChannelGraph B M where
  adj _ _ := false

/-- Unfolding lemma for `emptyGraph`. -/
theorem emptyGraph_def (B M : ℕ) : emptyGraph B M = ⟨fun _ _ ↦ false⟩ := rfl

/-- Adjacency entries of `emptyGraph` are identically `false`. -/
@[simp, grind =]
theorem emptyGraph_adj (B M : ℕ) (b : Fin B) (m : Fin M) :
    (emptyGraph B M).adj b m = false := rfl

/-- Edge presence predicate between beam `b` and channel `m` in `G`. -/
def BeamChannelGraph.hasEdge {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) (m : Fin M) :
    Prop :=
  G.adj b m = true

/-- Edge presence predicate between beam `b` and channel `m` in `G`. -/
abbrev hasEdge {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) (m : Fin M) : Prop :=
  G.hasEdge b m

/-- Definitional unfolding lemma for `hasEdge`. -/
theorem hasEdge_def {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) (m : Fin M) :
    G.hasEdge b m = (G.adj b m = true) := rfl

/-- Characterization of `hasEdge` in terms of `G.adj`. -/
@[simp, grind =]
theorem hasEdge_iff {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) (m : Fin M) :
    G.hasEdge b m ↔ G.adj b m = true := Iff.rfl

instance instDecidableHasEdge {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) (m : Fin M) :
    Decidable (G.hasEdge b m) :=
  inferInstanceAs (Decidable (G.adj b m = true))

/-- No edges exist in `emptyGraph`. -/
theorem not_hasEdge_emptyGraph {B M : ℕ} (b : Fin B) (m : Fin M) :
    ¬ (emptyGraph B M).hasEdge b m := by simp

/-- Graph obtained by adding edge `(b, m)` to `G`. -/
def BeamChannelGraph.addEdge {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) (m : Fin M) :
    BeamChannelGraph B M where
  adj b' m' := if b' = b ∧ m' = m then true else G.adj b' m'

/-- Graph obtained by adding edge `(b, m)` to `G`. -/
abbrev addEdge {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) (m : Fin M) :
    BeamChannelGraph B M :=
  G.addEdge b m

/-- Definitional unfolding lemma for `addEdge`. -/
theorem addEdge_def {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) (m : Fin M) :
    G.addEdge b m = ⟨fun b' m' ↦ if b' = b ∧ m' = m then true else G.adj b' m'⟩ := rfl

/-- Pointwise adjacency entry of `G.addEdge b m`. -/
@[simp, grind =]
theorem addEdge_adj {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) (m : Fin M)
    (b' : Fin B) (m' : Fin M) :
    (G.addEdge b m).adj b' m' = if b' = b ∧ m' = m then true else G.adj b' m' := rfl

/-- Edge membership characterization for `G.addEdge b m`. -/
theorem hasEdge_addEdge_iff {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) (m : Fin M)
    (b' : Fin B) (m' : Fin M) :
    (G.addEdge b m).hasEdge b' m' ↔ (b' = b ∧ m' = m) ∨ G.hasEdge b' m' := by
  rw [hasEdge_def, addEdge_adj]
  split_ifs with h <;> simp [h]

/-- Adding an edge preserves all existing edges of `G`. -/
theorem hasEdge_addEdge_of_hasEdge {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) (m : Fin M)
    {b' : Fin B} {m' : Fin M} (h : G.hasEdge b' m') :
    (G.addEdge b m).hasEdge b' m' :=
  (hasEdge_addEdge_iff G b m b' m').mpr (Or.inr h)

/-- Number of frequency channels allocated to spot beam `b` in `G`. -/
def BeamChannelGraph.beamChannelDegree {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) : ℕ :=
  (Finset.univ.filter fun m ↦ G.hasEdge b m).card

/-- Number of frequency channels allocated to spot beam `b` in `G`. -/
abbrev beamChannelDegree {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) : ℕ :=
  G.beamChannelDegree b

/-- Definitional unfolding lemma for `beamChannelDegree`. -/
theorem beamChannelDegree_def {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) :
    G.beamChannelDegree b = (Finset.univ.filter fun m ↦ G.hasEdge b m).card := rfl

/-- Simplification lemma for `beamChannelDegree`. -/
@[simp, grind =]
theorem beamChannelDegree_apply {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) :
    G.beamChannelDegree b = (Finset.univ.filter fun m ↦ G.hasEdge b m).card := rfl

/-- Finset of all active beam-channel pairs `(b, m)` in `G`. -/
def BeamChannelGraph.edgeFinset {B M : ℕ} (G : BeamChannelGraph B M) : Finset (Fin B × Fin M) :=
  Finset.univ.filter fun e : Fin B × Fin M ↦ G.hasEdge e.1 e.2

/-- Finset of all active beam-channel pairs `(b, m)` in `G`. -/
abbrev edgeFinset {B M : ℕ} (G : BeamChannelGraph B M) : Finset (Fin B × Fin M) :=
  G.edgeFinset

/-- Definitional unfolding lemma for `edgeFinset`. -/
theorem edgeFinset_def {B M : ℕ} (G : BeamChannelGraph B M) :
    G.edgeFinset = Finset.univ.filter fun e : Fin B × Fin M ↦ G.hasEdge e.1 e.2 := rfl

/-- Simplification lemma for `edgeFinset`. -/
@[simp, grind =]
theorem edgeFinset_apply {B M : ℕ} (G : BeamChannelGraph B M) :
    G.edgeFinset = Finset.univ.filter fun e : Fin B × Fin M ↦ G.hasEdge e.1 e.2 := rfl

/-- Total number of active beam-channel edges in `G`. -/
def BeamChannelGraph.edgeCount {B M : ℕ} (G : BeamChannelGraph B M) : ℕ :=
  G.edgeFinset.card

/-- Total number of active beam-channel edges in `G`. -/
abbrev edgeCount {B M : ℕ} (G : BeamChannelGraph B M) : ℕ :=
  G.edgeCount

/-- Definitional unfolding lemma for `edgeCount`. -/
theorem edgeCount_def {B M : ℕ} (G : BeamChannelGraph B M) :
    G.edgeCount = G.edgeFinset.card := rfl

/-- Simplification lemma for `edgeCount`. -/
@[simp, grind =]
theorem edgeCount_apply {B M : ℕ} (G : BeamChannelGraph B M) :
    G.edgeCount = G.edgeFinset.card := rfl

/-- Embedding of `BeamChannelGraph B M` as an undirected `SimpleGraph` on `Fin B ⊕ Fin M`. -/
def BeamChannelGraph.toSimpleGraph {B M : ℕ} (G : BeamChannelGraph B M) :
    SimpleGraph (Fin B ⊕ Fin M) where
  Adj u v := match u, v with
    | Sum.inl b, Sum.inr m => G.hasEdge b m
    | Sum.inr m, Sum.inl b => G.hasEdge b m
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Embedding of `BeamChannelGraph B M` as an undirected `SimpleGraph` on `Fin B ⊕ Fin M`. -/
abbrev toSimpleGraph {B M : ℕ} (G : BeamChannelGraph B M) : SimpleGraph (Fin B ⊕ Fin M) :=
  G.toSimpleGraph

instance instDecidableRelToSimpleGraphAdj {B M : ℕ} (G : BeamChannelGraph B M) :
    DecidableRel G.toSimpleGraph.Adj
  | Sum.inl b, Sum.inr m => inferInstanceAs (Decidable (G.hasEdge b m))
  | Sum.inr m, Sum.inl b => inferInstanceAs (Decidable (G.hasEdge b m))
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inr _, Sum.inr _ => isFalse id

/-- Adjacency between beam vertex `Sum.inl b` and channel vertex `Sum.inr m` in
`G.toSimpleGraph`. -/
@[simp]
theorem toSimpleGraph_adj_inl_inr {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) (m : Fin M) :
    G.toSimpleGraph.Adj (Sum.inl b) (Sum.inr m) ↔ G.hasEdge b m := Iff.rfl

/-- Adjacency between channel vertex `Sum.inr m` and beam vertex `Sum.inl b` in
`G.toSimpleGraph`. -/
@[simp]
theorem toSimpleGraph_adj_inr_inl {B M : ℕ} (G : BeamChannelGraph B M) (m : Fin M) (b : Fin B) :
    G.toSimpleGraph.Adj (Sum.inr m) (Sum.inl b) ↔ G.hasEdge b m := Iff.rfl

/-- Every edge of `G.toSimpleGraph` connects a beam vertex on the left with a channel vertex on
the right. -/
theorem toSimpleGraph_isBipartite {B M : ℕ} (G : BeamChannelGraph B M) :
    ∀ u v, G.toSimpleGraph.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  rintro (b | m) (b' | m') huv
  · exact False.elim huv
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact False.elim huv

/-- The channel-aggregation degree `G.beamChannelDegree b` equals the graph degree of `Sum.inl b`
in `G.toSimpleGraph`. -/
theorem beamChannelDegree_eq_degree {B M : ℕ} (G : BeamChannelGraph B M) (b : Fin B) :
    G.beamChannelDegree b = G.toSimpleGraph.degree (Sum.inl b) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, beamChannelDegree_def]
  let s : Finset (Fin M) := Finset.univ.filter fun m ↦ G.hasEdge b m
  have hImg : G.toSimpleGraph.neighborFinset (Sum.inl b) = s.image Sum.inr := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v with
    | inl b' => simp [BeamChannelGraph.toSimpleGraph]
    | inr m => simp [BeamChannelGraph.toSimpleGraph, s]
  rw [hImg, Finset.card_image_of_injective s Sum.inr_injective]

/-- Every spot beam has degree `0` in `emptyGraph`. -/
theorem beamChannelDegree_empty {B M : ℕ} (b : Fin B) :
    (emptyGraph B M).beamChannelDegree b = 0 := by simp

private theorem beamChannelDegree_addEdge_ne {B M : ℕ} (G : BeamChannelGraph B M)
    {b b' : Fin B} (m : Fin M) (h : b' ≠ b) :
    (G.addEdge b m).beamChannelDegree b' = G.beamChannelDegree b' := by
  simp only [beamChannelDegree_def]
  congr 1
  ext m'
  simp [h]

private theorem beamChannelDegree_addEdge_self_le {B M : ℕ} (G : BeamChannelGraph B M)
    (b : Fin B) (m : Fin M) :
    (G.addEdge b m).beamChannelDegree b ≤ G.beamChannelDegree b + 1 := by
  simp only [beamChannelDegree_def]
  have hSub :
      (Finset.univ.filter fun m' ↦ (G.addEdge b m).hasEdge b m') =
        insert m (Finset.univ.filter fun m' ↦ G.hasEdge b m') := by
    ext m'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasEdge_addEdge_iff,
      Finset.mem_insert]
  rw [hSub]
  exact Finset.card_insert_le _ _

/-- Adding an edge `(b, m)` preserves the maximum channel-aggregation degree bound `N` across all
beams whenever `G.beamChannelDegree b < N`. -/
theorem beamChannelDegree_addEdge_le {B M : ℕ} (G : BeamChannelGraph B M) {b : Fin B} (m : Fin M)
    {N : ℕ} (hb : G.beamChannelDegree b < N) (hAll : ∀ b', G.beamChannelDegree b' ≤ N) :
    ∀ b', (G.addEdge b m).beamChannelDegree b' ≤ N := by
  intro b'
  by_cases hEq : b' = b
  · subst hEq
    exact (beamChannelDegree_addEdge_self_le G b' m).trans hb
  · rw [beamChannelDegree_addEdge_ne G m hEq]
    exact hAll b'

/-- Adding a new edge `(b, m)` not already present in `G` increases `G.edgeCount` by `1`. -/
theorem card_edges_addEdge {B M : ℕ} (G : BeamChannelGraph B M) {b : Fin B} {m : Fin M}
    (hNew : ¬ G.hasEdge b m) :
    (G.addEdge b m).edgeCount = G.edgeCount + 1 := by
  simp only [edgeCount_def, edgeFinset_def]
  have hIns :
      (Finset.univ.filter fun e : Fin B × Fin M ↦ (G.addEdge b m).hasEdge e.1 e.2) =
        insert (b, m) (Finset.univ.filter fun e : Fin B × Fin M ↦ G.hasEdge e.1 e.2) := by
    ext ⟨b', m'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasEdge_addEdge_iff,
      Finset.mem_insert, Prod.mk.injEq]
  have hNotMem :
      (b, m) ∉ (Finset.univ.filter fun e : Fin B × Fin M ↦ G.hasEdge e.1 e.2) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hNew
  rw [hIns, Finset.card_insert_of_notMem hNotMem]

/-- Total edge count equals the sum of channel-aggregation degrees across all spot beams. -/
theorem edgeCount_eq_sum_beamChannelDegree {B M : ℕ} (G : BeamChannelGraph B M) :
    G.edgeCount = ∑ b : Fin B, G.beamChannelDegree b := by
  simp only [edgeCount_def, edgeFinset_def, beamChannelDegree_def, Finset.card_filter]
  exact Fintype.sum_prod_type _

end BipartiteBeamChannelGraph

/-! ### 2. Node Features and Two-Round Information Propagation -/

section InformationPropagation

/-- Spot-beam vertex feature vector carrying the associated UT location, allocated beam power,
remaining buffer queue, and accumulated waiting time. -/
@[ext]
structure BeamVertexFeature where
  /-- 3D ECI coordinates of the user terminal assigned to the spot beam. -/
  utLoc : EuclideanSpace ℝ (Fin 3)
  /-- Total transmit power allocated to the spot beam. -/
  beamPower : ℝ
  /-- Remaining data backlog in the satellite buffer for the associated UT. -/
  queueLen : ℝ
  /-- Accumulated waiting duration of the associated UT's traffic in the buffer. -/
  waitingTime : ℝ

/-- Construct a spot-beam vertex feature vector from cluster selection and queue-proportional
beam power allocation. -/
noncomputable def beamVertexFeatureOfQueue {U B : ℕ} (totalPower : ℝ)
    (queue : Fin U → ℝ) (waitingTime : Fin U → ℝ) (loc : Fin U → EuclideanSpace ℝ (Fin 3))
    (cluster : Fin B → Finset (Fin U)) (hne : ∀ b : Fin B, (cluster b).Nonempty)
    (b : Fin B) : BeamVertexFeature :=
  let u := selectHighestLatencyUt (cluster b) (hne b) waitingTime
  let beamQueue : Fin B → ℝ := fun b' ↦
    queue (selectHighestLatencyUt (cluster b') (hne b') waitingTime)
  { utLoc := loc u
    beamPower := proportionalBeamPower totalPower beamQueue b
    queueLen := queue u
    waitingTime := waitingTime u }

/-- Initial channel-to-beam propagation message carrying atmospheric attenuation and free-space
path loss. -/
@[ext]
structure ChannelInitMsg where
  /-- Atmospheric attenuation factor on the link. -/
  atmoLoss : ℝ
  /-- Free-space path loss on the link. -/
  pathLoss : ℝ

/-- Beam-to-channel propagation message carrying the served UT location, per-channel transmit
power, and transmitter/receiver linear antenna gains. -/
@[ext]
structure BeamPowerMsg where
  /-- 3D ECI coordinates of the user terminal served by the beam. -/
  utLoc : EuclideanSpace ℝ (Fin 3)
  /-- Transmit power allocated to the beam on the given channel. -/
  chanPower : ℝ
  /-- Linear transmitter antenna gain toward the target user terminal. -/
  gTx : ℝ
  /-- Linear receiver antenna gain of the target user terminal. -/
  gRx : ℝ

/-- Channel-to-beam co-channel interference message carrying aggregated intra-satellite and
inter-satellite interference powers. -/
@[ext]
structure ChannelCciMsg where
  /-- Intra-satellite co-channel interference power experienced on the beam-channel pair. -/
  intraCci : ℝ
  /-- Inter-satellite co-channel interference power experienced on the beam-channel pair. -/
  interCci : ℝ

/-- Channel-node message aggregation computing the intra-satellite and inter-satellite CCI
message `ChannelCciMsg` for beam `b` from the beam power messages of the serving satellite and
neighboring satellites. -/
noncomputable def aggregateChannelCciMsg {B S' B' : ℕ}
    (initMsg : ChannelInitMsg) (beamMsg : Fin B → BeamPowerMsg)
    (nbrInit : Fin S' → ChannelInitMsg) (nbrMsg : Fin S' → Fin B' → BeamPowerMsg)
    (b : Fin B) : ChannelCciMsg where
  intraCci :=
    ∑ b' ∈ Finset.univ.erase b,
      (beamMsg b').chanPower *
        (channelGain (beamMsg b').gTx (beamMsg b').gRx initMsg.atmoLoss initMsg.pathLoss) ^ 2
  interCci :=
    ∑ s' : Fin S', ∑ b' : Fin B',
      (nbrMsg s' b').chanPower *
        (channelGain (nbrMsg s' b').gTx (nbrMsg s' b').gRx
          (nbrInit s').atmoLoss (nbrInit s').pathLoss) ^ 2

/-- Definitional unfolding lemma for `aggregateChannelCciMsg`. -/
theorem aggregateChannelCciMsg_def {B S' B' : ℕ}
    (initMsg : ChannelInitMsg) (beamMsg : Fin B → BeamPowerMsg)
    (nbrInit : Fin S' → ChannelInitMsg) (nbrMsg : Fin S' → Fin B' → BeamPowerMsg)
    (b : Fin B) :
    aggregateChannelCciMsg initMsg beamMsg nbrInit nbrMsg b =
      ⟨∑ b' ∈ Finset.univ.erase b,
          (beamMsg b').chanPower *
            (channelGain (beamMsg b').gTx (beamMsg b').gRx
              initMsg.atmoLoss initMsg.pathLoss) ^ 2,
        ∑ s' : Fin S', ∑ b' : Fin B',
          (nbrMsg s' b').chanPower *
            (channelGain (nbrMsg s' b').gTx (nbrMsg s' b').gRx
              (nbrInit s').atmoLoss (nbrInit s').pathLoss) ^ 2⟩ :=
  rfl

/-- Exact agreement between `aggregateChannelCciMsg` and the physical-layer functions
`intraSatelliteCci` and `interSatelliteCci`. -/
theorem aggregateChannelCciMsg_eq {B S' B' : ℕ}
    (initMsg : ChannelInitMsg) (beamMsg : Fin B → BeamPowerMsg)
    (nbrInit : Fin S' → ChannelInitMsg) (nbrMsg : Fin S' → Fin B' → BeamPowerMsg)
    (b : Fin B) :
    (aggregateChannelCciMsg initMsg beamMsg nbrInit nbrMsg b).intraCci =
      intraSatelliteCci (fun b' ↦ (beamMsg b').chanPower)
        (fun b' ↦ channelGain (beamMsg b').gTx (beamMsg b').gRx
          initMsg.atmoLoss initMsg.pathLoss) b ∧
    (aggregateChannelCciMsg initMsg beamMsg nbrInit nbrMsg b).interCci =
      interSatelliteCci (fun s' b' ↦ (nbrMsg s' b').chanPower)
        (fun s' b' ↦ channelGain (nbrMsg s' b').gTx (nbrMsg s' b').gRx
          (nbrInit s').atmoLoss (nbrInit s').pathLoss) := by
  rw [aggregateChannelCciMsg_def, intraSatelliteCci_apply, interSatelliteCci_apply]
  exact ⟨rfl, rfl⟩

/-- Adding a co-channel beam `b' ≠ b` with strictly positive transmit power and nonzero channel
gain strictly increases the intra-satellite CCI experienced at beam `b`. -/
theorem intraCci_strictMono_add_beam {B S' B' : ℕ}
    (initMsg : ChannelInitMsg)
    (beamMsg₁ beamMsg₂ : Fin B → BeamPowerMsg)
    (nbrInit : Fin S' → ChannelInitMsg) (nbrMsg : Fin S' → Fin B' → BeamPowerMsg)
    {b b' : Fin B} (hb' : b' ≠ b)
    (hPowerLe : ∀ j, j ≠ b → (beamMsg₁ j).chanPower ≤ (beamMsg₂ j).chanPower)
    (hGainEq : ∀ j, j ≠ b →
      channelGain (beamMsg₁ j).gTx (beamMsg₁ j).gRx initMsg.atmoLoss initMsg.pathLoss =
        channelGain (beamMsg₂ j).gTx (beamMsg₂ j).gRx initMsg.atmoLoss initMsg.pathLoss)
    (hPowerLt : (beamMsg₁ b').chanPower < (beamMsg₂ b').chanPower)
    (hGainNe :
      channelGain (beamMsg₂ b').gTx (beamMsg₂ b').gRx initMsg.atmoLoss initMsg.pathLoss ≠ 0) :
    (aggregateChannelCciMsg initMsg beamMsg₁ nbrInit nbrMsg b).intraCci <
      (aggregateChannelCciMsg initMsg beamMsg₂ nbrInit nbrMsg b).intraCci := by
  simp only [aggregateChannelCciMsg_def]
  have hbMem : b' ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hb', Finset.mem_univ b'⟩
  refine Finset.sum_lt_sum ?_ ⟨b', hbMem, ?_⟩
  · intro j hj
    have hjNe : j ≠ b := (Finset.mem_erase.mp hj).1
    rw [hGainEq j hjNe]
    exact mul_le_mul_of_nonneg_right (hPowerLe j hjNe) (sq_nonneg _)
  · rw [hGainEq b' hb']
    exact mul_lt_mul_of_pos_right hPowerLt (sq_pos_of_ne_zero hGainNe)

end InformationPropagation

/-! ### 3. Single-Link Rate Strict Concavity and Lagrange Dual Decomposition -/

section RateConcavityAndDualDecomposition

/-- Single-link Shannon data rate `beta * log_2 (1 + alpha * p)` as a function of transmit
power `p`, where `alpha = |H|^2 / (σ^2 + I + O)` is the effective channel-to-interference-and-noise
ratio. -/
noncomputable def linkRateOfPower (beta alpha p : ℝ) : ℝ :=
  beta * Real.logb 2 (1 + alpha * p)

/-- Definitional unfolding lemma for `linkRateOfPower`. -/
theorem linkRateOfPower_def (beta alpha p : ℝ) :
    linkRateOfPower beta alpha p = beta * Real.logb 2 (1 + alpha * p) :=
  rfl

/-- Simplification lemma for `linkRateOfPower`. -/
@[simp, grind =]
theorem linkRateOfPower_apply (beta alpha p : ℝ) :
    linkRateOfPower beta alpha p = beta * Real.logb 2 (1 + alpha * p) :=
  rfl

/-- `linkRateOfPower` is nonnegative when `0 ≤ beta`, `0 ≤ alpha`, and `0 ≤ p`. -/
theorem linkRateOfPower_nonneg {beta alpha p : ℝ} (hBeta : 0 ≤ beta) (hAlpha : 0 ≤ alpha)
    (hp : 0 ≤ p) :
    0 ≤ linkRateOfPower beta alpha p := by
  rw [linkRateOfPower_def]
  exact mul_nonneg hBeta (Real.logb_nonneg (by norm_num) (by nlinarith))

/-- Exact identification of `linkRateOfPower` with `beta * log_2 (1 + downlinkSinr ...)`. -/
theorem linkRateOfPower_eq_logb_downlinkSinr (beta p gainSq noisePower intraCci interCci : ℝ) :
    linkRateOfPower beta (gainSq / (noisePower + intraCci + interCci)) p =
      beta * Real.logb 2 (1 + downlinkSinr p gainSq noisePower intraCci interCci) := by
  rw [linkRateOfPower_def, downlinkSinr_apply]
  congr 2
  ring

/-- For fixed positive bandwidth `beta > 0` and positive channel-to-interference-and-noise ratio
`alpha > 0`, `linkRateOfPower beta alpha` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_linkRateOfPower {beta alpha : ℝ} (hBeta : 0 < beta) (hAlpha : 0 < alpha) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (linkRateOfPower beta alpha) := by
  refine ⟨convex_Ici (0 : ℝ), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, linkRateOfPower_def, Real.logb]
  have hxMem : 1 + alpha * x ∈ Set.Ioi (0 : ℝ) := by
    change 0 < 1 + alpha * x
    nlinarith [Set.mem_Ici.mp hx]
  have hyMem : 1 + alpha * y ∈ Set.Ioi (0 : ℝ) := by
    change 0 < 1 + alpha * y
    nlinarith [Set.mem_Ici.mp hy]
  have hNe : 1 + alpha * x ≠ 1 + alpha * y := by
    intro hEq
    apply hxy
    exact mul_left_cancel₀ hAlpha.ne' (by linarith)
  have hLog := strictConcaveOn_log_Ioi.2 hxMem hyMem hNe ha hb hab
  simp only [smul_eq_mul] at hLog
  have hAff : a * (1 + alpha * x) + b * (1 + alpha * y) = 1 + alpha * (a * x + b * y) := by
    calc
      a * (1 + alpha * x) + b * (1 + alpha * y)
          = (a + b) + alpha * (a * x + b * y) := by ring
      _ = 1 + alpha * (a * x + b * y) := by rw [hab]
  rw [hAff] at hLog
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hScale : 0 < beta / Real.log 2 := div_pos hBeta hLog2
  calc
    a * (beta * (Real.log (1 + alpha * x) / Real.log 2)) +
        b * (beta * (Real.log (1 + alpha * y) / Real.log 2))
        = (beta / Real.log 2) * (a * Real.log (1 + alpha * x) + b * Real.log (1 + alpha * y)) := by
          ring
    _ < (beta / Real.log 2) * Real.log (1 + alpha * (a * x + b * y)) :=
          mul_lt_mul_of_pos_left hLog hScale
    _ = beta * (Real.log (1 + alpha * (a * x + b * y)) / Real.log 2) := by ring

private lemma concaveOn_linkRateOfPower_nonneg {beta alpha : ℝ}
    (hBeta : 0 ≤ beta) (hAlpha : 0 ≤ alpha) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (linkRateOfPower beta alpha) := by
  rcases eq_or_lt_of_le hBeta with rfl | hBpos
  · refine ⟨convex_Ici (0 : ℝ), fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp
  · rcases eq_or_lt_of_le hAlpha with rfl | hApos
    · refine ⟨convex_Ici (0 : ℝ), fun x _ y _ a b _ _ _ ↦ ?_⟩
      simp
    · exact (strictConcaveOn_linkRateOfPower hBpos hApos).concaveOn

/-- Under fixed interference (`alpha b m ≥ 0`) and nonnegative channel bandwidth `beta ≥ 0`,
the multi-beam multi-channel sum rate is concave on the nonnegative orthant. -/
theorem concaveOn_fixedInterferenceSumRate {B M : ℕ} {beta : ℝ} (hBeta : 0 ≤ beta)
    {alpha : Fin B → Fin M → ℝ} (hAlpha : ∀ b m, 0 ≤ alpha b m) :
    ConcaveOn ℝ {p : Fin B → Fin M → ℝ | ∀ b m, 0 ≤ p b m}
      (fun p ↦ ∑ b : Fin B, ∑ m : Fin M, linkRateOfPower beta (alpha b m) (p b m)) := by
  have hConv : Convex ℝ {p : Fin B → Fin M → ℝ | ∀ b m, 0 ≤ p b m} := by
    intro p hp q hq a c ha hc _ b m
    exact add_nonneg (mul_nonneg ha (hp b m)) (mul_nonneg hc (hq b m))
  refine ⟨hConv, fun p hp q hq a c ha hc hac ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
  have hConc := (concaveOn_linkRateOfPower_nonneg hBeta (hAlpha b m)).2
    (hp b m) (hq b m) ha hc hac
  simpa [smul_eq_mul] using hConc

/-- Unit coupling direction in `EuclideanSpace ℝ (Fin (1 + R))` associated with beam `b` and
channel `m`: coordinate `0` tracks total transmit power, and coordinates `1, ..., R` track
per-protected-UT EPFD contributions. -/
noncomputable def powerEpfdUnitVec {B M R : ℕ}
    (protActive : Fin R → Fin M → Bool) (gTxProt : Fin R → Fin B → ℝ)
    (distProt gRxProt gRxMax : Fin R → ℝ) (b : Fin B) (m : Fin M) :
    EuclideanSpace ℝ (Fin (1 + R)) :=
  WithLp.toLp 2 fun k : Fin (1 + R) ↦
    if hk : k.1 = 0 then 1
    else
      let r : Fin R := ⟨k.1 - 1, by omega⟩
      if protActive r m then
        (gTxProt r b / (4 * Real.pi * distProt r ^ 2)) * (gRxProt r / gRxMax r)
      else 0

/-- Blockwise constraint-coupling map for the slack-augmented power-and-EPFD problem over
`EuclideanSpace ℝ (Fin (1 + R))`. -/
noncomputable def powerEpfdCoupling {B M R : ℕ}
    (protActive : Fin R → Fin M → Bool) (gTxProt : Fin R → Fin B → ℝ)
    (distProt gRxProt gRxMax : Fin R → ℝ) :
    (Fin B × Fin M) ⊕ Fin (1 + R) → ℝ → EuclideanSpace ℝ (Fin (1 + R))
  | Sum.inl (b, m), p_bm =>
      p_bm • powerEpfdUnitVec protActive gTxProt distProt gRxProt gRxMax b m
  | Sum.inr j, s_j => EuclideanSpace.single j s_j

/-- Right-hand side coupling vector `(P_s, κ, ..., κ)` in `EuclideanSpace ℝ (Fin (1 + R))`. -/
noncomputable def powerEpfdRhs (R : ℕ) (P_s kappa : ℝ) : EuclideanSpace ℝ (Fin (1 + R)) :=
  WithLp.toLp 2 fun k : Fin (1 + R) ↦ if k.1 = 0 then P_s else kappa

/-- Local box constraint sets for power variables `[0, P_s]` and slack variables `[0, P_s]` or
`[0, κ]`. -/
def powerEpfdBlockSet (B M R : ℕ) (P_s kappa : ℝ) :
    (Fin B × Fin M) ⊕ Fin (1 + R) → Set ℝ
  | Sum.inl _ => Set.Icc 0 P_s
  | Sum.inr j => if j.1 = 0 then Set.Icc 0 P_s else Set.Icc 0 kappa

/-- Blockwise minimization objective `-linkRateOfPower beta (alpha b m) p_bm` on power blocks and
`0` on slack blocks. -/
noncomputable def powerEpfdObjective (B M R : ℕ) (beta : ℝ) (alpha : Fin B → Fin M → ℝ) :
    (Fin B × Fin M) ⊕ Fin (1 + R) → ℝ → ℝ
  | Sum.inl (b, m), p_bm => -linkRateOfPower beta (alpha b m) p_bm
  | Sum.inr _, _ => 0

/-- Slack-augmented block tuple extending a beam-channel power allocation `p` with the exact
power and EPFD slack variables. -/
noncomputable def powerEpfdAugment {B M R : ℕ}
    (protActive : Fin R → Fin M → Bool) (gTxProt : Fin R → Fin B → ℝ)
    (distProt gRxProt gRxMax : Fin R → ℝ) (P_s kappa : ℝ)
    (p : Fin B → Fin M → ℝ) :
    (Fin B × Fin M) ⊕ Fin (1 + R) → ℝ
  | Sum.inl (b, m) => p b m
  | Sum.inr j =>
      if hj : j.1 = 0 then P_s - ∑ b : Fin B, ∑ m : Fin M, p b m
      else
        let r : Fin R := ⟨j.1 - 1, by omega⟩
        kappa - totalSatelliteEpfd (protActive r) p (gTxProt r)
          (distProt r) (gRxProt r) (gRxMax r)

private lemma sum_powerEpfdCoupling_zero {B M R : ℕ}
    (protActive : Fin R → Fin M → Bool) (gTxProt : Fin R → Fin B → ℝ)
    (distProt gRxProt gRxMax : Fin R → ℝ)
    (x : (Fin B × Fin M) ⊕ Fin (1 + R) → ℝ) :
    (∑ i, powerEpfdCoupling protActive gTxProt distProt gRxProt gRxMax i (x i)) ⟨0, by omega⟩ =
      (∑ b : Fin B, ∑ m : Fin M, x (Sum.inl (b, m))) + x (Sum.inr ⟨0, by omega⟩) := by
  let k0 : Fin (1 + R) := ⟨0, by omega⟩
  have hEval :
      (∑ i, powerEpfdCoupling protActive gTxProt distProt gRxProt gRxMax i (x i)) k0 =
        ∑ i, (powerEpfdCoupling protActive gTxProt distProt gRxProt gRxMax i (x i)) k0 :=
    map_sum (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + R) ↦ ℝ) k0 ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin (1 + R) → ℝ)).toLinearMap) _ Finset.univ
  rw [hEval, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp [powerEpfdCoupling, powerEpfdUnitVec, k0]
  · have hSing : ∀ j : Fin (1 + R),
        (EuclideanSpace.single j (x (Sum.inr j))) k0 =
          if k0 = j then x (Sum.inr j) else 0 :=
      fun j ↦ by simp [PiLp.single_apply]
    simp_rw [powerEpfdCoupling, hSing]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl

private lemma sum_powerEpfdCoupling_succ {B M R : ℕ}
    (protActive : Fin R → Fin M → Bool) (gTxProt : Fin R → Fin B → ℝ)
    (distProt gRxProt gRxMax : Fin R → ℝ)
    (x : (Fin B × Fin M) ⊕ Fin (1 + R) → ℝ) (r : Fin R) :
    (∑ i, powerEpfdCoupling protActive gTxProt distProt gRxProt gRxMax i (x i))
        ⟨r.1 + 1, by omega⟩ =
      totalSatelliteEpfd (protActive r) (fun b m ↦ x (Sum.inl (b, m)))
        (gTxProt r) (distProt r) (gRxProt r) (gRxMax r) +
        x (Sum.inr ⟨r.1 + 1, by omega⟩) := by
  let kr : Fin (1 + R) := ⟨r.1 + 1, by omega⟩
  have hEval :
      (∑ i, powerEpfdCoupling protActive gTxProt distProt gRxProt gRxMax i (x i)) kr =
        ∑ i, (powerEpfdCoupling protActive gTxProt distProt gRxProt gRxMax i (x i)) kr :=
    map_sum (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + R) ↦ ℝ) kr ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin (1 + R) → ℝ)).toLinearMap) _ Finset.univ
  rw [hEval, Fintype.sum_sum_type, Fintype.sum_prod_type, totalSatelliteEpfd_apply]
  congr 1
  · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hNe : kr.1 ≠ 0 := by simp [kr]
    have hR : (⟨kr.1 - 1, by omega⟩ : Fin R) = r := Fin.ext (by simp [kr])
    simp only [powerEpfdCoupling, PiLp.smul_apply, smul_eq_mul, powerEpfdUnitVec,
      hNe, ↓reduceDIte, hR, beamChannelEpfd_apply]
    split_ifs <;> ring
  · have hSing : ∀ j : Fin (1 + R),
        (EuclideanSpace.single j (x (Sum.inr j))) kr =
          if kr = j then x (Sum.inr j) else 0 :=
      fun j ↦ by simp [PiLp.single_apply]
    simp_rw [powerEpfdCoupling, hSing]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl

/-- Membership of the slack-augmented tuple `powerEpfdAugment ... p` in
`Optimization.coupledFeasibleSet` is equivalent to nonnegativity of `p`, the total power budget
constraint, and all `R` satellite EPFD constraints. -/
theorem mem_powerEpfdCoupledSet_iff {B M R : ℕ}
    {protActive : Fin R → Fin M → Bool} {gTxProt : Fin R → Fin B → ℝ}
    {distProt gRxProt gRxMax : Fin R → ℝ} {P_s kappa : ℝ}
    (hgTx : ∀ r b, 0 ≤ gTxProt r b) (hgRx : ∀ r, 0 ≤ gRxProt r)
    (hgRxMax : ∀ r, 0 ≤ gRxMax r) (p : Fin B → Fin M → ℝ) :
    powerEpfdAugment protActive gTxProt distProt gRxProt gRxMax P_s kappa p ∈
        Optimization.coupledFeasibleSet
          (powerEpfdCoupling protActive gTxProt distProt gRxProt gRxMax)
          (powerEpfdRhs R P_s kappa)
          (powerEpfdBlockSet B M R P_s kappa) ↔
      (∀ b m, 0 ≤ p b m) ∧
      (∑ b : Fin B, ∑ m : Fin M, p b m ≤ P_s) ∧
      (∀ r : Fin R,
        totalSatelliteEpfd (protActive r) p (gTxProt r)
          (distProt r) (gRxProt r) (gRxMax r) ≤ kappa) := by
  rw [Optimization.coupledFeasibleSet_def, Set.mem_ofPred_eq, Set.mem_pi]
  simp only [Set.mem_univ, true_implies]
  constructor
  · rintro ⟨hBlock, _⟩
    refine ⟨fun b m ↦ ?_, ?_, fun r ↦ ?_⟩
    · exact (hBlock (Sum.inl (b, m))).1
    · have h0 := hBlock (Sum.inr ⟨0, by omega⟩)
      simp only [powerEpfdBlockSet, ↓reduceIte, powerEpfdAugment, ↓reduceDIte, Set.mem_Icc] at h0
      linarith
    · have hr := hBlock (Sum.inr ⟨r.1 + 1, by omega⟩)
      have hNe : (⟨r.1 + 1, by omega⟩ : Fin (1 + R)).1 ≠ 0 := by simp
      have hR : (⟨(⟨r.1 + 1, by omega⟩ : Fin (1 + R)).1 - 1, by omega⟩ : Fin R) = r :=
        Fin.ext (by simp)
      simp only [powerEpfdBlockSet, hNe, ↓reduceIte, powerEpfdAugment, ↓reduceDIte, hR,
        Set.mem_Icc] at hr
      linarith
  · rintro ⟨hNonneg, hPow, hEpfd⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · cases i with
      | inl bm =>
        rcases bm with ⟨b, m⟩
        refine ⟨hNonneg b m, ?_⟩
        have hm : p b m ≤ ∑ m' : Fin M, p b m' :=
          Finset.single_le_sum (fun m' _ ↦ hNonneg b m') (Finset.mem_univ m)
        have hb : (∑ m' : Fin M, p b m') ≤ ∑ b' : Fin B, ∑ m' : Fin M, p b' m' :=
          Finset.single_le_sum
            (fun b' _ ↦ Finset.sum_nonneg fun m' _ ↦ hNonneg b' m') (Finset.mem_univ b)
        exact hm.trans (hb.trans hPow)
      | inr j =>
        by_cases hj : j.1 = 0
        · simp only [powerEpfdBlockSet, hj, ↓reduceIte, powerEpfdAugment, ↓reduceDIte, Set.mem_Icc]
          have hSumNn : 0 ≤ ∑ b : Fin B, ∑ m : Fin M, p b m :=
            Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun m _ ↦ hNonneg b m
          exact ⟨sub_nonneg.mpr hPow, sub_le_self _ hSumNn⟩
        · simp only [powerEpfdBlockSet, hj, ↓reduceIte, powerEpfdAugment, ↓reduceDIte, Set.mem_Icc]
          let r : Fin R := ⟨j.1 - 1, by omega⟩
          have hEpfdNn : 0 ≤ totalSatelliteEpfd (protActive r) p (gTxProt r)
              (distProt r) (gRxProt r) (gRxMax r) :=
            totalSatelliteEpfd_nonneg hNonneg (hgTx r) (hgRx r) (hgRxMax r)
          exact ⟨sub_nonneg.mpr (hEpfd r), sub_le_self _ hEpfdNn⟩
    · ext k
      by_cases hk : k.1 = 0
      · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
        rw [hk0, sum_powerEpfdCoupling_zero]
        simp [powerEpfdAugment, powerEpfdRhs]
      · let r : Fin R := ⟨k.1 - 1, by omega⟩
        have hkr : k = ⟨r.1 + 1, by omega⟩ := Fin.ext (by simp [r]; omega)
        rw [hkr, sum_powerEpfdCoupling_succ]
        simp [powerEpfdAugment, powerEpfdRhs, r]

private lemma bddBelow_linearOn_Icc {M c : ℝ} :
    BddBelow ((fun x : ℝ ↦ x * c) '' Set.Icc 0 M) := by
  refine ⟨min 0 (M * c), ?_⟩
  rintro _ ⟨x, ⟨hx0, hxM⟩, rfl⟩
  rcases le_total 0 c with hc | hc
  · exact (min_le_left _ _).trans (mul_nonneg hx0 hc)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hxM hc)

private lemma bddBelow_powerEpfdLagrangian {B M R : ℕ}
    {protActive : Fin R → Fin M → Bool} {gTxProt : Fin R → Fin B → ℝ}
    {distProt gRxProt gRxMax : Fin R → ℝ} {P_s kappa beta : ℝ}
    {alpha : Fin B → Fin M → ℝ}
    (hBeta : 0 ≤ beta) (hAlpha : ∀ b m, 0 ≤ alpha b m)
    (hPs : 0 ≤ P_s)
    (lam : EuclideanSpace ℝ (Fin (1 + R))) :
    BddBelow
      ((fun x ↦ Optimization.lagrangian
        (powerEpfdObjective B M R beta alpha)
        (powerEpfdCoupling protActive gTxProt distProt gRxProt gRxMax)
        (powerEpfdRhs R P_s kappa) x lam) ''
        Set.pi Set.univ (powerEpfdBlockSet B M R P_s kappa)) := by
  refine Optimization.bddBelow_lagrangian_of_forall_bddBelow fun i ↦ ?_
  cases i with
  | inl bm =>
    rcases bm with ⟨b, m⟩
    let v := powerEpfdUnitVec protActive gTxProt distProt gRxProt gRxMax b m
    have hLin := bddBelow_linearOn_Icc (M := P_s) (c := ⟪lam, v⟫_ℝ)
    obtain ⟨mLin, hmLin⟩ := hLin
    refine ⟨-linkRateOfPower beta (alpha b m) P_s + mLin, ?_⟩
    rintro _ ⟨p_bm, hpMem, rfl⟩
    simp only [Optimization.localLagrangian_def, powerEpfdObjective, powerEpfdCoupling,
      real_inner_smul_right]
    have hRateLe :
        linkRateOfPower beta (alpha b m) p_bm ≤ linkRateOfPower beta (alpha b m) P_s := by
      simp only [linkRateOfPower_def]
      refine mul_le_mul_of_nonneg_left ?_ hBeta
      exact (Real.logb_le_logb (by norm_num) (by nlinarith [hpMem.1, hAlpha b m])
        (by nlinarith [hpMem.1, hpMem.2, hAlpha b m])).mpr
        (by nlinarith [hpMem.2, hAlpha b m])
    have hLinLe : mLin ≤ p_bm * ⟪lam, v⟫_ℝ := hmLin ⟨p_bm, hpMem, rfl⟩
    linarith
  | inr j =>
    obtain ⟨mLin, hmLin⟩ :=
      bddBelow_linearOn_Icc
        (M := if j.1 = 0 then P_s else kappa)
        (c := ⟪lam, EuclideanSpace.single j (1 : ℝ)⟫_ℝ)
    refine ⟨mLin, ?_⟩
    rintro _ ⟨s_j, hsMem, rfl⟩
    simp only [Optimization.localLagrangian_def, powerEpfdObjective, powerEpfdCoupling, zero_add]
    have hSing : EuclideanSpace.single j s_j = s_j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [PiLp.single_apply]
    have hsIcc : s_j ∈ Set.Icc 0 (if j.1 = 0 then P_s else kappa) := by
      simp only [powerEpfdBlockSet] at hsMem
      split_ifs at hsMem ⊢ <;> exact hsMem
    rw [hSing, real_inner_smul_right]
    exact hmLin ⟨s_j, hsIcc, rfl⟩

/-- Weak duality for the slack-augmented power-and-EPFD optimization: for any dual multiplier
`lam` and any primal-feasible power allocation `p`, `dualFun ... lam` is bounded above by the
negative sum rate `- ∑ b, ∑ m, linkRateOfPower beta (alpha b m) (p b m)`. -/
theorem powerEpfd_weak_duality {B M R : ℕ}
    {protActive : Fin R → Fin M → Bool} {gTxProt : Fin R → Fin B → ℝ}
    {distProt gRxProt gRxMax : Fin R → ℝ} {P_s kappa beta : ℝ}
    {alpha : Fin B → Fin M → ℝ}
    (hBeta : 0 ≤ beta) (hAlpha : ∀ b m, 0 ≤ alpha b m)
    (hPs : 0 ≤ P_s)
    (hgTx : ∀ r b, 0 ≤ gTxProt r b) (hgRx : ∀ r, 0 ≤ gRxProt r)
    (hgRxMax : ∀ r, 0 ≤ gRxMax r)
    (lam : EuclideanSpace ℝ (Fin (1 + R)))
    {p : Fin B → Fin M → ℝ}
    (hNonneg : ∀ b m, 0 ≤ p b m)
    (hPow : ∑ b : Fin B, ∑ m : Fin M, p b m ≤ P_s)
    (hEpfd : ∀ r : Fin R,
      totalSatelliteEpfd (protActive r) p (gTxProt r)
        (distProt r) (gRxProt r) (gRxMax r) ≤ kappa) :
    Optimization.dualFun
      (powerEpfdObjective B M R beta alpha)
      (powerEpfdCoupling protActive gTxProt distProt gRxProt gRxMax)
      (powerEpfdRhs R P_s kappa)
      (powerEpfdBlockSet B M R P_s kappa) lam ≤
      ∑ b : Fin B, ∑ m : Fin M, (-linkRateOfPower beta (alpha b m) (p b m)) := by
  have hBdd := bddBelow_powerEpfdLagrangian (protActive := protActive) (gTxProt := gTxProt)
    (distProt := distProt) (gRxProt := gRxProt) (gRxMax := gRxMax) (kappa := kappa)
    hBeta hAlpha hPs lam
  have hFeas := (mem_powerEpfdCoupledSet_iff hgTx hgRx hgRxMax p).mpr ⟨hNonneg, hPow, hEpfd⟩
  have hDual := Optimization.dualFun_le_sum_of_feasible hBdd hFeas
  have hObj :
      (∑ i, powerEpfdObjective B M R beta alpha i
        (powerEpfdAugment protActive gTxProt distProt gRxProt gRxMax P_s kappa p i)) =
        ∑ b : Fin B, ∑ m : Fin M, (-linkRateOfPower beta (alpha b m) (p b m)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [powerEpfdObjective, powerEpfdAugment]
  exact hDual.trans_eq hObj

/-- Global concavity of the Lagrange dual function `Optimization.dualFun` for the slack-augmented
power-and-EPFD problem across all multipliers in `EuclideanSpace ℝ (Fin (1 + R))`. -/
theorem concaveOn_powerEpfdDual {B M R : ℕ}
    (protActive : Fin R → Fin M → Bool) (gTxProt : Fin R → Fin B → ℝ)
    (distProt gRxProt gRxMax : Fin R → ℝ) (P_s kappa beta : ℝ)
    (alpha : Fin B → Fin M → ℝ)
    (hBeta : 0 ≤ beta) (hAlpha : ∀ b m, 0 ≤ alpha b m)
    (hPs : 0 ≤ P_s) (hKappa : 0 ≤ kappa) :
    ConcaveOn ℝ Set.univ
      (Optimization.dualFun
        (powerEpfdObjective B M R beta alpha)
        (powerEpfdCoupling protActive gTxProt distProt gRxProt gRxMax)
        (powerEpfdRhs R P_s kappa)
        (powerEpfdBlockSet B M R P_s kappa)) := by
  have hNonempty : ∀ i, (powerEpfdBlockSet B M R P_s kappa i).Nonempty := by
    intro i
    cases i with
    | inl _ => exact ⟨0, Set.mem_Icc.mpr ⟨le_rfl, hPs⟩⟩
    | inr j =>
      simp only [powerEpfdBlockSet]
      split_ifs
      · exact ⟨0, Set.mem_Icc.mpr ⟨le_rfl, hPs⟩⟩
      · exact ⟨0, Set.mem_Icc.mpr ⟨le_rfl, hKappa⟩⟩
  exact Optimization.concaveOn_dualFun hNonempty convex_univ fun lam _ ↦
    bddBelow_powerEpfdLagrangian hBeta hAlpha hPs lam

end RateConcavityAndDualDecomposition

/-! ### 4. Sigmoid, Degree-Masked Softmax, and Graph Generation -/

section GraphGenerationPolicy

/-- Logistic sigmoid activation `(1 + exp (-x))⁻¹` used for the edge-addition gate. -/
noncomputable def sigmoid (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

/-- Definitional unfolding lemma for `sigmoid`. -/
theorem sigmoid_def (x : ℝ) :
    sigmoid x = (1 + Real.exp (-x))⁻¹ :=
  rfl

/-- Simplification lemma for `sigmoid`. -/
@[simp, grind =]
theorem sigmoid_apply (x : ℝ) :
    sigmoid x = (1 + Real.exp (-x))⁻¹ :=
  rfl

/-- The logistic sigmoid is strictly positive everywhere. -/
theorem sigmoid_pos (x : ℝ) : 0 < sigmoid x := by
  rw [sigmoid_def]
  positivity

/-- The logistic sigmoid is strictly less than `1` everywhere. -/
theorem sigmoid_lt_one (x : ℝ) : sigmoid x < 1 := by
  rw [sigmoid_def, inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-x)]

/-- The logistic sigmoid is strictly increasing on `ℝ`. -/
theorem strictMono_sigmoid : StrictMono sigmoid := by
  intro x y hxy
  rw [sigmoid_def, sigmoid_def]
  have hExp : Real.exp (-y) < Real.exp (-x) := Real.exp_strictMono (neg_lt_neg hxy)
  have hPos : 0 < 1 + Real.exp (-y) := by positivity
  exact inv_strictAnti₀ hPos (by linarith)

/-- Degree-masked softmax distribution over the eligible beam set `eligible : Finset (Fin B)`. -/
noncomputable def maskedSoftmax {B : ℕ} (eligible : Finset (Fin B)) (score : Fin B → ℝ)
    (b : Fin B) : ℝ :=
  if b ∈ eligible then Real.exp (score b) / ∑ b' ∈ eligible, Real.exp (score b') else 0

/-- Definitional unfolding lemma for `maskedSoftmax`. -/
theorem maskedSoftmax_def {B : ℕ} (eligible : Finset (Fin B)) (score : Fin B → ℝ) (b : Fin B) :
    maskedSoftmax eligible score b =
      if b ∈ eligible then Real.exp (score b) / ∑ b' ∈ eligible, Real.exp (score b') else 0 :=
  rfl

/-- Simplification lemma for `maskedSoftmax`. -/
@[simp, grind =]
theorem maskedSoftmax_apply {B : ℕ} (eligible : Finset (Fin B)) (score : Fin B → ℝ) (b : Fin B) :
    maskedSoftmax eligible score b =
      if b ∈ eligible then Real.exp (score b) / ∑ b' ∈ eligible, Real.exp (score b') else 0 :=
  rfl

/-- `maskedSoftmax` is nonnegative for every beam `b`. -/
theorem maskedSoftmax_nonneg {B : ℕ} (eligible : Finset (Fin B)) (score : Fin B → ℝ) (b : Fin B) :
    0 ≤ maskedSoftmax eligible score b := by
  rw [maskedSoftmax_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- `maskedSoftmax` vanishes outside the eligible beam set `eligible`. -/
theorem maskedSoftmax_eq_zero_of_not_mem {B : ℕ} {eligible : Finset (Fin B)}
    (score : Fin B → ℝ) {b : Fin B} (hb : b ∉ eligible) :
    maskedSoftmax eligible score b = 0 := by
  rw [maskedSoftmax_def, ite_eq_right_iff]
  intro h
  exact absurd h hb

/-- Whenever `eligible` is nonempty, `maskedSoftmax` sums to `1` over `eligible`. -/
theorem sum_maskedSoftmax_eq_one {B : ℕ} {eligible : Finset (Fin B)} (hne : eligible.Nonempty)
    (score : Fin B → ℝ) :
    ∑ b ∈ eligible, maskedSoftmax eligible score b = 1 := by
  have hDenPos : 0 < ∑ b' ∈ eligible, Real.exp (score b') :=
    Finset.sum_pos (fun b' _ ↦ Real.exp_pos _) hne
  have hCongr : ∀ b ∈ eligible,
      maskedSoftmax eligible score b =
        Real.exp (score b) / ∑ b' ∈ eligible, Real.exp (score b') := by
    intro b hb
    simp [hb]
  rw [Finset.sum_congr rfl hCongr, ← Finset.sum_div, div_self hDenPos.ne']

/-- Whenever `eligible` is nonempty, `maskedSoftmax` sums to `1` over all beams `Fin B`. -/
theorem sum_univ_maskedSoftmax_eq_one {B : ℕ} {eligible : Finset (Fin B)} (hne : eligible.Nonempty)
    (score : Fin B → ℝ) :
    ∑ b : Fin B, maskedSoftmax eligible score b = 1 := by
  have hSplit :
      (∑ b : Fin B, maskedSoftmax eligible score b) =
        ∑ b ∈ eligible, maskedSoftmax eligible score b := by
    conv_lhs => simp only [maskedSoftmax_def, Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp [hb]
  rw [hSplit, sum_maskedSoftmax_eq_one hne score]

/-- Set of spot beams strictly below the maximum channel-aggregation limit `N`. -/
def BeamChannelGraph.eligibleBeams {B M : ℕ} (G : BeamChannelGraph B M) (N : ℕ) :
    Finset (Fin B) :=
  Finset.univ.filter fun b ↦ G.beamChannelDegree b < N

/-- Set of spot beams strictly below the maximum channel-aggregation limit `N`. -/
abbrev eligibleBeams {B M : ℕ} (G : BeamChannelGraph B M) (N : ℕ) : Finset (Fin B) :=
  G.eligibleBeams N

/-- Definitional unfolding lemma for `eligibleBeams`. -/
theorem eligibleBeams_def {B M : ℕ} (G : BeamChannelGraph B M) (N : ℕ) :
    G.eligibleBeams N = Finset.univ.filter fun b ↦ G.beamChannelDegree b < N :=
  rfl

/-- Membership characterization for `eligibleBeams`. -/
@[simp, grind =]
theorem mem_eligibleBeams_iff {B M : ℕ} (G : BeamChannelGraph B M) (N : ℕ) (b : Fin B) :
    b ∈ G.eligibleBeams N ↔ G.beamChannelDegree b < N := by
  simp [eligibleBeams_def]

/-- Auxiliary state-machine step for the literal single-pass channel loop. -/
def literalAlgorithm1Aux {B M : ℕ} (N : ℕ)
    (addEdgeDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (G₀ : BeamChannelGraph B M) : (k : ℕ) → k ≤ M → Bool × BeamChannelGraph B M
  | 0, _ => (false, G₀)
  | k + 1, hk =>
    let st := literalAlgorithm1Aux N addEdgeDecision selectBeam G₀ k (by omega)
    if st.1 then (true, st.2)
    else
      let m : Fin M := ⟨k, hk⟩
      if addEdgeDecision st.2 m then
        let b := selectBeam st.2 m
        (false, if st.2.beamChannelDegree b < N then st.2.addEdge b m else st.2)
      else (true, st.2)

/-- Literal single-pass channel loop that inspects channels `0, 1, ..., M - 1` sequentially, adds
at most one beam per channel, and terminates the entire outer loop upon the first `false`
output of `addEdgeDecision`. -/
def literalAlgorithm1 {B M : ℕ} (N : ℕ)
    (addEdgeDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (G₀ : BeamChannelGraph B M) : BeamChannelGraph B M :=
  (literalAlgorithm1Aux N addEdgeDecision selectBeam G₀ M le_rfl).2

/-- Bounded `≤ B`-step inner edge-addition loop for a single channel `m`, repeatedly adding
eligible beams `b` with `G.beamChannelDegree b < N` while `addEdgeDecision G m = true`. -/
def channelAllocLoop {B M : ℕ} (N : ℕ)
    (addEdgeDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (m : Fin M) : ℕ → BeamChannelGraph B M → BeamChannelGraph B M
  | 0, G => G
  | k + 1, G =>
    if addEdgeDecision G m then
      let b := selectBeam G m
      if G.beamChannelDegree b < N then
        channelAllocLoop N addEdgeDecision selectBeam m k (G.addEdge b m)
      else G
    else G

/-- Auxiliary outer channel recursion for `repairedGraphGeneration`. -/
def repairedGraphGenerationAux {B M : ℕ} (N : ℕ)
    (addEdgeDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (G₀ : BeamChannelGraph B M) : (k : ℕ) → k ≤ M → BeamChannelGraph B M
  | 0, _ => G₀
  | k + 1, hk =>
    let Gprev := repairedGraphGenerationAux N addEdgeDecision selectBeam G₀ k (by omega)
    channelAllocLoop N addEdgeDecision selectBeam ⟨k, hk⟩ B Gprev

/-- Repaired multi-channel graph generation iterating across all `m : Fin M` and running the
bounded `≤ B`-step inner edge-addition loop on each channel while respecting the per-beam
channel-aggregation bound `N`. -/
def repairedGraphGeneration {B M : ℕ} (N : ℕ)
    (addEdgeDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (G₀ : BeamChannelGraph B M) : BeamChannelGraph B M :=
  repairedGraphGenerationAux N addEdgeDecision selectBeam G₀ M le_rfl

private lemma channelAllocLoop_degree_le {B M : ℕ} (N : ℕ)
    (addEdgeDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (m : Fin M) (k : ℕ) (G : BeamChannelGraph B M)
    (hAll : ∀ b', G.beamChannelDegree b' ≤ N) :
    ∀ b', (channelAllocLoop N addEdgeDecision selectBeam m k G).beamChannelDegree b' ≤ N := by
  induction k generalizing G with
  | zero => exact hAll
  | succ k ih =>
    simp only [channelAllocLoop]
    split_ifs with hDec hDeg
    · exact ih (G.addEdge (selectBeam G m) m)
        (beamChannelDegree_addEdge_le G m hDeg hAll)
    · exact hAll
    · exact hAll

private lemma repairedGraphGenerationAux_degree_le {B M : ℕ} (N : ℕ)
    (addEdgeDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (G₀ : BeamChannelGraph B M) (hInit : ∀ b', G₀.beamChannelDegree b' ≤ N)
    (k : ℕ) (hk : k ≤ M) :
    ∀ b',
      (repairedGraphGenerationAux N addEdgeDecision selectBeam G₀ k hk).beamChannelDegree b' ≤
        N := by
  induction k with
  | zero => exact hInit
  | succ k ih =>
    exact channelAllocLoop_degree_le N addEdgeDecision selectBeam ⟨k, hk⟩ B _
      (ih (by omega))

/-- Every spot beam in the graph produced by `repairedGraphGeneration` satisfies the maximum
channel-aggregation constraint `beamChannelDegree b ≤ N`. -/
theorem repairedGraphGeneration_degree_le {B M : ℕ} (N : ℕ)
    (addEdgeDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (G₀ : BeamChannelGraph B M) (hInit : ∀ b', G₀.beamChannelDegree b' ≤ N) :
    ∀ b, (repairedGraphGeneration N addEdgeDecision selectBeam G₀).beamChannelDegree b ≤ N :=
  repairedGraphGenerationAux_degree_le N addEdgeDecision selectBeam G₀ hInit M le_rfl

/-- Starting from `emptyGraph B M`, every spot beam in `repairedGraphGeneration` satisfies
`beamChannelDegree b ≤ N`. -/
theorem repairedGraphGeneration_empty_degree_le {B M : ℕ} (N : ℕ)
    (addEdgeDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B) :
    ∀ b,
      (repairedGraphGeneration N addEdgeDecision selectBeam (emptyGraph B M)).beamChannelDegree b ≤
        N :=
  repairedGraphGeneration_degree_le N addEdgeDecision selectBeam (emptyGraph B M)
    fun b' ↦ by simp

private lemma channelAllocLoop_monotone {B M : ℕ} (N : ℕ)
    (addEdgeDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (m : Fin M) (k : ℕ) (G : BeamChannelGraph B M) :
    ∀ b' m', G.hasEdge b' m' →
      (channelAllocLoop N addEdgeDecision selectBeam m k G).hasEdge b' m' := by
  induction k generalizing G with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro b' m' h
    simp only [channelAllocLoop]
    split_ifs
    · exact ih (G.addEdge (selectBeam G m) m) b' m' (hasEdge_addEdge_of_hasEdge G _ m h)
    · exact h
    · exact h

private lemma repairedGraphGenerationAux_monotone {B M : ℕ} (N : ℕ)
    (addEdgeDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (G₀ : BeamChannelGraph B M) (k : ℕ) (hk : k ≤ M) :
    ∀ b' m', G₀.hasEdge b' m' →
      (repairedGraphGenerationAux N addEdgeDecision selectBeam G₀ k hk).hasEdge b' m' := by
  induction k with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro b' m' h
    exact channelAllocLoop_monotone N addEdgeDecision selectBeam ⟨k, hk⟩ B _ b' m'
      (ih (by omega) b' m' h)

/-- `repairedGraphGeneration` preserves all initial edges of `G₀`. -/
theorem repairedGraphGeneration_monotone {B M : ℕ} (N : ℕ)
    (addEdgeDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (G₀ : BeamChannelGraph B M) :
    ∀ b m, G₀.hasEdge b m →
      (repairedGraphGeneration N addEdgeDecision selectBeam G₀).hasEdge b m :=
  repairedGraphGenerationAux_monotone N addEdgeDecision selectBeam G₀ M le_rfl

end GraphGenerationPolicy

/-! ### 5. Output Edge/Graph Probability Expressions and Trajectory Normalization -/

section OutputDistribution

/-- Trajectory sum expression `∑ j < J, nodeProb j * ∏ i ≤ j, addProb i` for the edge
selection probability over `J` generation steps on a channel. -/
def literalEdgeProb (J : ℕ) (nodeProb addProb : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, nodeProb j * ∏ i ∈ Finset.range (j + 1), addProb i

/-- Definitional unfolding lemma for `literalEdgeProb`. -/
theorem literalEdgeProb_def (J : ℕ) (nodeProb addProb : ℕ → ℝ) :
    literalEdgeProb J nodeProb addProb =
      ∑ j ∈ Finset.range J, nodeProb j * ∏ i ∈ Finset.range (j + 1), addProb i :=
  rfl

/-- Simplification lemma for `literalEdgeProb`. -/
@[simp, grind =]
theorem literalEdgeProb_apply (J : ℕ) (nodeProb addProb : ℕ → ℝ) :
    literalEdgeProb J nodeProb addProb =
      ∑ j ∈ Finset.range J, nodeProb j * ∏ i ∈ Finset.range (j + 1), addProb i :=
  rfl

/-- Product expression `∏ m, ∏ b, edgeProb m b` over all channel-beam pairs. -/
def literalGraphProb {M B : ℕ} (edgeProb : Fin M → Fin B → ℝ) :
    Finset (Fin M × Fin B) → ℝ :=
  fun _ ↦ ∏ m : Fin M, ∏ b : Fin B, edgeProb m b

/-- Definitional unfolding lemma for `literalGraphProb`. -/
theorem literalGraphProb_def {M B : ℕ} (edgeProb : Fin M → Fin B → ℝ)
    (E : Finset (Fin M × Fin B)) :
    literalGraphProb edgeProb E = ∏ m : Fin M, ∏ b : Fin B, edgeProb m b :=
  rfl

/-- Simplification lemma for `literalGraphProb`. -/
@[simp, grind =]
theorem literalGraphProb_apply {M B : ℕ} (edgeProb : Fin M → Fin B → ℝ)
    (E : Finset (Fin M × Fin B)) :
    literalGraphProb edgeProb E = ∏ m : Fin M, ∏ b : Fin B, edgeProb m b :=
  rfl

/-- Independent Bernoulli product graph distribution
`∏ e, if e ∈ E then edgeProb e.1 e.2 else 1 - edgeProb e.1 e.2` over edge sets `E`. -/
def indepGraphProb {M B : ℕ} (edgeProb : Fin M → Fin B → ℝ)
    (E : Finset (Fin M × Fin B)) : ℝ :=
  ∏ e : Fin M × Fin B, if e ∈ E then edgeProb e.1 e.2 else 1 - edgeProb e.1 e.2

/-- Definitional unfolding lemma for `indepGraphProb`. -/
theorem indepGraphProb_def {M B : ℕ} (edgeProb : Fin M → Fin B → ℝ)
    (E : Finset (Fin M × Fin B)) :
    indepGraphProb edgeProb E =
      ∏ e : Fin M × Fin B, if e ∈ E then edgeProb e.1 e.2 else 1 - edgeProb e.1 e.2 :=
  rfl

/-- Simplification lemma for `indepGraphProb`. -/
@[simp, grind =]
theorem indepGraphProb_apply {M B : ℕ} (edgeProb : Fin M → Fin B → ℝ)
    (E : Finset (Fin M × Fin B)) :
    indepGraphProb edgeProb E =
      ∏ e : Fin M × Fin B, if e ∈ E then edgeProb e.1 e.2 else 1 - edgeProb e.1 e.2 :=
  rfl

/-- Nonnegativity of `indepGraphProb` whenever each edge probability lies in `[0, 1]`. -/
theorem indepGraphProb_nonneg {M B : ℕ} {edgeProb : Fin M → Fin B → ℝ}
    (h0 : ∀ m b, 0 ≤ edgeProb m b) (h1 : ∀ m b, edgeProb m b ≤ 1)
    (E : Finset (Fin M × Fin B)) :
    0 ≤ indepGraphProb edgeProb E := by
  rw [indepGraphProb_def]
  refine Finset.prod_nonneg fun e _ ↦ ?_
  split_ifs
  · exact h0 e.1 e.2
  · linarith [h1 e.1 e.2]

/-- Total probability normalization: for any `edgeProb : Fin M → Fin B → ℝ`, summing
`indepGraphProb edgeProb E` over all edge sets `E : Finset (Fin M × Fin B)` yields `1`. -/
theorem sum_indepGraphProb_eq_one {M B : ℕ} (edgeProb : Fin M → Fin B → ℝ) :
    ∑ E : Finset (Fin M × Fin B), indepGraphProb edgeProb E = 1 := by
  let f : Fin M × Fin B → ℝ := fun e ↦ edgeProb e.1 e.2
  let g : Fin M × Fin B → ℝ := fun e ↦ 1 - edgeProb e.1 e.2
  have hProd := Fintype.prod_add f g
  have hLhs : (∏ e : Fin M × Fin B, (f e + g e)) = 1 := by
    refine Finset.prod_eq_one fun e _ ↦ ?_
    simp [f, g]
  have hRhs :
      (∑ E : Finset (Fin M × Fin B), (∏ e ∈ E, f e) * ∏ e ∈ Eᶜ, g e) =
        ∑ E : Finset (Fin M × Fin B), indepGraphProb edgeProb E := by
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [indepGraphProb_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e ↦ e ∈ E)]
    have hIn : Finset.univ.filter (fun e : Fin M × Fin B ↦ e ∈ E) = E := by
      ext e; simp
    have hOut : Finset.univ.filter (fun e : Fin M × Fin B ↦ e ∉ E) = Eᶜ := by
      ext e; simp
    rw [hIn, hOut]
    congr 1
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      simp [f, he]
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      have hNotMem : e ∉ E := Finset.mem_compl.mp he
      simp [g, hNotMem]
  rw [← hRhs, ← hProd, hLhs]

/-- Sequential edge-selection probability along `J` steps incorporating the non-selection survival
product `∏ i < j, addProb i * (1 - nodeProb i)` so that step events are mutually exclusive. -/
def disjointStepEdgeProb (J : ℕ) (nodeProb addProb : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range J,
    (nodeProb j * addProb j) * ∏ i ∈ Finset.range j, addProb i * (1 - nodeProb i)

/-- Definitional unfolding lemma for `disjointStepEdgeProb`. -/
theorem disjointStepEdgeProb_def (J : ℕ) (nodeProb addProb : ℕ → ℝ) :
    disjointStepEdgeProb J nodeProb addProb =
      ∑ j ∈ Finset.range J,
        (nodeProb j * addProb j) * ∏ i ∈ Finset.range j, addProb i * (1 - nodeProb i) :=
  rfl

/-- Simplification lemma for `disjointStepEdgeProb`. -/
@[simp, grind =]
theorem disjointStepEdgeProb_apply (J : ℕ) (nodeProb addProb : ℕ → ℝ) :
    disjointStepEdgeProb J nodeProb addProb =
      ∑ j ∈ Finset.range J,
        (nodeProb j * addProb j) * ∏ i ∈ Finset.range j, addProb i * (1 - nodeProb i) :=
  rfl

/-- Nonnegativity of `disjointStepEdgeProb` when step probabilities lie in `[0, 1]`. -/
theorem disjointStepEdgeProb_nonneg (J : ℕ) {nodeProb addProb : ℕ → ℝ}
    (hNode0 : ∀ j, 0 ≤ nodeProb j) (hNode1 : ∀ j, nodeProb j ≤ 1)
    (hAdd0 : ∀ j, 0 ≤ addProb j) :
    0 ≤ disjointStepEdgeProb J nodeProb addProb := by
  rw [disjointStepEdgeProb_def]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hNode0 j) (hAdd0 j))
    (Finset.prod_nonneg fun i _ ↦ mul_nonneg (hAdd0 i) (sub_nonneg.mpr (hNode1 i)))

private lemma disjointStepEdgeProb_add_survival_le_one (J : ℕ) {nodeProb addProb : ℕ → ℝ}
    (hNode1 : ∀ j, nodeProb j ≤ 1)
    (hAdd0 : ∀ j, 0 ≤ addProb j) (hAdd1 : ∀ j, addProb j ≤ 1) :
    disjointStepEdgeProb J nodeProb addProb +
      (∏ i ∈ Finset.range J, addProb i * (1 - nodeProb i)) ≤ 1 := by
  induction J with
  | zero =>
    simp
  | succ J ih =>
    rw [disjointStepEdgeProb_def, Finset.sum_range_succ, Finset.prod_range_succ]
    set S := ∏ i ∈ Finset.range J, addProb i * (1 - nodeProb i)
    have hSnn : 0 ≤ S :=
      Finset.prod_nonneg fun i _ ↦ mul_nonneg (hAdd0 i) (sub_nonneg.mpr (hNode1 i))
    have hStep :
        (nodeProb J * addProb J) * S + S * (addProb J * (1 - nodeProb J)) = addProb J * S := by
      ring
    have hLe : addProb J * S ≤ S := mul_le_of_le_one_left hSnn (hAdd1 J)
    rw [← disjointStepEdgeProb_def]
    linarith

/-- Upper bound `disjointStepEdgeProb J nodeProb addProb ≤ 1` when all step selection and
continuation probabilities lie in `[0, 1]`. -/
theorem disjointStepEdgeProb_le_one (J : ℕ) {nodeProb addProb : ℕ → ℝ}
    (hNode1 : ∀ j, nodeProb j ≤ 1)
    (hAdd0 : ∀ j, 0 ≤ addProb j) (hAdd1 : ∀ j, addProb j ≤ 1) :
    disjointStepEdgeProb J nodeProb addProb ≤ 1 := by
  have hSurv : 0 ≤ ∏ i ∈ Finset.range J, addProb i * (1 - nodeProb i) :=
    Finset.prod_nonneg fun i _ ↦ mul_nonneg (hAdd0 i) (sub_nonneg.mpr (hNode1 i))
  have hSum := disjointStepEdgeProb_add_survival_le_one J hNode1 hAdd0 hAdd1
  linarith

/-- When beam `b` is selected at most at step `j₀` (`nodeProb j = 0` for `j ≠ j₀`),
`disjointStepEdgeProb` agrees with `literalEdgeProb`. -/
theorem disjointStepEdgeProb_eq_literalEdgeProb_of_unique_step (J j₀ : ℕ)
    {nodeProb addProb : ℕ → ℝ} (hZero : ∀ j, j ≠ j₀ → nodeProb j = 0) :
    disjointStepEdgeProb J nodeProb addProb = literalEdgeProb J nodeProb addProb := by
  rw [disjointStepEdgeProb_def, literalEdgeProb_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = j₀
  · subst hj
    have hProd :
        (∏ i ∈ Finset.range j, addProb i * (1 - nodeProb i)) =
          ∏ i ∈ Finset.range j, addProb i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiNe : i ≠ j := (Finset.mem_range.mp hi).ne
      simp [hZero i hiNe]
    rw [hProd, Finset.prod_range_succ]
    ring
  · simp [hZero j hj]

/-- Expected downlink latency `∑ E, prob E * latency E` over all generated beam-channel graphs. -/
def expectedLatency {M B : ℕ} (prob latency : Finset (Fin M × Fin B) → ℝ) : ℝ :=
  ∑ E : Finset (Fin M × Fin B), prob E * latency E

/-- Definitional unfolding lemma for `expectedLatency`. -/
theorem expectedLatency_def {M B : ℕ} (prob latency : Finset (Fin M × Fin B) → ℝ) :
    expectedLatency prob latency = ∑ E : Finset (Fin M × Fin B), prob E * latency E :=
  rfl

/-- Simplification lemma for `expectedLatency`. -/
@[simp, grind =]
theorem expectedLatency_apply {M B : ℕ} (prob latency : Finset (Fin M × Fin B) → ℝ) :
    expectedLatency prob latency = ∑ E : Finset (Fin M × Fin B), prob E * latency E :=
  rfl

/-- Expected latency of a constant latency function equals that constant whenever `prob` is
normalized (`∑ E, prob E = 1`). -/
theorem expectedLatency_const {M B : ℕ} {prob : Finset (Fin M × Fin B) → ℝ}
    (hsum : ∑ E : Finset (Fin M × Fin B), prob E = 1) (c : ℝ) :
    expectedLatency prob (fun _ ↦ c) = c := by
  rw [expectedLatency_def, ← Finset.sum_mul, hsum, one_mul]

/-- Monotonicity of `expectedLatency` in the graph latency function under nonnegative graph
weights. -/
theorem expectedLatency_mono {M B : ℕ} {prob latency₁ latency₂ : Finset (Fin M × Fin B) → ℝ}
    (hprob : ∀ E, 0 ≤ prob E) (hle : ∀ E, latency₁ E ≤ latency₂ E) :
    expectedLatency prob latency₁ ≤ expectedLatency prob latency₂ := by
  rw [expectedLatency_def, expectedLatency_def]
  exact Finset.sum_le_sum fun E _ ↦ mul_le_mul_of_nonneg_left (hle E) (hprob E)

end OutputDistribution

/-! ### 6. Benchmark Non-Vacuity and Separation Witnesses -/

section BenchmarkWitnesses

/-- Non-vacuity witness showing that `repairedGraphGeneration` allocates multiple beams on a
single channel while strictly respecting the channel-aggregation bound `N = 2` and preserving
initial edges, whereas `literalAlgorithm1` halts early when channel `0` rejects edge addition. -/
theorem exists_repaired_vs_literalAlgorithm1_witness :
    ∃ (G₀ : BeamChannelGraph 2 2)
      (addDec : BeamChannelGraph 2 2 → Fin 2 → Bool)
      (sel : BeamChannelGraph 2 2 → Fin 2 → Fin 2),
      (∀ b, G₀.beamChannelDegree b ≤ 2) ∧
      (∀ b, (repairedGraphGeneration 2 addDec sel G₀).beamChannelDegree b ≤ 2) ∧
      (literalAlgorithm1 2 addDec sel G₀).edgeCount = 0 ∧
      (repairedGraphGeneration 2 addDec sel G₀).edgeCount = 2 := by
  let addDec : BeamChannelGraph 2 2 → Fin 2 → Bool := fun G m ↦
    m = 1 && !(G.hasEdge 0 1 && G.hasEdge 1 1)
  let sel : BeamChannelGraph 2 2 → Fin 2 → Fin 2 := fun G m ↦
    if G.hasEdge 0 m then 1 else 0
  refine ⟨emptyGraph 2 2, addDec, sel, fun b ↦ by simp, ?_, ?_, ?_⟩
  · exact repairedGraphGeneration_empty_degree_le 2 addDec sel
  · dsimp only [addDec, sel]
    decide
  · dsimp only [addDec, sel]
    decide

/-- Non-vacuity witness for the slack-augmented power-and-EPFD dual decomposition on `B = 2`
beams, `M = 2` channels, and `R = 1` protected UT, exhibiting a strictly positive feasible power
allocation satisfying weak duality. -/
theorem exists_nontrivial_powerEpfd_feasible_and_weak_duality :
    ∃ (protActive : Fin 1 → Fin 2 → Bool) (gTxProt : Fin 1 → Fin 2 → ℝ)
      (distProt gRxProt gRxMax : Fin 1 → ℝ) (P_s kappa beta : ℝ)
      (alpha : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → Fin 2 → ℝ)
      (lam : EuclideanSpace ℝ (Fin 2)),
      0 < beta ∧ (∀ b m, 0 < alpha b m) ∧ 0 < P_s ∧ 0 < kappa ∧
      (∀ b m, 0 < p b m) ∧
      powerEpfdAugment protActive gTxProt distProt gRxProt gRxMax P_s kappa p ∈
        Optimization.coupledFeasibleSet
          (powerEpfdCoupling protActive gTxProt distProt gRxProt gRxMax)
          (powerEpfdRhs 1 P_s kappa)
          (powerEpfdBlockSet 2 2 1 P_s kappa) ∧
      Optimization.dualFun
        (powerEpfdObjective 2 2 1 beta alpha)
        (powerEpfdCoupling protActive gTxProt distProt gRxProt gRxMax)
        (powerEpfdRhs 1 P_s kappa)
        (powerEpfdBlockSet 2 2 1 P_s kappa) lam ≤
        ∑ b : Fin 2, ∑ m : Fin 2, (-linkRateOfPower beta (alpha b m) (p b m)) := by
  let protActive : Fin 1 → Fin 2 → Bool := fun _ m ↦ m = 0
  let gTxProt : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  let distProt : Fin 1 → ℝ := fun _ ↦ 1
  let gRxProt : Fin 1 → ℝ := fun _ ↦ 1
  let gRxMax : Fin 1 → ℝ := fun _ ↦ 1
  let P_s : ℝ := 4
  let kappa : ℝ := 1
  let beta : ℝ := 1
  let alpha : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let p : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let lam : EuclideanSpace ℝ (Fin 2) := 0
  have hPow : ∑ b : Fin 2, ∑ m : Fin 2, p b m ≤ P_s := by
    simp [p, P_s]
    norm_num
  have hEpfd : ∀ r : Fin 1,
      totalSatelliteEpfd (protActive r) p (gTxProt r)
        (distProt r) (gRxProt r) (gRxMax r) ≤ kappa := by
    intro r
    fin_cases r
    simp only [totalSatelliteEpfd_apply, beamChannelEpfd_apply, protActive, gTxProt, distProt,
      gRxProt, gRxMax, p, kappa, Fin.sum_univ_two, Fin.isValue]
    norm_num
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    calc
      Real.pi⁻¹ * (1 / 4) + Real.pi⁻¹ * (1 / 4) = (2 * Real.pi)⁻¹ := by ring
      _ ≤ 1 := inv_le_one_of_one_le₀ h2pi
  refine ⟨protActive, gTxProt, distProt, gRxProt, gRxMax, P_s, kappa, beta, alpha, p, lam,
    by norm_num, fun _ _ ↦ by norm_num, by norm_num, by norm_num, fun _ _ ↦ by norm_num, ?_, ?_⟩
  · exact (mem_powerEpfdCoupledSet_iff
      (protActive := protActive) (gTxProt := gTxProt)
      (distProt := distProt) (gRxProt := gRxProt) (gRxMax := gRxMax)
      (P_s := P_s) (kappa := kappa)
      (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) p).mpr ⟨fun _ _ ↦ by norm_num, hPow, hEpfd⟩
  · exact powerEpfd_weak_duality
      (protActive := protActive) (gTxProt := gTxProt)
      (distProt := distProt) (gRxProt := gRxProt) (gRxMax := gRxMax)
      (P_s := P_s) (kappa := kappa) (beta := beta) (alpha := alpha)
      (by norm_num) (fun _ _ ↦ by norm_num) (by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      lam (fun _ _ ↦ by norm_num) hPow hEpfd

end BenchmarkWitnesses

end Papers.arxiv_2411_09600
