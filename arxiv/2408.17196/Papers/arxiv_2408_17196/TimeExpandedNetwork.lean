module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Guseva, Ilya Sklonin, Irina
   Podlipnova, Demyan Yarmoshik, Alexander Gasnikov, "An Equilibrium Dynamic Traffic Assignment
   Model with Linear Programming Formulation", arXiv:2408.17196, https://arxiv.org/abs/2408.17196.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.MultiCommodity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transportation Network Splitting and Time-Expanded Directed Graph

This module formalizes the junction-splitting transportation network model and its discrete-time
time-expanded directed graph on canonical `TauCeti` network carriers (`TauCeti.Assignment`,
`TauCeti.ArrowWalk`, `TauCeti.SimplePath`, `TauCeti.Network`, and `TauCeti.walkCost`).

In the first part, a raw directed road network with junctions, origin/destination centroids, and
allowed turning movements is converted into a simple directed graph by splitting each junction node
into artificial incoming and outgoing nodes, yielding three pairwise disjoint edge sets: road
segments (`E_R`), junction turn links (`E_J`), and centroid connectors (`E_C`).

In the second part, a spatial transportation network `SpatialNetwork R I J` with free-flow travel
times and junction capacities is expanded over a discrete horizon `Fin T` into the time-expanded
graph `(TimeExpandedVertex R I J T, TimeExpandedHom N T)` together with its link travel costs and
capacities. Under the standard discretization condition that every road and junction traversal takes
at least one time step, the time-expanded graph admits a strict topological vertex ranking, hence
contains no directed cycles and every directed walk is a simple directed path. Moreover, the
additive `TauCeti.walkCost` of every origin-to-aimed-destination walk telescopes into origin
connector free-flow time, total elapsed travel-plus-queue time, and schedule-delay arrival cost.

## Main declarations

* `Papers.arxiv_2408_17196.RawRoadNetwork`, `Papers.arxiv_2408_17196.SplitVertex`,
  `Papers.arxiv_2408_17196.splitRoadEdge`, `Papers.arxiv_2408_17196.splitJunctionEdge`,
  `Papers.arxiv_2408_17196.splitCentroidEdge`, `Papers.arxiv_2408_17196.splitEdge`,
  `Papers.arxiv_2408_17196.splitEdge_irrefl`.
* `Papers.arxiv_2408_17196.SpatialNetwork`, `Papers.arxiv_2408_17196.SpatialNetwork.ofSplit`,
  `Papers.arxiv_2408_17196.TimeExpandedVertex`, `Papers.arxiv_2408_17196.timeExpandedVertexEquiv`,
  `Papers.arxiv_2408_17196.card_timeExpandedVertex`.
* `Papers.arxiv_2408_17196.TimeExpandedHom`,
  `Papers.arxiv_2408_17196.instSubsingletonTimeExpandedHom`,
  `Papers.arxiv_2408_17196.instFintypeTimeExpandedHom`, `Papers.arxiv_2408_17196.timeExpandedCost`,
  `Papers.arxiv_2408_17196.timeExpandedCapWithTop`, `Papers.arxiv_2408_17196.timeExpandedCap`,
  `Papers.arxiv_2408_17196.timeExpandedNetwork`.
* `Papers.arxiv_2408_17196.vertexRank`, `Papers.arxiv_2408_17196.vertexRank_lt_of_hom`,
  `Papers.arxiv_2408_17196.not_isCycle_timeExpandedHom`,
  `Papers.arxiv_2408_17196.isPath_of_arrowWalk_timeExpandedHom`,
  `Papers.arxiv_2408_17196.isAcyclic_assignment_timeExpandedHom`.
* `Papers.arxiv_2408_17196.walkCost_regular_to_regular`,
  `Papers.arxiv_2408_17196.exists_decomp_origin_to_aimedDest`,
  `Papers.arxiv_2408_17196.walkCost_origin_to_aimedDest`,
  `Papers.arxiv_2408_17196.exists_walkCost_origin_to_aimedDest`.
* `Papers.arxiv_2408_17196.singleJunctionRawNetwork`,
  `Papers.arxiv_2408_17196.bottleneckSpatialNetwork`,
  `Papers.arxiv_2408_17196.bottleneckFreeFlowPath`,
  `Papers.arxiv_2408_17196.bottleneckQueuedPath`,
  `Papers.arxiv_2408_17196.nonempty_simplePath_bottleneckSpatialNetwork`.

## Source correspondence

Formalizes Section 2.1 ("Transportation Model", Figure 1) and the
first part of Section 3 ("Mathematical Formulation in Discrete Time", Figure 3) of
Guseva, Sklonin, Podlipnova, Yarmoshik, and Gasnikov, `arXiv:2408.17196v1`:
* Junction-splitting construction and link partition `E = E_R ∪ E_J ∪ E_C`:
  `RawRoadNetwork`, `SplitVertex`, `splitRoadEdge`, `splitJunctionEdge`, `splitCentroidEdge`,
  `splitEdge`, pairwise disjointness lemmas, `splitEdge_irrefl`.
* Spatial network with point-queue road links, capacitated junctions, and centroid connectors:
  `SpatialNetwork`, `SpatialNetwork.ofSplit`.
* Time-expanded graph `G = (V, E)` with road-segment links allowing waiting, fixed-duration
  junction links, actual-arrival nodes `J'`, and aimed-arrival nodes `J`:
  `TimeExpandedVertex`, `TimeExpandedHom`, `timeExpandedCost`, `timeExpandedCapWithTop`,
  `timeExpandedCap`, `timeExpandedNetwork`.
* Strict time-layering acyclicity and telescoping travel-plus-arrival cost:
  `vertexRank`, `not_isCycle_timeExpandedHom`, `isPath_of_arrowWalk_timeExpandedHom`,
  `walkCost_origin_to_aimedDest`, `exists_walkCost_origin_to_aimedDest`.
-/

public section

namespace Papers.arxiv_2408_17196

/-! ### Junction-splitting construction -/

/-- A raw road network represented as a simple directed graph on `V` with origin centroids,
destination centroids, junctions disjoint from centroids, and allowed turning movements
`(v₁, v₂, v₃)` at each junction `v₂`. -/
structure RawRoadNetwork (V : Type*) where
  /-- Directed adjacency set of the raw road graph. -/
  adj : Set (V × V)
  /-- The raw road graph has no self-loops. -/
  irrefl : ∀ v, (v, v) ∉ adj
  /-- Origin centroid set. -/
  isOrigin : Set V
  /-- Destination centroid set. -/
  isDest : Set V
  /-- Junction set. -/
  isJunction : Set V
  /-- Origin and destination centroids are disjoint. -/
  origin_disjoint_dest : ∀ v, ¬ (v ∈ isOrigin ∧ v ∈ isDest)
  /-- Junctions are disjoint from origin centroids. -/
  junction_disjoint_origin : ∀ v, ¬ (v ∈ isJunction ∧ v ∈ isOrigin)
  /-- Junctions are disjoint from destination centroids. -/
  junction_disjoint_dest : ∀ v, ¬ (v ∈ isJunction ∧ v ∈ isDest)
  /-- Allowed turning movements `(v₁, v₂, v₃)` through junction `v₂`. -/
  allowedTurn : Set (V × V × V)
  /-- Every allowed turn passes through a junction along an incoming and outgoing raw link. -/
  allowedTurn_spec : ∀ v₁ v₂ v₃,
    (v₁, v₂, v₃) ∈ allowedTurn → v₂ ∈ isJunction ∧ (v₁, v₂) ∈ adj ∧ (v₂, v₃) ∈ adj

namespace RawRoadNetwork
variable {V : Type*} (N : RawRoadNetwork V)
/-- A vertex is a centroid if it is either an origin centroid or a destination centroid. -/
@[expose] def isCentroid (v : V) : Prop := v ∈ N.isOrigin ∨ v ∈ N.isDest
theorem isCentroid_def (v : V) : N.isCentroid v ↔ v ∈ N.isOrigin ∨ v ∈ N.isDest := Iff.rfl
@[simp, grind =] theorem isCentroid_iff (v : V) : N.isCentroid v ↔ v ∈ N.isOrigin ∨ v ∈ N.isDest :=
  Iff.rfl
/-- Junction vertices are never centroids. -/
theorem not_isCentroid_of_isJunction {v : V} (hv : v ∈ N.isJunction) : ¬ N.isCentroid v := by
  rintro (ho | hd)
  · exact N.junction_disjoint_origin v ⟨hv, ho⟩
  · exact N.junction_disjoint_dest v ⟨hv, hd⟩
/-- Centroid vertices are never junctions. -/
theorem not_isJunction_of_isCentroid {v : V} (hv : N.isCentroid v) : v ∉ N.isJunction :=
  fun hj ↦ N.not_isCentroid_of_isJunction hj hv
end RawRoadNetwork

/-- Vertices of the junction-split transportation graph: non-junction vertices remain intact, while
each junction `v₂` is split into artificial input nodes `junctionIn v₁ v₂` (one per incoming link)
and artificial output nodes `junctionOut v₂ v₃` (one per outgoing link). -/
inductive SplitVertex {V : Type*} (N : RawRoadNetwork V) : Type _ where
  /-- A non-junction vertex `v` preserved unchanged. -/
  | plain (v : V) (hnj : v ∉ N.isJunction)
  /-- An artificial input node at junction `v₂` for the incoming link `(v₁, v₂)`. -/
  | junctionIn (v₁ v₂ : V) (h₁₂ : (v₁, v₂) ∈ N.adj) (hj₂ : v₂ ∈ N.isJunction)
  /-- An artificial output node at junction `v₂` for the outgoing link `(v₂, v₃)`. -/
  | junctionOut (v₂ v₃ : V) (h₂₃ : (v₂, v₃) ∈ N.adj) (hj₂ : v₂ ∈ N.isJunction)

namespace SplitVertex
variable {V : Type*} {N : RawRoadNetwork V}
/-- Projection from a split vertex back to its underlying vertex in the raw network. -/
@[expose] def orig : SplitVertex N → V
  | .plain v _ => v | .junctionIn _ v₂ _ _ => v₂ | .junctionOut v₂ _ _ _ => v₂
theorem orig_def (w : SplitVertex N) :
    w.orig = match w with
      | .plain v _ => v | .junctionIn _ v₂ _ _ => v₂ | .junctionOut v₂ _ _ _ => v₂ := rfl
@[simp, grind =] theorem orig_plain (v : V) (hnj : v ∉ N.isJunction) :
    (plain v hnj : SplitVertex N).orig = v := rfl
@[simp, grind =] theorem orig_junctionIn (v₁ v₂ : V) (h₁₂ : (v₁, v₂) ∈ N.adj)
    (hj₂ : v₂ ∈ N.isJunction) :
    (junctionIn v₁ v₂ h₁₂ hj₂ : SplitVertex N).orig = v₂ := rfl
@[simp, grind =] theorem orig_junctionOut (v₂ v₃ : V) (h₂₃ : (v₂, v₃) ∈ N.adj)
    (hj₂ : v₂ ∈ N.isJunction) :
    (junctionOut v₂ v₃ h₂₃ hj₂ : SplitVertex N).orig = v₂ := rfl
end SplitVertex

section SplitEdges
variable {V : Type*} (N : RawRoadNetwork V)

/-- Road segment link relation (`E_R`) on the junction-split graph: links induced by raw
non-centroid edges after replacing junction endpoints by their artificial input/output nodes. -/
@[expose] def splitRoadEdge : SplitVertex N → SplitVertex N → Prop
  | .plain u _, .plain v _ => (u, v) ∈ N.adj ∧ ¬ N.isCentroid u ∧ ¬ N.isCentroid v
  | .plain u _, .junctionIn v₁ _ _ _ => u = v₁ ∧ ¬ N.isCentroid u
  | .junctionOut _ v₃ _ _, .plain v _ => v₃ = v ∧ ¬ N.isCentroid v
  | .junctionOut u v _ _, .junctionIn u' v' _ _ => u = u' ∧ v = v'
  | _, _ => False
theorem splitRoadEdge_def (a b : SplitVertex N) :
    splitRoadEdge N a b ↔
      match a, b with
      | .plain u _, .plain v _ => (u, v) ∈ N.adj ∧ ¬ N.isCentroid u ∧ ¬ N.isCentroid v
      | .plain u _, .junctionIn v₁ _ _ _ => u = v₁ ∧ ¬ N.isCentroid u
      | .junctionOut _ v₃ _ _, .plain v _ => v₃ = v ∧ ¬ N.isCentroid v
      | .junctionOut u v _ _, .junctionIn u' v' _ _ => u = u' ∧ v = v'
      | _, _ => False := Iff.rfl
@[simp] theorem splitRoadEdge_plain_plain {u v : V} (hnu : u ∉ N.isJunction)
    (hnv : v ∉ N.isJunction) : splitRoadEdge N (.plain u hnu) (.plain v hnv) ↔
      (u, v) ∈ N.adj ∧ ¬ N.isCentroid u ∧ ¬ N.isCentroid v := Iff.rfl
@[simp] theorem splitRoadEdge_plain_junctionIn {u v₁ v₂ : V} (hnu : u ∉ N.isJunction)
    (h₁₂ : (v₁, v₂) ∈ N.adj) (hj₂ : v₂ ∈ N.isJunction) :
    splitRoadEdge N (.plain u hnu) (.junctionIn v₁ v₂ h₁₂ hj₂) ↔
      u = v₁ ∧ ¬ N.isCentroid u := Iff.rfl
@[simp] theorem splitRoadEdge_junctionOut_plain {v₂ v₃ v : V} (h₂₃ : (v₂, v₃) ∈ N.adj)
    (hj₂ : v₂ ∈ N.isJunction) (hnv : v ∉ N.isJunction) :
    splitRoadEdge N (.junctionOut v₂ v₃ h₂₃ hj₂) (.plain v hnv) ↔
      v₃ = v ∧ ¬ N.isCentroid v := Iff.rfl
@[simp] theorem splitRoadEdge_junctionOut_junctionIn {u v u' v' : V} (huv : (u, v) ∈ N.adj)
    (hju : u ∈ N.isJunction) (hu'v' : (u', v') ∈ N.adj) (hjv' : v' ∈ N.isJunction) :
    splitRoadEdge N (.junctionOut u v huv hju) (.junctionIn u' v' hu'v' hjv') ↔
      u = u' ∧ v = v' := Iff.rfl

/-- Junction turn link relation (`E_J`) on the junction-split graph: connects the artificial input
node `junctionIn v₁ v₂` to the artificial output node `junctionOut v₂ v₃` precisely when the turn
`(v₁, v₂, v₃)` is allowed at junction `v₂`. -/
@[expose] def splitJunctionEdge : SplitVertex N → SplitVertex N → Prop
  | .junctionIn v₁ v₂ _ _, .junctionOut v₂' v₃ _ _ => v₂ = v₂' ∧ (v₁, v₂, v₃) ∈ N.allowedTurn
  | _, _ => False
theorem splitJunctionEdge_def (a b : SplitVertex N) :
    splitJunctionEdge N a b ↔
      match a, b with
      | .junctionIn v₁ v₂ _ _, .junctionOut v₂' v₃ _ _ => v₂ = v₂' ∧ (v₁, v₂, v₃) ∈ N.allowedTurn
      | _, _ => False := Iff.rfl
@[simp] theorem splitJunctionEdge_junctionIn_junctionOut {v₁ v₂ v₂' v₃ : V}
    (h₁₂ : (v₁, v₂) ∈ N.adj) (hj₂ : v₂ ∈ N.isJunction) (h₂₃ : (v₂', v₃) ∈ N.adj)
    (hj₂' : v₂' ∈ N.isJunction) :
    splitJunctionEdge N (.junctionIn v₁ v₂ h₁₂ hj₂) (.junctionOut v₂' v₃ h₂₃ hj₂') ↔
      v₂ = v₂' ∧ (v₁, v₂, v₃) ∈ N.allowedTurn := Iff.rfl

/-- Centroid connector link relation (`E_C`) on the junction-split graph: links induced by raw edges
incident to at least one origin or destination centroid. -/
@[expose] def splitCentroidEdge : SplitVertex N → SplitVertex N → Prop
  | .plain u _, .plain v _ => (u, v) ∈ N.adj ∧ (N.isCentroid u ∨ N.isCentroid v)
  | .plain u _, .junctionIn v₁ _ _ _ => u = v₁ ∧ N.isCentroid u
  | .junctionOut _ v₃ _ _, .plain v _ => v₃ = v ∧ N.isCentroid v
  | _, _ => False
theorem splitCentroidEdge_def (a b : SplitVertex N) :
    splitCentroidEdge N a b ↔
      match a, b with
      | .plain u _, .plain v _ => (u, v) ∈ N.adj ∧ (N.isCentroid u ∨ N.isCentroid v)
      | .plain u _, .junctionIn v₁ _ _ _ => u = v₁ ∧ N.isCentroid u
      | .junctionOut _ v₃ _ _, .plain v _ => v₃ = v ∧ N.isCentroid v
      | _, _ => False := Iff.rfl
@[simp] theorem splitCentroidEdge_plain_plain {u v : V} (hnu : u ∉ N.isJunction)
    (hnv : v ∉ N.isJunction) : splitCentroidEdge N (.plain u hnu) (.plain v hnv) ↔
      (u, v) ∈ N.adj ∧ (N.isCentroid u ∨ N.isCentroid v) := Iff.rfl
@[simp] theorem splitCentroidEdge_plain_junctionIn {u v₁ v₂ : V} (hnu : u ∉ N.isJunction)
    (h₁₂ : (v₁, v₂) ∈ N.adj) (hj₂ : v₂ ∈ N.isJunction) :
    splitCentroidEdge N (.plain u hnu) (.junctionIn v₁ v₂ h₁₂ hj₂) ↔
      u = v₁ ∧ N.isCentroid u := Iff.rfl
@[simp] theorem splitCentroidEdge_junctionOut_plain {v₂ v₃ v : V} (h₂₃ : (v₂, v₃) ∈ N.adj)
    (hj₂ : v₂ ∈ N.isJunction) (hnv : v ∉ N.isJunction) :
    splitCentroidEdge N (.junctionOut v₂ v₃ h₂₃ hj₂) (.plain v hnv) ↔
      v₃ = v ∧ N.isCentroid v := Iff.rfl

/-- Full directed link relation `E = E_R ∪ E_J ∪ E_C` of the junction-split transportation
graph. -/
@[expose] def splitEdge (a b : SplitVertex N) : Prop :=
  splitRoadEdge N a b ∨ splitJunctionEdge N a b ∨ splitCentroidEdge N a b
theorem splitEdge_def (a b : SplitVertex N) :
    splitEdge N a b ↔
      splitRoadEdge N a b ∨ splitJunctionEdge N a b ∨ splitCentroidEdge N a b := Iff.rfl
@[simp, grind =] theorem splitEdge_iff (a b : SplitVertex N) :
    splitEdge N a b ↔
      splitRoadEdge N a b ∨ splitJunctionEdge N a b ∨ splitCentroidEdge N a b := Iff.rfl
/-- Road segment links `E_R` and junction turn links `E_J` are disjoint. -/
theorem splitRoadEdge_disjoint_splitJunctionEdge (a b : SplitVertex N) :
    ¬ (splitRoadEdge N a b ∧ splitJunctionEdge N a b) := by
  cases a <;> cases b <;> simp [splitRoadEdge, splitJunctionEdge]
/-- Road segment links `E_R` and centroid connectors `E_C` are disjoint. -/
theorem splitRoadEdge_disjoint_splitCentroidEdge (a b : SplitVertex N) :
    ¬ (splitRoadEdge N a b ∧ splitCentroidEdge N a b) := by
  cases a <;> cases b <;> simp [splitRoadEdge, splitCentroidEdge] <;> tauto
/-- Junction turn links `E_J` and centroid connectors `E_C` are disjoint. -/
theorem splitJunctionEdge_disjoint_splitCentroidEdge (a b : SplitVertex N) :
    ¬ (splitJunctionEdge N a b ∧ splitCentroidEdge N a b) := by
  cases a <;> cases b <;> simp [splitJunctionEdge, splitCentroidEdge]
/-- The junction-split transportation graph is simple (has no self-loops). -/
theorem splitEdge_irrefl (a : SplitVertex N) : ¬ splitEdge N a a := by
  cases a with
  | plain v _ =>
    simp [splitEdge_def, splitRoadEdge, splitJunctionEdge, splitCentroidEdge, N.irrefl v]
  | junctionIn _ _ _ _ | junctionOut _ _ _ _ =>
    simp [splitEdge_def, splitRoadEdge, splitJunctionEdge, splitCentroidEdge]
end SplitEdges

/-! ### Spatial transportation network -/

/-- A processed spatial transportation network on regular (non-centroid) vertices `R`, origin
centroids `I`, and destination centroids `J`. Road segment links `E_R` carry free-flow travel times
and point-queue dynamics without flow caps; junction links `E_J` are disjoint from `E_R` and carry
both fixed traversal times and nonnegative flow capacities; centroid connectors join `I` into `R`
and `R` into `J`. -/
structure SpatialNetwork (R I J : Type*) where
  /-- Road segment links `E_R` between regular vertices. -/
  roadEdge : Set (R × R)
  /-- Junction turn links `E_J` between regular vertices. -/
  junctionEdge : Set (R × R)
  /-- Road segment links and junction links are disjoint. -/
  disjoint_edges : ∀ u v, ¬ ((u, v) ∈ roadEdge ∧ (u, v) ∈ junctionEdge)
  /-- Origin centroid connectors from `I` to `R`. -/
  originConn : Set (I × R)
  /-- Destination centroid connectors from `R` to `J`. -/
  destConn : Set (R × J)
  /-- Free-flow travel time `t̄_e` (in discrete time steps) on road segments `E_R`. -/
  roadFreeTime : ∀ u v, (u, v) ∈ roadEdge → ℕ
  /-- Fixed free-flow travel time `t̄_e` (in discrete time steps) on junction links `E_J`. -/
  junctionFreeTime : ∀ u v, (u, v) ∈ junctionEdge → ℕ
  /-- Free-flow travel time `t̄_e` on origin centroid connectors. -/
  originFreeTime : ∀ i v, (i, v) ∈ originConn → ℕ
  /-- Free-flow travel time `t̄_e` on destination centroid connectors. -/
  destFreeTime : ∀ v j, (v, j) ∈ destConn → ℕ
  /-- Flow capacity `x̂_e` on junction links `E_J`. -/
  junctionCap : ∀ u v, (u, v) ∈ junctionEdge → ℝ
  /-- Junction flow capacities are nonnegative. -/
  junctionCap_nonneg : ∀ u v h, 0 ≤ junctionCap u v h

section SplitToSpatial
variable {V : Type*} (N : RawRoadNetwork V)
  (roadTime : ∀ a b, splitRoadEdge N a b → ℕ)
  (junctionTime : ∀ a b, splitJunctionEdge N a b → ℕ)
  (originTime : ∀ a b, splitCentroidEdge N a b → ℕ)
  (destTime : ∀ a b, splitCentroidEdge N a b → ℕ)
  (turnCap : ∀ a b, splitJunctionEdge N a b → ℝ)
  (turnCap_nonneg : ∀ a b h, 0 ≤ turnCap a b h)

/-- Construct a `SpatialNetwork` from a junction-split `RawRoadNetwork V` by taking:
* regular nodes `R` as non-centroid split vertices (`¬ N.isCentroid w.orig`);
* origin centroids `I` as `{v : V // v ∈ N.isOrigin}` and destination centroids `J` as
  `{v : V // v ∈ N.isDest}`;
* road links `E_R` from `splitRoadEdge`, junction links `E_J` from `splitJunctionEdge`, and
  centroid connectors from `splitCentroidEdge`;
* supplied free-flow times and nonnegative junction turn capacities. -/
@[expose] def SpatialNetwork.ofSplit :
    SpatialNetwork {w : SplitVertex N // ¬ N.isCentroid w.orig}
      {v : V // v ∈ N.isOrigin} {v : V // v ∈ N.isDest} where
  roadEdge := {p | splitRoadEdge N p.1.1 p.2.1}
  junctionEdge := {p | splitJunctionEdge N p.1.1 p.2.1}
  disjoint_edges u v := splitRoadEdge_disjoint_splitJunctionEdge N u.1 v.1
  originConn := {p | splitCentroidEdge N
    (.plain p.1.1 (N.not_isJunction_of_isCentroid (Or.inl p.1.2))) p.2.1}
  destConn := {p | splitCentroidEdge N p.1.1
    (.plain p.2.1 (N.not_isJunction_of_isCentroid (Or.inr p.2.2)))}
  roadFreeTime u v h := roadTime u.1 v.1 h
  junctionFreeTime u v h := junctionTime u.1 v.1 h
  originFreeTime _ v h := originTime _ v.1 h
  destFreeTime v _ h := destTime v.1 _ h
  junctionCap u v h := turnCap u.1 v.1 h
  junctionCap_nonneg u v h := turnCap_nonneg u.1 v.1 h

theorem SpatialNetwork.ofSplit_def :
    (SpatialNetwork.ofSplit N roadTime junctionTime originTime destTime turnCap
      turnCap_nonneg).roadEdge = {p | splitRoadEdge N p.1.1 p.2.1} := rfl
@[simp] theorem SpatialNetwork.ofSplit_roadEdge
    (u v : {w : SplitVertex N // ¬ N.isCentroid w.orig}) :
    (u, v) ∈ (SpatialNetwork.ofSplit N roadTime junctionTime originTime destTime turnCap
      turnCap_nonneg).roadEdge ↔ splitRoadEdge N u.1 v.1 := Iff.rfl
@[simp] theorem SpatialNetwork.ofSplit_junctionEdge
    (u v : {w : SplitVertex N // ¬ N.isCentroid w.orig}) :
    (u, v) ∈ (SpatialNetwork.ofSplit N roadTime junctionTime originTime destTime turnCap
      turnCap_nonneg).junctionEdge ↔ splitJunctionEdge N u.1 v.1 := Iff.rfl
end SplitToSpatial

section TimeExpandedGraph
variable {R I J : Type*}

/-- Vertices of the discrete time-expanded transportation network over `T` time steps:
non-expanded origin centroids `I`, time copies of regular vertices `R × Fin T`, time copies of
actual-arrival destination centroids `J' = J × Fin T`, and time copies of aimed-arrival destination
centroids `J × Fin T`. -/
inductive TimeExpandedVertex (R I J : Type*) (T : ℕ) : Type _ where
  /-- An origin centroid `i ∈ I`. -/
  | origin (i : I)
  /-- A time-expanded regular node `(v, t) ∈ R × Fin T`. -/
  | regular (v : R) (t : Fin T)
  /-- A time-expanded actual-arrival destination node `(j, t') ∈ J' = J × Fin T`. -/
  | arrivalDest (j : J) (t' : Fin T)
  /-- A time-expanded aimed-arrival destination node `(j, t) ∈ J × Fin T`. -/
  | aimedDest (j : J) (t : Fin T)
  deriving DecidableEq

/-- Explicit equivalence between `TimeExpandedVertex R I J T` and the disjoint union
`(I ⊕ (R × Fin T)) ⊕ ((J × Fin T) ⊕ (J × Fin T))`. -/
@[expose] def timeExpandedVertexEquiv (R I J : Type*) (T : ℕ) :
    TimeExpandedVertex R I J T ≃ (I ⊕ (R × Fin T)) ⊕ ((J × Fin T) ⊕ (J × Fin T)) where
  toFun
    | .origin i => Sum.inl (Sum.inl i) | .regular v t => Sum.inl (Sum.inr (v, t))
    | .arrivalDest j t' => Sum.inr (Sum.inl (j, t')) | .aimedDest j t => Sum.inr (Sum.inr (j, t))
  invFun
    | Sum.inl (Sum.inl i) => .origin i | Sum.inl (Sum.inr (v, t)) => .regular v t
    | Sum.inr (Sum.inl (j, t')) => .arrivalDest j t' | Sum.inr (Sum.inr (j, t)) => .aimedDest j t
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (i | ⟨v, t⟩) | (⟨j, t'⟩ | ⟨j, t⟩) <;> rfl

section EquivLemmas
variable (T : ℕ)
theorem timeExpandedVertexEquiv_def (x : TimeExpandedVertex R I J T) :
    timeExpandedVertexEquiv R I J T x =
      match x with
      | .origin i => Sum.inl (Sum.inl i) | .regular v t => Sum.inl (Sum.inr (v, t))
      | .arrivalDest j t' => Sum.inr (Sum.inl (j, t'))
      | .aimedDest j t => Sum.inr (Sum.inr (j, t)) := rfl
@[simp, grind =] theorem timeExpandedVertexEquiv_origin (i : I) :
    timeExpandedVertexEquiv R I J T (.origin i) = Sum.inl (Sum.inl i) := rfl
@[simp, grind =] theorem timeExpandedVertexEquiv_regular (v : R) (t : Fin T) :
    timeExpandedVertexEquiv R I J T (.regular v t) = Sum.inl (Sum.inr (v, t)) := rfl
@[simp, grind =] theorem timeExpandedVertexEquiv_arrivalDest (j : J) (t' : Fin T) :
    timeExpandedVertexEquiv R I J T (.arrivalDest j t') = Sum.inr (Sum.inl (j, t')) := rfl
@[simp, grind =] theorem timeExpandedVertexEquiv_aimedDest (j : J) (t : Fin T) :
    timeExpandedVertexEquiv R I J T (.aimedDest j t) = Sum.inr (Sum.inr (j, t)) := rfl
@[simp, grind =] theorem timeExpandedVertexEquiv_symm_origin (i : I) :
    (timeExpandedVertexEquiv R I J T).symm (Sum.inl (Sum.inl i)) = .origin i := rfl
@[simp, grind =] theorem timeExpandedVertexEquiv_symm_regular (v : R) (t : Fin T) :
    (timeExpandedVertexEquiv R I J T).symm (Sum.inl (Sum.inr (v, t))) = .regular v t := rfl
@[simp, grind =] theorem timeExpandedVertexEquiv_symm_arrivalDest (j : J) (t' : Fin T) :
    (timeExpandedVertexEquiv R I J T).symm (Sum.inr (Sum.inl (j, t'))) = .arrivalDest j t' := rfl
@[simp, grind =] theorem timeExpandedVertexEquiv_symm_aimedDest (j : J) (t : Fin T) :
    (timeExpandedVertexEquiv R I J T).symm (Sum.inr (Sum.inr (j, t))) = .aimedDest j t := rfl
end EquivLemmas

/-- `Fintype` instance on `TimeExpandedVertex R I J T` induced by `timeExpandedVertexEquiv`. -/
instance instFintypeTimeExpandedVertex [Fintype R] [Fintype I] [Fintype J] (T : ℕ) :
    Fintype (TimeExpandedVertex R I J T) :=
  Fintype.ofEquiv _ (timeExpandedVertexEquiv R I J T).symm
/-- Exact vertex count of the time-expanded network over `T` discrete time steps. -/
theorem card_timeExpandedVertex [Fintype R] [Fintype I] [Fintype J] (T : ℕ) :
    Fintype.card (TimeExpandedVertex R I J T) =
      Fintype.card I + (Fintype.card R + 2 * Fintype.card J) * T := by
  rw [Fintype.card_congr (timeExpandedVertexEquiv R I J T)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- Directed arrow family of the discrete time-expanded transportation graph `G = (V, E)`:
* `originToReg` connects each origin centroid `i` to every time copy `(v, t)` of an adjacent
  regular vertex `v`;
* `road` connects `(u, t₁)` to `(v, t₂)` whenever `(u, v) ∈ E_R` and `t₁ + t̄_{(u, v)} ≤ t₂`,
  modeling free-flow travel plus arbitrary point-queue delay;
* `junction` connects `(u, t₁)` to `(v, t₂)` whenever `(u, v) ∈ E_J` and
  `t₂ = t₁ + t̄_{(u, v)}`, enforcing fixed junction traversal time;
* `regToArrival` connects `(v, t₁)` to the actual-arrival copy `(j, t₂)` whenever `(v, j)` is a
  destination connector and `t₂ = t₁ + t̄_{(v, j)}`;
* `arrivalToAimed` connects actual arrival `(j, t')` to aimed arrival `(j, t)` for the same
  destination zone `j` to encode schedule-delay arrival costs. -/
inductive TimeExpandedHom (N : SpatialNetwork R I J) (T : ℕ) :
    TimeExpandedVertex R I J T → TimeExpandedVertex R I J T → Type _ where
  /-- Origin centroid connector from `origin i` to `regular v t`. -/
  | originToReg {i : I} {v : R} {t : Fin T} (h : (i, v) ∈ N.originConn) :
      TimeExpandedHom N T (.origin i) (.regular v t)
  /-- Time-expanded road segment link allowing arbitrary point-queue waiting (`t₁ + t̄ ≤ t₂`). -/
  | road {u v : R} {t₁ t₂ : Fin T} (h : (u, v) ∈ N.roadEdge)
      (ht : t₁.val + N.roadFreeTime u v h ≤ t₂.val) :
      TimeExpandedHom N T (.regular u t₁) (.regular v t₂)
  /-- Time-expanded junction link with fixed traversal duration (`t₂ = t₁ + t̄`). -/
  | junction {u v : R} {t₁ t₂ : Fin T} (h : (u, v) ∈ N.junctionEdge)
      (ht : t₂.val = t₁.val + N.junctionFreeTime u v h) :
      TimeExpandedHom N T (.regular u t₁) (.regular v t₂)
  /-- Time-expanded destination centroid connector into an actual-arrival node. -/
  | regToArrival {v : R} {j : J} {t₁ t₂ : Fin T} (h : (v, j) ∈ N.destConn)
      (ht : t₂.val = t₁.val + N.destFreeTime v j h) :
      TimeExpandedHom N T (.regular v t₁) (.arrivalDest j t₂)
  /-- Virtual arrival-cost link from actual arrival `(j, t')` to aimed arrival `(j, t)`. -/
  | arrivalToAimed (j : J) (t' t : Fin T) :
      TimeExpandedHom N T (.arrivalDest j t') (.aimedDest j t)

/-- Because road segment links and junction links are disjoint, there is at most one directed arrow
between any two vertices of the time-expanded graph. -/
instance instSubsingletonTimeExpandedHom (N : SpatialNetwork R I J) (T : ℕ)
    (a b : TimeExpandedVertex R I J T) : Subsingleton (TimeExpandedHom N T a b) where
  allEq e₁ e₂ := by
    cases e₁ with
    | originToReg _ => cases e₂ with | originToReg _ => rfl
    | road h₁ _ =>
      cases e₂ with
      | road _ _ => rfl
      | junction h₂ _ => exact False.elim (N.disjoint_edges _ _ ⟨h₁, h₂⟩)
    | junction h₁ _ =>
      cases e₂ with
      | road h₂ _ => exact False.elim (N.disjoint_edges _ _ ⟨h₂, h₁⟩)
      | junction _ _ => rfl
    | regToArrival _ _ => cases e₂ with | regToArrival _ _ => rfl
    | arrivalToAimed _ _ _ => cases e₂ with | arrivalToAimed => rfl
/-- Decidable equality on arrows of the time-expanded network (from `Subsingleton`). -/
instance instDecidableEqTimeExpandedHom (N : SpatialNetwork R I J) (T : ℕ)
    (a b : TimeExpandedVertex R I J T) : DecidableEq (TimeExpandedHom N T a b) :=
  fun e₁ e₂ ↦ isTrue (Subsingleton.elim e₁ e₂)
/-- `Fintype` instance on each arrow hom-set `TimeExpandedHom N T a b` (at most one arrow between
any pair of vertices). -/
noncomputable instance instFintypeTimeExpandedHom (N : SpatialNetwork R I J) (T : ℕ)
    (a b : TimeExpandedVertex R I J T) : Fintype (TimeExpandedHom N T a b) := by
  classical exact Fintype.ofFinite (TimeExpandedHom N T a b)
end TimeExpandedGraph

/-! ### Arrow travel costs and capacities -/

section CostAndCapacity
variable {R I J : Type*} (N : SpatialNetwork R I J) (T : ℕ)

/-- Travel-cost assignment on the time-expanded network:
* origin connectors incur their free-flow travel time;
* road segments, junction links, and destination connectors incur their elapsed discrete time
  `t₂ - t₁`;
* virtual arrival links `(j, t') → (j, t)` incur `arrivalCost j t' t`. -/
@[expose] def timeExpandedCost (arrivalCost : J → Fin T → Fin T → ℝ) :
    TauCeti.Assignment (TimeExpandedHom N T) ℝ
  | _, _, .originToReg h => (N.originFreeTime _ _ h : ℝ)
  | _, _, .road (t₁ := t₁) (t₂ := t₂) _ _ => ((t₂.val - t₁.val : ℕ) : ℝ)
  | _, _, .junction (t₁ := t₁) (t₂ := t₂) _ _ => ((t₂.val - t₁.val : ℕ) : ℝ)
  | _, _, .regToArrival (t₁ := t₁) (t₂ := t₂) _ _ => ((t₂.val - t₁.val : ℕ) : ℝ)
  | _, _, .arrivalToAimed j t' t => arrivalCost j t' t

section CostLemmas
variable (arrivalCost : J → Fin T → Fin T → ℝ)
theorem timeExpandedCost_def {a b : TimeExpandedVertex R I J T} (e : TimeExpandedHom N T a b) :
    timeExpandedCost N T arrivalCost e =
      match e with
      | .originToReg h => (N.originFreeTime _ _ h : ℝ)
      | .road (t₁ := t₁) (t₂ := t₂) _ _ => ((t₂.val - t₁.val : ℕ) : ℝ)
      | .junction (t₁ := t₁) (t₂ := t₂) _ _ => ((t₂.val - t₁.val : ℕ) : ℝ)
      | .regToArrival (t₁ := t₁) (t₂ := t₂) _ _ => ((t₂.val - t₁.val : ℕ) : ℝ)
      | .arrivalToAimed j t' t => arrivalCost j t' t := by cases e <;> rfl
@[simp, grind =] theorem timeExpandedCost_originToReg {i : I} {v : R} {t : Fin T}
    (h : (i, v) ∈ N.originConn) :
    timeExpandedCost N T arrivalCost (TimeExpandedHom.originToReg (T := T) (t := t) h) =
      (N.originFreeTime i v h : ℝ) := rfl
@[simp, grind =] theorem timeExpandedCost_road {u v : R} {t₁ t₂ : Fin T} (h : (u, v) ∈ N.roadEdge)
    (ht : t₁.val + N.roadFreeTime u v h ≤ t₂.val) :
    timeExpandedCost N T arrivalCost (TimeExpandedHom.road h ht) =
      ((t₂.val - t₁.val : ℕ) : ℝ) := rfl
@[simp, grind =] theorem timeExpandedCost_junction {u v : R} {t₁ t₂ : Fin T}
    (h : (u, v) ∈ N.junctionEdge) (ht : t₂.val = t₁.val + N.junctionFreeTime u v h) :
    timeExpandedCost N T arrivalCost (TimeExpandedHom.junction h ht) =
      ((t₂.val - t₁.val : ℕ) : ℝ) := rfl
@[simp, grind =] theorem timeExpandedCost_regToArrival {v : R} {j : J} {t₁ t₂ : Fin T}
    (h : (v, j) ∈ N.destConn) (ht : t₂.val = t₁.val + N.destFreeTime v j h) :
    timeExpandedCost N T arrivalCost (TimeExpandedHom.regToArrival h ht) =
      ((t₂.val - t₁.val : ℕ) : ℝ) := rfl
@[simp, grind =] theorem timeExpandedCost_arrivalToAimed (j : J) (t' t : Fin T) :
    timeExpandedCost N T arrivalCost (TimeExpandedHom.arrivalToAimed (N := N) j t' t) =
      arrivalCost j t' t := rfl
/-- Real subtraction form of `timeExpandedCost` on a road segment link. -/
theorem timeExpandedCost_road_eq_sub {u v : R} {t₁ t₂ : Fin T} (h : (u, v) ∈ N.roadEdge)
    (ht : t₁.val + N.roadFreeTime u v h ≤ t₂.val) :
    timeExpandedCost N T arrivalCost (TimeExpandedHom.road h ht) =
      (t₂.val : ℝ) - (t₁.val : ℝ) := by rw [timeExpandedCost_road, Nat.cast_sub (by omega)]
/-- Real subtraction form of `timeExpandedCost` on a junction link. -/
theorem timeExpandedCost_junction_eq_sub {u v : R} {t₁ t₂ : Fin T} (h : (u, v) ∈ N.junctionEdge)
    (ht : t₂.val = t₁.val + N.junctionFreeTime u v h) :
    timeExpandedCost N T arrivalCost (TimeExpandedHom.junction h ht) =
      (t₂.val : ℝ) - (t₁.val : ℝ) := by rw [timeExpandedCost_junction, Nat.cast_sub (by omega)]
/-- On a junction link, `timeExpandedCost` equals the junction free-flow travel time. -/
theorem timeExpandedCost_junction_eq_freeTime {u v : R} {t₁ t₂ : Fin T}
    (h : (u, v) ∈ N.junctionEdge) (ht : t₂.val = t₁.val + N.junctionFreeTime u v h) :
    timeExpandedCost N T arrivalCost (TimeExpandedHom.junction h ht) =
      (N.junctionFreeTime u v h : ℝ) := by
  rw [timeExpandedCost_junction, show t₂.val - t₁.val = N.junctionFreeTime u v h by omega]
/-- Real subtraction form of `timeExpandedCost` on a destination connector link. -/
theorem timeExpandedCost_regToArrival_eq_sub {v : R} {j : J} {t₁ t₂ : Fin T}
    (h : (v, j) ∈ N.destConn) (ht : t₂.val = t₁.val + N.destFreeTime v j h) :
    timeExpandedCost N T arrivalCost (TimeExpandedHom.regToArrival h ht) =
      (t₂.val : ℝ) - (t₁.val : ℝ) := by rw [timeExpandedCost_regToArrival, Nat.cast_sub (by omega)]
/-- On a destination connector link, `timeExpandedCost` equals the destination connector free-flow
travel time. -/
theorem timeExpandedCost_regToArrival_eq_freeTime {v : R} {j : J} {t₁ t₂ : Fin T}
    (h : (v, j) ∈ N.destConn) (ht : t₂.val = t₁.val + N.destFreeTime v j h) :
    timeExpandedCost N T arrivalCost (TimeExpandedHom.regToArrival h ht) =
      (N.destFreeTime v j h : ℝ) := by
  rw [timeExpandedCost_regToArrival, show t₂.val - t₁.val = N.destFreeTime v j h by omega]
end CostLemmas

/-- If the arrival-cost function is nonnegative, then `timeExpandedCost` is nonnegative on every
arrow of the time-expanded network. -/
theorem timeExpandedCost_nonneg {arrivalCost : J → Fin T → Fin T → ℝ}
    (harr : ∀ j t' t, 0 ≤ arrivalCost j t' t) :
    0 ≤ timeExpandedCost N T arrivalCost := by
  intro a b e
  cases e with
  | originToReg _ | road _ _ | junction _ _ | regToArrival _ _ => exact Nat.cast_nonneg _
  | arrivalToAimed j t' t => exact harr j t' t

/-- Extended capacity assignment in `WithTop ℝ` on the time-expanded network: infinite (`⊤`) on road
segments, centroid connectors, and virtual arrival links, and equal to `N.junctionCap u v h` on
junction links. -/
@[expose] def timeExpandedCapWithTop : TauCeti.Assignment (TimeExpandedHom N T) (WithTop ℝ)
  | _, _, .originToReg _ => ⊤ | _, _, .road _ _ => ⊤
  | _, _, .junction h _ => (N.junctionCap _ _ h : WithTop ℝ)
  | _, _, .regToArrival _ _ => ⊤ | _, _, .arrivalToAimed _ _ _ => ⊤
theorem timeExpandedCapWithTop_def {a b : TimeExpandedVertex R I J T}
    (e : TimeExpandedHom N T a b) :
    timeExpandedCapWithTop N T e =
      match e with
      | .originToReg _ => ⊤ | .road _ _ => ⊤
      | .junction h _ => (N.junctionCap _ _ h : WithTop ℝ)
      | .regToArrival _ _ => ⊤ | .arrivalToAimed _ _ _ => ⊤ := by cases e <;> rfl
@[simp, grind =] theorem timeExpandedCapWithTop_originToReg {i : I} {v : R} {t : Fin T}
    (h : (i, v) ∈ N.originConn) :
    timeExpandedCapWithTop N T (TimeExpandedHom.originToReg (T := T) (t := t) h) = ⊤ := rfl
@[simp, grind =] theorem timeExpandedCapWithTop_road {u v : R} {t₁ t₂ : Fin T}
    (h : (u, v) ∈ N.roadEdge) (ht : t₁.val + N.roadFreeTime u v h ≤ t₂.val) :
    timeExpandedCapWithTop N T (TimeExpandedHom.road h ht) = ⊤ := rfl
@[simp, grind =] theorem timeExpandedCapWithTop_junction {u v : R} {t₁ t₂ : Fin T}
    (h : (u, v) ∈ N.junctionEdge) (ht : t₂.val = t₁.val + N.junctionFreeTime u v h) :
    timeExpandedCapWithTop N T (TimeExpandedHom.junction h ht) =
      (N.junctionCap u v h : WithTop ℝ) := rfl
@[simp, grind =] theorem timeExpandedCapWithTop_regToArrival {v : R} {j : J} {t₁ t₂ : Fin T}
    (h : (v, j) ∈ N.destConn) (ht : t₂.val = t₁.val + N.destFreeTime v j h) :
    timeExpandedCapWithTop N T (TimeExpandedHom.regToArrival h ht) = ⊤ := rfl
@[simp, grind =] theorem timeExpandedCapWithTop_arrivalToAimed (j : J) (t' t : Fin T) :
    timeExpandedCapWithTop N T (TimeExpandedHom.arrivalToAimed (N := N) j t' t) = ⊤ := rfl
/-- Every extended capacity on the time-expanded network is nonnegative. -/
theorem timeExpandedCapWithTop_nonneg {a b : TimeExpandedVertex R I J T}
    (e : TimeExpandedHom N T a b) :
    (0 : WithTop ℝ) ≤ timeExpandedCapWithTop N T e := by
  cases e with
  | junction h _ => exact WithTop.coe_le_coe.mpr (N.junctionCap_nonneg _ _ h)
  | originToReg _ | road _ _ | regToArrival _ _ | arrivalToAimed _ _ _ => exact le_top

/-- Finite-capped real capacity assignment on the time-expanded network, placing a uniform bound
`M : ℝ` on uncapacitated links and `N.junctionCap u v h` on junction links. -/
@[expose] def timeExpandedCap (M : ℝ) : TauCeti.Assignment (TimeExpandedHom N T) ℝ
  | _, _, .originToReg _ => M | _, _, .road _ _ => M | _, _, .junction h _ => N.junctionCap _ _ h
  | _, _, .regToArrival _ _ => M | _, _, .arrivalToAimed _ _ _ => M

section CapLemmas
variable (M : ℝ)
theorem timeExpandedCap_def {a b : TimeExpandedVertex R I J T} (e : TimeExpandedHom N T a b) :
    timeExpandedCap N T M e =
      match e with
      | .originToReg _ => M | .road _ _ => M | .junction h _ => N.junctionCap _ _ h
      | .regToArrival _ _ => M | .arrivalToAimed _ _ _ => M := by cases e <;> rfl
@[simp, grind =] theorem timeExpandedCap_originToReg {i : I} {v : R} {t : Fin T}
    (h : (i, v) ∈ N.originConn) :
    timeExpandedCap N T M (TimeExpandedHom.originToReg (T := T) (t := t) h) = M := rfl
@[simp, grind =] theorem timeExpandedCap_road {u v : R} {t₁ t₂ : Fin T} (h : (u, v) ∈ N.roadEdge)
    (ht : t₁.val + N.roadFreeTime u v h ≤ t₂.val) :
    timeExpandedCap N T M (TimeExpandedHom.road h ht) = M := rfl
@[simp, grind =] theorem timeExpandedCap_junction {u v : R} {t₁ t₂ : Fin T}
    (h : (u, v) ∈ N.junctionEdge) (ht : t₂.val = t₁.val + N.junctionFreeTime u v h) :
    timeExpandedCap N T M (TimeExpandedHom.junction h ht) = N.junctionCap u v h := rfl
@[simp, grind =] theorem timeExpandedCap_regToArrival {v : R} {j : J} {t₁ t₂ : Fin T}
    (h : (v, j) ∈ N.destConn) (ht : t₂.val = t₁.val + N.destFreeTime v j h) :
    timeExpandedCap N T M (TimeExpandedHom.regToArrival h ht) = M := rfl
@[simp, grind =] theorem timeExpandedCap_arrivalToAimed (j : J) (t' t : Fin T) :
    timeExpandedCap N T M (TimeExpandedHom.arrivalToAimed (N := N) j t' t) = M := rfl
end CapLemmas

/-- When `0 ≤ M`, the finite-capped capacity assignment is nonnegative on every arrow. -/
theorem timeExpandedCap_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ timeExpandedCap N T M := by
  intro a b e
  cases e with
  | junction h _ => exact N.junctionCap_nonneg _ _ h
  | originToReg _ | road _ _ | regToArrival _ _ | arrivalToAimed _ _ _ => exact hM
/-- The finite-capped capacity assignment is bounded above by the extended capacity assignment on
every arrow. -/
theorem timeExpandedCap_le_timeExpandedCapWithTop (M : ℝ) {a b : TimeExpandedVertex R I J T}
    (e : TimeExpandedHom N T a b) :
    (timeExpandedCap N T M e : WithTop ℝ) ≤ timeExpandedCapWithTop N T e := by
  cases e with
  | junction _ _ => exact le_rfl
  | originToReg _ | road _ _ | regToArrival _ _ | arrivalToAimed _ _ _ => exact le_top

/-- The time-expanded transportation network packaged as a `TauCeti.Network` with zero lower bounds
and finite-capped upper bounds `timeExpandedCap N T M`. -/
@[expose] def timeExpandedNetwork (M : ℝ) (hM : 0 ≤ M) :
    TauCeti.Network ℝ (TimeExpandedVertex R I J T) :=
  TauCeti.Network.ofCapacity (TimeExpandedHom N T) (timeExpandedCap N T M)
    (fun {_ _} e ↦ timeExpandedCap_nonneg N T hM _ _ e)
theorem timeExpandedNetwork_def (M : ℝ) (hM : 0 ≤ M) :
    timeExpandedNetwork N T M hM =
      TauCeti.Network.ofCapacity (TimeExpandedHom N T) (timeExpandedCap N T M)
        (fun {_ _} e ↦ timeExpandedCap_nonneg N T hM _ _ e) := rfl
@[simp] theorem timeExpandedNetwork_Hom (M : ℝ) (hM : 0 ≤ M) :
    (timeExpandedNetwork N T M hM).Hom = TimeExpandedHom N T := rfl
@[simp] theorem timeExpandedNetwork_lower (M : ℝ) (hM : 0 ≤ M)
    {a b : TimeExpandedVertex R I J T} (e : (timeExpandedNetwork N T M hM).Hom a b) :
    (timeExpandedNetwork N T M hM).lower e = 0 := rfl
@[simp] theorem timeExpandedNetwork_upper (M : ℝ) (hM : 0 ≤ M)
    {a b : TimeExpandedVertex R I J T} (e : (timeExpandedNetwork N T M hM).Hom a b) :
    (timeExpandedNetwork N T M hM).upper e = timeExpandedCap N T M e := rfl
end CostAndCapacity

/-! ### Strict topological layering and acyclicity -/

section Acyclicity
variable {R I J : Type*}

/-- Topological rank on vertices of the time-expanded graph:
origins have rank `0`, regular nodes `(v, t)` have rank `t + 1`, actual-arrival nodes `(j, t')`
have rank `t' + T + 2`, and aimed-arrival nodes `(j, t)` have rank `2 * T + 3`. -/
@[expose] def vertexRank (T : ℕ) : TimeExpandedVertex R I J T → ℕ
  | .origin _ => 0 | .regular _ t => t.val + 1
  | .arrivalDest _ t' => t'.val + T + 2 | .aimedDest _ _ => 2 * T + 3

section RankLemmas
variable (T : ℕ)
theorem vertexRank_def (x : TimeExpandedVertex R I J T) :
    vertexRank T x =
      match x with
      | .origin _ => 0 | .regular _ t => t.val + 1
      | .arrivalDest _ t' => t'.val + T + 2 | .aimedDest _ _ => 2 * T + 3 := rfl
@[simp, grind =] theorem vertexRank_origin (i : I) :
    vertexRank T (TimeExpandedVertex.origin i : TimeExpandedVertex R I J T) = 0 := rfl
@[simp, grind =] theorem vertexRank_regular (v : R) (t : Fin T) :
    vertexRank T (TimeExpandedVertex.regular v t : TimeExpandedVertex R I J T) = t.val + 1 := rfl
@[simp, grind =] theorem vertexRank_arrivalDest (j : J) (t' : Fin T) :
    vertexRank T (TimeExpandedVertex.arrivalDest j t' : TimeExpandedVertex R I J T) =
      t'.val + T + 2 := rfl
@[simp, grind =] theorem vertexRank_aimedDest (j : J) (t : Fin T) :
    vertexRank T (TimeExpandedVertex.aimedDest j t : TimeExpandedVertex R I J T) =
      2 * T + 3 := rfl
end RankLemmas

section StrictLayering
variable {N : SpatialNetwork R I J} {T : ℕ}
  (hroad : ∀ u v h, 1 ≤ N.roadFreeTime u v h)
  (hjunc : ∀ u v h, 1 ≤ N.junctionFreeTime u v h)
include hroad hjunc

/-- **Strict layering of time-expanded arrows.** Whenever every road segment and junction link takes
at least one discrete time step, every arrow of `TimeExpandedHom N T` strictly increases
`vertexRank T`. -/
theorem vertexRank_lt_of_hom {a b : TimeExpandedVertex R I J T} (e : TimeExpandedHom N T a b) :
    vertexRank T a < vertexRank T b := by
  cases e with
  | originToReg _ => simp
  | road h ht => have hr := hroad _ _ h; simp only [vertexRank_regular]; omega
  | junction h ht => have hj := hjunc _ _ h; simp only [vertexRank_regular]; omega
  | @regToArrival _ _ t₁ _ _ _ =>
    have hlt := t₁.isLt; simp only [vertexRank_regular, vertexRank_arrivalDest]; omega
  | arrivalToAimed _ t' _ =>
    have hlt := t'.isLt; simp only [vertexRank_arrivalDest, vertexRank_aimedDest]; omega

/-- Along any directed walk in a strictly layered time-expanded graph, the endpoint rank is at
least the rank of every visited vertex. -/
theorem vertexRank_le_of_mem_vertices {a b : TimeExpandedVertex R I J T}
    (p : TauCeti.ArrowWalk (TimeExpandedHom N T) a b)
    {w : TimeExpandedVertex R I J T} (hw : w ∈ p.vertices) :
    vertexRank T w ≤ vertexRank T b := by
  induction p with
  | nil =>
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hw; subst hw; exact le_rfl
  | @cons x y q e ih =>
    change TauCeti.ArrowWalk (TimeExpandedHom N T) a x at q
    change TimeExpandedHom N T x y at e
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact (ih hw).trans (vertexRank_lt_of_hom hroad hjunc e).le
    · exact le_rfl

/-- Every directed walk in a strictly layered time-expanded graph weakly increases
`vertexRank T`. -/
theorem vertexRank_le_of_arrowWalk {a b : TimeExpandedVertex R I J T}
    (p : TauCeti.ArrowWalk (TimeExpandedHom N T) a b) : vertexRank T a ≤ vertexRank T b :=
  vertexRank_le_of_mem_vertices hroad hjunc p
    (@Quiver.Path.start_mem_vertices _ ⟨TimeExpandedHom N T⟩ _ _ p)

/-- Every directed walk of positive length in a strictly layered time-expanded graph strictly
increases `vertexRank T`. -/
theorem vertexRank_lt_of_arrowWalk_of_length_pos {a b : TimeExpandedVertex R I J T}
    (p : TauCeti.ArrowWalk (TimeExpandedHom N T) a b) (hp : 0 < p.length) :
    vertexRank T a < vertexRank T b := by
  cases p with
  | nil => simp at hp
  | cons q e =>
    exact (vertexRank_le_of_arrowWalk hroad hjunc q).trans_lt (vertexRank_lt_of_hom hroad hjunc e)

/-- **Acyclicity (DAG property) of the time-expanded network.** Whenever every road segment and
junction link takes at least one time step, the time-expanded graph contains no directed cycle. -/
theorem not_isCycle_timeExpandedHom {v : TimeExpandedVertex R I J T}
    (γ : TauCeti.ArrowWalk (TimeExpandedHom N T) v v) : ¬ γ.IsCycle :=
  fun hγ ↦ lt_irrefl (vertexRank T v)
    (vertexRank_lt_of_arrowWalk_of_length_pos hroad hjunc γ
      ((TauCeti.ArrowWalk.isCycle_def γ).mp hγ).1)

/-- In a strictly layered time-expanded graph, every directed walk is automatically a simple
directed path (repeats no vertex). -/
theorem isPath_of_arrowWalk_timeExpandedHom {a b : TimeExpandedVertex R I J T}
    (p : TauCeti.ArrowWalk (TimeExpandedHom N T) a b) : p.IsPath := by
  induction p with
  | nil => exact TauCeti.ArrowWalk.isPath_nil a
  | @cons x y q e ih =>
    change TauCeti.ArrowWalk (TimeExpandedHom N T) a x at q
    change TimeExpandedHom N T x y at e
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons]
    refine ((TauCeti.ArrowWalk.isPath_def q).mp ih).concat fun hy ↦ ?_
    have hle : vertexRank T y ≤ vertexRank T x := vertexRank_le_of_mem_vertices hroad hjunc q hy
    exact (vertexRank_lt_of_hom hroad hjunc e).not_ge hle

/-- Every arrow assignment on a strictly layered time-expanded graph is acyclic in the sense of
`TauCeti.Assignment.IsAcyclic`. -/
theorem isAcyclic_assignment_timeExpandedHom {K : Type*} [Zero K] [LT K]
    (f : TauCeti.Assignment (TimeExpandedHom N T) K) : f.IsAcyclic :=
  (TauCeti.Assignment.isAcyclic_def f).mpr fun _ γ hγ _ ↦
    not_isCycle_timeExpandedHom hroad hjunc γ hγ
end StrictLayering
end Acyclicity

/-! ### Walk decomposition and telescoping path cost -/

section TelescopingCost
variable {R I J : Type*} {N : SpatialNetwork R I J} {T : ℕ}

/-- No arrow enters an origin centroid, so any walk ending at `origin i` starts at `origin i`. -/
theorem eq_origin_of_arrowWalk_to_origin {a : TimeExpandedVertex R I J T} {i : I}
    (p : TauCeti.ArrowWalk (TimeExpandedHom N T) a (.origin i)) : a = .origin i := by
  cases p with | nil => rfl | cons _ e => cases e
/-- Any walk from `origin i` to itself is the empty walk. -/
theorem eq_nil_of_arrowWalk_origin_self {i : I}
    (p : TauCeti.ArrowWalk (TimeExpandedHom N T) (.origin i) (.origin i)) :
    p = TauCeti.ArrowWalk.nil (TimeExpandedVertex.origin i) := by
  cases p with | nil => rfl | cons _ e => cases e

private lemma regular_to_regular_aux (arrivalCost : J → Fin T → Fin T → ℝ) {u : R} {t₁ : Fin T}
    {b : TimeExpandedVertex R I J T}
    (p : TauCeti.ArrowWalk (TimeExpandedHom N T) (.regular u t₁) b) :
    ∀ {v : R} {t₂ : Fin T}, b = .regular v t₂ →
      t₁.val ≤ t₂.val ∧
        TauCeti.walkCost (timeExpandedCost N T arrivalCost) p = (t₂.val : ℝ) - (t₁.val : ℝ) := by
  induction p with
  | nil => intro v t₂ h; injection h with _ ht; subst ht; exact ⟨le_rfl, by simp⟩
  | @cons x y q e ih =>
    intro v t₂ hy; subst hy
    change TauCeti.ArrowWalk (TimeExpandedHom N T) (.regular u t₁) x at q
    change TimeExpandedHom N T x (.regular v t₂) at e
    cases e with
    | originToReg _ => exact False.elim (by cases eq_origin_of_arrowWalk_to_origin q)
    | @road w _ t' _ h ht =>
      obtain ⟨hle, hcost⟩ := ih rfl; refine ⟨by omega, ?_⟩
      rw [TauCeti.walkCost_cons, hcost, timeExpandedCost_road_eq_sub]; ring
    | @junction w _ t' _ h ht =>
      obtain ⟨hle, hcost⟩ := ih rfl; refine ⟨by omega, ?_⟩
      rw [TauCeti.walkCost_cons, hcost, timeExpandedCost_junction_eq_sub]; ring

/-- Along any directed walk between regular time-expanded vertices `(u, t₁)` and `(v, t₂)`, time
is nondecreasing (`t₁ ≤ t₂`). -/
theorem le_of_arrowWalk_regular {u v : R} {t₁ t₂ : Fin T}
    (p : TauCeti.ArrowWalk (TimeExpandedHom N T) (.regular u t₁) (.regular v t₂)) :
    t₁.val ≤ t₂.val :=
  (regular_to_regular_aux (fun _ _ _ ↦ 0) p rfl).1

/-- **Telescoping regular-layer cost.** The additive `TauCeti.walkCost` of any directed walk from
`regular u t₁` to `regular v t₂` equals the total elapsed time `(t₂.val : ℝ) - (t₁.val : ℝ)`. -/
theorem walkCost_regular_to_regular (arrivalCost : J → Fin T → Fin T → ℝ) {u v : R} {t₁ t₂ : Fin T}
    (p : TauCeti.ArrowWalk (TimeExpandedHom N T) (.regular u t₁) (.regular v t₂)) :
    TauCeti.walkCost (timeExpandedCost N T arrivalCost) p = (t₂.val : ℝ) - (t₁.val : ℝ) :=
  (regular_to_regular_aux arrivalCost p rfl).2

private lemma origin_to_regular_decomp_aux {i : I} {b : TimeExpandedVertex R I J T}
    (p : TauCeti.ArrowWalk (TimeExpandedHom N T) (.origin i) b) :
    ∀ {v : R} {t : Fin T}, b = .regular v t →
      ∃ (v₀ : R) (t_dep : Fin T) (h₀ : (i, v₀) ∈ N.originConn)
        (r : TauCeti.ArrowWalk (TimeExpandedHom N T) (.regular v₀ t_dep) (.regular v t)),
        HEq p (((TauCeti.ArrowWalk.nil (TimeExpandedVertex.origin i)).cons
          (TimeExpandedHom.originToReg (T := T) (t := t_dep) h₀)).comp r) := by
  induction p with
  | nil => intro _ _ h; cases h
  | @cons x y q e ih =>
    intro v t hy; subst hy
    change TauCeti.ArrowWalk (TimeExpandedHom N T) (.origin i) x at q
    change TimeExpandedHom N T x (.regular v t) at e
    cases e with
    | @originToReg i' _ _ h₀ =>
      have hi : i = i' := by have h := eq_origin_of_arrowWalk_to_origin q; injection h
      subst hi
      have hq : q = TauCeti.ArrowWalk.nil (TimeExpandedVertex.origin i) :=
        eq_nil_of_arrowWalk_origin_self q
      subst hq
      exact ⟨v, t, h₀, TauCeti.ArrowWalk.nil (TimeExpandedVertex.regular v t), HEq.rfl⟩
    | @road w _ t' _ h ht =>
      obtain ⟨v₀, t_dep, h₀, r, hr⟩ := ih rfl; cases eq_of_heq hr
      exact ⟨v₀, t_dep, h₀, r.cons (TimeExpandedHom.road h ht), HEq.rfl⟩
    | @junction w _ t' _ h ht =>
      obtain ⟨v₀, t_dep, h₀, r, hr⟩ := ih rfl; cases eq_of_heq hr
      exact ⟨v₀, t_dep, h₀, r.cons (TimeExpandedHom.junction h ht), HEq.rfl⟩

/-- **Canonical decomposition of origin-to-aimed-destination walks.** Every walk from `origin i` to
`aimedDest j t_aim` consists of an origin connector into some `regular v₀ t_dep`, a walk through
the regular layer to some `regular v_end t_end`, a destination connector into `arrivalDest j t_arr`,
and the virtual arrival-cost link to `aimedDest j t_aim`. -/
theorem exists_decomp_origin_to_aimedDest {i : I} {j : J} {t_aim : Fin T}
    (p : TauCeti.ArrowWalk (TimeExpandedHom N T) (.origin i) (.aimedDest j t_aim)) :
    ∃ (v₀ v_end : R) (t_dep t_end t_arr : Fin T)
      (h₀ : (i, v₀) ∈ N.originConn) (h_dest : (v_end, j) ∈ N.destConn)
      (ht_dest : t_arr.val = t_end.val + N.destFreeTime v_end j h_dest)
      (r : TauCeti.ArrowWalk (TimeExpandedHom N T) (.regular v₀ t_dep) (.regular v_end t_end)),
      p = ((((TauCeti.ArrowWalk.nil (TimeExpandedVertex.origin i)).cons
            (TimeExpandedHom.originToReg (T := T) (t := t_dep) h₀)).comp r).cons
            (TimeExpandedHom.regToArrival h_dest ht_dest)).cons
            (TimeExpandedHom.arrivalToAimed j t_arr t_aim) := by
  cases p with
  | cons q₁ e_arr =>
    cases e_arr with
    | arrivalToAimed _ t_arr _ =>
      cases q₁ with
      | cons q₂ e_dest =>
        cases e_dest with
        | @regToArrival v_end _ t_end _ h_dest ht_dest =>
          obtain ⟨v₀, t_dep, h₀, r, hr⟩ := origin_to_regular_decomp_aux q₂ rfl
          cases eq_of_heq hr
          exact ⟨v₀, v_end, t_dep, t_end, t_arr, h₀, h_dest, ht_dest, r, rfl⟩

/-- **Telescoping Path Cost Theorem.** For any origin-to-aimed-destination walk entering at
`regular v₀ t_dep` via `h₀`, traversing the regular layer along `r`, and exiting to
`arrivalDest j t_arr` before the final virtual arrival link, its total `TauCeti.walkCost` equals
the origin connector free-flow time plus total elapsed time `t_arr - t_dep` plus the arrival
schedule-delay cost `arrivalCost j t_arr t_aim`. -/
theorem walkCost_origin_to_aimedDest (arrivalCost : J → Fin T → Fin T → ℝ)
    {i : I} {j : J} {v₀ v_end : R} {t_dep t_end t_arr t_aim : Fin T}
    (h₀ : (i, v₀) ∈ N.originConn) (h_dest : (v_end, j) ∈ N.destConn)
    (ht_dest : t_arr.val = t_end.val + N.destFreeTime v_end j h_dest)
    (r : TauCeti.ArrowWalk (TimeExpandedHom N T) (.regular v₀ t_dep) (.regular v_end t_end)) :
    TauCeti.walkCost (timeExpandedCost N T arrivalCost)
      (((((TauCeti.ArrowWalk.nil (TimeExpandedVertex.origin i)).cons
          (TimeExpandedHom.originToReg (T := T) (t := t_dep) h₀)).comp r).cons
          (TimeExpandedHom.regToArrival h_dest ht_dest)).cons
          (TimeExpandedHom.arrivalToAimed j t_arr t_aim)) =
      (N.originFreeTime i v₀ h₀ : ℝ) + ((t_arr.val : ℝ) - (t_dep.val : ℝ)) +
        arrivalCost j t_arr t_aim := by
  rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_comp, TauCeti.walkCost_cons,
    TauCeti.walkCost_nil, zero_add, timeExpandedCost_originToReg,
    walkCost_regular_to_regular, timeExpandedCost_regToArrival_eq_sub,
    timeExpandedCost_arrivalToAimed]
  ring

/-- Every directed walk from `origin i` to `aimedDest j t_aim` has a departure time `t_dep` and
actual arrival time `t_arr` with `t_dep ≤ t_arr` whose total `TauCeti.walkCost` telescopes into
origin connector time, elapsed travel-plus-queue time `t_arr - t_dep`, and arrival cost. -/
theorem exists_walkCost_origin_to_aimedDest (arrivalCost : J → Fin T → Fin T → ℝ)
    {i : I} {j : J} {t_aim : Fin T}
    (p : TauCeti.ArrowWalk (TimeExpandedHom N T) (.origin i) (.aimedDest j t_aim)) :
    ∃ (v₀ : R) (t_dep t_arr : Fin T) (h₀ : (i, v₀) ∈ N.originConn),
      t_dep.val ≤ t_arr.val ∧
        TauCeti.walkCost (timeExpandedCost N T arrivalCost) p =
          (N.originFreeTime i v₀ h₀ : ℝ) + ((t_arr.val : ℝ) - (t_dep.val : ℝ)) +
            arrivalCost j t_arr t_aim := by
  obtain ⟨v₀, v_end, t_dep, t_end, t_arr, h₀, h_dest, ht_dest, r, rfl⟩ :=
    exists_decomp_origin_to_aimedDest p
  have hle : t_dep.val ≤ t_end.val := le_of_arrowWalk_regular r
  exact ⟨v₀, t_dep, t_arr, h₀, by omega,
    walkCost_origin_to_aimedDest arrivalCost h₀ h_dest ht_dest r⟩
end TelescopingCost

/-! ### Concrete junction-splitting and discrete bottleneck examples -/

/-- A concrete three-node raw road network (`0` origin centroid, `1` junction, `2` destination
centroid) with directed road links `0 → 1` and `1 → 2` and allowed turn `(0, 1, 2)`. -/
@[expose] def singleJunctionRawNetwork : RawRoadNetwork (Fin 3) where
  adj := {p | (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 2)}
  irrefl v h := by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h
  isOrigin := {v | v = 0}; isDest := {v | v = 2}; isJunction := {v | v = 1}
  origin_disjoint_dest v h := by rcases h with ⟨rfl, h⟩; cases h
  junction_disjoint_origin v h := by rcases h with ⟨rfl, h⟩; cases h
  junction_disjoint_dest v h := by rcases h with ⟨rfl, h⟩; cases h
  allowedTurn := {t | t.1 = 0 ∧ t.2.1 = 1 ∧ t.2.2 = 2}
  allowedTurn_spec v₁ v₂ v₃ h := by
    rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem singleJunctionRawNetwork_def :
    singleJunctionRawNetwork.adj =
      {p : Fin 3 × Fin 3 | (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 2)} := rfl
/-- Splitting `singleJunctionRawNetwork` produces a genuine junction turn link in `E_J` between the
artificial incoming node `(0, 1)` and the artificial outgoing node `(1, 2)`. -/
theorem splitJunctionEdge_singleJunctionRawNetwork :
    splitJunctionEdge singleJunctionRawNetwork
      (.junctionIn 0 1 (Or.inl ⟨rfl, rfl⟩) rfl)
      (.junctionOut 1 2 (Or.inr ⟨rfl, rfl⟩) rfl) := ⟨rfl, rfl, rfl, rfl⟩

/-- A concrete discrete bottleneck spatial network on three regular nodes (`Fin 3`), a single
origin (`Unit`), and a single destination (`Unit`): an origin connector `() → 0`, a point-queue
road segment `0 → 1` with free-flow time `1`, a capacitated junction bottleneck `1 → 2` with
free-flow time `1` and capacity `cap ≥ 0`, and a destination connector `2 → ()`. -/
@[expose] def bottleneckSpatialNetwork (cap : ℝ) (hcap : 0 ≤ cap) :
    SpatialNetwork (Fin 3) Unit Unit where
  roadEdge := {p | p.1 = 0 ∧ p.2 = 1}; junctionEdge := {p | p.1 = 1 ∧ p.2 = 2}
  disjoint_edges u v h := by rcases h with ⟨⟨rfl, _⟩, ⟨h1, _⟩⟩; cases h1
  originConn := {p | p.2 = 0}; destConn := {p | p.1 = 2}
  roadFreeTime _ _ _ := 1; junctionFreeTime _ _ _ := 1
  originFreeTime _ _ _ := 0; destFreeTime _ _ _ := 0
  junctionCap _ _ _ := cap; junctionCap_nonneg _ _ _ := hcap

section BottleneckExamples
variable (cap : ℝ) (hcap : 0 ≤ cap)

theorem bottleneckSpatialNetwork_def :
    (bottleneckSpatialNetwork cap hcap).roadEdge = {p : Fin 3 × Fin 3 | p.1 = 0 ∧ p.2 = 1} := rfl
/-- The origin connector `() → 0` in `bottleneckSpatialNetwork`. -/
theorem bottleneckSpatialNetwork_originConn :
    (((), 0) : Unit × Fin 3) ∈ (bottleneckSpatialNetwork cap hcap).originConn := rfl
/-- The road link `0 → 1` in `bottleneckSpatialNetwork`. -/
theorem bottleneckSpatialNetwork_roadEdge :
    ((0, 1) : Fin 3 × Fin 3) ∈ (bottleneckSpatialNetwork cap hcap).roadEdge := ⟨rfl, rfl⟩
/-- The junction bottleneck link `1 → 2` in `bottleneckSpatialNetwork`. -/
theorem bottleneckSpatialNetwork_junctionEdge :
    ((1, 2) : Fin 3 × Fin 3) ∈ (bottleneckSpatialNetwork cap hcap).junctionEdge := ⟨rfl, rfl⟩
/-- The destination connector `2 → ()` in `bottleneckSpatialNetwork`. -/
theorem bottleneckSpatialNetwork_destConn :
    ((2, ()) : Fin 3 × Unit) ∈ (bottleneckSpatialNetwork cap hcap).destConn := rfl
@[simp] theorem bottleneckSpatialNetwork_roadFreeTime {u v : Fin 3}
    (h : (u, v) ∈ (bottleneckSpatialNetwork cap hcap).roadEdge) :
    (bottleneckSpatialNetwork cap hcap).roadFreeTime u v h = 1 := rfl
@[simp] theorem bottleneckSpatialNetwork_junctionFreeTime {u v : Fin 3}
    (h : (u, v) ∈ (bottleneckSpatialNetwork cap hcap).junctionEdge) :
    (bottleneckSpatialNetwork cap hcap).junctionFreeTime u v h = 1 := rfl
@[simp] theorem bottleneckSpatialNetwork_originFreeTime {i : Unit} {v : Fin 3}
    (h : (i, v) ∈ (bottleneckSpatialNetwork cap hcap).originConn) :
    (bottleneckSpatialNetwork cap hcap).originFreeTime i v h = 0 := rfl
@[simp] theorem bottleneckSpatialNetwork_destFreeTime {v : Fin 3} {j : Unit}
    (h : (v, j) ∈ (bottleneckSpatialNetwork cap hcap).destConn) :
    (bottleneckSpatialNetwork cap hcap).destFreeTime v j h = 0 := rfl
@[simp] theorem bottleneckSpatialNetwork_junctionCap {u v : Fin 3}
    (h : (u, v) ∈ (bottleneckSpatialNetwork cap hcap).junctionEdge) :
    (bottleneckSpatialNetwork cap hcap).junctionCap u v h = cap := rfl

/-- Five-step walk in `bottleneckSpatialNetwork` from departure time `t_dep` into `road` reaching
node `1` at time `t_mid` and arriving at aimed time `t = 3`. -/
@[expose] def bottleneckWalk (t_dep t_mid : Fin 5) (ht_road : t_dep.val + 1 ≤ t_mid.val)
    (ht_junc : (3 : ℕ) = t_mid.val + 1) :
    TauCeti.ArrowWalk (TimeExpandedHom (bottleneckSpatialNetwork cap hcap) 5)
      (.origin ()) (.aimedDest () ⟨3, by omega⟩) :=
  (((((TauCeti.ArrowWalk.nil (TimeExpandedVertex.origin ())).cons
      (TimeExpandedHom.originToReg (N := bottleneckSpatialNetwork cap hcap) (T := 5)
        (t := t_dep) (bottleneckSpatialNetwork_originConn cap hcap))).cons
      (TimeExpandedHom.road (N := bottleneckSpatialNetwork cap hcap) (T := 5)
        (t₁ := t_dep) (t₂ := t_mid) (bottleneckSpatialNetwork_roadEdge cap hcap) ht_road)).cons
      (TimeExpandedHom.junction (N := bottleneckSpatialNetwork cap hcap) (T := 5)
        (t₁ := t_mid) (t₂ := ⟨3, by omega⟩) (bottleneckSpatialNetwork_junctionEdge cap hcap)
        ht_junc)).cons
      (TimeExpandedHom.regToArrival (N := bottleneckSpatialNetwork cap hcap) (T := 5)
        (t₁ := ⟨3, by omega⟩) (t₂ := ⟨3, by omega⟩) (bottleneckSpatialNetwork_destConn cap hcap)
        rfl)).cons
      (TimeExpandedHom.arrivalToAimed () ⟨3, by omega⟩ ⟨3, by omega⟩)

/-- Travel-plus-arrival cost of any five-step walk constructed via `bottleneckWalk`. -/
theorem walkCost_bottleneckWalk (arrivalCost : Unit → Fin 5 → Fin 5 → ℝ)
    (t_dep t_mid : Fin 5) (ht_road : t_dep.val + 1 ≤ t_mid.val)
    (ht_junc : (3 : ℕ) = t_mid.val + 1) :
    TauCeti.walkCost (timeExpandedCost (bottleneckSpatialNetwork cap hcap) 5 arrivalCost)
      (bottleneckWalk cap hcap t_dep t_mid ht_road ht_junc) =
      (3 - (t_dep.val : ℝ)) + arrivalCost () ⟨3, by omega⟩ ⟨3, by omega⟩ := by
  have hcost := walkCost_origin_to_aimedDest arrivalCost (t_aim := ⟨3, by omega⟩)
    (bottleneckSpatialNetwork_originConn cap hcap) (bottleneckSpatialNetwork_destConn cap hcap)
    (show (⟨3, by omega⟩ : Fin 5).val = (⟨3, by omega⟩ : Fin 5).val +
      (bottleneckSpatialNetwork cap hcap).destFreeTime 2 () _ by rfl)
    (((TauCeti.ArrowWalk.nil (.regular 0 t_dep)).cons
      (TimeExpandedHom.road (N := bottleneckSpatialNetwork cap hcap) (T := 5)
        (t₁ := t_dep) (t₂ := t_mid) (bottleneckSpatialNetwork_roadEdge cap hcap) ht_road)).cons
      (TimeExpandedHom.junction (N := bottleneckSpatialNetwork cap hcap) (T := 5)
        (t₁ := t_mid) (t₂ := ⟨3, by omega⟩) (bottleneckSpatialNetwork_junctionEdge cap hcap)
        ht_junc))
  rw [bottleneckSpatialNetwork_originFreeTime, Nat.cast_zero, zero_add] at hcost
  exact hcost

/-- Free-flow path in `bottleneckSpatialNetwork` over `T = 5` steps: departs at `t = 1`, crosses
road `0 → 1` in 1 step (no queue wait), crosses bottleneck `1 → 2` in 1 step, and arrives on time
at `t = 3`. -/
@[expose] def bottleneckFreeFlowPath :
    TauCeti.SimplePath (TimeExpandedHom (bottleneckSpatialNetwork cap hcap) 5)
      (.origin ()) (.aimedDest () ⟨3, by omega⟩) :=
  ⟨bottleneckWalk cap hcap ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_refl 2) rfl,
    isPath_of_arrowWalk_timeExpandedHom (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) _⟩
theorem bottleneckFreeFlowPath_def :
    bottleneckFreeFlowPath cap hcap =
      ⟨bottleneckWalk cap hcap ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_refl 2) rfl,
        isPath_of_arrowWalk_timeExpandedHom (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) _⟩ := rfl
@[simp] theorem bottleneckFreeFlowPath_val :
    (bottleneckFreeFlowPath cap hcap).1 =
      bottleneckWalk cap hcap ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_refl 2) rfl := rfl

/-- Queued path in `bottleneckSpatialNetwork` over `T = 5` steps: departs early at `t = 0`, waits
1 time step in the point queue on road `0 → 1` (`0 → 2`), crosses bottleneck `1 → 2` (`2 → 3`),
and arrives on time at `t = 3`. -/
@[expose] def bottleneckQueuedPath :
    TauCeti.SimplePath (TimeExpandedHom (bottleneckSpatialNetwork cap hcap) 5)
      (.origin ()) (.aimedDest () ⟨3, by omega⟩) :=
  ⟨bottleneckWalk cap hcap ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1) rfl,
    isPath_of_arrowWalk_timeExpandedHom (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) _⟩
theorem bottleneckQueuedPath_def :
    bottleneckQueuedPath cap hcap =
      ⟨bottleneckWalk cap hcap ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1) rfl,
        isPath_of_arrowWalk_timeExpandedHom (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) _⟩ := rfl
@[simp] theorem bottleneckQueuedPath_val :
    (bottleneckQueuedPath cap hcap).1 =
      bottleneckWalk cap hcap ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1) rfl := rfl

/-- Non-vacuity witness: the discrete bottleneck time-expanded network admits a simple path from
the origin to the aimed arrival node `((), 3)`. -/
theorem nonempty_simplePath_bottleneckSpatialNetwork :
    Nonempty (TauCeti.SimplePath (TimeExpandedHom (bottleneckSpatialNetwork cap hcap) 5)
      (.origin ()) (.aimedDest () ⟨3, by omega⟩)) :=
  ⟨bottleneckFreeFlowPath cap hcap⟩

/-- Exact travel-plus-arrival cost of the free-flow bottleneck path (`2 + arrivalCost`). -/
theorem walkCost_bottleneckFreeFlowPath (arrivalCost : Unit → Fin 5 → Fin 5 → ℝ) :
    TauCeti.walkCost (timeExpandedCost (bottleneckSpatialNetwork cap hcap) 5 arrivalCost)
      (bottleneckFreeFlowPath cap hcap).1 =
      2 + arrivalCost () ⟨3, by omega⟩ ⟨3, by omega⟩ := by
  rw [bottleneckFreeFlowPath_val, walkCost_bottleneckWalk]; norm_num

/-- Exact travel-plus-arrival cost of the queued bottleneck path (`3 + arrivalCost`, reflecting
`1` unit of point-queue waiting time beyond the free-flow travel time `2`). -/
theorem walkCost_bottleneckQueuedPath (arrivalCost : Unit → Fin 5 → Fin 5 → ℝ) :
    TauCeti.walkCost (timeExpandedCost (bottleneckSpatialNetwork cap hcap) 5 arrivalCost)
      (bottleneckQueuedPath cap hcap).1 =
      3 + arrivalCost () ⟨3, by omega⟩ ⟨3, by omega⟩ := by
  rw [bottleneckQueuedPath_val, walkCost_bottleneckWalk]; norm_num

end BottleneckExamples

end Papers.arxiv_2408_17196
