module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. O. Ivanov, I. N. Mikhailov, A. A.
   Tuzhilin, "Gromov-Hausdorff Geometry of Metric Trees", arXiv:2412.18888v1,
   https://arxiv.org/abs/2412.18888. Original paper copyright (c) 2024 A. O. Ivanov,
   I. N. Mikhailov, A. A. Tuzhilin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.Geodesic
public import PaperLib.Analysis.MetricGraph.MetricTree
public import PaperLib.Geometry.Metric.GromovHausdorffCloud.HausdorffGeodesic
public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Segment-Glued Metric Trees, Properness Criteria, and Intrinsic Neighborhood Connectedness
Formalizes the topological-graph and metric-tree foundations of Section 6 and the local-finiteness
properness analysis of Section 9 of A. O. Ivanov, I. N. Mikhailov, and A. A. Tuzhilin,
*Gromov–Hausdorff Geometry of Metric Trees* (`arXiv:2412.18888v1`), under standard Lean axioms:
1. **Segment-glued topological graphs**: `SegmentFamily`, `SegmentDisjointUnion`, `EndpointSetoid`,
   `SegmentGraph`, `segmentProj`, `graphVertices`, `graphEdge`, `graphEdges`, `toMetricGraph`,
   `segmentGraphEquivPoint`.
2. **Arbitrary and finite metric trees**: `IsEdgeAcyclic`, `IsTreeGraph`, `IsSegmentTree`,
   `IsFiniteSegmentTree`, `metricSpaceOfIsTreeGraph`, `isRealTree_of_isTreeGraph`,
   `instIsRealTreeSegmentMetricSpace`, `treeBoundary`, `segmentTreeBoundary`.
3. **Properness vs. dyadic ray**: `properSpace_of_isLocallyFinite_of_hasPosInfEdgeLen`,
   `dyadicSegmentFamily`, `dyadicEndpointSetoid`, `not_properSpace_dyadicSegmentTree`.
4. **Intrinsic neighborhood connectedness**:
   `isConnected_closedNeighborhood_image_of_isLengthSpace`, open/closed-ball/geodesic variants,
   `not_isConnected_subspace_closedNeighborhood_witness`.
## Main declarations
- `Papers.arxiv_2412_18888.SegmentFamily`, `Papers.arxiv_2412_18888.EndpointSetoid`,
  `Papers.arxiv_2412_18888.SegmentGraph`, `Papers.arxiv_2412_18888.toMetricGraph`,
  `Papers.arxiv_2412_18888.segmentGraphEquivPoint`, `Papers.arxiv_2412_18888.SegmentMetricSpace`
- `Papers.arxiv_2412_18888.IsEdgeAcyclic`, `Papers.arxiv_2412_18888.IsTreeGraph`,
  `Papers.arxiv_2412_18888.IsSegmentTree`, `Papers.arxiv_2412_18888.IsFiniteSegmentTree`,
  `Papers.arxiv_2412_18888.isRealTree_of_isTreeGraph`, `Papers.arxiv_2412_18888.treeBoundary`,
  `Papers.arxiv_2412_18888.instIsRealTreeSegmentMetricSpace`,
  `Papers.arxiv_2412_18888.segmentTreeBoundary`
- `Papers.arxiv_2412_18888.properSpace_of_isLocallyFinite_of_hasPosInfEdgeLen`,
  `Papers.arxiv_2412_18888.dyadicSegmentFamily`,
  `Papers.arxiv_2412_18888.not_properSpace_dyadicSegmentTree`
- `Papers.arxiv_2412_18888.isConnected_closedNeighborhood_image_of_isLengthSpace`,
  `Papers.arxiv_2412_18888.isConnected_closedNeighborhood_image_of_isGeodesicSpace`,
  `Papers.arxiv_2412_18888.not_isConnected_subspace_closedNeighborhood_witness`

## Source correspondence
- Section 6 (`main.tex`, lines 433–435): `SegmentFamily`, `EndpointSetoid`, `SegmentGraph`,
  `graphVertices`, `graphEdge`, `graphEdges`, `toMetricGraph`, `segmentGraphEquivPoint`,
  `SegmentMetricSpace`, `IsEdgeAcyclic`, `IsTreeGraph`, `IsSegmentTree`, `IsFiniteSegmentTree`,
  `isRealTree_of_isTreeGraph`, `instIsRealTreeSegmentMetricSpace`, `treeBoundary`,
  `segmentTreeBoundary`.
- Section 6, Lemma 6.2 (`\label{lem:ImageofConnected}`, `main.tex`, lines 443–445):
  `isConnected_thickening_image_of_isLengthSpace`,
  `isConnected_closedBallUnion_image_of_isLengthSpace`,
  `isConnected_closedNeighborhood_image_of_isLengthSpace`,
  `isPreconnected_closedNeighborhood_image_of_isLengthSpace`,
  `isConnected_closedNeighborhood_image_of_distortion_lt`,
  `isConnected_closedNeighborhood_image_of_isGeodesicSpace`,
  `not_isConnected_subspace_closedNeighborhood_witness`.
- Section 9, Corollary 9.4 proof (`\label{cor:infinitetreecloud}`, `main.tex`, line 584):
  `properSpace_of_isLocallyFinite_of_hasPosInfEdgeLen`,
  `properSpace_segmentMetricSpace_of_isLocallyFinite_of_hasPosInfEdgeLen`,
  `dyadicSegmentFamily`, `dyadicEndpointSetoid`, `not_properSpace_dyadicSegmentTree`.
-/
public section
universe u₁ u₂ u₃
open Set Metric
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2412_18888

/-! ### 1. Segment Families, Endpoint Gluing, and Quotient Topological Graphs -/
/-- Family $\{[a_\alpha, b_\alpha]\}_{\alpha \in I}$ of nondegenerate compact real intervals. -/
@[ext] structure SegmentFamily (I : Type*) where
  /-- Left endpoint $a_\alpha$. -/
  left : I → ℝ
  /-- Right endpoint $b_\alpha$. -/
  right : I → ℝ
  /-- Strict nondegeneracy $a_\alpha < b_\alpha$. -/
  left_lt_right : ∀ α : I, left α < right α
section SegmentFamilyAPI
variable {I : Type*} (S : SegmentFamily I)
/-- Length $b_\alpha - a_\alpha > 0$ of segment $\alpha$ in `S`. -/
def SegmentFamily.segLen (α : I) : ℝ := S.right α - S.left α
theorem SegmentFamily.segLen_def (α : I) : S.segLen α = S.right α - S.left α := by rfl
theorem SegmentFamily.segLen_pos (α : I) : 0 < S.segLen α := sub_pos.mpr (S.left_lt_right α)
theorem SegmentFamily.segLen_nonneg (α : I) : 0 ≤ S.segLen α := (S.segLen_pos α).le
/-- Compact interval $e_\alpha = [a_\alpha, b_\alpha] \subseteq \mathbb{R}$. -/
def SegmentFamily.segmentSet (α : I) : Set ℝ := Set.Icc (S.left α) (S.right α)
theorem SegmentFamily.segmentSet_def (α : I) :
    S.segmentSet α = Set.Icc (S.left α) (S.right α) := by rfl
/-- Disjoint union $\mathcal{E} = \bigsqcup_{\alpha \in I} [a_\alpha, b_\alpha]$. -/
abbrev SegmentDisjointUnion (S : SegmentFamily I) : Type _ :=
  Σ α : I, Set.Icc (S.left α) (S.right α)
/-- Left endpoint $(\alpha, a_\alpha)$ in `SegmentDisjointUnion S`. -/
def SegmentFamily.leftEndpoint (α : I) : SegmentDisjointUnion S :=
  ⟨α, ⟨S.left α, le_rfl, (S.left_lt_right α).le⟩⟩
/-- Right endpoint $(\alpha, b_\alpha)$ in `SegmentDisjointUnion S`. -/
def SegmentFamily.rightEndpoint (α : I) : SegmentDisjointUnion S :=
  ⟨α, ⟨S.right α, (S.left_lt_right α).le, le_rfl⟩⟩
/-- Predicate identifying endpoints $t \in \{a_\alpha, b_\alpha\}$ in `SegmentDisjointUnion S`. -/
def SegmentFamily.IsSegmentEndpoint (p : SegmentDisjointUnion S) : Prop :=
  p.2.1 = S.left p.1 ∨ p.2.1 = S.right p.1
theorem SegmentFamily.isSegmentEndpoint_def (p : SegmentDisjointUnion S) :
    S.IsSegmentEndpoint p = (p.2.1 = S.left p.1 ∨ p.2.1 = S.right p.1) := by rfl
@[grind =] theorem SegmentFamily.isSegmentEndpoint_iff {p : SegmentDisjointUnion S} :
    S.IsSegmentEndpoint p ↔ p.2.1 = S.left p.1 ∨ p.2.1 = S.right p.1 := by rfl
@[simp] theorem SegmentFamily.isSegmentEndpoint_leftEndpoint (α : I) :
    S.IsSegmentEndpoint (S.leftEndpoint α) := Or.inl rfl
@[simp] theorem SegmentFamily.isSegmentEndpoint_rightEndpoint (α : I) :
    S.IsSegmentEndpoint (S.rightEndpoint α) := Or.inr rfl
theorem SegmentFamily.not_isSegmentEndpoint_iff {p : SegmentDisjointUnion S} :
    ¬ S.IsSegmentEndpoint p ↔ p.2.1 ∈ Set.Ioo (S.left p.1) (S.right p.1) := by
  rw [isSegmentEndpoint_iff, not_or, Set.mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne p.2.2.1 (Ne.symm h1), lt_of_le_of_ne p.2.2.2 h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.ne', h2.ne⟩⟩
end SegmentFamilyAPI
/-- Equivalence relation on $\bigsqcup_{\alpha \in I} [a_\alpha, b_\alpha]$ identifying only
segment endpoints. -/
@[ext] structure EndpointSetoid {I : Type*} (S : SegmentFamily I) where
  /-- Underlying equivalence relation on `SegmentDisjointUnion S`. -/
  toSetoid : Setoid (SegmentDisjointUnion S)
  /-- Distinct equivalent elements must both be segment endpoints. -/
  eq_or_endpoints : ∀ {p q : SegmentDisjointUnion S},
    toSetoid.r p q → p = q ∨ (S.IsSegmentEndpoint p ∧ S.IsSegmentEndpoint q)
section TopologicalGraph
variable {I : Type*} (S : SegmentFamily I) (rel : EndpointSetoid S)
/-- Trivial endpoint setoid performing no identifications between distinct endpoints. -/
def EndpointSetoid.bot : EndpointSetoid S := ⟨⟨Eq, eq_equivalence⟩, Or.inl⟩
theorem EndpointSetoid.eq_of_not_isSegmentEndpoint {S : SegmentFamily I} {rel : EndpointSetoid S}
    {p q : SegmentDisjointUnion S} (h : rel.toSetoid.r p q) (hp : ¬ S.IsSegmentEndpoint p) :
    p = q := (rel.eq_or_endpoints h).resolve_right fun h' ↦ hp h'.1
/-- Quotient topological graph $\mathcal{G} = (\bigsqcup_{\alpha \in I} e_\alpha) / {\sim}$. -/
abbrev SegmentGraph : Type _ := Quotient rel.toSetoid
/-- Canonical quotient projection $\pi : \mathcal{E} \to \mathcal{E} / {\sim}$. -/
def segmentProj : SegmentDisjointUnion S → SegmentGraph S rel := Quotient.mk rel.toSetoid
theorem segmentProj_def (p : SegmentDisjointUnion S) :
    segmentProj S rel p = Quotient.mk rel.toSetoid p := by rfl
theorem continuous_segmentProj : Continuous (segmentProj S rel) := continuous_quotient_mk'
@[simp, grind =] theorem segmentProj_eq_iff {p q : SegmentDisjointUnion S} :
    segmentProj S rel p = segmentProj S rel q ↔ rel.toSetoid.r p q := Quotient.eq
/-- Set of vertices of `SegmentGraph S rel`, defined as $\pi$-images of segment endpoints. -/
def graphVertices : Set (SegmentGraph S rel) := segmentProj S rel '' {p | S.IsSegmentEndpoint p}
theorem graphVertices_def :
    graphVertices S rel = segmentProj S rel '' {p | S.IsSegmentEndpoint p} := by rfl
@[simp, grind =] theorem mem_graphVertices_iff {x : SegmentGraph S rel} :
    x ∈ graphVertices S rel ↔ ∃ p, S.IsSegmentEndpoint p ∧ segmentProj S rel p = x := by rfl
/-- Vertex carrier subtype of `SegmentGraph S rel`. -/
abbrev GraphVertex : Type _ := ↥(graphVertices S rel)
/-- Closed edge $\pi(e_\alpha) \subseteq \mathcal{G}$ corresponding to index $\alpha \in I$. -/
def graphEdge (α : I) : Set (SegmentGraph S rel) :=
  Set.range fun t : Set.Icc (S.left α) (S.right α) ↦ segmentProj S rel ⟨α, t⟩
theorem graphEdge_def (α : I) :
    graphEdge S rel α =
      Set.range fun t : Set.Icc (S.left α) (S.right α) ↦ segmentProj S rel ⟨α, t⟩ := by rfl
/-- Family of all edges $\{\pi(e_\alpha) : \alpha \in I\}$ of `SegmentGraph S rel`. -/
def graphEdges : Set (Set (SegmentGraph S rel)) := Set.range (graphEdge S rel)
theorem graphEdges_def : graphEdges S rel = Set.range (graphEdge S rel) := by rfl
/-- Initial vertex $\pi(\alpha, a_\alpha)$ of segment $\alpha$ in `GraphVertex S rel`. -/
def srcGraphVertex (α : I) : GraphVertex S rel :=
  ⟨segmentProj S rel (S.leftEndpoint α), S.leftEndpoint α, S.isSegmentEndpoint_leftEndpoint α, rfl⟩
/-- Terminal vertex $\pi(\alpha, b_\alpha)$ of segment $\alpha$ in `GraphVertex S rel`. -/
def tgtGraphVertex (α : I) : GraphVertex S rel :=
  ⟨segmentProj S rel (S.rightEndpoint α), S.rightEndpoint α,
    S.isSegmentEndpoint_rightEndpoint α, rfl⟩
/-- Rayless `MetricGraph` canonically associated to `(S, rel)`. -/
noncomputable def toMetricGraph : MetricGraph (GraphVertex S rel) I Empty :=
  MetricGraph.ofEdgeLen (srcGraphVertex S rel) (tgtGraphVertex S rel) S.segLen S.segLen_pos
    Empty.elim
theorem toMetricGraph_def :
    toMetricGraph S rel =
      MetricGraph.ofEdgeLen (srcGraphVertex S rel) (tgtGraphVertex S rel) S.segLen S.segLen_pos
        Empty.elim := by rfl
@[simp, grind =] theorem toMetricGraph_src (α : I) :
    (toMetricGraph S rel).src α = srcGraphVertex S rel α := by rfl
@[simp, grind =] theorem toMetricGraph_tgt (α : I) :
    (toMetricGraph S rel).tgt α = tgtGraphVertex S rel α := by rfl
@[simp, grind =] theorem toMetricGraph_edgeLen (α : I) :
    (toMetricGraph S rel).edgeLen α = S.segLen α := by rfl
private noncomputable def disjointUnionToPoint (p : SegmentDisjointUnion S) :
    (toMetricGraph S rel).Point := by
  classical
  exact if hp : S.IsSegmentEndpoint p then .vertex ⟨segmentProj S rel p, p, hp, rfl⟩
    else .edge p.1 ⟨p.2.1 - S.left p.1, sub_pos.mpr (S.not_isSegmentEndpoint_iff.mp hp).1, by
      rw [toMetricGraph_edgeLen, S.segLen_def]
      exact sub_lt_sub_right (S.not_isSegmentEndpoint_iff.mp hp).2 _⟩
private noncomputable def pointToSegmentGraph :
    (toMetricGraph S rel).Point → SegmentGraph S rel
  | .vertex v => v.1
  | .edge α s => segmentProj S rel ⟨α, ⟨S.left α + s.1, by linarith [s.2.1], by
      have hs : s.1 < S.right α - S.left α := by
        simpa [toMetricGraph_edgeLen, S.segLen_def] using s.2.2
      linarith⟩⟩
  | .ray r _ => Empty.elim r
/-- Canonical bijection between `SegmentGraph S rel` and `(toMetricGraph S rel).Point`. -/
noncomputable def segmentGraphEquivPoint :
    SegmentGraph S rel ≃ (toMetricGraph S rel).Point where
  toFun := Quotient.lift (disjointUnionToPoint S rel) fun _ _ hpq ↦ by
    classical
    rcases rel.eq_or_endpoints hpq with rfl | ⟨hp, hq⟩
    · rfl
    · simp only [disjointUnionToPoint, hp, hq, ↓reduceDIte, MetricGraph.Point.vertex.injEq]
      exact Subtype.ext (Quotient.sound hpq)
  invFun := pointToSegmentGraph S rel
  left_inv := Quotient.ind fun p ↦ by
    classical
    change pointToSegmentGraph S rel (disjointUnionToPoint S rel p) = segmentProj S rel p
    dsimp only [disjointUnionToPoint]; split_ifs with hp
    · rfl
    · dsimp only [pointToSegmentGraph]; congr 1; rcases p with ⟨α, ⟨t, ht⟩⟩; ext <;> simp
  right_inv x := by
    classical
    cases x with
    | vertex v =>
      rcases v with ⟨_, p, hp, rfl⟩
      have hp' : S.IsSegmentEndpoint p := hp
      change disjointUnionToPoint S rel p = _
      dsimp only [disjointUnionToPoint]; split_ifs; rfl
    | edge α s =>
      have hs : s.1 < S.right α - S.left α := by
        simpa [toMetricGraph_edgeLen, S.segLen_def] using s.2.2
      let p : SegmentDisjointUnion S := ⟨α, ⟨S.left α + s.1, by linarith [s.2.1], by linarith⟩⟩
      have hp : ¬ S.IsSegmentEndpoint p := S.not_isSegmentEndpoint_iff.mpr
        ⟨by dsimp [p]; linarith [s.2.1], by dsimp [p]; linarith⟩
      change disjointUnionToPoint S rel p = _
      dsimp only [disjointUnionToPoint]; split_ifs; congr 1; ext; simp [p]
    | ray r _ => exact Empty.elim r
@[simp, grind =] theorem segmentGraphEquivPoint_symm_vertex (v : GraphVertex S rel) :
    (segmentGraphEquivPoint S rel).symm (.vertex v) = v.1 := by rfl
theorem segmentGraphEquivPoint_segmentProj (α : I) (t : Set.Icc (S.left α) (S.right α)) :
    segmentGraphEquivPoint S rel (segmentProj S rel ⟨α, t⟩) =
      (toMetricGraph S rel).edgeMap α (t.1 - S.left α) := by
  classical
  change disjointUnionToPoint S rel ⟨α, t⟩ = _
  dsimp only [disjointUnionToPoint]; split_ifs with hp
  · rcases S.isSegmentEndpoint_iff.mp hp with hleft | hright
    · dsimp only at hleft; rw [hleft, sub_self, (toMetricGraph S rel).edgeMap_zero]; congr 1; ext
      exact congrArg (segmentProj S rel) (by ext <;> simp [SegmentFamily.leftEndpoint, hleft])
    · dsimp only at hright; rw [hright, ← S.segLen_def α, ← toMetricGraph_edgeLen S rel α,
        (toMetricGraph S rel).edgeMap_edgeLen]; congr 1; ext
      exact congrArg (segmentProj S rel) (by ext <;> simp [SegmentFamily.rightEndpoint, hright])
  · have hIoo : t.1 ∈ Set.Ioo (S.left α) (S.right α) := S.not_isSegmentEndpoint_iff.mp hp
    have hsub : t.1 - S.left α ∈ Set.Ioo 0 ((toMetricGraph S rel).edgeLen α) := by
      rw [toMetricGraph_edgeLen, S.segLen_def]
      exact ⟨sub_pos.mpr hIoo.1, sub_lt_sub_right hIoo.2 _⟩
    rw [(toMetricGraph S rel).edgeMap_of_mem_Ioo α hsub]
theorem image_segmentGraphEquivPoint_graphVertices :
    segmentGraphEquivPoint S rel '' graphVertices S rel = (toMetricGraph S rel).vertexSet := by
  ext y; refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, h ▸ ((segmentGraphEquivPoint S rel).apply_symm_apply
    (.vertex ⟨x, hx⟩)).symm⟩, fun ⟨v, h⟩ ↦ ⟨v.1, v.2, h ▸
      (segmentGraphEquivPoint S rel).apply_symm_apply (.vertex v)⟩⟩
theorem image_segmentGraphEquivPoint_graphEdge (α : I) :
    segmentGraphEquivPoint S rel '' graphEdge S rel α =
      (toMetricGraph S rel).closedEdgeSet α := by
  ext y
  simp only [graphEdge_def, Set.mem_image, Set.mem_range, exists_exists_eq_and,
    MetricGraph.mem_closedEdgeSet_iff, toMetricGraph_edgeLen]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.1 - S.left α, ⟨sub_nonneg.mpr t.2.1, sub_le_sub_right t.2.2 _⟩,
      by rwa [← segmentGraphEquivPoint_segmentProj]⟩,
    fun ⟨u, hu, hy⟩ ↦ ⟨⟨S.left α + u, ⟨by linarith [hu.1], by linarith [hu.2, S.segLen_def α]⟩⟩,
      by rw [segmentGraphEquivPoint_segmentProj]; simpa using hy⟩⟩
theorem continuous_segmentGraphEquivPoint [Fact (toMetricGraph S rel).IsPreconnected] :
    Continuous (segmentGraphEquivPoint S rel) := by
  refine continuous_coinduced_dom.mpr (continuous_sigma_iff.mpr fun α ↦ ?_)
  have heq : ((segmentGraphEquivPoint S rel ∘ segmentProj S rel) ∘ fun t ↦ ⟨α, t⟩) =
      fun t : Set.Icc (S.left α) (S.right α) ↦ (toMetricGraph S rel).edgeMap α (t.1 - S.left α) :=
    funext (segmentGraphEquivPoint_segmentProj S rel α)
  change Continuous ((segmentGraphEquivPoint S rel ∘ segmentProj S rel) ∘ fun t ↦ ⟨α, t⟩)
  rw [heq]
  exact ((toMetricGraph S rel).continuous_edgeMap α).comp
    (continuous_subtype_val.sub continuous_const)
end TopologicalGraph

/-! ### 2. Arbitrary (Possibly Infinite) Metric Trees and $\mathbb{R}$-Tree Structure -/
/-- A metric multigraph is *edge-acyclic* if it admits no nontrivial edge-simple closed walk. -/
def IsEdgeAcyclic {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) : Prop :=
  ∀ u : V, ∀ p : G.Walk u u, p.edges.Nodup → p = .nil u
theorem isEdgeAcyclic_def {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) :
    IsEdgeAcyclic G = ∀ u : V, ∀ p : G.Walk u u, p.edges.Nodup → p = .nil u := by rfl
@[simp, grind =] theorem isEdgeAcyclic_iff {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} :
    IsEdgeAcyclic G ↔ ∀ u : V, ∀ p : G.Walk u u, p.edges.Nodup → p = .nil u := by rfl
/-- An arbitrary (possibly infinite) *tree metric graph* is connected, rayless, and edge-acyclic. -/
def IsTreeGraph {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) : Prop :=
  G.IsConnected ∧ IsEmpty Ray ∧ IsEdgeAcyclic G
theorem isTreeGraph_def {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) :
    IsTreeGraph G = (G.IsConnected ∧ IsEmpty Ray ∧ IsEdgeAcyclic G) := by rfl
@[simp, grind =] theorem isTreeGraph_iff {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} :
    IsTreeGraph G ↔ G.IsConnected ∧ IsEmpty Ray ∧ IsEdgeAcyclic G := by rfl
theorem IsEdgeAcyclic.src_ne_tgt {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (hA : IsEdgeAcyclic G) (e : BEdge) : G.src e ≠ G.tgt e := fun heq ↦ by
  cases hA (G.src e) (.consFwd e rfl heq.symm (.nil _)) (List.nodup_singleton e)
private lemma walk_exists_suffix_edges {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v w : V} (p : G.Walk w v) (hu : u ∈ p.support) :
    ∃ s : G.Walk u v, s.support <:+ p.support ∧ s.edges <:+ p.edges := by
  induction p with
  | nil _ =>
    rcases List.mem_singleton.mp hu with rfl; exact ⟨.nil u, List.suffix_rfl, List.suffix_rfl⟩
  | consFwd e hs ht q ih =>
    rcases List.mem_cons.mp hu with rfl | hq
    · exact ⟨.consFwd e hs ht q, List.suffix_rfl, List.suffix_rfl⟩
    · obtain ⟨s, h1, h2⟩ := ih hq
      exact ⟨s, h1.trans (List.suffix_cons _ _), h2.trans (List.suffix_cons _ _)⟩
  | consBwd e ht hs q ih =>
    rcases List.mem_cons.mp hu with rfl | hq
    · exact ⟨.consBwd e ht hs q, List.suffix_rfl, List.suffix_rfl⟩
    · obtain ⟨s, h1, h2⟩ := ih hq
      exact ⟨s, h1.trans (List.suffix_cons _ _), h2.trans (List.suffix_cons _ _)⟩
private lemma simplify_step_edges {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {a b v : V} (e : BEdge) (step : G.Walk b v → G.Walk a v)
    (hsup : ∀ q, (step q).support = a :: q.support)
    (hedg : ∀ q, (step q).edges = e :: q.edges) (r : G.Walk b v)
    (ih : ∃ r' : G.Walk b v, r'.IsSimple ∧ ∀ e' ∈ r'.edges, e' ∈ r.edges) :
    ∃ q : G.Walk a v, q.IsSimple ∧ ∀ e' ∈ q.edges, e' ∈ e :: r.edges := by
  obtain ⟨r', hr', hsub⟩ := ih
  by_cases ha : a ∈ r'.support
  · obtain ⟨s, hsuf_sup, hsuf_edg⟩ := walk_exists_suffix_edges r' ha
    exact ⟨s, hr'.sublist hsuf_sup.sublist,
      fun e' he' ↦ List.mem_cons_of_mem _ (hsub e' (hsuf_edg.sublist.subset he'))⟩
  · have hsimp : (step r').IsSimple := by
      rw [MetricGraph.Walk.isSimple_iff, hsup]; exact List.nodup_cons.mpr ⟨ha, hr'⟩
    refine ⟨step r', hsimp, fun e' he' ↦ ?_⟩
    rw [hedg] at he'
    exact (List.mem_cons.mp he').elim (· ▸ List.mem_cons_self)
      fun h ↦ List.mem_cons_of_mem _ (hsub e' h)
private lemma exists_simple_walk_edges_subset {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} {u v : V} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsSimple ∧ ∀ e ∈ q.edges, e ∈ p.edges := by
  induction p with
  | nil z => exact ⟨.nil z, List.nodup_singleton z, fun _ h ↦ h⟩
  | consFwd e hs ht r ih =>
    exact simplify_step_edges e (.consFwd e hs ht) (fun _ ↦ rfl) (fun _ ↦ rfl) r ih
  | consBwd e ht hs r ih =>
    exact simplify_step_edges e (.consBwd e ht hs) (fun _ ↦ rfl) (fun _ ↦ rfl) r ih
private lemma toChain_eq_zero_of_notMem_edges {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v : V} (p : G.Walk u v) {e : BEdge} (he : e ∉ p.edges) : p.toChain e = 0 := by
  induction p with
  | nil _ => rfl
  | consFwd _ _ _ q ih | consBwd _ _ _ q ih =>
    rw [MetricGraph.Walk.edges_def, List.mem_cons, not_or] at he
    simp [ih he.2, MetricGraph.singleChain_of_ne he.1]
private lemma walk_edges_subset_of_inEdgeSet {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {T : Finset BEdge} : ∀ {a b : V} (p : G.Walk a b), p.InEdgeSet T → ∀ e ∈ p.edges, e ∈ T
  | _, _, .nil _, _, _, h => by simp at h
  | _, _, .consFwd _ _ _ q, hp, e, he | _, _, .consBwd _ _ _ q, hp, e, he =>
    (List.mem_cons.mp he).elim (· ▸ hp.1) (walk_edges_subset_of_inEdgeSet q hp.2 e)
/-- Equivalence between `MetricGraph.IsMetricTree` and `IsTreeGraph` with `Finite BEdge`. -/
theorem isMetricTree_iff_isTreeGraph_and_finite {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) : G.IsMetricTree ↔ IsTreeGraph G ∧ Finite BEdge := by
  refine ⟨fun hT ↦ ⟨⟨hT.isConnected, hT.isEmpty_ray, fun u p hp ↦ ?_⟩, hT.finite_bEdge⟩,
    fun ⟨⟨hConn, hRay, hAcyc⟩, _⟩ ↦ ?_⟩
  · have := hT.finite_bEdge; cases nonempty_fintype BEdge
    cases p with
    | nil _ => rfl
    | consFwd e hs ht q =>
      rw [MetricGraph.Walk.edges_consFwd, List.nodup_cons] at hp
      have hmem := MetricGraph.Walk.toChain_mem_cycleSpace (.consFwd e hs ht q)
      rw [hT.cycleSpace_eq_bot, Submodule.mem_bot] at hmem
      have hval := congrFun hmem e; simp [toChain_eq_zero_of_notMem_edges q hp.1] at hval
    | consBwd e ht hs q =>
      rw [MetricGraph.Walk.edges_consBwd, List.nodup_cons] at hp
      have hmem := MetricGraph.Walk.toChain_mem_cycleSpace (.consBwd e ht hs q)
      rw [hT.cycleSpace_eq_bot, Submodule.mem_bot] at hmem
      have hval := congrFun hmem e; simp [toChain_eq_zero_of_notMem_edges q hp.1] at hval
  · have : Finite V := hConn.finite_of_finite_edges
    cases nonempty_fintype V; cases nonempty_fintype BEdge
    obtain ⟨T, hT⟩ := G.exists_isSpanningTree hConn
    have hTall : T = Finset.univ := Finset.eq_univ_iff_forall.mpr fun e₀ ↦ by
      by_contra he₀; obtain ⟨p, hp⟩ := hT.exists_walk (G.src e₀) (G.tgt e₀)
      obtain ⟨q, hq_simp, hq_sub⟩ := exists_simple_walk_edges_subset p
      cases hAcyc (G.tgt e₀) (.consBwd e₀ rfl rfl q) (List.nodup_cons.mpr
        ⟨fun h ↦ he₀ (walk_edges_subset_of_inEdgeSet p hp e₀ (hq_sub e₀ h)), hq_simp.edges_nodup⟩)
    exact (MetricGraph.isMetricTree_iff_univ_isSpanningTree G).mpr ⟨hRay, hTall ▸ hT⟩
section BridgePotentialAndMetricSpace
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
private def bridgeSide (G : MetricGraph V BEdge Ray) (e₀ : BEdge) : Set V :=
  {w : V | ∃ q : G.Walk (G.src e₀) w, e₀ ∉ q.edges}
private lemma src_mem_bridgeSide (e₀ : BEdge) : G.src e₀ ∈ bridgeSide G e₀ := ⟨.nil _, by simp⟩
private lemma tgt_notMem_bridgeSide (hA : IsEdgeAcyclic G) (e₀ : BEdge) :
    G.tgt e₀ ∉ bridgeSide G e₀ := by
  rintro ⟨q, hq⟩; obtain ⟨q₀, hq₀, hsub⟩ := exists_simple_walk_edges_subset q
  cases hA (G.tgt e₀) (.consBwd e₀ rfl rfl q₀)
    (List.nodup_cons.mpr ⟨fun h ↦ hq (hsub e₀ h), hq₀.edges_nodup⟩)
private lemma bridgeSide_step_iff {e₀ e : BEdge} (hne : e ≠ e₀) :
    G.src e ∈ bridgeSide G e₀ ↔ G.tgt e ∈ bridgeSide G e₀ :=
  ⟨fun ⟨q, hq⟩ ↦ ⟨q.append (.consFwd e rfl rfl (.nil _)), by simp [hq, hne.symm]⟩,
   fun ⟨q, hq⟩ ↦ ⟨q.append (.consBwd e rfl rfl (.nil _)), by simp [hq, hne.symm]⟩⟩
private lemma bridgeSide_walk_iff {e₀ : BEdge} {a b : V} (p : G.Walk a b) (hp : e₀ ∉ p.edges) :
    a ∈ bridgeSide G e₀ ↔ b ∈ bridgeSide G e₀ := by
  induction p with
  | nil _ => rfl
  | consFwd e hs ht q ih =>
    rw [MetricGraph.Walk.edges_consFwd, List.mem_cons, not_or] at hp
    rw [← hs, bridgeSide_step_iff (Ne.symm hp.1), ht, ih hp.2]
  | consBwd e ht hs q ih =>
    rw [MetricGraph.Walk.edges_consBwd, List.mem_cons, not_or] at hp
    rw [← ht, ← bridgeSide_step_iff (Ne.symm hp.1), hs, ih hp.2]
private noncomputable def bridgePotential (G : MetricGraph V BEdge Ray) [IsEmpty Ray]
    (e₀ : BEdge) : G.Point → ℝ := by
  classical
  exact G.mkFun (fun w ↦ if w ∈ bridgeSide G e₀ then 0 else G.edgeLen e₀)
    (fun e t ↦ if e = e₀ then t else if G.src e ∈ bridgeSide G e₀ then 0 else G.edgeLen e₀)
    (fun r _ ↦ IsEmpty.elim inferInstance r)
private lemma abs_bridgePotential_sub_le_dist [Fact G.IsPreconnected] [IsEmpty Ray]
    (hA : IsEdgeAcyclic G) (e₀ : BEdge) (x y : G.Point) :
    |bridgePotential G e₀ y - bridgePotential G e₀ x| ≤ dist x y := by
  classical
  let fV : V → ℝ := fun w ↦ if w ∈ bridgeSide G e₀ then 0 else G.edgeLen e₀
  let fE : BEdge → ℝ → ℝ := fun e t ↦ if e = e₀ then t else fV (G.src e)
  let fR : Ray → ℝ → ℝ := fun r _ ↦ IsEmpty.elim inferInstance r
  have hE0 : ∀ e, fE e 0 = fV (G.src e) := fun e ↦ by
    by_cases h : e = e₀
    · subst h; simp [fE, fV, src_mem_bridgeSide]
    · simp [fE, h]
  have hEl : ∀ e, fE e (G.edgeLen e) = fV (G.tgt e) := fun e ↦ by
    by_cases h : e = e₀
    · subst h; simp [fE, fV, tgt_notMem_bridgeSide hA e]
    · simp only [fE, fV, h, ↓reduceIte]; rw [bridgeSide_step_iff h]
  refine G.abs_sub_le_dist_of_edge_ray_lipschitz (f := G.mkFun fV fE fR)
    (fun e s hs t ht ↦ ?_) (fun r ↦ IsEmpty.elim inferInstance r) x y
  rw [G.mkFun_edgeMap fV fE fR e (hE0 e) (hEl e) hs,
    G.mkFun_edgeMap fV fE fR e (hE0 e) (hEl e) ht]
  by_cases h : e = e₀ <;> simp [fE, h]
/-- On any walk-preconnected, rayless, edge-acyclic metric multigraph, every bounded edge embeds
isometrically: $\mathrm{dist}(\iota_e(s), \iota_e(t)) = |t - s|$ for $s, t \in [0, \ell_e]$. -/
theorem dist_edgeMap_eq_abs_sub_of_isEdgeAcyclic (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] [IsEmpty Ray] (hA : IsEdgeAcyclic G) (e : BEdge) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (G.edgeLen e)) (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    dist (G.edgeMap e s) (G.edgeMap e t) = |t - s| := by
  refine le_antisymm (G.dist_edgeMap_le e s t) ?_
  classical
  let fV : V → ℝ := fun w ↦ if w ∈ bridgeSide G e then 0 else G.edgeLen e
  let fE : BEdge → ℝ → ℝ := fun e' u ↦ if e' = e then u else fV (G.src e')
  let fR : Ray → ℝ → ℝ := fun r _ ↦ IsEmpty.elim inferInstance r
  have h0 : fE e 0 = fV (G.src e) := by simp [fE, fV, src_mem_bridgeSide]
  have hl : fE e (G.edgeLen e) = fV (G.tgt e) := by simp [fE, fV, tgt_notMem_bridgeSide hA e]
  have hb := abs_bridgePotential_sub_le_dist hA e (G.edgeMap e s) (G.edgeMap e t)
  change |G.mkFun fV fE fR (G.edgeMap e t) - G.mkFun fV fE fR (G.edgeMap e s)| ≤ _ at hb
  rwa [G.mkFun_edgeMap fV fE fR e h0 hl hs, G.mkFun_edgeMap fV fE fR e h0 hl ht,
    show fE e t = t by simp [fE], show fE e s = s by simp [fE]] at hb
/-- On any walk-preconnected, rayless, edge-acyclic metric multigraph, zero shortest-path distance
implies point equality, without requiring positive infimal edge length. -/
theorem eq_of_dist_eq_zero_of_isEdgeAcyclic (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] [IsEmpty Ray] (hA : IsEdgeAcyclic G) {x y : G.Point}
    (hxy : dist x y = 0) : x = y := by
  cases x with
  | ray r _ => exact IsEmpty.elim inferInstance r
  | edge e s =>
    by_cases hy : y ∈ G.openEdgeSet e
    · rcases hy with ⟨t, rfl⟩
      have h := dist_edgeMap_eq_abs_sub_of_isEdgeAcyclic G hA e
        ⟨s.2.1.le, s.2.2.le⟩ ⟨t.2.1.le, t.2.2.le⟩
      rw [G.edgeMap_coe_Ioo e s, G.edgeMap_coe_Ioo e t, hxy] at h
      exact congrArg (MetricGraph.Point.edge e)
        (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h.symm)).symm)
    · linarith [G.min_le_dist_edge_of_notMem_openEdgeSet e s hy, lt_min s.2.1 (sub_pos.mpr s.2.2)]
  | vertex u =>
    cases y with
    | ray r _ => exact IsEmpty.elim inferInstance r
    | edge e t =>
      have hu := Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e)
        (G.vertex_mem_vertexSet u)
      have hle := G.min_le_dist_edge_of_notMem_openEdgeSet e t hu
      rw [dist_comm, hxy] at hle; linarith [lt_min t.2.1 (sub_pos.mpr t.2.2)]
    | vertex v =>
      by_contra hne
      obtain ⟨p⟩ := (Fact.out : G.IsPreconnected) u v
      obtain ⟨q, hq, -⟩ := exists_simple_walk_edges_subset p
      cases q with
      | nil _ => exact hne rfl
      | consFwd e₀ hs ht r =>
        have hv_not : v ∉ bridgeSide G e₀ :=
          (bridgeSide_walk_iff r (List.nodup_cons.mp hq.edges_nodup).1).not.mp
            (ht ▸ tgt_notMem_bridgeSide hA e₀)
        have hb := abs_bridgePotential_sub_le_dist hA e₀ (.vertex u) (.vertex v)
        have hu_val : bridgePotential G e₀ (.vertex u) = 0 := by
          classical simp [bridgePotential, ← hs, src_mem_bridgeSide]
        have hv_val : bridgePotential G e₀ (.vertex v) = G.edgeLen e₀ := by
          classical simp [bridgePotential, hv_not]
        rw [hu_val, hv_val, sub_zero, abs_of_pos (G.edgeLen_pos e₀), hxy] at hb
        linarith [G.edgeLen_pos e₀]
      | consBwd e₀ ht hs r =>
        have hv_mem : v ∈ bridgeSide G e₀ :=
          (bridgeSide_walk_iff r (List.nodup_cons.mp hq.edges_nodup).1).mp
            (hs ▸ src_mem_bridgeSide e₀)
        have hb := abs_bridgePotential_sub_le_dist hA e₀ (.vertex u) (.vertex v)
        have hu_val : bridgePotential G e₀ (.vertex u) = G.edgeLen e₀ := by
          classical simp [bridgePotential, ← ht, tgt_notMem_bridgeSide hA e₀]
        have hv_val : bridgePotential G e₀ (.vertex v) = 0 := by
          classical simp [bridgePotential, hv_mem]
        rw [hu_val, hv_val, zero_sub, abs_neg, abs_of_pos (G.edgeLen_pos e₀), hxy] at hb
        linarith [G.edgeLen_pos e₀]
/-- Shortest-path `MetricSpace` structure on `G.Point` for an arbitrary (possibly infinite)
metric tree `IsTreeGraph G`, without requiring `HasPosInfEdgeLen`. -/
@[instance_reducible]
noncomputable def metricSpaceOfIsTreeGraph {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] (hT : IsTreeGraph G) : MetricSpace G.Point := by
  have _ : IsEmpty Ray := hT.2.1
  exact { toPseudoMetricSpace := G.instPseudoMetricSpacePoint
          eq_of_dist_eq_zero := eq_of_dist_eq_zero_of_isEdgeAcyclic G hT.2.2 }
end BridgePotentialAndMetricSpace
section FiniteSubtreeRetractionAndRealTree
private def pointEdgeOption {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} :
    G.Point → Option BEdge
  | .edge e _ => some e | _ => none
private lemma walk_lift_to_sub {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {E : Finset BEdge} {V_E : Set V} {G₀ : MetricGraph ↥V_E ↥E Empty}
    (hsrc : ∀ e ∈ E, G.src e ∈ V_E) (htgt : ∀ e ∈ E, G.tgt e ∈ V_E)
    (hG₀_src : ∀ e : ↥E, (G₀.src e).1 = G.src e.1)
    (hG₀_tgt : ∀ e : ↥E, (G₀.tgt e).1 = G.tgt e.1) :
    ∀ {a b : V} (p : G.Walk a b), (∀ e ∈ p.edges, e ∈ E) →
      ∀ (ha : a ∈ V_E), ∃ hb : b ∈ V_E, Nonempty (G₀.Walk ⟨a, ha⟩ ⟨b, hb⟩)
  | a, _, .nil _, _, ha => ⟨ha, ⟨MetricGraph.Walk.nil (G := G₀) (⟨a, ha⟩ : ↥V_E)⟩⟩
  | a, _, .consFwd e hs ht q, hp, ha => by
    have heE : e ∈ E := hp e List.mem_cons_self
    obtain ⟨hb, ⟨q'⟩⟩ := walk_lift_to_sub hsrc htgt hG₀_src hG₀_tgt q
      (fun e' he' ↦ hp e' (List.mem_cons_of_mem _ he')) (ht ▸ htgt e heE)
    exact ⟨hb, ⟨.consFwd ⟨e, heE⟩ (Subtype.ext ((hG₀_src ⟨e, heE⟩).trans hs))
      (Subtype.ext ((hG₀_tgt ⟨e, heE⟩).trans ht)) q'⟩⟩
  | a, _, .consBwd e ht hs q, hp, ha => by
    have heE : e ∈ E := hp e List.mem_cons_self
    obtain ⟨hb, ⟨q'⟩⟩ := walk_lift_to_sub hsrc htgt hG₀_src hG₀_tgt q
      (fun e' he' ↦ hp e' (List.mem_cons_of_mem _ he')) (hs ▸ hsrc e heE)
    exact ⟨hb, ⟨.consBwd ⟨e, heE⟩ (Subtype.ext ((hG₀_tgt ⟨e, heE⟩).trans ht))
      (Subtype.ext ((hG₀_src ⟨e, heE⟩).trans hs)) q'⟩⟩
private lemma walk_prefix_to_mem_support {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u w v : V} (p : G.Walk u w) (hv : v ∈ p.support) :
    ∃ q : G.Walk u v, ∀ e ∈ q.edges, e ∈ p.edges := by
  induction p with
  | nil _ => rcases List.mem_singleton.mp hv with rfl; exact ⟨.nil v, by simp⟩
  | consFwd e hs ht r ih =>
    rcases List.mem_cons.mp hv with rfl | hr
    · exact ⟨.nil _, by simp⟩
    · obtain ⟨q, hq⟩ := ih hr
      exact ⟨.consFwd e hs ht q, fun e' he' ↦ (List.mem_cons.mp he').elim
        (· ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (hq e' h)⟩
  | consBwd e ht hs r ih =>
    rcases List.mem_cons.mp hv with rfl | hr
    · exact ⟨.nil _, by simp⟩
    · obtain ⟨q, hq⟩ := ih hr
      exact ⟨.consBwd e ht hs q, fun e' he' ↦ (List.mem_cons.mp he').elim
        (· ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (hq e' h)⟩
private lemma walk_edges_ne_nil_of_ne {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {a b : V} (p : G.Walk a b) (hne : a ≠ b) : p.edges ≠ [] := by
  cases p with | nil _ => exact absurd rfl hne | consFwd _ _ _ _ | consBwd _ _ _ _ => simp
private lemma walk_attach_to_set {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {E : Finset BEdge} {V_E : Set V}
    (hsrc : ∀ e ∈ E, G.src e ∈ V_E) (htgt : ∀ e ∈ E, G.tgt e ∈ V_E) :
    ∀ {a b : V}, G.Walk a b → b ∈ V_E →
      ∃ c : ↥V_E, ∃ q : G.Walk a c.1, ∀ e ∈ q.edges, e ∉ E
  | a, _, .nil _, hb => ⟨⟨a, hb⟩, .nil a, by simp⟩
  | w, _, .consFwd e hs ht r, hb => by
    by_cases hw : w ∈ V_E
    · exact ⟨⟨w, hw⟩, .nil w, by simp⟩
    · obtain ⟨c, q, hq⟩ := walk_attach_to_set hsrc htgt r hb
      exact ⟨c, .consFwd e hs ht q, fun e' he' ↦ (List.mem_cons.mp he').elim
        (fun h hE ↦ hw (hs ▸ h ▸ hsrc e' hE)) (hq e')⟩
  | w, _, .consBwd e ht hs r, hb => by
    by_cases hw : w ∈ V_E
    · exact ⟨⟨w, hw⟩, .nil w, by simp⟩
    · obtain ⟨c, q, hq⟩ := walk_attach_to_set hsrc htgt r hb
      exact ⟨c, .consBwd e ht hs q, fun e' he' ↦ (List.mem_cons.mp he').elim
        (fun h hE ↦ hw (ht ▸ h ▸ htgt e' hE)) (hq e')⟩
private theorem exists_finite_isMetricTree_isometry {V : Type u₁} {BEdge : Type u₂}
    {Ray : Type u₃} (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (hT : IsTreeGraph G)
    (pts : List G.Point) :
    ∃ (V₀ : Type u₁) (E₀ : Type u₂) (G₀ : MetricGraph V₀ E₀ Empty) (_ : Fact G₀.IsMetricTree)
      (incl : G₀.Point → G.Point), Isometry incl ∧ ∀ x ∈ pts, x ∈ Set.range incl := by
  classical
  have _ : IsEmpty Ray := hT.2.1; have hAcyc : IsEdgeAcyclic G := hT.2.2
  obtain ⟨u₀⟩ := hT.1.nonempty
  let F₀ : Finset BEdge := (pts.filterMap pointEdgeOption).toFinset
  let W₀ : Finset V := insert u₀ ((pts.map MetricGraph.Point.anchorVertex).toFinset ∪
    F₀.image G.src)
  have hpw_ex : ∀ w : V, ∃ _ : G.Walk u₀ w, True := fun w ↦
    let ⟨p⟩ := hT.1.isPreconnected u₀ w; ⟨p, trivial⟩
  choose pw _ using hpw_ex
  let E : Finset BEdge := F₀ ∪ W₀.biUnion fun w ↦ (pw w).edges.toFinset
  let V_E : Set V := {u₀} ∪ G.src '' (E : Set BEdge) ∪ G.tgt '' (E : Set BEdge)
  have hu₀ : u₀ ∈ V_E := Or.inl (Or.inl rfl)
  have hsrc : ∀ e ∈ E, G.src e ∈ V_E := fun e he ↦ Or.inl (Or.inr ⟨e, he, rfl⟩)
  have htgt : ∀ e ∈ E, G.tgt e ∈ V_E := fun e he ↦ Or.inr ⟨e, he, rfl⟩
  let G₀ : MetricGraph ↥V_E ↥E Empty :=
    MetricGraph.ofEdgeLen (fun e ↦ ⟨G.src e.1, hsrc e.1 e.2⟩)
      (fun e ↦ ⟨G.tgt e.1, htgt e.1 e.2⟩) (fun e ↦ G.edgeLen e.1)
      (fun e ↦ G.edgeLen_pos e.1) Empty.elim
  have hlift : ∀ {a b : V} (p : G.Walk a b), (∀ e ∈ p.edges, e ∈ E) → ∀ (ha : a ∈ V_E),
      ∃ hb : b ∈ V_E, Nonempty (G₀.Walk ⟨a, ha⟩ ⟨b, hb⟩) :=
    walk_lift_to_sub (G₀ := G₀) hsrc htgt (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hreach_src : ∀ e (heE : e ∈ E), Nonempty (G₀.Walk ⟨u₀, hu₀⟩ ⟨G.src e, hsrc e heE⟩) :=
    fun e heE ↦ (Finset.mem_union.mp heE).elim
      (fun heF ↦ (hlift (pw (G.src e)) (fun e' he' ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨_, Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ heF)), List.mem_toFinset.mpr he'⟩)) hu₀).2)
      fun heW ↦ by
        obtain ⟨w, hwW, hepw⟩ := Finset.mem_biUnion.mp heW
        obtain ⟨q, hq⟩ := walk_prefix_to_mem_support (pw w)
          ((pw w).endpoints_mem_support_of_mem_edges (List.mem_toFinset.mp hepw)).1
        exact (hlift q (fun e' he' ↦ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨w, hwW, List.mem_toFinset.mpr (hq e' he')⟩)) hu₀).2
  have hreach_u₀ : ∀ v : ↥V_E, Nonempty (G₀.Walk ⟨u₀, hu₀⟩ v) := by
    rintro ⟨v, (rfl | ⟨e, heE, rfl⟩) | ⟨e, heE, rfl⟩⟩
    · exact ⟨.nil _⟩
    · exact hreach_src e heE
    · obtain ⟨q'⟩ := hreach_src e heE; exact ⟨q'.append (.consFwd ⟨e, heE⟩ rfl rfl (.nil _))⟩
  have hConn₀ : G₀.IsConnected := ⟨⟨⟨u₀, hu₀⟩⟩, fun a b ↦
    let ⟨pa⟩ := hreach_u₀ a; let ⟨pb⟩ := hreach_u₀ b; ⟨pa.reverse.append pb⟩⟩
  have hpush_walk : ∀ {a b : ↥V_E} (q : G₀.Walk a b),
      ∃ qG : G.Walk a.1 b.1, qG.edges = q.edges.map Subtype.val := by
    intro a b q; induction q with
    | nil z => exact ⟨.nil z.1, rfl⟩
    | consFwd e hs ht _ ih =>
      obtain ⟨rG, hrG⟩ := ih
      have hsG : G.src e.1 = _ := congrArg Subtype.val hs
      have htG : G.tgt e.1 = _ := congrArg Subtype.val ht
      exact ⟨.consFwd e.1 hsG htG rG, by simp [hrG]⟩
    | consBwd e ht hs _ ih =>
      obtain ⟨rG, hrG⟩ := ih
      have htG : G.tgt e.1 = _ := congrArg Subtype.val ht
      have hsG : G.src e.1 = _ := congrArg Subtype.val hs
      exact ⟨.consBwd e.1 htG hsG rG, by simp [hrG]⟩
  have hAcyc₀ : IsEdgeAcyclic G₀ := fun a q hq ↦ by
    obtain ⟨qG, hqG⟩ := hpush_walk q
    have hnil := hAcyc a.1 qG (hqG ▸ hq.map Subtype.val_injective)
    cases q with | nil _ => rfl | consFwd _ _ _ _ | consBwd _ _ _ _ => rw [hnil] at hqG; simp at hqG
  have hT₀ : G₀.IsMetricTree :=
    (isMetricTree_iff_isTreeGraph_and_finite G₀).mpr ⟨⟨hConn₀, inferInstance, hAcyc₀⟩,
      inferInstance⟩
  let _ : Fact G₀.IsMetricTree := ⟨hT₀⟩
  let _ : Fact G₀.IsPreconnected := ⟨hT₀.isPreconnected⟩
  let incl : G₀.Point → G.Point := fun
    | .vertex v => .vertex v.1 | .edge e s => .edge e.1 s | .ray r _ => Empty.elim r
  have hincl_edgeMap : ∀ (e : ↥E) (t : ℝ), incl (G₀.edgeMap e t) = G.edgeMap e.1 t := fun e t ↦ by
    by_cases ht0 : t ≤ 0
    · rw [G₀.edgeMap_of_le_zero e ht0, G.edgeMap_of_le_zero e.1 ht0]; rfl
    · by_cases htl : G₀.edgeLen e ≤ t
      · rw [G₀.edgeMap_of_ge_edgeLen e htl, G.edgeMap_of_ge_edgeLen e.1 htl]; rfl
      · have htIoo : t ∈ Set.Ioo 0 (G₀.edgeLen e) := ⟨not_le.mp ht0, not_le.mp htl⟩
        rw [G₀.edgeMap_of_mem_Ioo e htIoo, G.edgeMap_of_mem_Ioo e.1 htIoo]; rfl
  have hex_attach : ∀ v : V, ∃ a : ↥V_E, ∃ q : G.Walk v a.1, ∀ e ∈ q.edges, e ∉ E := fun v ↦
    let ⟨p⟩ := hT.1.isPreconnected v u₀; walk_attach_to_set hsrc htgt p hu₀
  have huniq_attach : ∀ {v : V} {a₁ a₂ : ↥V_E} {q₁ : G.Walk v a₁.1} {q₂ : G.Walk v a₂.1},
      (∀ e ∈ q₁.edges, e ∉ E) → (∀ e ∈ q₂.edges, e ∉ E) → a₁ = a₂ := by
    intro v a₁ a₂ q₁ q₂ hq₁ hq₂; by_contra hne
    obtain ⟨r₁, hr₁_simp, hr₁_sub⟩ := exists_simple_walk_edges_subset (q₁.reverse.append q₂)
    have hr₁_out : ∀ e ∈ r₁.edges, e ∉ E := fun e he ↦ by
      have hm := hr₁_sub e he
      rw [MetricGraph.Walk.edges_append, MetricGraph.Walk.edges_reverse, List.mem_append,
        List.mem_reverse] at hm
      exact hm.elim (hq₁ e) (hq₂ e)
    obtain ⟨p₀⟩ := hConn₀.isPreconnected a₂ a₁; obtain ⟨p₀G, hp₀G⟩ := hpush_walk p₀
    obtain ⟨r₀, hr₀_simp, hr₀_sub⟩ := exists_simple_walk_edges_subset p₀G
    have hr₀_in : ∀ e ∈ r₀.edges, e ∈ E := fun e he ↦ by
      obtain ⟨e', _, rfl⟩ := List.mem_map.mp (hp₀G ▸ hr₀_sub e he); exact e'.2
    have hnil := hAcyc a₁.1 (r₁.append r₀) (by
      rw [MetricGraph.Walk.edges_append, List.nodup_append]
      exact ⟨hr₁_simp.edges_nodup, hr₀_simp.edges_nodup,
        fun e₁ he₁ e₂ he₀ heq ↦ hr₁_out e₁ he₁ (heq ▸ hr₀_in e₂ he₀)⟩)
    have hne_nil : (r₁.append r₀).edges ≠ [] := by
      rw [MetricGraph.Walk.edges_append]
      exact List.append_ne_nil_of_left_ne_nil
        (walk_edges_ne_nil_of_ne r₁ fun h ↦ hne (Subtype.ext h)) _
    rw [hnil] at hne_nil; simp at hne_nil
  choose projV projWalk hprojWalk using hex_attach
  have hprojV_self : ∀ a : ↥V_E, projV a.1 = a := fun a ↦
    huniq_attach (hprojWalk a.1) (q₂ := .nil a.1) (by simp)
  have hprojV_edge_notMem : ∀ {e : BEdge}, e ∉ E → projV (G.src e) = projV (G.tgt e) :=
    fun {e} he ↦ huniq_attach (hprojWalk (G.src e))
      (q₂ := .consFwd e rfl rfl (projWalk (G.tgt e))) fun e' he' ↦
        (List.mem_cons.mp he').elim (· ▸ he) (hprojWalk (G.tgt e) e')
  let retract : G.Point → G₀.Point := fun
    | .vertex v => .vertex (projV v)
    | .edge e s => if he : e ∈ E then .edge ⟨e, he⟩ s else .vertex (projV (G.src e))
    | .ray r _ => IsEmpty.elim inferInstance r
  have hret_incl : ∀ z : G₀.Point, retract (incl z) = z := fun
    | .vertex a => by simp [incl, retract, hprojV_self a]
    | .edge e s => by dsimp only [incl, retract]; split_ifs with h <;> [rfl; exact absurd e.2 h]
    | .ray r _ => Empty.elim r
  have hret_edgeMap : ∀ (e : BEdge) (t : ℝ),
      retract (G.edgeMap e t) =
        if he : e ∈ E then G₀.edgeMap ⟨e, he⟩ t else .vertex (projV (G.src e)) := fun e t ↦ by
    split_ifs with he
    · by_cases ht0 : t ≤ 0
      · rw [G.edgeMap_of_le_zero e ht0, G₀.edgeMap_of_le_zero ⟨e, he⟩ ht0]
        exact congrArg MetricGraph.Point.vertex (hprojV_self ⟨G.src e, hsrc e he⟩)
      · by_cases htl : G.edgeLen e ≤ t
        · rw [G.edgeMap_of_ge_edgeLen e htl, G₀.edgeMap_of_ge_edgeLen ⟨e, he⟩ htl]
          exact congrArg MetricGraph.Point.vertex (hprojV_self ⟨G.tgt e, htgt e he⟩)
        · have htIoo : t ∈ Set.Ioo 0 (G.edgeLen e) := ⟨not_le.mp ht0, not_le.mp htl⟩
          rw [G.edgeMap_of_mem_Ioo e htIoo, G₀.edgeMap_of_mem_Ioo ⟨e, he⟩ htIoo]
          dsimp only [retract]; split_ifs; rfl
    · by_cases ht0 : t ≤ 0
      · rw [G.edgeMap_of_le_zero e ht0]
      · by_cases htl : G.edgeLen e ≤ t
        · rw [G.edgeMap_of_ge_edgeLen e htl]; simp [retract, hprojV_edge_notMem he]
        · rw [G.edgeMap_of_mem_Ioo e ⟨not_le.mp ht0, not_le.mp htl⟩]
          dsimp only [retract]; split_ifs; rfl
  have hiso : Isometry incl := Isometry.of_dist_eq fun z w ↦ le_antisymm
    (by
      have hb := G₀.abs_sub_le_dist_of_edge_ray_lipschitz (f := fun y ↦ dist (incl z) (incl y))
        (fun e s _ t _ ↦ by
          rw [dist_comm _ (incl (G₀.edgeMap e t)), dist_comm _ (incl (G₀.edgeMap e s))]
          exact (abs_dist_sub_le _ _ _).trans (by
            rw [dist_comm, hincl_edgeMap, hincl_edgeMap]; exact G.dist_edgeMap_le e.1 s t))
        (fun r ↦ Empty.elim r) z w
      simpa [dist_self, abs_of_nonneg dist_nonneg] using hb)
    (by
      have hb := G.abs_sub_le_dist_of_edge_ray_lipschitz
        (f := fun y ↦ dist (retract (incl z)) (retract y))
        (fun e s _ t _ ↦ by
          rw [dist_comm _ (retract (G.edgeMap e t)), dist_comm _ (retract (G.edgeMap e s))]
          refine (abs_dist_sub_le _ _ _).trans ?_
          rw [dist_comm, hret_edgeMap e s, hret_edgeMap e t]
          by_cases he : e ∈ E
          · simp only [he, ↓reduceDIte]; exact G₀.dist_edgeMap_le ⟨e, he⟩ s t
          · simp [he])
        (fun r ↦ IsEmpty.elim inferInstance r) (incl z) (incl w)
      rw [hret_incl z, hret_incl w] at hb
      simpa [dist_self, abs_of_nonneg dist_nonneg] using hb)
  refine ⟨↥V_E, ↥E, G₀, ⟨hT₀⟩, incl, hiso, fun x hx ↦ ?_⟩
  cases x with
  | ray r _ => exact IsEmpty.elim inferInstance r
  | edge e s =>
    exact ⟨.edge ⟨e, Finset.mem_union_left _
      (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.edge e s, hx, rfl⟩))⟩ s, rfl⟩
  | vertex v =>
    have hvW : v ∈ W₀ := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (List.mem_toFinset.mpr (List.mem_map_of_mem hx)))
    obtain ⟨hvVE, -⟩ := hlift (pw v) (fun e' he' ↦ Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v, hvW, List.mem_toFinset.mpr he'⟩)) hu₀
    exact ⟨.vertex ⟨v, hvVE⟩, rfl⟩
/-- Every arbitrary (possibly infinite) metric tree `G` (`IsTreeGraph G`) is a geodesic space. -/
theorem isGeodesicSpace_of_isTreeGraph {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] (hT : IsTreeGraph G) : TauCeti.IsGeodesicSpace G.Point := ⟨fun x y ↦ by
  obtain ⟨V₀, E₀, G₀, fT₀, incl, hiso, hmem⟩ := exists_finite_isMetricTree_isometry G hT [x, y]
  let _ : Fact G₀.IsPreconnected := ⟨fT₀.out.isPreconnected⟩
  obtain ⟨x₀, rfl⟩ := hmem x List.mem_cons_self
  obtain ⟨y₀, rfl⟩ := hmem y (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨γ₀, hγ₀⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x₀ y₀
  exact ⟨incl ∘ γ₀, hγ₀.comp_isometry hiso⟩⟩
/-- Every arbitrary (possibly infinite) metric tree `G` (`IsTreeGraph G`) is an $\mathbb{R}$-tree
(`Metric.IsRealTree G.Point`) under its intrinsic path metric. -/
theorem isRealTree_of_isTreeGraph {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] (hT : IsTreeGraph G) :
    @Metric.IsRealTree G.Point (metricSpaceOfIsTreeGraph G hT) := by
  let _ : MetricSpace G.Point := metricSpaceOfIsTreeGraph G hT
  have _ : TauCeti.IsGeodesicSpace G.Point := isGeodesicSpace_of_isTreeGraph G hT
  refine ⟨Metric.isGromovHyperbolicWith_iff_four_point.mpr ⟨le_rfl, fun x₁ x₂ x₃ x₄ ↦ ?_⟩⟩
  simp only [mul_zero, add_zero]
  obtain ⟨V₀, E₀, G₀, fT₀, incl, hiso, hmem⟩ :=
    exists_finite_isMetricTree_isometry G hT [x₁, x₂, x₃, x₄]
  let _ : Fact G₀.IsPreconnected := ⟨fT₀.out.isPreconnected⟩
  obtain ⟨z₁, rfl⟩ := hmem x₁ (by simp); obtain ⟨z₂, rfl⟩ := hmem x₂ (by simp)
  obtain ⟨z₃, rfl⟩ := hmem x₃ (by simp); obtain ⟨z₄, rfl⟩ := hmem x₄ (by simp)
  simpa only [hiso.dist_eq] using Metric.IsRealTree.four_point_ineq z₁ z₂ z₃ z₄
end FiniteSubtreeRetractionAndRealTree

/-! ### 3. Intrinsic Metric Space and $\mathbb{R}$-Tree Instances on Segment-Glued Trees -/
/-- Carrier of `SegmentGraph S rel` endowed with the intrinsic path pseudometric / metric. -/
@[ext] structure SegmentMetricSpace {I : Type*} (S : SegmentFamily I) (rel : EndpointSetoid S) where
  /-- Underlying equivalence class in `SegmentGraph S rel`. -/
  ofQuot : SegmentGraph S rel
section SegmentMetricSpaceAPI
variable {I : Type*} (S : SegmentFamily I) (rel : EndpointSetoid S)
/-- Bijection between `SegmentMetricSpace S rel` and `SegmentGraph S rel`. -/
def SegmentMetricSpace.equivQuot : SegmentMetricSpace S rel ≃ SegmentGraph S rel :=
  ⟨SegmentMetricSpace.ofQuot, fun x ↦ ⟨x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Canonical bijection between `SegmentMetricSpace S rel` and `(toMetricGraph S rel).Point`. -/
noncomputable def SegmentMetricSpace.equivPoint :
    SegmentMetricSpace S rel ≃ (toMetricGraph S rel).Point :=
  (SegmentMetricSpace.equivQuot S rel).trans (segmentGraphEquivPoint S rel)
/-- Predicate stating that `(S, rel)` forms an arbitrary (possibly infinite) metric tree. -/
def IsSegmentTree : Prop :=
  (toMetricGraph S rel).IsConnected ∧ IsEdgeAcyclic (toMetricGraph S rel)
theorem isSegmentTree_def :
    IsSegmentTree S rel =
      ((toMetricGraph S rel).IsConnected ∧ IsEdgeAcyclic (toMetricGraph S rel)) := by rfl
@[simp, grind =] theorem isSegmentTree_iff :
    IsSegmentTree S rel ↔
      (toMetricGraph S rel).IsConnected ∧ IsEdgeAcyclic (toMetricGraph S rel) := by rfl
@[grind =] theorem isTreeGraph_toMetricGraph_iff :
    IsTreeGraph (toMetricGraph S rel) ↔ IsSegmentTree S rel := by
  rw [isTreeGraph_iff, isSegmentTree_iff]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, inferInstance, h2⟩⟩
/-- Predicate stating that `(S, rel)` forms a finite metric tree (`IsSegmentTree` & `Finite I`). -/
def IsFiniteSegmentTree : Prop := IsSegmentTree S rel ∧ Finite I
theorem isFiniteSegmentTree_def :
    IsFiniteSegmentTree S rel = (IsSegmentTree S rel ∧ Finite I) := by rfl
theorem isMetricTree_toMetricGraph_iff :
    (toMetricGraph S rel).IsMetricTree ↔ IsFiniteSegmentTree S rel := by
  rw [isMetricTree_iff_isTreeGraph_and_finite, isTreeGraph_toMetricGraph_iff,
    isFiniteSegmentTree_def]
noncomputable instance instPseudoMetricSpaceSegmentMetricSpace
    [Fact (toMetricGraph S rel).IsPreconnected] :
    PseudoMetricSpace (SegmentMetricSpace S rel) :=
  PseudoMetricSpace.induced (SegmentMetricSpace.equivPoint S rel)
    (toMetricGraph S rel).instPseudoMetricSpacePoint
/-- Canonical isometric equivalence `SegmentMetricSpace S rel ≃ᵢ (toMetricGraph S rel).Point`. -/
noncomputable def SegmentMetricSpace.isometryEquivPoint
    [Fact (toMetricGraph S rel).IsPreconnected] :
    SegmentMetricSpace S rel ≃ᵢ (toMetricGraph S rel).Point where
  toEquiv := SegmentMetricSpace.equivPoint S rel
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl
instance instFactIsConnectedOfFactIsSegmentTree [Fact (IsSegmentTree S rel)] :
    Fact (toMetricGraph S rel).IsConnected := ⟨((isSegmentTree_iff S rel).mp Fact.out).1⟩
/-- Unconditional `MetricSpace` instance on `SegmentMetricSpace S rel` for any metric tree. -/
noncomputable instance instMetricSpaceSegmentMetricSpace [Fact (IsSegmentTree S rel)] :
    MetricSpace (SegmentMetricSpace S rel) where
  toPseudoMetricSpace := instPseudoMetricSpaceSegmentMetricSpace S rel
  eq_of_dist_eq_zero hxy := (SegmentMetricSpace.equivPoint S rel).injective
    (eq_of_dist_eq_zero_of_isEdgeAcyclic (toMetricGraph S rel)
      ((isSegmentTree_iff S rel).mp Fact.out).2 hxy)
/-- Unconditional `TauCeti.IsGeodesicSpace` instance on `SegmentMetricSpace S rel`. -/
instance instIsGeodesicSpaceSegmentMetricSpace [Fact (IsSegmentTree S rel)] :
    TauCeti.IsGeodesicSpace (SegmentMetricSpace S rel) := by
  have hgeo := isGeodesicSpace_of_isTreeGraph (toMetricGraph S rel)
    ((isTreeGraph_toMetricGraph_iff S rel).mpr Fact.out)
  let iso := SegmentMetricSpace.isometryEquivPoint S rel
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hgeo.exists_isGeodesicSegment (iso x) (iso y)
  exact ⟨iso.symm ∘ γ, by simpa [iso.symm_apply_apply] using hγ.comp_isometry iso.symm.isometry⟩
/-- Unconditional `Metric.IsRealTree` instance on `SegmentMetricSpace S rel`. -/
instance instIsRealTreeSegmentMetricSpace [Fact (IsSegmentTree S rel)] :
    Metric.IsRealTree (SegmentMetricSpace S rel) := by
  have hT : IsTreeGraph (toMetricGraph S rel) :=
    (isTreeGraph_toMetricGraph_iff S rel).mpr Fact.out
  let _ : MetricSpace (toMetricGraph S rel).Point :=
    metricSpaceOfIsTreeGraph (toMetricGraph S rel) hT
  have _ : Metric.IsRealTree (toMetricGraph S rel).Point :=
    isRealTree_of_isTreeGraph (toMetricGraph S rel) hT
  exact (SegmentMetricSpace.isometryEquivPoint S rel).isRealTree_iff.mpr inferInstance
/-- When `I` is finite, `SegmentGraph S rel` is homeomorphic to `SegmentMetricSpace S rel`. -/
noncomputable def homeomorphSegmentGraphOfFinite [Finite I] [Fact (IsSegmentTree S rel)] :
    SegmentGraph S rel ≃ₜ SegmentMetricSpace S rel := by
  have : CompactSpace (SegmentDisjointUnion S) := by cases nonempty_fintype I; infer_instance
  have : CompactSpace (SegmentGraph S rel) := Quotient.compactSpace
  let e : SegmentGraph S rel ≃ SegmentMetricSpace S rel :=
    (SegmentMetricSpace.equivQuot S rel).symm
  have heq : ⇑e = ⇑(SegmentMetricSpace.isometryEquivPoint S rel).symm ∘
      ⇑(segmentGraphEquivPoint S rel) := funext fun x ↦
    ((SegmentMetricSpace.equivPoint S rel).symm_apply_apply ⟨x⟩).symm
  have hcont : Continuous e := heq ▸
    (SegmentMetricSpace.isometryEquivPoint S rel).symm.continuous.comp
      (continuous_segmentGraphEquivPoint S rel)
  exact hcont.homeoOfEquivCompactToT2
end SegmentMetricSpaceAPI

/-! ### 4. Tree Boundary $\partial T$ of Degree-$1$ Vertices -/
/-- Boundary $\partial T \subseteq G.\mathrm{Point}$ of degree-$1$ (leaf) vertex points of `G`. -/
def treeBoundary {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) : Set G.Point :=
  {p : G.Point | ∃ v : V, G.IsLeaf v ∧ p = .vertex v}
theorem treeBoundary_def {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) :
    treeBoundary G = {p : G.Point | ∃ v : V, G.IsLeaf v ∧ p = .vertex v} := by rfl
@[grind =] theorem mem_treeBoundary_iff {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {p : G.Point} : p ∈ treeBoundary G ↔ ∃ v : V, G.IsLeaf v ∧ p = .vertex v := by rfl
@[simp, grind =] theorem vertex_mem_treeBoundary_iff {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} {v : V} : .vertex v ∈ treeBoundary G ↔ G.IsLeaf v := by
  simp [treeBoundary]
@[simp] theorem edge_notMem_treeBoundary {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) : .edge e t ∉ treeBoundary G := by
  rintro ⟨_, _, h⟩; cases h
theorem treeBoundary_subset_vertexSet {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) :
    treeBoundary G ⊆ G.vertexSet := by rintro _ ⟨v, _, rfl⟩; exact G.vertex_mem_vertexSet v
theorem finite_treeBoundary {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) [Finite V] :
    (treeBoundary G).Finite :=
  (Set.finite_range MetricGraph.Point.vertex).subset (treeBoundary_subset_vertexSet G)
/-- Boundary $\partial T \subseteq \mathrm{SegmentMetricSpace}\, S\, \mathrm{rel}$ of degree-$1$
vertices of a segment-glued metric tree. -/
noncomputable def segmentTreeBoundary {I : Type*} (S : SegmentFamily I) (rel : EndpointSetoid S) :
    Set (SegmentMetricSpace S rel) :=
  SegmentMetricSpace.equivPoint S rel ⁻¹' treeBoundary (toMetricGraph S rel)
theorem segmentTreeBoundary_def {I : Type*} (S : SegmentFamily I) (rel : EndpointSetoid S) :
    segmentTreeBoundary S rel =
      SegmentMetricSpace.equivPoint S rel ⁻¹' treeBoundary (toMetricGraph S rel) := by rfl
@[simp, grind =] theorem mem_segmentTreeBoundary_iff {I : Type*} {S : SegmentFamily I}
    {rel : EndpointSetoid S} {x : SegmentMetricSpace S rel} :
    x ∈ segmentTreeBoundary S rel ↔
      SegmentMetricSpace.equivPoint S rel x ∈ treeBoundary (toMetricGraph S rel) := by rfl

/-! ### 5. Properness Under Local Finiteness & Positive Infimal Edge Length vs. Dyadic Ray -/
section PropernessAndDyadicCounterexample
private lemma properSpace_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) [ProperSpace X] : ProperSpace Y where
  isCompact_closedBall y r := by
    have heq : Metric.closedBall y r = e '' Metric.closedBall (e.symm y) r := by
      ext z; simp only [Metric.mem_closedBall, Set.mem_image]
      refine ⟨fun h ↦ ⟨e.symm z, by rwa [e.symm.dist_eq], e.apply_symm_apply z⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      exact (by simpa [e.apply_symm_apply] using e.dist_eq x (e.symm y) :
        dist (e x) y = dist x (e.symm y)).trans_le hx
    rw [heq]; exact (isCompact_closedBall (e.symm y) r).image e.continuous
private def halfEdgeOtherVertex {V BEdge : Type*} (G : MetricGraph V BEdge Empty) {v : V} :
    G.IncidHalfEdge v → V
  | .outEdge e _ => G.tgt e | .inEdge e _ => G.src e | .ray r _ => Empty.elim r
private def halfEdgeBEdge {V BEdge : Type*} (G : MetricGraph V BEdge Empty) {v : V} :
    G.IncidHalfEdge v → BEdge
  | .outEdge e _ | .inEdge e _ => e | .ray r _ => Empty.elim r
private def stepBallVertices {V BEdge : Type*} (G : MetricGraph V BEdge Empty) (u₀ : V) :
    ℕ → Set V
  | 0 => {u₀}
  | k + 1 => stepBallVertices G u₀ k ∪
      ⋃ w ∈ stepBallVertices G u₀ k, Set.range (halfEdgeOtherVertex G (v := w))
private lemma finite_stepBallVertices {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    (hLoc : G.IsLocallyFinite) (u₀ : V) : ∀ k : ℕ, (stepBallVertices G u₀ k).Finite
  | 0 => Set.finite_singleton u₀
  | k + 1 => (finite_stepBallVertices hLoc u₀ k).union
      ((finite_stepBallVertices hLoc u₀ k).biUnion fun w _ ↦ by
        have : Finite (G.IncidHalfEdge w) := hLoc w; exact Set.finite_range _)
private lemma mem_stepBallVertices_mono {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    (u₀ : V) {m n : ℕ} (hmn : m ≤ n) :
    stepBallVertices G u₀ m ⊆ stepBallVertices G u₀ n := by
  induction hmn with | refl => exact .rfl | step _ ih => exact ih.trans Set.subset_union_left
private lemma walk_end_mem_stepBallVertices {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    (u₀ : V) : ∀ {a b : V} (p : G.Walk a b) {m : ℕ},
      a ∈ stepBallVertices G u₀ m → b ∈ stepBallVertices G u₀ (m + p.stepCount)
  | _, _, .nil _, _, ha => by simpa using ha
  | _, _, .consFwd e hs ht q, m, ha => by
    have hmem : G.tgt e ∈ stepBallVertices G u₀ (m + 1) :=
      Or.inr (Set.mem_biUnion ha ⟨MetricGraph.IncidHalfEdge.outEdge e hs, rfl⟩)
    have h := walk_end_mem_stepBallVertices u₀ q (ht ▸ hmem)
    rwa [MetricGraph.Walk.stepCount_consFwd, show m + (q.stepCount + 1) = m + 1 + q.stepCount
      by omega]
  | _, _, .consBwd e ht hs q, m, ha => by
    have hmem : G.src e ∈ stepBallVertices G u₀ (m + 1) :=
      Or.inr (Set.mem_biUnion ha ⟨MetricGraph.IncidHalfEdge.inEdge e ht, rfl⟩)
    have h := walk_end_mem_stepBallVertices u₀ q (hs ▸ hmem)
    rwa [MetricGraph.Walk.stepCount_consBwd, show m + (q.stepCount + 1) = m + 1 + q.stepCount
      by omega]
private lemma walk_eq_or_incident_end {V BEdge : Type*} {G : MetricGraph V BEdge Empty} :
    ∀ {a b : V}, G.Walk a b → a = b ∨ ∃ e : BEdge, G.src e = b ∨ G.tgt e = b
  | _, _, .nil _ => Or.inl rfl
  | _, _, .consFwd e _ ht q =>
    (walk_eq_or_incident_end q).elim (fun h ↦ Or.inr ⟨e, Or.inr (ht.trans h)⟩) Or.inr
  | _, _, .consBwd e _ hs q =>
    (walk_eq_or_incident_end q).elim (fun h ↦ Or.inr ⟨e, Or.inl (hs.trans h)⟩) Or.inr
/-- Every connected, locally finite, rayless metric multigraph with positive infimal edge length is
a proper metric space (`ProperSpace G.Point`). -/
theorem properSpace_of_isLocallyFinite_of_hasPosInfEdgeLen {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) [Fact G.IsConnected] [Fact G.HasPosInfEdgeLen]
    (hLoc : G.IsLocallyFinite) : ProperSpace G.Point where
  isCompact_closedBall x r := by
    classical
    by_cases hr : r < 0
    · rw [Metric.closedBall_eq_empty.mpr hr]; exact isCompact_empty
    push Not at hr; obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀⟩ := (Fact.out : G.HasPosInfEdgeLen)
    have hpre : G.IsPreconnected := (Fact.out : G.IsConnected).isPreconnected
    let u₀ : V := x.anchorVertex
    let S_step (v : V) : Set ℕ := {n : ℕ | ∃ p : G.Walk u₀ v, p.stepCount = n}
    let combStep (v : V) : ℕ := sInf (S_step v)
    have hcomb_mem : ∀ v : V, ∃ p : G.Walk u₀ v, p.stepCount = combStep v := fun v ↦
      let ⟨p⟩ := hpre u₀ v; Nat.sInf_mem (s := S_step v) ⟨p.stepCount, p, rfl⟩
    have hcomb_le : ∀ {v : V} (p : G.Walk u₀ v), combStep v ≤ p.stepCount :=
      fun {v} p ↦ Nat.sInf_le (s := S_step v) ⟨p, rfl⟩
    have hcomb_u₀ : combStep u₀ = 0 := Nat.eq_zero_of_le_zero (hcomb_le (.nil u₀))
    have hcomb_edge : ∀ e : BEdge,
        |(combStep (G.tgt e) : ℝ) - (combStep (G.src e) : ℝ)| ≤ 1 := fun e ↦ by
      obtain ⟨ps, hps⟩ := hcomb_mem (G.src e); obtain ⟨pt, hpt⟩ := hcomb_mem (G.tgt e)
      have h1 : combStep (G.tgt e) ≤ combStep (G.src e) + 1 := by
        simpa [hps] using hcomb_le (ps.append (.consFwd e rfl rfl (.nil _)))
      have h2 : combStep (G.src e) ≤ combStep (G.tgt e) + 1 := by
        simpa [hpt] using hcomb_le (pt.append (.consBwd e rfl rfl (.nil _)))
      have h1r : (combStep (G.tgt e) : ℝ) ≤ (combStep (G.src e) : ℝ) + 1 := by exact_mod_cast h1
      have h2r : (combStep (G.src e) : ℝ) ≤ (combStep (G.tgt e) : ℝ) + 1 := by exact_mod_cast h2
      rw [abs_le]; constructor <;> linarith
    let fV (v : V) : ℝ := ℓ₀ * (combStep v : ℝ)
    let fE (e : BEdge) (t : ℝ) : ℝ :=
      fV (G.src e) + (t / G.edgeLen e) * (fV (G.tgt e) - fV (G.src e))
    have hE0 : ∀ e, fE e 0 = fV (G.src e) := fun e ↦ by simp [fE]
    have hEl : ∀ e, fE e (G.edgeLen e) = fV (G.tgt e) := fun e ↦ by
      simp [fE, div_self (G.edgeLen_ne_zero e)]
    have hfl : ∀ y : G.Point, G.mkFun fV fE Empty.elim y ≤ dist (.vertex u₀) y := fun y ↦ by
      have hb := G.abs_sub_le_dist_of_edge_ray_lipschitz (f := G.mkFun fV fE Empty.elim)
        (fun e s hs t ht ↦ by
          rw [G.mkFun_edgeMap fV fE Empty.elim e (hE0 e) (hEl e) hs,
            G.mkFun_edgeMap fV fE Empty.elim e (hE0 e) (hEl e) ht]
          have hdiff : fE e t - fE e s =
              (t - s) * ((fV (G.tgt e) - fV (G.src e)) / G.edgeLen e) := by dsimp [fE]; ring
          rw [hdiff, abs_mul, abs_div, abs_of_pos (G.edgeLen_pos e)]
          have hnum : |fV (G.tgt e) - fV (G.src e)| ≤ G.edgeLen e := by
            calc |fV (G.tgt e) - fV (G.src e)|
                = ℓ₀ * |(combStep (G.tgt e) : ℝ) - (combStep (G.src e) : ℝ)| := by
                  dsimp only [fV]; rw [← mul_sub, abs_mul, abs_of_pos hℓ₀_pos]
              _ ≤ ℓ₀ * 1 := mul_le_mul_of_nonneg_left (hcomb_edge e) hℓ₀_pos.le
              _ ≤ G.edgeLen e := by linarith [hℓ₀ e]
          exact mul_le_of_le_one_right (abs_nonneg _)
            ((div_le_one (G.edgeLen_pos e)).mpr hnum))
        (fun r ↦ Empty.elim r) (.vertex u₀) y
      have hu0_val : G.mkFun fV fE Empty.elim (.vertex u₀) = 0 := by simp [fV, hcomb_u₀]
      rw [hu0_val, sub_zero] at hb; exact (le_abs_self _).trans hb
    let D : ℝ := dist (.vertex u₀) x + r; let N : ℕ := ⌊D / ℓ₀⌋₊ + 1
    let VK : Set V := stepBallVertices G u₀ N
    let EK : Set BEdge := ⋃ w ∈ VK, Set.range (halfEdgeBEdge G (v := w))
    have hEK_fin : EK.Finite := (finite_stepBallVertices hLoc u₀ N).biUnion fun w _ ↦ by
      have : Finite (G.IncidHalfEdge w) := hLoc w; exact Set.finite_range _
    let K : Set G.Point := ({.vertex u₀} : Set G.Point) ∪ ⋃ e ∈ EK, G.closedEdgeSet e
    refine IsCompact.of_isClosed_subset (s := K)
      (isCompact_singleton.union (hEK_fin.isCompact_biUnion fun e _ ↦ G.isCompact_closedEdgeSet e))
      Metric.isClosed_closedBall fun y hy ↦ ?_
    have hfy : G.mkFun fV fE Empty.elim y ≤ D := (hfl y).trans (by
      rw [Metric.mem_closedBall, dist_comm] at hy; linarith [dist_triangle (.vertex u₀) x y])
    have hv_mem_VK : ∀ {v : V}, fV v ≤ D → v ∈ VK := fun {v} hv ↦ by
      obtain ⟨p, hp⟩ := hcomb_mem v
      have hm := walk_end_mem_stepBallVertices u₀ p (m := 0) (Set.mem_singleton u₀)
      rw [zero_add, hp] at hm
      exact mem_stepBallVertices_mono u₀
        ((Nat.le_floor ((le_div_iff₀' hℓ₀_pos).mpr hv)).trans (Nat.le_succ _)) hm
    cases y with
    | ray r _ => exact Empty.elim r
    | vertex v =>
      obtain ⟨p, _⟩ := hcomb_mem v
      rcases walk_eq_or_incident_end p with rfl | ⟨e, hs | ht⟩
      · exact Or.inl (Set.mem_singleton _)
      · have heEK : e ∈ EK := Set.mem_biUnion (hv_mem_VK hfy) ⟨.outEdge e hs, rfl⟩
        refine Or.inr (Set.mem_biUnion heEK ?_); rw [G.closedEdgeSet_eq_insert_union, hs]; simp
      · have heEK : e ∈ EK := Set.mem_biUnion (hv_mem_VK hfy) ⟨.inEdge e ht, rfl⟩
        refine Or.inr (Set.mem_biUnion heEK ?_); rw [G.closedEdgeSet_eq_insert_union, ht]; simp
    | edge e s =>
      simp only [MetricGraph.mkFun_edge] at hfy
      have hmin : min (fV (G.src e)) (fV (G.tgt e)) ≤ fE e s.1 := by
        have hα0 : 0 ≤ s.1 / G.edgeLen e := div_nonneg s.2.1.le (G.edgeLen_nonneg e)
        have hα1 : s.1 / G.edgeLen e ≤ 1 := (div_le_one (G.edgeLen_pos e)).mpr s.2.2.le
        rcases le_total (fV (G.src e)) (fV (G.tgt e)) with hst | hts
        · rw [min_eq_left hst]; exact le_add_of_nonneg_right (mul_nonneg hα0 (sub_nonneg.mpr hst))
        · rw [min_eq_right hts]
          have : fE e s.1 = (1 - s.1 / G.edgeLen e) * fV (G.src e) +
              (s.1 / G.edgeLen e) * fV (G.tgt e) := by dsimp only [fE]; ring
          rw [this]; nlinarith
      have heEK : e ∈ EK := by
        rcases min_cases (fV (G.src e)) (fV (G.tgt e)) with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Set.mem_biUnion (hv_mem_VK (hm ▸ hmin.trans hfy)) ⟨.outEdge e rfl, rfl⟩
        · exact Set.mem_biUnion (hv_mem_VK (hm ▸ hmin.trans hfy)) ⟨.inEdge e rfl, rfl⟩
      exact Or.inr (Set.mem_biUnion heEK (G.openEdgeSet_subset_closedEdgeSet e ⟨s, rfl⟩))
/-- Properness of `SegmentMetricSpace S rel` under local finiteness and positive infimal segment
length. -/
theorem properSpace_segmentMetricSpace_of_isLocallyFinite_of_hasPosInfEdgeLen {I : Type*}
    (S : SegmentFamily I) (rel : EndpointSetoid S) [Fact (IsSegmentTree S rel)]
    (hLoc : (toMetricGraph S rel).IsLocallyFinite)
    (hPos : (toMetricGraph S rel).HasPosInfEdgeLen) :
    ProperSpace (SegmentMetricSpace S rel) := by
  let _ : Fact (toMetricGraph S rel).HasPosInfEdgeLen := ⟨hPos⟩
  have _ : ProperSpace (toMetricGraph S rel).Point :=
    properSpace_of_isLocallyFinite_of_hasPosInfEdgeLen (toMetricGraph S rel) hLoc
  exact properSpace_of_isometryEquiv (SegmentMetricSpace.isometryEquivPoint S rel).symm
/-- Segment family $\{[0, 2^{-(n+1)}]\}_{n \in \mathbb{N}}$ for the dyadic ray metric tree. -/
noncomputable def dyadicSegmentFamily : SegmentFamily ℕ where
  left _ := 0
  right n := (1 / 2 : ℝ) ^ (n + 1)
  left_lt_right _ := by positivity
private noncomputable def dyadicEndpointIdx (p : SegmentDisjointUnion dyadicSegmentFamily) : ℕ :=
  if p.2.1 = 0 then p.1 else p.1 + 1
private def dyadicRel (p q : SegmentDisjointUnion dyadicSegmentFamily) : Prop :=
  p = q ∨ (dyadicSegmentFamily.IsSegmentEndpoint p ∧ dyadicSegmentFamily.IsSegmentEndpoint q ∧
    dyadicEndpointIdx p = dyadicEndpointIdx q)
/-- Endpoint gluing identifying the right end of $[0, 2^{-(n+1)}]$ with the left end of
$[0, 2^{-(n+2)}]$ for every $n \in \mathbb{N}$. -/
noncomputable def dyadicEndpointSetoid : EndpointSetoid dyadicSegmentFamily where
  toSetoid :=
    { r := dyadicRel
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := fun | Or.inl h => Or.inl h.symm | Or.inr ⟨h1, h2, h3⟩ => Or.inr ⟨h2, h1, h3.symm⟩
          trans := fun h12 h23 ↦ by
            rcases h12 with rfl | ⟨hp, hq, hpq⟩
            · exact h23
            · rcases h23 with rfl | ⟨_, hr, hqr⟩
              · exact Or.inr ⟨hp, hq, hpq⟩
              · exact Or.inr ⟨hp, hr, hpq.trans hqr⟩ } }
  eq_or_endpoints := fun | Or.inl h => Or.inl h | Or.inr ⟨hp, hq, _⟩ => Or.inr ⟨hp, hq⟩
private noncomputable abbrev DyadicGraph := toMetricGraph dyadicSegmentFamily dyadicEndpointSetoid
private noncomputable def dyadicVertexEquiv :
    GraphVertex dyadicSegmentFamily dyadicEndpointSetoid ≃ ℕ where
  toFun v := Quotient.liftOn v.1 dyadicEndpointIdx fun p q hpq ↦ by
    change dyadicRel p q at hpq; rcases hpq with rfl | ⟨_, _, h⟩ <;> [rfl; exact h]
  invFun := srcGraphVertex dyadicSegmentFamily dyadicEndpointSetoid
  left_inv := fun ⟨_, p, hp, rfl⟩ ↦ by
    ext; change segmentProj _ _ _ = segmentProj _ _ p; rw [segmentProj_eq_iff]
    refine Or.inr ⟨dyadicSegmentFamily.isSegmentEndpoint_leftEndpoint _, hp, ?_⟩
    change dyadicEndpointIdx (dyadicSegmentFamily.leftEndpoint (dyadicEndpointIdx p)) =
      dyadicEndpointIdx p
    simp [dyadicEndpointIdx, SegmentFamily.leftEndpoint, dyadicSegmentFamily]
  right_inv n := by
    change dyadicEndpointIdx (dyadicSegmentFamily.leftEndpoint n) = n
    simp [dyadicEndpointIdx, SegmentFamily.leftEndpoint, dyadicSegmentFamily]
private lemma dyadicVertexEquiv_src (n : ℕ) : dyadicVertexEquiv (DyadicGraph.src n) = n :=
  dyadicVertexEquiv.right_inv n
private lemma dyadicVertexEquiv_tgt (n : ℕ) : dyadicVertexEquiv (DyadicGraph.tgt n) = n + 1 := by
  change dyadicEndpointIdx (dyadicSegmentFamily.rightEndpoint n) = n + 1
  dsimp only [dyadicEndpointIdx, SegmentFamily.rightEndpoint, dyadicSegmentFamily]; simp
private lemma dyadic_src_tgt_succ (n : ℕ) : DyadicGraph.tgt n = DyadicGraph.src (n + 1) :=
  dyadicVertexEquiv.injective (by rw [dyadicVertexEquiv_tgt, dyadicVertexEquiv_src])
private lemma dyadic_edgeLen_eq (n : ℕ) : DyadicGraph.edgeLen n = (1 / 2 : ℝ) ^ (n + 1) := by
  change dyadicSegmentFamily.segLen n = _; simp [SegmentFamily.segLen, dyadicSegmentFamily]
private lemma dyadic_walk_from_zero :
    ∀ n : ℕ, Nonempty (DyadicGraph.Walk (dyadicVertexEquiv.symm 0) (dyadicVertexEquiv.symm n))
  | 0 => ⟨.nil _⟩
  | n + 1 => let ⟨p⟩ := dyadic_walk_from_zero n
    ⟨p.append (.consFwd n rfl (dyadic_src_tgt_succ n) (.nil _))⟩
private def dyadicParity (m : ℕ) : ∀ {a b}, DyadicGraph.Walk a b → Bool
  | _, _, .nil _ => false
  | _, _, .consFwd e _ _ q | _, _, .consBwd e _ _ q => xor (decide (e = m)) (dyadicParity m q)
private lemma dyadicParity_eq_false_of_notMem (m : ℕ) :
    ∀ {a b} (p : DyadicGraph.Walk a b), m ∉ p.edges → dyadicParity m p = false
  | _, _, .nil _, _ => rfl
  | _, _, .consFwd _ _ _ q, hp | _, _, .consBwd _ _ _ q, hp => by
    rw [MetricGraph.Walk.edges_def, List.mem_cons, not_or] at hp
    simp [dyadicParity, Ne.symm hp.1, dyadicParity_eq_false_of_notMem m q hp.2]
private lemma xor_decide_step (m e : ℕ) :
    xor (decide (m + 1 ≤ e)) (decide (e = m)) = decide (m + 1 ≤ e + 1) := by
  by_cases hem : e = m
  · subst hem; rw [decide_eq_false (by omega), decide_eq_true rfl, decide_eq_true (by omega)]; rfl
  · by_cases hle : m + 1 ≤ e
    · rw [decide_eq_true hle, decide_eq_false hem, decide_eq_true (by omega)]; rfl
    · rw [decide_eq_false hle, decide_eq_false hem, decide_eq_false (by omega)]; rfl
private lemma dyadicParity_spec (m : ℕ) :
    ∀ {a b} (p : DyadicGraph.Walk a b),
      decide (m + 1 ≤ dyadicVertexEquiv b) =
        xor (decide (m + 1 ≤ dyadicVertexEquiv a)) (dyadicParity m p)
  | _, _, .nil _ => by simp [dyadicParity]
  | _, _, .consFwd e hs ht q => by
    rw [dyadicParity_spec m q, dyadicParity, ← Bool.xor_assoc]
    have h1 : dyadicVertexEquiv _ = e := hs ▸ dyadicVertexEquiv_src e
    have h2 : dyadicVertexEquiv _ = e + 1 := ht ▸ dyadicVertexEquiv_tgt e
    rw [h1, h2, xor_decide_step]
  | _, _, .consBwd e ht hs q => by
    rw [dyadicParity_spec m q, dyadicParity, ← Bool.xor_assoc]
    have h1 : dyadicVertexEquiv _ = e + 1 := ht ▸ dyadicVertexEquiv_tgt e
    have h2 : dyadicVertexEquiv _ = e := hs ▸ dyadicVertexEquiv_src e
    rw [h1, h2, ← xor_decide_step m e]; cases decide (m + 1 ≤ e) <;> cases decide (e = m) <;>
      cases dyadicParity m q <;> rfl
/-- `(dyadicSegmentFamily, dyadicEndpointSetoid)` is a genuine segment-glued metric tree. -/
theorem isSegmentTree_dyadicSegmentFamily :
    IsSegmentTree dyadicSegmentFamily dyadicEndpointSetoid := by
  refine ⟨⟨⟨dyadicVertexEquiv.symm 0⟩, fun u v ↦ ?_⟩, fun u p hp ↦ ?_⟩
  · obtain ⟨pu⟩ := dyadic_walk_from_zero (dyadicVertexEquiv u)
    obtain ⟨pv⟩ := dyadic_walk_from_zero (dyadicVertexEquiv v)
    rw [dyadicVertexEquiv.symm_apply_apply] at pu pv; exact ⟨pu.reverse.append pv⟩
  · cases p with
    | nil _ => rfl
    | consFwd e hs ht q =>
      rw [MetricGraph.Walk.edges_consFwd, List.nodup_cons] at hp
      have hspec := dyadicParity_spec e (.consFwd e hs ht q)
      simp [dyadicParity, dyadicParity_eq_false_of_notMem e q hp.1] at hspec
    | consBwd e ht hs q =>
      rw [MetricGraph.Walk.edges_consBwd, List.nodup_cons] at hp
      have hspec := dyadicParity_spec e (.consBwd e ht hs q)
      simp [dyadicParity, dyadicParity_eq_false_of_notMem e q hp.1] at hspec
instance instFactIsSegmentTreeDyadic :
    Fact (IsSegmentTree dyadicSegmentFamily dyadicEndpointSetoid) :=
  ⟨isSegmentTree_dyadicSegmentFamily⟩
private lemma exists_surjective_fin_two_dyadic (v : GraphVertex dyadicSegmentFamily
    dyadicEndpointSetoid) : ∃ f : Fin 2 → DyadicGraph.IncidHalfEdge v, Function.Surjective f := by
  let n := dyadicVertexEquiv v
  have hs0 : DyadicGraph.src n = v := dyadicVertexEquiv.injective (dyadicVertexEquiv_src n)
  refine ⟨fun i ↦ if i = 0 then .outEdge n hs0 else if hn : n = 0 then .outEdge n hs0
    else .inEdge (n - 1) (dyadicVertexEquiv.injective
      (by rw [dyadicVertexEquiv_tgt]; change n - 1 + 1 = n; omega)), ?_⟩
  rintro (⟨e, hs⟩ | ⟨e, ht⟩ | ⟨r, _⟩)
  · have he : e = n := by rw [← dyadicVertexEquiv_src e, hs]
    subst he; exact ⟨0, rfl⟩
  · have he : e + 1 = n := by rw [← dyadicVertexEquiv_tgt e, ht]
    have hn0 : n ≠ 0 := by omega
    have he' : e = n - 1 := by omega
    subst he'; exact ⟨1, by simp [show (1 : Fin 2) ≠ 0 by decide, hn0]⟩
  · exact Empty.elim r
private lemma dist_dyadic_zero_vertex_le (n : ℕ) :
    dist (MetricGraph.Point.vertex (dyadicVertexEquiv.symm 0) : DyadicGraph.Point)
      (.vertex (dyadicVertexEquiv.symm n)) ≤ 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : dist (MetricGraph.Point.vertex (dyadicVertexEquiv.symm k) : DyadicGraph.Point)
        (.vertex (dyadicVertexEquiv.symm (k + 1))) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      have hraw := DyadicGraph.dist_src_tgt_le_edgeLen k
      rw [dyadic_src_tgt_succ k, dyadic_edgeLen_eq k] at hraw; exact hraw
    linarith [dist_triangle
      (MetricGraph.Point.vertex (dyadicVertexEquiv.symm 0) : DyadicGraph.Point)
      (.vertex (dyadicVertexEquiv.symm k)) (.vertex (dyadicVertexEquiv.symm (k + 1))),
      show (1 - (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ (k + 1) by ring]
private lemma dist_dyadic_zero_vertex_eq (n : ℕ) :
    dist (MetricGraph.Point.vertex (dyadicVertexEquiv.symm 0) : DyadicGraph.Point)
      (.vertex (dyadicVertexEquiv.symm n)) = 1 - (1 / 2 : ℝ) ^ n := by
  refine le_antisymm (dist_dyadic_zero_vertex_le n) ?_
  let fV (v : GraphVertex dyadicSegmentFamily dyadicEndpointSetoid) : ℝ :=
    1 - (1 / 2 : ℝ) ^ (dyadicVertexEquiv v)
  let fE (k : ℕ) (t : ℝ) : ℝ := 1 - (1 / 2 : ℝ) ^ k + t
  have hE0 : ∀ k, fE k 0 = fV (DyadicGraph.src k) := fun k ↦ by
    dsimp only [fE, fV]; rw [dyadicVertexEquiv_src, add_zero]
  have hEl : ∀ k, fE k (DyadicGraph.edgeLen k) = fV (DyadicGraph.tgt k) := fun k ↦ by
    dsimp only [fE, fV]; rw [dyadic_edgeLen_eq, dyadicVertexEquiv_tgt]; ring
  have hb := DyadicGraph.abs_sub_le_dist_of_edge_ray_lipschitz
    (f := DyadicGraph.mkFun fV fE Empty.elim)
    (fun k s hs t ht ↦ by
      rw [DyadicGraph.mkFun_edgeMap fV fE Empty.elim k (hE0 k) (hEl k) hs,
        DyadicGraph.mkFun_edgeMap fV fE Empty.elim k (hE0 k) (hEl k) ht]; simp [fE])
    (fun r ↦ Empty.elim r) (.vertex (dyadicVertexEquiv.symm 0))
    (.vertex (dyadicVertexEquiv.symm n))
  have h0 : DyadicGraph.mkFun fV fE Empty.elim (.vertex (dyadicVertexEquiv.symm 0)) = 0 := by
    simp [fV]
  have hn : DyadicGraph.mkFun fV fE Empty.elim (.vertex (dyadicVertexEquiv.symm n)) =
      1 - (1 / 2 : ℝ) ^ n := by simp [fV]
  rw [h0, hn, sub_zero] at hb; exact (le_abs_self _).trans hb
private lemma dist_dyadic_zero_lt_one (x : DyadicGraph.Point) :
    dist (MetricGraph.Point.vertex (dyadicVertexEquiv.symm 0) : DyadicGraph.Point) x < 1 := by
  cases x with
  | ray r _ => exact Empty.elim r
  | vertex v =>
    have hv := dist_dyadic_zero_vertex_eq (dyadicVertexEquiv v)
    rw [dyadicVertexEquiv.symm_apply_apply] at hv; rw [hv]
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (dyadicVertexEquiv v) by positivity]
  | edge k t =>
    have hsrc_eq : DyadicGraph.src k = dyadicVertexEquiv.symm k := rfl
    have h1 : dist (MetricGraph.Point.vertex (dyadicVertexEquiv.symm k) : DyadicGraph.Point)
        (.edge k t) ≤ t.1 := by
      have hraw := DyadicGraph.dist_edgeMap_le k 0 t.1
      rwa [DyadicGraph.edgeMap_zero k, DyadicGraph.edgeMap_coe_Ioo k t, sub_zero,
        abs_of_pos t.2.1, hsrc_eq] at hraw
    have ht_lt : t.1 < (1 / 2 : ℝ) ^ (k + 1) := dyadic_edgeLen_eq k ▸ t.2.2
    linarith [dist_triangle
      (MetricGraph.Point.vertex (dyadicVertexEquiv.symm 0) : DyadicGraph.Point)
      (.vertex (dyadicVertexEquiv.symm k)) (.edge k t), dist_dyadic_zero_vertex_le k,
      show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) by positivity,
      show (1 - (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ (k + 1) by ring]
/-- Counterexample witnessing that a segment-glued metric tree with every vertex of finite degree
($\le 2$) need not be proper (`¬ ProperSpace`) when segment lengths tend to zero. -/
theorem not_properSpace_dyadicSegmentTree :
    (toMetricGraph dyadicSegmentFamily dyadicEndpointSetoid).IsLocallyFinite ∧
      (∀ v, (toMetricGraph dyadicSegmentFamily dyadicEndpointSetoid).vertexDegree v ≤ 2) ∧
      ¬ ProperSpace (SegmentMetricSpace dyadicSegmentFamily dyadicEndpointSetoid) :=
  ⟨fun v ↦ let ⟨f, hf⟩ := exists_surjective_fin_two_dyadic v; Finite.of_surjective f hf,
   fun v ↦ by
     obtain ⟨f, hf⟩ := exists_surjective_fin_two_dyadic v
     rw [(toMetricGraph dyadicSegmentFamily dyadicEndpointSetoid).vertexDegree_def]
     exact (Nat.card_le_card_of_surjective f hf).trans_eq (by simp),
   fun _ ↦ by
     let iso := SegmentMetricSpace.isometryEquivPoint dyadicSegmentFamily dyadicEndpointSetoid
     have _ : ProperSpace DyadicGraph.Point := properSpace_of_isometryEquiv iso
     let v₀ : DyadicGraph.Point := .vertex (dyadicVertexEquiv.symm 0)
     have hball : Metric.closedBall v₀ 1 = Set.univ := Set.eq_univ_of_forall fun x ↦ by
       rw [Metric.mem_closedBall, dist_comm]; exact (dist_dyadic_zero_lt_one x).le
     have hcomp : IsCompact (Set.univ : Set DyadicGraph.Point) := hball ▸ isCompact_closedBall v₀ 1
     obtain ⟨x₀, -, hx₀⟩ := hcomp.exists_isMaxOn ⟨v₀, trivial⟩
       (continuous_const.dist continuous_id).continuousOn
     obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr (dist_dyadic_zero_lt_one x₀))
       (by norm_num : (1 / 2 : ℝ) < 1)
     have hmax : dist v₀ (.vertex (dyadicVertexEquiv.symm n)) ≤ dist v₀ x₀ := hx₀ trivial
     rw [dist_dyadic_zero_vertex_eq n] at hmax; linarith⟩
end PropernessAndDyadicCounterexample

/-! ### 6. Connectedness of $r$-Neighborhoods of Correspondence Images in Intrinsic Spaces -/
section IntrinsicNeighborhoodConnectedness
private lemma isPathConnected_ball_of_isLengthSpace {G : Type*} [PseudoMetricSpace G]
    [TauCeti.IsLengthSpace G] (a : G) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball a r) := by
  refine ⟨a, Metric.mem_ball_self hr, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm] at hy
  obtain ⟨γ, hγ, hvar⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal hy
  refine ⟨{ toFun := (Set.Icc (0 : ℝ) 1).domRestrict γ
            continuous_toFun := hγ.continuousOn.domRestrict
            source' := hγ.source, target' := hγ.target }, fun t ↦ ?_⟩
  change dist (γ t.1) a < r
  have hed : edist (γ t.1) a < ENNReal.ofReal r := by
    rw [← hγ.source]; exact (eVariationOn.edist_le γ t.2 ⟨le_rfl, zero_le_one⟩).trans_lt hvar
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hed
private lemma cthickening_subset_closure_thickening_of_isLengthSpace {G : Type*}
    [PseudoMetricSpace G] [TauCeti.IsLengthSpace G] {A : Set G} (hAne : A.Nonempty) {r : ℝ}
    (hr : 0 < r) : Metric.cthickening r A ⊆ closure (Metric.thickening r A) := by
  intro y hy
  rw [TauCeti.mem_cthickening_iff_infDist_le hAne hr.le] at hy; rw [Metric.mem_closure_iff]
  intro ε hε; let δ : ℝ := min (r / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hε)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  obtain ⟨a, ha, hya⟩ := (Metric.infDist_lt_iff hAne).mp (by linarith : Metric.infDist y A < r + δ)
  by_cases hay : dist a y < r
  · exact ⟨y, Metric.mem_thickening_iff.mpr ⟨a, ha, by rwa [dist_comm]⟩, by simpa using hε⟩
  push Not at hay; rw [dist_comm] at hya
  obtain ⟨γ, hγ, hvar⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal hya
  have hg_cont : ContinuousOn (fun t : ℝ ↦ dist a (γ t)) (Set.Icc 0 1) :=
    continuous_const.dist continuous_id |>.comp_continuousOn hγ.continuousOn
  obtain ⟨t₀, ht₀, hdist_t₀⟩ := intermediate_value_Icc zero_le_one hg_cont
    (by rw [hγ.source, hγ.target, dist_self]; exact ⟨by linarith, by linarith⟩ :
      r - δ ∈ Set.Icc (dist a (γ 0)) (dist a (γ 1)))
  dsimp only at hdist_t₀
  refine ⟨γ t₀, Metric.mem_thickening_iff.mpr ⟨a, ha, by rw [dist_comm]; linarith⟩, ?_⟩
  let u : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then t₀ else 1
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun
    | 0 => ht₀.1 | 1 => ht₀.2 | (_ + 2) => le_rfl
  have hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := fun
    | 0 => ⟨le_rfl, zero_le_one⟩ | 1 => ht₀ | (_ + 2) => ⟨zero_le_one, le_rfl⟩
  have hsum := (eVariationOn.sum_le (f := γ) (n := 2) hu_mono hu_mem).trans_lt hvar
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  change edist (γ t₀) (γ 0) + edist (γ 1) (γ t₀) < ENNReal.ofReal (r + δ) at hsum
  rw [hγ.source, hγ.target, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_lt_ofReal_iff (by positivity), dist_comm (γ t₀) a, hdist_t₀] at hsum
  linarith [min_le_right (r / 2) (ε / 2)]
/-- Open $r$-thickening connectedness: in any intrinsic length space `G`, if `R` is a
correspondence from `G` to a subset `X ⊆ G` with extended distortion `< ENNReal.ofReal r` and
`S ⊆ G` is connected, then `Metric.thickening r (Subtype.val '' SetRel.image R S)` is connected. -/
theorem isConnected_thickening_image_of_isLengthSpace {G : Type*} [PseudoMetricSpace G]
    [TauCeti.IsLengthSpace G] {X : Set G} {R : Set (G × X)} (hR : Metric.IsCorrespondence R)
    {r : ℝ} (hdis : Metric.edistortion R < ENNReal.ofReal r) {S : Set G} (hS : IsConnected S) :
    IsConnected (Metric.thickening r (Subtype.val '' SetRel.image R S)) := by
  let RS : Set G := Subtype.val '' SetRel.image R S
  have hr : 0 < r := ENNReal.ofReal_pos.mp (zero_le.trans_lt hdis)
  have hfin : Metric.edistortion R ≠ ⊤ := ne_top_of_lt hdis
  let σ : ℝ := Metric.distortion R
  have hδ : 0 < r - σ := sub_pos.mpr
    ((ENNReal.ofReal_lt_ofReal_iff hr).mp ((Metric.ofReal_distortion hfin).trans_lt hdis))
  have hpair : ∀ {s₁ s₂ : G} {x₁ x₂ : X}, (s₁, x₁) ∈ R → (s₂, x₂) ∈ R →
      dist x₁.1 x₂.1 ≤ dist s₁ s₂ + σ := fun {s₁ s₂ x₁ x₂} h1 h2 ↦ by
    have hb := Metric.abs_dist_sub_le_distortion hfin h1 h2
    have hneg := (neg_le_abs _).trans hb
    dsimp only at hneg; rw [Subtype.dist_eq] at hneg; linarith
  obtain ⟨s₀, hs₀⟩ := hS.nonempty; obtain ⟨x₀, hx₀⟩ := hR.exists_right s₀
  have hV_eq : Metric.thickening r RS = ⋃ x ∈ RS, Metric.ball x r :=
    Metric.thickening_eq_biUnion_ball
  refine ⟨⟨x₀.1, Metric.self_subset_thickening hr RS ⟨x₀, ⟨s₀, hs₀, hx₀⟩, rfl⟩⟩, ?_⟩
  intro U W hU hW hcov hU_ne hW_ne
  by_contra hdisj_UW; rw [Set.not_nonempty_iff_eq_empty] at hdisj_UW
  have hball_sub : ∀ {A B : Set G}, IsOpen A → IsOpen B →
      Metric.thickening r RS ⊆ A ∪ B → Metric.thickening r RS ∩ (A ∩ B) = ∅ →
      ∀ {x : G}, x ∈ RS → x ∈ A → Metric.ball x r ⊆ A :=
    fun {A B} hA hB hAB hAB_empty {x} hx hxA y hy ↦ by
      have hb_sub : Metric.ball x r ⊆ Metric.thickening r RS := by
        rw [hV_eq]; exact Set.subset_biUnion_of_mem (u := fun z ↦ Metric.ball z r) hx
      by_contra hyA
      obtain ⟨z, hzB, hzAB⟩ := (isPathConnected_ball_of_isLengthSpace x hr).isConnected
        |>.isPreconnected A B hA hB (hb_sub.trans hAB)
        ⟨x, Metric.mem_ball_self hr, hxA⟩ ⟨y, hy, (hAB (hb_sub hy)).resolve_left hyA⟩
      exact Set.eq_empty_iff_forall_notMem.mp hAB_empty z ⟨hb_sub hzB, hzAB⟩
  have hUW_symm : Metric.thickening r RS ∩ (W ∩ U) = ∅ := by rwa [Set.inter_comm W U]
  let G_of (A : Set G) : Set G :=
    ⋃ (s : G) (_ : s ∈ S ∧ ∃ x : X, (s, x) ∈ R ∧ x.1 ∈ A), Metric.ball s (r - σ)
  have hS_hit : ∀ {A B : Set G}, IsOpen A → IsOpen B →
      Metric.thickening r RS ⊆ A ∪ B → Metric.thickening r RS ∩ (A ∩ B) = ∅ →
      (Metric.thickening r RS ∩ A).Nonempty → (S ∩ G_of A).Nonempty :=
    fun {A B} hA hB hAB hAB_empty ⟨z, hzV, hzA⟩ ↦ by
      rw [hV_eq] at hzV; obtain ⟨x, hxRS, hzx⟩ := Set.mem_iUnion₂.mp hzV
      have hxA : x ∈ A := (hAB (Metric.self_subset_thickening hr RS hxRS)).resolve_right fun hxB ↦
        Set.eq_empty_iff_forall_notMem.mp hAB_empty z
          ⟨by rw [hV_eq]; exact Set.mem_biUnion hxRS hzx, hzA,
            hball_sub hB hA (Set.union_comm A B ▸ hAB) (Set.inter_comm A B ▸ hAB_empty) hxRS hxB
              hzx⟩
      obtain ⟨x', ⟨s, hs, hsx'⟩, rfl⟩ := hxRS
      exact ⟨s, hs, Set.mem_iUnion₂.mpr ⟨s, ⟨hs, x', hsx', hxA⟩, Metric.mem_ball_self hδ⟩⟩
  have hS_cov : S ⊆ G_of U ∪ G_of W := fun s hs ↦ by
    obtain ⟨x, hx⟩ := hR.exists_right s
    rcases hcov (Metric.self_subset_thickening hr RS ⟨x, ⟨s, hs, hx⟩, rfl⟩) with hxU | hxW
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨s, ⟨hs, x, hx, hxU⟩, Metric.mem_ball_self hδ⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨s, ⟨hs, x, hx, hxW⟩, Metric.mem_ball_self hδ⟩)
  obtain ⟨t, htS, htGU, htGW⟩ := hS.isPreconnected (G_of U) (G_of W)
    (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball)
    (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball) hS_cov
    (hS_hit hU hW hcov hdisj_UW hU_ne)
    (hS_hit hW hU (Set.union_comm U W ▸ hcov) hUW_symm hW_ne)
  obtain ⟨s₁, ⟨hs₁, x₁, hx₁, hx₁U⟩, hts₁⟩ := Set.mem_iUnion₂.mp htGU
  obtain ⟨s₂, ⟨hs₂, x₂, hx₂, hx₂W⟩, hts₂⟩ := Set.mem_iUnion₂.mp htGW
  obtain ⟨y, hty⟩ := hR.exists_right t
  have hyU : y.1 ∈ U := hball_sub hU hW hcov hdisj_UW ⟨x₁, ⟨s₁, hs₁, hx₁⟩, rfl⟩ hx₁U <| by
    rw [Metric.mem_ball, dist_comm]
    linarith [hpair hx₁ hty,
      show dist s₁ t < r - σ by simpa [Metric.mem_ball, dist_comm] using hts₁]
  have hyW : y.1 ∈ W := hball_sub hW hU (Set.union_comm U W ▸ hcov) hUW_symm
    ⟨x₂, ⟨s₂, hs₂, hx₂⟩, rfl⟩ hx₂W <| by
      rw [Metric.mem_ball, dist_comm]
      linarith [hpair hx₂ hty,
        show dist s₂ t < r - σ by simpa [Metric.mem_ball, dist_comm] using hts₂]
  exact Set.eq_empty_iff_forall_notMem.mp hdisj_UW y.1
    ⟨Metric.self_subset_thickening hr RS ⟨y, ⟨t, htS, hty⟩, rfl⟩, hyU, hyW⟩
/-- Closed-ball union connectedness: in any intrinsic length space `G`, if `R` is a correspondence
from `G` to `X ⊆ G` with extended distortion `< ENNReal.ofReal r` and `S ⊆ G` is connected, then
`Metric.closedBallUnion r (Subtype.val '' SetRel.image R S)` is connected. -/
theorem isConnected_closedBallUnion_image_of_isLengthSpace {G : Type*} [PseudoMetricSpace G]
    [TauCeti.IsLengthSpace G] {X : Set G} {R : Set (G × X)} (hR : Metric.IsCorrespondence R)
    {r : ℝ} (hdis : Metric.edistortion R < ENNReal.ofReal r) {S : Set G} (hS : IsConnected S) :
    IsConnected (Metric.closedBallUnion r (Subtype.val '' SetRel.image R S)) := by
  let RS : Set G := Subtype.val '' SetRel.image R S
  have hr : 0 < r := ENNReal.ofReal_pos.mp (zero_le.trans_lt hdis)
  obtain ⟨s₀, hs₀⟩ := hS.nonempty; obtain ⟨x₀, hx₀⟩ := hR.exists_right s₀
  have hRS_ne : RS.Nonempty := ⟨x₀.1, x₀, ⟨s₀, hs₀, hx₀⟩, rfl⟩
  exact (isConnected_thickening_image_of_isLengthSpace hR hdis hS).subset_closure
    (fun y hy ↦ let ⟨a, ha, hya⟩ := Metric.mem_thickening_iff.mp hy
      Metric.mem_closedBallUnion_iff.mpr ⟨a, ha, hya.le⟩)
    (Set.Subset.trans (fun y hy ↦ let ⟨a, ha, hya⟩ := Metric.mem_closedBallUnion_iff.mp hy
      Metric.mem_cthickening_of_dist_le y a r RS ha hya)
        (cthickening_subset_closure_thickening_of_isLengthSpace hRS_ne hr))
/-- Intrinsic neighborhood connectedness: for `X ⊆ G` in an intrinsic length space `G`, a
correspondence `R` between `G` and `X` with `edistortion R < ENNReal.ofReal r`, and connected
`S ⊆ G`, $\{y \in G : \mathrm{infEDist}(y, R(S)) \le \mathrm{ENNReal.ofReal}(r)\}$ is connected. -/
theorem isConnected_closedNeighborhood_image_of_isLengthSpace {G : Type*} [PseudoMetricSpace G]
    [TauCeti.IsLengthSpace G] {X : Set G} {R : Set (G × X)} (hR : Metric.IsCorrespondence R)
    {r : ℝ} (hdis : Metric.edistortion R < ENNReal.ofReal r) {S : Set G} (hS : IsConnected S) :
    IsConnected {y : G | Metric.infEDist y (Subtype.val '' SetRel.image R S) ≤
      ENNReal.ofReal r} := by
  let RS : Set G := Subtype.val '' SetRel.image R S
  have hr : 0 < r := ENNReal.ofReal_pos.mp (zero_le.trans_lt hdis)
  obtain ⟨s₀, hs₀⟩ := hS.nonempty; obtain ⟨x₀, hx₀⟩ := hR.exists_right s₀
  have hRS_ne : RS.Nonempty := ⟨x₀.1, x₀, ⟨s₀, hs₀, hx₀⟩, rfl⟩
  change IsConnected (Metric.cthickening r RS)
  exact (isConnected_thickening_image_of_isLengthSpace hR hdis hS).subset_closure
    (Metric.thickening_subset_cthickening r RS)
    (cthickening_subset_closure_thickening_of_isLengthSpace hRS_ne hr)
/-- Preconnectedness form of `isConnected_closedNeighborhood_image_of_isLengthSpace`. -/
theorem isPreconnected_closedNeighborhood_image_of_isLengthSpace {G : Type*} [PseudoMetricSpace G]
    [TauCeti.IsLengthSpace G] {X : Set G} {R : Set (G × X)} (hR : Metric.IsCorrespondence R)
    {r : ℝ} (hdis : Metric.edistortion R < ENNReal.ofReal r) {S : Set G} (hS : IsPreconnected S) :
    IsPreconnected {y : G | Metric.infEDist y (Subtype.val '' SetRel.image R S) ≤
      ENNReal.ofReal r} := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact fun _ _ _ _ _ ⟨y, hy, _⟩ ↦ absurd hy (by simp)
  · exact (isConnected_closedNeighborhood_image_of_isLengthSpace hR hdis ⟨hSne, hS⟩).isPreconnected
/-- Real-distortion formulation of `isConnected_closedNeighborhood_image_of_isLengthSpace`. -/
theorem isConnected_closedNeighborhood_image_of_distortion_lt {G : Type*} [PseudoMetricSpace G]
    [TauCeti.IsLengthSpace G] {X : Set G} {R : Set (G × X)} (hR : Metric.IsCorrespondence R)
    (hfin : Metric.edistortion R ≠ ⊤) {r : ℝ} (hdis : Metric.distortion R < r) {S : Set G}
    (hS : IsConnected S) :
    IsConnected {y : G | Metric.infEDist y (Subtype.val '' SetRel.image R S) ≤
      ENNReal.ofReal r} :=
  isConnected_closedNeighborhood_image_of_isLengthSpace hR
    ((Metric.ofReal_distortion hfin).symm.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff ((Metric.distortion_nonneg R).trans_lt hdis)).mpr hdis)) hS
/-- Specialization of `isConnected_closedNeighborhood_image_of_isLengthSpace` to geodesic spaces. -/
theorem isConnected_closedNeighborhood_image_of_isGeodesicSpace {G : Type*} [MetricSpace G]
    [TauCeti.IsGeodesicSpace G] {X : Set G} {R : Set (G × X)} (hR : Metric.IsCorrespondence R)
    {r : ℝ} (hdis : Metric.edistortion R < ENNReal.ofReal r) {S : Set G} (hS : IsConnected S) :
    IsConnected {y : G | Metric.infEDist y (Subtype.val '' SetRel.image R S) ≤
      ENNReal.ofReal r} :=
  isConnected_closedNeighborhood_image_of_isLengthSpace hR hdis hS
/-- Sharpness witness showing that in $G = [0, 2]$, the subspace closed $r$-neighborhood inside
$X = \{0, 2\} \subseteq G$ fails connectedness even for $\mathrm{dis}\, R = 2 < 3 = r$. -/
theorem not_isConnected_subspace_closedNeighborhood_witness :
    let G := Set.Icc (0 : ℝ) 2
    let p₀ : G := ⟨0, Set.left_mem_Icc.mpr (by norm_num)⟩
    let p₂ : G := ⟨2, Set.right_mem_Icc.mpr (by norm_num)⟩
    let X : Set G := {p₀, p₂}
    let R : Set (G × X) := Set.univ
    Metric.IsCorrespondence R ∧ Metric.edistortion R < ENNReal.ofReal 3 ∧
      IsConnected (Set.univ : Set G) ∧
      ¬ IsConnected {x : X | Metric.infEDist x (SetRel.image R (Set.univ : Set G)) ≤
        ENNReal.ofReal 3} := by
  intro G p₀ p₂ X R; have hx0 : p₀ ∈ X := Or.inl rfl; have hx2 : p₂ ∈ X := Or.inr rfl
  refine ⟨⟨fun _ ↦ ⟨⟨p₀, hx0⟩, trivial⟩, fun _ ↦ ⟨p₀, trivial⟩⟩, ?_, ?_, ?_⟩
  · refine (Metric.edistortion_le_iff.mpr fun ⟨s₁, x₁⟩ _ ⟨s₂, x₂⟩ _ ↦ ?_).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num : (2 : ℝ) < 3))
    rw [edist_dist, Real.dist_eq]; refine ENNReal.ofReal_le_ofReal ?_
    dsimp only
    have hd₁ : dist s₁ s₂ ≤ 2 := abs_le.mpr
      ⟨by linarith [s₁.2.1, s₂.2.2], by linarith [s₁.2.2, s₂.2.1]⟩
    have hd₂ : dist x₁ x₂ ≤ 2 := abs_le.mpr
      ⟨by linarith [x₁.1.2.1, x₂.1.2.2], by linarith [x₁.1.2.2, x₂.1.2.1]⟩
    exact abs_le.mpr ⟨by linarith [dist_nonneg (x := s₁) (y := s₂)],
      by linarith [dist_nonneg (x := x₁) (y := x₂)]⟩
  · have : ConnectedSpace G := Subtype.connectedSpace (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 2))
    exact isConnected_univ
  · have himg : SetRel.image R (Set.univ : Set G) = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ ⟨p₀, trivial, trivial⟩
    have hnbhd : {x : X | Metric.infEDist x (SetRel.image R (Set.univ : Set G)) ≤
        ENNReal.ofReal 3} = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      rw [himg]; change Metric.infEDist x Set.univ ≤ ENNReal.ofReal 3
      exact (Metric.infEDist_le_edist_of_mem (Set.mem_univ x)).trans (by simp)
    rw [hnbhd]; intro hconn
    let U : Set X := {x : X | x.1.1 < 1}; let W : Set X := {x : X | 1 < x.1.1}
    obtain ⟨z, -, hzU, hzW⟩ := hconn.isPreconnected U W
      (isOpen_lt (continuous_subtype_val.comp continuous_subtype_val) continuous_const)
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_subtype_val))
      (by rintro ⟨_, rfl | rfl⟩ -
          · exact Or.inl (by change (0 : ℝ) < 1; norm_num)
          · exact Or.inr (by change (1 : ℝ) < 2; norm_num))
      ⟨⟨p₀, hx0⟩, trivial, by change (0 : ℝ) < 1; norm_num⟩
      ⟨⟨p₂, hx2⟩, trivial, by change (1 : ℝ) < 2; norm_num⟩
    change z.1.1 < 1 at hzU; change 1 < z.1.1 at hzW; linarith
end IntrinsicNeighborhoodConnectedness
end Papers.arxiv_2412_18888
