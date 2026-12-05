module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Maike Buchin, Joachim
   Gudmundsson, Aleksandr Popov, Sampson Wong, "Map-Matching Queries under Fréchet Distance on
   Low-Density Spanners", arXiv:2407.19304, https://arxiv.org/abs/2407.19304. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19304.MainTheoremAux

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge Projection Point and Exact Zero-Distance Map-Matching Check

This module formalizes `edgeProjPoint` and the exact zero-distance test `MapMatchingDS.mmqZeroMatch`
for **Theorem 1 (`thm:main`)** of `arXiv:2407.19304`, proving:

* `dist_edgeProjPoint_le` and `embed_edgeProjPoint_of_mem`: metric-graph projection onto any edge
  within Euclidean distance `dist (embed x) q`.
* `mem_zeroPoints_iff`: `ds.zeroPoints q` equals the exact set `{x | P.embed hconn x = q}`.
* `mmqZeroMatch_iff`: `ds.mmqZeroMatch Q = true ↔ minMetricGraphFrechet P hconn Q.eval = 0`,
  using compactness of `SimpleGraph.MetricGraph` and boundary-edge adjustment.
* `mmqZeroMatchSteps_le`: `O(φ · (λ / ε) · m √n)` step count.
-/

public section

open scoped unitInterval

namespace Papers.arxiv_2407_19304

/-! ### Edge projection point and exact zero-distance check (`mmqZeroMatch`) -/

/-- Closest metric-graph point on edge `e` to a planar query point `q : Point2`. -/
noncomputable def edgeProjPoint {V : Type*} (P : GeometricGraph V) (hconn : P.graph.Connected)
    (q : Point2) (e : Sym2 V) : SimpleGraph.MetricGraph (P.toWeightedGraph hconn) := by
  classical
  exact if he : e ∈ P.graph.edgeSet then
    have hex : ∃ uv : V × V, s(uv.1, uv.2) = e := by
      induction e using Sym2.ind with | _ u v => exact ⟨(u, v), rfl⟩
    let uv := Classical.choose hex
    have huv : s(uv.1, uv.2) = e := Classical.choose_spec hex
    have hadj : P.graph.Adj uv.1 uv.2 := by rw [← huv] at he; exact he
    SimpleGraph.MetricGraph.edgePoint (⟨(uv.1, uv.2), hadj⟩ : (P.toWeightedGraph hconn).graph.Dart)
      (segProjParam q (P.pos uv.1) (P.pos uv.2))
  else
    SimpleGraph.MetricGraph.vertex (Classical.choice hconn.nonempty)

/-- For any metric-graph point `x = edgePoint d s` on edge `e = d.edge`, the metric-graph distance
from `edgeProjPoint P hconn q e` to `x` is at most the Euclidean distance `dist (embed x) q`. -/
theorem dist_edgeProjPoint_le {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) (q : Point2)
    (d : (P.toWeightedGraph hconn).graph.Dart) (s : unitInterval) :
    dist (edgeProjPoint P hconn q d.edge) (SimpleGraph.MetricGraph.edgePoint d s) ≤
      dist (P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s)) q := by
  classical
  have he : d.edge ∈ P.graph.edgeSet := d.adj
  simp only [edgeProjPoint, he, ↓reduceDIte]
  have hex : ∃ uv : V × V, s(uv.1, uv.2) = d.edge := ⟨(d.fst, d.snd), rfl⟩
  set uv := Classical.choose hex
  have huv : s(uv.1, uv.2) = d.edge := Classical.choose_spec hex
  have hadj : P.graph.Adj uv.1 uv.2 := by rw [← huv] at he; exact he
  let d₀ : (P.toWeightedGraph hconn).graph.Dart := ⟨(uv.1, uv.2), hadj⟩
  have hwt : (P.toWeightedGraph hconn).weight d₀.edge = dist (P.pos uv.1) (P.pos uv.2) := by
    change P.edgeLength s(uv.1, uv.2) = dist (P.pos uv.1) (P.pos uv.2)
    exact P.edgeLength_mk uv.1 uv.2
  have hex_s' : ∃ s' : unitInterval,
      (SimpleGraph.MetricGraph.edgePoint d s : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) =
        SimpleGraph.MetricGraph.edgePoint d₀ s' := by
    rcases Sym2.eq_iff.mp huv.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨s, by rw [SimpleGraph.Dart.ext d d₀ (Prod.ext h1 h2)]⟩
    · exact ⟨unitInterval.symm s, by
        rw [SimpleGraph.Dart.ext d d₀.symm (Prod.ext h1 h2),
          SimpleGraph.MetricGraph.edgePoint_symm']⟩
  obtain ⟨s', hs'⟩ := hex_s'
  rw [hs']
  have h1 := SimpleGraph.MetricGraph.dist_edgePoint_self_le d₀
    (segProjParam q (P.pos uv.1) (P.pos uv.2)) s'
  rw [hwt, abs_sub_comm, mul_comm] at h1
  have h2 := abs_sub_segProjParam_mul_dist_le q (P.pos uv.1) (P.pos uv.2) s'
  rw [dist_comm q, segmentCurve_apply] at h2
  have hemb : P.embed hconn (SimpleGraph.MetricGraph.edgePoint d₀ s') =
      AffineMap.lineMap (P.pos uv.1) (P.pos uv.2) (s' : ℝ) := P.embed_edgePoint hconn d₀ s'
  rw [hemb]
  exact le_trans h1 h2

/-- If `q ∈ P.edgeSegment e` (`e ∈ P.graph.edgeSet`), then
`P.embed hconn (edgeProjPoint P hconn q e) = q`. -/
theorem embed_edgeProjPoint_of_mem {V : Type*} (P : GeometricGraph V) (hconn : P.graph.Connected)
    {q : Point2} {e : Sym2 V} (he : e ∈ P.graph.edgeSet) (hq : q ∈ P.edgeSegment e) :
    P.embed hconn (edgeProjPoint P hconn q e) = q := by
  classical
  simp only [edgeProjPoint, he, ↓reduceDIte]
  have hex : ∃ uv : V × V, s(uv.1, uv.2) = e := by
    induction e using Sym2.ind with | _ u v => exact ⟨(u, v), rfl⟩
  set uv := Classical.choose hex
  have huv : s(uv.1, uv.2) = e := Classical.choose_spec hex
  rw [P.embed_edgePoint, ← segmentCurve_apply]
  have hd0 : dist q (segmentCurve (P.pos uv.1) (P.pos uv.2)
      (segProjParam q (P.pos uv.1) (P.pos uv.2))) = 0 := by
    rw [dist_segProjParam_eq_distPointToSegment]
    rw [← huv, P.edgeSegment_mk] at hq
    exact distPointToSegment_eq_zero_of_mem hq
  exact (dist_eq_zero.mp hd0).symm

namespace MapMatchingDS

variable {V : Type*} [Fintype V] [DecidableEq V] {P : GeometricGraph V}
  {hconn : P.graph.Connected} {t eps : ℝ}

/-- Exact finite set of metric-graph points mapping to `q` via `rZero`-scale 3D trough lookup. -/
noncomputable def zeroPoints (ds : MapMatchingDS P hconn t eps) (q : Point2) :
    Finset (SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) := by
  classical
  exact ((ds.ldDS.queryEdges ⟨q, ds.rZero⟩).filter fun e ↦ q ∈ P.edgeSegment e).image
    (edgeProjPoint P hconn q)

/-- Exact zero-distance single-segment feasibility between `x` and `y` along `p q`. -/
noncomputable def zeroSegFeasible (ds : MapMatchingDS P hconn t eps) (p q : Point2)
    (x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) : Bool := by
  classical
  exact decide (P.embed hconn x = p ∧ P.embed hconn y = q ∧
    (SameEdge x y ∨
      ∃ u ∈ endpointsFinset x, ∃ v ∈ endpointsFinset y,
        match freeSpaceInterval (P.pos u) p q 0, freeSpaceInterval (P.pos v) p q 0 with
        | some (lo_u, _), some (_, hi_v) =>
          lo_u ≤ hi_v ∧
          ds.gridDS.query u v (segmentCurve p q lo_u) (segmentCurve p q hi_v) = (0 : WithTop ℝ)
        | _, _ => False))

/-- Forward reachability layer `j` for exact zero-distance map matching. -/
noncomputable def zeroLayer (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2) :
    ∀ j : ℕ, j ≤ Q.numSegs → Finset (SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
  | 0, _ => ds.zeroPoints (Q.vert ⟨0, Nat.zero_lt_succ _⟩)
  | j + 1, hj => by
    classical
    let prev := ds.zeroLayer Q j (Nat.le_of_succ_le hj)
    exact (ds.zeroPoints (Q.vert ⟨j + 1, Nat.lt_succ_of_le hj⟩)).filter fun y ↦
      ∃ x ∈ prev, ds.zeroSegFeasible (Q.vert ⟨j, by omega⟩)
        (Q.vert ⟨j + 1, Nat.lt_succ_of_le hj⟩) x y = true

/-- Exact zero-distance check `mmqZeroMatch ds Q = true ↔ minMetricGraphFrechet = 0`. -/
noncomputable def mmqZeroMatch (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2) :
    Bool := by
  classical
  exact decide (ds.zeroLayer Q Q.numSegs le_rfl).Nonempty

/-- Exact step count of `mmqZeroMatch ds Q`. -/
noncomputable def mmqZeroMatchSteps (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2) :
    ℕ :=
  (∑ j : Fin (Q.numSegs + 1),
    (ds.ldDS.querySteps ⟨Q.vert j, ds.rZero⟩ + (ds.zeroPoints (Q.vert j)).card)) +
  ∑ j : Fin Q.numSegs,
    ∑ x ∈ ds.zeroPoints (Q.vert j.castSucc),
      ∑ y ∈ ds.zeroPoints (Q.vert j.succ), ds.segFeasibleSteps x y

end MapMatchingDS

private theorem exists_edge_of_metricPoint {V : Type*} [Fintype V]
    (P : GeometricGraph V) (hconn : P.graph.Connected) (hn : 2 ≤ Fintype.card V)
    (x : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) :
    ∃ (d : (P.toWeightedGraph hconn).graph.Dart) (s : unitInterval),
      x = SimpleGraph.MetricGraph.edgePoint d s := by
  induction x using SimpleGraph.MetricGraph.ind_simple with
  | vertex v =>
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hne⟩ := exists_ne v
    obtain ⟨π⟩ := hconn v w
    cases π with
    | nil => exact absurd rfl hne
    | @cons _ b _ hvb _ =>
      exact ⟨⟨(v, b), hvb⟩, 0, by simp⟩
  | edgePoint d s => exact ⟨d, s, rfl⟩

/-- Exact characterization of `ds.zeroPoints q`: when `0 < ds.rZero ≤ min edgeLength`,
`x ∈ ds.zeroPoints q ↔ P.embed hconn x = q`. -/
theorem mem_zeroPoints_iff {V : Type*} [Fintype V] [DecidableEq V]
    {P : GeometricGraph V} {hconn : P.graph.Connected} (hn : 2 ≤ Fintype.card V)
    {t eps : ℝ}
    (ds : MapMatchingDS P hconn t eps)
    (hrz_pos : 0 < ds.rZero)
    (hrz_le : ∀ e ∈ P.graph.edgeSet, ds.rZero ≤ P.edgeLength e)
    (hld_edges : ∀ S : Square2D, 0 < S.halfSide →
      ∀ e ∈ P.graph.edgeSet, (epsEff eps / 16) * S.halfSide ≤ P.edgeLength e →
      (P.edgeSegment e ∩ S.toSet).Nonempty → e ∈ ds.ldDS.queryEdges S)
    (hld_valid : ∀ B ∈ ds.ldDS.boxes, ∀ e ∈ ds.ldDS.edgesAt B, e ∈ P.graph.edgeSet)
    (hpl3_eq : ds.ldDS.pl3 = DyadicPointLoc.build ds.ldDS.boxes)
    (q : Point2) (x : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) :
    x ∈ ds.zeroPoints q ↔ P.embed hconn x = q := by
  classical
  constructor
  · intro hx
    simp only [MapMatchingDS.zeroPoints, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨e, ⟨he_qE, hq_seg⟩, rfl⟩ := hx
    have heE : e ∈ P.graph.edgeSet := by
      rw [LowDensityDS.queryEdges_eq] at he_qE
      cases hloc : ds.ldDS.pl3.locate (mkPt3 (q 0) (q 1) ds.rZero) with
      | none => rw [hloc] at he_qE; simp at he_qE
      | some B =>
        rw [hloc] at he_qE
        have hspec := (DyadicPointLoc.build_spec ds.ldDS.boxes).2.2.1
          (mkPt3 (q 0) (q 1) ds.rZero)
        rw [← hpl3_eq, hloc, DyadicTree.isDeepestIn_some_iff] at hspec
        exact hld_valid B hspec.1 e he_qE
    exact embed_edgeProjPoint_of_mem P hconn heE hq_seg
  · intro heq
    obtain ⟨d, s, rfl⟩ := exists_edge_of_metricPoint P hconn hn x
    have hq_seg : q ∈ P.edgeSegment d.edge := by
      rw [← heq, P.embed_edgePoint, ← segmentCurve_apply]
      change segmentCurve (P.pos d.fst) (P.pos d.snd) s ∈ P.edgeSegment s(d.fst, d.snd)
      rw [P.edgeSegment_mk]; exact segmentCurve_mem_segment _ _ _
    have hlen : (epsEff eps / 16) * ds.rZero ≤ P.edgeLength d.edge := by
      have h1 := hrz_le d.edge d.adj
      have h2 : epsEff eps / 16 ≤ 1 := by linarith [epsEff_le_half eps]
      nlinarith
    have he_mem : d.edge ∈ ds.ldDS.queryEdges ⟨q, ds.rZero⟩ :=
      hld_edges ⟨q, ds.rZero⟩ hrz_pos d.edge d.adj hlen
        ⟨q, hq_seg, by rw [Square2D.mem_toSet_iff]; exact ⟨by simp [hrz_pos.le],
          by simp [hrz_pos.le]⟩⟩
    have hproj_eq : edgeProjPoint P hconn q d.edge = SimpleGraph.MetricGraph.edgePoint d s := by
      have hd0 := dist_edgeProjPoint_le P hconn q d s
      rw [heq, dist_self] at hd0
      exact dist_eq_zero.mp (le_antisymm hd0 dist_nonneg)
    simp only [MapMatchingDS.zeroPoints, Finset.mem_image, Finset.mem_filter]
    exact ⟨d.edge, ⟨he_mem, hq_seg⟩, hproj_eq⟩

private theorem isClosed_sameEdge {V : Type*} [Finite V] {P : GeometricGraph V}
    {hconn : P.graph.Connected} :
    IsClosed { p : SimpleGraph.MetricGraph (P.toWeightedGraph hconn) ×
      SimpleGraph.MetricGraph (P.toWeightedGraph hconn) | SameEdge p.1 p.2 } := by
  let S_diag : Set (SimpleGraph.MetricGraph (P.toWeightedGraph hconn) ×
      SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) := { p | p.1 = p.2 }
  let S_dart (d : (P.toWeightedGraph hconn).graph.Dart) :
      Set (SimpleGraph.MetricGraph (P.toWeightedGraph hconn) ×
        SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) :=
    (fun s : unitInterval × unitInterval ↦
      (SimpleGraph.MetricGraph.edgePoint d s.1, SimpleGraph.MetricGraph.edgePoint d s.2)) ''
      Set.univ
  have heq : { p : SimpleGraph.MetricGraph (P.toWeightedGraph hconn) ×
      SimpleGraph.MetricGraph (P.toWeightedGraph hconn) | SameEdge p.1 p.2 } =
      S_diag ∪ ⋃ d : (P.toWeightedGraph hconn).graph.Dart, S_dart d := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_univ,
      true_and, S_diag, S_dart, Prod.exists, Prod.mk.injEq, sameEdge_iff]
    constructor
    · rintro (rfl | ⟨d, s₁, s₂, rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨d, s₁, s₂, rfl, rfl⟩
    · rintro (rfl | ⟨d, s₁, s₂, rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨d, s₁, s₂, rfl, rfl⟩
  rw [heq]
  refine isClosed_eq continuous_fst continuous_snd |>.union ?_
  have : Finite (P.toWeightedGraph hconn).graph.Dart :=
    Finite.of_injective (fun d ↦ d.toProd) (fun d₁ d₂ h ↦ SimpleGraph.Dart.ext d₁ d₂ h)
  refine isClosed_iUnion_of_finite fun d ↦ ?_
  refine (isCompact_univ.image ?_).isClosed
  exact ((SimpleGraph.MetricGraph.continuous_edgePoint d).comp continuous_fst).prodMk
    ((SimpleGraph.MetricGraph.continuous_edgePoint d).comp continuous_snd)

private theorem isClosed_endpoint_closure {V : Type*} [Finite V] {P : GeometricGraph V}
    {hconn : P.graph.Connected} (u : V) :
    IsClosed { x : SimpleGraph.MetricGraph (P.toWeightedGraph hconn) |
      x = SimpleGraph.MetricGraph.vertex u ∨
      ∃ (d : (P.toWeightedGraph hconn).graph.Dart) (s : unitInterval),
        x = SimpleGraph.MetricGraph.edgePoint d s ∧ u = d.fst } := by
  classical
  let S_dart (d : (P.toWeightedGraph hconn).graph.Dart) :
      Set (SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) :=
    if u = d.fst then Set.range (SimpleGraph.MetricGraph.edgePoint d) else ∅
  have heq : { x : SimpleGraph.MetricGraph (P.toWeightedGraph hconn) |
      x = SimpleGraph.MetricGraph.vertex u ∨
      ∃ (d : (P.toWeightedGraph hconn).graph.Dart) (s : unitInterval),
        x = SimpleGraph.MetricGraph.edgePoint d s ∧ u = d.fst } =
      {SimpleGraph.MetricGraph.vertex u} ∪
        ⋃ d : (P.toWeightedGraph hconn).graph.Dart, S_dart d := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, S_dart]
    constructor
    · rintro (rfl | ⟨d, s, rfl, rfl⟩)
      · exact Or.inl rfl
      · right; exact ⟨d, by simp⟩
    · rintro (rfl | ⟨d, hd⟩)
      · exact Or.inl rfl
      · right
        split_ifs at hd with h
        · obtain ⟨s, rfl⟩ := hd
          exact ⟨d, s, rfl, h⟩
        · exact False.elim hd
  rw [heq]
  refine isClosed_singleton.union ?_
  have : Finite (P.toWeightedGraph hconn).graph.Dart :=
    Finite.of_injective (fun d ↦ d.toProd) (fun d₁ d₂ h ↦ SimpleGraph.Dart.ext d₁ d₂ h)
  refine isClosed_iUnion_of_finite fun d ↦ ?_
  dsimp only [S_dart]
  split_ifs
  · exact (isCompact_range (SimpleGraph.MetricGraph.continuous_edgePoint d)).isClosed
  · exact isClosed_empty

private theorem zero_seg_of_limit {V : Type*} [Fintype V] [DecidableEq V]
    {P : GeometricGraph V} {hconn : P.graph.Connected}
    {t eps : ℝ} (ds : MapMatchingDS P hconn t eps)
    (hgrid_lo : ∀ (u v : V) (p q : Point2),
      minWalkFrechet P u v (segmentCurve p q) ≤ ds.gridDS.query u v p q)
    (hgrid_hi : ∀ (u v : V) (p q : Point2) (d : ℝ),
      minWalkFrechet P u v (segmentCurve p q) = (d : WithTop ℝ) →
      ds.gridDS.query u v p q ≤ (((1 + epsEff eps / 4) * d : ℝ) : WithTop ℝ))
    {p q : Point2} {x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)}
    (hx : P.embed hconn x = p) (hy : P.embed hconn y = q)
    {xn yn : ℕ → SimpleGraph.MetricGraph (P.toWeightedGraph hconn)}
    (hx_tend : Filter.Tendsto xn Filter.atTop (nhds x))
    (hy_tend : Filter.Tendsto yn Filter.atTop (nhds y))
    (hstep : ∀ k : ℕ, SameEdge (xn k) (yn k) ∨
      ∃ (u v : V) (t₁ t₂ : unitInterval) (π : P.graph.Path u v),
        IsEndpointOf u (xn k) ∧ IsEndpointOf v (yn k) ∧ t₁ ≤ t₂ ∧
        dist (P.pos u) (segmentCurve p q t₁) ≤ 2 / ((k : ℝ) + 1) ∧
        dist (P.pos v) (segmentCurve p q t₂) ≤ 2 / ((k : ℝ) + 1) ∧
        frechetDist (PolygonalCurve.ofWalk P π.1).eval
          (segmentCurve (segmentCurve p q t₁) (segmentCurve p q t₂)) ≤ 2 / ((k : ℝ) + 1)) :
    ds.zeroSegFeasible p q x y = true := by
  classical
  simp only [MapMatchingDS.zeroSegFeasible, decide_eq_true_eq]
  refine ⟨hx, hy, ?_⟩
  by_cases hinf_same : ∀ N : ℕ, ∃ k ≥ N, SameEdge (xn k) (yn k)
  · left
    -- Extract a subsequence of indices where `SameEdge (xn k) (yn k)` holds
    let sub : ℕ → ℕ := fun n ↦
      Nat.rec (Classical.choose (hinf_same 0))
        (fun _ prev ↦ Classical.choose (hinf_same (prev + 1))) n
    have hsub_mono : StrictMono sub := strictMono_nat_of_lt_succ fun n ↦ by
      have h := (Classical.choose_spec (hinf_same (sub n + 1))).1
      change sub n < Classical.choose (hinf_same (sub n + 1))
      omega
    have hsub_same : ∀ n, SameEdge (xn (sub n)) (yn (sub n)) := fun n ↦ by
      cases n with
      | zero => exact (Classical.choose_spec (hinf_same 0)).2
      | succ m => exact (Classical.choose_spec (hinf_same (sub m + 1))).2
    have htend : Filter.Tendsto (fun n ↦ (xn (sub n), yn (sub n))) Filter.atTop (nhds (x, y)) :=
      (hx_tend.comp hsub_mono.tendsto_atTop).prodMk_nhds (hy_tend.comp hsub_mono.tendsto_atTop)
    exact isClosed_sameEdge.mem_of_tendsto htend (Filter.Eventually.of_forall hsub_same)
  · right
    push Not at hinf_same
    obtain ⟨N₀, hN₀⟩ := hinf_same
    -- For all `k ≥ N₀`, we get a finite-type label `(u, v, π)` and `(t₁, t₂) ∈ I × I`
    let Label := Σ uv : V × V, P.graph.Path uv.1 uv.2
    have hfinL : Finite Label := by
      have : ∀ uv : V × V, Finite (P.graph.Path uv.1 uv.2) := fun uv ↦ by
        let emb : P.graph.Path uv.1 uv.2 → Fin (Fintype.card V) → Option V :=
          fun π i ↦ π.1.support[i.1]?
        refine Finite.of_injective emb fun π₁ π₂ h ↦ ?_
        apply Subtype.ext
        apply SimpleGraph.Walk.support_injective
        refine List.ext_getElem? fun i ↦ ?_
        by_cases hi : i < Fintype.card V
        · exact congrFun h ⟨i, hi⟩
        · have h1 : π₁.1.support.length ≤ i :=
            le_trans π₁.2.support_nodup.length_le_card (by omega)
          have h2 : π₂.1.support.length ≤ i :=
            le_trans π₂.2.support_nodup.length_le_card (by omega)
          rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
      infer_instance
    have hex_k : ∀ k : ℕ, ∃ (L : Label) (t₁ t₂ : unitInterval),
        IsEndpointOf L.1.1 (xn (N₀ + k)) ∧ IsEndpointOf L.1.2 (yn (N₀ + k)) ∧ t₁ ≤ t₂ ∧
        dist (P.pos L.1.1) (segmentCurve p q t₁) ≤ 2 / (((N₀ + k : ℕ) : ℝ) + 1) ∧
        dist (P.pos L.1.2) (segmentCurve p q t₂) ≤ 2 / (((N₀ + k : ℕ) : ℝ) + 1) ∧
        frechetDist (PolygonalCurve.ofWalk P L.2.1).eval
          (segmentCurve (segmentCurve p q t₁) (segmentCurve p q t₂)) ≤
            2 / (((N₀ + k : ℕ) : ℝ) + 1) := fun k ↦ by
      rcases hstep (N₀ + k) with hsame | ⟨u, v, t₁, t₂, π, h1, h2, h3, h4, h5, h6⟩
      · exact absurd hsame (hN₀ (N₀ + k) (Nat.le_add_right _ _))
      · exact ⟨⟨(u, v), π⟩, t₁, t₂, h1, h2, h3, h4, h5, h6⟩
    choose Lk t1k t2k h1k h2k h3k h4k h5k h6k using hex_k
    -- Pigeonhole: some label `L₀ = ⟨(u, v), π⟩` occurs infinitely often
    have hex_inf : ∃ L₀ : Label, ∀ M : ℕ, ∃ k ≥ M, Lk k = L₀ := by
      by_contra hall
      push Not at hall
      choose bound hbound using hall
      let _ := Fintype.ofFinite Label
      let Mmax := (Finset.univ : Finset Label).sup bound
      have hlt := hbound (Lk Mmax) Mmax (Finset.le_sup (Finset.mem_univ (Lk Mmax)))
      exact hlt rfl
    obtain ⟨⟨⟨u, v⟩, π⟩, hinfL⟩ := hex_inf
    let idx : ℕ → ℕ := fun n ↦
      Nat.rec (Classical.choose (hinfL 0))
        (fun _ prev ↦ Classical.choose (hinfL (prev + 1))) n
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦ by
      have h := (Classical.choose_spec (hinfL (idx n + 1))).1
      change idx n < Classical.choose (hinfL (idx n + 1))
      omega
    have hidx_eq : ∀ n, Lk (idx n) = ⟨(u, v), π⟩ := fun n ↦ by
      cases n with
      | zero => exact (Classical.choose_spec (hinfL 0)).2
      | succ m => exact (Classical.choose_spec (hinfL (idx m + 1))).2
    -- Extract convergent subsequence of `(t1k (idx n), t2k (idx n))` in compact `I × I`
    obtain ⟨⟨t₁, t₂⟩, -, φ, hφ_mono, hφ_tend⟩ :=
      isCompact_univ.tendsto_subseq (x := fun n ↦ (t1k (idx n), t2k (idx n)))
        (fun _ ↦ Set.mem_univ _)
    let seq : ℕ → ℕ := fun n ↦ idx (φ n)
    have hseq_mono : StrictMono seq := hidx_mono.comp hφ_mono
    have ht1_tend : Filter.Tendsto (fun n ↦ t1k (seq n)) Filter.atTop (nhds t₁) :=
      (continuous_fst.continuousAt.tendsto).comp hφ_tend
    have ht2_tend : Filter.Tendsto (fun n ↦ t2k (seq n)) Filter.atTop (nhds t₂) :=
      (continuous_snd.continuousAt.tendsto).comp hφ_tend
    have hshift : Filter.Tendsto (fun n ↦ N₀ + seq n) Filter.atTop Filter.atTop := by
      simpa [Nat.add_comm, Function.comp_def] using
        (Filter.tendsto_add_atTop_nat N₀).comp hseq_mono.tendsto_atTop
    have hxn_tend : Filter.Tendsto (fun n ↦ xn (N₀ + seq n)) Filter.atTop (nhds x) :=
      hx_tend.comp hshift
    have hyn_tend : Filter.Tendsto (fun n ↦ yn (N₀ + seq n)) Filter.atTop (nhds y) :=
      hy_tend.comp hshift
    have h2div_tend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (((N₀ + seq n : ℕ) : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      have h1' : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) := by
        have hbase := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hmul := tendsto_const_nhds (x := (2 : ℝ)).mul hbase
        simpa [div_eq_mul_inv] using hmul
      exact h1'.comp hshift
    have ht12 : t₁ ≤ t₂ :=
      le_of_tendsto_of_tendsto ht1_tend ht2_tend (Filter.Eventually.of_forall fun n ↦ h3k (seq n))
    have hu_eq : P.pos u = segmentCurve p q t₁ := by
      have hdist_tend : Filter.Tendsto (fun n ↦ dist (P.pos u) (segmentCurve p q (t1k (seq n))))
          Filter.atTop (nhds (dist (P.pos u) (segmentCurve p q t₁))) :=
        (continuous_const.dist (continuous_segmentCurve p q)).continuousAt.tendsto.comp ht1_tend
      have hle0 : dist (P.pos u) (segmentCurve p q t₁) ≤ 0 :=
        le_of_tendsto_of_tendsto hdist_tend h2div_tend (Filter.Eventually.of_forall fun n ↦ by
          have h := h4k (seq n); rw [hidx_eq (φ n)] at h; exact h)
      exact dist_eq_zero.mp (le_antisymm hle0 dist_nonneg)
    have hv_eq : P.pos v = segmentCurve p q t₂ := by
      have hdist_tend : Filter.Tendsto (fun n ↦ dist (P.pos v) (segmentCurve p q (t2k (seq n))))
          Filter.atTop (nhds (dist (P.pos v) (segmentCurve p q t₂))) :=
        (continuous_const.dist (continuous_segmentCurve p q)).continuousAt.tendsto.comp ht2_tend
      have hle0 : dist (P.pos v) (segmentCurve p q t₂) ≤ 0 :=
        le_of_tendsto_of_tendsto hdist_tend h2div_tend (Filter.Eventually.of_forall fun n ↦ by
          have h := h5k (seq n); rw [hidx_eq (φ n)] at h; exact h)
      exact dist_eq_zero.mp (le_antisymm hle0 dist_nonneg)
    have hπ_zero : frechetDist (PolygonalCurve.ofWalk P π.1).eval
        (segmentCurve (segmentCurve p q t₁) (segmentCurve p q t₂)) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (frechetDist_nonneg _ _)
      have hseg_c := continuous_segmentCurve p q
      have hev1 := (Metric.tendsto_atTop.mp (hseg_c.continuousAt.tendsto.comp ht1_tend))
        (η / 3) (by positivity)
      have hev2 := (Metric.tendsto_atTop.mp (hseg_c.continuousAt.tendsto.comp ht2_tend))
        (η / 3) (by positivity)
      have hev3 := (Metric.tendsto_atTop.mp h2div_tend) (η / 3) (by positivity)
      obtain ⟨N1, hN1⟩ := hev1
      obtain ⟨N2, hN2⟩ := hev2
      obtain ⟨N3, hN3⟩ := hev3
      set n := max N1 (max N2 N3)
      have h1' := hN1 n (le_max_left _ _)
      have h2' := hN2 n (le_trans (le_max_left _ _) (le_max_right _ _))
      have h3' := hN3 n (le_trans (le_max_right _ _) (le_max_right _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3'
      have hfr_n : frechetDist (PolygonalCurve.ofWalk P π.1).eval
          (segmentCurve (segmentCurve p q (t1k (seq n))) (segmentCurve p q (t2k (seq n)))) ≤
          2 / (((N₀ + seq n : ℕ) : ℝ) + 1) := by
        have h := h6k (seq n)
        have hL : Lk (seq n) = ⟨(u, v), π⟩ := hidx_eq (φ n)
        -- Transport `h` along `hL`
        generalize hLk : Lk (seq n) = L at h hL
        subst hL
        exact h
      have htri := frechetDist_triangle
        (PolygonalCurve.continuous_eval (PolygonalCurve.ofWalk P π.1))
        (continuous_segmentCurve (segmentCurve p q (t1k (seq n))) (segmentCurve p q (t2k (seq n))))
        (continuous_segmentCurve (segmentCurve p q t₁) (segmentCurve p q t₂))
      rw [frechetDist_segmentCurve] at htri
      have hmax : max (dist (segmentCurve p q (t1k (seq n))) (segmentCurve p q t₁))
          (dist (segmentCurve p q (t2k (seq n))) (segmentCurve p q t₂)) ≤ η / 3 :=
        max_le h1'.le h2'.le
      linarith
    -- Closure of `IsEndpointOf` gives either `IsEndpointOf u x` or `x = vertex u' ∧ Adj u' u`
    have hx_cl : x = SimpleGraph.MetricGraph.vertex u ∨
        ∃ (d : (P.toWeightedGraph hconn).graph.Dart) (s : unitInterval),
          x = SimpleGraph.MetricGraph.edgePoint d s ∧ u = d.fst := by
      refine (isClosed_endpoint_closure u).mem_of_tendsto hxn_tend
        (Filter.Eventually.of_forall fun n ↦ ?_)
      have h := h1k (seq n)
      rw [hidx_eq (φ n), isEndpointOf_iff] at h
      rcases h with h | ⟨d, s, _, _, h, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨d, s, h, rfl⟩
    have hy_cl : y = SimpleGraph.MetricGraph.vertex v ∨
        ∃ (d : (P.toWeightedGraph hconn).graph.Dart) (s : unitInterval),
          y = SimpleGraph.MetricGraph.edgePoint d s ∧ v = d.fst := by
      refine (isClosed_endpoint_closure v).mem_of_tendsto hyn_tend
        (Filter.Eventually.of_forall fun n ↦ ?_)
      have h := h2k (seq n)
      rw [hidx_eq (φ n), isEndpointOf_iff] at h
      rcases h with h | ⟨d, s, _, _, h, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨d, s, h, rfl⟩
    -- Adjust `(u, t₁)` at left boundary if `x = vertex u'` with `Adj u' u`
    have hleft : ∃ (u' : V) (t₁' : unitInterval) (πL : P.graph.Walk u' v),
        IsEndpointOf u' x ∧ t₁' ≤ t₂ ∧ P.pos u' = segmentCurve p q t₁' ∧
        frechetDist (PolygonalCurve.ofWalk P πL).eval
          (segmentCurve (segmentCurve p q t₁') (segmentCurve p q t₂)) = 0 := by
      rcases hx_cl with rfl | ⟨d, s, rfl, rfl⟩
      · exact ⟨u, t₁, π.1, isEndpointOf_vertex_iff.mpr rfl, ht12, hu_eq, hπ_zero⟩
      · by_cases hs1 : (s : ℝ) < 1
        · exact ⟨d.fst, t₁, π.1, isEndpointOf_edgePoint_fst d s hs1, ht12, hu_eq, hπ_zero⟩
        · have hs_eq : s = 1 := Subtype.ext (le_antisymm s.2.2 (not_lt.mp hs1))
          rw [hs_eq, SimpleGraph.MetricGraph.edgePoint_one] at hx ⊢
          rw [P.embed_vertex] at hx
          have hadjL : P.graph.Adj d.snd d.fst := d.symm.adj
          refine ⟨d.snd, 0, SimpleGraph.Walk.cons hadjL π.1,
            isEndpointOf_vertex_iff.mpr rfl, t₂.2.1, by simp [hx], ?_⟩
          have hmem : segmentCurve p q t₁ ∈
              segment ℝ (segmentCurve p q 0) (segmentCurve p q t₂) := by
            rw [segmentCurve_zero]
            have := segmentCurve_mem_segment (segmentCurve p q 0) (segmentCurve p q t₂)
            rw [segment_eq_image_lineMap]
            by_cases ht20 : (t₂ : ℝ) = 0
            · have ht10 : (t₁ : ℝ) = 0 := le_antisymm (ht20 ▸ ht12) t₁.2.1
              refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
              rw [AffineMap.lineMap_apply_zero, show t₁ =
                0 from Subtype.ext ht10, segmentCurve_zero]
            · have ht2p : 0 < (t₂ : ℝ) := lt_of_le_of_ne t₂.2.1 (Ne.symm ht20)
              refine ⟨(t₁ : ℝ) / (t₂ : ℝ), ⟨div_nonneg t₁.2.1 ht2p.le, (div_le_one ht2p).mpr ht12⟩,
                ?_⟩
              simp only [segmentCurve_apply, AffineMap.lineMap_apply_module]
              rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
              congr 1
              · congr 1; field_simp [ht2p.ne']; ring
              · congr 1; field_simp [ht2p.ne']
          have hcat := frechetDist_ofWalk_append_segment_le P
            (SimpleGraph.Walk.cons hadjL .nil) π.1 (segmentCurve p q 0) (segmentCurve p q t₂)
            hmem
          rw [frechetDist_ofWalk_cons_nil_segment P hadjL, hπ_zero, segmentCurve_zero, hx, hu_eq,
            dist_self, dist_self, max_self, max_self] at hcat
          rw [segmentCurve_zero]
          exact le_antisymm hcat (frechetDist_nonneg _ _)
    obtain ⟨u', t₁', πL, hu'_end, ht12', hu'_eq, hπL_zero⟩ := hleft
    -- Adjust `(v, t₂)` at right boundary if `y = vertex v'` with `Adj v v'`
    have hright : ∃ (v' : V) (t₂' : unitInterval) (πR : P.graph.Walk u' v'),
        IsEndpointOf v' y ∧ t₁' ≤ t₂' ∧ P.pos v' = segmentCurve p q t₂' ∧
        frechetDist (PolygonalCurve.ofWalk P πR).eval
          (segmentCurve (segmentCurve p q t₁') (segmentCurve p q t₂')) = 0 := by
      rcases hy_cl with rfl | ⟨d, s, rfl, rfl⟩
      · exact ⟨v, t₂, πL, isEndpointOf_vertex_iff.mpr rfl, ht12', hv_eq, hπL_zero⟩
      · by_cases hs1 : (s : ℝ) < 1
        · exact ⟨d.fst, t₂, πL, isEndpointOf_edgePoint_fst d s hs1, ht12', hv_eq, hπL_zero⟩
        · have hs_eq : s = 1 := Subtype.ext (le_antisymm s.2.2 (not_lt.mp hs1))
          rw [hs_eq, SimpleGraph.MetricGraph.edgePoint_one] at hy ⊢
          rw [P.embed_vertex] at hy
          have hadjR : P.graph.Adj d.fst d.snd := d.adj
          refine ⟨d.snd, 1, πL.append (SimpleGraph.Walk.cons hadjR .nil),
            isEndpointOf_vertex_iff.mpr rfl, t₁'.2.2, by simp [hy], ?_⟩
          have hmem : segmentCurve p q t₂ ∈
              segment ℝ (segmentCurve p q t₁') (segmentCurve p q 1) := by
            rw [segment_eq_image_lineMap]
            by_cases ht11 : (t₁' : ℝ) = 1
            · have ht21 : (t₂ : ℝ) = 1 := le_antisymm t₂.2.2 (ht11 ▸ ht12')
              refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
              rw [AffineMap.lineMap_apply_zero]
              congr 1; exact Subtype.ext (ht11.trans ht21.symm)
            · have hpos : 0 < 1 - (t₁' : ℝ) := sub_pos.mpr (lt_of_le_of_ne t₁'.2.2 ht11)
              refine ⟨((t₂ : ℝ) - (t₁' : ℝ)) / (1 - (t₁' : ℝ)),
                ⟨div_nonneg (sub_nonneg.mpr ht12') hpos.le,
                 (div_le_one hpos).mpr (sub_le_sub_right t₂.2.2 _)⟩, ?_⟩
              simp only [segmentCurve_apply, AffineMap.lineMap_apply_module, Set.Icc.coe_one,
                sub_self, zero_smul, one_smul, zero_add]
              rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
              congr 1
              · congr 1; field_simp [hpos.ne']; ring
              · congr 1; field_simp [hpos.ne']; ring
          have hcat := frechetDist_ofWalk_append_segment_le P
            πL (SimpleGraph.Walk.cons hadjR .nil) (segmentCurve p q t₁') (segmentCurve p q 1)
            hmem
          rw [frechetDist_ofWalk_cons_nil_segment P hadjR, hπL_zero, segmentCurve_one, hy, hv_eq,
            dist_self, dist_self, max_self, max_self] at hcat
          rw [segmentCurve_one]
          exact le_antisymm hcat (frechetDist_nonneg _ _)
    obtain ⟨v', t₂', πR, hv'_end, ht12'', hv'_eq, hπR_zero⟩ := hright
    refine ⟨u', mem_endpointsFinset_iff.mpr hu'_end, v', mem_endpointsFinset_iff.mpr hv'_end, ?_⟩
    have hu'_mem0 : t₁' ∈ freeSpaceSet (P.pos u') p q 0 := by
      rw [mem_freeSpaceSet_iff, hu'_eq, dist_self]
    have hv'_mem0 : t₂' ∈ freeSpaceSet (P.pos v') p q 0 := by
      rw [mem_freeSpaceSet_iff, hv'_eq, dist_self]
    cases hIu : freeSpaceInterval (P.pos u') p q 0 with
    | none =>
      rw [freeSpaceInterval_eq_none_iff] at hIu
      exact absurd hIu (Set.nonempty_of_mem hu'_mem0).ne_empty
    | some ab =>
      rcases ab with ⟨lo_u, hi_u⟩
      cases hIv : freeSpaceInterval (P.pos v') p q 0 with
      | none =>
        rw [freeSpaceInterval_eq_none_iff] at hIv
        exact absurd hIv (Set.nonempty_of_mem hv'_mem0).ne_empty
      | some cd =>
        rcases cd with ⟨lo_v, hi_v⟩
        dsimp only
        have ht1_b := (mem_freeSpaceSet_iff_interval hIu t₁').mp hu'_mem0
        have ht2_b := (mem_freeSpaceSet_iff_interval hIv t₂').mp hv'_mem0
        have hlo_le : lo_u ≤ hi_v := le_trans ht1_b.1 (le_trans ht12'' ht2_b.2)
        refine ⟨hlo_le, ?_⟩
        have hlo_d : dist (P.pos u') (segmentCurve p q lo_u) ≤ 0 :=
          (mem_freeSpaceSet_iff _ _ _ _ _).mp
            ((mem_freeSpaceSet_iff_interval hIu lo_u).mpr ⟨le_rfl, le_trans ht1_b.1 ht1_b.2⟩)
        have hhi_d : dist (P.pos v') (segmentCurve p q hi_v) ≤ 0 :=
          (mem_freeSpaceSet_iff _ _ _ _ _).mp
            ((mem_freeSpaceSet_iff_interval hIv hi_v).mpr ⟨le_trans ht2_b.1 ht2_b.2, le_rfl⟩)
        have hext := frechetDist_walk_subsegment_extend P πR p q ht1_b.1 ht12'' ht2_b.2
          hlo_d hhi_d hπR_zero.le
        have hmw0 : minWalkFrechet P u' v' (segmentCurve (segmentCurve p q lo_u)
            (segmentCurve p q hi_v)) = ((0 : ℝ) : WithTop ℝ) :=
          le_antisymm (le_trans (minWalkFrechet_le P πR _) (WithTop.coe_le_coe.mpr hext))
            (minWalkFrechet_nonneg P u' v' _)
        have h1' := hgrid_lo u' v' (segmentCurve p q lo_u) (segmentCurve p q hi_v)
        have h2' := hgrid_hi u' v' (segmentCurve p q lo_u) (segmentCurve p q hi_v) 0 hmw0
        rw [hmw0] at h1'
        rw [mul_zero] at h2'
        exact le_antisymm (by simpa using h2') (by simpa using h1')

/-- Exact characterization of `mmqZeroMatch`: returns `true` iff the optimal continuous
metric-graph Fréchet distance `minMetricGraphFrechet P hconn Q.eval` is `0`. -/
theorem mmqZeroMatch_iff {V : Type*} [Fintype V] [DecidableEq V]
    {P : GeometricGraph V} {hconn : P.graph.Connected} (hn : 2 ≤ Fintype.card V)
    {t eps : ℝ}
    (ds : MapMatchingDS P hconn t eps)
    (hgrid_lo : ∀ (u v : V) (p q : Point2),
      minWalkFrechet P u v (segmentCurve p q) ≤ ds.gridDS.query u v p q)
    (hgrid_hi : ∀ (u v : V) (p q : Point2) (d : ℝ),
      minWalkFrechet P u v (segmentCurve p q) = (d : WithTop ℝ) →
      ds.gridDS.query u v p q ≤ (((1 + epsEff eps / 4) * d : ℝ) : WithTop ℝ))
    (hrz_pos : 0 < ds.rZero)
    (hrz_le : ∀ e ∈ P.graph.edgeSet, ds.rZero ≤ P.edgeLength e)
    (hld_edges : ∀ S : Square2D, 0 < S.halfSide →
      ∀ e ∈ P.graph.edgeSet, (epsEff eps / 16) * S.halfSide ≤ P.edgeLength e →
      (P.edgeSegment e ∩ S.toSet).Nonempty → e ∈ ds.ldDS.queryEdges S)
    (hld_valid : ∀ B ∈ ds.ldDS.boxes, ∀ e ∈ ds.ldDS.edgesAt B, e ∈ P.graph.edgeSet)
    (hpl3_eq : ds.ldDS.pl3 = DyadicPointLoc.build ds.ldDS.boxes)
    (Q : PolygonalCurve Point2) :
    ds.mmqZeroMatch Q = true ↔ minMetricGraphFrechet P hconn Q.eval = 0 := by
  classical
  have hzp := mem_zeroPoints_iff hn ds hrz_pos hrz_le hld_edges hld_valid hpl3_eq
  constructor
  · intro hzm
    simp only [MapMatchingDS.mmqZeroMatch, decide_eq_true_eq] at hzm
    refine le_antisymm ?_ (minMetricGraphFrechet_nonneg P hconn Q.eval)
    by_cases hm0 : Q.numSegs = 0
    · obtain ⟨x, hx⟩ := hzm
      have hlayer_eq : ∀ {a b : ℕ} (ha : a ≤ Q.numSegs) (hb : b ≤ Q.numSegs),
          a = b → ds.zeroLayer Q a ha = ds.zeroLayer Q b hb := by
        rintro a _ ha hb rfl; rfl
      have hx0 : x ∈ ds.zeroPoints (Q.vert ⟨0, Nat.zero_lt_succ _⟩) := by
        rwa [hlayer_eq le_rfl (Nat.zero_le _) hm0] at hx
      have heq := (hzp _ _).mp hx0
      refine le_trans (minMetricGraphFrechet_le P hconn Q.eval (fun _ ↦ x) continuous_const) ?_
      refine frechetDist_le_of_reparam le_rfl isReparam_id isReparam_id fun u ↦ ?_
      simp [PolygonalCurve.eval_of_numSegs_zero Q hm0, heq]
    · have hm_pos : 0 < Q.numSegs := Nat.pos_of_ne_zero hm0
      have hchain : ∀ k (hk : k ≤ Q.numSegs), ∀ y ∈ ds.zeroLayer Q k hk,
          ∃ xs : Fin (k + 1) → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
            xs ⟨k, Nat.lt_succ_self k⟩ = y ∧
            ∀ j : Fin k, ds.zeroSegFeasible (Q.vert ⟨j.1, by omega⟩)
              (Q.vert ⟨j.1 + 1, by omega⟩) (xs j.castSucc) (xs j.succ) = true := by
        intro k
        induction k with
        | zero => intro _ y _; exact ⟨fun _ ↦ y, rfl, fun j ↦ Fin.elim0 j⟩
        | succ k ih =>
          intro hk y hy
          simp only [MapMatchingDS.zeroLayer, Finset.mem_filter] at hy
          obtain ⟨xp, hxp, hf⟩ := hy.2
          obtain ⟨xsp, hlast, hfp⟩ := ih (Nat.le_of_succ_le hk) xp hxp
          let xs : Fin (k + 2) → SimpleGraph.MetricGraph (P.toWeightedGraph hconn) := fun i ↦
            if hlt : i.1 ≤ k then xsp ⟨i.1, Nat.lt_succ_of_le hlt⟩ else y
          refine ⟨xs, by simp [xs], fun j ↦ ?_⟩
          by_cases hj : j.1 < k
          · simp only [xs, Fin.val_castSucc, Fin.val_succ, show j.1 ≤ k by omega,
              show j.1 + 1 ≤ k by omega, ↓reduceDIte]
            exact hfp ⟨j.1, hj⟩
          · have hjeq : j.1 = k := by omega
            simp only [xs, Fin.val_castSucc, Fin.val_succ, show j.1 ≤ k by omega,
              show ¬ j.1 + 1 ≤ k by omega, ↓reduceDIte]
            have hle' : xsp ⟨j.1, Nat.lt_succ_of_le (by omega)⟩ = xp := by simpa [hjeq] using hlast
            rw [hle']; simpa [hjeq] using hf
      obtain ⟨yL, hyL⟩ := hzm
      obtain ⟨xs, -, hxs_f⟩ := hchain Q.numSegs le_rfl yL hyL
      have hseg : ∀ j : Fin Q.numSegs,
          ∃ γ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
            Continuous γ ∧ γ 0 = xs j.castSucc ∧ γ 1 = xs j.succ ∧
            frechetDist (P.embed hconn ∘ γ)
              (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ)) ≤ 0 := by
        intro j
        have hf : ds.zeroSegFeasible (Q.vert j.castSucc) (Q.vert j.succ)
            (xs j.castSucc) (xs j.succ) = true := hxs_f j
        simp only [MapMatchingDS.zeroSegFeasible, decide_eq_true_eq] at hf
        rcases hf with ⟨hxp, hyq, hsame | ⟨u, hum, v, hvm, hwalk⟩⟩
        · obtain ⟨η, hc, h0η, h1η, hemb⟩ := exists_curve_of_sameEdge P hconn hsame
          refine ⟨η, hc, h0η, h1η, ?_⟩
          rw [hemb, frechetDist_segmentCurve, hxp, hyq, dist_self, dist_self, max_self]
        · cases hIu : freeSpaceInterval (P.pos u) (Q.vert j.castSucc) (Q.vert j.succ) 0 with
          | none => rw [hIu] at hwalk; exact False.elim hwalk
          | some ab =>
            rcases ab with ⟨lo_u, hi_u⟩
            cases hIv : freeSpaceInterval (P.pos v) (Q.vert j.castSucc) (Q.vert j.succ) 0 with
            | none => rw [hIu, hIv] at hwalk; exact False.elim hwalk
            | some cd =>
              rcases cd with ⟨lo_v, hi_v⟩
              rw [hIu, hIv] at hwalk
              rcases hwalk with ⟨hlo_le, hq0⟩
              have hmw_le : minWalkFrechet P u v (segmentCurve
                  (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) lo_u)
                  (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) hi_v)) ≤
                    ((0 : ℝ) : WithTop ℝ) :=
                by simpa using le_trans (hgrid_lo u v _ _) (le_of_eq hq0)
              obtain ⟨π, -, hπ_eq⟩ := exists_optimal_isPath_segment P (hconn u v)
                (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) lo_u)
                (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) hi_v)
              rw [hπ_eq, WithTop.coe_le_coe] at hmw_le
              have hu_d : dist (P.pos u)
                  (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) lo_u) ≤ 0 := by
                have hne_s :
                    (freeSpaceSet (P.pos u) (Q.vert j.castSucc) (Q.vert j.succ) 0).Nonempty := by
                  by_contra hemp
                  rw [Set.not_nonempty_iff_eq_empty, ← freeSpaceInterval_eq_none_iff] at hemp
                  rw [hemp] at hIu; simp at hIu
                obtain ⟨s, hs⟩ := hne_s
                have hsb := (mem_freeSpaceSet_iff_interval hIu s).mp hs
                exact (mem_freeSpaceSet_iff _ _ _ _ _).mp
                  ((mem_freeSpaceSet_iff_interval hIu lo_u).mpr ⟨le_rfl, le_trans hsb.1 hsb.2⟩)
              have hv_d : dist (P.pos v)
                  (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) hi_v) ≤ 0 := by
                have hne_s :
                    (freeSpaceSet (P.pos v) (Q.vert j.castSucc) (Q.vert j.succ) 0).Nonempty := by
                  by_contra hemp
                  rw [Set.not_nonempty_iff_eq_empty, ← freeSpaceInterval_eq_none_iff] at hemp
                  rw [hemp] at hIv; simp at hIv
                obtain ⟨s, hs⟩ := hne_s
                have hsb := (mem_freeSpaceSet_iff_interval hIv s).mp hs
                exact (mem_freeSpaceSet_iff _ _ _ _ _).mp
                  ((mem_freeSpaceSet_iff_interval hIv hi_v).mpr ⟨le_trans hsb.1 hsb.2, le_rfl⟩)
              exact exists_curve_segment_of_walk P hconn
                (mem_endpointsFinset_iff.mp hum) (mem_endpointsFinset_iff.mp hvm)
                (Q.vert j.castSucc) (Q.vert j.succ) hlo_le
                (by rw [hxp, dist_self]) (by rw [hyq, dist_self]) hu_d hv_d π hmw_le
      choose γs hc h0s h1s hfr using hseg
      obtain ⟨γ, hγc, hγfr⟩ := polygonalCurve_glue P hconn Q hm_pos xs γs hc h0s h1s le_rfl hfr
      exact le_trans (minMetricGraphFrechet_le P hconn Q.eval γ hγc) hγfr
  · intro hopt0
    simp only [MapMatchingDS.mmqZeroMatch, decide_eq_true_eq]
    have hcurve_n : ∀ k : ℕ, ∃ γ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
        Continuous γ ∧ frechetDist (P.embed hconn ∘ γ) Q.eval < 1 / ((k : ℝ) + 1) := fun k ↦
      exists_curve_of_minMetricGraphFrechet_lt P hconn Q.eval (by rw [hopt0]; positivity)
    choose γk hγk_c hγk_fr using hcurve_n
    by_cases hm0 : Q.numSegs = 0
    · obtain ⟨x, -, φ, hφ_mono, hφ_tend⟩ :=
        isCompact_univ.tendsto_subseq (x := fun k ↦ γk k 0) (fun _ ↦ Set.mem_univ _)
      have hdist_tend : Filter.Tendsto
          (fun n ↦ dist (P.embed hconn (γk (φ n) 0)) (Q.vert ⟨0, Nat.zero_lt_succ _⟩))
          Filter.atTop (nhds (dist (P.embed hconn x) (Q.vert ⟨0, Nat.zero_lt_succ _⟩))) :=
        (((continuous_embed P hconn).dist continuous_const).continuousAt.tendsto).comp hφ_tend
      have h1div : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
      have hle0 : dist (P.embed hconn x) (Q.vert ⟨0, Nat.zero_lt_succ _⟩) ≤ 0 :=
        le_of_tendsto_of_tendsto hdist_tend h1div (Filter.Eventually.of_forall fun n ↦ by
          have h := frechetDist_endpoints_le_left ((continuous_embed P hconn).comp (hγk_c (φ n)))
            (PolygonalCurve.continuous_eval Q)
          rw [Function.comp_apply, PolygonalCurve.eval_zero] at h
          exact le_trans h (hγk_fr (φ n)).le)
      have hx_emb : P.embed hconn x = Q.vert ⟨0, Nat.zero_lt_succ _⟩ :=
        dist_eq_zero.mp (le_antisymm hle0 dist_nonneg)
      have hlayer_eq : ∀ {a b : ℕ} (ha : a ≤ Q.numSegs) (hb : b ≤ Q.numSegs),
          a = b → ds.zeroLayer Q a ha = ds.zeroLayer Q b hb := by
        rintro a _ ha hb rfl; rfl
      rw [hlayer_eq le_rfl (Nat.zero_le _) hm0]
      exact ⟨x, (hzp _ x).mpr hx_emb⟩
    · have hm_pos : 0 < Q.numSegs := Nat.pos_of_ne_zero hm0
      have hsplit_k : ∀ k : ℕ,
          ∃ xk : Fin (Q.numSegs + 1) → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
            (∀ j : Fin (Q.numSegs + 1), dist (P.embed hconn (xk j)) (Q.vert j) ≤
              1 / ((k : ℝ) + 1)) ∧
            ∀ j : Fin Q.numSegs, SameEdge (xk j.castSucc) (xk j.succ) ∨
              ∃ (u v : V) (t₁ t₂ : unitInterval) (π : P.graph.Path u v),
                IsEndpointOf u (xk j.castSucc) ∧ IsEndpointOf v (xk j.succ) ∧ t₁ ≤ t₂ ∧
                dist (P.pos u) (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) t₁) ≤
                  2 / ((k : ℝ) + 1) ∧
                dist (P.pos v) (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) t₂) ≤
                  2 / ((k : ℝ) + 1) ∧
                frechetDist (PolygonalCurve.ofWalk P π.1).eval
                  (segmentCurve
                    (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) t₁)
                    (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) t₂)) ≤
                  2 / ((k : ℝ) + 1) := by
        intro k
        obtain ⟨xk, γsk, hxd, hγs⟩ :=
          polygonalCurve_split P hconn Q hm_pos (γk k) (hγk_c k) (hγk_fr k)
        refine ⟨xk, hxd, fun j ↦ ?_⟩
        obtain ⟨hcj, h0j, h1j, hfrj⟩ := hγs j
        have hlt2 : frechetDist (P.embed hconn ∘ γsk j)
            (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ)) < 2 / ((k : ℝ) + 1) := by
          have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          have : 2 / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
          linarith
        obtain ⟨-, -, hdec⟩ := metricGraph_segment_decompose P hconn (γsk j) hcj
          (Q.vert j.castSucc) (Q.vert j.succ) hlt2
        rw [h0j, h1j] at hdec
        rcases hdec with hs | ⟨u, v, t₁, t₂, hu, hv, ht12, hud, hvd, hmw⟩
        · exact Or.inl hs
        · right
          obtain ⟨π, hπ_path, hπ_eq⟩ := exists_optimal_isPath_segment P (hconn u v)
            (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) t₁)
            (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) t₂)
          rw [hπ_eq, WithTop.coe_le_coe] at hmw
          exact ⟨u, v, t₁, t₂, ⟨π, hπ_path⟩, hu, hv, ht12, hud, hvd, hmw⟩
      choose xk hxk_d hxk_seg using hsplit_k
      obtain ⟨x, -, φ, hφ_mono, hφ_tend⟩ :=
        isCompact_univ.tendsto_subseq (x := xk) (fun _ ↦ Set.mem_univ _)
      have hx_emb : ∀ j : Fin (Q.numSegs + 1), P.embed hconn (x j) = Q.vert j := by
        intro j
        have hjt : Filter.Tendsto (fun n ↦ xk (φ n) j) Filter.atTop (nhds (x j)) :=
          (continuous_apply j).continuousAt.tendsto.comp hφ_tend
        have hdt : Filter.Tendsto (fun n ↦ dist (P.embed hconn (xk (φ n) j)) (Q.vert j))
            Filter.atTop (nhds (dist (P.embed hconn (x j)) (Q.vert j))) :=
          (((continuous_embed P hconn).dist continuous_const).continuousAt.tendsto).comp hjt
        have h1d : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
        have hle0 : dist (P.embed hconn (x j)) (Q.vert j) ≤ 0 :=
          le_of_tendsto_of_tendsto hdt h1d (Filter.Eventually.of_forall fun n ↦ hxk_d (φ n) j)
        exact dist_eq_zero.mp (le_antisymm hle0 dist_nonneg)
      have hx_feas : ∀ j : Fin Q.numSegs,
          ds.zeroSegFeasible (Q.vert j.castSucc) (Q.vert j.succ) (x j.castSucc) (x j.succ) =
            true := by
        intro j
        refine zero_seg_of_limit ds hgrid_lo hgrid_hi (hx_emb j.castSucc) (hx_emb j.succ)
          ((continuous_apply j.castSucc).continuousAt.tendsto.comp hφ_tend)
          ((continuous_apply j.succ).continuousAt.tendsto.comp hφ_tend) fun n ↦ ?_
        rcases hxk_seg (φ n) j with hs | ⟨u, v, t₁, t₂, π, hu, hv, ht12, hud, hvd, hmw⟩
        · exact Or.inl hs
        · right
          have hφ_ge : n ≤ φ n := hφ_mono.id_le n
          have hdiv_le : 2 / ((φ n : ℝ) + 1) ≤ 2 / ((n : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (by exact_mod_cast Nat.succ_le_succ hφ_ge)
          exact ⟨u, v, t₁, t₂, π, hu, hv, ht12, le_trans hud hdiv_le, le_trans hvd hdiv_le,
            le_trans hmw hdiv_le⟩
      have hreach : ∀ k (hk : k ≤ Q.numSegs),
          x ⟨k, Nat.lt_succ_of_le hk⟩ ∈ ds.zeroLayer Q k hk := by
        intro k
        induction k with
        | zero => intro _; exact (hzp _ _).mpr (hx_emb ⟨0, Nat.zero_lt_succ _⟩)
        | succ k ih =>
          intro hk
          simp only [MapMatchingDS.zeroLayer, Finset.mem_filter]
          exact ⟨(hzp _ _).mpr (hx_emb ⟨k + 1, Nat.lt_succ_of_le hk⟩),
            x ⟨k, by omega⟩, ih (Nat.le_of_succ_le hk), hx_feas ⟨k, by omega⟩⟩
      exact ⟨x ⟨Q.numSegs, Nat.lt_succ_self _⟩, hreach Q.numSegs le_rfl⟩

theorem mmqZeroMatchSteps_le {V : Type*} [Fintype V] [DecidableEq V]
    {P : GeometricGraph V} {hconn : P.graph.Connected}
    {lam : ℕ} (hlam : 1 ≤ lam) {t eps : ℝ} (ht : 1 ≤ t) (h0 : 0 < eps) (h1 : eps < 1)
    (hn : 2 ≤ Fintype.card V)
    (ds : MapMatchingDS P hconn t eps)
    (hrz_pos : 0 < ds.rZero)
    (hgrid_st : ∀ u v : V,
      (ds.gridDS.querySteps u v : ℝ) ≤
        9 * 10 ^ 7 * (((8 * lam : ℕ) : ℝ) / (epsEff eps / 4)) * Real.sqrt P.complexity)
    (hld_ecard : ∀ S : Square2D, 0 < S.halfSide →
      ((ds.ldDS.queryEdges S).card : ℝ) ≤
        4320000 * (lam : ℝ) / (epsEff eps / 16) ^ 2)
    (hld_st : ∀ S : Square2D, 0 < S.halfSide →
      (ds.ldDS.querySteps S : ℝ) ≤
        40 * ((Nat.log 2 (16 * P.complexity + 9) + 1 : ℕ) : ℝ) +
          650000 * (t / (epsEff eps / 16)) ^ 2 + 30240000 * (lam : ℝ) / (epsEff eps / 16) ^ 3)
    (Q : PolygonalCurve Point2) :
    (ds.mmqZeroMatchSteps Q : ℝ) ≤
      10 ^ 35 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) * Real.sqrt P.complexity := by
  classical
  set δ := epsEff eps
  have hδ0 : 0 < δ := epsEff_pos h0
  have hcomp_ge1 : 1 ≤ P.complexity := by rw [GeometricGraph.complexity_eq]; omega
  have hsqrt_ge1 : 1 ≤ Real.sqrt P.complexity := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : (1 : ℝ) ≤ (P.complexity : ℝ) := by exact_mod_cast hcomp_ge1
    linarith
  have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have h1e : 1 ≤ 1 / eps := (one_le_div h0).mpr h1.le
  have hlam_e : 1 ≤ (lam : ℝ) / eps := by
    rw [div_eq_mul_one_div]; exact one_le_mul_of_one_le_of_one_le hlamR h1e
  have hinv := one_div_epsEff_le h0 h1
  set B := (lam : ℝ) / eps ^ 3 + t ^ 2 / eps ^ 2
  have hB_ge1 : 1 ≤ B := by
    have h1e3 : 1 ≤ (1 / eps) ^ 3 := one_le_pow₀ h1e
    have hterm : 1 ≤ (lam : ℝ) / eps ^ 3 := by
      rw [show (lam : ℝ) / eps ^ 3 = (lam : ℝ) * (1 / eps) ^ 3 by ring]
      exact one_le_mul_of_one_le_of_one_le hlamR h1e3
    have hnn : 0 ≤ t ^ 2 / eps ^ 2 := by positivity
    dsimp only [B]; linarith
  have hB_sq : B ^ 2 = phi lam t eps := (phi_eq lam t eps).symm
  have hphi_nn : 0 ≤ phi lam t eps := by rw [← hB_sq]; positivity
  have hB_le_phi : B ≤ phi lam t eps := by rw [← hB_sq]; nlinarith
  have hzp_card : ∀ q : Point2, ((ds.zeroPoints q).card : ℝ) ≤ 10 ^ 12 * B := by
    intro q
    have hnat : (ds.zeroPoints q).card ≤ (ds.ldDS.queryEdges ⟨q, ds.rZero⟩).card :=
      le_trans Finset.card_image_le (Finset.card_filter_le _ _)
    have hR : ((ds.zeroPoints q).card : ℝ) ≤ ((ds.ldDS.queryEdges ⟨q, ds.rZero⟩).card : ℝ) := by
      exact_mod_cast hnat
    have hec := hld_ecard ⟨q, ds.rZero⟩ hrz_pos
    change ((ds.ldDS.queryEdges ⟨q, ds.rZero⟩).card : ℝ) ≤
      4320000 * (lam : ℝ) / (δ / 16) ^ 2 at hec
    rw [mul_div_assoc] at hec
    have hsq : (1 / δ) ^ 2 ≤ (2 / eps) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
    have h2' : (lam : ℝ) / (δ / 16) ^ 2 ≤ 1024 * ((lam : ℝ) / eps ^ 3) := by
      have h1' : (lam : ℝ) / (δ / 16) ^ 2 = 256 * (lam : ℝ) * (1 / δ) ^ 2 := by ring
      have hle2 : 256 * (lam : ℝ) * (1 / δ) ^ 2 ≤ 1024 * ((lam : ℝ) / eps ^ 2) := by
        have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 256 * (lam : ℝ) by positivity)
        linarith [show 256 * (lam : ℝ) * (2 / eps) ^ 2 = 1024 * ((lam : ℝ) / eps ^ 2) by ring]
      have hle3 : (lam : ℝ) / eps ^ 2 ≤ (lam : ℝ) / eps ^ 3 := by
        have : (lam : ℝ) / eps ^ 3 = ((lam : ℝ) / eps ^ 2) * (1 / eps) := by ring
        rw [this]; exact le_mul_of_one_le_right (by positivity) h1e
      linarith
    have hnn1 : 0 ≤ t ^ 2 / eps ^ 2 := by positivity
    have hnn2 : 0 ≤ (lam : ℝ) / eps ^ 3 := by positivity
    dsimp only [B]; linarith
  have hldSt_le : ∀ q : Point2, (ds.ldDS.querySteps ⟨q, ds.rZero⟩ : ℝ) ≤
      10 ^ 12 * B * Real.sqrt P.complexity := by
    intro q
    have hs := hld_st ⟨q, ds.rZero⟩ hrz_pos
    change (ds.ldDS.querySteps ⟨q, ds.rZero⟩ : ℝ) ≤
      40 * ((Nat.log 2 (16 * P.complexity + 9) + 1 : ℕ) : ℝ) +
        650000 * (t / (δ / 16)) ^ 2 + 30240000 * (lam : ℝ) / (δ / 16) ^ 3 at hs
    rw [mul_div_assoc] at hs
    have hlog := log_le_eight_sqrt P.complexity hcomp_ge1
    have hte2 : (t / (δ / 16)) ^ 2 ≤ 1024 * (t ^ 2 / eps ^ 2) := by
      have hsq : (1 / δ) ^ 2 ≤ (2 / eps) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
      have h1' : (t / (δ / 16)) ^ 2 = 256 * t ^ 2 * (1 / δ) ^ 2 := by ring
      have h2' : 256 * t ^ 2 * (2 / eps) ^ 2 = 1024 * (t ^ 2 / eps ^ 2) := by ring
      rw [h1']; linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 256 * t ^ 2 by positivity)]
    have hle3 : (lam : ℝ) / (δ / 16) ^ 3 ≤ 32768 * ((lam : ℝ) / eps ^ 3) := by
      have hcu : (1 / δ) ^ 3 ≤ (2 / eps) ^ 3 := pow_le_pow_left₀ (by positivity) hinv 3
      have h1' : (lam : ℝ) / (δ / 16) ^ 3 = 4096 * (lam : ℝ) * (1 / δ) ^ 3 := by ring
      have h2' : 4096 * (lam : ℝ) * (2 / eps) ^ 3 = 32768 * ((lam : ℝ) / eps ^ 3) := by ring
      rw [h1']; linarith [mul_le_mul_of_nonneg_left hcu (show 0 ≤ 4096 * (lam : ℝ) by positivity)]
    have hnn1 : 0 ≤ t ^ 2 / eps ^ 2 := by positivity
    have hnn2 : 0 ≤ (lam : ℝ) / eps ^ 3 := by positivity
    have hB_mul : B ≤ B * Real.sqrt P.complexity := le_mul_of_one_le_right (by positivity) hsqrt_ge1
    have hlog_mul : Real.sqrt P.complexity ≤ B * Real.sqrt P.complexity :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) hB_ge1
    dsimp only [B] at hB_mul hlog_mul ⊢; linarith
  have hseg_each : ∀ x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
      (ds.segFeasibleSteps x y : ℝ) ≤
        2.5 * 10 ^ 10 * ((lam : ℝ) / eps) * Real.sqrt P.complexity := by
    intro x y
    rw [MapMatchingDS.segFeasibleSteps_eq]
    push_cast
    have hgrid_each : ∀ u v : V, (ds.gridDS.querySteps u v : ℝ) ≤
        6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity := by
      intro u v
      have hg := hgrid_st u v
      change (ds.gridDS.querySteps u v : ℝ) ≤
        9 * 10 ^ 7 * (((8 * lam : ℕ) : ℝ) / (δ / 4)) * Real.sqrt P.complexity at hg
      have h1' : (((8 * lam : ℕ) : ℝ) / (δ / 4)) = 32 * (lam : ℝ) * (1 / δ) := by push_cast; ring
      have h2' : 32 * (lam : ℝ) * (1 / δ) ≤ 64 * ((lam : ℝ) / eps) := by
        have := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 32 * (lam : ℝ) by positivity)
        linarith [show 32 * (lam : ℝ) * (2 / eps) = 64 * ((lam : ℝ) / eps) by ring]
      rw [h1'] at hg
      have hmul := mul_le_mul_of_nonneg_right h2' (Real.sqrt_nonneg P.complexity)
      have hnn : 0 ≤ ((lam : ℝ) / eps) * Real.sqrt P.complexity := by positivity
      linarith
    have hsum : (∑ u ∈ endpointsFinset x, ∑ v ∈ endpointsFinset y,
          (ds.gridDS.querySteps u v : ℝ)) ≤
        4 * (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by
      calc ∑ u ∈ endpointsFinset x, ∑ v ∈ endpointsFinset y, (ds.gridDS.querySteps u v : ℝ)
          ≤ ∑ _u ∈ endpointsFinset x, ∑ _v ∈ endpointsFinset y,
              (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hgrid_each u v
        _ = ((endpointsFinset x).card : ℝ) * ((endpointsFinset y).card : ℝ) *
              (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (2 * 2) * (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by
            have hx2 : ((endpointsFinset x).card : ℝ) ≤ 2 := by
              exact_mod_cast card_endpointsFinset_le_two x
            have hy2 : ((endpointsFinset y).card : ℝ) ≤ 2 := by
              exact_mod_cast card_endpointsFinset_le_two y
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hx2 hy2 (Nat.cast_nonneg _) (by norm_num)) (by positivity)
        _ = 4 * (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by ring
    have h1_le : (1 : ℝ) ≤ ((lam : ℝ) / eps) * Real.sqrt P.complexity :=
      one_le_mul_of_one_le_of_one_le hlam_e hsqrt_ge1
    linarith
  have hsum1 : (∑ j : Fin (Q.numSegs + 1),
        ((ds.ldDS.querySteps ⟨Q.vert j, ds.rZero⟩ : ℝ) + ((ds.zeroPoints (Q.vert j)).card : ℝ))) ≤
      2 * 10 ^ 12 * (Q.numVerts : ℝ) * B * Real.sqrt P.complexity := by
    calc ∑ j : Fin (Q.numSegs + 1),
            ((ds.ldDS.querySteps ⟨Q.vert j, ds.rZero⟩ : ℝ) + ((ds.zeroPoints (Q.vert j)).card : ℝ))
        ≤ ∑ _j : Fin (Q.numSegs + 1), (2 * 10 ^ 12 * B * Real.sqrt P.complexity) :=
          Finset.sum_le_sum fun j _ ↦ by
            have h1' := hldSt_le (Q.vert j)
            have h2' := hzp_card (Q.vert j)
            have hB_mul : B ≤ B * Real.sqrt P.complexity :=
              le_mul_of_one_le_right (by positivity) hsqrt_ge1
            linarith
      _ = (Q.numVerts : ℝ) * (2 * 10 ^ 12 * B * Real.sqrt P.complexity) := by
          simp [PolygonalCurve.numVerts_eq]
      _ = 2 * 10 ^ 12 * (Q.numVerts : ℝ) * B * Real.sqrt P.complexity := by ring
  have hsum2 : (∑ j : Fin Q.numSegs,
        ∑ x ∈ ds.zeroPoints (Q.vert j.castSucc),
          ∑ y ∈ ds.zeroPoints (Q.vert j.succ), (ds.segFeasibleSteps x y : ℝ)) ≤
      2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) *
        Real.sqrt P.complexity := by
    have hseg_le : (Q.numSegs : ℝ) ≤ (Q.numVerts : ℝ) := by
      rw [PolygonalCurve.numVerts_eq]; exact_mod_cast Nat.le_succ Q.numSegs
    calc ∑ j : Fin Q.numSegs,
            ∑ x ∈ ds.zeroPoints (Q.vert j.castSucc),
              ∑ y ∈ ds.zeroPoints (Q.vert j.succ), (ds.segFeasibleSteps x y : ℝ)
        ≤ ∑ _j : Fin Q.numSegs,
            (2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity) :=
          Finset.sum_le_sum fun j _ ↦ by
            calc ∑ x ∈ ds.zeroPoints (Q.vert j.castSucc),
                    ∑ y ∈ ds.zeroPoints (Q.vert j.succ), (ds.segFeasibleSteps x y : ℝ)
                ≤ ∑ _x ∈ ds.zeroPoints (Q.vert j.castSucc),
                    ∑ _y ∈ ds.zeroPoints (Q.vert j.succ),
                      (2.5 * 10 ^ 10 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) :=
                  Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hseg_each x y
              _ = ((ds.zeroPoints (Q.vert j.castSucc)).card : ℝ) *
                    ((ds.zeroPoints (Q.vert j.succ)).card : ℝ) *
                    (2.5 * 10 ^ 10 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by
                  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
              _ ≤ ((10 ^ 12 * B) * (10 ^ 12 * B)) *
                    (2.5 * 10 ^ 10 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul (hzp_card _) (hzp_card _) (Nat.cast_nonneg _) (by positivity))
                    (by positivity)
              _ = 2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity := by
                  rw [← hB_sq]; ring
      _ = (Q.numSegs : ℝ) *
            (2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by simp
      _ ≤ (Q.numVerts : ℝ) *
            (2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity) :=
          mul_le_mul_of_nonneg_right hseg_le (by positivity)
      _ = 2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) *
            Real.sqrt P.complexity := by ring
  have hsum1_scale : 2 * 10 ^ 12 * (Q.numVerts : ℝ) * B * Real.sqrt P.complexity ≤
      2 * 10 ^ 12 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) *
        Real.sqrt P.complexity := by
    have h1' : B ≤ phi lam t eps * ((lam : ℝ) / eps) :=
      le_trans hB_le_phi (le_mul_of_one_le_right (by positivity) hlam_e)
    have h2' := mul_le_mul_of_nonneg_right h1'
      (show 0 ≤ 2 * 10 ^ 12 * (Q.numVerts : ℝ) * Real.sqrt P.complexity by positivity)
    linarith
  unfold MapMatchingDS.mmqZeroMatchSteps
  push_cast
  have hnn_rhs : 0 ≤ phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) *
      Real.sqrt P.complexity := by positivity
  linarith

end Papers.arxiv_2407_19304
