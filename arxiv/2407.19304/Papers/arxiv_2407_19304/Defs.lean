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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.UnitInterval
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Maps
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Map-Matching Queries on Low-Density Spanners

This module defines the fundamental geometric and graph-theoretic objects for `arXiv:2407.19304`
("Map-Matching Queries under Fréchet Distance on Low-Density Spanners" by Buchin, Buchin,
Gudmundsson, Popov, and Wong):

* `GeometricGraph`: planar geometric graphs embedded in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) with
  injective vertex positions, straight-line edges, complexity `|V| + |E|`, and bridge to
  `SimpleGraph.MetricGraph` from `CslibFrontier`.
* `IsLowDensity` (`def:density`), `IsLanky` (`def:lanky`), `IsSpanner` (`def:spanner`).
* `PolygonalCurve`, `segmentCurve`, `walkCurve`, `IsReparam`, `frechetDist`, and optimal
  map-matching distance functionals for `prob:sp`, `prob:segm`, and `prob:mmq`.
* `Square2D`, `AxisCube3`, `objectSize3`, `IsLowDensity3D` (`def:ld_3d`), and `trough`
  (`def:trough`).
-/

public section

open scoped unitInterval

namespace Papers.arxiv_2407_19304

/-- The Euclidean plane `ℝ²`. -/
abbrev Point2 := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Point3 := EuclideanSpace ℝ (Fin 3)

/-- Construct a point in `ℝ²` from coordinates `(x, y)`. -/
def mkPt2 (x y : ℝ) : Point2 :=
  WithLp.toLp 2 ![x, y]

/-- Construct a point in `ℝ³` from coordinates `(x, y, z)`. -/
def mkPt3 (x y z : ℝ) : Point3 :=
  WithLp.toLp 2 ![x, y, z]

@[simp]
theorem mkPt2_apply_zero (x y : ℝ) : mkPt2 x y 0 = x := by
  simp [mkPt2]

@[simp]
theorem mkPt2_apply_one (x y : ℝ) : mkPt2 x y 1 = y := by
  simp [mkPt2]

@[simp]
theorem mkPt3_apply_zero (x y z : ℝ) : mkPt3 x y z 0 = x := by
  simp [mkPt3]

@[simp]
theorem mkPt3_apply_one (x y z : ℝ) : mkPt3 x y z 1 = y := by
  simp [mkPt3]

@[simp]
theorem mkPt3_apply_two (x y z : ℝ) : mkPt3 x y z 2 = z := by
  simp [mkPt3]

/-- Project a point in `ℝ³` onto the plane `z = 0` (`ℝ²`). -/
def projXY (p : Point3) : Point2 :=
  mkPt2 (p 0) (p 1)

@[simp]
theorem projXY_mkPt3 (x y z : ℝ) : projXY (mkPt3 x y z) = mkPt2 x y := by
  simp [projXY]

@[simp]
theorem projXY_apply_zero (p : Point3) : projXY p 0 = p 0 := by
  simp [projXY]

@[simp]
theorem projXY_apply_one (p : Point3) : projXY p 1 = p 1 := by
  simp [projXY]

/-- Euclidean distance between two points in `ℝ²` via coordinates. -/
theorem dist_sq_eq_point2 (p q : Point2) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq]

/-- Each coordinate difference is bounded by the Euclidean distance in `ℝ²`. -/
theorem abs_sub_le_dist_point2 (p q : Point2) (i : Fin 2) :
    |p i - q i| ≤ dist p q := by
  have h := PiLp.norm_apply_le (p - q) i
  simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using h

/-- Coordinate-wise Chebyshev bound on Euclidean distance in `ℝ²`. -/
theorem dist_le_sqrt_two_mul_max (p q : Point2) :
    dist p q ≤ Real.sqrt 2 * max |p 0 - q 0| |p 1 - q 1| := by
  set m := max |p 0 - q 0| |p 1 - q 1|
  have hm : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
  have hmul : 0 ≤ Real.sqrt 2 * m := by positivity
  have h0 : (p 0 - q 0) ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs (p 0 - q 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have h1 : (p 1 - q 1) ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs (p 1 - q 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  have hsq : dist p q ^ 2 ≤ (Real.sqrt 2 * m) ^ 2 := by
    rw [dist_sq_eq_point2, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  nlinarith [dist_nonneg (x := p) (y := q)]

/-- A planar geometric graph `P = (V, E)` embedded in `ℝ²` with straight-line edges and distinct
vertex positions. -/
@[ext]
structure GeometricGraph (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- Planar coordinates of each vertex. -/
  pos : V → Point2
  /-- Distinct vertices occupy distinct points in the plane. -/
  pos_injective : Function.Injective pos

namespace GeometricGraph

variable {V : Type*} (P : GeometricGraph V)

/-- The complexity `n = |V| + |E|` of a finite geometric graph. -/
noncomputable def complexity [Fintype V] : ℕ :=
  Fintype.card V + P.graph.edgeSet.ncard

/-- The Euclidean length of an edge `e ∈ Sym2 V`. -/
noncomputable def edgeLength (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ dist (P.pos u) (P.pos v), fun _ _ ↦ dist_comm _ _⟩ e

@[simp]
theorem edgeLength_mk (u v : V) :
    P.edgeLength s(u, v) = dist (P.pos u) (P.pos v) := by
  simp [edgeLength]

theorem edgeLength_nonneg (e : Sym2 V) : 0 ≤ P.edgeLength e := by
  induction e using Sym2.ind with
  | _ u v => rw [edgeLength_mk]; exact dist_nonneg

theorem edgeLength_pos {u v : V} (h : P.graph.Adj u v) : 0 < P.edgeLength s(u, v) := by
  rw [edgeLength_mk]
  exact dist_pos.mpr fun heq ↦ P.graph.ne_of_adj h (P.pos_injective heq)

/-- The closed straight-line segment in `ℝ²` corresponding to an edge `e ∈ Sym2 V`. -/
def edgeSegment (e : Sym2 V) : Set Point2 :=
  Sym2.lift ⟨fun u v ↦ segment ℝ (P.pos u) (P.pos v), fun _ _ ↦ segment_symm ℝ _ _⟩ e

@[simp]
theorem edgeSegment_mk (u v : V) :
    P.edgeSegment s(u, v) = segment ℝ (P.pos u) (P.pos v) := by
  simp [edgeSegment]

/-- The union `F = ⋃_{e ∈ E} e` of all embedded edge segments in `ℝ²`. -/
def edgeUnion : Set Point2 :=
  ⋃ e ∈ P.graph.edgeSet, P.edgeSegment e

/-- The Euclidean length of a graph walk, reusing `CslibFrontier`'s `SimpleGraph.walkLength`. -/
noncomputable def walkLength {u v : V} (p : P.graph.Walk u v) : ℝ :=
  SimpleGraph.walkLength P.edgeLength p

@[simp]
theorem walkLength_nil (u : V) : P.walkLength (SimpleGraph.Walk.nil : P.graph.Walk u u) = 0 := by
  simp [walkLength]

@[simp]
theorem walkLength_cons {u v w : V} (h : P.graph.Adj u v) (p : P.graph.Walk v w) :
    P.walkLength (SimpleGraph.Walk.cons h p) = dist (P.pos u) (P.pos v) + P.walkLength p := by
  simp [walkLength]

theorem walkLength_append {u v w : V} (p : P.graph.Walk u v) (q : P.graph.Walk v w) :
    P.walkLength (p.append q) = P.walkLength p + P.walkLength q := by
  simp [walkLength, SimpleGraph.walkLength_append]

theorem walkLength_reverse {u v : V} (p : P.graph.Walk u v) :
    P.walkLength p.reverse = P.walkLength p := by
  simp [walkLength, SimpleGraph.walkLength_reverse]

theorem walkLength_nonneg {u v : V} (p : P.graph.Walk u v) : 0 ≤ P.walkLength p :=
  SimpleGraph.walkLength_nonneg P.edgeLength (fun a b _ ↦ P.edgeLength_nonneg s(a, b)) p

/-- Euclidean distance between endpoints is bounded by the length of any connecting walk. -/
theorem dist_le_walkLength {u v : V} (p : P.graph.Walk u v) :
    dist (P.pos u) (P.pos v) ≤ P.walkLength p := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    rw [walkLength_cons]
    linarith [dist_triangle (P.pos a) (P.pos b) (P.pos c)]

/-- Shortest-path graph distance `d_P(u, v)` between vertices `u` and `v`, reusing
`CslibFrontier`'s `SimpleGraph.vertexDist`. -/
noncomputable def vertexDist (u v : V) : ℝ :=
  SimpleGraph.vertexDist P.graph P.edgeLength u v

theorem vertexDist_le {u v : V} (p : P.graph.Walk u v) :
    P.vertexDist u v ≤ P.walkLength p :=
  SimpleGraph.vertexDist_le (fun a b _ ↦ P.edgeLength_nonneg s(a, b)) p

theorem vertexDist_nonneg (u v : V) : 0 ≤ P.vertexDist u v :=
  SimpleGraph.vertexDist_nonneg (fun a b _ ↦ P.edgeLength_nonneg s(a, b)) u v

@[simp]
theorem vertexDist_self (u : V) : P.vertexDist u u = 0 :=
  SimpleGraph.vertexDist_self (fun a b _ ↦ P.edgeLength_nonneg s(a, b)) u

theorem vertexDist_comm (u v : V) : P.vertexDist u v = P.vertexDist v u :=
  SimpleGraph.vertexDist_comm u v

theorem vertexDist_triangle {u v w : V}
    (h1 : P.graph.Reachable u v) (h2 : P.graph.Reachable v w) :
    P.vertexDist u w ≤ P.vertexDist u v + P.vertexDist v w :=
  SimpleGraph.vertexDist_triangle (fun a b _ ↦ P.edgeLength_nonneg s(a, b)) h1 h2

theorem exists_isPath_walkLength_eq_vertexDist [Finite V] {u v : V} (hr : P.graph.Reachable u v) :
    ∃ p : P.graph.Walk u v, p.IsPath ∧ P.walkLength p = P.vertexDist u v :=
  SimpleGraph.exists_isPath_walkLength_eq_vertexDist (fun a b _ ↦ P.edgeLength_nonneg s(a, b)) hr

theorem dist_le_vertexDist [Finite V] {u v : V} (hr : P.graph.Reachable u v) :
    dist (P.pos u) (P.pos v) ≤ P.vertexDist u v := by
  obtain ⟨p, -, hp⟩ := P.exists_isPath_walkLength_eq_vertexDist hr
  rw [← hp]
  exact P.dist_le_walkLength p

/-- Induced geometric subgraph on a vertex subset `S ⊆ V`. -/
@[expose] def induce (S : Set V) : GeometricGraph S where
  graph := P.graph.induce S
  pos := fun v ↦ P.pos v.1
  pos_injective := fun _ _ h ↦ Subtype.ext (P.pos_injective h)

/-- View a connected geometric graph as a `CslibFrontier` `SimpleGraph.WeightedGraph`. -/
@[expose] noncomputable def toWeightedGraph (hconn : P.graph.Connected) :
    SimpleGraph.WeightedGraph V where
  graph := P.graph
  weight := P.edgeLength
  weight_pos := fun _ _ h ↦ P.edgeLength_pos h
  connected := hconn

/-- Canonical planar embedding of the `CslibFrontier` metric graph into `ℝ²`. -/
noncomputable def embed (hconn : P.graph.Connected) :
    SimpleGraph.MetricGraph (P.toWeightedGraph hconn) → Point2 :=
  SimpleGraph.MetricGraph.lift
    P.pos
    (fun d t ↦ AffineMap.lineMap (P.pos d.fst) (P.pos d.snd) (t : ℝ))
    (fun d ↦ by simp)
    (fun d ↦ by simp)
    (fun d t ↦ by
      rw [unitInterval.coe_symm_eq, AffineMap.lineMap_apply_one_sub]
      rfl)

@[simp]
theorem embed_vertex (hconn : P.graph.Connected) (v : V) :
    P.embed hconn (SimpleGraph.MetricGraph.vertex v) = P.pos v := by
  simp [embed]

@[simp]
theorem embed_edgePoint (hconn : P.graph.Connected)
    (d : (P.toWeightedGraph hconn).graph.Dart) (t : unitInterval) :
    P.embed hconn (SimpleGraph.MetricGraph.edgePoint d t) =
      AffineMap.lineMap (P.pos d.fst) (P.pos d.snd) (t : ℝ) := by
  simp [embed]

/-- The planar embedding of a finite connected geometric graph is 1-Lipschitz with respect to
the metric-graph shortest-path distance `d_P`. -/
theorem dist_embed_le [Finite V] (hconn : P.graph.Connected)
    (p q : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) :
    dist (P.embed hconn p) (P.embed hconn q) ≤ dist p q := by
  refine SimpleGraph.MetricGraph.dist_map_le_of_edgePoint_dist_le (P.embed hconn) (fun d s t ↦ ?_)
    p q
  rw [embed_edgePoint, embed_edgePoint, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
    dist_eq_norm]
  simp only [vsub_eq_sub, vadd_eq_add]
  have hsub :
      (s : ℝ) • (P.pos d.snd - P.pos d.fst) + P.pos d.fst -
        ((t : ℝ) • (P.pos d.snd - P.pos d.fst) + P.pos d.fst) =
      ((s : ℝ) - (t : ℝ)) • (P.pos d.snd - P.pos d.fst) := by
    rw [sub_smul]
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
  have hw : (P.toWeightedGraph hconn).weight d.edge = dist (P.pos d.fst) (P.pos d.snd) := by
    change P.edgeLength s(d.fst, d.snd) = dist (P.pos d.fst) (P.pos d.snd)
    exact P.edgeLength_mk d.fst d.snd
  rw [hw]

/-- An edge `e` is cut by a set `D ⊆ ℝ²` if exactly one of its endpoints lies in `D`. -/
def IsCutBy (D : Set Point2) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v ↦ (P.pos u ∈ D ∧ P.pos v ∉ D) ∨ (P.pos v ∈ D ∧ P.pos u ∉ D),
    fun _ _ ↦ propext or_comm⟩ e

theorem isCutBy_mk_iff (D : Set Point2) (u v : V) :
    P.IsCutBy D s(u, v) ↔ (P.pos u ∈ D ∧ P.pos v ∉ D) ∨ (P.pos v ∈ D ∧ P.pos u ∉ D) := by
  simp [IsCutBy]

/-- **Definition 1 (`def:density`, `main.tex:125-130`)**: A geometric graph `P = (V, E)` is
`λ`-low density if for every closed disk of radius `r > 0` in `ℝ²`, there are finitely many,
and at most `λ`, edges of length at least `2r` intersecting the disk. -/
def IsLowDensity (lam : ℕ) : Prop :=
  ∀ (c : Point2) (r : ℝ), 0 < r →
    let Ehit := { e ∈ P.graph.edgeSet |
      2 * r ≤ P.edgeLength e ∧ (P.edgeSegment e ∩ Metric.closedBall c r).Nonempty }
    Ehit.Finite ∧ Ehit.ncard ≤ lam

/-- **Definition 4 (`def:lanky`, `main.tex:286-290`)**: A geometric graph `P = (V, E)` is
`τ`-lanky if for every closed disk of radius `r > 0` centered at any vertex `v ∈ V`, there are
finitely many, and at most `τ`, edges of length at least `r` cut by the disk. -/
def IsLanky (tau : ℕ) : Prop :=
  ∀ (v : V) (r : ℝ), 0 < r →
    let Ecut := { e ∈ P.graph.edgeSet |
      r ≤ P.edgeLength e ∧ P.IsCutBy (Metric.closedBall (P.pos v) r) e }
    Ecut.Finite ∧ Ecut.ncard ≤ tau

/-- **Definition 5 (`def:spanner`, `main.tex:296-299`)**: A geometric graph `P = (V, E)` is a
`t`-spanner if every pair of vertices `u, v ∈ V` is joined by a walk of length at most
`t * ‖u - v‖` (equivalently, `P` is connected and `d_P(u, v) ≤ t * ‖u - v‖`). -/
def IsSpanner (t : ℝ) : Prop :=
  ∀ u v : V, ∃ p : P.graph.Walk u v, P.walkLength p ≤ t * dist (P.pos u) (P.pos v)

theorem IsSpanner.connected {t : ℝ} (h : P.IsSpanner t) [Nonempty V] : P.graph.Connected :=
  SimpleGraph.Connected.mk fun u v ↦ let ⟨p, _⟩ := h u v; ⟨p⟩

theorem IsSpanner.vertexDist_le {t : ℝ} (h : P.IsSpanner t) (u v : V) :
    P.vertexDist u v ≤ t * dist (P.pos u) (P.pos v) := by
  obtain ⟨p, hp⟩ := h u v
  exact (P.vertexDist_le p).trans hp

theorem IsSpanner.one_le {t : ℝ} (h : P.IsSpanner t) [Nontrivial V] : 1 ≤ t := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hpos : 0 < dist (P.pos u) (P.pos v) := dist_pos.mpr fun heq ↦ huv (P.pos_injective heq)
  obtain ⟨p, hp⟩ := h u v
  have hle : dist (P.pos u) (P.pos v) ≤ t * dist (P.pos u) (P.pos v) :=
    (P.dist_le_walkLength p).trans hp
  nlinarith

end GeometricGraph

/-! ### Polygonal curves and continuous Fréchet distance -/

/-- A continuous, monotone surjection (reparameterization) of the unit interval `[0, 1]`. -/
structure IsReparam (α : unitInterval → unitInterval) : Prop where
  /-- Continuity of the reparameterization. -/
  continuous : Continuous α
  /-- Monotonicity of the reparameterization. -/
  monotone : Monotone α
  /-- Maps `0` to `0`. -/
  map_zero : α 0 = 0
  /-- Maps `1` to `1`. -/
  map_one : α 1 = 1

theorem isReparam_id : IsReparam (id : unitInterval → unitInterval) :=
  ⟨continuous_id, monotone_id, rfl, rfl⟩

theorem IsReparam.comp {α β : unitInterval → unitInterval}
    (hα : IsReparam α) (hβ : IsReparam β) : IsReparam (α ∘ β) :=
  ⟨hα.continuous.comp hβ.continuous, hα.monotone.comp hβ.monotone,
    by simp [hβ.map_zero, hα.map_zero], by simp [hβ.map_one, hα.map_one]⟩

/-- Continuous Fréchet distance `d_F(f, g)` between two parameterized curves `f, g : [0, 1] → E`.
-/
noncomputable def frechetDist {E : Type*} [PseudoMetricSpace E]
    (f g : unitInterval → E) : ℝ :=
  sInf { d : ℝ | 0 ≤ d ∧ ∃ α β, IsReparam α ∧ IsReparam β ∧
    ∀ t : unitInterval, dist (f (α t)) (g (β t)) ≤ d }

/-- Linear parameterization of the straight line segment from `p` to `q` on `[0, 1]`. -/
def segmentCurve {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : E) (t : unitInterval) : E :=
  AffineMap.lineMap p q (t : ℝ)

@[simp]
theorem segmentCurve_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (p q : E) :
    segmentCurve p q 0 = p := by
  simp [segmentCurve]

@[simp]
theorem segmentCurve_one {E : Type*} [AddCommGroup E] [Module ℝ E] (p q : E) :
    segmentCurve p q 1 = q := by
  simp [segmentCurve]

/-- A polygonal curve in `E` given by `m + 1` vertices (`m` segments). -/
@[ext]
structure PolygonalCurve (E : Type*) where
  /-- Number of segments (so there are `numSegs + 1` vertices). -/
  numSegs : ℕ
  /-- The sequence of vertices `q_0, q_1, ..., q_m`. -/
  vert : Fin (numSegs + 1) → E

namespace PolygonalCurve

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Number of vertices `m = numSegs + 1` of the polygonal curve. -/
def numVerts (Q : PolygonalCurve E) : ℕ := Q.numSegs + 1

/-- Piecewise linear evaluation of a polygonal curve at parameter `t ∈ [0, 1]`. -/
noncomputable def eval (Q : PolygonalCurve E) (t : unitInterval) : E :=
  if h : Q.numSegs = 0 then
    Q.vert ⟨0, Nat.zero_lt_succ _⟩
  else
    let s : ℝ := (t : ℝ) * (Q.numSegs : ℝ)
    let i : ℕ := min (Nat.floor s) (Q.numSegs - 1)
    have hi : i < Q.numSegs := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt h)
    let frac : ℝ := s - (i : ℝ)
    AffineMap.lineMap (Q.vert ⟨i, Nat.lt_succ_of_lt hi⟩) (Q.vert ⟨i + 1, Nat.succ_lt_succ hi⟩) frac

/-- A single-segment polygonal curve from `p` to `q`. -/
@[expose] def ofSegment (p q : E) : PolygonalCurve E where
  numSegs := 1
  vert := ![p, q]

/-- Polygonal curve traced by a walk in a geometric graph. -/
@[expose] def ofWalk {V : Type*} (P : GeometricGraph V) {u v : V} (p : P.graph.Walk u v) :
    PolygonalCurve Point2 where
  numSegs := p.length
  vert := fun i ↦ P.pos (p.getVert i.1)

end PolygonalCurve

/-- Minimum Fréchet distance `min_{π : u ↝ v} d_F(π, f)` over all walks from `u` to `v` in `P`
(taking value `⊤` when `u` and `v` are disconnected). -/
noncomputable def minWalkFrechet {V : Type*} (P : GeometricGraph V) (u v : V)
    (f : unitInterval → Point2) : WithTop ℝ := by
  classical
  exact if P.graph.Reachable u v then
    ((sInf { d : ℝ | ∃ π : P.graph.Walk u v, frechetDist (PolygonalCurve.ofWalk P π).eval f = d }
      : ℝ) : WithTop ℝ)
  else
    ⊤

/-- Minimum Fréchet distance `min_{u, v ∈ V, π : u ↝ v} d_F(π, f)` over all graph walks in `P`
(Problems `prob:segm` and `prob:mmq`). -/
noncomputable def minGraphFrechet {V : Type*} (P : GeometricGraph V)
    (f : unitInterval → Point2) : ℝ :=
  sInf { d : ℝ | ∃ (u v : V) (π : P.graph.Walk u v),
    frechetDist (PolygonalCurve.ofWalk P π).eval f = d }

/-- Point-to-segment Euclidean distance `min_{x ∈ segment p q} ‖x - s‖`. -/
noncomputable def distPointToSegment (s p q : Point2) : ℝ :=
  sInf ((fun x ↦ dist s x) '' segment ℝ p q)

/-! ### Squares in `ℝ²`, cubes and troughs in `ℝ³`, and 3D low density -/

/-- An axis-parallel closed square in `ℝ²` centered at `center` with half-side `halfSide`
(so side length `2 * halfSide`). -/
@[ext]
structure Square2D where
  /-- Center of the square. -/
  center : Point2
  /-- Half of the side length (`r ≥ 0`, side length `2r`). -/
  halfSide : ℝ

/-- Point set of an axis-parallel closed square of center `S.center` and side length
`2 * S.halfSide`. -/
def Square2D.toSet (S : Square2D) : Set Point2 :=
  { p : Point2 | |p 0 - S.center 0| ≤ S.halfSide ∧ |p 1 - S.center 1| ≤ S.halfSide }

/-- Concentric square scaled by factor `c` (e.g., `S.scale 2` has side length `4r`). -/
def Square2D.scale (S : Square2D) (c : ℝ) : Square2D :=
  ⟨S.center, c * S.halfSide⟩

/-- An axis-parallel closed cube `H_r = [c_0, c_0 + r] × [c_1, c_1 + r] × [c_2, c_2 + r]` in `ℝ³`
with minimum corner `corner` and side length `r`. -/
def AxisCube3 (corner : Point3) (r : ℝ) : Set Point3 :=
  { p : Point3 | ∀ i : Fin 3, corner i ≤ p i ∧ p i ≤ corner i + r }

/-- Side length of the smallest axis-parallel cube enclosing a set `A ⊆ ℝ³`
(`def:ld_3d`, `main.tex:939-940`). -/
noncomputable def objectSize3 (A : Set Point3) : ℝ :=
  sInf { r : ℝ | 0 ≤ r ∧ ∃ corner : Point3, A ⊆ AxisCube3 corner r }

/-- **Definition 18 (`def:ld_3d`, `main.tex:935-941`)**: A set of objects in `ℝ³` is
`k`-low density if for every axis-parallel cube `H_r` of side length `r > 0`, finitely many and
at most `k` objects of size at least `r` intersect `H_r`. -/
def IsLowDensity3D (objs : Set (Set Point3)) (k : ℕ) : Prop :=
  ∀ (corner : Point3) (r : ℝ), 0 < r →
    let Ohit := { A ∈ objs | r ≤ objectSize3 A ∧ (A ∩ AxisCube3 corner r).Nonempty }
    Ohit.Finite ∧ Ohit.ncard ≤ k

/-- **Definition 19 (`def:trough`, `main.tex:968-975`)**: The 3D trough of a segment `e = ab ⊂ ℝ²`
with parameter `ε`,
`trough(e, ε) = {(x, y, z) ∈ ℝ³ | d((x, y), e) ≤ 4z ≤ 8 |e| / ε}`. -/
def trough (a b : Point2) (eps : ℝ) : Set Point3 :=
  { p : Point3 | distPointToSegment (projXY p) a b ≤ 4 * p 2 ∧
    4 * p 2 ≤ 8 * dist a b / eps }

/-- Trough of an edge `e ∈ Sym2 V` of a geometric graph `P`. -/
def GeometricGraph.edgeTrough {V : Type*} (P : GeometricGraph V) (e : Sym2 V) (eps : ℝ) :
    Set Point3 :=
  Sym2.lift ⟨fun u v ↦ trough (P.pos u) (P.pos v) eps, fun _ _ ↦ by
    ext p
    simp only [trough, Set.mem_ofPred_eq, distPointToSegment, segment_symm, dist_comm]⟩ e

@[simp]
theorem GeometricGraph.edgeTrough_mk {V : Type*} (P : GeometricGraph V) (u v : V) (eps : ℝ) :
    P.edgeTrough s(u, v) eps = trough (P.pos u) (P.pos v) eps := by
  simp [GeometricGraph.edgeTrough]

/-! ### Semantic interface lemmas -/

theorem GeometricGraph.complexity_eq {V : Type*} [Fintype V] (P : GeometricGraph V) :
    P.complexity = Fintype.card V + P.graph.edgeSet.ncard := by rfl

@[simp]
theorem GeometricGraph.induce_graph {V : Type*} (P : GeometricGraph V) (S : Set V) :
    (P.induce S).graph = P.graph.induce S := by rfl

@[simp]
theorem GeometricGraph.induce_pos {V : Type*} (P : GeometricGraph V) (S : Set V) (v : S) :
    (P.induce S).pos v = P.pos v.1 := by rfl

@[simp]
theorem GeometricGraph.toWeightedGraph_graph {V : Type*} (P : GeometricGraph V)
    (hconn : P.graph.Connected) :
    (P.toWeightedGraph hconn).graph = P.graph := by rfl

@[simp]
theorem GeometricGraph.toWeightedGraph_weight {V : Type*} (P : GeometricGraph V)
    (hconn : P.graph.Connected) (e : Sym2 V) :
    (P.toWeightedGraph hconn).weight e = P.edgeLength e := by rfl

theorem GeometricGraph.mem_edgeUnion_iff {V : Type*} (P : GeometricGraph V) {x : Point2} :
    x ∈ P.edgeUnion ↔ ∃ e ∈ P.graph.edgeSet, x ∈ P.edgeSegment e := by
  simp [GeometricGraph.edgeUnion]

theorem GeometricGraph.isLowDensity_iff {V : Type*} (P : GeometricGraph V) {lam : ℕ} :
    P.IsLowDensity lam ↔
      ∀ (c : Point2) (r : ℝ), 0 < r →
        let Ehit := { e ∈ P.graph.edgeSet |
          2 * r ≤ P.edgeLength e ∧ (P.edgeSegment e ∩ Metric.closedBall c r).Nonempty }
        Ehit.Finite ∧ Ehit.ncard ≤ lam := by rfl

theorem GeometricGraph.isLanky_iff {V : Type*} (P : GeometricGraph V) {tau : ℕ} :
    P.IsLanky tau ↔
      ∀ (v : V) (r : ℝ), 0 < r →
        let Ecut := { e ∈ P.graph.edgeSet |
          r ≤ P.edgeLength e ∧ P.IsCutBy (Metric.closedBall (P.pos v) r) e }
        Ecut.Finite ∧ Ecut.ncard ≤ tau := by rfl

theorem GeometricGraph.isSpanner_iff {V : Type*} (P : GeometricGraph V) {t : ℝ} :
    P.IsSpanner t ↔
      ∀ u v : V, ∃ p : P.graph.Walk u v, P.walkLength p ≤ t * dist (P.pos u) (P.pos v) := by rfl

theorem isReparam_iff {α : unitInterval → unitInterval} :
    IsReparam α ↔ Continuous α ∧ Monotone α ∧ α 0 = 0 ∧ α 1 = 1 :=
  ⟨fun h ↦ ⟨h.continuous, h.monotone, h.map_zero, h.map_one⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

theorem segmentCurve_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : E) (t : unitInterval) :
    segmentCurve p q t = AffineMap.lineMap p q (t : ℝ) := by rfl

theorem frechetDist_eq_sInf {E : Type*} [PseudoMetricSpace E]
    (f g : unitInterval → E) :
    frechetDist f g = sInf { d : ℝ | 0 ≤ d ∧ ∃ α β, IsReparam α ∧ IsReparam β ∧
      ∀ t : unitInterval, dist (f (α t)) (g (β t)) ≤ d } := by rfl

@[simp]
theorem PolygonalCurve.numVerts_eq {E : Type*}
    (Q : PolygonalCurve E) : Q.numVerts = Q.numSegs + 1 := by rfl

@[simp]
theorem PolygonalCurve.ofSegment_numSegs {E : Type*} (p q : E) :
    (PolygonalCurve.ofSegment p q).numSegs = 1 := by rfl

@[simp]
theorem PolygonalCurve.ofSegment_vert_zero {E : Type*} (p q : E) :
    (PolygonalCurve.ofSegment p q).vert 0 = p := by rfl

@[simp]
theorem PolygonalCurve.ofSegment_vert_one {E : Type*} (p q : E) :
    (PolygonalCurve.ofSegment p q).vert 1 = q := by rfl

@[simp]
theorem PolygonalCurve.ofWalk_numSegs {V : Type*} (P : GeometricGraph V) {u v : V}
    (p : P.graph.Walk u v) : (PolygonalCurve.ofWalk P p).numSegs = p.length := by rfl

@[simp]
theorem PolygonalCurve.ofWalk_vert {V : Type*} (P : GeometricGraph V) {u v : V}
    (p : P.graph.Walk u v) (i : Fin (p.length + 1)) :
    (PolygonalCurve.ofWalk P p).vert i = P.pos (p.getVert i.1) := by rfl

theorem PolygonalCurve.eval_of_numSegs_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : PolygonalCurve E) (h : Q.numSegs = 0) (t : unitInterval) :
    Q.eval t = Q.vert ⟨0, Nat.zero_lt_succ _⟩ := by
  simp [PolygonalCurve.eval, h]

theorem PolygonalCurve.eval_of_numSegs_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : PolygonalCurve E) (h : Q.numSegs ≠ 0) (t : unitInterval) :
    Q.eval t =
      let s : ℝ := (t : ℝ) * (Q.numSegs : ℝ)
      let i : ℕ := min (Nat.floor s) (Q.numSegs - 1)
      have hi : i < Q.numSegs := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt h)
      AffineMap.lineMap (Q.vert ⟨i, Nat.lt_succ_of_lt hi⟩)
        (Q.vert ⟨i + 1, Nat.succ_lt_succ hi⟩) (s - (i : ℝ)) := by
  simp [PolygonalCurve.eval, h]

theorem minWalkFrechet_of_reachable {V : Type*} (P : GeometricGraph V) {u v : V}
    (h : P.graph.Reachable u v) (f : unitInterval → Point2) :
    minWalkFrechet P u v f =
      ((sInf { d : ℝ | ∃ π : P.graph.Walk u v, frechetDist (PolygonalCurve.ofWalk P π).eval f = d }
        : ℝ) : WithTop ℝ) := by
  classical
  simp [minWalkFrechet, h]

theorem minWalkFrechet_of_not_reachable {V : Type*} (P : GeometricGraph V) {u v : V}
    (h : ¬ P.graph.Reachable u v) (f : unitInterval → Point2) :
    minWalkFrechet P u v f = ⊤ := by
  classical
  simp [minWalkFrechet, h]

theorem minGraphFrechet_eq_sInf {V : Type*} (P : GeometricGraph V) (f : unitInterval → Point2) :
    minGraphFrechet P f =
      sInf { d : ℝ | ∃ (u v : V) (π : P.graph.Walk u v),
        frechetDist (PolygonalCurve.ofWalk P π).eval f = d } := by rfl

theorem distPointToSegment_eq_sInf (s p q : Point2) :
    distPointToSegment s p q = sInf ((fun x ↦ dist s x) '' segment ℝ p q) := by rfl

theorem Square2D.mem_toSet_iff (S : Square2D) {p : Point2} :
    p ∈ S.toSet ↔ |p 0 - S.center 0| ≤ S.halfSide ∧ |p 1 - S.center 1| ≤ S.halfSide := by rfl

@[simp]
theorem Square2D.scale_center (S : Square2D) (c : ℝ) : (S.scale c).center = S.center := by rfl

@[simp]
theorem Square2D.scale_halfSide (S : Square2D) (c : ℝ) :
    (S.scale c).halfSide = c * S.halfSide := by rfl

theorem mem_axisCube3_iff (corner : Point3) (r : ℝ) {p : Point3} :
    p ∈ AxisCube3 corner r ↔ ∀ i : Fin 3, corner i ≤ p i ∧ p i ≤ corner i + r := by rfl

theorem objectSize3_eq_sInf (A : Set Point3) :
    objectSize3 A = sInf { r : ℝ | 0 ≤ r ∧ ∃ corner : Point3, A ⊆ AxisCube3 corner r } := by rfl

theorem isLowDensity3D_iff (objs : Set (Set Point3)) {k : ℕ} :
    IsLowDensity3D objs k ↔
      ∀ (corner : Point3) (r : ℝ), 0 < r →
        let Ohit := { A ∈ objs | r ≤ objectSize3 A ∧ (A ∩ AxisCube3 corner r).Nonempty }
        Ohit.Finite ∧ Ohit.ncard ≤ k := by rfl

theorem mem_trough_iff (a b : Point2) (eps : ℝ) {p : Point3} :
    p ∈ trough a b eps ↔
      distPointToSegment (projXY p) a b ≤ 4 * p 2 ∧ 4 * p 2 ≤ 8 * dist a b / eps := by rfl

end Papers.arxiv_2407_19304
