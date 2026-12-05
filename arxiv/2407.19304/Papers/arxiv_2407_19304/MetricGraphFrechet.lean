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

public import Papers.arxiv_2407_19304.FrechetSegment
public import Papers.arxiv_2407_19304.Defs

import Papers.arxiv_2407_19304.Frechet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Map-Matching on Metric Graphs: Basics, Geodesics, and Endpoints

This module develops the foundational continuous metric-graph Fréchet API underlying Section 5
(`thm:main`, `main.tex:872-879, 1040-1085`) of `arXiv:2407.19304`, where vertices of a polygonal
query curve `Q` may align to interior points of edges of `P` viewed as a `CslibFrontier`
`SimpleGraph.MetricGraph`:

* `minMetricGraphFrechet`: optimal continuous Fréchet distance `inf_γ d_F(embed ∘ γ, f)` over all
  continuous curves `γ : [0, 1] → MetricGraph (P.toWeightedGraph hconn)`.
* `lineMapUnit`, `edgeSegmentCurve`, `walkMetricCurve`, and `exists_geodesic_curve`: continuous
  realizations of intra-edge subsegments, graph walks, and shortest paths in `MetricGraph`.
* `IsEndpointOf`, `endpointsFinset`, `SameEdge`, and straight intra-edge endpoint curves.
-/

public section

open scoped unitInterval

namespace Papers.arxiv_2407_19304

/-! ### Continuous metric-graph Fréchet distance -/

/-- Minimum continuous Fréchet distance `inf_γ d_F(embed ∘ γ, f)` over all continuous paths
`γ : [0, 1] → SimpleGraph.MetricGraph (P.toWeightedGraph hconn)` in the metric graph of `P`. -/
noncomputable def minMetricGraphFrechet {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) (f : unitInterval → Point2) : ℝ :=
  sInf { d : ℝ | ∃ γ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
    Continuous γ ∧ frechetDist (P.embed hconn ∘ γ) f = d }

theorem minMetricGraphFrechet_nonneg {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) (f : unitInterval → Point2) :
    0 ≤ minMetricGraphFrechet P hconn f := by
  unfold minMetricGraphFrechet
  refine Real.sInf_nonneg ?_
  rintro _ ⟨γ, -, rfl⟩
  exact frechetDist_nonneg _ _

theorem minMetricGraphFrechet_le {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) (f : unitInterval → Point2)
    (γ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
    (hγ : Continuous γ) :
    minMetricGraphFrechet P hconn f ≤ frechetDist (P.embed hconn ∘ γ) f := by
  unfold minMetricGraphFrechet
  refine csInf_le ⟨0, ?_⟩ ⟨γ, hγ, rfl⟩
  rintro _ ⟨_, -, rfl⟩
  exact frechetDist_nonneg _ _

theorem exists_curve_of_minMetricGraphFrechet_lt {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) (f : unitInterval → Point2) {r : ℝ}
    (hr : minMetricGraphFrechet P hconn f < r) :
    ∃ γ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
      Continuous γ ∧ frechetDist (P.embed hconn ∘ γ) f < r := by
  have hne : { d : ℝ | ∃ γ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
      Continuous γ ∧ frechetDist (P.embed hconn ∘ γ) f = d }.Nonempty := by
    obtain ⟨v₀⟩ := hconn.nonempty
    exact ⟨_, fun _ ↦ SimpleGraph.MetricGraph.vertex v₀, continuous_const, rfl⟩
  obtain ⟨d, ⟨γ, hγ, rfl⟩, hd⟩ := exists_lt_of_csInf_lt hne hr
  exact ⟨γ, hγ, hd⟩

theorem continuous_embed {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) :
    Continuous (P.embed hconn) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ ?_).continuous
  simpa using P.dist_embed_le hconn p q

/-! ### Intra-edge subsegments, walk curves, and metric-graph geodesics -/

/-- Linear interpolation inside `[0, 1]` between `s₁` and `s₂`. -/
def lineMapUnit (s₁ s₂ t : unitInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) * (s₁ : ℝ) + (t : ℝ) * (s₂ : ℝ),
    ⟨by nlinarith [t.2.1, t.2.2, s₁.2.1, s₂.2.1],
     by nlinarith [t.2.1, t.2.2, s₁.2.2, s₂.2.2]⟩⟩

@[simp]
theorem lineMapUnit_coe (s₁ s₂ t : unitInterval) :
    (lineMapUnit s₁ s₂ t : ℝ) = (1 - (t : ℝ)) * (s₁ : ℝ) + (t : ℝ) * (s₂ : ℝ) := by rfl

@[simp]
theorem lineMapUnit_zero (s₁ s₂ : unitInterval) : lineMapUnit s₁ s₂ 0 = s₁ := by
  apply Subtype.ext; simp [lineMapUnit]

@[simp]
theorem lineMapUnit_one (s₁ s₂ : unitInterval) : lineMapUnit s₁ s₂ 1 = s₂ := by
  apply Subtype.ext; simp [lineMapUnit]

theorem continuous_lineMapUnit (s₁ s₂ : unitInterval) : Continuous (lineMapUnit s₁ s₂) := by
  unfold lineMapUnit
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- Straight subsegment curve inside a single dart `d` from parameter `s₁` to `s₂`. -/
noncomputable def edgeSegmentCurve {V : Type*} (P : GeometricGraph V) (hconn : P.graph.Connected)
    (d : (P.toWeightedGraph hconn).graph.Dart) (s₁ s₂ : unitInterval) :
    unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn) :=
  fun t ↦ SimpleGraph.MetricGraph.edgePoint d (lineMapUnit s₁ s₂ t)

@[simp]
theorem edgeSegmentCurve_zero {V : Type*} (P : GeometricGraph V) (hconn : P.graph.Connected)
    (d : (P.toWeightedGraph hconn).graph.Dart) (s₁ s₂ : unitInterval) :
    edgeSegmentCurve P hconn d s₁ s₂ 0 = SimpleGraph.MetricGraph.edgePoint d s₁ := by
  simp [edgeSegmentCurve]

@[simp]
theorem edgeSegmentCurve_one {V : Type*} (P : GeometricGraph V) (hconn : P.graph.Connected)
    (d : (P.toWeightedGraph hconn).graph.Dart) (s₁ s₂ : unitInterval) :
    edgeSegmentCurve P hconn d s₁ s₂ 1 = SimpleGraph.MetricGraph.edgePoint d s₂ := by
  simp [edgeSegmentCurve]

theorem continuous_edgeSegmentCurve {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) (d : (P.toWeightedGraph hconn).graph.Dart)
    (s₁ s₂ : unitInterval) : Continuous (edgeSegmentCurve P hconn d s₁ s₂) :=
  (SimpleGraph.MetricGraph.continuous_edgePoint d).comp (continuous_lineMapUnit s₁ s₂)

theorem embed_edgeSegmentCurve {V : Type*} (P : GeometricGraph V) (hconn : P.graph.Connected)
    (d : (P.toWeightedGraph hconn).graph.Dart) (s₁ s₂ t : unitInterval) :
    P.embed hconn (edgeSegmentCurve P hconn d s₁ s₂ t) =
      segmentCurve (P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s₁))
        (P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s₂)) t := by
  simp only [edgeSegmentCurve, P.embed_edgePoint, segmentCurve_apply,
    AffineMap.lineMap_apply_module, lineMapUnit]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem dist_edgeSegmentCurve_le {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) (d : (P.toWeightedGraph hconn).graph.Dart)
    (s₁ s₂ t : unitInterval) :
    dist (SimpleGraph.MetricGraph.edgePoint d s₁) (edgeSegmentCurve P hconn d s₁ s₂ t) ≤
      (P.toWeightedGraph hconn).weight d.edge * |(s₁ : ℝ) - (s₂ : ℝ)| := by
  have h1 := SimpleGraph.MetricGraph.dist_edgePoint_self_le d s₁ (lineMapUnit s₁ s₂ t)
  have hsub : |(s₁ : ℝ) - (lineMapUnit s₁ s₂ t : ℝ)| = (t : ℝ) * |(s₁ : ℝ) - (s₂ : ℝ)| := by
    have heq : (s₁ : ℝ) - (lineMapUnit s₁ s₂ t : ℝ) = (t : ℝ) * ((s₁ : ℝ) - (s₂ : ℝ)) := by
      simp only [lineMapUnit]; ring
    rw [heq, abs_mul, abs_of_nonneg t.2.1]
  rw [hsub] at h1
  have hwt := (P.toWeightedGraph hconn).dart_weight_nonneg d
  have hmul : (t : ℝ) * |(s₁ : ℝ) - (s₂ : ℝ)| ≤ |(s₁ : ℝ) - (s₂ : ℝ)| := by
    nlinarith [t.2.2, abs_nonneg ((s₁ : ℝ) - (s₂ : ℝ))]
  exact le_trans h1 (mul_le_mul_of_nonneg_left hmul hwt)

/-- Continuous realization of a discrete graph walk `π : u ↝ v` in `SimpleGraph.MetricGraph`. -/
noncomputable def walkMetricCurve {V : Type*} (P : GeometricGraph V) (hconn : P.graph.Connected) :
    ∀ {u v : V}, P.graph.Walk u v →
      unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn)
  | u, _, .nil => fun _ ↦ SimpleGraph.MetricGraph.vertex u
  | u, _, .cons h π' =>
    concatCurve (SimpleGraph.MetricGraph.edgePoint ⟨(u, _), h⟩) (walkMetricCurve P hconn π')

@[simp]
theorem walkMetricCurve_zero {V : Type*} (P : GeometricGraph V) (hconn : P.graph.Connected)
    {u v : V} (π : P.graph.Walk u v) :
    walkMetricCurve P hconn π 0 = SimpleGraph.MetricGraph.vertex u := by
  cases π with
  | nil => rfl
  | cons h π' =>
    simp [walkMetricCurve, concatCurve_zero]

@[simp]
theorem walkMetricCurve_one {V : Type*} (P : GeometricGraph V) (hconn : P.graph.Connected)
    {u v : V} (π : P.graph.Walk u v) :
    walkMetricCurve P hconn π 1 = SimpleGraph.MetricGraph.vertex v := by
  induction π with
  | nil => rfl
  | cons h π' ih =>
    simp [walkMetricCurve, concatCurve_one, ih]

theorem continuous_walkMetricCurve {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) {u v : V} (π : P.graph.Walk u v) :
    Continuous (walkMetricCurve P hconn π) := by
  induction π with
  | nil => exact continuous_const
  | cons h π' ih =>
    refine continuous_concatCurve (SimpleGraph.MetricGraph.continuous_edgePoint _) ih ?_
    simp [walkMetricCurve_zero]

theorem embed_comp_concatCurve {V : Type*} (P : GeometricGraph V)
    (hconn : P.graph.Connected)
    {γ₁ γ₂ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn)}
    (hmatch : γ₁ 1 = γ₂ 0) :
    P.embed hconn ∘ concatCurve γ₁ γ₂ =
      concatCurve (P.embed hconn ∘ γ₁) (P.embed hconn ∘ γ₂) := by
  funext t
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · simp only [Function.comp_apply, concatCurve_of_le_half _ _ ht]
  · have ht' : 1 / 2 ≤ (t : ℝ) := le_of_not_ge ht
    have hm' : (P.embed hconn ∘ γ₁) 1 = (P.embed hconn ∘ γ₂) 0 := by
      simp only [Function.comp_apply, hmatch]
    simp only [Function.comp_apply, concatCurve_of_half_le hmatch ht',
      concatCurve_of_half_le hm' ht']

theorem frechetDist_embed_walkMetricCurve_self_zero {V : Type*} [Finite V]
    (P : GeometricGraph V) (hconn : P.graph.Connected) {u v : V} (π : P.graph.Walk u v) :
    frechetDist (P.embed hconn ∘ walkMetricCurve P hconn π)
      (PolygonalCurve.ofWalk P π).eval = 0 := by
  induction π with
  | @nil a =>
    have heq : P.embed hconn ∘ walkMetricCurve P hconn (.nil : P.graph.Walk a a) =
        (PolygonalCurve.ofWalk P (.nil : P.graph.Walk a a)).eval := by
      funext t
      rw [Function.comp_apply, walkMetricCurve, P.embed_vertex,
        PolygonalCurve.eval_of_numSegs_zero _ rfl]
      change P.pos a = P.pos ((SimpleGraph.Walk.nil : P.graph.Walk a a).getVert 0)
      simp
    rw [heq, frechetDist_self]
  | @cons a b c hab π' ih =>
    have hcont_w := (continuous_embed P hconn).comp
      (continuous_walkMetricCurve P hconn (.cons hab π'))
    rw [frechetDist_comm]
    change frechetDist (PolygonalCurve.ofWalk P ((SimpleGraph.Walk.cons hab .nil).append π')).eval
      (P.embed hconn ∘ walkMetricCurve P hconn (.cons hab π')) = 0
    rw [frechetDist_ofWalk_append P (.cons hab .nil) π' hcont_w, frechetDist_comm]
    have hmatch_w : (SimpleGraph.MetricGraph.edgePoint
        (⟨(a, b), hab⟩ : (P.toWeightedGraph hconn).graph.Dart) 1) =
        walkMetricCurve P hconn π' 0 := by simp [walkMetricCurve_zero]
    have hcat : P.embed hconn ∘ walkMetricCurve P hconn (.cons hab π') =
        concatCurve (P.embed hconn ∘ SimpleGraph.MetricGraph.edgePoint ⟨(a, b), hab⟩)
          (P.embed hconn ∘ walkMetricCurve P hconn π') :=
      embed_comp_concatCurve P hconn hmatch_w
    rw [hcat]
    have h1eq : P.embed hconn ∘ SimpleGraph.MetricGraph.edgePoint
        (⟨(a, b), hab⟩ : (P.toWeightedGraph hconn).graph.Dart) =
        (PolygonalCurve.ofWalk P (.cons hab .nil)).eval := by
      funext t
      simp only [Function.comp_apply, P.embed_edgePoint]
      rw [PolygonalCurve.eval_of_numSegs_ne_zero _ (by simp)]
      simp only [PolygonalCurve.ofWalk_numSegs, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, Nat.sub_self, min_zero, Nat.cast_one, mul_one,
        Nat.cast_zero, sub_zero, zero_add]
      rfl
    have hle : frechetDist
        (concatCurve (P.embed hconn ∘ SimpleGraph.MetricGraph.edgePoint ⟨(a, b), hab⟩)
          (P.embed hconn ∘ walkMetricCurve P hconn π'))
        (concatCurve (PolygonalCurve.ofWalk P (.cons hab .nil)).eval
          (PolygonalCurve.ofWalk P π').eval) ≤
        max (frechetDist (P.embed hconn ∘ SimpleGraph.MetricGraph.edgePoint ⟨(a, b), hab⟩)
              (PolygonalCurve.ofWalk P (.cons hab .nil)).eval)
            (frechetDist (P.embed hconn ∘ walkMetricCurve P hconn π')
              (PolygonalCurve.ofWalk P π').eval) := by
      refine frechetDist_concat_le
        ((continuous_embed P hconn).comp (SimpleGraph.MetricGraph.continuous_edgePoint _))
        ((continuous_embed P hconn).comp (continuous_walkMetricCurve P hconn π'))
        (PolygonalCurve.continuous_eval _) (PolygonalCurve.continuous_eval _) ?_ ?_
      · simp [walkMetricCurve_zero]
      · simp [ofWalk_eval_one, ofWalk_eval_zero]
    rw [h1eq] at hle ⊢
    rw [frechetDist_self, ih, max_self] at hle
    exact le_antisymm hle (frechetDist_nonneg _ _)

theorem frechetDist_embed_walkMetricCurve {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) {u v : V} (π : P.graph.Walk u v)
    {f : unitInterval → Point2} (hf : Continuous f) :
    frechetDist (P.embed hconn ∘ walkMetricCurve P hconn π) f =
      frechetDist (PolygonalCurve.ofWalk P π).eval f := by
  have h0 := frechetDist_embed_walkMetricCurve_self_zero P hconn π
  have hcw := (continuous_embed P hconn).comp (continuous_walkMetricCurve P hconn π)
  have hcp := PolygonalCurve.continuous_eval (PolygonalCurve.ofWalk P π)
  apply le_antisymm
  · have := frechetDist_triangle hcw hcp hf
    linarith
  · have := frechetDist_triangle hcp hcw hf
    rw [frechetDist_comm (PolygonalCurve.ofWalk P π).eval
      (P.embed hconn ∘ walkMetricCurve P hconn π)] at this
    linarith

private theorem walkLength_eq_simpleGraph {V : Type*} (P : GeometricGraph V) {u v : V}
    (π : P.graph.Walk u v) :
    P.walkLength π = SimpleGraph.walkLength P.edgeLength π := by
  induction π with
  | nil => simp
  | cons h p ih => simp [P.walkLength_cons, SimpleGraph.walkLength_cons, P.edgeLength_mk, ih]

theorem dist_vertex_walkMetricCurve_le {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) {u v : V} (π : P.graph.Walk u v) (t : unitInterval) :
    dist (SimpleGraph.MetricGraph.vertex u : SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
      (walkMetricCurve P hconn π t) ≤ P.walkLength π := by
  induction π generalizing t with
  | @nil a => simp [walkMetricCurve]
  | @cons a b c hab π' ih =>
    rw [P.walkLength_cons]
    simp only [walkMetricCurve]
    let d : (P.toWeightedGraph hconn).graph.Dart := ⟨(a, b), hab⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [concatCurve_of_le_half _ _ ht]
      rw [← SimpleGraph.MetricGraph.edgePoint_zero d]
      have h1 := SimpleGraph.MetricGraph.dist_edgePoint_self_le d 0
        ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩
      have hwt : (P.toWeightedGraph hconn).weight d.edge = dist (P.pos a) (P.pos b) := by
        change P.edgeLength s(a, b) = dist (P.pos a) (P.pos b); exact P.edgeLength_mk a b
      rw [hwt] at h1
      have habs : |((0 : unitInterval) : ℝ) - 2 * (t : ℝ)| = 2 * (t : ℝ) := by
        simp [abs_of_nonneg (show 0 ≤ 2 * (t : ℝ) by linarith [t.2.1])]
      rw [habs] at h1
      nlinarith [dist_nonneg (x := P.pos a) (y := P.pos b), P.walkLength_nonneg π', t.2.1]
    · push Not at ht
      have hm : SimpleGraph.MetricGraph.edgePoint d 1 =
          walkMetricCurve P hconn π' 0 := by simp [d, walkMetricCurve_zero]
      rw [concatCurve_of_half_le hm ht.le]
      have htri := dist_triangle
        (SimpleGraph.MetricGraph.vertex a : SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
        (SimpleGraph.MetricGraph.vertex b)
        (walkMetricCurve P hconn π' ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩)
      have hab_dist : dist (SimpleGraph.MetricGraph.vertex a :
          SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
          (SimpleGraph.MetricGraph.vertex b) ≤ dist (P.pos a) (P.pos b) := by
        rw [SimpleGraph.MetricGraph.dist_vertex]
        have hw : (P.toWeightedGraph hconn).weight = P.edgeLength :=
          funext (P.toWeightedGraph_weight hconn)
        rw [hw]
        have h1 := SimpleGraph.vertexDist_le (fun x y _ ↦ P.edgeLength_nonneg s(x, y))
          (SimpleGraph.Walk.cons hab .nil)
        simpa [SimpleGraph.walkLength_cons, P.edgeLength_mk] using h1
      linarith [ih ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩]

private theorem concatCurve_dist_le {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected)
    {x w : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)}
    {η₁ η₂ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn)}
    {L₁ L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (h11 : η₁ 1 = w) (h20 : η₂ 0 = w)
    (hd1 : ∀ t, dist x (η₁ t) ≤ L₁) (hd2 : ∀ t, dist w (η₂ t) ≤ L₂)
    (t : unitInterval) :
    dist x (concatCurve η₁ η₂ t) ≤ L₁ + L₂ := by
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [concatCurve_of_le_half _ _ ht]
    linarith [hd1 ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩]
  · push Not at ht
    rw [concatCurve_of_half_le (h11.trans h20.symm) ht.le]
    have hxw : dist x w ≤ L₁ := by rw [← h11]; exact hd1 1
    have h2 := hd2 ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩
    exact le_trans (dist_triangle x w _) (by linarith)

/-- Every two points `x, y` in `SimpleGraph.MetricGraph (P.toWeightedGraph hconn)` are joined by
a continuous curve `η` staying within `dist x y` of `x` (and hence with embedded image staying
within `dist x y` of `P.embed hconn x`). -/
theorem exists_geodesic_curve {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected)
    (x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) :
    ∃ η : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
      Continuous η ∧ η 0 = x ∧ η 1 = y ∧
      ∀ t : unitInterval, dist (P.embed hconn (η t)) (P.embed hconn x) ≤ dist x y := by
  let W := P.toWeightedGraph hconn
  let vd := SimpleGraph.vertexDist W.graph W.weight
  have hvd_nn : ∀ u v : V, 0 ≤ vd u v := fun u v ↦
    SimpleGraph.vertexDist_nonneg (fun a b _ ↦ P.edgeLength_nonneg s(a, b)) u v
  have hvv : ∀ u v : V,
      ∃ η : unitInterval → SimpleGraph.MetricGraph W,
        Continuous η ∧ η 0 = SimpleGraph.MetricGraph.vertex u ∧
        η 1 = SimpleGraph.MetricGraph.vertex v ∧
        ∀ t, dist (SimpleGraph.MetricGraph.vertex u) (η t) ≤ vd u v := by
    intro u v
    obtain ⟨π, -, hπ⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
      (fun a b _ ↦ P.edgeLength_nonneg s(a, b)) (hconn u v)
    refine ⟨walkMetricCurve P hconn π, continuous_walkMetricCurve P hconn π,
      walkMetricCurve_zero P hconn π, walkMetricCurve_one P hconn π, fun t ↦ ?_⟩
    have hlen := dist_vertex_walkMetricCurve_le P hconn π t
    rw [walkLength_eq_simpleGraph, hπ] at hlen
    exact hlen
  have hve : ∀ (u : V) (d : W.graph.Dart) (s : unitInterval),
      ∃ η : unitInterval → SimpleGraph.MetricGraph W,
        Continuous η ∧ η 0 = SimpleGraph.MetricGraph.vertex u ∧
        η 1 = SimpleGraph.MetricGraph.edgePoint d s ∧
        ∀ t, dist (SimpleGraph.MetricGraph.vertex u) (η t) ≤
          min (vd u d.fst + (s : ℝ) * W.weight d.edge)
              (vd u d.snd + (1 - (s : ℝ)) * W.weight d.edge) := by
    intro u d s
    rcases le_total (vd u d.fst + (s : ℝ) * W.weight d.edge)
        (vd u d.snd + (1 - (s : ℝ)) * W.weight d.edge) with hle | hle
    · rw [min_eq_left hle]
      obtain ⟨η₁, hc1, h10, h11, hd1⟩ := hvv u d.fst
      let η₂ := edgeSegmentCurve P hconn d 0 s
      refine ⟨concatCurve η₁ η₂,
        continuous_concatCurve hc1 (continuous_edgeSegmentCurve P hconn d 0 s)
          (by simp [h11, η₂]),
        by simp [concatCurve_zero, h10], by simp [concatCurve_one, η₂], fun t ↦ ?_⟩
      refine concatCurve_dist_le P hconn (mul_nonneg s.2.1 (W.dart_weight_nonneg d))
        h11 (by simp [η₂]) hd1 (fun τ ↦ ?_) t
      rw [← SimpleGraph.MetricGraph.edgePoint_zero d]
      have h2 := dist_edgeSegmentCurve_le P hconn d 0 s τ
      have habs : |((0 : unitInterval) : ℝ) - (s : ℝ)| = (s : ℝ) := by
        simp [abs_of_nonneg s.2.1]
      rw [habs, mul_comm] at h2
      exact h2
    · rw [min_eq_right hle]
      obtain ⟨η₁, hc1, h10, h11, hd1⟩ := hvv u d.snd
      let η₂ := edgeSegmentCurve P hconn d 1 s
      refine ⟨concatCurve η₁ η₂,
        continuous_concatCurve hc1 (continuous_edgeSegmentCurve P hconn d 1 s)
          (by simp [h11, η₂]),
        by simp [concatCurve_zero, h10], by simp [concatCurve_one, η₂], fun t ↦ ?_⟩
      refine concatCurve_dist_le P hconn
        (mul_nonneg (sub_nonneg.mpr s.2.2) (W.dart_weight_nonneg d))
        h11 (by simp [η₂]) hd1 (fun τ ↦ ?_) t
      rw [← SimpleGraph.MetricGraph.edgePoint_one d]
      have h2 := dist_edgeSegmentCurve_le P hconn d 1 s τ
      have habs : |((1 : unitInterval) : ℝ) - (s : ℝ)| = 1 - (s : ℝ) := by
        simp [abs_of_nonneg (sub_nonneg.mpr s.2.2)]
      rw [habs, mul_comm] at h2
      exact h2
  have hev : ∀ (d : W.graph.Dart) (s : unitInterval) (u : V),
      ∃ η : unitInterval → SimpleGraph.MetricGraph W,
        Continuous η ∧ η 0 = SimpleGraph.MetricGraph.edgePoint d s ∧
        η 1 = SimpleGraph.MetricGraph.vertex u ∧
        ∀ t, dist (SimpleGraph.MetricGraph.edgePoint d s) (η t) ≤
          min ((s : ℝ) * W.weight d.edge + vd d.fst u)
              ((1 - (s : ℝ)) * W.weight d.edge + vd d.snd u) := by
    intro d s u
    rcases le_total ((s : ℝ) * W.weight d.edge + vd d.fst u)
        ((1 - (s : ℝ)) * W.weight d.edge + vd d.snd u) with hle | hle
    · rw [min_eq_left hle]
      let η₁ := edgeSegmentCurve P hconn d s 0
      obtain ⟨η₂, hc2, h20, h21, hd2⟩ := hvv d.fst u
      refine ⟨concatCurve η₁ η₂,
        continuous_concatCurve (continuous_edgeSegmentCurve P hconn d s 0) hc2
          (by simp [η₁, h20]),
        by simp [concatCurve_zero, η₁], by simp [concatCurve_one, h21], fun t ↦ ?_⟩
      refine concatCurve_dist_le P hconn (hvd_nn _ _) (by simp [η₁]) h20 (fun τ ↦ ?_) hd2 t
      have h1 := dist_edgeSegmentCurve_le P hconn d s 0 τ
      have habs : |(s : ℝ) - ((0 : unitInterval) : ℝ)| = (s : ℝ) := by
        simp [abs_of_nonneg s.2.1]
      rw [habs, mul_comm] at h1
      exact h1
    · rw [min_eq_right hle]
      let η₁ := edgeSegmentCurve P hconn d s 1
      obtain ⟨η₂, hc2, h20, h21, hd2⟩ := hvv d.snd u
      refine ⟨concatCurve η₁ η₂,
        continuous_concatCurve (continuous_edgeSegmentCurve P hconn d s 1) hc2
          (by simp [η₁, h20]),
        by simp [concatCurve_zero, η₁], by simp [concatCurve_one, h21], fun t ↦ ?_⟩
      refine concatCurve_dist_le P hconn (hvd_nn _ _) (by simp [η₁]) h20 (fun τ ↦ ?_) hd2 t
      have h1 := dist_edgeSegmentCurve_le P hconn d s 1 τ
      have habs : |(s : ℝ) - ((1 : unitInterval) : ℝ)| = 1 - (s : ℝ) := by
        rw [abs_sub_comm]; simp [abs_of_nonneg (sub_nonneg.mpr s.2.2)]
      rw [habs, mul_comm] at h1
      exact h1
  have hee_via : ∀ (d₁ : W.graph.Dart) (s₁ : unitInterval) (d₂ : W.graph.Dart) (s₂ : unitInterval),
      ∃ η : unitInterval → SimpleGraph.MetricGraph W,
        Continuous η ∧ η 0 = SimpleGraph.MetricGraph.edgePoint d₁ s₁ ∧
        η 1 = SimpleGraph.MetricGraph.edgePoint d₂ s₂ ∧
        ∀ t, dist (SimpleGraph.MetricGraph.edgePoint d₁ s₁) (η t) ≤
          min (min ((s₁ : ℝ) * W.weight d₁.edge + vd d₁.fst d₂.fst + (s₂ : ℝ) * W.weight d₂.edge)
                ((s₁ : ℝ) * W.weight d₁.edge + vd d₁.fst d₂.snd +
                  (1 - (s₂ : ℝ)) * W.weight d₂.edge))
              (min ((1 - (s₁ : ℝ)) * W.weight d₁.edge + vd d₁.snd d₂.fst +
                  (s₂ : ℝ) * W.weight d₂.edge)
                ((1 - (s₁ : ℝ)) * W.weight d₁.edge + vd d₁.snd d₂.snd +
                  (1 - (s₂ : ℝ)) * W.weight d₂.edge)) := by
    intro d₁ s₁ d₂ s₂
    let A := min (vd d₁.fst d₂.fst + (s₂ : ℝ) * W.weight d₂.edge)
                 (vd d₁.fst d₂.snd + (1 - (s₂ : ℝ)) * W.weight d₂.edge)
    let B := min (vd d₁.snd d₂.fst + (s₂ : ℝ) * W.weight d₂.edge)
                 (vd d₁.snd d₂.snd + (1 - (s₂ : ℝ)) * W.weight d₂.edge)
    have hmin_eq :
        min ((s₁ : ℝ) * W.weight d₁.edge + A) ((1 - (s₁ : ℝ)) * W.weight d₁.edge + B) =
        min (min ((s₁ : ℝ) * W.weight d₁.edge + vd d₁.fst d₂.fst + (s₂ : ℝ) * W.weight d₂.edge)
              ((s₁ : ℝ) * W.weight d₁.edge + vd d₁.fst d₂.snd +
                (1 - (s₂ : ℝ)) * W.weight d₂.edge))
            (min ((1 - (s₁ : ℝ)) * W.weight d₁.edge + vd d₁.snd d₂.fst +
                (s₂ : ℝ) * W.weight d₂.edge)
              ((1 - (s₁ : ℝ)) * W.weight d₁.edge + vd d₁.snd d₂.snd +
                (1 - (s₂ : ℝ)) * W.weight d₂.edge)) := by
      simp only [A, B, add_min, add_assoc]
    rw [← hmin_eq]
    rcases le_total ((s₁ : ℝ) * W.weight d₁.edge + A)
        ((1 - (s₁ : ℝ)) * W.weight d₁.edge + B) with hle | hle
    · rw [min_eq_left hle]
      let η₁ := edgeSegmentCurve P hconn d₁ s₁ 0
      obtain ⟨η₂, hc2, h20, h21, hd2⟩ := hve d₁.fst d₂ s₂
      have hAnn : 0 ≤ A := le_min
        (add_nonneg (hvd_nn _ _) (mul_nonneg s₂.2.1 (W.dart_weight_nonneg d₂)))
        (add_nonneg (hvd_nn _ _) (mul_nonneg (sub_nonneg.mpr s₂.2.2) (W.dart_weight_nonneg d₂)))
      refine ⟨concatCurve η₁ η₂,
        continuous_concatCurve (continuous_edgeSegmentCurve P hconn d₁ s₁ 0) hc2
          (by simp [η₁, h20]),
        by simp [concatCurve_zero, η₁], by simp [concatCurve_one, h21], fun t ↦ ?_⟩
      refine concatCurve_dist_le P hconn hAnn (by simp [η₁]) h20 (fun τ ↦ ?_) hd2 t
      have h1 := dist_edgeSegmentCurve_le P hconn d₁ s₁ 0 τ
      have habs : |(s₁ : ℝ) - ((0 : unitInterval) : ℝ)| = (s₁ : ℝ) := by
        simp [abs_of_nonneg s₁.2.1]
      rw [habs, mul_comm] at h1; exact h1
    · rw [min_eq_right hle]
      let η₁ := edgeSegmentCurve P hconn d₁ s₁ 1
      obtain ⟨η₂, hc2, h20, h21, hd2⟩ := hve d₁.snd d₂ s₂
      have hBnn : 0 ≤ B := le_min
        (add_nonneg (hvd_nn _ _) (mul_nonneg s₂.2.1 (W.dart_weight_nonneg d₂)))
        (add_nonneg (hvd_nn _ _) (mul_nonneg (sub_nonneg.mpr s₂.2.2) (W.dart_weight_nonneg d₂)))
      refine ⟨concatCurve η₁ η₂,
        continuous_concatCurve (continuous_edgeSegmentCurve P hconn d₁ s₁ 1) hc2
          (by simp [η₁, h20]),
        by simp [concatCurve_zero, η₁], by simp [concatCurve_one, h21], fun t ↦ ?_⟩
      refine concatCurve_dist_le P hconn hBnn (by simp [η₁]) h20 (fun τ ↦ ?_) hd2 t
      have h1 := dist_edgeSegmentCurve_le P hconn d₁ s₁ 1 τ
      have habs : |(s₁ : ℝ) - ((1 : unitInterval) : ℝ)| = 1 - (s₁ : ℝ) := by
        rw [abs_sub_comm]; simp [abs_of_nonneg (sub_nonneg.mpr s₁.2.2)]
      rw [habs, mul_comm] at h1; exact h1
  have hmain : ∃ η : unitInterval → SimpleGraph.MetricGraph W,
      Continuous η ∧ η 0 = x ∧ η 1 = y ∧ ∀ t, dist x (η t) ≤ dist x y := by
    induction x using SimpleGraph.MetricGraph.ind_simple with
    | vertex u =>
      induction y using SimpleGraph.MetricGraph.ind_simple with
      | vertex v =>
        obtain ⟨η, hc, h0, h1, hd⟩ := hvv u v
        refine ⟨η, hc, h0, h1, fun t ↦ ?_⟩
        rw [SimpleGraph.MetricGraph.dist_vertex]; exact hd t
      | edgePoint d s =>
        obtain ⟨η, hc, h0, h1, hd⟩ := hve u d s
        refine ⟨η, hc, h0, h1, fun t ↦ ?_⟩
        rw [SimpleGraph.MetricGraph.dist_vertex_edgePoint]; exact hd t
    | edgePoint d₁ s₁ =>
      induction y using SimpleGraph.MetricGraph.ind_simple with
      | vertex v =>
        obtain ⟨η, hc, h0, h1, hd⟩ := hev d₁ s₁ v
        refine ⟨η, hc, h0, h1, fun t ↦ ?_⟩
        rw [SimpleGraph.MetricGraph.dist_edgePoint_vertex]; exact hd t
      | edgePoint d₂ s₂ =>
        by_cases hedge : d₁.edge = d₂.edge
        · have hex_s₂' : ∃ s₂' : unitInterval,
              (SimpleGraph.MetricGraph.edgePoint d₂ s₂ : SimpleGraph.MetricGraph W) =
              SimpleGraph.MetricGraph.edgePoint d₁ s₂' := by
            rcases Sym2.eq_iff.mp hedge.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨s₂, by rw [SimpleGraph.Dart.ext d₂ d₁ (Prod.ext h1 h2)]⟩
            · exact ⟨unitInterval.symm s₂, by
                rw [SimpleGraph.Dart.ext d₂ d₁.symm (Prod.ext h1 h2),
                  SimpleGraph.MetricGraph.edgePoint_symm']⟩
          obtain ⟨s₂', hs₂'⟩ := hex_s₂'
          rw [hs₂']
          rw [SimpleGraph.MetricGraph.dist_edgePoint_edgePoint_same]
          set M_via :=
            min (min ((s₁ : ℝ) * W.weight d₁.edge + vd d₁.fst d₁.fst + (s₂' : ℝ) * W.weight d₁.edge)
                  ((s₁ : ℝ) * W.weight d₁.edge + vd d₁.fst d₁.snd +
                    (1 - (s₂' : ℝ)) * W.weight d₁.edge))
                (min ((1 - (s₁ : ℝ)) * W.weight d₁.edge + vd d₁.snd d₁.fst +
                    (s₂' : ℝ) * W.weight d₁.edge)
                  ((1 - (s₁ : ℝ)) * W.weight d₁.edge + vd d₁.snd d₁.snd +
                    (1 - (s₂' : ℝ)) * W.weight d₁.edge))
          rcases le_total (|(s₁ : ℝ) - (s₂' : ℝ)| * W.weight d₁.edge) M_via with hdir | hdir
          · refine ⟨edgeSegmentCurve P hconn d₁ s₁ s₂',
              continuous_edgeSegmentCurve P hconn d₁ s₁ s₂',
              edgeSegmentCurve_zero P hconn d₁ s₁ s₂',
              edgeSegmentCurve_one P hconn d₁ s₁ s₂', fun t ↦ ?_⟩
            rw [min_eq_left hdir]
            have h1 := dist_edgeSegmentCurve_le P hconn d₁ s₁ s₂' t
            rw [mul_comm] at h1; exact h1
          · obtain ⟨η, hc, h0, h1, hd⟩ := hee_via d₁ s₁ d₁ s₂'
            exact ⟨η, hc, h0, h1, fun t ↦ by rw [min_eq_right hdir]; exact hd t⟩
        · obtain ⟨η, hc, h0, h1, hd⟩ := hee_via d₁ s₁ d₂ s₂
          refine ⟨η, hc, h0, h1, fun t ↦ ?_⟩
          rw [SimpleGraph.MetricGraph.dist_edgePoint_edgePoint_of_edge_ne hedge]
          exact hd t
  obtain ⟨η, hc, h0, h1, hd⟩ := hmain
  refine ⟨η, hc, h0, h1, fun t ↦ ?_⟩
  rw [dist_comm]
  exact le_trans (P.dist_embed_le hconn x (η t)) (hd t)

/-! ### Incident endpoints and same-edge curves -/

/-- `u : V` is an incident vertex (endpoint) of a metric-graph point `x`: either `x = vertex u`,
or `x` lies in the open interior of a dart starting at `u`. -/
def IsEndpointOf {V : Type*} {P : GeometricGraph V} {hconn : P.graph.Connected}
    (u : V) (x : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) : Prop :=
  x = SimpleGraph.MetricGraph.vertex u ∨
  ∃ (d : (P.toWeightedGraph hconn).graph.Dart) (s : unitInterval),
    0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ x = SimpleGraph.MetricGraph.edgePoint d s ∧ u = d.fst

theorem isEndpointOf_iff {V : Type*} {P : GeometricGraph V} {hconn : P.graph.Connected}
    {u : V} {x : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)} :
    IsEndpointOf u x ↔
      x = SimpleGraph.MetricGraph.vertex u ∨
      ∃ (d : (P.toWeightedGraph hconn).graph.Dart) (s : unitInterval),
        0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ x = SimpleGraph.MetricGraph.edgePoint d s ∧ u = d.fst :=
  Iff.rfl

/-- Finite set of incident vertices (endpoints) of a metric-graph point `x` (`card ≤ 2`). -/
noncomputable def endpointsFinset {V : Type*} [Fintype V]
    {P : GeometricGraph V} {hconn : P.graph.Connected}
    (x : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) : Finset V := by
  classical
  exact (Finset.univ : Finset V).filter fun u ↦ IsEndpointOf u x

theorem mem_endpointsFinset_iff {V : Type*} [Fintype V]
    {P : GeometricGraph V} {hconn : P.graph.Connected}
    {x : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)} {u : V} :
    u ∈ endpointsFinset x ↔ IsEndpointOf u x := by
  classical
  simp [endpointsFinset]

theorem isEndpointOf_vertex_iff {V : Type*} {P : GeometricGraph V} {hconn : P.graph.Connected}
    {u v : V} :
    IsEndpointOf u (SimpleGraph.MetricGraph.vertex v :
      SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) ↔ u = v := by
  constructor
  · rintro (heq | ⟨d, s, hs0, hs1, heq, rfl⟩)
    · exact (SimpleGraph.MetricGraph.vertex_inj.mp heq).symm
    · rcases SimpleGraph.MetricGraph.edgePoint_eq_vertex_iff.mp heq.symm with ⟨h0, _⟩ | ⟨h1, _⟩
      · rw [h0] at hs0; simp at hs0
      · rw [h1] at hs1; simp at hs1
  · rintro rfl; exact Or.inl rfl

theorem isEndpointOf_edgePoint_fst {V : Type*} {P : GeometricGraph V} {hconn : P.graph.Connected}
    (d : (P.toWeightedGraph hconn).graph.Dart) (s : unitInterval) (hs1 : (s : ℝ) < 1) :
    IsEndpointOf d.fst (SimpleGraph.MetricGraph.edgePoint d s) := by
  by_cases hs0 : (s : ℝ) = 0
  · left
    have h0 : s = 0 := Subtype.ext hs0
    rw [h0, SimpleGraph.MetricGraph.edgePoint_zero]
  · right
    exact ⟨d, s, lt_of_le_of_ne s.2.1 (Ne.symm hs0), hs1, rfl, rfl⟩

theorem isEndpointOf_edgePoint_snd {V : Type*} {P : GeometricGraph V} {hconn : P.graph.Connected}
    (d : (P.toWeightedGraph hconn).graph.Dart) (s : unitInterval) (hs0 : 0 < (s : ℝ)) :
    IsEndpointOf d.snd (SimpleGraph.MetricGraph.edgePoint d s) := by
  rw [← SimpleGraph.MetricGraph.edgePoint_symm d s]
  exact isEndpointOf_edgePoint_fst d.symm (unitInterval.symm s) (by
    rw [unitInterval.coe_symm_eq]; linarith)

theorem card_endpointsFinset_le_two {V : Type*} [Fintype V]
    {P : GeometricGraph V} {hconn : P.graph.Connected}
    (x : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) :
    (endpointsFinset x).card ≤ 2 := by
  classical
  induction x using SimpleGraph.MetricGraph.ind with
  | vertex v =>
    have hsub : endpointsFinset (SimpleGraph.MetricGraph.vertex v :
        SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) ⊆ {v} := by
      intro u hu
      rw [mem_endpointsFinset_iff, isEndpointOf_vertex_iff] at hu
      exact Finset.mem_singleton.mpr hu
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | edgePoint d s hs0 hs1 =>
    have hsub : endpointsFinset (SimpleGraph.MetricGraph.edgePoint d s :
        SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) ⊆ {d.fst, d.snd} := by
      intro u hu
      rw [mem_endpointsFinset_iff] at hu
      rcases hu with heq | ⟨d', s', hs'0, hs'1, heq, rfl⟩
      · rcases SimpleGraph.MetricGraph.edgePoint_eq_vertex_iff.mp heq with ⟨h0, _⟩ | ⟨h1, _⟩
        · rw [h0] at hs0; simp at hs0
        · rw [h1] at hs1; simp at hs1
      · have he := SimpleGraph.MetricGraph.edgePoint_eq_edgePoint_iff.mp heq
        have hs_ne0 : s ≠ 0 := fun h ↦ by rw [h] at hs0; simp at hs0
        have hs_ne1 : s ≠ 1 := fun h ↦ by rw [h] at hs1; simp at hs1
        rcases he with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, _, hd_or⟩
        · exact absurd h0 hs_ne0
        · exact absurd h1 hs_ne1
        · rcases hd_or with ⟨rfl, _⟩ | ⟨hrev, _⟩
          · simp
          · have : d'.fst = d.snd := by rw [hrev]; rfl
            simp [this]
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two

/-- Any metric-graph point `x` and incident endpoint `u` are connected by a straight intra-edge
continuous curve `η` from `x` to `vertex u` with planar image `segmentCurve (embed x) (pos u)`. -/
theorem exists_curve_to_endpoint {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) {u : V}
    {x : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)} (hu : IsEndpointOf u x) :
    ∃ η : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
      Continuous η ∧ η 0 = x ∧ η 1 = SimpleGraph.MetricGraph.vertex u ∧
      P.embed hconn ∘ η = segmentCurve (P.embed hconn x) (P.pos u) := by
  rcases hu with rfl | ⟨d, s, _, _, rfl, rfl⟩
  · refine ⟨fun _ ↦ SimpleGraph.MetricGraph.vertex u, continuous_const, rfl, rfl, ?_⟩
    funext t
    simp [segmentCurve_apply]
  · refine ⟨edgeSegmentCurve P hconn d s 0, continuous_edgeSegmentCurve P hconn d s 0,
      edgeSegmentCurve_zero P hconn d s 0, by simp, ?_⟩
    funext t
    change P.embed hconn (edgeSegmentCurve P hconn d s 0 t) = _
    rw [embed_edgeSegmentCurve, SimpleGraph.MetricGraph.edgePoint_zero, P.embed_vertex]

/-- Reversed straight intra-edge curve from `vertex u` to `x`. -/
theorem exists_curve_from_endpoint {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) {u : V}
    {x : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)} (hu : IsEndpointOf u x) :
    ∃ η : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
      Continuous η ∧ η 0 = SimpleGraph.MetricGraph.vertex u ∧ η 1 = x ∧
      P.embed hconn ∘ η = segmentCurve (P.pos u) (P.embed hconn x) := by
  rcases hu with rfl | ⟨d, s, _, _, rfl, rfl⟩
  · refine ⟨fun _ ↦ SimpleGraph.MetricGraph.vertex u, continuous_const, rfl, rfl, ?_⟩
    funext t
    simp [segmentCurve_apply]
  · refine ⟨edgeSegmentCurve P hconn d 0 s, continuous_edgeSegmentCurve P hconn d 0 s,
      by simp, edgeSegmentCurve_one P hconn d 0 s, ?_⟩
    funext t
    change P.embed hconn (edgeSegmentCurve P hconn d 0 s t) = _
    rw [embed_edgeSegmentCurve, SimpleGraph.MetricGraph.edgePoint_zero, P.embed_vertex]

/-- Two metric-graph points lie on a common closed edge (or coincide). -/
def SameEdge {V : Type*} {P : GeometricGraph V} {hconn : P.graph.Connected}
    (x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) : Prop :=
  x = y ∨ ∃ (d : (P.toWeightedGraph hconn).graph.Dart) (s₁ s₂ : unitInterval),
    x = SimpleGraph.MetricGraph.edgePoint d s₁ ∧ y = SimpleGraph.MetricGraph.edgePoint d s₂

theorem sameEdge_iff {V : Type*} {P : GeometricGraph V} {hconn : P.graph.Connected}
    {x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)} :
    SameEdge x y ↔
      x = y ∨ ∃ (d : (P.toWeightedGraph hconn).graph.Dart) (s₁ s₂ : unitInterval),
        x = SimpleGraph.MetricGraph.edgePoint d s₁ ∧
        y = SimpleGraph.MetricGraph.edgePoint d s₂ :=
  Iff.rfl

theorem sameEdge_refl {V : Type*} {P : GeometricGraph V} {hconn : P.graph.Connected}
    (x : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) : SameEdge x x :=
  Or.inl rfl

theorem sameEdge_of_edgePoint {V : Type*} {P : GeometricGraph V} {hconn : P.graph.Connected}
    (d : (P.toWeightedGraph hconn).graph.Dart) (s₁ s₂ : unitInterval) :
    SameEdge (SimpleGraph.MetricGraph.edgePoint d s₁) (SimpleGraph.MetricGraph.edgePoint d s₂) :=
  Or.inr ⟨d, s₁, s₂, rfl, rfl⟩

theorem exists_curve_of_sameEdge {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) {x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)}
    (h : SameEdge x y) :
    ∃ η : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
      Continuous η ∧ η 0 = x ∧ η 1 = y ∧
      P.embed hconn ∘ η = segmentCurve (P.embed hconn x) (P.embed hconn y) := by
  rcases h with rfl | ⟨d, s₁, s₂, rfl, rfl⟩
  · refine ⟨fun _ ↦ x, continuous_const, rfl, rfl, ?_⟩
    funext t
    simp [segmentCurve_apply]
  · refine ⟨edgeSegmentCurve P hconn d s₁ s₂, continuous_edgeSegmentCurve P hconn d s₁ s₂,
      edgeSegmentCurve_zero P hconn d s₁ s₂, edgeSegmentCurve_one P hconn d s₁ s₂, ?_⟩
    funext t
    exact embed_edgeSegmentCurve P hconn d s₁ s₂ t

/-! ### Piecewise gluing of continuous curves -/

/-- Piecewise gluing of `m ≥ 1` continuous curves on `[0, 1]` with matching endpoints. -/
noncomputable def glueCurves {E : Type*} {m : ℕ} (hm : 0 < m)
    (γs : Fin m → unitInterval → E) (t : unitInterval) : E :=
  let s : ℝ := (t : ℝ) * (m : ℝ)
  let i : ℕ := min (Nat.floor s) (m - 1)
  have hi : i < m := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt hm.ne')
  let frac : unitInterval :=
    ⟨max 0 (min 1 (s - (i : ℝ))), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  γs ⟨i, hi⟩ frac

theorem glueCurves_on_seg {E : Type*} {m : ℕ} (hm : 0 < m)
    (γs : Fin m → unitInterval → E)
    (hmatch : ∀ j : Fin m, (hj : j.1 + 1 < m) → γs j 1 = γs ⟨j.1 + 1, hj⟩ 0)
    (j : Fin m) {t : unitInterval}
    (hlo : (j.1 : ℝ) ≤ (t : ℝ) * (m : ℝ))
    (hhi : (t : ℝ) * (m : ℝ) ≤ (j.1 : ℝ) + 1) :
    glueCurves hm γs t =
      γs j ⟨(t : ℝ) * (m : ℝ) - (j.1 : ℝ), ⟨by linarith, by linarith⟩⟩ := by
  unfold glueCurves
  dsimp only
  set s : ℝ := (t : ℝ) * (m : ℝ)
  have hj_lt : j.1 < m := j.2
  rcases eq_or_lt_of_le hhi with heq | hlt
  · have hfl : Nat.floor s = j.1 + 1 := by
      rw [heq]
      have : (j.1 : ℝ) + 1 = ((j.1 + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [this, Nat.floor_natCast]
    by_cases hlast : j.1 + 1 < m
    · have hi_eq : min (Nat.floor s) (m - 1) = j.1 + 1 := by rw [hfl]; omega
      have hcast : ((min (Nat.floor s) (m - 1) : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by
        rw [hi_eq]; push_cast; rfl
      have hfrac0 : (⟨max 0 (min 1 (s - ((min (Nat.floor s) (m - 1) : ℕ) : ℝ))),
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : unitInterval) = 0 := by
        apply Subtype.ext
        change max 0 (min 1 (s - ((min (Nat.floor s) (m - 1) : ℕ) : ℝ))) = 0
        rw [hcast, heq]; norm_num
      have hfrac1 : (⟨s - (j.1 : ℝ), ⟨by linarith, by linarith⟩⟩ : unitInterval) = 1 := by
        apply Subtype.ext; change s - (j.1 : ℝ) = 1; linarith
      have hfin : (⟨min (Nat.floor s) (m - 1),
          lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt hm.ne')⟩ : Fin m) =
          ⟨j.1 + 1, hlast⟩ := Fin.ext hi_eq
      rw [hfin, hfrac0, hfrac1, ← hmatch j hlast]
    · have hi_eq : min (Nat.floor s) (m - 1) = j.1 := by rw [hfl]; omega
      have hcast : ((min (Nat.floor s) (m - 1) : ℕ) : ℝ) = (j.1 : ℝ) := by rw [hi_eq]
      have hfin : (⟨min (Nat.floor s) (m - 1),
          lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt hm.ne')⟩ : Fin m) = j :=
        Fin.ext hi_eq
      rw [hfin]
      congr 1; apply Subtype.ext
      change max 0 (min 1 (s - ((min (Nat.floor s) (m - 1) : ℕ) : ℝ))) = s - (j.1 : ℝ)
      rw [hcast, heq]; norm_num
  · have hfl : Nat.floor s = j.1 := by
      rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) j.1])]
      exact ⟨hlo, hlt⟩
    have hi_eq : min (Nat.floor s) (m - 1) = j.1 := by rw [hfl]; omega
    have hcast : ((min (Nat.floor s) (m - 1) : ℕ) : ℝ) = (j.1 : ℝ) := by rw [hi_eq]
    have hfin : (⟨min (Nat.floor s) (m - 1),
        lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt hm.ne')⟩ : Fin m) = j :=
      Fin.ext hi_eq
    rw [hfin]
    congr 1; apply Subtype.ext
    change max 0 (min 1 (s - ((min (Nat.floor s) (m - 1) : ℕ) : ℝ))) = s - (j.1 : ℝ)
    rw [hcast, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem continuous_glueCurves {E : Type*} [TopologicalSpace E] {m : ℕ} (hm : 0 < m)
    (γs : Fin m → unitInterval → E) (hcont : ∀ j, Continuous (γs j))
    (hmatch : ∀ j : Fin m, (hj : j.1 + 1 < m) → γs j 1 = γs ⟨j.1 + 1, hj⟩ 0) :
    Continuous (glueCurves hm γs) := by
  rw [continuous_iff_isClosed]
  intro C hC
  let segSet : Fin m → Set unitInterval := fun j ↦
    { t : unitInterval | (j.1 : ℝ) ≤ (t : ℝ) * (m : ℝ) ∧ (t : ℝ) * (m : ℝ) ≤ (j.1 : ℝ) + 1 }
  have hseg_closed : ∀ j : Fin m, IsClosed (segSet j) := fun j ↦
    (isClosed_le continuous_const (continuous_subtype_val.mul continuous_const)).inter
      (isClosed_le (continuous_subtype_val.mul continuous_const) continuous_const)
  have hcover : (Set.univ : Set unitInterval) = ⋃ j : Fin m, segSet j := by
    ext t
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    set s := (t : ℝ) * (m : ℝ)
    set i := min (Nat.floor s) (m - 1)
    have hi : i < m := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt hm.ne')
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · have hfl : (Nat.floor s : ℝ) ≤ s := Nat.floor_le (mul_nonneg t.2.1 (Nat.cast_nonneg _))
      have hmin : (i : ℝ) ≤ (Nat.floor s : ℝ) := by exact_mod_cast Nat.min_le_left _ _
      linarith
    · change (t : ℝ) * (m : ℝ) ≤ (i : ℝ) + 1
      by_cases hlt : Nat.floor s < m
      · have hi_eq : i = Nat.floor s := by omega
        have := Nat.lt_floor_add_one s
        rw [hi_eq]; linarith
      · have hi_eq : i = m - 1 := by omega
        have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          have : m - 1 + 1 = m := by omega
          exact_mod_cast this
        rw [hi_eq, hm1]
        nlinarith [t.2.2, Nat.cast_nonneg (α := ℝ) m]
  have hpre : glueCurves hm γs ⁻¹' C = ⋃ j : Fin m, segSet j ∩ (glueCurves hm γs ⁻¹' C) := by
    rw [← Set.iUnion_inter, ← hcover, Set.univ_inter]
  rw [hpre]
  refine isClosed_iUnion_of_finite fun j ↦ ?_
  let f_j : unitInterval → E := fun t ↦
    γs j ⟨max 0 (min 1 ((t : ℝ) * (m : ℝ) - (j.1 : ℝ))),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hfj_cont : Continuous f_j := by
    refine (hcont j).comp (Continuous.subtype_mk ?_ _)
    fun_prop
  have heq_set : segSet j ∩ (glueCurves hm γs ⁻¹' C) = segSet j ∩ (f_j ⁻¹' C) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    refine and_congr_right fun ht ↦ ?_
    rw [glueCurves_on_seg hm γs hmatch j ht.1 ht.2]
    have hfj_eq : f_j t =
        γs j ⟨(t : ℝ) * (m : ℝ) - (j.1 : ℝ), ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩ := by
      dsimp only [f_j]; congr 1; apply Subtype.ext
      simp only [min_eq_right (show (t : ℝ) * (m : ℝ) - (j.1 : ℝ) ≤ 1 by linarith [ht.2]),
        max_eq_right (show 0 ≤ (t : ℝ) * (m : ℝ) - (j.1 : ℝ) by linarith [ht.1])]
    rw [hfj_eq]
  rw [heq_set]
  exact (hseg_closed j).inter (hC.preimage hfj_cont)

end Papers.arxiv_2407_19304
