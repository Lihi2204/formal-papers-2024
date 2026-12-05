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

public import Papers.arxiv_2407_19304.MetricGraphFrechet
public import Papers.arxiv_2407_19304.FrechetSegment
public import Papers.arxiv_2407_19304.Defs

import Papers.arxiv_2407_19304.Frechet
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Map-Matching on Metric Graphs: Topological Decomposition and Gluing

This module proves the single-segment topological canonicalization and multi-segment curve
splitting/gluing theorems for `SimpleGraph.MetricGraph` curves used in Section 5 (`thm:main`)
of `arXiv:2407.19304`:

* `metricGraph_segment_decompose`: any continuous curve `γ : [0, 1] → MetricGraph` within Fréchet
  distance `< r` of a line segment `p q` either stays on a single edge (`SameEdge (γ 0) (γ 1)`)
  or decomposes into a prefix-edge + discrete graph walk `π : u ↝ v` + suffix-edge triple.
* `exists_curve_segment_of_walk`: converse assembling a continuous metric-graph curve from a
  discrete walk `π : u ↝ v` and incident endpoints `u` of `x`, `v` of `y`.
* `polygonalCurve_split` and `polygonalCurve_glue`: exact multi-segment decomposition and gluing
  of continuous metric-graph curves against any polygonal curve `Q`.
-/

public section

open scoped unitInterval

namespace Papers.arxiv_2407_19304

/-! ### Open edge interiors and connectedness on `SimpleGraph.MetricGraph` -/

/-- Open edge interior of a dart `d` in `SimpleGraph.MetricGraph`. -/
private def openEdge {V : Type*} {P : GeometricGraph V} {hconn : P.graph.Connected}
    (d : (P.toWeightedGraph hconn).graph.Dart) :
    Set (SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) :=
  { p | ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧
      p = SimpleGraph.MetricGraph.edgePoint d s }

private theorem isOpen_openEdge {V : Type*} [Finite V] {P : GeometricGraph V}
    {hconn : P.graph.Connected} (d : (P.toWeightedGraph hconn).graph.Dart) :
    IsOpen (openEdge d) := by
  rw [Metric.isOpen_iff]
  rintro p ⟨s, hs0, hs1, rfl⟩
  set w := (P.toWeightedGraph hconn).weight d.edge
  have hw_pos : 0 < w := (P.toWeightedGraph hconn).dart_weight_pos d
  set δ := min ((s : ℝ) * w) ((1 - (s : ℝ)) * w)
  have hδ_pos : 0 < δ := lt_min (mul_pos hs0 hw_pos) (mul_pos (sub_pos.mpr hs1) hw_pos)
  refine ⟨δ, hδ_pos, fun q hq ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm] at hq
  have hnot_vert : ∀ v : V,
      dist (SimpleGraph.MetricGraph.edgePoint d s :
        SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
        (SimpleGraph.MetricGraph.vertex v) ≥ δ := by
    intro v
    rw [SimpleGraph.MetricGraph.dist_edgePoint_vertex]
    have h1 := SimpleGraph.vertexDist_nonneg
      (fun a b h ↦ ((P.toWeightedGraph hconn).weight_nonneg h)) d.fst v
    have h2 := SimpleGraph.vertexDist_nonneg
      (fun a b h ↦ ((P.toWeightedGraph hconn).weight_nonneg h)) d.snd v
    exact le_min (le_trans (min_le_left _ _) (by linarith))
      (le_trans (min_le_right _ _) (by linarith))
  induction q using SimpleGraph.MetricGraph.ind with
  | vertex v => exact absurd hq (not_lt.mpr (hnot_vert v))
  | edgePoint d' s' hs'0 hs'1 =>
    by_cases he : d.edge = d'.edge
    · rcases Sym2.eq_iff.mp he.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨s', hs'0, hs'1, by rw [SimpleGraph.Dart.ext d' d (Prod.ext h1 h2)]⟩
      · refine ⟨unitInterval.symm s', ?_, ?_, ?_⟩
        · rw [unitInterval.coe_symm_eq]; linarith
        · rw [unitInterval.coe_symm_eq]; linarith
        · rw [SimpleGraph.Dart.ext d' d.symm (Prod.ext h1 h2),
            SimpleGraph.MetricGraph.edgePoint_symm']
    · exfalso
      rw [SimpleGraph.MetricGraph.dist_edgePoint_edgePoint_of_edge_ne he] at hq
      have hwd' : 0 ≤ (P.toWeightedGraph hconn).weight d'.edge :=
        (P.toWeightedGraph hconn).dart_weight_nonneg d'
      have hvd_nn : ∀ a b : V, 0 ≤ SimpleGraph.vertexDist (P.toWeightedGraph hconn).graph
          (P.toWeightedGraph hconn).weight a b := fun a b ↦
        SimpleGraph.vertexDist_nonneg (fun _ _ h ↦ (P.toWeightedGraph hconn).weight_nonneg h) a b
      have hge1 : δ ≤ (s : ℝ) * w + SimpleGraph.vertexDist (P.toWeightedGraph hconn).graph
          (P.toWeightedGraph hconn).weight d.fst d'.fst +
          (s' : ℝ) * (P.toWeightedGraph hconn).weight d'.edge := by
        have := min_le_left ((s : ℝ) * w) ((1 - (s : ℝ)) * w)
        nlinarith [hvd_nn d.fst d'.fst, s'.2.1]
      have hge2 : δ ≤ (s : ℝ) * w + SimpleGraph.vertexDist (P.toWeightedGraph hconn).graph
          (P.toWeightedGraph hconn).weight d.fst d'.snd +
          (1 - (s' : ℝ)) * (P.toWeightedGraph hconn).weight d'.edge := by
        have := min_le_left ((s : ℝ) * w) ((1 - (s : ℝ)) * w)
        nlinarith [hvd_nn d.fst d'.snd, s'.2.2]
      have hge3 : δ ≤ (1 - (s : ℝ)) * w + SimpleGraph.vertexDist (P.toWeightedGraph hconn).graph
          (P.toWeightedGraph hconn).weight d.snd d'.fst +
          (s' : ℝ) * (P.toWeightedGraph hconn).weight d'.edge := by
        have := min_le_right ((s : ℝ) * w) ((1 - (s : ℝ)) * w)
        nlinarith [hvd_nn d.snd d'.fst, s'.2.1]
      have hge4 : δ ≤ (1 - (s : ℝ)) * w + SimpleGraph.vertexDist (P.toWeightedGraph hconn).graph
          (P.toWeightedGraph hconn).weight d.snd d'.snd +
          (1 - (s' : ℝ)) * (P.toWeightedGraph hconn).weight d'.edge := by
        have := min_le_right ((s : ℝ) * w) ((1 - (s : ℝ)) * w)
        nlinarith [hvd_nn d.snd d'.snd, s'.2.2]
      have hmin : δ ≤ _ := le_min (le_min hge1 hge2) (le_min hge3 hge4)
      exact not_lt.mpr hmin hq

private theorem openEdge_disjoint_of_ne {V : Type*} {P : GeometricGraph V}
    {hconn : P.graph.Connected} {d₁ d₂ : (P.toWeightedGraph hconn).graph.Dart}
    (hne : d₁.edge ≠ d₂.edge) : Disjoint (openEdge d₁) (openEdge d₂) := by
  rw [Set.disjoint_left]
  rintro p ⟨s₁, hs₁0, hs₁1, rfl⟩ ⟨s₂, hs₂0, hs₂1, heq⟩
  have h1 := SimpleGraph.MetricGraph.edgePoint_eq_edgePoint_iff.mp heq
  have hs_ne0 : s₁ ≠ 0 := fun h ↦ by rw [h] at hs₁0; simp at hs₁0
  have hs_ne1 : s₁ ≠ 1 := fun h ↦ by rw [h] at hs₁1; simp at hs₁1
  rcases h1 with ⟨h0, _⟩ | ⟨h1', _⟩ | ⟨_, _, _, _, hd_or⟩
  · exact hs_ne0 h0
  · exact hs_ne1 h1'
  · rcases hd_or with ⟨rfl, _⟩ | ⟨hrev, _⟩
    · exact hne rfl
    · exact hne (by rw [hrev]; exact SimpleGraph.Dart.edge_symm d₂)

private theorem connected_image_openEdge {V : Type*} [Finite V] {P : GeometricGraph V}
    {hconn : P.graph.Connected}
    {f : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn)}
    (hf : Continuous f) {S : Set unitInterval} (hS : IsConnected S)
    (hnoV : ∀ t ∈ S, ∀ v : V, f t ≠ SimpleGraph.MetricGraph.vertex v) :
    ∃ d : (P.toWeightedGraph hconn).graph.Dart, ∀ t ∈ S, f t ∈ openEdge d := by
  obtain ⟨t₀, ht₀⟩ := hS.nonempty
  have hex₀ : ∃ d₀ : (P.toWeightedGraph hconn).graph.Dart, f t₀ ∈ openEdge d₀ := by
    have hnv := hnoV t₀ ht₀
    generalize hp : f t₀ = p at hnv ⊢
    induction p using SimpleGraph.MetricGraph.ind with
    | vertex v => exact absurd rfl (hnv v)
    | edgePoint d s hs0 hs1 => exact ⟨d, s, hs0, hs1, rfl⟩
  obtain ⟨d₀, hd₀⟩ := hex₀
  refine ⟨d₀, ?_⟩
  let U : Set (SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) := openEdge d₀
  let V_open : Set (SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) :=
    ⋃ (d : (P.toWeightedGraph hconn).graph.Dart) (_ : d.edge ≠ d₀.edge), openEdge d
  have hU_open : IsOpen U := isOpen_openEdge d₀
  have hV_open : IsOpen V_open := isOpen_iUnion fun d ↦ isOpen_iUnion fun _ ↦ isOpen_openEdge d
  have hsub : f '' S ⊆ U ∪ V_open := by
    rintro p ⟨t, ht, rfl⟩
    have hnv := hnoV t ht
    generalize hft : f t = q at hnv ⊢
    induction q using SimpleGraph.MetricGraph.ind with
    | vertex v => exact absurd rfl (hnv v)
    | edgePoint d s hs0 hs1 =>
      by_cases he : d.edge = d₀.edge
      · left
        rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨s, hs0, hs1, by rw [SimpleGraph.Dart.ext d d₀ (Prod.ext h1 h2)]⟩
        · refine ⟨unitInterval.symm s, ?_, ?_, ?_⟩
          · rw [unitInterval.coe_symm_eq]; linarith
          · rw [unitInterval.coe_symm_eq]; linarith
          · rw [SimpleGraph.Dart.ext d d₀.symm (Prod.ext h1 h2),
              SimpleGraph.MetricGraph.edgePoint_symm']
      · right
        exact Set.mem_iUnion₂.mpr ⟨d, he, ⟨s, hs0, hs1, rfl⟩⟩
  have hdisj : (f '' S) ∩ (U ∩ V_open) = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro _ hpU hpV
    rcases Set.mem_iUnion₂.mp hpV with ⟨d, hne, hpd⟩
    exact Set.disjoint_left.mp (openEdge_disjoint_of_ne hne) hpd hpU
  have hconn_img : IsPreconnected (f '' S) := hS.isPreconnected.image f hf.continuousOn
  have hleft : (f '' S ∩ U).Nonempty := ⟨f t₀, ⟨t₀, ht₀, rfl⟩, hd₀⟩
  intro t ht
  by_contra hnotU
  have hright : (f '' S ∩ V_open).Nonempty := by
    rcases hsub ⟨t, ht, rfl⟩ with hU | hV
    · exact absurd hU hnotU
    · exact ⟨f t, ⟨t, ht, rfl⟩, hV⟩
  have hne_inter := hconn_img U V_open hU_open hV_open hsub hleft hright
  rw [hdisj] at hne_inter
  exact Set.not_nonempty_empty hne_inter

private theorem range_edgePoint_endpoints_of_Ioo {V : Type*} [Finite V] {P : GeometricGraph V}
    {hconn : P.graph.Connected}
    {f : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn)}
    (hf : Continuous f) {a b : unitInterval} (hab : a < b)
    {d : (P.toWeightedGraph hconn).graph.Dart}
    (hIoo : ∀ t ∈ Set.Ioo a b, f t ∈ openEdge d) :
    f a ∈ Set.range (SimpleGraph.MetricGraph.edgePoint d) ∧
    f b ∈ Set.range (SimpleGraph.MetricGraph.edgePoint d) := by
  have hcl : IsClosed (Set.range (SimpleGraph.MetricGraph.edgePoint d)) :=
    (isCompact_range (SimpleGraph.MetricGraph.continuous_edgePoint d)).isClosed
  have hsub : openEdge d ⊆ Set.range (SimpleGraph.MetricGraph.edgePoint d) := by
    rintro p ⟨s, _, _, rfl⟩; exact ⟨s, rfl⟩
  have habR : (a : ℝ) < (b : ℝ) := hab
  have htend0 : Filter.Tendsto (fun n : ℕ ↦ ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have hbase := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1)
      refine hbase.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    have h2 : (fun n : ℕ ↦ ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2)) =
        fun n : ℕ ↦ ((b : ℝ) - (a : ℝ)) * (1 / ((n : ℝ) + 2)) := by
      funext n; ring
    rw [h2]; simpa using tendsto_const_nhds.mul h1
  constructor
  · let seq : ℕ → unitInterval := fun n ↦
      ⟨(a : ℝ) + ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2),
        ⟨by have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have : 0 ≤ ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2) := div_nonneg (by linarith) this.le
            linarith [a.2.1],
         by have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hle : ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2) ≤ (b : ℝ) - (a : ℝ) :=
              div_le_self (by linarith) (by linarith)
            linarith [b.2.2]⟩⟩
    have hseq_mem : ∀ n, f (seq n) ∈ Set.range (SimpleGraph.MetricGraph.edgePoint d) := fun n ↦ by
      refine hsub (hIoo (seq n) ⟨?_, ?_⟩)
      · change (a : ℝ) < (a : ℝ) + ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2)
        have : 0 < ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith
      · change (a : ℝ) + ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2) < (b : ℝ)
        have hlt : ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2) < (b : ℝ) - (a : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds a) := by
      rw [tendsto_subtype_rng]
      simpa using tendsto_const_nhds.add htend0
    exact hcl.mem_of_tendsto (hf.continuousAt.tendsto.comp hseq_tend)
      (Filter.Eventually.of_forall hseq_mem)
  · let seq : ℕ → unitInterval := fun n ↦
      ⟨(b : ℝ) - ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2),
        ⟨by have hle : ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2) ≤ (b : ℝ) - (a : ℝ) :=
              div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
            linarith [a.2.1],
         by have : 0 ≤ ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2) :=
              div_nonneg (by linarith) (by positivity)
            linarith [b.2.2]⟩⟩
    have hseq_mem : ∀ n, f (seq n) ∈ Set.range (SimpleGraph.MetricGraph.edgePoint d) := fun n ↦ by
      refine hsub (hIoo (seq n) ⟨?_, ?_⟩)
      · change (a : ℝ) < (b : ℝ) - ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2)
        have hlt : ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2) < (b : ℝ) - (a : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      · change (b : ℝ) - ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2) < (b : ℝ)
        have : 0 < ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds b) := by
      rw [tendsto_subtype_rng]
      simpa using tendsto_const_nhds.sub htend0
    exact hcl.mem_of_tendsto (hf.continuousAt.tendsto.comp hseq_tend)
      (Filter.Eventually.of_forall hseq_mem)

private theorem adj_or_eq_of_Ioo_no_vertex {V : Type*} [Finite V] {P : GeometricGraph V}
    {hconn : P.graph.Connected}
    {f : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn)}
    (hf : Continuous f) {a b : unitInterval} (hab : a < b)
    {u v : V} (ha : f a = SimpleGraph.MetricGraph.vertex u)
    (hb : f b = SimpleGraph.MetricGraph.vertex v)
    (hnoV : ∀ t ∈ Set.Ioo a b, ∀ w : V, f t ≠ SimpleGraph.MetricGraph.vertex w) :
    u = v ∨ P.graph.Adj u v := by
  have hS : IsConnected (Set.Ioo a b) := by
    refine ⟨⟨⟨((a : ℝ) + (b : ℝ)) / 2, ⟨by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩⟩,
      ?_, ?_⟩, isPreconnected_Ioo⟩
    · change (a : ℝ) < ((a : ℝ) + (b : ℝ)) / 2; linarith [show (a : ℝ) < (b : ℝ) from hab]
    · change ((a : ℝ) + (b : ℝ)) / 2 < (b : ℝ); linarith [show (a : ℝ) < (b : ℝ) from hab]
  obtain ⟨d, hd⟩ := connected_image_openEdge hf hS hnoV
  obtain ⟨⟨sa, hsa⟩, ⟨sb, hsb⟩⟩ := range_edgePoint_endpoints_of_Ioo hf hab hd
  rw [ha] at hsa
  rw [hb] at hsb
  have hu : u = d.fst ∨ u = d.snd := by
    rcases SimpleGraph.MetricGraph.edgePoint_eq_vertex_iff.mp hsa with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hv : v = d.fst ∨ v = d.snd := by
    rcases SimpleGraph.MetricGraph.edgePoint_eq_vertex_iff.mp hsb with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr d.adj
  · exact Or.inr d.symm.adj
  · exact Or.inl rfl

private theorem isChain_imp_of_mem {α : Type*} {R S : α → α → Prop} {l : List α}
    (hl : l.IsChain R) (h : ∀ a ∈ l, ∀ b ∈ l, R a b → S a b) : l.IsChain S := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.isChain_singleton a
    | cons b tail =>
      rcases List.isChain_cons_cons.mp hl with ⟨hab, hrest⟩
      refine List.isChain_cons_cons.mpr ⟨h a List.mem_cons_self b
        (List.mem_cons_of_mem _ List.mem_cons_self) hab, ?_⟩
      exact ih hrest fun x hx y hy hxy ↦
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy

private theorem list_head_eq_zero_of_pairwise_lt {xs : List ℕ} (hne : xs ≠ [])
    (hpw : xs.Pairwise (· < ·)) (h0 : 0 ∈ xs) : xs.head hne = 0 := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons j₀ rest =>
    simp only [List.head_cons]
    rcases List.mem_cons.mp h0 with h | h
    · exact h.symm
    · have := (List.pairwise_cons.mp hpw).1 0 h
      omega

/-- Stitch a finite sequence of adjacent/equal vertices with monotone alignment parameters into a
graph walk `π : u ↝ v` with `frechetDist (ofWalk P π).eval (segmentCurve p q) ≤ r`. -/
private theorem exists_walk_of_vertex_chain {V : Type*} (P : GeometricGraph V) (p q : Point2)
    {r : ℝ} :
    ∀ (l : List (V × unitInterval)) (hne : l ≠ []),
      (∀ pair ∈ l, dist (P.pos pair.1) (segmentCurve p q pair.2) ≤ r) →
      l.IsChain (fun a b ↦ (a.1 = b.1 ∨ P.graph.Adj a.1 b.1) ∧ a.2 ≤ b.2) →
      ∃ π : P.graph.Walk (l.head hne).1 (l.getLast hne).1,
        frechetDist (PolygonalCurve.ofWalk P π).eval
          (segmentCurve (segmentCurve p q (l.head hne).2)
            (segmentCurve p q (l.getLast hne).2)) ≤ r := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro hne hdist hchain
    cases rest with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton]
      refine ⟨SimpleGraph.Walk.nil, ?_⟩
      rw [frechetDist_ofWalk_nil_segment]
      have ha := hdist a List.mem_cons_self
      exact max_le ha ha
    | cons b tail =>
      have hne' : b :: tail ≠ [] := List.cons_ne_nil _ _
      have hrel : (a.1 = b.1 ∨ P.graph.Adj a.1 b.1) ∧ a.2 ≤ b.2 :=
        (List.isChain_cons_cons.mp hchain).1
      have hchain' := (List.isChain_cons_cons.mp hchain).2
      obtain ⟨π', hπ'⟩ := ih hne' (fun x hx ↦ hdist x (List.mem_cons_of_mem _ hx)) hchain'
      have ha_d : dist (P.pos a.1) (segmentCurve p q a.2) ≤ r := hdist a List.mem_cons_self
      have hb_d : dist (P.pos b.1) (segmentCurve p q b.2) ≤ r :=
        hdist b (List.mem_cons_of_mem _ List.mem_cons_self)
      have hlast_le : b.2 ≤ ((b :: tail).getLast hne').2 := by
        clear ih π' hπ' hdist hrel ha_d hb_d hne hchain
        induction tail generalizing b with
        | nil => exact le_rfl
        | cons c cs ihc =>
          have hbc := (List.isChain_cons_cons.mp hchain').1.2
          exact le_trans hbc (ihc c (List.cons_ne_nil _ _) (List.isChain_cons_cons.mp hchain').2)
      have hmem_mid : segmentCurve p q b.2 ∈
          segment ℝ (segmentCurve p q a.2) (segmentCurve p q ((b :: tail).getLast hne').2) := by
        rw [segment_eq_image_lineMap]
        by_cases heq : (a.2 : ℝ) = (((b :: tail).getLast hne').2 : ℝ)
        · have hbe : (b.2 : ℝ) = (a.2 : ℝ) :=
            le_antisymm (by linarith [show (b.2 : ℝ) ≤ (((b :: tail).getLast hne').2 : ℝ)
              from hlast_le]) hrel.2
          refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
          rw [AffineMap.lineMap_apply_zero]; congr 1; exact Subtype.ext hbe.symm
        · have hlt : (a.2 : ℝ) < (((b :: tail).getLast hne').2 : ℝ) :=
            lt_of_le_of_ne (le_trans hrel.2 hlast_le) heq
          have hpos : 0 < (((b :: tail).getLast hne').2 : ℝ) - (a.2 : ℝ) := sub_pos.mpr hlt
          refine ⟨((b.2 : ℝ) - (a.2 : ℝ)) / ((((b :: tail).getLast hne').2 : ℝ) - (a.2 : ℝ)),
            ⟨div_nonneg (sub_nonneg.mpr hrel.2) hpos.le,
             (div_le_one hpos).mpr (sub_le_sub_right (show (b.2 : ℝ) ≤ _ from hlast_le) _)⟩, ?_⟩
          simp only [segmentCurve_apply, AffineMap.lineMap_apply_module]
          rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
          have h1 :
              (1 - ((b.2 : ℝ) - (a.2 : ℝ)) / ((((b :: tail).getLast hne').2 : ℝ) - (a.2 : ℝ))) *
                (1 - (a.2 : ℝ)) +
              ((b.2 : ℝ) - (a.2 : ℝ)) / ((((b :: tail).getLast hne').2 : ℝ) - (a.2 : ℝ)) *
                (1 - (((b :: tail).getLast hne').2 : ℝ)) = 1 - (b.2 : ℝ) := by
            field_simp [hpos.ne']; ring
          have h2 :
              (1 - ((b.2 : ℝ) - (a.2 : ℝ)) / ((((b :: tail).getLast hne').2 : ℝ) - (a.2 : ℝ))) *
                (a.2 : ℝ) +
              ((b.2 : ℝ) - (a.2 : ℝ)) / ((((b :: tail).getLast hne').2 : ℝ) - (a.2 : ℝ)) *
                (((b :: tail).getLast hne').2 : ℝ) = (b.2 : ℝ) := by
            field_simp [hpos.ne']; ring
          calc _ = ((1 - ((b.2 : ℝ) - (a.2 : ℝ)) /
                      ((((b :: tail).getLast hne').2 : ℝ) - (a.2 : ℝ))) * (1 - (a.2 : ℝ)) +
                    ((b.2 : ℝ) - (a.2 : ℝ)) /
                      ((((b :: tail).getLast hne').2 : ℝ) - (a.2 : ℝ)) *
                      (1 - (((b :: tail).getLast hne').2 : ℝ))) • p +
                   ((1 - ((b.2 : ℝ) - (a.2 : ℝ)) /
                      ((((b :: tail).getLast hne').2 : ℝ) - (a.2 : ℝ))) * (a.2 : ℝ) +
                    ((b.2 : ℝ) - (a.2 : ℝ)) /
                      ((((b :: tail).getLast hne').2 : ℝ) - (a.2 : ℝ)) *
                      (((b :: tail).getLast hne').2 : ℝ)) • q := by
                rw [add_smul, add_smul]; abel
            _ = (1 - (b.2 : ℝ)) • p + (b.2 : ℝ) • q := by rw [h1, h2]
      rcases a with ⟨av, at_⟩
      rcases b with ⟨bv, bt⟩
      dsimp only at hrel ha_d hb_d hmem_mid π' hπ' ⊢
      rcases hrel.1 with heqV | hadj
      · subst heqV
        refine ⟨π', ?_⟩
        have hcat := frechetDist_ofWalk_append_segment_le P SimpleGraph.Walk.nil π'
          (segmentCurve p q at_) (segmentCurve p q (((av, bt) :: tail).getLast hne').2) hmem_mid
        rw [SimpleGraph.Walk.nil_append] at hcat
        refine le_trans hcat (max_le ?_ hπ')
        rw [frechetDist_ofWalk_nil_segment]; exact max_le ha_d hb_d
      · refine ⟨SimpleGraph.Walk.cons hadj π', ?_⟩
        have hcat := frechetDist_ofWalk_append_segment_le P (SimpleGraph.Walk.cons hadj .nil) π'
          (segmentCurve p q at_) (segmentCurve p q (((bv, bt) :: tail).getLast hne').2) hmem_mid
        refine le_trans hcat (max_le ?_ hπ')
        rw [frechetDist_ofWalk_cons_nil_segment]; exact max_le ha_d hb_d

/-- **Single-Segment Metric-Graph Decomposition Theorem**: Any continuous curve `γ : [0, 1] → M`
within Fréchet distance `< r` of a line segment `p q` has endpoints within `r` of `p, q` and
either lies on a single edge (`SameEdge (γ 0) (γ 1)`), or visits graph vertices and induces a
discrete walk `π : u ↝ v` between incident endpoints `u` of `γ 0` and `v` of `γ 1` aligned to a
subsegment `segmentCurve (seg t₁) (seg t₂)` (`t₁ ≤ t₂`) within Fréchet distance `r`. -/
theorem metricGraph_segment_decompose {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected)
    (γ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
    (hγ : Continuous γ) (p q : Point2) {r : ℝ}
    (hfr : frechetDist (P.embed hconn ∘ γ) (segmentCurve p q) < r) :
    dist (P.embed hconn (γ 0)) p ≤ r ∧ dist (P.embed hconn (γ 1)) q ≤ r ∧
    (SameEdge (γ 0) (γ 1) ∨
      ∃ (u v : V) (t₁ t₂ : unitInterval),
        IsEndpointOf u (γ 0) ∧ IsEndpointOf v (γ 1) ∧ t₁ ≤ t₂ ∧
        dist (P.pos u) (segmentCurve p q t₁) ≤ r ∧
        dist (P.pos v) (segmentCurve p q t₂) ≤ r ∧
        minWalkFrechet P u v (segmentCurve (segmentCurve p q t₁) (segmentCurve p q t₂)) ≤
          (r : WithTop ℝ)) := by
  classical
  have hc_emb : Continuous (P.embed hconn ∘ γ) := (continuous_embed P hconn).comp hγ
  obtain ⟨α, β, hα, hβ, hdist⟩ :=
    exists_reparam_of_frechetDist_lt hc_emb (continuous_segmentCurve p q) hfr
  have h0_d : dist (P.embed hconn (γ 0)) p ≤ r := by
    have := hdist 0; rwa [Function.comp_apply, hα.map_zero, hβ.map_zero, segmentCurve_zero] at this
  have h1_d : dist (P.embed hconn (γ 1)) q ≤ r := by
    have := hdist 1; rwa [Function.comp_apply, hα.map_one, hβ.map_one, segmentCurve_one] at this
  refine ⟨h0_d, h1_d, ?_⟩
  let h : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn) := γ ∘ α
  have hh_cont : Continuous h := hγ.comp hα.continuous
  have hh0 : h 0 = γ 0 := by simp [h, hα.map_zero]
  have hh1 : h 1 = γ 1 := by simp [h, hα.map_one]
  let Vset : Set (SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) :=
    Set.range SimpleGraph.MetricGraph.vertex
  have hVset_closed : IsClosed Vset := (Set.finite_range _).isClosed
  let K : Set unitInterval := h ⁻¹' Vset
  have hK_closed : IsClosed K := hVset_closed.preimage hh_cont
  by_cases hKne : K.Nonempty
  · right
    let KR : Set ℝ := (Subtype.val : unitInterval → ℝ) '' K
    have hKR_closed : IsClosed KR :=
      (hK_closed.isCompact.image continuous_subtype_val).isClosed
    have hKR_ne : KR.Nonempty := hKne.image _
    have hKR_bddLo : BddBelow KR := ⟨0, by rintro _ ⟨t, -, rfl⟩; exact t.2.1⟩
    have hKR_bddHi : BddAbove KR := ⟨1, by rintro _ ⟨t, -, rfl⟩; exact t.2.2⟩
    have ha_mem : sInf KR ∈ KR := hKR_closed.csInf_mem hKR_ne hKR_bddLo
    have hb_mem : sSup KR ∈ KR := hKR_closed.csSup_mem hKR_ne hKR_bddHi
    obtain ⟨a, haK, ha_eq⟩ := ha_mem
    obtain ⟨b, hbK, hb_eq⟩ := hb_mem
    have ha_min : ∀ t ∈ K, a ≤ t := fun t ht ↦ by
      change (a : ℝ) ≤ (t : ℝ); rw [ha_eq]; exact csInf_le hKR_bddLo ⟨t, ht, rfl⟩
    have hb_max : ∀ t ∈ K, t ≤ b := fun t ht ↦ by
      change (t : ℝ) ≤ (b : ℝ); rw [hb_eq]; exact le_csSup hKR_bddHi ⟨t, ht, rfl⟩
    have hab : a ≤ b := ha_min b hbK
    have ⟨u, hu⟩ := haK
    have ⟨v, hv⟩ := hbK
    have hu_end : IsEndpointOf u (γ 0) := by
      rw [← hh0]
      by_cases ha0 : a = 0
      · subst ha0; rw [← hu]; exact isEndpointOf_vertex_iff.mpr rfl
      · have h0lt : (0 : unitInterval) < a := lt_of_le_of_ne a.2.1 (Ne.symm ha0)
        have hnoV : ∀ t ∈ Set.Ioo (0 : unitInterval) a, ∀ w : V,
            h t ≠ SimpleGraph.MetricGraph.vertex w := by
          intro t ht w hw
          have htK : t ∈ K := ⟨w, hw.symm⟩
          exact not_le.mpr ht.2 (ha_min t htK)
        have hS : IsConnected (Set.Ioo (0 : unitInterval) a) := by
          refine ⟨⟨⟨(a : ℝ) / 2, ⟨by linarith [a.2.1], by linarith [a.2.2]⟩⟩,
            by change (0 : ℝ) < (a : ℝ) / 2; linarith [show (0 : ℝ) < (a : ℝ) from h0lt],
            by change (a : ℝ) / 2 < (a : ℝ); linarith [show (0 : ℝ) < (a : ℝ) from h0lt]⟩,
            isPreconnected_Ioo⟩
        obtain ⟨d, hd⟩ := connected_image_openEdge hh_cont hS hnoV
        obtain ⟨⟨s0, hs0⟩, ⟨sa, hsa⟩⟩ := range_edgePoint_endpoints_of_Ioo hh_cont h0lt hd
        have h0notK : (0 : unitInterval) ∉ K := fun h0K ↦ ha0 (le_antisymm (ha_min 0 h0K) a.2.1)
        have hs0_gt0 : 0 < (s0 : ℝ) := by
          by_contra hle; push Not at hle
          have hs0' : s0 = 0 := Subtype.ext (le_antisymm hle s0.2.1)
          rw [hs0', SimpleGraph.MetricGraph.edgePoint_zero] at hs0
          exact h0notK ⟨d.fst, hs0⟩
        have hs0_lt1 : (s0 : ℝ) < 1 := by
          by_contra hle; push Not at hle
          have hs0' : s0 = 1 := Subtype.ext (le_antisymm s0.2.2 hle)
          rw [hs0', SimpleGraph.MetricGraph.edgePoint_one] at hs0
          exact h0notK ⟨d.snd, hs0⟩
        rw [← hu] at hsa
        rcases SimpleGraph.MetricGraph.edgePoint_eq_vertex_iff.mp hsa with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rw [← hs0]; exact isEndpointOf_edgePoint_fst d s0 hs0_lt1
        · rw [← hs0]; exact isEndpointOf_edgePoint_snd d s0 hs0_gt0
    have hv_end : IsEndpointOf v (γ 1) := by
      rw [← hh1]
      by_cases hb1 : b = 1
      · subst hb1; rw [← hv]; exact isEndpointOf_vertex_iff.mpr rfl
      · have hlt1 : b < (1 : unitInterval) := lt_of_le_of_ne b.2.2 hb1
        have hnoV : ∀ t ∈ Set.Ioo b (1 : unitInterval), ∀ w : V,
            h t ≠ SimpleGraph.MetricGraph.vertex w := by
          intro t ht w hw
          have htK : t ∈ K := ⟨w, hw.symm⟩
          exact not_le.mpr ht.1 (hb_max t htK)
        have hS : IsConnected (Set.Ioo b (1 : unitInterval)) := by
          refine ⟨⟨⟨((b : ℝ) + 1) / 2, ⟨by linarith [b.2.1], by linarith [b.2.2]⟩⟩,
            by change (b : ℝ) < ((b : ℝ) + 1) / 2; linarith [show (b : ℝ) < 1 from hlt1],
            by change ((b : ℝ) + 1) / 2 < 1; linarith [show (b : ℝ) < 1 from hlt1]⟩,
            isPreconnected_Ioo⟩
        obtain ⟨d, hd⟩ := connected_image_openEdge hh_cont hS hnoV
        obtain ⟨⟨sb, hsb⟩, ⟨s1, hs1⟩⟩ := range_edgePoint_endpoints_of_Ioo hh_cont hlt1 hd
        have h1notK : (1 : unitInterval) ∉ K := fun h1K ↦ hb1 (le_antisymm b.2.2 (hb_max 1 h1K))
        have hs1_gt0 : 0 < (s1 : ℝ) := by
          by_contra hle; push Not at hle
          have hs1' : s1 = 0 := Subtype.ext (le_antisymm hle s1.2.1)
          rw [hs1', SimpleGraph.MetricGraph.edgePoint_zero] at hs1
          exact h1notK ⟨d.fst, hs1⟩
        have hs1_lt1 : (s1 : ℝ) < 1 := by
          by_contra hle; push Not at hle
          have hs1' : s1 = 1 := Subtype.ext (le_antisymm s1.2.2 hle)
          rw [hs1', SimpleGraph.MetricGraph.edgePoint_one] at hs1
          exact h1notK ⟨d.snd, hs1⟩
        rw [← hv] at hsb
        rcases SimpleGraph.MetricGraph.edgePoint_eq_vertex_iff.mp hsb with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rw [← hs1]; exact isEndpointOf_edgePoint_fst d s1 hs1_lt1
        · rw [← hs1]; exact isEndpointOf_edgePoint_snd d s1 hs1_gt0
    have hu_d : dist (P.pos u) (segmentCurve p q (β a)) ≤ r := by
      have := hdist a; change dist (P.embed hconn (h a)) _ ≤ r at this
      rw [← hu, P.embed_vertex] at this; exact this
    have hv_d : dist (P.pos v) (segmentCurve p q (β b)) ≤ r := by
      have := hdist b; change dist (P.embed hconn (h b)) _ ≤ r at this
      rw [← hv, P.embed_vertex] at this; exact this
    refine ⟨u, v, β a, β b, hu_end, hv_end, hβ.monotone hab, hu_d, hv_d, ?_⟩
    -- Extract discrete walk `π : u ↝ v` on `[a, b]` via uniform continuity + `vmin` grid bins
    obtain ⟨vmin, hvmin_pos, hvmin⟩ :=
      SimpleGraph.MetricGraph.exists_pos_le_dist_vertex (W := P.toWeightedGraph hconn)
    have hunif : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous hh_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hunif vmin hvmin_pos
    set N : ℕ := Nat.ceil (1 / δ) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hinvN : (1 : ℝ) / (N : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
      have h2 : 1 / δ < (N : ℝ) := by push_cast [N]; linarith
      exact (div_lt_iff₀ hδ_pos).mp h2 |> fun h3 ↦ by linarith
    let grid : ℕ → unitInterval := fun j ↦
      ⟨min 1 ((a : ℝ) + (j : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ)),
        ⟨le_min zero_le_one (by
            have : 0 ≤ (j : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ) :=
              div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hab)) (Nat.cast_nonneg _)
            linarith [a.2.1]),
         min_le_left _ _⟩⟩
    have hgrid_eq : ∀ j ≤ N, (grid j : ℝ) = (a : ℝ) + (j : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ) := by
      intro j hj
      change min 1 _ = _
      refine min_eq_right ?_
      have hle : (j : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast hj)
      have hmul : (j : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        have : (j : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ) =
            ((j : ℝ) / (N : ℝ)) * ((b : ℝ) - (a : ℝ)) := by ring
        rw [this]; nlinarith [sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab)]
      linarith [b.2.2]
    have hgrid0 : grid 0 = a := Subtype.ext (by rw [hgrid_eq 0 (Nat.zero_le _)]; simp)
    have hgridN : grid N = b := Subtype.ext (by
      rw [hgrid_eq N le_rfl]
      have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
      field_simp [hNne]; ring)
    have hgrid_step : ∀ j < N, (grid (j + 1) : ℝ) - (grid j : ℝ) < δ := by
      intro j hj
      rw [hgrid_eq (j + 1) (by omega), hgrid_eq j (by omega)]
      have hsub : ((a : ℝ) + ((j + 1 : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ)) -
          ((a : ℝ) + (j : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ)) =
          ((b : ℝ) - (a : ℝ)) / (N : ℝ) := by push_cast; ring
      rw [hsub]
      have hba : (b : ℝ) - (a : ℝ) ≤ 1 := by linarith [a.2.1, b.2.2]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hba (Nat.cast_nonneg _)) hinvN
    let bin (j : ℕ) : Set unitInterval := K ∩ Set.Icc (grid j) (grid (j + 1))
    -- Inside any bin, all vertex times map to the same vertex
    have hbin_const : ∀ j < N, ∀ s₁ ∈ bin j, ∀ s₂ ∈ bin j, h s₁ = h s₂ := by
      intro j hj s₁ hs₁ s₂ hs₂
      obtain ⟨w₁, hw₁⟩ := hs₁.1
      obtain ⟨w₂, hw₂⟩ := hs₂.1
      have hds : dist s₁ s₂ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have hstep := hgrid_step j hj
        have h1lo : (grid j : ℝ) ≤ (s₁ : ℝ) := hs₁.2.1
        have h1hi : (s₁ : ℝ) ≤ (grid (j + 1) : ℝ) := hs₁.2.2
        have h2lo : (grid j : ℝ) ≤ (s₂ : ℝ) := hs₂.2.1
        have h2hi : (s₂ : ℝ) ≤ (grid (j + 1) : ℝ) := hs₂.2.2
        constructor <;> linarith
      have hdh : dist (h s₁) (h s₂) < vmin := hδ hds
      rw [← hw₁, ← hw₂] at hdh ⊢
      have : w₁ = w₂ := by
        by_contra hne
        exact not_le.mpr hdh (hvmin w₁ w₂ hne)
      rw [this]
    -- For each nonempty bin `j`, extract its unique vertex `w`, `sMin`, `sMax`
    let binData : ∀ j : ℕ, (bin j).Nonempty → V × unitInterval × unitInterval := fun j hne ↦
      let B : Set ℝ := (Subtype.val : unitInterval → ℝ) '' bin j
      have hcl : IsClosed B :=
        ((hK_closed.inter isClosed_Icc).isCompact.image continuous_subtype_val).isClosed
      have hlo : sInf B ∈ B := hcl.csInf_mem (hne.image _) ⟨0, by rintro _ ⟨t, -, rfl⟩; exact t.2.1⟩
      have hhi : sSup B ∈ B := hcl.csSup_mem (hne.image _) ⟨1, by rintro _ ⟨t, -, rfl⟩; exact t.2.2⟩
      let sMin := Classical.choose hlo
      let sMax := Classical.choose hhi
      let w := Classical.choose (Classical.choose_spec hlo).1.1
      (w, sMin, sMax)
    have hbinData_spec : ∀ (j : ℕ) (hj : j < N) (hne : (bin j).Nonempty),
        let (w, sMin, sMax) := binData j hne
        sMin ∈ bin j ∧ sMax ∈ bin j ∧ sMin ≤ sMax ∧
        h sMin = SimpleGraph.MetricGraph.vertex w ∧
        h sMax = SimpleGraph.MetricGraph.vertex w ∧
        (∀ t ∈ bin j, sMin ≤ t ∧ t ≤ sMax) := by
      intro j hj hne
      dsimp only [binData]
      set B : Set ℝ := (Subtype.val : unitInterval → ℝ) '' bin j
      have hcl : IsClosed B :=
        ((hK_closed.inter isClosed_Icc).isCompact.image continuous_subtype_val).isClosed
      have hbddLo : BddBelow B := ⟨0, by rintro _ ⟨t, -, rfl⟩; exact t.2.1⟩
      have hbddHi : BddAbove B := ⟨1, by rintro _ ⟨t, -, rfl⟩; exact t.2.2⟩
      have hlo := hcl.csInf_mem (hne.image _) hbddLo
      have hhi := hcl.csSup_mem (hne.image _) hbddHi
      set sMin := Classical.choose hlo
      set sMax := Classical.choose hhi
      have hsMin_spec := Classical.choose_spec hlo
      have hsMax_spec := Classical.choose_spec hhi
      set w := Classical.choose hsMin_spec.1.1
      have hw_eq : SimpleGraph.MetricGraph.vertex w = h sMin := Classical.choose_spec hsMin_spec.1.1
      have hmin_le : ∀ t ∈ bin j, sMin ≤ t := fun t ht ↦ by
        change (sMin : ℝ) ≤ (t : ℝ); rw [hsMin_spec.2]; exact csInf_le hbddLo ⟨t, ht, rfl⟩
      have hmax_ge : ∀ t ∈ bin j, t ≤ sMax := fun t ht ↦ by
        change (t : ℝ) ≤ (sMax : ℝ); rw [hsMax_spec.2]; exact le_csSup hbddHi ⟨t, ht, rfl⟩
      exact ⟨hsMin_spec.1, hsMax_spec.1, hmin_le sMax hsMax_spec.1, hw_eq.symm,
        (hbin_const j hj sMin hsMin_spec.1 sMax hsMax_spec.1).symm.trans hw_eq.symm,
        fun t ht ↦ ⟨hmin_le t ht, hmax_ge t ht⟩⟩
    -- Build the chain across all nonempty bins in `0, 1, ..., N - 1`
    have ha_in0 : a ∈ bin 0 := ⟨haK, by rw [hgrid0], by
      change (a : ℝ) ≤ (grid 1 : ℝ)
      rw [hgrid_eq 1 (by omega)]
      have : 0 ≤ (1 : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ) :=
        div_nonneg (mul_nonneg zero_le_one (sub_nonneg.mpr hab)) (Nat.cast_nonneg _)
      linarith⟩
    have hb_inL : b ∈ bin (N - 1) := ⟨hbK, by
      change (grid (N - 1) : ℝ) ≤ (b : ℝ)
      rw [hgrid_eq (N - 1) (by omega)]
      have hle : ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast Nat.sub_le N 1)
      have : ((N - 1 : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        have heq : ((N - 1 : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ) =
            (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * ((b : ℝ) - (a : ℝ)) := by ring
        rw [heq]; nlinarith [sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab)]
      linarith, by
      have : N - 1 + 1 = N := by omega
      rw [this, hgridN]⟩
    have hbin0_ne : (bin 0).Nonempty := ⟨a, ha_in0⟩
    have hbinLast_ne : (bin (N - 1)).Nonempty := ⟨b, hb_inL⟩
    -- Build nonempty bin list with transitions
    let activeBins : List ℕ := (List.range N).filter fun j ↦ decide (bin j).Nonempty
    have hact_mem : ∀ j, j ∈ activeBins ↔ j < N ∧ (bin j).Nonempty := fun j ↦ by
      simp [activeBins]
    have hact_ne : activeBins ≠ [] := by
      intro hemp
      have h0 := (hact_mem 0).mpr ⟨hN_pos, hbin0_ne⟩
      rw [hemp] at h0; exact List.not_mem_nil h0
    have hact_sorted : activeBins.Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    have hact_head : activeBins.head hact_ne = 0 :=
      list_head_eq_zero_of_pairwise_lt hact_ne hact_sorted
        ((hact_mem 0).mpr ⟨hN_pos, hbin0_ne⟩)
    have hact_last : activeBins.getLast hact_ne = N - 1 := by
      have hL_mem : N - 1 ∈ activeBins := (hact_mem (N - 1)).mpr ⟨by omega, hbinLast_ne⟩
      have hlast_mem := List.getLast_mem hact_ne
      have hlast_lt : activeBins.getLast hact_ne < N := ((hact_mem _).mp hlast_mem).1
      by_contra hne
      have hlt : activeBins.getLast hact_ne < N - 1 := by omega
      obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hL_mem
      have hlast_eq : activeBins.getLast hact_ne = activeBins[activeBins.length - 1]'(by
          exact Nat.sub_lt (List.length_pos_of_ne_nil hact_ne) zero_lt_one) :=
        List.getLast_eq_getElem hact_ne
      by_cases hil : i = activeBins.length - 1
      · subst hil; rw [hlast_eq, hgi] at hlt; exact lt_irrefl _ hlt
      · have hilt : i < activeBins.length - 1 := by omega
        have hgt := List.pairwise_iff_getElem.mp hact_sorted i (activeBins.length - 1) hi
          (by omega) hilt
        rw [hgi, ← hlast_eq] at hgt
        omega
    -- Adjacent active bins `j₁ < j₂` have NO vertices in `(sMax j₁, sMin j₂)`
    have hstep_bins : ∀ j₁ j₂, j₁ < j₂ → j₂ < N →
        (h1 : (bin j₁).Nonempty) → (h2 : (bin j₂).Nonempty) →
        (∀ j, j₁ < j → j < j₂ → ¬ (bin j).Nonempty) →
        let (w₁, _, sMax₁) := binData j₁ h1
        let (w₂, sMin₂, _) := binData j₂ h2
        (w₁ = w₂ ∨ P.graph.Adj w₁ w₂) ∧ sMax₁ ≤ sMin₂ := by
      intro j₁ j₂ hlt h2N h1ne h2ne hgap
      have hsp1 := hbinData_spec j₁ (by omega) h1ne
      have hsp2 := hbinData_spec j₂ h2N h2ne
      rcases hd1 : binData j₁ h1ne with ⟨w₁, sMin₁, sMax₁⟩
      rcases hd2 : binData j₂ h2ne with ⟨w₂, sMin₂, sMax₂⟩
      rw [hd1] at hsp1; rw [hd2] at hsp2
      have hgrid_mono : grid (j₁ + 1) ≤ grid j₂ := by
        change (grid (j₁ + 1) : ℝ) ≤ (grid j₂ : ℝ)
        rw [hgrid_eq (j₁ + 1) (by omega), hgrid_eq j₂ (by omega)]
        have hjle : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast (show j₁ + 1 ≤ j₂ by omega)
        have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
        have hmul : ((j₁ + 1 : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) ≤ (j₂ : ℝ) * ((b : ℝ) - (a : ℝ)) :=
          mul_le_mul_of_nonneg_right hjle hba
        linarith [div_le_div_of_nonneg_right hmul (Nat.cast_nonneg (α := ℝ) N)]
      have hle : sMax₁ ≤ sMin₂ := le_trans hsp1.2.1.2.2 (le_trans hgrid_mono hsp2.1.2.1)
      refine ⟨?_, hle⟩
      rcases eq_or_lt_of_le hle with heq | hlt_s
      · left
        have heq_h : h sMax₁ = h sMin₂ := by rw [heq]
        rw [hsp1.2.2.2.2.1, hsp2.2.2.2.1] at heq_h
        exact SimpleGraph.MetricGraph.vertex_inj.mp heq_h
      · refine adj_or_eq_of_Ioo_no_vertex hh_cont hlt_s hsp1.2.2.2.2.1 hsp2.2.2.2.1 ?_
        intro t ht w hw
        have htK : t ∈ K := ⟨w, hw.symm⟩
        by_cases ht1 : t ≤ grid (j₁ + 1)
        · have ht_in1 : t ∈ bin j₁ := ⟨htK, le_trans hsp1.2.1.2.1 ht.1.le, ht1⟩
          exact not_le.mpr ht.1 (hsp1.2.2.2.2.2 t ht_in1).2
        · by_cases ht2 : grid j₂ ≤ t
          · have ht_in2 : t ∈ bin j₂ := ⟨htK, ht2, le_trans ht.2.le hsp2.1.2.2⟩
            exact not_le.mpr ht.2 (hsp2.2.2.2.2.2 t ht_in2).1
          · push Not at ht1 ht2
            -- `grid (j₁ + 1) < t < grid j₂`, so `t` lies in some intermediate bin `j`
            have hba_pos : 0 < (b : ℝ) - (a : ℝ) := by
              by_contra hle0; push Not at hle0
              have hba0 : (b : ℝ) - (a : ℝ) = 0 := le_antisymm hle0 (sub_nonneg.mpr hab)
              have hge1 := hgrid_eq (j₁ + 1) (by omega)
              have hge2 := hgrid_eq j₂ (by omega)
              rw [hba0] at hge1 hge2
              simp only [mul_zero, zero_div, add_zero] at hge1 hge2
              have hlt12 : (grid (j₁ + 1) : ℝ) < (grid j₂ : ℝ) := lt_trans ht1 ht2
              linarith
            set ratio : ℝ := ((t : ℝ) - (a : ℝ)) * (N : ℝ) / ((b : ℝ) - (a : ℝ))
            have hratio_gt : ((j₁ + 1 : ℕ) : ℝ) < ratio := by
              have hg1 := hgrid_eq (j₁ + 1) (by omega)
              have ht1R : (grid (j₁ + 1) : ℝ) < (t : ℝ) := ht1
              rw [hg1] at ht1R
              have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
              rw [lt_div_iff₀ hba_pos]
              have hmul := (div_lt_iff₀ hNpos).mp (show ((j₁ + 1 : ℕ) : ℝ) *
                ((b : ℝ) - (a : ℝ)) / (N : ℝ) < (t : ℝ) - (a : ℝ) by linarith)
              linarith
            have hratio_lt : ratio < (j₂ : ℝ) := by
              have hg2 := hgrid_eq j₂ (by omega)
              have ht2R : (t : ℝ) < (grid j₂ : ℝ) := ht2
              rw [hg2] at ht2R
              have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
              rw [div_lt_iff₀ hba_pos]
              have hmul := (lt_div_iff₀ hNpos).mp (show (t : ℝ) - (a : ℝ) <
                (j₂ : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ) by linarith)
              linarith
            set jmid := Nat.floor ratio
            have hj_ge : j₁ + 1 ≤ jmid :=
              Nat.le_floor (le_of_lt hratio_gt)
            have hj_lt : jmid < j₂ := by
              have hle : (jmid : ℝ) ≤ ratio :=
                Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) (j₁ + 1)])
              have : (jmid : ℝ) < (j₂ : ℝ) := lt_of_le_of_lt hle hratio_lt
              exact_mod_cast this
            have ht_in_mid : t ∈ bin jmid := by
              refine ⟨htK, ?_, ?_⟩
              · change (grid jmid : ℝ) ≤ (t : ℝ)
                rw [hgrid_eq jmid (by omega)]
                have hfl : (jmid : ℝ) ≤ ratio :=
                  Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) (j₁ + 1)])
                have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
                have h1' := (le_div_iff₀ hba_pos).mp hfl
                have h2' : (jmid : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ) ≤ (t : ℝ) - (a : ℝ) := by
                  rw [div_le_iff₀ hNpos]; linarith
                linarith
              · change (t : ℝ) ≤ (grid (jmid + 1) : ℝ)
                rw [hgrid_eq (jmid + 1) (by omega)]
                have hfl : ratio < (jmid : ℝ) + 1 := Nat.lt_floor_add_one ratio
                have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
                have h1' := (div_lt_iff₀ hba_pos).mp hfl
                have h2' : (t : ℝ) - (a : ℝ) ≤
                    ((jmid + 1 : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / (N : ℝ) := by
                  rw [le_div_iff₀ hNpos]; push_cast; linarith
                linarith
            exact hgap jmid (by omega) hj_lt ⟨t, ht_in_mid⟩
    -- Build the `List (V × unitInterval)` from `activeBins`
    let mkPair : ℕ → V × unitInterval := fun j ↦
      if hne : (bin j).Nonempty then
        let (w, sMin, _) := binData j hne
        (w, β sMin)
      else (u, β a)
    let chainList : List (V × unitInterval) :=
      (u, β a) :: (activeBins.map mkPair ++ [(v, β b)])
    have hchain_ne : chainList ≠ [] := List.cons_ne_nil _ _
    have hchain_head : chainList.head hchain_ne = (u, β a) := rfl
    have hchain_last : chainList.getLast hchain_ne = (v, β b) := by
      simp [chainList]
    have hchain_dist : ∀ pair ∈ chainList, dist (P.pos pair.1) (segmentCurve p q pair.2) ≤ r := by
      intro pair hp
      simp only [chainList, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | ⟨j, hj, rfl⟩ | rfl
      · exact hu_d
      · have hj_spec := (hact_mem j).mp hj
        simp only [mkPair, hj_spec.2, ↓reduceDIte]
        have hsp := hbinData_spec j hj_spec.1 hj_spec.2
        rcases hd : binData j hj_spec.2 with ⟨w, sMin, sMax⟩
        rw [hd] at hsp
        have := hdist sMin
        change dist (P.embed hconn (h sMin)) (segmentCurve p q (β sMin)) ≤ r at this
        rw [hsp.2.2.2.1, P.embed_vertex] at this
        exact this
      · exact hv_d
    -- Helper: `activeBins.IsChain` for consecutive active bins
    have hact_chain : activeBins.IsChain
        (fun j₁ j₂ ↦ j₁ < j₂ ∧ j₂ < N ∧ ∀ j, j₁ < j → j < j₂ → ¬ (bin j).Nonempty) := by
      have hfilter_gap : ∀ (xs : List ℕ) (p : ℕ → Bool),
          xs.Pairwise (· < ·) →
          (∀ j₁ j₂, j₁ ∈ xs → j₂ ∈ xs → j₁ < j₂ → ∀ j, j₁ < j → j < j₂ → j ∈ xs) →
          (xs.filter p).IsChain
            (fun j₁ j₂ ↦ j₁ < j₂ ∧ ∀ j, j₁ < j → j < j₂ → p j = false) := by
        intro xs p
        induction xs with
        | nil => intros; simp
        | cons x rest ihr =>
          intro hpw hconv
          have hpw' := (List.pairwise_cons.mp hpw).2
          have hconv' : ∀ j₁ j₂, j₁ ∈ rest → j₂ ∈ rest → j₁ < j₂ →
              ∀ j, j₁ < j → j < j₂ → j ∈ rest := by
            intro j₁ j₂ h1 h2 hlt j hj1 hj2
            have hmem := hconv j₁ j₂ (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
              hlt j hj1 hj2
            rcases List.mem_cons.mp hmem with rfl | hrest
            · have := (List.pairwise_cons.mp hpw).1 j₁ h1; omega
            · exact hrest
          have ih_res := ihr hpw' hconv'
          simp only [List.filter_cons]
          cases hpx : p x with
          | false => simpa using ih_res
          | true =>
            simp only [↓reduceIte]
            cases hrf : rest.filter p with
            | nil => simp
            | cons y ys =>
              rw [hrf] at ih_res
              refine List.isChain_cons_cons.mpr ⟨⟨?_, ?_⟩, ih_res⟩
              · have hy_mem : y ∈ rest := (List.mem_filter.mp (hrf ▸ List.mem_cons_self)).1
                exact (List.pairwise_cons.mp hpw).1 y hy_mem
              · intro j hxj hjy
                have hy_mem : y ∈ rest := (List.mem_filter.mp (hrf ▸ List.mem_cons_self)).1
                have hj_in : j ∈ rest := by
                  have hmem := hconv x y List.mem_cons_self (List.mem_cons_of_mem _ hy_mem)
                    (lt_trans hxj hjy) j hxj hjy
                  rcases List.mem_cons.mp hmem with rfl | hr'
                  · omega
                  · exact hr'
                by_contra hpt
                have hpt' : p j = true := by cases hpj : p j <;> simp_all
                have hj_f : j ∈ rest.filter p := List.mem_filter.mpr ⟨hj_in, hpt'⟩
                rw [hrf] at hj_f
                rcases List.mem_cons.mp hj_f with rfl | hys
                · omega
                · have hpwf : (rest.filter p).Pairwise (· < ·) := hpw'.filter p
                  rw [hrf] at hpwf
                  have := (List.pairwise_cons.mp hpwf).1 j hys
                  omega
      have hbase := hfilter_gap (List.range N) (fun j ↦ decide (bin j).Nonempty)
        List.pairwise_lt_range (fun j₁ j₂ _ h2 _ j _ hj2 ↦ by
          rw [List.mem_range] at h2 ⊢; omega)
      refine isChain_imp_of_mem hbase fun j₁ _ j₂ h2 ⟨hlt, hgap⟩ ↦
        ⟨hlt, ((hact_mem j₂).mp h2).1, fun j h1' h2' ↦ by simpa using hgap j h1' h2'⟩
    have hmap_chain : (activeBins.map mkPair).IsChain
        (fun x y ↦ (x.1 = y.1 ∨ P.graph.Adj x.1 y.1) ∧ x.2 ≤ y.2) := by
      rw [List.isChain_map]
      refine isChain_imp_of_mem hact_chain fun j₁ h1m j₂ h2m ⟨hlt, h2N, hgap⟩ ↦ ?_
      have h1ne := ((hact_mem j₁).mp h1m).2
      have h2ne := ((hact_mem j₂).mp h2m).2
      have hst := hstep_bins j₁ j₂ hlt h2N h1ne h2ne hgap
      have hsp1 := hbinData_spec j₁ (by omega) h1ne
      simp only [mkPair, h1ne, h2ne, ↓reduceDIte]
      rcases hd1 : binData j₁ h1ne with ⟨w₁, sMin₁, sMax₁⟩
      rcases hd2 : binData j₂ h2ne with ⟨w₂, sMin₂, sMax₂⟩
      rw [hd1, hd2] at hst; rw [hd1] at hsp1
      exact ⟨hst.1, hβ.monotone (le_trans hsp1.2.2.1 hst.2)⟩
    -- Connect `(u, β a)` to head of `activeBins.map mkPair` and tail to `(v, β b)`
    have hhead_rel : ((u, β a).1 = (mkPair 0).1 ∨ P.graph.Adj (u, β a).1 (mkPair 0).1) ∧
        (u, β a).2 ≤ (mkPair 0).2 := by
      simp only [mkPair, hbin0_ne, ↓reduceDIte]
      have hsp0 := hbinData_spec 0 hN_pos hbin0_ne
      rcases hd0 : binData 0 hbin0_ne with ⟨w₀, sMin₀, sMax₀⟩
      rw [hd0] at hsp0
      have heq_w : u = w₀ := by
        have h1' := hbin_const 0 hN_pos a ha_in0 sMin₀ hsp0.1
        rw [← hu, hsp0.2.2.2.1] at h1'
        exact SimpleGraph.MetricGraph.vertex_inj.mp h1'
      exact ⟨Or.inl heq_w, hβ.monotone (ha_min sMin₀ hsp0.1.1)⟩
    have htail_rel : ((mkPair (N - 1)).1 = (v, β b).1 ∨ P.graph.Adj (mkPair (N - 1)).1 (v, β b).1) ∧
        (mkPair (N - 1)).2 ≤ (v, β b).2 := by
      simp only [mkPair, hbinLast_ne, ↓reduceDIte]
      have hspL := hbinData_spec (N - 1) (by omega) hbinLast_ne
      rcases hdL : binData (N - 1) hbinLast_ne with ⟨wL, sMinL, sMaxL⟩
      rw [hdL] at hspL
      have heq_w : wL = v := by
        have h1' := hbin_const (N - 1) (by omega) sMinL hspL.1 b hb_inL
        rw [hspL.2.2.2.1, ← hv] at h1'
        exact SimpleGraph.MetricGraph.vertex_inj.mp h1'
      exact ⟨Or.inl heq_w, hβ.monotone (hb_max sMinL hspL.1.1)⟩
    have hchain_ok : chainList.IsChain
        (fun x y ↦ (x.1 = y.1 ∨ P.graph.Adj x.1 y.1) ∧ x.2 ≤ y.2) := by
      have hmap_ne : activeBins.map mkPair ≠ [] := by simp [hact_ne]
      have hmid_app : (activeBins.map mkPair ++ [(v, β b)]).IsChain
          (fun x y ↦ (x.1 = y.1 ∨ P.graph.Adj x.1 y.1) ∧ x.2 ≤ y.2) := by
        refine List.isChain_append.mpr ⟨hmap_chain, List.isChain_singleton _, ?_⟩
        intro x hx y hy
        have hx' : x = mkPair (N - 1) := by
          have h1' : (activeBins.map mkPair).getLast? =
              some (mkPair (activeBins.getLast hact_ne)) := by
            rw [List.getLast?_eq_some_getLast hmap_ne, List.getLast_map hmap_ne]
          rw [hact_last] at h1'
          exact Option.some.inj (hx.symm.trans h1')
        have hy' : y = (v, β b) := Option.some.inj hy.symm
        rw [hx', hy']; exact htail_rel
      cases hma : activeBins.map mkPair with
      | nil => exact absurd hma hmap_ne
      | cons first rest =>
        have hfirst : first = mkPair 0 := by
          have h1' : (activeBins.map mkPair).head hmap_ne = mkPair 0 := by
            rw [List.head_map, hact_head]
          simpa [hma] using h1'
        change ((u, β a) :: (activeBins.map mkPair ++ [(v, β b)])).IsChain _
        rw [hma, List.cons_append] at hmid_app ⊢
        exact List.isChain_cons_cons.mpr ⟨hfirst ▸ hhead_rel, hmid_app⟩
    obtain ⟨π, hπ⟩ := exists_walk_of_vertex_chain P p q chainList hchain_ne hchain_dist hchain_ok
    have hmw := le_trans (minWalkFrechet_le P π _) (WithTop.coe_le_coe.mpr hπ)
    rw [hchain_head, hchain_last] at hmw
    exact hmw
  · -- `K = ∅`: curve never hits any vertex, hence stays inside a single open edge
    left
    have hnoV : ∀ t ∈ (Set.univ : Set unitInterval), ∀ w : V,
        h t ≠ SimpleGraph.MetricGraph.vertex w := fun t _ w hw ↦ hKne ⟨t, w, hw.symm⟩
    obtain ⟨d, hd⟩ := connected_image_openEdge hh_cont isConnected_univ hnoV
    obtain ⟨s₁, _, _, hs₁⟩ := hd 0 (Set.mem_univ _)
    obtain ⟨s₂, _, _, hs₂⟩ := hd 1 (Set.mem_univ _)
    rw [hh0] at hs₁; rw [hh1] at hs₂
    rw [hs₁, hs₂]
    exact sameEdge_of_edgePoint d s₁ s₂

/-- Converse of `metricGraph_segment_decompose`: given incident endpoints `u` of `x` and `v` of `y`,
parameters `t₁ ≤ t₂`, and a walk `π : u ↝ v` within Fréchet distance `r` of `seg[t₁, t₂]` with
endpoint distances `≤ r`, there exists a continuous metric-graph curve `γ` from `x` to `y` with
`frechetDist (embed ∘ γ) (segmentCurve p q) ≤ r`. -/
theorem exists_curve_segment_of_walk {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected)
    {x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)} {u v : V}
    (hu : IsEndpointOf u x) (hv : IsEndpointOf v y)
    (p q : Point2) {t₁ t₂ : unitInterval} (ht12 : t₁ ≤ t₂) {r : ℝ}
    (hx : dist (P.embed hconn x) p ≤ r) (hy : dist (P.embed hconn y) q ≤ r)
    (hu_d : dist (P.pos u) (segmentCurve p q t₁) ≤ r)
    (hv_d : dist (P.pos v) (segmentCurve p q t₂) ≤ r)
    (π : P.graph.Walk u v)
    (hπ : frechetDist (PolygonalCurve.ofWalk P π).eval
      (segmentCurve (segmentCurve p q t₁) (segmentCurve p q t₂)) ≤ r) :
    ∃ γ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
      Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      frechetDist (P.embed hconn ∘ γ) (segmentCurve p q) ≤ r := by
  obtain ⟨η₁, hc₁, h10, h11, he₁⟩ := exists_curve_to_endpoint P hconn hu
  obtain ⟨η₂, hc₂, h20, h21, he₂⟩ := exists_curve_from_endpoint P hconn hv
  let γw := walkMetricCurve P hconn π
  let γ₁₂ := concatCurve η₁ γw
  let γ := concatCurve γ₁₂ η₂
  have hc_w : Continuous γw := continuous_walkMetricCurve P hconn π
  have h1w : η₁ 1 = γw 0 := by rw [h11]; exact (walkMetricCurve_zero P hconn π).symm
  have hc₁₂ : Continuous γ₁₂ := continuous_concatCurve hc₁ hc_w h1w
  have h12_2 : γ₁₂ 1 = η₂ 0 := by
    change concatCurve η₁ γw 1 = η₂ 0
    rw [concatCurve_one]
    change walkMetricCurve P hconn π 1 = η₂ 0
    rw [walkMetricCurve_one, h20]
  have hc_γ : Continuous γ := continuous_concatCurve hc₁₂ hc₂ h12_2
  refine ⟨γ, hc_γ, by simp [γ, γ₁₂, concatCurve_zero, h10],
    by simp [γ, concatCurve_one, h21], ?_⟩
  have hmem2 : segmentCurve p q t₂ ∈ segment ℝ p q := segmentCurve_mem_segment p q t₂
  have hmem1 : segmentCurve p q t₁ ∈ segment ℝ p (segmentCurve p q t₂) := by
    rw [segment_eq_image_lineMap]
    by_cases ht20 : (t₂ : ℝ) = 0
    · have ht10 : (t₁ : ℝ) = 0 := le_antisymm (ht20 ▸ ht12) t₁.2.1
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [AffineMap.lineMap_apply_zero, show t₁ = 0 from Subtype.ext ht10, segmentCurve_zero]
    · have ht2p : 0 < (t₂ : ℝ) := lt_of_le_of_ne t₂.2.1 (Ne.symm ht20)
      refine ⟨(t₁ : ℝ) / (t₂ : ℝ), ⟨div_nonneg t₁.2.1 ht2p.le, (div_le_one ht2p).mpr ht12⟩, ?_⟩
      simp only [segmentCurve_apply, AffineMap.lineMap_apply_module]
      rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      congr 1
      · congr 1; field_simp [ht2p.ne']; ring
      · congr 1; field_simp [ht2p.ne']
  have hcat_e : P.embed hconn ∘ γ =
      concatCurve (concatCurve (P.embed hconn ∘ η₁) (P.embed hconn ∘ γw)) (P.embed hconn ∘ η₂) := by
    calc P.embed hconn ∘ γ
        = concatCurve (P.embed hconn ∘ γ₁₂) (P.embed hconn ∘ η₂) :=
          embed_comp_concatCurve P hconn h12_2
      _ = concatCurve (concatCurve (P.embed hconn ∘ η₁) (P.embed hconn ∘ γw))
            (P.embed hconn ∘ η₂) := by
          rw [embed_comp_concatCurve P hconn h1w]
  rw [hcat_e]
  have hstep2 := frechetDist_concat_segment_le
    ((continuous_embed P hconn).comp hc₁₂) ((continuous_embed P hconn).comp hc₂)
    (by simp [Function.comp_apply, h12_2]) p q hmem2
  rw [embed_comp_concatCurve P hconn h1w] at hstep2
  refine le_trans hstep2 (max_le ?_ ?_)
  · have hstep1 := frechetDist_concat_segment_le
      ((continuous_embed P hconn).comp hc₁) ((continuous_embed P hconn).comp hc_w)
      (by simp [Function.comp_apply, h1w]) p (segmentCurve p q t₂) hmem1
    refine le_trans hstep1 (max_le ?_ ?_)
    · rw [he₁, frechetDist_segmentCurve]; exact max_le hx hu_d
    · rw [frechetDist_embed_walkMetricCurve P hconn π (continuous_segmentCurve _ _)]
      exact hπ
  · rw [he₂, frechetDist_segmentCurve]; exact max_le hv_d hy

/-! ### Multi-segment polygonal-curve splitting and gluing -/

/-- Split a multi-segment metric-graph Fréchet alignment of `γ` against `Q.eval` (`Q.numSegs ≥ 1`)
into `Q.numSegs` continuous sub-curves `γs j` aligned to each segment `Q.vert j → Q.vert (j+1)`. -/
theorem polygonalCurve_split {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) (Q : PolygonalCurve Point2) (hm : 0 < Q.numSegs)
    (γ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
    (hγ : Continuous γ) {r : ℝ}
    (hfr : frechetDist (P.embed hconn ∘ γ) Q.eval < r) :
    ∃ (x : Fin (Q.numSegs + 1) → SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
      (γs : Fin Q.numSegs → unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn)),
      (∀ j : Fin (Q.numSegs + 1), dist (P.embed hconn (x j)) (Q.vert j) ≤ r) ∧
      (∀ j : Fin Q.numSegs, Continuous (γs j) ∧ γs j 0 = x j.castSucc ∧ γs j 1 = x j.succ ∧
        frechetDist (P.embed hconn ∘ γs j)
          (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ)) ≤ r) := by
  have hmpos : (0 : ℝ) < (Q.numSegs : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨α, β, hα, hβ, hdist⟩ :=
    exists_reparam_of_frechetDist_lt ((continuous_embed P hconn).comp hγ)
      (PolygonalCurve.continuous_eval Q) hfr
  have hr_nn : 0 ≤ r := le_trans (frechetDist_nonneg _ _) hfr.le
  let qParam : Fin (Q.numSegs + 1) → unitInterval := fun j ↦
    ⟨(j.1 : ℝ) / (Q.numSegs : ℝ),
      ⟨div_nonneg (Nat.cast_nonneg _) hmpos.le,
       (div_le_one hmpos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.2)⟩⟩
  have hqParam_mono : Monotone qParam := fun i j hij ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hmpos.le
  let S : Fin (Q.numSegs + 1) → Set ℝ := fun j ↦
    (Subtype.val : unitInterval → ℝ) '' { t : unitInterval | qParam j ≤ β t }
  have hS_closed : ∀ j, IsClosed (S j) := fun j ↦
    ((isClosed_le continuous_const hβ.continuous).isCompact.image continuous_subtype_val).isClosed
  have hS_ne : ∀ j, (S j).Nonempty := fun j ↦
    ⟨1, 1, by change qParam j ≤ β 1; rw [hβ.map_one]; exact (qParam j).2.2, rfl⟩
  have hS_bdd : ∀ j, BddBelow (S j) := fun j ↦ ⟨0, by rintro _ ⟨t, -, rfl⟩; exact t.2.1⟩
  let ts : Fin (Q.numSegs + 1) → unitInterval := fun j ↦
    if j.1 = Q.numSegs then 1
    else
      ⟨sInf (S j), by
        obtain ⟨t, -, ht⟩ := (hS_closed j).csInf_mem (hS_ne j) (hS_bdd j)
        exact ht ▸ t.2⟩
  have hts_mono : Monotone ts := by
    intro i j hij
    dsimp only [ts]
    split_ifs with hi hj hj
    · exact le_rfl
    · omega
    · exact (⟨sInf (S i), _⟩ : unitInterval).2.2
    · change sInf (S i) ≤ sInf (S j)
      refine csInf_le_csInf (hS_bdd i) (hS_ne j) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, le_trans (hqParam_mono hij) ht, rfl⟩
  have hβ_ts : ∀ j, β (ts j) = qParam j := by
    intro j
    dsimp only [ts]
    split_ifs with hj
    · rw [hβ.map_one]
      apply Subtype.ext; simp [qParam, hj, div_self hmpos.ne']
    · obtain ⟨t, ht, hteq⟩ := (hS_closed j).csInf_mem (hS_ne j) (hS_bdd j)
      set tj : unitInterval := ⟨sInf (S j), hteq ▸ t.2⟩
      have ht_eq : tj = t := Subtype.ext hteq.symm
      have hge : qParam j ≤ β tj := by rw [ht_eq]; exact ht
      by_contra hne
      have hlt : qParam j < β tj := lt_of_le_of_ne hge (Ne.symm hne)
      have hmem_iv : qParam j ∈ Set.Icc (β 0) (β tj) := by
        rw [hβ.map_zero]; exact ⟨(qParam j).2.1, hlt.le⟩
      obtain ⟨t', ⟨-, ht'_le⟩, ht'_eq⟩ :=
        intermediate_value_Icc (show (0 : unitInterval) ≤ tj from tj.2.1)
          hβ.continuous.continuousOn hmem_iv
      have htr_le : (tj : ℝ) ≤ (t' : ℝ) := csInf_le (hS_bdd j) ⟨t', le_of_eq ht'_eq.symm, rfl⟩
      have ht'_eq_tj : t' = tj := Subtype.ext (le_antisymm ht'_le htr_le)
      rw [ht'_eq_tj] at ht'_eq
      exact hne ht'_eq
  let x : Fin (Q.numSegs + 1) → SimpleGraph.MetricGraph (P.toWeightedGraph hconn) :=
    fun j ↦ γ (α (ts j))
  let γs : Fin Q.numSegs → unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn) :=
    fun j u ↦ γ (lineMapUnit (α (ts j.castSucc)) (α (ts j.succ)) u)
  refine ⟨x, γs, ?_, ?_⟩
  · intro j
    have hd := hdist (ts j)
    rw [Function.comp_apply, hβ_ts j] at hd
    have hev := PolygonalCurve.eval_vertex_param Q hm.ne' j
    simpa [x, qParam, hev] using hd
  · intro j
    refine ⟨hγ.comp (continuous_lineMapUnit _ _), by simp [γs, x], by simp [γs, x], ?_⟩
    set s₀ := ts j.castSucc
    set s₁ := ts j.succ
    have hs01 : s₀ ≤ s₁ := hts_mono (Fin.castSucc_le_succ j)
    let τ : unitInterval → unitInterval := fun u ↦ lineMapUnit s₀ s₁ u
    have hτ_cont : Continuous τ := continuous_lineMapUnit s₀ s₁
    have hτ_mono : Monotone τ := fun u v huv ↦ by
      change (τ u : ℝ) ≤ (τ v : ℝ)
      simp only [τ, lineMapUnit_coe]
      nlinarith [show (s₀ : ℝ) ≤ (s₁ : ℝ) from hs01, show (u : ℝ) ≤ (v : ℝ) from huv]
    have hβ_lo : ∀ u, (j.1 : ℝ) / (Q.numSegs : ℝ) ≤ (β (τ u) : ℝ) := fun u ↦ by
      have : s₀ ≤ τ u := by
        change (s₀ : ℝ) ≤ (τ u : ℝ)
        simp only [τ, lineMapUnit_coe]
        nlinarith [u.2.1, show (s₀ : ℝ) ≤ (s₁ : ℝ) from hs01]
      have h1' := hβ.monotone this
      rw [hβ_ts j.castSucc] at h1'; exact h1'
    have hβ_hi : ∀ u, (β (τ u) : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / (Q.numSegs : ℝ) := fun u ↦ by
      have : τ u ≤ s₁ := by
        change (τ u : ℝ) ≤ (s₁ : ℝ)
        simp only [τ, lineMapUnit_coe]
        nlinarith [u.2.2, show (s₀ : ℝ) ≤ (s₁ : ℝ) from hs01]
      have h1' := hβ.monotone this
      rw [hβ_ts j.succ] at h1'; exact h1'
    let βj : unitInterval → unitInterval := fun u ↦
      ⟨(β (τ u) : ℝ) * (Q.numSegs : ℝ) - (j.1 : ℝ),
        ⟨by have := (div_le_iff₀ hmpos).mp (hβ_lo u); linarith,
         by have := (le_div_iff₀ hmpos).mp (hβ_hi u); push_cast at this; linarith⟩⟩
    have hβj : IsReparam βj := by
      refine ⟨Continuous.subtype_mk (((continuous_subtype_val.comp
        (hβ.continuous.comp hτ_cont)).mul continuous_const).sub continuous_const) _,
        fun u v huv ↦ ?_, ?_, ?_⟩
      · change (β (τ u) : ℝ) * (Q.numSegs : ℝ) - (j.1 : ℝ) ≤
          (β (τ v) : ℝ) * (Q.numSegs : ℝ) - (j.1 : ℝ)
        have : (β (τ u) : ℝ) ≤ (β (τ v) : ℝ) := hβ.monotone (hτ_mono huv)
        nlinarith
      · apply Subtype.ext
        have hτ0 : τ 0 = s₀ := lineMapUnit_zero s₀ s₁
        change (β (τ 0) : ℝ) * (Q.numSegs : ℝ) - (j.1 : ℝ) = 0
        rw [hτ0, show β s₀ = qParam j.castSucc from hβ_ts j.castSucc]
        simp only [qParam, Fin.val_castSucc]
        field_simp [hmpos.ne']; ring
      · apply Subtype.ext
        have hτ1 : τ 1 = s₁ := lineMapUnit_one s₀ s₁
        change (β (τ 1) : ℝ) * (Q.numSegs : ℝ) - (j.1 : ℝ) = 1
        rw [hτ1, show β s₁ = qParam j.succ from hβ_ts j.succ]
        simp only [qParam, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        field_simp [hmpos.ne']; ring
    have hα_lo : ∀ u, (α s₀ : ℝ) ≤ (α (τ u) : ℝ) := fun u ↦ hα.monotone (by
      change (s₀ : ℝ) ≤ (τ u : ℝ)
      simp only [τ, lineMapUnit_coe]
      nlinarith [u.2.1, show (s₀ : ℝ) ≤ (s₁ : ℝ) from hs01])
    have hα_hi : ∀ u, (α (τ u) : ℝ) ≤ (α s₁ : ℝ) := fun u ↦ hα.monotone (by
      change (τ u : ℝ) ≤ (s₁ : ℝ)
      simp only [τ, lineMapUnit_coe]
      nlinarith [u.2.2, show (s₀ : ℝ) ≤ (s₁ : ℝ) from hs01])
    by_cases hαeq : (α s₀ : ℝ) = (α s₁ : ℝ)
    · refine frechetDist_le_of_reparam hr_nn isReparam_id hβj fun u ↦ ?_
      have hαu : α (τ u) = α s₀ := Subtype.ext (le_antisymm (hαeq ▸ hα_hi u) (hα_lo u))
      have hlm : lineMapUnit (α s₀) (α s₁) u = α s₀ := by
        apply Subtype.ext
        rw [lineMapUnit_coe, ← hαeq]; ring
      have hd := hdist (τ u)
      rw [Function.comp_apply, hαu] at hd
      have hev := PolygonalCurve.eval_on_seg Q hm.ne' j.2 (t := β (τ u))
        (by have := (div_le_iff₀ hmpos).mp (hβ_lo u); linarith)
        (by have := (le_div_iff₀ hmpos).mp (hβ_hi u); push_cast at this ⊢; linarith)
      rw [hev] at hd
      change dist (P.embed hconn (γ (lineMapUnit (α s₀) (α s₁) u)))
        (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) (βj u)) ≤ r
      rw [hlm, segmentCurve_apply]
      exact hd
    · have hαpos : 0 < (α s₁ : ℝ) - (α s₀ : ℝ) :=
        sub_pos.mpr (lt_of_le_of_ne (hα.monotone hs01) hαeq)
      let αj : unitInterval → unitInterval := fun u ↦
        ⟨((α (τ u) : ℝ) - (α s₀ : ℝ)) / ((α s₁ : ℝ) - (α s₀ : ℝ)),
          ⟨div_nonneg (sub_nonneg.mpr (hα_lo u)) hαpos.le,
           (div_le_one hαpos).mpr (sub_le_sub_right (hα_hi u) _)⟩⟩
      have hαj : IsReparam αj := by
        refine ⟨Continuous.subtype_mk (((continuous_subtype_val.comp
          (hα.continuous.comp hτ_cont)).sub continuous_const).div_const _) _,
          fun u v huv ↦ ?_, ?_, ?_⟩
        · exact div_le_div_of_nonneg_right
            (sub_le_sub_right (show (α (τ u) : ℝ) ≤ (α (τ v) : ℝ) from
              hα.monotone (hτ_mono huv)) _) hαpos.le
        · apply Subtype.ext
          have : τ 0 = s₀ := lineMapUnit_zero s₀ s₁
          simp [αj, this]
        · apply Subtype.ext
          have : τ 1 = s₁ := lineMapUnit_one s₀ s₁
          simp [αj, this, div_self hαpos.ne']
      refine frechetDist_le_of_reparam hr_nn hαj hβj fun u ↦ ?_
      have hlm : lineMapUnit (α s₀) (α s₁) (αj u) = α (τ u) := by
        apply Subtype.ext
        rw [lineMapUnit_coe]
        change (1 - ((α (τ u) : ℝ) - (α s₀ : ℝ)) / ((α s₁ : ℝ) - (α s₀ : ℝ))) * (α s₀ : ℝ) +
          (((α (τ u) : ℝ) - (α s₀ : ℝ)) / ((α s₁ : ℝ) - (α s₀ : ℝ))) * (α s₁ : ℝ) = (α (τ u) : ℝ)
        field_simp [hαpos.ne']; ring
      have hd := hdist (τ u)
      have hev := PolygonalCurve.eval_on_seg Q hm.ne' j.2 (t := β (τ u))
        (by have := (div_le_iff₀ hmpos).mp (hβ_lo u); linarith)
        (by have := (le_div_iff₀ hmpos).mp (hβ_hi u); push_cast at this ⊢; linarith)
      rw [Function.comp_apply, hev] at hd
      change dist (P.embed hconn (γ (lineMapUnit (α s₀) (α s₁) (αj u))))
        (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) (βj u)) ≤ r
      rw [hlm, segmentCurve_apply]
      exact hd

/-- Glue `Q.numSegs` continuous metric-graph curves with matching endpoints and per-segment
Fréchet distance `≤ r` into a single continuous curve `γ` with `d_F(embed ∘ γ, Q.eval) ≤ r`. -/
theorem polygonalCurve_glue {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) (Q : PolygonalCurve Point2) (hm : 0 < Q.numSegs)
    (x : Fin (Q.numSegs + 1) → SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
    (γs : Fin Q.numSegs → unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
    (hcont : ∀ j : Fin Q.numSegs, Continuous (γs j))
    (h0 : ∀ j : Fin Q.numSegs, γs j 0 = x j.castSucc)
    (h1 : ∀ j : Fin Q.numSegs, γs j 1 = x j.succ)
    {r : ℝ} (hr : 0 ≤ r)
    (hfr : ∀ j : Fin Q.numSegs,
      frechetDist (P.embed hconn ∘ γs j)
        (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ)) ≤ r) :
    ∃ γ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
      Continuous γ ∧ frechetDist (P.embed hconn ∘ γ) Q.eval ≤ r := by
  have hmpos : (0 : ℝ) < (Q.numSegs : ℝ) := Nat.cast_pos.mpr hm
  have hmatch : ∀ j : Fin Q.numSegs, (hj : j.1 + 1 < Q.numSegs) →
      γs j 1 = γs ⟨j.1 + 1, hj⟩ 0 := fun j hj ↦ by
    rw [h1 j, h0 ⟨j.1 + 1, hj⟩]; rfl
  let γ := glueCurves hm γs
  refine ⟨γ, continuous_glueCurves hm γs hcont hmatch, ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hex : ∀ j : Fin Q.numSegs, ∃ α β : unitInterval → unitInterval,
      IsReparam α ∧ IsReparam β ∧ ∀ u : unitInterval,
        dist (P.embed hconn (γs j (α u)))
          (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) (β u)) ≤ r + δ := fun j ↦
    exists_reparam_of_frechetDist_lt ((continuous_embed P hconn).comp (hcont j))
      (continuous_segmentCurve _ _) (lt_of_le_of_lt (hfr j) (lt_add_of_pos_right r hδ))
  choose αs βs hαs hβs hds using hex
  let qParam : Fin (Q.numSegs + 1) → unitInterval := fun j ↦
    ⟨(j.1 : ℝ) / (Q.numSegs : ℝ),
      ⟨div_nonneg (Nat.cast_nonneg _) hmpos.le,
       (div_le_one hmpos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.2)⟩⟩
  let mkRep : (Fin Q.numSegs → unitInterval → unitInterval) → unitInterval → unitInterval :=
    fun rs ↦ glueCurves hm fun j u ↦ lineMapUnit (qParam j.castSucc) (qParam j.succ) (rs j u)
  have hmkRep : ∀ rs : Fin Q.numSegs → unitInterval → unitInterval,
      (∀ j, IsReparam (rs j)) → IsReparam (mkRep rs) := by
    intro rs hrs
    have hmatch_r : ∀ j : Fin Q.numSegs, (hj : j.1 + 1 < Q.numSegs) →
        lineMapUnit (qParam j.castSucc) (qParam j.succ) (rs j 1) =
        lineMapUnit (qParam (⟨j.1 + 1, hj⟩ : Fin Q.numSegs).castSucc)
          (qParam (⟨j.1 + 1, hj⟩ : Fin Q.numSegs).succ) (rs ⟨j.1 + 1, hj⟩ 0) := fun j hj ↦ by
      rw [(hrs j).map_one, (hrs ⟨j.1 + 1, hj⟩).map_zero, lineMapUnit_one, lineMapUnit_zero]; rfl
    have hc : Continuous (mkRep rs) := continuous_glueCurves hm _
      (fun j ↦ (continuous_lineMapUnit _ _).comp (hrs j).continuous) hmatch_r
    have hseg_val : ∀ (j : Fin Q.numSegs) (t : unitInterval)
        (hlo : (j.1 : ℝ) ≤ (t : ℝ) * (Q.numSegs : ℝ))
        (hhi : (t : ℝ) * (Q.numSegs : ℝ) ≤ (j.1 : ℝ) + 1),
        mkRep rs t = lineMapUnit (qParam j.castSucc) (qParam j.succ)
          (rs j ⟨(t : ℝ) * (Q.numSegs : ℝ) - (j.1 : ℝ), ⟨by linarith, by linarith⟩⟩) :=
      fun j _ hlo hhi ↦ glueCurves_on_seg hm _ hmatch_r j hlo hhi
    have hmono : Monotone (mkRep rs) := by
      intro t₁ t₂ ht12
      set s₁ := (t₁ : ℝ) * (Q.numSegs : ℝ)
      set s₂ := (t₂ : ℝ) * (Q.numSegs : ℝ)
      have hs12 : s₁ ≤ s₂ := mul_le_mul_of_nonneg_right ht12 hmpos.le
      have hex_seg : ∀ t : unitInterval, ∃ j : Fin Q.numSegs,
          (j.1 : ℝ) ≤ (t : ℝ) * (Q.numSegs : ℝ) ∧ (t : ℝ) * (Q.numSegs : ℝ) ≤ (j.1 : ℝ) + 1 := by
        intro t
        set i := min (Nat.floor ((t : ℝ) * (Q.numSegs : ℝ))) (Q.numSegs - 1)
        refine ⟨⟨i, lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt hm.ne')⟩, ?_, ?_⟩
        · have hfl := Nat.floor_le (mul_nonneg t.2.1 hmpos.le)
          have hle : (i : ℝ) ≤ (Nat.floor ((t : ℝ) * (Q.numSegs : ℝ)) : ℝ) := by
            exact_mod_cast Nat.min_le_left _ _
          linarith
        · change (t : ℝ) * (Q.numSegs : ℝ) ≤ (i : ℝ) + 1
          by_cases hlt : Nat.floor ((t : ℝ) * (Q.numSegs : ℝ)) < Q.numSegs
          · have hi_eq : i = Nat.floor ((t : ℝ) * (Q.numSegs : ℝ)) := by omega
            rw [hi_eq]; linarith [Nat.lt_floor_add_one ((t : ℝ) * (Q.numSegs : ℝ))]
          · have hi_eq : i = Q.numSegs - 1 := by omega
            have hm1 : ((Q.numSegs - 1 : ℕ) : ℝ) + 1 = (Q.numSegs : ℝ) := by
              exact_mod_cast (show Q.numSegs - 1 + 1 = Q.numSegs by omega)
            rw [hi_eq, hm1]; nlinarith [t.2.2]
      obtain ⟨j₁, hj1lo, hj1hi⟩ := hex_seg t₁
      obtain ⟨j₂, hj2lo, hj2hi⟩ := hex_seg t₂
      rw [hseg_val j₁ t₁ hj1lo hj1hi, hseg_val j₂ t₂ hj2lo hj2hi]
      rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
      · have h1le : (j₁.1 + 1 : ℕ) ≤ j₂.1 := by omega
        let u₁ : unitInterval :=
          ⟨(t₁ : ℝ) * (Q.numSegs : ℝ) - (j₁.1 : ℝ), ⟨by linarith, by linarith⟩⟩
        let u₂ : unitInterval :=
          ⟨(t₂ : ℝ) * (Q.numSegs : ℝ) - (j₂.1 : ℝ), ⟨by linarith, by linarith⟩⟩
        have hq1 : (lineMapUnit (qParam j₁.castSucc) (qParam j₁.succ) (rs j₁ u₁) : ℝ) ≤
            (qParam j₁.succ : ℝ) := by
          rw [lineMapUnit_coe]
          have hq : (qParam j₁.castSucc : ℝ) ≤ (qParam j₁.succ : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j₁.1) hmpos.le
          nlinarith [(rs j₁ u₁).2.1, (rs j₁ u₁).2.2]
        have hq2 : (qParam j₂.castSucc : ℝ) ≤
            (lineMapUnit (qParam j₂.castSucc) (qParam j₂.succ) (rs j₂ u₂) : ℝ) := by
          rw [lineMapUnit_coe]
          have hq : (qParam j₂.castSucc : ℝ) ≤ (qParam j₂.succ : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j₂.1) hmpos.le
          nlinarith [(rs j₂ u₂).2.1, (rs j₂ u₂).2.2]
        have hmid : (qParam j₁.succ : ℝ) ≤ (qParam j₂.castSucc : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast h1le) hmpos.le
        exact le_trans hq1 (le_trans hmid hq2)
      · have hj : j₁ = j₂ := Fin.ext heq
        subst hj
        let u₁ : unitInterval :=
          ⟨(t₁ : ℝ) * (Q.numSegs : ℝ) - (j₁.1 : ℝ), ⟨by linarith, by linarith⟩⟩
        let u₂ : unitInterval :=
          ⟨(t₂ : ℝ) * (Q.numSegs : ℝ) - (j₁.1 : ℝ), ⟨by linarith, by linarith⟩⟩
        have hu12 : u₁ ≤ u₂ := by
          change (t₁ : ℝ) * (Q.numSegs : ℝ) - (j₁.1 : ℝ) ≤ (t₂ : ℝ) * (Q.numSegs : ℝ) - (j₁.1 : ℝ)
          linarith
        have hr_le : (rs j₁ u₁ : ℝ) ≤ (rs j₁ u₂ : ℝ) := (hrs j₁).monotone hu12
        have hq : (qParam j₁.castSucc : ℝ) ≤ (qParam j₁.succ : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j₁.1) hmpos.le
        change (lineMapUnit (qParam j₁.castSucc) (qParam j₁.succ) (rs j₁ u₁) : ℝ) ≤
          (lineMapUnit (qParam j₁.castSucc) (qParam j₁.succ) (rs j₁ u₂) : ℝ)
        rw [lineMapUnit_coe, lineMapUnit_coe]
        nlinarith
      · -- `j₂ < j₁`, so `t₁ * m = t₂ * m = j₁`
        have hj21 : j₂.1 + 1 ≤ j₁.1 := by omega
        have hj21R : ((j₂.1 : ℝ) + 1) ≤ (j₁.1 : ℝ) := by exact_mod_cast hj21
        have hs_eq : (t₁ : ℝ) * (Q.numSegs : ℝ) = (j₁.1 : ℝ) := by linarith
        have hs2_eq : (t₂ : ℝ) * (Q.numSegs : ℝ) = (j₂.1 : ℝ) + 1 := by linarith
        have h0' : (⟨(t₁ : ℝ) * (Q.numSegs : ℝ) - (j₁.1 : ℝ),
            ⟨by linarith, by linarith⟩⟩ : unitInterval) = 0 :=
          Subtype.ext (by simp [hs_eq])
        have h1' : (⟨(t₂ : ℝ) * (Q.numSegs : ℝ) - (j₂.1 : ℝ),
            ⟨by linarith, by linarith⟩⟩ : unitInterval) = 1 :=
          Subtype.ext (by simp [hs2_eq])
        rw [h0', h1', (hrs j₁).map_zero, (hrs j₂).map_one, lineMapUnit_zero, lineMapUnit_one]
        change ((j₁.1 : ℝ) / (Q.numSegs : ℝ)) ≤ (((j₂.1 + 1 : ℕ) : ℝ) / (Q.numSegs : ℝ))
        have heq_idx : (j₁.1 : ℝ) = (j₂.1 : ℝ) + 1 := by linarith
        push_cast; linarith [div_le_div_of_nonneg_right (le_of_eq heq_idx) hmpos.le]
    have h0' : mkRep rs 0 = 0 := by
      have h := hseg_val ⟨0, hm⟩ 0 (by simp) (by simp)
      have hz : (⟨((0 : unitInterval) : ℝ) * (Q.numSegs : ℝ) - ((0 : ℕ) : ℝ),
          ⟨by norm_num, by norm_num⟩⟩ : unitInterval) = 0 := Subtype.ext (by simp)
      rw [h, hz, (hrs ⟨0, hm⟩).map_zero, lineMapUnit_zero]
      apply Subtype.ext; simp [qParam]
    have h1' : mkRep rs 1 = 1 := by
      let jL : Fin Q.numSegs := ⟨Q.numSegs - 1, Nat.pred_lt hm.ne'⟩
      have hm1 : ((Q.numSegs - 1 : ℕ) : ℝ) + 1 = (Q.numSegs : ℝ) := by
        exact_mod_cast (show Q.numSegs - 1 + 1 = Q.numSegs by omega)
      have h := hseg_val jL 1 (by simp [jL]) (by simp [jL, hm1])
      have ho : (⟨((1 : unitInterval) : ℝ) * (Q.numSegs : ℝ) - (jL.1 : ℝ),
          ⟨by simp [jL], by simp [jL]; linarith⟩⟩ : unitInterval) = 1 :=
        Subtype.ext (by simp [jL]; linarith)
      rw [h, ho, (hrs jL).map_one, lineMapUnit_one]
      apply Subtype.ext
      have hval : (jL.succ.1 : ℝ) = (Q.numSegs : ℝ) := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, jL]; exact hm1
      change (jL.succ.1 : ℝ) / (Q.numSegs : ℝ) = 1
      rw [hval, div_self hmpos.ne']
    exact ⟨hc, hmono, h0', h1'⟩
  refine frechetDist_le_of_reparam (by linarith) (hmkRep αs hαs) (hmkRep βs hβs) fun t ↦ ?_
  set i := min (Nat.floor ((t : ℝ) * (Q.numSegs : ℝ))) (Q.numSegs - 1)
  have hi : i < Q.numSegs := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt hm.ne')
  let j : Fin Q.numSegs := ⟨i, hi⟩
  have hlo : (j.1 : ℝ) ≤ (t : ℝ) * (Q.numSegs : ℝ) := by
    have hfl := Nat.floor_le (mul_nonneg t.2.1 hmpos.le)
    have hle : (i : ℝ) ≤ (Nat.floor ((t : ℝ) * (Q.numSegs : ℝ)) : ℝ) := by
      exact_mod_cast Nat.min_le_left _ _
    linarith
  have hhi : (t : ℝ) * (Q.numSegs : ℝ) ≤ (j.1 : ℝ) + 1 := by
    by_cases hlt : Nat.floor ((t : ℝ) * (Q.numSegs : ℝ)) < Q.numSegs
    · have hi_eq : i = Nat.floor ((t : ℝ) * (Q.numSegs : ℝ)) := by omega
      change (t : ℝ) * (Q.numSegs : ℝ) ≤ (i : ℝ) + 1
      rw [hi_eq]; linarith [Nat.lt_floor_add_one ((t : ℝ) * (Q.numSegs : ℝ))]
    · have hi_eq : i = Q.numSegs - 1 := by omega
      have hm1 : ((Q.numSegs - 1 : ℕ) : ℝ) + 1 = (Q.numSegs : ℝ) := by
        exact_mod_cast (show Q.numSegs - 1 + 1 = Q.numSegs by omega)
      change (t : ℝ) * (Q.numSegs : ℝ) ≤ (i : ℝ) + 1
      rw [hi_eq, hm1]; nlinarith [t.2.2]
  set u : unitInterval := ⟨(t : ℝ) * (Q.numSegs : ℝ) - (j.1 : ℝ), ⟨by linarith, by linarith⟩⟩
  have hmatch_α : ∀ k : Fin Q.numSegs, (hk : k.1 + 1 < Q.numSegs) →
      lineMapUnit (qParam k.castSucc) (qParam k.succ) (αs k 1) =
      lineMapUnit (qParam (⟨k.1 + 1, hk⟩ : Fin Q.numSegs).castSucc)
        (qParam (⟨k.1 + 1, hk⟩ : Fin Q.numSegs).succ) (αs ⟨k.1 + 1, hk⟩ 0) := fun k hk ↦ by
    rw [(hαs k).map_one, (hαs ⟨k.1 + 1, hk⟩).map_zero, lineMapUnit_one, lineMapUnit_zero]; rfl
  have hmatch_β : ∀ k : Fin Q.numSegs, (hk : k.1 + 1 < Q.numSegs) →
      lineMapUnit (qParam k.castSucc) (qParam k.succ) (βs k 1) =
      lineMapUnit (qParam (⟨k.1 + 1, hk⟩ : Fin Q.numSegs).castSucc)
        (qParam (⟨k.1 + 1, hk⟩ : Fin Q.numSegs).succ) (βs ⟨k.1 + 1, hk⟩ 0) := fun k hk ↦ by
    rw [(hβs k).map_one, (hβs ⟨k.1 + 1, hk⟩).map_zero, lineMapUnit_one, lineMapUnit_zero]; rfl
  have hα_val : mkRep αs t = lineMapUnit (qParam j.castSucc) (qParam j.succ) (αs j u) :=
    glueCurves_on_seg hm _ hmatch_α j hlo hhi
  have hβ_val : mkRep βs t = lineMapUnit (qParam j.castSucc) (qParam j.succ) (βs j u) :=
    glueCurves_on_seg hm _ hmatch_β j hlo hhi
  have hlm_mul : ∀ w : unitInterval,
      ((lineMapUnit (qParam j.castSucc) (qParam j.succ) w : unitInterval) : ℝ) * (Q.numSegs : ℝ) =
        (j.1 : ℝ) + (w : ℝ) := fun w ↦ by
    simp only [lineMapUnit_coe, qParam, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hmpos.ne']; ring
  have hγ_eval : γ (mkRep αs t) = γs j (αs j u) := by
    rw [hα_val]
    have hmul := hlm_mul (αs j u)
    change glueCurves hm γs (lineMapUnit (qParam j.castSucc) (qParam j.succ) (αs j u)) =
      γs j (αs j u)
    rw [glueCurves_on_seg hm γs hmatch j (by linarith [(αs j u).2.1]) (by linarith [(αs j u).2.2])]
    congr 1; apply Subtype.ext; change _ - (j.1 : ℝ) = (αs j u : ℝ); linarith
  have hQ_eval : Q.eval (mkRep βs t) =
      segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) (βs j u) := by
    rw [hβ_val]
    have hmul := hlm_mul (βs j u)
    rw [PolygonalCurve.eval_on_seg Q hm.ne' j.2 (t := lineMapUnit (qParam j.castSucc)
        (qParam j.succ) (βs j u))
      (by linarith [(βs j u).2.1]) (by push_cast; linarith [(βs j u).2.2])]
    rw [segmentCurve_apply]
    congr 1
    linarith
  change dist (P.embed hconn (γ (mkRep αs t))) (Q.eval (mkRep βs t)) ≤ r + δ
  rw [hγ_eval, hQ_eval]
  exact hds j u

end Papers.arxiv_2407_19304
