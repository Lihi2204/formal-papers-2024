module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "Lower Bounds on
   $0$-Extension with Steiner Nodes", arXiv:2401.09585, https://arxiv.org/abs/2401.09585.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Subdivision
public import Papers.arxiv_2401_09585.Defs
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Tree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Solutions and Girth Geometry in Metric Graphs

This module defines canonical `0EwSN` solutions (Section 3.2 of `arXiv:2401.09585`) and establishes
two geometric facts about the metric graph `(V^con, ℓ^con)` of a weighted graph `W` used throughout
the continuization embedding proofs of Section 3.4: finite subdivisions preserve weighted girth,
and geodesic triangles of perimeter strictly below `weightedGirth W` satisfy the tree interval
property.

## Main definitions

* `Papers.arxiv_2401_09585.CanonicalSolution`: a canonical `0EwSN` solution whose clusters map
  injectively to vertices of `G`, fixing terminals, with cluster distances equal to shortest-path
  distances in `G` (Section 3.2).

## Main results

* `Papers.arxiv_2401_09585.weightedGirth_le_subdivide`: finite metric-graph subdivision does not
  decrease weighted girth.
* `Papers.arxiv_2401_09585.interval_subset_union_of_perimeter_lt_girth`: in a metric graph of
  girth `g`, any geodesic triangle of perimeter `< g` satisfies the tree interval property
  `interval x y ⊆ interval x z ∪ interval y z`.
-/

public section

namespace Papers.arxiv_2401_09585

open Finset SimpleGraph SimpleGraph.MetricGraph
open scoped unitInterval

/-! ### Canonical solutions (Section 3.2) -/

/-- A *canonical solution* to an unweighted `0EwSN` instance `(G, T)` (Section 3.2): each cluster
`F ∈ ℱ` corresponds to a distinct center vertex `center(F) ∈ V`, each terminal cluster corresponds
to its terminal, and `δ(F, F') = dist_G(center(F), center(F'))`. -/
@[ext]
structure CanonicalSolution {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (T : Finset V) where
  /-- The underlying `0EwSN` solution `(ℱ, δ)`. -/
  toSteiner : SteinerSolution (ZeroExtInstance.ofUnweightedGraph G hconn T)
  /-- The injective center assignment `F ↦ v(F)` from clusters to vertices of `G`. -/
  center : toSteiner.clusters → V
  /-- Distinct clusters have distinct centers. -/
  center_injective : Function.Injective center
  /-- The cluster containing terminal `t` has center `t`. -/
  center_terminal : ∀ (t : T) (F : toSteiner.clusters), t.1 ∈ F.1 → center F = t.1
  /-- Cluster distances equal shortest-path distances between centers in `G`. -/
  dist_eq : ∀ F₁ F₂ : toSteiner.clusters,
    toSteiner.clusterMetric.dist F₁ F₂ = (G.dist (center F₁) (center F₂) : ℝ)

/-! ### Subdivision preserves weighted girth and girth triangle-interval geometry -/

section GirthGeometry

variable {V : Type*} [Finite V]

/-- Recover the edge weight of `subdivide W B hV` from any dart witness `(d, s, t)` via
`subdivideEquiv_edgePoint`. -/
private theorem subdivide_weight_eq_of_witness {W : WeightedGraph V}
    {B : Finset (MetricGraph W)} {hV : ∀ v : V, vertex v ∈ B}
    {x y : { z : MetricGraph W // z ∈ B }} (hadj : (subdivide W B hV).graph.Adj x y)
    {d : W.graph.Dart} {s t : unitInterval} (hst : (s : ℝ) < t)
    (hs : edgePoint d s = x.1) (ht : edgePoint d t = y.1) :
    (subdivide W B hV).weight s(x, y) = ((t : ℝ) - s) * W.weight d.edge := by
  let d' : (subdivide W B hV).graph.Dart := ⟨(x, y), hadj⟩
  obtain ⟨d₀, s₀, t₀, hst₀, hs₀, ht₀, _, hw, _⟩ := subdivideEquiv_edgePoint hV d' 0
  obtain ⟨rfl, rfl, rfl⟩ :=
    subAdj_witness_eq hst₀ hst (hs₀.trans hs.symm) (ht₀.trans ht.symm)
  exact hw

omit [Finite V] in
/-- If `x` is not an original vertex of `W`, then any two distinct neighbors of `x` in
`subdivide W B hV` lie on the same dart `d` on opposite sides of `x`. -/
private theorem subAdj_interior_same_dart {W : WeightedGraph V} {B : Finset (MetricGraph W)}
    {x y₁ y₂ : { z : MetricGraph W // z ∈ B }}
    (hx : ∀ v : V, x.1 ≠ vertex v) (hne : y₁ ≠ y₂)
    (h1 : SubAdj W B y₁ x) (h2 : SubAdj W B x y₂) :
    ∃ (d : W.graph.Dart) (s₁ s₂ s₃ : unitInterval),
      (s₁ : ℝ) < s₂ ∧ (s₂ : ℝ) < s₃ ∧
      edgePoint d s₁ = y₁.1 ∧ edgePoint d s₂ = x.1 ∧ edgePoint d s₃ = y₂.1 := by
  rcases h1 with ⟨_, d₁, a₁, b₁, hab₁, ha₁, hb₁, hmid₁⟩
  rcases h2 with ⟨_, d₂, a₂, b₂, hab₂, ha₂, hb₂, hmid₂⟩
  have hb₁_pos : (0 : ℝ) < b₁ := lt_of_le_of_lt a₁.2.1 hab₁
  have hb₁_lt : (b₁ : ℝ) < 1 := lt_of_le_of_ne b₁.2.2 fun h1eq ↦
    hx d₁.snd (hb₁.symm.trans ((Subtype.ext h1eq : b₁ = 1) ▸ edgePoint_one d₁))
  have heq_x : edgePoint d₁ b₁ = (edgePoint d₂ a₂ : MetricGraph W) := hb₁.trans ha₂.symm
  rcases edgePoint_eq_edgePoint_iff.mp heq_x with
    ⟨h0, _⟩ | ⟨h1', _⟩ | ⟨_, _, _, _, ⟨rfl, rfl⟩ | ⟨hsym, hsymt⟩⟩
  · exact absurd (congrArg Subtype.val h0) hb₁_pos.ne'
  · exact absurd (congrArg Subtype.val h1') hb₁_lt.ne
  · exact ⟨d₁, a₁, b₁, b₂, hab₁, hab₂, ha₁, hb₁, hb₂⟩
  · subst hsym
    have hb₂_symm : edgePoint d₂.symm (unitInterval.symm b₂) = y₂.1 := by
      rw [edgePoint_symm]; exact hb₂
    have hb1v : (b₁ : ℝ) = 1 - (a₂ : ℝ) := by
      simpa [unitInterval.coe_symm_eq] using congrArg Subtype.val hsymt
    have ha2v : (a₂ : ℝ) = 1 - (b₁ : ℝ) := by linarith
    have hlt_y₂ : (unitInterval.symm b₂ : ℝ) < b₁ := by
      change 1 - (b₂ : ℝ) < b₁; linarith
    rcases lt_trichotomy (a₁ : ℝ) (unitInterval.symm b₂ : ℝ) with hlt | heq | hgt
    · exact absurd y₂.2 (hb₂_symm ▸ hmid₁ (unitInterval.symm b₂) hlt hlt_y₂)
    · exfalso
      exact hne (Subtype.ext (by rw [← ha₁, ← hb₂_symm, Subtype.ext heq]))
    · have hlt' : (a₂ : ℝ) < (unitInterval.symm a₁ : ℝ) := by
        change (a₂ : ℝ) < 1 - (a₁ : ℝ); linarith
      have hgt' : (unitInterval.symm a₁ : ℝ) < b₂ := by
        change 1 - (a₁ : ℝ) < b₂
        have : (unitInterval.symm b₂ : ℝ) = 1 - (b₂ : ℝ) := unitInterval.coe_symm_eq b₂
        linarith
      have hy1_eq : edgePoint d₂ (unitInterval.symm a₁) = y₁.1 :=
        (edgePoint_symm' d₂ a₁).trans ha₁
      exact absurd y₁.2 (hy1_eq ▸ hmid₂ (unitInterval.symm a₁) hlt' hgt')

/-- A non-nil trail in `subdivide W B hV` whose internal vertices are non-original stays on a
single dart `d` with strictly increasing parameters and length `(t - s) * W.weight d.edge`. -/
private theorem subdivide_interior_segment {W : WeightedGraph V} {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B) {a b : { z : MetricGraph W // z ∈ B }}
    (p : (subdivide W B hV).graph.Walk a b) (hp_ne : ¬ p.Nil) (hp_trail : p.IsTrail)
    (hint : ∀ z ∈ p.support.tail.dropLast, ∀ v : V, z.1 ≠ vertex v) :
    ∃ (d : W.graph.Dart) (s t : unitInterval),
      (s : ℝ) < t ∧ edgePoint d s = a.1 ∧ edgePoint d t = b.1 ∧
      walkLength (subdivide W B hV).weight p = ((t : ℝ) - s) * W.weight d.edge ∧
      (∀ (x : { z : MetricGraph W // z ∈ B }) (h1 : (subdivide W B hV).graph.Adj a x)
        (q : (subdivide W B hV).graph.Walk x b), p = Walk.cons h1 q →
        ∃ r : unitInterval, (s : ℝ) < r ∧ (r : ℝ) ≤ t ∧ edgePoint d r = x.1) := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hp_ne
  | @cons x y z hadj q ih =>
    have hsub : SubAdj W B x y := (subdivide_adj_iff (hV := hV)).mp hadj
    cases q with
    | nil =>
      rcases hsub with ⟨_, d, s, t, hst, hs, ht, _⟩
      refine ⟨d, s, t, hst, hs, ht, ?_, ?_⟩
      · rw [walkLength_cons, walkLength_nil, add_zero]
        exact subdivide_weight_eq_of_witness hadj hst hs ht
      · intro x' h1 q' heq
        cases heq
        exact ⟨t, hst, le_rfl, ht⟩
    | @cons _ w _ hadj2 q' =>
      have hq_trail : (Walk.cons hadj2 q').IsTrail := by
        rw [Walk.isTrail_def] at hp_trail ⊢
        exact (List.nodup_cons.mp hp_trail).2
      have hxw : x ≠ w := by
        intro heq
        subst heq
        have hnd := hp_trail.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1 (by rw [Walk.edges_cons]; simp [Sym2.eq_swap])
      have hy_int : ∀ v : V, y.1 ≠ vertex v := by
        apply hint y
        simp only [Walk.support_cons, List.tail_cons,
          List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q')]
        exact List.mem_cons_self ..
      have hint_q : ∀ u ∈ (Walk.cons hadj2 q').support.tail.dropLast,
          ∀ v : V, u.1 ≠ vertex v := by
        intro u hu
        apply hint u
        simp only [Walk.support_cons, List.tail_cons,
          List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q')]
        exact List.mem_cons_of_mem _ hu
      obtain ⟨d, s₂, s₃, h23, hs₂, hs₃, hlen_q, hfirst⟩ :=
        ih (fun h ↦ by cases h) hq_trail hint_q
      obtain ⟨r, hr1, _, hr_eq⟩ := hfirst w hadj2 q' rfl
      have hsub2 : SubAdj W B y w := (subdivide_adj_iff (hV := hV)).mp hadj2
      obtain ⟨d₀, a₀, b₀, c₀, hab₀, hbc₀, ha₀, hb₀, hc₀⟩ :=
        subAdj_interior_same_dart hy_int hxw hsub hsub2
      obtain ⟨rfl, rfl, _⟩ :=
        subAdj_witness_eq hbc₀ hr1 (hb₀.trans hs₂.symm) (hc₀.trans hr_eq.symm)
      refine ⟨d₀, a₀, s₃, lt_trans hab₀ h23, ha₀, hs₃, ?_, ?_⟩
      · rw [walkLength_cons, hlen_q, subdivide_weight_eq_of_witness hadj hab₀ ha₀ hb₀]
        ring
      · intro x' h1 q'' heq
        cases heq
        exact ⟨b₀, hab₀, le_of_lt h23, hb₀⟩

/-- Every interior-free segment between original vertices `vertex u` and `vertex v` in
`subdivide W B hV` corresponds to an edge `W.graph.Adj u v` of length `W.weight s(u, v)`, and its
first subdivided edge is uniquely determined by the dart from `u` to `v`. -/
private theorem subdivide_segment_endpoints {W : WeightedGraph V} {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B) {a b : { z : MetricGraph W // z ∈ B }} {u v : V}
    (ha : a.1 = vertex u) (hb : b.1 = vertex v)
    (p : (subdivide W B hV).graph.Walk a b) (hp_ne : ¬ p.Nil) (hp_trail : p.IsTrail)
    (hint : ∀ z ∈ p.support.tail.dropLast, ∀ w : V, z.1 ≠ vertex w) :
    W.graph.Adj u v ∧ walkLength (subdivide W B hV).weight p = W.weight s(u, v) ∧
    ∃ (d : W.graph.Dart) (r : unitInterval), d.fst = u ∧ d.snd = v ∧ (0 : ℝ) < r ∧
      (∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < r → edgePoint d t ∉ B) ∧
      ∃ x : { z : MetricGraph W // z ∈ B }, edgePoint d r = x.1 ∧ s(a, x) ∈ p.edges := by
  obtain ⟨d, s, t, hst, hs, ht, hlen, hfirst⟩ :=
    subdivide_interior_segment hV p hp_ne hp_trail hint
  have hs0 : s = 0 ∧ d.fst = u := by
    rcases edgePoint_eq_vertex_iff.mp (hs.trans ha) with ⟨h0, h1⟩ | ⟨h1, _⟩
    · exact ⟨h0, h1.symm⟩
    · have : (s : ℝ) = 1 := congrArg Subtype.val h1
      linarith [t.2.2]
  have ht1 : t = 1 ∧ d.snd = v := by
    rcases edgePoint_eq_vertex_iff.mp (ht.trans hb) with ⟨h0, _⟩ | ⟨h1, h2⟩
    · have : (t : ℝ) = 0 := congrArg Subtype.val h0
      linarith [s.2.1]
    · exact ⟨h1, h2.symm⟩
  have hadj : W.graph.Adj u v := hs0.2 ▸ ht1.2 ▸ d.adj
  have hlen' : walkLength (subdivide W B hV).weight p = W.weight s(u, v) := by
    rw [hlen, hs0.1, ht1.1]
    have h10 : ((1 : unitInterval) : ℝ) - ((0 : unitInterval) : ℝ) = 1 := by norm_num
    rw [h10, one_mul, ← Dart.sym2Mk_fst_snd d, hs0.2, ht1.2]
  cases hp : p with
  | nil => exact absurd (hp ▸ Walk.Nil.nil) hp_ne
  | @cons _ x _ h1 q =>
    rw [hp] at hlen'
    obtain ⟨r, hr0, _, hrx⟩ := hfirst x h1 q hp
    have hsub1 : SubAdj W B a x := (subdivide_adj_iff (hV := hV)).mp h1
    rcases hsub1 with ⟨_, d₁, s₁, t₁, hst₁, hs₁, ht₁, hmid₁⟩
    obtain ⟨rfl, rfl, rfl⟩ :=
      subAdj_witness_eq hr0 hst₁ (hs.trans hs₁.symm) (hrx.trans ht₁.symm)
    exact ⟨hadj, hlen', d, r, hs0.2, ht1.2, by simpa [hs0.1] using hr0,
      fun τ hτ0 hτr ↦ hmid₁ τ (by simpa [hs0.1] using hτ0) hτr,
      x, hrx, by simp [Walk.edges_cons]⟩

/-- Helper for reversing the interior support `l.tail.dropLast` of a list. -/
private theorem list_reverse_tail_dropLast {α : Type*} (l : List α) :
    l.reverse.tail.dropLast = l.tail.dropLast.reverse := by
  have hcomm : ∀ m : List α, m.dropLast.tail = m.tail.dropLast := by
    intro m
    cases m with
    | nil => rfl
    | cons a as =>
      cases as with
      | nil => rfl
      | cons b bs =>
        simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs)]
  rw [List.tail_reverse, List.dropLast_reverse, hcomm]

/-- Any two interior-free segments between original vertices in `subdivide W B hV` whose contracted
`W`-edges coincide must share at least one subdivided edge. -/
private theorem subdivide_segments_share_edge {W : WeightedGraph V} {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B)
    {a₁ b₁ a₂ b₂ : { z : MetricGraph W // z ∈ B }} {u₁ v₁ u₂ v₂ : V}
    (ha₁ : a₁.1 = vertex u₁) (hb₁ : b₁.1 = vertex v₁)
    (ha₂ : a₂.1 = vertex u₂) (hb₂ : b₂.1 = vertex v₂)
    (p₁ : (subdivide W B hV).graph.Walk a₁ b₁) (hp₁_ne : ¬ p₁.Nil) (hp₁_tr : p₁.IsTrail)
    (hp₁_int : ∀ z ∈ p₁.support.tail.dropLast, ∀ w : V, z.1 ≠ vertex w)
    (p₂ : (subdivide W B hV).graph.Walk a₂ b₂) (hp₂_ne : ¬ p₂.Nil) (hp₂_tr : p₂.IsTrail)
    (hp₂_int : ∀ z ∈ p₂.support.tail.dropLast, ∀ w : V, z.1 ≠ vertex w)
    (hedge : s(u₁, v₁) = s(u₂, v₂)) :
    ∃ e ∈ p₁.edges, e ∈ p₂.edges := by
  have hsame_dir : ∀ {a₁' b₁' a₂' b₂' : { z : MetricGraph W // z ∈ B }} {u v : V}
      (ha₁' : a₁'.1 = vertex u) (hb₁' : b₁'.1 = vertex v)
      (ha₂' : a₂'.1 = vertex u) (hb₂' : b₂'.1 = vertex v)
      (q₁ : (subdivide W B hV).graph.Walk a₁' b₁') (_ : ¬ q₁.Nil) (_ : q₁.IsTrail)
      (_ : ∀ z ∈ q₁.support.tail.dropLast, ∀ w : V, z.1 ≠ vertex w)
      (q₂ : (subdivide W B hV).graph.Walk a₂' b₂') (_ : ¬ q₂.Nil) (_ : q₂.IsTrail)
      (_ : ∀ z ∈ q₂.support.tail.dropLast, ∀ w : V, z.1 ≠ vertex w),
      ∃ e ∈ q₁.edges, e ∈ q₂.edges := by
    intro a₁' b₁' a₂' b₂' u v ha₁' hb₁' ha₂' hb₂' q₁ hq₁_ne hq₁_tr hq₁_int
      q₂ hq₂_ne hq₂_tr hq₂_int
    obtain ⟨_, _, d₁, r₁, hf₁, hs₁, hr₁0, hmid₁, x₁, hx₁, he₁⟩ :=
      subdivide_segment_endpoints hV ha₁' hb₁' q₁ hq₁_ne hq₁_tr hq₁_int
    obtain ⟨_, _, d₂, r₂, hf₂, hs₂, hr₂0, hmid₂, x₂, hx₂, he₂⟩ :=
      subdivide_segment_endpoints hV ha₂' hb₂' q₂ hq₂_ne hq₂_tr hq₂_int
    have hd_eq : d₁ = d₂ := by ext <;> simp [hf₁, hs₁, hf₂, hs₂]
    subst hd_eq
    have ha_eq : a₁' = a₂' := Subtype.ext (ha₁'.trans ha₂'.symm)
    have hr_eq : r₁ = r₂ := by
      rcases lt_trichotomy (r₁ : ℝ) (r₂ : ℝ) with hlt | heq | hgt
      · exact absurd x₁.2 (hx₁ ▸ hmid₂ r₁ hr₁0 hlt)
      · exact Subtype.ext heq
      · exact absurd x₂.2 (hx₂ ▸ hmid₁ r₂ hr₂0 hgt)
    have hx_eq : x₁ = x₂ := Subtype.ext (by rw [← hx₁, hr_eq, hx₂])
    exact ⟨s(a₁', x₁), he₁, by rw [ha_eq, hx_eq]; exact he₂⟩
  rcases Sym2.eq_iff.mp hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hsame_dir ha₁ hb₁ ha₂ hb₂ p₁ hp₁_ne hp₁_tr hp₁_int p₂ hp₂_ne hp₂_tr hp₂_int
  · have hrev_ne : ¬ p₂.reverse.Nil := fun h ↦ by
      have hlen : p₂.reverse.length = 0 := Walk.length_eq_zero_iff.mpr h
      rw [Walk.length_reverse] at hlen
      cases p₂ with
      | nil => exact hp₂_ne Walk.Nil.nil
      | cons _ _ => simp at hlen
    have hrev_tr : p₂.reverse.IsTrail := by
      rw [Walk.isTrail_def, Walk.edges_reverse, List.nodup_reverse]
      exact hp₂_tr.edges_nodup
    have hrev_int : ∀ z ∈ p₂.reverse.support.tail.dropLast, ∀ w : V, z.1 ≠ vertex w := by
      intro z hz
      apply hp₂_int z
      rw [Walk.support_reverse, list_reverse_tail_dropLast, List.mem_reverse] at hz
      exact hz
    obtain ⟨e, he1, he2⟩ :=
      hsame_dir ha₁ hb₁ hb₂ ha₂ p₁ hp₁_ne hp₁_tr hp₁_int p₂.reverse hrev_ne hrev_tr hrev_int
    rw [Walk.edges_reverse, List.mem_reverse] at he2
    exact ⟨e, he1, he2⟩

omit [Finite V] in
/-- Find the first original vertex visited along a walk ending at an original vertex `b`. -/
private theorem find_first_orig_vertex {W : WeightedGraph V} {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B) {x₀ b : { z : MetricGraph W // z ∈ B }} {v : V}
    (hb : b.1 = vertex v) (r : (subdivide W B hV).graph.Walk x₀ b) :
    ∃ (c : { z : MetricGraph W // z ∈ B }) (w : V)
      (r₁ : (subdivide W B hV).graph.Walk x₀ c) (r₂ : (subdivide W B hV).graph.Walk c b),
      r = r₁.append r₂ ∧ c.1 = vertex w ∧
      (∀ z ∈ r₁.support.dropLast, ∀ x : V, z.1 ≠ vertex x) := by
  classical
  induction r with
  | nil => exact ⟨_, v, Walk.nil, Walk.nil, rfl, hb, by simp⟩
  | @cons x₁ y₁ _ h₁ r' ihr =>
    by_cases hx1 : ∃ w : V, x₁.1 = vertex w
    · obtain ⟨w, hw⟩ := hx1
      exact ⟨x₁, w, Walk.nil, Walk.cons h₁ r', rfl, hw, by simp⟩
    · push Not at hx1
      obtain ⟨c, w, r₁, r₂, hEq, hc, hint⟩ := ihr hb
      refine ⟨c, w, Walk.cons h₁ r₁, r₂, by rw [Walk.cons_append, ← hEq], hc, ?_⟩
      intro z hz
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r₁)] at hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hx1
      · exact hint z hmem

/-- Contract a non-nil trail in `subdivide W B hV` between original vertices into a trail in
`W.graph` of the same length whose tail support embeds into the original tail support. -/
private theorem contract_subdivide_walk {W : WeightedGraph V} {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B) :
    ∀ (n : ℕ) {a b : { z : MetricGraph W // z ∈ B }} {u v : V},
      a.1 = vertex u → b.1 = vertex v →
      ∀ (p : (subdivide W B hV).graph.Walk a b),
        p.length ≤ n → ¬ p.Nil → p.IsTrail →
        ∃ q : W.graph.Walk u v,
          ¬ q.Nil ∧
          q.IsTrail ∧
          walkLength W.weight q = walkLength (subdivide W B hV).weight p ∧
          (q.support.tail.map vertex).Sublist (p.support.tail.map Subtype.val) ∧
          (∀ e ∈ q.edges, ∃ (a' b' : { z : MetricGraph W // z ∈ B }) (u' v' : V)
            (r : (subdivide W B hV).graph.Walk a' b'),
            a'.1 = vertex u' ∧ b'.1 = vertex v' ∧ e = s(u', v') ∧
            ¬ r.Nil ∧ r.IsTrail ∧ (∀ z ∈ r.support.tail.dropLast, ∀ w : V, z.1 ≠ vertex w) ∧
            ∀ e' ∈ r.edges, e' ∈ p.edges) := by
  intro n
  induction n with
  | zero =>
    intro a b u v _ _ p hlen hne _
    cases p with
    | nil => exact absurd Walk.Nil.nil hne
    | cons _ _ => simp at hlen
  | succ n ih =>
    classical
    intro a b u v ha hb p hlen hne htrail
    have hsplit : ∃ (c : { z : MetricGraph W // z ∈ B }) (w : V)
        (p₁ : (subdivide W B hV).graph.Walk a c) (p₂ : (subdivide W B hV).graph.Walk c b),
        p = p₁.append p₂ ∧ c.1 = vertex w ∧ ¬ p₁.Nil ∧
        (∀ z ∈ p₁.support.tail.dropLast, ∀ x : V, z.1 ≠ vertex x) := by
      cases p with
      | nil => exact absurd Walk.Nil.nil hne
      | @cons _ y _ hadj q =>
        obtain ⟨c, w, r₁, r₂, hEq, hc, hint⟩ := find_first_orig_vertex hV hb q
        refine ⟨c, w, Walk.cons hadj r₁, r₂, by rw [Walk.cons_append, ← hEq], hc,
          (fun h ↦ by cases h), ?_⟩
        simpa only [Walk.support_cons, List.tail_cons] using hint
    obtain ⟨c, w, p₁, p₂, hp_eq, hc, hp₁_ne, hp₁_int⟩ := hsplit
    have hnd_app : (p₁.edges ++ p₂.edges).Nodup := by
      have hnd := htrail.edges_nodup
      rwa [hp_eq, Walk.edges_append] at hnd
    have hp₁_trail : p₁.IsTrail := ⟨(List.nodup_append.mp hnd_app).1⟩
    have hp₂_trail : p₂.IsTrail := ⟨(List.nodup_append.mp hnd_app).2.1⟩
    have hdisj_edges : ∀ e ∈ p₁.edges, e ∉ p₂.edges := fun e he1 he2 ↦
      (List.nodup_append.mp hnd_app).2.2 e he1 e he2 rfl
    obtain ⟨hadj_uw, hlen₁, _⟩ :=
      subdivide_segment_endpoints hV ha hc p₁ hp₁_ne hp₁_trail hp₁_int
    cases p₂ with
    | nil =>
      have hv_eq : w = v := vertex_injective (hc.symm.trans hb)
      subst hv_eq
      refine ⟨hadj_uw.toWalk, (fun h ↦ by cases h), ⟨by simp⟩, ?_, ?_, ?_⟩
      · rw [hp_eq, Walk.append_nil, walkLength_toWalk, hlen₁]
      · rw [hp_eq, Walk.append_nil]
        simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.tail_cons, List.map_cons,
          List.map_nil]
        rw [List.singleton_sublist]
        refine List.mem_map.mpr ⟨b, ?_, hc⟩
        cases p₁ with
        | nil => exact absurd Walk.Nil.nil hp₁_ne
        | cons _ q₁ => simp [Walk.support_cons]
      · intro e he
        simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
        refine ⟨a, b, u, w, p₁, ha, hc, he, hp₁_ne, hp₁_trail, hp₁_int, fun e' he' ↦ ?_⟩
        rw [hp_eq, Walk.append_nil]; exact he'
    | @cons _ y₂ _ h₂ p₂' =>
      have hp₁_pos : 1 ≤ p₁.length := by
        cases p₁ with
        | nil => exact absurd Walk.Nil.nil hp₁_ne
        | cons _ _ => simp
      have hp₂_len : (Walk.cons h₂ p₂').length ≤ n := by
        have hsum : p.length = p₁.length + (Walk.cons h₂ p₂').length := by
          rw [hp_eq, Walk.length_append]
        omega
      obtain ⟨q₂, _, hq₂_tr, hq₂_len, hq₂_sub, hq₂_seg⟩ :=
        ih hc hb (Walk.cons h₂ p₂') hp₂_len (fun h ↦ by cases h) hp₂_trail
      have hnot_mem : s(u, w) ∉ q₂.edges := by
        intro hmem
        obtain ⟨a', b', u', v', r, ha', hb', heq_e, hr_ne, hr_tr, hr_int, hr_sub⟩ :=
          hq₂_seg _ hmem
        obtain ⟨e', he1', he2'⟩ := subdivide_segments_share_edge hV ha hc ha' hb'
          p₁ hp₁_ne hp₁_trail hp₁_int r hr_ne hr_tr hr_int heq_e
        exact hdisj_edges e' he1' (hr_sub e' he2')
      refine ⟨Walk.cons hadj_uw q₂, (fun h ↦ by cases h), ?_, ?_, ?_, ?_⟩
      · exact ⟨by rw [Walk.edges_cons, List.nodup_cons]; exact ⟨hnot_mem, hq₂_tr.edges_nodup⟩⟩
      · rw [hp_eq, walkLength_append, walkLength_cons, hlen₁, hq₂_len]
      · rw [hp_eq, Walk.support_append]
        simp only [Walk.support_cons, List.tail_cons]
        have hq2_supp : q₂.support = w :: q₂.support.tail := by
          cases q₂ <;> simp [Walk.support_cons]
        rw [hq2_supp, List.map_cons]
        have hc_mem : vertex w ∈ (p₁.support.tail.map Subtype.val) := by
          refine List.mem_map.mpr ⟨c, ?_, hc⟩
          cases p₁ with
          | nil => exact absurd Walk.Nil.nil hp₁_ne
          | cons _ q₁ => simp [Walk.support_cons]
        have htail_append :
            (p₁.support ++ p₂'.support).tail = p₁.support.tail ++ p₂'.support := by
          cases p₁ with
          | nil => exact absurd Walk.Nil.nil hp₁_ne
          | cons _ _ => simp [Walk.support_cons]
        rw [htail_append, List.map_append]
        have hq₂_sub' : (q₂.support.tail.map vertex).Sublist (p₂'.support.map Subtype.val) := by
          simpa [Walk.support_cons] using hq₂_sub
        exact List.Sublist.append (List.singleton_sublist.mpr hc_mem) hq₂_sub'
      · intro e he
        rw [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | hmem
        · refine ⟨a, c, u, w, p₁, ha, hc, rfl, hp₁_ne, hp₁_trail, hp₁_int, fun e' he' ↦ ?_⟩
          rw [hp_eq, Walk.edges_append]; exact List.mem_append_left _ he'
        · obtain ⟨a', b', u', v', r, ha', hb', heq_e, hr_ne, hr_tr, hr_int, hr_sub⟩ :=
            hq₂_seg _ hmem
          refine ⟨a', b', u', v', r, ha', hb', heq_e, hr_ne, hr_tr, hr_int, fun e' he' ↦ ?_⟩
          rw [hp_eq, Walk.edges_append]; exact List.mem_append_right _ (hr_sub e' he')

/-- Finite subdivision of a weighted graph does not decrease its weighted girth. -/
theorem weightedGirth_le_subdivide {W : WeightedGraph V} {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B) {b₀ : { z : MetricGraph W // z ∈ B }}
    {c' : (subdivide W B hV).graph.Walk b₀ b₀} (hc' : c'.IsCycle) :
    weightedGirth W ≤ walkLength (subdivide W B hV).weight c' := by
  have hex_orig : ∃ b₁ ∈ c'.support, ∃ v₀ : V, b₁.1 = vertex v₀ := by
    by_contra hno
    push Not at hno
    have hint : ∀ z ∈ c'.support.tail.dropLast, ∀ v : V, z.1 ≠ vertex v := fun z hz ↦
      hno z (List.mem_of_mem_tail (List.dropLast_subset _ hz))
    obtain ⟨d, s, t, hst, hs, ht, _, _⟩ :=
      subdivide_interior_segment hV c' hc'.not_nil hc'.isTrail hint
    exact absurd (edgePoint_injective d (hs.trans ht.symm)) (ne_of_lt hst)
  obtain ⟨b₁, hb₁, v₀, hv₀⟩ := hex_orig
  classical
  let c'' : (subdivide W B hV).graph.Walk b₁ b₁ := c'.rotate b₁ hb₁
  have hc'' : c''.IsCycle := hc'.rotate hb₁
  have hlen_rot : walkLength (subdivide W B hV).weight c'' =
      walkLength (subdivide W B hV).weight c' := by
    have hperm : c''.edges.Perm c'.edges := by
      have h1 : c'' = (c'.dropUntil b₁ hb₁).append (c'.takeUntil b₁ hb₁) := rfl
      have h3 : ((c'.takeUntil b₁ hb₁).append (c'.dropUntil b₁ hb₁)).edges = c'.edges :=
        congrArg Walk.edges (Walk.take_spec c' hb₁)
      rw [h1, Walk.edges_append, ← h3, Walk.edges_append]
      exact List.perm_append_comm
    exact (hperm.map (subdivide W B hV).weight).sum_eq
  obtain ⟨q, hq_ne, hq_tr, hq_len, hq_sub, _⟩ :=
    contract_subdivide_walk hV c''.length hv₀ hv₀ c'' le_rfl hc''.not_nil hc''.isTrail
  have hq_nodup : q.support.tail.Nodup := by
    have hc''_nd : (c''.support.tail.map Subtype.val).Nodup :=
      hc''.support_nodup.map Subtype.val_injective
    have hq_map_nd : (q.support.tail.map vertex).Nodup := hc''_nd.sublist hq_sub
    exact List.Nodup.of_map vertex hq_map_nd
  have hq_cyc : q.IsCycle := ⟨⟨hq_tr, fun h ↦ hq_ne (h ▸ Walk.Nil.nil)⟩, hq_nodup⟩
  calc weightedGirth W ≤ walkLength W.weight q := weightedGirth_le_walkLength W hq_cyc
    _ = walkLength (subdivide W B hV).weight c'' := hq_len
    _ = walkLength (subdivide W B hV).weight c' := hlen_rot

/-- Triangle-interval property below the girth: if `x, y, z : MetricGraph W` satisfy
`dist x y + dist y z + dist z x < weightedGirth W` (or `W.graph.IsAcyclic`), then
`interval x y ⊆ interval x z ∪ interval y z`. -/
theorem interval_subset_union_of_perimeter_lt_girth {W : WeightedGraph V}
    {x y z : MetricGraph W}
    (hperim : W.graph.IsAcyclic ∨ dist x y + dist y z + dist z x < weightedGirth W) :
    interval x y ⊆ interval x z ∪ interval y z := by
  rcases hperim with hacyc | hlt
  · intro p hp
    rcases SimpleGraph.MetricGraph.interval_subset_union ⟨W.connected, hacyc⟩ x z y hp with h | h
    · exact Or.inl h
    · exact Or.inr (by
        rw [mem_interval_iff] at h ⊢
        rw [dist_comm y p, dist_comm y z, dist_comm p z]; linarith)
  · classical
    have := Fintype.ofFinite V
    intro p hp
    rw [mem_interval_iff] at hp
    let B : Finset (MetricGraph W) :=
      (Finset.univ.image (vertex (W := W))) ∪ ({x, y, z, p} : Finset (MetricGraph W))
    have hV : ∀ v : V, vertex v ∈ B := fun v ↦
      mem_union_left _ (mem_image.mpr ⟨v, mem_univ v, rfl⟩)
    let W' := subdivide W B hV
    let x' : { w : MetricGraph W // w ∈ B } := ⟨x, mem_union_right _ (by simp)⟩
    let y' : { w : MetricGraph W // w ∈ B } := ⟨y, mem_union_right _ (by simp)⟩
    let z' : { w : MetricGraph W // w ∈ B } := ⟨z, mem_union_right _ (by simp)⟩
    let p' : { w : MetricGraph W // w ∈ B } := ⟨p, mem_union_right _ (by simp)⟩
    obtain ⟨Pxp, _, hPxp⟩ := exists_isPath_walkLength_eq_vertexDist
      (G := W'.graph) (w := W'.weight) W'.weight_nonneg (W'.connected x' p')
    obtain ⟨Ppy, _, hPpy⟩ := exists_isPath_walkLength_eq_vertexDist
      (G := W'.graph) (w := W'.weight) W'.weight_nonneg (W'.connected p' y')
    obtain ⟨Pyz, _, hPyz⟩ := exists_isPath_walkLength_eq_vertexDist
      (G := W'.graph) (w := W'.weight) W'.weight_nonneg (W'.connected y' z')
    obtain ⟨Pzx, _, hPzx⟩ := exists_isPath_walkLength_eq_vertexDist
      (G := W'.graph) (w := W'.weight) W'.weight_nonneg (W'.connected z' x')
    rw [vertexDist_subdivide] at hPxp hPpy hPyz hPzx
    let Elist : List (Sym2 { w : MetricGraph W // w ∈ B }) :=
      Pxp.edges ++ Ppy.edges ++ Pyz.edges ++ Pzx.edges
    let H : SimpleGraph { w : MetricGraph W // w ∈ B } :=
      SimpleGraph.fromEdgeSet (Elist.toFinset : Set _)
    have hH_le : H ≤ W'.graph := by
      intro a b hab
      rw [SimpleGraph.fromEdgeSet_adj] at hab
      have hmem : s(a, b) ∈ Elist := List.mem_toFinset.mp hab.1
      simp only [Elist, List.mem_append] at hmem
      rcases hmem with ((h1 | h2) | h3) | h4
      · exact Pxp.edges_subset_edgeSet h1
      · exact Ppy.edges_subset_edgeSet h2
      · exact Pyz.edges_subset_edgeSet h3
      · exact Pzx.edges_subset_edgeSet h4
    have hH_acyc : H.IsAcyclic := by
      intro v c hc
      let c' : W'.graph.Walk v v := c.mapLe hH_le
      have hc' : c'.IsCycle := hc.map (f := SimpleGraph.Hom.ofLE hH_le) Function.injective_id
      have hg_le : weightedGirth W ≤ walkLength W'.weight c' :=
        weightedGirth_le_subdivide hV hc'
      have hc'_edges : c'.edges = c.edges := by simp [c']
      have hc_sub : c.edges.toFinset ⊆ Elist.toFinset := by
        intro e he
        rw [List.mem_toFinset] at he ⊢
        have hadj := c.edges_subset_edgeSet he
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at hadj
          exact List.mem_toFinset.mp hadj.1
      have hlen_le_sum : walkLength W'.weight c' ≤ ∑ e ∈ Elist.toFinset, W'.weight e := by
        unfold walkLength
        rw [hc'_edges, ← List.sum_toFinset _ hc.edges_nodup]
        refine sum_le_sum_of_subset_of_nonneg hc_sub fun e he _ ↦ ?_
        induction e using Sym2.ind with
        | _ a b =>
          have hmem : s(a, b) ∈ Elist := List.mem_toFinset.mp he
          simp only [Elist, List.mem_append] at hmem
          rcases hmem with ((h1 | h2) | h3) | h4
          · exact W'.weight_nonneg (Pxp.edges_subset_edgeSet h1)
          · exact W'.weight_nonneg (Ppy.edges_subset_edgeSet h2)
          · exact W'.weight_nonneg (Pyz.edges_subset_edgeSet h3)
          · exact W'.weight_nonneg (Pzx.edges_subset_edgeSet h4)
      have hsum_le_list : ∑ e ∈ Elist.toFinset, W'.weight e ≤ (Elist.map W'.weight).sum := by
        have hnn : ∀ e ∈ Elist, 0 ≤ W'.weight e := fun e he ↦ by
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Elist, List.mem_append] at he
            rcases he with ((h1 | h2) | h3) | h4
            · exact W'.weight_nonneg (Pxp.edges_subset_edgeSet h1)
            · exact W'.weight_nonneg (Ppy.edges_subset_edgeSet h2)
            · exact W'.weight_nonneg (Pyz.edges_subset_edgeSet h3)
            · exact W'.weight_nonneg (Pzx.edges_subset_edgeSet h4)
        clear hH_le hc c' hc' hg_le hc'_edges hc_sub hlen_le_sum
        revert hnn
        induction Elist with
        | nil => intro _; simp
        | cons e es ih =>
          intro hnn
          rw [List.toFinset_cons, List.map_cons, List.sum_cons]
          by_cases hmem : e ∈ es.toFinset
          · rw [Finset.insert_eq_of_mem hmem]
            linarith [hnn e (List.mem_cons_self ..),
              ih fun x hx ↦ hnn x (List.mem_cons_of_mem _ hx)]
          · rw [Finset.sum_insert hmem]
            linarith [ih fun x hx ↦ hnn x (List.mem_cons_of_mem _ hx)]
      have hElist_sum : (Elist.map W'.weight).sum = dist x y + dist y z + dist z x := by
        simp only [Elist, List.map_append, List.sum_append]
        change walkLength W'.weight Pxp + walkLength W'.weight Ppy +
          walkLength W'.weight Pyz + walkLength W'.weight Pzx = _
        rw [hPxp, hPpy, hPyz, hPzx]
        linarith
      linarith
    have liftH : ∀ {a b : { w : MetricGraph W // w ∈ B }} (q : W'.graph.Walk a b),
        (∀ e ∈ q.edges, e ∈ Elist) →
        ∃ qH : H.Walk a b, qH.support = q.support ∧ qH.edges = q.edges := by
      intro a b q hq
      induction q with
      | nil => exact ⟨Walk.nil, rfl, rfl⟩
      | @cons u₁ v₁ w₁ hadj₁ q' ih =>
        have h1 : H.Adj u₁ v₁ := by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨List.mem_toFinset.mpr (hq s(u₁, v₁) (by simp)), hadj₁.ne⟩
        obtain ⟨qH', hsupp, hedges⟩ := ih fun e he ↦ hq e (by simp [he])
        exact ⟨Walk.cons h1 qH', by simp [hsupp], by simp [hedges]⟩
    obtain ⟨Qxp, _, hQxp_e⟩ := liftH Pxp fun e he ↦ by simp [Elist, he]
    obtain ⟨Qpy, _, hQpy_e⟩ := liftH Ppy fun e he ↦ by simp [Elist, he]
    obtain ⟨Qyz, hQyz_s, _⟩ := liftH Pyz fun e he ↦ by simp [Elist, he]
    obtain ⟨Qzx, hQzx_s, _⟩ := liftH Pzx fun e he ↦ by simp [Elist, he]
    have hQxy_isPath : (Qxp.append Qpy).IsPath := by
      let w := Qxp.append Qpy
      let wb := w.bypass
      have hsub : wb.edges.Sublist w.edges := w.edges_bypass_sublist_edges
      have hlen_wb : walkLength W'.weight (wb.mapLe hH_le) = dist x y := by
        apply le_antisymm
        · calc walkLength W'.weight (wb.mapLe hH_le)
              ≤ walkLength W'.weight (w.mapLe hH_le) := by
                unfold walkLength
                have hmap : (wb.mapLe hH_le).edges = wb.edges := by simp
                have hmap2 : (w.mapLe hH_le).edges = w.edges := by simp
                rw [hmap, hmap2]
                exact List.Sublist.sum_le_sum (hsub.map W'.weight) fun r hr ↦ by
                  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
                  induction e using Sym2.ind with
                  | _ a b => exact W'.weight_nonneg (hH_le (w.edges_subset_edgeSet he))
            _ = dist x y := by
                unfold walkLength
                have : (w.mapLe hH_le).edges = Pxp.edges ++ Ppy.edges := by
                  simp [w, Walk.edges_append, hQxp_e, hQpy_e]
                rw [this, List.map_append, List.sum_append]
                change walkLength W'.weight Pxp + walkLength W'.weight Ppy = dist x y
                rw [hPxp, hPpy, hp]
        · rw [← vertexDist_subdivide (hV := hV) x' y']
          exact vertexDist_le W'.weight_nonneg (wb.mapLe hH_le)
      have heq_len : wb.edges.length = w.edges.length := by
        by_contra hne
        have hlt_len : wb.edges.length < w.edges.length :=
          lt_of_le_of_ne hsub.length_le hne
        have hstrict : (wb.edges.map W'.weight).sum < (w.edges.map W'.weight).sum := by
          have hpos : ∀ e ∈ w.edges, 0 < W'.weight e := fun e he ↦ by
            induction e using Sym2.ind with
            | _ a b => exact W'.weight_pos (hH_le (w.edges_subset_edgeSet he))
          clear hlen_wb hne
          generalize hl₁ : wb.edges = l₁ at hsub hlt_len
          generalize hl₂ : w.edges = l₂ at hsub hlt_len hpos
          clear hl₁ hl₂
          induction hsub with
          | slnil => simp at hlt_len
          | cons e hs _ =>
            simp only [List.map_cons, List.sum_cons]
            have hle : (List.map W'.weight _).sum ≤ (List.map W'.weight _).sum :=
              List.Sublist.sum_le_sum (hs.map W'.weight) fun r hr ↦ by
                obtain ⟨e', he', rfl⟩ := List.mem_map.mp hr
                exact (hpos e' (List.mem_cons_of_mem _ he')).le
            linarith [hpos e (List.mem_cons_self ..)]
          | cons_cons e hs ih =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlt_len
            simp only [List.map_cons, List.sum_cons]
            linarith [ih hlt_len (fun e' he' ↦ hpos e' (List.mem_cons_of_mem _ he'))]
        have hw_sum : (w.edges.map W'.weight).sum = dist x y := by
          have : w.edges = Pxp.edges ++ Ppy.edges := by
            simp [w, Walk.edges_append, hQxp_e, hQpy_e]
          rw [this, List.map_append, List.sum_append]
          change walkLength W'.weight Pxp + walkLength W'.weight Ppy = dist x y
          rw [hPxp, hPpy, hp]
        have hwb_sum : (wb.edges.map W'.weight).sum = dist x y := by
          simpa [walkLength] using hlen_wb
        linarith
      have hlen_w : wb.length = w.length := by
        simpa [Walk.length_edges] using heq_len
      have hcard_le : w.support.length ≤ w.support.dedup.length := by
        have hsub_fin : wb.support.toFinset ⊆ w.support.toFinset := by
          intro v hv
          exact List.mem_toFinset.mpr
            (Walk.support_bypass_subset_support w (List.mem_toFinset.mp hv))
        have hc1 : wb.support.toFinset.card = wb.support.length :=
          List.toFinset_card_of_nodup w.bypass_isPath.support_nodup
        have hc2 : w.support.toFinset.card = w.support.dedup.length := List.card_toFinset _
        have hlen_sup : wb.support.length = w.support.length := by
          simp [Walk.length_support, hlen_w]
        have hle := Finset.card_le_card hsub_fin
        omega
      have hdedup : w.support.dedup = w.support :=
        List.Sublist.eq_of_length (List.dedup_sublist w.support)
          (le_antisymm (List.dedup_sublist w.support).length_le hcard_le)
      exact Walk.IsPath.mk' (hdedup ▸ List.nodup_dedup w.support)
    let Qxy' := (Qzx.reverse.append Qyz.reverse).bypass
    have huniq : Qxp.append Qpy = Qxy' := by
      have hsub := hH_acyc.subsingleton_path x' y'
      exact congrArg Subtype.val (hsub.elim ⟨Qxp.append Qpy, hQxy_isPath⟩
        ⟨Qxy', (Qzx.reverse.append Qyz.reverse).bypass_isPath⟩)
    have hp'_mem : p' ∈ Qxy'.support := by
      rw [← huniq, Walk.support_append]
      exact List.mem_append_left _ Qxp.end_mem_support
    have hp'_union : p' ∈ Pzx.support ∨ p' ∈ Pyz.support := by
      have hsub := Walk.support_bypass_subset_support (Qzx.reverse.append Qyz.reverse) hp'_mem
      rw [Walk.support_append, List.mem_append] at hsub
      rcases hsub with h1 | h2
      · left; rw [← hQzx_s]; rwa [Walk.support_reverse, List.mem_reverse] at h1
      · right; rw [← hQyz_s]
        exact List.mem_reverse.mp (Walk.support_reverse Qyz ▸ List.mem_of_mem_tail h2)
    rcases hp'_union with hp_zx | hp_yz
    · left
      rw [mem_interval_iff]
      apply le_antisymm _ (dist_triangle x p z)
      have hsplit_len : walkLength W'.weight (Pzx.takeUntil p' hp_zx) +
          walkLength W'.weight (Pzx.dropUntil p' hp_zx) = dist z x := by
        rw [← walkLength_append, Walk.take_spec, hPzx]
      have hd1 : dist z p ≤ walkLength W'.weight (Pzx.takeUntil p' hp_zx) := by
        rw [← vertexDist_subdivide (hV := hV) z' p']
        exact vertexDist_le W'.weight_nonneg _
      have hd2 : dist p x ≤ walkLength W'.weight (Pzx.dropUntil p' hp_zx) := by
        rw [← vertexDist_subdivide (hV := hV) p' x']
        exact vertexDist_le W'.weight_nonneg _
      rw [dist_comm x p, dist_comm p z, dist_comm x z]
      linarith
    · right
      rw [mem_interval_iff]
      apply le_antisymm _ (dist_triangle y p z)
      have hsplit_len : walkLength W'.weight (Pyz.takeUntil p' hp_yz) +
          walkLength W'.weight (Pyz.dropUntil p' hp_yz) = dist y z := by
        rw [← walkLength_append, Walk.take_spec, hPyz]
      have hd1 : dist y p ≤ walkLength W'.weight (Pyz.takeUntil p' hp_yz) := by
        rw [← vertexDist_subdivide (hV := hV) y' p']
        exact vertexDist_le W'.weight_nonneg _
      have hd2 : dist p z ≤ walkLength W'.weight (Pyz.dropUntil p' hp_yz) := by
        rw [← vertexDist_subdivide (hV := hV) p' z']
        exact vertexDist_le W'.weight_nonneg _
      linarith

end GirthGeometry

end Papers.arxiv_2401_09585
