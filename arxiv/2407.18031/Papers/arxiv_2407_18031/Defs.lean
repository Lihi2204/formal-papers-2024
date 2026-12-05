module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyla Biabani, Ami Paz, "$k$-Center
   Clustering in Distributed Models", arXiv:2407.18031v1, https://arxiv.org/abs/2407.18031v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Algorithms.Lean.KCenter.Basic
public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shared Definitions for Distributed $k$-Center Clustering (`arXiv:2407.18031`)

Core graph-metric, weighted-graph, $k$-center approximation, and distributed-computing model
definitions for Leyla Biabani and Ami Paz, *"$k$-Center Clustering in Distributed Models"*
(`arXiv:2407.18031`), Section 2 (Preliminaries).

We reuse the canonical upstream carriers:
* `Mathlib.Combinatorics.SimpleGraph.{Metric,Diam}` for shortest-path distances `G.dist`,
  eccentricities `G.eccent`, and diameter `G.diam`.
* `Cslib.Algorithms.Lean.KCenter.{centerDist, radius, optRadius}` for the $k$-center objective.
* `Cslib.Distributed.LocalGraph.{BroadcastProtocol, PortNumbering, PortProtocol}` for the
  synchronous `LOCAL` and `CONGEST` models.
* `Cslib.BitString` and `Cslib.Probability.PMF` for message-size bounds and randomized protocols.

## Main definitions

* `Papers.«arxiv-2407.18031».graphDistReal`: shortest-path distance cast to `ℝ`.
* `Papers.«arxiv-2407.18031».eccentricity`: finite vertex eccentricity in `ℕ`.
* `Papers.«arxiv-2407.18031».WeightedGraph`: undirected graph with nonnegative symmetric weights
  and its shortest-path distance `WeightedGraph.dist`.
* `Papers.«arxiv-2407.18031».IsKCenterSolution`: bi-criteria $(\beta, \alpha)$-approximate
  $k$-center solution (`|S| ≤ β * k` and `radius d S ≤ α * optRadius d k`).
* `Papers.«arxiv-2407.18031».UniqueIdIn`, `Papers.«arxiv-2407.18031».UniqueIdBound`: unique node
  identifier ranges `{1, ..., n}` and `{1, ..., M}`.
* `Papers.«arxiv-2407.18031».CongestProtocol`, `RandCongestProtocol`,
  `PrivateRandCongestProtocol`: deterministic and randomized `B`-bit `CONGEST` protocols built
  directly on `Cslib.Distributed.LocalGraph.PortProtocol`.
* `Papers.«arxiv-2407.18031».CliqueProtocol`, `RandCliqueProtocol`: deterministic and randomized
  `B`-bit `CLIQUE` (congested clique) protocols with sequential composition `CliqueProtocol.seq`.

## References

* L. Biabani and A. Paz, *$k$-Center Clustering in Distributed Models*, `arXiv:2407.18031`, 2024.
-/

public section

namespace Papers.arxiv_2407_18031

open Cslib Cslib.Algorithms.Lean.KCenter Cslib.Distributed.LocalGraph

/-! ### Unweighted graph distances, eccentricities, and diameter -/

section UnweightedMetric

variable {V : Type*} (G : SimpleGraph V)

/-- Real-valued shortest-path distance on an unweighted simple graph `G`. -/
@[expose] noncomputable def graphDistReal (u v : V) : ℝ :=
  (G.dist u v : ℝ)

theorem graphDistReal_nonneg (u v : V) : 0 ≤ graphDistReal G u v :=
  Nat.cast_nonneg _

theorem graphDistReal_eq_cast (u v : V) : graphDistReal G u v = (G.dist u v : ℝ) := rfl

theorem graphDistReal_self (u : V) : graphDistReal G u u = 0 := by
  simp [graphDistReal]

theorem graphDistReal_comm (u v : V) : graphDistReal G u v = graphDistReal G v u := by
  simp [graphDistReal, SimpleGraph.dist_comm]

theorem graphDistReal_triangle (hconn : G.Connected) (u v w : V) :
    graphDistReal G u w ≤ graphDistReal G u v + graphDistReal G v w := by
  unfold graphDistReal
  exact_mod_cast hconn.dist_triangle (u := u) (v := v) (w := w)

/-- Finite eccentricity `ecc(u) = max_{v ∈ V} d(u, v)` of a vertex `u` in `G`. -/
@[expose] noncomputable def eccentricity (u : V) : ℕ :=
  (G.eccent u).toNat

private theorem edist_ne_top_of_connected (hconn : G.Connected) (u v : V) : G.edist u v ≠ ⊤ :=
  SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn u v)

theorem eccent_ne_top_of_connected [Finite V] (hconn : G.Connected) (u : V) :
    G.eccent u ≠ ⊤ := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  rw [← hv]
  exact edist_ne_top_of_connected G hconn u v

theorem ediam_ne_top_of_connected [Finite V] (hconn : G.Connected) : G.ediam ≠ ⊤ := by
  have : Nonempty V := hconn.nonempty
  exact SimpleGraph.connected_iff_ediam_ne_top.mp hconn

theorem dist_le_eccentricity [Finite V] (hconn : G.Connected) (u v : V) :
    G.dist u v ≤ eccentricity G u :=
  ENat.toNat_le_toNat SimpleGraph.edist_le_eccent (eccent_ne_top_of_connected G hconn u)

theorem exists_dist_eq_eccentricity [Finite V] (hconn : G.Connected) (u : V) :
    ∃ v : V, G.dist u v = eccentricity G u := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  refine ⟨v, ?_⟩
  rw [eccentricity, ← hv, SimpleGraph.dist]

theorem eccentricity_le_iff [Finite V] (hconn : G.Connected) (u : V) (r : ℕ) :
    eccentricity G u ≤ r ↔ ∀ v : V, G.dist u v ≤ r := by
  constructor
  · intro h v
    exact (dist_le_eccentricity G hconn u v).trans h
  · intro h
    obtain ⟨v, hv⟩ := exists_dist_eq_eccentricity G hconn u
    rw [← hv]
    exact h v

theorem eccentricity_le_diam [Finite V] (hconn : G.Connected) (u : V) :
    eccentricity G u ≤ G.diam := by
  rw [eccentricity_le_iff G hconn]
  intro v
  exact SimpleGraph.dist_le_diam (ediam_ne_top_of_connected G hconn)

theorem diam_le_two_mul_eccentricity [Finite V] (hconn : G.Connected) (u : V) :
    G.diam ≤ 2 * eccentricity G u := by
  have h1 : G.ediam ≤ 2 * G.eccent u := SimpleGraph.ediam_le_two_mul_eccent u
  have hne : G.eccent u ≠ ⊤ := eccent_ne_top_of_connected G hconn u
  have h2ne : (2 : ℕ∞) * G.eccent u ≠ ⊤ :=
    (WithTop.mul_lt_top (ENat.natCast_lt_top 2) (lt_top_iff_ne_top.mpr hne)).ne
  have hto := ENat.toNat_le_toNat h1 h2ne
  rw [← SimpleGraph.diam, ENat.toNat_mul] at hto
  simpa [eccentricity] using hto

theorem dist_le_diam_of_connected [Finite V] (hconn : G.Connected) (u v : V) :
    G.dist u v ≤ G.diam :=
  SimpleGraph.dist_le_diam (ediam_ne_top_of_connected G hconn)

theorem diam_lt_card [Fintype V] (hconn : G.Connected) : G.diam < Fintype.card V := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist u v
  rw [← huv, ← hlen]
  exact hp.length_lt

end UnweightedMetric

/-! ### Weighted graphs and shortest-path distances -/

section WeightedMetric

/-- An undirected weighted graph: a `SimpleGraph V` equipped with symmetric nonnegative edge
weights. -/
@[ext] structure WeightedGraph (V : Type*) where
  /-- The underlying undirected simple graph. -/
  graph : SimpleGraph V
  /-- Edge weight function `weight u v`. -/
  weight : V → V → ℝ
  /-- All edge weights are nonnegative. -/
  weight_nonneg : ∀ u v, 0 ≤ weight u v
  /-- Edge weights are symmetric. -/
  weight_symm : ∀ u v, weight u v = weight v u

namespace WeightedGraph

variable {V : Type*} (W : WeightedGraph V)

/-- Total weight of a walk in `W.graph`. -/
@[expose] def walkWeight : ∀ {u v : V}, W.graph.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => W.weight u v + walkWeight p

@[simp] theorem walkWeight_nil (u : V) : W.walkWeight (.nil : W.graph.Walk u u) = 0 := rfl

@[simp] theorem walkWeight_cons {u v w : V} (h : W.graph.Adj u v) (p : W.graph.Walk v w) :
    W.walkWeight (.cons h p) = W.weight u v + W.walkWeight p := rfl

theorem walkWeight_nonneg {u v : V} (p : W.graph.Walk u v) : 0 ≤ W.walkWeight p := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (W.weight_nonneg _ _) ih

theorem walkWeight_append {u v w : V} (p : W.graph.Walk u v) (q : W.graph.Walk v w) :
    W.walkWeight (p.append q) = W.walkWeight p + W.walkWeight q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

theorem walkWeight_reverse {u v : V} (p : W.graph.Walk u v) :
    W.walkWeight p.reverse = W.walkWeight p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkWeight_append, ih]
    simp [W.weight_symm, add_comm]

theorem walkWeight_bypass_le {u v : V} [DecidableEq V] (p : W.graph.Walk u v) :
    W.walkWeight p.bypass ≤ W.walkWeight p := by
  induction p with
  | nil => simp [SimpleGraph.Walk.bypass]
  | @cons a b c hab p ih =>
    rw [SimpleGraph.Walk.bypass]
    split_ifs with hmem
    · have htake : W.walkWeight (p.bypass.dropUntil a hmem) ≤ W.walkWeight p.bypass := by
        have hspec := SimpleGraph.Walk.take_spec p.bypass hmem
        have hw := congrArg W.walkWeight hspec
        rw [walkWeight_append] at hw
        linarith [W.walkWeight_nonneg (p.bypass.takeUntil a hmem)]
      rw [walkWeight_cons]
      linarith [W.weight_nonneg a b]
    · simp only [walkWeight_cons]
      linarith

/-- Shortest-path distance in a weighted graph `W`, defined as the infimum of walk weights. -/
noncomputable def dist (u v : V) : ℝ :=
  sInf (Set.range (W.walkWeight : W.graph.Walk u v → ℝ))

theorem bddBelow_range_walkWeight (u v : V) :
    BddBelow (Set.range (W.walkWeight : W.graph.Walk u v → ℝ)) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact W.walkWeight_nonneg p⟩

theorem dist_le_walkWeight {u v : V} (p : W.graph.Walk u v) : W.dist u v ≤ W.walkWeight p :=
  csInf_le (W.bddBelow_range_walkWeight u v) ⟨p, rfl⟩

theorem dist_nonneg (u v : V) : 0 ≤ W.dist u v := by
  by_cases h : Nonempty (W.graph.Walk u v)
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact W.walkWeight_nonneg p)
  · have hEmpty : Set.range (W.walkWeight : W.graph.Walk u v → ℝ) = ∅ := by
      ext x
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro p
      exact (h ⟨p⟩).elim
    simp [dist, hEmpty]

theorem dist_self (u : V) : W.dist u u = 0 :=
  le_antisymm (W.dist_le_walkWeight .nil) (W.dist_nonneg u u)

theorem dist_comm (u v : V) : W.dist u v = W.dist v u := by
  have hrange : Set.range (W.walkWeight : W.graph.Walk u v → ℝ) =
      Set.range (W.walkWeight : W.graph.Walk v u → ℝ) := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.reverse, W.walkWeight_reverse p⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.reverse, W.walkWeight_reverse p⟩
  simp [dist, hrange]

theorem dist_triangle (hconn : W.graph.Connected) (u v w : V) :
    W.dist u w ≤ W.dist u v + W.dist v w := by
  have huv : (Set.range (W.walkWeight : W.graph.Walk u v → ℝ)).Nonempty := by
    obtain ⟨p⟩ := hconn u v
    exact ⟨W.walkWeight p, p, rfl⟩
  have hvw : (Set.range (W.walkWeight : W.graph.Walk v w → ℝ)).Nonempty := by
    obtain ⟨q⟩ := hconn v w
    exact ⟨W.walkWeight q, q, rfl⟩
  have h1 : ∀ x ∈ Set.range (W.walkWeight : W.graph.Walk u v → ℝ),
      W.dist u w - x ≤ W.dist v w := by
    rintro _ ⟨p, rfl⟩
    refine le_csInf hvw ?_
    rintro _ ⟨q, rfl⟩
    have hle := W.dist_le_walkWeight (p.append q)
    rw [W.walkWeight_append] at hle
    linarith
  have h2 : W.dist u w - W.dist v w ≤ W.dist u v := by
    refine le_csInf huv ?_
    intro x hx
    linarith [h1 x hx]
  linarith

/-- View an unweighted simple graph `G` as a weighted graph with unit edge weights. -/
@[expose] def ofSimpleGraph (G : SimpleGraph V) : WeightedGraph V where
  graph := G
  weight _ _ := 1
  weight_nonneg _ _ := zero_le_one
  weight_symm _ _ := rfl

theorem ofSimpleGraph_walkWeight (G : SimpleGraph V) {u v : V} (p : G.Walk u v) :
    (ofSimpleGraph G).walkWeight p = (p.length : ℝ) := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.length_nil, Nat.cast_zero]
    rfl
  | cons h p ih =>
    change (1 : ℝ) + (ofSimpleGraph G).walkWeight p = ((p.length + 1 : ℕ) : ℝ)
    rw [ih]
    push_cast
    ring

theorem ofSimpleGraph_dist_eq (G : SimpleGraph V) (hconn : G.Connected) (u v : V) :
    (ofSimpleGraph G).dist u v = graphDistReal G u v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  apply le_antisymm
  · calc (ofSimpleGraph G).dist u v
        ≤ (ofSimpleGraph G).walkWeight p := (ofSimpleGraph G).dist_le_walkWeight p
      _ = (p.length : ℝ) := ofSimpleGraph_walkWeight G p
      _ = graphDistReal G u v := by rw [hp, graphDistReal]
  · refine le_csInf ⟨(ofSimpleGraph G).walkWeight p, p, rfl⟩ ?_
    rintro _ ⟨q, rfl⟩
    change graphDistReal G u v ≤ (ofSimpleGraph G).walkWeight (q : G.Walk u v)
    rw [ofSimpleGraph_walkWeight G (q : G.Walk u v), graphDistReal]
    exact_mod_cast G.dist_le (q : G.Walk u v)

end WeightedGraph

end WeightedMetric

/-! ### The $k$-Center problem and bi-criteria approximation -/

section KCenterDefs

variable {V : Type*} [Fintype V] [Nonempty V]

/-- A set `S : Finset V` is a bi-criteria `(β, α)`-approximate solution to the `k`-center problem
for distance `d : V → V → ℝ` if `|S| ≤ β * k`, `S` achieves a finite radius `r`, and
`r ≤ α * rOpt` for the optimal `k`-center radius `rOpt`. -/
def IsKCenterSolution (d : V → V → ℝ) (k : ℕ) (β α : ℝ) (S : Finset V) : Prop :=
  (S.card : ℝ) ≤ β * k ∧
    ∃ r : ℝ, radius d S = (r : WithTop ℝ) ∧
      ∀ rOpt : ℝ, optRadius d k = (rOpt : WithTop ℝ) → r ≤ α * rOpt

theorem IsKCenterSolution.card_le {d : V → V → ℝ} {k : ℕ} {β α : ℝ} {S : Finset V}
    (h : IsKCenterSolution d k β α S) : (S.card : ℝ) ≤ β * k := h.1

theorem IsKCenterSolution.exists_radius {d : V → V → ℝ} {k : ℕ} {β α : ℝ} {S : Finset V}
    (h : IsKCenterSolution d k β α S) :
    ∃ r : ℝ, radius d S = (r : WithTop ℝ) ∧
      ∀ rOpt : ℝ, optRadius d k = (rOpt : WithTop ℝ) → r ≤ α * rOpt := h.2

theorem isKCenterSolution_nonempty {d : V → V → ℝ} {k : ℕ} {β α : ℝ} {S : Finset V}
    (h : IsKCenterSolution d k β α S) : S.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rcases h.2 with ⟨r, hr, _⟩
  rw [hne, radius_empty] at hr
  exact WithTop.top_ne_coe hr

theorem isKCenterSolution_mono_alpha {d : V → V → ℝ} {k : ℕ} {β α₁ α₂ : ℝ} {S : Finset V}
    (hnonneg : ∀ u v, 0 ≤ d u v) (h : IsKCenterSolution d k β α₁ S) (hα : α₁ ≤ α₂) :
    IsKCenterSolution d k β α₂ S := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨r, hr, hbound⟩
  refine ⟨r, hr, fun rOpt hrOpt => ?_⟩
  have hrOpt_nonneg : 0 ≤ rOpt := by
    obtain ⟨C, _, hC⟩ := exists_radius_eq_optRadius d k
    rw [hrOpt] at hC
    obtain ⟨v⟩ := ‹Nonempty V›
    have hle : centerDist d C v ≤ (rOpt : WithTop ℝ) := hC ▸ centerDist_le_radius v
    obtain ⟨c, _, hvc⟩ := centerDist_le_coe_iff.mp hle
    exact (hnonneg v c).trans hvc
  exact (hbound rOpt hrOpt).trans (mul_le_mul_of_nonneg_right hα hrOpt_nonneg)

theorem isKCenterSolution_of_radius_le {d : V → V → ℝ} {k : ℕ} {β α : ℝ} {S : Finset V}
    (hcard : (S.card : ℝ) ≤ β * k) (hS : S.Nonempty)
    (hbound : ∀ rOpt : ℝ, optRadius d k = (rOpt : WithTop ℝ) →
      radius d S ≤ ((α * rOpt : ℝ) : WithTop ℝ)) :
    IsKCenterSolution d k β α S := by
  have hlt : radius d S < ⊤ := radius_lt_top hS
  refine ⟨hcard, (radius d S).untop hlt.ne, (WithTop.coe_untop _ hlt.ne).symm, fun rOpt hrOpt => ?_⟩
  have hle := hbound rOpt hrOpt
  rw [← WithTop.coe_untop (radius d S) hlt.ne, WithTop.coe_le_coe] at hle
  exact hle

/-- Converting `ℕ`-valued `centerDist` to `ℝ`-valued `centerDist`. -/
theorem centerDist_graphDistReal {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    centerDist (graphDistReal G) S v = (centerDist G.dist S v).map Nat.cast := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [centerDist]
  · intro c s _ ih
    have hl : centerDist (graphDistReal G) (insert c s) v =
        min ((G.dist v c : ℝ) : WithTop ℝ) (centerDist (graphDistReal G) s v) := by
      simp [centerDist, graphDistReal]
    have hr : centerDist G.dist (insert c s) v =
        min ((G.dist v c : ℕ) : WithTop ℕ) (centerDist G.dist s v) := by
      simp [centerDist]
    rw [hl, hr, ih]
    cases h : centerDist G.dist s v with
    | top =>
      simp
    | coe m =>
      simp only [WithTop.map_coe, ← WithTop.coe_min]
      exact congrArg WithTop.some (Nat.cast_min (α := ℝ) (G.dist v c) m).symm

/-- Converting `ℕ`-valued `radius` to `ℝ`-valued `radius`. -/
theorem radius_graphDistReal (G : SimpleGraph V) (S : Finset V) :
    radius (graphDistReal G) S = (radius G.dist S).map Nat.cast := by
  have hmap : ∀ (s : Finset V) (hs : s.Nonempty),
      s.sup' hs (centerDist (graphDistReal G) S) =
        (s.sup' hs (centerDist G.dist S)).map Nat.cast := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simp [centerDist_graphDistReal]
    | cons a t hat ht ih =>
      rw [Finset.sup'_cons ht, Finset.sup'_cons ht, ih, centerDist_graphDistReal]
      cases h1 : centerDist G.dist S a with
      | top => simp
      | coe m₁ =>
        cases h2 : t.sup' ht (centerDist G.dist S) with
        | top => simp
        | coe m₂ =>
          simp only [WithTop.map_coe, ← WithTop.coe_max, WithTop.coe_eq_coe]
          exact (Nat.cast_max m₁ m₂).symm
  exact hmap Finset.univ Finset.univ_nonempty

/-- Converting `ℕ`-valued `optRadius` to `ℝ`-valued `optRadius`. -/
theorem optRadius_graphDistReal (G : SimpleGraph V) (k : ℕ) :
    optRadius (graphDistReal G) k = (optRadius G.dist k).map Nat.cast := by
  obtain ⟨S₁, hS₁card, hS₁eq⟩ := exists_radius_eq_optRadius (graphDistReal G) k
  obtain ⟨S₂, hS₂card, hS₂eq⟩ := exists_radius_eq_optRadius G.dist k
  apply le_antisymm
  · calc optRadius (graphDistReal G) k
        ≤ radius (graphDistReal G) S₂ := optRadius_le_radius hS₂card
      _ = (radius G.dist S₂).map Nat.cast := radius_graphDistReal G S₂
      _ = (optRadius G.dist k).map Nat.cast := by rw [hS₂eq]
  · rw [← hS₁eq, radius_graphDistReal]
    have hle : optRadius G.dist k ≤ radius G.dist S₁ := optRadius_le_radius hS₁card
    cases h1 : optRadius G.dist k with
    | top =>
      rw [h1] at hle
      have h2 : radius G.dist S₁ = ⊤ := top_unique hle
      simp [h2]
    | coe a =>
      cases h2 : radius G.dist S₁ with
      | top => simp
      | coe b =>
        rw [h1, h2, WithTop.coe_le_coe] at hle
        simp only [WithTop.map_coe, WithTop.coe_le_coe]
        exact_mod_cast hle

end KCenterDefs

section UniqueIds

variable {V : Type*}

/-- Unique node identifiers in `{1, ..., n}` (as assumed in the `LOCAL` model, Section 2.2). -/
def UniqueIdIn (n : ℕ) (id : V → ℕ) : Prop :=
  Function.Injective id ∧ ∀ v : V, 1 ≤ id v ∧ id v ≤ n

theorem UniqueIdIn.mk {n : ℕ} {id : V → ℕ} (hinj : Function.Injective id)
    (hbd : ∀ v : V, 1 ≤ id v ∧ id v ≤ n) : UniqueIdIn n id :=
  ⟨hinj, hbd⟩

theorem UniqueIdIn.injective {n : ℕ} {id : V → ℕ} (h : UniqueIdIn n id) :
    Function.Injective id := h.1

theorem UniqueIdIn.bounds {n : ℕ} {id : V → ℕ} (h : UniqueIdIn n id) (v : V) :
    1 ≤ id v ∧ id v ≤ n := h.2 v

/-- Unique node identifiers in `{1, ..., M}` (used for polynomial ID ranges in `CONGEST`). -/
def UniqueIdBound (M : ℕ) (id : V → ℕ) : Prop :=
  Function.Injective id ∧ ∀ v : V, 1 ≤ id v ∧ id v ≤ M

theorem UniqueIdBound.mk {M : ℕ} {id : V → ℕ} (hinj : Function.Injective id)
    (hbd : ∀ v : V, 1 ≤ id v ∧ id v ≤ M) : UniqueIdBound M id :=
  ⟨hinj, hbd⟩

theorem UniqueIdBound.injective {M : ℕ} {id : V → ℕ} (h : UniqueIdBound M id) :
    Function.Injective id := h.1

theorem UniqueIdBound.bounds {M : ℕ} {id : V → ℕ} (h : UniqueIdBound M id) (v : V) :
    1 ≤ id v ∧ id v ≤ M := h.2 v

/-- For a finite graph with `|V| = n`, a unique ID assignment in `{1, ..., n}` hits `1`. -/
theorem UniqueIdIn.exists_id_eq_one [Fintype V] [Nonempty V] {n : ℕ} {id : V → ℕ}
    (hcard : Fintype.card V = n) (hid : UniqueIdIn n id) : ∃ v : V, id v = 1 := by
  have hsub : Finset.univ.image id ⊆ Finset.Icc 1 n := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
    exact Finset.mem_Icc.mpr (hid.2 v)
  have hcards : (Finset.univ.image id).card = (Finset.Icc 1 n).card := by
    rw [Finset.card_image_of_injective _ hid.1, Finset.card_univ, hcard, Nat.card_Icc]
    omega
  have heq : Finset.univ.image id = Finset.Icc 1 n := Finset.eq_of_subset_of_card_le hsub hcards.ge
  have hpos : 1 ≤ n := by
    have : 0 < Fintype.card V := Fintype.card_pos
    omega
  have hmem : 1 ∈ Finset.univ.image id := heq ▸ Finset.mem_Icc.mpr ⟨le_rfl, hpos⟩
  rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
  exact ⟨v, hv⟩

/-- The set of vertices that mark themselves as centers (`out v = true`). -/
@[expose] def centerSet [Fintype V] (out : V → Bool) : Finset V :=
  Finset.univ.filter fun v => out v = true

theorem mem_centerSet [Fintype V] {out : V → Bool} {v : V} :
    v ∈ centerSet out ↔ out v = true := by
  simp [centerSet]

end UniqueIds

/-! ### Distributed models: `LOCAL`, `CONGEST`, and `CLIQUE` -/

section DistributedModels

/-- Centers output by a deterministic broadcast `LOCAL` protocol after `r` rounds. -/
@[expose] def broadcastCenters {V I S M : Type*} [Fintype V]
    (P : BroadcastProtocol I S M Bool) (G : SimpleGraph V) [G.LocallyFinite]
    (x : V → I) (r : ℕ) : Finset V :=
  centerSet (P.run G x r)

theorem mem_broadcastCenters {V I S M : Type*} [Fintype V]
    {P : BroadcastProtocol I S M Bool} {G : SimpleGraph V} [G.LocallyFinite]
    {x : V → I} {r : ℕ} {v : V} :
    v ∈ broadcastCenters P G x r ↔ P.run G x r v = true := by
  simp [broadcastCenters, mem_centerSet]

/-- Centers output by a deterministic port-numbered `LOCAL` protocol after `r` rounds. -/
@[expose] def portCenters {V I S M : Type*} [Fintype V]
    (P : PortProtocol I S M Bool) {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → I) (r : ℕ) : Finset V :=
  centerSet (P.run N x r)

theorem mem_portCenters {V I S M : Type*} [Fintype V]
    {P : PortProtocol I S M Bool} {G : SimpleGraph V} [G.LocallyFinite]
    {N : PortNumbering G} {x : V → I} {r : ℕ} {v : V} :
    v ∈ portCenters P N x r ↔ P.run N x r v = true := by
  simp [portCenters, mem_centerSet]

theorem broadcastCenters_eq_portCenters {V I S M : Type*} [Fintype V]
    (P : BroadcastProtocol I S M Bool) {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → I) (r : ℕ) :
    broadcastCenters P G x r = portCenters P.toPortProtocol N x r := by
  ext v
  simp [broadcastCenters, portCenters, centerSet]

/-- A deterministic `B`-bit `CONGEST` protocol is a `PortProtocol` whose messages are `B`-bit
strings (`Cslib.BitString B`). -/
abbrev CongestProtocol (I S : Type*) (B : ℕ) (O : Type*) : Type _ :=
  PortProtocol I S (BitString B) O

/-- A public-coin randomized `B`-bit `CONGEST` protocol: a distribution (`PMF`) over deterministic
`B`-bit `CONGEST` protocols. -/
abbrev RandCongestProtocol (I S : Type*) (B : ℕ) (O : Type*) : Type _ :=
  PMF (CongestProtocol I S B O)

/-- Error probability of a public-coin randomized `CONGEST` protocol on graph `(G, N)` with input
`x` after `r` rounds, with respect to a correctness predicate `Good` on global outputs. -/
noncomputable def RandCongestProtocol.errorProb {V I S O : Type*} {B : ℕ}
    (μ : RandCongestProtocol I S B O) {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → I) (r : ℕ) (Good : (V → O) → Prop) : ℝ :=
  (μ.toOuterMeasure {P | ¬Good (P.run N x r)}).toReal

/-- A deterministic `CONGEST` protocol that satisfies `Good` has error probability `0` when viewed
as a point-mass (`PMF.pure`) public-coin randomized protocol. -/
theorem RandCongestProtocol.errorProb_pure_of_good {V I S O : Type*} {B : ℕ}
    (P : CongestProtocol I S B O) {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → I) (r : ℕ) {Good : (V → O) → Prop}
    (hgood : Good (P.run N x r)) :
    RandCongestProtocol.errorProb (PMF.pure P) N x r Good = 0 := by
  unfold RandCongestProtocol.errorProb
  have hmem : P ∉ {Q : CongestProtocol I S B O | ¬Good (Q.run N x r)} := by
    simp [hgood]
  have hzero : (PMF.pure P).toOuterMeasure {Q | ¬Good (Q.run N x r)} = 0 := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_eq_zero_iff.mpr fun Q => ?_
    by_cases hQ : Q = P
    · subst hQ; simp [hmem]
    · simp [PMF.pure_apply, hQ]
  simp [hzero]

/-- If a deterministic map `f` turns every `CONGEST` protocol succeeding on `(G, N, x)` into an
object satisfying `Good₂`, then the failure probability of `μ.map f` on `Good₂` is at most
`μ.errorProb N x r Good₁`. -/
theorem RandCongestProtocol.toOuterMeasure_map_le_errorProb {V I S O α : Type*} {B : ℕ}
    (μ : RandCongestProtocol I S B O) {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → I) (r : ℕ)
    {Good₁ : (V → O) → Prop} {Good₂ : α → Prop} (f : CongestProtocol I S B O → α)
    (himp : ∀ P : CongestProtocol I S B O, Good₁ (P.run N x r) → Good₂ (f P)) :
    ((μ.map f).toOuterMeasure {a | ¬Good₂ a}).toReal ≤
      RandCongestProtocol.errorProb μ N x r Good₁ := by
  unfold RandCongestProtocol.errorProb
  rw [PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  exact μ.toOuterMeasure.mono fun P hP hgood => hP (himp P hgood)

/-- A private-coin randomized `B`-bit `CONGEST` protocol where each vertex receives `a` uniform
private random bits alongside its input `I`. -/
abbrev PrivateRandCongestProtocol (a : ℕ) (I S : Type*) (B : ℕ) (O : Type*) : Type _ :=
  CongestProtocol (I × BitString a) S B O

/-- Fix the private random coins `ρ : V → BitString a` on a vertex set `V` in a private-coin
`CONGEST` protocol (returning a deterministic `CONGEST` protocol on a graph where inputs `x`
injectively identify vertices). -/
noncomputable def PrivateRandCongestProtocol.toPublicCoin {V I S O : Type*} [Fintype V]
    {a B : ℕ} (P : PrivateRandCongestProtocol a I S B O) (x : V → I) :
    RandCongestProtocol I S B O := by
  classical
  let inv : I → Option V := fun i =>
    if h : ∃ v, x v = i then some h.choose else none
  let fix : (V → BitString a) → CongestProtocol I S B O := fun ρ =>
    { init := fun d i =>
        match inv i with
        | some v => P.init d (i, ρ v)
        | none => P.init d (i, fun _ => false)
      send := P.send
      recv := P.recv
      output := P.output }
  exact (Cslib.Probability.PMF.uniformOfFintype (V → BitString a)).map fix

/-- Error probability of a private-coin randomized `CONGEST` protocol on `(G, N, x)`. -/
noncomputable def PrivateRandCongestProtocol.errorProb {V I S O : Type*} [Fintype V]
    {a B : ℕ} (P : PrivateRandCongestProtocol a I S B O) {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → I) (r : ℕ) (Good : (V → O) → Prop) : ℝ := by
  classical
  exact ((Cslib.Probability.PMF.uniformOfFintype (V → BitString a)).toOuterMeasure
    {ρ | ¬Good (P.run N (fun v => (x v, ρ v)) r)}).toReal

theorem PrivateRandCongestProtocol.errorProb_toPublicCoin {V I S O : Type*} [Fintype V]
    {a B : ℕ} (P : PrivateRandCongestProtocol a I S B O) {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → I) (hx : Function.Injective x) (r : ℕ)
    (Good : (V → O) → Prop) :
    (P.toPublicCoin x).errorProb N x r Good = P.errorProb N x r Good := by
  classical
  have hrun : ∀ ρ : V → BitString a,
      ({ init := fun d i =>
          match (if h : ∃ v, x v = i then some h.choose else none) with
          | some v => P.init d (i, ρ v)
          | none => P.init d (i, fun _ => false)
         send := P.send
         recv := P.recv
         output := P.output } : CongestProtocol I S B O).run N x r =
        P.run N (fun v => (x v, ρ v)) r := by
    intro ρ
    let Q : CongestProtocol I S B O :=
      { init := fun d i =>
          match (if h : ∃ v, x v = i then some h.choose else none) with
          | some v => P.init d (i, ρ v)
          | none => P.init d (i, fun _ => false)
        send := P.send
        recv := P.recv
        output := P.output }
    have hst : ∀ t u, Q.state N x t u = P.state N (fun v => (x v, ρ v)) t u := by
      intro t
      induction t with
      | zero =>
        intro u
        simp only [PortProtocol.state_zero, Q]
        have hex : ∃ v, x v = x u := ⟨u, rfl⟩
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        have hch : hex.choose = u := hx hex.choose_spec
        rw [hch]
      | succ t ih =>
        intro u
        rw [PortProtocol.state_succ, PortProtocol.state_succ]
        change P.recv t (G.degree u) (Q.state N x t u) _ =
          P.recv t (G.degree u) (P.state N (fun v => (x v, ρ v)) t u) _
        rw [ih u]
        congr 1
        funext i
        dsimp only
        rw [ih _]
    funext u
    exact congrArg P.output (hst r u)
  simp only [RandCongestProtocol.errorProb, PrivateRandCongestProtocol.toPublicCoin,
    PrivateRandCongestProtocol.errorProb]
  rw [PMF.toOuterMeasure_map_apply]
  refine congrArg ENNReal.toReal (congrArg _ ?_)
  ext ρ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hrun ρ]

/-- A deterministic synchronous `B`-bit `CLIQUE` (congested clique) protocol on `n` vertices
`Fin n`: in every round, each node `u : Fin n` sends an individual `B`-bit message to every node
`v : Fin n` and updates its local state from all `n` received messages. -/
@[ext] structure CliqueProtocol (n : ℕ) (I S : Type*) (B : ℕ) (O : Type*) where
  /-- Initial local state of node `u` from its local input `I`. -/
  init : Fin n → I → S
  /-- Message sent in round `r` by node `u` in state `s` to node `v`. -/
  send : ℕ → Fin n → S → Fin n → BitString B
  /-- State update after round `r` at node `u` from own state and messages received from all
  nodes `v : Fin n`. -/
  recv : ℕ → Fin n → S → (Fin n → BitString B) → S
  /-- Local output of node `u` from its state. -/
  output : Fin n → S → O

namespace CliqueProtocol

variable {n B : ℕ} {I S O : Type*}

/-- Local state of node `u` after `r` synchronous rounds of `P` on inputs `x`. -/
@[expose] def state (P : CliqueProtocol n I S B O) (x : Fin n → I) : ℕ → Fin n → S
  | 0, u => P.init u (x u)
  | r + 1, u => P.recv r u (state P x r u) fun v => P.send r v (state P x r v) u

/-- Local output of node `u` after `r` synchronous rounds of `P` on inputs `x`. -/
@[expose] def run (P : CliqueProtocol n I S B O) (x : Fin n → I) (r : ℕ) (u : Fin n) : O :=
  P.output u (P.state x r u)

@[simp] theorem state_zero (P : CliqueProtocol n I S B O) (x : Fin n → I) (u : Fin n) :
    P.state x 0 u = P.init u (x u) := rfl

theorem state_succ (P : CliqueProtocol n I S B O) (x : Fin n → I) (r : ℕ) (u : Fin n) :
    P.state x (r + 1) u = P.recv r u (P.state x r u) fun v => P.send r v (P.state x r v) u := rfl

theorem run_eq_output (P : CliqueProtocol n I S B O) (x : Fin n → I) (r : ℕ) (u : Fin n) :
    P.run x r u = P.output u (P.state x r u) := rfl

/-- Sequential composition of two `B`-bit `CLIQUE` protocols: run `P₁` for `t` rounds, then run
`P₂` on the round-`t` outputs of `P₁` without increasing message width `B`. -/
@[expose] def seq {S₁ O₁ S₂ O₂ : Type*} (P₁ : CliqueProtocol n I S₁ B O₁) (t : ℕ)
    (P₂ : CliqueProtocol n O₁ S₂ B O₂) : CliqueProtocol n I (S₁ × S₂) B O₂ where
  init u inp :=
    let s₁ := P₁.init u inp
    (s₁, P₂.init u (P₁.output u s₁))
  send r u p v :=
    if r < t then P₁.send r u p.1 v else P₂.send (r - t) u p.2 v
  recv r u p msgs :=
    if r < t then
      let s₁' := P₁.recv r u p.1 msgs
      (s₁', P₂.init u (P₁.output u s₁'))
    else
      (p.1, P₂.recv (r - t) u p.2 msgs)
  output u p := P₂.output u p.2

private theorem seq_state_le {S₁ O₁ S₂ O₂ : Type*} (P₁ : CliqueProtocol n I S₁ B O₁) (t : ℕ)
    (P₂ : CliqueProtocol n O₁ S₂ B O₂) (x : Fin n → I) {s : ℕ} (hs : s ≤ t) (u : Fin n) :
    (P₁.seq t P₂).state x s u = (P₁.state x s u, P₂.init u (P₁.output u (P₁.state x s u))) := by
  induction s generalizing u with
  | zero => rfl
  | succ s ih =>
    have hlt : s < t := by omega
    rw [state_succ, ih (by omega) u]
    change (if s < t then
      let s₁' := P₁.recv s u (P₁.state x s u) fun v =>
        (P₁.seq t P₂).send s v ((P₁.seq t P₂).state x s v) u
      (s₁', P₂.init u (P₁.output u s₁'))
    else _) = _
    have hmsg : (fun v => (P₁.seq t P₂).send s v ((P₁.seq t P₂).state x s v) u) =
        fun v => P₁.send s v (P₁.state x s v) u := by
      funext v
      rw [ih (by omega) v]
      simp [seq, hlt]
    simp only [hlt, ↓reduceIte, hmsg, ← state_succ]

/-- Running `P₁.seq t P₂` for `t + r` rounds produces the same outputs as running `P₂` for `r`
rounds on `P₁.run x t`. -/
theorem seq_run {S₁ O₁ S₂ O₂ : Type*} (P₁ : CliqueProtocol n I S₁ B O₁) (t : ℕ)
    (P₂ : CliqueProtocol n O₁ S₂ B O₂) (x : Fin n → I) (r : ℕ) (u : Fin n) :
    (P₁.seq t P₂).run x (t + r) u = P₂.run (P₁.run x t) r u := by
  suffices h : ∀ v, (P₁.seq t P₂).state x (t + r) v =
      (P₁.state x t v, P₂.state (P₁.run x t) r v) from by
    change P₂.output u ((P₁.seq t P₂).state x (t + r) u).2 = P₂.output u (P₂.state (P₁.run x t) r u)
    rw [h u]
  induction r with
  | zero =>
    intro v
    rw [Nat.add_zero, seq_state_le P₁ t P₂ x le_rfl v]
    rfl
  | succ r ih =>
    intro v
    have hlt : ¬ t + r < t := by omega
    rw [← Nat.add_assoc, state_succ, ih v]
    change (if t + r < t then _ else
      (P₁.state x t v, P₂.recv (t + r - t) v (P₂.state (P₁.run x t) r v) fun w =>
        (P₁.seq t P₂).send (t + r) w ((P₁.seq t P₂).state x (t + r) w) v)) = _
    have hmsg : (fun w => (P₁.seq t P₂).send (t + r) w ((P₁.seq t P₂).state x (t + r) w) v) =
        fun w => P₂.send r w (P₂.state (P₁.run x t) r w) v := by
      funext w
      rw [ih w]
      simp [seq, hlt]
    simp only [hlt, ↓reduceIte, Nat.add_sub_cancel_left, hmsg, ← state_succ]

/-- Widen the message bandwidth of a `CliqueProtocol` from `B₁` to `B₂` (when `B₁ ≤ B₂`) via
`BitString.zeroExtend`. -/
@[expose] def widenBits {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) (P : CliqueProtocol n I S B₁ O) :
    CliqueProtocol n I S B₂ O where
  init := P.init
  send r u s v := BitString.zeroExtend (P.send r u s v)
  recv r u s msgs := P.recv r u s fun v => fun i => msgs v ⟨i.1, Nat.lt_of_lt_of_le i.2 hB⟩
  output := P.output

theorem widenBits_run {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) (P : CliqueProtocol n I S B₁ O)
    (x : Fin n → I) (r : ℕ) (u : Fin n) :
    (P.widenBits hB).run x r u = P.run x r u := by
  suffices h : ∀ v, (P.widenBits hB).state x r v = P.state x r v from
    congrArg (P.output u) (h u)
  induction r with
  | zero => intro v; rfl
  | succ r ih =>
    intro v
    rw [state_succ, state_succ]
    change P.recv r v ((P.widenBits hB).state x r v) _ = P.recv r v (P.state x r v) _
    rw [ih v]
    congr 1
    funext w
    funext i
    change BitString.zeroExtend (P.send r w ((P.widenBits hB).state x r w) v)
      ⟨i.1, Nat.lt_of_lt_of_le i.2 hB⟩ = P.send r w (P.state x r w) v i
    rw [ih w]
    simp [BitString.zeroExtend, i.2]

end CliqueProtocol

/-- A public-coin randomized `B`-bit `CLIQUE` protocol: a `PMF` over deterministic `CLIQUE`
protocols. -/
abbrev RandCliqueProtocol (n : ℕ) (I S : Type*) (B : ℕ) (O : Type*) : Type _ :=
  PMF (CliqueProtocol n I S B O)

/-- Error probability of a randomized `CLIQUE` protocol on inputs `x` after `r` rounds. -/
noncomputable def RandCliqueProtocol.errorProb {n B : ℕ} {I S O : Type*}
    (μ : RandCliqueProtocol n I S B O) (x : Fin n → I) (r : ℕ)
    (Good : (Fin n → O) → Prop) : ℝ :=
  (μ.toOuterMeasure {P | ¬Good (P.run x r)}).toReal

/-- Sequential composition of a randomized Phase-1 `CLIQUE` protocol with a deterministic Phase-2
`CLIQUE` protocol. -/
noncomputable def RandCliqueProtocol.seqDet {n B : ℕ} {I S₁ O₁ S₂ O₂ : Type*}
    (μ : RandCliqueProtocol n I S₁ B O₁) (t : ℕ)
    (P₂ : CliqueProtocol n O₁ S₂ B O₂) : RandCliqueProtocol n I (S₁ × S₂) B O₂ :=
  μ.map fun P₁ => P₁.seq t P₂

theorem RandCliqueProtocol.errorProb_seqDet_le {n B : ℕ} {I S₁ O₁ S₂ O₂ : Type*}
    (μ : RandCliqueProtocol n I S₁ B O₁) (t r : ℕ)
    (P₂ : CliqueProtocol n O₁ S₂ B O₂) (x : Fin n → I)
    {Good₁ : (Fin n → O₁) → Prop} {Good₂ : (Fin n → O₂) → Prop}
    (himp : ∀ out₁, Good₁ out₁ → Good₂ (P₂.run out₁ r)) :
    (μ.seqDet t P₂).errorProb x (t + r) Good₂ ≤ μ.errorProb x t Good₁ := by
  unfold errorProb seqDet
  rw [PMF.toOuterMeasure_map_apply]
  have hsub :
      (fun P₁ : CliqueProtocol n I S₁ B O₁ => P₁.seq t P₂) ⁻¹'
        {P | ¬Good₂ (P.run x (t + r))} ⊆
      {P₁ | ¬Good₁ (P₁.run x t)} := by
    intro P₁ hP₁ hgood₁
    apply hP₁
    have heq : (P₁.seq t P₂).run x (t + r) = P₂.run (P₁.run x t) r :=
      funext fun u => P₁.seq_run t P₂ x r u
    rw [heq]
    exact himp _ hgood₁
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (μ.toOuterMeasure.mono hsub)

/-- Widening the bit width of a randomized `CLIQUE` protocol leaves its error probability
unchanged. -/
theorem RandCliqueProtocol.errorProb_map_widenBits {n B₁ B₂ : ℕ} {I S O : Type*}
    (hB : B₁ ≤ B₂) (μ : RandCliqueProtocol n I S B₁ O) (x : Fin n → I) (r : ℕ)
    (Good : (Fin n → O) → Prop) :
    RandCliqueProtocol.errorProb (μ.map (CliqueProtocol.widenBits hB)) x r Good =
      RandCliqueProtocol.errorProb μ x r Good := by
  unfold RandCliqueProtocol.errorProb
  rw [PMF.toOuterMeasure_map_apply]
  congr 1
  congr 1
  ext P₁
  have hw : (P₁.widenBits hB).run x r = P₁.run x r :=
    funext fun u => P₁.widenBits_run hB x r u
  simp [hw]

end DistributedModels

end Papers.arxiv_2407_18031
