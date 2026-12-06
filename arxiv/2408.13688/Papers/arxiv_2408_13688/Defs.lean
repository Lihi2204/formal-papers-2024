module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Chou, "Finding the Center and
   Centroid of a Graph with Multiple Sources", arXiv:2408.13688,
   https://arxiv.org/abs/2408.13688. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Dijkstra.ListInstance
public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup

/-!
# Weighted Directed Graphs, Multi-Source Center, and Multi-Source Centroid

This module defines the graph-theoretic carriers and optimization objectives of Matthew Chou,
*"Finding the Center and Centroid of a Graph with Multiple Sources"* (`arXiv:2408.13688`),
Sections 2.1, 4.1, and 4.2, over an arbitrary ordered commutative monoid `W` of edge weights
(covering `ℕ`, `ℚ≥0`, `ℝ≥0`, `ℚ`, `ℝ`).

We connect the `ℕ`-weight specialization directly to `Cslib.Algorithms.Dijkstra.Instance` and
`Cslib.Algorithms.Dijkstra.ListInstance` from `CslibFrontier`, and connect the unweighted
all-source specialization to `SimpleGraph.eccent`, `SimpleGraph.radius`, and `SimpleGraph.center`
from `Mathlib`.

## Main definitions

* `Papers.arxiv_2408_13688.WeightedDigraph`: a finite weighted directed graph on `Fin n` with
  edge weights in `Option W`.
* `Papers.arxiv_2408_13688.WeightedDigraph.dist`: shortest-path distance in `WithTop W`.
* `Papers.arxiv_2408_13688.WeightedDigraph.DijkstraInv`: single-source Dijkstra invariant for
  general nonnegative weight monoids `W`.
* `Papers.arxiv_2408_13688.WeightedDigraph.sourceEccent`,
  `Papers.arxiv_2408_13688.WeightedDigraph.sourceRadius`,
  `Papers.arxiv_2408_13688.WeightedDigraph.sourceCenter`: the `S`-source eccentricity, radius,
  and center (Eq. (1), `main.tex:173`).
* `Papers.arxiv_2408_13688.WeightedDigraph.sourceDistSum`,
  `Papers.arxiv_2408_13688.WeightedDigraph.minSourceDistSum`,
  `Papers.arxiv_2408_13688.WeightedDigraph.sourceCentroid`: the `S`-source distance sum,
  minimum distance sum, and centroid (Eq. (2), `main.tex:351`).
* `Papers.arxiv_2408_13688.WeightedDigraph.indexedEccent`,
  `Papers.arxiv_2408_13688.WeightedDigraph.indexedDistSum`: indexed-source counterparts for
  `sources : Fin k → Fin n`.

## Main results

* `Papers.arxiv_2408_13688.WeightedDigraph.dist_symm`: symmetry of shortest-path distance on
  undirected (symmetric) weighted graphs.
* `Papers.arxiv_2408_13688.WeightedDigraph.dist_reverse`: shortest-path distance in the
  reversed digraph equals reversed shortest-path distance.
* `Papers.arxiv_2408_13688.WeightedDigraph.sourceCenter_ofSimpleGraph_univ`: when `S = univ`
  on a unit-weight undirected graph, `sourceCenter` agrees with Mathlib's `SimpleGraph.center`.
* `Papers.arxiv_2408_13688.WeightedDigraph.sourceCenter_nonempty`,
  `Papers.arxiv_2408_13688.WeightedDigraph.sourceCentroid_nonempty`: existence of optimal
  centers and centroids on any nonempty finite graph.
-/

public section

namespace Papers.arxiv_2408_13688

open Cslib.Algorithms.Dijkstra

/-- Interpret `Option W` as `WithTop W` (`none ↦ ⊤`, `some w ↦ w`). -/
@[expose] def toWithTop {W : Type*} : Option W → WithTop W
  | none => ⊤
  | some w => (w : WithTop W)

@[simp] theorem toWithTop_none {W : Type*} : (toWithTop (none : Option W)) = ⊤ := rfl

@[simp] theorem toWithTop_some {W : Type*} (w : W) : toWithTop (some w) = (w : WithTop W) := rfl

theorem toWithTop_ne_top_iff_isSome {W : Type*} (a : Option W) :
    toWithTop a ≠ ⊤ ↔ a.isSome := by
  cases a <;> simp [toWithTop]

/-- A finite weighted directed graph on `Fin n` with edge weights in `W`.
An entry `weight u v = some c` represents a directed edge `u → v` of weight `c`, and `none`
represents the absence of an edge. -/
@[ext]
structure WeightedDigraph (n : ℕ) (W : Type*) where
  /-- The edge-weight matrix (`some c` for an edge of weight `c`, `none` for no edge). -/
  weight : Fin n → Fin n → Option W

namespace WeightedDigraph

variable {n : ℕ} {W : Type*}

/-- The reversed (transpose) weighted digraph obtained by reversing every directed edge. -/
@[expose] def reverse (G : WeightedDigraph n W) : WeightedDigraph n W where
  weight u v := G.weight v u

/-- A weighted digraph is symmetric (represents an undirected graph) if every edge `u → v` has the
same weight as `v → u`. -/
def IsSymmetric (G : WeightedDigraph n W) : Prop :=
  ∀ u v : Fin n, G.weight u v = G.weight v u

/-- Characterization of `IsSymmetric`. -/
theorem isSymmetric_iff (G : WeightedDigraph n W) :
    G.IsSymmetric ↔ ∀ u v : Fin n, G.weight u v = G.weight v u :=
  Iff.rfl

/-- A weighted digraph has nonnegative edge weights. -/
def HasNonnegWeights [Zero W] [LE W] (G : WeightedDigraph n W) : Prop :=
  ∀ u v : Fin n, ∀ c : W, G.weight u v = some c → 0 ≤ c

/-- Characterization of `HasNonnegWeights`. -/
theorem hasNonnegWeights_iff [Zero W] [LE W] (G : WeightedDigraph n W) :
    G.HasNonnegWeights ↔ ∀ u v : Fin n, ∀ c : W, G.weight u v = some c → 0 ≤ c :=
  Iff.rfl

/-- A weighted digraph has strictly positive edge weights (the standing assumption of
`main.tex:167`). -/
def HasPosWeights [Zero W] [LT W] (G : WeightedDigraph n W) : Prop :=
  ∀ u v : Fin n, ∀ c : W, G.weight u v = some c → 0 < c

/-- Characterization of `HasPosWeights`. -/
theorem hasPosWeights_iff [Zero W] [LT W] (G : WeightedDigraph n W) :
    G.HasPosWeights ↔ ∀ u v : Fin n, ∀ c : W, G.weight u v = some c → 0 < c :=
  Iff.rfl

/-- Strictly positive edge weights are nonnegative. -/
theorem HasPosWeights.hasNonnegWeights [Zero W] [Preorder W] {G : WeightedDigraph n W}
    (h : G.HasPosWeights) : G.HasNonnegWeights :=
  fun u v c hc ↦ le_of_lt (h u v c hc)

/-- Any `ℕ`-weighted digraph automatically has nonnegative edge weights. -/
theorem hasNonnegWeights_nat (G : WeightedDigraph n ℕ) : G.HasNonnegWeights :=
  fun _ _ _ _ ↦ Nat.zero_le _

/-- Any digraph with weights in a canonically ordered additive monoid (e.g. `ℕ`, `NNReal`, `NNRat`)
has nonnegative edge weights. -/
theorem hasNonnegWeights_of_zero_le [AddCommMonoid W] [PartialOrder W] [CanonicallyOrderedAdd W]
    (G : WeightedDigraph n W) : G.HasNonnegWeights :=
  fun _ _ _ _ ↦ zero_le

/-- Reversing edges preserves `HasNonnegWeights`. -/
theorem HasNonnegWeights.reverse [Zero W] [LE W] {G : WeightedDigraph n W}
    (h : G.HasNonnegWeights) : G.reverse.HasNonnegWeights :=
  fun u v c hc ↦ h v u c hc

/-! ### Walks and Shortest-Path Distance -/

section WalkDist

variable [AddCommMonoid W]

/-- Total weight of the walk starting at `u` and visiting the vertices of `l` in order, with `⊤`
when any edge is absent (`none`). -/
@[expose] def walkWeight (G : WeightedDigraph n W) (u : Fin n) : List (Fin n) → WithTop W
  | [] => 0
  | v :: l => toWithTop (G.weight u v) + G.walkWeight v l

@[simp] theorem walkWeight_nil (G : WeightedDigraph n W) (u : Fin n) :
    G.walkWeight u [] = 0 := rfl

@[simp] theorem walkWeight_cons (G : WeightedDigraph n W) (u v : Fin n) (l : List (Fin n)) :
    G.walkWeight u (v :: l) = toWithTop (G.weight u v) + G.walkWeight v l := rfl

private theorem getLastD_append {α : Type*} (x : α) (l₁ l₂ : List α) :
    (l₁ ++ l₂).getLastD x = l₂.getLastD (l₁.getLastD x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ =>
      simp only [List.cons_append, List.getLastD_cons] at ih ⊢
      exact ih a

theorem walkWeight_append (G : WeightedDigraph n W) :
    ∀ (u : Fin n) (l₁ l₂ : List (Fin n)),
      G.walkWeight u (l₁ ++ l₂) = G.walkWeight u l₁ + G.walkWeight (l₁.getLastD u) l₂
  | u, [], l₂ => by simp [walkWeight]
  | u, v :: l₁, l₂ => by
    simp only [List.cons_append, walkWeight, List.getLastD_cons]
    rw [walkWeight_append G v l₁ l₂, add_assoc]

private def revWalk (u : Fin n) : List (Fin n) → List (Fin n)
  | [] => []
  | v :: l => revWalk v l ++ [u]

private theorem revWalk_length (u : Fin n) (l : List (Fin n)) :
    (revWalk u l).length = l.length := by
  induction l generalizing u with
  | nil => rfl
  | cons v l ih => simp [revWalk, ih]

private theorem revWalk_getLastD (u : Fin n) (l : List (Fin n)) :
    (revWalk u l).getLastD (l.getLastD u) = u := by
  induction l generalizing u with
  | nil => rfl
  | cons v l ih =>
    simp only [revWalk, List.getLastD_cons, getLastD_append]
    rfl

private theorem walkWeight_revWalk (G : WeightedDigraph n W) :
    ∀ (u : Fin n) (l : List (Fin n)),
      G.reverse.walkWeight (l.getLastD u) (revWalk u l) = G.walkWeight u l
  | _, [] => rfl
  | u, v :: l => by
    simp only [revWalk, List.getLastD_cons, walkWeight_append, walkWeight, add_zero]
    rw [revWalk_getLastD]
    have ih : G.reverse.walkWeight (l.getLastD v) (revWalk v l) = G.walkWeight v l :=
      walkWeight_revWalk G v l
    change G.reverse.walkWeight (l.getLastD v) (revWalk v l) + toWithTop (G.weight u v) =
      toWithTop (G.weight u v) + G.walkWeight v l
    rw [ih, add_comm]

variable [LinearOrder W]

private theorem walkWeight_nonneg {G : WeightedDigraph n W} [IsOrderedAddMonoid W]
    (hnn : G.HasNonnegWeights) :
    ∀ (u : Fin n) (l : List (Fin n)), 0 ≤ G.walkWeight u l
  | _, [] => le_rfl
  | u, v :: l => by
    have hw : 0 ≤ toWithTop (G.weight u v) := by
      cases h : G.weight u v with
      | none => exact le_top
      | some c => exact WithTop.coe_le_coe.mpr (hnn u v c h)
    exact add_nonneg hw (walkWeight_nonneg hnn v l)

private theorem exists_split_of_not_nodup {α : Type*} :
    ∀ (u : α) (l : List α), ¬ (u :: l).Nodup →
      ∃ (x : α) (p c s : List α), l = p ++ c ++ s ∧ p.getLastD u = x ∧ c ≠ [] ∧
        c.getLastD x = x
  | u, [], h => by simp at h
  | u, v :: l, h => by
    classical
    rw [List.nodup_cons] at h
    by_cases hu : u ∈ v :: l
    · obtain ⟨c', s, hcs⟩ := List.mem_iff_append.mp hu
      refine ⟨u, [], c' ++ [u], s, by simp [hcs], rfl, by simp, ?_⟩
      rw [getLastD_append]; simp
    · have h' : ¬ (v :: l).Nodup := fun hnd ↦ h ⟨hu, hnd⟩
      obtain ⟨x, p, c, s, hl, hp, hc, hcu⟩ := exists_split_of_not_nodup v l h'
      refine ⟨x, v :: p, c, s, by simp [hl], ?_, hc, hcu⟩
      simpa only [List.getLastD_cons] using hp

private theorem exists_nodup_walk [IsOrderedAddMonoid W] {G : WeightedDigraph n W}
    (hnn : G.HasNonnegWeights) (u : Fin n) (l : List (Fin n)) :
    ∃ l' : List (Fin n), (u :: l').Nodup ∧ l'.getLastD u = l.getLastD u ∧
      G.walkWeight u l' ≤ G.walkWeight u l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind m ih =>
    by_cases hnd : (u :: l).Nodup
    · exact ⟨l, hnd, rfl, le_rfl⟩
    · obtain ⟨x, p, c, s, rfl, hp, hc, hcu⟩ := exists_split_of_not_nodup u l hnd
      have hlen : (p ++ s).length < (p ++ c ++ s).length := by
        simp [List.length_pos_of_ne_nil hc]
      obtain ⟨l', hnd', hlast', hwt'⟩ := ih (p ++ s).length (hn ▸ hlen) (p ++ s) rfl
      refine ⟨l', hnd', ?_, ?_⟩
      · rw [hlast', getLastD_append, getLastD_append, getLastD_append, hp, hcu]
      · refine hwt'.trans ?_
        rw [walkWeight_append, walkWeight_append, walkWeight_append]
        simp only [hp, getLastD_append, hcu]
        rw [add_assoc]
        exact add_le_add le_rfl (le_add_of_nonneg_left (walkWeight_nonneg hnn x c))

/-- The shortest-path distance from `u` to `v` in `G` (`WithTop W`), defined as the infimum of
`walkWeight` over all walks of fewer than `n` edges from `u` to `v` (and `⊤` when unreachable). -/
def dist (G : WeightedDigraph n W) (u v : Fin n) : WithTop W :=
  Finset.univ.inf fun
      (x : Σ m : Fin n, {p : Fin m.1 → Fin n // (List.ofFn p).getLastD u = v}) ↦
    G.walkWeight u (List.ofFn x.2.1)

/-- `G.dist u v` bounds the weight of any walk of length `< n` from `u` to `v`. -/
theorem dist_le_walkWeight_of_lt (G : WeightedDigraph n W) {u v : Fin n} {l : List (Fin n)}
    (hlen : l.length < n) (hl : l.getLastD u = v) :
    G.dist u v ≤ G.walkWeight u l := by
  let m : Fin n := ⟨l.length, hlen⟩
  let p : Fin m.1 → Fin n := fun i ↦ l[i]
  have hp : List.ofFn p = l := List.ofFn_getElem
  have hlast : (List.ofFn p).getLastD u = v := by rw [hp]; exact hl
  have hin : (⟨m, ⟨p, hlast⟩⟩ :
      Σ m : Fin n, {p : Fin m.1 → Fin n // (List.ofFn p).getLastD u = v}) ∈ Finset.univ :=
    Finset.mem_univ _
  rw [dist]
  have hle := Finset.inf_le (f := fun
      (x : Σ m : Fin n, {p : Fin m.1 → Fin n // (List.ofFn p).getLastD u = v}) ↦
    G.walkWeight u (List.ofFn x.2.1)) hin
  simpa [hp] using hle

/-- Lower bound characterization for `G.dist u v`. -/
theorem le_dist_iff (G : WeightedDigraph n W) (u v : Fin n) (d : WithTop W) :
    d ≤ G.dist u v ↔
      ∀ l : List (Fin n), l.length < n → l.getLastD u = v → d ≤ G.walkWeight u l := by
  constructor
  · intro hd l hlen hl
    exact hd.trans (G.dist_le_walkWeight_of_lt hlen hl)
  · intro h
    rw [dist]
    refine Finset.le_inf fun x _ ↦ h (List.ofFn x.2.1) ?_ x.2.2
    rw [List.length_ofFn]
    exact x.1.isLt

/-- Whenever `G.dist u v ≠ ⊤`, there is a walk of length `< n` from `u` to `v` attaining
`G.dist u v`. -/
theorem exists_walk_eq_dist (G : WeightedDigraph n W) {u v : Fin n} (hfin : G.dist u v ≠ ⊤) :
    ∃ l : List (Fin n), l.length < n ∧ l.getLastD u = v ∧ G.walkWeight u l = G.dist u v := by
  have hne : (Finset.univ : Finset
      (Σ m : Fin n, {p : Fin m.1 → Fin n // (List.ofFn p).getLastD u = v})).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htop : G.dist u v = ⊤ := by simp [dist, hemp]
    exact hfin htop
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' hne
    (fun (x : Σ m : Fin n, {p : Fin m.1 → Fin n // (List.ofFn p).getLastD u = v}) ↦
      G.walkWeight u (List.ofFn x.2.1))
  refine ⟨List.ofFn x.2.1, ?_, x.2.2, ?_⟩
  · rw [List.length_ofFn]; exact x.1.isLt
  · rw [← hx, Finset.inf'_eq_inf hne]; rfl

/-- Shortest-path distance in the reversed digraph equals the reversed shortest-path distance:
`G.reverse.dist u v = G.dist v u`. This bridges `d(s, v)` (outward Dijkstra from `s`) and
`d(v, s)` (inward distance to `s`) on directed graphs. -/
theorem dist_reverse (G : WeightedDigraph n W) (u v : Fin n) :
    G.reverse.dist u v = G.dist v u := by
  have hle : ∀ (H : WeightedDigraph n W) (a b : Fin n), H.reverse.dist a b ≤ H.dist b a := by
    intro H a b
    rw [H.le_dist_iff b a (H.reverse.dist a b)]
    intro l hlen hl
    have hwt : H.reverse.walkWeight a (revWalk b l) = H.walkWeight b l := by
      rw [← hl]
      exact walkWeight_revWalk H b l
    rw [← hwt]
    refine H.reverse.dist_le_walkWeight_of_lt ?_ ?_
    · simpa [revWalk_length] using hlen
    · rw [← hl]; exact revWalk_getLastD b l
  refine le_antisymm (hle G u v) ?_
  have hrev : G.reverse.reverse = G := rfl
  simpa [hrev] using hle G.reverse v u

/-- On a symmetric (undirected) weighted graph, shortest-path distance is symmetric. -/
theorem dist_symm {G : WeightedDigraph n W} (hG : G.IsSymmetric) (u v : Fin n) :
    G.dist u v = G.dist v u := by
  have hrev : G.reverse = G := WeightedDigraph.ext (funext fun a ↦ funext fun b ↦ hG b a)
  rw [← G.dist_reverse u v, hrev]

variable [IsOrderedAddMonoid W]

/-- Under nonnegative edge weights, `G.dist u v` bounds the weight of every walk (of any length)
from `u` to `v`. -/
theorem dist_le_walkWeight {G : WeightedDigraph n W} (hnn : G.HasNonnegWeights)
    {u v : Fin n} {l : List (Fin n)} (hl : l.getLastD u = v) :
    G.dist u v ≤ G.walkWeight u l := by
  obtain ⟨l', hnd, hlast, hwt⟩ := exists_nodup_walk hnn u l
  have hlen : (u :: l').length ≤ n := by
    simpa using hnd.length_le_card
  have hlt : l'.length < n := by simp at hlen; omega
  exact (G.dist_le_walkWeight_of_lt hlt (hlast.trans hl)).trans hwt

/-- Under nonnegative edge weights, every shortest-path distance is nonnegative. -/
theorem dist_nonneg {G : WeightedDigraph n W} (hnn : G.HasNonnegWeights) (u v : Fin n) :
    0 ≤ G.dist u v :=
  (G.le_dist_iff u v 0).mpr fun l _ _ ↦ walkWeight_nonneg hnn u l

/-- Every vertex has distance `0` to itself (under nonnegative edge weights). -/
theorem dist_self {G : WeightedDigraph n W} (hnn : G.HasNonnegWeights) (u : Fin n) :
    G.dist u u = 0 := by
  refine le_antisymm ?_ (G.dist_nonneg hnn u u)
  exact G.dist_le_walkWeight hnn (l := []) rfl

/-- An edge `u → v` of weight `c` bounds the distance `G.dist s v` via `G.dist s u + c`. -/
theorem dist_le_add_edge {G : WeightedDigraph n W} (hnn : G.HasNonnegWeights)
    {s u v : Fin n} {c : W} (he : G.weight u v = some c) :
    G.dist s v ≤ G.dist s u + (c : WithTop W) := by
  by_cases hfin : G.dist s u = ⊤
  · simp [hfin]
  · obtain ⟨l, _, hl, hwt⟩ := G.exists_walk_eq_dist hfin
    refine (G.dist_le_walkWeight hnn (l := l ++ [v]) ?_).trans ?_
    · rw [getLastD_append]; simp
    · rw [walkWeight_append, hl, hwt, walkWeight, walkWeight_nil, add_zero, he]
      rfl

/-- An edge `u → v` of weight `c` bounds `G.dist u v ≤ c`. -/
theorem dist_le_of_weight {G : WeightedDigraph n W} (hnn : G.HasNonnegWeights)
    {u v : Fin n} {c : W} (he : G.weight u v = some c) :
    G.dist u v ≤ (c : WithTop W) := by
  have h := G.dist_le_add_edge hnn (s := u) he
  simpa [G.dist_self hnn u] using h

/-- Triangle inequality for shortest-path distances in a weighted directed graph. -/
theorem dist_triangle {G : WeightedDigraph n W} (hnn : G.HasNonnegWeights) (u v w : Fin n) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  by_cases h1 : G.dist u v = ⊤
  · simp [h1]
  by_cases h2 : G.dist v w = ⊤
  · simp [h2]
  obtain ⟨l₁, _, hl₁, hwt₁⟩ := G.exists_walk_eq_dist h1
  obtain ⟨l₂, _, hl₂, hwt₂⟩ := G.exists_walk_eq_dist h2
  refine (G.dist_le_walkWeight hnn (l := l₁ ++ l₂) ?_).trans ?_
  · rw [getLastD_append, hl₁, hl₂]
  · rw [walkWeight_append, hl₁, hwt₁, hwt₂]

end WalkDist

/-! ### Bridges to `Cslib.Algorithms.Dijkstra` and `SimpleGraph` (`W = ℕ`) -/

/-- Convert a `WeightedDigraph n ℕ` with a chosen source `s` into a
`Cslib.Algorithms.Dijkstra.Instance`. -/
@[expose] def toDijkstraInstance (G : WeightedDigraph n ℕ) (s : Fin n) : Instance where
  n := n
  weight := G.weight
  source := s

@[simp] theorem toDijkstraInstance_n (G : WeightedDigraph n ℕ) (s : Fin n) :
    (G.toDijkstraInstance s).n = n := rfl

@[simp] theorem toDijkstraInstance_weight (G : WeightedDigraph n ℕ) (s : Fin n) (u v : Fin n) :
    (G.toDijkstraInstance s).weight u v = G.weight u v := rfl

@[simp] theorem toDijkstraInstance_source (G : WeightedDigraph n ℕ) (s : Fin n) :
    (G.toDijkstraInstance s).source = s := rfl

theorem toDijkstraInstance_relax (G : WeightedDigraph n ℕ) (s : Fin n)
    (f : Fin n → ℕ∞) (u v : Fin n) :
    (G.toDijkstraInstance s).relax f u v =
      match G.weight u v with
      | none => f v
      | some c => min (f v) (f u + (c : ℕ∞)) := by
  rfl

/-- Build a `WeightedDigraph G.n ℕ` from a `Cslib.Algorithms.Dijkstra.ListInstance` by keeping the
lightest edge between every ordered pair of vertices. -/
@[expose] def ofListInstance (G : ListInstance) : WeightedDigraph G.n ℕ where
  weight := G.lightest

/-- Build a unit-weight symmetric `WeightedDigraph n ℕ` from a `SimpleGraph (Fin n)`. -/
@[expose] def ofSimpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    WeightedDigraph n ℕ where
  weight u v := if G.Adj u v then some 1 else none

private def toFin (G : WeightedDigraph n ℕ) (s : Fin n) (x : (G.toDijkstraInstance s).Vertex) :
    Fin n := x

private def ofFin (G : WeightedDigraph n ℕ) (s : Fin n) (x : Fin n) :
    (G.toDijkstraInstance s).Vertex := x

private theorem exists_path_of_walkWeight_ne_top (G : WeightedDigraph n ℕ) (s : Fin n) :
    ∀ (u : Fin n) (l : List (Fin n)), G.walkWeight u l ≠ ⊤ →
      ∃ (v : Fin n) (p : Quiver.Path (V := (G.toDijkstraInstance s).Vertex)
          (ofFin G s u) (ofFin G s v)),
        v = l.getLastD u ∧
          p.addWeight (G.toDijkstraInstance s).arrowWeight = G.walkWeight u l
  | u, [], _ => ⟨u, .nil, rfl, by
      change Quiver.Path.addWeight (V := (G.toDijkstraInstance s).Vertex)
        (G.toDijkstraInstance s).arrowWeight .nil = G.walkWeight u []
      rw [Quiver.Path.addWeight_nil (V := (G.toDijkstraInstance s).Vertex)]
      rfl⟩
  | u, v :: l, hne => by
    simp only [walkWeight] at hne
    have h1 : toWithTop (G.weight u v) ≠ ⊤ := fun h ↦ hne (by simp [h])
    have h2 : G.walkWeight v l ≠ ⊤ := fun h ↦ hne (by simp [h])
    cases hw : G.weight u v with
    | none => simp [hw] at h1
    | some c =>
      obtain ⟨w, p, hw_last, hp⟩ := exists_path_of_walkWeight_ne_top G s v l h2
      let e : ofFin G s u ⟶ ofFin G s v := ⟨c, hw⟩
      refine ⟨w, Quiver.Path.comp (.cons .nil e) p, ?_, ?_⟩
      · simp only [List.getLastD_cons, hw_last]
      · rw [Quiver.Path.addWeight_comp (V := (G.toDijkstraInstance s).Vertex),
          Quiver.Path.addWeight_cons (V := (G.toDijkstraInstance s).Vertex),
          Quiver.Path.addWeight_nil (V := (G.toDijkstraInstance s).Vertex), zero_add, hp]
        simp [walkWeight, hw]
        rfl

private theorem exists_walk_of_path (G : WeightedDigraph n ℕ) (s : Fin n) :
    ∀ {u v : (G.toDijkstraInstance s).Vertex} (p : Quiver.Path u v),
      ∃ l : List (Fin n), l.getLastD (toFin G s u) = toFin G s v ∧
        G.walkWeight (toFin G s u) l = p.addWeight (G.toDijkstraInstance s).arrowWeight
  | _, _, .nil => ⟨[], rfl, by
      rw [Quiver.Path.addWeight_nil (V := (G.toDijkstraInstance s).Vertex)]
      rfl⟩
  | _, _, @Quiver.Path.cons _ _ _ b w p e => by
    obtain ⟨l, hl, hwt⟩ := exists_walk_of_path G s p
    refine ⟨l ++ [toFin G s w], ?_, ?_⟩
    · rw [getLastD_append]; simp
    · rw [walkWeight_append, hl, hwt,
        Quiver.Path.addWeight_cons (V := (G.toDijkstraInstance s).Vertex)]
      have he : G.weight (toFin G s b) (toFin G s w) = some e.1 := e.2
      simp only [walkWeight, he, toWithTop_some, add_zero]
      rfl

/-- The distance of `G.toDijkstraInstance s` is independent of the source `s` and equals
`G.dist`. -/
theorem dist_toDijkstraInstance (G : WeightedDigraph n ℕ) (s u v : Fin n) :
    (G.toDijkstraInstance s).dist u v = G.dist u v := by
  refine le_antisymm ?_ ?_
  · by_cases hfin : G.dist u v = ⊤
    · rw [hfin]; exact le_top
    · obtain ⟨l, _, hl, hwt⟩ := G.exists_walk_eq_dist hfin
      have hne : G.walkWeight u l ≠ ⊤ := hwt ▸ hfin
      obtain ⟨w, p, hw_last, hp⟩ := exists_path_of_walkWeight_ne_top G s u l hne
      have hwv : w = v := hw_last.trans hl
      subst hwv
      have hdist : (G.toDijkstraInstance s).dist u w ≤
          p.addWeight (G.toDijkstraInstance s).arrowWeight :=
        iInf_le _ p
      exact hdist.trans_eq (hp.trans hwt)
  · unfold Instance.dist
    refine le_iInf fun p ↦ ?_
    obtain ⟨l, hl, hwt⟩ := exists_walk_of_path G s p
    exact (G.dist_le_walkWeight (hasNonnegWeights_nat G) hl).trans_eq hwt

/-- The distance of `ofListInstance G` coincides with `ListInstance.dist`. -/
theorem dist_ofListInstance (G : ListInstance) (u v : Fin G.n) :
    (ofListInstance G).dist u v = G.dist u v :=
  ((ofListInstance G).dist_toDijkstraInstance u u v).symm

private def walkOfPath (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n) :
    ∀ {u v : ((ofSimpleGraph G).toDijkstraInstance s).Vertex},
      Quiver.Path u v → G.Walk (toFin (ofSimpleGraph G) s u) (toFin (ofSimpleGraph G) s v)
  | _, _, .nil => .nil
  | _, _, .cons p e =>
    (walkOfPath G s p).concat (by
      have h := e.2
      change (if G.Adj _ _ then some 1 else none) = some e.1 at h
      split_ifs at h with hadj
      exact hadj)

private theorem walkOfPath_length (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n) :
    ∀ {u v : ((ofSimpleGraph G).toDijkstraInstance s).Vertex} (p : Quiver.Path u v),
      ((walkOfPath G s p).length : ℕ∞) =
        p.addWeight ((ofSimpleGraph G).toDijkstraInstance s).arrowWeight
  | _, _, .nil => by
    rw [walkOfPath, SimpleGraph.Walk.length_nil,
      Quiver.Path.addWeight_nil (V := ((ofSimpleGraph G).toDijkstraInstance s).Vertex)]
    rfl
  | _, _, .cons p e => by
    have hc : e.1 = 1 := by
      have h := e.2
      change (if G.Adj _ _ then some 1 else none) = some e.1 at h
      split_ifs at h with hadj
      exact (Option.some.inj h).symm
    have ih := walkOfPath_length G s p
    rw [walkOfPath, SimpleGraph.Walk.length_concat, Nat.cast_add, Nat.cast_one, ih,
      Quiver.Path.addWeight_cons (V := ((ofSimpleGraph G).toDijkstraInstance s).Vertex)]
    change _ + (1 : ℕ∞) = _ + (e.1 : ℕ∞)
    rw [hc, Nat.cast_one]

private def pathOfWalk (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n) :
    ∀ {u v : Fin n}, G.Walk u v →
      Quiver.Path (V := ((ofSimpleGraph G).toDijkstraInstance s).Vertex)
        (ofFin (ofSimpleGraph G) s u) (ofFin (ofSimpleGraph G) s v)
  | _, _, .nil => .nil
  | u, _, @SimpleGraph.Walk.cons _ _ _ v _ h p =>
    let e : ofFin (ofSimpleGraph G) s u ⟶ ofFin (ofSimpleGraph G) s v :=
      ⟨1, by change (if G.Adj u v then some 1 else none) = some 1; simp [h]⟩
    Quiver.Path.comp (.cons .nil e) (pathOfWalk G s p)

private theorem pathOfWalk_addWeight (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n) :
    ∀ {u v : Fin n} (p : G.Walk u v),
      (pathOfWalk G s p).addWeight ((ofSimpleGraph G).toDijkstraInstance s).arrowWeight =
        (p.length : ℕ∞)
  | _, _, .nil => by
    rw [pathOfWalk,
      Quiver.Path.addWeight_nil (V := ((ofSimpleGraph G).toDijkstraInstance s).Vertex),
      SimpleGraph.Walk.length_nil]
    rfl
  | a, _, @SimpleGraph.Walk.cons _ _ _ b _ h p => by
    have ih := pathOfWalk_addWeight G s p
    rw [pathOfWalk,
      Quiver.Path.addWeight_comp (V := ((ofSimpleGraph G).toDijkstraInstance s).Vertex),
      Quiver.Path.addWeight_cons (V := ((ofSimpleGraph G).toDijkstraInstance s).Vertex),
      Quiver.Path.addWeight_nil (V := ((ofSimpleGraph G).toDijkstraInstance s).Vertex),
      zero_add, ih, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    rfl

/-- Shortest-path distance in `ofSimpleGraph G` coincides with Mathlib's `SimpleGraph.edist`. -/
theorem dist_ofSimpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    (ofSimpleGraph G).dist u v = G.edist u v := by
  rw [← (ofSimpleGraph G).dist_toDijkstraInstance u u v]
  apply le_antisymm
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    change ((ofSimpleGraph G).toDijkstraInstance u).dist u v ≤ (p.length : ℕ∞)
    unfold Instance.dist
    exact (iInf_le _ (pathOfWalk G u p)).trans_eq (pathOfWalk_addWeight G u p)
  · change G.edist u v ≤ ((ofSimpleGraph G).toDijkstraInstance u).dist u v
    unfold Instance.dist
    refine le_iInf fun p ↦ ?_
    rw [← walkOfPath_length G u p]
    exact G.edist_le (walkOfPath G u p)

/-! ### Single-Source Dijkstra Invariant for General Weight Monoids -/

section DijkstraInv

variable [AddCommMonoid W] [LinearOrder W]

/-- Relaxation of the edges out of `u` on a general weighted digraph `G`. -/
@[expose] def relax (G : WeightedDigraph n W) (D : Fin n → WithTop W) (u v : Fin n) : WithTop W :=
  match G.weight u v with
  | none => D v
  | some c => min (D v) (D u + (c : WithTop W))

@[simp] theorem relax_of_none (G : WeightedDigraph n W) (D : Fin n → WithTop W)
    {u v : Fin n} (h : G.weight u v = none) :
    G.relax D u v = D v := by
  simp [relax, h]

@[simp] theorem relax_of_some (G : WeightedDigraph n W) (D : Fin n → WithTop W)
    {u v : Fin n} {c : W} (h : G.weight u v = some c) :
    G.relax D u v = min (D v) (D u + (c : WithTop W)) := by
  simp [relax, h]

/-- **The invariant of Dijkstra's algorithm** for a `WeightedDigraph n W` from source `s`,
visited set `S`, and tentative distance table `D`. -/
structure DijkstraInv (G : WeightedDigraph n W) (s : Fin n) (S : Finset (Fin n))
    (D : Fin n → WithTop W) : Prop where
  /-- The source has tentative distance `0`. -/
  source : D s = 0
  /-- Tentative distances bound shortest-path distances from above. -/
  dist_le : ∀ v : Fin n, G.dist s v ≤ D v
  /-- Tentative distances are exact on visited vertices. -/
  eq_of_mem : ∀ v ∈ S, D v = G.dist s v
  /-- Every edge from a visited vertex to an unvisited one is relaxed. -/
  relaxed : ∀ a ∈ S, ∀ b ∉ S, ∀ c : W, G.weight a b = some c → D b ≤ D a + (c : WithTop W)

/-- Any `Cslib.Algorithms.Dijkstra.Instance.Inv` on a `ℕ`-weighted digraph yields
`WeightedDigraph.DijkstraInv`. -/
theorem DijkstraInv.of_instanceInv {G : WeightedDigraph n ℕ} {s : Fin n} {S : Finset (Fin n)}
    {D : Fin n → ℕ∞} (h : (G.toDijkstraInstance s).Inv S D) :
    G.DijkstraInv s S D where
  source := h.source
  dist_le v := by rw [← G.dist_toDijkstraInstance s s v]; exact h.dist_le v
  eq_of_mem v hv := by rw [← G.dist_toDijkstraInstance s s v]; exact h.eq_of_mem v hv
  relaxed a ha b hb c he := h.relaxed a ha b hb c he

end DijkstraInv

/-! ### `S`-Source Eccentricity, Radius, and Center (Section 2.1, Eq. (1)) -/

section CenterCentroid

variable [AddCommMonoid W] [LinearOrder W]

/-- The `S`-source eccentricity of a vertex `v` in `G`: `max_{s ∈ S} d(s, v)` (with value `0`
when `S` is empty, and `⊤` if some source cannot reach `v`). -/
def sourceEccent (G : WeightedDigraph n W) (S : Finset (Fin n)) (v : Fin n) : WithTop W :=
  if h : S.Nonempty then S.sup' h fun s ↦ G.dist s v else 0

@[simp]
theorem sourceEccent_empty (G : WeightedDigraph n W) (v : Fin n) :
    G.sourceEccent ∅ v = 0 := by
  simp [sourceEccent]

/-- The distance from any source `s ∈ S` to `v` is at most the `S`-source eccentricity of `v`. -/
theorem dist_le_sourceEccent (G : WeightedDigraph n W) {S : Finset (Fin n)} {s : Fin n}
    (hs : s ∈ S) (v : Fin n) :
    G.dist s v ≤ G.sourceEccent S v := by
  have hS : S.Nonempty := ⟨s, hs⟩
  simp only [sourceEccent, hS, ↓reduceDIte]
  exact Finset.le_sup' (fun s ↦ G.dist s v) hs

/-- Characterization of upper bounds on `sourceEccent` for a nonempty source set `S`. -/
theorem sourceEccent_le_iff (G : WeightedDigraph n W) {S : Finset (Fin n)} (hS : S.Nonempty)
    (v : Fin n) (d : WithTop W) :
    G.sourceEccent S v ≤ d ↔ ∀ s ∈ S, G.dist s v ≤ d := by
  simp only [sourceEccent, hS, ↓reduceDIte, Finset.sup'_le_iff]

/-- For a nonempty source set `S`, the `S`-source eccentricity of `v` is attained at some source
`s ∈ S`. -/
theorem exists_dist_eq_sourceEccent (G : WeightedDigraph n W) {S : Finset (Fin n)} (hS : S.Nonempty)
    (v : Fin n) :
    ∃ s ∈ S, G.dist s v = G.sourceEccent S v := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image S (fun s ↦ G.dist s v) hS
  refine ⟨s, hs, le_antisymm (G.dist_le_sourceEccent hs v) ?_⟩
  exact (G.sourceEccent_le_iff hS v (G.dist s v)).2 hmax

/-- The `S`-source radius of `G`: `min_{v ∈ V} max_{s ∈ S} d(s, v)`. -/
def sourceRadius (G : WeightedDigraph n W) (S : Finset (Fin n)) : WithTop W :=
  Finset.univ.inf fun v ↦ G.sourceEccent S v

/-- The `S`-source radius is at most the `S`-source eccentricity of every vertex. -/
theorem sourceRadius_le_sourceEccent (G : WeightedDigraph n W) (S : Finset (Fin n)) (v : Fin n) :
    G.sourceRadius S ≤ G.sourceEccent S v :=
  Finset.inf_le (Finset.mem_univ v)

/-- A lower bound on every vertex's `S`-source eccentricity bounds `sourceRadius`. -/
theorem le_sourceRadius_iff (G : WeightedDigraph n W) (S : Finset (Fin n)) (d : WithTop W) :
    d ≤ G.sourceRadius S ↔ ∀ v : Fin n, d ≤ G.sourceEccent S v := by
  simp [sourceRadius, Finset.le_inf_iff]

/-- The set of `S`-source centers of `G`: vertices minimizing `sourceEccent S` (Eq. (1),
`main.tex:173`). -/
def sourceCenter (G : WeightedDigraph n W) (S : Finset (Fin n)) : Set (Fin n) :=
  {v | G.sourceEccent S v = G.sourceRadius S}

/-- Membership in `sourceCenter` means having eccentricity equal to `sourceRadius`. -/
theorem mem_sourceCenter_iff (G : WeightedDigraph n W) (S : Finset (Fin n)) (v : Fin n) :
    v ∈ G.sourceCenter S ↔ G.sourceEccent S v = G.sourceRadius S :=
  Iff.rfl

/-- Equivalent `argmin` characterization of `sourceCenter` matching Eq. (1) (`main.tex:173`). -/
theorem mem_sourceCenter_iff_forall_le (G : WeightedDigraph n W) (S : Finset (Fin n)) (v : Fin n) :
    v ∈ G.sourceCenter S ↔ ∀ u : Fin n, G.sourceEccent S v ≤ G.sourceEccent S u := by
  constructor
  · intro hv u
    rw [hv]
    exact G.sourceRadius_le_sourceEccent S u
  · intro hmin
    exact le_antisymm ((G.le_sourceRadius_iff S _).mpr hmin) (G.sourceRadius_le_sourceEccent S v)

/-- Every nonempty finite weighted graph has at least one `S`-source center. -/
theorem sourceCenter_nonempty (G : WeightedDigraph n W) [NeZero n] (S : Finset (Fin n)) :
    (G.sourceCenter S).Nonempty := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (G.sourceEccent S)
  refine ⟨v, ?_⟩
  rw [mem_sourceCenter_iff, sourceRadius, ← Finset.inf'_eq_inf Finset.univ_nonempty, hv]

/-- When `S = Finset.univ` on a unit-weight simple graph, `sourceEccent` agrees with Mathlib's
`SimpleGraph.eccent`. -/
theorem sourceEccent_ofSimpleGraph_univ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    (ofSimpleGraph G).sourceEccent Finset.univ v = G.eccent v := by
  rw [sourceEccent, SimpleGraph.eccent]
  by_cases hn : (Finset.univ : Finset (Fin n)).Nonempty
  · simp only [hn, ↓reduceDIte]
    apply le_antisymm
    · refine Finset.sup'_le hn _ fun s _ ↦ ?_
      rw [dist_ofSimpleGraph, G.edist_comm]
      exact le_iSup (fun w ↦ G.edist v w) s
    · refine iSup_le fun s ↦ ?_
      rw [G.edist_comm, ← dist_ofSimpleGraph]
      exact Finset.le_sup' (fun s ↦ (ofSimpleGraph G).dist s v) (Finset.mem_univ s)
  · simp only [hn, ↓reduceDIte]
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hn
    exact hn.elim v

/-- When `S = Finset.univ` on a unit-weight simple graph, `sourceRadius` agrees with Mathlib's
`SimpleGraph.radius`. -/
theorem sourceRadius_ofSimpleGraph_univ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (ofSimpleGraph G).sourceRadius Finset.univ = G.radius := by
  simp only [sourceRadius, SimpleGraph.radius, sourceEccent_ofSimpleGraph_univ]
  exact le_antisymm
    (le_iInf fun v ↦ Finset.inf_le (Finset.mem_univ v))
    (Finset.le_inf fun v _ ↦ iInf_le _ v)

/-- When `S = Finset.univ` on a unit-weight simple graph, `sourceCenter` agrees with Mathlib's
Jordan center `SimpleGraph.center` (`main.tex:115, 132, 162`). -/
theorem sourceCenter_ofSimpleGraph_univ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (ofSimpleGraph G).sourceCenter Finset.univ = G.center := by
  ext v
  simp only [mem_sourceCenter_iff, SimpleGraph.mem_center_iff, sourceEccent_ofSimpleGraph_univ,
    sourceRadius_ofSimpleGraph_univ]
  rfl

/-! ### `S`-Source Distance Sum and Centroid (Section 2.1, Eq. (2)) -/

/-- The sum of shortest-path distances from all sources in `S` to vertex `v`:
`∑_{s ∈ S} d(s, v)`. -/
def sourceDistSum (G : WeightedDigraph n W) (S : Finset (Fin n)) (v : Fin n) : WithTop W :=
  ∑ s ∈ S, G.dist s v

/-- The minimum `S`-source distance sum over all vertices of `G`. -/
def minSourceDistSum (G : WeightedDigraph n W) (S : Finset (Fin n)) : WithTop W :=
  Finset.univ.inf fun v ↦ G.sourceDistSum S v

/-- `minSourceDistSum` is at most the `S`-source distance sum of every vertex. -/
theorem minSourceDistSum_le_sourceDistSum (G : WeightedDigraph n W) (S : Finset (Fin n))
    (v : Fin n) :
    G.minSourceDistSum S ≤ G.sourceDistSum S v :=
  Finset.inf_le (Finset.mem_univ v)

/-- A lower bound on every vertex's `S`-source distance sum bounds `minSourceDistSum`. -/
theorem le_minSourceDistSum_iff (G : WeightedDigraph n W) (S : Finset (Fin n)) (d : WithTop W) :
    d ≤ G.minSourceDistSum S ↔ ∀ v : Fin n, d ≤ G.sourceDistSum S v := by
  simp [minSourceDistSum, Finset.le_inf_iff]

/-- The set of `S`-source centroids of `G`: vertices minimizing `sourceDistSum S` (Eq. (2),
`main.tex:351`). -/
def sourceCentroid (G : WeightedDigraph n W) (S : Finset (Fin n)) : Set (Fin n) :=
  {v | G.sourceDistSum S v = G.minSourceDistSum S}

/-- Membership in `sourceCentroid` means having distance sum equal to `minSourceDistSum`. -/
theorem mem_sourceCentroid_iff (G : WeightedDigraph n W) (S : Finset (Fin n)) (v : Fin n) :
    v ∈ G.sourceCentroid S ↔ G.sourceDistSum S v = G.minSourceDistSum S :=
  Iff.rfl

/-- Equivalent `argmin` characterization of `sourceCentroid` matching Eq. (2) (`main.tex:351`). -/
theorem mem_sourceCentroid_iff_forall_le (G : WeightedDigraph n W) (S : Finset (Fin n))
    (v : Fin n) :
    v ∈ G.sourceCentroid S ↔ ∀ u : Fin n, G.sourceDistSum S v ≤ G.sourceDistSum S u := by
  constructor
  · intro hv u
    rw [hv]
    exact G.minSourceDistSum_le_sourceDistSum S u
  · intro hmin
    exact le_antisymm ((G.le_minSourceDistSum_iff S _).mpr hmin)
      (G.minSourceDistSum_le_sourceDistSum S v)

/-- Every nonempty finite weighted graph has at least one `S`-source centroid. -/
theorem sourceCentroid_nonempty (G : WeightedDigraph n W) [NeZero n] (S : Finset (Fin n)) :
    (G.sourceCentroid S).Nonempty := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (G.sourceDistSum S)
  refine ⟨v, ?_⟩
  rw [mem_sourceCentroid_iff, minSourceDistSum, ← Finset.inf'_eq_inf Finset.univ_nonempty, hv]

/-- Every source's distance to `v` is at most the sum of distances to `v` (under nonnegative
weights). -/
theorem dist_le_sourceDistSum {G : WeightedDigraph n W} [IsOrderedAddMonoid W]
    (hnn : G.HasNonnegWeights) {S : Finset (Fin n)} {s : Fin n} (hs : s ∈ S) (v : Fin n) :
    G.dist s v ≤ G.sourceDistSum S v :=
  Finset.single_le_sum (f := fun s ↦ G.dist s v) (fun s' _ ↦ G.dist_nonneg hnn s' v) hs

/-- The `S`-source eccentricity never exceeds the `S`-source distance sum (under nonnegative
weights). -/
theorem sourceEccent_le_sourceDistSum {G : WeightedDigraph n W} [IsOrderedAddMonoid W]
    (hnn : G.HasNonnegWeights) (S : Finset (Fin n)) (v : Fin n) :
    G.sourceEccent S v ≤ G.sourceDistSum S v := by
  by_cases hS : S.Nonempty
  · exact (G.sourceEccent_le_iff hS v _).2 fun _ hs ↦ G.dist_le_sourceDistSum hnn hs v
  · simp only [sourceEccent, hS, ↓reduceDIte]
    exact Finset.sum_nonneg fun s _ ↦ G.dist_nonneg hnn s v

/-- The `S`-source distance sum is at most `|S| • sourceEccent`. -/
theorem sourceDistSum_le_card_nsmul_sourceEccent [IsOrderedAddMonoid W] (G : WeightedDigraph n W)
    (S : Finset (Fin n)) (v : Fin n) :
    G.sourceDistSum S v ≤ S.card • G.sourceEccent S v := by
  calc
    G.sourceDistSum S v = ∑ s ∈ S, G.dist s v := rfl
    _ ≤ ∑ _s ∈ S, G.sourceEccent S v :=
      Finset.sum_le_sum fun s hs ↦ G.dist_le_sourceEccent hs v
    _ = S.card • G.sourceEccent S v := by simp

/-- On `ℕ`-weighted digraphs, the `S`-source distance sum is at most `|S| * sourceEccent`. -/
theorem sourceDistSum_le_card_mul_sourceEccent (G : WeightedDigraph n ℕ)
    (S : Finset (Fin n)) (v : Fin n) :
    G.sourceDistSum S v ≤ S.card * G.sourceEccent S v := by
  simpa [nsmul_eq_mul] using G.sourceDistSum_le_card_nsmul_sourceEccent S v

/-! ### Indexed-Source Formulations -/

/-- The indexed `S`-source eccentricity of `v` for a family `sources : Fin k → Fin n`. -/
def indexedEccent {k : ℕ} (G : WeightedDigraph n W) (sources : Fin k → Fin n)
    (v : Fin n) : WithTop W :=
  if h : (Finset.univ : Finset (Fin k)).Nonempty then
    Finset.univ.sup' h fun i ↦ G.dist (sources i) v
  else 0

/-- Distance from any indexed source `sources i` to `v` is at most `indexedEccent`. -/
theorem dist_le_indexedEccent {k : ℕ} (G : WeightedDigraph n W) (sources : Fin k → Fin n)
    (i : Fin k) (v : Fin n) :
    G.dist (sources i) v ≤ G.indexedEccent sources v := by
  have hk : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [indexedEccent, hk, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ G.dist (sources j) v) (Finset.mem_univ i)

/-- Characterization of upper bounds on `indexedEccent` when `k ≠ 0`. -/
theorem indexedEccent_le_iff {k : ℕ} [NeZero k] (G : WeightedDigraph n W) (sources : Fin k → Fin n)
    (v : Fin n) (d : WithTop W) :
    G.indexedEccent sources v ≤ d ↔ ∀ i : Fin k, G.dist (sources i) v ≤ d := by
  simp [indexedEccent, Finset.univ_nonempty]

/-- Equality between a finite supremum and `indexedEccent` when `f i = G.dist (sources i) v`. -/
theorem sup'_eq_indexedEccent {k : ℕ} [NeZero k] (G : WeightedDigraph n W)
    (sources : Fin k → Fin n) {v : Fin n} {f : Fin k → WithTop W}
    (hf : ∀ i : Fin k, f i = G.dist (sources i) v) :
    Finset.univ.sup' Finset.univ_nonempty f = G.indexedEccent sources v := by
  simp only [indexedEccent, Finset.univ_nonempty, ↓reduceDIte]
  refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) (Finset.sup'_le _ _ fun i hi ↦ ?_)
  · rw [hf i]
    exact Finset.le_sup' (fun j ↦ G.dist (sources j) v) hi
  · rw [← hf i]
    exact Finset.le_sup' f hi

/-- Equality between a finite supremum in `ℕ∞` and `indexedEccent` when
`f i = G.dist (sources i) v`. -/
theorem sup_eq_indexedEccent {k : ℕ} [NeZero k] (G : WeightedDigraph n ℕ)
    (sources : Fin k → Fin n) {v : Fin n} {f : Fin k → ℕ∞}
    (hf : ∀ i : Fin k, f i = G.dist (sources i) v) :
    Finset.univ.sup f = G.indexedEccent sources v := by
  rw [← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact G.sup'_eq_indexedEccent sources hf

/-- Indexed eccentricity equals `sourceEccent` on the image finset `Finset.univ.image sources`. -/
theorem indexedEccent_eq_sourceEccent {k : ℕ} (G : WeightedDigraph n W) (sources : Fin k → Fin n)
    (v : Fin n) :
    G.indexedEccent sources v = G.sourceEccent (Finset.univ.image sources) v := by
  by_cases hk : (Finset.univ : Finset (Fin k)).Nonempty
  · have him : (Finset.univ.image sources).Nonempty := hk.image sources
    simp only [indexedEccent, sourceEccent, hk, him, ↓reduceDIte]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.sup'_le _ _ fun s hs ↦ ?_)
    · exact Finset.le_sup' (fun s ↦ G.dist s v)
        (Finset.mem_image_of_mem sources (Finset.mem_univ i))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.le_sup' (fun j ↦ G.dist (sources j) v) (Finset.mem_univ i)
  · have him : ¬ (Finset.univ.image sources).Nonempty := fun h ↦ hk (Finset.image_nonempty.mp h)
    simp only [indexedEccent, sourceEccent, hk, him, ↓reduceDIte]

/-- The indexed `S`-source distance sum of `v` for a family `sources : Fin k → Fin n`. -/
def indexedDistSum {k : ℕ} (G : WeightedDigraph n W) (sources : Fin k → Fin n)
    (v : Fin n) : WithTop W :=
  ∑ i : Fin k, G.dist (sources i) v

/-- Equality between a finite sum and `indexedDistSum` when `f i = G.dist (sources i) v`. -/
theorem sum_eq_indexedDistSum {k : ℕ} (G : WeightedDigraph n W) (sources : Fin k → Fin n)
    {v : Fin n} {f : Fin k → WithTop W} (hf : ∀ i : Fin k, f i = G.dist (sources i) v) :
    (∑ i : Fin k, f i) = G.indexedDistSum sources v :=
  Finset.sum_congr rfl fun i _ ↦ hf i

/-- For distinct sources (`Function.Injective sources`), the indexed distance sum equals
`sourceDistSum` on `Finset.univ.image sources`. -/
theorem indexedDistSum_eq_sourceDistSum {k : ℕ} (G : WeightedDigraph n W)
    {sources : Fin k → Fin n} (hinj : Function.Injective sources) (v : Fin n) :
    G.indexedDistSum sources v = G.sourceDistSum (Finset.univ.image sources) v := by
  rw [sourceDistSum, Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  rfl

end CenterCentroid

end WeightedDigraph

end Papers.arxiv_2408_13688
