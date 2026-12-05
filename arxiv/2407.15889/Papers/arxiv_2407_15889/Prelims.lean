/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ji, Michael Li, Daniel Wang, "Periods
   and atomic firing sequences of parallel chip-firing games on directed graphs",
   arXiv:2407.15889, https://arxiv.org/abs/2407.15889. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ChipFiring.Parallel
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Tree Periodicity, and Sink Restriction (`arXiv:2407.15889`)

This module formalizes the preliminary parallel chip-firing results, tree periodicity corollaries,
and undirected constant-firing-count characterization from Sections 2, 3.1, and 3.3 of David Ji,
Michael Li, and Daniel Wang, *Periods and atomic firing sequences of parallel chip-firing games on
directed graphs* (`arXiv:2407.15889`), together with the sink-component restriction theorem used
for small tournaments and unequal complete bipartite graphs.

All results are proved under standard Lean axioms on canonical `Mathlib` and `PaperLib`
carriers (`Digraph`, `SimpleGraph`, `Digraph.parallelStep`, `Digraph.parallelOrbit`,
`Digraph.parallelPeriod`, `Digraph.parallelPeriodicOrbit`, `SimpleGraph.pathGraph`, and
`SimpleGraph.IsTree`).

## Main declarations

- `Papers.arxiv_2407_15889.isForeverPassive`,
  `Papers.arxiv_2407_15889.isForeverPassive_def`,
  `Papers.arxiv_2407_15889.isForeverPassive_iff_fireCount_eq_zero`
- `Papers.arxiv_2407_15889.nonsink_forever_passive`,
  `Papers.arxiv_2407_15889.nonsink_periodicOrbit_lt_outDegree`
- `Papers.arxiv_2407_15889.stronglyConnected_no_forever_passive`,
  `Papers.arxiv_2407_15889.stronglyConnected_fireCount_pos_of_one_lt_period`,
  `Papers.arxiv_2407_15889.sum_outDegree_sub_one_eq`,
  `Papers.arxiv_2407_15889.stronglyConnected_one_le_outDegree`,
  `Papers.arxiv_2407_15889.stronglyConnected_forall_fireCount_pos_of_sum_gt`,
  `Papers.arxiv_2407_15889.stronglyConnected_forall_fireCount_pos_of_arcCount_sub_lt`
- `Papers.arxiv_2407_15889.acyclic_period_one`,
  `Papers.arxiv_2407_15889.directedPath`,
  `Papers.arxiv_2407_15889.directedPath_isOrientationOf`,
  `Papers.arxiv_2407_15889.directedPath_isAcyclic`,
  `Papers.arxiv_2407_15889.directedPath_period_one`,
  `Papers.arxiv_2407_15889.orientedPath_period_one`,
  `Papers.arxiv_2407_15889.IsNonPathTree`,
  `Papers.arxiv_2407_15889.tree_orientation_period_one`,
  `Papers.arxiv_2407_15889.nonPathTree_orientation_period_one`
- `Papers.arxiv_2407_15889.undirected_period_iff_const_fireCount`,
  `Papers.arxiv_2407_15889.undirected_period_iff_const_fireCount_of_zero`
- `Papers.arxiv_2407_15889.sink_restriction_outDegree_eq`,
  `Papers.arxiv_2407_15889.sink_restriction_periodicOrbit_eq_of_notMem`,
  `Papers.arxiv_2407_15889.sink_restriction_parallelOrbit_eq`,
  `Papers.arxiv_2407_15889.sink_restriction_preperiod_eq_zero`,
  `Papers.arxiv_2407_15889.sink_restriction_period_eq`,
  `Papers.arxiv_2407_15889.sink_restriction_sum_le`

## Source correspondence

Corresponds to `sn-article.tex`:
- Section 2 (`\label{prelim}`, lines 236–275): `isForeverPassive`, `isForeverPassive_def`,
  `isForeverPassive_iff_fireCount_eq_zero`.
- Proposition 2.2 (`\label{nonsink}`, lines 329–332): `nonsink_forever_passive`.
- Lemma 2.3 (`\label{lost}`, lines 336–343): `stronglyConnected_no_forever_passive`,
  `stronglyConnected_fireCount_pos_of_one_lt_period`, and the total-chip positivity bounds
  `sum_outDegree_sub_one_eq`, `stronglyConnected_forall_fireCount_pos_of_sum_gt`,
  `stronglyConnected_forall_fireCount_pos_of_arcCount_sub_lt`.
- Proposition 3.1 (`\label{acyclic}`, lines 351–354): `acyclic_period_one`.
- Corollary 3.2 (`\label{path_par}`, lines 358–361): `directedPath`,
  `directedPath_isOrientationOf`, `directedPath_isAcyclic`, `directedPath_period_one`,
  `orientedPath_period_one`.
- Corollary 3.3 (`\label{non-path_par}`, lines 363–366): `IsNonPathTree`,
  `tree_orientation_period_one`, `nonPathTree_orientation_period_one`.
- Lemma 3.6 (`\label{constance}`, lines 399–402): `undirected_period_iff_const_fireCount`,
  `undirected_period_iff_const_fireCount_of_zero`.
- Sink-component reduction (used in `\label{tnot2}`, lines 406–419, and `\label{aneqb}`,
  lines 822–828): `sink_restriction_outDegree_eq`, `sink_restriction_periodicOrbit_eq_of_notMem`,
  `sink_restriction_parallelOrbit_eq`, `sink_restriction_preperiod_eq_zero`,
  `sink_restriction_period_eq`, `sink_restriction_sum_le`.

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2407_15889

/-! ### 1. Forever-Passive Vertices, Non-Sink Inactivity, and Strong Connectivity -/

section PrelimsAndNonsink

variable {V : Type*}

/-- A vertex `v` is forever passive along the parallel chip-firing orbit from `c₀` on `D` if it
never fires at any round `t` of the periodic regime. -/
def isForeverPassive [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) : Prop :=
  ∀ t : ℕ, ¬ D.parallelFire c₀ t v

/-- Definitional unfolding of `isForeverPassive`. -/
theorem isForeverPassive_def [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) :
    isForeverPassive D c₀ v = ∀ t : ℕ, ¬ D.parallelFire c₀ t v := by
  rfl

/-- A vertex is forever passive if and only if its periodic firing count is `0`. -/
@[simp]
theorem isForeverPassive_iff_fireCount_eq_zero [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    (v : V) :
    isForeverPassive D c₀ v ↔ D.parallelFireCount c₀ v = 0 :=
  (D.parallelFireCount_eq_zero_iff c₀ v).symm

/-- Every vertex whose strongly connected component is not a sink is forever passive in the
periodic regime of any parallel chip-firing game on `D`. -/
theorem nonsink_forever_passive [Fintype V] (D : Digraph V) (c₀ : V → ℕ) {v : V}
    (hv : ¬ (D.toSCC v).IsSink) : isForeverPassive D c₀ v :=
  D.parallelFire_false_of_not_isSink c₀ hv

/-- In the periodic regime, every vertex in a non-sink strongly connected component holds strictly
fewer chips than its outdegree at every round `t`. -/
theorem nonsink_periodicOrbit_lt_outDegree [Fintype V] (D : Digraph V) (c₀ : V → ℕ) {v : V}
    (hv : ¬ (D.toSCC v).IsSink) (t : ℕ) :
    D.parallelPeriodicOrbit c₀ t v < D.outDegree v := by
  have hnf := nonsink_forever_passive D c₀ hv t
  rw [Digraph.parallelFire_iff, not_le] at hnf
  exact hnf

private lemma parallelFireCount_pos_of_adj [Fintype V] {D : Digraph V} {c₀ : V → ℕ}
    {x y : V} (hx : 0 < D.parallelFireCount c₀ x) (hxy : D.Adj x y) :
    0 < D.parallelFireCount c₀ y := by
  classical
  have hbal := D.parallelFireCount_mul_outDegree_eq_sum_inNeighbors c₀ y
  have hle : D.parallelFireCount c₀ x ≤
      ∑ u ∈ @Finset.filter V (fun u ↦ D.Adj u y) (Classical.decPred _) Finset.univ,
        D.parallelFireCount c₀ u := by
    refine Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩
  have hmul : 0 < D.parallelFireCount c₀ y * D.outDegree y := hbal ▸ hx.trans_le hle
  exact Nat.pos_of_mul_pos_right hmul

private lemma parallelFireCount_pos_of_reflTransGen [Fintype V] {D : Digraph V} {c₀ : V → ℕ}
    {x y : V} (hx : 0 < D.parallelFireCount c₀ x) (hxy : ReflTransGen D.Adj x y) :
    0 < D.parallelFireCount c₀ y := by
  induction hxy with
  | refl => exact hx
  | tail _ hadj ih => exact parallelFireCount_pos_of_adj ih hadj

/-- On a finite strongly connected digraph, if the parallel chip-firing orbit has period strictly
greater than `1`, then no vertex is forever passive. -/
theorem stronglyConnected_no_forever_passive [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (c₀ : V → ℕ) (hT : 1 < D.parallelPeriod c₀) (v : V) :
    ¬ isForeverPassive D c₀ v := by
  intro hv
  have hzero : D.parallelFireCount c₀ v = 0 :=
    (isForeverPassive_iff_fireCount_eq_zero D c₀ v).mp hv
  have hall_zero : ∀ u : V, D.parallelFireCount c₀ u = 0 := by
    intro u
    by_contra hne
    have hpos := parallelFireCount_pos_of_reflTransGen (Nat.pos_of_ne_zero hne) (hD u v)
    omega
  have hstep : D.parallelStep (D.parallelPeriodicOrbit c₀ 0) = D.parallelPeriodicOrbit c₀ 0 := by
    funext w
    rw [Digraph.parallelStep_apply]
    have hnofire : ∀ x : V, ¬ (D.outDegree x ≤ D.parallelPeriodicOrbit c₀ 0 x) := by
      intro x hx
      have hfx := ((D.parallelFireCount_eq_zero_iff c₀ x).mp (hall_zero x)) 0
      rw [Digraph.parallelFire_iff] at hfx
      exact hfx hx
    have hsum :
        (∑ u ∈ @Finset.filter V (fun u ↦ D.Adj u w) (Classical.decPred _) Finset.univ,
          if D.outDegree u ≤ D.parallelPeriodicOrbit c₀ 0 u then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hnofire u)
    rw [hsum, add_zero, ite_eq_right_iff.mpr fun h ↦ absurd h (hnofire w)]
  have hper1 : D.parallelPeriod c₀ = 1 :=
    (D.parallelPeriod_eq_one_iff_step_eq c₀).mpr hstep
  omega

/-- On a finite strongly connected digraph with `1 < D.parallelPeriod c₀`, every vertex fires at
least once during each periodic cycle. -/
theorem stronglyConnected_fireCount_pos_of_one_lt_period [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (c₀ : V → ℕ) (hT : 1 < D.parallelPeriod c₀) (v : V) :
    0 < D.parallelFireCount c₀ v := by
  have hnot := stronglyConnected_no_forever_passive hD c₀ hT v
  rw [isForeverPassive_iff_fireCount_eq_zero] at hnot
  exact Nat.pos_of_ne_zero hnot

/-- When every vertex of a finite digraph has outdegree at least `1`, the sum of
`D.outDegree v - 1` equals `D.arcCount - Fintype.card V`. -/
theorem sum_outDegree_sub_one_eq [Fintype V] (D : Digraph V)
    (hdeg : ∀ v : V, 1 ≤ D.outDegree v) :
    ∑ v : V, (D.outDegree v - 1) = D.arcCount - Fintype.card V := by
  have hadd : ∑ v : V, (D.outDegree v - 1) + Fintype.card V = D.arcCount := by
    calc
      ∑ v : V, (D.outDegree v - 1) + Fintype.card V
          = ∑ v : V, (D.outDegree v - 1) + ∑ _v : V, 1 := by simp
      _ = ∑ v : V, (D.outDegree v - 1 + 1) := Finset.sum_add_distrib.symm
      _ = ∑ v : V, D.outDegree v := Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hdeg v)
      _ = D.arcCount := D.sum_outDegree_eq_arcCount
  omega

/-- In a strongly connected finite digraph with at least `2` vertices, every vertex has outdegree
at least `1`. -/
theorem stronglyConnected_one_le_outDegree [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ D.outDegree v := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have hne : ∃ w : V, w ≠ v := by
    by_cases hav : a = v
    · exact ⟨b, hav ▸ hab.symm⟩
    · exact ⟨a, hav⟩
  obtain ⟨w, hwv⟩ := hne
  have hreach := hD v w
  cases ReflTransGen.cases_head hreach with
  | inl heq => exact absurd heq.symm hwv
  | inr h =>
    obtain ⟨u, hvu, -⟩ := h
    exact D.outDegree_pos_iff.mpr ⟨u, hvu⟩

/-- On a finite strongly connected digraph, if the total number of chips exceeds
`∑ v : V, (D.outDegree v - 1)`, then every vertex fires at least once per period. -/
theorem stronglyConnected_forall_fireCount_pos_of_sum_gt [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (c₀ : V → ℕ)
    (hsum : ∑ v : V, (D.outDegree v - 1) < ∑ v : V, c₀ v) :
    ∀ v : V, 0 < D.parallelFireCount c₀ v := by
  intro v
  by_contra hle
  have hzero : D.parallelFireCount c₀ v = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
  have hall_zero : ∀ u : V, D.parallelFireCount c₀ u = 0 := by
    intro u
    by_contra hne
    have hpos := parallelFireCount_pos_of_reflTransGen (Nat.pos_of_ne_zero hne) (hD u v)
    omega
  have hbound : ∀ u : V, D.parallelPeriodicOrbit c₀ 0 u ≤ D.outDegree u - 1 := by
    intro u
    have hnf := ((D.parallelFireCount_eq_zero_iff c₀ u).mp (hall_zero u)) 0
    rw [Digraph.parallelFire_iff, not_le] at hnf
    omega
  have hsum_le : ∑ u : V, c₀ u ≤ ∑ u : V, (D.outDegree u - 1) := by
    calc
      ∑ u : V, c₀ u
          = ∑ u : V, D.parallelOrbit c₀ (D.parallelPreperiod c₀) u :=
            (D.sum_parallelOrbit c₀ (D.parallelPreperiod c₀)).symm
      _ = ∑ u : V, D.parallelPeriodicOrbit c₀ 0 u := by simp only [D.parallelPeriodicOrbit_zero]
      _ ≤ ∑ u : V, (D.outDegree u - 1) := Finset.sum_le_sum fun u _ ↦ hbound u
  omega

/-- On a finite strongly connected digraph with at least `2` vertices, if the total number of
chips exceeds `D.arcCount - Fintype.card V`, then every vertex fires at least once per period. -/
theorem stronglyConnected_forall_fireCount_pos_of_arcCount_sub_lt [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (hcard : 2 ≤ Fintype.card V) (c₀ : V → ℕ)
    (hsum : D.arcCount - Fintype.card V < ∑ v : V, c₀ v) :
    ∀ v : V, 0 < D.parallelFireCount c₀ v := by
  have hdeg : ∀ v : V, 1 ≤ D.outDegree v :=
    fun v ↦ stronglyConnected_one_le_outDegree hD hcard v
  rw [← sum_outDegree_sub_one_eq D hdeg] at hsum
  exact stronglyConnected_forall_fireCount_pos_of_sum_gt hD c₀ hsum

end PrelimsAndNonsink

/-! ### 2. Acyclic Digraphs, Directed Paths, and Directed Non-Path Trees -/

section AcyclicAndTrees

variable {V : Type*}

/-- Every parallel chip-firing game on a finite directed acyclic graph stabilizes to period `1`. -/
theorem acyclic_period_one [Fintype V] {D : Digraph V} (hD : D.IsAcyclic) (c₀ : V → ℕ) :
    D.parallelPeriod c₀ = 1 :=
  hD.parallelPeriod_eq_one c₀

/-- The standard directed path digraph on `n` vertices, with directed arcs `i → i + 1`. -/
def directedPath (n : ℕ) : Digraph (Fin n) where
  Adj u v := u.val + 1 = v.val

/-- Definitional unfolding of `directedPath`. -/
theorem directedPath_def (n : ℕ) :
    directedPath n = ⟨fun u v : Fin n ↦ u.val + 1 = v.val⟩ := by
  rfl

/-- Adjacency characterization for `directedPath`. -/
@[simp]
theorem directedPath_adj (n : ℕ) (u v : Fin n) :
    (directedPath n).Adj u v ↔ u.val + 1 = v.val := by
  rfl

/-- `directedPath n` is an orientation of `SimpleGraph.pathGraph n`. -/
theorem directedPath_isOrientationOf (n : ℕ) :
    (directedPath n).IsOrientationOf (SimpleGraph.pathGraph n) := by
  rw [Digraph.isOrientationOf_iff]
  refine ⟨?_, ?_⟩
  · intro u v huv hvu
    rw [directedPath_adj] at huv hvu
    omega
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, directedPath_adj,
      SimpleGraph.pathGraph_adj]
    constructor
    · exact fun ⟨_, h⟩ ↦ h
    · intro h
      refine ⟨?_, h⟩
      intro heq
      subst heq
      omega

/-- `directedPath n` is acyclic for every `n : ℕ`. -/
theorem directedPath_isAcyclic (n : ℕ) : (directedPath n).IsAcyclic :=
  (directedPath_isOrientationOf n).isAcyclic_of_simpleGraph_isAcyclic
    (SimpleGraph.isAcyclic_pathGraph n)

/-- Every parallel chip-firing game on `directedPath n` has period `1`. -/
theorem directedPath_period_one (n : ℕ) (c₀ : Fin n → ℕ) :
    (directedPath n).parallelPeriod c₀ = 1 :=
  acyclic_period_one (directedPath_isAcyclic n) c₀

/-- Every parallel chip-firing game on any orientation of `SimpleGraph.pathGraph n` has
period `1`. -/
theorem orientedPath_period_one {n : ℕ} {D : Digraph (Fin n)}
    (hD : D.IsOrientationOf (SimpleGraph.pathGraph n)) (c₀ : Fin n → ℕ) :
    D.parallelPeriod c₀ = 1 :=
  acyclic_period_one
    (hD.isAcyclic_of_simpleGraph_isAcyclic (SimpleGraph.isAcyclic_pathGraph n)) c₀

/-- A simple graph `G` is a non-path tree if it is a tree and is not isomorphic to any finite path
graph `SimpleGraph.pathGraph n`. -/
def IsNonPathTree (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ ¬ ∃ n : ℕ, Nonempty (G ≃g SimpleGraph.pathGraph n)

/-- Definitional unfolding of `IsNonPathTree`. -/
theorem isNonPathTree_def (G : SimpleGraph V) :
    IsNonPathTree G = (G.IsTree ∧ ¬ ∃ n : ℕ, Nonempty (G ≃g SimpleGraph.pathGraph n)) := by
  rfl

/-- Characterization of `IsNonPathTree`. -/
@[simp]
theorem isNonPathTree_iff (G : SimpleGraph V) :
    IsNonPathTree G ↔ G.IsTree ∧ ¬ ∃ n : ℕ, Nonempty (G ≃g SimpleGraph.pathGraph n) := by
  rfl

/-- Every parallel chip-firing game on any orientation of a finite tree has period `1`. -/
theorem tree_orientation_period_one [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {D : Digraph V} (hD : D.IsOrientationOf G) (c₀ : V → ℕ) :
    D.parallelPeriod c₀ = 1 :=
  acyclic_period_one (hD.isAcyclic_of_simpleGraph_isAcyclic hG.isAcyclic) c₀

/-- Every parallel chip-firing game on any orientation of a finite non-path tree has period `1`. -/
theorem nonPathTree_orientation_period_one [Fintype V] {G : SimpleGraph V}
    (hG : IsNonPathTree G) {D : Digraph V} (hD : D.IsOrientationOf G) (c₀ : V → ℕ) :
    D.parallelPeriod c₀ = 1 :=
  tree_orientation_period_one hG.1 hD c₀

end AcyclicAndTrees

/-! ### 3. Constant-Firing-Count Criterion on Connected Undirected Graphs -/

section UndirectedConstance

variable {V : Type*}

/-- On a finite connected simple graph, the periodic configuration after `k` rounds agrees with
the periodic entry configuration if and only if every vertex fires the same number of times over
the first `k` periodic rounds. -/
theorem undirected_period_iff_const_fireCount [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (c₀ : V → ℕ) (k : ℕ) :
    G.parallelPeriodicOrbit c₀ k = G.parallelPeriodicOrbit c₀ 0 ↔
      ∀ u v : V, G.parallelFireCountWindow c₀ k u = G.parallelFireCountWindow c₀ k v :=
  hG.parallelPeriodicOrbit_eq_iff_const_fireCountWindow c₀ k

/-- On a finite connected simple graph, the orbit starting from `c₀` returns to `c₀` after `k`
rounds if and only if every vertex fires the same number of times during rounds `0, …, k - 1`. -/
theorem undirected_period_iff_const_fireCount_of_zero [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (c₀ : V → ℕ) (k : ℕ) :
    G.parallelOrbit c₀ k = c₀ ↔
      ∀ u v : V,
        (∑ t ∈ Finset.range k,
          if G.toDigraph.outDegree u ≤ G.parallelOrbit c₀ t u then 1 else 0) =
          ∑ t ∈ Finset.range k,
            if G.toDigraph.outDegree v ≤ G.parallelOrbit c₀ t v then 1 else 0 :=
  G.parallelOrbit_eq_iff_const_fireCount_of_zero hG c₀ k

end UndirectedConstance

/-! ### 4. Sink-Component Restriction Theorem -/

section SinkRestriction

variable {V : Type*}

/-- If `S` is closed under outgoing arcs in `D`, then every vertex `u : S` has the same outdegree
in `D.induce S` as in `D`. -/
theorem sink_restriction_outDegree_eq [Fintype V] (D : Digraph V) {S : Set V} [Fintype S]
    (hclosed : ∀ u ∈ S, ∀ w : V, D.Adj u w → w ∈ S) (u : S) :
    (D.induce S).outDegree u = D.outDegree u.1 := by
  classical
  rw [Digraph.outDegree_def, Digraph.outDegree_def,
    ← Set.ncard_image_of_injective ((D.induce S).outNeighborSet u) Subtype.val_injective]
  congr 1
  ext w
  simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Digraph.induce_adj, Subtype.exists]
  exact ⟨fun ⟨_, _, hux, hxw⟩ ↦ hxw ▸ hux, fun huw ↦ ⟨w, hclosed u.1 u.2 w huw, huw, rfl⟩⟩

/-- If `S` is closed under outgoing arcs and every vertex outside `S` lies in a non-sink strongly
connected component, then the chip count at every vertex outside `S` stays constant throughout the
periodic regime. -/
theorem sink_restriction_periodicOrbit_eq_of_notMem [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ w : V, D.Adj u w → w ∈ S)
    (hnonsink : ∀ v : V, v ∉ S → ¬ (D.toSCC v).IsSink)
    {w : V} (hw : w ∉ S) (t : ℕ) :
    D.parallelPeriodicOrbit c₀ t w = D.parallelPeriodicOrbit c₀ 0 w := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [D.parallelPeriodicOrbit_succ, Digraph.parallelStep_apply]
    have hw_nf : ¬ (D.outDegree w ≤ D.parallelPeriodicOrbit c₀ t w) := by
      have h := nonsink_forever_passive D c₀ (hnonsink w hw) t
      rwa [Digraph.parallelFire_iff] at h
    have hin_zero :
        (∑ u ∈ @Finset.filter V (fun u ↦ D.Adj u w) (Classical.decPred _) Finset.univ,
          if D.outDegree u ≤ D.parallelPeriodicOrbit c₀ t u then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have huw : D.Adj u w := (Finset.mem_filter.mp hu).2
      have hu_notMem : u ∉ S := fun huS ↦ hw (hclosed u huS w huw)
      have hu_nf : ¬ (D.outDegree u ≤ D.parallelPeriodicOrbit c₀ t u) := by
        have h := nonsink_forever_passive D c₀ (hnonsink u hu_notMem) t
        rwa [Digraph.parallelFire_iff] at h
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hu_nf
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw_nf, hin_zero, add_zero, ih]

/-- Under sink-component closure `hclosed` and non-sink complement `hnonsink`, the parallel orbit
of `D.induce S` starting from `x ↦ D.parallelPeriodicOrbit c₀ 0 x.1` agrees pointwise with
`D.parallelPeriodicOrbit c₀` on `S`. -/
theorem sink_restriction_parallelOrbit_eq [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    {S : Set V} [Fintype S]
    (hclosed : ∀ u ∈ S, ∀ w : V, D.Adj u w → w ∈ S)
    (hnonsink : ∀ v : V, v ∉ S → ¬ (D.toSCC v).IsSink)
    (t : ℕ) (u : S) :
    (D.induce S).parallelOrbit (fun x : S ↦ D.parallelPeriodicOrbit c₀ 0 x.1) t u =
      D.parallelPeriodicOrbit c₀ t u.1 := by
  classical
  induction t generalizing u with
  | zero => rw [Digraph.parallelOrbit_zero]
  | succ t ih =>
    rw [Digraph.parallelOrbit_succ, D.parallelPeriodicOrbit_succ, Digraph.parallelStep_apply,
      Digraph.parallelStep_apply, sink_restriction_outDegree_eq D hclosed u, ih u]
    congr 1
    have hsplit : ∀ f : V → ℕ,
        (∑ y : V, f y) =
          (∑ y ∈ Finset.univ.filter (· ∈ S), f y) +
            ∑ y ∈ Finset.univ.filter (· ∉ S), f y := by
      intro f
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S) f).symm
    have hleft :
        (∑ x ∈ @Finset.filter S (fun x ↦ (D.induce S).Adj x u) (Classical.decPred _) Finset.univ,
          if (D.induce S).outDegree x ≤
              (D.induce S).parallelOrbit (fun y : S ↦ D.parallelPeriodicOrbit c₀ 0 y.1) t x then
            1 else 0) =
          ∑ x : S,
            if D.Adj x.1 u.1 then
              if D.outDegree x.1 ≤ D.parallelPeriodicOrbit c₀ t x.1 then 1 else 0
            else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Digraph.induce_adj, sink_restriction_outDegree_eq D hclosed x, ih x]
    have hright :
        (∑ y ∈ @Finset.filter V (fun y ↦ D.Adj y u.1) (Classical.decPred _) Finset.univ,
          if D.outDegree y ≤ D.parallelPeriodicOrbit c₀ t y then 1 else 0) =
          ∑ y : V,
            if D.Adj y u.1 then
              if D.outDegree y ≤ D.parallelPeriodicOrbit c₀ t y then 1 else 0
            else 0 := by
      rw [Finset.sum_filter]
    rw [hleft, hright, hsplit]
    have hzero_out :
        (∑ y ∈ Finset.univ.filter (· ∉ S),
          if D.Adj y u.1 then
            if D.outDegree y ≤ D.parallelPeriodicOrbit c₀ t y then 1 else 0
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hy_notMem : y ∉ S := (Finset.mem_filter.mp hy).2
      have hy_nf : ¬ (D.outDegree y ≤ D.parallelPeriodicOrbit c₀ t y) := by
        have h := nonsink_forever_passive D c₀ (hnonsink y hy_notMem) t
        rwa [Digraph.parallelFire_iff] at h
      simp [hy_nf]
    rw [hzero_out, add_zero]
    exact Finset.sum_bij (fun (x : S) _ ↦ x.1)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

/-- Restricting to a closed vertex set `S` whose complement consists of non-sink components starts
immediately in the periodic regime (`parallelPreperiod = 0`). -/
theorem sink_restriction_preperiod_eq_zero [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    {S : Set V} [Fintype S]
    (hclosed : ∀ u ∈ S, ∀ w : V, D.Adj u w → w ∈ S)
    (hnonsink : ∀ v : V, v ∉ S → ¬ (D.toSCC v).IsSink) :
    (D.induce S).parallelPreperiod (fun x : S ↦ D.parallelPeriodicOrbit c₀ 0 x.1) = 0 := by
  let cS : S → ℕ := fun x ↦ D.parallelPeriodicOrbit c₀ 0 x.1
  have hper : ∀ t ≥ 0,
      (D.induce S).parallelOrbit cS (t + D.parallelPeriod c₀) =
        (D.induce S).parallelOrbit cS t := by
    intro t _
    ext u
    rw [sink_restriction_parallelOrbit_eq D c₀ hclosed hnonsink (t + D.parallelPeriod c₀) u,
      sink_restriction_parallelOrbit_eq D c₀ hclosed hnonsink t u,
      D.parallelPeriodicOrbit_add_parallelPeriod c₀ t]
  exact Nat.eq_zero_of_le_zero
    ((D.induce S).parallelPreperiod_le_of_periodic (D.parallelPeriod_pos c₀) hper)

/-- **Sink-component restriction theorem**: if `S` is closed under outgoing arcs and every vertex
outside `S` belongs to a non-sink strongly connected component, then the induced subdigraph
`D.induce S` with initial configuration `x ↦ D.parallelPeriodicOrbit c₀ 0 x.1` has the exact same
minimal period as `D` starting from `c₀`. -/
theorem sink_restriction_period_eq [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    {S : Set V} [Fintype S]
    (hclosed : ∀ u ∈ S, ∀ w : V, D.Adj u w → w ∈ S)
    (hnonsink : ∀ v : V, v ∉ S → ¬ (D.toSCC v).IsSink) :
    (D.induce S).parallelPeriod (fun x : S ↦ D.parallelPeriodicOrbit c₀ 0 x.1) =
      D.parallelPeriod c₀ := by
  let cS : S → ℕ := fun x ↦ D.parallelPeriodicOrbit c₀ 0 x.1
  have hper : ∀ t ≥ 0,
      (D.induce S).parallelOrbit cS (t + D.parallelPeriod c₀) =
        (D.induce S).parallelOrbit cS t := by
    intro t _
    ext u
    rw [sink_restriction_parallelOrbit_eq D c₀ hclosed hnonsink (t + D.parallelPeriod c₀) u,
      sink_restriction_parallelOrbit_eq D c₀ hclosed hnonsink t u,
      D.parallelPeriodicOrbit_add_parallelPeriod c₀ t]
  refine (D.induce S).parallelPeriod_eq_of_periodic (D.parallelPeriod_pos c₀) hper ?_
  intro T' hT' hper'
  have hD_per : ∀ t ≥ D.parallelPreperiod c₀,
      D.parallelOrbit c₀ (t + T') = D.parallelOrbit c₀ t := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_assoc, ← D.parallelPeriodicOrbit_def, ← D.parallelPeriodicOrbit_def]
    ext v
    by_cases hv : v ∈ S
    · let u : S := ⟨v, hv⟩
      have hu := congrFun (hper' k (Nat.zero_le k)) u
      rw [sink_restriction_parallelOrbit_eq D c₀ hclosed hnonsink (k + T') u,
        sink_restriction_parallelOrbit_eq D c₀ hclosed hnonsink k u] at hu
      exact hu
    · rw [sink_restriction_periodicOrbit_eq_of_notMem D c₀ hclosed hnonsink hv (k + T'),
        sink_restriction_periodicOrbit_eq_of_notMem D c₀ hclosed hnonsink hv k]
  exact Nat.le_of_dvd hT' (D.parallelPeriod_dvd_of_periodic hT' hD_per)

/-- Under the non-sink complement assumption `hnonsink`, the total initial chip count on `D` is at
most the periodic-entry chip sum on `S` plus `∑ w ∉ S, (D.outDegree w - 1)`. -/
theorem sink_restriction_sum_le [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    {S : Set V} [Fintype S] [DecidablePred (· ∈ S)]
    (hnonsink : ∀ v : V, v ∉ S → ¬ (D.toSCC v).IsSink) :
    ∑ v : V, c₀ v ≤
      (∑ u : S, D.parallelPeriodicOrbit c₀ 0 u.1) +
        ∑ w ∈ Finset.univ.filter (· ∉ S), (D.outDegree w - 1) := by
  have hsum_eq : ∑ v : V, c₀ v = ∑ v : V, D.parallelPeriodicOrbit c₀ 0 v := by
    rw [D.parallelPeriodicOrbit_zero]
    exact (D.sum_parallelOrbit c₀ (D.parallelPreperiod c₀)).symm
  rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have hS :
      ∑ v ∈ Finset.univ.filter (· ∈ S), D.parallelPeriodicOrbit c₀ 0 v =
        ∑ u : S, D.parallelPeriodicOrbit c₀ 0 u.1 := by
    refine (Finset.sum_bij (fun (u : S) _ ↦ u.1)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hcomp :
      ∑ w ∈ Finset.univ.filter (· ∉ S), D.parallelPeriodicOrbit c₀ 0 w ≤
        ∑ w ∈ Finset.univ.filter (· ∉ S), (D.outDegree w - 1) := by
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hlt := nonsink_periodicOrbit_lt_outDegree D c₀ (hnonsink w (Finset.mem_filter.mp hw).2) 0
    omega
  rw [hS]
  exact Nat.add_le_add_left hcomp _

end SinkRestriction

end Papers.arxiv_2407_15889
