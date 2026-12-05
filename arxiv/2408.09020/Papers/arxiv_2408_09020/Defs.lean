/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camino Balbuena, Peter Dankelmann, "On the
   Edge-Connectivity of the Square of a Graph", arXiv:2408.09020,
   https://arxiv.org/abs/2408.09020. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.EdgeConnectivity.MaximalEdgeConnectivity
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Shared Definitions, Graph-Power Helpers, and Cut Decomposition for `arXiv:2408.09020`

Shared setup for Camino Balbuena and Peter Dankelmann, *"On the Edge-Connectivity of the Square
of a Graph"* (`arXiv:2408.09020`, `main.tex` Sections 1–2):

1. **Background results**: `theo_chartrand` (`theo:Chartrand`, real and natural forms),
   `la_hamidoune_repaired` (`la:hamidoune` for minimal edge-cuts), and
   `la_hamidoune_counterexample` (sharpness counterexample showing raw edge-cuts require
   minimality).
2. **Square-graph API (`G.graphPower 2`)**: adjacency characterization (`graphPower_two_adj_iff`),
   inclusion `G ≤ G.graphPower 2`, connectedness preservation, closed neighborhoods as cliques in
   `G²`, minimum-degree positivity, and 2-edge-connectivity of `G²` for connected graphs on `≥ 3`
   vertices.
3. **Cut decomposition and incidence counts**: `boundaryIncident`, `inc`, sum-of-incidences
   bounds, closed-neighborhood split crossing bounds, and `exists_square_minCut_decomp`.

## Source correspondence

`main.tex` (`arXiv:2408.09020`):
* Section 1: `theo_chartrand`, `theo_chartrand_edgeConnectivity`,
  `theo_chartrand_real`.
* Section 2: `boundaryIncident`, `inc`,
  `exists_square_minCut_decomp`.
* Section 3: `la_hamidoune_repaired`, `la_hamidoune_counterexample`.

## Formalization Notes

* `\label{la:hamidoune}` (`main.tex` L212–217) is stated for any edge-cut `S ⊆ E(G)` with
  `|S| < δ(G)`, which fails for non-minimal edge-cuts (`la_hamidoune_counterexample`). The
  repaired minimal-cut statement (`la_hamidoune_repaired`) suffices for all downstream uses.
-/

public section

open Finset

namespace Papers.arxiv_2408_09020

/-! ### 1. Background Results: Chartrand's Theorem and Hamidoune's Lemma -/

section Background

variable {V : Type*}

/-- **Chartrand's Theorem (1966)**: every finite simple graph of
order `n` with `n ≤ 2 * δ(G) + 1` is maximally edge-connected. -/
theorem theo_chartrand [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V ≤ 2 * G.minDegree + 1) :
    G.IsMaximallyEdgeConnected :=
  SimpleGraph.isMaximallyEdgeConnected_of_card_le_two_mul_minDegree_add_one hcard

/-- **Chartrand's Theorem (1966)** in equality form `λ(G) = δ(G)` on graphs with `|V| ≥ 2`. -/
theorem theo_chartrand_edgeConnectivity [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nontrivial V] (hcard : Fintype.card V ≤ 2 * G.minDegree + 1) :
    G.edgeConnectivity = G.minDegree :=
  SimpleGraph.edgeConnectivity_eq_minDegree_of_card_le_two_mul_minDegree_add_one hcard

/-- **Chartrand's Theorem (1966)** with the real-valued inequality `δ(G) ≥ (n - 1) / 2` from
`main.tex` L107. -/
theorem theo_chartrand_real [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nontrivial V] (hdeg : ((Fintype.card V : ℝ) - 1) / 2 ≤ G.minDegree) :
    G.edgeConnectivity = G.minDegree := by
  refine theo_chartrand_edgeConnectivity ?_
  have hnat : (Fintype.card V : ℝ) ≤ 2 * (G.minDegree : ℝ) + 1 := by linarith
  exact_mod_cast hnat

/-- **Hamidoune's Lemma (1980, minimal-cut repair)**: in a finite
connected graph `G`, if `S` is a minimal edge-cut with `|S| < δ(G)`, then every component of
`G - S` contains an interior vertex incident with no edge in `S`. -/
theorem la_hamidoune_repaired [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {S : Finset (Sym2 V)}
    (hmin : G.IsMinimalEdgeCut (S : Set (Sym2 V))) (hS : S.card < G.minDegree) (w : V) :
    ∃ v : V, (G.deleteEdges (S : Set (Sym2 V))).Reachable w v ∧ ∀ e ∈ S, v ∉ e :=
  hconn.exists_interior_vertex_of_isMinimalEdgeCut_lt_minDegree hmin hS w

/-- Disproof of the unminimized statement of `\label{la:hamidoune}` (`main.tex` L212–217): two
`K₅`'s joined by a bridge on `Fin 10` admit a non-minimal edge-cut `S` of size `3 < 4 = δ(G)`
whose component `{0, 1, 2, 3, 4}` has zero interior vertices. -/
theorem la_hamidoune_counterexample :
    ∃ (G : SimpleGraph (Fin 10)) (_ : DecidableRel G.Adj) (S : Finset (Sym2 (Fin 10))),
      G.Connected ∧ G.IsEdgeCut (S : Set (Sym2 (Fin 10))) ∧ S.card < G.minDegree ∧
      ∃ w : Fin 10, ∀ v : Fin 10,
        (G.deleteEdges (S : Set (Sym2 (Fin 10)))).Reachable w v → ∃ e ∈ S, v ∈ e :=
  SimpleGraph.exists_isEdgeCut_no_interior_vertex_fin10

end Background

/-! ### 2. Square-Graph Helpers (`G.graphPower 2`) -/

section SquareHelpers

variable {V : Type*}

/-- Every graph embeds as a spanning subgraph of its square `G.graphPower 2`. -/
theorem le_graphPower_two (G : SimpleGraph V) : G ≤ G.graphPower 2 := by
  intro u v huv
  rw [SimpleGraph.graphPower_adj]
  exact ⟨huv.ne, le_trans (SimpleGraph.edist_le huv.toWalk) (by simp)⟩

/-- The square of a connected graph is connected. -/
theorem connected_graphPower_two {G : SimpleGraph V} (hconn : G.Connected) :
    (G.graphPower 2).Connected :=
  hconn.mono (le_graphPower_two G)

/-- Explicit path-of-length-at-most-2 characterization of adjacency in `G.graphPower 2`. -/
theorem graphPower_two_adj_iff {G : SimpleGraph V} {u v : V} :
    (G.graphPower 2).Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v) := by
  rw [SimpleGraph.graphPower_adj]
  refine ⟨fun ⟨hne, hed⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩⟩
  · have hnt : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hnt
    have hlen : p.length ≤ 2 := by
      have : (p.length : ℕ∞) ≤ 2 := hp ▸ hed
      exact_mod_cast this
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ w _ huw q =>
      cases q with
      | nil => exact Or.inl huw
      | @cons _ x _ hwx r =>
        cases r with
        | nil => exact Or.inr ⟨w, huw, hwx⟩
        | @cons _ _ _ _ _ => simp at hlen
  · rcases h with huv | ⟨w, huw, hwv⟩
    · exact le_trans (SimpleGraph.edist_le huv.toWalk) (by simp)
    · exact le_trans (SimpleGraph.edist_le (SimpleGraph.Walk.cons huw hwv.toWalk)) (by simp)

/-- The closed neighborhood `G.closedNeighborSet u` induces a clique in `G.graphPower 2`. -/
theorem isClique_closedNeighborSet_graphPower_two (G : SimpleGraph V) (u : V) :
    (G.graphPower 2).IsClique (G.closedNeighborSet u) := by
  intro x hx y hy hxy
  rw [SimpleGraph.mem_closedNeighborSet] at hx hy
  rw [graphPower_two_adj_iff]
  refine ⟨hxy, ?_⟩
  rcases hx with rfl | hux <;> rcases hy with rfl | huy
  · exact absurd rfl hxy
  · exact Or.inl huy
  · exact Or.inl hux.symm
  · exact Or.inr ⟨u, hux.symm, huy⟩

/-- Every connected finite graph on at least two vertices has minimum degree at least `1`. -/
theorem minDegree_pos_of_connected_nontrivial [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] :
    1 ≤ G.minDegree := by
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact absurd rfl hvw
  | @cons _ u _ hvu _ => exact hvu.degree_pos_left

/-- The square of any finite connected graph on at least `3` vertices is `2`-edge-connected. -/
theorem graphPower_two_isEdgeConnected_two [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    (G.graphPower 2).IsEdgeConnected 2 := by
  classical
  let H := G.graphPower 2
  have hstep : ∀ (A : Finset V) (u v : V), u ∈ A → v ∉ A → G.Adj u v →
      2 ≤ (H.edgeBoundaryFinset A).card := by
    intro A u v huA hvA huv
    have hthird : ∃ w : V, w ≠ u ∧ w ≠ v := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {u, v} := fun w _ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hwu : w = u
        · exact Or.inl hwu
        · exact Or.inr (hall w hwu)
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [Finset.card_univ] at this
      omega
    obtain ⟨w, hwu, hwv⟩ := hthird
    have hleave : ∃ x ∈ ({u, v} : Finset V), ∃ z ∉ ({u, v} : Finset V), G.Adj x z := by
      by_contra hnone
      push Not at hnone
      obtain ⟨p⟩ := hconn.preconnected u w
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart ({u, v} : Set V)
        (by simp) (by simp [hwu, hwv])
      exact hnone d.fst (by simpa using hd1) d.snd (by simpa using hd2) d.adj
    obtain ⟨x, hx, z, hz, hxz⟩ := hleave
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz
    push Not at hz
    obtain ⟨hzu, hzv⟩ := hz
    have he1 : s(u, v) ∈ H.edgeBoundaryFinset A :=
      SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr
        ⟨le_graphPower_two G huv, Or.inl ⟨huA, hvA⟩⟩
    have hextra : ∃ e' ∈ H.edgeBoundaryFinset A, e' ≠ s(u, v) := by
      rcases hx with hxu | hxv
      · subst hxu
        by_cases hzA : z ∈ A
        · refine ⟨s(z, v), SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr
            ⟨graphPower_two_adj_iff.mpr ⟨hzv, Or.inr ⟨x, hxz.symm, huv⟩⟩, Or.inl ⟨hzA, hvA⟩⟩,
            fun h ↦ ?_⟩
          rcases Sym2.eq_iff.mp h with ⟨hz_x, _⟩ | ⟨hz_v, _⟩
          · exact hzu hz_x
          · exact hzv hz_v
        · refine ⟨s(x, z), SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr
            ⟨le_graphPower_two G hxz, Or.inl ⟨huA, hzA⟩⟩, fun h ↦ ?_⟩
          rcases Sym2.eq_iff.mp h with ⟨_, hzv'⟩ | ⟨hxv', _⟩
          · exact hzv hzv'
          · exact huv.ne hxv'
      · subst hxv
        by_cases hzA : z ∈ A
        · refine ⟨s(z, x), SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr
            ⟨le_graphPower_two G hxz.symm, Or.inl ⟨hzA, hvA⟩⟩, fun h ↦ ?_⟩
          rcases Sym2.eq_iff.mp h with ⟨hzu', _⟩ | ⟨hzx', _⟩
          · exact hzu hzu'
          · exact hzv hzx'
        · refine ⟨s(u, z), SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr
            ⟨graphPower_two_adj_iff.mpr ⟨hzu.symm, Or.inr ⟨x, huv, hxz⟩⟩, Or.inl ⟨huA, hzA⟩⟩,
            fun h ↦ ?_⟩
          rcases Sym2.eq_iff.mp h with ⟨_, hzx'⟩ | ⟨hux', _⟩
          · exact hzv hzx'
          · exact huv.ne hux'
    obtain ⟨e', he', hne⟩ := hextra
    have hsub : ({s(u, v), e'} : Finset (Sym2 V)) ⊆ H.edgeBoundaryFinset A := by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl <;> assumption
    have hcard2 : ({s(u, v), e'} : Finset (Sym2 V)).card = 2 := Finset.card_pair hne.symm
    exact hcard2 ▸ Finset.card_le_card hsub
  change H.IsEdgeConnected ((2 : ℕ) : ℕ∞)
  rw [SimpleGraph.isEdgeConnected_iff_forall_card_edgeBoundaryFinset]
  intro A hA hAc
  have h1 : 1 ≤ (G.edgeBoundaryFinset A).card :=
    (SimpleGraph.isEdgeConnected_one.mpr hconn.preconnected).le_card_edgeBoundaryFinset hA hAc
  obtain ⟨e, he⟩ := Finset.card_pos.mp h1
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨huv, ⟨huA, hvA⟩ | ⟨hvA, huA⟩⟩ := SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp he
    · exact hstep A u v huA hvA huv
    · exact hstep A v u hvA huA huv.symm

end SquareHelpers

/-! ### 3. Section 2 Cut Notation, Incidences, and Minimum-Cut Decomposition -/

section CutSetup

variable {V : Type*}

private lemma finset_sdiff_compl [Fintype V] [DecidableEq V] (A B : Finset V) :
    A \ Bᶜ = A ∩ B := by
  ext x
  simp

/-- Vertices in `W` incident with at least one edge in `S` (`A`, `B`, `A'`, `B'` in
`main.tex` L186–194). -/
def boundaryIncident [DecidableEq V] (S : Finset (Sym2 V)) (W : Finset V) : Finset V :=
  W.filter fun v ↦ ∃ e ∈ S, v ∈ e

/-- Definitional unfolding of `boundaryIncident`. -/
theorem boundaryIncident_def [DecidableEq V] (S : Finset (Sym2 V)) (W : Finset V) :
    boundaryIncident S W = W.filter fun v ↦ ∃ e ∈ S, v ∈ e := by rfl

/-- Membership characterization for `boundaryIncident`. -/
@[simp, grind =]
theorem mem_boundaryIncident [DecidableEq V] {S : Finset (Sym2 V)} {W : Finset V} {v : V} :
    v ∈ boundaryIncident S W ↔ v ∈ W ∧ ∃ e ∈ S, v ∈ e := by
  simp [boundaryIncident_def]

/-- `boundaryIncident S W` is a subset of `W`. -/
theorem boundaryIncident_subset [DecidableEq V] (S : Finset (Sym2 V)) (W : Finset V) :
    boundaryIncident S W ⊆ W := fun _ hv ↦ (mem_boundaryIncident.mp hv).1

/-- Monotonicity of `boundaryIncident` in the edge set `S`. -/
theorem boundaryIncident_mono [DecidableEq V] {S₁ S₂ : Finset (Sym2 V)} (hS : S₁ ⊆ S₂)
    (W : Finset V) :
    boundaryIncident S₁ W ⊆ boundaryIncident S₂ W := by
  intro v hv
  obtain ⟨hvW, e, he, hve⟩ := mem_boundaryIncident.mp hv
  exact mem_boundaryIncident.mpr ⟨hvW, e, hS he, hve⟩

/-- Number of edges in `F` incident with vertex `v` (`\mathrm{inc}(v, S')` in `main.tex`
L671). -/
def inc [DecidableEq V] (v : V) (F : Finset (Sym2 V)) : ℕ :=
  (F.filter (v ∈ ·)).card

/-- Definitional unfolding of `inc`. -/
theorem inc_def [DecidableEq V] (v : V) (F : Finset (Sym2 V)) :
    inc v F = (F.filter (v ∈ ·)).card := by rfl

/-- `inc v F = 0` iff `v` is incident with no edge of `F`. -/
@[simp, grind =]
theorem inc_eq_zero_iff [DecidableEq V] {v : V} {F : Finset (Sym2 V)} :
    inc v F = 0 ↔ ∀ e ∈ F, v ∉ e := by
  simp [inc_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- `0 < inc v F` iff `v` is incident with some edge of `F`. -/
theorem inc_pos_iff [DecidableEq V] {v : V} {F : Finset (Sym2 V)} :
    0 < inc v F ↔ ∃ e ∈ F, v ∈ e := by
  simp [inc_def, Finset.card_pos, Finset.Nonempty]

/-- For `v ∈ W`, `inc v (G.edgeBoundaryFinset W)` equals `(G.neighborFinset v \ W).card`. -/
theorem inc_edgeBoundaryFinset_of_mem [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Finset V} {v : V} (hv : v ∈ W) :
    inc v (G.edgeBoundaryFinset W) = (G.neighborFinset v \ W).card := by
  rw [inc_def]
  symm
  refine Finset.card_bij (fun w _ ↦ s(v, w)) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
    exact Finset.mem_filter.mpr
      ⟨SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hw.1, Or.inl ⟨hv, hw.2⟩⟩,
        Sym2.mem_mk_left v w⟩
  · intro w₁ hw₁ w₂ hw₂ h
    rw [Finset.mem_sdiff] at hw₁
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · exact absurd hv hw₁.2
  · intro e he
    rw [Finset.mem_filter] at he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hxy, hcr⟩ := SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp he.1
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · refine ⟨y, ?_, rfl⟩
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
        refine ⟨hxy, ?_⟩
        rcases hcr with ⟨_, hy⟩ | ⟨hy, hx⟩
        · exact hy
        · exact absurd hv hx
      · refine ⟨x, ?_, Sym2.eq_swap⟩
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
        refine ⟨hxy.symm, ?_⟩
        rcases hcr with ⟨hx, hy⟩ | ⟨_, hx⟩
        · exact absurd hv hy
        · exact hx

/-- For `v ∉ W`, `inc v (G.edgeBoundaryFinset W)` equals `(G.neighborFinset v ∩ W).card`. -/
theorem inc_edgeBoundaryFinset_of_notMem [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Finset V} {v : V} (hv : v ∉ W) :
    inc v (G.edgeBoundaryFinset W) = (G.neighborFinset v ∩ W).card := by
  rw [← SimpleGraph.edgeBoundaryFinset_compl,
    inc_edgeBoundaryFinset_of_mem (Finset.mem_compl.mpr hv), finset_sdiff_compl]

/-- If every edge in `F` has at most one endpoint in `W`, then summing `inc v F` over `U ⊆ W`
is at most `F.card`. -/
theorem sum_inc_le_card [DecidableEq V] {F : Finset (Sym2 V)} {W U : Finset V} (hUW : U ⊆ W)
    (hno : ∀ e ∈ F, ¬ ∀ x ∈ e, x ∈ W) :
    ∑ v ∈ U, inc v F ≤ F.card := by
  have hdisj : (U : Set V).PairwiseDisjoint fun v ↦ F.filter (v ∈ ·) := by
    intro v₁ hv₁ v₂ hv₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_filter] at he₁ he₂
    apply hno e he₁.1
    intro x hx
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [Sym2.mem_iff] at hx
      have h1 := Sym2.mem_iff.mp he₁.2
      have h2 := Sym2.mem_iff.mp he₂.2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · rcases hx with rfl | rfl
        · exact hUW hv₁
        · exact hUW hv₂
      · rcases hx with rfl | rfl
        · exact hUW hv₂
        · exact hUW hv₁
      · exact absurd rfl hne
  have hsub : U.biUnion (fun v ↦ F.filter (v ∈ ·)) ⊆ F := by
    intro e he
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp hv).1
  simpa only [inc_def, ← Finset.card_biUnion hdisj] using Finset.card_le_card hsub

/-- Every edge of `G` crossing `W` is an edge of `G²` crossing `W`. -/
theorem edgeBoundaryFinset_subset_square [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj] (W : Finset V) :
    G.edgeBoundaryFinset W ⊆ (G.graphPower 2).edgeBoundaryFinset W := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hxy, hcr⟩ := SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp he
    exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨le_graphPower_two G hxy, hcr⟩

/-- Left boundary vertices of `G.edgeBoundaryFinset W` are vertices in `W` having a neighbor in
`G` outside `W`. -/
theorem mem_boundaryIncident_left_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Finset V} {u : V} :
    u ∈ boundaryIncident (G.edgeBoundaryFinset W) W ↔
      u ∈ W ∧ (G.neighborFinset u \ W).Nonempty := by
  rw [mem_boundaryIncident]
  refine and_congr_right fun huW ↦ ⟨?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · rintro ⟨e, he, hue⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hxy, hcr⟩ := SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp he
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · refine ⟨y, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hxy, ?_⟩⟩
        rcases hcr with ⟨_, hy⟩ | ⟨hy, hx⟩
        · exact hy
        · exact absurd huW hx
      · refine ⟨x, Finset.mem_sdiff.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm, ?_⟩⟩
        rcases hcr with ⟨hx, hy⟩ | ⟨_, hx⟩
        · exact absurd huW hy
        · exact hx
  · rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨s(u, w), SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hw.1, Or.inl ⟨huW, hw.2⟩⟩,
      Sym2.mem_mk_left u w⟩

/-- Right boundary vertices of `G.edgeBoundaryFinset W` are vertices outside `W` having a
neighbor in `G` inside `W`. -/
theorem mem_boundaryIncident_right_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Finset V} {u : V} :
    u ∈ boundaryIncident (G.edgeBoundaryFinset W) Wᶜ ↔
      u ∉ W ∧ (G.neighborFinset u ∩ W).Nonempty := by
  rw [← SimpleGraph.edgeBoundaryFinset_compl, mem_boundaryIncident_left_iff,
    Finset.mem_compl, finset_sdiff_compl]

/-- If `G` is connected and `W` is nonempty and proper,
`boundaryIncident (G.edgeBoundaryFinset W) W` is nonempty. -/
theorem boundaryIncident_left_nonempty [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {W : Finset V} (hW : W.Nonempty)
    (hWc : Wᶜ.Nonempty) :
    (boundaryIncident (G.edgeBoundaryFinset W) W).Nonempty := by
  have hcard : 1 ≤ (G.edgeBoundaryFinset W).card :=
    (SimpleGraph.isEdgeConnected_one.mpr hconn.preconnected).le_card_edgeBoundaryFinset hW hWc
  obtain ⟨e, he⟩ := Finset.card_pos.mp hcard
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨_, ⟨hx, _⟩ | ⟨hy, _⟩⟩ := SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp he
    · exact ⟨x, mem_boundaryIncident.mpr ⟨hx, s(x, y), he, Sym2.mem_mk_left x y⟩⟩
    · exact ⟨y, mem_boundaryIncident.mpr ⟨hy, s(x, y), he, Sym2.mem_mk_right x y⟩⟩

/-- If `G` is connected and `W` is nonempty and proper,
`boundaryIncident (G.edgeBoundaryFinset W) Wᶜ` is nonempty. -/
theorem boundaryIncident_right_nonempty [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {W : Finset V} (hW : W.Nonempty)
    (hWc : Wᶜ.Nonempty) :
    (boundaryIncident (G.edgeBoundaryFinset W) Wᶜ).Nonempty := by
  rw [← SimpleGraph.edgeBoundaryFinset_compl]
  exact boundaryIncident_left_nonempty hconn hWc (by simpa using hW)

/-- Partition identity `|N_G[u] ∩ V₁| + |N_G[u] ∩ V₁ᶜ| = deg_G(u) + 1`. -/
theorem card_closedNeighborFinset_inter_add_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (V₁ : Finset V) :
    (G.closedNeighborFinset u ∩ V₁).card + (G.closedNeighborFinset u ∩ V₁ᶜ).card =
      G.degree u + 1 := by
  have hsplit : (G.closedNeighborFinset u ∩ V₁).card + (G.closedNeighborFinset u ∩ V₁ᶜ).card =
      (G.closedNeighborFinset u).card := by
    rw [← Finset.sdiff_eq_inter_compl]
    exact Finset.card_inter_add_card_sdiff _ _
  rw [hsplit, SimpleGraph.closedNeighborFinset_def,
    Finset.card_insert_of_notMem (SimpleGraph.notMem_neighborFinset_self (G := G) (v := u)),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- The edges of `H = G²` crossing `V₁` inside `N_G[u]` have cardinality
`|N_G[u] ∩ V₁| * |N_G[u] ∩ V₁ᶜ|`. -/
theorem card_square_edgeBoundaryFinset_filter_closedNeighbor [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.graphPower 2).Adj] (u : V) (V₁ : Finset V) :
    (((G.graphPower 2).edgeBoundaryFinset V₁).filter
      fun e ↦ ∀ x ∈ e, x ∈ G.closedNeighborFinset u).card =
      (G.closedNeighborFinset u ∩ V₁).card * (G.closedNeighborFinset u ∩ V₁ᶜ).card := by
  classical
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_product, Finset.mem_inter, Finset.mem_inter, Finset.mem_compl] at hp
    have hne : x ≠ y := fun h ↦ hp.2.2 (h ▸ hp.1.2)
    have hadj : (G.graphPower 2).Adj x y :=
      isClique_closedNeighborSet_graphPower_two G u
        ((SimpleGraph.coe_closedNeighborFinset G u) ▸ hp.1.1)
        ((SimpleGraph.coe_closedNeighborFinset G u) ▸ hp.2.1) hne
    refine Finset.mem_filter.mpr
      ⟨SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj, Or.inl ⟨hp.1.2, hp.2.2⟩⟩, ?_⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hp.1.1
    · exact hp.2.1
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h
    rw [Finset.mem_product, Finset.mem_inter, Finset.mem_inter, Finset.mem_compl] at hp₁ hp₂
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp₁.1.2 hp₂.2.2
  · intro e he
    rw [Finset.mem_filter] at he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨_, hcr⟩ := SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp he.1
      have hx : x ∈ G.closedNeighborFinset u := he.2 x (Sym2.mem_mk_left x y)
      have hy : y ∈ G.closedNeighborFinset u := he.2 y (Sym2.mem_mk_right x y)
      rcases hcr with ⟨hx1, hy1⟩ | ⟨hy1, hx1⟩
      · refine ⟨⟨x, y⟩, Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hx, hx1⟩,
          Finset.mem_inter.mpr ⟨hy, Finset.mem_compl.mpr hy1⟩⟩, rfl⟩
      · refine ⟨⟨y, x⟩, Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hy, hy1⟩,
          Finset.mem_inter.mpr ⟨hx, Finset.mem_compl.mpr hx1⟩⟩, Sym2.eq_swap⟩

/-- Canonical minimum-cut decomposition of `H = G²` when `G` is finite connected and `G²` is not
maximally edge-connected (`main.tex` L181–195), providing the two complementary components
`V₁, V₁ᶜ`, the minimum edge-cut `S = H.edgeBoundaryFinset V₁` of size `< δ(H)`, and interior
vertices `v₁ ∈ V₁`, `v₂ ∈ V₁ᶜ`. -/
theorem exists_square_minCut_decomp [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel (G.graphPower 2).Adj] (hconn : G.Connected)
    (hnot : ¬ (G.graphPower 2).IsMaximallyEdgeConnected) :
    ∃ (V₁ : Finset V) (S : Finset (Sym2 V)),
      Nontrivial V ∧
      V₁.Nonempty ∧ V₁ᶜ.Nonempty ∧
      S = (G.graphPower 2).edgeBoundaryFinset V₁ ∧
      (G.graphPower 2).IsMinEdgeCut (S : Set (Sym2 V)) ∧
      (G.graphPower 2).IsMinimalEdgeCut (S : Set (Sym2 V)) ∧
      (S.card : ℕ∞) = (G.graphPower 2).edgeConnectivity ∧
      S.card < (G.graphPower 2).minDegree ∧
      (∀ x y, ((G.graphPower 2).deleteEdges (S : Set (Sym2 V))).Reachable x y ↔
        (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∉ V₁ ∧ y ∉ V₁)) ∧
      (∃ v₁ ∈ V₁, ∀ e ∈ S, v₁ ∉ e) ∧
      (∃ v₂ ∈ V₁ᶜ, ∀ e ∈ S, v₂ ∉ e) := by
  let H := G.graphPower 2
  have hnt : Nontrivial V := SimpleGraph.IsMaximallyEdgeConnected.nontrivial_of_not hnot
  have hHconn : H.Connected := connected_graphPower_two hconn
  obtain ⟨S, hmin, hScard⟩ :=
    SimpleGraph.exists_isMinEdgeCut_encard_eq_edgeConnectivity (G := H)
  have hminimal : H.IsMinimalEdgeCut (S : Set (Sym2 V)) :=
    hmin.isMinimalEdgeCut (Finset.finite_toSet S)
  have hlt : S.card < H.minDegree := by
    have hlt_enat := (SimpleGraph.not_isMaximallyEdgeConnected_iff H).mp hnot
    rw [← hScard] at hlt_enat
    exact_mod_cast hlt_enat
  obtain ⟨V₁, hV₁, hV₁c, hreach, hSeq⟩ := hHconn.two_component_finset_of_isMinimalEdgeCut hminimal
  obtain ⟨u₁⟩ := hV₁
  obtain ⟨u₂⟩ := hV₁c
  obtain ⟨v₁, hr₁, hint₁⟩ :=
    hHconn.exists_interior_vertex_of_isMinimalEdgeCut_lt_minDegree hminimal hlt u₁
  obtain ⟨v₂, hr₂, hint₂⟩ :=
    hHconn.exists_interior_vertex_of_isMinimalEdgeCut_lt_minDegree hminimal hlt u₂
  have hv₁ : v₁ ∈ V₁ := by
    rcases (hreach u₁ v₁).mp hr₁ with ⟨_, hv⟩ | ⟨hu, _⟩
    · exact hv
    · exact absurd ‹u₁ ∈ V₁› hu
  have hv₂ : v₂ ∈ V₁ᶜ := Finset.mem_compl.mpr fun hv ↦ by
    rcases (hreach u₂ v₂).mp hr₂ with ⟨hu, _⟩ | ⟨_, hv'⟩
    · exact absurd hu (Finset.mem_compl.mp ‹u₂ ∈ V₁ᶜ›)
    · exact hv' hv
  exact ⟨V₁, S, hnt, ⟨u₁, ‹u₁ ∈ V₁›⟩, ⟨u₂, ‹u₂ ∈ V₁ᶜ›⟩, hSeq, hmin, hminimal, hScard, hlt,
    hreach, ⟨v₁, hv₁, hint₁⟩, ⟨v₂, hv₂, hint₂⟩⟩

end CutSetup

end Papers.arxiv_2408_09020
