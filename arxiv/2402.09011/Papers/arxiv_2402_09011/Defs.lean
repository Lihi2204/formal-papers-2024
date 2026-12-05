module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Gil, "Improved Deterministic
   Distributed Maximum Weight Independent Set Approximation in Sparse Graphs", arXiv:2402.09011,
   https://arxiv.org/abs/2402.09011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions, MWIS LP Duality, Arboricity, and CONGEST Model for `arXiv:2402.09011`

This module provides the foundational definitions and API lemmas for formalizing Yuval Gil's
paper *"Improved Deterministic Distributed Maximum Weight Independent Set Approximation in Sparse
Graphs"* (`arXiv:2402.09011`, Section 2 `section:preliminaries`).

## Main definitions

* `weightSum`, `optMWIS`, `IsApproxMWIS`: vertex-subset weight sum, maximum weight independent set
  optimum `OPT(G)`, and `q`-approximation predicate.
* `IsFeasibleDual`, `dualObj`: dual linear program feasibility and objective for MWIS.
* `largerNeighbors`, `smallerNeighbors`, `IsProperNodeColoring`, `IsBetaBoundedColoring`:
  `β`-bounded node colorings into any linearly ordered color type.
* `HasForestPartition`, `arboricity`, `IsArbdefectiveColoring`: edge-disjoint forest partitions,
  graph arboricity, and `d`-arbdefective colorings.
* `digraphUndirected`, `digraphOutNeighbors`, `HasOutDegreeBound`: loopless directed graphs,
  underlying undirected graphs, and out-degree bounds.
* `HasCongestBandwidth`, `ProtocolHasCongestBandwidth`: explicit injective encoding certificate
  witnessing that a synchronous `Cslib.Distributed.LocalGraph.BroadcastProtocol` (and hence
  `PortProtocol`) sends at most `maxWords` bounded integer words (`< intBound`) plus at most
  `maxReals` real weight/dual values per message per round (`CONGEST` model).

## Main results

* `optMWIS_le_dualObj`: weak LP duality for MWIS (`main.tex:237`).
* `two_mul_dualObj`: handshaking identity `2 * ∑ e ∈ E, y e = ∑ v, ∑ u ∈ N(v), y s(u, v)`.
* `arboricity_le_of_acyclic_outdeg`: any proper coloring into a linear order with at most `q`
  larger-colored neighbors per vertex witnesses `arboricity G ≤ q`.
* `arboricity_sup_le`, `arboricity_induce_le`, `arboricity_le_maxDegree`,
  `sum_degrees_le_two_mul_arboricity_mul`: structural arboricity bounds.
* `protocolHasCongestBandwidth_seq`: closure of CONGEST bandwidth under protocol composition.
-/

public section

namespace Papers.arxiv_2402_09011

open Cslib.Distributed.LocalGraph Finset

/-! ### 1. Maximum Weight Independent Set and Weak LP Duality -/

section MWIS

variable {V : Type*}

/-- Total weight `w(X) = ∑ v ∈ X, w(v)` of a finite vertex subset `X`. -/
@[expose] def weightSum (w : V → ℝ) (X : Finset V) : ℝ :=
  ∑ v ∈ X, w v

theorem weightSum_eq_sum (w : V → ℝ) (X : Finset V) :
    weightSum w X = ∑ v ∈ X, w v :=
  rfl

theorem weightSum_map {W : Type*} (w : V → ℝ) (e : W ↪ V) (S : Finset W) :
    weightSum w (S.map e) = weightSum (w ∘ e) S :=
  Finset.sum_map S e w

theorem weightSum_coe_sort (w : V → ℝ) (X : Finset V) :
    weightSum w X = weightSum (fun v : ↥(X : Set V) => w v.1) Finset.univ :=
  (Finset.sum_coe_sort X w).symm

theorem weightSum_const (c : ℝ) (X : Finset V) :
    weightSum (fun _ => c) X = (X.card : ℝ) * c := by
  simp [weightSum]

@[simp]
theorem weightSum_empty (w : V → ℝ) : weightSum w ∅ = 0 := by
  simp [weightSum]

theorem weightSum_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (X : Finset V) :
    0 ≤ weightSum w X :=
  Finset.sum_nonneg fun v _ => hw v

theorem weightSum_mono {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {X Y : Finset V} (hXY : X ⊆ Y) :
    weightSum w X ≤ weightSum w Y :=
  Finset.sum_le_sum_of_subset_of_nonneg hXY fun v _ _ => hw v

theorem weightSum_union_disjoint [DecidableEq V] (w : V → ℝ) {X Y : Finset V}
    (h : Disjoint X Y) :
    weightSum w (X ∪ Y) = weightSum w X + weightSum w Y :=
  Finset.sum_union h

theorem weightSum_add (w₁ w₂ : V → ℝ) (X : Finset V) :
    weightSum (fun v => w₁ v + w₂ v) X = weightSum w₁ X + weightSum w₂ X :=
  Finset.sum_add_distrib

theorem weightSum_congr {w₁ w₂ : V → ℝ} {X : Finset V} (h : ∀ v ∈ X, w₁ v = w₂ v) :
    weightSum w₁ X = weightSum w₂ X :=
  Finset.sum_congr rfl h

/-- The finite collection of all independent vertex subsets of a finite simple graph `G`. -/
def indepFinsets [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset V) :=
  Finset.univ.filter fun X : Finset V => G.IsIndepSet (X : Set V)

theorem mem_indepFinsets [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} :
    X ∈ indepFinsets G ↔ G.IsIndepSet (X : Set V) := by
  simp [indepFinsets]

theorem empty_mem_indepFinsets [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∅ ∈ indepFinsets G := by
  rw [mem_indepFinsets]
  simp [SimpleGraph.IsIndepSet]

theorem indepFinsets_nonempty [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (indepFinsets G).Nonempty :=
  ⟨∅, empty_mem_indepFinsets G⟩

/-- The weight `OPT(G)` of a maximum weight independent set in a finite simple graph `G`. -/
noncomputable def optMWIS [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : ℝ :=
  (indepFinsets G).sup' (indepFinsets_nonempty G) (weightSum w)

theorem weightSum_le_optMWIS [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → ℝ} {X : Finset V} (hX : G.IsIndepSet (X : Set V)) :
    weightSum w X ≤ optMWIS G w :=
  Finset.le_sup' (weightSum w) (mem_indepFinsets.2 hX)

theorem optMWIS_le_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → ℝ} {B : ℝ} :
    optMWIS G w ≤ B ↔ ∀ X : Finset V, G.IsIndepSet (X : Set V) → weightSum w X ≤ B := by
  simp only [optMWIS, Finset.sup'_le_iff, mem_indepFinsets]

theorem exists_isIndepSet_weightSum_eq_optMWIS [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    ∃ X : Finset V, G.IsIndepSet (X : Set V) ∧ weightSum w X = optMWIS G w := by
  obtain ⟨X, hXmem, hXeq⟩ :=
    Finset.exists_mem_eq_sup' (indepFinsets_nonempty G) (weightSum w)
  exact ⟨X, mem_indepFinsets.1 hXmem, hXeq.symm⟩

theorem optMWIS_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) :
    0 ≤ optMWIS G w := by
  simpa using weightSum_le_optMWIS (G := G) (w := w) (X := ∅) (by simp [SimpleGraph.IsIndepSet])

theorem optMWIS_le_weightSum_univ [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    optMWIS G w ≤ weightSum w Finset.univ :=
  optMWIS_le_iff.2 fun X _ => weightSum_mono hw (Finset.subset_univ X)

theorem optMWIS_anti [Fintype V] [DecidableEq V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) (w : V → ℝ) :
    optMWIS G w ≤ optMWIS H w :=
  optMWIS_le_iff.2 fun _ hX =>
    weightSum_le_optMWIS fun _ hu _ hv hne huv => hX hu hv hne (hHG huv)

theorem optMWIS_congr_weights [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w₁ w₂ : V → ℝ} (h : ∀ v, w₁ v = w₂ v) :
    optMWIS G w₁ = optMWIS G w₂ := by
  have heq : w₁ = w₂ := funext h
  rw [heq]

/-- A vertex subset `X` is a `q`-approximation for MWIS on `(G, w)` if it is an independent set
satisfying `OPT(G) ≤ q * w(X)` (`main.tex:235`). -/
@[expose] def IsApproxMWIS [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (q : ℝ) (X : Finset V) : Prop :=
  G.IsIndepSet (X : Set V) ∧ optMWIS G w ≤ q * weightSum w X

theorem isApproxMWIS_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → ℝ} {q : ℝ} {X : Finset V} :
    IsApproxMWIS G w q X ↔ G.IsIndepSet (X : Set V) ∧ optMWIS G w ≤ q * weightSum w X :=
  Iff.rfl

theorem IsApproxMWIS.mono_ratio [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂)
    {X : Finset V} (hX : IsApproxMWIS G w q₁ X) :
    IsApproxMWIS G w q₂ X :=
  ⟨hX.1, hX.2.trans (mul_le_mul_of_nonneg_right hq (weightSum_nonneg hw X))⟩

/-! #### Dual LP and Weak Duality -/

/-- A dual edge assignment `y : Sym2 V → ℝ` is feasible for `(G, w)` if `y e ≥ 0` on every edge
and `∑ u ∈ N(v), y s(u, v) ≥ w(v)` for every vertex `v` (`main.tex:237`). -/
@[expose] def IsFeasibleDual [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (y : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ y e) ∧ ∀ v : V, w v ≤ ∑ u ∈ G.neighborFinset v, y s(u, v)

/-- Objective value `∑ e ∈ E, y e` of a dual edge assignment on `G`. -/
@[expose] def dualObj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, y e

theorem dualObj_eq_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) :
    dualObj G y = ∑ e ∈ G.edgeFinset, y e :=
  rfl

/-- Weighted handshaking lemma: summing `y s(u, v)` over all ordered adjacent pairs counts each
undirected edge twice. -/
theorem two_mul_dualObj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) :
    2 * dualObj G y = ∑ v : V, ∑ u ∈ G.neighborFinset v, y s(u, v) := by
  classical
  let darts : Finset (V × V) :=
    (Finset.univ.sigma fun v => G.neighborFinset v).map
      ⟨fun p => (p.1, p.2), fun a b h => by
        cases a; cases b; simp only [Prod.mk.injEq] at h; cases h.1; cases h.2; rfl⟩
  have hsum_darts :
      (∑ v : V, ∑ u ∈ G.neighborFinset v, y s(u, v)) =
        ∑ p ∈ darts, y s(p.1, p.2) := by
    rw [Finset.sum_map, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    rw [Sym2.eq_swap]
    rfl
  rw [hsum_darts, dualObj]
  have hfiber : ∀ e ∈ G.edgeFinset,
      (darts.filter fun p => s(p.1, p.2) = e).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.1 he
      have hne : a ≠ b := hab.ne
      have hset : (darts.filter fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, z⟩
        simp only [darts, Finset.mem_filter, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ,
          SimpleGraph.mem_neighborFinset, true_and, Prod.mk.injEq,
          Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨_, hpair⟩
          exact hpair
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨x, z⟩, hab, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨x, z⟩, hab.symm, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro hpair
      exact hne (congrArg Prod.fst hpair)
  have hmaps : ∀ p ∈ darts, s(p.1, p.2) ∈ G.edgeFinset := by
    intro p hp
    simp only [darts, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ,
      SimpleGraph.mem_neighborFinset, true_and] at hp
    obtain ⟨⟨_, _⟩, huw, rfl⟩ := hp
    exact SimpleGraph.mem_edgeFinset.2 huw
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hconst : ∑ p ∈ darts.filter (fun p => s(p.1, p.2) = e), y s(p.1, p.2) =
      ∑ _ ∈ darts.filter (fun p => s(p.1, p.2) = e), y e :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  rw [hconst, Finset.sum_const, hfiber e he, nsmul_eq_mul, Nat.cast_ofNat]

/-- **Weak LP duality for MWIS** (`main.tex:237`): the weight of any independent set `X` is at most
the dual objective value of any feasible dual solution `y`. -/
theorem weightSum_le_dualObj_of_isIndepSet [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → ℝ} {y : Sym2 V → ℝ}
    (hy : IsFeasibleDual G w y) {X : Finset V} (hX : G.IsIndepSet (X : Set V)) :
    weightSum w X ≤ dualObj G y := by
  classical
  have h1 : weightSum w X ≤ ∑ v ∈ X, ∑ u ∈ G.neighborFinset v, y s(v, u) := by
    refine Finset.sum_le_sum fun v _ => (hy.2 v).trans_eq ?_
    refine Finset.sum_congr rfl fun u _ => by rw [Sym2.eq_swap]
  let S : Finset (Σ _ : V, V) := X.sigma fun v => G.neighborFinset v
  have h2 : (∑ v ∈ X, ∑ u ∈ G.neighborFinset v, y s(v, u)) =
      ∑ p ∈ S, y s(p.1, p.2) :=
    (Finset.sum_sigma X (fun v => G.neighborFinset v) (fun p => y s(p.1, p.2))).symm
  have hinj : Set.InjOn (fun p : Σ _ : V, V => s(p.1, p.2)) (S : Set (Σ _ : V, V)) := by
    rintro ⟨v₁, u₁⟩ h₁ ⟨v₂, u₂⟩ h₂ heq
    simp only [S, Finset.mem_coe, Finset.mem_sigma, SimpleGraph.mem_neighborFinset] at h₁ h₂
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₁.2 (hX h₁.1 h₂.1 h₁.2.ne)
  have himg_sub : S.image (fun p => s(p.1, p.2)) ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨⟨v, u⟩, hvu, rfl⟩ := Finset.mem_image.1 he
    simp only [S, Finset.mem_sigma, SimpleGraph.mem_neighborFinset] at hvu
    exact SimpleGraph.mem_edgeFinset.2 hvu.2
  have h3 : (∑ p ∈ S, y s(p.1, p.2)) = ∑ e ∈ S.image (fun p => s(p.1, p.2)), y e := by
    symm
    exact Finset.sum_image fun a ha b hb h => hinj ha hb h
  exact h1.trans <| h2.trans_le <| h3.trans_le <|
    Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun e he _ => hy.1 e he

/-- **Weak LP duality for `OPT(G)`**: `OPT(G) ≤ ∑ e ∈ E, y e` for any feasible dual `y`. -/
theorem optMWIS_le_dualObj [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → ℝ} {y : Sym2 V → ℝ}
    (hy : IsFeasibleDual G w y) :
    optMWIS G w ≤ dualObj G y :=
  optMWIS_le_iff.2 fun _ hX => weightSum_le_dualObj_of_isIndepSet hy hX

end MWIS

/-! ### 2. `β`-Bounded Node Colorings -/

section BetaBounded

variable {V C : Type*}

/-- A node coloring `c : V → C` is proper on `G` if adjacent vertices receive distinct colors. -/
@[expose] def IsProperNodeColoring (G : SimpleGraph V) (c : V → C) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

/-- The finset `L(v) = {u ∈ N(v) | c(u) > c(v)}` of neighbors of `v` with strictly larger color. -/
@[expose] def largerNeighbors [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [LinearOrder C] (c : V → C) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun u => c v < c u

/-- The finset `S(v) = {u ∈ N(v) | c(u) < c(v)}` of neighbors of `v` with strictly smaller
color. -/
@[expose] def smallerNeighbors [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [LinearOrder C] (c : V → C) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun u => c u < c v

theorem mem_largerNeighbors [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [LinearOrder C] {c : V → C} {v u : V} :
    u ∈ largerNeighbors G c v ↔ G.Adj v u ∧ c v < c u := by
  simp [largerNeighbors, SimpleGraph.mem_neighborFinset]

theorem mem_smallerNeighbors [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [LinearOrder C] {c : V → C} {v u : V} :
    u ∈ smallerNeighbors G c v ↔ G.Adj v u ∧ c u < c v := by
  simp [smallerNeighbors, SimpleGraph.mem_neighborFinset]

theorem mem_largerNeighbors_iff_mem_smallerNeighbors [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [LinearOrder C] {c : V → C} {u v : V} :
    u ∈ largerNeighbors G c v ↔ v ∈ smallerNeighbors G c u := by
  simp only [mem_largerNeighbors, mem_smallerNeighbors, G.adj_comm]

theorem disjoint_larger_smaller [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [LinearOrder C] (c : V → C) (v : V) :
    Disjoint (largerNeighbors G c v) (smallerNeighbors G c v) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  exact lt_asymm (mem_largerNeighbors.1 hu1).2 (mem_smallerNeighbors.1 hu2).2

theorem larger_union_smaller_eq_neighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [LinearOrder C] {c : V → C}
    (hc : IsProperNodeColoring G c) (v : V) :
    largerNeighbors G c v ∪ smallerNeighbors G c v = G.neighborFinset v := by
  ext u
  simp only [Finset.mem_union, mem_largerNeighbors, mem_smallerNeighbors,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro huv
    rcases lt_or_gt_of_ne (hc v u huv) with h | h
    · exact Or.inl ⟨huv, h⟩
    · exact Or.inr ⟨huv, h⟩

/-- A coloring `c : V → C` into a linear order `C` is `β`-bounded on `G` if `c` is proper and
every vertex `v` has at most `β` neighbors with strictly larger color (`main.tex:243`). -/
@[expose] def IsBetaBoundedColoring [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [LinearOrder C] (β : ℕ) (c : V → C) : Prop :=
  IsProperNodeColoring G c ∧ ∀ v : V, (largerNeighbors G c v).card ≤ β

theorem isBetaBoundedColoring_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [LinearOrder C] {β : ℕ} {c : V → C} :
    IsBetaBoundedColoring G β c ↔
      IsProperNodeColoring G c ∧ ∀ v : V, (largerNeighbors G c v).card ≤ β :=
  Iff.rfl

theorem IsBetaBoundedColoring.mono_beta [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [LinearOrder C] {β₁ β₂ : ℕ} {c : V → C} (h : IsBetaBoundedColoring G β₁ c) (hβ : β₁ ≤ β₂) :
    IsBetaBoundedColoring G β₂ c :=
  ⟨h.1, fun v => (h.2 v).trans hβ⟩

end BetaBounded

/-! ### 3. Arboricity and Arbdefective Colorings -/

section Arboricity

variable {V : Type*}

/-- A graph `G` admits a `k`-forest edge partition if its edge set partitions into `k` pairwise
edge-disjoint acyclic spanning subgraphs (forests) (`main.tex:248`). -/
@[expose] def HasForestPartition (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Fin k → SimpleGraph V,
    (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
      Pairwise fun i j => Disjoint (F i).edgeSet (F j).edgeSet

theorem HasForestPartition.mono {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m)
    (h : HasForestPartition G k) : HasForestPartition G m := by
  obtain ⟨F, hAcyc, hLe, hSup, hDisj⟩ := h
  let F' : Fin m → SimpleGraph V := fun i =>
    if hi : i.1 < k then F ⟨i.1, hi⟩ else ⊥
  refine ⟨F', ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [F']
    split_ifs with hi
    · exact hAcyc ⟨i.1, hi⟩
    · exact SimpleGraph.isAcyclic_bot
  · intro i
    dsimp only [F']
    split_ifs with hi
    · exact hLe ⟨i.1, hi⟩
    · exact bot_le
  · apply le_antisymm
    · exact iSup_le fun i => by
        dsimp only [F']
        split_ifs with hi
        · exact hLe ⟨i.1, hi⟩
        · exact bot_le
    · rw [← hSup]
      refine iSup_le fun i => ?_
      have hi : i.1 < m := lt_of_lt_of_le i.2 hkm
      have hEq : F' ⟨i.1, hi⟩ = F i := by simp [F', i.2]
      rw [← hEq]
      exact le_iSup F' ⟨i.1, hi⟩
  · intro i j hij
    dsimp only [F']
    split_ifs with hi hj
    · exact hDisj fun hEq => hij (Fin.ext (congrArg (fun x : Fin k => x.1) hEq))
    · simp
    · simp
    · simp

theorem hasForestPartition_of_finite [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, HasForestPartition G k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let edges : Fin G.edgeFinset.card ≃ G.edgeFinset := G.edgeFinset.equivFin.symm
  refine ⟨G.edgeFinset.card, fun i => SimpleGraph.fromEdgeSet {(edges i).1}, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro v c hc
    have hlen : 3 ≤ c.edges.length := by
      rw [SimpleGraph.Walk.length_edges]
      exact hc.three_le_length
    have hnodup : c.edges.Nodup := hc.edges_nodup
    have hsub : ∀ e ∈ c.edges, e ∈ ({(edges i).1} : Set (Sym2 V)) := by
      intro e he
      have hmem := SimpleGraph.Walk.edges_subset_edgeSet c he
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hmem
      exact hmem.1
    have hle : c.edges.length ≤ 1 := by
      cases hce : c.edges with
      | nil => simp
      | cons e₁ t₁ =>
        cases t₁ with
        | nil => simp
        | cons e₂ rest =>
          exfalso
          have h1 : e₁ = (edges i).1 := hsub e₁ (by rw [hce]; simp)
          have h2 : e₂ = (edges i).1 := hsub e₂ (by rw [hce]; simp)
          rw [hce] at hnodup
          have hne : e₁ ≠ e₂ := fun h => (List.nodup_cons.1 hnodup).1 (by simp [h])
          exact hne (h1.trans h2.symm)
    omega
  · intro i u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    have hmem : s(u, v) = (edges i).1 := huv.1
    exact SimpleGraph.mem_edgeFinset.1 (hmem ▸ (edges i).2)
  · apply le_antisymm
    · refine iSup_le fun i u v huv => ?_
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      have hmem : s(u, v) = (edges i).1 := huv.1
      exact SimpleGraph.mem_edgeFinset.1 (hmem ▸ (edges i).2)
    · intro u v huv
      rw [SimpleGraph.iSup_adj]
      let e : G.edgeFinset := ⟨s(u, v), SimpleGraph.mem_edgeFinset.2 huv⟩
      refine ⟨edges.symm e, ?_⟩
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨by simp [e], huv.ne⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e he1 he2
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he1 he2
    have h1 : e = (edges i).1 := he1.1
    have h2 : e = (edges j).1 := he2.1
    exact hij (edges.injective (Subtype.ext (h1.symm.trans h2)))

/-- The arboricity of a simple graph `G`: the minimum number of pairwise edge-disjoint forests
covering `G` (`main.tex:248`). -/
noncomputable def arboricity (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasForestPartition G k}

theorem hasForestPartition_arboricity [Finite V] (G : SimpleGraph V) :
    HasForestPartition G (arboricity G) :=
  Nat.sInf_mem (s := {k : ℕ | HasForestPartition G k}) (hasForestPartition_of_finite G)

theorem arboricity_le_of_hasForestPartition {G : SimpleGraph V} {k : ℕ}
    (h : HasForestPartition G k) : arboricity G ≤ k :=
  Nat.sInf_le h

theorem arboricity_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    arboricity G ≤ k ↔ HasForestPartition G k :=
  ⟨fun hle => (hasForestPartition_arboricity G).mono hle, arboricity_le_of_hasForestPartition⟩

theorem hasForestPartition_anti {H G : SimpleGraph V} (hHG : H ≤ G) {k : ℕ}
    (hG : HasForestPartition G k) : HasForestPartition H k := by
  obtain ⟨F, hAcyc, hLe, hSup, hDisj⟩ := hG
  refine ⟨fun i => F i ⊓ H, fun i => (hAcyc i).anti inf_le_left, fun i => inf_le_right, ?_, ?_⟩
  · apply le_antisymm (iSup_le fun _ => inf_le_right)
    intro u v huv
    have hGuv : G.Adj u v := hHG huv
    rw [← hSup, SimpleGraph.iSup_adj] at hGuv
    obtain ⟨i, hi⟩ := hGuv
    rw [SimpleGraph.iSup_adj]
    exact ⟨i, hi, huv⟩
  · intro i j hij
    exact (hDisj hij).mono (SimpleGraph.edgeSet_mono inf_le_left)
      (SimpleGraph.edgeSet_mono inf_le_left)

theorem arboricity_anti [Finite V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    arboricity H ≤ arboricity G :=
  arboricity_le_of_hasForestPartition
    (hasForestPartition_anti hHG (hasForestPartition_arboricity G))

theorem hasForestPartition_induce {G : SimpleGraph V} {k : ℕ}
    (hG : HasForestPartition G k) (s : Set V) :
    HasForestPartition (G.induce s) k := by
  obtain ⟨F, hAcyc, hLe, hSup, hDisj⟩ := hG
  refine ⟨fun i => (F i).induce s, fun i => (hAcyc i).induce s,
    fun i u v huv => hLe i huv, ?_, ?_⟩
  · apply le_antisymm (iSup_le fun i u v huv => hLe i huv)
    intro u v huv
    have hGuv : G.Adj u.1 v.1 := huv
    rw [← hSup, SimpleGraph.iSup_adj] at hGuv
    obtain ⟨i, hi⟩ := hGuv
    rw [SimpleGraph.iSup_adj]
    exact ⟨i, hi⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      have h1 : (F i).Adj u.1 v.1 := ((F i).induce s).mem_edgeSet.1 he1
      have h2 : (F j).Adj u.1 v.1 := ((F j).induce s).mem_edgeSet.1 he2
      exact Set.disjoint_left.1 (hDisj hij) ((F i).mem_edgeSet.2 h1) ((F j).mem_edgeSet.2 h2)

theorem arboricity_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    arboricity (G.induce s) ≤ arboricity G :=
  arboricity_le_of_hasForestPartition
    (hasForestPartition_induce (hasForestPartition_arboricity G) s)

theorem arboricity_sup_le [Finite V] (G₁ G₂ : SimpleGraph V) :
    arboricity (G₁ ⊔ G₂) ≤ arboricity G₁ + arboricity G₂ := by
  obtain ⟨F₁, hA1, hL1, hS1, hD1⟩ := hasForestPartition_arboricity G₁
  obtain ⟨F₂, hA2, hL2, hS2, hD2⟩ := hasForestPartition_arboricity (G₂ \ G₁)
  have hle2 : arboricity (G₂ \ G₁) ≤ arboricity G₂ :=
    arboricity_anti fun _ _ h => h.1
  let k₁ := arboricity G₁
  let k₂ := arboricity (G₂ \ G₁)
  have hpart : HasForestPartition (G₁ ⊔ G₂) (k₁ + k₂) := by
    let F : Fin (k₁ + k₂) → SimpleGraph V := fun i =>
      if hi : i.1 < k₁ then F₁ ⟨i.1, hi⟩
      else F₂ ⟨i.1 - k₁, by omega⟩
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [F]
      split_ifs with hi
      · exact hA1 _
      · exact hA2 _
    · intro i
      dsimp only [F]
      split_ifs with hi
      · exact (hL1 _).trans le_sup_left
      · exact (hL2 _).trans (fun _ _ h => Or.inr h.1)
    · apply le_antisymm
      · refine iSup_le fun i => ?_
        dsimp only [F]
        split_ifs with hi
        · exact (hL1 _).trans le_sup_left
        · exact (hL2 _).trans (fun _ _ h => Or.inr h.1)
      · intro u v huv
        rw [SimpleGraph.iSup_adj]
        by_cases h1 : G₁.Adj u v
        · rw [← hS1, SimpleGraph.iSup_adj] at h1
          obtain ⟨i, hi⟩ := h1
          refine ⟨⟨i.1, by omega⟩, ?_⟩
          have hFi : F ⟨i.1, by omega⟩ = F₁ i := by
            dsimp only [F]
            rw [dite_eq_left_of_eq_true (eq_true i.2)]
          rwa [hFi]
        · have h2 : (G₂ \ G₁).Adj u v := ⟨huv.resolve_left h1, h1⟩
          rw [← hS2, SimpleGraph.iSup_adj] at h2
          obtain ⟨j, hj⟩ := h2
          refine ⟨⟨k₁ + j.1, by omega⟩, ?_⟩
          have hnot : ¬ k₁ + j.1 < k₁ := by omega
          have hFj : F ⟨k₁ + j.1, by omega⟩ = F₂ j := by
            dsimp only [F]
            rw [dite_eq_right_of_eq_false (eq_false hnot)]
            congr 1
            exact Fin.ext (Nat.add_sub_cancel_left k₁ j.1)
          rwa [hFj]
    · intro i j hij
      dsimp only [F]
      split_ifs with hi hj
      · exact hD1 fun hEq => hij (Fin.ext (congrArg (fun x : Fin k₁ => x.1) hEq))
      · rw [Set.disjoint_left]
        intro e he1 he2
        have h1 : e ∈ G₁.edgeSet := SimpleGraph.edgeSet_mono (hL1 _) he1
        have h2 : e ∈ (G₂ \ G₁).edgeSet := SimpleGraph.edgeSet_mono (hL2 _) he2
        induction e using Sym2.ind with
        | _ u v => exact h2.2 h1
      · rw [Set.disjoint_left]
        intro e he1 he2
        have h1 : e ∈ (G₂ \ G₁).edgeSet := SimpleGraph.edgeSet_mono (hL2 _) he1
        have h2 : e ∈ G₁.edgeSet := SimpleGraph.edgeSet_mono (hL1 _) he2
        induction e using Sym2.ind with
        | _ u v => exact h1.2 h2
      · exact hD2 fun hEq => hij (Fin.ext (by
          have hv : i.1 - k₁ = j.1 - k₁ := congrArg (fun x : Fin k₂ => x.1) hEq
          omega))
  exact (arboricity_le_of_hasForestPartition hpart).trans (Nat.add_le_add_left hle2 _)

/-- A finite graph of arboricity `α` has at most `α * (|V| - 1)` edges. -/
theorem card_edgeFinset_le_arboricity_mul [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    G.edgeFinset.card ≤ arboricity G * (Fintype.card V - 1) := by
  classical
  obtain ⟨F, hAcyc, _, hSup, _⟩ := hasForestPartition_arboricity G
  have hsub : G.edgeFinset ⊆ Finset.univ.biUnion fun i => (F i).edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
      rw [← hSup, SimpleGraph.iSup_adj] at huv
      obtain ⟨i, hi⟩ := huv
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, SimpleGraph.mem_edgeFinset.2 hi⟩
  have h1 : G.edgeFinset.card ≤ ∑ i : Fin (arboricity G), (F i).edgeFinset.card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∀ i, (F i).edgeFinset.card ≤ Fintype.card V - 1 := fun i => by
    have hbd := (hAcyc i).ncard_edgeSet_add_one_le_card
    rw [← (F i).coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hbd
    omega
  exact h1.trans <| (Finset.sum_le_sum fun i _ => h2 i).trans_eq <| by simp

/-- Sum-of-degrees bound for bounded-arboricity graphs: `∑ v, deg(v) ≤ 2 * α * |V|`. -/
theorem sum_degrees_le_two_mul_arboricity_mul [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, G.degree v ≤ 2 * arboricity G * Fintype.card V := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    have hcard := card_edgeFinset_le_arboricity_mul G
    have hsub : Fintype.card V - 1 ≤ Fintype.card V := Nat.sub_le _ _
    calc
      2 * G.edgeFinset.card ≤ 2 * (arboricity G * (Fintype.card V - 1)) :=
        Nat.mul_le_mul_left 2 hcard
      _ ≤ 2 * (arboricity G * Fintype.card V) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hsub)
      _ = 2 * arboricity G * Fintype.card V := (Nat.mul_assoc _ _ _).symm

/-- Strict sum-of-degrees bound on nonempty graphs when `a ≥ arboricity G` and `a > 0`:
`∑ v, deg(v) < 2 * a * |V|`. -/
theorem sum_degrees_lt_two_mul_real_of_arboricity_le [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] {a : ℝ}
    (ha_pos : 0 < a) (ha : (arboricity G : ℝ) ≤ a) :
    (∑ v : V, (G.degree v : ℝ)) < 2 * a * (Fintype.card V : ℝ) := by
  classical
  have h1 : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h2 : (G.edgeFinset.card : ℝ) ≤ (arboricity G : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hc := card_edgeFinset_le_arboricity_mul G
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hcast : ((arboricity G * (Fintype.card V - 1) : ℕ) : ℝ) =
        (arboricity G : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
    exact hcast ▸ Nat.cast_le.2 hc
  have h3 : (arboricity G : ℝ) * ((Fintype.card V : ℝ) - 1) ≤ a * ((Fintype.card V : ℝ) - 1) := by
    have hnn : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.2 Fintype.card_pos
      linarith
    exact mul_le_mul_of_nonneg_right ha hnn
  linarith

/-- Helper: a simple graph admitting a proper coloring `c : V → C` into a linear order such that
every vertex has at most `1` neighbor with strictly larger color is acyclic (a forest). -/
private theorem isAcyclic_of_proper_larger_card_le_one [Fintype V] {C : Type*} [LinearOrder C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → C}
    (hprop : IsProperNodeColoring G c) (hle : ∀ v, (largerNeighbors G c v).card ≤ 1) :
    G.IsAcyclic := by
  classical
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro v₀ w hw
  have hsupp_ne : w.support.toFinset.Nonempty := ⟨v₀, List.mem_toFinset.2 w.start_mem_support⟩
  obtain ⟨m, hm_mem, hm_min⟩ :=
    Finset.exists_min_image w.support.toFinset c hsupp_ne
  have hm_supp : m ∈ w.support := List.mem_toFinset.1 hm_mem
  let w' : G.Walk m m := w.rotate m hm_supp
  have hw' : w'.IsCycle := hw.rotate hm_supp
  have hw'_nil : ¬ w'.Nil := by
    intro hnil
    exact hw'.ne_nil (SimpleGraph.Walk.eq_nil_iff_nil.2 hnil)
  have hlen3 : 3 ≤ w'.length := hw'.three_le_length
  let u₁ : V := w'.snd
  let u₂ : V := w'.penultimate
  have hadj₁ : G.Adj m u₁ := w'.adj_snd hw'_nil
  have hadj₂ : G.Adj m u₂ := (w'.adj_penultimate hw'_nil).symm
  have hne₁₂ : u₁ ≠ u₂ := by
    have h_aux : ∀ (q : G.Walk m m), q.IsCycle → q.snd ≠ q.penultimate := by
      intro q hq
      cases q with
      | nil => exact absurd rfl hq.ne_nil
      | @cons _ b _ hadj p =>
        have hp_len : 2 ≤ p.length := by
          have := hq.three_le_length
          simpa [SimpleGraph.Walk.length_cons] using this
        have hpen : (SimpleGraph.Walk.cons hadj p).penultimate = p.penultimate := by
          cases p with
          | nil => simp at hp_len
          | cons _ _ => rfl
        rw [hpen]
        intro heq
        have hp_path : p.IsPath := by
          have htr := hq.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.tail_cons] at htr
          exact SimpleGraph.Walk.IsPath.mk' htr
        have hstart_eq : p.getVert 0 = p.getVert (p.length - 1) := by
          simpa [SimpleGraph.Walk.penultimate] using heq
        have hinj := hp_path.getVert_injOn (show 0 ≤ p.length by omega)
          (show p.length - 1 ≤ p.length by omega) hstart_eq
        omega
    exact h_aux w' hw'
  have hm_le : ∀ x ∈ w'.support, c m ≤ c x := fun x hx => by
    have hx' : x ∈ w.support := (SimpleGraph.Walk.mem_support_rotate_iff w m hm_supp).1 hx
    exact hm_min x (List.mem_toFinset.2 hx')
  have hu₁_supp : u₁ ∈ w'.support := by
    have hsnd : ∀ q : G.Walk m m, q ≠ SimpleGraph.Walk.nil → q.snd = q.getVert 1 := by
      intro q hq
      cases q with
      | nil => exact absurd rfl hq
      | cons _ _ => rfl
    rw [show u₁ = w'.getVert 1 from hsnd w' hw'.ne_nil]
    exact w'.getVert_mem_support 1
  have hu₂_supp : u₂ ∈ w'.support := w'.getVert_mem_support (w'.length - 1)
  have hlt₁ : c m < c u₁ := lt_of_le_of_ne (hm_le u₁ hu₁_supp) (hprop m u₁ hadj₁)
  have hlt₂ : c m < c u₂ := lt_of_le_of_ne (hm_le u₂ hu₂_supp) (hprop m u₂ hadj₂)
  have hmem₁ : u₁ ∈ largerNeighbors G c m := mem_largerNeighbors.2 ⟨hadj₁, hlt₁⟩
  have hmem₂ : u₂ ∈ largerNeighbors G c m := mem_largerNeighbors.2 ⟨hadj₂, hlt₂⟩
  have hcard2 : 2 ≤ (largerNeighbors G c m).card := by
    have hsub : ({u₁, u₂} : Finset V) ⊆ largerNeighbors G c m := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.card_pair hne₁₂).symm.le.trans (Finset.card_le_card hsub)
  have := hle m
  omega

/-- **Acyclic orientation to forest partition**: if a proper coloring `c : V → C` into a linear
order has at most `q` larger-colored neighbors at every vertex, then `G` decomposes into `q`
edge-disjoint forests, so `arboricity G ≤ q`. -/
theorem arboricity_le_of_acyclic_outdeg [Fintype V] {C : Type*} [LinearOrder C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → C} {q : ℕ}
    (hprop : IsProperNodeColoring G c) (hle : ∀ v, (largerNeighbors G c v).card ≤ q) :
    arboricity G ≤ q := by
  classical
  let idx : ∀ v : V, largerNeighbors G c v ≃ Fin (largerNeighbors G c v).card :=
    fun v => (largerNeighbors G c v).equivFin
  let edgeSlot : ∀ v u : V, G.Adj v u → c v < c u → Fin q := fun v u huv hlt =>
    ⟨(idx v ⟨u, mem_largerNeighbors.2 ⟨huv, hlt⟩⟩).1,
      lt_of_lt_of_le (idx v _).2 (hle v)⟩
  let F : Fin q → SimpleGraph V := fun i =>
    { Adj := fun u v =>
        ∃ huv : G.Adj u v,
          (∃ hlt : c u < c v, edgeSlot u v huv hlt = i) ∨
          (∃ hlt : c v < c u, edgeSlot v u huv.symm hlt = i)
      symm := ⟨fun _ _ ⟨huv, h⟩ => ⟨huv.symm, h.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => G.irrefl h⟩ }
  refine arboricity_le_of_hasForestPartition ⟨F, ?_, ?_, ?_, ?_⟩
  · intro i
    refine isAcyclic_of_proper_larger_card_le_one (c := c)
      (fun u v ⟨huv, _⟩ => hprop u v huv) (fun v => ?_)
    refine Finset.card_le_one.2 fun u₁ hu₁ u₂ hu₂ => ?_
    obtain ⟨⟨huv₁, hcase₁⟩, hlt₁⟩ := mem_largerNeighbors.1 hu₁
    obtain ⟨⟨huv₂, hcase₂⟩, hlt₂⟩ := mem_largerNeighbors.1 hu₂
    have heq₁ : edgeSlot v u₁ huv₁ hlt₁ = i := by
      rcases hcase₁ with ⟨_, h⟩ | ⟨hgt, _⟩
      · exact h
      · exact absurd hlt₁ (lt_asymm hgt)
    have heq₂ : edgeSlot v u₂ huv₂ hlt₂ = i := by
      rcases hcase₂ with ⟨_, h⟩ | ⟨hgt, _⟩
      · exact h
      · exact absurd hlt₂ (lt_asymm hgt)
    have hval : idx v ⟨u₁, mem_largerNeighbors.2 ⟨huv₁, hlt₁⟩⟩ =
        idx v ⟨u₂, mem_largerNeighbors.2 ⟨huv₂, hlt₂⟩⟩ :=
      Fin.ext (congrArg (fun x : Fin q => x.1) (heq₁.trans heq₂.symm))
    exact congrArg Subtype.val ((idx v).injective hval)
  · intro i u v ⟨huv, _⟩
    exact huv
  · apply le_antisymm (iSup_le fun i u v ⟨huv, _⟩ => huv)
    intro u v huv
    rw [SimpleGraph.iSup_adj]
    rcases lt_or_gt_of_ne (hprop u v huv) with hlt | hgt
    · exact ⟨edgeSlot u v huv hlt, huv, Or.inl ⟨hlt, rfl⟩⟩
    · exact ⟨edgeSlot v u huv.symm hgt, huv, Or.inr ⟨hgt, rfl⟩⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨huv, h1⟩ := (F i).mem_edgeSet.1 he1
      obtain ⟨_, h2⟩ := (F j).mem_edgeSet.1 he2
      rcases lt_or_gt_of_ne (hprop u v huv) with hlt | hgt
      · have hi : edgeSlot u v huv hlt = i := by
          rcases h1 with ⟨_, h⟩ | ⟨hgt', _⟩
          · exact h
          · exact absurd hlt (lt_asymm hgt')
        have hj : edgeSlot u v huv hlt = j := by
          rcases h2 with ⟨_, h⟩ | ⟨hgt', _⟩
          · exact h
          · exact absurd hlt (lt_asymm hgt')
        exact hij (hi.symm.trans hj)
      · have hi : edgeSlot v u huv.symm hgt = i := by
          rcases h1 with ⟨hlt', _⟩ | ⟨_, h⟩
          · exact absurd hgt (lt_asymm hlt')
          · exact h
        have hj : edgeSlot v u huv.symm hgt = j := by
          rcases h2 with ⟨hlt', _⟩ | ⟨_, h⟩
          · exact absurd hgt (lt_asymm hlt')
          · exact h
        exact hij (hi.symm.trans hj)

/-- Every finite simple graph has arboricity at most its maximum degree
(`α ≤ Δ`, `main.tex:568`). -/
theorem arboricity_le_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    arboricity G ≤ G.maxDegree := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine arboricity_le_of_acyclic_outdeg (c := e) (fun u v huv hEq => huv.ne (e.injective hEq))
    fun v => ?_
  calc
    (largerNeighbors G e v).card ≤ (G.neighborFinset v).card := Finset.card_filter_le _ _
    _ = G.degree v := G.card_neighborFinset_eq_degree v
    _ ≤ G.maxDegree := G.degree_le_maxDegree v

/-- A coloring `c : V → C` is `d`-arbdefective on `G` if every monochromatic induced subgraph has
arboricity at most `d` (`main.tex:255`). -/
@[expose] def IsArbdefectiveColoring (G : SimpleGraph V) {C : Type*} (d : ℕ) (c : V → C) : Prop :=
  ∀ i : C, arboricity (G.induce {v : V | c v = i}) ≤ d

theorem isArbdefectiveColoring_iff {G : SimpleGraph V} {C : Type*} {d : ℕ} {c : V → C} :
    IsArbdefectiveColoring G d c ↔ ∀ i : C, arboricity (G.induce {v : V | c v = i}) ≤ d :=
  Iff.rfl

/-- The monochromatic spanning subgraph of `G` with respect to a coloring `c : V → C`. -/
@[expose] def monochromaticSubgraph (G : SimpleGraph V) {C : Type*} (c : V → C) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u = c v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- If `c : V → C` is `d`-arbdefective on `G`, then `monochromaticSubgraph G c` has arboricity at
most `d`. -/
theorem arboricity_monochromatic_le_of_isArbdefective [Finite V] {C : Type*}
    {G : SimpleGraph V} {d : ℕ} {c : V → C} (h : IsArbdefectiveColoring G d c) :
    arboricity (monochromaticSubgraph G c) ≤ d := by
  classical
  have hpart_i : ∀ i : C, HasForestPartition (G.induce {v : V | c v = i}) d := fun i =>
    arboricity_le_iff.1 (h i)
  choose Fi hFi_acyc hFi_le hFi_sup hFi_disj using hpart_i
  let F : Fin d → SimpleGraph V := fun j =>
    { Adj := fun u v => ∃ (i : C) (hu : c u = i) (hv : c v = i), (Fi i j).Adj ⟨u, hu⟩ ⟨v, hv⟩
      symm := ⟨fun _ _ ⟨i, hu, hv, hadj⟩ => ⟨i, hv, hu, SimpleGraph.Adj.symm hadj⟩⟩
      loopless := ⟨fun _ ⟨i, _, _, hadj⟩ => (Fi i j).irrefl hadj⟩ }
  refine arboricity_le_of_hasForestPartition ⟨F, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro v₀ w hw
    let i₀ : C := c v₀
    let emb : (Fi i₀ j) →g (F j) :=
      { toFun := Subtype.val
        map_rel' := fun {a b} hadj => ⟨i₀, a.2, b.2, hadj⟩ }
    have liftEq : ∀ {a b : V} (p : (F j).Walk a b) (ha : c a = i₀) (hb : c b = i₀),
        ∃ p' : (Fi i₀ j).Walk ⟨a, ha⟩ ⟨b, hb⟩, p'.map emb = p := by
      intro a b p ha hb
      induction p with
      | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons x y z hxy q ih =>
        obtain ⟨i, hx, hy, hadj⟩ := hxy
        have hi : i = i₀ := hx.symm.trans ha
        subst hi
        obtain ⟨q', hq'⟩ := ih hy hb
        exact ⟨SimpleGraph.Walk.cons hadj q', by simp [hq']⟩
    obtain ⟨p', hp'⟩ := liftEq w rfl rfl
    have hmap_cyc : (p'.map emb).IsCycle := hp'.symm ▸ hw
    have hp'_trail : p'.IsTrail := by
      refine ⟨?_⟩
      have hne := hmap_cyc.edges_nodup
      rw [SimpleGraph.Walk.edges_map] at hne
      exact hne.of_map _
    have hp'_ne_nil : p' ≠ SimpleGraph.Walk.nil := by
      intro hnil
      exact hmap_cyc.ne_nil (by simp [hnil])
    have hp'_supp : p'.support.tail.Nodup := by
      have hnd := hmap_cyc.support_nodup
      rw [SimpleGraph.Walk.support_map, ← List.map_tail] at hnd
      exact hnd.of_map _
    exact hFi_acyc i₀ j p' ⟨⟨hp'_trail, hp'_ne_nil⟩, hp'_supp⟩
  · intro j u v ⟨i, hu, hv, hadj⟩
    exact ⟨hFi_le i j hadj, hu.trans hv.symm⟩
  · apply le_antisymm
      (iSup_le fun j u v ⟨i, hu, hv, hadj⟩ => ⟨hFi_le i j hadj, hu.trans hv.symm⟩)
    intro u v ⟨huv, hEq⟩
    rw [SimpleGraph.iSup_adj]
    have hind : (G.induce {x : V | c x = c u}).Adj ⟨u, rfl⟩ ⟨v, hEq.symm⟩ := huv
    rw [← hFi_sup (c u), SimpleGraph.iSup_adj] at hind
    obtain ⟨j, hj⟩ := hind
    exact ⟨j, c u, rfl, hEq.symm, hj⟩
  · intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨i₁, hu₁, hv₁, h1⟩ := (F j₁).mem_edgeSet.1 he1
      obtain ⟨i₂, hu₂, hv₂, h2⟩ := (F j₂).mem_edgeSet.1 he2
      have hi : i₁ = i₂ := hu₁.symm.trans hu₂
      subst hi
      exact Set.disjoint_left.1 (hFi_disj i₁ hne)
        ((Fi i₁ j₁).mem_edgeSet.2 h1) ((Fi i₁ j₂).mem_edgeSet.2 h2)

end Arboricity

/-! ### 4. Directed Graphs and Out-Degree Bounds -/

section DirectedGraphs

variable {V : Type*}

/-- The underlying undirected simple graph of a directed graph `D` (`main.tex:228`). -/
@[expose] def digraphUndirected (D : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (D.Adj u v ∨ D.Adj v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelDigraphUndirected (D : Digraph V) [DecidableEq V]
    [DecidableRel D.Adj] : DecidableRel (digraphUndirected D).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

/-- The finset of outgoing neighbors of `v` in a directed graph `D`. -/
@[expose] def digraphOutNeighbors [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    Finset V :=
  Finset.univ.filter fun u => D.Adj v u

theorem mem_digraphOutNeighbors [Fintype V] {D : Digraph V} [DecidableRel D.Adj] {v u : V} :
    u ∈ digraphOutNeighbors D v ↔ D.Adj v u := by
  simp [digraphOutNeighbors]

/-- A directed graph `D` is loopless and has out-degree at most `d` at every vertex
(`main.tex:605`). -/
@[expose] def HasOutDegreeBound [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (d : ℕ) : Prop :=
  (∀ v : V, ¬ D.Adj v v) ∧ ∀ v : V, (digraphOutNeighbors D v).card ≤ d

theorem hasOutDegreeBound_iff [Fintype V] {D : Digraph V} [DecidableRel D.Adj] {d : ℕ} :
    HasOutDegreeBound D d ↔
      (∀ v : V, ¬ D.Adj v v) ∧ ∀ v : V, (digraphOutNeighbors D v).card ≤ d :=
  Iff.rfl

end DirectedGraphs

/-! ### 5. CONGEST Bandwidth Certificate on `BroadcastProtocol` -/

section Congest

/-- A message alphabet `M` satisfies the `CONGEST` bandwidth bound `(maxWords, intBound, maxReals)`
if `M` embeds injectively into lists of at most `maxWords` natural numbers below `intBound`
(representing `O(log n)`-bit integer words such as IDs, colors, and tags) together with at most
`maxReals` real weights/dual values (`main.tex:231, 235` Footnote 2). -/
@[expose] def HasCongestBandwidth (M : Type*) (maxWords intBound maxReals : ℕ) : Prop :=
  ∃ (encI : M → List ℕ) (encR : M → List ℝ),
    Function.Injective (fun m => (encI m, encR m)) ∧
    (∀ m, (encI m).length ≤ maxWords) ∧
    (∀ m, ∀ x ∈ encI m, x < intBound) ∧
    (∀ m, (encR m).length ≤ maxReals)

theorem hasCongestBandwidth_mono {M : Type*} {w₁ w₂ b₁ b₂ r₁ r₂ : ℕ}
    (h : HasCongestBandwidth M w₁ b₁ r₁) (hw : w₁ ≤ w₂) (hb : b₁ ≤ b₂) (hr : r₁ ≤ r₂) :
    HasCongestBandwidth M w₂ b₂ r₂ := by
  obtain ⟨eI, eR, hinj, hlen, hlt, hrl⟩ := h
  exact ⟨eI, eR, hinj, fun m => (hlen m).trans hw, fun m x hx => lt_of_lt_of_le (hlt m x hx) hb,
    fun m => (hrl m).trans hr⟩

theorem hasCongestBandwidth_unit (w b r : ℕ) : HasCongestBandwidth Unit w b r :=
  ⟨fun _ => [], fun _ => [], fun _ _ _ => rfl, fun _ => Nat.zero_le _,
    fun _ _ h => (List.not_mem_nil h).elim, fun _ => Nat.zero_le _⟩

theorem hasCongestBandwidth_bool {b : ℕ} (hb : 2 ≤ b) :
    HasCongestBandwidth Bool 1 b 0 :=
  ⟨fun x => [if x then 1 else 0], fun _ => [],
    fun x y h => by
      have h1 := congrArg Prod.fst h
      cases x <;> cases y <;> simp at h1 ⊢,
    fun _ => le_rfl,
    fun x a ha => by
      simp only [List.mem_singleton] at ha
      subst ha
      cases x <;> simp <;> omega,
    fun _ => le_rfl⟩

theorem hasCongestBandwidth_fin (k : ℕ) : HasCongestBandwidth (Fin k) 1 k 0 :=
  ⟨fun x => [x.1], fun _ => [],
    fun x y h => Fin.ext (by simpa using congrArg Prod.fst h),
    fun _ => le_rfl,
    fun x a ha => by simp only [List.mem_singleton] at ha; exact ha ▸ x.2,
    fun _ => le_rfl⟩

theorem hasCongestBandwidth_real : HasCongestBandwidth ℝ 0 1 1 :=
  ⟨fun _ => [], fun x => [x],
    fun _ _ h => by simpa using congrArg Prod.snd h,
    fun _ => le_rfl, fun _ _ h => (List.not_mem_nil h).elim, fun _ => le_rfl⟩

theorem hasCongestBandwidth_option {M : Type*} {w b r : ℕ} (hb : 2 ≤ b)
    (h : HasCongestBandwidth M w b r) :
    HasCongestBandwidth (Option M) (w + 1) b r := by
  obtain ⟨eI, eR, hinj, hlen, hlt, hrl⟩ := h
  refine ⟨fun o => match o with | none => [0] | some m => 1 :: eI m,
    fun o => match o with | none => [] | some m => eR m, ?_, ?_, ?_, ?_⟩
  · intro o₁ o₂ hEq
    cases o₁ <;> cases o₂ <;> simp only [Prod.mk.injEq] at hEq
    · rfl
    · exact absurd (congrArg List.head? hEq.1) (by simp)
    · exact absurd (congrArg List.head? hEq.1) (by simp)
    · have ht : eI _ = eI _ := (List.cons.inj hEq.1).2
      exact congrArg some (hinj (Prod.ext ht hEq.2))
  · intro o
    cases o with
    | none => simp
    | some m => simpa using Nat.succ_le_succ (hlen m)
  · intro o x hx
    cases o with
    | none =>
      simp only [List.mem_singleton] at hx
      omega
    | some m =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hm
      · omega
      · exact hlt m x hm
  · intro o
    cases o with
    | none => simp
    | some m => exact hrl m

theorem hasCongestBandwidth_prod {M₁ M₂ : Type*} {w₁ w₂ b₁ b₂ r₁ r₂ : ℕ}
    (h₁ : HasCongestBandwidth M₁ w₁ b₁ r₁) (h₂ : HasCongestBandwidth M₂ w₂ b₂ r₂) :
    HasCongestBandwidth (M₁ × M₂) (w₁ + w₂ + 2) (max (max (w₁ + 1) (r₁ + 1)) (max b₁ b₂))
      (r₁ + r₂) := by
  obtain ⟨eI₁, eR₁, hinj₁, hlen₁, hlt₁, hrl₁⟩ := h₁
  obtain ⟨eI₂, eR₂, hinj₂, hlen₂, hlt₂, hrl₂⟩ := h₂
  refine ⟨fun p => (eI₁ p.1).length :: (eR₁ p.1).length :: (eI₁ p.1 ++ eI₂ p.2),
    fun p => eR₁ p.1 ++ eR₂ p.2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a₁, b₁'⟩ ⟨a₂, b₂'⟩ hEq
    simp only [Prod.mk.injEq, List.cons.injEq] at hEq
    obtain ⟨⟨hlI, hlR, hcatI⟩, hcatR⟩ := hEq
    have hI := List.append_inj hcatI hlI
    have hR := List.append_inj hcatR hlR
    exact Prod.ext (hinj₁ (Prod.ext hI.1 hR.1)) (hinj₂ (Prod.ext hI.2 hR.2))
  · rintro ⟨a, b⟩
    simp only [List.length_cons, List.length_append]
    have := hlen₁ a
    have := hlen₂ b
    omega
  · rintro ⟨a, b⟩ x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | ha | hb'
    · have := hlen₁ a
      omega
    · have := hrl₁ a
      omega
    · exact lt_of_lt_of_le (hlt₁ a x ha) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact lt_of_lt_of_le (hlt₂ b x hb') (le_trans (le_max_right _ _) (le_max_right _ _))
  · rintro ⟨a, b⟩
    simp only [List.length_append]
    exact Nat.add_le_add (hrl₁ a) (hrl₂ b)

/-- Closure of `HasCongestBandwidth` under `Sum` (matching `BroadcastProtocol.seq`). -/
theorem hasCongestBandwidth_sum {M₁ M₂ : Type*} {w₁ w₂ b₁ b₂ r₁ r₂ : ℕ}
    (h₁ : HasCongestBandwidth M₁ w₁ b₁ r₁) (h₂ : HasCongestBandwidth M₂ w₂ b₂ r₂) :
    HasCongestBandwidth (M₁ ⊕ M₂) (max w₁ w₂ + 1) (max 2 (max b₁ b₂)) (max r₁ r₂) := by
  obtain ⟨eI₁, eR₁, hinj₁, hlen₁, hlt₁, hrl₁⟩ := h₁
  obtain ⟨eI₂, eR₂, hinj₂, hlen₂, hlt₂, hrl₂⟩ := h₂
  refine ⟨fun s => match s with | Sum.inl m => 0 :: eI₁ m | Sum.inr m => 1 :: eI₂ m,
    fun s => match s with | Sum.inl m => eR₁ m | Sum.inr m => eR₂ m, ?_, ?_, ?_, ?_⟩
  · intro s₁ s₂ hEq
    cases s₁ <;> cases s₂ <;> simp only [Prod.mk.injEq] at hEq
    · exact congrArg Sum.inl (hinj₁ (Prod.ext (List.cons.inj hEq.1).2 hEq.2))
    · exact absurd (List.cons.inj hEq.1).1 (by decide)
    · exact absurd (List.cons.inj hEq.1).1 (by decide)
    · exact congrArg Sum.inr (hinj₂ (Prod.ext (List.cons.inj hEq.1).2 hEq.2))
  · intro s
    cases s with
    | inl m =>
      simp only [List.length_cons]
      exact Nat.succ_le_succ ((hlen₁ m).trans (le_max_left _ _))
    | inr m =>
      simp only [List.length_cons]
      exact Nat.succ_le_succ ((hlen₂ m).trans (le_max_right _ _))
  · intro s x hx
    cases s with
    | inl m =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hm
      · omega
      · exact lt_of_lt_of_le (hlt₁ m x hm) (le_trans (le_max_left _ _) (le_max_right _ _))
    | inr m =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hm
      · omega
      · exact lt_of_lt_of_le (hlt₂ m x hm) (le_trans (le_max_right _ _) (le_max_right _ _))
  · intro s
    cases s with
    | inl m => exact (hrl₁ m).trans (le_max_left _ _)
    | inr m => exact (hrl₂ m).trans (le_max_right _ _)

/-- A `BroadcastProtocol` has `CONGEST` bandwidth `(maxWords, intBound, maxReals)` if its message
type `M` satisfies `HasCongestBandwidth M maxWords intBound maxReals`. -/
@[expose] def ProtocolHasCongestBandwidth {I S M O : Type*}
    (_P : BroadcastProtocol I S M O) (maxWords intBound maxReals : ℕ) : Prop :=
  HasCongestBandwidth M maxWords intBound maxReals

theorem protocolHasCongestBandwidth_seq {I S₁ M₁ O₁ S₂ M₂ O₂ : Type*}
    {A : BroadcastProtocol I S₁ M₁ O₁} {B : BroadcastProtocol O₁ S₂ M₂ O₂} {t : ℕ}
    {w₁ w₂ b₁ b₂ r₁ r₂ : ℕ}
    (hA : ProtocolHasCongestBandwidth A w₁ b₁ r₁)
    (hB : ProtocolHasCongestBandwidth B w₂ b₂ r₂) :
    ProtocolHasCongestBandwidth (A.seq t B) (max w₁ w₂ + 1) (max 2 (max b₁ b₂)) (max r₁ r₂) :=
  hasCongestBandwidth_sum hA hB

/-! #### Subgraph Simulation Combinators on `BroadcastProtocol` -/

/-- Run a broadcast protocol `P` on the vertex-induced subgraph `G.induce X` while executing on `G`,
by having inactive vertices send `none` and active vertices filter incoming `some` messages. -/
@[expose] def onInducedSubgraph {I S M O : Type*} (P : BroadcastProtocol I S M O) :
    BroadcastProtocol (Bool × I) (Bool × S) (Option M) (Bool × O) where
  init p := (p.1, P.init p.2)
  send r s := if s.1 then some (P.send r s.2) else none
  recv r s msgs :=
    if s.1 then (true, P.recv r s.2 (msgs.filterMap id)) else s
  output s := (s.1, P.output s.2)

theorem protocolHasCongestBandwidth_onInducedSubgraph {I S M O : Type*}
    {P : BroadcastProtocol I S M O} {w b r : ℕ} (hb : 2 ≤ b)
    (hP : ProtocolHasCongestBandwidth P w b r) :
    ProtocolHasCongestBandwidth (onInducedSubgraph P) (w + 1) b r :=
  hasCongestBandwidth_option hb hP

/-- Exact round-by-round equivalence between `onInducedSubgraph P` running on `G` and `P` running
on the induced subgraph `G.induce (X : Set V)`. -/
theorem onInducedSubgraph_state {V I S M O : Type*} [Fintype V] [DecidableEq V]
    (P : BroadcastProtocol I S M O) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (x : V → I) (r : ℕ) :
    (∀ v : V, ((onInducedSubgraph P).state G (fun u => (decide (u ∈ X), x u)) r v).1 =
      decide (v ∈ X)) ∧
    ∀ v : (X : Set V),
      ((onInducedSubgraph P).state G (fun u => (decide (u ∈ X), x u)) r v.1).2 =
        P.state (G.induce (X : Set V)) (fun u => x u.1) r v := by
  let inp : V → Bool × I := fun u => (decide (u ∈ X), x u)
  induction r with
  | zero =>
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ r ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hfst : ∀ v : V,
        ((onInducedSubgraph P).state G inp (r + 1) v).1 = decide (v ∈ X) := by
      intro v
      change (if ((onInducedSubgraph P).state G inp r v).1 = true then
        (true, P.recv r ((onInducedSubgraph P).state G inp r v).2 _)
      else (onInducedSubgraph P).state G inp r v).1 = decide (v ∈ X)
      rw [ih1 v]
      cases h : decide (v ∈ X)
      · exact (ih1 v).trans h
      · simp
    refine ⟨hfst, fun v => ?_⟩
    have hvX : decide (v.1 ∈ X) = true := decide_eq_true v.2
    have hrec : ((onInducedSubgraph P).state G inp (r + 1) v.1).2 =
        P.recv r ((onInducedSubgraph P).state G inp r v.1).2
          (((G.neighborFinset v.1).val.map fun w =>
            (onInducedSubgraph P).send r ((onInducedSubgraph P).state G inp r w)).filterMap
              id) := by
      change (if ((onInducedSubgraph P).state G inp r v.1).1 then
        (true, P.recv r ((onInducedSubgraph P).state G inp r v.1).2 _ ) else _).2 = _
      rw [ih1 v.1, hvX]
      rfl
    change ((onInducedSubgraph P).state G inp (r + 1) v.1).2 = _
    rw [hrec, BroadcastProtocol.state_succ, ih2 v]
    congr 1
    rw [Multiset.filterMap_map]
    have hfn :
        (id ∘ fun w => (onInducedSubgraph P).send r ((onInducedSubgraph P).state G inp r w)) =
        fun w => if hw : w ∈ X then
          some (P.send r (P.state (G.induce (X : Set V)) (fun u => x u.1) r ⟨w, hw⟩))
        else none := by
      funext w
      change (if ((onInducedSubgraph P).state G inp r w).1 then
        some (P.send r ((onInducedSubgraph P).state G inp r w).2) else none) = _
      rw [ih1 w]
      by_cases hw : w ∈ X
      · simp only [hw, decide_true, ↓reduceIte, ↓reduceDIte]
        rw [ih2 ⟨w, hw⟩]
      · simp [hw]
    rw [hfn]
    -- Split `G.neighborFinset v.1` into vertices in `X` and outside `X`.
    let g : ↥(X : Set V) → M :=
      fun w => P.send r (P.state (G.induce (X : Set V)) (fun u => x u.1) r w)
    let fopt : V → Option M := fun w => if hw : w ∈ X then some (g ⟨w, hw⟩) else none
    change (G.neighborFinset v.1).val.filterMap fopt =
      ((G.induce (X : Set V)).neighborFinset v).val.map g
    rw [← Multiset.filter_add_not (· ∈ X) (G.neighborFinset v.1).val, Multiset.filterMap_add]
    have hzero : ((G.neighborFinset v.1).val.filter fun w => ¬ w ∈ X).filterMap fopt = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun m hm => ?_
      obtain ⟨w, hw, hfw⟩ := (Multiset.mem_filterMap _ _).1 hm
      have hnot : w ∉ X := (Multiset.mem_filter.1 hw).2
      simp [fopt, hnot] at hfw
    have hsub_eq : ((G.neighborFinset v.1).val.filter fun w => w ∈ X) =
        ((G.induce (X : Set V)).neighborFinset v).val.map Subtype.val := by
      have hfin : (G.neighborFinset v.1).filter (fun w => w ∈ X) =
          ((G.induce (X : Set V)).neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_map,
          Function.Embedding.coeFn_mk, SimpleGraph.induce_adj]
        exact ⟨fun ⟨hadj, hw⟩ => ⟨⟨w, hw⟩, hadj, rfl⟩,
          fun ⟨⟨_, hw⟩, hadj, hEq⟩ => ⟨hEq ▸ hadj, hEq ▸ hw⟩⟩
      simpa [Finset.filter_val, Finset.map_val] using congrArg Finset.val hfin
    rw [hzero, add_zero, hsub_eq, Multiset.filterMap_map]
    have hcomp : fopt ∘ Subtype.val = some ∘ g := by
      funext w
      simp [fopt]
    rw [hcomp, Multiset.filterMap_eq_map]

theorem onInducedSubgraph_run {V I S M O : Type*} [Fintype V] [DecidableEq V]
    (P : BroadcastProtocol I S M O) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (x : V → I) (r : ℕ) (v : (X : Set V)) :
    (onInducedSubgraph P).run G (fun u => (decide (u ∈ X), x u)) r v.1 =
      (true, P.run (G.induce (X : Set V)) (fun u => x u.1) r v) := by
  have h := onInducedSubgraph_state P G X x r
  change (((onInducedSubgraph P).state G _ r v.1).1,
    P.output ((onInducedSubgraph P).state G _ r v.1).2) = _
  rw [h.1 v.1, h.2 v, decide_eq_true (show v.1 ∈ X from v.2)]
  rfl

/-- A spanning subgraph filtered by a symmetric boolean predicate on vertex tags `tag : V → T`. -/
@[expose] def edgeFilterSubgraph {V T : Type*} (G : SimpleGraph V) (tag : V → T)
    (keep : T → T → Bool) (hsym : ∀ a b, keep a b = keep b a) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ keep (tag u) (tag v) = true
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [hsym]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.irrefl h.1⟩

instance instDecidableRelEdgeFilterSubgraph {V T : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (tag : V → T) (keep : T → T → Bool)
    (hsym : ∀ a b, keep a b = keep b a) :
    DecidableRel (edgeFilterSubgraph G tag keep hsym).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Run a broadcast protocol `P` on `edgeFilterSubgraph G tag keep hsym` while executing on `G`,
tagging each message with the sender's `tag` and filtering received messages by `keep`. -/
@[expose] def onFilteredSubgraph {T I S M O : Type*} (keep : T → T → Bool)
    (P : BroadcastProtocol I S M O) :
    BroadcastProtocol (T × I) (T × S) (T × M) O where
  init p := (p.1, P.init p.2)
  send r s := (s.1, P.send r s.2)
  recv r s msgs :=
    (s.1, P.recv r s.2 (msgs.filterMap fun m => if keep s.1 m.1 then some m.2 else none))
  output s := P.output s.2

theorem protocolHasCongestBandwidth_onFilteredSubgraph {T I S M O : Type*}
    {keep : T → T → Bool} {P : BroadcastProtocol I S M O} {w₁ b₁ r₁ w₂ b₂ r₂ : ℕ}
    (hT : HasCongestBandwidth T w₁ b₁ r₁)
    (hP : ProtocolHasCongestBandwidth P w₂ b₂ r₂) :
    ProtocolHasCongestBandwidth (onFilteredSubgraph keep P)
      (w₁ + w₂ + 2) (max (max (w₁ + 1) (r₁ + 1)) (max b₁ b₂)) (r₁ + r₂) :=
  hasCongestBandwidth_prod hT hP

theorem onFilteredSubgraph_state {V T I S M O : Type*} [Fintype V]
    (P : BroadcastProtocol I S M O) (G : SimpleGraph V) [DecidableRel G.Adj]
    (tag : V → T) (keep : T → T → Bool) (hsym : ∀ a b, keep a b = keep b a)
    (x : V → I) (r : ℕ) (v : V) :
    (onFilteredSubgraph keep P).state G (fun u => (tag u, x u)) r v =
      (tag v, P.state (edgeFilterSubgraph G tag keep hsym) x r v) := by
  classical
  let H := edgeFilterSubgraph G tag keep hsym
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    change ((((onFilteredSubgraph keep P).state G _ r v).1),
      P.recv r (((onFilteredSubgraph keep P).state G _ r v).2) _) = _
    rw [ih v]
    congr 1
    congr 1
    rw [Multiset.filterMap_map]
    have hmap_eq :
        ((fun m : T × M => if keep (tag v) m.1 then some m.2 else none) ∘
          fun w => (onFilteredSubgraph keep P).send r
            ((onFilteredSubgraph keep P).state G (fun u => (tag u, x u)) r w)) =
        fun w => if keep (tag v) (tag w) then some (P.send r (P.state H x r w)) else none := by
      funext w
      change (if keep (tag v) ((onFilteredSubgraph keep P).state G (fun u => (tag u, x u)) r w).1 =
          true then
        some (P.send r ((onFilteredSubgraph keep P).state G (fun u => (tag u, x u)) r w).2)
      else none) = _
      rw [ih w]
    rw [hmap_eq]
    have hHnbr : H.neighborFinset v =
        (G.neighborFinset v).filter fun w => keep (tag v) (tag w) = true := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      rfl
    rw [hHnbr, Finset.filter_val]
    have haux : ∀ (s : Multiset V),
        (s.filterMap fun w =>
          if keep (tag v) (tag w) = true then some (P.send r (P.state H x r w)) else none) =
        (s.filter fun w => keep (tag v) (tag w) = true).map
          fun w => P.send r (P.state H x r w) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ihs =>
        by_cases ha : keep (tag v) (tag a) = true
        · simp [ha, ihs]
        · simp [ha, ihs]
    exact haux (G.neighborFinset v).val

theorem onFilteredSubgraph_run {V T I S M O : Type*} [Fintype V]
    (P : BroadcastProtocol I S M O) (G : SimpleGraph V) [DecidableRel G.Adj]
    (tag : V → T) (keep : T → T → Bool) (hsym : ∀ a b, keep a b = keep b a)
    (x : V → I) (r : ℕ) (v : V) :
    (onFilteredSubgraph keep P).run G (fun u => (tag u, x u)) r v =
      P.run (edgeFilterSubgraph G tag keep hsym) x r v := by
  change P.output ((onFilteredSubgraph keep P).state G (fun u => (tag u, x u)) r v).2 = _
  rw [onFilteredSubgraph_state P G tag keep hsym x r v]
  rfl

end Congest

end Papers.arxiv_2402_09011
