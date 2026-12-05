module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Dijkstra, Andrei Gagarin, Padraig
   Corcoran, Rhyd Lewis, "Greedy and randomized heuristics for optimization of k-domination
   models in digraphs and road networks", arXiv:2409.04226 (v1),
   https://arxiv.org/abs/2409.04226v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.KDomination.Basic
public import PaperLib.Combinatorics.Digraph.KDomination.ProbabilisticBound
public import PaperLib.Probability.Combinatorics.BinomialRandomDigraph
public import Papers.arxiv_2409_04226.RoadNetworkReachability

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős–Rényi Random Digraphs, Weighted Facility Cost, and Road-Network Experiments

This module formalizes the Erdős–Rényi random digraph probability model, the vertex-weighted
facility-location cost model, and the road-network degree-parameter invariants from Dijkstra,
Gagarin, Corcoran, and Lewis (`arXiv:2409.04226v1`):

1. **Erdős–Rényi random digraph model $\mathcal{D}(V, p)$**:
   `erdosRenyiDigraphMeasure` (specializing `Digraph.binomialRandomMeasure`), exact pair-event
   probabilities for distinct vertices $u \neq v$: single arc `erdosRenyi_single_arc_prob` ($p$),
   exclusive arc in either direction `erdosRenyi_exclusive_arc_prob` ($2p(1-p)$), both opposite
   arcs `erdosRenyi_both_arcs_prob` ($p^2$), undirected adjacency `erdosRenyi_areAdjacent_prob`
   ($p(2-p)$), neither arc `erdosRenyi_no_arc_prob` ($(1-p)^2$), the disjoint-union
   decomposition `erdosRenyi_areAdjacent_prob_eq_exclusive_add_both`, and the full pair-outcome
   partition `erdosRenyi_pair_outcome_partition` ($(1-p)^2 + 2p(1-p) + p^2 = 1$); together with
   expected total arc count `erdosRenyi_expected_arcCount` ($|V|(|V|-1)p$) and expected vertex
   in- and out-degrees `erdosRenyi_expected_inDegree` and `erdosRenyi_expected_outDegree`
   ($(|V|-1)p$).
2. **Vertex-weighted facility-location model**:
   total facility cost `weightedDominationCost`, minimum weighted $k$-domination cost
   `minWeightedKDominationCost`, feasibility upper bound
   `minWeightedKDominationCost_le_of_isKDominatingFinset`, attainment
   `exists_isKDominatingFinset_weightedDominationCost_eq`, unit-weight reduction
   `minWeightedKDominationCost_const_one` to `Digraph.kDominationNumber`, and threshold
   antitonicity on reachability digraphs.
3. **Road-network degree-parameter ordering, dead-ends, and Birmingham degree witnesses**:
   universal ordering `roadNetwork_degree_parameter_ordering`
   ($\delta^-(D) \le d^-_{\mathrm{ave}}(D) \le \Delta^-(D)$ and
   $\delta^-(D) \le d^-_{\mathrm{med}}(D) \le \Delta^-(D)$), vanishing minimum in-degree
   `roadNetwork_deadEnd_minInDegree_zero` on reversed reachability digraphs of road networks with
   a dead-end vertex, and exact degree statistics on
   `(reachabilityDigraph birminghamSampleNetwork 3).reverse`
   (`birminghamSample_minInDegree_zero`, `birminghamSample_maxInDegree_four`,
   `birminghamSample_averageInDegree`, `birminghamSample_medianInDegree`).

## Main declarations

- `erdosRenyiDigraphMeasure`, `erdosRenyi_single_arc_prob`, `erdosRenyi_exclusive_arc_prob`,
  `erdosRenyi_both_arcs_prob`, `erdosRenyi_areAdjacent_prob`, `erdosRenyi_no_arc_prob`,
  `erdosRenyi_areAdjacent_prob_eq_exclusive_add_both`, `erdosRenyi_pair_outcome_partition`,
  `erdosRenyi_expected_arcCount`, `erdosRenyi_expected_inDegree`, `erdosRenyi_expected_outDegree`
- `weightedDominationCost`, `minWeightedKDominationCost`,
  `minWeightedKDominationCost_le_of_isKDominatingFinset`,
  `exists_isKDominatingFinset_weightedDominationCost_eq`, `minWeightedKDominationCost_const_one`
- `roadNetwork_degree_parameter_ordering`, `roadNetwork_deadEnd_minInDegree_zero`,
  `birminghamSample_minInDegree_zero`, `birminghamSample_maxInDegree_four`,
  `birminghamSample_averageInDegree`, `birminghamSample_medianInDegree`

## Source correspondence

- `DiGraphs_v14a_arXiv.tex`:
  - Section 1.2 (*Reachability digraphs for vehicles in road networks*):
    `weightedDominationCost`, `minWeightedKDominationCost`,
    `minWeightedKDominationCost_le_of_isKDominatingFinset`,
    `exists_isKDominatingFinset_weightedDominationCost_eq`,
    `minWeightedKDominationCost_const_one`.
  - Section 3.2.2 (*Combining and tuning the randomized and greedy heuristics*):
    `roadNetwork_degree_parameter_ordering`.
  - Section 4 (*Computational Experiments*) and Section 4.2 (*Erdős–Rényi digraphs*):
    `erdosRenyiDigraphMeasure`, `erdosRenyi_single_arc_prob`, `erdosRenyi_exclusive_arc_prob`,
    `erdosRenyi_both_arcs_prob`, `erdosRenyi_areAdjacent_prob`, `erdosRenyi_no_arc_prob`,
    `erdosRenyi_areAdjacent_prob_eq_exclusive_add_both`, `erdosRenyi_pair_outcome_partition`,
    `erdosRenyi_expected_arcCount`, `erdosRenyi_expected_inDegree`,
    `erdosRenyi_expected_outDegree`.
  - Section 4.3 (*Road networks of Birmingham and the West Midlands conurbation*):
    `roadNetwork_deadEnd_minInDegree_zero`, `birminghamSample_minInDegree_zero`,
    `birminghamSample_maxInDegree_four`, `birminghamSample_averageInDegree`,
    `birminghamSample_medianInDegree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_04226

open Finset MeasureTheory

/-! ### 1. Erdős–Rényi Random Digraph Model $\mathcal{D}(V, p)$ -/

section ErdosRenyiModel

/-- The Erdős–Rényi random digraph probability measure $\mathcal{D}(V, p)$ on `Digraph V`,
including each ordered off-diagonal arc independently with probability `p : unitInterval`. -/
noncomputable abbrev erdosRenyiDigraphMeasure (V : Type*) (p : unitInterval) :
    MeasureTheory.Measure (Digraph V) :=
  Digraph.binomialRandomMeasure V p

/-- Probability that a specific directed arc `(u, v)` is present between distinct vertices `u ≠ v`
in $\mathcal{D}(V, p)$ equals `p`. -/
theorem erdosRenyi_single_arc_prob {V : Type*} (p : unitInterval) {u v : V} (huv : u ≠ v) :
    (erdosRenyiDigraphMeasure V p).real {D : Digraph V | D.Adj u v} = (p : ℝ) := by
  classical
  let B : Finset (V × V) := {(u, v)}
  have hB : (B : Set (V × V)) ⊆ Digraph.offDiagSet V := by
    intro x hx
    simp only [B, Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact huv
  have hset : {D : Digraph V | (B : Set (V × V)) ⊆ D.arcSet} =
      {D : Digraph V | D.Adj u v} := by
    ext D
    simp [B]
  rw [← hset, Digraph.binomialRandomMeasure_real_subset_arcSet p hB]
  simp [B]

private lemma erdosRenyi_one_way_arc_prob {V : Type*} (p : unitInterval) {u v : V}
    (huv : u ≠ v) :
    (erdosRenyiDigraphMeasure V p).real {D : Digraph V | D.Adj u v ∧ ¬ D.Adj v u} =
      (p : ℝ) * (1 - (p : ℝ)) := by
  classical
  let B : Finset (V × V) := {(u, v)}
  let C : Finset (V × V) := {(v, u)}
  have hB : (B : Set (V × V)) ⊆ Digraph.offDiagSet V := by
    intro x hx
    simp only [B, Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact huv
  have hC : (C : Set (V × V)) ⊆ Digraph.offDiagSet V := by
    intro x hx
    simp only [C, Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact huv.symm
  have hBC : Disjoint B C :=
    Finset.disjoint_singleton.mpr fun h ↦ huv (Prod.ext_iff.mp h).1
  have hset : {D : Digraph V |
      (B : Set (V × V)) ⊆ D.arcSet ∧ Disjoint (C : Set (V × V)) D.arcSet} =
      {D : Digraph V | D.Adj u v ∧ ¬ D.Adj v u} := by
    ext D
    simp [B, C]
  rw [← hset, Digraph.binomialRandomMeasure_real_subset_inter_disjoint p hB hC hBC]
  simp [B, C]

/-- Probability that two distinct vertices `u ≠ v` are connected by an exclusive single directed
arc in either direction in $\mathcal{D}(V, p)$ equals `2 * p * (1 - p)`. -/
theorem erdosRenyi_exclusive_arc_prob {V : Type*} (p : unitInterval) {u v : V} (huv : u ≠ v) :
    (erdosRenyiDigraphMeasure V p).real
        {D : Digraph V | (D.Adj u v ∧ ¬ D.Adj v u) ∨ (D.Adj v u ∧ ¬ D.Adj u v)} =
      2 * (p : ℝ) * (1 - (p : ℝ)) := by
  let S₁ : Set (Digraph V) := {D : Digraph V | D.Adj u v ∧ ¬ D.Adj v u}
  let S₂ : Set (Digraph V) := {D : Digraph V | D.Adj v u ∧ ¬ D.Adj u v}
  have hunion :
      {D : Digraph V | (D.Adj u v ∧ ¬ D.Adj v u) ∨ (D.Adj v u ∧ ¬ D.Adj u v)} = S₁ ∪ S₂ := rfl
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
  have hS₂_eq : S₂ = {D : Digraph V | D.Adj v u} ∩ {D : Digraph V | D.Adj u v}ᶜ := by
    ext D
    simp [S₂]
  have hS₂ : MeasurableSet S₂ := by
    rw [hS₂_eq]
    exact (Digraph.measurableSet_adj v u).inter (Digraph.measurableSet_adj u v).compl
  rw [hunion, measureReal_union hdisj hS₂, erdosRenyi_one_way_arc_prob p huv,
    erdosRenyi_one_way_arc_prob p huv.symm]
  ring

private lemma pairFinset_subset_offDiagSet {V : Type*} [DecidableEq V] {u v : V}
    (huv : u ≠ v) :
    (({(u, v), (v, u)} : Finset (V × V)) : Set (V × V)) ⊆ Digraph.offDiagSet V := by
  intro x hx
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact huv
  · exact huv.symm

private lemma card_pairFinset {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v) :
    ({(u, v), (v, u)} : Finset (V × V)).card = 2 :=
  Finset.card_pair fun h ↦ huv (Prod.ext_iff.mp h).1

/-- Probability that two distinct vertices `u ≠ v` are connected in both directions in
$\mathcal{D}(V, p)$ equals `p ^ 2`. -/
theorem erdosRenyi_both_arcs_prob {V : Type*} (p : unitInterval) {u v : V} (huv : u ≠ v) :
    (erdosRenyiDigraphMeasure V p).real {D : Digraph V | D.Adj u v ∧ D.Adj v u} = (p : ℝ) ^ 2 := by
  classical
  let B : Finset (V × V) := {(u, v), (v, u)}
  have hB : (B : Set (V × V)) ⊆ Digraph.offDiagSet V := pairFinset_subset_offDiagSet huv
  have hset : {D : Digraph V | (B : Set (V × V)) ⊆ D.arcSet} =
      {D : Digraph V | D.Adj u v ∧ D.Adj v u} := by
    ext D
    simp [B, Set.insert_subset_iff]
  rw [← hset, Digraph.binomialRandomMeasure_real_subset_arcSet p hB, card_pairFinset huv]

/-- Probability that neither `(u, v)` nor `(v, u)` is present between distinct vertices `u ≠ v`
in $\mathcal{D}(V, p)$ equals `(1 - p) ^ 2`. -/
theorem erdosRenyi_no_arc_prob {V : Type*} (p : unitInterval) {u v : V} (huv : u ≠ v) :
    (erdosRenyiDigraphMeasure V p).real {D : Digraph V | ¬ D.Adj u v ∧ ¬ D.Adj v u} =
      (1 - (p : ℝ)) ^ 2 := by
  classical
  let C : Finset (V × V) := {(u, v), (v, u)}
  have hC : (C : Set (V × V)) ⊆ Digraph.offDiagSet V := pairFinset_subset_offDiagSet huv
  have hset : {D : Digraph V | Disjoint (C : Set (V × V)) D.arcSet} =
      {D : Digraph V | ¬ D.Adj u v ∧ ¬ D.Adj v u} := by
    ext D
    simp [C]
  rw [← hset, Digraph.binomialRandomMeasure_real_disjoint_arcSet p hC, card_pairFinset huv]

/-- Probability that two distinct vertices `u ≠ v` are adjacent (`AreAdjacent D u v`) in
$\mathcal{D}(V, p)$ equals `p * (2 - p)`. -/
theorem erdosRenyi_areAdjacent_prob {V : Type*} (p : unitInterval) {u v : V} (huv : u ≠ v) :
    (erdosRenyiDigraphMeasure V p).real {D : Digraph V | AreAdjacent D u v} =
      (p : ℝ) * (2 - (p : ℝ)) := by
  classical
  let C : Finset (V × V) := {(u, v), (v, u)}
  have hC : (C : Set (V × V)) ⊆ Digraph.offDiagSet V := pairFinset_subset_offDiagSet huv
  have hcompl : {D : Digraph V | AreAdjacent D u v} =
      {D : Digraph V | Disjoint (C : Set (V × V)) D.arcSet}ᶜ := by
    ext D
    simp only [Set.mem_ofPred_eq, areAdjacent_iff, Set.mem_compl_iff, C]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.disjoint_insert_left,
      Set.disjoint_singleton_left, Digraph.mem_arcSet_iff]
    tauto
  rw [hcompl, measureReal_compl (Digraph.measurableSet_disjoint_arcSet C),
    probReal_univ, Digraph.binomialRandomMeasure_real_disjoint_arcSet p hC,
    card_pairFinset huv]
  ring

/-- Exact decomposition of the undirected adjacency probability `AreAdjacent D u v` into the
exclusive single-arc probability plus the mutual two-arc probability. -/
theorem erdosRenyi_areAdjacent_prob_eq_exclusive_add_both {V : Type*} (p : unitInterval)
    {u v : V} :
    (erdosRenyiDigraphMeasure V p).real {D : Digraph V | AreAdjacent D u v} =
      (erdosRenyiDigraphMeasure V p).real
        {D : Digraph V | (D.Adj u v ∧ ¬ D.Adj v u) ∨ (D.Adj v u ∧ ¬ D.Adj u v)} +
      (erdosRenyiDigraphMeasure V p).real {D : Digraph V | D.Adj u v ∧ D.Adj v u} := by
  let S_excl : Set (Digraph V) :=
    {D : Digraph V | (D.Adj u v ∧ ¬ D.Adj v u) ∨ (D.Adj v u ∧ ¬ D.Adj u v)}
  let S_both : Set (Digraph V) := {D : Digraph V | D.Adj u v ∧ D.Adj v u}
  have hunion : {D : Digraph V | AreAdjacent D u v} = S_excl ∪ S_both := by
    ext D
    simp only [Set.mem_ofPred_eq, areAdjacent_iff, Set.mem_union, S_excl, S_both]
    tauto
  have hdisj : Disjoint S_excl S_both :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.elim (fun h ↦ h.2 h2.2) (fun h ↦ h.2 h2.1)
  have hmeas : MeasurableSet S_both :=
    (Digraph.measurableSet_adj u v).inter (Digraph.measurableSet_adj v u)
  rw [hunion, measureReal_union hdisj hmeas]

/-- For `0 < p < 1`, the directed adjacency probability `p * (2 - p)` strictly exceeds the
undirected single-edge probability `p`. -/
theorem erdosRenyi_lt_areAdjacent_prob {V : Type*} (p : unitInterval) {u v : V} (huv : u ≠ v)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (p : ℝ) < (erdosRenyiDigraphMeasure V p).real {D : Digraph V | AreAdjacent D u v} := by
  rw [erdosRenyi_areAdjacent_prob p huv]
  nlinarith

/-- Partition of the ordered-pair sample space on `u ≠ v` into zero, one, and two directed arcs:
`(1 - p) ^ 2 + 2 * p * (1 - p) + p ^ 2 = 1`. -/
theorem erdosRenyi_pair_outcome_partition {V : Type*} (p : unitInterval) {u v : V}
    (huv : u ≠ v) :
    (erdosRenyiDigraphMeasure V p).real {D : Digraph V | ¬ D.Adj u v ∧ ¬ D.Adj v u} +
      (erdosRenyiDigraphMeasure V p).real
        {D : Digraph V | (D.Adj u v ∧ ¬ D.Adj v u) ∨ (D.Adj v u ∧ ¬ D.Adj u v)} +
      (erdosRenyiDigraphMeasure V p).real {D : Digraph V | D.Adj u v ∧ D.Adj v u} = 1 := by
  rw [erdosRenyi_no_arc_prob p huv, erdosRenyi_exclusive_arc_prob p huv,
    erdosRenyi_both_arcs_prob p huv]
  ring

/-- Expected number of directed arcs in $\mathcal{D}(V, p)$ on a finite vertex type `V` equals
`|V| * (|V| - 1) * p`. -/
theorem erdosRenyi_expected_arcCount {V : Type*} [Fintype V] (p : unitInterval) :
    ∫ D, (D.arcCount : ℝ) ∂(erdosRenyiDigraphMeasure V p) =
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) * (p : ℝ) := by
  let lin : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hae : (fun D : Digraph V ↦ (D.arcCount : ℝ)) =ᵐ[erdosRenyiDigraphMeasure V p]
      fun D ↦ ((@Digraph.forwardArcCount V D V lin.toLT id : ℝ) +
        (@Digraph.backwardArcCount V D V lin.toLT id : ℝ)) := by
    filter_upwards [Digraph.ae_isLoopless_binomialRandomMeasure (V := V) p] with D hD
    have hsum := @Digraph.IsLoopless.forwardArcCount_add_backwardArcCount_eq_arcCount
      V _ D hD V lin id Function.injective_id
    exact_mod_cast hsum.symm
  have hmeas_fwd : Measurable
      (fun D : Digraph V ↦ (@Digraph.forwardArcCount V D V lin.toLT id : ℝ)) :=
    Measurable.of_discrete.comp (@Digraph.measurable_forwardArcCount_id V _ lin)
  have hmeas_bwd : Measurable
      (fun D : Digraph V ↦ (@Digraph.backwardArcCount V D V lin.toLT id : ℝ)) :=
    Measurable.of_discrete.comp (@Digraph.measurable_backwardArcCount_id V _ lin)
  have hint_fwd : Integrable
      (fun D : Digraph V ↦ (@Digraph.forwardArcCount V D V lin.toLT id : ℝ))
      (erdosRenyiDigraphMeasure V p) := by
    refine Integrable.of_bound hmeas_fwd.aestronglyMeasurable
      ((Fintype.card V * Fintype.card V : ℕ) : ℝ) (Filter.Eventually.of_forall fun D ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr
      ((@Digraph.forwardArcCount_le_arcCount V _ D V lin.toLT id).trans
        ((Digraph.arcCount_mono le_top).trans_eq Digraph.arcCount_top))
  have hint_bwd : Integrable
      (fun D : Digraph V ↦ (@Digraph.backwardArcCount V D V lin.toLT id : ℝ))
      (erdosRenyiDigraphMeasure V p) := by
    refine Integrable.of_bound hmeas_bwd.aestronglyMeasurable
      ((Fintype.card V * Fintype.card V : ℕ) : ℝ) (Filter.Eventually.of_forall fun D ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr
      ((@Digraph.backwardArcCount_le_arcCount V _ D V lin.toLT id).trans
        ((Digraph.arcCount_mono le_top).trans_eq Digraph.arcCount_top))
  rw [integral_congr_ae hae, integral_add hint_fwd hint_bwd,
    @Digraph.integral_forwardArcCount_binomialRandomMeasure V _ lin p,
    @Digraph.integral_backwardArcCount_binomialRandomMeasure V _ lin p]
  have hmul : ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) =
      2 * ((Fintype.card V).choose 2 : ℝ) := by
    exact_mod_cast (Digraph.two_mul_choose_two_eq (Fintype.card V)).symm
  rw [hmul]
  ring

private lemma integral_sum_erase_arcIndicator {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (v : V) (f : V → V × V)
    (hf : ∀ u ∈ Finset.univ.erase v, (f u).1 ≠ (f u).2) :
    ∫ D, (∑ u ∈ Finset.univ.erase v, Digraph.arcIndicator (f u) D)
      ∂(erdosRenyiDigraphMeasure V p) = ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) := by
  have hint : ∀ u ∈ Finset.univ.erase v,
      Integrable (Digraph.arcIndicator (f u)) (erdosRenyiDigraphMeasure V p) := by
    intro u _
    refine Integrable.of_bound
      (Digraph.measurable_arcIndicator (f u)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun D ↦ ?_)
    have hmem := Digraph.arcIndicator_mem_Icc (f u) D
    rw [Real.norm_of_nonneg hmem.1]
    exact hmem.2
  rw [integral_finsetSum (Finset.univ.erase v) hint]
  have hterm : ∀ u ∈ Finset.univ.erase v,
      ∫ D, Digraph.arcIndicator (f u) D ∂(erdosRenyiDigraphMeasure V p) = (p : ℝ) := by
    intro u hu
    rw [Digraph.arcIndicator_eq_indicator,
      integral_indicator_one (Digraph.measurableSet_adj (f u).1 (f u).2),
      erdosRenyi_single_arc_prob p (hf u hu)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- Expected in-degree of any vertex `v` in $\mathcal{D}(V, p)$ on a finite vertex type `V`
equals `(|V| - 1) * p`. -/
theorem erdosRenyi_expected_inDegree {V : Type*} [Fintype V] (p : unitInterval) (v : V) :
    ∫ D, (D.inDegree v : ℝ) ∂(erdosRenyiDigraphMeasure V p) =
      ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) := by
  classical
  have hae : (fun D : Digraph V ↦ (D.inDegree v : ℝ)) =ᵐ[erdosRenyiDigraphMeasure V p]
      fun D ↦ ∑ u ∈ Finset.univ.erase v, Digraph.arcIndicator (u, v) D := by
    filter_upwards [Digraph.ae_isLoopless_binomialRandomMeasure (V := V) p] with D hD
    rw [Digraph.inDegree_eq_card_filter]
    have hfilt : (Finset.univ.filter fun u ↦ D.Adj u v) =
        (Finset.univ.erase v).filter fun u ↦ D.Adj u v := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
      exact ⟨fun huv ↦ ⟨hD.ne_of_adj huv, huv⟩, fun h ↦ h.2⟩
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases huv : D.Adj u v <;> simp [huv]
  rw [integral_congr_ae hae]
  exact integral_sum_erase_arcIndicator p v (fun u ↦ (u, v)) fun u hu ↦
    Finset.ne_of_mem_erase hu

/-- Expected out-degree of any vertex `v` in $\mathcal{D}(V, p)$ on a finite vertex type `V`
equals `(|V| - 1) * p`. -/
theorem erdosRenyi_expected_outDegree {V : Type*} [Fintype V] (p : unitInterval) (v : V) :
    ∫ D, (D.outDegree v : ℝ) ∂(erdosRenyiDigraphMeasure V p) =
      ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) := by
  classical
  have hae : (fun D : Digraph V ↦ (D.outDegree v : ℝ)) =ᵐ[erdosRenyiDigraphMeasure V p]
      fun D ↦ ∑ w ∈ Finset.univ.erase v, Digraph.arcIndicator (v, w) D := by
    filter_upwards [Digraph.ae_isLoopless_binomialRandomMeasure (V := V) p] with D hD
    rw [Digraph.outDegree_eq_card_filter]
    have hfilt : (Finset.univ.filter fun w ↦ D.Adj v w) =
        (Finset.univ.erase v).filter fun w ↦ D.Adj v w := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
      exact ⟨fun hvw ↦ ⟨(hD.ne_of_adj hvw).symm, hvw⟩, fun h ↦ h.2⟩
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hvw : D.Adj v w <;> simp [hvw]
  rw [integral_congr_ae hae]
  exact integral_sum_erase_arcIndicator p v (fun w ↦ (v, w)) fun w hw ↦
    (Finset.ne_of_mem_erase hw).symm

end ErdosRenyiModel

/-! ### 2. Vertex-Weighted Facility-Location Model -/

section WeightedFacilityLocation

variable {V : Type*}

/-- Total facility opening and operating cost of a vertex subset `X` under vertex weights
`w : V → ℝ`. -/
def weightedDominationCost (w : V → ℝ) (X : Finset V) : ℝ :=
  ∑ v ∈ X, w v

/-- Definitional unfolding of `weightedDominationCost`. -/
lemma weightedDominationCost_def (w : V → ℝ) (X : Finset V) :
    weightedDominationCost w X = ∑ v ∈ X, w v := rfl

/-- Evaluation of `weightedDominationCost` as a finite sum over `X`. -/
@[simp, grind =] theorem weightedDominationCost_apply (w : V → ℝ) (X : Finset V) :
    weightedDominationCost w X = ∑ v ∈ X, w v := rfl

/-- Under unit vertex weights `fun _ ↦ 1`, `weightedDominationCost` equals `X.card`. -/
theorem weightedDominationCost_const_one (X : Finset V) :
    weightedDominationCost (fun _ ↦ (1 : ℝ)) X = (X.card : ℝ) := by
  simp

/-- When all vertex costs are nonnegative, `weightedDominationCost w` is monotone with respect
to finset inclusion. -/
theorem weightedDominationCost_mono_of_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {X Y : Finset V} (hXY : X ⊆ Y) :
    weightedDominationCost w X ≤ weightedDominationCost w Y :=
  Finset.sum_le_sum_of_subset_of_nonneg hXY fun v _ _ ↦ hw v

/-- Minimum total vertex cost of a `k`-dominating finset in a finite digraph `D` under vertex
costs `w : V → ℝ`. -/
noncomputable def minWeightedKDominationCost [Fintype V] (D : Digraph V) (k : ℕ)
    (w : V → ℝ) : ℝ :=
  sInf ((fun X : Finset V ↦ weightedDominationCost w X) ''
    {X : Finset V | D.IsKDominatingFinset k X})

/-- Definitional unfolding of `minWeightedKDominationCost`. -/
lemma minWeightedKDominationCost_def [Fintype V] (D : Digraph V) (k : ℕ) (w : V → ℝ) :
    minWeightedKDominationCost D k w =
      sInf ((fun X : Finset V ↦ weightedDominationCost w X) ''
        {X : Finset V | D.IsKDominatingFinset k X}) := rfl

private lemma finite_weightedDominationCost_image [Fintype V] (D : Digraph V) (k : ℕ)
    (w : V → ℝ) :
    ((fun X : Finset V ↦ weightedDominationCost w X) ''
      {X : Finset V | D.IsKDominatingFinset k X}).Finite :=
  (Set.toFinite _).image _

private lemma nonempty_weightedDominationCost_image [Fintype V] (D : Digraph V) (k : ℕ)
    (w : V → ℝ) :
    ((fun X : Finset V ↦ weightedDominationCost w X) ''
      {X : Finset V | D.IsKDominatingFinset k X}).Nonempty :=
  ⟨weightedDominationCost w Finset.univ, Finset.univ, D.isKDominatingFinset_univ k, rfl⟩

/-- The minimum weighted `k`-domination cost of `D` is at most `weightedDominationCost w X` for
every `k`-dominating finset `X` of `D`. -/
theorem minWeightedKDominationCost_le_of_isKDominatingFinset [Fintype V] {D : Digraph V} {k : ℕ}
    {w : V → ℝ} {X : Finset V} (hX : D.IsKDominatingFinset k X) :
    minWeightedKDominationCost D k w ≤ weightedDominationCost w X :=
  csInf_le (finite_weightedDominationCost_image D k w).bddBelow ⟨X, hX, rfl⟩

/-- Every finite digraph admits a `k`-dominating finset achieving
`minWeightedKDominationCost D k w`. -/
theorem exists_isKDominatingFinset_weightedDominationCost_eq [Fintype V] (D : Digraph V)
    (k : ℕ) (w : V → ℝ) :
    ∃ X : Finset V, D.IsKDominatingFinset k X ∧
      weightedDominationCost w X = minWeightedKDominationCost D k w :=
  (nonempty_weightedDominationCost_image D k w).csInf_mem
    (finite_weightedDominationCost_image D k w)

/-- When all vertex weights are nonnegative, every finite digraph admits a minimal `k`-dominating
finset achieving `minWeightedKDominationCost D k w`. -/
theorem exists_isMinimalKDominatingFinset_weightedDominationCost_eq [Fintype V] (D : Digraph V)
    (k : ℕ) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ X : Finset V, D.IsMinimalKDominatingFinset k X ∧
      weightedDominationCost w X = minWeightedKDominationCost D k w := by
  obtain ⟨X, hX, hcost⟩ := exists_isKDominatingFinset_weightedDominationCost_eq D k w
  obtain ⟨Y, hYX, hYmin⟩ := D.exists_isMinimalKDominatingFinset_subset k hX
  have hle := weightedDominationCost_mono_of_nonneg hw hYX
  have hge := minWeightedKDominationCost_le_of_isKDominatingFinset (w := w)
    hYmin.isKDominatingFinset
  exact ⟨Y, hYmin, le_antisymm (hle.trans_eq hcost) hge⟩

/-- Under unit vertex weights `fun _ ↦ 1`, `minWeightedKDominationCost` reduces to the
cardinality-based `k`-domination number `D.kDominationNumber k`. -/
theorem minWeightedKDominationCost_const_one [Fintype V] (D : Digraph V) (k : ℕ) :
    minWeightedKDominationCost D k (fun _ ↦ 1) = (D.kDominationNumber k : ℝ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, hX, hcard⟩ := D.exists_isKDominatingFinset_card_eq_kDominationNumber k
    calc
      minWeightedKDominationCost D k (fun _ ↦ 1)
          ≤ weightedDominationCost (fun _ ↦ 1) X :=
        minWeightedKDominationCost_le_of_isKDominatingFinset hX
      _ = (X.card : ℝ) := weightedDominationCost_const_one X
      _ = (D.kDominationNumber k : ℝ) := by rw [hcard]
  · obtain ⟨X, hX, hcost⟩ := exists_isKDominatingFinset_weightedDominationCost_eq D k (fun _ ↦ 1)
    calc
      (D.kDominationNumber k : ℝ)
          ≤ (X.card : ℝ) := Nat.cast_le.mpr (D.kDominationNumber_le_of_isKDominatingFinset hX)
      _ = weightedDominationCost (fun _ ↦ 1) X := (weightedDominationCost_const_one X).symm
      _ = minWeightedKDominationCost D k (fun _ ↦ 1) := hcost

/-- Adding directed arcs cannot increase the minimum weighted `k`-domination cost. -/
theorem minWeightedKDominationCost_anti [Fintype V] {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂)
    (k : ℕ) (w : V → ℝ) :
    minWeightedKDominationCost D₂ k w ≤ minWeightedKDominationCost D₁ k w := by
  obtain ⟨X, hX, hcost⟩ := exists_isKDominatingFinset_weightedDominationCost_eq D₁ k w
  exact (minWeightedKDominationCost_le_of_isKDominatingFinset (hX.of_le hD)).trans_eq hcost

/-- Increasing the reachability threshold `r` cannot increase the minimum weighted refuelling
`k`-domination cost on `(reachabilityDigraph N r).reverse`. -/
theorem minWeightedKDominationCost_reverse_reachabilityDigraph_anti [Fintype V]
    (N : RoadNetwork V) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (k : ℕ) (w : V → ℝ) :
    minWeightedKDominationCost (reachabilityDigraph N r₂).reverse k w ≤
      minWeightedKDominationCost (reachabilityDigraph N r₁).reverse k w :=
  minWeightedKDominationCost_anti (Digraph.reverse_mono (reachabilityDigraph_mono N hr)) k w

end WeightedFacilityLocation

/-! ### 3. Road-Network Degree-Parameter Ordering and Birmingham Degree Witnesses -/

section RoadNetworkDegreeStats

/-- On any nonempty finite digraph `D`, both the average in-degree and the median in-degree lie
between the minimum in-degree `D.minInDegree` and the maximum in-degree `D.maxInDegree`. -/
theorem roadNetwork_degree_parameter_ordering {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) :
    (D.minInDegree : ℝ) ≤ D.averageInDegree ∧
      D.averageInDegree ≤ (D.maxInDegree : ℝ) ∧
      (D.minInDegree : ℝ) ≤ D.medianInDegree ∧
      D.medianInDegree ≤ (D.maxInDegree : ℝ) :=
  ⟨D.minInDegree_le_averageInDegree, D.averageInDegree_le_maxInDegree,
    D.minInDegree_le_medianInDegree, D.medianInDegree_le_maxInDegree⟩

private lemma eq_of_arrowWalk_of_deadEnd {V : Type*} (N : RoadNetwork V) {v₀ : V}
    (hv₀ : ∀ u : V, ¬ N.graph.Adj v₀ u) {w : V}
    (p : TauCeti.ArrowWalk N.graph.AdjHom v₀ w) : v₀ = w := by
  induction p with
  | nil => rfl
  | @cons x y p e ih =>
    subst ih
    exact absurd e.down (hv₀ y)

/-- A dead-end vertex `v₀` (having no outgoing road segments in `N.graph`) has out-degree `0` in
`reachabilityDigraph N r`. -/
theorem reachabilityDigraph_outDegree_eq_zero_of_deadEnd {V : Type*} [Fintype V]
    (N : RoadNetwork V) (r : ℝ) {v₀ : V} (hv₀ : ∀ u : V, ¬ N.graph.Adj v₀ u) :
    (reachabilityDigraph N r).outDegree v₀ = 0 := by
  rw [Digraph.outDegree_eq_zero_iff]
  rintro w ⟨hne, p, _⟩
  exact hne (eq_of_arrowWalk_of_deadEnd N hv₀ p)

/-- If a road network `N` has a dead-end vertex `v₀` with no outgoing arcs, then the reversed
reachability digraph `(reachabilityDigraph N r).reverse` has minimum in-degree `0`. -/
theorem roadNetwork_deadEnd_minInDegree_zero {V : Type*} [Fintype V] (N : RoadNetwork V)
    (r : ℝ) (v₀ : V) (hv₀ : ∀ u : V, ¬ N.graph.Adj v₀ u) :
    (reachabilityDigraph N r).reverse.minInDegree = 0 := by
  have hin : (reachabilityDigraph N r).reverse.inDegree v₀ = 0 := by
    rw [Digraph.inDegree_reverse]
    exact reachabilityDigraph_outDegree_eq_zero_of_deadEnd N r hv₀
  exact Nat.eq_zero_of_le_zero
    ((Digraph.minInDegree_le (reachabilityDigraph N r).reverse v₀).trans_eq hin)

private def birminghamRevInNbrFinset : Fin 5 → Finset (Fin 5)
  | 0 => {1, 2, 3, 4}
  | 1 => {0, 2, 4}
  | 2 => {0, 1, 3, 4}
  | 3 => {0, 1}
  | 4 => ∅

private lemma birminghamRev_inNeighborSet_eq (v : Fin 5) :
    (reachabilityDigraph birminghamSampleNetwork 3).reverse.inNeighborSet v =
      (birminghamRevInNbrFinset v : Set (Fin 5)) := by
  ext u
  rw [Digraph.mem_inNeighborSet_iff, reverse_reachabilityDigraph_birminghamSampleNetwork_adj,
    Finset.mem_coe]
  fin_cases v <;> fin_cases u <;> decide

private lemma birminghamRev_inDegree_eq (v : Fin 5) :
    (reachabilityDigraph birminghamSampleNetwork 3).reverse.inDegree v =
      (birminghamRevInNbrFinset v).card := by
  rw [Digraph.inDegree_def, birminghamRev_inNeighborSet_eq, Set.ncard_coe_finset]

/-- The reversed reachability digraph `(reachabilityDigraph birminghamSampleNetwork 3).reverse`
has minimum in-degree `0` (attained at dead-end vertex `4`). -/
theorem birminghamSample_minInDegree_zero :
    (reachabilityDigraph birminghamSampleNetwork 3).reverse.minInDegree = 0 := by
  have hin4 : (reachabilityDigraph birminghamSampleNetwork 3).reverse.inDegree 4 = 0 := by
    rw [birminghamRev_inDegree_eq]
    decide
  exact Nat.eq_zero_of_le_zero ((Digraph.minInDegree_le _ (4 : Fin 5)).trans_eq hin4)

/-- The reversed reachability digraph `(reachabilityDigraph birminghamSampleNetwork 3).reverse`
has maximum in-degree `4` (attained at roundabout vertices `0` and `2`). -/
theorem birminghamSample_maxInDegree_four :
    (reachabilityDigraph birminghamSampleNetwork 3).reverse.maxInDegree = 4 := by
  let R := (reachabilityDigraph birminghamSampleNetwork 3).reverse
  refine le_antisymm ?_ ?_
  · rw [Digraph.maxInDegree_le_iff]
    intro v
    rw [birminghamRev_inDegree_eq]
    fin_cases v <;> decide
  · have hin0 : R.inDegree 0 = 4 := by
      rw [birminghamRev_inDegree_eq]
      decide
    exact hin0 ▸ R.inDegree_le_maxInDegree 0

/-- The reversed reachability digraph `(reachabilityDigraph birminghamSampleNetwork 3).reverse`
has average in-degree `13 / 5` (since the vertex in-degrees are `4, 3, 4, 2, 0`). -/
theorem birminghamSample_averageInDegree :
    (reachabilityDigraph birminghamSampleNetwork 3).reverse.averageInDegree = 13 / 5 := by
  rw [Digraph.averageInDegree_def, Fintype.card_fin]
  have hsum : ∑ v : Fin 5,
      (reachabilityDigraph birminghamSampleNetwork 3).reverse.inDegree v = 13 := by
    simp_rw [birminghamRev_inDegree_eq]
    decide
  have hsumR : ∑ v : Fin 5,
      ((reachabilityDigraph birminghamSampleNetwork 3).reverse.inDegree v : ℝ) = 13 := by
    exact_mod_cast hsum
  rw [hsumR]
  norm_num

/-- The reversed reachability digraph `(reachabilityDigraph birminghamSampleNetwork 3).reverse`
has median in-degree `3` (the middle value of the sorted in-degree sequence `(0, 2, 3, 4, 4)`). -/
theorem birminghamSample_medianInDegree :
    (reachabilityDigraph birminghamSampleNetwork 3).reverse.medianInDegree = 3 := by
  let R := (reachabilityDigraph birminghamSampleNetwork 3).reverse
  have hodd : Odd (Fintype.card (Fin 5)) := by decide
  rw [Digraph.medianInDegree_of_odd R hodd]
  have hge : 3 ≤ R.sortedInDegreeSeq ⟨Fintype.card (Fin 5) / 2, by decide⟩ := by
    rw [Digraph.le_sortedInDegreeSeq_iff]
    have hcard : #{v : Fin 5 | R.inDegree v < 3} = 2 := by
      classical
      have hfilt : (Finset.univ.filter fun v : Fin 5 ↦ R.inDegree v < 3) =
          Finset.univ.filter fun v : Fin 5 ↦ (birminghamRevInNbrFinset v).card < 3 := by
        ext v
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, birminghamRev_inDegree_eq]
      rw [hfilt]
      decide
    rw [hcard]
    decide
  have hlt : R.sortedInDegreeSeq ⟨Fintype.card (Fin 5) / 2, by decide⟩ < 4 := by
    rw [Digraph.sortedInDegreeSeq_lt_iff]
    have hcard : #{v : Fin 5 | R.inDegree v < 4} = 3 := by
      classical
      have hfilt : (Finset.univ.filter fun v : Fin 5 ↦ R.inDegree v < 4) =
          Finset.univ.filter fun v : Fin 5 ↦ (birminghamRevInNbrFinset v).card < 4 := by
        ext v
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, birminghamRev_inDegree_eq]
      rw [hfilt]
      decide
    rw [hcard]
    decide
  have hmed : R.sortedInDegreeSeq ⟨Fintype.card (Fin 5) / 2, by decide⟩ = 3 := by omega
  rw [hmed]
  norm_num

end RoadNetworkDegreeStats

end Papers.arxiv_2409_04226
