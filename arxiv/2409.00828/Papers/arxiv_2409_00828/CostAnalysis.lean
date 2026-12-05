module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Sutcliffe, "Smarter k-Partitioning
   of ZX-Diagrams for Improved Quantum Circuit Simulation", arXiv:2409.00828,
   https://arxiv.org/abs/2409.00828. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00828.SegmentRegrouping
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy `minpair` Contraction, Cost Bounds, CNOT Spread, and Compound-Circuit Separation

This module formalizes the complexity analysis, hypergraph duality, greedy `minpair` contraction
schedule, projected runtime bounds, CNOT normal-spread distribution, and compound-circuit
separation from Sections 2.3, 3.3, 3.4, 4, Appendix B, and Appendix D of Matthew Sutcliffe,
*"Smarter k-Partitioning of ZX-Diagrams for Improved Quantum Circuit Simulation"*
(`arXiv:2409.00828`, `main.tex:90-116, 255-394, 478-573`).

## Main definitions

* `Papers.arxiv_2409_00828.vertexEdgeDual`: dual hypergraph exchanging edges for vertices
  and degree-`d` vertices for `d`-ended hyperedges (`sec:background:partitioning`, `main.tex:111`).
* `Papers.arxiv_2409_00828.pairUnionCard`, `Papers.arxiv_2409_00828.minpair`,
  `Papers.arxiv_2409_00828.greedyRegroupAll`, `Papers.arxiv_2409_00828.sCrossref`,
  `Papers.arxiv_2409_00828.maxRegroupExponent`: greedy `minpair` contraction schedule,
  exact cross-reference cost `S_crossref = ∑ 2^{minpair(H_i)}`, and memory exponent
  `max_i minpair(H_i)` (`main.tex:261-271, 505`).
* `Papers.arxiv_2409_00828.sDecomp`, `Papers.arxiv_2409_00828.sPrecomp`,
  `Papers.arxiv_2409_00828.tDecomp`, `Papers.arxiv_2409_00828.tSmart`: direct decomposition
  and smart-partitioning cost and projected runtime formulas (`main.tex:267-268, 483-495`).
* `Papers.arxiv_2409_00828.linearChainScopes`: `k`-segment linear chain with `n` cuts per
  link (`main.tex:342`).
* `Papers.arxiv_2409_00828.compoundCliqueGraph`: compound graph of `k` internal `K_m` cliques
  linked by `r` inter-clique edges (`app:compoundCircuits`, `main.tex:555-573`).
* `Papers.arxiv_2409_00828.cnotSpreadDensity`,
  `Papers.arxiv_2409_00828.cnotSpreadRelative`: Gaussian CNOT qubit-spread distribution
  (`main.tex:346-348`).

## Main results

* `Papers.arxiv_2409_00828.dualHyperedge_ncard_eq_degree` and
  `Papers.arxiv_2409_00828.vertex_cut_to_hyperedge_cut`: exact vertex-to-hyperedge duality.
* `Papers.arxiv_2409_00828.disconnected_sum_ge_balanced` and
  `Papers.arxiv_2409_00828.disconnected_sum_le_prod`: disconnected T-count cost bounds
  (`main.tex:93`).
* `Papers.arxiv_2409_00828.greedyRegroupAll_sound` and
  `Papers.arxiv_2409_00828.sCrossref_le_steps_mul_two_pow_max`: end-to-end soundness and
  complexity/memory bounds for greedy `minpair` contraction.
* `Papers.arxiv_2409_00828.sSmart_k_one_eq_sDecomp` and
  `Papers.arxiv_2409_00828.optimal_k_le_sDecomp`: `k = 1` special-case dominance
  (`main.tex:325, 374, 510`).
* `Papers.arxiv_2409_00828.linearChain_sequential_cost` and
  `Papers.arxiv_2409_00828.linearChain_minpair_eq`: exact `(k - 2) 2^{2n} + 2^n` linear-chain
  cross-reference cost versus naive `2^{(k-1)n}` (`main.tex:342`).
* `Papers.arxiv_2409_00828.compoundCliqueGraph_treewidth_ge` and
  `Papers.arxiv_2409_00828.compound_circuit_separation_witness`: treewidth `≥ m - 1` lower
  bound via `CslibFrontier` `SimpleGraph.treewidth` paired with `m`-independent smart-partitioning
  cost (`app:compoundCircuits`).
* `Papers.arxiv_2409_00828.cnotSpreadRelative_sigma3_dq4`,
  `Papers.arxiv_2409_00828.tendsto_cnotSpreadRelative_zero`,
  `Papers.arxiv_2409_00828.tendsto_cnotSpreadRelative_atTop`: exact analytical properties of
  the CNOT spread distribution (`main.tex:346-348`).
-/

public section

namespace Papers.arxiv_2409_00828

open Cslib.Logic.PL.CSP Filter Topology
open scoped BigOperators Finset

/-! ### Vertex-cut to hyperedge-cut duality (`sec:background:partitioning`, `main.tex:111`) -/

/-- The dual hyperedge corresponding to vertex `v` of a simple graph `G`: the set of all edges of
`G` incident to `v` (`main.tex:111`). -/
def dualHyperedge {V : Type*} (G : SimpleGraph V) (v : V) : Set (Sym2 V) :=
  G.incidenceSet v

/-- The dual hypergraph of a simple graph `G`, exchanging every edge for a vertex and every
`d`-degree vertex for a `d`-ended hyperedge (`main.tex:111`). -/
def vertexEdgeDual {V : Type*} (G : SimpleGraph V) : Hypergraph (Sym2 V) where
  vertexSet := G.edgeSet
  edgeSet := Set.range (dualHyperedge G)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨v, rfl⟩ e he
    exact he.1

/-- An edge `e` of `G` belongs to `dualHyperedge G v` iff `e ∈ G.edgeSet` and `v ∈ e`. -/
theorem mem_dualHyperedge_iff {V : Type*} (G : SimpleGraph V) (v : V) (e : Sym2 V) :
    e ∈ dualHyperedge G v ↔ e ∈ G.edgeSet ∧ v ∈ e :=
  Iff.rfl

/-- Every `d`-degree vertex of a finite simple graph `G` becomes a `d`-ended hyperedge in
`vertexEdgeDual G` (`main.tex:111`). -/
theorem dualHyperedge_ncard_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (dualHyperedge G v).ncard = G.degree v :=
  G.ncard_incidenceSet v

/-- Vertex-cut to hyperedge-cut duality (`main.tex:111`): if a vertex separator `S` removes all
vertices common to both `A`-edges and `B`-edges (no vertex outside `S` is incident to both an
edge in `EA` and an edge in `EB`), then removing the hyperedges `{dualHyperedge G v | v ∈ S}`
leaves no hyperedge straddling `EA` and `EB`. -/
theorem vertex_cut_to_hyperedge_cut {V : Type*} (G : SimpleGraph V) (S : Set V)
    (EA EB : Set (Sym2 V))
    (hsep : ∀ v ∉ S, ∀ eA ∈ EA, ∀ eB ∈ EB,
      ¬ (eA ∈ G.incidenceSet v ∧ eB ∈ G.incidenceSet v)) :
    ∀ h ∈ (vertexEdgeDual G).edgeSet \ (dualHyperedge G '' S),
      ¬ ((h ∩ EA).Nonempty ∧ (h ∩ EB).Nonempty) := by
  rintro h ⟨⟨v, rfl⟩, hvnot⟩ ⟨⟨eA, heAh, heAA⟩, ⟨eB, heBh, heBB⟩⟩
  have hvS : v ∉ S := fun hv ↦ hvnot ⟨v, hv, rfl⟩
  exact hsep v hvS eA heAA eB heBB ⟨heAh, heBh⟩

/-! ### Disconnected subgraph T-count cost bounds (`sec:background:partitioning`, `main.tex:93`) -/

/-- **Balanced bi-partition lower bound** (`main.tex:93`): for any decomposition efficiency
`α : ℝ` and T-counts `tA, tB : ℝ` summing to `t = tA + tB`,
`2 · 2^{α t / 2} ≤ 2^{α tA} + 2^{α tB}`. -/
theorem disconnected_sum_ge_balanced (α tA tB : ℝ) :
    2 * (2 : ℝ) ^ (α * ((tA + tB) / 2)) ≤ (2 : ℝ) ^ (α * tA) + (2 : ℝ) ^ (α * tB) := by
  set u : ℝ := (2 : ℝ) ^ (α * (tA / 2))
  set v : ℝ := (2 : ℝ) ^ (α * (tB / 2))
  have hu2 : u * u = (2 : ℝ) ^ (α * tA) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hv2 : v * v = (2 : ℝ) ^ (α * tB) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have huv : u * v = (2 : ℝ) ^ (α * ((tA + tB) / 2)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
  nlinarith

/-- Equality holds in `disconnected_sum_ge_balanced` iff `α * tA = α * tB` (so for `α > 0`,
iff `tA = tB = (tA + tB) / 2`, `main.tex:93`). -/
theorem disconnected_sum_eq_balanced_iff {α tA tB : ℝ} (hα : 0 < α) :
    (2 : ℝ) ^ (α * tA) + (2 : ℝ) ^ (α * tB) = 2 * (2 : ℝ) ^ (α * ((tA + tB) / 2)) ↔
      tA = tB := by
  set u : ℝ := (2 : ℝ) ^ (α * (tA / 2))
  set v : ℝ := (2 : ℝ) ^ (α * (tB / 2))
  have hu2 : u * u = (2 : ℝ) ^ (α * tA) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hv2 : v * v = (2 : ℝ) ^ (α * tB) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have huv : u * v = (2 : ℝ) ^ (α * ((tA + tB) / 2)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  constructor
  · intro heq
    have hsq : (u - v) ^ 2 = 0 := by nlinarith
    have huv_eq : u = v := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hexp : α * (tA / 2) = α * (tB / 2) :=
      (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective huv_eq
    have hdiv : tA / 2 = tB / 2 := mul_left_cancel₀ hα.ne' hexp
    linarith
  · rintro rfl
    have : tA + tA = 2 * tA := by ring
    rw [this, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    ring

/-- **Disconnected T-count speedup** (`main.tex:93`): whenever both subgraphs satisfy
`1 ≤ α * tA` and `1 ≤ α * tB`, independent decomposition strictly improves upon or matches
unpartitioned decomposition: `2^{α tA} + 2^{α tB} ≤ 2^{α (tA + tB)}`. -/
theorem disconnected_sum_le_prod {α tA tB : ℝ} (hA : 1 ≤ α * tA) (hB : 1 ≤ α * tB) :
    (2 : ℝ) ^ (α * tA) + (2 : ℝ) ^ (α * tB) ≤ (2 : ℝ) ^ (α * (tA + tB)) := by
  have hu : (2 : ℝ) ≤ (2 : ℝ) ^ (α * tA) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hA
  have hv : (2 : ℝ) ≤ (2 : ℝ) ^ (α * tB) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hB
  have hprod : (2 : ℝ) ^ (α * (tA + tB)) = (2 : ℝ) ^ (α * tA) * (2 : ℝ) ^ (α * tB) := by
    rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [hprod]
  nlinarith

/-! ### Greedy `minpair` contraction schedule, `S_crossref`, and memory bound -/

/-- Number of collective local parameters `|P_A ∪ P_B|` of two segments (`main.tex:216, 261`). -/
@[expose] def pairUnionCard {R V : Type*} [DecidableEq V] (s₁ s₂ : Segment R V) : ℕ :=
  (s₁.scope.toFinset ∪ s₂.scope.toFinset).card

/-- Inclusion-exclusion relation between collective local parameters `|P_A ∪ P_B|` and the sum
`c_A + c_B`: subtracting shared parameters `|P_A ∩ P_B|` yields the exact union cardinality
(`main.tex:216, 261, 295`). -/
theorem pairUnionCard_add_inter {R V : Type*} [DecidableEq V] (s₁ s₂ : Segment R V) :
    pairUnionCard s₁ s₂ + (s₁.scope.toFinset ∩ s₂.scope.toFinset).card =
      s₁.scope.toFinset.card + s₂.scope.toFinset.card :=
  Finset.card_union_add_card_inter s₁.scope.toFinset s₂.scope.toFinset

/-- Concrete witness on Table 1's connected segments `{a, b}` and `{b, c}` (`main.tex:187, 295`)
showing that the collective parameter count `|P_A ∪ P_B| = 3` is strictly smaller than the sum
`c_A + c_B = 4` because the shared cut `b` is counted once in the union. -/
theorem pairUnionCard_lt_sum_table1_witness :
    let sA : Segment ℂ ℕ := { scope := [0, 1], entries := #[] }
    let sB : Segment ℂ ℕ := { scope := [1, 2], entries := #[] }
    pairUnionCard sA sB = 3 ∧
      sA.scope.toFinset.card + sB.scope.toFinset.card = 4 ∧
      pairUnionCard sA sB < sA.scope.toFinset.card + sB.scope.toFinset.card := by
  decide

/-- All ordered distinct pairs `(i, j)` with `i < j` among `k` segments. -/
@[expose] def distinctPairs (k : ℕ) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun i ↦
    ((List.finRange k).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)

/-- Exact count of candidate pairs examined by `minpair(H)` on a `k`-segment hypergraph:
`k(k - 1)/2 = O(k^2)` (`main.tex:261`). -/
theorem length_distinctPairs (k : ℕ) : (distinctPairs k).length = k * (k - 1) / 2 := by
  have hnodup : (distinctPairs k).Nodup := by
    rw [distinctPairs, List.nodup_flatMap]
    refine ⟨fun i _ ↦
      ((List.nodup_finRange k).filter _).map (fun _ _ h ↦ (Prod.mk.inj h).2), ?_⟩
    exact (List.nodup_finRange k).imp fun {i₁ i₂} hne p hp₁ hp₂ ↦ by
      simp only [List.mem_map, List.mem_filter] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  rw [← List.toFinset_card_of_nodup hnodup]
  have hset : (distinctPairs k).toFinset =
      (Finset.univ : Finset (Fin k)).offDiag.filter fun p ↦ p.1 < p.2 := by
    ext ⟨i, j⟩
    simp only [distinctPairs, List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map, List.mem_filter, decide_eq_true_eq, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_univ]
    constructor
    · rintro ⟨a, b, hab, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨ne_of_lt hab, hab⟩
    · rintro ⟨_, hij⟩
      exact ⟨i, j, hij, rfl⟩
  rw [hset]
  have hdisj :
      Disjoint ((Finset.univ : Finset (Fin k)).offDiag.filter fun p ↦ p.1 < p.2)
        ((Finset.univ : Finset (Fin k)).offDiag.filter fun p ↦ p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hunion :
      ((Finset.univ : Finset (Fin k)).offDiag.filter fun p ↦ p.1 < p.2) ∪
        ((Finset.univ : Finset (Fin k)).offDiag.filter fun p ↦ p.2 < p.1) =
        (Finset.univ : Finset (Fin k)).offDiag := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hne, h⟩
      · exact Or.inr ⟨hne, h⟩
  have hswap :
      ((Finset.univ : Finset (Fin k)).offDiag.filter fun p ↦ p.2 < p.1).card =
        ((Finset.univ : Finset (Fin k)).offDiag.filter fun p ↦ p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.symm, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.symm, hp.2⟩
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, hswap, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hsum
  have hmul : k * k - k = k * (k - 1) := by
    cases k with
    | zero => simp
    | succ m => simp [Nat.mul_succ]
  omega

private def bestPairAux {R V : Type*} [DecidableEq V] (segs : List (Segment R V))
    (best : { p : Fin segs.length × Fin segs.length // p.1 ≠ p.2 }) :
    List { p : Fin segs.length × Fin segs.length // p.1 ≠ p.2 } →
      { p : Fin segs.length × Fin segs.length // p.1 ≠ p.2 }
  | [] => best
  | q :: qs =>
    let best' :=
      if pairUnionCard segs[q.1.1] segs[q.1.2] < pairUnionCard segs[best.1.1] segs[best.1.2] then
        q
      else best
    bestPairAux segs best' qs

private lemma bestPairAux_le_best {R V : Type*} [DecidableEq V] (segs : List (Segment R V))
    (best : { p : Fin segs.length × Fin segs.length // p.1 ≠ p.2 })
    (qs : List { p : Fin segs.length × Fin segs.length // p.1 ≠ p.2 }) :
    pairUnionCard segs[(bestPairAux segs best qs).1.1] segs[(bestPairAux segs best qs).1.2] ≤
      pairUnionCard segs[best.1.1] segs[best.1.2] := by
  induction qs generalizing best with
  | nil => exact le_rfl
  | cons q qs ih =>
    simp only [bestPairAux]
    split_ifs with h
    · exact le_trans (ih q) (le_of_lt h)
    · exact ih best

private lemma bestPairAux_le_mem {R V : Type*} [DecidableEq V] (segs : List (Segment R V))
    (best : { p : Fin segs.length × Fin segs.length // p.1 ≠ p.2 })
    (qs : List { p : Fin segs.length × Fin segs.length // p.1 ≠ p.2 })
    {r : { p : Fin segs.length × Fin segs.length // p.1 ≠ p.2 }} (hr : r ∈ qs) :
    pairUnionCard segs[(bestPairAux segs best qs).1.1] segs[(bestPairAux segs best qs).1.2] ≤
      pairUnionCard segs[r.1.1] segs[r.1.2] := by
  induction qs generalizing best with
  | nil => simp at hr
  | cons q qs ih =>
    simp only [bestPairAux]
    rcases List.mem_cons.mp hr with rfl | hr'
    · split_ifs with h
      · exact bestPairAux_le_best segs _ qs
      · exact le_trans (bestPairAux_le_best segs best qs) (Nat.le_of_not_lt h)
    · exact ih _ hr'

/-- Select a distinct pair `(i, j)` (`i ≠ j`) minimizing `pairUnionCard segs[i] segs[j]`
(`findCheapestFusePair` / `minpair` argmin, `main.tex:24, 261`). -/
def cheapestPair {R V : Type*} [DecidableEq V] (segs : List (Segment R V))
    (h2 : 2 ≤ segs.length) : { p : Fin segs.length × Fin segs.length // p.1 ≠ p.2 } :=
  let init : { p : Fin segs.length × Fin segs.length // p.1 ≠ p.2 } :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by intro h; simp at h⟩
  let candidates : List { p : Fin segs.length × Fin segs.length // p.1 ≠ p.2 } :=
    (List.finRange segs.length).flatMap fun i ↦
      (List.finRange segs.length).filterMap fun j ↦
        if h : i ≠ j then some ⟨(i, j), h⟩ else none
  bestPairAux segs init candidates

/-- The minimum collective local parameter count `minpair(H)` over all distinct pairs of
segments in `H` (`main.tex:24, 261, 268`), returning `0` when `H` has fewer than 2 segments. -/
def minpair {R V : Type*} [DecidableEq V] (segs : List (Segment R V)) : ℕ :=
  if h : 2 ≤ segs.length then
    let p := cheapestPair segs h
    pairUnionCard segs[p.1.1] segs[p.1.2]
  else 0

/-- `minpair` is a lower bound on `pairUnionCard` for every distinct pair `i ≠ j`. -/
theorem minpair_le_pairUnionCard {R V : Type*} [DecidableEq V]
    (segs : List (Segment R V)) {i j : Fin segs.length} (hij : i ≠ j) :
    minpair segs ≤ pairUnionCard segs[i] segs[j] := by
  have h2 : 2 ≤ segs.length := by
    have hcard : 2 ≤ Fintype.card (Fin segs.length) := by
      have : ({i, j} : Finset (Fin segs.length)).card ≤ Finset.univ.card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_pair hij, Finset.card_univ] at this
      exact this
    simpa using hcard
  rw [minpair, dite_eq_left h2]
  dsimp only [cheapestPair]
  refine bestPairAux_le_mem segs _ _ (r := ⟨(i, j), hij⟩) ?_
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  exact ⟨i, j, by simp [hij]⟩

/-- For `2 ≤ segs.length`, `cheapestPair` attains `minpair segs`. -/
theorem cheapestPair_eq_minpair {R V : Type*} [DecidableEq V]
    (segs : List (Segment R V)) (h2 : 2 ≤ segs.length) :
    pairUnionCard segs[(cheapestPair segs h2).1.1] segs[(cheapestPair segs h2).1.2] =
      minpair segs := by
  rw [minpair, dite_eq_left h2]

/-- One greedy `minpair`-optimal pairwise regrouping step. -/
def greedyStep {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    (segs : List (Segment R V)) (h2 : 2 ≤ segs.length) : List (Segment R V) :=
  let p := cheapestPair segs h2
  regroupStep segs p.1.1 p.1.2

/-- Full greedy `minpair` pairwise contraction loop (`main.tex:261-271, 295-315`): repeatedly
regroups `cheapestPair` until at most 1 segment remains. -/
def greedyRegroupAll {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    (segs : List (Segment R V)) : List (Segment R V) :=
  if h2 : 2 ≤ segs.length then
    greedyRegroupAll (greedyStep segs h2)
  else
    segs
termination_by segs.length
decreasing_by
  simp only [greedyStep, length_regroupStep segs (cheapestPair segs h2).2]
  omega

/-- Exact cross-reference computation count `S_crossref = ∑_{i=0}^{k-2} 2^{minpair(H_i)}`
(`main.tex:268`). -/
def sCrossref {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    (segs : List (Segment R V)) : ℕ :=
  if h2 : 2 ≤ segs.length then
    2 ^ minpair segs + sCrossref (greedyStep segs h2)
  else
    0
termination_by segs.length
decreasing_by
  simp only [greedyStep, length_regroupStep segs (cheapestPair segs h2).2]
  omega

/-- Peak regrouping parameter exponent `max_{i=0..k-2} minpair(H_i)` governing peak working
memory overhead (`main.tex:505`). -/
def maxRegroupExponent {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    (segs : List (Segment R V)) : ℕ :=
  if h2 : 2 ≤ segs.length then
    max (minpair segs) (maxRegroupExponent (greedyStep segs h2))
  else
    0
termination_by segs.length
decreasing_by
  simp only [greedyStep, length_regroupStep segs (cheapestPair segs h2).2]
  omega

/-- **End-to-End Soundness of Greedy `minpair` Contraction** (`sec:methods:regrouping`,
`main.tex:261-315`): starting from any `k ≥ 1` segments satisfying `EveryParamShared`, greedy
`minpair` regrouping terminates in a single `0`-parameter segment whose sole scalar entry equals
the exact global contraction `msbContraction segs`. -/
theorem greedyRegroupAll_sound {R V : Type*} [CommSemiring R] [DecidableEq V]
    (segs : List (Segment R V)) (hne : 1 ≤ segs.length) (hshared : EveryParamShared segs) :
    ∃ segFinal : Segment R V,
      greedyRegroupAll segs = [segFinal] ∧
      segFinal.scope = [] ∧
      segFinal.entries.getD 0 0 = msbContraction segs := by
  unfold greedyRegroupAll
  split_ifs with h2
  · have hlen' : (greedyStep segs h2).length = segs.length - 1 :=
      length_regroupStep segs (cheapestPair segs h2).2
    have hne' : 1 ≤ (greedyStep segs h2).length := by omega
    have hshared' : EveryParamShared (greedyStep segs h2) :=
      everyParamShared_regroupStep (cheapestPair segs h2).2 hshared
    rcases greedyRegroupAll_sound (greedyStep segs h2) hne' hshared' with
      ⟨segFinal, hrec, hscope, hcontr⟩
    refine ⟨segFinal, hrec, hscope, ?_⟩
    rw [hcontr]
    exact msbContraction_regroupStep segs (cheapestPair segs h2).2
  · have hlen1 : segs.length = 1 := by omega
    rcases List.length_eq_one_iff.mp hlen1 with ⟨segFinal, hsf⟩
    have hscope : segFinal.scope = [] :=
      scope_eq_nil_of_singleton_everyParamShared (hsf ▸ hshared)
    refine ⟨segFinal, hsf, hscope, ?_⟩
    rw [hsf]
    exact singleton_entry_eq_msbContraction hscope
termination_by segs.length
decreasing_by
  simp only [greedyStep, length_regroupStep segs (cheapestPair segs h2).2]
  omega

/-- **Per-step memory bound** (`main.tex:505`): the segment created at a greedy step has at most
`minpair segs` parameters and scalar array size at most `2 ^ minpair segs`. -/
theorem greedyStep_head_size_le {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    (segs : List (Segment R V)) (h2 : 2 ≤ segs.length) :
    let hne : 0 < (greedyStep segs h2).length := by
      rw [greedyStep, length_regroupStep segs (cheapestPair segs h2).2]; omega
    ((greedyStep segs h2)[0]'hne).scope.length ≤ minpair segs ∧
      ((greedyStep segs h2)[0]'hne).entries.size ≤ 2 ^ minpair segs := by
  intro hne
  set p := cheapestPair segs h2
  have hscope_le :
      ((greedyStep segs h2)[0]'hne).scope.length ≤
        (commonParams segs[p.1.1].scope segs[p.1.2].scope).length :=
    length_exclusiveParams_le_commonParams _ _ _
  have hcommon_eq : (commonParams segs[p.1.1].scope segs[p.1.2].scope).length = minpair segs := by
    rw [← List.toFinset_card_of_nodup (nodup_commonParams _ _), toFinset_commonParams]
    exact cheapestPair_eq_minpair segs h2
  have hlen_le : ((greedyStep segs h2)[0]'hne).scope.length ≤ minpair segs := by
    omega
  have hwf : ((greedyStep segs h2)[0]'hne).WellFormed 2 := regroupPair_wellFormed _ _ _
  refine ⟨hlen_le, ?_⟩
  rw [FactorTable.WellFormed] at hwf
  rw [hwf]
  exact Nat.pow_le_pow_right (by decide) hlen_le

/-- **Cross-reference complexity bound**: `S_crossref ≤ (k - 1) · 2^{max_i minpair(H_i)}`. -/
theorem sCrossref_le_steps_mul_two_pow_max {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    (segs : List (Segment R V)) :
    sCrossref segs ≤ (segs.length - 1) * 2 ^ maxRegroupExponent segs := by
  unfold sCrossref maxRegroupExponent
  split_ifs with h2
  · have hlen' : (greedyStep segs h2).length = segs.length - 1 :=
      length_regroupStep segs (cheapestPair segs h2).2
    have ih := sCrossref_le_steps_mul_two_pow_max (greedyStep segs h2)
    have hpow1 : 2 ^ minpair segs ≤
        2 ^ max (minpair segs) (maxRegroupExponent (greedyStep segs h2)) :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hpow2 : 2 ^ maxRegroupExponent (greedyStep segs h2) ≤
        2 ^ max (minpair segs) (maxRegroupExponent (greedyStep segs h2)) :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    have hmul :
        ((greedyStep segs h2).length - 1) * 2 ^ maxRegroupExponent (greedyStep segs h2) ≤
          (segs.length - 2) *
            2 ^ max (minpair segs) (maxRegroupExponent (greedyStep segs h2)) := by
      rw [hlen']
      exact Nat.mul_le_mul_left _ hpow2
    have hsplit : segs.length - 1 = 1 + (segs.length - 2) := by omega
    rw [hsplit, add_mul, one_mul]
    exact Nat.add_le_add hpow1 (le_trans ih hmul)
  · simp
termination_by segs.length
decreasing_by
  simp only [greedyStep, length_regroupStep segs (cheapestPair segs h2).2]
  omega

/-! ### Cost equations, projected runtimes, `k = 1` dominance, and crossover
(`main.tex:267-283, 483-510`) -/

/-- Direct stabilizer decomposition cost `S_decomp = 2^{α t}` (`main.tex:86, 483`). -/
noncomputable def sDecomp (α : ℝ) (t : ℕ) : ℝ :=
  (2 : ℝ) ^ (α * (t : ℝ))

/-- Smart-partitioning precomputation cost `S_precomp = ∑_{i=1}^k 2^{α t_i + c_i}`
(`main.tex:267`). -/
noncomputable def sPrecomp (α : ℝ) {k : ℕ} (t c : Fin k → ℕ) : ℝ :=
  ∑ i : Fin k, (2 : ℝ) ^ (α * (t i : ℝ) + (c i : ℝ))

/-- Projected runtime of direct decomposition `T_decomp = S_decomp / R_decomp`
(`main.tex:493`). -/
noncomputable def tDecomp (α : ℝ) (t : ℕ) (rDecomp : ℝ) : ℝ :=
  sDecomp α t / rDecomp

/-- Projected runtime of smart partitioning `T_smart = T_overhead + S_precomp / R_precomp +
S_crossref / R_crossref` (`main.tex:495`). -/
noncomputable def tSmart (tOverhead sPre sCross rPre rCross : ℝ) : ℝ :=
  tOverhead + sPre / rPre + sCross / rCross

/-- **`k = 1` special case** (`main.tex:325, 374, 510`): for an unpartitioned diagram (`k = 1`,
`c_0 = 0`, `t_0 = t`), `S_precomp = S_decomp` and `S_crossref = 0`, so `S_smart = S_decomp`. -/
theorem sSmart_k_one_eq_sDecomp {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    (α : ℝ) (t : ℕ) (s : Segment R V) :
    sPrecomp α (k := 1) (fun _ ↦ t) (fun _ ↦ 0) + (sCrossref [s] : ℝ) = sDecomp α t := by
  have hcross : sCrossref [s] = 0 := by
    unfold sCrossref
    simp
  rw [hcross, sPrecomp, sDecomp]
  simp

/-- **Optimal-`k` dominance** (`main.tex:325, 374, 510`): selecting the optimal `k` over any
finite candidate set containing `k = 1` never exceeds the direct decomposition cost `S_decomp`. -/
theorem optimal_k_le_sDecomp {α : ℝ} {t : ℕ} {ks : Finset ℕ} (h1 : 1 ∈ ks)
    (smartCost : ℕ → ℝ) (hcost1 : smartCost 1 = sDecomp α t) :
    ∃ kOpt ∈ ks,
      (∀ k ∈ ks, smartCost kOpt ≤ smartCost k) ∧ smartCost kOpt ≤ sDecomp α t := by
  have hne : ks.Nonempty := ⟨1, h1⟩
  rcases Finset.exists_min_image ks smartCost hne with ⟨kOpt, hkOpt, hmin⟩
  exact ⟨kOpt, hkOpt, hmin, hcost1 ▸ hmin 1 h1⟩

/-- **Crossover balance bound** (`main.tex:282`): the combined cost `S_precomp + S_crossref`
lies within a factor of `2` of `max S_precomp S_crossref`, minimized at the crossover point. -/
theorem crossover_balance_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ≤ a + b ∧ a + b ≤ 2 * max a b := by
  constructor
  · exact max_le (by linarith) (by linarith)
  · have h1 : a ≤ max a b := le_max_left a b
    have h2 : b ≤ max a b := le_max_right a b
    linarith

/-! ### Linear `n`-qubit chain: `O(k · 2^{2n})` versus naive `2^{(k-1)n}` (`main.tex:342`) -/

/-- The `i`-th segment's cut-parameter scope in a `k`-segment linear chain where adjacent
segments share `n` disjoint cut parameters `(edgeIdx, wireIdx)` (`main.tex:342`). -/
@[expose] def linearChainScope (k n i : ℕ) : List (ℕ × ℕ) :=
  (if 0 < i then (List.range n).map fun j ↦ (i - 1, j) else []) ++
  (if i + 1 < k then (List.range n).map fun j ↦ (i, j) else [])

/-- The full `k`-segment linear chain of empty-table segments with width `n` cuts per link
(`main.tex:342`). -/
@[expose] def linearChainSegments (k n : ℕ) : List (Segment ℂ (ℕ × ℕ)) :=
  (List.range k).map fun i ↦ { scope := linearChainScope k n i, entries := #[] }

/-- Sequential left-to-right cross-reference cost of contracting a `k`-segment linear chain of
link width `n`: `(k - 2) * 2^(2n) + 2^n` for `k ≥ 2` (`main.tex:342`). -/
@[expose] def linearChainSeqCost (k n : ℕ) : ℕ :=
  if k ≤ 1 then 0 else (k - 2) * 2 ^ (2 * n) + 2 ^ n

private lemma linearChainSegments_getElem (k n : ℕ)
    (i : Fin (linearChainSegments k n).length) :
    (linearChainSegments k n)[i] = { scope := linearChainScope k n i.1, entries := #[] } := by
  change (linearChainSegments k n)[i.1]'i.2 = _
  simp [linearChainSegments]

private lemma card_toFinset_linearChainScope (k n i : ℕ) :
    (linearChainScope k n i).toFinset.card =
      (if 0 < i then n else 0) + (if i + 1 < k then n else 0) := by
  rw [linearChainScope, List.toFinset_append]
  have hdisj : Disjoint
      ((if 0 < i then (List.range n).map fun j ↦ (i - 1, j) else []).toFinset)
      ((if i + 1 < k then (List.range n).map fun j ↦ (i, j) else []).toFinset) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    split_ifs at hp1 hp2 with h0 h1
    · simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hp1 hp2
      rcases hp1 with ⟨j1, _, rfl⟩
      rcases hp2 with ⟨j2, _, hEq⟩
      have hfst := (Prod.mk.inj hEq).1
      omega
    all_goals simp at hp1 hp2
  rw [Finset.card_union_of_disjoint hdisj]
  congr 1
  · split_ifs
    · have hnd : ((List.range n).map fun j ↦ (i - 1, j)).Nodup :=
        (List.nodup_range).map (fun _ _ h ↦ (Prod.mk.inj h).2)
      rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range]
    · simp
  · split_ifs
    · have hnd : ((List.range n).map fun j ↦ (i, j)).Nodup :=
        (List.nodup_range).map (fun _ _ h ↦ (Prod.mk.inj h).2)
      rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range]
    · simp

/-- Total number of distinct cut parameters in a `k`-segment linear chain of link width `n`
(`k ≥ 1`) is `(k - 1) * n`, giving naive cost `2^{(k - 1) * n}` (`main.tex:342`). -/
theorem linearChain_total_cuts {k n : ℕ} (hk : 1 ≤ k) :
    (FactorTable.vars (linearChainSegments k n)).card = (k - 1) * n := by
  have hset : FactorTable.vars (linearChainSegments k n) =
      (Finset.range (k - 1)) ×ˢ (Finset.range n) := by
    ext ⟨a, b⟩
    simp only [FactorTable.vars, linearChainSegments, linearChainScope, List.mem_toFinset,
      List.mem_flatMap, List.mem_map, List.mem_range, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨i, hik, rfl⟩, hp⟩
      rw [List.mem_append] at hp
      rcases hp with hp | hp <;> split_ifs at hp with hcond
      · simp only [List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hjn, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨by omega, hjn⟩
      · simp at hp
      · simp only [List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hjn, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨by omega, hjn⟩
      · simp at hp
    · rintro ⟨ha, hb⟩
      refine ⟨{ scope := linearChainScope k n a, entries := #[] }, ⟨a, by omega, rfl⟩, ?_⟩
      rw [linearChainScope, List.mem_append]
      right
      rw [ite_eq_left (by omega : a + 1 < k)]
      exact List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩
  rw [hset, Finset.card_product, Finset.card_range, Finset.card_range]

/-- **Linear-chain `minpair` value** (`main.tex:342`): on a `k`-segment linear chain (`k ≥ 3`) of
link width `n`, `minpair` equals `2 * n` (and equals `n` at `k = 2`), matching the exact
`O(k · 2^{2n})` complexity bound versus naive `2^{(k-1)n}`. -/
theorem linearChain_minpair_eq {k n : ℕ} (hk : 3 ≤ k) :
    minpair (linearChainSegments k n) = 2 * n := by
  have hlen : (linearChainSegments k n).length = k := by simp [linearChainSegments]
  apply le_antisymm
  · have hi0 : 0 < (linearChainSegments k n).length := by omega
    have hi1 : 1 < (linearChainSegments k n).length := by omega
    let idx0 : Fin (linearChainSegments k n).length := ⟨0, hi0⟩
    let idx1 : Fin (linearChainSegments k n).length := ⟨1, hi1⟩
    have hle := minpair_le_pairUnionCard (linearChainSegments k n)
      (i := idx0) (j := idx1) (by intro h; simp [idx0, idx1] at h)
    have hpair :
        pairUnionCard (linearChainSegments k n)[idx0] (linearChainSegments k n)[idx1] = 2 * n := by
      rw [pairUnionCard, linearChainSegments_getElem, linearChainSegments_getElem]
      dsimp only [idx0, idx1]
      have hsub : (linearChainScope k n 0).toFinset ⊆ (linearChainScope k n 1).toFinset := by
        intro p hp
        simp only [linearChainScope, lt_self_iff_false, ↓reduceIte, List.nil_append,
          show 0 + 1 < k by omega, List.mem_toFinset, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hjn, rfl⟩
        simp only [linearChainScope, show 0 < 1 by decide, ↓reduceIte, Nat.sub_self,
          List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_range]
        exact Or.inl ⟨j, hjn, rfl⟩
      rw [Finset.union_eq_right.mpr hsub, card_toFinset_linearChainScope k n 1]
      simp only [show 0 < 1 by decide, show 1 + 1 < k by omega, ↓reduceIte]
      omega
    omega
  · have h2 : 2 ≤ (linearChainSegments k n).length := by omega
    rw [← cheapestPair_eq_minpair (linearChainSegments k n) h2]
    suffices ∀ i j : Fin (linearChainSegments k n).length, i ≠ j →
        2 * n ≤ pairUnionCard (linearChainSegments k n)[i] (linearChainSegments k n)[j] by
      exact this _ _ (cheapestPair (linearChainSegments k n) h2).2
    intro i j hij
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have ha_lt : i.1 < k := by omega
    have hb_lt : j.1 < k := by omega
    rw [pairUnionCard, linearChainSegments_getElem, linearChainSegments_getElem]
    dsimp only
    -- Either `i` or `j` is interior (size `2n`), or they are the disjoint endpoints `0` and `k-1`.
    by_cases h1 : 0 < i.1 ∧ i.1 + 1 < k
    · have hle := Finset.card_le_card
        (Finset.subset_union_left (s₁ := (linearChainScope k n i.1).toFinset)
          (s₂ := (linearChainScope k n j.1).toFinset))
      rw [card_toFinset_linearChainScope k n i.1] at hle
      simp only [h1.1, h1.2, ↓reduceIte] at hle
      omega
    · by_cases h2' : 0 < j.1 ∧ j.1 + 1 < k
      · have hle := Finset.card_le_card
          (Finset.subset_union_right (s₁ := (linearChainScope k n i.1).toFinset)
            (s₂ := (linearChainScope k n j.1).toFinset))
        rw [card_toFinset_linearChainScope k n j.1] at hle
        simp only [h2'.1, h2'.2, ↓reduceIte] at hle
        omega
      · -- Both indices are endpoints `{0, k - 1}`; since `k ≥ 3`, their scopes are disjoint.
        have hdisj :
            Disjoint (linearChainScope k n i.1).toFinset
              (linearChainScope k n j.1).toFinset := by
          rw [Finset.disjoint_left]
          intro q hq1 hq2
          have hend1 : i.1 = 0 ∨ i.1 = k - 1 := by omega
          have hend2 : j.1 = 0 ∨ j.1 = k - 1 := by omega
          rcases hend1 with ha0 | hak <;> rcases hend2 with hb0 | hbk
          · exact hne (ha0.trans hb0.symm)
          · simp only [ha0, hbk, linearChainScope, lt_self_iff_false, ↓reduceIte,
              List.nil_append, show 0 + 1 < k by omega, show 0 < k - 1 by omega,
              show ¬ (k - 1 + 1 < k) by omega, List.append_nil, List.mem_toFinset, List.mem_map,
              List.mem_range] at hq1 hq2
            rcases hq1 with ⟨j1, _, rfl⟩
            rcases hq2 with ⟨j2, _, hEq⟩
            have := (Prod.mk.inj hEq).1
            omega
          · simp only [hak, hb0, linearChainScope, lt_self_iff_false, ↓reduceIte,
              List.nil_append, show 0 + 1 < k by omega, show 0 < k - 1 by omega,
              show ¬ (k - 1 + 1 < k) by omega, List.append_nil, List.mem_toFinset, List.mem_map,
              List.mem_range] at hq1 hq2
            rcases hq1 with ⟨j1, _, rfl⟩
            rcases hq2 with ⟨j2, _, hEq⟩
            have := (Prod.mk.inj hEq).1
            omega
          · exact hne (hak.trans hbk.symm)
        rw [Finset.card_union_of_disjoint hdisj,
          card_toFinset_linearChainScope k n i.1,
          card_toFinset_linearChainScope k n j.1]
        have hend1 : i.1 = 0 ∨ i.1 = k - 1 := by omega
        have hend2 : j.1 = 0 ∨ j.1 = k - 1 := by omega
        rcases hend1 with ha0 | hak <;> rcases hend2 with hb0 | hbk
        · exact absurd (ha0.trans hb0.symm) hne
        · simp [ha0, hbk, show 0 + 1 < k by omega, show 0 < k - 1 by omega,
            show ¬ (k - 1 + 1 < k) by omega]
          omega
        · simp [hak, hb0, show 0 + 1 < k by omega, show 0 < k - 1 by omega,
            show ¬ (k - 1 + 1 < k) by omega]
          omega
        · exact absurd (hak.trans hbk.symm) hne

/-- Linear-chain sequential cross-reference cost is bounded by `(k - 1) · 2^{2n}` (`O(k 2^{2n})`)
and matches the paper's 4-segment 9-cut example (`k = 4, n = 3 ↦ 136 < 512 = 2^9`,
`main.tex:179, 342`). -/
theorem linearChainSeqCost_le_and_example (k n : ℕ) :
    linearChainSeqCost k n ≤ (k - 1) * 2 ^ (2 * n) ∧ linearChainSeqCost 4 3 = 136 := by
  constructor
  · simp only [linearChainSeqCost]
    split_ifs with hk
    · exact Nat.zero_le _
    · have hpow : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
      have hsplit : k - 1 = (k - 2) + 1 := by omega
      rw [hsplit, add_mul, one_mul]
      exact Nat.add_le_add_left hpow _
  · decide

/-! ### Compound circuit treewidth & cost separation (`app:compoundCircuits`, `main.tex:555-573`) -/

/-- A compound circuit connectivity graph consisting of `k` internally complete cliques `K_m`
(`G_1, ..., G_k`) connected sequentially in a chain by `r` inter-clique edges between adjacent
cliques (`app:compoundCircuits`, `main.tex:560-570`). -/
def compoundCliqueGraph (k m r : ℕ) : SimpleGraph (Fin k × Fin m) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      ((u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1) ∧ u.2 = v.2 ∧ u.2.1 < r)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm, h2 ▸ h3⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, h2⟩ | ⟨h1, _, _⟩
    · exact h2 rfl
    · omega⟩

/-- **High treewidth lower bound for compound circuits** (`app:compoundCircuits`, `main.tex:560`):
every nonempty (`1 ≤ k`) compound graph of `K_m` cliques has treewidth at least `m - 1`
(computed via `CslibFrontier`'s canonical `SimpleGraph.treewidth`), independent of how sparsely
the cliques are interconnected. -/
theorem compoundCliqueGraph_treewidth_ge {k m r : ℕ} (hk : 1 ≤ k) :
    m - 1 ≤ (compoundCliqueGraph k m r).treewidth := by
  let f : (⊤ : SimpleGraph (Fin m)) →g compoundCliqueGraph k m r :=
    { toFun := fun v ↦ (⟨0, hk⟩, v)
      map_rel' := fun {u v} huv ↦ Or.inl ⟨rfl, huv⟩ }
  have hinj : Function.Injective f := fun u v h ↦ (Prod.mk.inj h).2
  have hle := SimpleGraph.treewidth_le_of_hom f hinj
  rw [SimpleGraph.treewidth_top, Fintype.card_fin] at hle
  exact hle

/-- **Smart-partitioning upper bound on compound circuits** (`app:compoundCircuits`,
`main.tex:560-562`): partitioning `compoundCliqueGraph k m r` into its `k` cliques (each of
T-count `τ`, local cut count `≤ 2r`, linear-chain cross-ref cost `≤ (k - 1) 2^{2r}`) yields
total cost independent of the internal clique density `m`. -/
theorem compoundCliqueGraph_smart_precomp_le (α : ℝ) {k τ r : ℕ}
    (c : Fin k → ℕ) (hc : ∀ i, c i ≤ 2 * r) :
    sPrecomp α (fun _ : Fin k ↦ τ) c ≤
      (k : ℝ) * (2 : ℝ) ^ (α * (τ : ℝ) + (2 * r : ℕ)) := by
  rw [sPrecomp]
  calc ∑ i : Fin k, (2 : ℝ) ^ (α * (τ : ℝ) + (c i : ℝ))
      ≤ ∑ _i : Fin k, (2 : ℝ) ^ (α * (τ : ℝ) + ((2 * r : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
        have hci : (c i : ℝ) ≤ ((2 * r : ℕ) : ℝ) := Nat.cast_le.mpr (hc i)
        linarith
    _ = (k : ℝ) * (2 : ℝ) ^ (α * (τ : ℝ) + ((2 * r : ℕ) : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- **Concrete 5-clique compound-circuit separation witness** (`app:compoundCircuits`,
`main.tex:560-572`): for `k = 5` cliques of size `m = 20` linked by `r = 2` inter-clique cuts
(with T-count `τ = 20` per clique and `α = 1/2`), the compound graph simultaneously has
treewidth `≥ 19` (beyond small-treewidth tensor contraction) while smart partitioning achieves
total cost strictly below direct stabilizer decomposition `S_decomp`. -/
theorem compound_circuit_separation_witness :
    19 ≤ (compoundCliqueGraph 5 20 2).treewidth ∧
      (5 : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (20 : ℕ) + ((2 * 2 : ℕ) : ℝ)) +
        (linearChainSeqCost 5 2 : ℝ) < sDecomp (1 / 2) (5 * 20) := by
  refine ⟨compoundCliqueGraph_treewidth_ge (k := 5) (m := 20) (r := 2) (by decide), ?_⟩
  rw [sDecomp]
  have hcost : linearChainSeqCost 5 2 = 52 := by decide
  rw [hcost]
  have h1 :
      (2 : ℝ) ^ ((1 / 2 : ℝ) * ((20 : ℕ) : ℝ) + ((2 * 2 : ℕ) : ℝ)) =
        (2 : ℝ) ^ (14 : ℕ) := by
    rw [← Real.rpow_natCast]
    congr 1
    norm_num
  have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ) * ((5 * 20 : ℕ) : ℝ)) = (2 : ℝ) ^ (50 : ℕ) := by
    rw [← Real.rpow_natCast]
    congr 1
    norm_num
  rw [h1, h2]
  norm_num

/-! ### CNOT normal-spread probability distribution (`main.tex:346-348`) -/

/-- Gaussian CNOT spread density `P(Δq) = (2πσ²)^{-1/2} exp(-(Δq - 1)² / (2σ²))`
(`main.tex:346`). -/
noncomputable def cnotSpreadDensity (σ dq : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-((dq - 1) ^ 2 / (2 * σ ^ 2)))

/-- Relative CNOT spread probability `P(Δq) / P(1) = exp(-(Δq - 1)² / (2σ²))`
(`main.tex:348`). -/
noncomputable def cnotSpreadRelative (σ dq : ℝ) : ℝ :=
  Real.exp (-((dq - 1) ^ 2 / (2 * σ ^ 2)))

/-- For every `σ > 0`, normalizing `cnotSpreadDensity σ dq` by `P(1)` cancels `(2πσ²)^{-1/2}`
and recovers `cnotSpreadRelative σ dq` (`main.tex:348`). -/
theorem cnotSpreadDensity_div_one {σ : ℝ} (hσ : 0 < σ) (dq : ℝ) :
    cnotSpreadDensity σ dq / cnotSpreadDensity σ 1 = cnotSpreadRelative σ dq := by
  have hpos : 0 < Real.sqrt (2 * Real.pi * σ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hne : (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ≠ 0 := inv_ne_zero hpos.ne'
  simp only [cnotSpreadDensity, cnotSpreadRelative, sub_self, zero_pow (by decide : 2 ≠ 0),
    zero_div, neg_zero, Real.exp_zero, mul_one]
  exact mul_div_cancel_left₀ _ hne

/-- For fixed `σ > 0`, `cnotSpreadRelative σ` is strictly decreasing on `[1, ∞)` (favoring
nearer qubits over distant ones, `main.tex:344-348`). -/
theorem cnotSpreadRelative_strictAntiOn {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (cnotSpreadRelative σ) (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [cnotSpreadRelative]
  rw [Real.exp_lt_exp, neg_lt_neg_iff]
  have ha0 : 0 ≤ a - 1 := sub_nonneg.mpr ha
  have hlt : a - 1 < b - 1 := sub_lt_sub_right hab 1
  have hsq : (a - 1) ^ 2 < (b - 1) ^ 2 := by nlinarith
  exact div_lt_div_of_pos_right hsq (by positivity)

/-- Quantitative check from `main.tex:348`: when `σ = 3`, a CNOT spanning `Δq = 4` qubits has
relative likelihood `e^{-1/2} ∈ (0.60, 0.61)` ("roughly `0.6` times as likely as `Δq = 1`"). -/
theorem cnotSpreadRelative_sigma3_dq4 :
    cnotSpreadRelative 3 4 = Real.exp (-(1 / 2)) ∧
      (0.60 : ℝ) < cnotSpreadRelative 3 4 ∧ cnotSpreadRelative 3 4 < 0.61 := by
  have heq : cnotSpreadRelative 3 4 = Real.exp (-(1 / 2)) := by
    rw [cnotSpreadRelative]
    congr 1
    norm_num
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    have hpos : 0 < Real.exp (-(1 / 2)) := Real.exp_pos _
    have hsq : Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]
      congr 1
      norm_num
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hprod : Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) * Real.exp 1 = 1 := by
      rw [hsq, inv_mul_cancel₀ he_pos.ne']
    nlinarith
  · rw [heq]
    have hpos : 0 < Real.exp (-(1 / 2)) := Real.exp_pos _
    have hsq : Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]
      congr 1
      norm_num
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have he_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    have hprod : Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) * Real.exp 1 = 1 := by
      rw [hsq, inv_mul_cancel₀ he_pos.ne']
    nlinarith

/-- Nearest-neighbour limit (`main.tex:348`): as `σ → 0⁺`, for every `Δq > 1`, the relative
probability `cnotSpreadRelative σ Δq` vanishes. -/
theorem tendsto_cnotSpreadRelative_zero {dq : ℝ} (hdq : 1 < dq) :
    Tendsto (fun σ ↦ cnotSpreadRelative σ dq) (𝓝[>] 0) (𝓝 0) := by
  have hc : 0 < (dq - 1) ^ 2 / 2 := by
    have : 0 < dq - 1 := sub_pos.mpr hdq
    positivity
  have hsq : Tendsto (fun σ : ℝ ↦ σ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun σ hσ ↦ sq_pos_of_pos hσ⟩
    have hcont : Continuous (fun σ : ℝ ↦ σ ^ 2) := continuous_pow 2
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun σ : ℝ ↦ (σ ^ 2)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq
  have hmul : Tendsto (fun σ : ℝ ↦ ((dq - 1) ^ 2 / 2) * (σ ^ 2)⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hc hinv
  have hneg : Tendsto (fun σ : ℝ ↦ -((dq - 1) ^ 2 / (2 * σ ^ 2))) (𝓝[>] 0) atBot := by
    have hrewrite : (fun σ : ℝ ↦ -((dq - 1) ^ 2 / (2 * σ ^ 2))) =
        fun σ ↦ -(((dq - 1) ^ 2 / 2) * (σ ^ 2)⁻¹) := by
      ext σ; ring
    rw [hrewrite]
    exact Filter.tendsto_neg_atTop_atBot.comp hmul
  exact Real.tendsto_exp_atBot.comp hneg

/-- Uniform limit (`main.tex:348`): as `σ → ∞`, for every `Δq`,
`cnotSpreadRelative σ Δq → 1`. -/
theorem tendsto_cnotSpreadRelative_atTop (dq : ℝ) :
    Tendsto (fun σ ↦ cnotSpreadRelative σ dq) atTop (𝓝 1) := by
  have hsq : Tendsto (fun σ : ℝ ↦ σ ^ 2) atTop atTop :=
    Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)
  have hinv : Tendsto (fun σ : ℝ ↦ (σ ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsq
  have harg : Tendsto (fun σ : ℝ ↦ -((dq - 1) ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
    have hrewrite : (fun σ : ℝ ↦ -((dq - 1) ^ 2 / (2 * σ ^ 2))) =
        fun σ ↦ (-((dq - 1) ^ 2 / 2)) * (σ ^ 2)⁻¹ := by
      ext σ; ring
    rw [hrewrite]
    simpa using hinv.const_mul (-((dq - 1) ^ 2 / 2))
  change Tendsto (Real.exp ∘ fun σ ↦ -((dq - 1) ^ 2 / (2 * σ ^ 2))) atTop (𝓝 1)
  simpa [Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp harg

end Papers.arxiv_2409_00828
