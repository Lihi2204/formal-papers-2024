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

public import Papers.arxiv_2407_15889.Prelims
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity

/-!
# Convergent Period Conjecture and Undirected Period-2 Games (`arXiv:2407.15889`)

This module formalizes Section 5 Conjecture 5.1 and Appendix A Lemma A1 of David Ji, Michael Li,
and Daniel Wang, *Periods and atomic firing sequences of parallel chip-firing games on directed
graphs* (`arXiv:2407.15889`):

1. **Stabilization of convergent periods** (Conjecture 5.1): defines
   `LimCToInftyConjecture` asserting that for every finite nonempty directed graph `D`, the
   minimum period `D.convergentPeriod c` over games with at least `c` chips stabilizes for all
   sufficiently large `c`.
2. **Undirected period-`2` construction** (Appendix A, Lemma A1): proves
   `exists_undirected_period_two`, constructing on any finite connected simple graph `G` with at
   least `2` vertices an explicit initial chip configuration whose parallel chip-firing orbit has
   preperiod `0` and minimal period `2`. Following the paper, vertices are assigned `G.degree u`
   chips when `G.dist u v` is even and `G.degree u - n u` chips when `G.dist u v` is odd, where
   `n u` counts neighbors of `u` at a different distance from a base vertex `v`, and periodicity
   at `T = 2` follows from `undirected_period_iff_const_fireCount_of_zero`.

All results are stated and proved under standard Lean axioms on canonical `Mathlib` and
`PaperLib` carriers (`Digraph`, `Digraph.convergentPeriod`, `SimpleGraph`,
`SimpleGraph.Connected`, `SimpleGraph.dist`, `SimpleGraph.parallelPreperiod`, and
`SimpleGraph.parallelPeriod`).

## Main declarations

- `Papers.arxiv_2407_15889.LimCToInftyConjecture`,
  `Papers.arxiv_2407_15889.limCToInftyConjecture_def`,
  `Papers.arxiv_2407_15889.limCToInftyConjecture_iff`
- `Papers.arxiv_2407_15889.exists_undirected_period_two`

## Source correspondence

Corresponds to `sn-article.tex`:
- Section 5, Conjecture 5.1 (`\label{limctoinfty}`, lines 1338–1341): `LimCToInftyConjecture`,
  `limCToInftyConjecture_def`, `limCToInftyConjecture_iff`.
- Appendix A, Lemma A1 (`\label{talways2}`, lines 1361–1374): `exists_undirected_period_two`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2407_15889

/-! ### 1. Convergent Period Stabilization Conjecture -/

section Conjectures

/-- **Conjecture 5.1**: for every finite nonempty directed graph `D`,
the `c`-convergent period `D.convergentPeriod c` stabilizes to some constant `T` for all
sufficiently large `c`. -/
def LimCToInftyConjecture.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] (D : Digraph V),
    ∃ T c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → D.convergentPeriod c = T

/-- Definitional unfolding of `LimCToInftyConjecture`. -/
theorem limCToInftyConjecture_def.{u} :
    LimCToInftyConjecture.{u} =
      ∀ {V : Type u} [Fintype V] [Nonempty V] (D : Digraph V),
        ∃ T c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → D.convergentPeriod c = T := by
  rfl

/-- Characterization of `LimCToInftyConjecture`. -/
@[simp]
theorem limCToInftyConjecture_iff.{u} :
    LimCToInftyConjecture.{u} ↔
      ∀ {V : Type u} [Fintype V] [Nonempty V] (D : Digraph V),
        ∃ T c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → D.convergentPeriod c = T := by
  rfl

end Conjectures

/-! ### 2. Period-2 Parallel Chip-Firing Games on Undirected Graphs -/

section UndirectedPeriodTwo

private lemma even_dist_iff_dist_eq_of_adj {V : Type*} {G : SimpleGraph V} {u w v : V}
    (hadj : G.Adj u w) :
    (Even (G.dist u v) ↔ Even (G.dist w v)) ↔ G.dist u v = G.dist w v := by
  have h1 : G.dist u v = G.dist v u := G.dist_comm
  have h2 : G.dist w v = G.dist v w := G.dist_comm
  rw [h1, h2]
  constructor
  · intro hev
    by_contra hne
    rcases hadj.diff_dist_adj (u := v) with h | h | h
    · exact hne h.symm
    · rw [h, Nat.even_add_one] at hev
      exact iff_not_self hev
    · have hpos : 1 ≤ G.dist v u := by omega
      have hu : G.dist v u = G.dist v w + 1 := by omega
      rw [hu, Nat.even_add_one] at hev
      exact iff_not_self hev.symm
  · intro heq
    rw [heq]

private lemma exists_adj_dist_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (u v : V) :
    ∃ w : V, G.Adj u w ∧ G.dist u v ≠ G.dist w v := by
  by_cases huv : u = v
  · subst huv
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    have hne : ∃ z : V, u ≠ z := by
      by_cases hau : a = u
      · exact ⟨b, hau ▸ hab⟩
      · exact ⟨a, Ne.symm hau⟩
    obtain ⟨z, huz⟩ := hne
    obtain ⟨p⟩ := hG u z
    cases p with
    | nil => exact absurd rfl huz
    | cons huw _ =>
      refine ⟨_, huw, ?_⟩
      rw [G.dist_self, G.dist_comm, G.dist_eq_one_iff_adj.mpr huw]
      omega
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    cases p with
    | nil => exact absurd rfl huv
    | cons huw q =>
      refine ⟨_, huw, ?_⟩
      have hle : G.dist _ v ≤ q.length := SimpleGraph.dist_le q
      have hlen : G.dist u v = q.length + 1 := by
        simpa [SimpleGraph.Walk.length_cons] using hp.symm
      omega

private noncomputable def diffDistCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) : ℕ :=
  ((G.neighborFinset u).filter fun w ↦ G.dist u v ≠ G.dist w v).card

private lemma diffDistCount_le_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) :
    diffDistCount G v u ≤ G.degree u := by
  rw [diffDistCount, ← G.card_neighborFinset_eq_degree u]
  exact Finset.card_filter_le _ _

private lemma one_le_diffDistCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (v u : V) :
    1 ≤ diffDistCount G v u := by
  obtain ⟨w, huw, hne⟩ := exists_adj_dist_ne hG hcard u v
  refine Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨?_, hne⟩⟩
  exact (G.mem_neighborFinset u w).mpr huw

private lemma card_filter_even_dist_of_even {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V} (hu : Even (G.dist u v)) :
    ((G.neighborFinset u).filter fun w ↦ Even (G.dist w v)).card =
      G.degree u - diffDistCount G v u := by
  have hcongr :
      (G.neighborFinset u).filter (fun w ↦ Even (G.dist w v)) =
        (G.neighborFinset u).filter (fun w ↦ ¬ (G.dist u v ≠ G.dist w v)) := by
    refine Finset.filter_congr fun w hw ↦ ?_
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have heq := even_dist_iff_dist_eq_of_adj (v := v) huw
    simp only [hu, true_iff] at heq
    rw [heq, not_ne_iff]
  have hsum :
      ((G.neighborFinset u).filter fun w ↦ G.dist u v ≠ G.dist w v).card +
          ((G.neighborFinset u).filter fun w ↦ ¬ (G.dist u v ≠ G.dist w v)).card =
        (G.neighborFinset u).card :=
    Finset.card_filter_add_card_filter_not (fun w ↦ G.dist u v ≠ G.dist w v)
  rw [hcongr, ← G.card_neighborFinset_eq_degree u, diffDistCount]
  omega

private lemma card_filter_even_dist_of_not_even {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V} (hu : ¬ Even (G.dist u v)) :
    ((G.neighborFinset u).filter fun w ↦ Even (G.dist w v)).card =
      diffDistCount G v u := by
  rw [diffDistCount]
  congr 1
  refine Finset.filter_congr fun w hw ↦ ?_
  have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
  have heq := even_dist_iff_dist_eq_of_adj (v := v) huw
  rw [ne_eq, ← heq]
  simp [hu]

/-- **Appendix A, Lemma A1**: for every finite connected undirected graph `G`
with at least `2` vertices, there exists an initial chip configuration `c₀` whose parallel
chip-firing orbit stabilizes immediately (`G.parallelPreperiod c₀ = 0`) with minimal period
`G.parallelPeriod c₀ = 2`. -/
theorem exists_undirected_period_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ c₀ : V → ℕ, G.parallelPreperiod c₀ = 0 ∧ G.parallelPeriod c₀ = 2 := by
  classical
  obtain ⟨v⟩ := hG.nonempty
  let c₀ : V → ℕ := fun u ↦
    if Even (G.dist u v) then G.degree u else G.degree u - diffDistCount G v u
  have hlt : ∀ u : V, G.degree u - diffDistCount G v u < G.degree u := by
    intro u
    have h1 := one_le_diffDistCount hG hcard v u
    have h2 := diffDistCount_le_degree G v u
    omega
  have hfire0 : ∀ u : V, G.toDigraph.outDegree u ≤ c₀ u ↔ Even (G.dist u v) := by
    intro u
    rw [G.toDigraph_outDegree_eq_degree u]
    by_cases hu : Even (G.dist u v)
    · simp [c₀, hu]
    · have hlt_u := hlt u
      simp only [c₀, hu, ↓reduceIte, iff_false, not_le]
      exact hlt_u
  have hstep1 : ∀ u : V,
      G.parallelOrbit c₀ 1 u =
        if Even (G.dist u v) then G.degree u - diffDistCount G v u else G.degree u := by
    intro u
    rw [SimpleGraph.parallelOrbit_apply, show (1 : ℕ) = 0 + 1 by rfl, Digraph.parallelOrbit_succ,
      Digraph.parallelOrbit_zero, Digraph.parallelStep_apply]
    have hin :
        (∑ w ∈ @Finset.filter V (fun w ↦ G.toDigraph.Adj w u) (Classical.decPred _) Finset.univ,
            if G.toDigraph.outDegree w ≤ c₀ w then 1 else 0) =
          ((G.neighborFinset u).filter fun w ↦ Even (G.dist w v)).card := by
      have hfil : G.neighborFinset u = Finset.univ.filter (fun w ↦ G.Adj u w) := by
        ext w; simp
      rw [Finset.sum_filter, Finset.card_filter, hfil, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [SimpleGraph.toDigraph_adj, hfire0 w, G.adj_comm w u]
    rw [hin, G.toDigraph_outDegree_eq_degree u]
    by_cases hu : Even (G.dist u v)
    · have hdeg := G.toDigraph_outDegree_eq_degree u
      have hfu : G.toDigraph.outDegree u ≤ c₀ u := (hfire0 u).mpr hu
      rw [hdeg] at hfu
      simp only [hfu, ↓reduceIte]
      simp only [c₀, hu, ↓reduceIte, Nat.sub_self, zero_add]
      exact card_filter_even_dist_of_even G hu
    · have hdeg := G.toDigraph_outDegree_eq_degree u
      have hfu : ¬ (G.toDigraph.outDegree u ≤ c₀ u) := by
        rw [hfire0 u]
        exact hu
      rw [hdeg] at hfu
      simp only [hfu, ↓reduceIte]
      simp only [c₀, hu, ↓reduceIte, card_filter_even_dist_of_not_even G hu]
      exact Nat.sub_add_cancel (diffDistCount_le_degree G v u)
  have hfire1 : ∀ u : V,
      G.toDigraph.outDegree u ≤ G.parallelOrbit c₀ 1 u ↔ ¬ Even (G.dist u v) := by
    intro u
    rw [G.toDigraph_outDegree_eq_degree u, hstep1 u]
    by_cases hu : Even (G.dist u v)
    · have hlt_u := hlt u
      simp [hu, hlt_u]
    · simp [hu]
  have horb2 : G.parallelOrbit c₀ 2 = c₀ := by
    refine (undirected_period_iff_const_fireCount_of_zero hG c₀ 2).mpr ?_
    have hcount : ∀ u : V,
        (∑ t ∈ Finset.range 2,
          if G.toDigraph.outDegree u ≤ G.parallelOrbit c₀ t u then 1 else 0) = 1 := by
      intro u
      have hc0u : G.parallelOrbit c₀ 0 u = c₀ u := by
        rw [SimpleGraph.parallelOrbit_apply, Digraph.parallelOrbit_zero]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, hc0u]
      by_cases hu : Even (G.dist u v)
      · have hf0 : G.toDigraph.outDegree u ≤ c₀ u := (hfire0 u).mpr hu
        have hf1 : ¬ (G.toDigraph.outDegree u ≤ G.parallelOrbit c₀ 1 u) := by
          rw [hfire1 u]
          exact not_not_intro hu
        simp only [hf0, hf1, ↓reduceIte]
      · have hf0 : ¬ (G.toDigraph.outDegree u ≤ c₀ u) := by
          rw [hfire0 u]
          exact hu
        have hf1 : G.toDigraph.outDegree u ≤ G.parallelOrbit c₀ 1 u := (hfire1 u).mpr hu
        simp only [hf0, hf1, ↓reduceIte]
    intro u w
    rw [hcount u, hcount w]
  have hper : ∀ t ≥ 0,
      G.toDigraph.parallelOrbit c₀ (t + 2) = G.toDigraph.parallelOrbit c₀ t := by
    intro t _
    rw [Nat.add_comm t 2, Digraph.parallelOrbit_add]
    have horb2' : G.toDigraph.parallelOrbit c₀ 2 = c₀ := by
      ext u
      rw [← SimpleGraph.parallelOrbit_apply]
      exact congrFun horb2 u
    rw [horb2']
  refine ⟨c₀, ?_, ?_⟩
  · rw [SimpleGraph.parallelPreperiod_eq_toDigraph]
    exact Nat.eq_zero_of_le_zero (G.toDigraph.parallelPreperiod_le_of_periodic (by omega) hper)
  · rw [SimpleGraph.parallelPeriod_eq_toDigraph]
    refine G.toDigraph.parallelPeriod_eq_of_periodic (by omega) hper fun T' hT' hper' ↦ ?_
    by_contra hltT
    have hT1 : T' = 1 := by omega
    subst hT1
    have h01 := congrFun (hper' 0 (Nat.le_refl 0)) v
    rw [zero_add, Digraph.parallelOrbit_zero] at h01
    have hstepv : G.toDigraph.parallelOrbit c₀ 1 v = G.degree v - diffDistCount G v v := by
      have hv := hstep1 v
      rw [G.dist_self] at hv
      simpa [SimpleGraph.parallelOrbit_apply] using hv
    have hc0v : c₀ v = G.degree v := by simp [c₀]
    rw [hstepv, hc0v] at h01
    have hltv := hlt v
    omega

end UndirectedPeriodTwo

end Papers.arxiv_2407_15889
