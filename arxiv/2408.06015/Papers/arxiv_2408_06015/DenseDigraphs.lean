module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrzej Grzesik, Vojtěch Rödl, and Jan Volec, "Subgraphs with a positive minimum semidegree in
digraphs with large outdegree", arXiv:2408.06015v2, https://arxiv.org/abs/2408.06015v2 (DOI:
10.5802/igt.14). Original paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.06015/README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2408_06015.GreedySemidegree

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Very Dense Digraphs and Dense Oriented Graphs

Formalization of asymptotic extremal semidegree ratios and indegree-greedy peeling bounds for
dense loopless digraphs and oriented graphs from Andrzej Grzesik, Vojtěch Rödl, and Jan Volec,
*Subgraphs with a positive minimum semidegree in digraphs with large outdegree*
(`ordeg.tex`, `arXiv:2408.06015`):

1. **Normalized semidegree invariants and asymptotic extrema**:
   `maxSubgraphSemidegree`, `maxNormalizedSemidegree`,
   `denseDigraphMinSemidegreeRatio` ($h(n, \alpha)$),
   `denseDigraphAsymptoticRatio` ($h(\alpha)$),
   `orientedMinSemidegreeRatio` ($\widehat{h}(n, \alpha)$), and
   `orientedAsymptoticRatio` ($\widehat{h}(\alpha)$), together with `[0, 1]` bounds,
   isomorphism invariance, arbitrary finite vertex-set equivalences, and
   $h(\alpha) \le \widehat{h}(\alpha)$ for $\alpha \in (0, 1/2)$.
2. **Deterministic circulant upper bounds**:
   `circulantDigraph` with looplessness, orientation (`2 * d < n`), and uniform degree
   `d` (`d < n`), yielding `denseDigraphAsymptoticRatio α ≤ α` (`0 < α < 1`) and
   `orientedAsymptoticRatio α ≤ α` (`0 < α < 1 / 2`).
3. **Exact discrete indegree-greedy peeling**:
   `exists_indegree_greedy_subset_or_peel_seq` removes vertices of current induced indegree
   strictly below a real threshold `T` (`< Nat.ceil T`), avoiding any `O(1 / n)` ceiling loss.
4. **Very dense digraphs**:
   `exists_subgraph_minSemidegree_ge_one_sub_sqrt` proves
   $\delta^\pm(H) / n \ge 1 - \sqrt{3 - 4\alpha + \alpha^2}$ for all finite loopless digraphs
   with $\delta^+(G) \ge \alpha n$, implying
   `max_sq_div_two_one_sub_sqrt_le_denseDigraphAsymptoticRatio` and strict improvement over
   $\alpha^2 / 2$ above $\sqrt{2\sqrt{2}+2} - \sqrt{2} < 0.7832$.
5. **Very dense oriented graphs**:
   `lt_half_of_isOriented_real_le_minOutDegree` ($\alpha < 1 / 2$),
   `exists_subgraph_minSemidegree_ge_one_sub_alpha_sub_sqrt`
   ($\delta^\pm(H) / n \ge 1 - \alpha - \sqrt{3 - 8\alpha + 4\alpha^2}$),
   `max_sq_div_two_one_sub_alpha_sub_sqrt_le_orientedAsymptoticRatio`, uniqueness and
   `< 0.4528` bound for the positive root of `orgraphQuartic`, and strict improvement
   over $\alpha^2 / 2$ above that root.
6. **Non-vacuity witnesses**: `denseDigraphs_witness` verifies concrete instances on
   `circulantDigraph 5 4`, `circulantDigraph 11 5`, and a negative oriented witness on `Fin 3`.

## Main declarations

- `maxSubgraphSemidegree`, `maxNormalizedSemidegree`
- `denseDigraphMinSemidegreeRatio`, `denseDigraphAsymptoticRatio`
- `orientedMinSemidegreeRatio`, `orientedAsymptoticRatio`
- `denseDigraphAsymptoticRatio_le_orientedAsymptoticRatio`
- `circulantDigraph`, `denseDigraphAsymptoticRatio_le_self`,
  `orientedAsymptoticRatio_le_self`
- `exists_indegree_greedy_subset_or_peel_seq`
- `exists_subgraph_minSemidegree_ge_one_sub_sqrt`,
  `max_sq_div_two_one_sub_sqrt_le_denseDigraphAsymptoticRatio`,
  `exists_subgraph_minSemidegree_gt_half_sq_of_real_le`
- `lt_half_of_isOriented_real_le_minOutDegree`,
  `exists_subgraph_minSemidegree_ge_one_sub_alpha_sub_sqrt`,
  `max_sq_div_two_one_sub_alpha_sub_sqrt_le_orientedAsymptoticRatio`,
  `orgraphQuartic`, `existsUnique_pos_root_orgraphQuartic`,
  `exists_subgraph_minSemidegree_gt_half_sq_of_isOriented_real_le`
- `denseDigraphs_witness`

## Source correspondence

- `ordeg.tex`:
  - Section 4.1 (`\label{sec:densedigraphs}`, lines 307–368):
    `denseDigraphMinSemidegreeRatio`, `denseDigraphAsymptoticRatio`,
    `denseDigraphAsymptoticRatio_le_self`,
    `exists_subgraph_minSemidegree_ge_one_sub_sqrt`,
    `max_sq_div_two_one_sub_sqrt_le_denseDigraphAsymptoticRatio`,
    `exists_subgraph_minSemidegree_gt_half_sq_of_real_le`.
  - Section 4.2 (`\label{sec:denseorgraphs}`, lines 371–437):
    `lt_half_of_isOriented_real_le_minOutDegree`,
    `orientedMinSemidegreeRatio`, `orientedAsymptoticRatio`,
    `denseDigraphAsymptoticRatio_le_orientedAsymptoticRatio`,
    `orientedAsymptoticRatio_le_self`,
    `exists_subgraph_minSemidegree_ge_one_sub_alpha_sub_sqrt`,
    `max_sq_div_two_one_sub_alpha_sub_sqrt_le_orientedAsymptoticRatio`,
    `orgraphQuartic`, `existsUnique_pos_root_orgraphQuartic`,
    `exists_subgraph_minSemidegree_gt_half_sq_of_isOriented_real_le`.

-/

@[expose] public section

open Finset Function Filter

namespace Papers.arxiv_2408_06015

open Digraph

/-! ### Section 1: Normalized Semidegree Invariants and Asymptotic Extrema -/

section InvariantsAndExtrema

/-- Maximum minimum semidegree `max_{H ⊆ G} δ^±(H)` over all subdigraphs `H : G.Subgraph`. -/
noncomputable def maxSubgraphSemidegree {V : Type*} (G : Digraph V) : ℕ :=
  sSup (Subgraph.minSemidegree '' (Set.univ : Set G.Subgraph))

/-- Definitional unfolding of `maxSubgraphSemidegree`. -/
lemma maxSubgraphSemidegree_def {V : Type*} (G : Digraph V) :
    maxSubgraphSemidegree G = sSup (Subgraph.minSemidegree '' (Set.univ : Set G.Subgraph)) := rfl

/-- Maximum subgraph minimum semidegree normalized by the ambient vertex count `|V|`. -/
noncomputable def maxNormalizedSemidegree {V : Type*} [Fintype V] (G : Digraph V) : ℝ :=
  (maxSubgraphSemidegree G : ℝ) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `maxNormalizedSemidegree`. -/
lemma maxNormalizedSemidegree_def {V : Type*} [Fintype V] (G : Digraph V) :
    maxNormalizedSemidegree G = (maxSubgraphSemidegree G : ℝ) / (Fintype.card V : ℝ) := rfl

private lemma subgraph_minSemidegree_le_natCard {V : Type*} [Finite V] {G : Digraph V}
    (H : G.Subgraph) : H.minSemidegree ≤ Nat.card V := by
  refine (H.minSemidegree_le_vertCard (Set.toFinite _)).trans ?_
  rw [Subgraph.vertCard_def, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

private lemma bddAbove_subgraph_minSemidegree {V : Type*} [Finite V] (G : Digraph V) :
    BddAbove (Subgraph.minSemidegree '' (Set.univ : Set G.Subgraph)) := by
  refine ⟨Nat.card V, ?_⟩
  rintro _ ⟨H, -, rfl⟩
  exact subgraph_minSemidegree_le_natCard H

/-- Every subdigraph `H : G.Subgraph` satisfies `H.minSemidegree ≤ maxSubgraphSemidegree G`. -/
theorem le_maxSubgraphSemidegree {V : Type*} [Finite V] (G : Digraph V) (H : G.Subgraph) :
    H.minSemidegree ≤ maxSubgraphSemidegree G := by
  rw [maxSubgraphSemidegree_def]
  exact le_csSup (bddAbove_subgraph_minSemidegree G) ⟨H, Set.mem_univ _, rfl⟩

/-- Characterization of `maxSubgraphSemidegree G ≤ k` over all subdigraphs `H : G.Subgraph`. -/
theorem maxSubgraphSemidegree_le_iff {V : Type*} [Finite V] {G : Digraph V} {k : ℕ} :
    maxSubgraphSemidegree G ≤ k ↔ ∀ H : G.Subgraph, H.minSemidegree ≤ k := by
  refine ⟨fun h H ↦ (le_maxSubgraphSemidegree G H).trans h, fun h ↦ ?_⟩
  rw [maxSubgraphSemidegree_def]
  refine csSup_le ⟨(⊥ : G.Subgraph).minSemidegree, ⊥, Set.mem_univ _, rfl⟩ ?_
  rintro _ ⟨H, -, rfl⟩
  exact h H

/-- Every finite digraph attains `maxSubgraphSemidegree G` at some subdigraph `H : G.Subgraph`. -/
theorem exists_subgraph_eq_maxSubgraphSemidegree {V : Type*} [Finite V] (G : Digraph V) :
    ∃ H : G.Subgraph, H.minSemidegree = maxSubgraphSemidegree G := by
  have hne : (Subgraph.minSemidegree '' (Set.univ : Set G.Subgraph)).Nonempty :=
    ⟨(⊥ : G.Subgraph).minSemidegree, ⊥, Set.mem_univ _, rfl⟩
  obtain ⟨H, -, hH⟩ := Nat.sSup_mem hne (bddAbove_subgraph_minSemidegree G)
  exact ⟨H, hH⟩

/-- Every finite digraph satisfies `0 ≤ maxNormalizedSemidegree G`. -/
theorem maxNormalizedSemidegree_nonneg {V : Type*} [Fintype V] (G : Digraph V) :
    0 ≤ maxNormalizedSemidegree G := by
  rw [maxNormalizedSemidegree_def]; positivity

/-- Every nonempty finite digraph satisfies `maxNormalizedSemidegree G ≤ 1`. -/
theorem maxNormalizedSemidegree_le_one {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V) :
    maxNormalizedSemidegree G ≤ 1 := by
  rw [maxNormalizedSemidegree_def]
  refine (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr ?_
  obtain ⟨H, hH⟩ := exists_subgraph_eq_maxSubgraphSemidegree G
  rw [← hH, ← Nat.card_eq_fintype_card]
  exact_mod_cast subgraph_minSemidegree_le_natCard H

/-- Every subdigraph `H` satisfies `H.minSemidegree / |V| ≤ maxNormalizedSemidegree G`. -/
theorem le_maxNormalizedSemidegree {V : Type*} [Fintype V] (G : Digraph V) (H : G.Subgraph) :
    (H.minSemidegree : ℝ) / (Fintype.card V : ℝ) ≤ maxNormalizedSemidegree G := by
  rw [maxNormalizedSemidegree_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_maxSubgraphSemidegree G H))
    (Nat.cast_nonneg _)

/-- Upper-bound characterization of `maxNormalizedSemidegree G` on finite digraphs. -/
theorem maxNormalizedSemidegree_le_iff {V : Type*} [Fintype V] {G : Digraph V} {r : ℝ} :
    maxNormalizedSemidegree G ≤ r ↔
      ∀ H : G.Subgraph, (H.minSemidegree : ℝ) / (Fintype.card V : ℝ) ≤ r := by
  refine ⟨fun h H ↦ (le_maxNormalizedSemidegree G H).trans h, fun h ↦ ?_⟩
  obtain ⟨H, hH⟩ := exists_subgraph_eq_maxSubgraphSemidegree G
  rw [maxNormalizedSemidegree_def, ← hH]
  exact h H

private def Subgraph.comapIso {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) (H : D₂.Subgraph) : D₁.Subgraph where
  verts := φ ⁻¹' H.verts
  Adj u v := H.Adj (φ u) (φ v)
  adj_sub h := φ.map_rel_iff.mp (H.adj_sub h)
  head_vert h := H.head_vert h
  tail_vert h := H.tail_vert h

private lemma Subgraph.comapIso_minOutDegree {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) (H : D₂.Subgraph) :
    (Subgraph.comapIso φ H).minOutDegree = H.minOutDegree := by
  have hout : ∀ u : U, (Subgraph.comapIso φ H).outDegree u = H.outDegree (φ u) := fun u ↦ by
    rw [Subgraph.outDegree_def, Subgraph.outDegree_def,
      ← Set.ncard_image_of_injective _ φ.injective]
    congr 1; ext w
    exact ⟨fun ⟨v, hv, hEq⟩ ↦ hEq ▸ hv, fun hw ↦ ⟨φ.symm w, by simpa [Subgraph.comapIso] using hw,
      φ.apply_symm_apply w⟩⟩
  rw [Subgraph.minOutDegree_def, Subgraph.minOutDegree_def]
  congr 1; ext n; simp only [Set.mem_image]
  exact ⟨fun ⟨u, hu, hn⟩ ↦ ⟨φ u, hu, (hout u).symm.trans hn⟩,
    fun ⟨v, hv, hn⟩ ↦ ⟨φ.symm v, by simpa [Subgraph.comapIso] using hv,
      (hout (φ.symm v)).trans (by simpa using hn)⟩⟩

private lemma Subgraph.comapIso_minSemidegree {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) (H : D₂.Subgraph) :
    (Subgraph.comapIso φ H).minSemidegree = H.minSemidegree := by
  have hin : (Subgraph.comapIso φ H).minInDegree = H.minInDegree := by
    rw [← Subgraph.minOutDegree_reverse, ← H.minOutDegree_reverse]
    exact Subgraph.comapIso_minOutDegree φ.reverse H.reverse
  rw [Subgraph.minSemidegree_def, Subgraph.minSemidegree_def,
    Subgraph.comapIso_minOutDegree φ H, hin]

/-- Digraph isomorphisms preserve `maxSubgraphSemidegree`. -/
theorem Iso.maxSubgraphSemidegree_eq {U V : Type*} {G : Digraph U} {D : Digraph V}
    (φ : G.Iso D) : maxSubgraphSemidegree D = maxSubgraphSemidegree G := by
  rw [maxSubgraphSemidegree_def, maxSubgraphSemidegree_def]
  congr 1; ext k
  simp only [Set.mem_image, Set.mem_univ, true_and]
  exact ⟨fun ⟨H, hH⟩ ↦ ⟨Subgraph.comapIso φ H, (Subgraph.comapIso_minSemidegree φ H).trans hH⟩,
    fun ⟨H, hH⟩ ↦ ⟨Subgraph.comapIso φ.symm H,
      (Subgraph.comapIso_minSemidegree φ.symm H).trans hH⟩⟩

/-- Digraph isomorphisms preserve `maxNormalizedSemidegree` on finite vertex types. -/
theorem Iso.maxNormalizedSemidegree_eq {U V : Type*} [Fintype U] [Fintype V]
    {G : Digraph U} {D : Digraph V} (φ : G.Iso D) :
    maxNormalizedSemidegree D = maxNormalizedSemidegree G := by
  rw [maxNormalizedSemidegree_def, maxNormalizedSemidegree_def,
    Iso.maxSubgraphSemidegree_eq φ, Fintype.card_congr φ.toEquiv]

/-- Minimum over all `n`-vertex loopless digraphs `G` with `α * n ≤ G.minOutDegree` of
`maxNormalizedSemidegree G`. -/
noncomputable def denseDigraphMinSemidegreeRatio (n : ℕ) (α : ℝ) : ℝ :=
  sInf (maxNormalizedSemidegree ''
    {G : Digraph (Fin n) | G.IsLoopless ∧ α * (n : ℝ) ≤ (G.minOutDegree : ℝ)})

/-- Definitional unfolding of `denseDigraphMinSemidegreeRatio`. -/
lemma denseDigraphMinSemidegreeRatio_def (n : ℕ) (α : ℝ) :
    denseDigraphMinSemidegreeRatio n α =
      sInf (maxNormalizedSemidegree ''
        {G : Digraph (Fin n) | G.IsLoopless ∧ α * (n : ℝ) ≤ (G.minOutDegree : ℝ)}) := rfl

/-- Asymptotic lower limit `liminf_{n → ∞} denseDigraphMinSemidegreeRatio n α`. -/
noncomputable def denseDigraphAsymptoticRatio (α : ℝ) : ℝ :=
  Filter.liminf (fun n ↦ denseDigraphMinSemidegreeRatio n α) Filter.atTop

/-- Definitional unfolding of `denseDigraphAsymptoticRatio`. -/
lemma denseDigraphAsymptoticRatio_def (α : ℝ) :
    denseDigraphAsymptoticRatio α =
      Filter.liminf (fun n ↦ denseDigraphMinSemidegreeRatio n α) Filter.atTop := rfl

/-- Minimum over all `n`-vertex oriented graphs `G` with `α * n ≤ G.minOutDegree` of
`maxNormalizedSemidegree G`. -/
noncomputable def orientedMinSemidegreeRatio (n : ℕ) (α : ℝ) : ℝ :=
  sInf (maxNormalizedSemidegree ''
    {G : Digraph (Fin n) | G.IsOriented ∧ α * (n : ℝ) ≤ (G.minOutDegree : ℝ)})

/-- Definitional unfolding of `orientedMinSemidegreeRatio`. -/
lemma orientedMinSemidegreeRatio_def (n : ℕ) (α : ℝ) :
    orientedMinSemidegreeRatio n α =
      sInf (maxNormalizedSemidegree ''
        {G : Digraph (Fin n) | G.IsOriented ∧ α * (n : ℝ) ≤ (G.minOutDegree : ℝ)}) := rfl

/-- Asymptotic lower limit `liminf_{n → ∞} orientedMinSemidegreeRatio n α`. -/
noncomputable def orientedAsymptoticRatio (α : ℝ) : ℝ :=
  Filter.liminf (fun n ↦ orientedMinSemidegreeRatio n α) Filter.atTop

/-- Definitional unfolding of `orientedAsymptoticRatio`. -/
lemma orientedAsymptoticRatio_def (α : ℝ) :
    orientedAsymptoticRatio α =
      Filter.liminf (fun n ↦ orientedMinSemidegreeRatio n α) Filter.atTop := rfl

private lemma sInf_image_nonneg {V : Type*} [Fintype V] (S : Set (Digraph V)) :
    0 ≤ sInf (maxNormalizedSemidegree '' S) := by
  by_cases hne : (maxNormalizedSemidegree '' S).Nonempty
  · exact le_csInf hne fun _ ⟨G, _, hG⟩ ↦ hG ▸ maxNormalizedSemidegree_nonneg G
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private lemma sInf_image_le_one (n : ℕ) (S : Set (Digraph (Fin n))) :
    sInf (maxNormalizedSemidegree '' S) ≤ 1 := by
  by_cases hne : (maxNormalizedSemidegree '' S).Nonempty
  · obtain ⟨_, G, hG, rfl⟩ := hne
    have hbdd : BddBelow (maxNormalizedSemidegree '' S) :=
      ⟨0, fun _ ⟨G', _, hG'⟩ ↦ hG' ▸ maxNormalizedSemidegree_nonneg G'⟩
    refine (csInf_le hbdd ⟨G, hG, rfl⟩).trans ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [maxNormalizedSemidegree_def]
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact maxNormalizedSemidegree_le_one G
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
    norm_num

private lemma liminf_icc_unit {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) (h1 : ∀ n, u n ≤ 1) :
    0 ≤ Filter.liminf u Filter.atTop ∧ Filter.liminf u Filter.atTop ≤ 1 := by
  refine ⟨Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le Filter.atTop h1)
      (Eventually.of_forall h0), ?_⟩
  refine (Filter.liminf_le_limsup (Filter.isBoundedUnder_of ⟨1, h1⟩)
    (Filter.isBoundedUnder_of ⟨0, h0⟩)).trans ?_
  exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop h0)
    (Eventually.of_forall h1)

/-- For all `n` and `α`, `0 ≤ denseDigraphMinSemidegreeRatio n α`. -/
theorem denseDigraphMinSemidegreeRatio_nonneg (n : ℕ) (α : ℝ) :
    0 ≤ denseDigraphMinSemidegreeRatio n α := sInf_image_nonneg _

/-- For all `n` and `α`, `denseDigraphMinSemidegreeRatio n α ≤ 1`. -/
theorem denseDigraphMinSemidegreeRatio_le_one (n : ℕ) (α : ℝ) :
    denseDigraphMinSemidegreeRatio n α ≤ 1 := sInf_image_le_one n _

/-- For all `n` and `α`, `0 ≤ orientedMinSemidegreeRatio n α`. -/
theorem orientedMinSemidegreeRatio_nonneg (n : ℕ) (α : ℝ) :
    0 ≤ orientedMinSemidegreeRatio n α := sInf_image_nonneg _

/-- For all `n` and `α`, `orientedMinSemidegreeRatio n α ≤ 1`. -/
theorem orientedMinSemidegreeRatio_le_one (n : ℕ) (α : ℝ) :
    orientedMinSemidegreeRatio n α ≤ 1 := sInf_image_le_one n _

/-- For every `α`, `0 ≤ denseDigraphAsymptoticRatio α`. -/
theorem denseDigraphAsymptoticRatio_nonneg (α : ℝ) : 0 ≤ denseDigraphAsymptoticRatio α :=
  (liminf_icc_unit (fun n ↦ denseDigraphMinSemidegreeRatio_nonneg n α)
    (fun n ↦ denseDigraphMinSemidegreeRatio_le_one n α)).1

/-- For every `α`, `denseDigraphAsymptoticRatio α ≤ 1`. -/
theorem denseDigraphAsymptoticRatio_le_one (α : ℝ) : denseDigraphAsymptoticRatio α ≤ 1 :=
  (liminf_icc_unit (fun n ↦ denseDigraphMinSemidegreeRatio_nonneg n α)
    (fun n ↦ denseDigraphMinSemidegreeRatio_le_one n α)).2

/-- For every `α`, `0 ≤ orientedAsymptoticRatio α`. -/
theorem orientedAsymptoticRatio_nonneg (α : ℝ) : 0 ≤ orientedAsymptoticRatio α :=
  (liminf_icc_unit (fun n ↦ orientedMinSemidegreeRatio_nonneg n α)
    (fun n ↦ orientedMinSemidegreeRatio_le_one n α)).1

/-- For every `α`, `orientedAsymptoticRatio α ≤ 1`. -/
theorem orientedAsymptoticRatio_le_one (α : ℝ) : orientedAsymptoticRatio α ≤ 1 :=
  (liminf_icc_unit (fun n ↦ orientedMinSemidegreeRatio_nonneg n α)
    (fun n ↦ orientedMinSemidegreeRatio_le_one n α)).2

private def isoTransport {U V : Type*} (e : U ≃ V) (G : Digraph U) : Digraph V where
  Adj x y := G.Adj (e.symm x) (e.symm y)

private def isoTransportIso {U V : Type*} (e : U ≃ V) (G : Digraph U) :
    G.Iso (isoTransport e G) where
  toEquiv := e
  map_rel_iff' := by intro u v; simp [isoTransport]

private lemma ratio_eq_sInf_of_card_eq {V : Type*} [Fintype V] {n : ℕ}
    (hn : Fintype.card V = n) (P₀ : Digraph (Fin n) → Prop) (P₁ : Digraph V → Prop)
    (hiso₀ : ∀ {G : Digraph (Fin n)} {D : Digraph V}, G.Iso D → (P₀ G → P₁ D))
    (hiso₁ : ∀ {G : Digraph V} {D : Digraph (Fin n)}, G.Iso D → (P₁ G → P₀ D))
    (α : ℝ) :
    sInf (maxNormalizedSemidegree ''
        {G : Digraph (Fin n) | P₀ G ∧ α * (n : ℝ) ≤ (G.minOutDegree : ℝ)}) =
      sInf (maxNormalizedSemidegree ''
        {G : Digraph V | P₁ G ∧ α * (n : ℝ) ≤ (G.minOutDegree : ℝ)}) := by
  congr 1; ext r; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨G, ⟨hP, hd⟩, hr⟩ ↦ ?_, fun ⟨G, ⟨hP, hd⟩, hr⟩ ↦ ?_⟩
  · let φ := isoTransportIso (Fintype.equivFinOfCardEq hn).symm G
    exact ⟨_, ⟨hiso₀ φ hP, φ.minOutDegree_eq ▸ hd⟩, hr ▸ Iso.maxNormalizedSemidegree_eq φ⟩
  · let φ := isoTransportIso (Fintype.equivFinOfCardEq hn) G
    exact ⟨_, ⟨hiso₁ φ hP, φ.minOutDegree_eq ▸ hd⟩, hr ▸ Iso.maxNormalizedSemidegree_eq φ⟩

/-- Equivalence between `denseDigraphMinSemidegreeRatio n α` on `Fin n` and the infimum over
arbitrary finite vertex types `V` of cardinality `n`. -/
theorem denseDigraphMinSemidegreeRatio_eq_sInf_of_card_eq {V : Type*} [Fintype V] {n : ℕ}
    (hn : Fintype.card V = n) (α : ℝ) :
    denseDigraphMinSemidegreeRatio n α =
      sInf (maxNormalizedSemidegree ''
        {G : Digraph V | G.IsLoopless ∧ α * (n : ℝ) ≤ (G.minOutDegree : ℝ)}) :=
  ratio_eq_sInf_of_card_eq hn (fun D ↦ D.IsLoopless) (fun D ↦ D.IsLoopless)
    (fun φ h ↦ φ.isLoopless_iff.mp h) (fun φ h ↦ φ.isLoopless_iff.mp h) α

/-- Equivalence between `orientedMinSemidegreeRatio n α` on `Fin n` and the infimum over
arbitrary finite vertex types `V` of cardinality `n`. -/
theorem orientedMinSemidegreeRatio_eq_sInf_of_card_eq {V : Type*} [Fintype V] {n : ℕ}
    (hn : Fintype.card V = n) (α : ℝ) :
    orientedMinSemidegreeRatio n α =
      sInf (maxNormalizedSemidegree ''
        {G : Digraph V | G.IsOriented ∧ α * (n : ℝ) ≤ (G.minOutDegree : ℝ)}) :=
  ratio_eq_sInf_of_card_eq hn (fun D ↦ D.IsOriented) (fun D ↦ D.IsOriented)
    (fun φ h ↦ φ.isOriented_iff.mp h) (fun φ h ↦ φ.isOriented_iff.mp h) α

/-- Upper bound on `denseDigraphMinSemidegreeRatio n α` from any admissible loopless digraph on a
vertex type `V` with `Fintype.card V = n`. -/
theorem denseDigraphMinSemidegreeRatio_le_of_isLoopless {V : Type*} [Fintype V] {n : ℕ}
    (hn : Fintype.card V = n) {G : Digraph V} (hG : G.IsLoopless) {α : ℝ}
    (hdeg : α * (n : ℝ) ≤ (G.minOutDegree : ℝ)) :
    denseDigraphMinSemidegreeRatio n α ≤ maxNormalizedSemidegree G := by
  rw [denseDigraphMinSemidegreeRatio_eq_sInf_of_card_eq hn α]
  exact csInf_le ⟨0, fun _ ⟨G', _, hG'⟩ ↦ hG' ▸ maxNormalizedSemidegree_nonneg G'⟩
    ⟨G, ⟨hG, hdeg⟩, rfl⟩

/-- Upper bound on `orientedMinSemidegreeRatio n α` from any admissible oriented graph on a vertex
type `V` with `Fintype.card V = n`. -/
theorem orientedMinSemidegreeRatio_le_of_isOriented {V : Type*} [Fintype V] {n : ℕ}
    (hn : Fintype.card V = n) {G : Digraph V} (hG : G.IsOriented) {α : ℝ}
    (hdeg : α * (n : ℝ) ≤ (G.minOutDegree : ℝ)) :
    orientedMinSemidegreeRatio n α ≤ maxNormalizedSemidegree G := by
  rw [orientedMinSemidegreeRatio_eq_sInf_of_card_eq hn α]
  exact csInf_le ⟨0, fun _ ⟨G', _, hG'⟩ ↦ hG' ▸ maxNormalizedSemidegree_nonneg G'⟩
    ⟨G, ⟨hG, hdeg⟩, rfl⟩

end InvariantsAndExtrema

/-! ### Section 2: Circulant Digraphs and Asymptotic Upper Bounds -/

section CirculantBounds

/-- The circulant digraph on `Fin n` with step set `{1, ..., d}`: `(i, j)` is an arc iff
`1 ≤ (j + n - i) % n ≤ d`. -/
def circulantDigraph (n d : ℕ) : Digraph (Fin n) where
  Adj i j := 1 ≤ (j.val + n - i.val) % n ∧ (j.val + n - i.val) % n ≤ d

/-- Definitional unfolding of `circulantDigraph`. -/
lemma circulantDigraph_def (n d : ℕ) :
    circulantDigraph n d =
      ⟨fun i j ↦ 1 ≤ (j.val + n - i.val) % n ∧ (j.val + n - i.val) % n ≤ d⟩ := rfl

/-- Adjacency characterization for `circulantDigraph`. -/
@[simp, grind =] theorem circulantDigraph_adj (n d : ℕ) (i j : Fin n) :
    (circulantDigraph n d).Adj i j ↔
      1 ≤ (j.val + n - i.val) % n ∧ (j.val + n - i.val) % n ≤ d := .rfl

/-- Every circulant digraph `circulantDigraph n d` is loopless. -/
theorem isLoopless_circulantDigraph (n d : ℕ) : (circulantDigraph n d).IsLoopless := by
  intro i hi
  rw [circulantDigraph_adj, show i.val + n - i.val = n by omega, Nat.mod_self] at hi
  omega

/-- When `2 * d < n`, `circulantDigraph n d` is an oriented (asymmetric) digraph. -/
theorem isOriented_circulantDigraph {n d : ℕ} (hd : 2 * d < n) :
    (circulantDigraph n d).IsOriented := by
  intro i j hij hji
  rw [circulantDigraph_adj] at hij hji
  have hsum_mod :
      ((j.val + n - i.val) % n + (i.val + n - j.val) % n) % n =
        ((j.val + n - i.val) + (i.val + n - j.val)) % n := (Nat.add_mod _ _ n).symm
  have hsum : (j.val + n - i.val) + (i.val + n - j.val) = 2 * n := by omega
  have hlt : (j.val + n - i.val) % n + (i.val + n - j.val) % n < n := by omega
  rw [Nat.mod_eq_of_lt hlt, hsum, show 2 * n = n * 2 by ring, Nat.mul_mod_right] at hsum_mod
  omega

private lemma mod_shift_add_succ {n : ℕ} (v : Fin n) {k : ℕ} (hk : k < n) :
    ((v.val + k) % n + n - v.val) % n = k := by
  by_cases hlt : v.val + k < n
  · rw [Nat.mod_eq_of_lt hlt, show v.val + k + n - v.val = k + n * 1 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  · have hsub_lt : v.val + k - n < n := by omega
    rw [show v.val + k = (v.val + k - n) + n * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hsub_lt, show (v.val + k - n) + n - v.val = k by omega,
      Nat.mod_eq_of_lt hk]

/-- When `d < n`, every vertex of `circulantDigraph n d` has outdegree `d`. -/
theorem outDegree_circulantDigraph {n d : ℕ} (hd : d < n) (v : Fin n) :
    (circulantDigraph n d).outDegree v = d := by
  classical
  rw [outDegree_eq_card_filter]
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le d) hd
  refine (Finset.card_bij
    (fun (k : Fin d) _ ↦ ⟨(v.val + (k.val + 1)) % n, Nat.mod_lt _ hn_pos⟩)
    (fun k _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, circulantDigraph_adj]
      rw [mod_shift_add_succ v (Nat.lt_of_le_of_lt k.isLt hd)]
      exact ⟨Nat.succ_pos _, k.isLt⟩)
    (fun k₁ _ k₂ _ hEq ↦ by
      have h1 := mod_shift_add_succ v (Nat.lt_of_le_of_lt k₁.isLt hd)
      have h2 := mod_shift_add_succ v (Nat.lt_of_le_of_lt k₂.isLt hd)
      have hval : (v.val + (k₁.val + 1)) % n = (v.val + (k₂.val + 1)) % n := congrArg Fin.val hEq
      rw [hval, h2] at h1
      exact Fin.ext (by omega))
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, circulantDigraph_adj] at hw
      let r := (w.val + n - v.val) % n
      refine ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change (v.val + (r - 1 + 1)) % n = w.val
      rw [show r - 1 + 1 = r by omega]
      by_cases hwv : v.val ≤ w.val
      · have hr_eq : r = w.val - v.val := by
          dsimp [r]
          rw [show w.val + n - v.val = (w.val - v.val) + n * 1 by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hr_eq, show v.val + (w.val - v.val) = w.val by omega, Nat.mod_eq_of_lt w.isLt]
      · have hr_eq : r = w.val + n - v.val := Nat.mod_eq_of_lt (by omega)
        rw [hr_eq, show v.val + (w.val + n - v.val) = w.val + n * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt])).symm.trans (Fintype.card_fin d)

private def circulantRevIso (n d : ℕ) :
    (circulantDigraph n d).reverse.Iso (circulantDigraph n d) where
  toEquiv := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  map_rel_iff' := by
    intro i j
    simp only [Equiv.coe_fn_mk, reverse_adj, circulantDigraph_adj, Fin.val_rev]
    rw [show n - (j.val + 1) + n - (n - (i.val + 1)) = i.val + n - j.val by omega]

/-- When `d < n`, every vertex of `circulantDigraph n d` has indegree `d`. -/
theorem inDegree_circulantDigraph {n d : ℕ} (hd : d < n) (v : Fin n) :
    (circulantDigraph n d).inDegree v = d := by
  rw [← outDegree_reverse, ← (circulantRevIso n d).outDegree_eq v]
  exact outDegree_circulantDigraph hd _

/-- When `d < n`, `(circulantDigraph n d).minOutDegree = d`. -/
theorem minOutDegree_circulantDigraph {n d : ℕ} (hd : d < n) :
    (circulantDigraph n d).minOutDegree = d := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le d) hd
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm (((circulantDigraph n d).minOutDegree_le ⟨0, hn⟩).trans_eq
    (outDegree_circulantDigraph hd ⟨0, hn⟩)) ?_
  rw [le_minOutDegree_iff]
  exact fun v ↦ (outDegree_circulantDigraph hd v).ge

/-- When `d < n`, `(circulantDigraph n d).minSemidegree = d`. -/
theorem minSemidegree_circulantDigraph {n d : ℕ} (hd : d < n) :
    (circulantDigraph n d).minSemidegree = d := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le d) hd
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hminIn : (circulantDigraph n d).minInDegree = d := by
    refine le_antisymm (((circulantDigraph n d).minInDegree_le ⟨0, hn⟩).trans_eq
      (inDegree_circulantDigraph hd ⟨0, hn⟩)) ?_
    rw [le_minInDegree_iff]
    exact fun v ↦ (inDegree_circulantDigraph hd v).ge
  rw [minSemidegree_def, minOutDegree_circulantDigraph hd, hminIn, min_self]

/-- When `d < n`, `maxSubgraphSemidegree (circulantDigraph n d) = d`. -/
theorem maxSubgraphSemidegree_circulantDigraph {n d : ℕ} (hd : d < n) :
    maxSubgraphSemidegree (circulantDigraph n d) = d := by
  refine le_antisymm ?_ ?_
  · rw [maxSubgraphSemidegree_le_iff]
    intro H
    rcases H.verts.eq_empty_or_nonempty with hemp | ⟨v, hv⟩
    · rw [H.eq_bot_iff_verts_eq_empty.mpr hemp, Subgraph.minSemidegree_bot]
      exact Nat.zero_le d
    · exact (H.minSemidegree_le_outDegree hv).trans
        ((H.outDegree_le_amb v).trans_eq (outDegree_circulantDigraph hd v))
  · have htop := le_maxSubgraphSemidegree (circulantDigraph n d) ⊤
    rwa [Subgraph.top_minSemidegree, minSemidegree_circulantDigraph hd] at htop

/-- When `d < n`, `maxNormalizedSemidegree (circulantDigraph n d) = d / n`. -/
theorem maxNormalizedSemidegree_circulantDigraph {n d : ℕ} (hd : d < n) :
    maxNormalizedSemidegree (circulantDigraph n d) = (d : ℝ) / (n : ℝ) := by
  rw [maxNormalizedSemidegree_def, maxSubgraphSemidegree_circulantDigraph hd, Fintype.card_fin]

private lemma eventually_mul_ceil_lt (c : ℕ) (hc : 1 ≤ c) {α : ℝ}
    (hα0 : 0 < α) (hαc : (c : ℝ) * α < 1) :
    ∀ᶠ n : ℕ in Filter.atTop, c * Nat.ceil (α * (n : ℝ)) < n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((c : ℝ) / (1 - (c : ℝ) * α))
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have h1 : (0 : ℝ) < 1 - (c : ℝ) * α := by linarith
  have hgt : (c : ℝ) / (1 - (c : ℝ) * α) < (n : ℝ) := hN.trans (Nat.cast_lt.mpr (by omega))
  have hmul : (c : ℝ) < (n : ℝ) * (1 - (c : ℝ) * α) := (div_lt_iff₀ h1).mp hgt
  have hceil : (Nat.ceil (α * (n : ℝ)) : ℝ) < α * (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hα0.le (Nat.cast_nonneg n))
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hreal : ((c * Nat.ceil (α * (n : ℝ)) : ℕ) : ℝ) < (n : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hreal

/-- For `0 < α < 1 / 2`, `denseDigraphAsymptoticRatio α ≤ orientedAsymptoticRatio α`. -/
theorem denseDigraphAsymptoticRatio_le_orientedAsymptoticRatio {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    denseDigraphAsymptoticRatio α ≤ orientedAsymptoticRatio α := by
  rw [denseDigraphAsymptoticRatio_def, orientedAsymptoticRatio_def]
  refine Filter.liminf_le_liminf ?_
    (Filter.isBoundedUnder_of ⟨0, fun n ↦ denseDigraphMinSemidegreeRatio_nonneg n α⟩)
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop
      fun n ↦ orientedMinSemidegreeRatio_le_one n α)
  filter_upwards [eventually_mul_ceil_lt 2 (by decide) hα0 (by push_cast; linarith)] with n hn
  let d := Nat.ceil (α * (n : ℝ))
  let G := circulantDigraph n d
  have hGdeg : α * (n : ℝ) ≤ (G.minOutDegree : ℝ) := by
    rw [minOutDegree_circulantDigraph (by omega)]
    exact Nat.le_ceil _
  rw [denseDigraphMinSemidegreeRatio_def, orientedMinSemidegreeRatio_def]
  refine csInf_le_csInf
    ⟨0, fun _ ⟨D, _, hD⟩ ↦ hD ▸ maxNormalizedSemidegree_nonneg D⟩
    ⟨maxNormalizedSemidegree G, G, ⟨isOriented_circulantDigraph hn, hGdeg⟩, rfl⟩ ?_
  rintro _ ⟨D, ⟨hDor, hDdeg⟩, rfl⟩
  exact ⟨D, ⟨hDor.isLoopless, hDdeg⟩, rfl⟩

private lemma liminf_le_of_eventually_le_add_inv {u : ℕ → ℝ} {α : ℝ}
    (h0 : ∀ n, 0 ≤ u n) (h1 : ∀ n, u n ≤ 1)
    (hbound : ∀ᶠ n : ℕ in Filter.atTop, u n ≤ α + 1 / (n : ℝ)) :
    Filter.liminf u Filter.atTop ≤ α := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine (Filter.liminf_le_limsup (Filter.isBoundedUnder_of ⟨1, h1⟩)
    (Filter.isBoundedUnder_of ⟨0, h0⟩)).trans ?_
  refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop h0) ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [hbound, Filter.eventually_ge_atTop (N + 1)] with n hnu hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1N : 1 / ε < (n : ℝ) := hN.trans (Nat.cast_lt.mpr (by omega))
  have hmul : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h1N
  have hinv_le : 1 / (n : ℝ) ≤ ε := (div_le_iff₀ hn_pos).mpr (by linarith)
  linarith

private lemma circulant_ceil_div_le {n : ℕ} (hn1 : 1 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hdn : Nat.ceil (α * (n : ℝ)) < n) :
    maxNormalizedSemidegree (circulantDigraph n (Nat.ceil (α * (n : ℝ)))) ≤ α + 1 / (n : ℝ) := by
  rw [maxNormalizedSemidegree_circulantDigraph hdn]
  have hceil : (Nat.ceil (α * (n : ℝ)) : ℝ) < α * (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hα0.le (Nat.cast_nonneg n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  calc (Nat.ceil (α * (n : ℝ)) : ℝ) / (n : ℝ) ≤ (α * (n : ℝ) + 1) / (n : ℝ) :=
        div_le_div_of_nonneg_right hceil.le hn_pos.le
    _ = α + 1 / (n : ℝ) := by rw [add_div, mul_div_cancel_right₀ α hn_pos.ne']

/-- Circulant upper bound for dense digraphs: for `0 < α < 1`,
`denseDigraphAsymptoticRatio α ≤ α`. -/
theorem denseDigraphAsymptoticRatio_le_self {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    denseDigraphAsymptoticRatio α ≤ α := by
  rw [denseDigraphAsymptoticRatio_def]
  refine liminf_le_of_eventually_le_add_inv
    (fun n ↦ denseDigraphMinSemidegreeRatio_nonneg n α)
    (fun n ↦ denseDigraphMinSemidegreeRatio_le_one n α) ?_
  filter_upwards [eventually_mul_ceil_lt 1 (by decide) hα0 (by push_cast; linarith),
    Filter.eventually_ge_atTop 1] with n hn hn1
  have hdn : Nat.ceil (α * (n : ℝ)) < n := by simpa using hn
  refine (denseDigraphMinSemidegreeRatio_le_of_isLoopless (Fintype.card_fin n)
    (isLoopless_circulantDigraph n _) ?_).trans (circulant_ceil_div_le hn1 hα0 hdn)
  rw [minOutDegree_circulantDigraph hdn]; exact Nat.le_ceil _

/-- Circulant upper bound for dense oriented graphs: for `0 < α < 1 / 2`,
`orientedAsymptoticRatio α ≤ α`. -/
theorem orientedAsymptoticRatio_le_self {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    orientedAsymptoticRatio α ≤ α := by
  rw [orientedAsymptoticRatio_def]
  refine liminf_le_of_eventually_le_add_inv
    (fun n ↦ orientedMinSemidegreeRatio_nonneg n α)
    (fun n ↦ orientedMinSemidegreeRatio_le_one n α) ?_
  filter_upwards [eventually_mul_ceil_lt 2 (by decide) hα0 (by push_cast; linarith),
    Filter.eventually_ge_atTop 1] with n hn hn1
  have hdn : Nat.ceil (α * (n : ℝ)) < n := by omega
  refine (orientedMinSemidegreeRatio_le_of_isOriented (Fintype.card_fin n)
    (isOriented_circulantDigraph hn) ?_).trans (circulant_ceil_div_le hn1 hα0 hdn)
  rw [minOutDegree_circulantDigraph hdn]; exact Nat.le_ceil _

end CirculantBounds

/-! ### Section 3: Exact Discrete Indegree-Greedy Deletion Lemma -/

section IndegreeGreedy

private lemma nat_lt_ceil_iff_cast_lt (k : ℕ) (T : ℝ) : k < Nat.ceil T ↔ (k : ℝ) < T := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Nat.ceil_eq_zero.mpr hT]
    exact iff_of_false (Nat.not_lt_zero k) (not_lt_of_ge (hT.trans (Nat.cast_nonneg k)))
  · exact Nat.lt_ceil

private noncomputable def indegreePeelList {V : Type*} [DecidableEq V] (G : Digraph V)
    (T : ℝ) (S : Finset V) : ℕ → List V
  | 0 => []
  | k + 1 =>
    if h : ∃ v ∈ S, ((G.induceSubgraph (S : Set V)).inDegree v : ℝ) < T then
      let v := Classical.choose h
      v :: indegreePeelList G T (S.erase v) k
    else []

private lemma indegreePeelList_spec {V : Type*} [DecidableEq V] (G : Digraph V) (T : ℝ) :
    ∀ (k : ℕ) (S : Finset V),
      let L := indegreePeelList G T S k
      L.Nodup ∧ (∀ v ∈ L, v ∈ S) ∧ L.length ≤ k ∧
      (∀ (i : ℕ) (hi : i < L.length),
        let Si := S \ (L.take i).toFinset
        L[i]'hi ∈ Si ∧
        ((G.induceSubgraph (Si : Set V)).inDegree (L[i]'hi) : ℝ) < T) ∧
      ((L.length < k ∧ ∀ v ∈ S \ L.toFinset,
        T ≤ ((G.induceSubgraph ((S \ L.toFinset : Finset V) : Set V)).inDegree v : ℝ)) ∨
        L.length = k) := by
  intro k
  induction k with
  | zero =>
    intro S
    exact ⟨List.nodup_nil, fun _ h ↦ (by cases h), le_rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      Or.inr rfl⟩
  | succ k ih =>
    intro S
    dsimp only [indegreePeelList]
    split_ifs with h
    · set v := Classical.choose h
      have hv_spec : v ∈ S ∧ ((G.induceSubgraph (S : Set V)).inDegree v : ℝ) < T :=
        Classical.choose_spec h
      obtain ⟨ih_nodup, ih_mem, ih_len, ih_step, ih_end⟩ := ih (S.erase v)
      have hnodup : (v :: indegreePeelList G T (S.erase v) k).Nodup :=
        List.nodup_cons.mpr ⟨fun hmem ↦ (Finset.notMem_erase v S) (ih_mem v hmem), ih_nodup⟩
      have hmem : ∀ w ∈ v :: indegreePeelList G T (S.erase v) k, w ∈ S := fun w hw ↦
        (List.mem_cons.mp hw).elim (fun hweq ↦ hweq ▸ hv_spec.1)
          (fun hw' ↦ Finset.erase_subset v S (ih_mem w hw'))
      have hstep : ∀ (i : ℕ) (hi : i < (v :: indegreePeelList G T (S.erase v) k).length),
          let Si := S \ ((v :: indegreePeelList G T (S.erase v) k).take i).toFinset
          (v :: indegreePeelList G T (S.erase v) k)[i]'hi ∈ Si ∧
          ((G.induceSubgraph (Si : Set V)).inDegree
            ((v :: indegreePeelList G T (S.erase v) k)[i]'hi) : ℝ) < T := by
        intro i hi
        cases i with
        | zero => simpa using hv_spec
        | succ j =>
          have hj : j < (indegreePeelList G T (S.erase v) k).length := Nat.lt_of_succ_lt_succ hi
          have hS_eq :
              S \ ((v :: indegreePeelList G T (S.erase v) k).take (j + 1)).toFinset =
              S.erase v \ ((indegreePeelList G T (S.erase v) k).take j).toFinset := by
            ext x
            simp only [Finset.mem_sdiff, List.take_succ_cons, List.mem_toFinset, List.mem_cons,
              Finset.mem_erase, not_or]
            tauto
          dsimp only; rw [hS_eq, List.getElem_cons_succ]; exact ih_step j hj
      refine ⟨hnodup, hmem, Nat.succ_le_succ ih_len, hstep, ?_⟩
      rcases ih_end with ⟨hlt, hge⟩ | heq
      · have hS_eq : S \ (v :: indegreePeelList G T (S.erase v) k).toFinset =
            S.erase v \ (indegreePeelList G T (S.erase v) k).toFinset := by
          ext x
          simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, Finset.mem_erase, not_or]
          tauto
        exact Or.inl ⟨Nat.succ_lt_succ hlt, hS_eq ▸ hge⟩
      · exact Or.inr (by rw [List.length_cons, heq])
    · push Not at h
      exact ⟨List.nodup_nil, fun _ hw ↦ (by cases hw), Nat.zero_le _,
        fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, Or.inl ⟨Nat.succ_pos k, by simpa using h⟩⟩

/-- **Indegree-greedy vertex-deletion lemma**: given a finite loopless digraph `G`, threshold
`T : ℝ` (equivalently integer threshold `Nat.ceil T`), and step budget `m ≤ Fintype.card V`,
inductively peeling vertices whose current induced indegree is `< T` either terminates at a
nonempty subset `S` (`(Set.univ \ S).ncard < m`) with every vertex of `S` having induced indegree
`≥ T` and induced outdegree at least `G.outDegree v - (Set.univ \ S).ncard`, or peels `m`
distinct vertices `v_0, ..., v_{m-1}` each having at most `j` in-neighbors among earlier peeled
vertices and strictly fewer than `T` in-neighbors in the remaining set `V \ {v_0, ..., v_j}`. -/
theorem exists_indegree_greedy_subset_or_peel_seq {V : Type*} [Fintype V]
    (G : Digraph V) (hG : G.IsLoopless) (T : ℝ) {m : ℕ} (hm : m ≤ Fintype.card V) :
    (∃ S : Set V, S.Nonempty ∧ (Set.univ \ S).ncard < m ∧
      (∀ v ∈ S, T ≤ ((G.induceSubgraph S).inDegree v : ℝ)) ∧
      (∀ v ∈ S, G.outDegree v ≤ (G.induceSubgraph S).outDegree v + (Set.univ \ S).ncard)) ∨
    (∃ v : Fin m → V, Function.Injective v ∧
      ∀ j : Fin m,
        let Wprev : Set V := v '' {i : Fin m | i < j}
        let W : Set V := v '' {i : Fin m | i ≤ j}
        (G.inNeighborSet (v j) ∩ Wprev).ncard ≤ j.val ∧
        ((G.inNeighborSet (v j) ∩ (Set.univ \ W)).ncard : ℝ) < T) := by
  classical
  let L := indegreePeelList G T Finset.univ m
  obtain ⟨hL_nodup, -, -, hL_step, hL_end⟩ := indegreePeelList_spec G T m Finset.univ
  rcases hL_end with ⟨hlt, hge⟩ | heq
  · refine Or.inl ?_
    let S : Finset V := Finset.univ \ L.toFinset
    have hcompl_eq : Finset.univ \ S = L.toFinset := by ext x; simp [S]
    have hnc_compl : (Set.univ \ (S : Set V)).ncard = L.length := by
      rw [← Finset.coe_univ, ← Finset.coe_sdiff, Set.ncard_coe_finset, hcompl_eq,
        List.toFinset_card_of_nodup hL_nodup]
    have hlt_len : L.length < m := hlt
    have hS_ne : (S : Set V).Nonempty := by
      rw [Finset.coe_nonempty, ← Finset.card_pos]
      have hcard_sum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ, hcompl_eq, List.toFinset_card_of_nodup hL_nodup] at hcard_sum
      omega
    refine ⟨(S : Set V), hS_ne, hnc_compl ▸ hlt_len, fun v hv ↦ hge v hv, fun v hv ↦ ?_⟩
    have hsub : G.outNeighborSet v ⊆
        (G.induceSubgraph (S : Set V)).outNeighborSet v ∪ (Set.univ \ (S : Set V)) := by
      intro w hw
      by_cases hwS : w ∈ (S : Set V)
      · exact Or.inl ⟨hv, hwS, hw⟩
      · exact Or.inr ⟨Set.mem_univ w, hwS⟩
    rw [G.outDegree_def, Subgraph.outDegree_def]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  · refine Or.inr ?_
    have hlt_len : ∀ i : Fin m, i.val < L.length := fun i ↦ Nat.lt_of_lt_of_eq i.isLt heq.symm
    let v : Fin m → V := fun i ↦ L[i.val]'(hlt_len i)
    have hv_inj : Function.Injective v := fun i j hij ↦
      Fin.ext (hL_nodup.getElem_inj_iff.mp hij)
    refine ⟨v, hv_inj, fun j ↦ ?_⟩
    let Wprev : Set V := v '' {i : Fin m | i < j}
    let W : Set V := v '' {i : Fin m | i ≤ j}
    have hWprev_eq : Wprev = ((L.take j.val).toFinset : Set V) := by
      ext x
      simp only [Wprev, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset,
        List.mem_iff_getElem]
      constructor
      · rintro ⟨i, hij, rfl⟩
        exact ⟨i.val, by rw [List.length_take, min_eq_left (hlt_len j).le]; exact hij,
          List.getElem_take⟩
      · rintro ⟨k, hk_len, hkx⟩
        rw [List.length_take, min_eq_left (hlt_len j).le] at hk_len
        refine ⟨⟨k, lt_trans hk_len j.isLt⟩, hk_len, ?_⟩
        rw [← hkx]
        exact List.getElem_take.symm
    have hnc_Wprev : (G.inNeighborSet (v j) ∩ Wprev).ncard ≤ j.val := by
      have h1 : (G.inNeighborSet (v j) ∩ Wprev).ncard ≤ Wprev.ncard :=
        Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      have h2 : Wprev.ncard ≤ j.val := by
        rw [hWprev_eq, Set.ncard_coe_finset]
        exact (List.toFinset_card_le _).trans (List.length_take_le j.val L)
      exact h1.trans h2
    have hstep_j := hL_step j.val (hlt_len j)
    have hset_eq : G.inNeighborSet (v j) ∩ (Set.univ \ W) =
        (G.induceSubgraph
          ((Finset.univ \ (L.take j.val).toFinset : Finset V) : Set V)).inNeighborSet (v j) := by
      ext u
      simp only [Set.mem_inter_iff, mem_inNeighborSet_iff, Set.mem_sdiff, Set.mem_univ, true_and,
        Subgraph.mem_inNeighborSet_iff, induceSubgraph_adj, Finset.mem_coe, Finset.mem_sdiff]
      constructor
      · rintro ⟨hadj, huW⟩
        have huWp : u ∉ (L.take j.val).toFinset := by
          rw [← Finset.mem_coe, ← hWprev_eq]
          rintro ⟨i, hij, hi_eq⟩
          change i < j at hij
          exact huW ⟨i, hij.le, hi_eq⟩
        have hjWp : v j ∉ (L.take j.val).toFinset := by simpa using hstep_j.1
        exact ⟨⟨Finset.mem_univ u, huWp⟩, ⟨Finset.mem_univ _, hjWp⟩, hadj⟩
      · rintro ⟨⟨-, huWp⟩, -, hadj⟩
        refine ⟨hadj, fun ⟨i, hij, hi_eq⟩ ↦ ?_⟩
        change i ≤ j at hij
        rcases lt_or_eq_of_le hij with hlt | rfl
        · have huWp' : u ∈ Wprev := ⟨i, hlt, hi_eq⟩
          rw [hWprev_eq] at huWp'
          exact huWp huWp'
        · exact hG (v i) (hi_eq ▸ hadj)
    refine ⟨hnc_Wprev, ?_⟩
    rw [hset_eq, ← Subgraph.inDegree_def]
    exact hstep_j.2

private lemma sum_inDegree_peel_lt {V : Type*} [Fintype V] (G : Digraph V) (hG : G.IsLoopless)
    (T : ℝ) {m : ℕ} (hm : 1 ≤ m) (v : Fin m → V)
    (hpeel : ∀ j : Fin m,
      let Wprev : Set V := v '' {i : Fin m | i < j}
      let W : Set V := v '' {i : Fin m | i ≤ j}
      (G.inNeighborSet (v j) ∩ Wprev).ncard ≤ j.val ∧
      ((G.inNeighborSet (v j) ∩ (Set.univ \ W)).ncard : ℝ) < T) :
    ∑ j : Fin m, (G.inDegree (v j) : ℝ) < (m : ℝ) ^ 2 / 2 + (m : ℝ) * T := by
  have hterm : ∀ j : Fin m, (G.inDegree (v j) : ℝ) < (j.val : ℝ) + T := by
    intro j
    let Wprev : Set V := v '' {i : Fin m | i < j}
    let W : Set V := v '' {i : Fin m | i ≤ j}
    have hsplit : G.inNeighborSet (v j) ⊆
        (G.inNeighborSet (v j) ∩ Wprev) ∪ (G.inNeighborSet (v j) ∩ (Set.univ \ W)) := by
      intro u hu
      by_cases huW : u ∈ W
      · rcases huW with ⟨i, hij, rfl⟩
        change i ≤ j at hij
        rcases lt_or_eq_of_le hij with hlt | rfl
        · exact Or.inl ⟨hu, i, hlt, rfl⟩
        · exact absurd hu (hG (v i))
      · exact Or.inr ⟨hu, Set.mem_univ u, huW⟩
    have hle_nc : G.inDegree (v j) ≤
        (G.inNeighborSet (v j) ∩ Wprev).ncard + (G.inNeighborSet (v j) ∩ (Set.univ \ W)).ncard := by
      rw [G.inDegree_def]
      exact (Set.ncard_le_ncard hsplit (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have hcast : (G.inDegree (v j) : ℝ) ≤
        ((G.inNeighborSet (v j) ∩ Wprev).ncard : ℝ) +
          ((G.inNeighborSet (v j) ∩ (Set.univ \ W)).ncard : ℝ) := by exact_mod_cast hle_nc
    have hj1 : ((G.inNeighborSet (v j) ∩ Wprev).ncard : ℝ) ≤ (j.val : ℝ) :=
      Nat.cast_le.mpr (hpeel j).1
    linarith [(hpeel j).2]
  have hlt_sum : ∑ j : Fin m, (G.inDegree (v j) : ℝ) < ∑ j : Fin m, ((j.val : ℝ) + T) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j _ ↦ hterm j
  have hsum_id : ∑ j : Fin m, (j.val : ℝ) = ((m : ℝ) * ((m : ℝ) - 1)) / 2 := by
    have hnat : 2 * ∑ j : Fin m, j.val = m * (m - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k)]
      simpa [mul_comm] using Finset.sum_range_id_mul_two m
    have hreal : (2 * ∑ j : Fin m, (j.val : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) := by
      zify [hm] at hnat
      exact_mod_cast hnat
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrhs : ∑ j : Fin m, ((j.val : ℝ) + T) < (m : ℝ) ^ 2 / 2 + (m : ℝ) * T := by
    rw [Finset.sum_add_distrib, hsum_id, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    nlinarith
  exact hlt_sum.trans hrhs

private lemma exists_subgraph_minSemidegree_ge_of_inDegree_ub {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) (hG : G.IsLoopless) {α c β : ℝ}
    (hc_le1 : c ≤ 1)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ))
    (hα_add1 : α * (Fintype.card V : ℝ) + 1 ≤ c * (Fintype.card V : ℝ))
    (hin_ub : ∀ w : V, (G.inDegree w : ℝ) < c * (Fintype.card V : ℝ))
    (hβ_pos : 0 < β) (hβ_lt_α : β < α)
    (hroot : (α - β) ^ 2 / 2 + β * (α - β) + (1 - (α - β)) * c - α = 0) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      β ≤ (H.minSemidegree : ℝ) / (Fintype.card V : ℝ) := by
  classical
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let T : ℝ := β * (n : ℝ)
  let m : ℕ := Nat.ceil ((α - β) * (n : ℝ))
  have hα_sub_β_pos : 0 < α - β := sub_pos.mpr hβ_lt_α
  have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (mul_pos hα_sub_β_pos hn_pos)
  have hm_lt_real : (m : ℝ) < (c - β) * (n : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hα_sub_β_pos.le hn_pos.le)
    linarith
  have hm_lt_n : m < n := by
    have hcβ : (c - β) * (n : ℝ) ≤ (1 - β) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hc_le1 β) hn_pos.le
    have h1β : (1 - β) * (n : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast hm_lt_real.trans (hcβ.trans_lt h1β)
  rcases exists_indegree_greedy_subset_or_peel_seq G hG T hm_lt_n.le with
    ⟨S, hS_ne, hS_card, hS_in, hS_out⟩ | ⟨v, hv_inj, hpeel⟩
  · refine ⟨G.induceSubgraph S, by simpa using hS_ne, (le_div_iff₀ hn_pos).mpr ?_⟩
    rw [Subgraph.real_le_minSemidegree_iff (by simpa using hS_ne)]
    intro w hw
    have hS_lt_real : ((Set.univ \ S).ncard : ℝ) < (α - β) * (n : ℝ) :=
      (nat_lt_ceil_iff_cast_lt _ _).mp hS_card
    have hout_w : T < ((G.induceSubgraph S).outDegree w : ℝ) := by
      have hmin_w : α * (n : ℝ) ≤ (G.outDegree w : ℝ) :=
        hdeg.trans (Nat.cast_le.mpr (G.minOutDegree_le w))
      have hout_cast : (G.outDegree w : ℝ) ≤
          ((G.induceSubgraph S).outDegree w : ℝ) + ((Set.univ \ S).ncard : ℝ) := by
        exact_mod_cast hS_out w hw
      dsimp [T]; linarith
    exact ⟨hout_w.le, hS_in w hw⟩
  · exfalso
    let W : Finset V := Finset.univ.image v
    have hW_card : #W = m := by
      rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
    have hsum_W : ∑ w ∈ W, (G.inDegree w : ℝ) < (m : ℝ) ^ 2 / 2 + (m : ℝ) * T := by
      rw [Finset.sum_image fun a _ b _ h ↦ hv_inj h]
      exact sum_inDegree_peel_lt G hG T hm_pos v hpeel
    have hcompl_ne : (Finset.univ \ W).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ W),
        Finset.card_univ, hW_card]
      omega
    have hsum_compl : ∑ w ∈ Finset.univ \ W, (G.inDegree w : ℝ) <
        ((n : ℝ) - (m : ℝ)) * (c * (n : ℝ)) := by
      have hlt := Finset.sum_lt_sum_of_nonempty hcompl_ne fun w _ ↦ hin_ub w
      rw [Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ, hW_card] at hlt
      have hm_le_n : m ≤ n := hm_lt_n.le
      have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm_le_n
      rwa [hcast] at hlt
    have htotal_in : α * (n : ℝ) ^ 2 ≤ ∑ w : V, (G.inDegree w : ℝ) := by
      have hsum_out : α * (n : ℝ) ^ 2 ≤ ∑ w : V, (G.outDegree w : ℝ) := by
        calc α * (n : ℝ) ^ 2 = ∑ _w : V, α * (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          _ ≤ ∑ w : V, (G.outDegree w : ℝ) :=
              Finset.sum_le_sum fun w _ ↦ hdeg.trans (Nat.cast_le.mpr (G.minOutDegree_le w))
      have hbal : ∑ w : V, (G.outDegree w : ℝ) = ∑ w : V, (G.inDegree w : ℝ) := by
        exact_mod_cast G.sum_outDegree_eq_sum_inDegree
      exact hsum_out.trans_eq hbal
    have hsplit_sum : ∑ w : V, (G.inDegree w : ℝ) =
        ∑ w ∈ W, (G.inDegree w : ℝ) + ∑ w ∈ Finset.univ \ W, (G.inDegree w : ℝ) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ W), add_comm]
    have hquad : α * (n : ℝ) ^ 2 <
        (m : ℝ) ^ 2 / 2 + (m : ℝ) * (β * (n : ℝ)) + ((n : ℝ) - (m : ℝ)) * (c * (n : ℝ)) := by
      dsimp [T] at hsum_W; linarith
    let τ : ℝ := (m : ℝ) / (n : ℝ)
    have hτ_ge : α - β ≤ τ := (le_div_iff₀ hn_pos).mpr (Nat.le_ceil _)
    have hτ_lt : τ < c - β := (div_lt_iff₀ hn_pos).mpr hm_lt_real
    have hdiv_quad : α < τ ^ 2 / 2 + β * τ + (1 - τ) * c := by
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn_pos 2
      have hlt := (div_lt_div_iff_of_pos_right hn2).mpr hquad
      have hL : α * (n : ℝ) ^ 2 / (n : ℝ) ^ 2 = α := by field_simp
      have hR : ((m : ℝ) ^ 2 / 2 + (m : ℝ) * (β * (n : ℝ)) +
          ((n : ℝ) - (m : ℝ)) * (c * (n : ℝ))) / (n : ℝ) ^ 2 =
          τ ^ 2 / 2 + β * τ + (1 - τ) * c := by dsimp [τ]; field_simp
      rw [hL, hR] at hlt
      exact hlt
    have hid : τ ^ 2 / 2 + β * τ + (1 - τ) * c - α =
        ((α - β) ^ 2 / 2 + β * (α - β) + (1 - (α - β)) * c - α) -
          (τ - (α - β)) * (c - β - (τ + (α - β)) / 2) := by ring
    have hprod_nonneg : 0 ≤ (τ - (α - β)) * (c - β - (τ + (α - β)) / 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

end IndegreeGreedy

/-! ### Section 4: Lower Bounds for Very Dense Digraphs -/

section DenseDigraphsSection41

private lemma ncard_le_card_sub_one_of_notMem {V : Type*} [Fintype V] {s : Set V} {v : V}
    (hv : v ∉ s) : s.ncard ≤ Fintype.card V - 1 := by
  calc s.ncard ≤ (Set.univ \ {v} : Set V).ncard :=
        Set.ncard_le_ncard (fun w hw ↦ ⟨Set.mem_univ w, fun h ↦ hv (h ▸ hw)⟩) (Set.toFinite _)
    _ = (Set.univ : Set V).ncard - 1 := Set.ncard_sdiff_singleton_of_mem (Set.mem_univ v)
    _ = Fintype.card V - 1 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Every nonempty finite loopless digraph `G` with `α * |V| ≤ G.minOutDegree` (`α < 1`) contains
a nonempty subdigraph `H : G.Subgraph` satisfying
`1 - Real.sqrt (3 - 4 * α + α ^ 2) ≤ H.minSemidegree / |V|` (exact for all `n`, with zero
`O(1/n)` loss). -/
theorem exists_subgraph_minSemidegree_ge_one_sub_sqrt {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) (hG : G.IsLoopless) {α : ℝ} (hα1 : α < 1)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ)) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      1 - Real.sqrt (3 - 4 * α + α ^ 2) ≤
        (H.minSemidegree : ℝ) / (Fintype.card V : ℝ) := by
  let n : ℕ := Fintype.card V
  let s : ℝ := Real.sqrt (3 - 4 * α + α ^ 2)
  let β : ℝ := 1 - s
  have hdisc_pos : 0 < 3 - 4 * α + α ^ 2 := by nlinarith
  by_cases hβ : β ≤ 0
  · refine ⟨⊤, Set.univ_nonempty, hβ.trans ?_⟩; positivity
  · push Not at hβ
    have hs_sq : s ^ 2 = 3 - 4 * α + α ^ 2 := Real.sq_sqrt hdisc_pos.le
    have hβ_lt_α : β < α := by
      have h1α : 0 < 1 - α := by linarith
      have hlt_s : 1 - α < s := Real.lt_sqrt_of_sq_lt (by nlinarith)
      dsimp [β]; linarith
    have h1 : 1 ≤ n := Fintype.card_pos
    have hmin_le : G.minOutDegree ≤ n - 1 := by
      let v₀ : V := Classical.arbitrary V
      exact (G.minOutDegree_le v₀).trans
        (by rw [G.outDegree_def]; exact ncard_le_card_sub_one_of_notMem (hG v₀))
    have hα_add1 : α * (n : ℝ) + 1 ≤ 1 * (n : ℝ) := by
      zify [h1] at hmin_le
      have hcast : (G.minOutDegree : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hmin_le
      linarith
    have hin_ub : ∀ w : V, (G.inDegree w : ℝ) < 1 * (n : ℝ) := by
      intro w
      have hin_le : G.inDegree w ≤ n - 1 := by
        rw [G.inDegree_def]; exact ncard_le_card_sub_one_of_notMem (hG w)
      zify [h1] at hin_le
      have hin_r : (G.inDegree w : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hin_le
      linarith
    have hroot : (α - β) ^ 2 / 2 + β * (α - β) + (1 - (α - β)) * 1 - α = 0 := by
      dsimp [β]
      have hcalc : (α - (1 - s)) ^ 2 / 2 + (1 - s) * (α - (1 - s)) +
          (1 - (α - (1 - s))) * 1 - α = (3 - 4 * α + α ^ 2 - s ^ 2) / 2 := by ring
      rw [hcalc, hs_sq]; ring
    exact exists_subgraph_minSemidegree_ge_of_inDegree_ub G hG le_rfl hdeg hα_add1 hin_ub
      hβ hβ_lt_α hroot

/-- Asymptotic lower bound for dense digraphs: for every `0 < α < 1`,
`max (α ^ 2 / 2) (1 - Real.sqrt (3 - 4 * α + α ^ 2)) ≤ denseDigraphAsymptoticRatio α`. -/
theorem max_sq_div_two_one_sub_sqrt_le_denseDigraphAsymptoticRatio {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    max (α ^ 2 / 2) (1 - Real.sqrt (3 - 4 * α + α ^ 2)) ≤ denseDigraphAsymptoticRatio α := by
  rw [denseDigraphAsymptoticRatio_def]
  refine Filter.le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop
      fun n ↦ denseDigraphMinSemidegreeRatio_le_one n α) ?_
  filter_upwards [eventually_mul_ceil_lt 1 (by decide) hα0 (by push_cast; linarith),
    Filter.eventually_ge_atTop 1] with n hn hn1
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hS_ne : (maxNormalizedSemidegree ''
      {G : Digraph (Fin n) | G.IsLoopless ∧ α * (n : ℝ) ≤ (G.minOutDegree : ℝ)}).Nonempty := by
    refine ⟨_, circulantDigraph n (Nat.ceil (α * (n : ℝ))),
      ⟨isLoopless_circulantDigraph _ _, ?_⟩, rfl⟩
    rw [minOutDegree_circulantDigraph (by simpa using hn)]
    exact Nat.le_ceil _
  rw [denseDigraphMinSemidegreeRatio_def]
  refine le_csInf hS_ne ?_
  rintro _ ⟨G, ⟨hloop, hdeg⟩, rfl⟩
  have hdeg' : α * (Fintype.card (Fin n) : ℝ) ≤ (G.minOutDegree : ℝ) := by
    simpa [Fintype.card_fin] using hdeg
  obtain ⟨H₁, -, hH₁⟩ := exists_subgraph_minSemidegree_ge_half_sq_of_real_le G hloop hα0 hdeg'
  obtain ⟨H₂, -, hH₂⟩ := exists_subgraph_minSemidegree_ge_one_sub_sqrt G hloop hα1 hdeg'
  exact max_le
    (hH₁.trans (by simpa [Fintype.card_fin] using le_maxNormalizedSemidegree G H₁))
    (hH₂.trans (by simpa [Fintype.card_fin] using le_maxNormalizedSemidegree G H₂))

/-- Numeric upper bound on the algebraic threshold:
`Real.sqrt (2 * Real.sqrt 2 + 2) - Real.sqrt 2 < 0.7832`. -/
theorem sqrt_two_mul_sqrt_two_add_two_sub_sqrt_two_lt :
    Real.sqrt (2 * Real.sqrt 2 + 2) - Real.sqrt 2 < 0.7832 := by
  set r : ℝ := Real.sqrt 2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlin_sq : (0.4336 * r) ^ 2 < (0.7832 ^ 2) ^ 2 := by
    calc (0.4336 * r) ^ 2 = 0.4336 ^ 2 * r ^ 2 := by ring
      _ = 0.4336 ^ 2 * 2 := by rw [hr_sq]
      _ < (0.7832 ^ 2) ^ 2 := by norm_num
  have hlin : 0.4336 * r < 0.7832 ^ 2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hlin_sq
  have hsq : 2 * r + 2 < (0.7832 + r) ^ 2 := by
    calc 2 * r + 2 = 2 * r + r ^ 2 := by rw [hr_sq]
      _ < 0.7832 ^ 2 + 2 * 0.7832 * r + r ^ 2 := by linarith
      _ = (0.7832 + r) ^ 2 := by ring
  linarith [(Real.sqrt_lt' (by positivity)).mpr hsq]

private lemma alpha0_pos : 0 < Real.sqrt (2 * Real.sqrt 2 + 2) - Real.sqrt 2 := by
  have hgt : Real.sqrt 2 < Real.sqrt (2 * Real.sqrt 2 + 2) :=
    Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
  linarith

/-- Strict separation above `α₀ = √(2√2 + 2) - √2`: for
`α ∈ Set.Ioo (Real.sqrt (2 * Real.sqrt 2 + 2) - Real.sqrt 2) 1`,
`α ^ 2 / 2 < 1 - Real.sqrt (3 - 4 * α + α ^ 2)`. -/
theorem half_sq_lt_one_sub_sqrt {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.sqrt (2 * Real.sqrt 2 + 2) - Real.sqrt 2) 1) :
    α ^ 2 / 2 < 1 - Real.sqrt (3 - 4 * α + α ^ 2) := by
  have hα_pos : 0 < α := alpha0_pos.trans hα.1
  have hα_lt := hα.2
  have hr_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrhs_pos : 0 < 1 - α ^ 2 / 2 := by nlinarith
  have hsum_gt : Real.sqrt (2 * Real.sqrt 2 + 2) < α + Real.sqrt 2 := by linarith [hα.1]
  have hsum_sq : 2 * Real.sqrt 2 + 2 < (α + Real.sqrt 2) ^ 2 := by
    have hlt2 := pow_lt_pow_left₀ hsum_gt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at hlt2
  have hfac1 : 0 < α ^ 2 + 2 * Real.sqrt 2 * (α - 1) := by
    have hid : α ^ 2 + 2 * Real.sqrt 2 * (α - 1) =
        (α + Real.sqrt 2) ^ 2 - (2 * Real.sqrt 2 + 2) := by
      rw [show (α + Real.sqrt 2) ^ 2 = α ^ 2 + 2 * Real.sqrt 2 * α + Real.sqrt 2 ^ 2 by ring,
        hr_sq]
      ring
    linarith
  have hfac2 : 0 < α ^ 2 - 2 * Real.sqrt 2 * (α - 1) := by
    have h1 : 0 < 2 * Real.sqrt 2 * (1 - α) :=
      mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (by linarith)
    nlinarith
  have hquart : 0 < α ^ 4 - 8 * (α - 1) ^ 2 := by
    have hr2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      calc (2 * Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
        _ = 4 * 2 := by rw [hr_sq]
        _ = 8 := by norm_num
    have hid : α ^ 4 - 8 * (α - 1) ^ 2 =
        (α ^ 2 - 2 * Real.sqrt 2 * (α - 1)) * (α ^ 2 + 2 * Real.sqrt 2 * (α - 1)) := by
      calc α ^ 4 - 8 * (α - 1) ^ 2 = α ^ 4 - (2 * Real.sqrt 2) ^ 2 * (α - 1) ^ 2 := by rw [hr2]
        _ = _ := by ring
    rw [hid]
    exact mul_pos hfac2 hfac1
  linarith [(Real.sqrt_lt' hrhs_pos).mpr (by linarith : 3 - 4 * α + α ^ 2 < (1 - α ^ 2 / 2) ^ 2)]

/-- For `0.7832 ≤ α < 1`, `α ^ 2 / 2 < 1 - Real.sqrt (3 - 4 * α + α ^ 2)`. -/
theorem half_sq_lt_one_sub_sqrt_of_le {α : ℝ} (hα_lo : 0.7832 ≤ α) (hα_hi : α < 1) :
    α ^ 2 / 2 < 1 - Real.sqrt (3 - 4 * α + α ^ 2) :=
  half_sq_lt_one_sub_sqrt ⟨sqrt_two_mul_sqrt_two_add_two_sub_sqrt_two_lt.trans_le hα_lo, hα_hi⟩

/-- Finite-`n` strict improvement over `α ^ 2 / 2`: every nonempty finite loopless digraph `G`
with `α * |V| ≤ G.minOutDegree` and `Real.sqrt (2 * Real.sqrt 2 + 2) - Real.sqrt 2 < α < 1` has
a nonempty subdigraph `H` with `α ^ 2 / 2 < H.minSemidegree / |V|`. -/
theorem exists_subgraph_minSemidegree_gt_half_sq_of_real_le {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) (hG : G.IsLoopless) {α : ℝ}
    (hα_lo : Real.sqrt (2 * Real.sqrt 2 + 2) - Real.sqrt 2 < α) (hα_hi : α < 1)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ)) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      α ^ 2 / 2 < (H.minSemidegree : ℝ) / (Fintype.card V : ℝ) := by
  obtain ⟨H, hne, hbound⟩ := exists_subgraph_minSemidegree_ge_one_sub_sqrt G hG hα_hi hdeg
  exact ⟨H, hne, (half_sq_lt_one_sub_sqrt ⟨hα_lo, hα_hi⟩).trans_le hbound⟩

/-- Specialization of `exists_subgraph_minSemidegree_gt_half_sq_of_real_le` to
`0.7832 ≤ α < 1`. -/
theorem exists_subgraph_minSemidegree_gt_half_sq_of_const_le {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) (hG : G.IsLoopless) {α : ℝ} (hα_lo : 0.7832 ≤ α) (hα_hi : α < 1)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ)) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      α ^ 2 / 2 < (H.minSemidegree : ℝ) / (Fintype.card V : ℝ) :=
  exists_subgraph_minSemidegree_gt_half_sq_of_real_le G hG
    (sqrt_two_mul_sqrt_two_add_two_sub_sqrt_two_lt.trans_le hα_lo) hα_hi hdeg

/-- Strict asymptotic separation: for `α ∈ (√(2√2 + 2) - √2, 1)`,
`α ^ 2 / 2 < denseDigraphAsymptoticRatio α`. -/
theorem half_sq_lt_denseDigraphAsymptoticRatio {α : ℝ}
    (hα_lo : Real.sqrt (2 * Real.sqrt 2 + 2) - Real.sqrt 2 < α) (hα_hi : α < 1) :
    α ^ 2 / 2 < denseDigraphAsymptoticRatio α :=
  (half_sq_lt_one_sub_sqrt ⟨hα_lo, hα_hi⟩).trans_le
    ((le_max_right _ _).trans
      (max_sq_div_two_one_sub_sqrt_le_denseDigraphAsymptoticRatio
        (alpha0_pos.trans hα_lo) hα_hi))

end DenseDigraphsSection41

/-! ### Section 5: Orientations of Very Dense Undirected Graphs -/

section DenseOrientedGraphsSection42

/-- At every vertex `v` of a finite oriented graph `G`, `G.outDegree v + G.inDegree v ≤ |V| - 1`. -/
theorem outDegree_add_inDegree_lt_card_of_isOriented {V : Type*} [Fintype V]
    {G : Digraph V} (hG : G.IsOriented) (v : V) :
    G.outDegree v + G.inDegree v ≤ Fintype.card V - 1 := by
  rw [G.outDegree_def, G.inDegree_def]
  have hdisj : Disjoint (G.outNeighborSet v) (G.inNeighborSet v) :=
    Set.disjoint_left.mpr fun _ hw1 hw2 ↦ hG hw1 hw2
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  calc (G.outNeighborSet v ∪ G.inNeighborSet v).ncard
      ≤ (Set.univ \ {v} : Set V).ncard := by
        refine Set.ncard_le_ncard (fun w hw ↦ ⟨Set.mem_univ w, fun heq ↦ ?_⟩) (Set.toFinite _)
        subst heq; exact hw.elim (hG.isLoopless w) (hG.isLoopless w)
    _ = (Set.univ : Set V).ncard - 1 := Set.ncard_sdiff_singleton_of_mem (Set.mem_univ v)
    _ = Fintype.card V - 1 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Every nonempty finite oriented graph satisfies `2 * G.minOutDegree ≤ Fintype.card V - 1`. -/
theorem two_mul_minOutDegree_lt_card_of_isOriented {V : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} (hG : G.IsOriented) :
    2 * G.minOutDegree ≤ Fintype.card V - 1 := by
  have hsum : Fintype.card V * (2 * G.minOutDegree) ≤
      Fintype.card V * (Fintype.card V - 1) := by
    calc Fintype.card V * (2 * G.minOutDegree)
        = (∑ _v : V, G.minOutDegree) + (∑ _v : V, G.minOutDegree) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
      _ ≤ (∑ v : V, G.outDegree v) + (∑ v : V, G.outDegree v) :=
          Nat.add_le_add (Finset.sum_le_sum fun v _ ↦ G.minOutDegree_le v)
            (Finset.sum_le_sum fun v _ ↦ G.minOutDegree_le v)
      _ = (∑ v : V, G.outDegree v) + (∑ v : V, G.inDegree v) := by
          rw [G.sum_outDegree_eq_sum_inDegree]
      _ = ∑ v : V, (G.outDegree v + G.inDegree v) := Finset.sum_add_distrib.symm
      _ ≤ ∑ _v : V, (Fintype.card V - 1) :=
          Finset.sum_le_sum fun v _ ↦ outDegree_add_inDegree_lt_card_of_isOriented hG v
      _ = Fintype.card V * (Fintype.card V - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact Nat.le_of_mul_le_mul_left hsum Fintype.card_pos

/-- Every nonempty finite oriented graph `G` with `α * |V| ≤ G.minOutDegree` satisfies
`α < 1 / 2`. -/
theorem lt_half_of_isOriented_real_le_minOutDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} (hG : G.IsOriented) {α : ℝ}
    (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ)) :
    α < 1 / 2 := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2min : 2 * G.minOutDegree ≤ Fintype.card V - 1 :=
    two_mul_minOutDegree_lt_card_of_isOriented hG
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  zify [h1] at h2min
  have h2r : 2 * (G.minOutDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by exact_mod_cast h2min
  nlinarith

/-- Every nonempty finite oriented graph `G` with `α * |V| ≤ G.minOutDegree` (`α < 1 / 2`)
contains a nonempty subdigraph `H : G.Subgraph` satisfying
`1 - α - Real.sqrt (3 - 8 * α + 4 * α ^ 2) ≤ H.minSemidegree / |V|` (exact for all `n`, with
zero `O(1/n)` loss). -/
theorem exists_subgraph_minSemidegree_ge_one_sub_alpha_sub_sqrt {V : Type*} [Fintype V]
    [Nonempty V] (G : Digraph V) (hG : G.IsOriented) {α : ℝ} (hα1 : α < 1 / 2)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ)) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      1 - α - Real.sqrt (3 - 8 * α + 4 * α ^ 2) ≤
        (H.minSemidegree : ℝ) / (Fintype.card V : ℝ) := by
  let n : ℕ := Fintype.card V
  let s : ℝ := Real.sqrt (3 - 8 * α + 4 * α ^ 2)
  let β : ℝ := 1 - α - s
  have hdisc_pos : 0 < 3 - 8 * α + 4 * α ^ 2 := by nlinarith
  by_cases hβ : β ≤ 0
  · refine ⟨⊤, Set.univ_nonempty, hβ.trans ?_⟩; positivity
  · push Not at hβ
    have hs_sq : s ^ 2 = 3 - 8 * α + 4 * α ^ 2 := Real.sq_sqrt hdisc_pos.le
    have hβ_lt_α : β < α := by
      have h12α : 0 < 1 - 2 * α := by linarith
      have hlt_s : 1 - 2 * α < s := Real.lt_sqrt_of_sq_lt (by nlinarith)
      dsimp [β]; linarith
    have h2min : 2 * G.minOutDegree ≤ n - 1 := two_mul_minOutDegree_lt_card_of_isOriented hG
    have hα_add1 : α * (n : ℝ) + 1 ≤ (1 - α) * (n : ℝ) := by
      have h1 : 1 ≤ n := Fintype.card_pos
      zify [h1] at h2min
      have h2r : 2 * (G.minOutDegree : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast h2min
      linarith
    have hin_ub : ∀ w : V, (G.inDegree w : ℝ) < (1 - α) * (n : ℝ) := by
      intro w
      have hsum_w := outDegree_add_inDegree_lt_card_of_isOriented hG w
      have h1 : 1 ≤ n := Fintype.card_pos
      zify [h1] at hsum_w
      have hsum_r : (G.outDegree w : ℝ) + (G.inDegree w : ℝ) ≤ (n : ℝ) - 1 := by
        exact_mod_cast hsum_w
      have hout_w : α * (n : ℝ) ≤ (G.outDegree w : ℝ) :=
        hdeg.trans (Nat.cast_le.mpr (G.minOutDegree_le w))
      linarith
    have hroot : (α - β) ^ 2 / 2 + β * (α - β) + (1 - (α - β)) * (1 - α) - α = 0 := by
      dsimp [β]
      have hcalc : (α - (1 - α - s)) ^ 2 / 2 + (1 - α - s) * (α - (1 - α - s)) +
          (1 - (α - (1 - α - s))) * (1 - α) - α = (3 - 8 * α + 4 * α ^ 2 - s ^ 2) / 2 := by ring
      rw [hcalc, hs_sq]; ring
    exact exists_subgraph_minSemidegree_ge_of_inDegree_ub G hG.isLoopless (by linarith) hdeg
      hα_add1 hin_ub hβ hβ_lt_α hroot

/-- Asymptotic lower bound for oriented graphs: for every `0 < α < 1 / 2`,
`max (α ^ 2 / 2) (1 - α - Real.sqrt (3 - 8 * α + 4 * α ^ 2)) ≤ orientedAsymptoticRatio α`. -/
theorem max_sq_div_two_one_sub_alpha_sub_sqrt_le_orientedAsymptoticRatio {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    max (α ^ 2 / 2) (1 - α - Real.sqrt (3 - 8 * α + 4 * α ^ 2)) ≤
      orientedAsymptoticRatio α := by
  rw [orientedAsymptoticRatio_def]
  refine Filter.le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop
      fun n ↦ orientedMinSemidegreeRatio_le_one n α) ?_
  filter_upwards [eventually_mul_ceil_lt 2 (by decide) hα0 (by push_cast; linarith),
    Filter.eventually_ge_atTop 1] with n hn hn1
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hS_ne : (maxNormalizedSemidegree ''
      {G : Digraph (Fin n) | G.IsOriented ∧ α * (n : ℝ) ≤ (G.minOutDegree : ℝ)}).Nonempty := by
    refine ⟨_, circulantDigraph n (Nat.ceil (α * (n : ℝ))),
      ⟨isOriented_circulantDigraph hn, ?_⟩, rfl⟩
    rw [minOutDegree_circulantDigraph (by omega)]
    exact Nat.le_ceil _
  rw [orientedMinSemidegreeRatio_def]
  refine le_csInf hS_ne ?_
  rintro _ ⟨G, ⟨hor, hdeg⟩, rfl⟩
  have hdeg' : α * (Fintype.card (Fin n) : ℝ) ≤ (G.minOutDegree : ℝ) := by
    simpa [Fintype.card_fin] using hdeg
  obtain ⟨H₁, -, hH₁⟩ :=
    exists_subgraph_minSemidegree_ge_half_sq_of_real_le G hor.isLoopless hα0 hdeg'
  obtain ⟨H₂, -, hH₂⟩ :=
    exists_subgraph_minSemidegree_ge_one_sub_alpha_sub_sqrt G hor hα1 hdeg'
  exact max_le
    (hH₁.trans (by simpa [Fintype.card_fin] using le_maxNormalizedSemidegree G H₁))
    (hH₂.trans (by simpa [Fintype.card_fin] using le_maxNormalizedSemidegree G H₂))

/-- The quartic polynomial `x^4 + 4x^3 - 16x^2 + 24x - 8` governing the dense oriented graph
threshold `α₁`. -/
def orgraphQuartic (x : ℝ) : ℝ :=
  x ^ 4 + 4 * x ^ 3 - 16 * x ^ 2 + 24 * x - 8

/-- Definitional unfolding of `orgraphQuartic`. -/
lemma orgraphQuartic_def (x : ℝ) :
    orgraphQuartic x = x ^ 4 + 4 * x ^ 3 - 16 * x ^ 2 + 24 * x - 8 := rfl

private lemma hasDerivAt_orgraphQuartic (x : ℝ) :
    HasDerivAt orgraphQuartic (4 * (x ^ 3 + 3 * x ^ 2 - 8 * x + 6)) x := by
  have h4 := hasDerivAt_pow 4 x
  have h3 := (hasDerivAt_pow 3 x).const_mul (4 : ℝ)
  have h2 := (hasDerivAt_pow 2 x).const_mul (16 : ℝ)
  have h1 := (hasDerivAt_id x).const_mul (24 : ℝ)
  have h0 := hasDerivAt_const x (8 : ℝ)
  have hcomb := (((h4.fun_add h3).fun_sub h2).fun_add h1).fun_sub h0
  have hf_eq : orgraphQuartic =
      fun i : ℝ ↦ i ^ 4 + 4 * i ^ 3 - 16 * i ^ 2 + 24 * id i - 8 := by
    ext t; simp [orgraphQuartic_def]
  have hder_eq : 4 * (x ^ 3 + 3 * x ^ 2 - 8 * x + 6) =
      ↑4 * x ^ (4 - 1) + 4 * (↑3 * x ^ (3 - 1)) - 16 * (↑2 * x ^ (2 - 1)) + 24 * 1 - 0 := by
    norm_num; ring
  rw [hf_eq, hder_eq]
  exact hcomb

private lemma strictMonoOn_orgraphQuartic : StrictMonoOn orgraphQuartic (Set.Ici (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ ↦ (hasDerivAt_orgraphQuartic x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hx0 : 0 ≤ x := interior_subset hx
  rw [(hasDerivAt_orgraphQuartic x).deriv,
    show x ^ 3 + 3 * x ^ 2 - 8 * x + 6 = (x - 1) ^ 2 * (x + 5) + (x + 1) by ring]
  have h1 : 0 ≤ (x - 1) ^ 2 * (x + 5) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- `orgraphQuartic` has a unique positive root `α₁ : ℝ`. -/
theorem existsUnique_pos_root_orgraphQuartic :
    ∃! α₁ : ℝ, 0 < α₁ ∧ orgraphQuartic α₁ = 0 := by
  have h0 : orgraphQuartic 0 = -8 := by rw [orgraphQuartic_def]; norm_num
  have hhi : 0 < orgraphQuartic 0.4528 := by rw [orgraphQuartic_def]; norm_num
  have hcont : ContinuousOn orgraphQuartic (Set.Icc (0 : ℝ) 0.4528) :=
    fun x _ ↦ (hasDerivAt_orgraphQuartic x).continuousAt.continuousWithinAt
  obtain ⟨α₁, hα₁_mem, hα₁_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 0.4528) hcont
    ⟨by linarith, hhi.le⟩
  have hα₁_pos : 0 < α₁ := lt_of_le_of_ne hα₁_mem.1 fun hz ↦ by
    rw [← hz, h0] at hα₁_eq; norm_num at hα₁_eq
  refine ⟨α₁, ⟨hα₁_pos, hα₁_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y α₁ with hlt | heq | hgt
  · linarith [strictMonoOn_orgraphQuartic hy_pos.le hα₁_pos.le hlt]
  · exact heq
  · linarith [strictMonoOn_orgraphQuartic hα₁_pos.le hy_pos.le hgt]

/-- The unique positive root `α₁` of `orgraphQuartic` satisfies `α₁ < 0.4528`. -/
theorem orgraphQuartic_root_lt {α₁ : ℝ} (hpos : 0 < α₁) (hroot : orgraphQuartic α₁ = 0) :
    α₁ < 0.4528 := by
  by_contra hge
  push Not at hge
  have h04528 : 0 < orgraphQuartic 0.4528 := by rw [orgraphQuartic_def]; norm_num
  rcases eq_or_lt_of_le hge with rfl | hlt
  · linarith
  · linarith [strictMonoOn_orgraphQuartic (by norm_num) hpos.le hlt]

/-- Strict separation above the positive root `α₁` of `orgraphQuartic`: for
`α ∈ Set.Ioo α₁ (1 / 2)`, `α ^ 2 / 2 < 1 - α - Real.sqrt (3 - 8 * α + 4 * α ^ 2)`. -/
theorem half_sq_lt_one_sub_alpha_sub_sqrt {α₁ α : ℝ} (hpos : 0 < α₁)
    (hroot : orgraphQuartic α₁ = 0) (hα : α ∈ Set.Ioo α₁ (1 / 2)) :
    α ^ 2 / 2 < 1 - α - Real.sqrt (3 - 8 * α + 4 * α ^ 2) := by
  have hα_pos : 0 < α := hpos.trans hα.1
  have hα_lt : α < 1 / 2 := hα.2
  have hrhs_pos : 0 < 1 - α - α ^ 2 / 2 := by nlinarith
  have hq_pos : 0 < orgraphQuartic α := by
    rw [← hroot]; exact strictMonoOn_orgraphQuartic hpos.le hα_pos.le hα.1
  rw [orgraphQuartic_def] at hq_pos
  have hlt : 3 - 8 * α + 4 * α ^ 2 < (1 - α - α ^ 2 / 2) ^ 2 := by linarith
  have hsqrt := (Real.sqrt_lt' hrhs_pos).mpr hlt
  linarith

/-- For `0.4528 ≤ α < 1 / 2`, `α ^ 2 / 2 < 1 - α - Real.sqrt (3 - 8 * α + 4 * α ^ 2)`. -/
theorem half_sq_lt_one_sub_alpha_sub_sqrt_of_le {α : ℝ} (hα_lo : 0.4528 ≤ α) (hα_hi : α < 1 / 2) :
    α ^ 2 / 2 < 1 - α - Real.sqrt (3 - 8 * α + 4 * α ^ 2) := by
  obtain ⟨α₁, ⟨hpos, hroot⟩, -⟩ := existsUnique_pos_root_orgraphQuartic
  exact half_sq_lt_one_sub_alpha_sub_sqrt hpos hroot
    ⟨(orgraphQuartic_root_lt hpos hroot).trans_le hα_lo, hα_hi⟩

/-- Finite-`n` strict improvement for oriented graphs: every nonempty finite oriented graph `G`
with `α * |V| ≤ G.minOutDegree` and `α₁ < α < 1 / 2` (where `α₁` is the unique positive root of
`orgraphQuartic`) has a nonempty subdigraph `H` with `α ^ 2 / 2 < H.minSemidegree / |V|`.
-/
theorem exists_subgraph_minSemidegree_gt_half_sq_of_isOriented_real_le {V : Type*} [Fintype V]
    [Nonempty V] (G : Digraph V) (hG : G.IsOriented) {α₁ α : ℝ} (hpos : 0 < α₁)
    (hroot : orgraphQuartic α₁ = 0) (hα_lo : α₁ < α) (hα_hi : α < 1 / 2)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ)) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      α ^ 2 / 2 < (H.minSemidegree : ℝ) / (Fintype.card V : ℝ) := by
  obtain ⟨H, hne, hbound⟩ :=
    exists_subgraph_minSemidegree_ge_one_sub_alpha_sub_sqrt G hG hα_hi hdeg
  exact ⟨H, hne, (half_sq_lt_one_sub_alpha_sub_sqrt hpos hroot ⟨hα_lo, hα_hi⟩).trans_le hbound⟩

/-- Specialization of `exists_subgraph_minSemidegree_gt_half_sq_of_isOriented_real_le` to
`0.4528 ≤ α < 1 / 2`. -/
theorem exists_subgraph_minSemidegree_gt_half_sq_of_isOriented_const_le {V : Type*} [Fintype V]
    [Nonempty V] (G : Digraph V) (hG : G.IsOriented) {α : ℝ} (hα_lo : 0.4528 ≤ α)
    (hα_hi : α < 1 / 2) (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ)) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      α ^ 2 / 2 < (H.minSemidegree : ℝ) / (Fintype.card V : ℝ) := by
  obtain ⟨α₁, ⟨hpos, hroot⟩, -⟩ := existsUnique_pos_root_orgraphQuartic
  exact exists_subgraph_minSemidegree_gt_half_sq_of_isOriented_real_le G hG hpos hroot
    ((orgraphQuartic_root_lt hpos hroot).trans_le hα_lo) hα_hi hdeg

/-- Strict asymptotic separation for oriented graphs: for `α ∈ (α₁, 1 / 2)`,
`α ^ 2 / 2 < orientedAsymptoticRatio α`. -/
theorem half_sq_lt_orientedAsymptoticRatio {α₁ α : ℝ} (hpos : 0 < α₁)
    (hroot : orgraphQuartic α₁ = 0) (hα_lo : α₁ < α) (hα_hi : α < 1 / 2) :
    α ^ 2 / 2 < orientedAsymptoticRatio α :=
  (half_sq_lt_one_sub_alpha_sub_sqrt hpos hroot ⟨hα_lo, hα_hi⟩).trans_le
    ((le_max_right _ _).trans
      (max_sq_div_two_one_sub_alpha_sub_sqrt_le_orientedAsymptoticRatio
        (hpos.trans hα_lo) hα_hi))

end DenseOrientedGraphsSection42

/-! ### Section 6: Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity and non-degeneracy witnesses on concrete `circulantDigraph` instances:
1. Loopless non-oriented witness `circulantDigraph 5 4` (`Fin 5`, `α = 4 / 5 ≥ 0.7832`),
   satisfying all dense-digraph lower and upper bounds (`4 / 5 > (4 / 5)^2 / 2`,
   `denseDigraphMinSemidegreeRatio 5 (4 / 5) ≤ 4 / 5`).
2. Oriented witness `circulantDigraph 11 5` (`Fin 11`, `α = 5 / 11 ∈ (0.4528, 1 / 2)`),
   satisfying all dense-oriented lower and upper bounds (`5 / 11 > (5 / 11)^2 / 2`,
   `orientedMinSemidegreeRatio 11 (5 / 11) ≤ 5 / 11`).
3. Negative oriented witness on `Fin 3` showing no oriented graph on `Fin 3` satisfies
   `1 / 2 * 3 ≤ minOutDegree`, alongside `circulantDigraph 3 1` (`minOutDegree = 1`). -/
theorem denseDigraphs_witness :
    (let G5 := circulantDigraph 5 4;
      G5.IsLoopless ∧ ¬ G5.IsOriented ∧ G5.minOutDegree = 4 ∧
      (4 / 5 : ℝ) * (Fintype.card (Fin 5) : ℝ) ≤ (G5.minOutDegree : ℝ) ∧
      (0.7832 : ℝ) ≤ 4 / 5 ∧ (4 / 5 : ℝ) < 1 ∧
      denseDigraphMinSemidegreeRatio 5 (4 / 5) ≤ 4 / 5 ∧
      ∃ H : G5.Subgraph, H.verts.Nonempty ∧
        (4 / 5 : ℝ) ^ 2 / 2 < (H.minSemidegree : ℝ) / (Fintype.card (Fin 5) : ℝ) ∧
        1 - Real.sqrt (3 - 4 * (4 / 5) + (4 / 5) ^ 2) ≤
          (H.minSemidegree : ℝ) / (Fintype.card (Fin 5) : ℝ)) ∧
    (let G11 := circulantDigraph 11 5;
      G11.IsOriented ∧ G11.minOutDegree = 5 ∧
      (5 / 11 : ℝ) * (Fintype.card (Fin 11) : ℝ) ≤ (G11.minOutDegree : ℝ) ∧
      (0.4528 : ℝ) ≤ 5 / 11 ∧ (5 / 11 : ℝ) < 1 / 2 ∧
      orientedMinSemidegreeRatio 11 (5 / 11) ≤ 5 / 11 ∧
      ∃ H : G11.Subgraph, H.verts.Nonempty ∧
        (5 / 11 : ℝ) ^ 2 / 2 < (H.minSemidegree : ℝ) / (Fintype.card (Fin 11) : ℝ) ∧
        1 - (5 / 11 : ℝ) - Real.sqrt (3 - 8 * (5 / 11) + 4 * (5 / 11) ^ 2) ≤
          (H.minSemidegree : ℝ) / (Fintype.card (Fin 11) : ℝ)) ∧
    ((∀ G : Digraph (Fin 3), G.IsOriented →
        ¬ ((1 / 2 : ℝ) * (Fintype.card (Fin 3) : ℝ) ≤ (G.minOutDegree : ℝ))) ∧
      ((circulantDigraph 3 1).IsOriented ∧ (circulantDigraph 3 1).minOutDegree = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hloop : (circulantDigraph 5 4).IsLoopless := isLoopless_circulantDigraph 5 4
    have hnot_or : ¬ (circulantDigraph 5 4).IsOriented := fun hor ↦
      hor (by simp [circulantDigraph_adj] : (circulantDigraph 5 4).Adj 0 1)
        (by simp [circulantDigraph_adj] : (circulantDigraph 5 4).Adj 1 0)
    have hmin : (circulantDigraph 5 4).minOutDegree = 4 :=
      minOutDegree_circulantDigraph (by decide)
    have hdeg : (4 / 5 : ℝ) * (Fintype.card (Fin 5) : ℝ) ≤
        ((circulantDigraph 5 4).minOutDegree : ℝ) := by rw [hmin, Fintype.card_fin]; norm_num
    have hratio : denseDigraphMinSemidegreeRatio 5 (4 / 5) ≤ 4 / 5 := by
      refine (denseDigraphMinSemidegreeRatio_le_of_isLoopless (Fintype.card_fin 5) hloop
        (by simpa [Fintype.card_fin] using hdeg)).trans_eq ?_
      rw [maxNormalizedSemidegree_circulantDigraph (by decide)]; norm_num
    obtain ⟨H, hHne, hHbound⟩ := exists_subgraph_minSemidegree_ge_one_sub_sqrt
      (circulantDigraph 5 4) hloop (by norm_num) hdeg
    exact ⟨hloop, hnot_or, hmin, hdeg, by norm_num, by norm_num, hratio, H, hHne,
      (half_sq_lt_one_sub_sqrt_of_le (by norm_num) (by norm_num)).trans_le hHbound, hHbound⟩
  · dsimp only
    have hor : (circulantDigraph 11 5).IsOriented := isOriented_circulantDigraph (by decide)
    have hmin : (circulantDigraph 11 5).minOutDegree = 5 :=
      minOutDegree_circulantDigraph (by decide)
    have hdeg : (5 / 11 : ℝ) * (Fintype.card (Fin 11) : ℝ) ≤
        ((circulantDigraph 11 5).minOutDegree : ℝ) := by rw [hmin, Fintype.card_fin]; norm_num
    have hratio : orientedMinSemidegreeRatio 11 (5 / 11) ≤ 5 / 11 := by
      refine (orientedMinSemidegreeRatio_le_of_isOriented (Fintype.card_fin 11) hor
        (by simpa [Fintype.card_fin] using hdeg)).trans_eq ?_
      rw [maxNormalizedSemidegree_circulantDigraph (by decide)]; norm_num
    obtain ⟨H, hHne, hHbound⟩ := exists_subgraph_minSemidegree_ge_one_sub_alpha_sub_sqrt
      (circulantDigraph 11 5) hor (by norm_num) hdeg
    exact ⟨hor, hmin, hdeg, by norm_num, by norm_num, hratio, H, hHne,
      (half_sq_lt_one_sub_alpha_sub_sqrt_of_le (by norm_num) (by norm_num)).trans_le hHbound,
      hHbound⟩
  · refine ⟨fun G hG hdeg ↦ ?_,
      isOriented_circulantDigraph (by decide), minOutDegree_circulantDigraph (by decide)⟩
    linarith [lt_half_of_isOriented_real_le_minOutDegree hG hdeg]

end Witnesses

end Papers.arxiv_2408_06015
