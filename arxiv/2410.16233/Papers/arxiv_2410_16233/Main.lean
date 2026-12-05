module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domagoj Bradač, Micha Christoph, "Unique
   subgraphs are rare", arXiv:2410.16233, https://arxiv.org/abs/2410.16233, DOI:
   https://doi.org/10.1090/proc/17303. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16233.DenseReduction
public import Papers.arxiv_2410_16233.UniqueSubgraph
public import Papers.arxiv_2410_16233.VeryDense

import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Main Theorem: Unique Subgraphs Are Rare

This module combines the three main steps of Bradač and Christoph (*Unique subgraphs are rare*,
`arXiv:2410.16233`) to prove Theorem 1.2:
\[
  \lim_{n \to \infty} f(n) = 0,
\]
where $f(n) = \max_{|V(H)| = n} f(H)$ (`Papers.arxiv_2410_16233.maxUniqueSubgraphRatio n`) is the
maximum over all $n$-vertex simple graphs $H$ of the number of non-isomorphic unique subgraphs of
$H$ divided by $2^{\binom{n}{2}} / n!$.

As a direct corollary, we also record the negative answer to Erdős's 1975 question (Problem #426):
there is no $\delta > 0$ such that $f(n) > \delta$ for all $n$.

## Main declarations

* `Papers.arxiv_2410_16233.tendsto_maxUniqueSubgraphRatio`: Theorem 1.2,
  `Filter.Tendsto Papers.arxiv_2410_16233.maxUniqueSubgraphRatio Filter.atTop (nhds 0)`.
* `Papers.arxiv_2410_16233.not_exists_pos_forall_lt_maxUniqueSubgraphRatio`: negative resolution
  of Erdős's question (`¬ ∃ δ > 0, ∀ n, δ < Papers.arxiv_2410_16233.maxUniqueSubgraphRatio n`).
* `Papers.arxiv_2410_16233.tendsto_uniqueSubgraphRatio`: for every sequence of graphs `H n` on
  `Fin n`, `Filter.Tendsto (fun n ↦ Papers.arxiv_2410_16233.uniqueSubgraphRatio (H n))
  Filter.atTop (nhds 0)`.

## Source correspondence

`main.tex` (`arXiv:2410.16233`):
* `\label{thm: main}` (Theorem 1.2, proof in Section 2, lines 389–393):
  `Papers.arxiv_2410_16233.tendsto_maxUniqueSubgraphRatio`,
  `Papers.arxiv_2410_16233.not_exists_pos_forall_lt_maxUniqueSubgraphRatio`,
  `Papers.arxiv_2410_16233.tendsto_uniqueSubgraphRatio`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_16233

open Filter SimpleGraph
open scoped Topology

/-- **Unique subgraphs are rare**: `f(n) = max_{|V(H)| = n} f(H) → 0` as `n → ∞`, where `f(H)` is
the number of non-isomorphic unique subgraphs of `H` divided by `2 ^ n.choose 2 / n!`. -/
theorem tendsto_maxUniqueSubgraphRatio :
    Tendsto maxUniqueSubgraphRatio atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N₁, hN₁⟩ :=
    exists_uniform_bound_uniqueSubgraphRatio_sub_binomialRandom (ε := δ / 2) (by linarith)
  obtain ⟨C, _, hC⟩ := exists_edge_lower_bound_of_binomialRandom_hasUniqueEmbedding_ge hδ
  obtain ⟨N₂, hN₂⟩ :=
    exists_uniform_bound_binomialRandom_hasUniqueEmbedding_of_dense C (ε := δ / 2) (by linarith)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (maxUniqueSubgraphRatio_nonneg n)]
  by_contra hge
  push Not at hge
  obtain ⟨H, hH⟩ := exists_uniqueSubgraphRatio_eq_maxUniqueSubgraphRatio n
  have hHf : δ ≤ uniqueSubgraphRatio H := hH.symm ▸ hge
  have hdiff := hN₁ n (le_trans (le_max_left N₁ N₂) hn) H
  have hprob_ge :
      δ / 2 ≤
        (G(Fin n, (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))).real
          {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H} := by
    have hsub := (abs_lt.mp hdiff).2
    linarith
  have hdense : (n.choose 2 : ℝ) - C * (n : ℝ) ≤ (H.edgeSet.ncard : ℝ) :=
    hC n H hprob_ge
  have hprob_lt := hN₂ n (le_trans (le_max_right N₁ N₂) hn) H hdense
  linarith

/-- Negative answer to Erdős's 1975 question: there exists no `δ > 0` such that
`f(n) > δ` for all `n : ℕ`. -/
theorem not_exists_pos_forall_lt_maxUniqueSubgraphRatio :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ < maxUniqueSubgraphRatio n := by
  rintro ⟨δ, hδ, hlt⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp tendsto_maxUniqueSubgraphRatio) δ hδ
  have hbound := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (maxUniqueSubgraphRatio_nonneg N)] at hbound
  linarith [hlt N]

/-- For every sequence of `n`-vertex simple graphs `H n`, the normalized unique-subgraph ratio
`f(H n)` tends to `0` as `n → ∞`. -/
theorem tendsto_uniqueSubgraphRatio (H : ∀ n : ℕ, SimpleGraph (Fin n)) :
    Tendsto (fun n : ℕ ↦ uniqueSubgraphRatio (H n)) atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ uniqueSubgraphRatio_nonneg (H n))
    (fun n ↦ uniqueSubgraphRatio_le_maxUniqueSubgraphRatio (H n))
    tendsto_maxUniqueSubgraphRatio

end Papers.arxiv_2410_16233
