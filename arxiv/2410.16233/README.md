# Formalization of *Unique subgraphs are rare* (`arXiv:2410.16233`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Unique subgraphs are rare*
- **Author(s)**: Domagoj Bradač, Micha Christoph
- **Copyright**: Copyright © 2025 Domagoj Bradač, Micha Christoph (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.16233 (`arXiv:2410.16233v1`); DOI: https://doi.org/10.1090/proc/17303; *Proceedings of the American Mathematical Society* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

For two simple graphs $G$ and $H$, $G$ is a *unique subgraph* of $H$ ($G \subseteq^* H$) if $H$ contains exactly one subgraph isomorphic to $G$. For an $n$-vertex graph $H$, define
\[
  f(H):= \frac{\lvert \{G \mid G \subseteq^* H\} \rvert}{2^{\binom{n}{2}} / n!},
  \qquad
  f(n):= \max_{\lvert V(H) \rvert = n} f(H),
\]
where $G$ ranges over non-isomorphic graphs (equivalently, isomorphism classes of graphs on at most $n$ vertices). Answering Erdős's 1975 question (Problem #426) in the negative, Bradač and Christoph prove that $\lim_{n \to \infty} f(n) = 0$.

This formalization covers all definitions, theorems, lemmas, and claims in the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with no external axioms or open-conjecture hypotheses. All graph-theoretic and probabilistic objects are formalized directly on Mathlib's `SimpleGraph`, `SimpleGraph.Copy`, `SimpleGraph.Subgraph`, and `SimpleGraph.binomialRandom` (`G(Fin n, 1/2)`), together with reusable unlabeled-graph asymptotic and random-edge-process theory.

## Section-to-Module Mapping

| Paper Section / Result | Label | Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §1 Theorem 1.1 (Pólya; Wright) | `thm:polya` | `PaperLib.Combinatorics.SimpleGraph.UnlabeledAsymptotics` | `SimpleGraph.isEquivalent_unlabeledGraphCount`, `SimpleGraph.tendsto_unlabeledGraphCount_div` |
| §1 Unique subgraphs, $f(H)$, $f(n)$ | — | `Papers.arxiv_2410_16233.UniqueSubgraph` | `Papers.arxiv_2410_16233.HasUniqueSubgraph`, `Papers.arxiv_2410_16233.uniqueSubgraphCount`, `Papers.arxiv_2410_16233.uniqueSubgraphRatio`, `Papers.arxiv_2410_16233.maxUniqueSubgraphRatio` |
| §1 Theorem 1.2 (Main theorem) | `thm: main` | `Papers.arxiv_2410_16233.Main` | `Papers.arxiv_2410_16233.tendsto_maxUniqueSubgraphRatio`, `Papers.arxiv_2410_16233.not_exists_pos_forall_lt_maxUniqueSubgraphRatio`, `Papers.arxiv_2410_16233.tendsto_uniqueSubgraphRatio` |
| §2.1 Lemma 2.1 & Eq. (1) | `lem:can-look-at-random-graph`, `eq:almost-all-have-one-auto` | `Papers.arxiv_2410_16233.UniqueSubgraph`, `PaperLib.Combinatorics.SimpleGraph.UnlabeledAsymptotics` | `SimpleGraph.almostAllUnlabeled_isRigid`, `Papers.arxiv_2410_16233.tendsto_not_unlabeledIsRigid_div`, `Papers.arxiv_2410_16233.hasUniqueEmbedding_iff_hasUniqueSubgraph_and_isRigid`, `Papers.arxiv_2410_16233.exists_uniform_bound_uniqueSubgraphRatio_sub_binomialRandom`, `Papers.arxiv_2410_16233.tendsto_uniqueSubgraphRatio_sub_binomialRandom` |
| §2.2 Random graph process & anti-concentration | — | `PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeProcess` | `SimpleGraph.EdgeOrder`, `SimpleGraph.edgeOrderMeasure`, `SimpleGraph.edgeProcessGraph`, `SimpleGraph.cond_edgeOrderMeasure_real_edgeProcessGraph_le_of_isPrefixEvent`, `SimpleGraph.binomialRandom_half_real_edgeSet_ncard_eq_le_two_div` |
| §2.2 Lemma 2.2 (Reduction to very dense $H$) | `lem:constant-non-degree` | `Papers.arxiv_2410_16233.DenseReduction` | `Papers.arxiv_2410_16233.hasUniqueEmbedding_of_le_of_le`, `Papers.arxiv_2410_16233.exists_edge_lower_bound_of_binomialRandom_hasUniqueEmbedding_ge` |
| §2.3 Theorem 2.3 (Azuma / bounded differences) | `thm: azumas` | `Papers.arxiv_2410_16233.VeryDense` | `Papers.arxiv_2410_16233.azuma_lower_tail`, `Papers.arxiv_2410_16233.azuma_lower_tail_pi` |
| §2.3 Claim 2.5 (Neighborhood refinement) | `claim:set-T` | `Papers.arxiv_2410_16233.VeryDense` | `Papers.arxiv_2410_16233.exists_indep_subset_common_or_small` |
| §2.3 Lemma 2.4 (Very dense $H$) | `lem: linear is not it` | `Papers.arxiv_2410_16233.VeryDense` | `Papers.arxiv_2410_16233.HasUniqueEmbedding`, `Papers.arxiv_2410_16233.IsPiSwitch`, `Papers.arxiv_2410_16233.exists_uniform_bound_binomialRandom_hasUniqueEmbedding_of_dense`, `Papers.arxiv_2410_16233.tendsto_binomialRandom_hasUniqueEmbedding_of_dense` |
| Umbrella module | — | `Papers.arxiv_2410_16233` | Re-exports all paper modules and supporting graph-asymptotic and edge-process modules |

## Verification

To build and verify the formalization:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2410_16233'
```
