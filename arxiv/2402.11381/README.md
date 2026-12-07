# Paired $(n-1)$-to-$(n-1)$ Disjoint Path Covers in Bipartite Transposition-Like Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, lemma, proposition, and theorem in
`arXiv:2402.11381v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no `sorry`s and no extra axioms or megatheorems.

## Formalization Notes

- **Explicit non-vacuity hypotheses in Proposition 1.1(a)–(c)**: In the source preprint,
  Proposition 1.1 implicitly assumes that the graph $G$ is large enough to admit disjoint
  $k$-subsets $S, T \subseteq V(G)$ (respectively, $k$-subsets $S \subseteq V_1$ and
  $T \subseteq V_2$). In Lean, without these cardinality bounds, the $k$-PDPC hypothesis holds
  vacuously on small graphs (for instance, an edgeless graph on $2$ vertices when $k \ge 2$) while
  the conclusion for smaller $\ell \le k$ fails. Accordingly, `proposition_differentk_a` and
  `proposition_differentk_b` state `2 * k ≤ Nat.card V` explicitly, and `proposition_differentk_c`
  states `k ≤ V₁.ncard` explicitly (together with equitability `V₁.ncard = V₂.ncard`).

## Source & Attribution

- **Title**: *Paired $(n-1)$-to-$(n-1)$ disjoint path covers in bipartite transposition-like graphs*
- **Author(s)**: Anna Coleman, Gabrielle Fischberg, Charles Gong, Joshua Harrington, Tony W. H. Wong
- **Copyright**: Copyright © 2024 Anna Coleman, Gabrielle Fischberg, Charles Gong, Joshua Harrington, Tony W. H. Wong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.11381v1 (`arXiv:2402.11381v1`); DOI: https://doi.org/10.1016/j.dam.2025.07.038; Discrete Applied Mathematics 376 (2025), 449-461
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions and results from Sections 1 and 2 of `main.tex`
(the arXiv preprint `arXiv:2402.11381v1`) are formalized unconditionally under standard Lean axioms.
All paper declarations live in `namespace Papers.arxiv_2402_11381` and are stated directly on
canonical `SimpleGraph` carriers (`SimpleGraph.IsFullBipartition`,
`SimpleGraph.IsEquitableBipartition`, `SimpleGraph.HasPairedPathCover`,
`SimpleGraph.IsPairedPathCoverable`, `SimpleGraph.IsBalancedPairedPathCoverableWith`,
`SimpleGraph.IsBipartitePairedPathCoverableWith`, `SimpleGraph.IsHamiltonianConnected`,
`SimpleGraph.IsHamiltonianLaceable`, `SimpleGraph.mulCayley`) from `Mathlib` and
`PaperLib.Combinatorics.SimpleGraph.PairedPathCover.{Defs,Basic}`. In Proposition 1.1(a)–(c),
the paper's tacit non-vacuity assumption that disjoint $k$-subsets exist is stated explicitly via
`2 * k ≤ Nat.card V` (resp. `k ≤ V₁.ncard`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 1 — Paired $k$-to-$k$ DPC, balanced DPC, Hamiltonian-connected / laceable | `PaperLib/Combinatorics/SimpleGraph/PairedPathCover/Defs.lean` | `SimpleGraph.HasPairedPathCover`, `SimpleGraph.IsPairedPathCoverable`, `SimpleGraph.IsBalancedPairedPathCoverableWith`, `SimpleGraph.IsBipartitePairedPathCoverableWith`, `SimpleGraph.IsHamiltonianConnected`, `SimpleGraph.IsHamiltonianLaceable` |
| Sec. 1 — Proposition 1.1(a)–(c) (descent from $k$ to $\ell \le k$) | `PaperLib/Combinatorics/SimpleGraph/PairedPathCover/Basic.lean`, `Papers/arxiv_2402_11381/MainTheorem.lean` | `proposition_differentk_a`, `proposition_differentk_b`, `proposition_differentk_c` |
| Sec. 1 — Cayley transposition graphs $\Gamma(S_n, \mathcal{T}_n)$ | `Papers/arxiv_2402_11381/Cayley.lean` | `transpositionGraph`, `isBipartiteWith_transpositionGraph`, `transpositionLayer`, `transpositionLayerIso` |
| Sec. 1 — Definition 1.2 (graph weld) | `Papers/arxiv_2402_11381/Weld.lean` | `IsWeld`, `IsWeld.layerIndex`, `IsWeld.layerNeighbor`, `isWeld_transpositionGraph` |
| Sec. 1 — Definition 1.3 (transposition-like graphs) & Lemma 1.4 (equitability) | `Papers/arxiv_2402_11381/TranspositionLike.lean` | `IsTranspositionLike`, `IsEvenOrUnitTranspositionLike`, `IsTranspositionLike.isEquitableBipartition`, `isEvenOrUnitTranspositionLike_transpositionGraph` |
| Sec. 2 — Lemma 2.1 (extending a $k$-PDPC across empty weld layers) | `Papers/arxiv_2402_11381/LayerExtension.lean` | `IsWeld.hasPairedPathCover_of_induce_biUnion`, `IsWeld.hasPairedPathCover_of_layer_walks` |
| Sec. 2 — Path gluing, interior splitting, and greedy cross-layer matching | `Papers/arxiv_2402_11381/PathSplicing.lean` | `glue2`, `glue3`, `glue4`, `split_path_at_two_opp_color`, `split_path_at_black_interior`, `split_path_at_white_interior`, `exists_cross_layer_matching` |
| Sec. 2 — Proposition 1.6 (inductive step, Cases 1–6) | `Papers/arxiv_2402_11381/InductionCase1.lean`, `Papers/arxiv_2402_11381/InductionCases23.lean`, `Papers/arxiv_2402_11381/InductionCase4.lean`, `Papers/arxiv_2402_11381/InductionCase5.lean`, `Papers/arxiv_2402_11381/InductionCase6.lean`, `Papers/arxiv_2402_11381/InductionStep.lean` | `induction_case1`–`induction_case6`, `layerWeight_six_cases`, `proposition_inductionDPC` |
| Sec. 2 — Theorem 1.5 parts (a), (b), (c) (base ranks 2, 3, 4) | `Papers/arxiv_2402_11381/BaseRanks23.lean`, `Papers/arxiv_2402_11381/BaseRank4.lean`, `Papers/arxiv_2402_11381/MainTheorem.lean` | `evenOrUnitTranspositionLike_rank_two_hamiltonianLaceable`, `evenOrUnitTranspositionLike_rank_three_bipartitePairedPathCoverable`, `rank_four_weld_bipartitePairedPathCoverable`, `evenOrUnitTranspositionLike_rank_four_small` |
| Sec. 1 & 2 — Theorem 1.5, shifted restatement, & $\Gamma(S_n, \mathcal{T}_n)$ corollary | `Papers/arxiv_2402_11381/MainTheorem.lean` | `theorem_transpositionDPC`, `theorem_transpositionDPC_succ`, `transpositionGraph_bipartitePairedPathCoverable`, `transpositionGraph_main_witnesses` |
