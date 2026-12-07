# Hierarchical Clustering via Local Search (`arXiv:2405.15983`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes all mathematical definitions, facts, observations, lemmas, and theorems in
Hossein Jowhari's paper *"Hierarchical Clustering via Local Search"* (`arXiv:2405.15983`) in
Lean 4 (`v4.36.0`). All results are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Hierarchical Clustering via Local Search*
- **Author(s)**: Hossein Jowhari
- **Copyright**: Copyright © 2024 Hossein Jowhari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15983 (`arXiv:2405.15983v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Dependencies

All declarations live in `namespace Papers.arxiv_2405_15983` and are re-exported by
[`Papers/arxiv_2405_15983.lean`](Papers/arxiv_2405_15983/). Beyond `Mathlib`, the algorithmic
complexity statements reuse:

- `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `TimeM.ret`, `TimeM.time`, `TimeM.tick`) for explicit
  step-counted preprocessing, query, and update algorithms in Section 5.
- `CslibFrontier.Foundations.Analysis.Asymptotics.CostBound` (`Cslib.CostIsBigO`) for the
  asymptotic `O(n log n)` bound of Lemma 7 and the `O(n²)` / `O(n)` bounds of Section 5.

### Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2405_15983.Defs` | Unordered full binary trees (`UnorderedBTree`), HC trees (`HCTree`), Dasgupta cost, Moseley–Wang revenue, Fact 2, interchange operations, local optimality, and Observation 3. |
| `Papers.arxiv_2405_15983.LocalOptRevenue` | Revenue-increase recurrence (`revIncrease`), Lemma 5, and the Main Theorem (`1/3`-approximation of Moseley–Wang revenue by locally optimal trees). |
| `Papers.arxiv_2405_15983.AverageLink` | Agglomerative average link clustering (`IsAverageLinkTree`), existence, Lemma 6 (average link trees are locally optimal), and Fact 1. |
| `Papers.arxiv_2405_15983.InterchangeDistance` | Interchange distance metric (`interchangeDist`, `MetricSpace (HCTree n)`), explicit and asymptotic `O(n log n)` diameter bounds (Lemma 7), and Dasgupta's complete unweighted graph corollary. |
| `Papers.arxiv_2405_15983.IndexedTree` | Array-indexed binary tree representation (`IndexedTree`), representation existence, and `O(1)` pointer updates for interchanges. |
| `Papers.arxiv_2405_15983.DataStructure` | `O(n²)` bottom-up height-level DP preprocessing (`buildDS`), `O(n)` greedy interchange query (`queryBestInterchange`), `O(n)` incremental update (`updateDS`), and the combined Section 5 Lemma. |
| `Papers.arxiv_2405_15983.Examples` | Unconditional non-degenerate 5-leaf witnesses modeled on Figure 1 exercising both positive and negative instances of all main predicates and operations. |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2405_15983.*`) |
| :--- | :--- |
| Definition 1 (`main.tex:180-181`, HC tree of order `n`) | `UnorderedBTree`, `HCTree` |
| Dasgupta cost & merge form (`def:dasgupta`, `main.tex:146-150`, `main.tex:397-402`) | `dasguptaCost`, `mergeCost`, `treeMergeCost`, `dasguptaCost_eq_treeMergeCost` |
| Moseley–Wang revenue & merge form (`def:MW`, `main.tex:154-158`, `eq:mergerev`, `main.tex:403-408`) | `mwRevenue`, `mergeRev`, `treeMergeRev`, `mwRevenue_eq_treeMergeRev`, `mwRevenue_le_optimal_upper_bound` |
| Fact 1 (`fact:MWavglink`, `main.tex:164-168`) | `averageLink_mwRevenue_ge` |
| Definition 2 (`def:locallyoptimal`, `main.tex:318-321`) | `InterchangeStep`, `HCInterchange`, `IsProfitableInterchange`, `isProfitableInterchange_iff_cost_lt`, `IsLocallyOptimal` |
| Fact 2 (`fact:revcost`, `main.tex:369-374`) | `dasguptaCost_add_mwRevenue` |
| Observation 3 (`obs:locallyoptimal`, `main.tex:378-383`) | `LocalEdgeCondition`, `isLocallyOptimal_iff` |
| Main Theorem (`main.tex:415-417`, `eqn:thm`, `main.tex:423`) | `two_mul_treeMergeRev_add_two_mul_pairWeight_ge_cost`, `locallyOptimal_mwRevenue_ge` |
| Lemma 5 (`lem:revup`, `main.tex:450-453`) | `revIncrease`, `revIncrease_lower_bound` |
| Lemma 6 (`lem:AL`, `main.tex:579-582`) | `avgSim`, `IsAverageLinkTree`, `exists_averageLinkTree`, `averageLink_isLocallyOptimal` |
| Definition 3 (`def:idist`, `main.tex:604-609`) | `InterchangeSteps`, `interchangeDist`, `instMetricSpaceHCTree` |
| Lemma 7 (`lem:interchange`, `main.tex:611-614`) | `interchangeSteps_bound`, `interchangeDist_le`, `interchangeDist_isBigO` |
| Dasgupta complete unweighted graph corollary (`main.tex:616`) | `const_weight_isLocallyOptimal`, `const_weight_all_optimal` |
| Section 5 Lemma (`main.tex:835-841`) | `GreedyDS`, `ValidDS`, `buildDS`, `queryBestInterchange`, `updateDS`, `buildDS_time_isBigO`, `spaceUsage_isBigO`, `queryBestInterchange_time_isBigO`, `updateDS_time_isBigO`, `local_search_data_structure` |

## Modeling Choices

- **Unordered HC trees:** Full binary trees with unordered children (`main.tex:180`) are modeled as
  the quotient `UnorderedBTree α` of `OrderedBTree α` by child-swap equivalence (`UnorderedEquiv`),
  with `HCTree n` carrying the unique-leaf bijection with `Fin n`.
- **Similarity weights:** Symmetry `∀ i j, w i j = w j i` alone suffices for Fact 2, Observation 3,
  Lemma 5, the Main Theorem, Lemma 6, Fact 1, and the Section 5 Lemma, strictly generalizing
  nonnegative symmetric weights `w : [n] × [n] → ℝ≥0`. Nonnegativity `∀ i j, 0 ≤ w i j` is assumed
  where required (the global upper bound `mwRevenue_le_optimal_upper_bound`).
- **Average link tie-breaking:** `IsAverageLinkTree` is defined relationally so any choice of
  maximum-average-similarity pair at each step is admitted; `exists_averageLinkTree` proves every
  order `n ≥ 1` admits at least one such tree.
- **Section 5 complexity model:** `buildDS`, `queryBestInterchange`, and `updateDS` run inside
  `Cslib.Algorithms.Lean.TimeM ℕ`, charging explicit step counts for every table read/write and
  pointer update, with bottom-up height-level DP over `H_r × (H_0 ∪ … ∪ H_r)` and symmetric table
  updates for `(x, u)` and `(u, x)`.
