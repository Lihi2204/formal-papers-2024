# Accelerated Evaluation of Ollivier–Ricci Curvature Lower Bounds: Bridging Theory and Computation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Wonwoo Kang and Heehyun Park**, *"Accelerated Evaluation of Ollivier-Ricci Curvature Lower Bounds: Bridging Theory and Computation"*, `arXiv:2405.13302v1`.

## Formalization Notes

### 1. Sum-Range Discrepancy in Algorithm 1

- **Source location**: Wonwoo Kang and Heehyun Park, *"Accelerated Evaluation of Ollivier-Ricci Curvature Lower Bounds: Bridging Theory and Computation"*, `arXiv:2405.13302v1`, Section 4, Algorithm 1 (`main.tex`, lines 253–275, specifically line 260).
- **Note**: In Theorem 3 (`main.tex`, lines 234–235), the sums defining the upper bound on $W_1(\mu_x, \mu_y)$ are taken strictly over common neighbors $z$ satisfying $z \sim x$ and $z \sim y$:
  $$\sum_{z,\, z \sim x,\, z \sim y} \nu_x(z) \vee \nu_y(z) \quad \text{and} \quad \sum_{z,\, z \sim x,\, z \sim y} \nu_x(z) \wedge \nu_y(z).$$
  In Algorithm 1 (line 260), the pseudocode instead iterates `for all $v \in V$` over the entire vertex set $V$. When $x$ and $y$ have disjoint non-common neighbors carrying positive probability mass under $\nu_x$ and $\nu_y$, summing $\max(\nu_x(v), \nu_y(v))$ over all $v \in V$ inflates `maxSum` up to $2$, making $1 - \nu_x(y) - \nu_y(x) - \text{maxSum} \le 0$. The first conditional branch (lines 265–267) is then skipped, so Algorithm 1 outputs a value strictly smaller than $W_1(\mu_x, \mu_y)$ rather than an upper bound.
- **Formal counterexample (`Papers/arxiv_2405_13302/AlgorithmAndExamples.lean`)**:
  - Consider the connected 6-vertex tree `Papers.arxiv_2405_13302.treeSixGraph` consisting of an edge `0 — 1` with two leaves `{2, 3}` attached to `0` and two leaves `{4, 5}` attached to `1`, equipped with the uniform neighbor random walk `graphNeighborMeasure treeSixGraph`.
  - Both `0` and `1` have degree `3` and share no common neighbors (`C = ∅`), with $\alpha = 0$ and $\nu_0 = \mu_0$, $\nu_1 = \mu_1$.
  - `Papers.arxiv_2405_13302.verbatimAlgorithm1_treeSixGraph_eq` proves that summing over all $v \in V$ gives `maxSum = 2`, `minSum = 0`, and output `4 / 3`.
  - `Papers.arxiv_2405_13302.four_thirds_lt_wassersteinEDist_treeSixGraph` proves via Kantorovich–Rubinstein duality (`integral_sub_integral_le_wassersteinEDist_one_toReal`) that $W_1(\mu_0, \mu_1) \ge 5 / 3 > 4 / 3$, so verbatim Algorithm 1 fails to upper-bound $W_1(\mu_0, \mu_1)$.
- **Formal repair (`Papers/arxiv_2405_13302/AlgorithmAndExamples.lean`)**:
  - Restricting the loop in line 260 to the common-neighbor set $C = \{v \in X \mid d(x, v) = 1 \text{ and } d(y, v) = 1\}$ (`Papers.arxiv_2405_13302.repairedAlgorithm1`) matches Theorem 3 identically (`repairedAlgorithm1_eq_fastWassersteinBound`), satisfies $W_1(\mu_x, \mu_y) \le \text{repairedAlgorithm1}(C, \mu, x, y)$ (`wassersteinEDist_le_repairedAlgorithm1`), and evaluates to the exact Wasserstein distance `5 / 3` on `treeSixGraph` (`repairedAlgorithm1_treeSixGraph_eq`).

## Source & Attribution

- **Title**: Accelerated Evaluation of Ollivier-Ricci Curvature Lower Bounds: Bridging Theory and Computation
- **Authors**: Wonwoo Kang, Heehyun Park
- **E-print**: `arXiv:2405.13302v1` (<https://arxiv.org/abs/2405.13302>)
- **Original Copyright & License**: Copyright (c) 2024 the author(s), licensed under **CC BY 4.0** (<https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Adaptation Notice**: All Lean 4 files under `Papers/arxiv_2405_13302/` translate and formalize the mathematical definitions, statements, and proofs from `arXiv:2405.13302v1`. No endorsement by the original authors is implied.

## Scope

All formal results are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, defined across `Papers/arxiv_2405_13302/*.lean` inside `namespace Papers.arxiv_2405_13302`.

- **Covered**: All compiled mathematical definitions, propositions, theorems, corollaries, and algorithms in Sections 1–5 and Appendices A–B of `main.tex` (lines 1–665, stopping at `\end{document}`), including integer metric spaces, Kantorovich–Rubinstein duality on finitely supported discrete probability measures, general integer-metric Jost–Liu lower bounds, `α`-lazy curvature scaling, laziness-decomposed `O(n)` curvature bounds, unweighted and positive-edge-weighted graph specializations, Algorithm 1, and hypergraph random walks (`μ^{EN}`, `μ^{EE}`, `μ^{WE}`), aggregation functions (`AGG_A`, `AGG_B`, `AGG_M`), and fast hyperedge/node curvature lower bounds.
- **Not formalized**: Empirical runtime benchmarks and scatter/histogram evaluations on real-world and synthetic datasets in Section 6 and Appendix C (`main.tex`, lines 295–356 and 624–664).

## Section-to-Module Mapping

| Source Section / Label | Module | Key Lean Declarations (`Papers.arxiv_2405_13302.*`) |
|:--- |:--- |:--- |
| §2.2 | `Defs.lean` | `IsIntegerMetric`, `IntLattice`, `isIntegerMetric_withGraphDist`, `isIntegerMetric_intLattice`, `isIntegerMetric_hamming` |
| §2.3 | `Defs.lean` | `IsUnitBallSupported`, `IsFinitelySupported`, `localKernel`, `ollivierCurvature_localKernel_eq` |
| §2.3, Prop. 1 | `IntegerMetricBounds.lean` | `integral_sub_integral_le_wassersteinEDist_one_toReal`, `exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one_toReal`, `wassersteinEDist_one_toReal_eq_sSup_lipschitz` |
| §3.1, Thm. 1 & App. A.1 | `Defs.lean`, `IntegerMetricBounds.lean` | `jostLiuGeneralWassersteinBound`, `jostLiuGeneralCurvatureBound`, `wassersteinEDist_le_jostLiuGeneralBound`, `jostLiuGeneralBound_le_ollivierCurvature` |
| §3.2, Thm. 2 & Cor. 1 | `Defs.lean`, `IntegerMetricBounds.lean` | `lazyMeasure`, `wassersteinEDist_lazyMeasure_le`, `ollivierCurvature_lazyMeasure_ge` |
| §3.3, Thm. 3 | `Defs.lean`, `IntegerMetricBounds.lean` | `lazinessParam`, `nonLazyComponent`, `fastWassersteinBound`, `fastCurvatureBound`, `wassersteinEDist_le_fastWassersteinBound`, `fastCurvatureBound_le_ollivierCurvature` |
| App. A.2 (General non-lazy bound) | `IntegerMetricBounds.lean` | `wassersteinEDist_le_one_add_two_pos`, `neg_two_pos_le_ollivierCurvature` |
| App. A.3 (Unweighted & weighted graphs) | `GraphBounds.lean` | `graphNeighborMeasure`, `jostLiuDegreeCurvatureBound_le_ollivierRicci`, `weightedNeighborMeasure`, `wassersteinEDist_weightedNeighborMeasure_le`, `weightedGraphCurvatureBound_le_ollivierCurvature`, `lazyWeightedGraphCurvatureBound_le_ollivierCurvature` |
| §4, Alg. 1 | `AlgorithmAndExamples.lean` | `verbatimAlgorithm1`, `repairedAlgorithm1`, `repairedAlgorithm1_eq_fastWassersteinBound`, `wassersteinEDist_le_repairedAlgorithm1`, `treeSixGraph`, `four_thirds_lt_wassersteinEDist_treeSixGraph` |
| §5 & App. B | `HypergraphCurvature.lean` | `hyperPrimalGraph`, `equalNodesMeasure`, `equalEdgesMeasure`, `weightedEdgesMeasure`, `hyperAggA`, `hyperAggB`, `hyperAggM`, `le_hyperAggB_of_lipschitz`, `hyperEdgeCurvature`, `hyperNodeNeighborhoodCurvature`, `hyperNodeEdgeCurvature`, `hyperPairWasserstein_le_fastBound`, `hyperAggA_le_fastBound`, `fastHyperEdgeCurvatureA_le`, `fastHyperNodeNeighborhoodCurvature_le` |
