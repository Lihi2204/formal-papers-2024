# Efficient Pooling Designs and Screening Performance in Group Testing for Two-Type Defectives (`arXiv:2405.09455v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, two-type Belief Propagation message-passing algorithm, combinatorial separability and disjunctness theorems, and 3-dimensional finite affine geometry $\mathrm{AG}(3, q)$ pooling design construction from Hiroyasu Matsushima, Yusuke Tajima, Xiao-Nan Lu, and Masakazu Jimbo (`arXiv:2405.09455v1`).

## Formalization Notes

1. **Marginal posterior summand count (`COMPSAC_eng_202407.tex:197`, Section II)**
   - **Preprint statement**: Following `\label{eq: 73}` (`lines 188-197`), the text states that evaluating the marginal posterior probability $\Pr(X_j^A = a, X_j^B = b \mid \mathbf{s}^A, \mathbf{s}^B, \mathbf{s}^{AB})$ by summing over $(\mathbf{x}_{-j}^A, \mathbf{x}_{-j}^B)$ *"involves $2^{n-2}$ sums, and when $n$ is large, the computational complexity is $O(2^n)$."*
   - **Mathematical correction**: For $n = |C| \ge 1$ items with $(X_j^A, X_j^B) = (a, b)$ fixed, each of $\mathbf{x}_{-j}^A$ and $\mathbf{x}_{-j}^B$ ranges independently over $\{0, 1\}^{n-1}$, so the index set has cardinality $2^{n-1} \cdot 2^{n-1} = 4^{n-1}$ (and $4^n$ across all four pairs $(a, b) \in \{0, 1\}^2$), rather than $2^{n-2}$.
   - **Formalization & counterexample**: Proved in `Papers/arxiv_2405_09455/PosteriorModel.lean` as `card_marginalPosterior_configs_eq_four_pow`, with an explicit witness at $n = 2$ (`4 ^ (2 - 1) = 4 ≠ 1 = 2 ^ (2 - 2)`) in `counterexample_marginalPosterior_sum_count_two`.

## Source & Attribution

- **Title**: *Efficient pooling designs and screening performance in group testing for two type defectives*
- **Author(s)**: Hiroyasu Matsushima, Yusuke Tajima, Xiao-Nan Lu, Masakazu Jimbo
- **Copyright**: Copyright © 2024 Hiroyasu Matsushima, Yusuke Tajima, Xiao-Nan Lu, Masakazu Jimbo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09455 (`arXiv:2405.09455v1`); arXiv stat.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All results are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- The formalization covers the mathematical content of Sections II–V (`COMPSAC_eng_202407.tex`) and the exact $\mathrm{AG}(3, 7)$ design parameter instantiation in Section VI; Monte Carlo simulation benchmarks in Section VI (`Table I`) are empirical numerical experiments outside the theorem scope.

## Module Map

- [`Papers/arxiv_2405_09455.lean`](Papers/arxiv_2405_09455/): root module re-exporting all submodules.
- [`Papers/arxiv_2405_09455/PosteriorModel.lean`](Papers/arxiv_2405_09455/PosteriorModel.lean): Section II two-type pooling system (`TwoTypePoolingSystem`), noiseless Boolean OR pool outcomes (`poolOutcomeA`, `poolOutcomeB`, `poolOutcomeAB`), noisy binary channel sensitivity and specificity (`BinaryChannelParams`, `channelLikelihood`, `jointObservationLikelihood`), exact Bayes marginal posterior formula (`marginalPosterior_eq_sum_bayes`), independent Bernoulli prior mass function (`bernoulliPriorPMF`, `bernoulliMarginalPosterior_eq`), and the exact $4^{n-1}$ configuration count (`card_marginalPosterior_configs_eq_four_pow`).
- [`Papers/arxiv_2405_09455/BeliefPropagation.lean`](Papers/arxiv_2405_09455/BeliefPropagation.lean): Section III bipartite factor graph (`TwoTypePoolingSystem.bipartiteGraph`, `TwoTypePoolingSystem.incidentPools`) and Steps 1–5 of the two-type Belief Propagation algorithm (`bpInitQ`, `bpComputeR`, `bpNormR`, `bpComputeQ`, `bpNormQ`, `bpStep`, `bpIterate`, `bpStopCond`, `bpMarginalQ`, `bpNormMarginalQ`), exact check-node marginal expectation identities (`bpComputeR_A_eq_expectation`, `bpComputeR_B_eq_expectation`, `bpComputeR_AB_eq_expectation`), positivity and probability normalization invariants across all iterations (`bpIterate_pos_and_sum_one`, `bpNormMarginalQ_isPosProbMsg`), isolated-item exactness (`bpNormMarginalQ_of_isolated`), and exactness on single-pool factor graphs (`bpNormMarginalQ_singlePoolAB_eq_exactMarginalPosterior`).
- [`Papers/arxiv_2405_09455/PoolingDesign.lean`](Papers/arxiv_2405_09455/PoolingDesign.lean): Section IV binary incidence matrix representation, item supports (`itemSupport`), noiseless union-of-supports outcome (`noiselessOutcome`), $\bar{d}$-separability (`IsBarSeparable`), $d$-disjunctness (`IsDisjunct`) bridged to `Finset.IsCoverFree` (`isDisjunct_iff_isCoverFree`), unique noiseless defective identification (`unique_identification_of_isBarSeparable`, `IsDisjunct.isBarSeparable`), vertical block stacking (`stackMatrices`), $(2, \bar{d})$-separability (`IsTwoTypeSeparable`), and exact two-type noiseless defective identification across $M_A, M_B, M_{AB}$ (`unique_twoType_identification_of_isTwoTypeSeparable_union_le`, `unique_twoType_identification_of_isTwoTypeSeparable`).
- [`Papers/arxiv_2405_09455/AffineGeometryDesign.lean`](Papers/arxiv_2405_09455/AffineGeometryDesign.lean): Section V unique collinearity condition (`UniqueCollinearity`), shortest bipartite cycle length `4` (`four_le_cycle_length_matrixLeviGraph`), equivalence with `Configuration.PartialLinear` (`uniqueCollinearity_iff_partialLinear`) and $C_4$-freeness of `Configuration.leviGraph` (`uniqueCollinearity_iff_no_fourCycle`), the $\mathrm{AG}(3, q)$ parallel-plane and transversal-line `AffineSubspace` construction (`AG3Point`, `AG3TransversalLine`, `ag3PlaneSubspace`, `ag3TransversalLineSubspace`, `ag3PlaneMatrix`, `ag3StackedMatrix`), row/column weight and overlap bounds, $(|K|-1)$-disjunctness (`isDisjunct_ag3StackedMatrix`), two-type $(2, \bar{k})$-separability (`isTwoTypeSeparable_ag3Design`, `unique_twoType_identification_ag3Design_union_le`, `unique_twoType_identification_ag3Design`), combined-graph $4$-cycles when $M_A = M_B$ (`exists_fourCycle_combined_ag3Design`), and the concrete $q = 7$ (`ZMod 7`) design parameter witnesses (`ag3Design_zmodSeven_instantiation`, `ag3Design_zmodSeven_allSixDesigns`).
