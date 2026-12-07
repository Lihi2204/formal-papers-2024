# Insights into Weighted Sum Sampling Approaches for Multi-Criteria Decision Making Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, lemmas, combinatorial identities,
probabilistic concentration properties, normalisation bounds, and worked examples of Aled Williams
and Yilun Cai (`arXiv:2410.03931`).

## Formalization Notes

None.

All mathematical definitions, theorem and lemma statements, proofs, combinatorial formulas,
normalisation inequalities, and worked numerical examples in the compiled source of Aled Williams
and Yilun Cai, *Insights into Weighted Sum Sampling Approaches for Multi-Criteria Decision Making
Problems* (`arXiv:2410.03931`, 2025) hold as stated under standard mathematical conventions.

## Source & Attribution

- **Title**: *Insights into Weighted Sum Sampling Approaches for Multi-Criteria Decision Making Problems*
- **Author(s)**: Aled Williams, Yilun Cai
- **Copyright**: Copyright © 2025 Aled Williams, Yilun Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03931 (`arXiv:2410.03931v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper-specific declarations live in `namespace Papers.arxiv_2410_03931`.
- **Coverage**: Formalizes every mathematical definition, theorem, lemma, bound, and worked example in Sections 1 and 3 of `arXiv:2410.03931`:
  - Section 1: Multi-criteria decision making (MCDM) problems with linear and convex objectives, Pareto efficiency and nondominated points (Definition 1.1), weak Pareto efficiency and weakly nondominated points (Definition 1.2), Pareto and weak Pareto frontier inclusions, weighted-sum scalarisation (WSM), sufficiency of simplex weights, and convex WSM completeness (Theorem 1), alongside a convex polyhedral continuum witness and a non-convex sharpness witness.
  - Section 2 (qualitative literature survey) and Section 4 (qualitative conclusions and stakeholder summary) contain narrative prose rather than mathematical statements.
  - Section 3: All five weight-selection approaches for both bi-objective ($p = 2$, Section 3.1) and multi-objective ($p \ge 3$, Section 3.2) problems — (1) uniform increment grids, nested-loop candidate pruning with upper bound $(d + 1)^{p - 1}$, exact stars-and-bars count $\binom{d + p - 1}{p - 1}$, and Example 2 ($p = 3, d = 2$); (2) random sampling and the Dirichlet distribution on the standard simplex with multivariate Beta normalising constant, simplex chart Lebesgue integral $1$, uniform $\boldsymbol{\alpha} = (1, \ldots, 1)$ specialisation, and symmetric concentration regimes ($\alpha_i > 1$ vs. $\alpha_i < 1$); (3) Latin hypercube sampling (LHS) sample/pair counts for even and odd $d$ and distinct-subinterval sum positivity; (4) structured Latin hypercube sampling (SLHS) interval pairing ($a_1 + b_2 = a_2 + b_1 = 1$), Lemma 2 post-normalisation interval invariance, even- and odd-$d$ SLHS guarantees, Example 1 ($p = 2, d = 4$), $p \ge 3$ post-normalisation non-invariance counterexamples, and sharp midpoint-sum deviation bounds $1 - (\delta + p / (2d)) \le \sum_{k=1}^p \lambda_k \le 1 + (\delta + p / (2d))$; and (5) structured adaptive Euclidean $\ell_2$-gap subdivision and redundancy termination criteria, together with end-to-end WSM efficiency theorems.
  - Figures 1 and 2 are empirical normal Q-Q diagnostic plots illustrating finite-sample LHS behaviour; the deterministic structural properties of LHS and SLHS motivating that comparison are proved in `StructuredSampling.lean`, while the mathematical objects depicted in Figures 3, 4, and 5 (binomial growth, unit simplex vertices/convex hull, and symmetric Dirichlet concentration) are proved in `UniformAndDirichlet.lean`.

## Section-to-Module Mapping

| Paper Section | Mathematical Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §1.1–1.2 | Linear MCDM problem, Pareto & weak Pareto efficiency, nondominated & weakly nondominated sets, frontier inclusions | `Papers/arxiv_2410_03931/Scalarisation.lean` | `linearObj`, `linearObjImage`, `IsLinearEfficient`, `IsNondominatedPoint`, `IsLinearWeaklyEfficient`, `IsWeaklyNondominatedPoint`, `paretoSet_linearObj_subset_weakParetoSet`, `paretoFront_linearObj_subset_weakParetoFront` |
| §1.3 | Weighted-sum scalarisation (WSM), simplex sufficiency, convex WSM completeness (Theorem 1), polyhedral & non-convex witnesses | `Papers/arxiv_2410_03931/Scalarisation.lean` | `linearWeightedSum`, `isWeaklyEfficient_of_isMinOn_stdSimplexSet`, `exists_stdSimplexSet_isMinOn_weightedObj_of_isEfficient`, `exists_stdSimplexSet_isMinOn_linearWeightedSum_of_isLinearEfficient`, `exists_convex_linear_mcdm_continuum_witness`, `not_isMinOn_linearWeightedSum_nonconvexFeasibleSet` |
| §3.1–3.2 (Approach 1) | Uniform subinterval partition of $[0, 1]$, bi-objective & $p$-objective uniform grids, nested-loop $(d + 1)^{p - 1}$ bound, stars-and-bars $\binom{d + p - 1}{p - 1}$ count, Example 2 | `Papers/arxiv_2410_03931/UniformAndDirichlet.lean` | `uniformSubinterval`, `iUnion_uniformSubinterval`, `biUniformWeight`, `card_biUniformWeightFinset`, `uniformWeightGrid`, `nestedLoopCandidate`, `card_uniformWeightGrid_le_pow`, `card_uniformWeightGrid`, `uniformWeightGridSet_three_two` |
| §3.1–3.2 (Approach 2) | Bi-objective complement, simplex vertices, multivariate Beta function, Dirichlet simplex density, chart integral $1$, uniform & symmetric concentration | `Papers/arxiv_2410_03931/UniformAndDirichlet.lean` | `biComplementWeight`, `convexHull_range_single_eq_stdSimplexSet`, `multivariateBeta`, `dirichletSimplexDensity`, `dirichletSimplexDensity_dirichletChart_eq_dirichletChartPDFReal`, `integral_dirichletChartPDFReal_eq_one`, `dirichletSimplexDensity_ones`, `integral_norm_sub_sq_symmetric_dirichletMeasure`, `dirichletSimplexDensity_le_barycenter_of_one_lt`, `dirichletSimplexDensity_barycenter_le_of_lt_one` |
| §3.1–3.2 (Approaches 3–4) | Weight normalisation, LHS counts, SLHS interval pairing, Lemma 2 post-normalisation invariance, even/odd-$d$ SLHS, Example 1, $p \ge 3$ counterexamples & $1 \pm (\delta + p / (2d))$ bounds | `Papers/arxiv_2410_03931/StructuredSampling.lean` | `normaliseWeights`, `normalisePair`, `lhsPairCount`, `IsSLHSPaired`, `post_normalise_mem_Icc`, `slhs_even_pair_mem_uniformSubinterval`, `slhs_odd_middle_mem_uniformSubinterval`, `exampleOnePair1_properties`, `exists_slhs_four_zero_delta_not_mem_uniformSubinterval`, `sum_mem_Icc_of_isMidpointSumClose_width_inv`, `abs_normaliseWeights_sub_le_of_isMidpointSumClose_width_inv` |
| §3.1–3.2 (Approach 5 & Synthesis) | Adaptive Euclidean $\ell_2$-gap subdivision, redundancy termination, $d$-ary width $1 / d^r$, and end-to-end WSM efficiency across all sampling methods | `Papers/arxiv_2410_03931/StructuredSampling.lean` | `ShouldSubdivide`, `ShouldTerminate`, `adaptiveSubintervalWidth`, `isLinearWeaklyEfficient_of_mem_uniformWeightGrid`, `ae_dirichletMeasure_isLinearEfficient`, `isLinearWeaklyEfficient_slhs_even_pair`, `isLinearWeaklyEfficient_slhs_multi` |
