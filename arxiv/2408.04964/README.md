# Searching in Euclidean Spaces with Predictions (`arXiv:2408.04964v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Searching in Euclidean Spaces with Predictions** by Sergio Cabello and Panos Giannopoulos (`arXiv:2408.04964v2`), covering every compiled lemma, proposition, theorem, and corollary unconditionally under standard Lean axioms with zero `sorry`.

## Source & Attribution

- **Title**: *Searching in Euclidean Spaces with Predictions*
- **Author(s)**: Sergio Cabello, Panos Giannopoulos
- **Copyright**: Copyright © Sergio Cabello and Panos Giannopoulos
- **Source**: https://arxiv.org/abs/2408.04964 (`arXiv:2408.04964v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2408_04964` across concrete leaf modules under `Papers/arxiv_2408_04964/`.

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2408_04964/Defs.lean` | Core carriers: `sphericalShell`, `IsCPrediction`, `IsOpenCPrediction`, `IsCPredictionFamily`, `IsPrediction`, `IsEpsNet`, `pathLength` (`eVariationOn`), `SearchStrategy` (with online prefix causality), `SearchStrategy.IsCompetitive`, `SearchStrategy.IsUnknownCCompetitive` |
| `Papers/arxiv_2408_04964/Prelims.lean` | Section 2 preliminaries: Lemma `le:continuous`, Lemma `lem:dense`, uniform-grid polygonal paths, and dyadic infinite path concatenation |
| `Papers/arxiv_2408_04964/Observations.lean` | Section 3 observations: Lemma `lem:bound`, Proposition `pro:flexibility`, Lemma `lem:Lipschitz`, and the `c = 1` Proposition |
| `Papers/arxiv_2408_04964/OneStep.lean` | Section 4 one-step subroutine: Lemma `lem:onestep` (`2 * (5 * c)^d * f(p)`), causal list-search and dyadic concatenation combinators, and boustrophedon snake-order grid traversal |
| `Papers/arxiv_2408_04964/UpperBound.lean` | Section 4 competitive search algorithms: Theorem `thm:knownc` (`4 * 5^d * (c*)^(d + 1)`) and Theorem `thm:unknownc` (`6 * 10^d * (c*)^(d + 1)` and `(10 * c*)^(d + 1)`) |
| `Papers/arxiv_2408_04964/LowerBound.lean` | Section 5 lower bounds: Lemma `lem:TSP` (infinite ball cover + finite packing variant), Equation `eq:lambda`, Lemma `lem:valid`, Theorem `thm:lower`, Corollaries `col:bound` and `col:bound2`, and concrete 2D non-vacuity witness `nonvacuity_witness_dim2` |

## Main Results Correspondence

| Paper Claim (`arXiv:2408.04964v2`) | Lean Declaration (`Papers.arxiv_2408_04964.*`) | Module |
| --- | --- | --- |
| Lemma 1 (`le:continuous`, `main.tex:364-371` in v1) | `path_endpoint_eq_of_eventually_closedBall` | `Prelims.lean` |
| Lemma 2 (`lem:dense`, `main.tex:388-393` in v1) | `exists_epsNet_closedBall_tight`, `exists_epsNet_closedBall` | `Prelims.lean` |
| Lemma 3 (`lem:bound`, `main.tex:481-486` in v1) | `pathLength_eq_top_of_closedBall_subset_range` | `Observations.lean` |
| Proposition 1 (`pro:flexibility`, `main.tex:518-528` in v1) | `exists_open_cPrediction_extension` | `Observations.lean` |
| Lemma 4 (`lem:Lipschitz`, `main.tex:681-694` in v1) | `inferredPrediction`, `inferredPrediction_lipschitz_and_cPrediction` | `Observations.lean` |
| Proposition 2 (Case `c = 1`, `main.tex:768-771` in v1) | `exists_searchStrategy_one_competitive` | `Observations.lean` |
| Lemma 5 (`lem:onestep`, `main.tex:800-813` in v2) | `oneStepPath`, `oneStepPath_causal`, `oneStep_search` | `OneStep.lean` |
| Theorem 1 (`thm:knownc`, `main.tex:875-882` in v2) | `exists_searchStrategy_known_c` | `UpperBound.lean` |
| Theorem 2 (`thm:unknownc`, `main.tex:917-923` in v2) | `exists_searchStrategy_unknown_c`, `exists_searchStrategy_unknown_c_ten_pow` | `UpperBound.lean` |
| Lemma 6 (`lem:TSP`, `main.tex:1096-1107` in v2) | `tsp_congruent_balls_lower_bound`, `tsp_finite_balls_lower_bound` | `LowerBound.lean` |
| Equation `eq:lambda`, Lemma 7 (`lem:valid`, `main.tex:1190-1225` in v1) | `lowerPred`, `lowerPred_isCPrediction`, `lowerPred_eq_outside_balls` | `LowerBound.lean` |
| Theorem 3 (`thm:lower`, `main.tex:1241-1246` in v2) | `exists_lower_bound_family` | `LowerBound.lean` |
| Corollary 1 (`col:bound`, `main.tex:1299-1304` in v2) | `competitive_ratio_lower_bound` | `LowerBound.lean` |
| Corollary 2 (`col:bound2`, `main.tex:1324-1329` in v2) | `competitive_ratio_lower_bound_ge_four` | `LowerBound.lean` |

## Formalization Notes

- **Revision alignment (`arXiv:2408.04964v2`)**: This formalization establishes the sharper bounds of the revised full version (`arXiv:2408.04964v2`). Relative to the earlier v1 preprint snapshot staged in `.source/main.tex`, `v2` replaces `(3 * r / ε)^d` with `(1 + 2 * r / ε)^d ≤ (5 * c)^d` in `lem:onestep` (`2 * (5 * c)^d * f(p)`), fixes the geometric-series indexing in `thm:knownc` to obtain `4 * 5^d * (c*)^(d + 1)`, sharpens `thm:unknownc` to `6 * 10^d * (c*)^(d + 1)` (and `(10 * c*)^(d + 1)`), strengthens `lem:TSP` to the full ball-cover bound `((1 / (2 * δ) - 1)^d - 1) * δ * √(π / d)` (while `tsp_finite_balls_lower_bound` also preserves the finite pairwise interior-disjoint ball packing bound), and extends `thm:lower` and `col:bound` to all `c > 2` over `B(0, 1/2 - 1/c)` with `((c - 2) / 2)^d * (1 / c) * min(√(π / d), 1)` and `((c - 2) / 2)^(d - 1) * min(√(π / d), 1)` (plus `col:bound2` giving `(c / 4)^(d - 1) * min(√(π / d), 1)` for `c ≥ 4`).
- **Positivity and boundary guards**: `tsp_congruent_balls_lower_bound` states explicit `0 < δ` and `δ ≤ 1 / 2` hypotheses so `1 / (2 * δ)` avoids Lean's `0`-division totalization and `1 / 2 - δ ≥ 0`. In `exists_searchStrategy_one_competitive`, `exists_searchStrategy_known_c`, and `exists_searchStrategy_unknown_c`, the `d = 0` case (`ℝ^0` is a singleton) is handled explicitly via the constant origin path.

## Upstream Libraries Reused

- **Mathlib**: `EuclideanSpace ℝ (Fin d)` (`PiLp`), `eVariationOn` (`Mathlib.Topology.EMetricSpace.BoundedVariation`), exact Euclidean ball volumes (`EuclideanSpace.volume_closedBall`, `EuclideanSpace.volume_ball`), Haar/isometry measure preservation (`LinearIsometryEquiv.measurePreserving`, `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`, `MeasureTheory.volume_preserving_piFinSuccAbove`), orthonormal basis extension (`Orthonormal.exists_orthonormalBasis_extension_of_card_eq`), and log-convexity of the Gamma function (`Real.convexOn_log_Gamma`).
- **TauCeti**: `MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons` (`TauCeti.MeasureTheory.Constructions.Pi`).
- **CslibFrontier**: Volumetric packing bound `Cslib.Metric.card_le_of_separated_closedBall` (`CslibFrontier.Foundations.Analysis.Normed.CoveringNumber`).
