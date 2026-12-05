# Searching in Euclidean Spaces with Predictions (`arXiv:2408.04964`)

Lean 4 (`v4.36.0`) formalization of **Searching in Euclidean Spaces with Predictions** by Sergio Cabello and Panos Giannopoulos (`arXiv:2408.04964`), covering every compiled lemma, proposition, theorem, and corollary unconditionally under standard Lean axioms with zero `sorry`.

## Source & Attribution

- **Title**: *Searching in Euclidean Spaces with Predictions*
- **Author(s)**: Sergio Cabello, Panos Giannopoulos
- **Copyright**: \Copyright{Sergio Cabello and Panos Giannopoulos}
- **Source**: https://arxiv.org/abs/2408.04964 (`arXiv:2408.04964`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2408_04964` and are re-exported by `Papers/arxiv_2408_04964.lean`.

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2408_04964.lean` | Root re-export umbrella for the package |
| `Papers/arxiv_2408_04964/Defs.lean` | Core carriers: `sphericalShell`, `IsCPrediction`, `IsOpenCPrediction`, `IsCPredictionFamily`, `IsPrediction`, `IsEpsNet`, `pathLength` (`eVariationOn`), `SearchStrategy` (with online prefix causality), `SearchStrategy.IsCompetitive`, `SearchStrategy.IsUnknownCCompetitive` |
| `Papers/arxiv_2408_04964/Prelims.lean` | Section 2 preliminaries: Lemma `le:continuous`, Lemma `lem:dense`, uniform-grid polygonal paths, and dyadic infinite path concatenation |
| `Papers/arxiv_2408_04964/Observations.lean` | Section 3 observations: Lemma `lem:bound`, Proposition `pro:flexibility`, Lemma `lem:Lipschitz`, and the `c = 1` Proposition |
| `Papers/arxiv_2408_04964/OneStep.lean` | Section 4 one-step subroutine: Lemma `lem:onestep`, causal list-search and dyadic concatenation combinators, and boustrophedon snake-order grid traversal for `d = 1, 2, 3` |
| `Papers/arxiv_2408_04964/UpperBound.lean` | Section 4 competitive search algorithms: Theorem `thm:knownc` and Theorem `thm:unknownc` |
| `Papers/arxiv_2408_04964/LowerBound.lean` | Section 5 lower bounds: Lemma `lem:TSP`, Equation `eq:lambda`, Lemma `lem:valid`, Theorem `thm:lower`, Corollary `col:bound`, and concrete 2D non-vacuity witness `nonvacuity_witness_dim2` |

## Main Results Correspondence

| Paper Claim (`main.tex`) | Lean Declaration (`Papers.arxiv_2408_04964.*`) | Module |
| --- | --- | --- |
| Lemma `le:continuous` (`main.tex:364-371`) | `path_endpoint_eq_of_eventually_closedBall` | `Prelims.lean` |
| Lemma `lem:dense` (`main.tex:388-393`) | `exists_epsNet_closedBall_tight`, `exists_epsNet_closedBall` | `Prelims.lean` |
| Lemma `lem:bound` (`main.tex:481-486`) | `pathLength_eq_top_of_closedBall_subset_range` | `Observations.lean` |
| Proposition `pro:flexibility` (`main.tex:518-528`) | `exists_open_cPrediction_extension` | `Observations.lean` |
| Lemma `lem:Lipschitz` (`main.tex:681-694`) | `inferredPrediction`, `inferredPrediction_lipschitz_and_cPrediction` | `Observations.lean` |
| Proposition (Case `c = 1`, `main.tex:768-771`) | `exists_searchStrategy_one_competitive` | `Observations.lean` |
| Lemma `lem:onestep` (`main.tex:825-845`) | `oneStepPath`, `oneStep_search` | `OneStep.lean` |
| Theorem `thm:knownc` (`main.tex:904-911`) | `exists_searchStrategy_known_c` | `UpperBound.lean` |
| Theorem `thm:unknownc` (`main.tex:942-948`) | `exists_searchStrategy_unknown_c` | `UpperBound.lean` |
| Lemma `lem:TSP` (`main.tex:1120-1126`) | `tsp_congruent_balls_lower_bound` | `LowerBound.lean` |
| Equation `eq:lambda`, Lemma `lem:valid` (`main.tex:1190-1225`) | `lowerPred`, `lowerPred_isCPrediction`, `lowerPred_eq_outside_balls` | `LowerBound.lean` |
| Theorem `thm:lower` (`main.tex:1274-1279`) | `exists_lower_bound_family` | `LowerBound.lean` |
| Corollary `col:bound` (`main.tex:1343-1348`) | `competitive_ratio_lower_bound` | `LowerBound.lean` |

## Upstream Libraries Reused

- **Mathlib**: `EuclideanSpace ℝ (Fin d)` (`PiLp`), `eVariationOn` (`Mathlib.Topology.EMetricSpace.BoundedVariation`), exact Euclidean ball volumes (`EuclideanSpace.volume_closedBall`, `EuclideanSpace.volume_ball`), Haar/isometry measure preservation (`LinearIsometryEquiv.measurePreserving`, `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`, `MeasureTheory.volume_preserving_piFinSuccAbove`), orthonormal basis extension (`Orthonormal.exists_orthonormalBasis_extension_of_card_eq`), and log-convexity of the Gamma function (`Real.convexOn_log_Gamma`).
- **TauCeti**: `MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons` (`TauCeti.MeasureTheory.Constructions.Pi`).
- **CslibFrontier**: Volumetric packing bound `Cslib.Metric.card_le_of_separated_closedBall` (`CslibFrontier.Foundations.Analysis.Normed.CoveringNumber`).
