# Don't Be So Positive: Negative Step Sizes in Second-Order Methods

Lean 4 formalization of the mathematical definitions, convergence analysis, and generalized line-search algorithm in *Don't Be So Positive: Negative Step Sizes in Second-Order Methods* (`arXiv:2411.11224v1`) by Betty Shea and Mark Schmidt.

## Source & Attribution

- **Title**: *Don't Be So Positive: Negative Step Sizes in Second-Order Methods*
- **Author(s)**: Betty Shea, Mark Schmidt
- **Copyright**: Copyright © 2024 Betty Shea, Mark Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11224 (`arXiv:2411.11224v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate bounds, Proposition 1, and Algorithm 1 (`Wolfe±`) in the compiled TeX source (`negativeStepSize.tex`, `arXiv:2411.11224v1`) are formalized in real Hilbert spaces (and specialized to `EuclideanSpace ℝ (Fin n)`) and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical neural-network training plots and dataset tables (Section 4 and Appendix D) are experimental benchmarks outside the mathematical theorem scope.

## Module Map

- `Papers/arxiv_2411_11224.lean`: root module re-exporting all declarations in `Papers.arxiv_2411_11224`.
- `Papers/arxiv_2411_11224/Defs.lean`: descent and ascent direction predicates (`IsDescentDirection`, `IsAscentDirection`), cosine similarity (`cosineSimilarity`, `NotOrthogonalToGradient`), signed Armijo and Wolfe conditions (`SatisfiesSignedArmijo`, `SatisfiesDescentCurvature`, `SatisfiesAscentCurvature`, `SatisfiesSignedWolfe`), bridges to `Optimization.SatisfiesStrongWolfe`, and convergence predicates (`SatisfiesZoutendijk`, `TendstoGradientZero`, `IsGloballyConvergent`).
- `Papers/arxiv_2411_11224/Convergence.lean`: strict descent and sublevel-set invariance (`strictAnti_and_mem_sublevelSet_of_signedWolfe`), Appendix B ascent-step bounds (`ascent_grad_diff_inner_ge`, `ascent_grad_diff_inner_le`, `ascent_step_le`, `ascent_zoutendijk_step_le`), unified Zoutendijk step and partial-sum bounds (`signedWolfe_step_decrease`, `signedWolfe_partial_sum_le`), and Proposition 1 (`prop_global_convergence_zoutendijk`, `prop_global_convergence_tendsto`, `prop_global_convergence`, `prop_global_convergence_euclidean`).
- `Papers/arxiv_2411_11224/WolfePm.lean`: Algorithm 1 (`IsStandardWolfeOracle`, `wolfePmStep`, `wolfePmStep_satisfiesSignedWolfe`, `wolfePmStep_ne_zero`), existence of signed Wolfe step sizes along lines (`exists_satisfiesSignedWolfe_of_bddBelow`), end-to-end global convergence (`wolfePm_global_convergence`), and concrete `EuclideanSpace ℝ (Fin 2)` non-vacuity witnesses (`ascent_step_witness_euclidean2`, `signedWolfe_trajectory_witness_euclidean2`).
