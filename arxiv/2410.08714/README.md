# A Simple yet Exact Analysis of the MultiQueue (`arXiv:2410.08714`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization of *A Simple yet Exact Analysis of the MultiQueue* by Stefan Walzer and Marvin Williams (`arXiv:2410.08714`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. All declarations live in `namespace Papers.arxiv_2410_08714` and are exported through [`Papers/arxiv_2410_08714.lean`](Papers/arxiv_2410_08714/).

## Source & Attribution

- **Title**: *A Simple yet Exact Analysis of the MultiQueue*
- **Author(s)**: Stefan Walzer, Marvin Williams
- **Copyright**: Copyright © 2024 Stefan Walzer, Marvin Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08714 (`arXiv:2410.08714v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2410_08714/Defs.lean) | Discrete state space `State n`, CDF `cdf`, condition `(☆)` (`SatisfiesStar`), stationary product-geometric law `stationaryMeasure`, Markov kernel `multiQueueKernel`, `ranksOfState`, and `stationaryRankErrorMeasure`. |
| [`Stationary.lean`](Papers/arxiv_2410_08714/Stationary.lean) | `obs_shifting_geometric`, `lem_geom_probability`, and `thm_stationary` (`lem:stationary`). |
| [`Ergodicity.lean`](Papers/arxiv_2410_08714/Ergodicity.lean) | Irreducibility, aperiodicity, uniqueness of `stationaryMeasure`, and total-variation convergence of `multiQueueKernel^[s]`. |
| [`JumpDecomposition.lean`](Papers/arxiv_2410_08714/JumpDecomposition.lean) | Explicit jump-weight expansion of `multiQueueStepFrom`. |
| [`ConcreteModel.lean`](Papers/arxiv_2410_08714/ConcreteModel.lean) | Concrete random-partition `σ`-MultiQueue (`initAssignMeasure`, `choiceSeqMeasure`, `multiQueueMeasure`, `topRank`, `rankError`, `gapState`). |
| [`CylinderInvariant.lean`](Papers/arxiv_2410_08714/CylinderInvariant.lean) | Revealed-state cylinder-set invariant under random queue assignment. |
| [`ConcreteCoupling.lean`](Papers/arxiv_2410_08714/ConcreteCoupling.lean) | Exact distributional coupling between the concrete `σ`-MultiQueue and the Markov chain `multiQueueKernel`. |
| [`MainTheorems.lean`](Papers/arxiv_2410_08714/MainTheorems.lean) | `thm_main` (`thm:main`) and `cor_expected_rank_error` (`cor:expected-rank-error`). |
| [`CMultiQueue.lean`](Papers/arxiv_2410_08714/CMultiQueue.lean) | `bestOfCPMF`, `lem_best_of_c_satisfies_star` (`lem:best-of-c-satisfies-☆`), and all four parts of `thm_expected_rank_error` (`thm:expected-rank-error`). |
| [`RankErrorConcentration.lean`](Papers/arxiv_2410_08714/RankErrorConcentration.lean) | Self-contained proof of Janson's Theorem 2.1 (`janson_geometric_sum_tail`) and `thm_rank_error_concentration` (`cor:rank-error-concentration`). |
| [`CanKicking.lean`](Papers/arxiv_2410_08714/CanKicking.lean) | The can-kicking observation (`obs_can_kicking`) and order-statistic exponential spacing lemmas. |
| [`EJP.lean`](Papers/arxiv_2410_08714/EJP.lean) | Exponential-Jump Process `(EJP)` definitions, translation invariance (`ejpGapsOfPositions_ejpStepPositions`), billiard-ball equivalence (`billiardState_eq_ejpGapStep`), and volume-preserving change of variables (`measurePreserving_invMapLt`). |
| [`EJPBranch.lean`](Papers/arxiv_2410_08714/EJPBranch.lean) | Branchwise Lebesgue density identity (`intensity_branch_eq`) for transitional states of `(EJP)`. |
| [`EJPStationary.lean`](Papers/arxiv_2410_08714/EJPStationary.lean) | `lem_intensity` (`lem:intensity`) and `thm_ejp_stationary` (`thm:ejp-stationary`). |
| [`EJPLimits.lean`](Papers/arxiv_2410_08714/EJPLimits.lean) | `lem_non_convergence` (`lem:non-convergence`), `cor_logistic` (`cor:logistic`), and `cor_logistic_inv`. |
| [`Witnesses.lean`](Papers/arxiv_2410_08714/Witnesses.lean) | Unconditional non-degenerate (`n ≥ 2`) joint-hypothesis witnesses for both `(☆)` and `¬(☆)` regimes. |

## Paper-to-Lean Result Mapping

All 13 compiled theorem-like claims in `main.tex` (plus the inverse logistic profile remark at line 789) are formalized under `namespace Papers.arxiv_2410_08714`:

| Source result (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem `thm:main` (L196) | `thm_main` | `MainTheorems.lean` |
| Corollary `cor:expected-rank-error` (L206) | `cor_expected_rank_error` | `MainTheorems.lean` |
| Theorem `thm:expected-rank-error` (L223) | `thm_expected_rank_error_two`, `thm_expected_rank_error_one_add`, `thm_expected_rank_error_integral_bounds`, `thm_expected_rank_error_crude_bounds` | `CMultiQueue.lean` |
| Theorem `thm:ejp-stationary` (L266) | `thm_ejp_stationary` | `EJPStationary.lean` |
| Theorem `lem:stationary` (L335) | `thm_stationary` | `Stationary.lean` |
| Observation `obs:shifting-geometric` (L346) | `obs_shifting_geometric` | `Stationary.lean` |
| Lemma `lem:geom-probability` (L358) | `lem_geom_probability` | `Stationary.lean` |
| Lemma `lem:best-of-c-satisfies-☆` (L443) | `lem_best_of_c_satisfies_star` | `CMultiQueue.lean` |
| Theorem `cor:rank-error-concentration` (L533) | `thm_rank_error_concentration` | `RankErrorConcentration.lean` |
| Observation (Can Kicking, L615) | `obs_can_kicking` | `CanKicking.lean` |
| Lemma `lem:intensity` (L684) | `lem_intensity` | `EJPStationary.lean` |
| Lemma `lem:non-convergence` (L752) | `lem_non_convergence` | `EJPLimits.lean` |
| Corollary `cor:logistic` (L785) & inverse remark (L789) | `cor_logistic`, `cor_logistic_inv` | `EJPLimits.lean` |
