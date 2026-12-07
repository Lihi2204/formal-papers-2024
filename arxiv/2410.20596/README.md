# Practical Bayesian Algorithm Execution via Posterior Sampling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in *Practical Bayesian Algorithm Execution via Posterior Sampling* (`arXiv:2410.20596v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Practical Bayesian Algorithm Execution via Posterior Sampling*
- **Author(s)**: Chu Xin Cheng, Raul Astudillo, Thomas Desautels, Yisong Yue
- **Copyright**: Copyright © 2024 Chu Xin Cheng, Raul Astudillo, Thomas Desautels, Yisong Yue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20596 (`arXiv:2410.20596v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All definitions and proofs live inside `namespace Papers.arxiv_2410_20596` and are proved under standard Lean axioms:

- [`Papers/arxiv_2410_20596/Defs.lean`](Papers/arxiv_2410_20596/Defs.lean):
  - **Complement-independence (`def:local`)**: `IsComplementIndependent`, `isComplementIndependent_iff`, and canonical BAX target sets (`superlevelSet`, `argmaxSet` with finite complement-independence and an infinite counterexample on `ℕ`, and `topRankSet`).
  - **Metrics & DiscoBAX (`sec:experiments`, `exp:level_set`, `eq:discobax`)**: `f1Score` (bounds and characterization of `f1Score = 1`), Jaccard distance bridge to `Finset.jaccardDist`, and monotonicity and `TauCeti.IsSubmodular` for `discobaxObjective`.
  - **Gaussian differential entropy equivalence (`sec:algo`)**: `diffEntropy_gaussianReal_le_iff` and `diffEntropy_gaussianReal_postStd_le_iff` showing differential-entropy ordering of univariate Gaussian posteriors coincides with variance/standard-deviation ordering.
  - **Sequential & batch PS-BAX models (`alg:ps`, `app:eig`, `eq:eigmc`, `app:complexity`, `app:batch`)**: `dataFiltration`, `histFiltration`, `oracleFiltration`, `condProb`, `postMean`, `postVar`, `postStd`, `IsPSBAXExecution`, `IsBatchPSBAXExecution`, `eigApprox`, `psBaxComplexity`, `infoBaxComplexity`, and `psBaxComplexity_le_infoBaxComplexity`.
- [`Papers/arxiv_2410_20596/Consistency.lean`](Papers/arxiv_2410_20596/Consistency.lean):
  - **Martingale variance convergence**: `ae_tendsto_condVar_iSup` and `ae_tendsto_condExp_of_condVar_tendsto_zero` (Bect et al., 2019, Proposition 2.9) plus empirical noise averaging (`ae_tendsto_postVar_postStd_postMean_of_frequently_eq`).
  - **Asymptotic support set (`lemma1`)**: `dataFiltrationInf`, `limitSupportSet`, `limitRestrictedFunc`, and `lemma1_limitSupportSet` proving `ℱ_∞`-measurability of `S_∞` and of `f` restricted to `S_∞` (up to a `P`-null set), together with `a.s.` vanishing of `postStd` and consistency of `postMean` on `S_∞`.
  - **Consistency (`thm:consist`, `cor:consist`)**: `psBax_posterior_consistent` (via conditional-distribution disintegration `condDistrib`) and `exists_psBax_map_estimator` / `psBax_map_estimator_consistent`.
- [`Papers/arxiv_2410_20596/Counterexamples.lean`](Papers/arxiv_2410_20596/Counterexamples.lean):
  - **Inconsistency counterexample (`thm:notconsist`, `Appendix D.2`)**: `ThreePointDomain` (`{-1, 0, 1}`), `inconsistentTarget`, `not_isComplementIndependent_inconsistentTarget`, `isPSBAXExecution_threePoint`, `psBax_threePoint_inconsistent_of_exec`, `psBax_threePoint_inconsistent`, and `psBax_exists_inconsistent_instance` (establishing posterior inconsistency universally over all valid `IsPSBAXExecution` executions on the three-point instance).
- [`Papers/arxiv_2410_20596/Witnesses.lean`](Papers/arxiv_2410_20596/Witnesses.lean):
  - **Non-degenerate sequential GP witness**: `exists_nondegenerate_psBax_superlevelSet_witness`, constructing a full-rank `N(0, 1)^2` Gaussian process superlevel-set PS-BAX instance realizing every subset of `Fin 2` with probability `1 / 4`.
- [`Papers/arxiv_2410_20596/BatchWitness.lean`](Papers/arxiv_2410_20596/BatchWitness.lean):
  - **Non-degenerate batch GP witness (`app:batch`)**: `exists_nondegenerate_batch_psBax_witness`, instantiating `IsBatchPSBAXExecution` (`q = 2`) on the two-point Gaussian process prior with genuine conditionally i.i.d. posterior sampling and greedy conditional posterior standard-deviation queries.

## Formalization Scope & Notes

- **Scope**: Formalizes all mathematical theorems, lemmas, and corollaries in `arXiv:2410.20596v1` (`Section 3` and `Appendix D.1–D.2`, i.e., `Lemma 1`, `Theorem 1`, `Corollary 1`, and `Theorem 2`), together with the target-set/metric/DiscoBAX definitions from `Sections 3–4` (`def:local`, `exp:level_set`, `eq:discobax`) under standard Lean axioms. For `Appendices A–C`, `eigApprox` models only the scalar Monte Carlo average in `eq:eigmc` (not internal conditional-entropy approximations of `EIG_n^v`), `psBaxComplexity`/`infoBaxComplexity` model exact per-iteration operation counts rather than big-`O` asymptotics, `IsBatchPSBAXExecution` formalizes Batch PS-BAX (`Appendix C`), and Batch INFO-BAX (`Appendix C`), empirical plots/runtimes (`Section 4`), and software implementation details (`Appendix E`) lie outside formal theorem scope.
- **Indexing & notation notes**:
  - `dataFiltration` is `0`-indexed (`dataFiltration D0 ... 0 = D0.1`), corresponding to `1`-indexed `ℱ_1 = σ(𝒟_0)` and `ℱ_n = σ(𝒟_{n-1})` in `Appendix D.1`.
  - In `cor:consist` (`body.tex:147`), the source writes `argmax_{X ∈ \mathbb{X}}` where `argmax_{X ⊆ \mathbb{X}}` is intended; the formalization states `S : Set X` (`S ⊆ X`).
  - `IsBatchPSBAXExecution` (`Appendix C`) formalizes the Gaussian process prior, i.i.d. `N(0, v)` noisy observation model, conditionally i.i.d. batch posterior sampling `fSampleBatch n i` given `batchDataFiltration ... n`, adaptedness, and greedy conditional posterior standard-deviation batch selection over `⋃ i, O (fSampleBatch n i ω)`.
- **Formalization notes**: See `## Formalization Notes` (`None.`).
