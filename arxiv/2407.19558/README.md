# Identification and Inference with Invalid Instruments (`arXiv:2407.19558v1`)

Lean 4 formalization of the mathematical models, causal identification conditions, estimators, and
confidence-set procedures from **Hyunseung Kang, Zijian Guo, Zhonghua Liu, and Dylan Small**,
*"Identification and Inference with Invalid Instruments"*, `arXiv:2407.19558v1` (`stat.ME`, 2024).

## Source & Attribution

- **Title**: *Identification and Inference with Invalid Instruments*
- **Author(s)**: Hyunseung Kang, Zijian Guo, Zhonghua Liu, Dylan Small
- **Copyright**: Copyright © 2024 Hyunseung Kang, Zijian Guo, Zhonghua Liu, Dylan Small (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19558 (`arXiv:2407.19558v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2407_19558/` are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero
open-conjecture hypotheses.

- **Formalized mathematical scope**: Sections 2, 3, and 4 of `arXiv:2407.19558v1`, covering the
  linear instrumental-variable and ALICE potential-outcome models, reduced-form decompositions,
  causal identification under known valid instruments, the majority rule, the plurality rule, and
  Andrews's subset non-collinearity condition, two-stage least squares, Han's median estimator,
  Kang et al.'s SISVIVE estimator and its two-step Lasso concentration, $k$-class estimation under
  orthogonality, adaptive Lasso, TSHT plurality voting selection, CIM working-interval clustering,
  finite-sample uniform coverage of the union and searching confidence intervals, search-and-sampling
  intervals, two-sample summary-data Mendelian randomization, Guo and Bühlmann's Two-Stage
  Curvature Identification (TSCI), Sun et al.'s higher-order interaction G-estimation, Tchetgen
  Tchetgen et al.'s GENIUS heteroskedastic exposure identification, and Liu et al.'s MiSTERI
  Gaussian heteroskedastic outcome identification.
- **Empirical data illustration boundary**: Section 5 (*Illustration with Real Data*, Figure 1)
  reports an empirical re-analysis of UK Biobank individual-level genetic data ($n = 292{,}757$,
  $p = 10$ SNPs) across external R packages and contains no mathematical propositions or theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2407_19558.lean` | Umbrella module re-exporting all formalization modules. |
| `Papers/arxiv_2407_19558/Defs.lean` | `LinearIVModel`, `IsValidInstrument`, `validInstruments`, `AlicePotentialOutcomeModel`, `IsReducedFormDecomposition`, `ReducedFormModel`, `SatisfiesMajorityRule`, `invalidityCluster`, `SatisfiesPluralityRule`, `SatisfiesAndrewsCondition`, and concrete three-instrument probability witnesses. |
| `Papers/arxiv_2407_19558/LinearIdentification.lean` | ALICE-to-linear-IV reduction under SUTVA, exclusion and unconfoundedness characterizations, population OLS identification of reduced-form slopes, unique identification under known valid instruments, the majority rule, and the plurality rule, equivalence of Andrews's condition with the plurality rule, and 50%-boundary sharpness. |
| `Papers/arxiv_2407_19558/LinearEstimation.lean` | Orthogonal projections, oracle TSLS exact recovery, finite median estimator and majority consistency, SISVIVE two-step Lasso profile-minimization equivalence, $k$-class estimation and orthogonality identification, adaptive Lasso, TSHT plurality voting recovery, CIM working intervals, union and searching confidence-set coverage bounds, search-and-sampling intervals, and two-sample summary-data Mendelian randomization. |
| `Papers/arxiv_2407_19558/NonlinearModels.lean` | Population TSCI curvature model, $L^2$ normal-equation optimality, moment orthogonality, curvature variance relevance, unique identification under universal instrument invalidity, sample-split bias-corrected TSCI estimator, and higher-order interaction G-estimation subset dimension formula, valid-instrument intersection, nonlinear invalidity orthogonality, and unique identification. |
| `Papers/arxiv_2407_19558/HeteroskedasticModels.lean` | GENIUS conditional expectation model, six-step moment orthogonality chain, covariance-with-conditional-variance relevance, unique identification, 8-atom heteroskedastic witness, sample GENIUS estimator, and MiSTERI Gaussian conditional mean/variance formulas, unique parameter identification under heteroskedasticity, and conditional log-likelihood. |
