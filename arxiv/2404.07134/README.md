# Investigating Ocean Circulation Dynamics Through Data Assimilation (`arXiv:2404.07134`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical analysis, dynamical-systems results, and ensemble data
assimilation equations of Smith, Shiney-Ajay, Fleurantin, and Pasmans (`arXiv:2404.07134v2`). All
declarations live strictly inside `namespace Papers.arxiv_2404_07134` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Source: Nathaniel Smith, Anvaya Shiney-Ajay, Emmanuel Fleurantin, Ivo Pasmans,
*Investigating Ocean Circulation Dynamics Through Data Assimilation: A Mathematical Study Using the
Stommel Box Model with Rapid Oscillatory Forcings* (`arXiv:2404.07134v2`, compiled source:
`main_resubmit.tex`).

The formalization incorporates three minor typographical adjustments to the Appendix B Ensemble
Transform Kalman Filter (ETKF) formulas so that the algebraic identities match the standard ETKF
posterior mean, covariance, and precision updates:

- **Analysis ensemble update (`etkfAnalysisEnsemble`)**: In the displayed analysis equation
  following Eq. (18) of Appendix B, the leading term is written as the forecast member `x_t^{(n)}`
  rather than the forecast ensemble mean `\mu_{x,t}`. The formalization uses the forecast ensemble
  mean (`ProbabilityTheory.ensembleMean xf`), which preserves the exact analysis mean
  (`etkf_analysis_mean`) and anomaly relation `A^a = A^f W` (`etkf_analysis_anomaly`).
- **Ensemble Kalman gain (`etkfGain`)**: In the inline Kalman gain formula in Appendix B, the
  transpose observation operator `H^T` is omitted between `A A^T` and
  `(H A A^T H^T + (M - 1) \Sigma_d)^{-1}`. The formalization includes `H^T`, ensuring dimensional
  compatibility with the 7-to-4 observation matrix `H` and exact equality with
  `ProbabilityTheory.kalmanFilterGain` (`etkfGain_eq_kalmanFilterGain`).
- **ETKF transform matrix scaling (`etkfTransformMatrix`)**: In the Appendix B transform matrix
  `I - A^T H^T ((m - 1) \Sigma_d + H A A^T H^T)^{-1} H A`, the ensemble size appears with a
  lowercase `m - 1` instead of `M - 1`. The formalization uses `(M - 1)` consistently across the
  ensemble covariance, gain, and transform matrix, yielding exact equivalence with the Kalman
  posterior covariance (`etkf_analysis_covariance_eq_kalman`) and Woodbury precision identity
  (`etkf_analysis_precision_woodbury`).
- **Harmonic surface forcing and phase shift (Section 3.2, Eq. (15), Tables 3–4)**: General
  harmonic surface regressions (`harmonicForcing` with arbitrary cosine term `T_{\cos}`) satisfy
  `nondimEta1_harmonic_diff_general` and `nondimEta2_harmonic_diff_general`, matching Eqs. (10)–(11)
  (`forcingEta1`, `forcingEta2`) with seasonal amplitude `\sqrt{\Delta_{\cos}^2 + \Delta_{\sin}^2}`
  and a constant phase shift `\varphi`; `nondimEta1_harmonic_diff` and `nondimEta2_harmonic_diff`
  record the zero-phase (`T_{\cos} = 0`) specialization.
- **Bayesian filtering density recursion (Appendix B, Eq. (18))**: The inductive prediction–update
  density integral recursion (`bayesPriorDensity`, `bayesPostDensity`,
  `bayesFilter_inductive_wellposed`, `bayesFilter_eq_bayes_integral`), the deterministic model
  pushforward `bayesDeterministicStepMeasure`, and the 7D-to-4D Gaussian likelihood instantiation
  (`stommel_bayesFilter_wellposed`) are formalized under `MeasureTheory`.

## Source & Attribution

- **Title**: *Investigating Ocean Circulation Dynamics Through Data Assimilation: A Mathematical Study Using the Stommel Box Model with Rapid Oscillatory Forcings*
- **Author(s)**: Nathaniel Smith, Anvaya Shiney-Ajay, Emmanuel Fleurantin, Ivo Pasmans
- **Copyright**: Copyright © 2024 Nathaniel Smith, Anvaya Shiney-Ajay, Emmanuel Fleurantin, Ivo Pasmans (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07134v2 (`arXiv:2404.07134v2`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Caveats

- **Formalized mathematical scope**: Sections 2.1, 2.2, 3.2, climate-change forcing laws in
  Sections 4–5, Appendix A, and Appendix B of `main_resubmit.tex`
  are formalized in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope outside mathematical theorem proving**: Sections 3.1, 4, 5, and 6 also present empirical
  EN4 oceanographic dataset tables, Python/DAPPER RK4 numerical twin experiments, and forecast plots
  for 2004–2104; those empirical simulation experiments and data plots are not mathematical theorems
  and are outside theorem-proving scope (while the analytical forcing laws, weighted-average
  formulas, parameter initialization objective, Bayesian density recursion, ETKF update, and
  log-normal mode formula used by those sections are formalized).

## Module Map

- [`StommelModel.lean`](Papers/arxiv_2404_07134/StommelModel.lean): Section 2.1 (The Stommel Box Model, Eqs. (1)–(9)) —
  dimensional 4-box Stommel ODEs, linear equation of state, density-driven transport,
  nondimensionalization reduction at zero freshwater discharge, TH/SA equilibrium curves, Non-Smooth
  Fold threshold `\eta_{2c} = \eta_1 \eta_3`, SA branch uniqueness, and three-equilibrium
  bistability (including the benchmark instantiation at `\eta_1 = 3, \eta_3 = 0.1`).
- [`NonAutonomous.lean`](Papers/arxiv_2404_07134/NonAutonomous.lean): Section 2.2 (The Non-Autonomous Stommel Model,
  Eqs. (10)–(12)) — seasonal oscillatory forcing `\eta_1(t), \eta_2(t)`, exact equivalence between
  forced `(T, S)` and `(\Psi, T)` systems, zero-forcing reduction, closed-ball Lipschitz continuity,
  and Grönwall uniqueness of autonomous Stommel trajectories.
- [`NoPeriodicOrbits.lean`](Papers/arxiv_2404_07134/NoPeriodicOrbits.lean): Appendix A (Lack of Periodic Solutions in the
  Stommel Box Model, Eq. (17)) — regime-wise divergence `-1 - \eta_3 - 3|T - S|`, `C^1` hyperbolic
  regularization across `T = S`, Bendixson–Dulac elimination of simple closed trajectories, and
  non-existence of non-constant periodic solutions.
- [`DataAssimilation.lean`](Papers/arxiv_2404_07134/DataAssimilation.lean): Section 3.2 (Observations and Model Parameters,
  Eqs. (13)–(16)), Sections 4–5, and Appendix B (Ensemble Kalman Filter, Eq. (18) and analysis
  update) — EN4 box geometry and volume conservation,
  volume-weighted box averages and variances, diagonal observation error covariance, general
  phase-shifted and zero-phase harmonic surface regression with nondimensional scales, Greenland
  melt and Arctic-amplification forcing laws, parameter initialization objective, inductive
  Bayesian filtering density recursion (`Eq. (18)`), augmented 7-to-4 ETKF update (including
  spectral square root `W = Q \Lambda^{1/2} Q^{\mathsf{T}}`, Kalman posterior covariance
  equivalence, and Woodbury precision update), and strict global maximization at the multivariate
  log-normal mode `\exp(\mu - \Sigma \mathbf{1})`.

## Reusing Canonical Upstream Foundations

- **Planar ODE & Bendixson–Dulac (`PaperLib.Analysis.ODE.Bendixson`)**:
  `ODE.not_simpleClosed_tangent_of_tendsto_div_le` and
  `ODE.absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt`.
- **Kalman & Ensemble Filtering (`PaperLib.Probability.Filtering.{KalmanRecursion,EnsembleFilter}`)**:
  `ProbabilityTheory.kalmanInnovCov`, `ProbabilityTheory.kalmanFilterGain`,
  `ProbabilityTheory.kalmanMeasUpdateCov`, `ProbabilityTheory.inv_kalmanMeasUpdateCov_eq_precision`,
  `ProbabilityTheory.ensembleMean`, `ProbabilityTheory.ensembleAnomalyMatrix`,
  `ProbabilityTheory.ensembleCovarianceMatrix`,
  `ProbabilityTheory.smul_ensembleCovarianceMatrix_eq_mul_transpose`, and
  `ProbabilityTheory.gaussianObsLikelihood`.
- **ODE Grönwall Uniqueness, Matrix Spectral Theory & Fubini–Tonelli (`Mathlib`)**:
  `dist_le_of_trajectories_ODE_of_mem`, `Matrix.PosDef`, `Matrix.IsHermitian.spectral_theorem`,
  `Matrix.add_mul_mul_inv_eq_sub`, and `MeasureTheory.integral_integral_swap`.
