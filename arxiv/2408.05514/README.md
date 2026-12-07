# Testing Elliptical Models in High Dimensions (`arXiv:2408.05514`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Siyao Wang and Miles E. Lopes, *"Testing Elliptical Models in High Dimensions"* (`arXiv:2408.05514`, submitted 2025-03-02).

## Source & Attribution

- **Title**: *Testing Elliptical Models in High Dimensions*
- **Author(s)**: Siyao Wang, Miles E. Lopes
- **Copyright**: Copyright © 2025 Siyao Wang, Miles E. Lopes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05514 (`arXiv:2408.05514v2`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, assumptions, lemmas, propositions, and theorems in Sections 2–3 and Appendices B–D of `JASA_resubmit.tex` are formalized and proved inside `namespace Papers.arxiv_2408_05514` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or unproven hypotheses:

- **Section 2 & Assumption 1 (`Data generating model`)**: Sample-split kurtosis test statistic `testStatT`, variance estimator `hatSigma`, rejection event `rejectionEvent`, and triangular-array null model `IsEllipticalNullArray`.
- **Section 3 (`thm:main` and independent-sum radial class)**: Studentized central limit theorem `tendstoInDistribution_testStatT_div_hatSigma`, asymptotic level calibration `tendsto_prob_rejectionEvent`, combined `main_asymptotic_normality_and_level`, the Rosenthal-based non-parametric independent-sum radial sufficient condition `tendsto_radial_sum_indep_nonneg`, and joint-hypothesis witness realizations in both the small and diverging stable-rank regimes.
- **Appendix B (`app:T`, `app:T1`, `app:T2`)**: `prop:T` (`tendstoInDistribution_testStatT_div_sigmaParam`), `prop:T1` (`tendstoInDistribution_testStatT1`), `lem:A_j`, `lem:epilson`, `lem:mainterm`, `lem:NullI_n`, `lem:NullII_n`, `prop:combinationofhighmoments` (`eq:4terms`, `eq:3terms`, `eq:2terms`), `lem:neglibileterms` (`eqn:case1`, `eqn:case2`), repaired `lem:moment` (`eqn:firstrk`, `eqn:secondrk`, `eqn:thirdrk`), `prop:T2smallr`, `lem:UCLT`, `lem:4thmomentofh1`, `prop:T2larger`, `lem:psi2`, and `lem:psi1`.
- **Appendix C (`app:estimators`)**: `prop:rho` (`tendstoInProb_hatSigmaSq_div_sigmaSq`), `lem:rho1`, `lem:rho2`, `lem:ZandhatZ` (`eq:hatr4`, `eq:hatr2`), `lem:consistencyofalphak`, `lem:consistencyofg4`, and `lem:consistencyof4th`.
- **Appendix D (`app:background`)**: `lem:equal_kurt`, `lem:quadform`, `lem:8thquadformofz`, `lem:8thquadformofu`, `lem:momentsofz`, `lem:covariances`, and `lem:Rosenthal`.

## Formalization Notes

- **Index shift in Lemma B.7 (`lem:moment`, `eqn:firstrk`)**: At `JASA_resubmit.tex:1962` (`arXiv:2408.05514`), the printed display for `\eqref{eqn:firstrk}` writes
  $$r_4 - 4 r_3 - r_2^2 + 8 r_2 - 4 = \sum_{l=0}^4 (-1)^l \binom{4}{l} r_{l-1} + o\Big(\frac{1}{p}\Big),$$
  which at $l = 0$ invokes $r_{-1}$, whereas the proof on lines 1991–1992 expands the sum as $r_4 - 4 r_3 + 6 r_2 - 4 r_1 + r_0 = \sum_{l=0}^4 (-1)^l \binom{4}{l} r_l$ matching `\eqref{eqn:secondrk}`. Under the integer-power extension `ellipticalRatioInt`, `Papers.arxiv_2408_05514.exists_isEllipticalNullArray_counterexample_firstrk_shift` (`Papers/arxiv_2408_05514/NullWitnesses.lean`) constructs an `IsEllipticalNullArray` (`τ = 0`) with strictly positive radial variables `0 < ξ` and finite `-2`-moments where the shifted sum differs from $r_4 - 4 r_3 - r_2^2 + 8 r_2 - 4$ by at least $1/p$ for all $k$. The repaired unshifted identity with $r_l$ is proved in `Papers.arxiv_2408_05514.tendsto_ellipticalRatio_four_comb_altSum` (`Papers/arxiv_2408_05514/Moments.lean`), and all downstream theorems use the repaired relation.
- **Zero-denominator convention**: Following `JASA_resubmit.tex:298`, ratios whose denominator vanishes are totalized to `1` via `divOne`.
- **Empirical sections**: Section 4 (`sec:level`, `sec:power`, stock market and breast cancer data) and Appendix E (`app:dim`) of `JASA_resubmit.tex` present Monte Carlo simulation tables/plots and empirical data examples with no mathematical theorem statements or proofs.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2408_05514.lean` | Root umbrella module re-exporting all submodules |
| `Defs.lean` | Estimators, `testStatT`, `hatSigma`, `sigmaParam`, `ellipticalObs`, `IsEllipticalNullArray` |
| `Background.lean` | `TendstoInProbZero`/`BoundedInProb` calculus, matrix/correlation bounds, polar reduction, `lem:equal_kurt`, `lem:Rosenthal` |
| `QuadFormMoments.lean` | Gaussian quadratic-form `L^q` concentration (`lem:8thquadformofz`) and Magnus moments (`lem:momentsofz`) |
| `EllipticalQuadForm.lean` | Elliptical quadratic-form covariances (`lem:quadform`), `popKurtosis`, `L^q` concentration (`lem:8thquadformofu`) |
| `Moments.lean` | Coordinate even moments, moment ratios `r_m` (`lem:moment`), covariances (`lem:covariances`) |
| `WickFourMoments.lean` | 20 correlation sums (`lem:neglibileterms`), Gaussian Stein recurrence, Table 1 & Table 2 Wick expansions |
| `NullWitnesses.lean` | Non-vacuity witnesses (`τ = 2`), independent-sum radial class, `eqn:firstrk` counterexample |
| `SampleTraces.lean` | Unit-diagonal rescaling and subtuple sample-covariance trace ratio consistency |
| `SampleMoments.lean` | Diagonal Rosenthal `L^q` bounds, tail decay (`eq:P(A_jc)`), correlation norms (`lem:ZandhatZ`) |
| `RowMoments.lean` | Auxiliary row sums `rowW`, variance asymptotics (`eqn:sig1equiv`), 4-coordinate polar reduction |
| `HighMoments.lean` | High-order moment combinations (`prop:combinationofhighmoments`) and `rowW` Lyapunov bound |
| `T2Kernel.lean` | Symmetric U-statistic kernel `hKernel`, projections `h1Proj`, `hatU`, closed forms `thetaU_eq`, `h1Proj_eq` |
| `T2Hoeffding.lean` | U-statistic covariance identities and Hoeffding variance formulas (`eqn:hatUvar`, `eq:varu`) |
| `T2Moments.lean` | Fourth central moment of `‖x‖²`, cubic covariance (`eq:covinpsi2`), `lem:psi2` |
| `T2Lyapunov.lean` | Variance parameter `ψ₁` asymptotics (`lem:psi1`) and Lyapunov fourth-moment bound (`lem:4thmomentofh1`) |
| `T2Normal.lean` | `testStatT2`, U-statistic CLT (`lem:UCLT`), `prop:T2smallr`, and `prop:T2larger` |
| `T1Asymptotics.lean` | `testStatT1`, `diagEventA`, `ellCoord`, `deltaCoord`, `varepsCoord`, `lem:A_j`, variance bounds |
| `T1MainTerm.lean` | Taylor remainder `etaCoord`, `lem:mainterm`, and `lem:epilson` |
| `T1Normal.lean` | `lem:NullI_n`, `lem:NullII_n`, and `prop:T1` |
| `VarianceConsistency.lean` | Consistency of fourth-order sample covariance trace (`lem:consistencyof4th`) |
| `BetaConsistency.lean` | Denominator `hatBetaDen` (`lem:consistencyofg4`) and bias-correction `hatBeta` (`lem:consistencyofalphak`) |
| `SigmaConsistency.lean` | Variance component consistency (`lem:rho1`, `lem:rho2`) and `prop:rho` |
| `Main.lean` | Sample-split identity, `prop:T`, Theorem 1 (`thm:main`), and joint-hypothesis witness realizations |
