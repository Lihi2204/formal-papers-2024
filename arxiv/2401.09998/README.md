# On the Anti-Concentration Functions of Some Familiar Families of Distributions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the standardized anti-concentration functions for thirteen classical probability distribution families, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All compiled mathematical statements in Ze-Chun Hu, Renming Song, and Yuan Tan, *On the anti-concentration functions of some familiar families of distributions* (`arXiv:2401.09998`, `2024-01-18`), are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no mathematical discrepancies identified in the source statements. Routine formalization conventions (positive trial count `0 < n` for binomial distributions and the power-series convergence domain `x ^ 2 < n` for the hypergeometric series representation of Student's $t$ CDF alongside the global integral form) are documented in `README.md` and `StudentT.lean`.

## Source & Attribution

- **Title**: *On the anti-concentration functions of some familiar families of distributions*
- **Authors**: Ze-Chun Hu, Renming Song, and Yuan Tan
- **Copyright**: Copyright © 2024 Ze-Chun Hu, Renming Song, and Yuan Tan (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2401.09998](https://arxiv.org/abs/2401.09998) (`arXiv:2401.09998v2`, dated `2024-01-18`; staged source at `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind under Section 5 of CC BY 4.0 (see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2401_09998/` and `Papers/arxiv_2401_09998.lean`, together with this `README.md`, are an AI-generated Lean 4 formalization adapted from the source preprint, translating its definitions, theorems, propositions, remarks, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled sections, propositions, theorems, and remarks of `main.tex` (`lines 1–716`, ending at `\end{document}`), formalized on canonical Mathlib and TauCeti probability measures with zero `sorry`s and using only Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Both canonical measure-family statements (e.g. `antiConcFun_uniformMeasure`, `antiConcFun_studentTMeasure`) and general `HasLaw`-indexed random-variable family statements (e.g. `antiConcFun_uniform`, `antiConcFun_studentT`) are provided.
- Standard conventions made explicit in the formalization:
  - In Proposition 3.1 (binomial distribution), the fixed trial count `n : ℕ` carries the standard positive-trials hypothesis `0 < n` (since `n = 0` gives variance `0` and probability `1` for every `p`).
  - In Section 2.4, equation `(2.4-b)` is stated globally in integral form (`cdf_studentTMeasure_eq_half_add_integral`) and in terms of Mathlib's ordinary hypergeometric power series `₂F₁` on its exact convergence disk `x ^ 2 < n` (`cdf_studentTMeasure_eq_half_add_hypergeom`), while Theorem 2.4 and Remark 2.5 (`(0, 1]`) are proved unconditionally via direct integration by parts and explicit elementary bounds.

## Section-to-Module Mapping

| Paper Section / Statements | Lean Module | Key Declarations (`Papers.arxiv_2401_09998.*`) |
|:--- |:--- |:--- |
| Abstract & §1 (`lines 70–125`) | `Basic.lean` | `antiConcProb`, `HasLaw.antiConcProb_eq`, `antiConcProb_eq_cdf_add_one_sub_cdf`, `antiConcProb_map_natCast_le_one_sub_zero`, `antiConcFun`, `antiConcFun_congr_law`, `antiConcFun_eq_const`, `antiConcFun_eq_zero_of_le_tendsto` |
| §2.1 Uniform (Proposition 2.1) | `PosElementary.lean` | `antiConcProb_uniformMeasure`, `HasLaw.antiConcProb_uniformMeasure`, `antiConcFun_uniformMeasure`, `antiConcFun_uniform` |
| §2.2 Exponential (Proposition 2.2) | `PosElementary.lean` | `antiConcProb_expMeasure`, `HasLaw.antiConcProb_expMeasure`, `antiConcFun_expMeasure`, `antiConcFun_exp` |
| §2.3 Gaussian (Proposition 2.3) | `PosElementary.lean` | `antiConcProb_gaussianReal`, `HasLaw.antiConcProb_gaussian_stdDev`, `HasLaw.measureReal_abs_sub_ge_gaussian_stdDev`, `antiConcFun_gaussianReal`, `antiConcFun_gaussian` |
| §2.4 Student's $t$ (Theorem 2.4, Remark 2.5) | `StudentT.lean` | `studentTPDFReal_natCast_eq`, `cdf_studentTMeasure_eq_half_add_integral`, `cdf_studentTMeasure_eq_half_add_hypergeom`, `studentTCentralProb`, `studentTThresholdSeq`, `studentTThresholdIndex`, `studentTCentralProb_succ_succ_lt_iff`, `antiConcFun_studentTMeasure`, `antiConcFun_studentT`, `one_lt_mul_integral_studentT_ratio`, `antiConcFun_studentTMeasure_of_le_one`, `antiConcFun_studentT_of_le_one` |
| §3.1 Binomial (Proposition 3.1) | `DiscreteZero.lean` | `antiConcFun_binomialMeasure`, `antiConcFun_binomial` |
| §3.2 Poisson (Proposition 3.2) | `DiscreteZero.lean` | `antiConcFun_poissonMeasure`, `antiConcFun_poisson` |
| §3.3 Negative Binomial (Proposition 3.3) | `DiscreteZero.lean` | `antiConcFun_negativeBinomialMeasure`, `antiConcFun_negativeBinomial` |
| §3.4 Hypergeometric (Proposition 3.4) | `DiscreteZero.lean` | `antiConcFun_hypergeometricMeasure`, `antiConcFun_hypergeometric` |
| §3.5 Gamma (Proposition 3.5) | `ContinuousZero.lean` | `gammaPDFReal_scale_eq`, `antiConcFun_gammaMeasure`, `antiConcFun_gammaMeasure_rate`, `antiConcFun_gamma` |
| §3.6 Pareto (Proposition 3.6) | `ContinuousZero.lean` | `antiConcFun_paretoMeasure`, `antiConcFun_pareto` |
| §3.7 Weibull (Proposition 3.7) | `ContinuousZero.lean` | `weibullPDFReal_rate_eq`, `antiConcFun_weibullMeasure`, `antiConcFun_weibullMeasure_scale`, `antiConcFun_weibull` |
| §3.8 Log-normal (Proposition 3.8) | `ContinuousZero.lean` | `logNormalPDFReal_stdDev_eq`, `antiConcFun_logNormalMeasure`, `antiConcFun_logNormalMeasure_real`, `antiConcFun_logNormal` |
| §3.9 Beta (Proposition 3.9) | `ContinuousZero.lean` | `antiConcFun_betaMeasure`, `antiConcFun_beta` |
| Umbrella root | `Papers/arxiv_2401_09998.lean` | Re-exports `Basic`, `PosElementary`, `StudentT`, `DiscreteZero`, `ContinuousZero` |
