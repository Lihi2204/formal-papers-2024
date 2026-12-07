# Formalization of *Finite Sample Confidence Regions for Linear Regression Parameters Using Arbitrary Predictors* (`arXiv:2401.15254v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer strictly to the compiled source of Charles Guille-Escuret and Eugene Ndiaye, *"Finite Sample Confidence Regions for Linear Regression Parameters Using Arbitrary Predictors"* (`arXiv:2401.15254v1`).

### 1. Empty candidate set in the positive-index threshold formula (Eq. (9))

- **Source location**: Section 3 (`subfiles/setting.tex:6`, defining $[m] = \{1, \dots, m\}$) and Section 4.2, Eq. (9) (`subfiles/construction.tex:83–87`); also used in Proposition 1 (Section 4.2, `subfiles/construction.tex:91–101`, and Appendix A.3, `subfiles/appendix.tex:111–123`).
- **Note**: Eq. (9) defines
  $$k_{n_{\mathrm{te}}}(\alpha, b) = \max\left\{k \in [n_{\mathrm{te}}] : S_{n_{\mathrm{te}}}(k, b) \ge 1 - \alpha\right\}$$
  where $[n_{\mathrm{te}}] = \{1, \dots, n_{\mathrm{te}}\}$. Because $S_{n_{\mathrm{te}}}(k, b)$ is antitone in $k$ with $S_{n_{\mathrm{te}}}(1, b) = 1 - (1 - b)^{n_{\mathrm{te}}}$, the candidate set in Eq. (9) is empty whenever $(1 - b)^{n_{\mathrm{te}}} > \alpha$ (for instance at $n_{\mathrm{te}} = 3$, $b = 1/2$, $\alpha = 1/10$, where $S_3(1, 1/2) = 7/8 < 9/10$, or at $b = 0$ for any $n_{\mathrm{te}} \ge 1$ and $\alpha \in (0, 1)$).
- **Lean counterexample**: `Papers.arxiv_2401_15254.erratum_eq9_empty_threshold_counterexample` (`Papers/arxiv_2401_15254/ErrataCounterexamples.lean`) proves that `{k : ℕ | 1 ≤ k ∧ k ≤ 3 ∧ 1 - (1 / 10 : ℝ) ≤ binomTail 3 k (1 / 2)} = ∅` (so `kThresholdPositive 3 (1 / 10) (1 / 2) = 0`), and that `{k : ℕ | 1 ≤ k ∧ k ≤ n ∧ 1 - α ≤ binomTail n k 0} = ∅` for all `n ≥ 1` and `α ∈ (0, 1)`.
- **Formalized statement**: Including `0` in the candidate set—defining `kThreshold n α b := sSup {k : ℕ | k ≤ n ∧ 1 - α ≤ binomTail n k b}`—ensures nonemptiness for all `α ≥ 0` and `b ∈ [0, 1]` (yielding `kThreshold = 0` and trivial confidence region `univ` when `(1 - b) ^ n > α`, matching Section 4.2's remark for `b = 0`), and agrees with `kThresholdPositive` whenever `1 ≤ n` and `(1 - b) ^ n ≤ α` (`kThresholdPositive_eq_kThreshold_of_le`, `riiConfidenceRegionPos_coverage`).

### 2. Pairwise vs. joint conditional independence in Assumption 1

- **Source location**: Section 3.1, Assumption 1 (`subfiles/setting.tex:23–27`); used in the proof of Theorem 1 (Appendix A.2, `subfiles/appendix.tex:66–71`).
- **Note**: Assumption 1 states literal pairwise conditional independence given each single covariate:
  $$\forall i \neq j,\quad (\varepsilon_i \perp \!\!\! \perp \varepsilon_j \mid X_i).$$
  In contrast, the proof of Theorem 1 (`subfiles/appendix.tex:66–71`) uses joint conditional independence of the test errors given the covariates (specifically $\mathbb{P}(E_i \mid E_1, \dots, E_{i-1}) = \mathbb{P}(E_i)$ under Assumption 2 and conditional independence of $E_i$ from $E_1, \dots, E_{i-1}$ given $X_i$ under Assumption 3). Literal pairwise conditional independence $\forall i \neq j, (\varepsilon_i \perp \!\!\! \perp \varepsilon_j \mid X_i)$ does not imply Theorem 1, even when $(X_0, \varepsilon_0)$ and $(X_1, \varepsilon_1)$ are identically distributed, $X_0, X_1$ are independent, Assumptions 2 and 3 hold with $b = 1/2$, and $\widehat{Y}$ is a deterministic function of $(X_0, X_1)$.
- **Lean counterexample**: `Papers.arxiv_2401_15254.erratum_assum1_pairwise_counterexample` (`Papers/arxiv_2401_15254/ErrataCounterexamples.lean`) constructs a uniform probability space on `Bool × Bool × Bool` (`d = 1`, `m = 2`, `θStar = 0`, `b = 1/2`) where:
  - `X 0, X 1` take independent uniform values in `{±e₀}`,
  - `ε 0` and `ε 1` are Rademacher `±1` with identical joint marginals `(X 0, ε 0)` and `(X 1, ε 1)`,
  - `noiseQuantileBalance (ε i) (X i) P` is at least `1/2` `(P.map (X i))`-almost everywhere, at every atom, and in unconditional expectation over `P` (with the underlying Rademacher conditional kernel having quantile balance `1/2` everywhere),
  - `∀ i ≠ j, (ε i ⊥ᵢ[X i; P] ε j)` holds, and `Yhat` is a deterministic function of `(X 0, X 1)` (satisfying `(Y ⊥ᵢ[X; P] Yhat)`),
  yet `coverageCount X Y Yhat 0 ≤ 1` everywhere so `P.real {ω | 2 ≤ coverageCount ... 0} = 0 < 1/4 = binomTail 2 2 (1/2)`.
- **Formalized statement**: `CondIndepNoise` (`Papers/arxiv_2401_15254/SettingAndCoverage.lean`) requires mutual conditional independence `ProbabilityTheory.iCondIndepFun` of `(ε i)` given the joint covariate vector `(fun ω i => X i ω)` together with `CondIndepFun` of `ε i` and `(fun ω j => X j ω)` given `X i` (satisfied automatically when `(X i, ε i)` are mutually independent across `i`, `condIndepNoise_of_iIndepFun`). Under `CondIndepNoise`, Theorem 1 (`coverage_guarantee`) and Proposition 1 (`riiConfidenceRegion_coverage`) hold unconditionally.

## Source & Attribution

- **Title**: *Finite Sample Confidence Regions for Linear Regression Parameters Using Arbitrary Predictors*
- **Author(s)**: Charles Guille-Escuret, Eugene Ndiaye
- **Copyright**: Copyright © 2024 Charles Guille-Escuret, Eugene Ndiaye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15254 (`arXiv:2401.15254v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical setting, theorems, proofs, applications, and concrete synthetic noise models of Guille-Escuret and Ndiaye (`arXiv:2401.15254v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All theoretical results in the compiled paper (`arxiv.tex` through `\end{document}`, `subfiles/setting.tex`, `subfiles/construction.tex`, `subfiles/applications.tex`, the analytical noise-model properties in `subfiles/experiments.tex`, and all proofs in `subfiles/appendix.tex`) are formalized on canonical Mathlib and TauCeti types (`EuclideanSpace ℝ (Fin d)`, `ProbabilityTheory.condDistrib`, `ProbabilityTheory.CondIndepFun`, `ProbabilityTheory.iCondIndepFun`, `ProbabilityTheory.gaussianReal`, and `TauCeti.regularizedIncompleteBeta`), with every declaration contained inside `namespace Papers.arxiv_2401_15254`. Empirical simulation timing and Monte Carlo experiment tables (`table_coverage.tex`, `table_rejection.tex`, `table_width.tex`, `table:exp_setup`, `table:time`) report stochastic solver runs and are outside the theorem scope, while the underlying synthetic noise models (additive Gaussian, multiplicative Gaussian, Gaussian outlier mixture, and nonlinear sine-perturbed model) are formalized with exact conditional quantile-balance proofs.

Two minor statement discrepancies in `arXiv:2401.15254v1`—the positive-only index set in Eq. (9) when `(1 - b)^{n_{\mathrm{te}}} > \alpha`, and literal pairwise conditional independence in Assumption 1 vs. the joint conditional independence needed in Theorem 1—are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Module | Source Coverage (`arXiv:2401.15254v1`) | Main Declarations |
|:--- |:--- |:--- |
| `BinomialDominance.lean` | Section 4.2 survival sum, Appendix A.2 binomial induction, Eq. (9) threshold selection | `binomTail`, `binomTail_eq_regularizedIncompleteBeta`, `poissonBinomSurvival`, `integral_poissonBinomSurvival_eq`, `binomTail_le_integral_poissonBinomSurvival`, `kThreshold`, `kThresholdPositive`, `one_sub_le_binomTail_kThreshold` |
| `SettingAndCoverage.lean` | Section 3 (Eqs. (1)–(3), Assumptions 1, 2, and 3, multiplicative stability), Sections 4.1–4.2 (Eqs. (5)–(10), Lemma 1, Theorem 1, Proposition 1, Remark 1), Appendix A.1–A.3 | `linearResponse`, `residualInterval`, `condQuantileBalance`, `noiseQuantileBalance`, `noiseQuantileBalance_mul_ge`, `conformal_window`, `CondIndepNoise`, `coverageCount`, `confidenceRegion`, `riiConfidenceRegion`, `coverage_guarantee`, `riiConfidenceRegion_coverage`, `condIndepFun_of_indep_train`, `condIndepFun_of_deterministic_pred` |
| `MilpAndBoundedness.lean` | Sections 4.3–4.4 (Eqs. (11)–(12), binary slack and Big-$M$ MILP equivalence, boundedness/unboundedness criteria) | `binarySlackFeasible`, `bigMFeasible`, `milpShadowSet`, `bigMThreshold`, `confidenceRegion_eq_milpShadowSet_of_le`, `exists_bigMThreshold_of_isBounded`, `milpShadowSet_strict_subset_of_unbounded_example`, `confidenceRegion_empty_or_not_isBounded_of_lt_dim`, `isCompact_confidenceRegion_of_forall_span_eq_top` |
| `Applications.lean` | Section 5.1 (Eq. (13) coordinate confidence intervals), Section 5.2 (Eq. (14) Wald robust minimax and orthotope relaxation), Section 5.3 (hypothesis testing and non-rejection of linear predictors) | `coordLowerBound`, `coordUpperBound`, `milpCoordLowerBound_eq_coordLowerBound`, `simultaneous_coord_coverage`, `simultaneous_coord_coverage_ereal`, `coveringOrthotope`, `robustMinimaxValue`, `robustMinimaxValue_le_orthotope`, `typeI_error_empty_confidenceRegion`, `not_exists_linear_predictor_of_empty_riiConfidenceRegion` |
| `NoiseModelsAndWitnesses.lean` | Section 6 & Appendix B (symmetric, additive Gaussian, multiplicative Gaussian, outlier mixture, and nonlinear sine noise models) | `condQuantileBalance_gaussianReal_eq_half`, `scaledGaussianKernel`, `noiseQuantileBalance_mul_gaussianReal_ae`, `outlierNoiseMeasure`, `nonlinearSineResidual`, `nonlinearSineBalanceBound`, `nonlinearSineBalanceBound_lt_half`, `nonlinearSineResidual_noiseQuantileBalance_ae` |
| `IntendedDomainWitnesses.lean` | Sections 3–5 joint intended-domain inhabitation witnesses (independent and dependent covariates) | `rademacherBoolMeasure`, `boolSign`, `joint_intended_domain_witness`, `joint_intended_domain_witness_quarter`, `dependent_covariates_intended_domain_witness` |
| `ErrataCounterexamples.lean` | Formal Lean counterexamples for Eq. (9) and Assumption 1 in `arXiv:2401.15254v1` | `erratum_eq9_empty_threshold_counterexample`, `erratum_assum1_pairwise_counterexample` |
| `Papers/arxiv_2401_15254.lean` | Root module | Re-exports all seven submodules |
