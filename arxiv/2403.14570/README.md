# Robust estimations from distribution structures: II. Central Moments (`arXiv:2403.14570`)

## Formalization Notes

The notes below record two boundary discrepancies identified in the compiled LaTeX source of Li Tuobang, *Robust estimations from distribution structures: II. Central Moments* (`arXiv:2403.14570`, `PNAS-template-main.tex`), together with Lean counterexamples and the sharp hypotheses under which the formalization establishes each result.

### 1. Boundary Parameter $\gamma = 0$ in Theorem 0.1 (Second Central Moment Kernel Density Inequality)

- **Source location**: `PNAS-template-main.tex`, Theorem 0.1 (line 142) and preceding discussion (line 140), stating that the second central moment kernel distribution $\Xi_2$ generated from any unimodal distribution has a monotonically decreasing density on $(0, \infty)$ with mode at $0$ and is second $\gamma$-ordered (meaning $h_2(Q_{\Xi_2}(1 - \varepsilon)) \le h_2(Q_{\Xi_2}(\gamma \varepsilon))$ for $0 < \varepsilon < (1 + \gamma)^{-1}$) for all $\gamma \ge 0$.
- **Note**: When $\gamma = 0$, the lower quantile level is $\gamma \varepsilon = 0$, so $Q_{\Xi_2}(\gamma \varepsilon) = Q_{\Xi_2}(0) = 0$ is the left endpoint of the support $[0, \infty)$ of $\Xi_2$. Because the transformed Lebesgue density $h_2(w) = 2 g(\sqrt{2w}) / \sqrt{2w}$ ($w > 0$, where $g(z) = \int_{\mathbb{R}} f(x) f(x - z)\,\mathrm{d}x$) diverges as $w \to 0^+$ whenever $g(0) > 0$ is continuous at $0$ and equals $0$ at $w = 0$ under standard extension by zero off $(0, \infty)$, the finite real density comparison $h_2(Q_{\Xi_2}(1 - \varepsilon)) \le h_2(Q_{\Xi_2}(\gamma \varepsilon))$ fails at $\gamma = 0$.
- **Lean counterexample**: `Papers.arxiv_2403_14570.secondCentralMomentKernelLaw_gaussianReal_zero_one_zero_boundary_failure` in [`Papers/arxiv_2403_14570/SpreadAndSecondMoment.lean`](Papers/arxiv_2403_14570/SpreadAndSecondMoment.lean) instantiates $\Xi_2$ on the standard Gaussian distribution $\mathcal{N}(0, 1)$ at $\gamma = 0$ and $\varepsilon = 1/2 \in (0, 1)$, proving $h_2(Q_{\Xi_2}(0 \cdot \tfrac{1}{2})) = 0 < h_2(Q_{\Xi_2}(1 - \tfrac{1}{2}))$.
- **Sharp formalized statement**: For every unimodal probability density $f$ and all $\gamma \ge 0$, $\varepsilon \in (0, (1 + \gamma)^{-1})$, the quantile ordering $0 \le Q_{\Xi_2}(\gamma \varepsilon) \le Q_{\Xi_2}(1 - \varepsilon)$ holds unconditionally (`secondCentralMomentKernelLaw_gamma_ordered_of_isUnimodalPDF`), while the density inequality $h_2(Q_{\Xi_2}(1 - \varepsilon)) \le h_2(Q_{\Xi_2}(\gamma \varepsilon))$ holds whenever $Q_{\Xi_2}(\gamma \varepsilon) > 0$, and in particular unconditionally for all $\gamma > 0$ and $\varepsilon \in (0, (1 + \gamma)^{-1})$ (`secondCentralMomentKernelLaw_gamma_ordered_of_pos_of_isUnimodalPDF`).

### 2. Asymmetry-Weight Range $0 \le \gamma \le 1$ for Lognormal Scale Congruence (Section *Congruent Distribution*)

- **Source location**: `PNAS-template-main.tex`, Section *Congruent Distribution* (line 248), stating that for the lognormal distribution with scale parameter $\sigma > 0$, $\partial \mathrm{QA} / \partial \sigma > 0$ whenever $0 \le \gamma \le 1$ (across $0 \le \varepsilon \le (1 + \gamma)^{-1}$) and concluding that the lognormal distribution is $\gamma$-congruent for $0 \le \gamma \le 1$.
- **Note**: In the derivative formula
  $$
    \frac{\partial \mathrm{QA}}{\partial \sigma}
    = \frac{\sqrt{2}}{2}\Bigl(
      \mathrm{erf}^{-1}(2\gamma\varepsilon)\,e^{\mu + \sqrt{2}\sigma\,\mathrm{erf}^{-1}(2\gamma\varepsilon)}
      + \mathrm{erf}^{-1}(2(1 - \varepsilon) - 1)\,e^{\mu + \sqrt{2}\sigma\,\mathrm{erf}^{-1}(2(1 - \varepsilon) - 1)}
    \Bigr),
  $$
  the argument in line 248 assumes $2(1 - \varepsilon) \le 1$, i.e., $\varepsilon \le 1/2$, throughout the breakdown interval $[0, (1 + \gamma)^{-1}]$. At $\gamma = 1$, $(1 + \gamma)^{-1} = 1/2$, so $\varepsilon \le 1/2$ holds on the entire interval and $\partial \mathrm{QA} / \partial \sigma \ge 0$. For any $0 \le \gamma < 1$, however, $(1 + \gamma)^{-1} > 1/2$: near $\varepsilon = (1 + \gamma)^{-1}$ both quantile levels $\gamma \varepsilon$ and $1 - \varepsilon$ lie strictly below $1/2$, making both inverse error-function factors strictly negative and hence $\partial \mathrm{QA} / \partial \sigma < 0$, whereas for sufficiently small $\varepsilon > 0$ the positive upper-tail term dominates and $\partial \mathrm{QA} / \partial \sigma > 0$.
- **Lean counterexample**: `Papers.arxiv_2403_14570.not_isGammaCongruentAt_logNormalStdMeasure_scale` in [`Papers/arxiv_2403_14570/CongruentDistributions.lean`](Papers/arxiv_2403_14570/CongruentDistributions.lean) proves that for every $\mu \in \mathbb{R}$, every $\sigma_0 > 0$, and every $\gamma \in [0, 1)$, the lognormal scale family $\sigma \mapsto \mathrm{LogNormal}(\mu, \sigma^2)$ fails to be $\gamma$-congruent at $\sigma_0$ by exhibiting explicit breakdown levels $\varepsilon_1, \varepsilon_2 \in [0, (1 + \gamma)^{-1}]$ with derivatives of strictly opposite signs.
- **Sharp formalized statement**: At $\gamma = 1$, the lognormal scale family is congruent at every $\sigma_0 > 0$ (`isCongruentAt_logNormalStdMeasure_scale`), and among $\gamma \in [0, 1]$ it is $\gamma$-congruent at $\sigma_0 > 0$ if and only if $\gamma = 1$ (`isGammaCongruentAt_logNormalStdMeasure_scale_iff_of_Icc`).

## Source & Attribution

- **Title**: *Robust estimations from distribution structures: II. Central Moments*
- **Author(s)**: Li Tuobang
- **Copyright**: Copyright © 2024 Li Tuobang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14570 (`arXiv:2403.14570`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This repository contains a Lean 4 formalization of the compiled mathematical definitions, propositions, and theorems of Li Tuobang, *Robust estimations from distribution structures: II. Central Moments* (`arXiv:2403.14570`, `PNAS-template-main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2403_14570` on canonical `Mathlib`, `TauCeti`, and `PaperLib` probability-measure and $U$-statistic carriers.

All six formalizable compiled theorems (Theorems 0.1–0.6), all explicit estimator formulas (Equations (1)–(2), $LU$-statistics, breakdown-point conversion, $\mathrm{WHL}\mathbf{k}m$, $\mathrm{WHL}s\mathbf{k}m$), and all analytic parametric-family results (Weibull, Pareto, generalized Gaussian, and lognormal) are formalized with complete proofs, including boundary refinements where required (see `## Formalization Notes`). Heuristic qualitative discussions regarding higher-order ($k > 2$) kernel near-unimodality and external Monte Carlo tables cited in commented sections are not formal theorem statements and are omitted.

## Module Structure

### Paper Formalization (`Papers/arxiv_2403_14570/`)

- [`Papers/arxiv_2403_14570.lean`](Papers/arxiv_2403_14570/): Top-level entry module re-exporting all four paper modules.
- [`Papers/arxiv_2403_14570/SpreadAndSecondMoment.lean`](Papers/arxiv_2403_14570/SpreadAndSecondMoment.lean) (*Introduction*, lines 123–146):
  - Sample order statistics (`sampleOrderStat`), sample mean (`sampleMean`), Bessel-corrected sample variance and standard deviation (`besselSampleVariance`, `besselSampleStdDev`), and the degree-$2$ $U$-statistic identity `empiricalUStat_heffernanKernel_two_eq`.
  - Symmetric-pair order-statistic spread (`bickelLehmannOrderSpread`, Equation (1)), pairwise-difference pseudosample and order statistics (`pairwiseDiffPseudosample`, `sortedPairwiseDiffs`), Bickel–Lehmann pairwise spread (`bickelLehmannPairwiseSpread`, Equation (2)), the untrimmed identity `bickelLehmannPairwiseSpread_zero` ($\sqrt{2} s$), the $1/\sqrt{2}$ trimmed standard deviation normalization (`trimmedUStdDev`, `trimmedUStdDev_zero`), and pseudosample-size ratios (`choose_two_div_half_eq_sub_one`, `sq_div_self_pseudosample_ratio`).
  - Structure and $\gamma$-quantile density ordering of the second central moment kernel distribution $\Xi_2$ derived from any unimodal probability density (`secondCentralMomentKernelLaw`, `secondCentralMomentKernelLaw_gamma_ordered_of_isUnimodalPDF`, `secondCentralMomentKernelLaw_gamma_ordered_of_pos_of_isUnimodalPDF`, Theorem 0.1), instantiated on `expMeasure 1` and `gaussianReal 0 1`, together with the $\gamma = 0$ boundary counterexample `secondCentralMomentKernelLaw_gaussianReal_zero_one_zero_boundary_failure`.
- [`Papers/arxiv_2403_14570/CentralMomentKernels.lean`](Papers/arxiv_2403_14570/CentralMomentKernels.lean) (*Robust Estimations of the Central Moments*, lines 147–238):
  - Central moment kernel distribution $\Xi_k$ (`centralMomentKernelLaw`), unbiasedness (`integral_centralMomentKernelLaw`), and ordered-simplex conditioning (`measure_pi_strictMono_eq_inv_factorial`, `map_cond_strictMono_heffernanKernel_eq`).
  - Breakdown-point conversion $\varepsilon = 1 - (1 - \varepsilon_0)^{1/k}$ (`luBreakdownPoint`, `one_sub_pow_luBreakdownPoint`), general $LU$-statistics (`luStatistic`), weighted Hodges–Lehmann central moments (`whlCentralMoment`), Serfling's trimmed $U$-statistic central moment (`trimmedUCentralMoment`), and standardized $\mathrm{WHL}s\mathbf{k}m$ (`whlStdCentralMoment`, `trimmedUStdCentralMoment`).
  - Quasi-mixture slice decomposition (`orderedKernelPairSet`, `orderedKernelSliceSet`, `quasiComponentDensity`) and exact open-interval support $(-\binom{k}{m_k}^{-1}(-\Delta)^k, \frac{1}{k}(-\Delta)^k)$ for $k \ge 3$ (`fst_image_orderedKernelSliceSet_eq_Ioo`, Theorem 0.2), fiberwise summation (`tsum_quasiComponentDensity_eq_slice_sum`), even-degree span-reciprocal comparison (`even_span_reciprocal_gt`), and degree-$3$ middle-coordinate partial-derivative bounds and strict antitonicity (`strictAntiOn_heffernanKernel_three_mid`).
  - Affine equivariance and location invariance of $\Xi_k$ (`centralMomentKernelLaw_map_affine`, `centralMomentKernelLaw_map_add_const`, Theorem 0.3), and location-scale invariance of standardized central moment estimators (`whlStdCentralMoment_affine`, `trimmedUStdCentralMoment_affine`).
- [`Papers/arxiv_2403_14570/CongruentDistributions.lean`](Papers/arxiv_2403_14570/CongruentDistributions.lean) (*Congruent Distribution*, lines 240–250):
  - Symmetry congruence and $U$-congruence (`symmetric_congruent_and_uCongruent_of_eventually`, `symmetric_congruent_and_uCongruent`, Theorem 0.4).
  - Positive-definite location-scale $\gamma$-congruence and $\gamma$-$U$-congruence (`posDef_locationScale_gammaCongruent`, Theorem 0.5), plus stochastic-antitonicity inheritance (`isGammaUCongruentAt_of_quantile_antitoneOn`).
  - Parametric family analyses: Weibull closed-form median/mean formulas, opposite-direction shift between $\alpha = 1$ and $\alpha = 1/2$, and general shape non-congruence (`weibullMeasure_median_lt_and_mean_gt`, `not_isCongruentAt_weibullMeasure_shape`); Pareto interior quantile derivative and shape $\gamma$-$U$-congruence including infinite-mean regimes (`hasDerivAt_quantile_paretoMeasure_shape`, `isGammaUCongruentAt_paretoMeasure_shape`, `paretoMeasure_infinite_mean_and_gammaUCongruent`); generalized Gaussian location, scale, and shape congruence and $U$-congruence; and lognormal scale derivative, congruence at $\gamma = 1$, and non-congruence for $0 \le \gamma < 1$ (`hasDerivAt_quantileAverage_logNormalStdMeasure_scale`, `isCongruentAt_logNormalStdMeasure_scale`, `not_isGammaCongruentAt_logNormalStdMeasure_scale`, `isGammaCongruentAt_logNormalStdMeasure_scale_iff_of_Icc`).
- [`Papers/arxiv_2403_14570/KernelCongruence.lean`](Papers/arxiv_2403_14570/KernelCongruence.lean) (*Congruent Distribution*, Theorem 0.6, line 251):
  - Location-scale transformation of $\Xi_2$ (`secondCentralMomentKernelLaw_map_affine`) and $\gamma$-congruence / $\gamma$-$U$-congruence in location and scale of the second central moment kernel distribution derived from any unimodal probability density (`secondCentralMomentKernelLaw_locationScale_gammaCongruent_of_isUnimodalPDF`, Theorem 0.6), instantiated on exponential and Gaussian location-scale families.

### Reusable `PaperLib` Modules

- `PaperLib.Probability.Unimodal.Basic` & `PaperLib.Probability.Unimodal.HodgesLehmann`: unimodal and symmetric unimodal probability densities/measures on $\mathbb{R}$, affine invariance, the Hodges–Lehmann (1954) difference unimodality theorem, order-conditioned difference laws, and half-squared difference densities.
- `PaperLib.Statistics.CentralMomentKernel.Basic`, `PaperLib.Statistics.CentralMomentKernel.Calculus`, & `PaperLib.Statistics.CentralMomentKernel.Extrema`: Heffernan's (1997) unbiased central moment $U$-statistic kernels $\psi_k$, interval-integral representation, homogeneous affine equivariance, partial-derivative recurrence, two-point boundary evaluations, sharp closed-box bounds, and monotone-slice open-interval images.
- `PaperLib.Statistics.QuantileCongruence.Basic`: asymmetric $\gamma$-quantile averages, symmetric $k$-tuple Hodges–Lehmann quantile means, uniform derivative-sign consistency, and parametric $\gamma$-congruence and $\gamma$-$U$-congruence.
