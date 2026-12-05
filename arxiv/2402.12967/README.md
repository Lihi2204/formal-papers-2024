# Quantifying Privacy via Information Density (`arXiv:2402.12967v1`)

Lean 4 formalization of Leonhard Grosse, Sara Saeidian, Parastoo Sadeghi, Tobias J. Oechtering,
and Mikael Skoglund, *"Quantifying Privacy via Information Density"* (`arXiv:2402.12967v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record boundary-condition discrepancies identified in the compiled LaTeX source of
Leonhard Grosse, Sara Saeidian, Parastoo Sadeghi, Tobias J. Oechtering, and Mikael Skoglund,
*"Quantifying Privacy via Information Density"* (`arXiv:2402.12967v1`), together with the
amended statements and compiling counterexamples in `Papers/arxiv_2402_12967/BoundaryCounterexamples.lean`.

### 1. Closed vs. Strict High-Privacy Endpoint in Corollary 1

- **Source location**: `sections/newrelations.tex`, lines 7–10,
  Corollary 1.
- **Note**: Corollary 1 states that $\epsilon$-PML implies
  $(\epsilon_l(\epsilon), \epsilon)$-ALIP for all $\epsilon \leq \log \frac{1}{1 - p_{\min}}$,
  with $\epsilon_l(\epsilon) = \log \frac{p_{\min}}{1 - e^\epsilon(1 - p_{\min})}$. At the
  boundary $\epsilon = \log \frac{1}{1 - p_{\min}}$, the denominator
  $1 - e^\epsilon(1 - p_{\min})$ vanishes and $\epsilon_l(\epsilon) = +\infty$ (as noted in the
  remark immediately following Corollary 1 in `sections/newrelations.tex`, line 14).
- **Counterexample**: Take $\mathcal{X} = \mathcal{Y} = \mathrm{Fin}\,2$ with the uniform prior
  $P_X(0) = P_X(1) = 1/2$ ($p_{\min} = 1/2$, $\log \frac{1}{1 - p_{\min}} = \ln 2$) and the
  deterministic identity mechanism $P_{Y|X}(y \mid x) = \mathbf{1}_{x = y}$. This mechanism
  satisfies $\ln 2$-PML (`isPML_binaryUniformPrior_idKernel_log_two`), yet $i(1; 0) = -\infty$ so
  it fails $(\varepsilon_l, \ln 2)$-ALIP for every finite $\varepsilon_l \in \mathbb{R}$
  (`counterexample_corr_PML_to_ALIP_boundary` in `Papers/arxiv_2402_12967/BoundaryCounterexamples.lean`).
- **Formalization**: `isALIP_of_isPML` (`Papers/arxiv_2402_12967/InformationDensityBounds.lean`)
  requires the strict inequality $\varepsilon < \log(1 / (1 - p_{\min}(P_X)))$ for finite
  $\varepsilon_l \in \mathbb{R}$, while `minInfoDensity_ge_neg_epsLExt_of_isPML` formalizes the
  full closed range $\varepsilon \le \log(1 / (1 - p_{\min}(P_X)))$ in `EReal` using `epsLExt`.

### 2. Omitted Logarithm in the High-Privacy Threshold of Proposition 3 and Corollary 4

- **Source location**: `sections/mechdesign.tex`, lines 4–7,
  Proposition 3, and lines 14–25, Corollary 4.
- **Note**: Both Proposition 3 and Corollary 4 write the high-privacy condition as
  $\epsilon_u < \frac{1}{1 - p_{\min}}$ instead of $\epsilon_u < \log \frac{1}{1 - p_{\min}}$.
  Because $\log t < t$ for all $t > 0$, the interval
  $[\log \frac{1}{1 - p_{\min}}, \frac{1}{1 - p_{\min}})$ is non-empty for every
  $p_{\min} \in (0, 1)$. For $\epsilon_u$ in this interval,
  $1 - e^{\epsilon_u}(1 - p_{\min}) \le 0$, so $\epsilon_l(\epsilon_u)$ is not a real number and
  the closed-form matrix in Eq. (19) assigns non-positive diagonal entries when
  $\epsilon_u > \log \frac{1}{1 - p_{\min}}$.
- **Counterexample**: Take $\mathcal{X} = \mathcal{Y} = \mathrm{Fin}\,2$ with uniform prior
  $P_X(0) = P_X(1) = 1/2$ ($p_{\min} = 1/2$) and $\varepsilon_u = \ln 2$. Then
  $\varepsilon_u = \ln 2 < 2 = \frac{1}{1 - p_{\min}}$ (`log_two_lt_inv_one_sub_pMin_binaryUniform`).
  Under expected truthful-reporting utility $u(x, y) = \mathbf{1}_{x = y}$, the identity kernel
  `idKernel` is optimal among all $\ln 2$-PML mechanisms with utility $1$
  (`isOptimalPML_binaryUniformPrior_idKernel_truthful`), whereas `idKernel` fails
  $(\varepsilon_l, \ln 2)$-ALIP for every finite $\varepsilon_l \in \mathbb{R}$
  (`counterexample_prop_optimalPML_threshold` in `Papers/arxiv_2402_12967/BoundaryCounterexamples.lean`).
- **Formalization**: `isOptimalALIP_iff_isOptimalPML` and
  `isOptimalALIP_highPrivacyOptimalMechanism` (`Papers/arxiv_2402_12967/MechanismDesign.lean`)
  state both results under the exact high-privacy threshold
  $\varepsilon_u < \log(1 / (1 - p_{\min}(P_X)))$.

## Source & Attribution

- **Title**: *Quantifying Privacy via Information Density*
- **Author(s)**: Leonhard Grosse, Sara Saeidian, Parastoo Sadeghi, Tobias J. Oechtering, Mikael Skoglund
- **Copyright**: Copyright © 2024 Leonhard Grosse, Sara Saeidian, Parastoo Sadeghi, Tobias J. Oechtering, Mikael Skoglund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.12967 (`arXiv:2402.12967v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, theorems, corollaries, examples, and
remarks in the compiled manuscript `template_isit24.tex`
(`arXiv:2402.12967v1`) for finite discrete alphabets under standard Lean axioms:

- **System model & privacy definitions** (Section II): prior extrema `pMin`/`pMax`, Bayesian
  posteriors, extended-real information density `infoDensity` via `ENNReal.log`, $\varepsilon$-LIP
  (`IsLIP`), $(\varepsilon_l, \varepsilon_u)$-ALIP (`IsALIP`), operational and information-density
  pointwise maximal leakage (`pmlOperational`, `pmlInfoDensity`, `pmlOperational_eq_pmlInfoDensity`,
  `IsPML`), and $\varepsilon$-LDP (`IsLDP`).
- **Information-density bounds & privacy-metric implications** (Section III): bidirectional bounds
  between $\max_x i(x; y)$ and $\min_x i(x; y)$ (`minInfoDensity_ge_neg_epsL_of_maxInfoDensity_le`
  and `maxInfoDensity_le_epsU_of_minInfoDensity_ge`), high-privacy implications from $\varepsilon$-PML
  to ALIP (`isALIP_of_isPML` and extended-real boundary version
  `minInfoDensity_ge_neg_epsLExt_of_isPML`), LIP (`isLIP_of_isPML`), and LDP (`isLDP_of_isPML`), and
  the four-way uniform binary equivalence (`binaryUniform_privacy_tfae`).
- **Privacy mechanism design** (Section IV): equivalence between optimal $(\varepsilon_l,
  \varepsilon_u)$-ALIP and $\varepsilon_u$-PML mechanisms in the high-privacy regime
  (`isOptimalALIP_iff_isOptimalPML`), the closed-form optimal mechanism
  `highPrivacyOptimalMechanism`, its sub-convex utility optimality under $\varepsilon_u$-PML
  (`grosse_saeidian_oechtering_optPML`) and $(\varepsilon_l, \varepsilon_u)$-ALIP
  (`isOptimalALIP_highPrivacyOptimalMechanism`), and its binary randomized-response correspondence.
- **Operationalization of lower bounds on information density** (Section V): risk-averse guessing
  leakage (`guessingLeakage`, `maxGuessingLeakage`) and its equivalence with lower bounds on
  $\min_x i(x; y)$ (`maxGuessingLeakage_eq_neg_minInfoDensity`,
  `neg_le_minInfoDensity_iff_maxGuessingLeakage_le`), equivalence with cost-function leakage
  (`exists_cost_guessingLeakage_eq`, `exists_kernel_costLeakage_eq`,
  `maxGuessingLeakage_eq_iSup_costLeakage`), closedness under pre-processing along $U - X - Y$
  (`maxGuessingLeakage_preproc_le`), relations to maximal cost leakage (`maximalCostLeakage`) and
  maximal realizable cost (`maximalRealizableCost`) together with a finite strict-inequality
  witness (`maximalCostLeakage_lt_expectation_maxGuessingLeakage_asymmetricBinary`), and the skewed
  binary QIF counterexample (`maxGuessingLeakage_binarySkewedPrior_eq_top`).

Note: The two illustrative parameter-region plots in Figure 1 (`fig/ALIPfromPML_slimmerBIGfont.pdf`
and `fig/ALIPfromPML_slimmerBIGfont_binary.pdf` in `sections/bounds.tex`) depict numerical curves of
the analytical formulas proved in Propositions 1–2 and Example 1.

## Module Map

- `Papers/arxiv_2402_12967.lean`: Root umbrella module exporting the entire formalization.
- `Papers/arxiv_2402_12967/SystemModel.lean`: Finite-alphabet distributions, Bayesian posteriors,
  extended-real information density, and parameter transformations `epsL`, `epsLExt`, `epsU`.
- `Papers/arxiv_2402_12967/PrivacyMetrics.lean`: Definitions and basic properties of `IsLIP`,
  `IsALIP`, `pmlOperational`, `pmlInfoDensity`, `IsPML`, and `IsLDP`.
- `Papers/arxiv_2402_12967/InformationDensityBounds.lean`: Propositions 1–2, Corollaries 1–3, and
  Example 1 (`binaryUniform_privacy_tfae`).
- `Papers/arxiv_2402_12967/MechanismDesign.lean`: Proposition 3, Corollary 4, and sub-convex
  utility optimality of `highPrivacyOptimalMechanism`.
- `Papers/arxiv_2402_12967/GuessingOperationalization.lean`: Risk-averse guessing leakage and
  Theorem 2.
- `Papers/arxiv_2402_12967/CostOperationalization.lean`: Cost-function leakage, Theorem 3,
  Corollary 5, and Remark 1 (closedness under pre-processing).
- `Papers/arxiv_2402_12967/GlobalLeakage.lean`: Maximal cost leakage, maximal realizable cost,
  Jensen underestimation bound and strict-inequality witness, and the skewed binary QIF example.
- `Papers/arxiv_2402_12967/BoundaryCounterexamples.lean`: Finite-alphabet counterexamples for the
  boundary discrepancies documented in `## Formalization Notes`.
- `## Formalization Notes`: Detailed statement discrepancies and formalization notes.
