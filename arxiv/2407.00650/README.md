# Formalization of `arXiv:2407.00650v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Romain Pic, Clément Dombry, Philippe Naveau, and Maxime Taillardat, *"Proper Scoring Rules for Multivariate Probabilistic Forecasts based on Aggregation and Transformation"* (`arXiv:2407.00650v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms and no `sorry`.

## Source & Attribution

- **Title**: *Proper Scoring Rules for Multivariate Probabilistic Forecasts based on Aggregation and Transformation*
- **Author(s)**: Romain Pic, Clément Dombry, Philippe Naveau, Maxime Taillardat
- **Copyright**: Copyright © 2024 Romain Pic, Clément Dombry, Philippe Naveau, Maxime Taillardat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00650 (`arXiv:2407.00650v1`); DOI: https://doi.org/10.5194/ascmo-11-23-2025; arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, propositions, corollaries, expected-score identities, propriety and strict-propriety proofs, closed-form Gaussian random field formulas, and analytical Section 5 model results from `arXiv:2407.00650v1` (Sections 1–5 and Appendices A–E) are formalized on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms. Monte Carlo sampling plots and empirical Diebold–Mariano hypothesis-test figures in Section 5 (`figures/*.png`) are numerical simulation visualizations rather than mathematical theorems; the underlying theoretical Gaussian, Student-$t$, anisotropic, and nugget-noised field models, analytical moment rankings, marginal indistinguishability, and variance-reduction identities are proved formally.

All declarations in `Papers/arxiv_2407_00650/` live inside `namespace Papers.arxiv_2407_00650` and are exported via [`Papers/arxiv_2407_00650.lean`](Papers/arxiv_2407_00650/). Nine mathematical discrepancies found in the printed `arXiv:2407.00650v1` TeX (plus one notation note) are documented with formal counterexamples and verified repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source sections | Contents |
| :--- | :--- | :--- |
| [`Framework.lean`](Papers/arxiv_2407_00650/Framework.lean) | Sec. 2.1–2.2, Sec. 3, App. A.1, A.4, C.1, D | Scoring rule interface, Prop. 1–2, Cor. 1–2, SE (`ProbabilityTheory.variance`), Brier score, `Statistics.crps` bridge |
| [`UnivariateScores.lean`](Papers/arxiv_2407_00650/UnivariateScores.lean) | Sec. 2.2, App. A.2–A.3, A.5–A.7 | QS, AE (+ App. A.3 erratum), `Statistics.crps` equivalences & strict propriety, DSS, ESS (`ProbabilityTheory.centralMoment`) |
| [`MultivariateScores.lean`](Papers/arxiv_2407_00650/MultivariateScores.lean) | Sec. 1, Sec. 2.3, Sec. 4.1–4.2, App. B.1–B.2, B.4 | Multivariate SE (`TauCeti.covMatrix`), multivariate DSS via KL divergence, $\mathrm{VS}_p$ (+ Sec. 4.2 erratum) |
| [`EnergyScore.lean`](Papers/arxiv_2407_00650/EnergyScore.lean) | Sec. 2.3, App. B.3 | $\mathrm{ES}_\alpha$, $\alpha = 2$ and $d = 1, \alpha = 1$ reductions, empirical ensemble bridge, characteristic-function strict propriety |
| [`LocalDensityScores.lean`](Papers/arxiv_2407_00650/LocalDensityScores.lean) | Sec. 2.2–2.3, App. A.8–A.9, B.5–B.6 | Univariate/multivariate LogS & HS (+ IBP/propriety & App. A.8/B.5, B.6 errata) |
| [`NormDensityScores.lean`](Papers/arxiv_2407_00650/NormDensityScores.lean) | Sec. 2.2–2.3, App. A.10–A.11, B.7–B.8 | Quadratic, pseudospherical, spherical density scores & measure-level strict propriety (`acLpProbClass`, `posLogAcProbClass`) |
| [`KernelScoringRules.lean`](Papers/arxiv_2407_00650/KernelScoringRules.lean) | Sec. 3, App. C.2 | PSD scoring kernels, Kolmogorov RKHS embeddings, direct propriety from `IsScoringKernel`, repaired Prop. 3 (+ `deltaKernel` erratum) |
| [`GaussianKernelSeries.lean`](Papers/arxiv_2407_00650/GaussianKernelSeries.lean) | Sec. 3, Sec. 4.3, App. C.3 | Gaussian kernel series (+ Sec. 3 sign/prefactor errata), threshold-weighted kernel scores |
| [`HaarWaveletCrps.lean`](Papers/arxiv_2407_00650/HaarWaveletCrps.lean) | Sec. 3, App. C.3 | Brownian-kernel `Statistics.crps` bridge and Haar plateau/triangle Parseval expansion |
| [`SpatialDefs.lean`](Papers/arxiv_2407_00650/SpatialDefs.lean) | Sec. 4.1–4.2, Sec. 5, App. E | `Grid2D`, patch summaries, directed variograms, isotropy transforms, power-exponential field |
| [`SpatialApplications.lean`](Papers/arxiv_2407_00650/SpatialApplications.lean) | Sec. 4.1–4.3, Sec. 5.2–5.4 | Spatial propriety, signed center-of-mass impropriety, threshold indicators, patched ES, $p$VS, mean/FTE reductions |
| [`GaussianSpatialModels.lean`](Papers/arxiv_2407_00650/GaussianSpatialModels.lean) | Sec. 5.1–5.4 | Gaussian & correlated Student-$t_5$ field models (`simStudentField`), SE/DSS rankings, anisotropy (+ Sec. 5.3 erratum), nugget models |
| [`GaussianFieldFormulas.lean`](Papers/arxiv_2407_00650/GaussianFieldFormulas.lean) | App. E | Winkelbauer absolute moment via `Real.kummerM`, closed-form $\mathrm{VS}_p$, $p$VS, $\mathrm{CRPS}_{\mathrm{mean}}$ (+ App. E.3 erratum) |

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source (`main.tex`) of Romain Pic, Clément Dombry, Philippe Naveau, and Maxime Taillardat, *"Proper Scoring Rules for Multivariate Probabilistic Forecasts based on Aggregation and Transformation"* (`arXiv:2407.00650v1`), together with the corresponding compiling counterexamples and repaired statements proved under standard Lean axioms.

1. **Appendix A.3 (`main.tex`, lines 821–822): Unbound quantile level $\alpha$ in expected absolute error**
   - **Printed statement**: Expresses $\mathbb{E}_G[\mathrm{AE}(F, Y)]$ and the excess score $\mathbb{E}_G[\mathrm{AE}(F, Y)] - \mathbb{E}_G[\mathrm{AE}(G, Y)]$ using $2\alpha \int_{\mathbb{R}} (\mathrm{med}(F) - y)\,G(\mathrm{d}y)$ and $(G(\mathrm{med}(F)) - \alpha)$ with an unbound parameter $\alpha$.
   - **Discrepancy**: Because $\mathrm{AE}(F, y) = 2\,\mathrm{QS}_{1/2}(F, y)$ (as stated in line 814), the level $\alpha$ must be instantiated at $\alpha = 1/2$; for any $\alpha \ne 1/2$ with $\mathbb{E}_G[\mathrm{med}(F) - Y] \ne 0$ or $\mathrm{med}(F) \ne \mathrm{med}(G)$, both right-hand sides fail to match $\mathbb{E}_G[\mathrm{AE}(F, Y)]$.
   - **Counterexample & Repair (`UnivariateScores.lean`)**: `exists_expectedScore_absoluteErrorScore_unbound_alpha_counterexample` gives a counterexample at $\alpha = 1/4$, $F = \delta_1$, and $G = \delta_0$. The repaired identities are proved at $\alpha = 1/2$ in `expectedScore_absoluteErrorScore_split` and `expectedScore_absoluteErrorScore_sub`.

2. **Section 3, Eqs. (15)–(16) (`main.tex`, lines 343 and 347): Positive orientation sign in kernel scoring rule definition**
   - **Printed statement**: Defines $\mathrm{S}_\rho(F, \bm{y}) = \mathbb{E}_F[\rho(\bm{X}, \bm{y})] - \frac{1}{2}\mathbb{E}_F[\rho(\bm{X}, \bm{X}')] - \frac{1}{2}\rho(\bm{y}, \bm{y})$ (and analogously for ensemble forecasts in Eq. (16)), while Section 2.1 states the paper uses the negative-oriented convention.
   - **Discrepancy**: With the positive-oriented sign, $\mathbb{E}_G[\mathrm{S}_\rho^{\mathrm{lit}}(F, Y)]$ is *maximized* rather than minimized at $F = G$, contradicting the stated propriety and Proposition 3 (`main.tex`, line 357; proved in Appendix C.2–C.3, lines 1082–1084 and 1115).
   - **Counterexample & Repair (`KernelScoringRules.lean`, `GaussianKernelSeries.lean`)**: `exists_literalPrintedKernelScore_not_proper_gaussianKernel` proves that for the Gaussian kernel $\rho(x_1, x_2) = \exp(-(x_1 - x_2)^2/2)$ and Dirac forecasts $F = \delta_1$, $G = \delta_0$, the literal printed expression satisfies $\mathbb{E}_G[\mathrm{S}_\rho^{\mathrm{lit}}(F, Y)] < \mathbb{E}_G[\mathrm{S}_\rho^{\mathrm{lit}}(G, Y)]$. `kernelScoringRule` formalizes the negatively-oriented kernel score matching Proposition 3 and Appendix C.2–C.3.

3. **Section 3 (`main.tex`, line 365): Omitted factor $1/2$ in kernel series display**
   - **Printed statement**: Rewrites Proposition 3 (`main.tex`, line 357) as $\mathrm{S}_\rho(F, \bm{y}) = \sum_{l \ge 1} (\mathbb{E}_F[T_l(\bm{X})] - T_l(\bm{y}))^2$.
   - **Discrepancy**: As established in Proposition 3 (line 357) and Appendix C.2–C.3 (lines 1087–1088, 1118), the series carries a factor of $1/2$.
   - **Counterexample & Repair (`GaussianKernelSeries.lean`)**: `exists_line365_missing_half_counterexample` proves for the Gaussian kernel at $F = \delta_0$ and $y = 1$ that $\mathrm{S}_\rho(\delta_0, 1) = 1 - \mathrm{e}^{-1/2} > 0$ equals $\frac{1}{2}\sum_{l=0}^\infty (\mathbb{E}_F[T_l(X)] - T_l(y))^2$ and is strictly less than the unscaled sum. The repaired expansions are proved in `kernelScoringRule_eq_half_tsum_transform_univariateSE` (`KernelScoringRules.lean`) and `kernelScoringRule_gaussianScoringKernel_eq_tsum` (`GaussianKernelSeries.lean`).

4. **Section 4.2 (`main.tex`, line 460): Omitted exponent $p$ on $|y_i - y_j|^p$ in variogram score display**
   - **Printed statement**: Prints $\mathrm{VS}_p(F, \bm{y}) = \sum_{i,j=1}^d w_{ij} (\mathbb{E}_F[|X_i - X_j|^p] - |y_i - y_j|)^2$, missing the exponent $p$ on $|y_i - y_j|$.
   - **Discrepancy**: Both Eq. (14) (`main.tex`, line 232) and Appendix B.4 (line 994) define $\mathrm{VS}_p$ with $|y_i - y_j|^p$, which is also required for $\mathrm{VS}_p$ to equal $\sum_{i,j} w_{ij} \mathrm{SE}_{\gamma_{ij}^p}(F, \bm{y})$ and to be proper.
   - **Counterexample & Repair (`MultivariateScores.lean`)**: `exists_variogramScore_line460_exponent_counterexample` witnesses the mismatch at $d = 2$, $p = 2$, unit weights $w_{ij} = 1$, $\bm{y} = (0, 2)$, and $F = \delta_{\bm{y}}$. Both `variogramScore` and `variogramScore_eq_sum_transform_univariateSE` use $|y_i - y_j|^p$.

5. **Section 5.3 (`main.tex`, line 633): Quadratic form $(s - s')^\top A (s - s')$ in place of Euclidean seminorm $\|A(s - s')\|_2$**
   - **Printed statement**: Defines the anisotropic covariance $\exp(-\|s - s'\|_A / \lambda_0)$ with $\|s - s'\|_A = (s - s')^\top A (s - s')$ and $A = \bigl[\begin{smallmatrix} \cos\theta & -\sin\theta \\ \rho\sin\theta & \rho\cos\theta \end{smallmatrix}\bigr]$.
   - **Discrepancy**: The non-symmetric bilinear expression $(s - s')^\top A (s - s')$ can take negative values (breaking positive semidefiniteness of the covariance matrix) and equals $(u_1^2 + u_2^2)\cos\theta \ne \|u\|_2$ when $\rho = 1$, $\theta \ne 0$ (failing to recover the isotropic model).
   - **Counterexamples & Repair (`GaussianSpatialModels.lean`)**: `not_posSemidef_literalAnisotropicCovMatrix_largeAngle` proves failure of positive semidefiniteness on `Grid2D 20` at $\lambda_0 = 3$, $\rho_0 = 2$, $\theta_{\mathrm{large}} = \pi/2$; `literalAnisotropicCovMatrix_isotropic_ratio_ne_powerExpCovMatrix` proves failure to match the isotropic covariance at $\rho = 1$, $\theta_0 = \pi/4$. Replacing $(s - s')^\top A(s - s')$ by `anisotropicNorm ρ θ u = ‖A u‖_2` restores positive semidefiniteness (`posSemidef_repairedAnisotropicCovMatrix`) and exact isotropic recovery at $\rho = 1$ (`repairedAnisotropicCovMatrix_isotropic_eq_powerExpCovMatrix`).

6. **Appendices A.8 & B.5 (`main.tex`, lines 895–900 and 1004–1010): Sign and distribution argument of Shannon entropy**
   - **Printed statement**: States $\mathbb{E}_G[\mathrm{LogS}(F, Y)] = D_{\mathrm{KL}}(G \parallel F) + \mathrm{H}(F)$ with $\mathrm{H}(F) = \int f(y)\log f(y)\,\mathrm{d}y$.
   - **Discrepancy**: Because $\int g(y)\log(g(y)/f(y))\,\mathrm{d}y - \int g(y)\log g(y)\,\mathrm{d}y = -\int g(y)\log f(y)\,\mathrm{d}y$, the additive term is the differential entropy $\mathrm{H}(G) = -\int g(y)\log g(y)\,\mathrm{d}y$ of the *observation* distribution $G$ (with the opposite sign), not $\int f(y)\log f(y)\,\mathrm{d}y$.
   - **Counterexample & Repair (`LocalDensityScores.lean`)**: `exists_logDensityScore_literal_appendix_counterexample` proves that for the uniform density $f = g = \frac{1}{2}\mathbf{1}_{[0, 2]}$, $\mathbb{E}_G[\mathrm{LogS}(F, Y)] = \log 2 \ne -\log 2 = D_{\mathrm{KL}}(G \parallel F) + \mathrm{H}_{\mathrm{lit}}(F)$. The corrected identity is proved in `densityExpectedScore_logDensityScore`.

7. **Appendix B.6 (`main.tex`, line 1020): Duplicated density factor $g(y)$ in expected multivariate Hyvärinen score**
   - **Printed statement**: Writes $\mathbb{E}[\mathrm{HS}(F, \bm{Y})] = \int_{\mathbb{R}^d} g(y) \langle \nabla\log f(y) - 2\nabla\log g(y), \nabla\log f(y) \rangle g(y)\,\mathrm{d}y$.
   - **Discrepancy**: The integrand contains a duplicated factor $g(y)$ on both sides of the inner product; only a single factor of $g(y)$ should appear.
   - **Counterexample & Repair (`LocalDensityScores.lean`)**: `exists_hyvarinenScore_literal_appendixB6_counterexample` proves that for the 1D standard Gaussian density $f = g$, the true expectation equals $-1$ whereas the literal printed double-$g(y)$ integral is strictly greater than $-1$. The repaired identity is proved in `densityExpectedScore_hyvarinenScore_eq_repaired`.

8. **Appendix E.3 (`main.tex`, line 1229): Omitted reciprocal patch cardinality $1/|P|$ in spatial patch-mean Gaussian law**
   - **Printed statement**: States $\mathrm{mean}_P(F) \sim \mathcal{N}\bigl(\sum_{s \in P} \mu_s, \frac{\sigma^2}{|P|^2}\sum_{s, s' \in P} \exp(-(\|s - s'\|/\lambda)^\beta)\bigr)$.
   - **Discrepancy**: While the variance includes the $1/|P|^2$ normalization of $\mathrm{mean}_P(\bm{X}) = \frac{1}{|P|}\sum_{s \in P} X_s$, the mean omits the corresponding factor $1/|P|$.
   - **Counterexample & Repair (`GaussianFieldFormulas.lean`)**: `exists_patchMean_line1229_missing_inv_card_counterexample` shows that on `Grid2D 20` with a $2 \times 2$ patch $P$ ($|P| = 4$) and constant mean $\mu_s = 0.255$, the true pushforward law of `patchMean P` is $\mathcal{N}(0.255, \sigma_P^2)$ (`map_patchMean_powerExpGaussianField`) rather than $\mathcal{N}(1.02, \sigma_P^2)$.

9. **Section 3, Proposition 3 (`main.tex`, lines 354–361): Omitted separability/continuity hypothesis in countable kernel series representation**
   - **Printed statement**: Claims that for every measurable symmetric positive semidefinite kernel $\rho$ on $\mathbb{R}^d$, there exists a countable sequence of transformations $(T_l)_{l \ge 1}$ satisfying $\mathrm{S}_\rho(F, \bm{y}) = \frac{1}{2}\sum_{l \ge 1} \mathrm{SE}(T_l(F), T_l(\bm{y}))$ for all $F \in \mathcal{P}_\rho$ and $\bm{y} \in \mathbb{R}^d$.
   - **Discrepancy**: Choosing an orthonormal sequence $(T_l)_{l \ge 1}$ in Appendix C.2 (`main.tex`, line 1085) requires the associated RKHS $\mathcal{H}_\rho$ to be separable, which need not hold for general measurable PSD kernels without continuity or separability hypotheses. For the indicator kernel $\delta(x_1, x_2) = \mathbf{1}_{\{x_1 = x_2\}}$ on $\mathbb{R}$, $\delta$ is measurable, symmetric, and PSD with $\mathcal{P}_\delta = \mathcal{P}(\mathbb{R})$, yet $\mathrm{S}_\delta(\delta_x, y) = \mathbf{1}_{\{x \ne y\}}$ cannot equal $\frac{1}{2}\sum_{l \in \mathbb{N}} (T_l(x) - T_l(y))^2$ for any sequence $(T_l)_{l \in \mathbb{N}}$ because $\ell^2(\mathbb{N})$ is separable whereas $\mathbb{R}$ is uncountable.
   - **Counterexample & Repair (`KernelScoringRules.lean`)**: `isScoringKernel_deltaKernel` and `not_exists_nat_series_representation_deltaKernel` witness the failure of Proposition 3 for `deltaKernel`. The repaired statement `exists_nat_series_representation_of_continuous_scoringKernel` derives the $\mathbb{N}$-indexed series decomposition directly from `IsScoringKernel ρ` together with joint continuity `Continuous (Function.uncurry ρ)` on any second-countable topological measurable space (allowing zero padding when the RKHS is finite-dimensional).

### Notation Note

- In Section 3 (`main.tex`, line 389), the final term of the CRPS wavelet expansion prints $T(2^m y - l)$ without the superscript `1`, whereas line 384 and Appendix C.3 (line 1139) define $T^1_{l,m}(x) = 2^{-m/2} T^1(2^m x - l)$. `HaarWaveletCrps.lean` (`crps_eq_tsum_plateau_add_triangle`) formalizes $T^1(2^m y - l)$ consistently with lines 384, 388, and 1139.
