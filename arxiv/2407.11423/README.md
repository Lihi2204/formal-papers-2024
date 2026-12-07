# Formalization of *The Grouped Horseshoe distribution and its statistical properties*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Virginia X. He and Matt P. Wand, *"The Grouped Horseshoe distribution and its statistical properties"* (`arXiv:2407.11423`, submitted `2024-07-16`, `ghspapPreSplit.tex`).

## Verification Scope

Every definition and theorem in `Papers.arxiv_2407_11423` is proved completely without `sorry` and depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2407_11423` and are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `MeasureTheory.Measure`, `ProbabilityTheory.multivariateGaussian`, `TauCeti.Probability.multivariateGaussianPDFReal`, `Complex.expIntegralTail`, `Real.expIntegralE1`, `Complex.kummerM`, and `InformationTheory.klDiv`).

## Formalization Notes

Reference source: Virginia X. He and Matt P. Wand, *"The Grouped Horseshoe distribution and its statistical properties"*, `arXiv:2407.11423` (submitted `2024-07-16`, `ghspapPreSplit.tex`).

All five main results (**Result 1** `\label{res:explicDens}`, **Result 2** `\label{res:poleExist}`, **Result 3** `\label{res:robustRes}`, **Result 4** `\label{res:riskRes}`, and **Result 5** `\label{res:threshSide}`) hold as stated and are proved in Lean 4 without modification to their mathematical conclusions.

### Minor Typographical Notes in Compiled TeX

1. **Auxiliary-variable scale exponent in Section 4 (`ghspapPreSplit.tex:524-535`)**:
   In Eq. (`\ref{eq:wetPubHol}`) (`ghspapPreSplit.tex:416`) and Eq. (`\ref{eq:MaineIsland}`) (`ghspapPreSplit.tex:443`), the grouped horseshoe Gaussian scale mixture specifies conditional variance proportional to $\lambda^2$:
   $$\boldsymbol{\theta} \mid \sigma_\theta, \lambda \sim N(\mathbf{0}, \sigma_\theta^2 \lambda^2 \mathbf{I}_d), \qquad \mathfrak{p}(\lambda) = \frac{2 I(\lambda > 0)}{\pi(1 + \lambda^2)}.$$
   In Section 4 (`ghspapPreSplit.tex:524-525` and `532-533`), the display equations for the generalized additive model components omit the square on the local scale parameters, writing $\beta_j \mid \sigma_\beta, \lambda_{\beta j} \stackrel{\mathrm{ind.}}{\sim} N(0, \sigma_\beta^2 \lambda_{\beta j})$ and $\mathbf{u}_j \mid \sigma_{uj}, \lambda_{uj} \stackrel{\mathrm{ind.}}{\sim} N(\mathbf{0}, \sigma_{uj}^2 \lambda_{uj} \mathbf{I}_{K_j})$, before immediately writing the shrinkage factors with $\lambda_{\beta_j}^2$ and $\lambda_{uj}^2$ on lines 540–544:
   $$\gamma_{\beta_j,\mathrm{HS}} \equiv \frac{\lambda_{\beta_j}^2 \sigma_\beta^2}{\sigma_\varepsilon^2 + \lambda_{\beta_j}^2 \sigma_\beta^2}, \qquad \gamma_{u_j,\mathrm{GHS}} \equiv \frac{\lambda_{uj}^2 \sigma_{uj}^2}{\sigma_\varepsilon^2 + \lambda_{uj}^2 \sigma_{uj}^2}.$$
   In accordance with Eq. (`\ref{eq:wetPubHol}`), Eq. (`\ref{eq:MaineIsland}`), and lines 540–544, [`Thresholding.lean`](Papers/arxiv_2407_11423/Thresholding.lean) uses the squared local scale $\lambda^2$ throughout (`ghsShrinkageFactor`).

## Source & Attribution

- **Title**: *The Grouped Horseshoe distribution and its statistical properties*
- **Author(s)**: Virginia X. He, Matt P. Wand
- **Copyright**: Copyright © 2024 Virginia X. He, Matt P. Wand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.11423 (`arXiv:2407.11423v1`, submitted `2024-07-16`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2407_11423.lean`](Papers/arxiv_2407_11423/): Public root module re-exporting all formalization leaves.
- [`Density.lean`](Papers/arxiv_2407_11423/Density.lean): Generalized exponential integral $E_\nu(x)$, half-Cauchy and isotropic Gaussian scale-mixture densities, DLMF 8.19.4 integral identity, **Result 1** and Section 6, $d = 1, 2$ specializations, and probability measure normalization (`isProbabilityMeasure_groupedHorseshoeMeasure`).
- [`PoleAtOrigin.lean`](Papers/arxiv_2407_11423/PoleAtOrigin.lean): Carvalho et al. (2010) Theorem 1 logarithmic lower bounds for $d = 1$, continuity of $E_\nu$ on $[0, \infty)$ for $\nu > 1$ with $E_{(d+1)/2}(0) = 2/(d-1)$, **Result 2**, and Section 7.
- [`ScoreTailRobustness.lean`](Papers/arxiv_2407_11423/ScoreTailRobustness.lean): Humbert bivariate confluent hypergeometric function $\Phi_1$, Gradshteyn–Ryzhik 3.385 Euler integral, corrected Gordy (1998) $\Phi_1$–${}_1F_1$ expansion, marginal density, score function, Tweedie posterior mean identity, **Result 3**, and Section 8.
- [`RiskConvergence.lean`](Papers/arxiv_2407_11423/RiskConvergence.lean): Isotropic Gaussian KL divergence, Barron (1987) / Bhadra et al. (2017) Prop. 1 prior-mass Cesàro-average risk bound, $d = 1$ super-efficient rate $\frac{\log n}{2n} - \frac{\log \log n}{n} + O(1/n)$, $d \ge 2$ radial ball integral and rate $\frac{\log n}{2n} + O(1/n)$, $\boldsymbol{\theta}^0 \ne \mathbf{0}$ inscribed hypercube rate $\frac{d \log n}{2n} + O(1/n)$, **Result 4**, and Section 9.
- [`Thresholding.lean`](Papers/arxiv_2407_11423/Thresholding.lean): Wand & Jones (1993) Gaussian product identity, posterior densities $\mathfrak{p}(\lambda \mid \mathbf{y})$ and $\mathfrak{p}(\boldsymbol{\psi} \mid \mathbf{y})$, **Result 5**, Section 10, shrinkage factor $\gamma_{\mathrm{GHS}}$, zero-thresholding rule, and generalized additive model classification rules.

## Statement-to-Formalization Map (`ghspapPreSplit.tex`)

| Paper Reference | Description | Primary Lean Declaration(s) |
|:--- |:--- |:--- |
| Eq. (`\ref{eq:GilbertGrape}`), Sec. 2 | Scale-mixture model & explicit density $\mathfrak{p}_{\mathrm{HS}, d}(\mathbf{x})$ | `halfCauchyPDFReal`, `groupedHorseshoePDFReal`, `groupedHorseshoeMeasure` |
| **Result 1** (`\ref{res:explicDens}`), Sec. 6 | Scale-mixture integral derivation, $d = 1, 2$ cases, normalization | `integral_Ioi_rpow_mul_exp_neg_div_one_add`, `groupedHorseshoe_scaleMixture_integral`, `groupedHorseshoePDFReal_one`, `groupedHorseshoePDFReal_two`, `isProbabilityMeasure_groupedHorseshoeMeasure` |
| **Result 2** (`\ref{res:poleExist}`), Sec. 3.1, Sec. 7 | Pole at the origin $\lim_{\mathbf{x} \to \mathbf{0}} \mathfrak{p}_{\mathrm{HS}, d}(\mathbf{x}) = \infty$ for $d \ge 1$ | `groupedHorseshoePDFReal_one_gt_log_one`, `groupedHorseshoePDFReal_one_gt_log_four_near_zero`, `tendsto_expIntegralReal_norm_sq_div_two_nhds_zero`, `tendsto_groupedHorseshoePDFReal_nhdsNE_zero` |
| Eqs. (`\ref{eq:GRinteg}`), (`\ref{eq:PhiOneOneFone}`), Sec. 8.1 | Humbert $\Phi_1$, GR 3.385 integral, corrected Gordy ${}_1F_1$ expansion | `humbertPhi1`, `humbertPhi1_eq_euler_integral`, `humbertPhi1_eq_tsum_kummerM` |
| Eqs. (`\ref{eq:Laramie}`), (`\ref{eq:CubsCap}`), (`\ref{eq:pyBCHF}`), (`\ref{eq:suxEggs}`), (`\ref{eq:jjjSuz}`), Sec. 8.2–8.4 | Marginal density $\mathfrak{p}(\mathbf{y})$ and score $\nabla_{\mathbf{y}} \log \mathfrak{p}(\mathbf{y})$ | `ghsScaledMarginalPDFReal`, `ghsScaledMarginalPDFReal_eq_hierarchical_integral`, `hasFDerivAt_log_ghsScaledMarginalPDFReal`, `ghsScaledMarginalPDFReal_eq_humbertPhi1`, `ghsMarginalScore_eq_humbertPhi1`, `ghsMarginalScore_one_eq_kummerM` |
| **Result 3** (`\ref{res:robustRes}`), Sec. 3.2, Sec. 8.5–8.8 | Score tail asymptotic $-\frac{(d+1)\mathbf{y}}{\|\mathbf{y}\|^2}(1 + O(\|\mathbf{y}\|^{-2})) \to \mathbf{0}$, Tweedie identity, and $L^1$ bound $\mathbb{E}\|\mathbf{y} - \mathbb{E}(\boldsymbol{\theta}\mid\mathbf{y})\| \le b_\tau$ | `exists_abs_ghsMarginalD_div_ghsMarginalC_sub_le`, `ghsMarginalScore_tail_asymptotic`, `tendsto_ghsMarginalScore_cobounded`, `ghsPosteriorMean_eq_bayesian_integral`, `ghsPosteriorMean_eq_add_ghsMarginalScore`, `norm_sub_ghsPosteriorMean_eq_norm_ghsMarginalScore`, `exists_marginal_expectation_norm_sub_posteriorMean_le` |
| **Result 4** (`\ref{res:riskRes}`), Sec. 3.3, Sec. 9 | Cesàro-average KL risk $R_n$ rates across $\boldsymbol{\theta}^0 = \mathbf{0}$ ($d=1$ vs $d\ge 2$) and $\boldsymbol{\theta}^0 \ne \mathbf{0}$ | `klDiv_isotropicGaussian_eq`, `ghsCesaroRisk_le_klBall_bound`, `ghsCesaroRisk_zero_one_bound`, `integral_closedBall_zero_groupedHorseshoePDFReal`, `ghsCesaroRisk_zero_two_le_bound`, `ghsCesaroRisk_ne_zero_bound`, `ghsCesaroRisk_rate_summary` |
| **Result 5** (`\ref{res:threshSide}`), Sec. 4, Sec. 10 | Posterior mean $E(\boldsymbol{\psi}\mid\mathbf{y}) = E(\frac{\lambda^2\tau_2^2}{\tau_1^2+\lambda^2\tau_2^2}\mid\mathbf{y})\mathbf{y}$ and GAM classification rules | `gaussian_product_identity`, `integral_Ioi_sideModelLambdaPosteriorPDFReal`, `sideModelPsiPosteriorPDFReal_eq_integral`, `sideModelPsiPosteriorMean_eq`, `ghsShrinkageFactor`, `ghsThresholdZero`, `ghsClassifyGAM` |
