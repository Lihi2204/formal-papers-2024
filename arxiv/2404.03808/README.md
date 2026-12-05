# The Emergence of the Normal Distribution in Deterministic Chaotic Maps (`arXiv:2404.03808v1`)

Lean 4 formalization of the analytical definitions, dynamical identities, autocovariance and variance formulas, fat-tailed invariant measures, and asymptotic Kullback–Leibler divergence expansions from Damián H. Zanette and Inés Samengo, *The Emergence of the Normal Distribution in Deterministic Chaotic Maps* (`arXiv:2404.03808v1`).

## Formalization Notes

The notes below record two algebraic discrepancies identified in the compiled LaTeX source of Damián H. Zanette and Inés Samengo, *The Emergence of the Normal Distribution in Deterministic Chaotic Maps* (`arXiv:2404.03808v1`, *Entropy* 2024, 26(1), 51; `main.tex`), together with machine-checked counterexamples and corrected formulas under standard Lean axioms.

### 1. Swapped Standard Deviations in Equation `(\ref{eq:dklgauss})` (`main.tex:150-152`)

- **Compiled source statement**: In Section 2 (`main.tex:141, 150-152`), after defining $D_G \equiv D(\rho_{s_N} \Vert G_{\sigma_s})$ (`main.tex:141`) and $D_{G_N} \equiv D(\rho_{s_N} \Vert G_{\sigma_{s_N}})$ (`main.tex:143`), the paper states that once $\rho_{s_N}$ is approximately Gaussian, its KLD with $G_{\sigma_s}$ is given by
  $$D_G \approx \log_2 \left(\frac{\sigma_{s_N}}{\sigma_{s}}\right) + \frac{1}{2 \ln 2} \frac{\sigma_s^2 - \sigma_{s_N}^2}{\sigma_{s_N}^2}.$$
- **Note**: For two centered Gaussians $G_{\sigma_1}$ and $G_{\sigma_2}$ ($\sigma_1, \sigma_2 > 0$), the base-2 Kullback–Leibler divergence is
  $$D_2(G_{\sigma_1} \Vert G_{\sigma_2}) = \int_{\mathbb{R}} G_{\sigma_1}(s) \log_2 \frac{G_{\sigma_1}(s)}{G_{\sigma_2}(s)} \, \mathrm{d}s = \log_2\left(\frac{\sigma_2}{\sigma_1}\right) + \frac{1}{2 \ln 2}\frac{\sigma_1^2 - \sigma_2^2}{\sigma_2^2}.$$
  Equation `(\ref{eq:dklgauss})` swaps $\sigma_{s_N}$ and $\sigma_s$, which instead evaluates the reverse divergence $D_2(G_{\sigma_s} \Vert G_{\sigma_{s_N}})$. Under the two-stage Pythagorean decomposition $D_2(\rho_{s_N} \Vert G_{\sigma_s}) = D_2(\rho_{s_N} \Vert G_{\sigma_{s_N}}) + D_2(G_{\sigma_{s_N}} \Vert G_{\sigma_s})$ (`klDivBase2_twoStage_gaussian`), the variance-adjustment term is $D_2(G_{\sigma_{s_N}} \Vert G_{\sigma_s}) = \log_2(\sigma_s / \sigma_{s_N}) + (2 \ln 2)^{-1}(\sigma_{s_N}^2 - \sigma_s^2)/\sigma_s^2$. (To second order in $N_0 / N$, both expressions share the same leading term $N_0^2 / (4 \ln 2 \cdot N^2)$ in Equation `(\ref{eq:predicciongaussiana})`.)
- **Formalization & Counterexample**:
  - **Corrected identities** (`klDivBase2_gaussianCenterMeasure` and `klDivBase2_twoStage_gaussian` in [`Papers/arxiv_2404_03808/Definitions.lean`](Papers/arxiv_2404_03808/Definitions.lean)): prove the exact formula for $D_2(G_{\sigma_1} \Vert G_{\sigma_2})$ and the two-stage decomposition for any centered probability measure $P$ with finite second moment and variance $\sigma_N^2 > 0$.
  - **Counterexample** (`errata_dklgauss_swap_counterexample` in [`Papers/arxiv_2404_03808/Definitions.lean`](Papers/arxiv_2404_03808/Definitions.lean)): proves that for $\sigma_{s_N} = 1$ and $\sigma_s = 2$,
    $$D_2(G_1 \Vert G_2) \ne \log_2\left(\frac{1}{2}\right) + \frac{1}{2 \ln 2}\frac{2^2 - 1^2}{1^2},$$
    since the left-hand side equals $1 - \frac{3}{8 \ln 2} \approx 0.4590$ whereas the right-hand side equals $-1 + \frac{3}{2 \ln 2} \approx 1.1640$.

### 2. Missing $(2 \ln 2)^{-1}$ Prefactor in Equation `(\ref{appB4})` (`main.tex:420-424`)

- **Compiled source statement**: In Appendix B (`main.tex:420-424`), writing $\rho_s(s) = G_{\sigma_x}(s) + \Delta\rho_s(s)$ with $\int_{\mathbb{R}} \Delta\rho_s(s)\,\mathrm{d}s = 0$, the paper expands the base-2 Kullback–Leibler divergence as
  $$\begin{aligned}
  D_{\mathrm{random}} = D(\rho_s \Vert G_{\sigma_x}) &= \int \bigl[G_{\sigma_x}(s) + \Delta\rho_s(s)\bigr] \log_2 \left[1 + \frac{\Delta\rho_s(s)}{G_{\sigma_x}(s)}\right] \mathrm{d}s \\
  &\approx \int \bigl[G_{\sigma_x}(s) + \Delta\rho_s(s)\bigr] \frac{\Delta\rho_s(s)}{G_{\sigma_x}(s)} \, \mathrm{d}s = \int \frac{[\Delta\rho_s(s)]^2}{G_{\sigma_x}(s)} \, \mathrm{d}s.
  \end{aligned}$$
- **Note**: Using the Taylor expansion $\log_2(1 + u) = (\ln 2)^{-1}\bigl(u - \tfrac{1}{2}u^2 + O(u^3)\bigr)$ for $u = \Delta\rho_s(s)/G_{\sigma_x}(s)$ gives
  $$(1 + u)\log_2(1 + u) = \frac{1}{\ln 2}\left(u + \frac{1}{2}u^2 + O(u^3)\right).$$
  Because $\int_{\mathbb{R}} \Delta\rho_s(s)\,\mathrm{d}s = 0$, the linear term integrates to zero and the quadratic term yields the leading contribution
  $$D_2(G_{\sigma_x} + \Delta\rho_s \Vert G_{\sigma_x}) = \frac{1}{2 \ln 2} \int_{\mathbb{R}} \frac{[\Delta\rho_s(s)]^2}{G_{\sigma_x}(s)} \, \mathrm{d}s + O\!\left(\int_{\mathbb{R}} \frac{|\Delta\rho_s(s)|^3}{G_{\sigma_x}(s)^2}\,\mathrm{d}s\right).$$
  Replacing $\log_2(1 + u)$ by $u$ omits both the base-2 conversion factor $(\ln 2)^{-1}$ and the second-order $-\tfrac{1}{2}u^2$ term, overstating the leading quadratic coefficient by a factor of $2 \ln 2 \approx 1.3863$. The qualitative $O(N^{-1})$ and $O(N^{-2})$ decay exponents deduced immediately afterward (`main.tex:425`) remain unaffected.
- **Formalization & Counterexample**:
  - **Corrected bound and asymptotics** (`abs_klDivBase2_density_sub_chiSq_le`, `tendsto_nat_mul_klDivBase2_density_asymmetric`, and `tendsto_nat_sq_mul_klDivBase2_density_symmetric` in [`Papers/arxiv_2404_03808/FatTailAndRandomKLD.lean`](Papers/arxiv_2404_03808/FatTailAndRandomKLD.lean)): prove the quantitative cubic remainder estimate around $(2\ln 2)^{-1}\int (\Delta\rho_s)^2 / G_{\sigma_x}$ and deduce the exact $N^{-1}$ (asymmetric) and $N^{-2}$ (symmetric) limits with prefactor $(2\ln 2)^{-1}$.
  - **Counterexample** (`errata_appB4_factor_discrepancy` in [`Papers/arxiv_2404_03808/FatTailAndRandomKLD.lean`](Papers/arxiv_2404_03808/FatTailAndRandomKLD.lean)): proves that for every positive density $G$ and zero-mean perturbation $\Delta$ with $\int \Delta^2 / G \ne 0$, the paper's integral $\int (G + \Delta)(\Delta / G)$ equals $\int \Delta^2 / G$, which strictly differs from $(2 \ln 2)^{-1} \int \Delta^2 / G$ because $(2 \ln 2)^{-1} < 1$.

## Source & Attribution

- **Title**: *The Emergence of the Normal Distribution in Deterministic Chaotic Maps*
- **Author(s)**: Damián H. Zanette, Inés Samengo
- **Copyright**: Copyright © 2024 Damián H. Zanette, Inés Samengo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03808 (`arXiv:2404.03808v1`); DOI: https://doi.org/10.3390/e26010051; Entropy 2024, 26(1), 51
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable mathematical definitions, analytical derivations, and asymptotic expansions in `arXiv:2404.03808v1` (Sections 2–5 and Appendices A–B) are formalized and machine-checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Core definitions, Green–Kubo formulas, and two-stage KLD (`Papers/arxiv_2404_03808/Definitions.lean`)**:
  - Invariant density measures (`densityMeasure`, `IsInvariantDensity`), Frobenius–Perron pushforward invariance (`measurePreserving_of_isInvariantDensity`, `\ref{rho}`), and density moments (`densityMean`, `densityVariance`, `\ref{valmed}`).
  - Centered `N^{-1/2}`-normalized partial sums (`normalizedSum`, `\ref{sN}`), the two-dimensional skew-product map (`skewProductMap`, `\ref{2dimmap}`), and its exact orbit identity (`skewProductMap_iterate_normalizedSum`).
  - Lag-`k` autocovariances (`autocovariance`, `\ref{appA1}`), the finite-`N` Green–Kubo variance formula (`greenKubo_finite`, `\ref{GK1}`), and its `N → ∞` limit (`tendsto_sumVariance_asymptotic`, `\ref{GK2}`).
  - Base-2 Kullback–Leibler divergence (`klDivBase2`, `\ref{KL}`), centered Gaussian density and measure (`gaussianDensity`, `gaussianCenterMeasure`, `\ref{normal}`), exact Gaussian-to-Gaussian KLD (`klDivBase2_gaussianCenterMeasure`), the two-stage variance-adjustment identity (`klDivBase2_twoStage_gaussian`, `\ref{eq:dklgauss}`), and a counterexample (`errata_dklgauss_swap_counterexample`) documenting the swapped standard deviations in Equation `(\ref{eq:dklgauss})`.
- **Generalized Bernoulli map (`Papers/arxiv_2404_03808/BernoulliMap.lean`)**:
  - Generalized Bernoulli map `x ↦ {m x}` (`bernoulliMap`, `Dynamics.betaMap (m : ℝ)`, `\ref{Bernoulli}`), uniform invariant density on `[0, 1)` (`bernoulliDensity`, `isInvariantDensity_bernoulli`, `\ref{rhoB}`), identification with `TauCeti.Probability.uniformMeasure 0 1` and `Dynamics.parryMeasure (m : ℝ)`, mean `1 / 2`, variance `1 / 12`, and Lyapunov exponent `\ln m` (`lyapunovExponent_betaMap`).
  - Exact piecewise-linear `k`-fold iterate on `[j / m^k, (j + 1) / m^k)` (`betaMap_iterate_on_subinterval`, `\ref{appA2}`) and exponential lag-`k` autocovariance `c_k = (1 / 12) m^{-k}` (`autocovariance_betaMap`, `\ref{appA3}`).
  - Exact finite-`N` variance (`sumVariance_betaMap`, `\ref{sigmasB}`), large-`N` expansion with `N_0 = 2m / (m^2 - 1)` (`bernoulliN0`, `sumVariance_betaMap_sub_asympApprox`, `\ref{eq:sigdeene}`), asymptotic variance `(1 / 12)(m + 1)/(m - 1)` (`tendsto_sumVariance_betaMap`), and second-order KLD expansion `D_G ≈ N_0^2 / (4 \ln 2 \cdot N^2)` (`klDivBase2_bernoulli_gaussian_sub_bound`, `tendsto_sq_mul_klDivBase2_bernoulli_gaussian`, `\ref{eq:predicciongaussiana}`).
- **Logistic map (`Papers/arxiv_2404_03808/LogisticMap.lean`)**:
  - Full logistic map `x ↦ 4 x (1 - x)` (`Dynamics.fullLogisticMap`, `\ref{logistic}`), arcsine invariant density `[\pi\sqrt{x(1-x)}]^{-1}` (`TauCeti.Probability.arcsinePDFReal`, `isInvariantDensity_fullLogisticMap_arcsinePDFReal`, `\ref{rhologistic}`) proved via Ulam–von Neumann semiconjugacy from the tent map (`measurePreserving_tentMap_uniformMeasure`, `map_uniformMeasure_ulamVonNeumannMap`), mean `1 / 2`, and variance `1 / 8`.
  - Exact trigonometric iterate `f^{[t]}(\sin^2 \xi_0) = \sin^2(2^t \xi_0)` (`fullLogisticMap_iterate_sin_sq`, `\ref{appA4}`), orthogonal trigonometric and `arcsin` integrals (`integral_sin_sq_mul_sin_sq`, `integral_sqrt_div_one_sub_mul_sin_sq_arcsin`, `\ref{appA5}`), vanishing lag-`k` autocovariances for all `k ≥ 1` (`autocovariance_fullLogisticMap_arcsineMeasure_eq_zero`), and constant variance `\sigma_{s_N}^2 = \sigma_s^2 = 1 / 8` (`sumVariance_fullLogisticMap_arcsineMeasure`, `\ref{appA6}`).
  - Asymmetry of two-term partial sums around `1 / 2` despite symmetry of both `f` and `\rho_x` (`twoTermSum_not_even_about_half`, `twoTermSum_not_odd_about_half`, `integral_cubed_normalizedSum_two_fullLogisticMap_arcsineMeasure`), and the period-3 saddle-node bifurcation parameter `\lambda_3 = 1 + 2\sqrt{2}` (`periodThreeThreshold`, `periodThreeThreshold_bounds`).
- **Fat-tailed invariant distributions and random-sampling KLD decay (`Papers/arxiv_2404_03808/FatTailAndRandomKLD.lean`)**:
  - Centered Cauchy density (`cauchyDensity`, `\ref{Cauchian}`), characteristic function `Q_{\gamma_s}(k) = \exp(-\gamma_s |k|)` (`charFun_cauchyMeasure_centered`), and `\alpha`-stable normalized partial sums (`stableNormalizedSum`, `\ref{sNa}`).
  - Piecewise-hyperbolic transformation `\tau` (`fatTailTransform`, `\ref{tau}`), fat-tailed invariant density `\rho_x(x) = 1/(2(1 + |x|)^2)` (`fatTailDensity`, `fatTailMeasure`, `\ref{rhoC}`), pushforward invariance under the coupled Bernoulli–Cauchy map (`coupledFatTailMap`, `map_uniformMeasure_fatTailTransform`, `map_coupledFatTailMap_uniform`, `\ref{Cauchy}`), divergence of first and second moments (`not_integrable_id_mul_fatTailDensity`, `not_memLp_two_fatTailMeasure`), vanishing symmetric principal value (`integral_symm_id_mul_fatTailDensity`), small-frequency characteristic asymptotics yielding dispersion `\gamma_s = \pi / 2` (`tendsto_one_sub_charFun_fatTailMeasure_div_abs`), and i.i.d. Cauchy convergence (`tendsto_charFun_iid_fatTail_sum`).
  - Appendix B self-convolution characteristic function identity (`charFun_map_normalizedSum_iid`, `\ref{appB1}`), cumulant scaling (`cumulant_normalizedSum_iid`, `cumulant_odd_eq_zero_of_map_neg`, `\ref{appB2}`–`\ref{appB3}`), quantitative chi-squared KLD expansion (`abs_klDivBase2_density_sub_chiSq_le`, `\ref{appB4}`), `O(N^{-1})` vs. `O(N^{-2})` random-sampling KLD decay (`tendsto_nat_mul_klDivBase2_density_asymmetric`, `tendsto_nat_sq_mul_klDivBase2_density_symmetric`), and a witness (`errata_appB4_factor_discrepancy`) for the missing `(2 \ln 2)^{-1}` prefactor in Equation `(\ref{appB4})`.

Numerical Monte Carlo simulations, `10^3`-bin histogram estimations, power-law regression fits (`\alpha \approx \sqrt{14}`, `D_C \sim N^{-0.68}`), and intermittent logistic-map simulations at `\lambda = 3.828` (Figures 1–9) are empirical experiments rather than mathematical theorems and are outside the scope of formal proof.

## Module Structure

- `Papers/arxiv_2404_03808.lean`: root umbrella module re-exporting all formalization files under `namespace Papers.arxiv_2404_03808`.
- `Papers/arxiv_2404_03808/Definitions.lean`: Section 2 general definitions, Green–Kubo identities, two-stage KLD decomposition, and Equation `(\ref{eq:dklgauss})` formalization note counterexample.
- `Papers/arxiv_2404_03808/BernoulliMap.lean`: Section 3 and Appendix A generalized Bernoulli map results.
- `Papers/arxiv_2404_03808/LogisticMap.lean`: Section 4 and Appendix A logistic map results.
- `Papers/arxiv_2404_03808/FatTailAndRandomKLD.lean`: Section 5 and Appendix B fat-tailed Cauchy map and random-sampling KLD asymptotics.
- `## Formalization Notes`: documented algebraic discrepancies in Equations `(\ref{eq:dklgauss})` and `(\ref{appB4})`.
