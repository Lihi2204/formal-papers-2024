# Super-Resolved Anomalous Diffusion (`arXiv:2410.18133v4`)

Lean 4 formalization of the mathematical definitions, identities, moment expansions, transfer-density reductions, and statistical distance bounds in:

> Yann Lanoiselée, Gianni Pagnini, Agnieszka Wyłomańska, *Super-resolved anomalous diffusion: deciphering the joint distribution of anomalous exponent and diffusion coefficient*, `arXiv:2410.18133v4` (*Phys. Rev. Lett.* **135**, 137101, 2025).

## Formalization Notes

During formalization of Yann Lanoiselée, Gianni Pagnini, and Agnieszka Wyłomańska, *Super-resolved anomalous diffusion: deciphering the joint distribution of anomalous exponent and diffusion coefficient* (`arXiv:2410.18133v4`, `main_arXiv_Final_2col.tex`), three minor formula discrepancies were identified in the compiled LaTeX source. Each is recorded below together with a compiling Lean 4 verification and the exact amended statement.

### 1. Conditional Expectation `⟨D̂ | α̂⟩` in Eq. (13) (`eq:relation_D_alpha_exp`, line 293)

- **Source location**: `main_arXiv_Final_2col.tex`, Main Text, Eq. (13) (`eq:relation_D_alpha_exp`, line 293).
- **Note**: Assuming $(\hat{\alpha}, \hat{Y})$ are jointly Gaussian and $\hat{Y} = \ln(2\hat{D})$, the paper writes
  $$\langle \hat{D} \mid \hat{\alpha} \rangle = \frac{1}{2} \exp\!\left[\kappa(\hat{\alpha} - \langle\hat{\alpha}\rangle) + \langle\hat{Y}\rangle\right], \qquad \kappa = \frac{\langle \hat{\alpha}^* \hat{Y}^* \rangle}{\mathrm{var}(\hat{\alpha})},$$
  which substitutes the conditional expectation $\langle \hat{Y} \mid \hat{\alpha} \rangle = \langle \hat{Y} \rangle + \kappa(\hat{\alpha} - \langle\hat{\alpha}\rangle)$ directly into $\frac{1}{2}\exp(\cdot)$. Because $\hat{Y} \mid \hat{\alpha}$ is Gaussian with conditional variance $\sigma_Y^2 (1 - \rho^2)$, the conditional expectation of $\hat{D} = \frac{1}{2}\exp(\hat{Y})$ carries the log-normal variance factor $\exp\!\left(\frac{1}{2}\sigma_Y^2 (1 - \rho^2)\right)$ (matching the unconditional log-normal mean formula $\langle \hat{D} \rangle = \frac{1}{2}\exp(\langle \hat{Y} \rangle + \frac{1}{2}\mathrm{var}(\hat{Y}))$ given in Supplementary Materials Section IV, line 734).
- **Counterexample**: For $\langle \hat{\alpha} \rangle = 0$, $\langle \hat{Y} \rangle = 0$, $\mathrm{var}(\hat{\alpha}) = 1$, $\mathrm{var}(\hat{Y}) = 1$, $\rho = 0$, and $\hat{\alpha} = 0$, the plug-in expression evaluates to $1/2$, whereas the exact conditional Gaussian expectation evaluates to $\frac{1}{2} e^{1/2} \ne 1/2$ (verified in `Papers.arxiv_2410_18133.condExpDHatGivenAlphaHat_plugIn_ne_exact_example` in [`Papers/arxiv_2410_18133/TransferDensity.lean`](Papers/arxiv_2410_18133/TransferDensity.lean)).
- **Formalized statement**: Both `Papers.arxiv_2410_18133.condExpDHatGivenAlphaHatExact` and `Papers.arxiv_2410_18133.condExpDHatGivenAlphaHatPlugIn` are formalized in [`Papers/arxiv_2410_18133/TransferDensity.lean`](Papers/arxiv_2410_18133/TransferDensity.lean), together with their exact multiplicative relation `Papers.arxiv_2410_18133.condExpDHatGivenAlphaHatExact_eq_plugIn_mul`.

### 2. Sign and Shift in the Pearson Differential Equation (Supplementary Materials, `Annex:sec:Pearson_pdf_for_Y_pdf`, lines 804 and 808–812)

- **Source location**: `main_arXiv_Final_2col.tex`, Supplementary Materials (`Annex:sec:Pearson_pdf_for_Y_pdf`, lines 804 and 808–812).
- **Note**: Line 804 writes the Pearson differential equation as
  $$\frac{p(x)'}{p(x)} + \frac{a + (x - \mu)}{b_2 (x - \mu)^2 + b_1 (x - \mu) + b_0} = 0$$
  and lines 808–812 state its solution as
  $$p(y) \propto \left(1 + \frac{y^2}{\alpha^2}\right)^{-m} \exp\!\left(-\nu \arctan\!\left(\frac{y}{\alpha}\right)\right)$$
  with $m = \frac{1}{2 b_2}$, $\alpha = \frac{\sqrt{4 b_2 b_0 - b_1^2}}{2 b_2}$, and $\nu = -\frac{2 b_2 a - b_1}{2 b_2^2 \alpha}$. In addition, line 808 omits the location shift $-\mu$, writing $y = x + \frac{b_1}{2 b_2}$ instead of $y = (x - \mu) + \frac{b_1}{2 b_2}$. Using the shifted variable $y = (x - \mu) + \frac{b_1}{2 b_2}$ and differentiating this density yields
  $$\frac{p'(x)}{p(x)} + \frac{(x - \mu) - a + b_1 / b_2}{b_2 (x - \mu)^2 + b_1 (x - \mu) + b_0} = 0,$$
  so the numerator in line 804 has $+a$ in place of $-a + b_1 / b_2$.
- **Counterexample**: At $\mu = 0, a = 1, b_0 = 1, b_1 = 0, b_2 = 1$, and $x = 0$, the density $p_0(x) = (1 + x^2)^{-1/2} \exp(\arctan x)$ satisfies $p_0(0) = 1$ and $p_0'(0) = 1$, so $p_0'(0)/p_0(0) + (a + (0 - \mu))/(b_2(0 - \mu)^2 + b_1(0 - \mu) + b_0) = 2 \ne 0$ (verified in `Papers.arxiv_2410_18133.pearsonTypeIVUnnormPDF_ode_sign_counterexample` in [`Papers/arxiv_2410_18133/MarginalsAndHellinger.lean`](Papers/arxiv_2410_18133/MarginalsAndHellinger.lean)).
- **Formalized statement**: Formalized in `Papers.arxiv_2410_18133.hasDerivAt_pearsonTypeIVUnnormPDF` in [`Papers/arxiv_2410_18133/MarginalsAndHellinger.lean`](Papers/arxiv_2410_18133/MarginalsAndHellinger.lean) with $y = (x - \mu) + b_1 / (2 b_2)$ and numerator $(x - \mu) - a + b_1 / b_2$.

### 3. Denominator Summation Upper Limit in `eq:anomalous_exponent_estimator` (Supplementary Materials Section III, line 630)

- **Source location**: `main_arXiv_Final_2col.tex`, Supplementary Materials Section III, `eq:anomalous_exponent_estimator` (line 630; cf. Main Text Eq. (5), line 214).
- **Note**: In the Supplementary Materials restatement of $\hat{\alpha}$ at line 630, the denominator is written $\sum_{i=1}^n \ln(\tau_i)^2$ with upper summation index $n$, whereas both the numerator $\sum_{i=1}^{\tau_{\max}} \ln(\tau_i)\ln(M_N(\tau_i)/M_N(1))$ and the main-text definition at line 214 (Eq. (5)) already use $\tau_{\max}$.
- **Formalized statement**: Formalized with upper summation index $\tau_{\max}$ (`lagLogSqSum τMax`) in `Papers.arxiv_2410_18133.alphaHat` in [`Papers/arxiv_2410_18133/Basic.lean`](Papers/arxiv_2410_18133/Basic.lean).

## Source & Attribution

- **Title**: *Super-resolved anomalous diffusion: deciphering the joint distribution of anomalous exponent and diffusion coefficient*
- **Author(s)**: Yann Lanoiselée, Gianni Pagnini, Agnieszka Wyłomańska
- **Copyright**: Copyright © 2025 Yann Lanoiselée, Gianni Pagnini, Agnieszka Wyłomańska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.18133 (`arXiv:2410.18133v4`); DOI: https://doi.org/10.1103/y5pn-5ynd; Phys. Rev. Lett. 135, (2025) 137101
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, algebraic identities, analytic derivatives, quadratic-form expectations and covariances, copula-to-Gaussian density reductions, marginal normalizations, and Hellinger distance bounds are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

Numerical Monte Carlo simulations of fractional Brownian motion trajectories, empirical histogram plots, and MATLAB numerical curve-fitting scripts in the End Matter and Supplementary Materials are empirical/numerical illustrations rather than analytical theorems and are not formalized.

## Module Structure

- [`Papers/arxiv_2410_18133.lean`](Papers/arxiv_2410_18133/): Root umbrella module exporting all submodules under `namespace Papers.arxiv_2410_18133`.
- [`Papers/arxiv_2410_18133/Basic.lean`](Papers/arxiv_2410_18133/Basic.lean): Power-law ensemble-averaged mean-squared displacement (`eamsd`), discrete time-averaged mean-squared displacement (`tamsd`, `tamsdVec`), log-log linear regression estimators (`alphaHat`, `meanLogTamsd`, `meanLogLag`, `yHat`, `dHat`), scale/unit invariance (`alphaHat_smul_pos`), exact recovery on power-law TAMSDs (`alphaHat_powerLaw`, `yHat_powerLaw`, `dHat_powerLaw`), and the ballistic upper bound `α̂ ≤ 2` (`alphaHat_le_two_of_subballistic`, `alphaHat_ballistic`).
- [`Papers/arxiv_2410_18133/QuadraticForm.lean`](Papers/arxiv_2410_18133/QuadraticForm.lean): Symmetric Grebenkov matrix `R_τ` (`grebenkovMult`, `grebenkovMatrix`), unified diagonal multiplicity identity (`grebenkovMult_eq_indicator`), quadratic-form identity `M_N(τ) = Xᵀ R_τ X` (`tamsd_eq_quadraticForm`), exact centered multivariate Gaussian quadratic-form expectation `Tr(R_τ Σ)` and covariance `2 Tr(Σ R_i Σ R_j)` (`integral_quadForm_multivariateGaussian_zero`, `covariance_quadForm_multivariateGaussian_zero`), and the fractional Brownian motion EAMSD identity (`integral_tamsd_fractionalBrownian`).
- [`Papers/arxiv_2410_18133/DeltaMethodMoments.lean`](Papers/arxiv_2410_18133/DeltaMethodMoments.lean): Multivariate first- and second-order Taylor approximations (`taylorPolyOne`, `taylorPolyTwo`), exact expectation `f(μ) + (1/2) Tr(Λᵀ H)` and covariance `∇fᵀ Λ ∇g` formulas (`integral_taylorPolyTwo_trace`, `covariance_taylorPolyOne`), exact Fréchet gradients and Hessians of `(α̂, h, Ŷ, D̂)` (`hasFDerivAt_alphaHat`, `hasFDerivAt_yHat`, `hasFDerivAt_dHat`), the covariance decomposition (`covariance_alphaHat_yHat_grad`), and exact log-normal mean and variance of `D̂` (`mean_dHat_logNormal`, `variance_dHat_logNormal`).
- [`Papers/arxiv_2410_18133/TransferDensity.lean`](Papers/arxiv_2410_18133/TransferDensity.lean): Bivariate Gaussian copula density `c(u, v, ρ)` (`gaussianCopulaDensity`), exact reduction of the Gaussian-copula transfer density with Gaussian marginals to the bivariate Gaussian / log-normal transfer density (`copulaTransferAlphaY_eq_bivariateGaussian`, `copulaTransferAlphaD_eq_bivariateGaussian`), log-normal marginalization of `D̂` over `α̂` (`integral_bivariateGaussianTransferAlphaD_eq_logNormal`), conditional expectation relations (`condExpYHatGivenAlphaHat`, `condExpDHatGivenAlphaHatExact`, `condExpDHatGivenAlphaHatPlugIn`), the `3σ` Gaussianity criterion (`gaussianCriterion`, `gaussian_three_sigma_bound`), and superstatistical continuous and discrete mixture densities (`superstatisticalJointPDF`, `discreteMixtureJointPDF`).
- [`Papers/arxiv_2410_18133/MarginalsAndHellinger.lean`](Papers/arxiv_2410_18133/MarginalsAndHellinger.lean): Scaled-shifted Beta density (`scaledShiftedBetaPDF`) and method-of-moments parameter identities (`betaMom_mean_and_variance_identities`), Pearson type IV density (`pearsonTypeIVUnnormPDF`) and exact verification of the Pearson differential equation (`hasDerivAt_pearsonTypeIVUnnormPDF`), and continuous and finite-sample corrected Hellinger distances (`densityHellingerDist`, `correctedHellingerDist`, `densityHellingerDist_sq_eq_hellingerSq`, `expectation_correctedHellingerDist_eq_zero`).
