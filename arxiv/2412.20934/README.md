# Formalization of `arXiv:2412.20934v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of:

> Saber Jafarizadeh,  
> *Optimal Diffusion Processes*,  
> `arXiv:2412.20934v1`, DOI `10.1109/LCSYS.2018.2843172` (compiled TeX source: `Diffusion_Process_ArXiv_Format.tex`).

All declarations live in `namespace Papers.arxiv_2412_20934` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Compiled source: `Diffusion_Process_ArXiv_Format.tex` (`arXiv:2412.20934v1`, DOI `10.1109/LCSYS.2018.2843172`).

The following typographical and algebraic discrepancies in `Diffusion_Process_ArXiv_Format.tex` are false as printed under the paper's standing assumptions. Each is paired with a compiling counterexample theorem on canonical carriers and a proved adjusted formulation in `Papers/arxiv_2412_20934/`.

### 1. Table 1, Row 4 (Ornstein–Uhlenbeck / Normal Process): Standardization $(x_0, \sigma) = (0, 1)$

- **Location**: `Diffusion_Process_ArXiv_Format.tex`, Section 5.1 (Table 1), lines 2908–2990.
- **Issue**: Table 1 lists the general normal stationary density $\pi(x) = \frac{1}{\sqrt{2\pi\sigma^2}} \exp\bigl(-\frac{(x - x_0)^2}{2\sigma^2}\bigr)$ with mean $m_1 = x_0$, variance $m_2 - m_1^2 = \sigma^2$, and eigenfunctions $\phi_n(x) = H_n\bigl(\frac{x - x_0}{\sigma}\bigr)$, but prints the diffusion variance $\frac{1}{2}\sigma_{\mathrm{diff}}^2(x) = 1$, average variance $\frac{1}{2}\widehat{\sigma}^2 = 1$, drift $\mu(x) = -x$, and ODE $\phi_n''(x) - x\phi_n'(x) + n\phi_n(x) = 0$. Those four formulas hold only in the standardized case $(x_0, \sigma) = (0, 1)$: at $(x_0, \sigma) = (1, 2)$, the printed average variance $1$ disagrees with $\sigma^2 = 4$, the printed drift $\mu(x) = -x$ with unit variance violates detailed balance at $x = 0$, and $\phi_1(x) = (x - 1)/2$ fails $\phi_1''(0) - 0 \cdot \phi_1'(0) + \phi_1(0) = 0$.
- **Counterexample & Repair (`Papers/arxiv_2412_20934/PearsonGammaAndNormal.lean`)**:
  - Counterexample: `normalDiffusion_table1_printed_counterexample`.
  - Repair for arbitrary $x_0 \in \mathbb{R}$ and $\sigma > 0$: $\frac{1}{2}\sigma_{\mathrm{diff}}^2(x) = \sigma^2$, $\frac{1}{2}\widehat{\sigma}^2 = \sigma^2$, $\mu(x) = -(x - x_0)$, and $\sigma^2 \phi_n''(x) - (x - x_0)\phi_n'(x) + n\phi_n(x) = 0$ (`isReversibleDiffusionOn_normalDiffusion`, `averageVariance_normalDiffusion`, `normalDiffusion_optimal`, `normalDiffusionEigenfn_ode`).

### 2. Table 1, Row 5 (Student Process): Average Variance and Eigenfunction Normalization Factor

- **Location**: `Diffusion_Process_ArXiv_Format.tex`, Section 5.1 (Table 1), lines 2996–3078.
- **Issue**:
  1. **Average variance (line 3067)**: Table 1 prints $\frac{1}{2}\widehat{\sigma}^2 = \frac{\alpha - 1}{\alpha - 1/2}$, which is the reciprocal of the true average variance $\int_{-\infty}^{\infty} (1 + x^2)\pi(x)\,\mathrm{d}x = \frac{\alpha - 1/2}{\alpha - 1} = \frac{2\alpha - 1}{2(\alpha - 1)}$. Since $m_2 - m_1^2 = \frac{1}{2(\alpha - 1)}$ and $\lambda_1 = 2\alpha - 1$, Theorem 1 requires $\frac{1}{2}\widehat{\sigma}^2 = \lambda_1 (m_2 - m_1^2) = \frac{2\alpha - 1}{2(\alpha - 1)}$; at $\alpha = 2$, the printed value is $2/3 \neq 3/2$.
  2. **Eigenfunction prefactor (lines 3044–3046)**: Table 1 prints
     $$\phi_n(x) = \sqrt{\frac{(\alpha - n)\Gamma(\alpha)}{\sqrt{\pi}\,n!\,\Gamma(\alpha + 1/2)}}\,2^{\alpha - n}\Gamma\Bigl(\alpha - n + \frac{1}{2}\Bigr)\,(1 + x^2)^{\alpha + 1/2}\frac{\mathrm{d}^n}{\mathrm{d}x^n}(1 + x^2)^{n - \alpha - 1/2},$$
     omitting the factor $1/\sqrt{\Gamma(2\alpha + 1 - n)}$ needed for unit $L^2(\pi)$ normalization (at $\alpha = 2, n = 0$, the printed function evaluates identically to $\sqrt{24}$ and has squared $L^2(\pi)$ norm $24 \neq 1$).
- **Counterexamples & Repair (`Papers/arxiv_2412_20934/PearsonHeavyTail.lean`, `StudentRodrigues.lean`)**:
  - Counterexamples: `studentDiffusion_table1_avgVariance_counterexample` and `studentDiffusion_table1_norm_counterexample`.
  - Repair: `averageVariance_studentDiffusion`, `studentDiffusion_optimal`, and `studentEigenfn` (`integral_studentEigenfn_sq_mul_weight`).

### 3. Table 1, Row 6 (Reciprocal Gamma Process): Variance, Average Variance, and Drift/ODE Coefficient

- **Location**: `Diffusion_Process_ArXiv_Format.tex`, Section 5.1 (Table 1), lines 3085–3176.
- **Issue**: For $\pi(x) = \frac{x^{-(2\alpha + 1)} e^{-1/x}}{\Gamma(2\alpha)}$ on $(0, \infty)$ with $\alpha > 1$, Table 1 prints:
  1. stationary variance $m_2 - m_1^2 = \frac{1}{2(\alpha - 1)(\alpha - 1)^2}$ (line 3110) instead of $\frac{1}{2(\alpha - 1)(2\alpha - 1)^2}$;
  2. average variance $\frac{1}{2}\widehat{\sigma}^2 = \frac{2\alpha - 1}{2\alpha - 2}$ (line 3165) instead of $\lambda_1 (m_2 - m_1^2) = \frac{1}{2(\alpha - 1)(2\alpha - 1)}$;
  3. drift $\mu(x) = 1 - (2\alpha + 1)x$ (line 3171) and matching ODE coefficient $(1 - (2\alpha + 1)x)\phi_n'(x)$ (line 3153) instead of $1 - (2\alpha - 1)x$.
  At $\alpha = 2$, the printed variance and average variance are $1/2 \neq 1/18$ and $3/2 \neq 1/6$, and $1 - 5x$ fails both detailed balance and the $n = 1$ ODE at $x = 1$.
- **Counterexample & Repair (`Papers/arxiv_2412_20934/PearsonHeavyTail.lean`, `InvGammaRodrigues.lean`)**:
  - Counterexample: `invGammaDiffusion_table1_printed_counterexample`.
  - Repair: `stationaryVariance_invGammaDiffusionDensity`, `averageVariance_invGammaDiffusion`, `invGammaDiffusionDrift`, `invGammaDiffusion_optimal`, and `invGammaRodrigues_ode`.

### 4. Table 1, Row 7 (Fisher–Snedecor Diffusion): Eigenvalues, Average Variance, Drift/ODE, and Prefactor

- **Location**: `Diffusion_Process_ArXiv_Format.tex`, Section 5.1 (Table 1), lines 3182–3275.
- **Issue**: For the Fisher–Snedecor stationary density on $(0, \infty)$ with $\nu_1 > 0, \nu_2 > 4$, Table 1 prints:
  1. eigenvalues $\lambda_n = \frac{\nu_1}{2\nu_2} n(6 + \nu_2 - 2n)$ (line 3214) and spectral gap $\lambda_1 = \nu_1\bigl(\frac{2}{\nu_2} + \frac{1}{2}\bigr)$ (line 3216) instead of $\lambda_n = \frac{\nu_1}{2\nu_2} n(\nu_2 - 2n)$ and $\lambda_1 = \frac{\nu_1(\nu_2 - 2)}{2\nu_2}$ (for $4n < \nu_2$);
  2. average variance $\frac{1}{2}\widehat{\sigma}^2 = \frac{\nu_2(\nu_2 - 4)}{\nu_1 + \nu_2 - 2}$ (line 3262) instead of $\frac{\nu_2(\nu_1 + \nu_2 - 2)}{(\nu_2 - 2)(\nu_2 - 4)}$;
  3. drift $\mu(x) = \frac{\nu_1}{2} - 1 - \bigl(\frac{2\nu_1}{\nu_2} + \frac{\nu_1}{2}\bigr)x$ (line 3267) and matching ODE coefficient (line 3252) instead of $\frac{\nu_1}{2} - \bigl(\frac{\nu_1}{2} - \frac{\nu_1}{\nu_2}\bigr)x$;
  4. eigenfunction prefactor $\nu_1 \nu_2^n 2^{n - 1}$ (line 3235), which is unnormalized (at $n = 0, \nu_1 = 4, \nu_2 = 6$, its squared $L^2(\pi)$ norm is $4 \neq 1$).
- **Counterexample & Repair (`Papers/arxiv_2412_20934/PearsonFisherSnedecor.lean`)**:
  - Counterexample: `fisherDiffusion_table1_printed_counterexample`.
  - Repair: `averageVariance_fisherDiffusion`, `fisherDiffusion_optimal`, `fisherDiffusionDrift`, and `fisherDiffusionEigenfn_ode`.

### 5. Section 5.2, Eq. (47): Typographical $(1 - \alpha x)$ in Cubic-Variance Stationary Density

- **Location**: `Diffusion_Process_ArXiv_Format.tex`, Section 5.2, Eq. (47) (line 4000).
- **Issue**: The numerator of $\pi(x)$ is printed as $x^{\alpha - 1}(1 - x)^{\beta - 1}(1 - \alpha x)^{-(\alpha + \beta + 1)}$ with $\alpha$ instead of $a$ in $(1 - ax)^{-(\alpha + \beta + 1)}$. At $\alpha = 1, \beta = 1, a = 1/2$, $(1 - \alpha x)^{-3} = (1 - x)^{-3}$ is not integrable on $(0, 1)$.
- **Counterexample & Repair (`Papers/arxiv_2412_20934/HigherDegreeAndHyperexponential.lean`)**:
  - Counterexample: `cubicDiffusion_printed_density_not_integrable`.
  - Repair: `cubicDiffusionDensity` (`isStationaryDensityOn_cubicDiffusionDensity`).

### 6. Section 5.2, Eq. (48): Hypergeometric First Parameter in Cubic-Variance First Moment $m_1$

- **Location**: `Diffusion_Process_ArXiv_Format.tex`, Section 5.2, Eq. (48) (line 4019).
- **Issue**: The numerator hypergeometric function in $m_1$ is printed as ${}_2F_1(\alpha + \beta + 2, \alpha + 1, \alpha + \beta + 1, a)$ instead of ${}_2F_1(\alpha + \beta + 1, \alpha + 1, \alpha + \beta + 1, a)$.
- **Counterexample & Repair (`Papers/arxiv_2412_20934/HigherDegreeAndHyperexponential.lean`)**:
  - Counterexample: `cubicDiffusion_printed_firstMoment_counterexample`.
  - Repair: `firstMoment_cubicDiffusionDensity`.

### 7. Section 5.2, Eq. (49): Hypergeometric Parameter and Argument in Cubic-Variance Second Moment $m_2$

- **Location**: `Diffusion_Process_ArXiv_Format.tex`, Section 5.2, Eq. (49) (line 4034).
- **Issue**: The numerator hypergeometric function in $m_2$ is printed as ${}_2F_1(\alpha + \beta + 2, \alpha + 2, \alpha + \beta + 2, \alpha)$ (with $\alpha + \beta + 2$ instead of $\alpha + \beta + 1$ and argument $\alpha$ instead of $a$) instead of ${}_2F_1(\alpha + \beta + 1, \alpha + 2, \alpha + \beta + 2, a)$.
- **Counterexample & Repair (`Papers/arxiv_2412_20934/HigherDegreeAndHyperexponential.lean`)**:
  - Counterexample: `cubicDiffusion_printed_secondMoment_counterexample`.
  - Repair: `secondMoment_cubicDiffusionDensity`.

### 8. Section 5.2, Eq. (52): Omitted $+\alpha$ in Linear Drift Slope of Cubic-Variance Diffusion

- **Location**: `Diffusion_Process_ArXiv_Format.tex`, Section 5.2, Eq. (52) (line 4081).
- **Issue**: The drift is printed as $\mu(x) = -(\beta(1 - a))x + \alpha$, omitting $+\alpha$ in the slope; detailed balance $\mu(x) = \frac{1}{\pi(x)}\frac{\mathrm{d}}{\mathrm{d}x}\bigl(x(1 - x)(1 - ax)\pi(x)\bigr)$ yields $\mu(x) = -(\alpha + \beta(1 - a))x + \alpha$.
- **Counterexample & Repair (`Papers/arxiv_2412_20934/HigherDegreeAndHyperexponential.lean`)**:
  - Counterexample: `cubicDiffusion_printed_drift_counterexample`.
  - Repair: `cubicDiffusionDrift` (`isReversibleDiffusionOn_cubicDiffusion`).

### 9. Section 5.3, Eq. (57): Sign Discrepancy in Hyperexponential Optimal Variance Function $\sigma^2(x)/2$

- **Location**: `Diffusion_Process_ArXiv_Format.tex`, Section 5.3, Eq. (57) ($\frac{\sigma^2(x)}{2}$ formula, lines 4500–4509).
- **Issue**: Inside the parentheses of $\frac{\sigma^2(x)}{2}$, the second exponential term is printed with a minus sign
  $$- p_2 e^{-\eta_2 x}\Bigl(x + p_1\Bigl(\frac{1}{\eta_2} - \frac{1}{\eta_1}\Bigr)\Bigr)$$
  instead of a plus sign
  $$+ p_2 e^{-\eta_2 x}\Bigl(x + p_1\Bigl(\frac{1}{\eta_2} - \frac{1}{\eta_1}\Bigr)\Bigr).$$
  With the printed minus sign, at $p_1 = p_2 = 1/2$, $\eta_1 = 4$, $\eta_2 = 1$, $\widehat{\sigma}^2 = 2$, $x = 1/8$, the printed variance function is strictly negative, contradicting Lemma 2 ($\frac{1}{2}\sigma^*(x)^2 > 0$ on $(x_1, x_2)$).
- **Counterexample & Repair (`Papers/arxiv_2412_20934/HyperexponentialDiffusion.lean`)**:
  - Counterexample: `hyperexpTwo_printed_variance_counterexample`.
  - Repair: `optimalVarianceFn_hyperexpTwoDensity`.

## Source & Attribution

- **Title**: *Optimal Diffusion Processes*
- **Author(s)**: Saber Jafarizadeh
- **Copyright**: Copyright © 2024 Saber Jafarizadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.20934 (`arXiv:2412.20934v1`); DOI: https://doi.org/10.1109/LCSYS.2018.2843172; IEEE Control Systems Letters, vol. 2, no. 3, pp. 465-470, July 2018
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_20934/DomainsAndDensities.lean` | Sections 2, 4, Appendix A | Extended-real open intervals `(x₁, x₂)`, boundary filters `rightFilter` / `leftFilter`, fundamental theorem of calculus on `(x₁, x₂)`, stationary probability densities `IsStationaryDensityOn`, `withDensity` measure bridges, strict interiority $m_1 \in (x_1, x_2)$, variance positivity $m_2 - m_1^2 > 0$, and CDF calculus `cdfOn`. |
| `Papers/arxiv_2412_20934/SpectrumAndOptimality.lean` | Sections 2–4, Appendix A | Reversible one-dimensional diffusions `IsReversibleDiffusionOn`, detailed balance, symmetric divergence form of `ProbabilityTheory.itoGenerator`, Sturm–Liouville and generator eigenpairs, Rayleigh quotient `rayleighQuotient`, spectral gap `spectralGap`, and Euler–Lagrange / Appendix A optimality identities. |
| `Papers/arxiv_2412_20934/Preliminaries.lean` | Sections 2–4, Appendix A | Umbrella re-export of `DomainsAndDensities` and `SpectrumAndOptimality`. |
| `Papers/arxiv_2412_20934/OptimalDiffusion.lean` | Section 4, Appendix A | **Theorem 1** (universal upper bound $\lambda_1 \le \widehat{\sigma}^2/(2(m_2 - m_1^2))$ via Stein-kernel weighted Poincaré inequality, exact attainment by $(\mu^*, \sigma^*)$, and first-eigenmode uniqueness), linear-drift optimality characterization, **Lemma 1** (mixture variance identity, concavity of $\tau^*$, convexity of $\lambda_1^*$), **Lemma 2** (positivity of $\frac{1}{2}\sigma^*(x)^2$), and **Lemma 3** (weighted average variance identity). |
| `Papers/arxiv_2412_20934/HypergeometricODE.lean` | Section 5.1, Appendix B | Terminating Gauss hypergeometric polynomials ${}_2F_1(-n, b; c; x)$, Kummer confluent polynomials ${}_1F_1(-n; c; x)$, and rescaled Ornstein–Uhlenbeck Hermite polynomials $H_n((x - x_0)/\sigma)$ with second-order ODE proofs. |
| `Papers/arxiv_2412_20934/StudentRodrigues.lean` | Section 5.1 (Table 1, Row 5) | Student-$t$ Rodrigues polynomials `studentRodrigues`, second-order ODE via Leibniz rule, polynomial degree characterization, and exact weighted $L^2(\mathbb{R})$ norm via Legendre's Gamma duplication formula (`studentEigenfn`). |
| `Papers/arxiv_2412_20934/InvGammaRodrigues.lean` | Section 5.1 (Table 1, Row 6) | Inverse-Gamma Rodrigues polynomials `invGammaRodrigues`, second-order ODE, polynomial degree characterization, and exact weighted $L^2(0, \infty)$ norm. |
| `Papers/arxiv_2412_20934/PearsonCompact.lean` | Section 5.1 (Table 1, Rows 1–2) | Hypergeometric / Beta diffusion on $(0, 1)$ (`-1 < α, β`) and Jacobi diffusion on $(-1, 1)$ (`-1 < α, β`): stationary densities, moments, reversibility, average variance, spectral optimality, and hypergeometric eigenpairs. |
| `Papers/arxiv_2412_20934/PearsonGammaAndNormal.lean` | Section 5.1 (Table 1, Rows 3–4) | Cox–Ingersoll–Ross / Gamma diffusion on $(0, \infty)$ (`-1 < α`) and Ornstein–Uhlenbeck / Normal diffusion on $(-\infty, \infty)$ (`x₀ : ℝ, 0 < σ`), plus Row 4 counterexample. |
| `Papers/arxiv_2412_20934/PearsonHeavyTail.lean` | Section 5.1 (Table 1, Rows 5–6) | Heavy-tailed Student diffusion on $(-\infty, \infty)$ (`1 < α`) and Reciprocal Gamma diffusion on $(0, \infty)$ (`1 < α`), plus Rows 5–6 counterexamples. |
| `Papers/arxiv_2412_20934/PearsonFisherSnedecor.lean` | Section 5.1 (Table 1, Row 7) | Heavy-tailed Fisher–Snedecor diffusion on $(0, \infty)$ (`0 < ν₁, 4 < ν₂`), plus Row 7 counterexample. |
| `Papers/arxiv_2412_20934/HigherDegreeAndHyperexponential.lean` | Section 5.2 | Euler's Beta–hypergeometric integral identity and cubic-variance optimal diffusion on $(0, 1)$ (`0 < α, β`, `|a| < 1`), plus Section 5.2 counterexamples. |
| `Papers/arxiv_2412_20934/HyperexponentialDiffusion.lean` | Section 5.3 | Two-component hyperexponential optimal diffusion on $(0, \infty)$ (`p₁, p₂ > 0, p₁ + p₂ = 1, η₁, η₂ > 0`), plus Section 5.3 counterexample. |
| `Papers/arxiv_2412_20934.lean` | All | Root umbrella module importing and re-exporting all thirteen component modules. |

## Theorem & Equation Correspondence

- **Fokker–Planck, Reversible Diffusions & Rayleigh Quotient (Sections 2–3, Appendix A)**:
  - `openInterval`, `rightFilter`, `leftFilter`, `IsStationaryDensityOn`, `stationaryMeasure`, `firstMoment`, `secondMoment`, `stationaryVariance`, `cdfOn` (Eqs. (1)–(10), (34)–(37))
  - `IsReversibleDiffusionOn`, `drift_eq_detailedBalance_deriv`, `integral_drift_mul_density_eq_zero`, `itoGenerator_eq_divergence_form` (Eqs. (8)–(12))
  - `IsSturmLiouvilleEigenpair`, `IsGeneratorEigenpair`, `IsAdmissibleTestFn`, `rayleighQuotient`, `spectralGap` (Eqs. (13)–(24))
  - `eulerLagrange_multiplier_eq_zero`, `optimal_eigenfn_eq`, `optimal_drift_eq`, `optimal_eigenvalue_eq` (Eqs. (25)–(33) and Appendix A)
- **Main Optimality Theorem & Structural Lemmas (Section 4)**:
  - **Theorem 1** (Eqs. (34)–(37)): `optimalRate`, `optimalRelaxationTime`, `optimalEigenfn`, `optimalDrift`, `optimalVarianceFn`, `optimalVolatility`, `optimalVarianceFn_eq_cdf_formula`, `spectralGap_le_optimalRate`, `weighted_poincare_optimalVarianceFn`, `optimal_eigenmode_unique`, `spectralGap_optimalVolatility`, `optimal_diffusion_theorem`, `isOptimal_of_linear_drift`
  - **Lemma 1** (Eqs. (38)–(42)): `mixtureDensity`, `isStationaryDensityOn_mixture`, `cdfOn_mixture`, `firstMoment_mixture`, `stationaryVariance_mixture_eq`, `stationaryVariance_mixture_ge`, `optimalRelaxationTime_concave`, `optimalRate_convex`
  - **Lemma 2** (Eqs. (43)–(45)): `optimalVarianceFn_mul_pi_eq_left`, `optimalVarianceFn_mul_pi_eq_neg_right`, `optimalVarianceFn_pos`, `continuousOn_optimalVolatility`
  - **Lemma 3** (Eq. (46)): `integrableOn_optimalVarianceFn_mul_pi`, `integral_optimalVarianceFn_mul_pi`, `averageVariance_optimalVolatility`
- **Examples of Optimal Diffusion Processes (Section 5)**:
  - **Section 5.1, Table 1**:
    - Row 1 (Hypergeometric / Beta): `betaDiffusionDensity`, `firstMoment_betaDiffusionDensity`, `stationaryVariance_betaDiffusionDensity`, `isReversibleDiffusionOn_betaDiffusion`, `averageVariance_betaDiffusion`, `betaDiffusion_optimal`, `betaDiffusionEigenfn_ode`, `isGeneratorEigenpair_betaDiffusionEigenfn`
    - Row 2 (Jacobi): `jacobiDiffusionDensity`, `firstMoment_jacobiDiffusionDensity`, `stationaryVariance_jacobiDiffusionDensity`, `isReversibleDiffusionOn_jacobiDiffusion`, `averageVariance_jacobiDiffusion`, `jacobiDiffusion_optimal`, `jacobiDiffusionEigenfn_ode`, `isGeneratorEigenpair_jacobiDiffusionEigenfn`
    - Row 3 (CIR / Gamma): `gammaDiffusionDensity`, `firstMoment_gammaDiffusionDensity`, `stationaryVariance_gammaDiffusionDensity`, `isReversibleDiffusionOn_gammaDiffusion`, `averageVariance_gammaDiffusion`, `gammaDiffusion_optimal`, `gammaDiffusionEigenfn_ode`, `isGeneratorEigenpair_gammaDiffusionEigenfn`
    - Row 4 (Ornstein–Uhlenbeck / Normal): `normalDiffusionDensity`, `firstMoment_normalDiffusionDensity`, `stationaryVariance_normalDiffusionDensity`, `isReversibleDiffusionOn_normalDiffusion`, `averageVariance_normalDiffusion`, `normalDiffusion_optimal`, `normalDiffusionEigenfn_ode`, `isGeneratorEigenpair_normalDiffusionEigenfn`
    - Row 5 (Student): `studentDiffusionDensity`, `firstMoment_studentDiffusionDensity`, `stationaryVariance_studentDiffusionDensity`, `isReversibleDiffusionOn_studentDiffusion`, `averageVariance_studentDiffusion`, `studentDiffusion_optimal`, `studentRodrigues_ode`, `integral_studentEigenfn_sq_mul_weight`, `isGeneratorEigenpair_studentEigenfn`
    - Row 6 (Reciprocal Gamma): `invGammaDiffusionDensity`, `firstMoment_invGammaDiffusionDensity`, `stationaryVariance_invGammaDiffusionDensity`, `isReversibleDiffusionOn_invGammaDiffusion`, `averageVariance_invGammaDiffusion`, `invGammaDiffusion_optimal`, `invGammaRodrigues_ode`, `isGeneratorEigenpair_invGammaEigenfn`
    - Row 7 (Fisher–Snedecor): `fisherDiffusionDensity`, `firstMoment_fisherDiffusionDensity`, `stationaryVariance_fisherDiffusionDensity`, `isReversibleDiffusionOn_fisherDiffusion`, `averageVariance_fisherDiffusion`, `fisherDiffusion_optimal`, `fisherDiffusionEigenfn_ode`, `isGeneratorEigenpair_fisherDiffusionEigenfn`
  - **Section 5.2 (Cubic Variance, Eqs. (47)–(52))**: `integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo`, `cubicDiffusionDensity`, `isStationaryDensityOn_cubicDiffusionDensity`, `firstMoment_cubicDiffusionDensity`, `secondMoment_cubicDiffusionDensity`, `isReversibleDiffusionOn_cubicDiffusion`, `averageVariance_cubicDiffusion`, `cubicDiffusion_optimal`
  - **Section 5.3 (Hyperexponential Distribution, Eqs. (53)–(57))**: `hyperexpTwoDensity`, `isStationaryDensityOn_hyperexpTwoDensity`, `firstMoment_hyperexpTwoDensity`, `stationaryVariance_hyperexpTwoDensity`, `cdfOn_hyperexpTwoDensity`, `optimalVarianceFn_hyperexpTwoDensity`, `optimalRate_hyperexpTwoDensity`, `hyperexpTwoDiffusion_optimal`
