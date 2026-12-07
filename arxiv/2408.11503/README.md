# Brownian and Fractional Polymers with Self-Repulsion (`arXiv:2408.11503v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel Eleutério and R. Vilela Mendes, *"Brownian and fractional polymers with self-repulsion"*, `arXiv:2408.11503v1` (`Physics of Fluids` 36, 122006 (2024)).

## Formalization Notes

The notes below record three minor typographic/algebraic discrepancies identified in `Poly_repul_F.tex` (`arXiv:2408.11503v1`) during formalization, together with their amended definitions and compiling counterexamples.

### 1. Exponent and Spatial-Dimension Factor in the Separation Density (Section 3, Eq. `(2.9)`)

- **Source location**: `Poly_repul_F.tex:335-345` (Eq. `(2.9)` and the subsequent change-of-variables display).
- **Note**: Eq. `(2.9)` prints the separation probability density after $|\alpha - \alpha'|$ evolution steps as
  $$\rho(\vec{z}) = \left(\frac{1}{2\pi n |\alpha - \alpha'|^{2H}}\right)^{\frac{n}{2}} \exp\left(-\frac{1}{2}\frac{|\vec{z}|}{n|\alpha - \alpha'|^{2H}}\right),$$
  which omits the square on $|\vec{z}|$ in the exponent and multiplies the per-coordinate variance $|\alpha - \alpha'|^{2H}$ by the spatial dimension $n$ (and likewise scales $\vec{y} = \vec{z}/(\sqrt{n}|\alpha - \alpha'|^H)$). Without the square on $|\vec{z}|$, the density does not integrate to $1$, and with the extra factor $n$ in the per-coordinate variance, $\mathbb{E}[\|\vec{z}\|^2] = n^2 |\alpha - \alpha'|^{2H}$ rather than $n |\alpha - \alpha'|^{2H}$.
- **Repair & Counterexamples**: `separationDensity` in `Papers/arxiv_2408_11503/StepFactorAndErrata.lean` uses the standard isotropic Gaussian density $(2\pi\sigma^2)^{-n/2} \exp(-\|z\|^2 / (2\sigma^2))$ with $\sigma = |\alpha - \alpha'|^H$, verified as the pushforward of `ProbabilityTheory.stdGaussian` (`map_smul_stdGaussian_eq_withDensity_separationDensity`) with unit integral (`integral_separationDensity_fbm_eq_one`) and second moment $n |\alpha - \alpha'|^{2H}$ (`integral_norm_sq_mul_separationDensity_fbm`). The printed expressions have counterexamples formalized in `printed_separationDensity_integral_ne_one` (for $n = 1, |\alpha - \alpha'| = 1$, where the integral equals $2\sqrt{2/\pi} \ne 1$) and `printed_separationDensity_variance_ne` (for $n = 2, |\alpha - \alpha'| = 1$, where the variance scaling yields $4 \ne 2$).

### 2. Dropped Parentheses in the Midpoint-Discretized Molchan Kernel (Section 4.1)

- **Source location**: `Poly_repul_F.tex:485-490` (unnumbered display defining $M_\alpha^{(H)}(i)$).
- **Note**: Substituting the interval midpoint $s_i = i - \frac{1}{2}$ (1-indexed $1 \le i \le \alpha$) into the continuous Molchan kernel $M_t^{(H)}(s)$ (Eq. `(1.3b)`), the printed formula drops parentheses around $i - \frac{1}{2}$ in $\alpha - s_i$ and $u - s_i$, printing $(\alpha - i - \frac{1}{2})^{H - 1/2}$ and $(u - i - \frac{1}{2})^{H - 1/2}$ instead of $(\alpha - (i - \frac{1}{2}))^{H - 1/2}$ and $(u - (i - \frac{1}{2}))^{H - 1/2}$. At $i = \alpha = 1$, $\alpha - i - \frac{1}{2} = -\frac{1}{2} < 0$, where fractional powers such as $H - \frac{1}{2} = \frac{1}{4}$ are undefined over $\mathbb{R}$, and on $[i - \frac{1}{2}, i + \frac{1}{2})$ the integrand factor $u - i - \frac{1}{2}$ is negative.
- **Repair & Counterexample**: `discreteMolchanKernel` in `Papers/arxiv_2408_11503/Defs.lean` evaluates `molchanKernel H α (i + 1/2)` (0-indexed $0 \le i < \alpha$, corresponding to $s = i_{\text{1-idx}} - \frac{1}{2}$), so $0 < s < \alpha$ holds strictly for all $0 \le i < \alpha$. The printed sign discrepancy is formalized in `printed_midpoint_diff_neg` (`Papers/arxiv_2408_11503/StepFactorAndErrata.lean`).

### 3. Extraneous Spatial-Dimension Factor $n$ in Eqs. `(GF3)` and `(GF5)` (Section 4.1)

- **Source location**: `Poly_repul_F.tex:581` (Eq. `(GF3)`) and `Poly_repul_F.tex:605` (Eq. `(GF5)`).
- **Note**: While Eqs. `(GF2)` (`Poly_repul_F.tex:569`) and `(GF6)` (`Poly_repul_F.tex:613`) write $e^{-\beta^2 \sum y \cdot A_{\alpha,\alpha'} y}$ and $\det(\mathbf{1} + 2\beta^2 \sum A_{\alpha,\alpha'})^{-1/2}$, Eqs. `(GF3)` and `(GF5)` print an extra factor of the spatial dimension $n$ multiplying $\beta^2$: $e^{-\beta^2 n \sum y \cdot A_{\alpha,\alpha'} y}$ and $\det(\mathbf{1} - 2B\gamma + 2\beta^2 n \sum A_{\alpha,\alpha'})^{-1/2}$. Because $A_{\alpha,\alpha'}$ is defined as an $nL \times nL$ block-diagonal matrix with $\delta_{ij}$ across all $n$ spatial coordinates (`Poly_repul_F.tex:590-594`, Eq. `(GF4)`), its quadratic form $y \cdot A_{\alpha,\alpha'} y$ already sums over all $n$ coordinates (`inner_pairMatrix_eq_norm_sq` in `Defs.lean`), so no factor of $n$ appears.
- **Formalization**: `normalizedGaussianPartition_eq_one_add_sum_powersetCard` and `gaussianAvgSqLength_eq_deriv_one_add_sum_powersetCard` in `Papers/arxiv_2408_11503/GaussianPolymer.lean` formalize Eqs. `(GF6)` and `(GF5)` without the extraneous factor $n$, matching Eqs. `(GF2)` and `(GF6)` and the direct Gaussian integral definitions Eqs. `(GF0)`–`(GF0a)`.

## Source & Attribution

- **Title**: *Brownian and fractional polymers with self-repulsion*
- **Author(s)**: Samuel Eleutério, R. Vilela Mendes
- **Copyright**: Copyright © 2024 Samuel Eleutério, R. Vilela Mendes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.11503 (`arXiv:2408.11503v1`); DOI: https://doi.org/10.1063/5.0234625; Physics of Fluids 36, 122006 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations live in `namespace Papers.arxiv_2408_11503` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers the discrete-time Gaussian and fractional Brownian polymer framework and all analytical derivations in Sections 2–4.2 of `Poly_repul_F.tex`:

1. **Discrete-Time Polymer Model & Quadratic Forms** (`Papers/arxiv_2408_11503/Defs.lean`):
   - Molchan normalization constant $c_H$, continuous Molchan kernel $M_t^{(H)}(s)$, midpoint-discretized kernel $M_\alpha^{(H)}(i)$, and Brownian indicator kernel $\chi_{[0,\alpha]}(i)$ (Eqs. `(1.2b)`, `(1.3b)`–`(1.3c)`, and Section 4.1).
   - Configuration space $\mathbb{R}^{L \times n}$ (`EuclideanSpace ℝ (Fin L × Fin n)`), monomer positions $\langle y \mid M_\alpha^{(H)} \rangle$, ordered monomer interaction pairs $(\alpha, \alpha')$ with count $M = L(L-1)/2$, pairwise interaction matrices $A_{\alpha,\alpha'}$ (Eq. `(GF4)`), and end-to-end matrix $B$.
   - General potential observables $Z$ and $\mathbb{E}[x^2(L)]$ (Eqs. `(2.7)`–`(2.8)`), Gaussian repulsive potential $\phi_\beta$ and Gibbs factor $1 - e^{-\beta^2 |x|^2}$ (Eqs. `(3.4)`, `(3.2)`, `(GF0)`–`(GF0a)`), and step Gibbs factor $\theta(|x|^2 - \varepsilon^2)$ (Eqs. `(3.1a)`, `(SF1)`–`(SF2)`).
   - Quadratic-form identities for $A_{\alpha,\alpha'}$ and $B$ and positive definiteness of $\mathbf{1} + 2\beta^2 \sum_{e \in S} A_e$ for every subset $S$ of interaction pairs.

2. **Multivariate Gaussian Determinant & Parametric Derivative** (`Papers/arxiv_2408_11503/GaussianDeterminant.lean`):
   - Evaluation of $\int_{\mathbb{R}^\iota} \exp(-\frac{1}{2} \langle y, M y \rangle)\,dy = (2\pi)^{|\iota|/2} (\det M)^{-1/2}$ for symmetric positive-definite $M$.
   - Second-moment integrability and differentiation under the integral sign at $\gamma = 0$ for $\gamma \mapsto \det(M - 2\gamma B)^{-1/2}$ and finite weighted sums thereof.

3. **Gibbs Factor Comparisons, Fourier Transform & Excluded Ball Volumes** (`Papers/arxiv_2408_11503/GibbsComparison.lean`):
   - Gaussian-regularized Dirac delta kernel $\delta_\varepsilon$ and unit integral normalization (Eq. `(1.5)`).
   - Rectangular Edwards Gibbs factor, small-$\varepsilon$ coupling limit $1 - e^{-g/\varepsilon} \to 1$ as $\varepsilon \to 0^+$, and pointwise and $L^1(B(0, R))$ convergence to the step Gibbs factor (Section 4).
   - Unitary Fourier transform of the Gaussian Gibbs perturbation $-\exp(-\beta^2 |x|^2)$ (Eq. `(3.3)`).
   - Excluded ball volume fractions $\gamma(\varepsilon) = 1 - (\varepsilon/R)^n$ for the step factor and $\gamma(\beta) \ge 1 - \Gamma(n/2 + 1)/(R\beta)^n$ with large-$R$ asymptotic equivalence $\gamma(\beta) \simeq 1 - \Gamma(n/2 + 1)/(R\beta)^n$ for the Gaussian factor.

4. **Step Factor, Separation Density & Source Discrepancies** (`Papers/arxiv_2408_11503/StepFactorAndErrata.lean`):
   - Measurability, integrability, and strict positivity of the step-factor partition function $\mathbb{Z}$ for Brownian polymers in every dimension $n \ge 1$ (Eqs. `(SF1)`–`(SF2)`).
   - Repaired fractional separation density $\rho(z) = (2\pi\sigma^2)^{-n/2} \exp(-\|z\|^2 / (2\sigma^2))$ as the pushforward of `ProbabilityTheory.stdGaussian` under $y \mapsto \sigma y$, with unit integral and expected squared norm $n |\alpha - \alpha'|^{2H}$ (Eq. `(2.9)`).
   - Compiling counterexamples for the three source discrepancies documented in `## Formalization Notes`.

5. **Closed-Form Gaussian Partition Function & Average Squared Length** (`Papers/arxiv_2408_11503/GaussianPolymer.lean`):
   - Exact correspondence between `ProbabilityTheory.stdGaussian (PolymerConfig L n)` and the unnormalized Lebesgue integrals in Eqs. `(2.2)`–`(2.3)` and `(2.7)`–`(2.8)`, including cancellation of $(2\pi)^{Ln/2}$ in $\mathbb{E}[x^2(L)]$.
   - Almost-everywhere agreement between `gaussianGibbsFactor` and $\exp(-\phi_\beta)$ when $\beta \ne 0$, $n \ge 1$, and pair weights do not vanish identically.
   - Inclusion–exclusion expansion over subsets of interaction pairs (Eqs. `(GF2)`–`(GF3)`), positivity of the partition function, the closed-form determinant formula for $Z$ (Eq. `(GF6)`), and the generating-function derivative formula at $\gamma = 0$ for $\mathbb{E}[x^2(L)]_G$ (Eq. `(GF5)`).

6. **Monotonicity, Cutoff Correspondence & Closed-Form Brownian Benchmarks** (`Papers/arxiv_2408_11503/BrownianBenchmarks.lean`):
   - Strict monotonicity of $1 - \exp(-\beta^2 \|x\|^2)$ in $\|x\|$ and in $\beta \ge 0$ (Section 4, Fig. 1).
   - Exact matching of the step excluded ball volume fraction $\gamma(\varepsilon)$ with the asymptotic Gaussian expression at $\varepsilon = \Gamma(n/2 + 1)^{1/n}/\beta$ ($\beta \sim 1/\varepsilon$).
   - Closed-form evaluations of Eqs. `(GF5)`–`(GF6)` for $L = 1$ ($\mathbb{E}[x^2(1)]_G = n$) and $L = 2$ Brownian chains in arbitrary spatial dimension $n$ and concrete dimensions $n = 2$ and $n = 3$.

*Note on scope*: Numerical Monte Carlo estimates of the asymptotic scaling exponent $\nu$ in $\sqrt{\mathbb{E}[x^2(L)]} \sim L^\nu$ across $L \in [10, 40]$ (Figs. 2–3 and the empirical table in Section 4.2) are numerical simulation outputs rather than analytical theorems and are not formalized.

## Module Map

- `Papers/arxiv_2408_11503.lean` — Top-level umbrella importing all modules below.
- `Papers/arxiv_2408_11503/Defs.lean` — Kernels, configuration space, interaction matrices, Gibbs factors, and quadratic-form positivity.
- `Papers/arxiv_2408_11503/GaussianDeterminant.lean` — Multivariate Gaussian determinant integral and parametric derivative at $\gamma = 0$.
- `Papers/arxiv_2408_11503/GibbsComparison.lean` — Regularized Edwards kernel, Edwards-to-step limit, Fourier transform (Eq. `(3.3)`), and excluded ball volume ratios.
- `Papers/arxiv_2408_11503/StepFactorAndErrata.lean` — Step-factor positivity (Eqs. `(SF1)`–`(SF2)`), repaired separation density, and counterexamples.
- `Papers/arxiv_2408_11503/GaussianPolymer.lean` — Discrete white-noise equivalence, inclusion–exclusion expansion, and closed-form Eqs. `(GF5)`–`(GF6)`.
- `Papers/arxiv_2408_11503/BrownianBenchmarks.lean` — Monotonicity (Fig. 1), $\beta \sim 1/\varepsilon$ cutoff matching, and $L = 1, 2$ Brownian benchmarks.
