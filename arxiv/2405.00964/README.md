# Formalization of `arXiv:2405.00964`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Djemel Ziou and Issam Fakir, *"Deriving Lehmer and Hölder means as maximum weighted likelihood estimates for the multivariate exponential family"* (`arXiv:2405.00964`; compiled LaTeX source `MLE_HL_nd.tex`, lines 1–618 through `\end{document}`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `MLE_HL_nd.tex` (`arXiv:2405.00964`, lines 1–618 through `\end{document}`) during formalization. Each item is accompanied by a compiling counterexample on canonical shared carriers in `Papers/arxiv_2405_00964/Errata.lean` and the corresponding amended statement in the main modules.

### 1. Derivative Comparison Between Lehmer and Hölder Means (Section 2, line 116; Section 5, line 341)

- **Source text**: Line 116 states that *"the slope of the Lehmer is higher than the Hölder"*, and line 341 states that *"the Hölder mean increases at a slower rate than the Lehmer mean over the entire range from $0$ to $+\infty$"*.
- **Note**: While $L_\alpha(x; w) > H_\alpha(x; w)$ for all $\alpha > 1$ on non-constant positive samples, $L_\alpha$ approaches $\max_i x_i$ faster than $H_\alpha$ as $\alpha \to +\infty$, so its derivative $L'_\alpha$ cannot remain above $H'_\alpha$ for all $\alpha > 0$. On $x = (1, 2)$ with equal unit weights $w = (1, 1)$ at $\alpha = 6$:
  $$L'_6(1, 2) = \frac{32}{1089}\ln 2 \approx 0.02037 < \left(\frac{65}{2}\right)^{1/6}\left(\frac{32}{195}\ln 2 - \frac{1}{36}\ln\frac{65}{2}\right) = H'_6(1, 2) \approx 0.03034.$$
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2405_00964.lehmer_deriv_lt_holder_deriv_witness` (`Papers/arxiv_2405_00964/Errata.lean`).

### 2. Exponent in the Two-Point $v$-Weight Benchmark Formulas (Section 2, line 124)

- **Source text**: For $x_{1,j} = 0.6$ and $x_{2,j} = 2$ with equal weights, line 124 prints $v_h(0.6) = 0.6^\alpha / 2$, $v_l(0.6) = 0.6^\alpha / (0.6^\alpha + 2^\alpha)$, $v_h(2) = 2^\alpha / 2$, and $v_l(2) = 2^\alpha / (0.6^\alpha + 2^\alpha)$.
- **Note**: By the definitions given earlier in line 124, $v_h(x_{i,j}) = w(x_{i,j}) x_{i,j}^{\alpha - 1} / \sum_m w(x_{m,j})$ and $v_l(x_{i,j}) = w(x_{i,j}) x_{i,j}^{\alpha - 1} / \sum_m w(x_{m,j}) x_{m,j}^{\alpha - 1}$, so the exponent is $\alpha - 1$ rather than $\alpha$ (for example, at $\alpha = 1$, all four weights equal $1/2$).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2405_00964.vWeight_benchmark_formula_erratum` (`Papers/arxiv_2405_00964/Errata.lean`); amended formulas in `holderVWeight_benchmark_small`, `holderVWeight_benchmark_large`, `lehmerVWeight_benchmark_small`, and `lehmerVWeight_benchmark_large` (`Papers/arxiv_2405_00964/CentralTendencies.lean`).

### 3. Multinomial Log-Partition $H(\eta)$ and Gradient $\nabla H(\eta)$ (Section 3, line 211)

- **Source text**: For $\mathrm{Multi}(k, N, p)$ with $T(x) = x \in \mathbb{R}^k$ and $\eta(p) = (\ln p_1, \dots, \ln p_k)$, line 211 writes $H(\theta) = 0$ and concludes that $H(\eta) = 0$ and $\nabla H(\eta) = 0$, implying that the entire space $\mathbb{R}^k$ consists of critical points of $l_n(\eta)$.
- **Note**: On the image of the probability simplex ($\sum_{j=1}^k p_j = 1$), $H(\eta(p)) = N \ln(\sum_{j=1}^k p_j) = 0$, but as a function of unrestricted natural parameters $\eta \in \mathbb{R}^k$ the log-partition is $H(\eta) = N \ln(\sum_{j=1}^k e^{\eta_j})$, which satisfies $H(0) = N \ln k \neq 0$ (for $N \ge 1, k \ge 2$) and $\partial H/\partial \eta_j(\eta) = N e^{\eta_j} / \sum_{m=1}^k e^{\eta_m} > 0$ everywhere on $\mathbb{R}^k$. Non-identifiability holds because $\sum_{j=1}^k T_j(x) = N$ implies $K_{T,T}(\eta)\mathbf{1} = 0$ and translation invariance $l_n(\eta + c\mathbf{1}) = l_n(\eta)$ along $\mathbb{R}\mathbf{1}$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2405_00964.multinomial_normalizer_and_grad_ne_zero` (`Papers/arxiv_2405_00964/Errata.lean`); repaired analysis in `logPartition_multinomial`, `expFamilyMeanParam_multinomial`, `multinomial_not_minimal`, `multinomial_cov_mulVec_ones`, and `multinomial_weightedLogLik_shift_invariant` (`Papers/arxiv_2405_00964/WeightedMLE.lean`).

### 4. Shape Exponent in the Multivariate Weibull Density (Section 4, Eq. `(13)`, line 220)

- **Source text**: Eq. `(13)` prints $f(x_i) = \prod_{j=1}^3 \frac{k_j}{\lambda_j} \left(\frac{x_{i,j}}{\lambda_j}\right)^{k_j - 1} e^{-x_{i,j}/\lambda_j}$.
- **Note**: The exponential factor omits the shape exponent $k_j$ on $(x_{i,j}/\lambda_j)$. For $k = (2, 2, 2)$ and $\lambda = (1, 1, 1)$, the printed formula integrates over $(0, \infty)^3$ to $\prod_{j=1}^3 \int_0^\infty 2 x_j e^{-x_j}\,dx_j = 8 \neq 1$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2405_00964.printedWeibullDensityL220_integral_ne_one` (`Papers/arxiv_2405_00964/Errata.lean`); repaired density in `weibullProdDensity_of_pos` (`Papers/arxiv_2405_00964/WeibullCaseStudies.lean`).

### 5. Sign of Natural Parameters and Reciprocal Normalizer in the Weibull Exponential Family (Section 4, Eq. `(14)`, lines 226 and 233)

- **Source text**: Eq. `(14)` prints $\exp(H(\lambda)) = \frac{k_1 k_2 k_3}{\lambda_1^{k_1} \lambda_2^{k_2} \lambda_3^{k_3}}$ and $\eta(\lambda) = (\lambda_1^{-k_1}, \lambda_2^{-k_2}, \lambda_3^{-k_3})$.
- **Note**: In the exponential-family density $a(x)\exp(\langle \eta, T(x) \rangle - H(\lambda))$ with $T_j(x) = x_j^{k_j}$, integrability over $(0, \infty)^3$ requires negative natural parameters $\eta_j(\lambda) = -\lambda_j^{-k_j}$ (with $+\lambda_j^{-k_j}$, the integrand diverges on $(1, \infty)^3$), and the normalizing factor is $\exp(H(\lambda)) = \prod_{j=1}^3 (\lambda_j^{k_j} / k_j)$ (evaluating to $375$ rather than $1/375$ at $k = (1, 2, 3)$, $\lambda = (2, 3, 5)$).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2405_00964.printedWeibullExpH_ne_partitionFn` and `Papers.arxiv_2405_00964.printedWeibullNaturalParamPos_not_integrable` (`Papers/arxiv_2405_00964/Errata.lean`); amended formulas in `weibullExpFamily_identification` and `exp_weibullLogPartition_naturalParam` (`Papers/arxiv_2405_00964/WeibullCaseStudies.lean`).

### 6. Limit of the Hölder Estimator as $k_i \to 0^+$ (Section 4.2, line 338; Section 5, line 341)

- **Source text**: Line 338 states that *"the Hölder's mean goes from the harmonic mean of our data sample when $k_i = 0$ and tends to the maximum of our data sample when $k_i$ tends to $+\infty$"*, and line 341 repeats that *"the Hölder mean is located between the harmonic mean and the maximum observation"* for $k_i > 0$.
- **Note**: For positive observations, $\lim_{k \to 0^+} H_k(x; w) = H_0(x; w) = \exp\!\left(\frac{\sum_i w_i \ln x_i}{\sum_i w_i}\right)$ is the weighted geometric mean, whereas the harmonic mean corresponds to $k = -1$. On $x = (1, 4)$ with unit weights, $H_0(1, 4) = 2 \neq 8/5 = H_{-1}(1, 4)$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2405_00964.holderMean_zero_ne_harmonicMean` (`Papers/arxiv_2405_00964/Errata.lean`); repaired limit and range containment in `weibullHolderEstimator_tendsto_zero` and `weibullHolder_vs_lehmer_range` (`Papers/arxiv_2405_00964/WeibullCaseStudies.lean`).

## Source & Attribution

- **Title**: *Deriving Lehmer and Hölder means as maximum weighted likelihood estimates for the multivariate exponential family*
- **Author(s)**: Djemel Ziou, Issam Fakir
- **Copyright**: Copyright © 2024 Djemel Ziou, Issam Fakir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.00964 (`arXiv:2405.00964v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms and completeness**: Every mathematical definition, optimality equation, Hessian identity, uniqueness theorem, Weibull Lehmer/Hölder MWLE characterization, multinomial non-identifiability theorem, and asymptotic/monotonicity comparison in Sections 2–5 and Appendices A–B of `MLE_HL_nd.tex` is formally proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- **Empirical figures and external election table**: The three illustrative plots (Figures 1–3) and the external 24-row U.S. Senate 1976–2020 dataset (MIT Election Data and Science Lab, Harvard Dataverse, not bundled in the arXiv source archive) are formalized via the exact analytic/algebraic properties of the benchmark functions on `x = ![6 / 10, 2]` and a concrete `d = 3` probability-simplex case study witness (`weibullCaseStudy_fin_three_witness`).
- **Formalization notes**: Six mathematical discrepancies in the compiled TeX are documented in `## Formalization Notes` and formally disproved with compiling counterexamples on canonical carriers in `Papers/arxiv_2405_00964/Errata.lean`.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2405_00964`)

- `Papers/arxiv_2405_00964.lean`: Root module re-exporting all submodules below.
- `Papers/arxiv_2405_00964/CentralTendencies.lean`: Section 2 Kolmogorov generalized `f`-means, weighted Hölder and Lehmer central tendencies (`Eqs. (1)–(3)`), internality bounds, continuity, `±∞` limits, strict monotonicity, Lehmer–Hölder and arithmetic mean comparisons, Pythagorean cases, value-selection `v`-weights (`Eq. (4)`), and the two-point `x = ![6 / 10, 2]` relevance benchmark.
- `Papers/arxiv_2405_00964/WeightedMLE.lean`: Section 3 and Appendices A–B weighted likelihood (`Eq. (7)`) and log-weighted likelihood (`Eq. (8)`), Fréchet gradient and partial derivatives (`Eq. (9)`, `Eqs. (22)–(26)`), Hessian matrix (`Eq. (10)`, `Eqs. (27)–(28)`), negative semidefiniteness and strict negative definiteness under minimality, unique reparameterized MWLE (`Eqs. (11)–(12)`, `Eq. (29)`), Hölder and Lehmer exponential-family subclasses, and multinomial non-identifiability on `TauCeti.Probability.multinomialMeasure`.
- `Papers/arxiv_2405_00964/WeibullCaseStudies.lean`: Sections 4, 4.1, 4.2, and 5 multivariate independent Weibull exponential family (`Eqs. (13)–(14)`), real-power moments (`Eq. (15)`), minimality, unit-shape (`k = 1`) Lehmer MWLE (`Eqs. (16)–(17)`), fixed-shape Hölder MWLE (`Eqs. (18)–(21)`), asymptotic limits, coordinate dominance, range containment, and a concrete `d = 3` simplex witness (`weibullCaseStudy_fin_three_witness`).
- `Papers/arxiv_2405_00964/Errata.lean`: Compiling counterexamples on canonical carriers for all six compiled-source discrepancies.

### Reusable Mathematical Foundations (`PaperLib/`)

- `PaperLib/Analysis/GeneralizedMeans/Basic.lean`: Kolmogorov, Hölder, and Lehmer means and weights on finite index sets, monotonicity, comparisons, and bridge identities.
- `PaperLib/Analysis/GeneralizedMeans/Asymptotics.lean`: Continuity, strict monotonicity, strict Lehmer–Hölder separation, and `±∞` limits of Hölder and Lehmer means.
- `PaperLib/Probability/Distributions/MultivariateWeibull.lean`: Independent multivariate Weibull density and product measure on `Fin d → ℝ`, coordinate moments, exponential-family factorization, and affine independence of sufficient statistics.
- `PaperLib/Statistics/ExponentialFamily/Basic.lean`: General multivariate exponential families, partition and log-partition functions, mean parameters, covariance matrix, differentiability, strict convexity under minimality, and weighted log-likelihood maximization.
- `PaperLib/Statistics/ExponentialFamily/Weibull.lean`: Multivariate Weibull exponential family on the negative orthant and scale MWLE characterization.
