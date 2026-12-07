# Predictability Analysis of Regression Problems via Conditional Entropy Estimations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Yu-Hsueh Fang and Chia-Yen Lee, *Predictability Analysis of Regression Problems via Conditional Entropy Estimations* (`arXiv:2406.03824v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of Yu-Hsueh Fang and Chia-Yen Lee, *Predictability Analysis of Regression Problems via Conditional Entropy Estimations* (`arXiv:2406.03824v1`, `CondEntropy.tex`), three formula discrepancies were identified and repaired. All counterexamples below are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`ErrataCounterexamples.lean`](Papers/arxiv_2406_03824/ErrataCounterexamples.lean).

### 1. MAE Lower-Bound Exponent in Table 1 (`CondEntropy.tex:119, 121, 123`)

- **Compiled source statement**: Table 1 lists the mean absolute error lower bounds for Uniform $\mathcal{U}(w, \Delta)$, Laplacian $\mathcal{L}(w, \lambda)$, and Gaussian $\mathcal{N}(w, \sigma)$ noise as
  $$\varepsilon_{\mathrm{mae}} \ge \frac{1}{4} e^{2H(Y|X)}, \qquad \varepsilon_{\mathrm{mae}} \ge \frac{1}{2e} e^{2H(Y|X)}, \qquad \varepsilon_{\mathrm{mae}} \ge \frac{1}{\pi\sqrt{e}} e^{2H(Y|X)},$$
  using $e^{2H(Y|X)}$ in place of $e^{H(Y|X)}$.
- **Counterexamples**:
  - For $\mathcal{U}(1, 2)$ ($\Delta = 2$, supported on $[0, 2]$), $H = \ln 2$ and $\mathbb{E}[|X - 1|] = \Delta / 4 = 1/2$, whereas $\frac{1}{4} e^{2 \ln 2} = 1 > 1/2$ (`erratum_table1_uniform_mae_counterexample`).
  - For $\mathcal{L}(0, 1)$ ($\lambda = 1$), $H = \ln(2e)$ and $\mathbb{E}[|\epsilon|] = \lambda = 1$, whereas $\frac{1}{2e} e^{2 \ln(2e)} = 2e > 1$ (`erratum_table1_laplacian_mae_counterexample`).
  - For $\mathcal{N}(0, 1)$ ($\sigma = 1$), $H = \frac{1}{2}\ln(2\pi e)$ and $\mathbb{E}[|\epsilon|] = \sqrt{2/\pi} \approx 0.798$, whereas $\frac{1}{\pi\sqrt{e}} e^{\ln(2\pi e)} = 2\sqrt{e} \approx 3.297 > \sqrt{2/\pi}$ (`erratum_table1_gaussian_mae_counterexample`).
- **Formalization**: Since MAE scales linearly (rather than quadratically) with the scale parameter, the exact identities are $\mathbb{E}[|\epsilon - w|] = \frac{1}{4} e^{H(Y|X)}$, $\frac{1}{2e} e^{H(Y|X)}$, and $\frac{1}{\pi\sqrt{e}} e^{H(Y|X)}$, proved in [`NoiseBounds.lean`](Papers/arxiv_2406_03824/NoiseBounds.lean) (`uniform_mae_eq_exp_entropy`, `laplace_mae_eq_exp_entropy`, `gaussian_mae_eq_exp_entropy`).

### 2. Uniform and Gaussian Differential Entropy Formulas in Table 3 (`CondEntropy.tex:433, 437`)

- **Compiled source statement**: Table 3 writes $\ln(12\Delta) = H(Y|X)$ for Uniform noise $\mathcal{U}(w, \Delta)$ and $\ln(2\pi e \sigma^2) = H(Y|X)$ (omitting the factor of $1/2$) for Gaussian noise $\mathcal{N}(w, \sigma)$.
- **Counterexamples**:
  - For $\mathcal{U}(1/2, 1)$ ($\Delta = 1$), the differential entropy is $H = \ln 1 = 0$, whereas $\ln(12 \cdot 1) = \ln 12 > 0$ (`erratum_table3_uniform_entropy_counterexample`).
  - For $\mathcal{N}(0, 1)$ ($\sigma = 1$), the differential entropy is $H = \frac{1}{2}\ln(2\pi e)$, whereas $\ln(2\pi e \cdot 1^2) = \ln(2\pi e) > \frac{1}{2}\ln(2\pi e)$ (`erratum_table3_gaussian_entropy_counterexample`).
- **Formalization**: Since $\sigma^2 = \Delta^2 / 12$, $\ln(12\sigma^2) = 2\ln\Delta = 2H(Y|X)$, so $H(\mathcal{U}(w, \Delta)) = \ln\Delta$ (`diffEntropy_uniformMeasure` in [`NoiseBounds.lean`](Papers/arxiv_2406_03824/NoiseBounds.lean)), and $H(\mathcal{N}(w, \sigma)) = \frac{1}{2}\ln(2\pi e\sigma^2)$ (`diffEntropy_gaussianReal_std` in [`NoiseBounds.lean`](Papers/arxiv_2406_03824/NoiseBounds.lean)).

### 3. Target Variance Denominator in the $R^2$ Bound (`CondEntropy.tex:595, 600, 612`)

- **Compiled source statement**: Section 5.1 writes
  $$R^2(y) = 1 - \frac{\sum_{i=1}^N (y_i - \hat{y})^2}{\sum_{i=1}^N (y_i - \bar{y})^2} \le 1 - \frac{N e^{2H(Y|X)}}{12 \sum_{i=1}^N (y_i - \bar{y})^2} = 1 - \frac{e^{2H(Y|X)}}{12\sigma_y}$$
  and $R^2_E = 1 - \frac{e^{2\hat{H}^E}}{12\sigma_y}$, substituting the target standard deviation $\sigma_y$ for the target variance $\sigma_y^2 = \frac{1}{N}\sum_{i=1}^N (y_i - \bar{y})^2$ (and writing the Uniform constant $1/12$ alongside the Gaussian noise assumption at `CondEntropy.tex:591, 595`).
- **Counterexample**: For $N = 2$, $y = (2, -2)$, and $\hat{y} = (1, -1)$, we have $\bar{y} = 0$, $\sigma_y^2 = 4$ ($\sigma_y = 2$), $\mathrm{MSE} = 1$, and $R^2 = 1 - 2/8 = 3/4$. Taking $h = \frac{1}{2}\ln 12$ so that $\frac{1}{12}e^{2h} = 1 = \mathrm{MSE}$, the expression $1 - \frac{e^{2h}}{12\sigma_y}$ evaluates to $1 - \frac{12}{24} = \frac{1}{2} < \frac{3}{4} = R^2$, violating the stated upper bound (`erratum_rsquared_denominator_counterexample`).
- **Formalization**: Since $\frac{1}{N}\sum_{i=1}^N (y_i - \bar{y})^2 = \sigma_y^2$, the exact bound is $R^2 \le 1 - \frac{e^{2H(Y|X)}}{c\,\sigma_y^2}$ (`rSquaredEntropyBound` in [`Defs.lean`](Papers/arxiv_2406_03824/Defs.lean), with $c = 2\pi e$ under Gaussian noise in `rSquared_le_gaussian_bound` and $c = 12$ under Uniform noise in `rSquared_le_uniform_bound` in [`EstimationAndRSquared.lean`](Papers/arxiv_2406_03824/EstimationAndRSquared.lean)).

## Source & Attribution

- **Title**: *Predictability Analysis of Regression Problems via Conditional Entropy Estimations*
- **Author(s)**: Yu-Hsueh Fang, Chia-Yen Lee
- **Copyright**: Copyright © 2024 Yu-Hsueh Fang, Chia-Yen Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03824 (`arXiv:2406.03824v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, identities, inequalities, and theorems in Sections 2–5 of `CondEntropy.tex` (`arXiv:2406.03824v1`):

- **Section 2 (Predictability, Error Bounds, and Information-Theoretic Estimators)**: empirical and population MSE/MAE, differential entropy, conditional differential entropy, mutual information chain rule (`eq:doe`), Gibbs' cross-entropy bound, KNIFE Gaussian mixture densities, CLUB functional, and exact entropy/MSE/MAE relations for Uniform (`TauCeti.Probability.uniformMeasure`), Laplacian (`TauCeti.Probability.laplaceMeasure`), and Gaussian (`ProbabilityTheory.gaussianReal`) noise (`table:relationship`), together with their ordering and universal Gaussian-extremality MSE lower bound.
- **Section 3 (Conditional Entropy Under Estimator)**: LMC, optimal LMC, and LMJ functionals, LMJ–LMC equivalence, the three-KL gap decomposition for $\Delta_{\mathrm{LMC}}$, the general lower-bound theorem (`Theorem:GeneralGap`), and the optimal lower-bound theorem (`Theorem:OptGap`) with independence equality characterization.
- **Section 4 (Estimating Conditional Entropy)**: z-score normalization mean-zero and unit-variance identities (via `ProbabilityTheory.sampleMean`, `ProbabilityTheory.sampleVariance`, and `ProbabilityTheory.sampleStdDev`), perturbation bandwidth convergence and additive-noise moment formulas, Algorithm 1 (`alg:lmc`) empirical LMC decomposition, and conditional entropy invariance across the four synthetic regression tasks (`table:simfunc` and `table:relationship_parameters`).
- **Section 5 (Coefficient of Determination $R^2$)**: $R^2$ variance decomposition for `Statistics.varianceAccountedFor`, conditional-entropy upper bounds on $R^2$, and monotonicity of empirical $R^2$ indicators.

Empirical simulation runs and neural-network training benchmarks on synthetic and UCI datasets (Sections 4.3–4.4, 5.2–5.3, and Appendix A) are experimental evaluations rather than mathematical theorems and are outside the formal scope. Three minor formula discrepancies in the source preprint are documented with counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| [`Papers/arxiv_2406_03824.lean`](Papers/arxiv_2406_03824/) | Umbrella export | Re-exports all formalized modules under `Papers.arxiv_2406_03824` |
| [`Papers/arxiv_2406_03824/Defs.lean`](Papers/arxiv_2406_03824/Defs.lean) | Sections 2–5 | Core definitions, `InformationTheory.klDiv` bridges, KNIFE densities, CLUB/LMC/LMJ functionals, normalization, Algorithm 1 estimators, and $R^2$ bounds on `InformationTheory.densityDiffEntropy`, `InformationTheory.densityRelEntropy`, `ProbabilityTheory.sampleMean`/`sampleVariance`/`sampleStdDev`, and `Statistics.varianceAccountedFor` |
| [`Papers/arxiv_2406_03824/NoiseBounds.lean`](Papers/arxiv_2406_03824/NoiseBounds.lean) | Sections 2.1, 4.2 | Uniform, Laplacian, and Gaussian entropy/MSE/MAE bounds, constant ordering, Gaussian MSE extremality, and additive-noise task invariance |
| [`Papers/arxiv_2406_03824/LMCBounds.lean`](Papers/arxiv_2406_03824/LMCBounds.lean) | Sections 2.2, 3 | KNIFE normalization, chain rule, Gibbs' bound, CLUB bound, LMJ–LMC equivalence, $\Delta_{\mathrm{LMC}}$ decomposition, `Theorem:GeneralGap`, and `Theorem:OptGap` |
| [`Papers/arxiv_2406_03824/EstimationAndRSquared.lean`](Papers/arxiv_2406_03824/EstimationAndRSquared.lean) | Sections 4.1, 5.1 | Z-score standardization, perturbation moments, Algorithm 1 estimator identities, $R^2$ upper bounds, and indicator ordering |
| [`Papers/arxiv_2406_03824/ErrataCounterexamples.lean`](Papers/arxiv_2406_03824/ErrataCounterexamples.lean) | Tables 1, 3, Section 5.1 | Compiling counterexamples and adjusted formulations for statement discrepancies in `CondEntropy.tex` |
