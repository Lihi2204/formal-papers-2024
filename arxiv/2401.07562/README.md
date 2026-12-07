# Probabilistic Richardson Extrapolation (`arXiv:2401.07562v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Probabilistic Richardson Extrapolation* (`arXiv:2401.07562v1`), exported through `Papers/arxiv_2401_07562.lean` inside `namespace Papers.arxiv_2401_07562`.

## Formalization Notes

Source examined: Chris. J. Oates, Toni Karvonen, Aretha L. Teckentrup, Marina Strocchi, and Steven A. Niederer, *Probabilistic Richardson Extrapolation*, `arXiv:2401.07562v1` (`document.tex`).

The following five statement discrepancies in `arXiv:2401.07562v1` were identified during formalization, each paired with a compiling counterexample on the paper's carriers and an amended theorem proved under standard Lean axioms.

---

### 1. Sign in Central-Difference Normalized Error (Section 2.4, Example 5)

- **Source location**: `arXiv:2401.07562v1`, Section 2.4, Example 5, p. 11 (`document.tex`, line 420).
- **Statement in source**: Under the local cubic expansion $\psi(t + x) = c_0 + c_1 x + c_2 x^2 + c_3(x) x^3$ with $\psi'(t) = c_1$ and $b(x) = x^2$, the normalized error of the central difference $f(x) = (\psi(t + x) - \psi(t - x)) / (2x)$ is written as
  $$e(x) = \frac{f(x) - f(0)}{b(x)} = \frac{c_3(x) - c_3(-x)}{2}.$$
- **Formalization note**: Substituting $-x$ into $\psi(t + x) = c_0 + c_1 x + c_2 x^2 + c_3(x) x^3$ gives $\psi(t - x) = c_0 - c_1 x + c_2 x^2 - c_3(-x) x^3$, so $\psi(t + x) - \psi(t - x) = 2 c_1 x + (c_3(x) + c_3(-x)) x^3$ and the normalized error equals $(c_3(x) + c_3(-x)) / 2$ (with a plus sign). On the paper's test function $\psi(x) = \sin(10x) + \mathbf{1}_{x > 0} x^{s+4}$ at $t = 0$, the analytic cubic component $c_{3,1}(x) = (\sin(10x) - 10x) / x^3$ is even and strictly negative for all $x > 0$, so $(f(x) - f(0)) / x^2 \ne (c_3(x) - c_3(-x)) / 2$ for every $x > 0$.
- **Lean counterexample**: `Papers.arxiv_2401_07562.not_centralDifference_normalizedError_eq_sub_on_testFun` in `Papers/arxiv_2401_07562/FiniteDifferenceExample.lean`.
- **Amended theorems**: `Papers.arxiv_2401_07562.centralDifference_normalizedError_eq` and `Papers.arxiv_2401_07562.centralDifference_mem_naInformedSpace` in `Papers/arxiv_2401_07562/FiniteDifferenceExample.lean`.

---

### 2. Harmonic Step-Size Sequence in Corollary 7 for $p \ge 2$ (Section 2.5)

- **Source location**: `arXiv:2401.07562v1`, Section 2.5, p. 13 (`document.tex`, line 494).
- **Statement in source**: Following Corollary 7, the text remarks that the conditions $(x_n^{p+1} - x_{n+1}^{p+1})(x_n - x_{n+1})^{-p} \to 0$ and $x_n^{p+2}(x_n - x_{n-1})^{-p} \to 0$ are satisfied by $x_n = 1/n$ and $x_n = \lambda^{-n}$ ($\lambda > 1$).
- **Formalization note**: While geometric sequences $x_n = \lambda^{-(n+1)}$ ($\lambda > 1$) satisfy Corollary 7 for every $p \ge 1$, the harmonic sequence $x_n = 1/(n+1)$ satisfies Corollary 7 only for $p = 1$. For $p = 2$, $(x_n^3 - x_{n+1}^3)(x_n - x_{n+1})^{-2} = 3 + 1/((n+1)(n+2)) \to 3 \ne 0$, and for every $p \ge 2$ one has $(x_n^{p+1} - x_{n+1}^{p+1})(x_n - x_{n+1})^{-p} \ge 3$ for all $n \in \mathbb{N}$ (diverging as $O(n^{p-2})$ when $p \ge 3$).
- **Lean counterexamples**: `Papers.arxiv_2401_07562.three_le_harmonicSeq_diffRatio` and `Papers.arxiv_2401_07562.not_tendsto_harmonicSeq_diffRatio_of_two_le` in `Papers/arxiv_2401_07562/SmoothExtension.lean`.
- **Amended theorems**: `Papers.arxiv_2401_07562.harmonicSeq_satisfies_secondOrder_one` ($p = 1$ harmonic grid) and `Papers.arxiv_2401_07562.geometricSeq_satisfies_secondOrder` ($\lambda > 1$ geometric grid for arbitrary $p \ge 1$) in `Papers/arxiv_2401_07562/SmoothExtension.lean`.

---

### 3. Discrete Smooth-Extension Precondition in GP Romberg Integration (Section 2.5, Example 8)

- **Source location**: `arXiv:2401.07562v1`, Section 2.5, Example 8, p. 13 (`document.tex`, lines 510–512).
- **Statement in source**: For the trapezoidal rule $y_n$ on $\psi(t) = \sin(10t) + t^2$ along $x_n = 1/n$, Example 8 invokes Corollary 7 with $b(x) = x^2$, $r = 2$, and $p = 3$ to obtain a smooth extension in $\mathcal{H}_k(\mathcal{X})$.
- **Formalization note**: By Euler–Maclaurin, the normalized trapezoidal error on $\psi(t) = \sin(10t) + t^2$ satisfies $e_n = c_1 + c_2 x_n^2 + O(x_n^4)$ with $c_2 = \frac{B_4}{24}(\psi'''(1) - \psi'''(0)) = \frac{25}{18}(\cos 10 - 1) \ne 0$. Along $x_n = 1/(n+2)$ at $p = 3$, $|e_n - e_{n+1}| / (x_n - x_{n+1})^3$ grows as $\Theta(n^3)$ because $(x_n^2 - x_{n+1}^2) / (x_n - x_{n+1})^3 \sim 2 n^3$, so the discrete precondition $|e_n - e_{n+1}| / (x_n - x_{n+1})^3 \to 0$ of Proposition 6 (and Corollary 7) does not hold at $p = 3$ along $x_n = 1/n$. However, the exact trigonometric continuation $F(0) = \frac{1}{3} + \frac{1 - \cos 10}{10}$ and $F(x) = \frac{1}{3} + \frac{x^2}{6} + \frac{1 - \cos 10}{2} x \cot(5x)$ ($x \ne 0$) has a $C^\infty$ normalized error $e(x) = (F(x) - F(0)) / x^2$ on $(-\pi/5, \pi/5)$ which, blended via a smooth cutoff on $[1/2, 3/5]$, yields a global $C^\infty(\mathbb{R})$ normalized error whose continuation interpolates $y_n$ at $x_n = 1/n$ for all $n \ge 1$ and belongs to $\mathcal{H}_k(\mathcal{X})$.
- **Lean counterexample**: `Papers.arxiv_2401_07562.not_tendsto_romberg_discrete_diffRatio_three` in `Papers/arxiv_2401_07562/SmoothExtension.lean`.
- **Amended theorems**: `Papers.arxiv_2401_07562.contDiffOn_rombergNormalizedError`, `Papers.arxiv_2401_07562.contDiff_rombergGlobalNormalizedError`, and `Papers.arxiv_2401_07562.exists_rkhs_rombergSmoothExtension` in `Papers/arxiv_2401_07562/SmoothExtension.lean`.

---

### 4. Quantifier Direction in Monotonically Parametrised Error Bounds (Section 2.8 & Appendix B.9, Proposition 12)

- **Source location**: `arXiv:2401.07562v1`, Section 2.8, p. 17 (`document.tex`, lines 661–664) and Appendix B.9, p. 38 (`document.tex`, line 1947).
- **Statement in source**: A family $\{b_{\mathbf{r}}\}_{\mathbf{r} \ge \mathbf{0}}$ is called monotonically parametrised if for all $\mathbf{r}_1 < \mathbf{r}_2$,
  $$\inf_{\mathbf{r} \le \mathbf{r}_1} \lim_{\mathbf{x} \to \mathbf{0}} \frac{b_{\mathbf{r}_2}(\mathbf{x})}{b_{\mathbf{r}}(\mathbf{x})} = 0,$$
  and Proposition 12 concludes that any quasi-likelihood maximiser $\mathbf{r}_n^h[f] \in \mathrm{arg\,max}_{\mathbf{r} \ge \mathbf{0}} \mathcal{L}_n^h(\mathbf{r})$ satisfies $\liminf_{h \to 0} \mathbf{r}_n^h[f] \ge \mathbf{r}_0$.
- **Formalization note**: The proof in Appendix B.9 (`document.tex`, line 1947) requires $\mathcal{J}_n^h(\mathbf{r}) \to -\infty$ uniformly over $\mathbf{r} \in [\mathbf{0}, \mathbf{r}_0 - \bm{\epsilon}]$, which corresponds to uniform ratio decay (`TendstoUniformlyOn`) over $\mathbf{r} \in [\mathbf{0}, \mathbf{r}_1]$ rather than an infimum over $\mathbf{r} \le \mathbf{r}_1$. Under the $\inf$ condition alone, taking $\mathbf{r} = \mathbf{0}$ can make the infimum $0$ for every $0 \le r_1 < r_2$ even when $b_r = b_{r_0}$ for some $r \in (0, r_0)$, allowing global maximisers strictly below $r_0$ for all $h \in (0, 1/2]$.
- **Lean counterexample**: `Papers.arxiv_2401_07562.exists_infMonotone_quasiLikelihood_counterexample` in `Papers/arxiv_2401_07562/QuasiLikelihood.lean`.
- **Formalized statement**: `Papers.arxiv_2401_07562.quasiLikelihood_scalar_consistency` (under uniform ratio decay `IsSupMonotonicallyParametrised`, instantiated non-vacuously with explicit nonzero $g \in \mathcal{H}_{k_{b_{r_0}}}$ and global maximiser family $\hat{r}_h \in [0, \infty)$ over $x_0 = 1/4, x_1 = 1/2$ in `Papers.arxiv_2401_07562.exists_powerLaw_quasiLikelihood_consistency_witness`) in `Papers/arxiv_2401_07562/QuasiLikelihood.lean`.

---

### 5. Multivariate Order-Estimation Consistency in Proposition 12 (Section 2.8 & Appendix B.9)

- **Source location**: `arXiv:2401.07562v1`, Section 2.8, pp. 17–18 (`document.tex`, lines 666, 670–680) and Appendix B.9, p. 38 (`document.tex`, lines 1947–1948).
- **Statement in source**: For vector parameters $\mathbf{r} \in [0, \infty)^p$, Proposition 12 asserts componentwise $\liminf_{h \to 0} \mathbf{r}_n^h[f] \ge \mathbf{r}_0$, deduced in Appendix B.9 from $\mathcal{J}_n^h(\mathbf{r}) \to -\infty$ uniformly on $[\mathbf{0}, \mathbf{r}_0 - \bm{\epsilon}]$ for every $\bm{\epsilon} > \mathbf{0}$.
- **Formalization note**: When $p \ge 2$, the complement of $\{\mathbf{r} \ge \mathbf{0} : \mathbf{r} \ge \mathbf{r}_0 - \bm{\epsilon}\}$ in $[0, \infty)^p$ is the union of coordinate slabs $\{r_k < r_{0,k} - \epsilon_k\}$, which strictly contains the sub-box $[\mathbf{0}, \mathbf{r}_0 - \bm{\epsilon}]$. Both on the additive power-law family $b_{\mathbf{r}}(x_0, x_1) = x_0^{1+r_0} + x_1^{1+r_1}$ over $[0, 1]^2$ and on the multiplicative power-law family $b_{\mathbf{r}}(x_0, x_1) = x_0^{1/2+r_0} x_1^{1/2+r_1}$ with strictly interior nodes $x_0 = (1/2, 1/2), x_1 = (1, 1) \in (0, 1]^2$ over $\{0\} \cup (0, 1]^2$, uniform sub-box decay holds (`IsSupMonotonicallyParametrised`) yet global quasi-likelihood maximisers exist with first coordinate $\hat{r}_{h,0} = 0 < 1 = r_{0,0}$ (compensated by a larger second coordinate $\hat{r}_{h,1} > r_{0,1}$) for every $h \in (0, 1/2]$.
- **Lean counterexamples**: `Papers.arxiv_2401_07562.exists_multivariate_quasiLikelihood_counterexample` and `Papers.arxiv_2401_07562.exists_interior_multivariate_quasiLikelihood_counterexample` in `Papers/arxiv_2401_07562/QuasiLikelihood.lean`.
- **Amended theorems**: `Papers.arxiv_2401_07562.quasiLikelihood_vector_subbox_exclusion` (eventual exclusion of $[\mathbf{0}, \mathbf{r}_0 - \bm{\epsilon}]$ under `IsSupMonotonicallyParametrised`) and `Papers.arxiv_2401_07562.quasiLikelihood_vector_componentwise_consistency` (full componentwise $\liminf_{h \to 0^+} \hat{\mathbf{r}}_h \ge \mathbf{r}_0$ under design-distinguishing uniform coordinate decay, instantiated non-vacuously for $p = 2$ with explicit nonzero $g$ and global maximiser family $\hat{\mathbf{r}}_h \in [0, \infty)^2$ on additive power-law bounds with interior nodes $x_0 = (1/4, 1/4), x_1 = (1/2, 1/2)$ in `Papers.arxiv_2401_07562.exists_vector_powerLaw_quasiLikelihood_consistency_witness`) in `Papers/arxiv_2401_07562/QuasiLikelihood.lean`.

## Source & Attribution

- **Title**: *Probabilistic Richardson Extrapolation*
- **Author(s)**: Chris. J. Oates, Toni Karvonen, Aretha L. Teckentrup, Marina Strocchi, Steven A. Niederer
- **Copyright**: Copyright © 2024 Chris. J. Oates, Toni Karvonen, Aretha L. Teckentrup, Marina Strocchi, Steven A. Niederer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07562 (`arXiv:2401.07562v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized sections**: All compiled mathematical definitions, remarks, examples, lemmas, propositions, theorems, and corollaries in Sections 1, 2.1–2.9, Appendix A, and Appendices B.1–B.10 of `document.tex` (`arXiv:2401.07562v1`).
- **Empirical / narrative sections**: Example 10, Section 2.10 (*Incorporating Additional Degrees of Freedom*), Section 3 (*Case Study: Cardiac Modelling*), and Appendix C (*Details for the Cardiac Model*) contain numerical plots and cardiac-simulation commentary with no mathematical theorems.
- **Statement discrepancies**: Five statement discrepancies in `arXiv:2401.07562v1` are documented in `## Formalization Notes`, each accompanied by a compiling counterexample and an amended theorem proved under standard Lean axioms.

## Canonical Shared Carriers & Reusable Prerequisites

- **Multivariate scattered-data polynomial norming (`PaperLib/NumericalAnalysis/ScatteredData/`)**:
  - `TrigBernstein.lean`: Trigonometric Bernstein inequality $|T'(\phi)| \le N \|T\|_\infty$ and cosine-comparison lower bound at global extrema.
  - `MadychNelson.lean`: Univariate Chebyshev extremal growth and unconditional multivariate subcube polynomial norming on $[-1, 1]^d$.
  - `BoxReproduction.lean`: Axis-aligned boxes `Metric.euclideanBox`, subcubes `Metric.euclideanSubcube`, box fill distance `Metric.boxFillDistance`, `RadialBasis.madych_nelson_box_poly_bound`, and global/local box polynomial reproduction weights.
- **Reproducing kernel Hilbert spaces, kriging, Gaussian processes & Sobolev spaces**:
  - `Matrix.PosSemidef.KolmogorovSpace`, `Matrix.PosSemidef.rkhs`, `RKHS` (`TauCeti`), `ProbabilityTheory.ordinaryKrigingMean` (`PaperLib.Statistics.Bayesian.OrdinaryKriging`), `maternC0Kernel`, `maternC2Kernel`, `wendlandTruncPow`, `gaussianKernel` (`PaperLib.NumericalAnalysis.ScatteredData.MaternKernel`), `ProbabilityTheory.IsMeanCovGaussianProcess` and `ProbabilityTheory.gaussianProcessLaw` (`PaperLib.Statistics.GaussianProcess.Calibration`, `PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian`), Dudley metric-entropy sample-path continuity (`PaperLib.Probability.EmpiricalProcess.DudleyContinuity`), Euclidean covering numbers (`TauCeti.Analysis.Normed.Module.CoveringNumber`), and interval weak-derivative Sobolev spaces `TauCeti.Wkp` (`TauCeti.Analysis.Sobolev.Wkp`).

## Module Architecture & Source Correspondence

| Module | Source sections | Main declarations |
|:--- |:--- |:--- |
| `PriorAndConditioning.lean` | Sec. 1, Secs. 2.1–2.2, Sec. 2.6, App. B.2 | `eAlgorithmEstimator`, `eAlgorithmEstimator_eq_of_ansatz`, `scaledErrorKernel`, `naInformedKernel`, `finitePriorGram_inv`, `grePosteriorMean`, `grePosteriorCov`, `greSigmaSq`, `tendsto_finitePriorPosteriorMean_atTop`, `tendsto_finitePriorUnitPosteriorCov_atTop`, `grePosteriorMean_zero_eq_ordinaryKrigingMean`, `greCredibleInterval` |
| `SamplePathAndDesign.lean` | Remark 1, Remark 3, Sec. 2.7 (Remark 11), Sec. 2.9, App. A, App. B.10 | `generalPolyKernel`, `inhomogPolyKernel_eq_generalPolyKernel`, `existsUnique_richardson_ansatz_interpolant`, `tendsto_finitePriorPosteriorMean_generalPolyKernel_atTop`, `tendsto_finitePriorPosteriorMean_generalPolyKernel_zero_atTop`, `tendsto_finitePriorUnitPosteriorCov_generalPolyKernel_atTop`, `tendsto_finitePriorPosteriorMean_inhomogPolyKernel_atTop`, `twoPointRichardson_error_bound`, `paperMaternProfile`, `paperWendlandBase_eq_wendlandTruncPow`, `anisoScaleMap`, `paperGaussianKernel`, `oedPrecisionObjective_eq_inv_greUnitPosteriorCov`, `oedPrecisionObjective_mono_of_injective`, `iterativeDesign_optimal_of_prefix`, `kroneckerPriorKernel`, `tendsto_multiFinitePriorPosteriorMean_atTop`, `tendsto_multiFinitePriorUnitPosteriorCov_atTop` |
| `SamplePathContinuity.lean` | App. B.1 (Prop. 13) | `isCovarianceKernel_naInformedKernel`, `WithErrorKernelDist`, `dist_withErrorKernelDist_le_of_holder`, `dudleyEntropyLinteg_withErrorKernelDist_lt_top`, `isMeanCovGaussianProcess_naNormalizedErrorProcess`, `exists_naInformed_gp_samplePath_modification`, `exists_naInformed_gaussianProcessLaw_modification`, `exists_nontrivial_naInformed_samplePath_Icc_witness` |
| `ObjectivePriorSpace.lean` | Sec. 2.3, Sec. 2.6, App. B.4 (Prop. 18), App. B.8 (Props. 19–20) | `scaledErrorKolmogorovEquiv`, `naInformedSpace`, `naInformedSeminorm`, `greWorstCaseError_sq`, `greWorstCaseError_greWeights_le` (Prop. 18), `greSigmaSq_eq_naInformedSeminorm_sq` (Prop. 19), `abs_sub_grePosteriorMean_div_sqrt_cov_le` (Prop. 20) |
| `Convergence.lean` | Sec. 2.4 (Theorems 2 & 4), App. B.3 (Lemma 14, Props. 15–17), App. B.4–B.5 | `boxSubcubePolyNormBound` (Lemma 14), `polySamplingLinearMap_norming_and_inv_bound` (Prop. 15), `exists_globalBoxPolyReproWeights` (Prop. 16), `exists_localBoxPolyReproWeights` (Prop. 17), `gre_higherOrder_convergence_finiteSmoothness` (Theorem 2), `gre_higherOrder_convergence_spectral` (Theorem 4), `exists_gre_higherOrder_convergence_witness` |
| `FiniteDifferenceExample.lean` | Sec. 2.4 (Example 5), App. B.6 | `centralDifference`, `centralDifference_normalizedError_eq`, `not_centralDifference_normalizedError_eq_sub_on_testFun`, `centralDifference_mem_naInformedSpace`, `exists_wkp_finiteDiffCubicCoeff`, `exists_wkp_finiteDiffCubicCoeff_neg` |
| `SmoothExtension.lean` | Sec. 2.5 (Prop. 6, Cor. 7, Example 8), App. B.7 | `exists_contDiff_smoothExtension`, `mem_naInformedSpace_of_scaledError_kolmogorov`, `exists_rkhs_smoothExtension` (Prop. 6), `tendsto_normalizedError_of_secondOrder` (Cor. 7), `geometricSeq_satisfies_secondOrder`, `harmonicSeq_satisfies_secondOrder_one`, `not_tendsto_harmonicSeq_diffRatio_of_two_le`, `contDiff_rombergGlobalNormalizedError`, `exists_rkhs_rombergSmoothExtension`, `not_tendsto_romberg_discrete_diffRatio_three` |
| `UncertaintyQuantification.lean` | Sec. 2.6 (Prop. 9), App. B.8 | `gre_not_asymptotically_overconfident_eventually`, `gre_not_asymptotically_overconfident_limsup`, `gre_not_asymptotically_overconfident_of_ne_zero`, `gre_not_asymptotically_overconfident_spectral`, `exists_gre_not_overconfident_witness` |
| `QuasiLikelihood.lean` | Sec. 2.8 (Prop. 12), App. B.9 | `greLogQuasiLikelihood`, `IsSupMonotonicallyParametrised`, `exists_infMonotone_quasiLikelihood_counterexample`, `exists_multivariate_quasiLikelihood_counterexample`, `exists_interior_multivariate_quasiLikelihood_counterexample`, `quasiLikelihood_scalar_consistency`, `quasiLikelihood_vector_subbox_exclusion`, `quasiLikelihood_vector_componentwise_consistency`, `exists_powerLaw_quasiLikelihood_consistency_witness`, `exists_vector_powerLaw_quasiLikelihood_consistency_witness` |
