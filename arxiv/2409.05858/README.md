# Largest Eigenvalue of Positive Mean Gaussian Matrices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arijit Chakrabarty, Rajat Subhra Hazra, and Moumanti Podder, *"Largest eigenvalue of positive mean Gaussian matrices"*, `arXiv:2409.05858` (`arXiv:2409.05858v2`, updated 2024-10-17).

## Formalization Notes

Source version: Arijit Chakrabarty, Rajat Subhra Hazra, and Moumanti Podder, *"Largest eigenvalue of positive mean Gaussian matrices"*, `arXiv:2409.05858` (`arXiv:2409.05858v2`, 2024-10-17).

All numbered theorems and lemmas (`Theorem 2.1` and `Lemmas 3.1–3.3`) hold as stated in `arXiv:2409.05858v2`. Below we record two minor statement/proof-step discrepancies encountered during formalization, each accompanied by a formal counterexample on a stationary Gaussian field and the corresponding amended statement.

---

### 1. Degenerate-Sum Remark After Theorem 2.1 (`main.tex`, Section 2, p. 2, lines 149–153)

- **Compiled statement (`arXiv:2409.05858v2`)**: Remark 2.1 following Theorem 2.1 notes that if equation `(2.3)` ($\sum_{i, j \in \mathbb{Z}} R(i, j) \neq 0$) were not satisfied while `(2.2)` ($\sum_{i, j \in \mathbb{Z}} |R(i, j)| < \infty$) holds, Theorem 2.1 would change to
  $$\lambda_1(A_N) - 2 N \theta \stackrel{P}{\longrightarrow} 0, \qquad N \to \infty.$$
- **Note**: When $\sum_{i, j \in \mathbb{Z}} R(i, j) = 0$, the asymptotic variance $\sigma^2 = 4 \sum_{i, j \in \mathbb{Z}} R(i, j)$ vanishes, so the linear fluctuation term $2\theta \lambda_1^{-1} \mathbf{1}_N' W_N \mathbf{1}_N$ in `(3.16)` converges in probability to $0$. However, Lemma 3.1 and Lemma 3.3 use only absolute summability `(2.2)`, so the deterministic second-order shift $2\theta \lambda_1^{-2} \mathbf{1}_N' W_N^2 \mathbf{1}_N \stackrel{P}{\longrightarrow} \alpha$ persists (matching the degenerate Gaussian limit $\mathcal{N}(\alpha, 0) = \delta_\alpha$), and $\alpha = \frac{1}{2\theta} \sum_{i \in \mathbb{Z}} (R(i, 0) + R(0, i))$ need not vanish when the full two-dimensional sum $\sum_{i, j \in \mathbb{Z}} R(i, j)$ vanishes.
- **Formal counterexample**: In `Papers/arxiv-2409.05858/GaussianFieldModels.lean` (`zeroSumGaussianLaw`) and `Papers/arxiv-2409.05858/Applications.lean` (`not_tendstoInMeasure_largestEigenvalue_sub_zero_zeroSumGaussianLaw` and `exists_stationary_gaussian_tsum_zero_not_tendstoInMeasure_zero`), the stationary Gaussian moving-average field $Z_{i,j} = 1 + G_{i,j} - G_{i,j-1}$ ($\theta = 1 > 0$, $G_{i,j}$ i.i.d. $\mathcal{N}(0, 1)$) has $R(0, 0) = 2$, $R(0, \pm 1) = -1$, and $R(u, v) = 0$ otherwise. Thus $\sum_{u, v \in \mathbb{Z}} |R(u, v)| = 4 < \infty$ and $\sum_{u, v \in \mathbb{Z}} R(u, v) = 0$, while $\alpha = \frac{1}{2}(2 + 0) = 1 \neq 0$, so $\lambda_1(A_N) - 2 N \stackrel{P}{\longrightarrow} 1$ (`tendstoInMeasure_largestEigenvalue_sub_zeroSumGaussianLaw`) and fails to converge in probability to $0$.
- **Formalized statement**: Under `(2.2)` and $\sum_{i, j \in \mathbb{Z}} R(i, j) = 0$, $\lambda_1(A_N) - 2 N \theta \stackrel{P}{\longrightarrow} \alpha$ (`tendstoInMeasure_largestEigenvalue_sub_of_tsum_covKernel_eq_zero`), which specializes to $0$ if and only if $\alpha = 0$ (`tendstoInMeasure_largestEigenvalue_sub_zero_iff_of_tsum_covKernel_eq_zero`).

---

### 2. Truncated-Ratio Weight in the Proof of Lemma 3.2 (`main.tex`, Section 3, p. 4, equation `(3.7)`, line 268)

- **Compiled display (`arXiv:2409.05858v2`)**: From $\mathrm{Var}(\mathbf{1}_N' W_N \mathbf{1}_N) = 4 \sum_{|u|, |v| < N} (N - |u|)(N - |v|) R(u, v)$, equation `(3.7)` writes
  $$\left|N^{-2} \mathrm{Var}(\mathbf{1}' W \mathbf{1}) - \sigma^2\right| \le 4 \sum_{u \in \mathbb{Z}} \sum_{v \in \mathbb{Z}} \left(\frac{|u|}{N} \wedge 1\right)\left(\frac{|v|}{N} \wedge 1\right) |R(u, v)|.$$
- **Note**: For $a = \frac{|u|}{N} \wedge 1$ and $b = \frac{|v|}{N} \wedge 1$, the difference between $1$ and $(1 - a)(1 - b)$ is $a + b - a b$ rather than the product $a b$; in particular, the product vanishes whenever $u = 0$ or $v = 0$.
- **Formal counterexample**: In `Papers/arxiv-2409.05858/QuadraticFormLimits.lean` (`exists_stationary_gaussian_product_bound_lt_abs_sub`), a stationary Gaussian field satisfying all standing assumptions of Section 2 ($\theta = 1 > 0$, $\sum_{u, v} |R(u, v)| < \infty$, and $\sum_{u, v} R(u, v) = 2 \neq 0$) supported along the horizontal axis $v = 0$ ($R(0, 0) = 1$, $R(\pm 1, 0) = 1/2$, $R(u, v) = 0$ otherwise) yields $0$ on the right-hand side of `(3.7)` at $N = 2$, whereas $|2^{-2} \mathrm{Var}(\mathbf{1}_2' W_2 \mathbf{1}_2) - \sigma^2| = 2 > 0$.
- **Amended bound**: Replacing the product by the sum $\big(\frac{|u|}{N} \wedge 1 + \frac{|v|}{N} \wedge 1\big) |R(u, v)|$ (`abs_inv_sq_mul_variance_sub_asymptoticVar_le`) gives a valid dominated-convergence bound tending to $0$ as $N \to \infty$, so Lemma 3.2 (`isEquivalent_variance_onesVec_centeredMatrix`) holds unchanged.

## Source & Attribution

- **Title**: *Largest eigenvalue of positive mean Gaussian matrices*
- **Author(s)**: Arijit Chakrabarty, Rajat Subhra Hazra, Moumanti Podder
- **Copyright**: Copyright © 2024 Arijit Chakrabarty, Rajat Subhra Hazra, Moumanti Podder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.05858 (`arXiv:2409.05858`, version `arXiv:2409.05858v2`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every theorem, lemma, and remark in the paper is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero unproven hypotheses, and zero external axiom pillars.

Let $(Z_{ij} : i, j \in \mathbb{Z})$ be a stationary real-valued Gaussian random field (`ProbabilityTheory.IsGaussianProcess` and `IsStationaryProcess`) on a probability space $(\Omega, \mathcal{F}, P)$ with fixed positive mean $\theta > 0$ and covariance kernel $R(i, j) = \mathrm{Cov}(Z_{00}, Z_{ij})$. Define the $N \times N$ symmetric random matrix
$$A_N(i, j) = Z_{ij} + Z_{ji}, \qquad 1 \le i, j \le N,$$
and denote its largest eigenvalue by $\lambda_1(A_N)$. Under absolute summability $\sum_{i, j \in \mathbb{Z}} |R(i, j)| < \infty$ and non-vanishing sum $\sum_{i, j \in \mathbb{Z}} R(i, j) \neq 0$, the main result (`tendstoInDistribution_largestEigenvalue_sub`) proves weak convergence without spatial scaling:
$$\lambda_1(A_N) - 2 N \theta \Longrightarrow \mathcal{N}(\alpha, \sigma^2) \quad (N \to \infty),$$
where
$$\alpha = \frac{1}{2\theta} \sum_{i=-\infty}^\infty \big(R(i, 0) + R(0, i)\big), \qquad \sigma^2 = 4 \sum_{i=-\infty}^\infty \sum_{j=-\infty}^\infty R(i, j) > 0.$$

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: stationary Gaussian field, covariance kernel $R$, $A_N$, $W_N$, $\lambda_1(A_N)$, $\alpha$, $\sigma^2$, Wick formula | `Papers/arxiv-2409.05858/Setup.lean` | `IsStationaryProcess`, `isStationaryProcess_iff_of_isGaussianProcess`, `covKernel`, `summable_abs_covKernel_iff_iterated`, `asymptoticMean`, `asymptoticVar`, `symmGaussianMatrix`, `centeredMatrix`, `largestEigenvalue`, `cov_mul_centeredProcess_mul_centeredProcess`, `iidBenchmarkLaw` |
| Section 3 (Lemma 3.1 & Neumann perturbation): Lemma 3.1 ($\|W_N\| = O_p(\sqrt{N})$), Weyl rank-one bound, eigenvector overlap, $n$-th order resolvent expansion | `Papers/arxiv-2409.05858/OperatorNormTightness.lean` | `variance_quadForm_centeredMatrix_le`, `integral_exp_sq_quadForm_le_sqrt_two`, `isTightFamily_principal_inv_sqrt_mul_opNorm_centeredMatrix`, `isTightFamily_inv_sqrt_mul_opNorm_centeredMatrix`, `abs_largestEigenvalue_sub_two_mul_le_opNorm`, `nthEigenvalue_zero_neumann_expansion_nth_order`, `nthEigenvalue_zero_neumann_expansion_cubic` |
| Section 3 (Lemmas 3.2–3.3): Lemma 3.2 ($\mathrm{Var}(\mathbf{1}_N' W_N \mathbf{1}_N) \sim N^2 \sigma^2$, $\sigma^2 > 0$) and Lemma 3.3 ($N^{-2} \mathbf{1}_N' W_N^2 \mathbf{1}_N \stackrel{P}{\to} 2\alpha\theta$) | `Papers/arxiv-2409.05858/QuadraticFormLimits.lean` | `variance_onesVec_centeredMatrix_eq`, `asymptoticVar_pos`, `isEquivalent_variance_onesVec_centeredMatrix`, `tendstoInDistribution_inv_mul_onesVec_centeredMatrix`, `variance_onesVec_centeredMatrix_sq_le`, `isLittleO_variance_onesVec_centeredMatrix_sq`, `tendstoInMeasure_inv_sq_mul_onesVec_centeredMatrix_sq` |
| Concrete moving-average stationary Gaussian ensembles | `Papers/arxiv-2409.05858/GaussianFieldModels.lean` | `movingAverageKernel`, `movingAverageLaw`, `correlatedBenchmarkLaw`, `zeroSumGaussianLaw` |
| Section 2 (Theorem 2.1 & remarks) and Section 3 (proof of Theorem 2.1 & final remark) | `Papers/arxiv-2409.05858/MainTheorem.lean` | `tendstoInDistribution_largestEigenvalue_sub`, `tendsto_probabilityMeasure_eigenvalues₀_zero_sub`, `tendstoInMeasure_largestEigenvalue_sub_of_tsum_covKernel_eq_zero`, `tendstoInDistribution_largestEigenvalue_of_iid_covKernel`, `tendstoInMeasure_neumann_remainder_of_isTightFamily_rpow` |
| Concrete Wigner & correlated Gaussian specializations and formalization notes witnesses | `Papers/arxiv-2409.05858/Applications.lean` | `tendstoInDistribution_largestEigenvalue_iidBenchmarkLaw`, `tendstoInDistribution_largestEigenvalue_iidBenchmarkLaw_mean`, `tendstoInDistribution_largestEigenvalue_correlatedBenchmarkLaw`, `exists_stationary_gaussian_tsum_zero_not_tendstoInMeasure_zero`, `not_tendstoInMeasure_onesVec_dotProduct_one` |

## Statement Notes

All numbered lemmas and the main theorem (`Theorem 2.1`, `Lemmas 3.1–3.3`) hold unconditionally as stated. Two minor discrepancies in a companion remark and an intermediate proof display are documented in `## Formalization Notes` alongside formal counterexamples and amended statements.
