# A Simple Model of Inference Scaling Laws

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Hutter Model Zipf Decay Exponent in Section 3

- **Source location**: `main.tex` (`arXiv:2410.16377v2`), Section 3 (*Memorizing Ansatz*), Equation (1) (lines 208–220).
- **Note**: In reviewing the memorizing feature model of Hutter (2021) under Zipf feature encounter probabilities $\theta_i \propto i^{-1-\alpha}$ ($\alpha > 0$), the expected single-feature error after $n$ training samples is written as
  $$\mathcal{E}_n = \mathbb{E}[E_i] = \sum_{i=1}^\infty \theta_i (1 - \theta_i)^n \approx n^{-\beta}, \qquad \beta = \frac{1}{1+\alpha}.$$
  Under $\theta_i = c \, i^{-1-\alpha}$ ($c > 0, \alpha > 0$), the asymptotic decay rate of $\mathcal{E}_n$ as $n \to \infty$ is $\Theta(n^{-\beta})$ with $\beta = \frac{\alpha}{1+\alpha}$ (matching Hutter, 2021) rather than $\beta = \frac{1}{1+\alpha}$. The two exponents coincide only at $\alpha = 1$ (where both equal $1/2$). This background review equation in Section 3 is independent of the inference scaling models developed in Sections 3.1–4.
- **Machine-checked counterexamples**: In `Papers/arxiv_2410_16377/MemorizingPassAtK.lean` (under `namespace Papers.arxiv_2410_16377`), using the genuine zeta-normalized Zipf probability distribution `normalizedZipfProb α` on `ℕ` (which satisfies `0 ≤ normalizedZipfProb α i ≤ 1` and `∑' i, normalizedZipfProb α i = 1` for all `α > 0` via `normalizedZipfProb_nonneg`, `normalizedZipfProb_le_one`, and `tsum_normalizedZipfProb`):
  - `not_exists_pos_mul_rpow_le_hutterExpectedError_normalizedZipf_two`: for `α = 2`, there is no `C₁ > 0` such that `C₁ * (n : ℝ) ^ (-(1 / (1 + 2))) ≤ hutterExpectedError (normalizedZipfProb 2) n` for all `n ≥ 1` (since $\mathcal{E}_n = \Theta(n^{-2/3})$ decays faster than $n^{-1/3}$).
  - `not_exists_hutterExpectedError_normalizedZipf_le_mul_rpow_half`: for `α = 1 / 2`, there is no `C₂ > 0` such that `hutterExpectedError (normalizedZipfProb (1 / 2)) n ≤ C₂ * (n : ℝ) ^ (-(1 / (1 + 1 / 2)))` for all `n ≥ 1` (since $\mathcal{E}_n = \Theta(n^{-1/3})$ decays slower than $n^{-2/3}$).
  - General parametric versions for arbitrary scale `0 < c ≤ 1` are proved in `not_exists_pos_mul_rpow_le_hutterExpectedError_zipf_of_one_lt` (`α > 1`) and `not_exists_hutterExpectedError_zipf_le_mul_rpow_of_lt_one` (`0 < α < 1`).
- **Amended statements**: `exists_pos_mul_rpow_le_hutterExpectedError_normalizedZipf` and `exists_hutterExpectedError_normalizedZipf_le_mul_rpow` (together with general-scale `exists_pos_mul_rpow_le_hutterExpectedError_zipf` and `exists_hutterExpectedError_zipf_le_mul_rpow`) prove the sharp two-sided scaling $\mathcal{E}_n = \Theta(n^{-\alpha/(1+\alpha)})$ for all $\alpha > 0$, while `exists_pos_mul_rpow_le_hutterExpectedError_zipf_of_le_one` (`0 < α ≤ 1`) and `exists_hutterExpectedError_zipf_le_mul_rpow_of_one_le` (`1 ≤ α`) record the respective one-sided regimes where $n^{-1/(1+\alpha)}$ holds.

## Source & Attribution

- **Title**: *A Simple Model of Inference Scaling Laws*
- **Author(s)**: Noam Levi
- **Copyright**: Copyright © 2024 Noam Levi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.16377 (`arXiv:2410.16377v2`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes in Lean 4 (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`, with zero `sorry`s and zero external axioms) all mathematical definitions, probabilistic derivations, integral identities, asymptotic scaling laws, Laplace transform representations, compute-scaling conversions, and generative reconstruction spectral properties in Sections 1–5 and Appendix A of Noam Levi, *A Simple Model of Inference Scaling Laws* (`arXiv:2410.16377v2`).

Empirical LLM evaluation curves and GPU VAE training runs (Figures 1–7) are computational experiments rather than deductive theorem claims and lie outside the formal deductive scope, while their fitted parameter sets, FLOPS budgets, and network dimensions are instantiated as concrete witnesses verifying joint satisfiability of all model assumptions.

All paper-specific declarations live under `namespace Papers.arxiv_2410_16377`.

## Module Structure & Source Correspondence

| Module | Paper Section | Core Formalized Content |
|:--- |:--- |:--- |
| `Papers.arxiv_2410_16377.MemorizingPassAtK` | Section 3, Section 3.1 | Hutter memorizing baseline (`hutterExpectedError`), sharp two-sided Zipf power-law bounds $\Theta(n^{-\alpha/(1+\alpha)})$, `MemorizingModel`, `accuracyIndicator`, `empPassAtK`, i.i.d. product-measure derivation (`expectation_empPassAtK_eq`), and Euclidean/Bernoulli witnesses |
| `Papers.arxiv_2410_16377.BetaScalingLaws` | Section 3.2, Section 3.2.1 | Beta-distributed failure probabilities (`betaMoment`, `betaPassAtK`, `inferenceLoss`), exact Gamma-ratio formulas, large-$k$ $O(k^{-\beta})$ asymptotics and log–log slope $-\beta$, monotonicity in $k$ and $\beta$, mean/concentration relations, logarithmic-difficulty Laplace transform (`laplaceDifficultyTransform_eq_betaMoment`), Lerch uniqueness, and LLM benchmark witnesses |
| `Papers.arxiv_2410_16377.CorrelatedTrials` | Section 3.3 | Generalized harmonic effective trials `effectiveTrials` ($H_k(\kappa)$), order-3 Euler–Maclaurin $O(k^{-\kappa-1})$ expansion for $\kappa \ge 0, \kappa \ne 1$, correlated `pass@k` asymptotic equivalence, $\kappa \le 1$ full recovery vs. $\kappa > 1$ strict saturation dichotomy, and LLM/VAE fit witnesses |
| `Papers.arxiv_2410_16377.ComputeScaling` | Section 3.4 | Total inference FLOPS `totalInferenceFlops`, normalized cost, exact inversion of asymptotic coverage/compute (`trialsOfTargetCoverage`, `coverageOfCompute`, `inferenceLossOfCompute`), large-compute $\mathcal{C}^{-\beta}$ scaling (continuous and discrete trial counts), parameter trade-off monotonicity, and Llama-3-8B MATH compute witness |
| `Papers.arxiv_2410_16377.GenerativeVAE` | Section 4, Appendix A | `EuclideanSpace ℝ (Fin d)` relative reconstruction error (`relReconError`), thresholded `reconPassAtK` equivalence to indicator products, trial error correlation Gram matrix (`errorCorrMatrix`) symmetry, `PosSemidef`, non-negative eigenvalues, trace, rank $\le n$ drop ($n = 400 < K = 1000$), Zipf spectrum to $k_{\mathrm{eff}}$ bridge, `TwoLayerDecoder`, temperature reparameterization, BCE + diagonal Gaussian KL Gibbs inequality, and Fashion-MNIST VAE witness |
| `Papers.arxiv_2410_16377` | Umbrella | Public re-export of all five modules (`Papers/arxiv_2410_16377.lean`) |

## Verification

To build and verify the complete formalization in Lean 4:

```bash
lake build
```
