# Function Gradient Approximation with Random Shallow ReLU Networks with Control Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record one analytical discrepancy in the Subsection III-B scalar numerical example of `arXiv:2410.05071v1` (*Function Gradient Approximation with Random Shallow ReLU Networks with Control Applications* by Andrew Lamperski and Siddharth Salapaka), together with a minor parenthesization note on display Equation (2a).

### 1. Subsection III-B Scalar Example State Cost $q(x)$ vs. Value Function $V_\phi(x) = \frac{1}{5}\log(\cosh(5x))$

- **Source Location**: `arXiv:2410.05071v1`, Section III-B (*Numerical Example*), p. 5, col. 1 (`policyEvaluation.tex`, lines 88–99).
- **Source Statement**: For the 1D system $\dot{x} = u$ ($f(x) = 0$, $g(x) = 1$) with policy $\phi(x) = -\tanh(5x)$, state running cost $q(x) = \frac{1}{2}x^2$, and control weight $R = 1$, the text states that the true value function satisfying the unnumbered policy evaluation PDE (Section III-A, `policyEvaluation.tex`, line 21)
  $$q(x) + \frac{1}{2}R\phi(x)^2 + \frac{\partial V_\phi(x)}{\partial x}\bigl(f(x) + g(x)\phi(x)\bigr) = 0$$
  is $V_\phi(x) = \frac{1}{5}\log(\cosh(5x))$.
- **Mathematical Analysis**: Differentiating $V_\phi(x) = \frac{1}{5}\log(\cosh(5x))$ gives
  $$V'_\phi(x) = \frac{1}{5} \cdot \frac{5\sinh(5x)}{\cosh(5x)} = \tanh(5x).$$
  Substituting $f(x) = 0$, $g(x) = 1$, $\phi(x) = -\tanh(5x)$, $R = 1$, and $V'_\phi(x) = \tanh(5x)$ into the policy evaluation PDE yields
  $$q(x) + \frac{1}{2}\tanh^2(5x) + \tanh(5x)\bigl(-\tanh(5x)\bigr) = q(x) - \frac{1}{2}\tanh^2(5x).$$
  For $q(x) = \frac{1}{2}x^2$, the residual $\frac{1}{2}x^2 - \frac{1}{2}\tanh^2(5x)$ is strictly positive for every $x \ne 0$ (for instance at $x = 1$, where $\frac{1}{2}(1 - \tanh^2 5) > 0$ since $|\tanh 5| < 1$). The function $V_\phi(x) = \frac{1}{5}\log(\cosh(5x))$ is instead the exact value function for the state cost $q(x) = \frac{1}{2}\tanh^2(5x)$.
- **Lean 4 Counterexample and Amended Statement (`Papers/arxiv_2410_05071/PolicyEvaluation.lean`)**:
  - `hasDerivAt_example1DValue` and `deriv_example1DValue`: prove $\frac{d}{dx}\bigl(\frac{1}{5}\log(\cosh(5x))\bigr) = \tanh(5x)$.
  - `example1DPDEResidual_paper_eq`: proves that for $q(x) = \frac{1}{2}x^2$, the PDE residual equals $\frac{1}{2}(x^2 - \tanh^2(5x))$.
  - `example1DPDEResidual_paper_one_pos` and `example1DPDEResidual_paper_one_ne_zero`: prove that at $x = 1 \in [-1, 1]$, the PDE residual with $q(x) = \frac{1}{2}x^2$ is strictly positive and hence nonzero.
  - `example1DStateCostRepaired` and `example1DPDEResidual_repaired_eq_zero`: prove that with the repaired state cost $q(x) = \frac{1}{2}\tanh^2(5x)$, the PDE residual vanishes identically for all $x \in \mathbb{R}$.

### 2. Editorial Note on Parenthesization in Display Equation (2a) vs. Lemma 2 and Policy Evaluation Equation (10)

- **Source Location**: `arXiv:2410.05071v1`, Section II-B, Theorem 1, Equation (2a) (`main.tex`, lines 283–285) vs. Section II-C, Lemma 2 (`main.tex`, line 365) and Section III-A, Equation (10) (`policyEvaluation.tex`, line 77).
- **Note**: In Lemma 2 (`main.tex`, line 365) and in Policy Evaluation Equation (10) (`policyEvaluation.tex`, line 77), the $1/\sqrt{m}$ factor multiplies the entire sum $1 + \kappa_1\sqrt{\log(\delta^{-1})} + \kappa_2\sqrt{\log(2(1 + 2RL\sqrt{m}))}$ (whereas Subsection II-D, line 632, cites Theorem 1 of `[lamperski2024approximation]` for Equation (2a) rather than displaying the sum). In display Equation (2a) (`main.tex`, lines 283–285), the closing parenthesis is placed before the $+\,\kappa_2\sqrt{\log(2(1 + 2RL\sqrt{m}))}$ term. Because $m \ge 1$ implies $1/\sqrt{m} \le 1$, the sharp bound from Lemma 2 applied at $\delta/2$ implies literal display Equation (2a) (`lemma2ErrorBound_half_le_eq2a`), and `theorem_main` in `Papers/arxiv_2410_05071/MainTheorem.lean` establishes both forms simultaneously.

## Source & Attribution

- **Title**: *Function Gradient Approximation with Random Shallow ReLU Networks with Control Applications*
- **Author(s)**: Andrew Lamperski, Siddharth Salapaka
- **Copyright**: Copyright © 2024 Andrew Lamperski, Siddharth Salapaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.05071 (`arXiv:2410.05071v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Formalization Scope

This package formalizes the results of `arXiv:2410.05071v1` inside `namespace Papers.arxiv_2410_05071` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Problem Setup and Assumptions (Section II-A & II-B, `Defs.lean`)**:
   - Canonical Euclidean space `EuclideanSpace ℝ (Fin n)` ($\mathbb{R}^n$), closed ball `closedBallR n R` ($\mathcal{B} = \{x \in \mathbb{R}^n \mid \|x\|_2 \le R\}$), unit sphere `UnitSphere n` ($\mathbb{S}^{n-1}$), surface measure `sphereSurfaceMeasure n` ($\mu_{n-1} = \mathrm{volume.toSphere}$), and surface area `sphereArea n` ($A_{n-1} = \frac{2\pi^{n/2}}{\Gamma(n/2)}$).
   - Essential-supremum norms `lInfNormOnBall` ($\|\cdot\|_{L_\infty(\mathcal{B})}$), `vecL2LInfNormOnBall` ($\|\cdot\|_{2, L_\infty(\mathcal{B})}$), and `vecLInfLInfNormOnBall` ($\|\cdot\|_{\infty, L_\infty(\mathcal{B})}$).
   - Fourier transform `fourierTransform` ($\hat{f}(\omega) = \int_{\mathbb{R}^n} f(x)e^{-2\pi j \omega^\top x}\,dx$) and inverse Fourier transform `invFourierTransform`, matching Mathlib's `𝓕` and `𝓕⁻`.
   - **Assumption 1** (`SatisfiesSmoothnessAssumption f k ρ`): continuity and integrability of $f$, $k \ge n + 3$, and radial decay $\|\hat{f}(\omega)\| \le \frac{\rho}{1 + \|\omega\|_2^k}$.
   - **Assumption 2** (`SatisfiesPositiveDensityAssumption R P Pmin`): probability density $P$ on $\mathbb{S}^{n-1} \times [-R, R]$ bounded below by $P_{\min} > 0$, instantiated on the uniform density `uniformSampleDensity n R` ($P_{\min} = \frac{1}{2RA_{n-1}}$).
   - Shallow ReLU network `shallowReluNet` ($\mathbf{f}_N(x) = a^\top x + b + \sum_{i=1}^m c_i \sigma(\alpha_i^\top x - t_i)$), formal step gradient `shallowReluGrad`, and importance-sampling specializations `importanceSamplingNet` and `importanceSamplingGrad` with $c_i = \frac{g(\alpha_i, t_i)}{m P(\alpha_i, t_i)}$.

2. **Integral Representation (Section II-C, Lemma 1, `IntegralRepresentation.lean`)**:
   - Polar-coordinate radial moment bounds for $\|\hat{f}(\omega)\|\,\|\omega\|_2^p$ ($p \in \{0, 1, 2\}$), Fourier inversion $f(x) = \int_{\mathbb{R}^n} \mathrm{Re}(\hat{f}(\omega)e^{2\pi j \omega^\top x})\,d\omega$, differentiation under the integral sign for $\nabla f(x)$, and 1D Taylor expansion with ReLU remainder.
   - Explicit Radon-like kernel `integralKernelG`, linear coefficient `integralVecA`, and scalar offset `integralScalarB`, proving **Lemma 1** (`isIntegralRepresentation_of_smoothness` and `lemma_integral`).

3. **High-Probability Function Approximation (Section II-C, Lemma 2, `FunctionApproximation.lean`)**:
   - Sub-Gaussian Hoeffding MGF and Lipschitz bounds for single-neuron importance-sampling errors, $\varepsilon$-net covering numbers on $\mathcal{B}$, expected supremum bounds over finite covers, and McDiarmid bounded-differences concentration, proving **Lemma 2** (`lemma_importance_of_rep` and `lemma_importance_lInfNormOnBall_of_rep`, and paper-binder forms `lemma_importance` and `lemma_importance_lInfNormOnBall` in `MainTheorem.lean`).

4. **High-Probability Gradient Approximation (Section II-C, Lemma 3, `GradientApproximation.lean`)**:
   - Fréchet differentiability of `shallowReluNet` away from the Lebesgue-null hyperplane arrangement $\bigcup_{i=1}^m \{x \in \mathbb{R}^n \mid \alpha_i^\top x = t_i\}$ (`ae_gradient_shallowReluNet_eq`).
   - VC-dimension bound $\mathrm{VCdim} \le n + 1$ and Sauer–Shelah growth bound $(m + 1)^{n + 1}$ for linear halfspace indicators (`hasVCDimLe_linearHalfspaceSublevels`, `card_tupleTrace_linearHalfspaceSublevels_le`), Rademacher complexity and empirical-process symmetrization bounds for coordinate and directional gradient classes, proving **Lemma 3** (`lemma3_importanceSamplingGrad_approx` and `lemma3_gradient_importanceSamplingNet_approx`, and paper-binder forms `lemma_gradApprox` and `lemma_gradApprox_frechet` in `MainTheorem.lean`).

5. **Main Simultaneous Approximation Theorem and Gaussian Witness (Section II-B & II-D, Theorem 1, `MainTheorem.lean`)**:
   - **Theorem 1** (`theorem_main`): combines Lemma 1, Lemma 2 at $\delta / 2$, and Lemma 3 at $\delta / 2$ via a union bound to prove simultaneous function and gradient approximation on $\mathcal{B}$ with probability at least $1 - \delta$, together with the output weight bound $|c_i| \le \frac{8\pi^2\rho}{m P_{\min}}$.
   - Concrete intended-domain non-vacuity witness `gaussianWitnessFun n` ($f(x) = e^{-\pi \|x\|_2^2}$ with $\hat{f}(\omega) = e^{-\pi \|\omega\|_2^2}$), proving Assumption 1 for all $k \ge n + 3$ (`satisfiesSmoothnessAssumption_gaussianWitnessFun_add_three`) and instantiating Theorem 1 on $\mathbb{R}^2$ (`exists_gaussian_main_theorem_witness`).

6. **Control Application: Policy Evaluation and Numerical Example (Section III-A & III-B, `PolicyEvaluation.lean`)**:
   - Control-affine system $\dot{x} = f(x) + g(x)u$, running cost $q(x) + \frac{1}{2}u^\top R u$, infinite-horizon value integral `policyValueIntegral`, unnumbered policy evaluation PDE `SatisfiesPolicyEvaluationPDE`, and verification that any solution to the PDE with $V(x(t)) \to 0$ equals the infinite-horizon cost (`policyValueIntegral_eq_of_satisfiesPolicyEvaluationPDE`).
   - Equivalence between the Section III-A block feature network $\hat{V}_\phi(x) = \mathbf{W}\Phi(\boldsymbol{\Theta}x + \mathbf{b})$ and `shallowReluNet` (`peBlockNetEval_eq_shallowReluNet`), plus the high-probability joint value and gradient policy evaluation bounds Equation (10) (`policy_evaluation_high_prob_bound`) and Equation (9) (`policy_evaluation_joint_error_lt_eps`).
   - Analysis of the Subsection III-B 1D numerical example $V_\phi(x) = \frac{1}{5}\log(\cosh(5x))$ (`example1DValue`, `example1DPDEResidual_paper_one_ne_zero`, `example1DPDEResidual_repaired_eq_zero`, `example1DMultiplierFourier`; see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II-A & II-B (Setup, Assumptions 1–2, Constants) | `Papers/arxiv_2410_05071/Defs.lean` | `UnitSphere`, `sphereSurfaceMeasure`, `sphereArea`, `closedBallR`, `lInfNormOnBall`, `vecL2LInfNormOnBall`, `vecLInfLInfNormOnBall`, `fourierTransform`, `SatisfiesSmoothnessAssumption`, `SatisfiesPositiveDensityAssumption`, `shallowReluNet`, `shallowReluGrad`, `importanceSamplingNet`, `importanceSamplingGrad`, `IsIntegralRepresentation` |
| Section II-C (Lemma 1: Integral Representation) | `Papers/arxiv_2410_05071/IntegralRepresentation.lean` | `invFourierTransform_fourierTransform_eq`, `hasGradientAt_of_smoothness`, `taylor_relu_identity`, `integralKernelG`, `integralVecA`, `integralScalarB`, `isIntegralRepresentation_of_smoothness`, `lemma_integral` |
| Section II-C (Lemma 2: Function Approximation) | `Papers/arxiv_2410_05071/FunctionApproximation.lean` | `hasSubgaussianMGF_thetaClamped`, `exists_finset_isCover_closedBallR_card_le`, `integral_zClamped_le`, `hasBoundedDifferences_zClamped`, `lemma2ErrorBound`, `lemma_importance_of_rep`, `lemma_importance_lInfNormOnBall_of_rep` |
| Section II-C (Lemma 3: Gradient Approximation) | `Papers/arxiv_2410_05071/GradientApproximation.lean` | `ae_gradient_shallowReluNet_eq`, `hasVCDimLe_linearHalfspaceSublevels`, `card_tupleTrace_linearHalfspaceSublevels_le`, `absPopulationRademacherComplexity_le_of_subset_dirGradClass`, `gradLInfBound`, `gradL2Bound`, `lemma3_importanceSamplingGrad_approx`, `lemma3_gradient_importanceSamplingNet_approx` |
| Section II-B & II-D (Theorem 1 & Proof) | `Papers/arxiv_2410_05071/MainTheorem.lean` | `lemma_importance`, `lemma_importance_lInfNormOnBall`, `lemma_gradApprox`, `lemma_gradApprox_frechet`, `gradL2Bound_half_le_zeta`, `abs_importanceCoeffs_le`, `lemma2ErrorBound_half_le_eq2a`, `theorem_main`, `gaussianWitnessFun`, `exists_gaussian_main_theorem_witness` |
| Section III-A & III-B (Policy Evaluation & Example) | `Papers/arxiv_2410_05071/PolicyEvaluation.lean` | `SatisfiesPolicyEvaluationPDE`, `policyValueIntegral_eq_of_satisfiesPolicyEvaluationPDE`, `peBlockNetEval_eq_shallowReluNet`, `policy_evaluation_high_prob_bound`, `policy_evaluation_joint_error_lt_eps`, `example1DValue`, `example1DPDEResidual_paper_one_ne_zero`, `example1DPDEResidual_repaired_eq_zero`, `example1DMultiplierFourier` |

## Statement-by-Statement Fidelity Table

| Source Item | Source Location (`arXiv:2410.05071v1`) | Lean Declaration | Module | Carrier / Domain | Hypotheses & Quantifiers | Fidelity Status |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Surface Area $A_{n-1} = \frac{2\pi^{n/2}}{\Gamma(n/2)}$ | Section II-A, p. 1, col. 2 (`main.tex` l. 139) | `sphereSurfaceMeasure_real_univ` | `Defs.lean` | `EuclideanSpace ℝ (Fin n)`, `(volume).toSphere` | $n \in \mathbb{N}$ | Exact match via `TauCeti.toSphere_volume_apply_univ` |
| Norm Bound $\|g\|_{2, L_\infty(\mathcal{B})} \le \sqrt{n}\|g\|_{\infty, L_\infty(\mathcal{B})}$ | Section II-A, p. 1, col. 2 (`main.tex` l. 166) | `vecL2LInfNormOnBall_le_sqrt_mul_vecLInfLInfNormOnBall` | `Defs.lean` | `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` | $\forall R, g$ | Exact match |
| Assumption 1 (Fourier Decay) | Section II-B, p. 2, col. 1 (`main.tex` l. 225–232) | `SatisfiesSmoothnessAssumption` | `Defs.lean` | `EuclideanSpace ℝ (Fin n) → ℝ` | Continuous, integrable $f$, $k \ge n + 3$, $\rho > 0$, $\|\hat{f}(\omega)\| \le \rho / (1 + \|\omega\|_2^k)$ | Exact match |
| Assumption 2 (Positive Density) | Section II-B, p. 2, col. 1 (`main.tex` l. 253–264) | `SatisfiesPositiveDensityAssumption`, `satisfiesPositiveDensityAssumption_uniformSampleDensity` | `Defs.lean` | `SampleParam n → ℝ` on $\mathbb{S}^{n-1} \times [-R, R]$ | $R > 0$, $P_{\min} > 0$, probability density $P(\alpha, t) \ge P_{\min}$ on $[-R, R]$ | Exact match + uniform density witness $P_{\min} = \frac{1}{2RA_{n-1}}$ |
| Theorem 1 (Eq. (2a)–(2b)) | Section II-B, p. 2, col. 1–2 (`main.tex` l. 267–309) & Section II-D (`main.tex` l. 626–639) | `theorem_main` | `MainTheorem.lean` | `EuclideanSpace ℝ (Fin n) → ℝ`, `Measure.pi (sampleMeasure R P)` | $n \ge 1$, Assumptions 1 & 2, $\forall m \ge n + 1, \delta \in (0, 1)$ | Exact match (proves both sharp Lemma 2 bound at $\delta/2$ and literal display Eq. (2a), plus Eq. (2b) for both step and Fréchet gradients) |
| Lemma 1 (Eq. (3a)–(3b)) | Section II-C, p. 2, col. 2 (`main.tex` l. 320–353) | `isIntegralRepresentation_of_smoothness`, `lemma_integral` | `IntegralRepresentation.lean` | `EuclideanSpace ℝ (Fin n) → ℝ` | $n \ge 1, R > 0$, Assumption 1 | Exact match (function integral representation, Fréchet gradient representation, and bounds on $g, a, b$) |
| Lemma 2 | Section II-C, p. 3, col. 1 (`main.tex` l. 358–371) | `lemma_importance`, `lemma_importance_lInfNormOnBall`, `lemma_importance_of_rep` | `MainTheorem.lean`, `FunctionApproximation.lean` | `EuclideanSpace ℝ (Fin n) → ℝ` | $n \ge 1, m \ge 1$, Assumptions 1 & 2, $\delta \in (0, 1)$ | Exact match (both $\|\cdot\|_{L_\infty(\mathcal{B})}$ and pointwise $\sup_{x \in \mathcal{B}}$) |
| Lemma 3 | Section II-C, p. 3, col. 2 (`main.tex` l. 460–478) | `lemma_gradApprox`, `lemma_gradApprox_frechet`, `lemma3_importanceSamplingGrad_approx` | `MainTheorem.lean`, `GradientApproximation.lean` | `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` | $n \ge 1, m \ge n + 1$, Assumptions 1 & 2, $\delta \in (0, 1)$ | Exact match (both $\|\cdot\|_{\infty, L_\infty(\mathcal{B})}$ and $\|\cdot\|_{2, L_\infty(\mathcal{B})}$, for step and Fréchet gradients) |
| Policy Evaluation PDE (unnumbered) | Section III-A, p. 4, col. 2 (`policyEvaluation.tex` l. 17–25) | `SatisfiesPolicyEvaluationPDE`, `policyValueIntegral_eq_of_satisfiesPolicyEvaluationPDE` | `PolicyEvaluation.lean` | `EuclideanSpace ℝ (Fin n) → ℝ` | Differentiable $V_\phi$, closed-loop trajectory $\dot{x} = f(x) + g(x)\phi(x)$, $V_\phi(x(t)) \to 0$ | Exact match |
| High-Probability Policy Evaluation Bounds (Eq. (9)–(10)) | Section III-A, p. 5, col. 1 (`policyEvaluation.tex` l. 63–84) | `peBlockNetEval_eq_shallowReluNet`, `policy_evaluation_high_prob_bound`, `policy_evaluation_joint_error_lt_eps` | `PolicyEvaluation.lean` | `EuclideanSpace ℝ (Fin n) → ℝ` | $n \ge 1$, Assumptions 1 & 2 on $V_\phi$, $m \ge n + 1, \delta \in (0, 1)$ | Exact match |
| Subsection III-B 1D Numerical Example | Section III-B, p. 5, col. 1–2 (`policyEvaluation.tex` l. 86–129) | `example1DValue`, `example1DPDEResidual_paper_one_ne_zero`, `example1DPDEResidual_repaired_eq_zero`, `example1DMultiplierFourier` | `PolicyEvaluation.lean` | `ℝ → ℝ` | $f(x) = 0, g(x) = 1, \phi(x) = -\tanh(5x), R = 1, V_\phi(x) = \frac{1}{5}\log(\cosh(5x))$ | Formalizes both the stated cost $q(x) = \frac{1}{2}x^2$ (counterexample at $x = 1$) and repaired cost $q(x) = \frac{1}{2}\tanh^2(5x)$ (see `## Formalization Notes`) |
