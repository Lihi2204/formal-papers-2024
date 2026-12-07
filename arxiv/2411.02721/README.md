# Differentiability and Approximation of Probability Functions under Gaussian Mixture Models

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, lemmas, theorems, corollaries, and numerical example from Gonzalo Contador, Pedro Pérez-Aros, and Emilio Vilches, *Differentiability and Approximation of Probability Functions under Gaussian Mixture Models* (`arXiv:2411.02721v2`, 2024).

## Formalization Notes

The notes below record minor statement discrepancies and scope adjustments identified while formalizing Gonzalo Contador, Pedro Pérez-Aros, and Emilio Vilches, *Differentiability and Approximation of Probability Functions under Gaussian Mixture Models* (`arXiv:2411.02721v2`, 2024; `Differentiability_Gaussian_Mixture_Models.tex`). Each discrepancy item below is accompanied by a compiling genuine-carrier counterexample and verified repair in `Papers/arxiv_2411_02721/Errata.lean`.

### 1. Cholesky Factorization Convention (Section 2.3 vs. Section 2.1)

- **Location**: `Differentiability_Gaussian_Mixture_Models.tex`, Section 2.3 (line 260) vs. Section 2.1 (line 199) and Section 2.3 (line 275).
- **Note**: Line 260 writes $\Sigma(c) := \mathfrak{L}(c)^\top \mathfrak{L}(c)$, whereas Section 2.1 (line 199) defines the Cholesky factor via $L L^\top = \Sigma$ and Section 2.3 (line 275) represents $\xi \mid \{C = c\} = \mathfrak{z}(c) + R \mathfrak{L}(c) \Theta$, whose covariance is $\mathfrak{L}(c)\mathfrak{L}(c)^\top$. For a non-symmetric factor $\mathfrak{L}(c)$, $\mathfrak{L}(c)^\top \mathfrak{L}(c) \neq \mathfrak{L}(c)\mathfrak{L}(c)^\top$.
- **Counterexample and formalization**: `erratum1_cholesky_transpose_counterexample` constructs $L_{\mathrm{cex}} = \bigl(\begin{smallmatrix} 1 & 0 \\ 1 & 1 \end{smallmatrix}\bigr)$ and proves $L_{\mathrm{cex}}^\top L_{\mathrm{cex}} \neq L_{\mathrm{cex}} L_{\mathrm{cex}}^\top$; `erratum1_cholesky_repair` and `covMat` adopt $\Sigma(c) = \mathfrak{L}(c)\mathfrak{L}(c)^\top$.

### 2. Omitted Continuity and Convexity Hypotheses in Proposition 1

- **Location**: `Differentiability_Gaussian_Mixture_Models.tex`, Section 3, Proposition 1 (lines 305–308).
- **Note**: Proposition 1 assumes only that $\mathfrak{z}$, $\Sigma$, and $g$ are measurable, and concludes that $x \mapsto e_c(x, v)$ is continuous at any $\mathfrak{z}$-uniform Slater point. The proof in Appendix A (line 515) explicitly uses the convexity of $g(x, \cdot)$ and continuity of $g(\cdot, \xi)$. Without either hypothesis, $x \mapsto e_c(x, v)$ can be discontinuous at a $\mathfrak{z}$-uniform Slater point.
- **Counterexample and formalization**: `erratum2_discontinuous_counterexample` ($g_{\mathrm{disc}}(x, \xi) = \mathbf{1}_{x \neq 0}(\|\xi\| - 1) - \mathbf{1}_{x = 0}$) and `erratum2_nonconvex_counterexample` ($g_{\mathrm{ncvx}}(x, \xi) = \min(\|\xi\| - 1, x_0)$) establish discontinuity at $x = 0$; `continuousAt_radialProb_of_isUniformSlaterAt` restores continuity under $x$-continuity and $\xi$-convexity of $g$.

### 3. Omitted Minus Sign and Domain Scope in Lemma 1

- **Location**: `Differentiability_Gaussian_Mixture_Models.tex`, Appendix B, Lemma 1 (lines 533–548).
- **Note**:
  1. The implicit-function gradient formula in Lemma 1 omits the minus sign from applying the implicit function theorem to $g(x, \mathfrak{z}(c) + \rho_c(x, v)\mathfrak{L}(c)v) = 0$, writing $+\nabla_x g / \langle \nabla_z g, \mathfrak{L}(c)v \rangle$ instead of $-\nabla_x g / \langle \nabla_z g, \mathfrak{L}(c)v \rangle$.
  2. The integral representation of $e_c(x, v)$ in Lemma 1 writes $(x, v, c) \in \mathbb{B}_\varepsilon(\bar{x}) \times \mathbb{S}^{m-1} \times \mathcal{C}$ before $\varepsilon$ is introduced and quantifies over all $c \in \mathcal{C}$ rather than the full-measure Slater locus $\tilde{\mathcal{C}}$ where the $\mathfrak{z}$-uniform Slater condition holds; similarly the directional-derivative lower bound in Lemma 1 requires $(v, c) \in F(x)$ so that $0 < \rho_c(x, v) < +\infty$.
- **Counterexample and formalization**: `erratum3_missing_minus_sign_counterexample` verifies for $g(x, \xi) = x_0 + \xi_0 - 1$ at $(x_0, v) = (0, 1)$ that $\nabla_x \rho_c(0, 1) = -1 \neq +1$; `hasStrictFDerivAt_and_contDiffAt_radialRadius_toReal` and `gradient_radialRadius_toReal_eq` prove the signed formula on $U \times \mathbb{S}^{m-1} \times (\tilde{\mathcal{C}} \cap F(x))$.

### 4. Normalizing Constant $c_0$ and $\gamma_0^{-1}$ in Theorem B.1 Claim 2

- **Location**: `Differentiability_Gaussian_Mixture_Models.tex`, Appendix B, Proof of Theorem B.1, Claim 2 (lines 606–616).
- **Note**:
  1. Line 608 writes the chi density normalizing constant as $c_0 = \frac{2\pi^{m/2}}{\Gamma(m/2)}$ (the surface area of $\mathbb{S}^{m-1}$) instead of $\bigl(2^{m/2 - 1}\Gamma(m/2)\bigr)^{-1}$ from the chi density definition in Section 2.1 (line 212).
  2. Dividing by $\langle \nabla_z g, \mathfrak{L}(c)v \rangle \ge -g(x, \mathfrak{z}(c))/\rho_c(x, v) > \gamma_0 / \rho_c(x, v)$ introduces the factor $\gamma_0^{-1}\rho_c(x, v)$, whereas lines 611 and 616 write $\gamma_0$ in the numerator.
- **Counterexample and formalization**: `erratum4_constants_counterexample` and `erratum4_ineqxast_counterexample` construct a parameter tuple violating the printed Claim 2 bound; `erratum4_claim2_bound_repair` and `norm_le_radialProbGradBound_of_mem_innerFrechetSubdiff` prove the bound with $\bigl(2^{m/2 - 1}\Gamma(m/2)\bigr)^{-1}$ and $\gamma_0^{-1}$.

### 5. Section 5 Gradient Prefactor and Local Exponential Growth

- **Location**: `Differentiability_Gaussian_Mixture_Models.tex`, Section 5 (lines 411 and 419).
- **Note**:
  1. Differentiating $\frac{\Gamma(2\delta)}{2^{2\delta - 1}\Gamma(\delta)^2}(1 - c^2)^{\delta - 1} F_{\chi}^{2, c^2/(1-c^2)}\bigl(\frac{\|x\|^2 + 2}{1 - c^2}\bigr)$ with respect to $x$ brings down a factor of $\frac{2x}{1 - c^2}$, leaving $2^{2\delta - 2}$ in the denominator of $\nabla\Phi(x)$ rather than $2^{2\delta}$ (line 411).
  2. For $g(x, \xi) = \|\xi\|^2 - \|x\|^2 - 2$, $\|\nabla_x g(x, \xi)\| = 2\|x\|$, so $\|\nabla_x g(x, \xi)\| \le 2\exp(\|\xi\|)$ (line 419) holds on $\|x\| \le 1$ rather than for all $x \in \mathbb{R}^n$, while the local exponential growth condition (Definition 1) holds at every $\bar{x} \in \mathbb{R}^n$ with $a = 2(\|\bar{x}\| + 1)$.
- **Counterexample and formalization**: `erratum5_grad_prefactor_counterexample` and `erratum5_global_exp_growth_counterexample` demonstrate both discrepancies; `erratum5_grad_prefactor_repair`, `section5_gradient_probFun_eq`, and `erratum5_local_exp_growth_repair` establish the amended formulas.

### 6. Zero-Extension Outside the Full-Measure Slater Locus in Theorem B.1 (`theorem01`)

- **Location**: `Differentiability_Gaussian_Mixture_Models.tex`, Appendix B, Theorem B.1 and Proof of Theorem 3.1.
- **Note**: Theorem B.1 establishes $C^1$ smoothness and the gradient formula for $x \mapsto e_c(x, v)$ on $\mathbb{B}_\varepsilon(\bar{x}) \times \mathbb{S}^{m-1} \times \tilde{\mathcal{C}}$ (where $\tilde{\mathcal{C}} \subseteq \mathcal{C}$ is the full-measure $\mathfrak{z}$-uniform Slater locus), and states the uniform bound $\|\nabla_x e_c(x, v)\| \le \hat{\kappa}$ for all $c \in \mathcal{C}$. As noted in the proof of Theorem 3.1, $\nabla_x e_c(x, v)$ is extended by $0$ for $c \notin \tilde{\mathcal{C}}$. In Lean, `theorem01` makes this zero-extension explicit via `if c ∈ C_sl then radialProbGrad z L g c x v else 0` for all `c : C`, while proving the $C^1$, Lipschitz, and unextended gradient norm bounds for all `c ∈ C_sl`.

### 7. Parameter Domain Restriction (`Icc (-1) 1`) in `NumericalExample.lean`

- **Location**: `Differentiability_Gaussian_Mixture_Models.tex`, Section 5 (`NumericalExample.lean`).
- **Note**: `boundedMixtureParams_numMean_numChol_Icc` restricts the parameter type to `Icc (-1) 1` (the closed support $[-1, 1]$ of the Beta mixing measure `betaMixMeasure δ`), since `numMean c = (0, c)ᵀ` is unbounded on all of `ℝ`. Both `section5_probFun_eq_integral_noncentralChiSquared` and `section5_gradient_probFun_eq` hold for all $\delta > 0$.

## Source & Attribution

- **Title**: *Differentiability and Approximation of Probability Functions under Gaussian Mixture Models*
- **Author(s)**: Gonzalo Contador, Pedro Pérez-Aros, Emilio Vilches
- **Copyright**: Copyright © 2024 Gonzalo Contador, Pedro Pérez-Aros, Emilio Vilches (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.02721 (`arXiv:2411.02721v2`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical definition, proposition, lemma, theorem, corollary, and analytical identity in the compiled source manuscript (`Differentiability_Gaussian_Mixture_Models.tex`, lines 1–671) is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Empirical simulation tables (`Tables 1–2`) and plots (`Figures 1–2`) reporting numerical Monte Carlo experiments in Section 5 are not formalized as theorems; all analytical formulas in Section 5 are formalized in `NumericalExample.lean`.
- Five minor statement discrepancies and two scope adjustments in the source preprint are documented with genuine-carrier counterexamples and verified repairs in `## Formalization Notes` and `Papers/arxiv_2411_02721/Errata.lean`.

## Module Map

| Module | Source Section | Main Formalized Results |
|:--- |:--- |:--- |
| `PaperLib/Probability/Distributions/SphericalRadial.lean` | Section 2.1 | Spherical–radial decomposition of standard and factorized multivariate Gaussian laws `N(μ, L Lᵀ)` |
| `Papers/arxiv_2411_02721/Model.lean` | Sections 2.3 & 3 | `covMat`, `gmmKernel`, `gmmMeasure`, `BoundedMixtureParams`, `condProb` (`φ_c`), `probFun` (`Φ`), `radialProb` (`e_c`), `IsUniformSlaterAt`, Proposition 1, Definition 1 |
| `Papers/arxiv_2411_02721/RadialFunction.lean` | Appendix B (Radius Function, Lemma 1, Proposition 2) | `finDirSet` (`F(x)`), `infDirSet` (`I(x)`), `radialRadius` (`ρ_c`), Lemma 1, Proposition 2 |
| `Papers/arxiv_2411_02721/Differentiability.lean` | Section 3 & Appendix B (Theorem B.1, Theorem 3.1) | `radialProbGrad`, Claims 1–3, Theorem B.1 (`C¹` smoothness and uniform gradient bound for `e_c`), Theorem 3.1 (`C¹` smoothness and integral formula for `∇Φ`) |
| `Papers/arxiv_2411_02721/MonteCarlo.lean` | Section 4 & Appendix C (Theorem 4.1, Corollaries 1–2) | `naiveMCProb`, `sphericalMCProb`, `sphericalMCGrad`, Theorem 4.1 (uniform SLLN on compact sets), Corollary 1 (CLT), Corollary 2 (convergence in probability), variance inequality `σ_x² ≤ \tilde{σ}_x²` |
| `Papers/arxiv_2411_02721/NumericalExample.lean` | Section 5 | Symmetric Beta mixing measure on `(-1, 1)`, marginal density `f_ξ`, non-central `χ²` representation of `Φ(x)` and `∇Φ(x)`, uniform Slater and exponential growth verification, closed-form `ρ_c`, `e_c`, and `∇_x e_c` |
| `Papers/arxiv_2411_02721/Errata.lean` | Sections 2.3, 3, 5 & Appendix B | Genuine-carrier counterexamples and verified repairs for the five source discrepancies |
