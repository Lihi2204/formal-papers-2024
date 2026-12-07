# Complex-Valued Signal Recovery using the Bayesian LASSO (`arXiv:2403.16992v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, hierarchical Bayesian inverse-problem models, full conditional distributions, theorems, corollaries, rejection and perturbation-optimization sampling algorithms, forward and differencing operators, and LASSO MAP equivalences from Dylan Green, Jonathan Lindbloom, and Anne Gelb, *"Complex-Valued Signal Recovery using the Bayesian LASSO"* (`arXiv:2403.16992v1`).

## Formalization Notes

The notes below record mathematical discrepancies encountered in the compiled LaTeX source of:

- Dylan Green, Jonathan Lindbloom, and Anne Gelb, *"Complex-Valued Signal Recovery using the Bayesian LASSO"*, `arXiv:2403.16992v1` (2024-03-25), https://arxiv.org/abs/2403.16992.

Each item below cites the compiled `.tex` location in `arXiv:2403.16992v1`, gives a compiling counterexample on canonical carriers in [`ErrataExamples.lean`](Papers/arxiv_2403_16992/ErrataExamples.lean) satisfying the paper's standing assumptions, and notes the amended statement proved under standard Lean axioms.

---

### 1. Normalizing Constant of the Complex Radial Laplace Prior (`eq:prior_signal`)

- **Source location**: `2_preliminaries.tex`, lines 38–40, Equation `(2.4)` (`eq:prior_signal`).
- **Source statement**: For $\bm z = \bm a + i\bm b \in \mathbb{C}^n$ and $\eta > 0$, the sparse-magnitude conditional prior density is written as
  $$f_{\mathcal{Z}|\upeta}(\bm z|\eta) = f_{\mathcal{A},\mathcal{B}|\upeta}(\bm a,\bm b|\eta) = \frac{1}{(2\eta)^n}\exp\!\left(-\frac{1}{\eta}\sum_{j=1}^n \sqrt{a_j^2 + b_j^2}\right).$$
- **Note**: In polar coordinates on $\mathbb{R}^2 \cong \mathbb{C}$, $\iint_{\mathbb{R}^2} \exp(-\sqrt{a^2 + b^2}/\eta)\,\mathrm{d}a\,\mathrm{d}b = \int_0^{2\pi}\!\int_0^\infty r e^{-r/\eta}\,\mathrm{d}r\,\mathrm{d}\theta = 2\pi\eta^2$, rather than the 1D Laplace integral $2\eta$. Consequently, the printed expression integrates over $\mathbb{C}^n$ to $(\pi\eta)^n$, which differs from $1$ whenever $\eta \neq \pi^{-1}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2403_16992.erratum_prior_signal_integral_ne_one` (`ErrataExamples.lean`) proves that for $n = 1$ and $\eta = 1 > 0$, $\int_{z \in \mathbb{C}^1} \text{sparseMagPriorKernel } 1\, z = \pi \neq 1$.
  - `Papers.arxiv_2403_16992.integral_sparseMagPriorKernel`, `normalizedSparseMagPriorPDF`, and `integral_normalizedSparseMagPriorPDF_eq_one` (`CVBLConditionals.lean`) prove that the normalized density carries prefactor $(2\pi\eta^2)^{-n}$ and integrates to $1$ on $\mathbb{C}^n$ for every $\eta > 0$.

---

### 2. 2D Gaussian Normalization and Scale-Prior Shape in Sparse-Magnitude CVBL (`eq:posterior_signalL1`)

- **Source location**: `3_proposed_methods.tex`, lines 22–24 and lines 38–41, Equation `(4.2)` (`eq:posterior_signalL1`).
- **Source statement**: Section 4.1 models each pair $(a_j, b_j) \in \mathbb{R}^2$ conditionally on $\tau_j^2 > 0$ via the factor $(\sqrt{\tau_j^2})^{-1} \exp(-(a_j^2 + b_j^2)/(2\tau_j^2))$ paired with an exponential scale density $\tau_j^2 \mid \eta^{-2} \sim \mathrm{Exp}(\eta^{-2}/2)$ (`\exp(-\eta^{-2}\tau_j^2/2)` with prefactor $\eta^{-2}$), stating that this represents the 2D radial Laplace prior (`eq:prior_signal`) as a Gaussian scale mixture and yields the inverse Gaussian conditional `eq:invgauss_signalL1` for $\nu_j^2 = (\tau_j^2)^{-1}$.
- **Note**:
  1. Over $\mathbb{R}^2$, $\iint_{\mathbb{R}^2} (\sqrt{\tau_j^2})^{-1} \exp(-(a_j^2 + b_j^2)/(2\tau_j^2))\,\mathrm{d}a_j\,\mathrm{d}b_j = 2\pi\sqrt{\tau_j^2}$, whereas the normalized 2D isotropic Gaussian density $(2\pi\tau_j^2)^{-1} \exp(-(a_j^2 + b_j^2)/(2\tau_j^2))$ carries $(\tau_j^2)^{-1}$ rather than $(\tau_j^2)^{-1/2}$.
  2. Mixing the normalized 2D Gaussian $(2\pi\tau_j^2)^{-1}\exp(-(a_j^2 + b_j^2)/(2\tau_j^2))$ against an $\mathrm{Exp}(\eta^{-2}/2)$ density on $(0,\infty)$ diverges at $(a_j, b_j) = (0,0)$ (since $\tau^{-1} e^{-\eta^{-2}\tau/2}$ is not integrable near $0$) and evaluates to a $K_0$-Bessel density rather than the 2D radial Laplace prior; for a 2D group Lasso block ($p = 2$), the exact mixing law for $\tau_j^2$ is $\mathrm{Gamma}((p+1)/2, \eta^{-2}/2) = \mathrm{Gamma}(3/2, \eta^{-2}/2)$, whose extra $\tau_j^{1}$ factor combines with $(2\pi\tau_j^2)^{-1}$ to produce $(\tau_j^2)^{-1/2}$ in the joint kernel and thereby recover both the radial Laplace marginal and the paper's stated full conditionals for $\bm a$, $\bm b$, $\nu_j^2$, and $\eta^{-2}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2403_16992.erratum_sparseMag_2d_factor_integral_depends_on_tau` and `erratum_gaussian2d_exp_mixture_not_integrable_at_zero` (`ErrataExamples.lean`) prove both discrepancies at $\tau_j^2 \in \{1, 4\}$ and $\eta = 1$.
  - `Papers.arxiv_2403_16992.gaussian2d_mul_gamma_three_halves_eq_Ioi`, `normalizedSparseMagPriorPDF_eq_integral_gaussian2d_mul_gamma`, and `cvblSparseMagJointPosteriorKernel` (`CVBLConditionals.lean`) establish the exact 2D Gaussian–`Gamma(3/2, η⁻²/2)` scale-mixture identity and all resulting full conditionals.

---

### 3. Sign-Flipped Interaction Angle $\tilde{\alpha}_{i,k} = \mathrm{sgn}(k - i)\alpha_{i,k}$ in Theorem 4.3 (`thm:cond_vonmises`)

- **Source location**: `3_proposed_methods.tex`, lines 209–215 (`thm:cond_vonmises`), and `appendix_proofs.tex`, lines 60–66.
- **Source statement**: For $A = F_2^H F_2$ with entries $[A]_{j,k} = a_{j,k} e^{i\alpha_{j,k}}$ ($a_{j,k} \in \mathbb{R}$, $\alpha_{j,k} \in [-\pi, \pi)$) and $F_2^H \bm y = \bm q \odot e^{i\bm\varphi}$, Theorem 4.3 defines
  $$u_i = \frac{2q_i}{\sigma^2}\cos\varphi_i - \sum_{k \neq i} \frac{2a_{i,k}}{\sigma^2}\cos(\tilde{\alpha}_{i,k} + \phi_k), \qquad v_i = \frac{2q_i}{\sigma^2}\sin\varphi_i - \sum_{k \neq i} \frac{2a_{i,k}}{\sigma^2}\sin(\tilde{\alpha}_{i,k} + \phi_k),$$
  with $\tilde{\alpha}_{i,k} = \mathrm{sgn}(k - i)\alpha_{i,k}$.
- **Note**: Because $A = F_2^H F_2$ is Hermitian, $[A]_{k,i} = \overline{[A]_{i,k}} = a_{i,k} e^{-i\alpha_{i,k}}$, so the $(i,k)$ and $(k,i)$ off-diagonal terms in $\bm\theta^H A \bm\theta$ combine as $a_{i,k} e^{-i\phi_i + i\alpha_{i,k} + i\phi_k} + a_{i,k} e^{i\phi_i - i\alpha_{i,k} - i\phi_k} = 2a_{i,k}\cos(\phi_i - (\alpha_{i,k} + \phi_k))$ for *all* $k \neq i$, regardless of whether $k > i$ or $k < i$. Inserting $\mathrm{sgn}(k - i)$ negates $\alpha_{i,k}$ whenever $k < i$, altering both the concentration $\kappa_i$ and location $\mu_i$ when $\alpha_{i,k} \notin \{0, -\pi\}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2403_16992.erratum_cond_vonmises_alpha_tilde` (`ErrataExamples.lean`) constructs an explicit $m = n = 2$ instance with invertible $F = \begin{bsmallmatrix} 1 & i \\ 0 & 1 \end{bsmallmatrix}$, $\bm g = (1, 1) > 0$, $\sigma = 1 > 0$, $\bm q > 0$, and angles in $[-\pi, \pi)$ where at $i = 2$ (`Fin 2` index `1`), $\tilde{\alpha}_{2,1} = -\alpha_{2,1}$ changes the concentration from $\sqrt{8 - 4\sqrt{2}}$ to $\sqrt{8 + 4\sqrt{2}}$, so the conditional density is not proportional on $[-\pi, \pi)$ to $f_{\mathrm{vM}}(\cdot \mid \mu', \kappa_{\text{paper}})$ for any $\mu'$.
  - `Papers.arxiv_2403_16992.condVonMisesU`, `condVonMisesV`, and `cond_phase_density_eq_vonMises` (`PhasePosterior.lean`) use $\alpha_{i,k}$ directly without $\mathrm{sgn}(k - i)$.

---

### 4. Mean-Direction Formula for $\mu_i$ in Theorem 4.3 (`eq:kappamu`)

- **Source location**: `3_proposed_methods.tex`, lines 224–226, Equation `(4.17)` (`eq:kappamu`), and `appendix_proofs.tex`, line 72.
- **Source statement**: In Theorem 4.3 (`thm:cond_vonmises`), the von Mises location parameter $\mu_i$ for $u_i \cos\phi_i + v_i \sin\phi_i = \kappa_i \cos(\phi_i - \mu_i)$ is given as
  $$\mu_i = \begin{cases} \arctan(-v_i / u_i) & \text{if } u_i > 0, \\ \pi / 2 & \text{if } u_i = 0, \\ \arctan(-v_i / u_i) + \pi & \text{if } u_i < 0. \end{cases}$$
- **Note**: Expanding $\kappa_i \cos(\phi_i - \mu_i) = (\kappa_i \cos\mu_i)\cos\phi_i + (\kappa_i \sin\mu_i)\sin\phi_i$ requires $\cos\mu_i = u_i / \kappa_i$ and $\sin\mu_i = +v_i / \kappa_i$ when $\kappa_i > 0$, so $\tan\mu_i = +v_i / u_i$ rather than $-v_i / u_i$, and when $u_i = 0$ with $v_i < 0$ the required angle (modulo $2\pi$) is $-\pi/2$ rather than $+\pi/2$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2403_16992.erratum_kappamu_pos_u` (`ErrataExamples.lean`) disproves the $u_i > 0$ branch on $m = n = 1$ with unitary $F = 1$, $g_1 = 1 > 0$, $\sigma = \sqrt{2}$, and $y_1 = e^{i\pi/4}$ ($u_1 = \cos(\pi/4) > 0, v_1 = \sin(\pi/4) > 0$, where $\arctan(-v_1/u_1) = -\pi/4$ instead of $+\pi/4$).
  - `Papers.arxiv_2403_16992.erratum_kappamu_zero_u` (`ErrataExamples.lean`) disproves the $u_i = 0$ branch on $m = n = 1$ with unitary $F = 1$, $g_1 = 1 > 0$, $\sigma = \sqrt{2}$, and $y_1 = -i$ ($u_1 = 0, v_1 = -1 < 0$, where $\pi/2$ fails proportionality and $-\pi/2$ succeeds).
  - `Papers.arxiv_2403_16992.condVonMisesMu` and `condVonMisesMu_eq_piecewise` (`PhasePosterior.lean`) define $\mu_i = \mathrm{arg}(u_i + i v_i)$ and prove its exact quadrant-aware arctangent decomposition.

---

### 5. Omitted Location Shift $+\mu$ in Step 5 of Best–Fisher Rejection Sampling (`alg:rejAccCauchy`)

- **Source location**: `3_proposed_methods.tex`, lines 252–264, Algorithm 3 (`alg:rejAccCauchy`), Step 5 (line 262).
- **Source statement**: Algorithm 3 takes location $\mu$ and concentration $\kappa$ of the target von Mises distribution $f_{\mathrm{vM}}(\theta \mid \mu, \kappa)$ as inputs, and in Step 5 outputs $\theta = [\mathrm{sgn}(u_3 - 0.5)]\cos^{-1}(f)$.
- **Note**: The location input $\mu$ never appears in Steps 1–5; Step 5 outputs a zero-centered sample with law $\mathrm{vM}(0, \kappa)$ on $\mathbb{R}/2\pi\mathbb{Z}$ rather than $\mathrm{vM}(\mu, \kappa)$ (cf. Best and Fisher, *Appl. Statist.* 28(2), 1979, Step 4: $\theta = (\mu \pm \cos^{-1} f) \bmod 2\pi$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2403_16992.erratum_rejAccCauchy_step5_missing_shift` (`ErrataExamples.lean`) proves that at $\mu = \pi/2$ and $\kappa = 1 > 0$, the accepted unshifted output has law `vonMisesAngleMeasure 0 1 ≠ vonMisesAngleMeasure (π / 2) 1`.
  - `Papers.arxiv_2403_16992.bestFisher_rejection_cond_eq_vonMisesAngleMeasure` (`VonMisesSampling.lean`) and `map_bestFisherProposalAngle_add_loc_eq_wrappedCauchyMeasure` (`TransformConditionals.lean`) include the $+\mu$ shift on `AddCircle (2 * Real.pi)` and verify exact sampling of `vonMisesAngleMeasure μ κ`.

---

### 6. Realified Penalty Exponent in Classical Complex LASSO (`eq:sparsesig_classical_lasso_ab`)

- **Source location**: `4_numerical_results.tex`, lines 65–79, Equations `(5.6)`–`(5.7)` (`eq:sparsesig_classical_lasso` and `eq:sparsesig_classical_lasso_ab`).
- **Source statement**: Rewriting the complex sparse-signal LASSO objective $\lVert F\bm z - \bm y\rVert_2^2 + \lambda\lVert\bm z\rVert_1$ in terms of $\bm z = \bm a + i\bm b$ ($\bm a, \bm b \in \mathbb{R}^n$), Equation `(5.7)` writes the penalty term as $\lambda\sum_{j=1}^n \sqrt{a_j + b_j}$.
- **Note**: For $z_j = a_j + i b_j \in \mathbb{C}$, the complex modulus is $\lvert z_j\rvert = \sqrt{a_j^2 + b_j^2}$ rather than $\sqrt{a_j + b_j}$ (which is also undefined as a positive real penalty when $a_j + b_j < 0$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2403_16992.erratum_classical_lasso_ab_penalty` (`ErrataExamples.lean`) proves on $m = n = 1$, $F = 1$, $\bm y = 0$, $\lambda = 1$, $a_1 = 3$, $b_1 = 4$ that $\lVert F\bm z - \bm y\rVert_2^2 + \lambda\lVert\bm z\rVert_1 = 25 + 5 = 30$, whereas substituting $\sqrt{a_1 + b_1}$ gives $25 + \sqrt{7} \neq 30$.
  - `Papers.arxiv_2403_16992.classicalLassoRealObj` and `classicalLassoObj_eq_realObj` (`ForwardOperators.lean`) use $\sum_{j=1}^n \sqrt{a_j^2 + b_j^2}$ and prove exact equality with `classicalLassoObj`.

---

### 7. Transform-Domain Prior Mean Specification in Perturbation-Optimization (`alg:pert_bef_opt`)

- **Source location**: `4_numerical_results.tex`, lines 102–112, Algorithm 5 (`alg:pert_bef_opt`), Input specification (line 106).
- **Source statement**: The Input line specifies *"Mean $\bm\mu_p \in \mathbb{R}^n$, measurement $\bm y \in \mathbb{R}^m$, variances $\Sigma_p, \Sigma_\ell$, sparsifying transform $L \in \mathbb{R}^{k \times n}$, and forward model $F$ corresponding to Gaussian prior $f_{\mathcal{X}} = \mathcal{N}(L\bm\mu_p, \Sigma_p)$ and likelihood $f_{\mathcal{Y}|\mathcal{X}} = \mathcal{N}(F\bm x, \Sigma_\ell)$"*, followed by Step 1 ($\tilde{\bm\mu}_p \sim \mathcal{N}(\bm\mu_p, \Sigma_p)$), Step 2 ($\tilde{\bm y} \sim \mathcal{N}(\bm y, \Sigma_\ell)$), and Step 3 solving $(L^T \Sigma_p^{-1} L + F^T \Sigma_\ell^{-1} F)\bm x_s = L^T \Sigma_p^{-1} \tilde{\bm\mu}_p + F^T \Sigma_\ell^{-1} \tilde{\bm y}$.
- **Note**: For $L \in \mathbb{R}^{k \times n}$, Step 3 multiplies $\tilde{\bm\mu}_p$ by $L^T \Sigma_p^{-1}$, requiring $\Sigma_p \in \mathbb{R}^{k \times k}$ and $\bm\mu_p \in \mathbb{R}^k$ (not $\mathbb{R}^n$ when $k \neq n$); moreover, even when $k = n$ with invertible $L \neq I_n$, Steps 1–3 sample the posterior corresponding to the transform-domain Gaussian prior $L\mathcal{X} \sim \mathcal{N}(\bm\mu_p, \Sigma_p)$ — i.e., $\mathcal{X} \sim \mathcal{N}(L^{-1}\bm\mu_p, (L^T \Sigma_p^{-1} L)^{-1})$ — rather than $\mathcal{X} \sim \mathcal{N}(L\bm\mu_p, \Sigma_p)$. (In all RVBL/CVBL applications in Section 5.1, $\bm\mu_p = \bm 0$, where the two coincide.)
- **Counterexample and formalization**:
  - `Papers.arxiv_2403_16992.erratum_pert_bef_opt_prior_mean` and `erratum_pert_bef_opt_posterior_invertible` (`ErrataExamples.lean`) prove on $k = n = m = 1$ with $L = [2]$, $\mu_p = 1$, $y = 0$, $\Sigma_p = \Sigma_\ell = 1$, and both $F = 0$ and invertible $F = [1]$ that Steps 1–3 produce $\mathcal{N}(1/2, 1/4)$ and $\mathcal{N}(2/5, 1/5)$ (matching $L\mathcal{X} \sim \mathcal{N}(\mu_p, \Sigma_p)$), strictly differing from the laws $\mathcal{N}(2, 1)$ and $\mathcal{N}(1, 1/2)$ induced by $\mathcal{X} \sim \mathcal{N}(L\mu_p, \Sigma_p)$.
  - `Papers.arxiv_2403_16992.hasLaw_pertOptSample` and `pertOptPosterior_eq_const_mul_multivariateGaussianPDFReal` (`PerturbationOptimization.lean`) type $\bm\mu_p : k \to \mathbb{R}$ and prove exact sampling for the transform-domain prior density proportional to $\exp(-\frac{1}{2}(L\bm x - \bm\mu_p)^T \Sigma_p^{-1} (L\bm x - \bm\mu_p))$.

## Source & Attribution

- **Title**: *Complex-Valued Signal Recovery using the Bayesian LASSO*
- **Author(s)**: Dylan Green, Jonathan Lindbloom, Anne Gelb
- **Copyright**: Copyright © 2024 Dylan Green, Jonathan Lindbloom, Anne Gelb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16992 (`arXiv:2403.16992v1`, submitted 2024-03-25); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**:
  - **Sections 2–3 (`2_preliminaries.tex`)**: Complex Gaussian observation model and likelihood (`complexGaussianNoisePDF`, `complexLikelihood`), magnitude–phase decomposition (`splitMagPhase`), sparse-magnitude and sparse-transform priors, uniform phase prior on $[-\pi, \pi)^n$, Dirac and conjugate gamma hyperpriors, univariate and $k$-variate Gaussian–exponential scale-mixture representations of the Laplace prior, and all full conditional distributions of the real-valued Bayesian LASSO (RVBL) hierarchical model (multivariate Gaussian for $\bm x$, inverse Gaussian for $\nu_j^2 = (\tau_j^2)^{-1}$ when $(L\bm x)_j \neq 0$, degenerate $\mathrm{Gamma}(1/2, \eta^{-2}/2)$ when $(L\bm x)_j = 0$, and conjugate $\mathrm{Gamma}(r + k, \delta + \frac{1}{2}\sum_j \tau_j^2)$ for $\eta^{-2}$).
  - **Section 4 & Appendix A (`3_proposed_methods.tex`, `appendix_proofs.tex`)**: Complex-to-real splitting bridged to `Matrix.realify` and `TauCeti.complexToRealPi`; polar normalization and 2D Gaussian–$\mathrm{Gamma}(3/2, \eta^{-2}/2)$ scale mixture for the sparse-magnitude CVBL model and its full conditionals; transform-domain CVBL posterior marginalization, truncated multivariate Gaussian magnitude conditional (`thm:magpost`), unitary simplification (`thm:Funitary`), positive-orthant rejection-sampling exactness, single-coordinate von Mises phase conditional (`thm:cond_vonmises`), unitary product-of-von-Mises joint phase law (`thm:vonmises`), wrapped Cauchy Poisson-series representation, Best–Fisher wrapped-Cauchy rejection-sampling exactness (`alg:rejAccCauchy`), and measure-level Gibbs coordinate-update invariance (`alg:gibbs_laplace`, `alg:gibbs_signalL1`, `alg:propMethod`).
  - **Section 5 (`4_numerical_results.tex`)**: Normalized 1D DFT (`fourierOperator`), 1D symmetric pentadiagonal Toeplitz blur (`blurOperator1D`) and 2D $5 \times 5$ convolution blur (`blurOperator2D`) with positive-definiteness and nonsingularity proofs, undersampled 1D DFT (`undersampledFourierOperator`), 1D and 2D first-order differencing operators (`diffOperator1D`, `diffOperator2D`) with trivial-kernel proofs, signal-to-noise ratio (`signalToNoiseRatio`), classical and generalized LASSO MAP mode equivalences and composite-LASSO ADMM fixed-point identity, Papandreou–Yuille multivariate Gaussian perturbation-optimization (`alg:pert_bef_opt`) and its RVBL/CVBL specializations, the 1D piecewise smooth test signal (`sparseEdgeTestFunc`), and concrete $n = 4$ intended-domain non-vacuity theorems.
- **Non-theorem empirical content & formalization notes**:
  - Monte Carlo sample trajectories, empirical $90\%$ credibility-interval plots, kernel density estimates, and runtime comparisons in Section 5 (`4_numerical_results.tex`), as well as the qualitative discussion of posterior flatness for $k \gg n$ in Remark 2.1 (`rem:flat_post`), are empirical/heuristic commentary rather than mathematical theorems; the underlying 2D differencing operator $L = [L_1^T\ L_2^T]^T$ (`k = 2n > n`) and its injectivity are formalized in `ForwardOperators.lean`.
  - Vectors and matrices of length $n$ are indexed by `Fin n` ($0, \dots, n - 1$). In `eq:SNR` (`4_numerical_results.tex`, line 58), $\bm z^{\text{exact}}$ is typed as `Fin n → ℂ` to match the domain of $F \in \mathbb{C}^{m \times n}$ in $F\bm z^{\text{exact}}$.
  - Seven mathematical discrepancies in the compiled preprint (together with compiling counterexamples and amended statements) are documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2403.16992.lean`](Papers/arxiv_2403_16992/) | Top-level umbrella exporting `namespace Papers.arxiv_2403_16992`. |
| [`Preliminaries.lean`](Papers/arxiv_2403_16992/Preliminaries.lean) | Complex Gaussian likelihood, priors, gamma hyperprior, Gaussian–exponential Laplace mixture, and RVBL full conditionals (Sections 2–3). |
| [`ProposedMethods.lean`](Papers/arxiv_2403_16992/ProposedMethods.lean) | Real–complex matrix/vector splitting, sparse-magnitude Gaussian completions, Theorem 4.1 (`thm:magpost`), and Corollary 4.2 (`thm:Funitary`). |
| [`PhasePosterior.lean`](Papers/arxiv_2403_16992/PhasePosterior.lean) | Amended Theorem 4.3 (`thm:cond_vonmises`), Theorem 4.4 (`thm:vonmises`), and Best–Fisher rejection-sampler parameter bounds and squeeze inequality (`alg:rejAccCauchy`). |
| [`CVBLConditionals.lean`](Papers/arxiv_2403_16992/CVBLConditionals.lean) | Radial Laplace normalization on $\mathbb{C}^n$, 2D Gaussian–$\mathrm{Gamma}(3/2, \eta^{-2}/2)$ mixture, and sparse-magnitude CVBL joint posterior and full conditionals. |
| [`VonMisesSampling.lean`](Papers/arxiv_2403_16992/VonMisesSampling.lean) | Wrapped Cauchy Poisson series (`f_{WC}`), proposal pushforward (`wrappedCauchyAngleMeasure`), and Best–Fisher rejection-sampling exactness (`vonMisesAngleMeasure`). |
| [`ForwardOperators.lean`](Papers/arxiv_2403_16992/ForwardOperators.lean) | 1D/2D DFT, pentadiagonal and 2D blur operators, undersampled DFT, 1D/2D differencing transforms, SNR, LASSO MAP equivalences, and $n = 4$ non-vacuity checks. |
| [`PerturbationOptimization.lean`](Papers/arxiv_2403_16992/PerturbationOptimization.lean) | Papandreou–Yuille Gaussian perturbation-optimization (`alg:pert_bef_opt`), posterior law, and specializations to RVBL and CVBL Gaussian steps. |
| [`TransformConditionals.lean`](Papers/arxiv_2403_16992/TransformConditionals.lean) | Transform-domain CVBL joint posterior, positive-orthant truncated Gaussian and von Mises/IG/Gamma conditionals, Dirac hyperprior, ADMM surrogate, 1D test signal, and Gibbs invariance. |
| [`ErrataExamples.lean`](Papers/arxiv_2403_16992/ErrataExamples.lean) | Compiling counterexamples on canonical carriers and side-by-side repaired verifications for all items in `## Formalization Notes`. |
