# Leveraging Hamiltonian Structure for Accurate Uncertainty Propagation (`arXiv:2411.10900`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical derivations, Hamiltonian Fokker–Planck–Kolmogorov equation (FPKE) structure, sparse collocation optimization theory, Duffing oscillator stationary density analysis, Liouville method-of-characteristics transport, and two-body orbital maneuver propagation from Amit Jain, Puneet Singla, and Roshan Eapen, *Leveraging Hamiltonian Structure for Accurate Uncertainty Propagation* (`arXiv:2411.10900`).

## Formalization Notes

The notes below record discrepancies identified in the compiled LaTeX source of *Leveraging Hamiltonian Structure for Accurate Uncertainty Propagation* (`arXiv:2411.10900`), together with the amended statements formalized and the compiling Lean counterexamples.

### 1. Drift Sign in the Fokker–Planck–Kolmogorov Equation (`src/02_prob.tex`, line 17, Eq. `Eq:FPKEeqn`)

- **Source statement**: Prints $+\sum_{i=1}^n \frac{\partial (p f_i)}{\partial x_i}$ on the right-hand side of Eq. `Eq:FPKEeqn` (line 17), whereas the later Hamiltonian derivation (`src/02_prob.tex`, line 70) and Duffing FPKE (`src/02_prob.tex`, line 109) use $-\sum_{i=1}^n \frac{\partial (p f_i)}{\partial x_i}$.
- **Note**: With a plus sign on the drift divergence, standard stationary densities of dissipative stochastic differential equations do not satisfy the stationary FPKE.
- **Counterexample (`Papers.arxiv_2411_10900.fpke_plus_drift_ou_counterexample`)**: For the 1D Ornstein–Uhlenbeck process $f(x) = -x$, $D = 2$, and stationary Gaussian density $p(x) = \exp(-x^2 / 2)$, the standard FPKE operator `fpkeSpatialOp` evaluates to $0$ everywhere, whereas `fpkeErratumPlusOp` evaluates to $-2 \ne 0$ at $x = 0$.
- **Amended formalization**: `fpkeSpatialOp` and `phaseFpkeSpatialOp` in `FokkerPlanck.lean` use $-\sum_i \partial_{x_i}(p f_i)$.

### 2. Quadratic Gradient Term and RHS Sign in Collocation Equations (`src/02_prob.tex`, lines 181, 223–224, 269)

- **Source statement**:
  1. Inside $\operatorname{Tr}[\mathbf{g}\mathbf{Q}\mathbf{g}^T(\cdots)]$ (lines 181, 224, 269), the quadratic term from $\nabla^2 p_A / p_A$ is written $(\mathbf{c}_k + \mathbf{c}_W)^T \frac{\partial \Phi}{\partial \mathbf{x}} \frac{\partial \Phi}{\partial \mathbf{x}^T} (\mathbf{c}_k + \mathbf{c}_W)$ instead of the $n \times n$ rank-one outer product $\nabla\beta_A (\nabla\beta_A)^T$.
  2. In global coordinates (line 223), $\mathbf{b}_i$ is written as $+\Phi^T(\mathbf{x}_i)\mathbf{c}_k - [\cdots]\Delta t$ alongside $\mathbf{A}\mathbf{c}_{k+1} + \mathbf{b} = 0$ (line 206), reversing the sign relative to the local-coordinate formula `Eq:bj(y)` (line 268).
- **Note**: The scalar contraction does not match matrix dimensions with $\mathbf{g}\mathbf{Q}\mathbf{g}^T$ for $n \ge 2$ (nor agrees with $\operatorname{Tr}(D\,\nabla\beta_A (\nabla\beta_A)^T)$ when scaled by $I_n$ for anisotropic $D$), and the global-coordinate $\mathbf{b}_i$ flips the update sign.
- **Counterexamples (`Papers.arxiv_2411_10900.erratum_collocation_quad_mismatch`, `erratum_collocation_b_sign`)**: For $D = \operatorname{diag}(1, 0)$ and $\nabla\beta_A = (1, 1)^T$, $\operatorname{Tr}(D\,\nabla\beta_A (\nabla\beta_A)^T) = 1 \ne 2 = \operatorname{Tr}(D\,(\|\nabla\beta_A\|^2 I_2))$. For $f = 0$, $D = 0$, $A = I_1$, $c_k = 1$, solving $A c_{k+1} + b = 0$ with `collocationRhsPaperEq223` gives $c_{k+1} = -1$ instead of $c_{k+1} = 1$.
- **Amended formalization**: `fpkeLogOperator`, `collocationRhs`, and `collocationResidual_zero_iff` in `CollocationSparse.lean` use the outer product $\nabla\beta_A (\nabla\beta_A)^T$ and the consistent sign matching `src/02_prob.tex` line 268.

### 3. Under-Determined Pseudoinverse and Sign in Weighted Least Squares (`src/02_prob.tex`, lines 339, 342)

- **Source statement**: For $\min_{\mathbf{c}_{k+1}} \|\mathbf{W}(\mathbf{A}\mathbf{c}_{k+1} + \mathbf{b})\|_2$, line 339 (`WeightedLS`) writes $\mathbf{c}_{k+1, l_2} = \mathbf{A}^\dagger \mathbf{b}$, and line 342 writes $\mathbf{A}^\dagger = \mathbf{A}^T \mathbf{W} (\mathbf{A}^T \mathbf{W} \mathbf{A})^{-1}$ in the under-determined case ($m > N$).
- **Note**: Solving $\mathbf{A}\mathbf{c}_{k+1} + \mathbf{b} = 0$ requires $-\mathbf{A}^\dagger \mathbf{b}$. Moreover, when $m > N$ and $\mathbf{A} \in \mathbb{R}^{N \times m}$, the matrix $\mathbf{A}^T \mathbf{W} \mathbf{A}$ is $m \times m$ of rank at most $N < m$ (never invertible) and the product $\mathbf{A}^T \mathbf{W} (\mathbf{A}^T \mathbf{W} \mathbf{A})^{-1}$ has incompatible inner dimensions $(m \times N)(N \times N)(m \times m)$.
- **Counterexample (`Papers.arxiv_2411_10900.erratum_underdetermined_gram_singular`)**: For $N = 1$, $m = 2$, $A = [1, 0]$, $W = I_1$, $\det(A^T A) = 0$, whereas $A A^T = [1]$ is invertible and $-A^T (A A^T)^{-1} b$ yields the minimum-norm solution $[-1, 0]^T$ for $b = [1]$.
- **Amended formalization**: `overdetermined_wls_unique_min` and `underdetermined_min_norm_sol` in `CollocationSparse.lean` establish optimality for $-(A^T W^T W A)^{-1} A^T W^T W b$ and $-A^T (A A^T)^{-1} b$, respectively.

### 4. Duffing Drift Forcing Notation and Soft-Spring Parameter Sign (`src/02_prob.tex` lines 96, 105; `src/03_numeric.tex` line 34)

- **Source statement**:
  1. `src/02_prob.tex` line 105 writes $\frac{d x_2}{d t} = -\frac{\partial H}{\partial x_1} - \eta \frac{\partial H}{\partial x_2} + Q$, placing the noise intensity $Q$ into the deterministic drift vector field (whereas the FPKE on line 109 has diffusion $\frac{1}{2} Q \frac{\partial^2 p}{\partial x_2^2}$ and no $-Q \frac{\partial p}{\partial x_2}$ drift term).
  2. `src/03_numeric.tex` line 34 states that the Duffing oscillator with $\alpha \beta < 0$ and $\eta > 0$ has a bimodal stationary PDF, using $\alpha = -1$, $\beta = 3$ in the simulation.
- **Note**: Including $+Q$ in the deterministic drift shifts the FPKE by $-Q \partial_{x_2} p$, so `duffingStationaryPdf` does not solve the resulting equation. For the parameter condition, $\alpha \beta < 0$ also holds when $\alpha > 0$ and $\beta < 0$, in which case $H(x_1, 0) \to -\infty$ and $\exp(-2\eta H / Q)$ is not integrable.
- **Counterexamples (`Papers.arxiv_2411_10900.erratum_duffing_deterministic_Q_drift`, `erratum_duffing_soft_spring_sign`)**: With deterministic $+Q$ drift and $\eta = 1, Q = 1, p_0 = 1$, the FPKE residual at $(0, 1)$ is $2 e^{-1} \ne 0$. With $\alpha = 1, \beta = -3, \eta = 10, Q = 1$, $\alpha \beta < 0$ holds yet $\exp(-20 H(x_1, 0)) \to +\infty$ as $x_1 \to +\infty$.
- **Amended formalization**: `DuffingOscillator.lean` uses zero-mean white noise of strength $Q$ (`duffingDriftPhase`, `duffingDiffusionPhase`) and assumes $\alpha < 0$, $\beta > 0$ for normalizability and bimodality (`exists_normalized_duffingStationaryPdf`, `duffingStationaryPdf_bimodal`).

### 5. Uncentered Second Moment vs. Covariance in Maneuver Propagation (`src/03_numeric.tex`, line 260)

- **Source statement**: Line 260 writes $\Sigma_{\mathbf{v}_1} = E[\mathbf{v}_1 \mathbf{v}_1^T] = E[\mathbf{v}_0 \mathbf{v}_0^T] + \mathbf{T} E[\mathbf{u}_0 \mathbf{u}_0^T] \mathbf{T}^T$ for $\mathbf{v}_1 = \mathbf{v}_0 + \mathbf{T} \mathbf{u}_0$.
- **Note**: $E[\mathbf{v}_1 \mathbf{v}_1^T]$ is the uncentered second moment, which equals $E[\mathbf{v}_0 \mathbf{v}_0^T] + \mathbf{T} E[\mathbf{u}_0 \mathbf{u}_0^T] \mathbf{T}^T$ only when the cross terms $E[\mathbf{v}_0] E[\mathbf{u}_0]^T \mathbf{T}^T + \mathbf{T} E[\mathbf{u}_0] E[\mathbf{v}_0]^T$ vanish (whereas the nominal orbital velocity and nominal burn $\lvert\Delta v^*\rvert = 2383.5\,\mathrm{m/s}$ are nonzero). The identity holds unconditionally for the centered covariance $\mathrm{Cov}(\mathbf{v}_1) = E[(\mathbf{v}_1 - \mu_{\mathbf{v}_1})(\mathbf{v}_1 - \mu_{\mathbf{v}_1})^T]$.
- **Counterexample (`Papers.arxiv_2411_10900.erratum_uncentered_second_moment_maneuver`)**: For deterministic (hence independent) unit vectors $\mathbf{v}_0 = \mathbf{u}_0 = (1, 0, 0)^T$ and $\mathbf{T} = I$, the $(0,0)$ entry of Mathlib's uncentered `covarianceOperator` gives $4 \ne 1 + 1 = 2$.
- **Amended formalization**: `postManeuver_covarianceBilin` in `TwoBodyTransport.lean` proves additivity for Mathlib's centered `ProbabilityTheory.covarianceBilin` under `IndepFun v₀ u₀ P`.

## Source & Attribution

- **Title**: *Leveraging Hamiltonian Structure for Accurate Uncertainty Propagation*
- **Author(s)**: Amit Jain, Puneet Singla, Roshan Eapen
- **Copyright**: Copyright © 2024 Amit Jain, Puneet Singla, Roshan Eapen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.10900 (`arXiv:2411.10900v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

This formalization covers all analytical results, differential-operator reductions, combinatorics, linear-algebraic and convex-optimization properties, exact stationary solutions, and PDF/moment transport formulas in Sections 2 and 3 of `arXiv:2411.10900`. Empirical numerical simulations, Conjugate Unscented Transform (CUT) cubature point tables, Monte Carlo visualizations, and CVX solver runs in Section 3 are computational experiments outside the scope of this formalization.

## Section-to-Module Map

| Source section | Lean module | Contents |
|:--- |:--- |:--- |
| Section 2 (`src/02_prob.tex`, lines 5–91, 151–152, 178–184) | `Papers.arxiv_2411_10900.FokkerPlanck` | Exponential log-PDF representation, positive-definite Gaussian weighting kernels (`gaussianWeight_tendsto_zero`, `gaussianPdf1D_integral_eq_one`), multivariate FPKE spatial operator (`fpkeSpatialOp`), log-PDF PDE identity (`logPdf_fpke_identity`), separable mechanical Hamiltonian (`separableHamiltonian_drift_eq`), Hamiltonian mixed-partial cancellation (`hamiltonian_mixed_partials_cancel`), Poisson-bracket reduction, stationary annihilation for `ρ ∘ H`, and `N = 2` coupled oscillator witness. |
| Section 2 & 3.1 (`src/02_prob.tex` lines 94–131, `src/03_numeric.tex` lines 5–50) | `Papers.arxiv_2411_10900.DuffingOscillator` | Duffing Hamiltonian and damped drift, reduction of `phaseFpkeSpatialOp`, exact stationary solution (`duffingStationaryPdf_solves_fpke`), uniqueness from vanishing flux (`duffingStationary_unique_of_comp_H`), integrability and normalization (`exists_normalized_duffingStationaryPdf`), and soft-spring bimodality (`duffingStationaryPdf_bimodal`, `duffing_benchmark_bimodal`). |
| Sections 2.1–2.3 & 3 (`src/02_prob.tex` lines 132–190, 205–207, 219–289, 310–402; `src/03_numeric.tex` lines 36, 265) | `Papers.arxiv_2411_10900.CollocationSparse` | Multi-index monomial dictionary counts (`136 + 15 = 151`, `3003 + 8 = 3011`), affine domain transformation and PDF change of variables (`pdf_affine_transform`, `trace_fderiv_transformedDrift`), discrete-time collocation linear system bridged to `fpkeSpatialOp` (`fpkeLogOperator_eq_neg_fpkeSpatialOp`, `collocationResidual_eq_logPdf_fpke_residual`), over- and under-determined weighted least squares (`overdetermined_wls_unique_min`, `underdetermined_min_norm_sol`), convex weighted $l_1$ minimizer existence (`exists_weightedL1_minimizer`), IRLS weights, and reduced-sparse projection. |
| Section 3.2 (`src/03_numeric.tex` lines 105–170, 191–264) | `Papers.arxiv_2411_10900.TwoBodyTransport` | Jacobi and Liouville matrix ODE determinant formulas (`det_matrixODE_eq_exp_integral_trace`), flow variational ODE and Method of Characteristics PDF transport (`eq_statepdf_method_of_characteristics`, `method_of_characteristics_nonlinear_witness`), two-body Hamiltonian divergence-free volume and density preservation (`twoBodyFlow_det_eq_one`, `twoBodyFlow_pdf_transport`, `twoBodyFlow_local_hypotheses_witness`), departure PDF factorization, NTW control norm, and post-maneuver velocity mean and covariance propagation (`postManeuver_mean`, `postManeuver_covarianceBilin`). |
