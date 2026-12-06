# Denoising Diffusion Restoration Tackles Forward and Inverse Problems for the Laplace Operator

## Source & Attribution

- **Title**: *Denoising Diffusion Restoration Tackles Forward and Inverse Problems for the Laplace Operator*
- **Author(s)**: Amartya Mukherjee, Melissa M. Stadt, Lena Podina, Mohammad Kohandel, Jun Liu
- **Copyright**: Copyright © 2024 Amartya Mukherjee, Melissa M. Stadt, Lena Podina, Mohammad Kohandel, Jun Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08563 (`arXiv:2402.08563v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of the mathematical definitions, propositions,
theorems, appendix proofs, and analytical dataset solution families from `arXiv:2402.08563v1`,
including compiling counterexamples and sharp repairs for statement discrepancies identified in
the source manuscript (see `## Formalization Notes` below). Empirical GPU training runs, runtime
measurements, benchmark MAE tables, and narrative discussion (Sections 4.2, 5, and 6;
Appendices G–K) contain no formal mathematical propositions (with the tractable parameter
assumptions from Sections 5.1–5.2 formalized).

1. **2D Laplace Operator, $C^2$ PDE Predicates, and Weak Maximum Principle (`LaplaceDefs.lean`)**:
   - The spatial domain $\Omega = [0, 1]^2 \subset \mathbb{R}^2$ (`unitSquare`), its open interior
     $(0, 1)^2$ (`unitSquareInterior`), and its boundary $\partial\Omega$ (`unitSquareBoundary`),
     with identification with `frontier unitSquare` (`unitSquareBoundary_eq_frontier`).
   - Coordinate partial derivatives (`partialX`, `partialY`, `partialXX`, `partialYY`), gradient
     (`grad2D`, `gradNorm`), and the 2D Laplace operator $\Delta = \partial_x^2 + \partial_y^2$
     (`laplacian2D`), bridged directly to Mathlib's coordinate-free `Laplacian.laplacian` on
     `EuclideanSpace ℝ (Fin 2)` (`euclid2Equiv`, `laplacian2D_eq_innerProductSpace_laplacian`).
   - Genuine $C^2$ PDE predicates requiring `ContDiffOn ℝ 2 u unitSquare` and homogeneous Dirichlet
     boundary conditions $u = 0$ on $\partial\Omega$ (`IsDirichletZero`, `IsPoissonSolution`,
     `IsForwardNoisyObservation`, `IsInverseNoisyObservation`).
   - Weak maximum principle on $[0, 1]^2$ (`nonpos_of_laplacian2D_pos_of_isDirichletNonpos`,
     `nonpos_of_laplacian2D_nonneg_of_isDirichletNonpos`) and the sharp enclosure
     $-1/8 \le v(x, y) \le 0$ for any classical $C^2$ solution of $\Delta v = 1$,
     $v|_{\partial\Omega} = 0$ (`bounds_of_isPoissonSolution_one`).

2. **Dirichlet Eigenbasis, Completeness, $\Delta v = 1$, and Continuous 2D DST (`LaplaceEigen.lean`, `PoissonSquareSolution.lean`)**:
   - Proposition 1 (`thm:eigenpow`) and Appendix A (`app:pf_eigenpow`): Dirichlet eigenfunctions
     $u_{n,m}(x, y) = \sin(n\pi x)\sin(m\pi y)$ (`eigenfunction2D`) and eigenvalues
     $\lambda_{n,m} = -(n\pi)^2 - (m\pi)^2$ (`eigenvalue2D`), establishing both the forward
     direction (`isPoissonSolution_eigenfunction2D`) and the converse separation-of-variables
     classification of all nontrivial $C^2$ separable Dirichlet eigenfunctions
     (`eigenfunction1D_classification`, `prop_eigenpow_separable_classification`), as well as full
     Fourier sine completeness on $[0, 1]$ and $[0, 1]^2$ (`eqOn_zero_of_forall_dst1D_eq_zero`,
     `eqOn_zero_of_forall_dst2D_eq_zero`), general spectral discreteness and eigenspace
     representation without separability (`prop_eigenpow_classification_general`,
     `exists_eigenmode_repr_of_isEigenfunction`), and the explicit classical solution to
     $\Delta v = 1, v|_{\partial\Omega} = 0$ (`unitForcingPoissonSol`,
     `isPoissonSolution_unitForcingPoissonSol`, `dst2D_eq_of_isPoissonSolution_one`).
   - $L^2(\Omega)$ normalization ($1/4$) and orthogonality (`integral_eigenfunction2D_sq`,
     `integral_eigenfunction2D_mul_of_ne`), and the boundary gradient bound
     $\|\nabla u_{n,m}(x, y)\| \le \pi \max(n, m)$ on $\partial\Omega$
     (`gradNorm_eigenfunction2D_le_on_boundary`).
   - Continuous 2D discrete sine transform $\overline{\mathbf{u}}^{(n,m)} = \langle u, u_{n,m} \rangle_\Omega$
     (`dst2D`), Green's second identity $\langle \Delta u, u_{n,m} \rangle_\Omega =
     \lambda_{n,m} \langle u, u_{n,m} \rangle_\Omega$ for every $u \in C^2([0, 1]^2)$ with
     $u|_{\partial\Omega} = 0$ (`dst2D_laplacian2D`,
     `dst2D_eq_eigenvalue2D_mul_of_isPoissonSolution`), and the spectral variance coefficient
     $\overline{\mathbf{K}}^{(n,m)} = (1 / |\lambda_{n,m}| + \ln 2 \max(n, m))^2$
     (`dstVarianceCoeff`, `dstVarianceCoeff_le_one_sixtyFour`).

3. **2D Green's Function, Variance Kernels, and Layer Potentials (`GreensKernel.lean`)**:
   - The 2D free-space fundamental solution $\psi(x, y) = \frac{\ln\|(x, y)\|}{2\pi}$
     (`greensFunction2D`), its harmonicity away from the origin
     (`laplacian2D_greensFunction2D_of_ne_zero`), upper bound $\psi(q - p) \le \frac{\ln 2}{4\pi}$,
     and unboundedness of $|\psi(q - p)|$ on $[0, 1]^2$ due to the diagonal logarithmic singularity
     (`greensFunction2D_unbounded_on_unitSquare`).
   - The free-space variance kernel $K(x, y) = \iint_\Omega \psi(q - p)^2\,dq$
     (`greensVarianceKernel`), strict positivity everywhere on $[0, 1]^2$
     (`greensVarianceKernel_pos_of_mem_unitSquare`), and quantitative center lower bound
     $K(1/2, 1/2) \ge 13/640$ (`le_greensVarianceKernel_center`).
   - The genuine Dirichlet Green's variance kernel
     $K_D^{(N)}(x, y) = \sum_{n,m=1}^N \frac{4}{\lambda_{n,m}^2} u_{n,m}(x, y)^2$
     (`dirichletGreensVarianceKernel`) and its convergent limit $K_D(x, y)$
     (`dirichletGreensVarianceKernelInf`, `tendsto_dirichletGreensVarianceKernel`), vanishing on
     $\partial\Omega$ and satisfying $K_D^{(N)}(1/2, 1/2) < 1/60 < 13/640 \le K(1/2, 1/2)$
     (`dirichletGreensVarianceKernel_center_lt`,
     `dirichletGreensVarianceKernel_center_lt_greensVarianceKernel`).
   - Genuine Newtonian (`newtonianPotential`) and outward-normal boundary layer potentials
     (`outwardNormalDerivIntegral`, `doubleLayerPotential`, `singleLayerPotential`), vanishing of
     the double-layer potential under homogeneous Dirichlet boundary conditions
     (`doubleLayerPotential_eq_zero_of_isDirichletZero`), and the auxiliary Dirichlet solution
     `auxPoissonDirichletSol`.

4. **Conditional Distributions, DST Variance Bounds, and Brownian Bridge (`GreensDistribution.lean`, `NewtonianDSTBound.lean`, `BrownianBridge.lean`)**:
   - Theorem 2 (`thm:greens_distribution`, `eq:K`) and Appendix B (`app:pf_greens_distribution`):
     free-space Newtonian conditional law `greensPointwiseConditionalLaw`, explicit disproofs of
     the literal free-space variance formula for genuine Dirichlet PDE solutions on $\partial\Omega$
     (`thm_greens_distribution_false_on_boundary`,
     `thm_greens_distribution_false_on_boundary_spectral`) and at $(1/2, 1/2)$ under spectral
     white-noise forcing (`thm_greens_distribution_false_at_center_spectral`) and spatially constant
     Gaussian noise (`thm_greens_distribution_false_at_center_const_noise`), standing-hypothesis
     non-vacuity witnesses (`thm_greens_distribution_standing_nonvacuity`,
     `thm_greens_distribution_boundary_nonvacuity`,
     `thm_greens_distribution_const_noise_nonvacuity`), and the sharp repair establishing
     $u^{(N)}(x, y) \mid f_0 \sim \mathcal{N}(u_0(x, y), \sigma_f^2 K_D^{(N)}(x, y))$ for exact
     classical $C^2$ Dirichlet solutions (`thm_greens_distribution_dirichlet_spectral_hasLaw`,
     `thm_greens_distribution_dirichlet_variance_tendsto`).
   - Theorem 3 (`thm:dst_u_var`, `eq:dst_u_var`) and Appendix C (`app:pf_dst_u_var`): genuine PDE
     derivations of $\mathrm{Var}[\overline{\mathbf{u}}^{(n,m)} \mid f_0] \le
     \overline{\mathbf{K}}^{(n,m)} \sigma_f^2$ under spectral white-noise forcing
     (`thm_dst_u_var_pde_spectral_hasLaw`, `thm_dst_u_var_pde_spectral`) and spatially constant
     Gaussian noise (`thm_dst_u_var_pde_const_noise`, `thm_dst_u_var_const_noise_nonvacuity`),
     together with the Newtonian-potential DST Fubini identity, piecewise-constant white-noise DST
     variance bound (`dst2D_newtonianPotential`, `thm_dst_u_var_newtonian_piecewiseWhiteNoise`),
     and unconditional direct logarithmic integration bound on `eigenfunctionNewtonianPotential`
     (`thm_dst_u_var_unconditional`, `thm_dst_u_var_hasLaw_unconditional`).
   - Section 2.3.2 (`sec:condition_dist_inverse`, `eq:w_mn`): double sinusoidal Brownian bridge
     expansion `brownianBridgeSeries` ($C^\infty$, Dirichlet-zero, exact DST identity
     `dst2D_brownianBridgeSeries`), pointwise variance and law (`brownianBridgePointwiseVar`,
     `brownianBridgePointwiseLaw`), boundary Dirac collapse, and the full double-sum Gaussian law
     `brownianBridgeSeries_hasLaw` derived from mutually independent Gaussian coefficients.

5. **Spectral DDRM Variational and Sampling Distributions (`VariationalForward.lean`, `VariationalInverse.lean`, `VariationalDDRM.lean`)**:
   - Linear-Gaussian marginalization via measure convolution, `Measure.bind`, and `HasLaw`.
   - Section 3.1 (`eq:forward_dst_u`, `eq:forward_dst_f`, `eq:variational_forward_1`,
     `eq:variational_forward_t`, `prop:variational_forward`) and Appendix E
     (`app:pf_variational_forward`): forward spectral projections and general PDE identity
     `forwardDstF_eq_forwardDstU_of_isPoissonSolution`, Section 3.1 tractability threshold bounds
     (`forwardTractability_threshold_bound`, `forwardSpectralStd_lt_one_of_le_sixtyFour`,
     `forwardVariationalStepTVar_pos_of_sixtyFour`), `Measure.bind`, convolution, and `HasLaw` proofs
     of Proposition 4 (`forwardVariationalStepT_bind`, `prop_variational_forward_bind`,
     `prop_variational_forward_marginal`, `prop_variational_forward_hasLaw`), and counterexamples
     for the main-text variance expression (`prop_variational_forward_false_literal`,
     `prop_variational_forward_bind_ne_main_text`).
   - Section 3.2 (`eq:inverse_dst_u`, `eq:inverse_dst_f`, `eq:variational_inverse_1`,
     `eq:variational_inverse_t`, `prop:variational_inverse`) and Appendix D
     (`app:pf_variational_inverse`): inverse spectral projections and general PDE identity
     `inverseDstU_eq_inverseDstF_of_isPoissonSolution`, top-step positivity criteria
     (`inverseVariationalStepTVar_pos_of_gt`, `inverseSpectralStd_lt_one_of_le_sixtyFour`,
     `inverseVariationalStepTVar_pos_of_sixtyFour`), `Measure.bind`, convolution, and `HasLaw`
     proofs of Proposition 5 (`inverseVariationalStepT_bind`, `prop_variational_inverse_bind`,
     `prop_variational_inverse_marginal`, `prop_variational_inverse_hasLaw`), and counterexamples
     for the main-text variance expression (`prop_variational_inverse_false_literal`,
     `prop_variational_inverse_bind_ne_main_text`) and the signed-eigenvalue threshold
     (`signed_eigenvalue_threshold_variance_neg`).

6. **Neural Network Boundary Ansatz and Analytical Dataset Solution Pairs (`NeuralAnsatz.lean`, `AnalyticalSolutions.lean`)**:
   - Section 4.1 (`sec:data`) and Appendix F.1 (`sec:nn_data`): Dirichlet boundary envelope
     $x(1 - x)y(1 - y)$ (`dirichletEnvelope`), boundary ansatz $u = g \cdot E$ (`nnBoundaryAnsatz`,
     `isPoissonSolution_nnBoundaryAnsatz` requiring `ContDiffOn ℝ 2 g unitSquare`), arbitrary-width
     3-hidden-layer $\tanh$ MLP `ThreeHiddenLayerTanhNet d₁ d₂ d₃` with $C^\infty$ smoothness and
     classical $C^2$ Poisson solution verification (`isPoissonSolution_threeHiddenLayerTanhNet`),
     and a concrete non-degenerate width-$(2, 2, 2)$ witness (`sampleThreeHiddenLayerTanhNet`).
   - Appendix F.2 (`app:analytical`, `app:type6`): all six exact analytical $C^2$ Dirichlet Poisson
     solution families Types 1–6 (`isPoissonSolution_analyticalType1` through
     `isPoissonSolution_analyticalType6`) and non-degenerate Figure 4–9 benchmark instances.

## Section-to-Module Mapping

| Paper Section / Appendix | Content | Lean 4 Module |
| :--- | :--- | :--- |
| Section 2 (`eq:Poisson2D`, `eq:Blindforward`, `eq:Blindinverse`) | 2D Poisson equation on $\Omega = [0, 1]^2$, Mathlib Laplacian bridge, $C^2$ observation models, weak maximum principle | `Papers/arxiv_2402_08563/LaplaceDefs.lean` |
| Section 2.2 (`thm:eigenpow`) & Appendix A (`app:pf_eigenpow`) | Dirichlet eigenfunctions and eigenvalues, separation-of-variables classification, $L^2(\Omega)$ orthogonality, Green's second identity in DST | `Papers/arxiv_2402_08563/LaplaceEigen.lean` |
| Section 2.2 (`thm:eigenpow`) & Section 2.3.1 | Fourier sine completeness on $[0, 1]^2$, general spectral discreteness, explicit classical series solution to $\Delta v = 1$ | `Papers/arxiv_2402_08563/PoissonSquareSolution.lean` |
| Section 2.3.1 (`eq:K`) & Appendices B–C | 2D Green's function $\psi$, free-space kernel $K(x, y)$, Dirichlet kernel $K_D^{(N)} \to K_D$, Newtonian and outward-normal layer potentials | `Papers/arxiv_2402_08563/GreensKernel.lean` |
| Section 2.3.1 (`thm:greens_distribution`, `thm:dst_u_var`) & Appendices B–C | Theorem 2 disproofs & Dirichlet spectral repair, Theorem 3 genuine PDE spectral & constant-noise bounds | `Papers/arxiv_2402_08563/GreensDistribution.lean` |
| Section 2.3.1 (`thm:dst_u_var`, `eq:dst_u_var`) & Appendix C | Newtonian-potential DST Fubini identity, piecewise-constant white-noise and unconditional logarithmic bounds | `Papers/arxiv_2402_08563/NewtonianDSTBound.lean` |
| Section 2.3.2 (`sec:condition_dist_inverse`, `eq:w_mn`) | Double sinusoidal Brownian bridge series, pointwise variance and law, boundary Dirac collapse, full Gaussian law | `Papers/arxiv_2402_08563/BrownianBridge.lean` |
| Section 3.1 (`prop:variational_forward`) & Appendix E (`app:pf_variational_forward`) | Linear-Gaussian `Measure.bind` engine, forward DDRM variational/sampling laws, Proposition 4 & counterexamples | `Papers/arxiv_2402_08563/VariationalForward.lean` |
| Section 3.2 (`prop:variational_inverse`) & Appendix D (`app:pf_variational_inverse`) | Inverse DDRM variational/sampling laws, Proposition 5 & counterexamples | `Papers/arxiv_2402_08563/VariationalInverse.lean` |
| Section 3 (`sec:method`) | Re-export umbrella for forward and inverse DDRM modules | `Papers/arxiv_2402_08563/VariationalDDRM.lean` |
| Section 4.1 & Appendix F.1 (`sec:nn_data`) | Dirichlet boundary envelope and arbitrary-width 3-hidden-layer $\tanh$ MLP ansatz | `Papers/arxiv_2402_08563/NeuralAnsatz.lean` |
| Appendix F.2 (`app:analytical`, `app:type6`) | Analytical Poisson solution pairs Types 1–6 and Figure 4–9 instances | `Papers/arxiv_2402_08563/AnalyticalSolutions.lean` |

## Refuted Key Results

- `thm:greens_distribution` (`colt2024-sample.tex:150–163`, `arXiv:2402.08563v1`): Literal free-space
  variance $\sigma_f^2 K(x, y)$ refuted for Dirichlet PDE solutions on $\partial\Omega$ and at
  $(1/2, 1/2)$ by `Papers.arxiv_2402_08563.thm_greens_distribution_false_on_boundary`,
  `Papers.arxiv_2402_08563.thm_greens_distribution_false_on_boundary_spectral`,
  `Papers.arxiv_2402_08563.thm_greens_distribution_false_at_center_spectral`, and
  `Papers.arxiv_2402_08563.thm_greens_distribution_false_at_center_const_noise` (with
  standing-hypothesis non-vacuity witnesses
  `Papers.arxiv_2402_08563.thm_greens_distribution_standing_nonvacuity`,
  `Papers.arxiv_2402_08563.thm_greens_distribution_boundary_nonvacuity`, and
  `Papers.arxiv_2402_08563.thm_greens_distribution_const_noise_nonvacuity`; sharply repaired via
  `Papers.arxiv_2402_08563.thm_greens_distribution_dirichlet_spectral_hasLaw` and
  `Papers.arxiv_2402_08563.thm_greens_distribution_dirichlet_variance_tendsto`).
- `prop:variational_forward` (`colt2024-sample.tex:241–246`, `arXiv:2402.08563v1`): Main-text
  Equation (21) marginal variance $\sigma_f^2 \overline{\mathbf{K}}^{(n,m)}$ refuted by
  `Papers.arxiv_2402_08563.prop_variational_forward_false_literal`,
  `Papers.arxiv_2402_08563.prop_variational_forward_bind_ne_main_text`, and
  `Papers.arxiv_2402_08563.prop_variational_forward_stepT_bind_ne_main_text` (with
  standing-hypothesis non-vacuity
  `Papers.arxiv_2402_08563.prop_variational_forward_standing_nonvacuity` and Appendix E repair
  `Papers.arxiv_2402_08563.prop_variational_forward_bind`,
  `Papers.arxiv_2402_08563.forwardVariationalStepT_bind`).
- `prop:variational_inverse` (`colt2024-sample.tex:290–295`, `arXiv:2402.08563v1`): Main-text
  Equation (28) marginal variance $\sigma_{n,m}^2$ refuted by
  `Papers.arxiv_2402_08563.prop_variational_inverse_false_literal`,
  `Papers.arxiv_2402_08563.prop_variational_inverse_bind_ne_main_text`, and
  `Papers.arxiv_2402_08563.prop_variational_inverse_stepT_bind_ne_main_text` (with
  standing-hypothesis non-vacuity
  `Papers.arxiv_2402_08563.prop_variational_inverse_standing_nonvacuity` and Appendix D repair
  `Papers.arxiv_2402_08563.prop_variational_inverse_bind`,
  `Papers.arxiv_2402_08563.inverseVariationalStepT_bind`).

**Downstream results not formalized (depend on refuted `thm:greens_distribution`,
`prop:variational_forward`, or `prop:variational_inverse`):** None — Theorem 3 (`thm:dst_u_var`)
and Propositions 4–5 (via the Appendix D–E derivations) hold directly and are fully formalized
under standard Lean axioms.

## Formalization Notes

All discrepancies below are statement or intermediate-step issues identified in the compiled LaTeX
source of `arXiv:2402.08563v1` (`colt2024-sample.tex`); each is accompanied by compiling
counterexamples and sharp repaired theorems proved under standard Lean axioms.

1. **Free-space vs. Dirichlet Green's variance kernel in Theorem 2 (`thm:greens_distribution`)**:
   - **Location**: Section 2.3.1, Theorem 2 (`\label{thm:greens_distribution}`, Equations (7)–(8),
     `colt2024-sample.tex:150–163`) and Appendix B (`\label{app:pf_greens_distribution}`,
     `colt2024-sample.tex:496–516`).
   - **Observation**: Theorem 2 states $u(x, y) \mid f_0 \sim \mathcal{N}(u_0(x, y), \sigma_f^2 K(x, y))$
     using the *free-space* 2D fundamental solution $\psi(p) = \frac{\ln\|p\|}{2\pi}$ and
     $K(p) = \iint_\Omega \psi(q - p)^2\,dq$. In Appendix B (`eq:gilbarg`), the Green's
     representation formula for a Dirichlet solution $u$ retains the single-layer boundary integral
     $-\int_{\partial\Omega} \psi(q - p) \frac{\partial u}{\partial n}(q)\,dS_q$, which does not
     vanish for $\psi$; omitting it replaces the Dirichlet Green's function $G_D$ by the free-space
     kernel $\psi$. Consequently, $K(p) > 0$ everywhere on $[0, 1]^2$ (including on $\partial\Omega$,
     where any Dirichlet solution is deterministically $u_0(p)$ with variance $0$) and at the center
     $K(1/2, 1/2) \ge 13/640 > 1/60 > K_D^{(N)}(1/2, 1/2)$ and $K(1/2, 1/2) > 1/64 \ge v(1/2, 1/2)^2$
     (for $\Delta v = 1, v|_{\partial\Omega} = 0$).
   - **Counterexamples & non-vacuity witnesses**:
     `Papers.arxiv_2402_08563.thm_greens_distribution_false_on_boundary`,
     `Papers.arxiv_2402_08563.thm_greens_distribution_false_on_boundary_spectral`,
     `Papers.arxiv_2402_08563.thm_greens_distribution_false_at_center_spectral`,
     `Papers.arxiv_2402_08563.thm_greens_distribution_false_at_center_const_noise`,
     `Papers.arxiv_2402_08563.thm_greens_distribution_standing_nonvacuity`,
     `Papers.arxiv_2402_08563.thm_greens_distribution_boundary_nonvacuity`, and
     `Papers.arxiv_2402_08563.thm_greens_distribution_const_noise_nonvacuity`
     in `Papers/arxiv_2402_08563/GreensDistribution.lean`.
   - **Sharp repair**:
     `Papers.arxiv_2402_08563.thm_greens_distribution_dirichlet_spectral_hasLaw` and
     `Papers.arxiv_2402_08563.thm_greens_distribution_dirichlet_variance_tendsto` prove the exact
     conditional distribution $\mathcal{N}(u_0(p), \sigma_f^2 K_D^{(N)}(p))$ for $N$-mode classical
     Dirichlet solutions, with $K_D^{(N)}(p) \to K_D(p)$ as $N \to \infty$ (and
     `thm_greens_distribution_newtonian_hasLaw` records that $\sigma_f^2 K(p)$ is the exact variance
     of the free-space Newtonian potential $N[z_f](p)$).

2. **Logarithmic diagonal singularity of $|\psi|$ in Appendix C (`app:pf_dst_u_var`)**:
   - **Location**: Appendix C (`\label{app:pf_dst_u_var}`, `colt2024-sample.tex:560`, and shorthand
     $\sin(nx)\sin(mx)$ on lines 533–541).
   - **Observation**: Line 560 writes
     $\sup_{(x', y')} |\psi((x', y') - (x, y))| = |\psi((1, 1) - (0, 0))| = \frac{\ln 2}{4\pi}$.
     While $\psi(q - p) \le \frac{\ln 2}{4\pi}$ holds as an upper bound on $[0, 1]^2$,
     $\psi(q - p) \to -\infty$ as $q \to p$, so $|\psi(q - p)|$ is unbounded on $[0, 1]^2$.
   - **Counterexample**: `Papers.arxiv_2402_08563.greensFunction2D_unbounded_on_unitSquare` in
     `Papers/arxiv_2402_08563/GreensKernel.lean`.
   - **Sharp repair**: Theorem 3 (`eq:dst_u_var`) itself remains true and is proved directly without
     using line 560, both for genuine classical $C^2$ Dirichlet PDE solutions
     (`thm_dst_u_var_pde_spectral`, `thm_dst_u_var_pde_spectral_all_modes`,
     `thm_dst_u_var_pde_const_noise` in `GreensDistribution.lean`) and unconditionally for the
     singular Newtonian potential via direct logarithmic integration (`thm_dst_u_var_unconditional`,
     `thm_dst_u_var_hasLaw_unconditional`, `thm_dst_u_var_newtonian_piecewiseWhiteNoise` in
     `NewtonianDSTBound.lean`).

3. **Main-text marginal variance in Propositions 4 & 5 (`prop:variational_forward`, `prop:variational_inverse`) vs. Appendices D–E**:
   - **Location**: Section 3.1 Proposition 4 (`\label{prop:variational_forward}`, Equation (21),
     `colt2024-sample.tex:241–246`) vs. Appendix E (`\label{app:pf_variational_forward}`, Equations
     (70), (73), and (76), `colt2024-sample.tex:644, 656, 666`), and Section 3.2 Proposition 5
     (`\label{prop:variational_inverse}`, Equation (28), `colt2024-sample.tex:290–295`) vs.
     Appendix D (`\label{app:pf_variational_inverse}`, Equations (61), (64), and (67),
     `colt2024-sample.tex:597, 609, 619`).
   - **Observation**: The main-text displays in Equations (21) and (28) write marginal variances
     $\sigma_f^2 \overline{\mathbf{K}}^{(n,m)}$ and $\sigma_{n,m}^2$ (independent of $t$), whereas
     the paper's own derivations in Appendices D and E compute the diffusion noise schedule variance
     $\sigma_t^2$ (and $\sigma_T^2$ at $t = T$), matching Proposition 3.1 of Kawar et al. (2022).
     (Intermediate lines `colt2024-sample.tex:616–618` and `663–665` also write
     $\eta_b(\overline{\mathbf{f}}_0^{(n,m)} + \overline{\mathbf{u}}^{(n,m)})$ in place of the
     zero-mean difference $\eta_b(\overline{\mathbf{f}}_0^{(n,m)} - \overline{\mathbf{u}}^{(n,m)})$.)
   - **Counterexamples & non-vacuity witnesses**:
     `Papers.arxiv_2402_08563.prop_variational_forward_false_literal`,
     `Papers.arxiv_2402_08563.prop_variational_forward_main_text_variance_discrepancy`,
     `Papers.arxiv_2402_08563.prop_variational_forward_bind_ne_main_text`,
     `Papers.arxiv_2402_08563.prop_variational_forward_stepT_bind_ne_main_text`,
     `Papers.arxiv_2402_08563.prop_variational_forward_standing_nonvacuity`
     (`VariationalForward.lean`), and
     `Papers.arxiv_2402_08563.prop_variational_inverse_false_literal`,
     `Papers.arxiv_2402_08563.prop_variational_inverse_main_text_variance_discrepancy`,
     `Papers.arxiv_2402_08563.prop_variational_inverse_bind_ne_main_text`,
     `Papers.arxiv_2402_08563.prop_variational_inverse_stepT_bind_ne_main_text`,
     `Papers.arxiv_2402_08563.prop_variational_inverse_standing_nonvacuity`
     (`VariationalInverse.lean`) — evaluating at the Section 5.1–5.2 parameters
     ($\sigma_f = 10^{-6}$ / $\sigma_{1,1} = 10^{-6}$, $\sigma_T = 2 > 1$, mode $(1, 1)$).
   - **Repaired statements**: `forwardVariationalStepT_marginal`, `forwardLowNoise_marginal`,
     `forwardHighNoise_marginal`, `prop_variational_forward_bind`,
     `prop_variational_forward_marginal`, `prop_variational_forward_hasLaw`
     (`VariationalForward.lean`) and `inverseVariationalStepT_marginal`, `inverseLowNoise_marginal`,
     `inverseHighNoise_marginal`, `prop_variational_inverse_bind`,
     `prop_variational_inverse_marginal`, `prop_variational_inverse_hasLaw`
     (`VariationalInverse.lean`) establish the Appendix D–E marginal laws
     $\mathcal{N}(\overline{\mathbf{u}}_0^{(n,m)}, \sigma_t^2)$ and
     $\mathcal{N}(\overline{\mathbf{f}}_0^{(n,m)}, \sigma_t^2)$ (and $\sigma_T^2$ at $t = T$).

4. **Eigenvalue magnitude $|\lambda_{n,m}|$ in the DDRM noise-regime threshold**:
   - **Location**: Section 3.1 (`\label{eq:variational_forward_t}`, `colt2024-sample.tex:233, 237–238`)
     and Section 3.2 (`\label{eq:variational_inverse_t}`, `colt2024-sample.tex:282, 286–287`,
     contrasted with Equation (18) and line 305, `colt2024-sample.tex:226, 305`).
   - **Observation**: Because $\lambda_{n,m} = -(n\pi)^2 - (m\pi)^2 < 0$, omitting absolute value
     bars in $\sigma_t \ge \sigma_{n,m} \lambda_{n,m}$ (or $\sigma_t \ge \sigma_f \sqrt{\overline{\mathbf{K}}^{(n,m)}} / \lambda_{n,m}$) makes the second-branch inequality hold for
     all $\sigma_t \ge 0$, including values where $\sigma_t^2 - \sigma_{n,m}^2 \lambda_{n,m}^2
     \eta_b^2 < 0$.
   - **Counterexamples**:
     `Papers.arxiv_2402_08563.forward_signed_eigenvalue_threshold_variance_neg`
     (`VariationalForward.lean`) and
     `Papers.arxiv_2402_08563.signed_eigenvalue_threshold_variance_neg`
     (`VariationalInverse.lean`).
   - **Repaired statements**: `forwardHighNoiseVar_nonneg_of_ge`, `forwardVariationalStepLaw`,
     `forwardSpectralStd_le_tractability_threshold` (`VariationalForward.lean`),
     `inverseHighNoiseVar_nonneg_of_ge`, `inverseVariationalStepLaw` (`VariationalInverse.lean`)
     use the positive spectral standard deviation thresholds
     $\sigma_f \sqrt{\overline{\mathbf{K}}^{(n,m)}} / |\lambda_{n,m}|$ and
     $\sigma_{n,m} |\lambda_{n,m}|$ (with `forwardLowNoiseSigned_marginal` and
     `inverseLowNoiseSigned_marginal` also showing the low-noise marginal holds under either sign
     convention).

5. **DST inner-product normalization between Section 2.3.2 (`eq:w_mn`) and Section 3.2 (`eq:inverse_dst_u`, Appendix D)**:
   - **Location**: Section 2.3.2 (`colt2024-sample.tex:191–197`) vs. Section 3.2
     (`colt2024-sample.tex:272–275`) and Appendix D (`colt2024-sample.tex:593`).
   - **Observation**: Since $\iint_{[0,1]^2} (\sin(n\pi x)\sin(m\pi y))^2\,dx\,dy = \frac{1}{4}$
     (`integral_eigenfunction2D_sq`), projecting the unnormalized expansion
     $z_u = \sum w_{n,m}\sin(n\pi x)\sin(m\pi y)$ (`brownianBridgeSeries`) onto
     $\sin(n\pi x)\sin(m\pi y)$ yields $\overline{\mathbf{u}}^{(n,m)} = \overline{\mathbf{f}}_0^{(n,m)} + \frac{\lambda_{n,m}}{4} w_{n,m}$
     with conditional variance $(\sigma_{n,m}/4)^2 \lambda_{n,m}^2$
     (`inverseDstU_add_brownianBridgeSeries`, `inverseDstU_add_brownianBridgeSeries_hasLaw`),
     whereas expanding in the $L^2(\Omega)$-orthonormal basis $2\sin(n\pi x)\sin(m\pi y)$ yields
     variance $\sigma_{n,m}^2 \lambda_{n,m}^2$ (`inverseObsLaw`) as written in Appendix D line 593.
