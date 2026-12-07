# Hyper-differential sensitivity analysis with respect to model discrepancy: Posterior Optimal Solution Sampling (`arXiv:2402.10957`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, assumptions, closed-form sampling theorems, and analytical derivations from Sections 3–5 and Appendices A–D of Joseph Hart and Bart van Bloemen Waanders, *"Hyper-differential sensitivity analysis with respect to model discrepancy: Posterior Optimal Solution Sampling"* (`arXiv:2402.10957`, submitted/updated `2024-02-12`, `main.tex`).

## Formalization Notes

Notes on typographical and sign discrepancies identified while formalizing Joseph Hart and Bart van Bloemen Waanders, *"Hyper-differential sensitivity analysis with respect to model discrepancy: Posterior Optimal Solution Sampling"* (`arXiv:2402.10957`, submitted/updated `2024-02-12`, `main.tex`). All three items below are resolved cleanly in the Lean 4 formalization and verified with compiling counterexamples on the non-degenerate $m = 2, n = 3, N = 2$ domain model in [`ErrataCounterexamples.lean`](Papers/arxiv_2402_10957/ErrataCounterexamples.lean) (`exists_joint_standing_model`).

### 1. Algorithm 1, Line 7 (`main.tex` line 634, ): sign of post-optimality update

- **Compiled source statement**: Line 7 of Algorithm 1 prints
  $$\tilde{\vec{z}} + \vec{P} \vec{H}^{-1} \vec{B} (\overline{\vec{\theta}} + \hat{\vec{\theta}} + \breve{\vec{\theta}}).$$
- **Note**: In Section 3 (`\eqref{eqn:dis_sen_op}`, line 246), the post-optimality sensitivity operator is $\nabla_{\vec{\theta}} \vec{F}(\vec{0}) = -\vec{H}^{-1} \vec{B}$, and Sections 4.5–4.6 (lines 552, 578, and 589) consistently state the optimal solution update as $\tilde{\vec{z}} - \vec{H}^{-1} \vec{B} (\overline{\vec{\theta}} + \hat{\vec{\theta}} + \breve{\vec{\theta}})$ and $\tilde{\vec{z}} - \vec{P} \vec{H}^{-1} \vec{B} (\overline{\vec{\theta}} + \hat{\vec{\theta}} + \breve{\vec{\theta}})$. The $+$ sign in Algorithm 1 line 7 steps opposite to the first-order sensitivity $\nabla_{\vec{\theta}} \vec{F}(\vec{0}) \vec{\theta}$ and increases rather than decreases the perturbed objective for small perturbations.
- **Formalization & counterexample**: [`projectedPosteriorSample`](Papers/arxiv_2402_10957/HessianProjectionAndLaplacian.lean) and [`hasLaw_projectedPosteriorSample`](Papers/arxiv_2402_10957/PosteriorSampling.lean) use the minus sign $\tilde{z} - P H^{-1} B (\bar{\theta} + \hat{\theta} + \breve{\theta})$. [`errata_alg1_line7_plus_sign_counterexample`](Papers/arxiv_2402_10957/ErrataCounterexamples.lean) constructs an explicit parameter $\theta$ in the implicit-function neighborhood on the concrete $m = 2, n = 3, N = 2$ system (with full-rank projector $P = I_3$) for which `projectedPosteriorSample` matches both the first-order Taylor update $\tilde{z} + P \nabla_\theta F(0) \theta$ and the exact perturbed minimizer $F(\theta)$, whereas $\tilde{z} + P H^{-1} B \theta$ differs from both and yields $\mathcal{J}(\theta, \tilde{z}) < \mathcal{J}(\theta, \tilde{z} + P H^{-1} B \theta)$.

### 2. Appendix B (`main.tex` lines 924 and 997): identity matrix dimension in $\vec{\Psi}^T \vec{W}_{\vec{\theta}} \vec{\Psi} = \vec{I}_{mN}$

- **Compiled source statement**: Appendix B writes $\vec{\Psi}^T \vec{W}_{\vec{\theta}} \vec{\Psi} = \vec{I}_p$ (line 924) and $(\vec{L}^T \vec{\Psi})^T (\vec{L}^T \vec{\Psi}) = \vec{\Psi}^T \vec{W}_{\vec{\theta}} \vec{\Psi} = \vec{I}_p$ (line 997).
- **Note**: The stacked observation matrix $\vec{A}$ belongs to $\mathbb{R}^{mN \times p}$ with $p = m(n + 1)$ (`main.tex` line 380). Under Assumption 1 ($\{\vec{z}_\ell\}_{\ell=1}^N$ linearly independent in $\mathbb{R}^n$), $N \le n$ and hence $mN \le mn < m(n + 1) = p$ whenever $m > 0$. Consequently, the $mN$ right generalized singular vectors $\vec{\psi}_{i,j}$ form a rectangular matrix $\vec{\Psi} \in \mathbb{R}^{p \times mN}$, so the Gram identity holds with the $mN \times mN$ identity $\vec{I}_{mN}$ rather than $\vec{I}_p$. Moreover, the $p \times p$ outer product $(\vec{L}^T \vec{\Psi})(\vec{L}^T \vec{\Psi})^T$ has rank at most $mN < p$ and cannot equal $\vec{I}_p$ (which is why $\vec{C}$ has $p - mN = m(n - N + 1)$ complementary eigenvectors in lines 1011–1020).
- **Formalization & counterexample**: [`obsRightSingMat_weighted_orthonormal`](Papers/arxiv_2402_10957/PosteriorMean.lean) and [`transpose_priorFactorL_mul_obsRightSingMat_orthonormal`](Papers/arxiv_2402_10957/PosteriorMean.lean) formalize $\Psi^T W_\theta \Psi = I_{mN}$ and $(L^T \Psi)^T (L^T \Psi) = I_{mN}$ on `Fin N × Fin m`. [`appB_outer_ne_one_of_linearIndependent`](Papers/arxiv_2402_10957/ErrataCounterexamples.lean) proves `card (Fin N × Fin m) < card (ThetaIdx m n)` and `U * Uᵀ ≠ 1` for every `U : Matrix (ThetaIdx m n) (Fin N × Fin m) ℝ` whenever $0 < m$ and `LinearIndependent ℝ z`, and [`errata_appB_psi_gram_size_and_outer_ne_one`](Papers/arxiv_2402_10957/ErrataCounterexamples.lean) instantiates this on $m = 2, n = 3, N = 2$ ($mN = 4 \ne 8 = p$).

### 3. Section 4.6 (`main.tex` lines 583–584, ): optimization vs. state dimension ($n$ vs. $m$)

- **Compiled source statement**: Section 4.6 writes $\vec{V} = (\vec{v}_1 \ \vec{v}_2 \ \cdots \ \vec{v}_r) \in \mathbb{R}^{m \times r}$ (line 583) and "for any $\vec{x} \in \mathbb{R}^m$, $\vec{P} \vec{H}^{-1} \vec{x} = \sum_{j=1}^r \frac{1}{\rho_j} (\vec{v}_j^T \vec{x}) \vec{v}_j$" (line 584).
- **Note**: Throughout the paper (Section 2 line 222; Section 3 line 248), $m$ is the state dimension ($\vec{u} \in \mathbb{R}^m$) and $n$ is the optimization variable dimension ($\vec{z} \in \mathbb{R}^n$). Both the reduced Hessian $\vec{H} = \nabla_{\vec{z},\vec{z}} \mathcal{J}(\tilde{\vec{z}}, \vec{0})$ and the optimization prior precision $\vec{W}_{\vec{z}}$ act on $\mathbb{R}^n$, so the generalized eigenvectors $\vec{v}_j$ solving $\vec{H} \vec{v}_j = \rho_j \vec{W}_{\vec{z}} \vec{v}_j$ (`\eqref{eqn:hess_gen_eig}`) lie in $\mathbb{R}^n$. Whenever $m \ne n$, $\vec{V} \in \mathbb{R}^{n \times r}$ and $\vec{x} \in \mathbb{R}^n$ rather than $\mathbb{R}^{m \times r}$ and $\mathbb{R}^m$.
- **Formalization & counterexample**: [`hessianProjector`](Papers/arxiv_2402_10957/HessianProjectionAndLaplacian.lean), [`hessianProjector_mul_inv_eq`](Papers/arxiv_2402_10957/HessianProjectionAndLaplacian.lean), and [`hessianProjector_mul_inv_mulVec`](Papers/arxiv_2402_10957/HessianProjectionAndLaplacian.lean) formalize $V_r \in \mathbb{R}^{n \times r}$ and $x \in \mathbb{R}^n$ in the optimization dimension $n$. [`errata_sec46_state_vs_opt_dim_mismatch`](Papers/arxiv_2402_10957/ErrataCounterexamples.lean) verifies on the $m = 2, n = 3, N = 2$ system that $\dim(\mathbb{R}^2) \ne \dim(\mathbb{R}^3)$ while $V_r \in \mathbb{R}^{3 \times r}$ and $P = V_r V_r^T W_z$ satisfy idempotence and `\eqref{eqn:proj_hess_inv}` for every $x \in \mathbb{R}^3$.

## Source & Attribution

- **Title**: *Hyper-differential sensitivity analysis with respect to model discrepancy: Posterior Optimal Solution Sampling*
- **Author(s)**: Joseph Hart, Bart van Bloemen Waanders
- **Copyright**: Copyright © 2024 Joseph Hart, Bart van Bloemen Waanders (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10957 (`arXiv:2402.10957v2`, submitted/updated `2024-02-12`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every declaration lives strictly inside `namespace Papers.arxiv_2402_10957`, exported by `Papers.arxiv_2402_10957` (`Papers/arxiv_2402_10957.lean`).
- **Formalized coverage**:
  - **Section 3**: affine model discrepancy parameterization $\delta(z, \theta)$ (`\eqref{eqn:delta_kron}`), implicit-function sensitivity $\nabla_\theta F(0) = -H^{-1} B$ (`\eqref{eqn:first_order_opt}`, `\eqref{eqn:dis_sen_op}`), and chain-rule mixed-derivative matrix $B$ (`\eqref{eqn:B}`).
  - **Section 4.1 & Appendix A**: $(W_u, W_z^{-1})$-weighted Schatten 2-norm prior derivation (`\eqref{eqn:discrepancy_norm}`), block prior precision matrix $W_\theta$ (`\eqref{eqn:M_theta}`), Cholesky factorization $W_\theta = L L^T$ (`\eqref{eqn:L}`, `\eqref{eqn:Linv}`), and positive definiteness of $W_\theta$.
  - **Section 4.2**: Assumption 1 (linear independence of $\{z_\ell\}_{\ell=1}^N$, implying $N \le n$ and positive definiteness of the data Gram matrix $G$), stacked observation operator $A$ (`\eqref{eqn:Aell}`), and measure-theoretic Bayesian Gaussian posterior conditioning (`\eqref{eqn:post_mean_product}`).
  - **Section 4.3 & Appendix B**: Assumption 2 ($z_0 = \tilde{z}$ in 0-based Lean indexing), thin weighted GSVD of $A$, Woodbury covariance identity $\Sigma = W_\theta^{-1} - \Psi D \Psi^T$, Theorem 4.1, full $p \times p$ eigendecomposition $C = Q \Upsilon Q^T$, $\Sigma = T T^T$, and Theorem 4.2.
  - **Sections 4.4–4.5 & Appendix B**: posterior discrepancy decomposition $\bar{\delta} + \hat{\delta} + \breve{\delta}$, data-subspace vanishing and orthogonal-direction invariance, small-noise convergence as $\alpha_d \to 0^+$, Theorem 4.3, actions $B \bar{\theta}$, $B \hat{\theta}$, $B \breve{\theta}$, and Theorem 4.4.
  - **Section 4.6, Section 5.1 & Appendix C**: oblique Hessian projector $P = V_r V_r^T W_z$ (`\eqref{eqn:hess_gen_eig}`, `\eqref{eqn:proj_hess_inv}`), Laplacian-like prior operators $W_u = \alpha_u^{-1} E_u^T M_u^{-1} E_u$ and weighted GSVD of $E_u^{-1}$, Woodbury shifted precision inverses (`\eqref{eqn:W_u_inv}`, `\eqref{eqn:W_u_shift_inv}`), non-asymptotic $M_u$-weighted operator-norm bounds for rank-$q$ truncations, Algorithm 1 projected posterior law, and Appendix C PDE-solve cost formulas and table evaluations ($\tilde{O} = 15900$, $\tilde{P} = 2587$).
  - **Section 5.2 & Appendix D**: mathematical laws underlying hyper-parameter interpretation—prior discrepancy marginal $\delta(\tilde{z}, \Theta) \sim \mathcal{N}(0, W_u^{-1})$ (`hasLaw_prior_discrepancy_at_ztilde`) and uninformed-subspace scaling $\gamma(z) = \sqrt{\alpha_z}\|E_z^{-1}(z - \tilde{z})\|_{M_z}$ (`deltaBreveGamma_laplacianPrecision_of_mem_orthogonal`).
  - **Non-vacuity & Formalization notes**: `exists_joint_standing_model` jointly inhabits all standing hypotheses on a non-degenerate $m = 2, n = 3, N = 2$ system, alongside compiling counterexamples for three minor source typographical/sign discrepancies recorded in `## Formalization Notes`.
- **Out-of-scope empirical material**: Section 6 (, Figures 1–10 and Tables 1–3) consists of discretized PDE/ODE numerical experiments (1D diffusion-reaction, 2-mass spring ODE, 2D advection-diffusion) and heuristic tuning illustrations in Appendix D rather than mathematical theorems, and is not formalized.

## Module Inventory

| Module | Source Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2402_10957/Defs.lean) | Sec. 3, 4.1–4.3 | `ThetaIdx`, Kronecker-block algebra, `discrepancy`, `sensitivityMixedMatrix` ($B$), `priorPrecision` ($W_\theta$), `obsMatrix` ($A$), `dataGramMatrix` ($G$) |
| [`PostOptimality.lean`](Papers/arxiv_2402_10957/PostOptimality.lean) | Sec. 3 | `coordGrad`, `coordJacobian`, `post_optimality_implicit_sensitivity` ($\nabla_\theta F(0) = -H^{-1} B$), `mixedDerivZTheta_perturbedObjective_eq_sensitivityMixedMatrix` |
| [`PriorModel.lean`](Papers/arxiv_2402_10957/PriorModel.lean) | Sec. 4.1, App. A, App. B | `weightedSchatten2Sq`, `discrepancyNormSq_eq_priorPrecision`, `IsWeightedEigenbasis`, `priorFactorL`, `priorFactorLInv`, `posDef_priorPrecision`, `priorPrecision_inv_eq` |
| [`HessianProjectionAndLaplacian.lean`](Papers/arxiv_2402_10957/HessianProjectionAndLaplacian.lean) | Sec. 4.6, 5.1, Alg. 1, App. C | `hessianProjector`, `laplacianOp`, `laplacianPrecision`, `IsWeightedGSVD`, rank-$q$ truncation `l2_opNorm` bounds, `projectedPosteriorSample`, `lowFidelityCost`, `posteriorSamplingCost` |
| [`BayesianConditioning.lean`](Papers/arxiv_2402_10957/BayesianConditioning.lean) | Sec. 4.2, 5.2, App. B, D | `posteriorPrecision`, `posteriorCov`, `posteriorMeanVec`, `hasLaw_prior_discrepancy_at_ztilde`, `obsMatrix_mul_priorPrecision_inv_mul_transpose`, `condDistrib_posterior` |
| [`GramAndComplement.lean`](Papers/arxiv_2402_10957/GramAndComplement.lean) | Sec. 4.2–4.3, App. B | `card_le_of_linearIndependent` ($N \le n$), `posDef_dataGramMatrix`, `IsGramEigenbasis`, `posteriorMeanFormula`, `IsComplementBasis`, `exists_isComplementBasis`, `posteriorHatVec`, `posteriorBreveVec` |
| [`PosteriorMean.lean`](Papers/arxiv_2402_10957/PosteriorMean.lean) | Sec. 4.3 (Thm. 4.1), App. B | `obsLeftSingMat`, `obsRightSingMat`, `obsMatrix_eq_gsvd`, `posteriorCov_eq_sub` ($\Sigma = W_\theta^{-1} - \Psi D \Psi^T$), `posteriorMeanVec_eq_posteriorMeanFormula` |
| [`PosteriorSampling.lean`](Papers/arxiv_2402_10957/PosteriorSampling.lean) | Sec. 4.3 (Thm. 4.2), 5.1, App. B | `posteriorEigMatQ`, `posteriorCovFactorT`, `priorBlockRot`, `hasLaw_posteriorSample` (Theorem 4.2), `hasLaw_projectedPosteriorSample` (Algorithm 1 law) |
| [`DiscrepancySampling.lean`](Papers/arxiv_2402_10957/DiscrepancySampling.lean) | Sec. 4.4 (Thm. 4.3), App. B | `deltaBar`, `deltaHat`, `deltaBreve`, subspace invariance, small-noise limit `tendsto_multivariateGaussian_deltaHatCov_dirac`, `hasLaw_deltaBreve_eq_gamma_smul` (Theorem 4.3) |
| [`OptimalSolutionSampling.lean`](Papers/arxiv_2402_10957/OptimalSolutionSampling.lean) | Sec. 4.5 (Thm. 4.4), 5.2, App. B | `sensitivityMixedMatrix_mulVec_*`, `optimalBreveGammaMat`, `hasLaw_B_mulVec_posteriorBreveVec` (Theorem 4.4), `deltaBreveGamma_laplacianPrecision_of_mem_orthogonal` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2402_10957/ErrataCounterexamples.lean) | Sec. 3–5, Alg. 1, App. B | Concrete $m = 2, n = 3, N = 2$ system (`exists_joint_standing_model`) and counterexamples for all entries in `## Formalization Notes` |

## Key Formalized Results

- **Post-optimality sensitivity (Section 3)**: `post_optimality_sensitivity_perturbedObjective` establishes existence of a local $C^1$ minimizer map $F(\theta)$ near $0$ with $\nabla_\theta F(0) = -H^{-1} B$, where $B$ matches `\eqref{eqn:B}`.
- **Prior norm & conditioning (Sections 4.1–4.2, Appendix A)**: `discrepancyNormSq_eq_priorPrecision` equates the weighted Schatten 2-norm discrepancy energy to $\theta^T W_\theta \theta$, `posDef_priorPrecision` proves $W_\theta \succ 0$, and `condDistrib_posterior` proves the regular conditional distribution $\mathrm{condDistrib}\,\Theta\,D_{\mathrm{obs}}\,P$ equals $\mathcal{N}(\bar{\theta}, \Sigma)$ almost everywhere.
- **Theorem 4.1 (`thm:post_mean`)**: `posteriorMeanVec_eq_posteriorMeanFormula` proves $\bar{\theta}$ equals the closed-form Kronecker sum requiring $\mathcal{O}(N)$ solves in $\mathbb{R}^m$ and $\mathbb{R}^n$.
- **Theorem 4.2 (`thm:post_samples`)**: `hasLaw_posteriorSample` proves $\bar{\theta} + \hat{\theta} + \breve{\theta}$ follows $\mathcal{N}(\bar{\theta}, \Sigma)$ when $\hat{u}_i \sim \mathcal{N}(0, (\alpha_d W_u + \mu_i M_u)^{-1})$ and $\breve{u}_k \sim \mathcal{N}(0, W_u^{-1})$ are mutually independent; `hasLaw_projectedPosteriorSample` gives the corresponding Gaussian law for Algorithm 1.
- **Theorem 4.3 (`thm:delta_breve_samples`)**: `hasLaw_deltaBreve_eq_gamma_smul` proves $\breve{\delta}(z)$ and $\gamma(z)\nu_u$ share the exact Gaussian law $\mathcal{N}(0, \gamma(z)^2 W_u^{-1})$, complemented by `tendsto_multivariateGaussian_deltaHatCov_dirac` ($\hat{\delta}(z) \Rightarrow \delta_0$ as $\alpha_d \to 0^+$) and subspace-invariance theorems.
- **Theorem 4.4 (`thm:B_breve_samples`)**: `hasLaw_B_mulVec_posteriorBreveVec` proves $B \breve{\theta}$ and $\Gamma(z)\nu_z$ share the exact Gaussian law $\mathcal{N}(0, (\nabla_u J\, W_u^{-1}\, \nabla_u J^T)(W_z^{-1} - W_z^{-1} Z_c (Z_c^T W_z^{-1} Z_c)^{-1} Z_c^T W_z^{-1}))$.

## Verification

From the repository root, build and check axioms, module headers, and linters with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2402_10957'
lake exe axioms --module 'Papers.arxiv_2402_10957'
```
