# Deep Ritz–Finite Element Methods (`arXiv:2409.08362v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the variational formulations, finite-element Deep Ritz training energies, stability (`[S1]`/`[S2]`), Γ-convergence, discrete minimizer convergence, variable-coefficient elliptic extensions, 2D model setup, and concrete 1D joint non-vacuity witnesses for *Deep Ritz - Finite Element methods: Neural Network Methods trained with Finite Elements*.

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source `DeepRitz_FE.tex` (`arXiv:2409.08362v4`, Georgios Grekas and Charalambos G. Makridakis, *Deep Ritz - Finite Element methods: Neural Network Methods trained with Finite Elements*) together with machine-checked counterexamples and adjusted formulations in [Errata.lean](Papers/arxiv_2409_08362/Errata.lean) and [ClementAndRecovery.lean](Papers/arxiv_2409_08362/ClementAndRecovery.lean).

1. **Section 1.2 (lines 505–518), parameter-to-function correspondence $\theta \mapsto u_\theta$**:
   The text asserts a one-to-one correspondence $\theta \mapsto u_\theta \in V_{\mathcal{N}}$ identifying $V_{\mathcal{N}}$ with a linear parameter subspace $\Theta \subset \mathbb{R}^{\dim \mathcal{N}}$. This parameterization is not injective in general for any activation $\sigma : \mathbb{R} \to \mathbb{R}$ (for instance, zero output weights annihilate distinct hidden weights) and fails even on strictly positive ReLU parameters due to positive homogeneity.
   - Counterexamples: `not_injective_annParamVec_realizeEuclidScalar` (arbitrary $\sigma$) and `exists_nonzero_params_eq_realizeEuclidScalar_relu` (strictly positive ReLU parameters) in [Errata.lean](Papers/arxiv_2409_08362/Errata.lean).
   - Resolution in formalization: discrete trial spaces $V_{\mathcal{N}}$ and $V_\ell$ are modeled directly as subsets of functions `EuclideanSpace ℝ (Fin d) → ℝ` (`annFunctionFamily`) without assuming injectivity of parameter realization.

2. **Section 2.2 Proposition 2.1 proof, Equation (2.7) (line 1028), missing stability factor in the nodal-product $L^1$-to-$L^2$ estimate**:
   Equation (2.7) writes
   $$\int_\Omega I_{\S_{h(\ell)}}(f v)\,\mathrm{d}x \le \|f\|_{L^\infty(\Omega)} |\Omega|^{1/2} \|I_{\S_{h(\ell)}} v\|_{L^2(\Omega)}$$
   with unit constant $1$. Even on the uniform 1D $P_1$ space `unitIntervalLagrangeFE 2` on $(0, 1)$ with $f(x) = \cos(3\pi (x_0 - 1/3))$ ($|f| \le 1$) and $v = \Phi_0 - \Phi_1 \in \S_h$, one obtains
   $$\int_0^1 I_{\S_h}(f v)\,\mathrm{d}x = \frac{2}{3} > \frac{1}{\sqrt{3}} = \|f\|_{L^\infty} |(0,1)|^{1/2} \|I_{\S_h} v\|_{L^2}.$$
   - Counterexample: `exists_counterexample_nodal_product_unit_constant` in [Errata.lean](Papers/arxiv_2409_08362/Errata.lean).
   - Adjusted formulation: `HasNodalL1ToL2Bound` (`NodalStability.lean`) tracks the mesh-uniform finite-element nodal stability constant $C_{\mathrm{nodal}} > 0$, proved unconditionally with $C_{\mathrm{nodal}} = \sqrt{3}$ for all uniform 1D $P_1$ meshes `unitIntervalLagrangeFE N` in `abs_integral_interp_mul_le_sqrt_three` ([Errata.lean](Papers/arxiv_2409_08362/Errata.lean)) and `hasNodalL1ToL2Bound_unitIntervalLagrangeFE` ([UnitIntervalConvergence.lean](Papers/arxiv_2409_08362/UnitIntervalConvergence.lean)). Proposition 2.1 and Theorem 2.1 remain valid with $C_{\mathrm{nodal}}$ tracked explicitly.

3. **Section 2.2 Theorem 2.1 Case 2 proof, Equation (2.15) (lines 1235–1241), omitted $\|\nabla(w_{\ell,\delta} - w_\delta)\|_{L^2}$ term**:
   In decomposing $g - I_{\tilde{\S}_{h(\ell)}} g$ for $g = w_{\ell,\delta} - w_\delta$, Equation (2.15) writes
   $$\|\nabla(g - I_{\tilde{\S}_{h(\ell)}} g)\|_{L^2} \le \|\nabla(I_{C_{h(\ell)}} g - I_{\tilde{\S}_{h(\ell)}} g)\|_{L^2} + \|\nabla I_{C_{h(\ell)}} g\|_{L^2},$$
   dropping the $\|\nabla g\|_{L^2}$ term from the triangle inequality. On $(0, 1)$ with the single-cell $P_1$ space `oneCellP1FE` and $g(x) = \sin(2\pi x_0)$, both $I_{\tilde{\S}} g = 0$ and $I_C g = 0$, whereas $\|\nabla(g - I_{\tilde{\S}} g)\|_{L^2} = \sqrt{2}\pi > 0$.
   - Counterexample: `exists_counterexample_clement_dropped_gradient_term` in [Errata.lean](Papers/arxiv_2409_08362/Errata.lean).
   - Adjusted formulation: `norm_gradient_sub_interp_le_corrected` ([Errata.lean](Papers/arxiv_2409_08362/Errata.lean)) and `norm_gradient_sub_interp_le_clement_split` ([ClementAndRecovery.lean](Papers/arxiv_2409_08362/ClementAndRecovery.lean)) retain the $\|\nabla(w_{\ell,\delta} - w_\delta)\|_{L^2}$ term, which vanishes as $\ell \to \infty$ since $|w_{\ell,\delta} - w_\delta|_{W^{1,\infty}} \to 0$ (`hasDiscreteRecoveryAll_case2`), preserving Theorem 2.1 Case 2.

## Source & Attribution

- **Title**: *Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements*
- **Author(s)**: Georgios Grekas, Charalambos G. Makridakis
- **Copyright**: Copyright © 2024 Georgios Grekas, Charalambos G. Makridakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.08362 (`arXiv:2409.08362v4`); DOI: https://doi.org/10.1016/j.cma.2025.117798; Elsevier Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers Sections 1.1–1.6 (continuous Poisson and general self-adjoint elliptic variational problems, feedforward and residual neural network spaces, quadrature / Monte-Carlo / finite-element training energies, Nitsche boundary penalties, discrete coercivity and quadrature consistency), Sections 2.1–2.2 (`[S1]`/`[S2]` stability, higher-order Sobolev approximation properties, Proposition 2.1 equicoercivity and stability, Theorem 2.1 Γ-convergence and convergence of discrete minimizers in both the smooth `H²` and Lipschitz/ReLU Clément regimes, Remarks on neural-network approximation, single-solution recovery, and variable-coefficient elliptic PDEs), Section 3's analytical 2D model problem (`u_e(x₁, x₂) = sin(2π x₁) sin(2π x₂)` on `(0, 1)²`, `2 M²` uniform triangulation, boundary penalties, and `tanh` residual neural network architecture), concrete parameter-free 1D witnesses jointly inhabiting all main theorem hypotheses, and three compiled-source discrepancies recorded in `## Formalization Notes`.
- **Numerical experiments**: The PyTorch/Adam optimization runs and empirical error plots in Section 3 (Figures 3–8 of `DeepRitz_FE.tex`) report floating-point training benchmarks rather than mathematical theorems and are not part of the formalization.

## Module Map

- [Papers/arxiv-2409.08362.lean](Papers/arxiv_2409_08362/) — Umbrella module exporting all 18 formalization modules.
- [VariationalFormulation.lean](Papers/arxiv_2409_08362/VariationalFormulation.lean) — Continuous Poisson and general self-adjoint elliptic Dirichlet variational formulations and PDE equivalence (Sections 1.1 and 1.6).
- [NeuralNetworkSpaces.lean](Papers/arxiv_2409_08362/NeuralNetworkSpaces.lean) — Feedforward neural network parameterizations `V_{\mathcal{N}}`, non-linearity of `V_{\mathcal{N}}`, `W^{1,2}`/`W^{1,2}_0` Sobolev embeddings, residual network blocks (`ResidualNet`), and abstract Deep Ritz minimization (Sections 1.2, 1.3, and 3).
- [TrainingEnergies.lean](Papers/arxiv_2409_08362/TrainingEnergies.lean) — Deterministic quadrature (`QuadratureRule`), unbiased Monte-Carlo (`mcDeepRitzEnergy`), piecewise polynomial and Lagrange finite element spaces (`LagrangeFESpace`), and finite-element Deep Ritz training energies (`feDeepRitzEnergy`) (Section 1.4).
- [NitscheAndEllipticTraining.lean](Papers/arxiv_2409_08362/NitscheAndEllipticTraining.lean) — Nitsche weak boundary-condition penalties (`nitscheFEDeepRitzEnergy`), discrete general elliptic training (`feGeneralEllipticDeepRitzEnergy`), discrete coercivity/consistency, and 1D uniform `P_1` mesh `unitIntervalLagrangeFE` (Sections 1.5 and 1.6).
- [ConvergenceSetting.lean](Papers/arxiv_2409_08362/ConvergenceSetting.lean) — Stability framework `[S1]`/`[S2]`, higher-order Sobolev truncation and seminorms, and diagonalization from higher-order Sobolev test-function NN approximation to `H¹` and boundary-trace control (Section 2.1).
- [NodalStability.lean](Papers/arxiv_2409_08362/NodalStability.lean) — Nodal `L¹`-to-`L²` stability (`HasNodalL1ToL2Bound`), nodal product quadrature error estimates, Proposition 2.1 equicoercivity (`prop_equicoercivity_of_fe_energy`), and `L²`/weak-`H¹_0` `[S1]`/`[S2]` stability (Section 2.2).
- [ClementAndRecovery.lean](Papers/arxiv_2409_08362/ClementAndRecovery.lean) — Clément quasi-interpolation (`clementInterp`, `clementInterpW1p`), cellwise stability estimates, mollifier balancing (`\delta_\ell`), and discrete recovery sequences for Case 1 (`H²`) and Case 2 (Lipschitz/ReLU) (Section 2.2).
- [GammaConvergence.lean](Papers/arxiv_2409_08362/GammaConvergence.lean) — `feDeepRitz_liminf_ineq`, `L²(Ω)` equicoercivity and Γ-convergence (`tendstoGamma_feDeepRitzExtendedL2`), single-solution recovery remarks, and Theorem 2.1 Case 1 & Case 2 convergence of discrete minimizers (Section 2.2).
- [UnitIntervalConvergence.lean](Papers/arxiv_2409_08362/UnitIntervalConvergence.lean) — Exact 1D `P_1` mass matrix identity, `\sqrt 3` nodal `L¹`-to-`L²` stability, and shrinking nodal support witness on `(0, 1)`.
- [GeneralEllipticConvergence.lean](Papers/arxiv_2409_08362/GeneralEllipticConvergence.lean) — General self-adjoint elliptic stability, weak `H¹` lower semicontinuity, Strang quadrature consistency, and minimizer convergence for variable-coefficient PDEs (Sections 1.6 and 2.2).
- [UnitIntervalQuadratureWitness.lean](Papers/arxiv_2409_08362/UnitIntervalQuadratureWitness.lean) — Concrete 1D variable-coefficient midpoint-quadrature bilinear form, uniform coercivity, and `O(h)` Strang consistency witness on `(0, 1)`.
- [UnitIntervalEndToEnd.lean](Papers/arxiv_2409_08362/UnitIntervalEndToEnd.lean) — Full non-homogeneous 1D `P_1` space, boundary cut-off inverse estimates, 2-layer ReLU representation of `P_1` hat spaces, `W^{1,\infty}` test approximation, unconditional discrete ReLU minimizers, and exact 1D Poisson solution.
- [UnitIntervalClementWitness.lean](Papers/arxiv_2409_08362/UnitIntervalClementWitness.lean) — Concrete 1D Clément nodal patches, cell cover, and explicit `H¹(0, 1)` Clément stability bound (`C_Clem = 4`).
- [UnitIntervalCase2Witness.lean](Papers/arxiv_2409_08362/UnitIntervalCase2Witness.lean) — Parameter-free 1D joint non-vacuity witness for Theorem 2.1 Case 2 (ReLU neural networks and Clément interpolation).
- [JointNonVacuityWitnesses.lean](Papers/arxiv_2409_08362/JointNonVacuityWitnesses.lean) — Explicit `H²(0, 1) \to H¹(0, 1)` FE interpolation bound (`C_FE = 2`) and parameter-free 1D joint non-vacuity witness for Theorem 2.1 Case 1 (`V_\ell \subset H²`).
- [UnitIntervalEllipticWitness.lean](Papers/arxiv_2409_08362/UnitIntervalEllipticWitness.lean) — Parameter-free 1D joint non-vacuity witness for variable-coefficient ReLU/midpoint-quadrature elliptic convergence (Remark 2.3).
- [ModelExample2D.lean](Papers/arxiv_2409_08362/ModelExample2D.lean) — Section 3 2D unit-square Poisson model problem (`u_e(x₁, x₂) = sin(2π x₁) sin(2π x₂)`), uniform `2 M²` triangulation, boundary penalties (`c = α = 40`), and `tanh` `ResidualNet 2 64 1` parameter count and smoothness.
- [Errata.lean](Papers/arxiv_2409_08362/Errata.lean) & `## Formalization Notes` — Machine-checked counterexamples and adjusted formulations for three source discrepancies in `arXiv:2409.08362v4`.
