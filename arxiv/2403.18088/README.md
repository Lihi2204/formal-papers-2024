# Discretize First, Filter Next (`arXiv:2403.18088v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Syver Døving Agdestein and Benjamin Sanderse, *"Discretize first, filter next: learning divergence-consistent closure models for large-eddy simulation"* (`arXiv:2403.18088v2`, *Journal of Computational Physics*, 2024), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_2403_18088`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing the compiled source `main.tex` (`arXiv:2403.18088v2`) of Syver Døving Agdestein and Benjamin Sanderse, *"Discretize first, filter next: learning divergence-consistent closure models for large-eddy simulation"* (`DOI: 10.1016/j.jcp.2024.113577`), together with Lean 4 counterexamples and amended statements proved under standard Lean axioms.

---

### 1. Periodic Bordered Pressure Poisson Identity ($L L^\dagger = I$)

- **Source location**: `main.tex` (`arXiv:2403.18088v2`), Section 2.3, line 677.
- **Compiled statement**: Following the definition of the bordered zero-mean saddle-point solver $L^\dagger = \begin{pmatrix} I & 0 \end{pmatrix} \begin{pmatrix} L & e \\ e^\mathsf{T} & 0 \end{pmatrix}^{-1} \begin{pmatrix} I \\ 0 \end{pmatrix}$, the text states: *"In this case we still have $L L^\dagger = I$, even though $L^\dagger L \neq I$."*
- **Formalization note**: Under periodic boundary conditions, both $L$ and $L^\dagger$ are symmetric and annihilate the constant vector $e = (1, \dots, 1)^\mathsf{T}$, so neither product equals $I$. Instead, both compositions satisfy the orthogonal projection identity onto $e^\perp$:
  $$L L^\dagger = L^\dagger L = I - \frac{1}{N} e e^\mathsf{T},$$
  where $N$ is the total number of cells. In the Chorin projection $P = I - G L^\dagger \Omega_p D$, the identity $D P = 0$ still holds because $\Omega_p D u$ already lies in $e^\perp$ (since $\sum_I (\Omega_p D u)_I = 0$ by periodic telescoping).
- **Lean counterexample & exact theorems** (`Papers/arxiv-2403.18088/PressureProjection.lean`):
  - `laplaceMatrix_mul_laplacePseudoInvMatrix_ne_one` and `unitUniformGrid2D_laplaceMatrix_mul_pseudoInv_ne_one` (`G.laplaceMatrix * G.laplacePseudoInvMatrix ≠ 1` for every `G : StaggeredGrid d`, and specifically on `unitUniformGrid2D 2`).
  - `unitUniformGrid2D_laplaceMatrix_mul_pseudoInv_mulVec_onesVec` (`(G.laplaceMatrix * G.laplacePseudoInvMatrix) *ᵥ G.onesVec = 0`).
  - `laplaceMatrix_mul_laplacePseudoInvMatrix` and `laplacePseudoInvMatrix_mul_laplaceMatrix` (exact identity on $e^\perp$ and operator identities `laplaceOp_laplacePseudoInv` and `laplaceOp_laplacePseudoInv_omegaP_divOp`).

---

### 2. Unimodal Peak of the Initial Energy Profile (Equation (30))

- **Source location**: `main.tex` (`arXiv:2403.18088v2`), Section 5, lines 1850–1857.
- **Compiled statement**: For $\hat{E}_k = \frac{8\pi}{3\kappa_p^5} \kappa^4 \mathrm{e}^{-2\pi(\kappa/\kappa_p)^2}$, the text states: *"The profile should grow for $\kappa < \kappa_p$, and the decay should take over for $\kappa > \kappa_p$."*
- **Formalization note**: Differentiating with respect to $\kappa$ gives
  $$\frac{\mathrm{d}\hat{E}_k}{\mathrm{d}\kappa} = \frac{32\pi}{3\kappa_p^5} \kappa^3 \left(1 - \pi \left(\frac{\kappa}{\kappa_p}\right)^2\right) \mathrm{e}^{-2\pi(\kappa/\kappa_p)^2},$$
  so the unique positive global maximum occurs at $\kappa = \kappa_p / \sqrt{\pi} < \kappa_p$ rather than at $\kappa = \kappa_p$. (Replacing $2\pi$ by $2$ in the exponent moves the peak to $\kappa_p$.)
- **Lean counterexample & exact theorems** (`Papers/arxiv-2403.18088/SpectralInit.lean`):
  - `initialEnergySpectrum_20_19_lt_12`: for $\kappa_p = 20$, `initialEnergySpectrum 20 19 < initialEnergySpectrum 20 12` (showing decay already between $12$ and $19$, well below $\kappa_p = 20$).
  - `hasDerivAt_initialEnergySpectrum`, `strictMonoOn_initialEnergySpectrum_Icc`, `strictAntiOn_initialEnergySpectrum_Ici`, and `initialEnergySpectrum_le_peak` (sharp global maximum at $\kappa_p / \sqrt{\pi}$).

---

### 3. Eigenvalue Ordering in the 3D $\lambda_2$ Vortex-Core Criterion

- **Source location**: `main.tex` (`arXiv:2403.18088v2`), Section 5.1.2, line 2041 (vs. Figure 9 caption at line 2026).
- **Compiled statement**: While the Figure 9 caption (line 2026) correctly states *"where $\lambda_2$ denotes the second largest eigenvalue"*, the main text (line 2041) states *"where $\lambda_2$ denotes the second largest eigenvalue in absolute value of the $3 \times 3$-tensor"*.
- **Formalization note**: In the Jeong–Hussain $\lambda_2$-criterion, the real eigenvalues of $S^2 + T^2$ are ordered algebraically ($\lambda_1 \ge \lambda_2 \ge \lambda_3$), not by magnitude. Ordering by absolute value reverses the sign classification when one positive eigenvalue exceeds a negative eigenvalue in magnitude that in turn exceeds a smaller nonnegative eigenvalue.
- **Lean counterexample & exact definitions** (`Papers/arxiv-2403.18088/VorticityAndConservation.lean`):
  - `not_isLambda2VortexCore_absOrder_mismatch`: the divergence-free linear velocity field $u(x) = (5 x_0, -4 x_1 - 3 x_2, 3 x_1 - x_2)$ has $S^2 + T^2 = \mathrm{diag}(25, 7, -8)$, giving algebraic second-largest eigenvalue $\lambda_2 = 7 > 0$ (`¬ IsLambda2VortexCore u x`), whereas its second largest eigenvalue in absolute value is $-8 < 0$.
  - `isLambda2VortexCore_rigidRotation3D` and `not_isLambda2VortexCore_pureStrain3D` verify standard algebraic ordering on rigid rotation and pure strain.

---

### 4. Table 4 Staggered CNN Receptive-Field Radius

- **Source location**: `main.tex` (`arXiv:2403.18088v2`), Appendix B.3, Table 4 caption, lines 3105–3108.
- **Compiled statement**: *"The total radius is $8$, which means that the component $m(\bar{u}, \theta)_I$ depends on the components $\bar{u}_{I + J}$ for $J \in [-8, 8]^2$."*
- **Formalization note**: The architecture in Table 4 (`table4ConvNet`) consists of `collocate` (interpolating $\pm 1$ offsets), five `Conv` layers each with kernel radius $r = 2$, and `decollocate` (interpolating $+1$ offsets). Five radius-$2$ convolutions compose to stencil radius $5 \times 2 = 10$, and combining with the staggered interpolation steps yields sharp total stencil radius $10 + 1 = 11$ rather than $8$.
- **Lean counterexample & exact bound** (`Papers/arxiv-2403.18088/VorticityAndConservation.lean`, `StaggeredCNN.lean`):
  - `not_dependsWithinRadius_eight_table4ConvNet` and `not_dependsWithinRadius_ten_table4ConvNet`: explicit shift-only weights for `table4ConvNet` on `unitUniformGrid2D 32` refute `DependsWithinRadius` for both radius `8` and radius `10`.
  - `dependsWithinRadius_staggeredConvNet` and `table4ConvNet_convRadius`: sharp radius `11` upper bound (`5 * 2 + 1`).

---

### 5. Unrestricted Sign Inequality $G_k \le G_k^\alpha$ (Appendix E)

- **Source location**: `main.tex` (`arXiv:2403.18088v2`), Appendix E, lines 3586–3590.
- **Compiled statement**: *"We can clearly see that for all wavenumbers $k$, the volume-averaging filter is damping more than the face-averaging filter ($\forall k, G_k \le G_k^\alpha$). For $k_\alpha = 0$, we get $G_k = G_k^\alpha$ (VA and FA coincide), and for $k_\alpha > 0$, we get the strict inequality $G_k < G_k^\alpha$."*
- **Formalization note**: Writing $\mathrm{sinc}(t) = \sin(t) / t$ ($\mathrm{sinc}(0) = 1$), we have $G_k = \mathrm{sinc}(\pi k_\alpha \bar{\Delta} / 2) \, G_k^\alpha$ and $|\mathrm{sinc}(t)| \le 1$, so magnitude damping $|G_k| \le |G_k^\alpha|$ holds unconditionally. Whenever $k_\alpha \ne 0$ and $\bar{\Delta} > 0$, $\mathrm{sinc}(\pi k_\alpha \bar{\Delta} / 2) < 1$, which flips the signed inequality whenever $G_k^\alpha < 0$ (e.g. outside the sub-first-zero band where one transverse factor is negative). The exact signed characterizations are $G_k \le G_k^\alpha \iff k_\alpha = 0 \lor 0 \le G_k^\alpha$ and $G_k < G_k^\alpha \iff k_\alpha \ne 0 \land 0 < G_k^\alpha$.
- **Lean counterexample & sharp characterizations** (`Papers/arxiv-2403.18088/ContinuousFilters.lean`):
  - `exists_volTransfer_gt_faceTransfer_int3D`: exhibits an explicit integer 3D wavenumber $k$ and width $\bar{\Delta} = 1 / 128$ where `faceTransfer 3 (1 / 128) 0 k < volTransfer 3 (1 / 128) k`.
  - `abs_volTransfer_le_abs_faceTransfer`, `volTransfer_le_faceTransfer_iff`, and `volTransfer_lt_faceTransfer_iff`.

---

### 6. Direction-Independence of the Box Transfer Function $G_k$

- **Source location**: `main.tex` (`arXiv:2403.18088v2`), Appendix E, line 3582 and transfer-function figure caption, line 3571.
- **Compiled statement**: *"In 3D, the isocontour of $G$ at a given damping level takes the shape of a sphere, as $G_k$ only depends on $\|k\|$."* (Caption: *"$G$ does not depend on the direction."*)
- **Formalization note**: The tensor-product top-hat transfer function $G_k = \prod_{\alpha=1}^d \frac{\sin(\pi k_\alpha \bar{\Delta} / 2)}{\pi k_\alpha \bar{\Delta} / 2}$ is invariant under coordinate permutations and axis reflections, but depends on individual coordinate magnitudes $|k_\alpha|$ rather than solely on the Euclidean norm $\|k\|_2$, so its level surfaces are only asymptotically spherical as $\|k\|\bar{\Delta} \to 0$.
- **Lean counterexample** (`Papers/arxiv-2403.18088/ContinuousFilters.lean`):
  - `exists_same_norm_volTransfer_ne`: on `k = ![3, 4, 0]` and `k' = ![5, 0, 0]` (both with Euclidean norm $5$) at width $\bar{\Delta} = 1 / 128$, `volTransfer 3 (1 / 128) (fun i ↦ (k i : ℝ)) ≠ volTransfer 3 (1 / 128) (fun i ↦ (k' i : ℝ))`.

---

### 7. Fourier Domain Scaling Convention for $G_k$

- **Source location**: `main.tex` (`arXiv:2403.18088v2`), Appendix E, lines 3530–3535 and 3555 (vs. Section 5, line 1845).
- **Compiled statement**: Appendix E writes $G_k = \prod_{\alpha=1}^d \frac{\sin(\pi k_\alpha \bar{\Delta}/2)}{\pi k_\alpha \bar{\Delta}/2}$ and states $\widehat{(g * \varphi)}_k = G_k \hat{\varphi}_k$.
- **Formalization note**: On the unit periodic box $\Omega = [0, 1]^d$ used in Section 5, the integer-wavenumber Fourier mode is $e^{2\pi i k \cdot x}$, whose convolution with a width-$\bar{\Delta}$ box filter yields $\mathrm{sinc}(\pi k_\alpha \bar{\Delta}) = \frac{\sin(\pi k_\alpha \bar{\Delta})}{\pi k_\alpha \bar{\Delta}}$ (`volTransfer d (2 * Δ) k`). The factor-of-$1/2$ argument $\pi k_\alpha \bar{\Delta} / 2$ matches the convention $e^{i \pi k \cdot x}$ on $[0, 2]^d$ (or $k$ as angular wavenumber divided by $\pi$).
- **Lean witness & exact identities** (`Papers/arxiv-2403.18088/ContinuousFilters.lean`):
  - `volTransfer_unitBox_ne_periodTwo`, `topHatFilterComplex_exp_pi`, and `topHatFilterComplex_exp_two_pi`.

## Source & Attribution

- **Title**: *Discretize first, filter next: learning divergence-consistent closure models for large-eddy simulation*
- **Author(s)**: Syver Døving Agdestein, Benjamin Sanderse
- **Copyright**: Copyright © 2024 Syver Døving Agdestein, Benjamin Sanderse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18088 (`arXiv:2403.18088`); DOI: https://doi.org/10.1016/j.jcp.2024.113577; Journal of Computational Physics, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical definition, PDE/finite-volume formulation, Runge–Kutta time-integration invariance theorem, discrete filter construction, compatibility chart result (Table 1), a-priori/a-posteriori training objective identity, diagnostic ratio (Table 2), continuous/discrete top-hat transfer calculation, and Taylor–Green commutator-error derivation in `main.tex` (`arXiv:2403.18088v2`) is formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical simulation runs, DNS/LES trajectory datasets, GPU timings, neural-network optimization experiments, and empirical figures/plots (Sections 5.1–5.2 and Appendices B.4, G.2) are experimental outputs rather than mathematical claims and lie outside the formalization scope.

## Module Map

- [Papers/arxiv-2403.18088.lean](Papers/arxiv_2403_18088/) — Umbrella module re-exporting all 13 formalization modules.
- [ContinuousNavierStokes.lean](Papers/arxiv_2403_18088/ContinuousNavierStokes.lean) — Section 2.1 continuous incompressible Navier–Stokes operators (`contDiv`, `contGrad`, `contLaplacianVec`, `contConvectiveDiv`, `IsContNavierStokesSolution`), viscous decaying shear witness, and Appendix A rectangular integral mass balance.
- [StaggeredGrid.lean](Papers/arxiv_2403_18088/StaggeredGrid.lean) — Section 2.2 and Appendix A periodic staggered Cartesian finite-volume grids (`StaggeredGrid`), scaling operators ($\Omega_p, \Omega_u$), discrete divergence $D$, gradient $G = -\Omega_u^{-1} D^\mathsf{T} \Omega_p$, diffusion $D_2(\nu)$, skew-symmetric convection $C(u, v)$, and unforced DNS kinetic energy decay.
- [WrayRungeKutta.lean](Papers/arxiv_2403_18088/WrayRungeKutta.lean) — Section 2.4 slope-form explicit Runge–Kutta stages, splitting-error-free predictor–Poisson–corrector equivalence, rollout divergence invariance, Wray's 3-stage third-order scheme (`wray3Tableau`), and classical RK4 (`rk4Tableau`).
- [ContinuousFilters.lean](Papers/arxiv_2403_18088/ContinuousFilters.lean) — Appendix E continuous volume-averaging and face-averaging top-hat filters (`topHatFilter`, `faceTopHatFilter`), `Real.sinc` transfer functions (`volTransfer`, `faceTransfer`), Fourier eigenfunction evaluations, and sharp transfer-function counterexamples.
- [SpectralInit.lean](Papers/arxiv_2403_18088/SpectralInit.lean) — Section 3.4.2, Section 5, and Appendices B.1–B.2 prescribed initial energy spectrum (`initialEnergySpectrum`), divergence-free Kolmogorov body force (`kolmogorovForce`), spectral cut-off filter consistency, dyadic shell spectra, and spectral Leray projector (`spectralProjector`).
- [PressureProjection.lean](Papers/arxiv_2403_18088/PressureProjection.lean) — Section 2.3 discrete Laplace operator $L = \Omega_p D G$, bordered zero-mean saddle-point pseudo-inverse $L^\dagger$, Chorin projector $P = I - G L^\dagger \Omega_p D$, Helmholtz–Hodge orthogonal decomposition, DAE–ODE equivalence (`hasDerivAt_chorinProj_iff_exists_dae`), and periodic $L L^\dagger \ne I$ counterexamples.
- [DiscreteFiltering.lean](Papers/arxiv_2403_18088/DiscreteFiltering.lean) — Sections 3.1–3.3 and Appendices C.1–C.2, D divergence-consistency predicate (`IsDivergenceConsistent`), arbitrary-dimension non-uniform nested coarsening (`GridCoarsening`), face-averaging filter $\Phi^{\mathrm{FA}}$ paired with $\Psi$, volume-averaging filter $\Phi^{\mathrm{VA}}$ counterexample (`not_isDivergenceConsistent_volAvgFilter`), weight sharpness (`not_isDivergenceConsistent_gaussFaceFilter`), and DAE commutator decomposition.
- [ClosureModels.lean](Papers/arxiv_2403_18088/ClosureModels.lean) — Sections 3.4.1, 4.4.1, and Appendix B.5 zero baseline (`noClosure`), Trias–Verstappen polynomial diffusion filter (`diffPolyFilter`), continuous and staggered-grid discrete Smagorinsky eddy-viscosity closures (`contSmagorinskyClosure`, `discSmagorinskyClosure`), negative-semidefinite energy dissipation, and non-divergence-free witnesses.
- [StaggeredCNN.lean](Papers/arxiv_2403_18088/StaggeredCNN.lean) — Section 4.4.2, Appendix B.3, and Appendix G.2 periodic stencil boxes (`stencilOffsets`), staggered collocation/decollocation, five-layer staggered CNN architecture (`StaggeredConvNet`, `table4ConvNet`), exact 2D (`45696`) and 3D (`234096`) parameter counts, sharp receptive-field bound (`10 + 1 = 11`), and non-divergence-freeness witness.
- [LargeEddySimulation.lean](Papers/arxiv_2403_18088/LargeEddySimulation.lean) — Sections 3.2–3.4.3, 4.1–4.2, and 5.2 filtered DNS dynamics, implied coarse pressure, projected volume-averaging filter $\tilde{\Phi}^{\mathrm{VA}} = \bar{P}\Phi^{\mathrm{VA}}$, $\mathcal{M}_{\mathrm{DIF}}$ vs. $\mathcal{M}_{\mathrm{DCF}}$ formulations, all four rows of the Table 1 compatibility chart, and unforced LES kinetic energy dissipation.
- [ObjectivesAndDiagnostics.lean](Papers/arxiv_2403_18088/ObjectivesAndDiagnostics.lean) — Section 4.3, Section 5.1.3, and Section 5.2 unweighted Euclidean grid norms, a-priori objective $L^{\mathrm{prior}}$ and a-posteriori objective $L^{\mathrm{post}}$ with one-step Forward Euler proportionality and unit no-closure identities, all five Table 2 diagnostic ratios, and discrete RMS divergence evolution.
- [TaylorGreenVortex.lean](Papers/arxiv_2403_18088/TaylorGreenVortex.lean) — Appendix F time-dependent 2D Taylor–Green Navier–Stokes solution (`tgVel2D`, `tgPress2D`), stationary top-hat filtering and sub-filter stress tensor $\tau$, continuous commutator error with $\mathcal{O}(\Delta^4)$ Taylor remainder bounds, discrete top-hat filter $G_{n,d}$, staggered convective terms bridged to `StaggeredGrid.convOp`, discrete commutator error, and strict continuous-vs-discrete commutator mismatch (`exists_discrete_vs_continuous_commutator_ne`).
- [VorticityAndConservation.lean](Papers/arxiv_2403_18088/VorticityAndConservation.lean) — Section 2.1 equivalence with `TauCeti.PDE.IsClassicalNavierStokesOn`, Appendix A rectangular integral momentum balance (`hasDerivAt_rectBoxAvg2D_momentum_integral`), Section 5.1.2 discrete 2D curl (`discCurl2D`) and 3D $\lambda_2$ vortex-core criterion (`IsLambda2VortexCore`) with rigid-rotation, pure-strain, and eigenvalue-ordering witnesses, and Appendix B.3 Table 4 radius-`8` counterexample.
- `## Formalization Notes` — Statement discrepancies in `arXiv:2403.18088v2` accompanied by Lean counterexamples and exact formulations.

## Canonical Upstream Carriers Reused

- `ButcherTableau`, `ButcherTableau.explicitStages`, `ButcherTableau.explicitStep`, `ButcherTableau.explicitRollout`, `forwardEulerTableau` from `PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun`.
- `TauCeti.PDE.pointwiseDiv`, `TauCeti.PDE.directionalConvection`, `TauCeti.PDE.IsClassicalDivergenceFreeOn`, `TauCeti.PDE.IsClassicalNavierStokesOn` from `PaperLib.Analysis.PDE.IncompressibleFluid`.
- `Matrix.IsHermitian.eigenvalues₀`, `Real.sinc`, `Asymptotics.IsBigO`, `EuclideanSpace`, `ZMod`, `intervalIntegral`, and `MeasureTheory.volume` from `Mathlib` (plus `TauCeti.Analysis.Calculus.Gradient` and `TauCeti.Analysis.InnerProductSpace.Laplacian.Basic`).

## Verification

Verified on Lean `v4.36.0` (`module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2403_18088'
lake exe axioms --module 'Papers.arxiv_2403_18088'
```
