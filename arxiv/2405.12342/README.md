# Probabilistic Eddy Identification with Uncertainty Quantification (`arXiv:2405.12342`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and analytical derivations of Covington, Chen, Wiggins, and Lunasin (2024).

## Formalization Notes

The notes below record compiled mathematical statement discrepancies identified while formalizing
`draft_PhysicaD.tex` (`arXiv:2405.12342`, submitted 2024-05-20),
together with compiling Lean 4 counterexamples and amended statements in `Papers.arxiv_2405_12342`.

### 1. Non-Hermitian Adjoint Order in the Smoother Covariance ODE (Appendix D, `\eqref{eqn:smoothercov}`, line 588)

- **Source location**: `draft_PhysicaD.tex`, Appendix D, `\eqref{eqn:smoothercov}`, line 588 (`arXiv:2405.12342`).
- **Note**: Equation `\eqref{eqn:smoothercov}` states the smoother covariance right-hand side as
  $$-\bigl(\mathbf{a}_1 + (\mathbf{b}\mathbf{b}^\ast)\mathbf{R}_\mathrm{f}^{-1}\bigr)\mathbf{R}_\mathrm{s} - \mathbf{R}_\mathrm{s}\bigl(\mathbf{a}_1^\ast + (\mathbf{b}\mathbf{b}^\ast)\mathbf{R}_\mathrm{f}^{-1}\bigr) + \mathbf{b}\mathbf{b}^\ast.$$
  Because the adjoint of the backward smoother operator $\mathbf{A} := \mathbf{a}_1 + (\mathbf{b}\mathbf{b}^\ast)\mathbf{R}_\mathrm{f}^{-1}$ for Hermitian $\mathbf{R}_\mathrm{f}$ is $\mathbf{A}^\ast = \mathbf{a}_1^\ast + \mathbf{R}_\mathrm{f}^{-1}(\mathbf{b}\mathbf{b}^\ast)$ (cf. Chen–Majda 2020), leaving the product unreversed as $(\mathbf{b}\mathbf{b}^\ast)\mathbf{R}_\mathrm{f}^{-1}$ in the second factor breaks Hermitian symmetry whenever $\mathbf{b}\mathbf{b}^\ast$ and $\mathbf{R}_\mathrm{f}^{-1}$ do not commute.
- **Lean counterexample** ([`ConditionalGaussian.lean`](Papers/arxiv_2405_12342/ConditionalGaussian.lean)):
  Using the positive-definite $2 \times 2$ filter covariance `cgErratumFilterCov` ($\begin{pmatrix} 2 & -1 \\ -1 & 1 \end{pmatrix}$) and positive-definite anisotropic diffusion `cgErratumNoise` ($\mathrm{diag}(2, 1)$) with $\mathbf{a}_1 = 0$ and $\mathbf{R}_\mathrm{s} = \mathbf{R}_\mathrm{f}$:
  - `posDef_cgErratumFilterCov` and `posDef_cgErratumNoise_mul_conjTranspose` verify strict positive definiteness;
  - `not_isHermitian_cgSmootherCovLiteralRHS_witness` proves that `cgSmootherCovLiteralRHS` fails to be Hermitian;
  - `no_hermitian_curve_hasDerivAt_cgSmootherCovLiteralRHS` proves that no globally Hermitian matrix curve $\mathbf{R}_\mathrm{s}$ satisfying $\mathbf{R}_\mathrm{s}(T) = \mathrm{cgErratumFilterCov}$ can have derivative $\pm \mathrm{cgSmootherCovLiteralRHS}$ at $T$.
- **Formalized statement**: Defining `cgSmootherCovRHS` with $\mathbf{A}^\ast = \mathbf{a}_1^\ast + \mathbf{R}_\mathrm{f}^{-1}(\mathbf{b}\mathbf{b}^\ast)$ preserves Hermitian symmetry (`isHermitian_cgSmootherCovRHS`), agrees with the literal formula in one dimension or when $\mathbf{b}\mathbf{b}^\ast$ commutes with $\mathbf{R}_\mathrm{f}^{-1}$ (`cgSmootherCovLiteralRHS_eq_of_unique`, `cgSmootherCovLiteralRHS_eq_of_commute`), and satisfies the Bryson–Frazier smoother covariance identity (`smootherCov_bryson_frazier`).

### 2. Forward vs. Backward Time Derivative in the Smoother and Backward Sampling Equations (Appendix D, lines 585–597)

- **Source location**: `draft_PhysicaD.tex`, Appendix D, line 585 prose and `\eqref{eqn:smoothermean}`–`\eqref{eqn:backwardsampling}`, lines 587–596 (`arXiv:2405.12342`).
- **Note**: Line 585 writes the final-time condition at $T$ as $(\boldsymbol{\mu}_\mathrm{s}(t), \mathbf{R}_\mathrm{s}(t)) = (\boldsymbol{\mu}_\mathrm{f}(t), \mathbf{R}_\mathrm{f}(t))$ (using $t$ instead of $T$). Lines 587, 588, and 596 then describe equations integrated backward from $T$ to $0$, yet write the forward-time derivative $\mathrm{d}/\mathrm{d}t$ on the left-hand side alongside the backward-time ($\mathrm{d}/\mathrm{d}\tau$, $\tau = T - t$) right-hand side $-\mathbf{a}_0 - \mathbf{a}_1 \boldsymbol{\mu}_\mathrm{s} + (\mathbf{b}\mathbf{b}^\ast)\mathbf{R}_\mathrm{f}^{-1}(\boldsymbol{\mu}_\mathrm{f} - \boldsymbol{\mu}_\mathrm{s})$. Interpreting $\mathrm{d}/\mathrm{d}t$ literally in forward time reverses the drift and relaxation direction.
- **Lean counterexample** ([`ConditionalGaussian.lean`](Papers/arxiv_2405_12342/ConditionalGaussian.lean)):
  For the noiseless constant-drift system ($\mathbf{a}_0 \equiv 1$, $\mathbf{a}_1 = 0$, $\mathbf{b} = 0$, $\mathbf{A}_1 = 0$, filter solution $\boldsymbol{\mu}_\mathrm{f}(t) = t$ proved in `solvesCGFilterOn_noiseless_constDrift`), `noiseless_constDrift_literal_forward_ne_filter` proves that for any $T > 0$, the literal forward-time ODE $\mathrm{d}\boldsymbol{\mu}_\mathrm{s}/\mathrm{d}t = \mathrm{cgSmootherMeanRHS}$ with $\boldsymbol{\mu}_\mathrm{s}(T) = T$ has solution $\boldsymbol{\mu}_\mathrm{s}(t) = 2T - t$, yielding $\boldsymbol{\mu}_\mathrm{s}(0) = 2T \ne 0 = \boldsymbol{\mu}_\mathrm{f}(0)$.
- **Formalized statement**: Parametrizing backward evolution in $\tau = T - t$ with $\boldsymbol{\mu}_\mathrm{s}(T) = \boldsymbol{\mu}_\mathrm{f}(T)$ and $\mathbf{R}_\mathrm{s}(T) = \mathbf{R}_\mathrm{f}(T)$ (`SolvesCGSmootherBackwardOn`), equivalently $\mathrm{d}/\mathrm{d}t = -\mathrm{RHS}$ in forward time (`solvesCGSmootherBackwardOn_iff_forward`), recovers $\boldsymbol{\mu}_\mathrm{s}(t) = \boldsymbol{\mu}_\mathrm{f}(t)$ and $\mathbf{R}_\mathrm{s}(t) = \mathbf{R}_\mathrm{f}(T)$ (`noiseless_constDrift_smoother_eq_filter`).

### 3. Stream-Function Velocity and Vorticity Signs (Appendix C, `\eqref{eqn:ocean_velocity}`–`\eqref{eqn:ocean_vorticity}`, lines 484–495)

- **Source location**: `draft_PhysicaD.tex`, Appendix C, line 484 prose and `\eqref{eqn:ocean_velocity}`–`\eqref{eqn:ocean_vorticity}`, lines 486–495 (`arXiv:2405.12342`).
- **Note**: Line 484 writes $(u_\mathrm{o}, v_\mathrm{o})^\mathsf{T} = (\partial_y \psi, -\partial_x \psi)$ (opposite in sign to Appendix B `\eqref{eqn:vel}`), whereas `\eqref{eqn:ocean_velocity}` defines $\mathbf{u}_\mathrm{o} = \sum_{\mathbf{k}} \hat{u}_{\mathbf{k}} e^{-2\pi i (\mathbf{k}\cdot\mathbf{x})/x_{\mathrm{max}}} \mathbf{r}_{\mathbf{k}}$ with $\mathbf{r}_{\mathbf{k}} = (2\pi i k_2 / x_{\mathrm{max}}, -2\pi i k_1 / x_{\mathrm{max}})^\mathsf{T}$, which equals $(-\partial_y \psi, \partial_x \psi)$ rather than $(\partial_y \psi, -\partial_x \psi)$. Correspondingly, `\eqref{eqn:ocean_vorticity}` writes $\nabla \times \mathbf{u}_\mathrm{o} = \partial_x v_\mathrm{o} - \partial_y u_\mathrm{o} = \sum_{\mathbf{k}} \hat{u}_{\mathbf{k}} e_{\mathbf{k}}(\mathbf{x}) (2\pi |\mathbf{k}| / x_{\mathrm{max}})^2$, which is the vorticity of $-\mathbf{u}_\mathrm{o} = (\partial_y \psi, -\partial_x \psi)$ rather than of `\eqref{eqn:ocean_velocity}`.
- **Lean counterexample** ([`SpectralOcean.lean`](Papers/arxiv_2405_12342/SpectralOcean.lean)):
  - `spectralVelFin_eq_streamPartials` and `streamPartials_prose_eq_neg_spectralVelFin` prove the velocity sign identity for finite Hermitian spectra;
  - `scalarCurl2D_spectralVelFin` proves $\nabla \times u_S = -\omega_{\mathrm{lit}, S}$;
  - `spectralVorticity_sign_counterexample` constructs an explicit Hermitian zero-mean spectrum $\hat{u}_{\mathbf{k}} = \frac{1}{2}\mathbf{1}_{\mathbf{k} \in \{(1, 0), (-1, 0)\}}$ on `fourierModeBox 1` ($x_{\mathrm{max}} = 400$) where `TauCeti.PDE.scalarCurl2D` at $0$ is strictly negative while `spectralVorticitySeriesFin` at $0$ is $(2\pi / 400)^2 > 0$.
- **Formalized statement**: `scalarCurl2D_neg_spectralVelFin` shows that `-spectralVelFin` (matching line 484's $(\partial_y \psi, -\partial_x \psi)$) recovers `\eqref{eqn:ocean_vorticity}`, while `okuboWeiss_neg_spectralVelFin` confirms that the Okubo–Weiss parameter is invariant under this sign convention.

### 4. Missing Complex Conjugation in the Decorrelation-Time Integral (Appendix C, line 515)

- **Source location**: `draft_PhysicaD.tex`, Appendix C, line 515 (`arXiv:2405.12342`).
- **Note**: Line 515 defines the complex decorrelation time as
  $$T_\mathrm{corr} = \int_0^\infty \frac{\mathbb{E}\bigl[(\hat{u}_\mathbf{k}(0) - \mathrm{Mean}(\hat{u}_\mathbf{k}))(\hat{u}_\mathbf{k}(t) - \mathrm{Mean}(\hat{u}_\mathbf{k}))\bigr]}{\mathrm{Var}(\hat{u}_\mathbf{k})} \,\mathrm{d}t,$$
  omitting complex conjugation on the $t = 0$ fluctuation factor $(\hat{u}_\mathbf{k}(0) - \mathrm{Mean}(\hat{u}_\mathbf{k}))$. Under the circularly symmetric complex Gaussian OU process `\eqref{eqn:ouprocess}`, the unconjugated expectation vanishes identically, making the integral equal $0$ instead of $1 / (a_{\mathbf{k}} - i \phi_{\mathbf{k}})$ in `\eqref{eqn:eqstats}`.
- **Lean counterexample** ([`SpectralOcean.lean`](Papers/arxiv_2405_12342/SpectralOcean.lean)):
  Under the stationary circularly symmetric two-time OU probability law `ouTwoTimeMeasure a σ` with `0 < a` and `0 < σ`, `integral_unconjugated_ouAutocorrelation_eq_zero` proves that the unconjugated expectation is $0$ for all $t \in \mathbb{R}$, and `unconjugated_ouDecorrelationTime_discrepancy` proves that the line 515 integral equals $0 \ne \mathrm{ouDecorrelationTime}\,a\,\phi = 1 / (a - i\phi)$.
- **Formalized statement**: Conjugating the $t = 0$ fluctuation factor yields `integral_conjugated_ouAutocorrelation` ($\exp((-a + i\phi)t)\,V_{\mathrm{eq}}$) and integrates over $(0, \infty)$ to $T_{\mathrm{corr}} = 1 / (a - i\phi)$ (`integral_Ioi_ouAutocorrelation_eq_ouDecorrelationTime`).

## Source & Attribution

- **Title**: *Probabilistic Eddy Identification with Uncertainty Quantification*
- **Author(s)**: Jeffrey Covington, Nan Chen, Stephen Wiggins, Evelyn Lunasin
- **Copyright**: Copyright © 2024 Jeffrey Covington, Nan Chen, Stephen Wiggins, Evelyn Lunasin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12342 (`arXiv:2405.12342v2`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2405_12342`.
- **Mathematical scope**: The formalization covers all compiled mathematical definitions, structural identities, and analytical derivations in `draft_PhysicaD.tex`:
  - Eulerian Okubo–Weiss (OW) diagnostics, solenoidal and coordinate-free trace-determinant identities, Galilean and $\mathrm{O}(2)$ invariance, thresholded eddy cores, connected eddy basins, and enclosed eddy area positivity (Sections 2.4, 4.1, 4.5–4.6, Appendix E).
  - Probabilistic eddy identification framework: posterior-mean velocity, Leibniz derivative commutation, exact general, incompressible, and finite-ensemble expected OW decompositions, eddy counts, occurrence probabilities, confidence thresholding, and discrete-time eddy core tracking (Sections 3, 4.3–4.6, Appendix E).
  - Analytical separation theorems on smooth divergence-free Rademacher Gaussian vortices demonstrating OW magnitude underestimation, occurrence-probability/count underestimation, and tracking-lifetime underestimation when using deterministic posterior-mean estimates (Sections 4.3–4.6).
  - Discrete-element method (DEM) sea ice floe equations, uniform-drag shape reduction, Galilean invariance, quiescent dissipation rates, and two-layer quasi-geostrophic (QG) ocean PDEs, barotropic/baroclinic modes, Table 1 mean PV gradients, and an explicit periodic cellular QG wave solution (Section 4.1, Appendices A, B, D).
  - Doubly periodic Fourier stochastic ocean model, Hermitian reality conditions, mode-box cardinality `528`, spectral velocity/vorticity reconstruction, stationary complex Ornstein–Uhlenbeck (OU) statistics, and exact parameter calibration inversion (Appendices B, C, F).
  - Conditional Gaussian (CG) filter and backward-time smoother ODEs, Joseph-form Riccati positivity, Bryson–Frazier smoother covariance reduction, complex OU stationary equilibrium, and backward trajectory sampling moment consistency (Appendices C, D).
- **Out of scope**: Empirical Beaufort Gyre MATLAB experiments, numerical PDE/SDE integrations, and empirical plot data in Sections 4.2–4.6 and Appendix F are not simulated numerically in Lean.
- **Statement discrepancies**: Four compiled statement discrepancies in `draft_PhysicaD.tex` are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Modules and Source Mapping

| Module | Paper Sections / Appendices | Key Declarations (`Papers.arxiv_2405_12342.*`) |
|:--- |:--- |:--- |
| [`OkuboWeiss.lean`](Papers/arxiv_2405_12342/OkuboWeiss.lean) | Sec. 2.4 (`\eqref{eqn:OW1}`–`\eqref{eqn:OW2}`), Sec. 4.1, Sec. 4.5–4.6, App. E | `okuboWeiss`, `okuboWeiss_eq_pointwiseDiv_sq_sub_four_det`, `okuboWeiss_galilean`, `okuboWeiss_conj_linearIsometryEquiv`, `standardOWThreshold`, `IsEddyCore`, `eddyBasin`, `eddySize`, `frontier_eddyBasin_subset_eddyContour`, `eddySize_pos_of_okuboWeiss_lt`, `gaussianEddyVel` |
| [`ProbabilisticFramework.lean`](Papers/arxiv_2405_12342/ProbabilisticFramework.lean) | Sec. 3, Sec. 4.3 (`\eqref{eqn:evofow}`), Sec. 4.4–4.6, App. E | `posteriorMeanVel`, `hasFDerivAt_posteriorMeanVel`, `okuboWeiss_eq_mean_add_fluctuation_terms`, `integral_okuboWeiss_eq`, `integral_okuboWeiss_of_ae_pointwiseDiv_eq_zero`, `ensembleMean_okuboWeiss_eq`, `eddyCoreCount`, `eddyOccurrenceProb`, `integral_ensembleOccurrenceProb`, `IsConfidenceIdentified`, `IsTrackedEddyPath`, `rademacherGaussianEddy_posteriorMean_zero_and_expected_ow_neg`, `rademacherGaussianEddy_confidence_vs_deterministic`, `rademacherGaussianEddy_lifetime_separation` |
| [`ConditionalGaussian.lean`](Papers/arxiv_2405_12342/ConditionalGaussian.lean) | App. D (`\eqref{eqn:observed}`–`\eqref{eqn:backwardsampling}`), App. C (`\eqref{eqn:ouprocess}`–`\eqref{eqn:eqstats}`) | `cgObsDrift`, `cgUnobsDrift`, `cgKalmanGain`, `SolvesCGFilterOn`, `cgFilterCovRHS_eq_joseph`, `SolvesCGSmootherBackwardOn`, `smootherCov_bryson_frazier`, `posSemidef_filterCov_sub_smootherCov`, `scalar_bryson_frazier_strict_variance_reduction`, `cgOU_stationary_equilibrium`, `cgBackwardSampleStep`, `integral_cgBackwardSampleStep`, `integral_cgBackwardSampleStep_cov`, `no_hermitian_curve_hasDerivAt_cgSmootherCovLiteralRHS`, `noiseless_constDrift_literal_forward_ne_filter` |
| [`FloeQuasiGeostrophic.lean`](Papers/arxiv_2405_12342/FloeQuasiGeostrophic.lean) | Sec. 4.1, App. A (`\eqref{eqn:floe}`), App. B (`\eqref{eqn:vel}`, Table 1), App. D (`\eqref{eqn:floe_simplified}`) | `floeArea`, `floePolarMoment`, `floeMass`, `floeInertia`, `SolvesFloeDynamicsAt`, `SolvesSimplifiedFloeDynamicsAt`, `solvesFloeDynamicsAt_iff_simplified_of_uniform`, `solvesSimplifiedFloeDynamicsAt_galilean`, `hasDerivAt_kineticEnergy_of_quiescent`, `pointwiseDiv_perpGrad2D_eq_zero`, `scalarCurl2D_perpGrad2D_eq_laplacian`, `okuboWeiss_perpGrad2D_eq`, `qgBarotropicPV_eq_laplacian`, `qgBaroclinicPV_eq_laplacian_sub`, `table1_qgMeanPVGrad_approx`, `IsClassicalTwoLayerQG`, `qgCellularWave`, `isClassicalTwoLayerQG_qgCellularWave` |
| [`SpectralOcean.lean`](Papers/arxiv_2405_12342/SpectralOcean.lean) | App. B (`\eqref{eqn:vel}`), App. C (`\eqref{eqn:ocean_velocity}`–`\eqref{eqn:eqstats}`), App. F | `fourierBasisMode`, `IsHermitianSpectrum`, `spectralStreamFin`, `spectralStreamTsum`, `fourierModeBox`, `card_fourierModeBox_eleven`, `spectralVelFin`, `isClassicalDivergenceFreeOn_spectralVelFin`, `scalarCurl2D_spectralVelFin`, `spectralVorticity_sign_counterexample`, `ouEquilibriumMean`, `ouEquilibriumVar`, `ouDecorrelationTime`, `ouTwoTimeMeasure`, `integral_uHatT_eq_ouEquilibriumMean`, `integral_norm_uHatT_sub_sq_eq_ouEquilibriumVar`, `unconjugated_ouDecorrelationTime_discrepancy`, `integral_Ioi_ouAutocorrelation_eq_ouDecorrelationTime`, `ouParameterCalibration_roundTrip` |

## Canonical Mathematical Foundations Used

- Planar domain and velocity fields: `EuclideanSpace ℝ (Fin 2)` with `TauCeti.PDE.pointwiseDiv`, `TauCeti.PDE.IsClassicalDivergenceFreeOn`, `TauCeti.PDE.scalarCurl2D`, `TauCeti.PDE.perpGrad2D`, `InnerProductSpace.laplacian` (`Δ`), and `TauCeti.laplacian_eq_traceL`.
- Measure theory and probability: Bochner integration, `MemLp.integrable_inner`, `ProbabilityTheory.variance`, `ProbabilityTheory.gaussianReal`, `TauCeti.Probability.integral_sq_gaussianReal`, and `TauCeti.Probability.rademacherMeasure`.
- Complex matrix analysis: `Matrix n n ℂ`, `Matrix.IsHermitian`, `Matrix.PosDef`, and `Matrix.PosSemidef`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2405_12342'
lake exe axioms --module 'Papers.arxiv_2405_12342'
```
