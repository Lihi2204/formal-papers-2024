# Local Interaction Simulation Approach for the Acoustic Wave Equation with Perfectly Matched Layer

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tao Yu, Tailong Jin, Yanfeng Shen, and Lei Zhang, *Local interaction simulation approach for the acoustic wave equation with perfectly matched layer* (`arXiv:2411.12443`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2411.12443`, Tao Yu, Tailong Jin, Yanfeng Shen, and Lei Zhang, *Local interaction simulation approach for the acoustic wave equation with perfectly matched layer*), together with their Lean 4 counterexamples and sharp amended statements.

### 1. Omitted $\tau^2$ Factor in Eq. (64) (Section 3.2)

- **Source location**: `main.tex` (`arXiv:2411.12443`), Section 3.2, eq. (63) vs. eq. (64).
- **Note**: Equation (63) discretizes the third equation of the second-order PML system (61) using central differences in time:
  $$\frac{u_{i,j}^{t+1} - 2 u_{i,j}^t + u_{i,j}^{t-1}}{\tau^2} + (\lambda_x(x_i) + \lambda_y(y_j))\frac{u_{i,j}^{t+1} - u_{i,j}^{t-1}}{2\tau} + \lambda_x(x_i)\lambda_y(y_j) u_{i,j}^t = \mathrm{RHS}.$$
  Multiplying both sides by $\tau^2$ and isolating $u_{i,j}^{t+1}$ yields the term $(2 - \tau^2 \lambda_x(x_i)\lambda_y(y_j)) u_{i,j}^t$ on the right-hand side. In eq. (64), the factor $\tau^2$ is omitted, printing $(2 - \lambda_x(x_i)\lambda_y(y_j)) u_{i,j}^t$.
- **Lean counterexample (`Papers/arxiv_2411_12443/Errata.lean`)**:
  - `literalPml2UStepRHS` and `literalPml2UStep` transcribe eq. (64) literally.
  - `literalPml2UStep_sub_pml2UStep` proves the exact algebraic difference
    $$\mathrm{literalPml2UStep} - \mathrm{pml2UStep} = \frac{(\tau^2 - 1)\lambda_x(x_i)\lambda_y(y_j) u_{i,j}^t}{1 + \frac{\tau}{2}(\lambda_x(x_i) + \lambda_y(y_j))}.$$
  - `literalPml2UStep_ne_pml2UStep` proves strict disagreement whenever $1 + \frac{\tau}{2}(\lambda_x(x_i) + \lambda_y(y_j)) \neq 0$, $\tau^2 \neq 1$, $\lambda_x(x_i) \neq 0$, $\lambda_y(y_j) \neq 0$, and $u_{i,j}^t \neq 0$.
  - `literalPml2UStep_counterexample` and `literalPml2UStep_counterexample_aux_steps` construct an explicit positive-parameter stationary solution ($\mu = 1$, $\rho = 1$, $h = 1$, $\tau = 1/4$, $\lambda_x = \lambda_y = \mathrm{pmlDampingPoly}(1, 10^{-4}, 4, 0, 1)$, $u \equiv 1$, $v \equiv 0$, $\psi(x, y) = \lambda_x(x)\lambda_y(y)$) satisfying `IsSecondOrderPML` continuously and `IsPml2CentralTimeEq` on the grid with $u_{1,1}^{t+1} = 1$, for which `pml2UStep` gives $1$ while `literalPml2UStep` gives a value $\neq 1$ and fails `IsPml2CentralTimeEq`.
  - `literalPml2UStep_truncation_blowup` proves that the truncation residual of `literalPml2UStep` diverges at rate $\Theta(\tau^{-2})$ as $\tau \to 0^+$.
- **Sharp amended statement (`Papers/arxiv_2411_12443/SecondOrderPMLScheme.lean`)**:
  - `pml2UStepRHS` and `pml2UStep` restore $(2 - \tau^2 \lambda_x(x_i)\lambda_y(y_j)) u_{i,j}^t$, and `isPml2CentralTimeEq_iff_pml2UStep` proves exact two-way equivalence between `IsPml2CentralTimeEq` (eq. (63)) and $u_{i,j}^{t+1} = \mathrm{pml2UStep}(\dots)$ for all $\tau \neq 0$, $h \neq 0$, $\rho \neq 0$, and $\mathrm{pml2UStepCoeff} \neq 0$.

### 2. Minor Typographical Notes (Handled Faithfully Without Altering Mathematical Content)

- **Section 3.1, eq. (33)**: The integration dummy differential in $\tilde{x} = x + \frac{i}{\omega}\int_0^x \lambda_x(s)\,dx$ and $\tilde{y} = y + \frac{i}{\omega}\int_0^y \lambda_y(s)\,dx$ is printed as $dx$ rather than $ds$; `complexStretchedCoord` in `TimeFourier.lean` integrates with respect to the dummy variable $s$ over $[0, x]$.
- **Section 3.1, eq. (51)**: The auxiliary variable in the $u_{i,j}^{t+1}$ update is printed as $\phi_{i,j}^{t+1}$ rather than $\psi_{i,j}^{t+1}$; `pml1UStep` in `FirstOrderPMLScheme.lean` takes `psiNext` matching eq. (50) and the first-order PML system (47).
- **Section 3.2, eq. (54)**: The $y$-velocity component is printed as $v_y$ without its Fourier transform superscript $v_y^*$; `SecondOrderPML.lean` formalizes eq. (54) with the frequency-domain field `vyStar`.
- **Section 4, Table 2 caption and Example 4**: Table 2's caption prints "Example 2" in place of "Example 1", and the paragraph introducing Table 6 in Example 4 is duplicated.

## Source & Attribution

- **Title**: *Local interaction simulation approach for the acoustic wave equation with perfectly matched layer*
- **Author(s)**: Tao Yu, Tailong Jin, Yanfeng Shen, Lei Zhang
- **Copyright**: Copyright © 2024 Tao Yu, Tailong Jin, Yanfeng Shen, Lei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.12443 (`arXiv:2411.12443v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, PDE reformulations, four-quadrant LISA cross-point derivations, cancellation of one-sided spatial derivatives, consistency and reduction theorems, complex-coordinate stretched-space first- and second-order PML frequency/time-domain equivalences, polynomial PML attenuation bounds, explicit finite-difference discretizations, 2D CFL dispersion admissibility bounds, discrete grid-norm equivalences, and truncation-rate analyses in Sections 1–4 of `main.tex` (`arXiv:2411.12443`).
- **Scope boundary**: Large-scale Python/CUDA GPU time-marching simulations and floating-point benchmark tables (Tables 1–6 and wave-field snapshots in Figures 2–3) are not executed numerically; instead, their underlying discrete schemes, CFL stability conditions, discrete $L^2$/$L^\infty$ error norms, empirical convergence orders, and truncation error bounds (including Example 2's $O(h)$ cell-center parameter degradation) are proved analytically.

## Section-to-Module Map

| Paper Section | Source Lines | Lean Module(s) | Key Formalized Results |
|:--- |:--- |:--- |:--- |
| §1 Introduction & Acoustic Wave Equations | lines 42–46, 190–203 | `Defs.lean`, `WaveEquations.lean` | `Space2D`, `QuadMedium`, `IsAcousticWaveSol`, `IsDivergenceWaveSol`, `IsFirstOrderAcoustic`, `isDivergenceWaveSol_const_iff_isAcousticWaveSol`, `isDivergenceWaveSol_of_isFirstOrderAcoustic`, `exists_isFirstOrderAcoustic_of_isDivergenceWaveSol` |
| §2 Homogeneous Scheme & 2D CFL Stability | lines 65–70, 398, 514 | `HomogeneousScheme.lean` | `homogCentralDiffStep`, `homogCentralDiffEqualStep`, `discreteWaveOp2D`, `isSymmetricWaveStep_of_homogCentralDiffEqualStep`, `homogCentralDiff_truncation_bound`, `cfl_2d_admissible_waveDispersionCos`, `ex1_cfl_2d_admissible`, `ex4_cfl_2d_admissible` |
| §2 LISA Cross-Point Scheme & Reductions | lines 71–182 | `LISAScheme.lean` | `quadAuxPt`, `lisaConditionI_limit`, `lisaFluxMismatch_eq_zero_of_fluxContinuity`, `lisaSpatialOp`, `lisaStep`, `lisaSpatialOp_consistency`, `lisaStep_spacetime_consistency`, `lisaStep_homogeneous`, `lisaStep_multilayer`, `lisaStep_ex3InterfaceMedium`, `lisaStep_fourDistinctMedium_nondeg` |
| §3.1 Time Fourier & Coordinate Stretching | lines 209–225, 311–327 | `TimeFourier.lean` | `timeFourier`, `timeFourier_deriv`, `timeFourier_iteratedDeriv_two`, `eq_zero_of_timeFourier_eq_zero`, `eq_of_timeFourier_eq`, `pmlStretchFactor`, `complexStretchedCoord`, `hasDerivAt_complexStretchedCoord`, `inv_pmlStretchFactor_mul_deriv_comp` |
| §3.1 First-Order PML System | lines 226–287 | `FirstOrderPML.lean` | `hadamardPML`, `IsFirstOrderPML`, `IsFirstOrderPMLC`, `IsFirstOrderPMLFreq`, `isFirstOrderPML_zero_iff_isFirstOrderAcoustic`, `isFirstOrderPMLFreq_iff_algebraic`, `isFirstOrderPMLC_implies_isFirstOrderPMLFreq`, `isFirstOrderPMLC_of_isFirstOrderPMLFreq` |
| §3.1 First-Order PML FDM Scheme | lines 289–302 | `FirstOrderPMLScheme.lean` | `pml1VxStep`, `pml1VyStep`, `pml1PsiStep`, `pml1UStep`, `pml1_zero_damping_reduction`, `pml1VxStep_truncation_bound`, `pml1VyStep_truncation_bound`, `pml1PsiStep_truncation_bound`, `pml1UStep_truncation_bound` |
| §3.2 Second-Order PML System | lines 304–360 | `SecondOrderPML.lean`, `SecondOrderPMLFourier.lean` | `IsSecondOrderPML`, `IsSecondOrderPMLC`, `IsSecondOrderPMLFreq`, `isSecondOrderPML_zero_implies_isAcousticWaveSol`, `isSecondOrderPMLFreq_iff_algebraic`, `isSecondOrderPMLC_implies_isSecondOrderPMLFreq`, `isSecondOrderPMLC_of_isSecondOrderPMLFreq`, `isSecondOrderPML_of_isFirstOrderPML` |
| §3.2 Second-Order PML FDM Scheme | lines 362–380 | `SecondOrderPMLScheme.lean`, `Errata.lean` | `pml2PsiStep`, `IsPml2CentralTimeEq`, `pml2UStepCoeff`, `pml2UStepRHS`, `pml2UStep`, `isPml2CentralTimeEq_iff_pml2UStep`, `pml2UStep_zero_damping`, `pml2PsiStep_truncation_bound`, `pml2CentralTime_truncation_bound`, `pml2StaggeredCentralTime_truncation_bound`, `pml2UStep_truncation_bound`, `literalPml2UStep_counterexample` |
| §3.2 Polynomial PML Attenuation | lines 382–390 | `PMLAttenuation.lean` | `pmlLambdaMax_pos`, `pmlDampingPoly_at_onset`, `pmlDampingPoly_nonneg`, `integral_pmlDampingPoly`, `exp_pmlDampingPoly_attenuation`, `ex4_pml_attenuation`, `stretchedPlaneWave1D`, `norm_stretchedPlaneWave1D`, `norm_stretchedPlaneWave1D_at_pml_end` |
| §4 Discrete Norms & Numerical Benchmarks | lines 392–613 | `DiscreteNorms.lean`, `NumericalExamples.lean` | `gridL2Norm`, `gridL2RelError`, `gridLInfNorm`, `gridLInfRelError`, `convergenceOrder_power_law`, `ex1_lisaStep_truncation_bound`, `ex1_grid_cfl_admissible`, `abs_nonConstBulkModulus_cellCenter_error`, `ex2_cellCenter_truncation_bound`, `ex3_interface_benchmark`, `ex3_interface_consistency_witness`, `ex4_outgoing_pml_benchmark`, `ex5_interface_pml_benchmark` |
