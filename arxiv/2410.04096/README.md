# Sinc Kolmogorov-Arnold Network and Its Application for Solving PDEs with Singularities (`arXiv:2410.04096v1`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the theoretical Sinc convergence results, physics-informed neural network formulation, SincKAN and baseline network architectures, and analytic/differential-equation benchmarks from Yu, Qiu, Yang, and Oseledets (`arXiv:2410.04096v1`).

## Formalization Notes

All findings below refer to the compiled source of `arXiv:2410.04096v1` (the source archive).

### 1. Closed-Interval Supremum in Theorem 2 (Section 2.2)

- **Source location**: `main/sinckan.tex`, Theorem 2 (Section 2.2, lines 76–89) in `arXiv:2410.04096v1`.
- **Note**: The theorem introduces a coordinate transformation $\psi : (-\infty, +\infty) \to (a, b)$ and writes the error bound over the closed interval $\sup_{a \le x \le b} |f(x) - \sum_{j=-N}^N f(\psi(j h)) S(j, h)(\psi^{-1}(x))|$. Because $\psi(\mathbb{R}) = (a, b)$ omits the endpoints $a$ and $b$, $\psi^{-1}$ is undefined (diverging to $\pm\infty$) at $x = a$ and $x = b$. Under any finite real assignment to $\psi^{-1}(a)$ (in particular $\mathrm{Real.log}(0) = 0$ for the canonical log-ratio inverse $\log((x - a)/(b - x))$), the unextended sum at $x = a$ need not vanish even when $f(a) = f(b) = 0$.
- **Lean counterexample**: `Papers.arxiv_2410_04096.transformed_convergence_logRatio_at_zero` and `Papers.arxiv_2410_04096.transformed_convergence_closed_interval_counterexample` (`Papers/arxiv_2410_04096/SincConvergence.lean`) exhibit the smooth test function $f(x) = \frac{x(1 - x)}{(1/2)^2 + (x - 1/2)^2}$ on $[0, 1]$ with $\psi(\xi) = \frac{\mathrm{e}^\xi}{1 + \mathrm{e}^\xi}$ ($d' = \pi/4$, $\beta' = 1$, $\alpha' = 2$, $f(0) = f(1) = 0$), proving that for the canonical log-ratio inverse the error at $x = 0$ is identically $1$ for all $h \ne 0$ and $N$, and that **no** real-valued extension of $\psi^{-1}$ satisfies the stated uniform bound on $[0, 1]$.
- **Amended formalization**: `Papers.arxiv_2410_04096.transformed_convergence` proves the exact bound over the open interval $(a, b)$, and `Papers.arxiv_2410_04096.transformed_convergence_closed` proves the closed-interval bound over $[a, b]$ under the standard Sinc boundary convention $f(a) = f(b) = 0$ together with zero-extending the transformed basis $x \mapsto S(j, h)(\psi^{-1}(x))$ at $x = a$ and $x = b$.

### 2. Taylor–Green Pressure Formula in Appendix B.7.2

- **Source location**: `main/appendix.tex`, Appendix B.7.2 (`Navier stokes equations`), displayed solution (lines 138–145) in `arXiv:2410.04096v1`.
- **Note**: For the 2D incompressible Navier–Stokes Taylor–Green vortex with velocity $u = -\cos(x)\sin(y)\mathrm{e}^{-2\nu t}$ and $v = \sin(x)\cos(y)\mathrm{e}^{-2\nu t}$, the pressure is printed as $p = -\frac{1}{4}(\cos(2x) + \sin(2y))\mathrm{e}^{-4\nu t}$. The second term should be $\cos(2y)$ rather than $\sin(2y)$: while $x$-momentum holds globally, $y$-momentum fails because $\partial_y p_{\mathrm{printed}} = -\frac{1}{2}\cos(2y)\mathrm{e}^{-4\nu t}$ differs from the required $-\frac{1}{2}\sin(2y)\mathrm{e}^{-4\nu t}$.
- **Lean counterexample**: `Papers.arxiv_2410_04096.taylorGreen_yMomentum_printed_counterexample` (`Papers/arxiv_2410_04096/PDEBenchmarks.lean`) proves that at the interior space-time point $(x, y, t) = (1/2, \pi/12, 1/2) \in (0, 1)^2 \times (0, 1)$ with $\nu = 1/400$, the $y$-momentum equation fails for `taylorGreenPPrinted`.
- **Amended formalization**: `Papers.arxiv_2410_04096.taylorGreenPCorr` defines $p_{\mathrm{corr}}(x, y, t) = -\frac{1}{4}(\cos(2x) + \cos(2y))\mathrm{e}^{-4\nu t}$, and `taylorGreen_incompressible`, `taylorGreen_xMomentum`, and `taylorGreen_yMomentum_corr` verify incompressibility and both momentum equations globally for all $\nu, x, y, t \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Sinc Kolmogorov-Arnold network and its application for solving PDEs with singularities*
- **Author(s)**: Tianchi Yu, Jingwei Qiu, Jiang Yang, Ivan Oseledets
- **Copyright**: Copyright © 2026 Tianchi Yu, Jingwei Qiu, Jiang Yang, Ivan Oseledets (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04096 (`arXiv:2410.04096v1`); DOI: https://doi.org/10.1016/j.neunet.2026.109033; Neural Networks 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**:
  - **Section 2.1 (PINN formulation)**: Time-dependent and time-independent PDE solution predicates (`IsTimeDependentPDESolution`, `IsTimeIndependentPDESolution`), stationary reduction (`isTimeDependentPDESolution_const_time`), composite PINN loss (`pinnTotalLoss`), bridges to `NeuralNetwork.physicsLoss` / `dirichletBoundaryLoss` / `boundaryLoss`, zero-loss characterization on nonempty grids (`pinnTotalLoss_eq_zero_iff`), and global optimality (`isMinOn_pinnTotalLoss_of_exact`) of exact PDE solutions.
  - **Section 2.2 (Sinc convergence theory)**: Unnormalized and cardinal Sinc series (`sinc`, `sincSeries`, `sincApprox`), Stenger's real-line convergence theorem (`stenger_convergence`, `stenger_convergence_real`) proved from first principles via Cauchy's area mean-value inequality and rectangular contour residue integration on the strip Hardy space `Approximation.IsStripHardyOne` (`PaperLib.NumericalAnalysis.Approximation.SincInterpolation.*`), coordinate-transformed Sinc convergence on `(a, b)` (`transformed_convergence`), the endpoint-zero-extended closed-interval repair on `[a, b]` (`transformed_convergence_closed`), closed-interval counterexamples (`transformed_convergence_logRatio_at_zero`, `transformed_convergence_closed_interval_counterexample`), and the singular witness $\sqrt{x(1 - x)}$ on `[0, 1]`.
  - **Section 2.3 & Appendix F.3 (SincKAN architecture)**: General KAN layers/chains (`KANLayer`, `KANChain`, `KANNetwork`), B-spline KAN edges (`BSplineKANEdge` on `BSpline.basis`), single- and multi-step Sinc activations (`singleSincActivation`, `multiSincActivation`), affine normalization (`affineNormalize`, `affineDenormalize`) mapping ordered grids into `[-1, 1]` and rescaling Stenger parameters (`transformed_convergence_normalized`), full SincKAN activation (`sincKANActivation`) with linear endpoint-skip subtraction (`sincKANActivation_stenger_approximation`, `SincKANEdge.exists_stenger_approximation`), `tanh` coordinate maps (`tanhCoordMap`, `tanhCoordInv`), `ContDiff ℝ k` smoothness proofs, and concrete `[2, 8, 1]` network realizations (`sampleSincKANNetwork`).
  - **Sections 3.1.1–3.1.2 & Appendices F, G, K**: Inverse-decay and exponential-decay step-size schedules (`inverseDecayStep`, `expDecayStep`), Sinc degree formula (`sincDegree`), baseline architectures (`MLPNetwork` on `NeuralNetwork.ANN`, `ModifiedMLP`, `ModifiedChebyKAN` on `Polynomial.Chebyshev.T`), exact Appendix G parameter-count verifications (`mlp10x100_paramCount_values`, `modifiedMLP10x100_paramCount_values`, `chebyKAN40x40_paramCount_values`, `sincKAN_table_paramCount_values`), and RMSE / relative $\ell^2$ metrics (`rmse`, `relativeL2`) bridged to `NumericalAnalysis.rootMeanSquareError` and `NumericalAnalysis.relativeL2Error`.
  - **Section 3.2.1 & Appendices A–B (Benchmarks)**: All 8 univariate function approximation benchmarks with smoothness / endpoint-singularity / jump-discontinuity proofs, and all 7 ODE/PDE benchmarks (boundary-layer ODE, perturbed BVP, singular nonlinear BVP with both global and `[0, 1]` one-sided boundary derivatives, viscous Burgers' equation with PINN zero-loss instantiation, time-dependent nonlinear transport, convection-diffusion with spatial period-2 periodicity, 2D boundary layer, and 2D Navier–Stokes Taylor–Green vortex with corrected pressure and an interior counterexample for the printed pressure formula).
- **Outside formal proof scope**: Empirical JAX/Adam neural network training runs, convergence/runtime tables (`Tables 1–9`), and plotted experimental figures (`Figures 1–9`) are not formally verified as stochastic optimization runs; the Lean modules formalize the exact mathematical definitions, approximation theorems, network architectures, parameter counts, PDE identities, and metrics underlying them.

## Source-to-Module Mapping

| Paper Section / Appendix | Formalized Content | Lean Module |
|:--- |:--- |:--- |
| Section 2.1 (Eq. (1), Eq. (2)) | PDE predicates, PINN loss, `NeuralNetwork.*` bridges, `IsMinOn` | `Papers.arxiv_2410_04096.PINNLoss` |
| Section 2.2 (Theorem 1, Theorem 2) | Strip Hardy space, Stenger convergence, `(a, b)`/`[a, b]` transforms, counterexamples, singular witness | `Papers.arxiv_2410_04096.SincConvergence` |
| Section 2.3 (Eq. (12), Eq. (14)) & Appendix F.3 | KAN, B-spline KAN, multi-$h$, affine normalization, linear-skip Stenger theorem, `SincKANNetwork` | `Papers.arxiv_2410_04096.SincKANArchitecture` |
| Sections 3.1.1–3.1.2, Appendices F, G, K | Step schedules, degree, MLP, Modified MLP, ChebyKAN, parameter counts, RMSE & relative $\ell^2$ | `Papers.arxiv_2410_04096.BaselinesAndMetrics` |
| Appendix A (Explicit expression of functions) | All 8 approximation benchmarks, smoothness, singularities, jump discontinuities | `Papers.arxiv_2410_04096.FunctionBenchmarks` |
| Section 3.2.1 (1D boundary-layer ODE) & Appendix B (Details of PDEs) | All 7 ODE/PDE exact solutions, boundary/initial/periodicity proofs, Taylor–Green counterexample | `Papers.arxiv_2410_04096.PDEBenchmarks` |
| Root Export | Public re-export of all paper modules | `Papers.arxiv_2410_04096` |
