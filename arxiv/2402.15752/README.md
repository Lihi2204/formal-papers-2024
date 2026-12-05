# A phase-field-based lattice Boltzmann method for two-phase flows with the interfacial mass/heat transfer (`arXiv:2402.15752v1`)

## Formalization Notes

1. **Extraneous $\delta t$ factor in the local phase-field gradient norm formula (`document.tex`, Section 3.3, line 354)**:
   - **Compiled claim**: In Section 3.3 (`document.tex`, lines 348–354), the local scheme for the phase-field gradient norm is written $|\nabla \phi| = (-|C| - B)/D$ with $D = -\tau_f \delta t c_s^2$, $C = \sum_i \mathbf{c}_i f_i - \phi \mathbf{u} + \frac{\delta t}{2}\partial_t(\phi \mathbf{u})$, and $B = 4 M \delta t \phi(1-\phi)/W$, where $M = \delta t(\tau_f - \frac{1}{2})c_s^2$ (Section 3.1, line 234).
   - **Note**: Because $M = \delta t(\tau_f - \frac{1}{2})c_s^2$ already absorbs one factor of $\delta t$, the first-order phase-field moment identity $C = [-\tau_f \delta t c_s^2 + \frac{4 M \phi(1-\phi)/W}{|\nabla\phi|}]\nabla\phi$ gives $B = 4 M \phi(1-\phi)/W$ without an additional $\delta t$ multiplier. Multiplying $B$ by $\delta t$ produces $(-|C| - \delta t B)/D = |\nabla\phi| + \frac{(\delta t - 1) B}{-D} \neq |\nabla\phi|$ whenever $\delta t \neq 1$ and $\phi \in (0, 1)$.
   - **Formalized counterexample & repair**: In [`Papers/arxiv_2402_15752/TwoScalarLBM.lean`](Papers/arxiv_2402_15752/TwoScalarLBM.lean), `paperLocalGradPhiNorm` records the printed formula and `paperLocalGradPhiNorm_counterexample_d2q9` exhibits a `D2Q9` distribution at $\delta t = 2$, $\tau_f = 1$, $W = 1$, $\phi = 1/2$, and unit gradient $\nabla\phi \neq 0$ for which `paperLocalGradPhiNorm ≠ ‖∇φ‖`. The dimensionally consistent definitions `localGradPhiNorm` and `localGradPhi` use $B = 4 M \phi(1-\phi)/W$ and are proved exact for every $\delta t \neq 0$ in `localGradPhi_exact`.

## Source & Attribution

- **Title**: *A phase-field-based lattice Boltzmann method for two-phase flows with the interfacial mass/heat transfer*
- **Author(s)**: Baihui Chen, Chengjie Zhan, Zhenhua Chai, Baochang Shi
- **Copyright**: Copyright © 2024 Baihui Chen, Chengjie Zhan, Zhenhua Chai, Baochang Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15752 (`arXiv:2402.15752v1`); arXiv physics.flu-dyn (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization verifies the analytical derivations and mathematical identities of `arXiv:2402.15752v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), built on top of `PaperLib.NumericalAnalysis.FiniteVolume.DiscreteVelocityLattice` (which provides isotropic discrete velocity quadrature lattices in `EuclideanSpace ℝ (Fin d)` together with standard `D1Q3`, `D2Q9`, and `D3Q15` instantiations).

The formalization covers the analytical PDE formulations, lattice Boltzmann equilibrium and auxiliary source constructions, moment identities, local gradient schemes, the multiscale Chapman–Enskog recovery derivation, and exact analytical steady-state/limiting benchmarks of the paper. GPU-CUDA numerical simulation plots in Section 4 are empirical computational experiments rather than mathematical theorems and are outside the theorem scope.

## Module Map

- [`Papers/arxiv_2402_15752.lean`](Papers/arxiv_2402_15752/): Root umbrella exporting all six formalization modules.
- [`GoverningEquations.lean`](Papers/arxiv_2402_15752/GoverningEquations.lean): Section 2.1–2.2 coupled PDEs (conservative Allen–Cahn phase field, hyperbolic tangent equilibrium profile calculus, incompressible two-phase Navier–Stokes constitutive laws) and Section 4.3 exponential concentration-dependent viscosity law.
- [`TransportEquations.lean`](Papers/arxiv_2402_15752/TransportEquations.lean): Section 2.3–2.4 bulk convection-diffusion and heat transport, interfacial flux/Henry jump conditions, 1D phase-averaging reduction, two-scalar mass/heat transfer equations with species-sum conservation, and consistent one-scalar reduction.
- [`PhaseFlowOneScalarLBM.lean`](Papers/arxiv_2402_15752/PhaseFlowOneScalarLBM.lean): Sections 3.1, 3.2, and 3.4 lattice Boltzmann models, velocity moments, and transport coefficients for the phase field, incompressible flow field, and consistent one-scalar equation.
- [`TwoScalarLBM.lean`](Papers/arxiv_2402_15752/TwoScalarLBM.lean): Section 3.3 single-relaxation-time lattice Boltzmann model for the two-scalar equations, velocity moments of $h_{k,i}^{\mathrm{eq}}$, $H_{k,i}$, and $\widetilde{H}_{k,i}$, coupled macroscopic concentration recovery and closed-form solution, local gradient formulas (including the `D2Q9` counterexample to the printed $\delta t$ factor in line 354), and second-order isotropic central gradient and Laplacian operators.
- [`ChapmanEnskogAnalysis.lean`](Papers/arxiv_2402_15752/ChapmanEnskogAnalysis.lean): Appendix A multiscale Chapman–Enskog analysis recovering the two-scalar governing equations at $O(\epsilon) + O(\epsilon^2)$ with diffusivity $D_k = \delta t(\tau_{h_k} - 1/2)c_s^2$, together with exactness of the local concentration gradient schemes.
- [`AnalyticalBenchmarks.lean`](Papers/arxiv_2402_15752/AnalyticalBenchmarks.lean): Section 4 analytical benchmarks, including pseudo-single-phase collapse ($D_1 = D_2 = D$, $K_{\mathrm{eq}} = 1$), flat equilibrium steady-state annihilation, and equilibrium geometric-mean viscosity.
