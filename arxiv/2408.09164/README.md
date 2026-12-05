# Formalization of Kumar, Sanderse, Rosen Esquivel, and Henkes (`arXiv:2408.09164v1`)

## Formalization Notes

1. **Missing liquid-phase density derivative in equation (32)**
   - **Location**: `paper/sections/reduced_vle.tex:100`
     (`Section 3.2`, equation (32) of `arXiv:2408.09164v1`).
   - **Printed statement**:
     $$\left(\frac{\partial \psi}{\partial \rho}\right)_T =
       \left(\frac{\partial \psi_g}{\partial \rho}\right)_T$$
     for the two-phase reduced VLE function $\psi(\rho, T) = \psi_g(\rho, T) + \psi_l(\rho, T)$,
     where $\psi_g(\rho, T) = \frac{\rho_l(T) - \rho}{\rho_l(T) - \rho_g(T)} \rho_g(T) e_g(T)$
     and $\psi_l(\rho, T) = \frac{\rho - \rho_g(T)}{\rho_l(T) - \rho_g(T)} \rho_l(T) e_l(T)$.
   - **Note**: Because $\psi_l(\rho, T)$ depends linearly on $\rho$ with coefficient
     $\rho_l(T) e_l(T) / (\rho_l(T) - \rho_g(T))$, differentiating $\psi = \psi_g + \psi_l$ with
     respect to $\rho$ at constant $T$ produces both terms:
     $$\left(\frac{\partial \psi}{\partial \rho}\right)_T =
       \left(\frac{\partial \psi_g}{\partial \rho}\right)_T +
       \left(\frac{\partial \psi_l}{\partial \rho}\right)_T =
       \frac{\rho_l(T) e_l(T) - \rho_g(T) e_g(T)}{\rho_l(T) - \rho_g(T)}.$$
   - **Counterexample and formalization**: Formalized in
     `Papers/arxiv_2408_09164/ReducedVLE.lean`:
     - `Papers.arxiv_2408_09164.erratum_eq32_printed_partial_rho_ne` constructs a concrete
       non-degenerate two-phase saturation state $(\rho_g, \rho_l, e_g, e_l) = (100, 800, 400, 200)$
       with $\rho_g < \rho_l$ where the exact derivative `twoPhaseDψDρ` differs from the printed
       `twoPhaseDψgDρ`.
     - `Papers.arxiv_2408_09164.hasDerivAt_reducedVLETwoPhaseEnergy_rho`,
       `hasDerivAt_reducedVLEEnergy_rho_of_twoPhase`, and `twoPhaseDψDρ_eq` prove the repaired
       identity.
   - **Impact note**: Equation (32) is only written symbolically in Section 3.2; the numerical
     simulations in Section 5 compute $(\partial \psi / \partial \rho)_T$ by automatic
     differentiation of $\psi$ (Section 4.2, Remark 2), which includes both terms.

## Source & Attribution

- **Title**: *A new temperature evolution equation that enforces thermodynamic vapour-liquid equilibrium in multiphase flows -- application to CO2 modeling*
- **Author(s)**: Pardeep Kumar, Benjamin Sanderse, Patricio I. Rosen Esquivel, R. A. W. M. Henkes
- **Copyright**: Copyright © 2024 Pardeep Kumar, Benjamin Sanderse, Patricio I. Rosen Esquivel, R. A. W. M. Henkes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.09164 (`arXiv:2408.09164v1`); arXiv physics.flu-dyn (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, derivations, algebraic reductions,
ordinary differential equation equivalences, forward Euler truncation and postprocessed
energy-drift bounds, and HLLC finite-volume identities in `arXiv:2408.09164v1`
(the source archive) under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), reusing canonical shared definitions from `Mathlib`,
`Thermodynamics.{entropy, pressure, internalEnergy, enthalpy, gibbsEnergy}`
(`PaperLib.Analysis.Thermodynamics.Basic`), `PipeFlow.specificEnthalpy`
(`PaperLib.Analysis.PipeFlow.Enthalpy`), `forwardEulerStep`
(`PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`), and
`NumericalAnalysis.FiniteVolume.{hllcFlux, hllcStarFlux}`
(`PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver`).

Empirical CPU-time benchmarks, CFD grid-refinement runs, and numerical Span-Wagner EOS tables in
Section 5 and Appendix A are outside the formal deductive scope; the analytical error metrics,
CFL criterion, local $O(\Delta t^2)$ forward Euler truncation bound, Lipschitz EOS propagation
into postprocessed total energy, and $O(\Delta t)$ cumulative energy-drift theorem are
formalized rigorously.

## Module Map

- `Papers/arxiv_2408_09164.lean` — Root umbrella importing the four paper modules.
- `Papers/arxiv_2408_09164/GoverningEquations.lean` — 1D Homogeneous Equilibrium Model (HEM)
  conserved state/flux equivalence, two-phase mixture energy decomposition, semi-discrete finite
  volume flux operator, tank heat/mass discharge equations, derivative-defined Helmholtz
  thermodynamic potentials bridged to `PaperLib.Analysis.Thermodynamics.Basic` and
  `PipeFlow.specificEnthalpy`, and single-phase / two-phase UV-flash equilibrium predicates
  (Section 2).
- `Papers/arxiv_2408_09164/ReducedVLE.lean` — Elimination of vapour volume fraction, equivalence
  between both single-phase equilibrium and the four-equation UV-flash system and the unified
  reduced VLE equation (including Helmholtz instantiation), partial derivatives of $\psi$ lifted
  to the open phase regimes (with counterexample and adjusted formulation for eq. 32 in `## Formalization Notes`), and
  chain-rule derivation and converse invariant preservation for the temperature evolution ODE
  (Sections 3.1–3.3).
- `Papers/arxiv_2408_09164/CoupledSystems.lean` — Coupled tank and pipeline temperature ODE
  systems (wired to `tankHeatTransfer` and `tankMassFlowRate`), kinetic and internal energy
  differentiation identities, postprocessed total energy closure, and time-continuous equivalence
  with the conservative energy balance (Section 3.4).
- `Papers/arxiv_2408_09164/TimeIntegrationAndHLLC.lean` — DAE algebraic constraint counts,
  half-explicit and explicit forward Euler updates via canonical `forwardEulerStep`, Taylor
  $O(\Delta t^2)$ local error bound, Lipschitz EOS propagation into `pipePostprocessedTotalEnergy`,
  end-to-end $O(\Delta t)$ cumulative energy-drift theorem, phase switching, CFL time-step bound,
  HLLC approximate Riemann solver and $N$-cell finite-volume pipe RHS, and joint non-degenerate
  two-phase $\mathrm{CO_2}$ domain witness on non-constant potentials (Sections 4–5 and Appendix B).
- `## Formalization Notes` — Statement discrepancy note and compiling counterexample
  for equation (32).
