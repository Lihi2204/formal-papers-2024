# Closed-form solutions of the nonlinear Schrödinger equation with arbitrary dispersion and potential

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Closed-form solutions of the nonlinear Schr\"odinger equation with arbitrary dispersion and potential*
- **Author(s)**: Andrei D. Polyanin, Nikolay A. Kudryashov
- **Copyright**: Copyright © 2024 Andrei D. Polyanin, Nikolay A. Kudryashov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.13713 (`arXiv:2411.13713v2`); arXiv nlin.SI (2024); preprint of *Chaos, Solitons & Fractals*, 2025, Vol. 191, 115822, doi: `10.1016/j.chaos.2024.115822`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All formalized definitions, reductions, exact closed-form solutions, and quadrature theorems are proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2411_13713`. The compiled source (`main.tex`, `arXiv:2411.13713v2`) investigates the general nonlinear Schrödinger equation
$$i u_t + [f(|u|) u]_{xx} + g(|u|) u = 0$$
with arbitrary dispersion `f` and potential `g`, transforming it to a coupled real PDE system via polar coordinates and deriving closed-form solutions via functional constraints, the splitting principle, generalized separation of variables, quadrature integration, and nonlinear wave superpositions. No external conjectures or custom axioms are introduced.

Quadrature solutions (`\eqref{eq08**}`, `\eqref{eq08*d}`, `\eqref{eq11}`--`\eqref{eq12}`, and Section 4 quadrature integration) are stated constructively using explicit antiderivative functions satisfying pointwise `HasDerivAt` relations rather than unbundled indefinite-integral notation, and all explicit closed-form examples (including both sign branches of Example 1 and degenerate sub-branches of Subcase 2.2) are formalized, with an explicit negative-dispersion non-vacuity check `constant_potential_solution_nonvacuity` for Example 1 (`\eqref{eq80}`--`\eqref{eq07xx}`).

## Module Structure

- [`Papers/arxiv_2411_13713.lean`](Papers/arxiv_2411_13713/) — root export module for the formalization.
- [`Defs.lean`](Papers/arxiv_2411_13713/Defs.lean) — Section 2 definitions (`IsGNLSESolutionOn`, `IsGNLSESolution`, `polarWave`, `HasPolarDerivDataOn`, `IsRealPDESystemSolutionOn`), equivalence between the complex GNLSE and the real PDE system, density conservation law `\eqref{eq04a}`, discrete/continuous symmetries `\eqref{eq01**}`, and traveling-wave ODE reduction.
- [`AppendixODE.lean`](Papers/arxiv_2411_13713/AppendixODE.lean) — Appendix quadrature method (`IsAutonomousSecondOrderODEOn`, `appendix_ode_quadrature_zero_psi`, `appendix_ode_quadrature`) for `h'' = \Phi(h) + \Psi(r)` (`h = \Theta(r)`) and its specialization `autonomous_nls_ode_quadrature` to `\eqref{eq08}` / `\eqref{eq08**}`.
- [`SpatialAmplitude.lean`](Papers/arxiv_2411_13713/SpatialAmplitude.lean) — Section 3.1 constant-amplitude phase classification and traveling waves (`\eqref{eq05ab}`, `\eqref{eq05abc}`, `\eqref{eq01*}`), and Section 3.2 Case 1 reductions, stationary solitons, degenerate linear `h` (`\eqref{eq70}`--`\eqref{eq53aa}`), quadrature solutions (`\eqref{eq08**}`, `\eqref{eq07}`), Example 1 (`\eqref{eq80}`--`\eqref{eq07xx}` with a non-vacuity witness), and inverse solutions (Examples 2--4, `\eqref{eq90}`--`\eqref{eq53}`).
- [`SplittingAndTimeAmplitude.lean`](Papers/arxiv_2411_13713/SplittingAndTimeAmplitude.lean) — Section 3.2 Case 2 splitting-principle reduction (`\eqref{eq33}`--`\eqref{eq35}`), parametric solutions for `A_1 \ne 0` (`\eqref{eq37}`) and `A_1 = 0` (`\eqref{eq40**}`), elementary time-coefficient branches (`\eqref{eq38}`--`\eqref{eq39}` and Subcase 2.2), Example 5 (`\eqref{eq39*}`), and Section 3.3 time-dependent amplitude solutions (`\eqref{eq09}`--`\eqref{eq12*}`, Example 6).
- [`WaveSuperposition.lean`](Papers/arxiv_2411_13713/WaveSuperposition.lean) — Section 4 nonlinear wave-superposition solutions (`\eqref{eq05*}`--`\eqref{eqq41}`), first integral `\eqref{eq20}`, autonomous quadrature solution, Remark 4 phase decompositions, and Remark 5 phase-gauge transformation (`IsPhaseShiftedGNLSESolutionOn`, `phase_gauge_transformation`, `phase_gauge_traveling_wave_reduction`).
