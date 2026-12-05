# Rings, shells, and arc structures around B[e] supergiants: I. Classical tools of non-linear hydrodynamics

Lean 4 formalization of Dieter H. Nickeler and Michaela Kraus, *Rings, shells, and arc structures around B[e] supergiants: I. Classical tools of non-linear hydrodynamics* (`arXiv:2401.08416v1`).

## Formalization Notes

None.

(Note: In Section 4 of `ms.tex` following `\eqref{blowup1}`, the pressureless remark writes $v_1 \propto 1/(t_0 - t)$; fixing the proportionality constant to satisfy $0 - v_1^2 = -(1/v_{00})\dot{v}_1$ with $v_{00} < 0$ yields $v_1(t) = -(|v_{00}|(t_0 - t))^{-1} = (|v_{00}|(t - t_0))^{-1}$, formalized in `Papers.arxiv_2401_08416.riccati_pressureless_blowup`.)

## Source & Attribution

- **Title**: *Rings, shells, and arc structures around B[e] supergiants: I. Classical tools of non-linear hydrodynamics*
- **Author(s)**: Dieter H. Nickeler, Michaela Kraus
- **Copyright**: Copyright © 2024 Dieter H. Nickeler, Michaela Kraus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08416 (`arXiv:2401.08416v1`); arXiv astro-ph.SR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, vector-calculus reductions, PDE/ODE derivations, tubular potential existence results, generalized Cole–Hopf transformations, asymptotic relaxation solutions, finite-time blow-up solutions, and joint non-vacuity witnesses across Sections 2–4 of `arXiv:2401.08416v1` (every claim is verified pointwise/locally under explicit $C^1$/$C^2$/nonvanishing hypotheses matching the classical calculations). Every theorem is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

See `## Formalization Notes` for minor typographical/normalization notes.

## Module Overview

- **[`Papers/arxiv_2401_08416.lean`](Papers/arxiv_2401_08416/)**: Top-level export module re-exporting all formalizations for `arXiv:2401.08416v1`.
- **[`Papers/arxiv_2401_08416/Incompressible3D.lean`](Papers/arxiv_2401_08416/Incompressible3D.lean)**:
  - **Sections 2.1–2.2** (`\eqref{mce}`–`\eqref{iee}`, eqs. (1)–(8)): Ideal mass continuity (`IsIdealMassContinuity`), ideal Euler momentum (`IsIdealEulerMomentum`), stationary incompressible orthogonality (`stationary_incompressible_mass_orthog`), the auxiliary streaming vector $\mathbf{w} = \sqrt{\rho}\,\mathbf{v}$ (`streamingVector`, `pointwiseDiv_streamingVector_eq_zero`), Bernoulli pressure (`bernoulliPressure`), the Lamb–Weber convection identity (`weber_convection_identity`), the 3D stationary Bernoulli–Euler equation (`stationary_incompressible_bernoulli_euler`), and a cylindrical rotating non-vacuity witness (`exists_nontrivial_stationary_bernoulli_euler`).
- **[`Papers/arxiv_2401_08416/PlanarGradShafranov.lean`](Papers/arxiv_2401_08416/PlanarGradShafranov.lean)**:
  - **Section 2.2.1** (`\label{sol2d}`, eqs. (9)–(22)): 2D stream-function lift and planar streaming vector (`planarLift`, `planarStreamVector`), solenoidality and density orthogonality (`pointwiseDiv_planarStreamVector`, `inner_planarStreamVector_grad_comp`), planar vorticity and Lamb–Weber identity (`vecCurl_planarStreamVector`, `cross_planarStreamVector_curl`), Grad–Shafranov reduction and linear density reduction (`planar_bernoulli_grad_expansion`, `gradShafranov_pdes_of_nonparallel`, `gradShafranov_bernoulli_and_pde`, `gradShafranov_linear_density_poisson`), Wirtinger Laplacian representation and general Poisson solution (`laplacian_eq_four_wirtinger`, `laplacian_norm_complex_eq_inv`, `wirtinger_general_solution_poisson`), quasi-Keplerian/Keplerian disk-ring flows (`keplerian_quasi_keplerian_flow`, `keplerian_limit_rho0_zero`), and a non-vacuity witness (`exists_nontrivial_gradShafranov_witness`).
- **[`Papers/arxiv_2401_08416/TubularPotentialAndBlowup.lean`](Papers/arxiv_2401_08416/TubularPotentialAndBlowup.lean)**:
  - **Section 2.2.2** (`\label{Sect:proof}`, eqs. (23)–(27)): Smooth radial cutoff (`tubularBump`, `contDiff_tubularBump`), Hornig–Fleischer tubular potential (`tubularPotential`, `hornig_fleischer_tubular_potential`), and local inverse-function construction along a $C^1$ equilibrium curve (`tubularChart`, `hornig_fleischer_curve_gradient_extension`, `exists_tubular_curve_potential_at`).
  - **Section 2.2.3** (eqs. (28)–(33)): Time-dependent incompressible streaming-vector Euler equation (`time_dependent_incompressible_euler`, `time_dependent_incompressible_euler_iff`), separable amplitude modulation ODE (`incompressible_separable_modulation_ode`), finite-time blow-up/decay and ODE uniqueness (`incompressible_modulation_blowup_solution`, `incompressible_modulation_ode_unique`), time-varying stellar mass modulation (`incompressible_modulation_with_gravity`, `incompressible_modulation_gravity_mass_evolution`), and joint non-vacuity witnesses (`exists_nontrivial_tubular_and_modulation_witness`).
- **[`Papers/arxiv_2401_08416/PotentialFlowsAndColeHopf.lean`](Papers/arxiv_2401_08416/PotentialFlowsAndColeHopf.lean)**:
  - **Section 3** (`\label{sect:potential}`, eqs. (34)–(41)): Irrotationality of 3D velocity potentials (`vecCurl_gradient_eq_zero`), barotropic stationary continuity (`barotropic_stationary_continuity_iff`), unsteady barotropic Bernoulli gradient identity (`unsteady_barotropic_bernoulli_gradient`), affinity continuity PDE (`affinity_continuity_pde_iff`), and nonlinear Schrödinger / convection-diffusion reductions (`nonlinear_schrodinger_and_convection_diffusion`).
  - **Section 3.1** (`\label{septidepwograv}`, eqs. (42)–(52)): Separable potential continuity (`separable_potential_continuity`), enthalpy gradient (`separable_enthalpy_gradient_eq`), finite-time blow-up profile and nonlinear elliptic PDE (`separable_potential_blowup_and_elliptic`), and stationary subcase (`separable_potential_stationary_subcase`).
  - **Section 3.2** (`\label{cht}`, eqs. (53)–(60)): Generalized Cole–Hopf identity (`generalized_cole_hopf_identity`), inverse ODE equivalence (`cole_hopf_inverse_ode_equivalence`), continuity diffusion PDE (`cole_hopf_continuity_diffusion`), and enthalpy quasilinear Poisson reduction (`cole_hopf_bernoulli_poisson`).
- **[`Papers/arxiv_2401_08416/PersistentWindPatterns.lean`](Papers/arxiv_2401_08416/PersistentWindPatterns.lean)**:
  - **Section 4** (`\label{sect:flow}`, eqs. (61)–(73)): Stationary 3D wind equilibrium (`IsStationaryWindEquilibrium`), separable continuity and Euler factorization (`wind_separable_continuity`, `wind_separable_euler_factorization`), harmonic pressure and irrotational mass flux (`wind_separable_harmonic_and_curl_free`, `harmonic_potential_mass_current`), temporal Riccati ODE (`wind_separable_riccati_ode`), pressureless blow-up (`riccati_pressureless_blowup`), `arcoth` calculus and constant-pressure $\coth$ relaxation (`arcoth`, `riccati_const_pressure_integral`, `riccati_const_pressure_coth_solution`), quadratic-pressure finite-time blow-up (`windBlowupCritTime`, `windBlowupAmplitude`, `riccati_quadratic_pressure_blowup`), and a joint 3D harmonic wind witness (`exists_nontrivial_separable_wind_relaxation`).
