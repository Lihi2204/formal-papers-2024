# Constrained Hamiltonian Dynamics for Electrons in Magnetic Fields (`arXiv:2404.18019v1`)

Lean 4 formalization of **Hiroyasu Koizumi**, *Constrained Hamiltonian dynamics for electrons in magnetic field and additional forces besides the Lorentz force acting on electrons* (`arXiv:2404.18019v1`, `Koizumi-Revised9-20.tex`).

## Formalization Notes

The notes below record mathematical formula discrepancies observed while formalizing the compiled
LaTeX source `Koizumi-Revised9-20.tex` of:

- Hiroyasu Koizumi, *"Constrained Hamiltonian dynamics for electrons in magnetic field and
  additional forces besides the Lorentz force acting on electrons"*,
  `arXiv:2404.18019v1` (`https://arxiv.org/abs/2404.18019`),
  DOI: `10.1088/1751-8121/ad8199` (*2024 J. Phys. A: Math. Theor*).

Each item below cites the exact compiled location in `arXiv:2404.18019v1`, states the repaired
formulation proved under standard Lean axioms, and references a compiling counterexample in
`namespace Papers.arxiv_2404_18019` satisfying the standing assumptions of the paper.

---

### 1. Eq. (7) (`Koizumi-Revised9-20.tex` lines 203–210) vs. Eqs. (18), (21), and Appendix A, Eq. (A.2): Factor-of-$N$ Normalization in the Many-Body Berry Connection

- **Compiled statements (`Koizumi-Revised9-20.tex` lines 203–210, 339–357, 1106–1115)**:
  1. Eq. (7) defines the many-body Berry connection by
     $$\mathbf{A}^{\rm MB}_{\Psi}(\mathbf{r}, t) =
     \frac{\mathrm{Re}\left\{\int d\sigma_1\, d\mathbf{x}_2 \cdots d\mathbf{x}_N\,
     \Psi^{\ast}(\mathbf{r}, \sigma_1, \dots, \mathbf{x}_N, t)(-i\hbar\nabla)
     \Psi(\mathbf{r}, \sigma_1, \dots, \mathbf{x}_N, t)\right\}}{\hbar\,\rho(\mathbf{r}, t)},$$
     where Appendix A, Eq. (A.2) (line 1111) defines the $N$-electron number density with an
     explicit prefactor of $N$:
     $$\rho(\mathbf{r}, t) = N \int d\sigma_1\, d\mathbf{x}_2 \cdots d\mathbf{x}_N\,
     \Psi_0^{\ast}(\mathbf{r}, \sigma_1, \mathbf{x}_2, \dots, \mathbf{x}_N, t)
     \Psi_0(\mathbf{r}, \sigma_1, \mathbf{x}_2, \dots, \mathbf{x}_N, t).$$
  2. For the phase-twisted wave function
     $\Psi(\mathbf{x}_1, \dots, \mathbf{x}_N, t) = \Psi_0(\mathbf{x}_1, \dots, \mathbf{x}_N, t)
     \exp\bigl(-\frac{i}{2}\sum_{j=1}^N \chi(\mathbf{r}_j, t)\bigr)$ (Eq. (21)),
     Eqs. (18) and (22) identify
     $\mathbf{A}^{\rm MB}_{\Psi}(\mathbf{r}, t) = -\frac{1}{2}\nabla\chi(\mathbf{r}, t)$
     so that $\mathbf{v} = \frac{e}{m_e}\mathbf{A} + \frac{\hbar}{m_e}\mathbf{A}^{\rm MB}_{\Psi}
     = \frac{e}{m_e}\bigl(\mathbf{A} - \frac{\hbar}{2e}\nabla\chi\bigr)$.
- **Note**: Because the integral in the numerator of Eq. (7) integrates over
  a single particle coordinate marginal without the prefactor $N$, whereas $\rho(\mathbf{r}, t)$
  in Appendix A, Eq. (A.2) is the $N$-electron number density carrying the prefactor $N$
  (so $\int \rho(\mathbf{r}, t)\,d^3\mathbf{r} = N$), evaluating Eq. (7) directly on
  $\Psi = \Psi_0 \exp\bigl(-\frac{i}{2}\sum_{j=1}^N \chi(\mathbf{r}_j, t)\bigr)$ yields
  $$\mathbf{A}^{\rm MB}_{\Psi}(\mathbf{r}, t) = -\frac{1}{2N}\nabla\chi(\mathbf{r}, t)$$
  rather than $-\frac{1}{2}\nabla\chi(\mathbf{r}, t)$ whenever $N \ge 2$ and $\nabla\chi \ne 0$.
  (Equivalently, Eq. (7) gives $-\frac{1}{2}\nabla\chi$ only if the denominator uses
  the single-particle marginal density $\rho_1 = \rho / N$ or if the numerator carries the
  particle-count factor $N$.)
- **Counterexample**: `exists_two_electron_berry_normalization_counterexample`
  (`Papers/arxiv_2404_18019/ManyBody.lean`) constructs a non-degenerate $N = 2$ spinless
  wave function $\Psi_0(\mathbf{r}_1, \mathbf{r}_2) = \exp(-(\|\mathbf{r}_1\|^2 + \|\mathbf{r}_2\|^2))$
  on $\mathbb{R}^3 \times \mathbb{R}^3$ with linear phase $\chi(\mathbf{r}) = r_0$ and $\hbar = 1$,
  proving that $\rho_{\Psi}(\mathbf{0}) > 0$ while
  $\mathbf{A}^{\rm MB}_{\Psi}(\mathbf{0}) = -\frac{1}{4}\nabla\chi(\mathbf{0}) \ne
  -\frac{1}{2}\nabla\chi(\mathbf{0})$.
- **Formalization**: `manyBodyBerryConnection_twisted_eq` (`Papers/arxiv_2404_18019/ManyBody.lean`)
  proves the exact relation $\mathbf{A}^{\rm MB}_{\Psi}(\mathbf{r}, t) =
  -\frac{1}{2N}\nabla\chi(\mathbf{r}, t)$ for all $N \ge 1$, and
  `repaired_berry_velocity_relation` proves the restored velocity decomposition
  $$\mathbf{v} = \frac{e}{m_e}\mathbf{A} + \frac{N\hbar}{m_e}\mathbf{A}^{\rm MB}_{\Psi}
  = \frac{e}{m_e}\left(\mathbf{A} - \frac{\hbar}{2e}\nabla\chi\right).$$

## Source & Attribution

- **Title**: *Constrained Hamiltonian dynamics for electrons in magnetic field and additional forces besides the Lorentz force acting on electrons*
- **Author(s)**: Hiroyasu Koizumi (Division of Quantum Condensed Matter Physics, Center for Computational Sciences, University of Tsukuba)
- **Copyright**: Copyright © 2024 Hiroyasu Koizumi (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2404.18019](https://arxiv.org/abs/2404.18019) (`arXiv:2404.18019v1`); DOI: [https://doi.org/10.1088/1751-8121/ad8199](https://doi.org/10.1088/1751-8121/ad8199); 2024 J. Phys. A: Math. Theor
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2404_18019.lean`, `Papers/arxiv_2404_18019/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, identities, PDE reductions, discrete Hodge uniqueness theorems, many-body integral formulas, and counterexamples are proved unconditionally in **Lean under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using no external megatheorems and no unproven conjecture assumptions.

- **Section 2.1–2.2 — Flattened 3D Lattice Euler Relation & Discrete Hodge Uniqueness (`LatticeHodge.lean`)**:
  - Exact cell/edge/plaquette counts and flattened Euler formula $N_b = N_p + N_v - 1$ (Eq. (23)) for arbitrary $L_x \times L_y \times L_z$ 3D cuboid lattices with $L_x L_y L_z$ faces removed, including explicit verification for the two paper lattices (`(2, 2, 1)` with $(N_v, N_b, N_p) = (18, 33, 16)$ in Fig. 1, and `(2, 2, 2)` with $(N_v, N_b, N_p) = (27, 54, 28)$ in Fig. 2), as well as general finite connected simple graphs.
  - Orthogonal Hodge / Kirchhoff decomposition $\mathbb{R}^{E(G)} = \ker B \oplus^\perp \mathrm{im}\, B^*$ of the edge space of a finite connected simple graph into the $N_p$-dimensional cycle space and the $(N_v - 1)$-dimensional cut/gradient space, proving existence and uniqueness of the discrete phase gradient $\delta\chi$ from the $N_p$ single-valuedness loop constraints and $N_v - 1$ independent vertex charge-conservation constraints.
- **Sections 1, 2.2–2.3, 3.1–3.2 — Generalized Hamiltonian Velocity Field, Gauge Invariance & Newton Equations (`Dynamics.lean`)**:
  - Electromagnetic potentials (Eq. (3)), Lorentz force (Eq. (1)), quantum velocity field $\mathbf{v} = \frac{e}{m_e}(\mathbf{A} - \frac{\hbar}{2e}\nabla\chi)$ (Eq. (22)), and chemical potential $\mu = e(\varphi + \frac{\hbar}{2e}\partial_t\chi)$ (Eq. (26)), together with exact $U(1)$ gauge invariance of both $\mathbf{v}$ and $\mu$.
  - Convective acceleration expansion (Eq. (24)), generalized Newton equations before and after chemical-potential substitution (Eqs. (25) and (27)) retaining singular curl/time-commutator terms for multi-valued $\chi$, and exact reductions to single-valued $\chi$ (Eq. (29)), classical single-electron Lorentz dynamics (Eq. (28)), and steady-state Ohmic relaxation drift (Eq. (30)).
- **Section 3.3 — Superconductivity Vortex Equation, Azimuthal Winding & Force Balances (`Superconductivity.lean`)**:
  - London–Abrikosov double-curl and Laplacian magnetic field equations (Eqs. (33)–(37)).
  - Azimuthal vortex phase $\chi(x, y, z) = \mathrm{arctan2}(y, x)$ (Eqs. (20) and (38)): pointwise curl-freeness off the $z$-axis and unit winding number $\frac{1}{2\pi}\oint_{C_R} \nabla\chi \cdot d\mathbf{r} = 1$ around circles of radius $R > 0$.
  - Exact force balances at a planar superconducting–normal interface (Eqs. (39)–(42), Fig. 4) and in the equatorial plane of a rigidly rotating spherical superconductor generating the London magnetic field $\mathbf{B} = \frac{2m_e}{e}\boldsymbol{\omega}$ (Eqs. (43)–(49), Fig. 5).
  - Faraday electromotive force and closed-loop circulation balance between magnetic vector potential decay and phase-gradient winding dynamics (Eq. (4), Eqs. (50)–(54)).
- **Appendix A & Eq. (7) — Many-Body Density, Probability Current & Berry Connection (`ManyBody.lean`)**:
  - Bochner-integral derivations for $N$-electron wave functions $\Psi = \Psi_0 \exp(-\frac{i}{2}\sum_{k=1}^N \chi(\mathbf{r}_k, t))$ (Eq. (21)): invariance of the one-particle number density $\rho(\mathbf{r}, t)$ (Appendix A, Eq. (A.2)), probability current density $\mathbf{j}(\mathbf{r}, t) = -\frac{\hbar}{2m_e}\rho(\mathbf{r}, t)\nabla\chi(\mathbf{r}, t)$ (Appendix A, unnumbered display equation following Eq. (A.3)), and expectation velocity field $\mathbf{v}(\mathbf{r}, t) = -\frac{\hbar}{2m_e}\nabla\chi(\mathbf{r}, t)$ (Appendix A, final unnumbered display equation).
  - Exact evaluation $\mathbf{A}_\Psi^{\mathrm{MB}}(\mathbf{r}, t) = -\frac{1}{2N}\nabla\chi(\mathbf{r}, t)$ of Eq. (7), concrete $N = 2$ Gaussian witness demonstrating the factor-of-$N$ normalization discrepancy against Eq. (18), and repaired velocity identity.

## Section-to-Module Mapping

| Paper Section (`arXiv:2404.18019v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Entrypoint export | `Papers/arxiv_2404_18019.lean` | Re-exports all four submodules below |
| §2.1–2.2 Flattened 3D lattice Euler relation & uniqueness of discrete $\nabla\chi$ (Eq. (23), Figs. 1–2) | `Papers/arxiv_2404_18019/LatticeHodge.lean` | `cuboidLatticeVertices`, `cuboidLatticeEdges`, `flattenedCuboidPlaquettes`, `flattenedCuboid_euler_eq`, `connected_edge_count_eq`, `graphCycleSpace`, `graphCutSpace`, `isCompl_graphCycleSpace_graphCutSpace`, `existsUnique_discrete_phase_grad` |
| §1, §2.2–2.3, §3.1–3.2 Velocity field, gauge invariance, generalized Newton equation & classical/Ohmic reductions (Eqs. (1), (3), (22), (24)–(30)) | `Papers/arxiv_2404_18019/Dynamics.lean` | `lorentzForce`, `quantumVelocityField`, `chemicalPotential`, `quantumVelocityField_gauge_invariant`, `chemicalPotential_gauge_invariant`, `convectiveDerivative_quantumVelocityField_eq`, `generalized_newton_before_chem_pot`, `generalized_newton_eq`, `single_valued_chi_newton_eq`, `classical_single_electron_newton_eq`, `steady_wire_drift_velocity` |
| §3.3 London–Abrikosov equation, azimuthal vortex winding, S–N interface & London moment force balances, Faraday circulation (Eqs. (4), (20), (33)–(54)) | `Papers/arxiv_2404_18019/Superconductivity.lean` | `curl_curl_magneticField_london_vortex`, `laplacian_magneticField_abrikosov`, `azimuthalPhase`, `gradient_azimuthalPhase`, `vecCurl_gradient_azimuthalPhase_eq_zero`, `windingNumber_azimuthalPhase_circle`, `snInterface_force_balance`, `london_magnetic_field`, `rotating_superconductor_force_balance`, `faraday_loop_circulation_balance` |
| Appendix A & §1 (Eq. (7)) Many-body density, probability current, velocity field & Berry connection | `Papers/arxiv_2404_18019/ManyBody.lean` | `manyBodyNumberDensity`, `manyBodyNumberDensity_twisted_eq`, `singleParticleProbCurrentDensity_twisted_eq`, `manyBodyVelocityField_twisted_eq`, `manyBodyBerryConnection_twisted_eq`, `exists_two_electron_berry_normalization_counterexample`, `repaired_berry_velocity_relation` |

See `## Formalization Notes` for formalization notes on `arXiv:2404.18019v1`.
