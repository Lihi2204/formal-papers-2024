# Dynamics of Systems with Varying Number of Particles: From Liouville Equations to General Master Equations for Open Systems

Formalization in Lean 4 of Mauricio J. del Razo and Luigi Delle Site, *"Dynamics of systems with varying number of particles: from Liouville equations to general master equations for open systems"*, `arXiv:2403.14517v1`, *SciPost Phys.* 18, 001 (2025), DOI: `10.21468/SciPostPhys.18.1.001`.

## Formalization Notes

The notes below record typographical discrepancies identified during the Lean 4 formalization of Mauricio J. del Razo and Luigi Delle Site, *"Dynamics of systems with varying number of particles: from Liouville equations to general master equations for open systems"*, `arXiv:2403.14517v1` (`dynamics_open_systems.tex`).

### 1. Sign of the Liouville Operator in Section III.A (Eq. (10)) and Section V

- **Source location (`arXiv:2403.14517v1`)**: `dynamics_open_systems.tex`, Section III.A, Eq. (10) (line 216), and Section V, Eqs. (47)–(48) (lines 532 and 538).
- **Note**: In the Liouville operator definition (Section III.A, Eq. (11), line 219), the authors define the Liouville operator with the same sign as the canonical Poisson bracket:
  $$\Lambda_N F_N = \{F_N, H_N\} = \sum_{i=1}^N \left(\frac{\mathbf{p}_i}{M} \cdot \nabla_{\mathbf{q}_i} F_N + \mathbf{F}_i \cdot \nabla_{\mathbf{p}_i} F_N\right).$$
  Along Hamiltonian trajectories $\dot{\mathbf{q}}_i = \mathbf{p}_i / M$, $\dot{\mathbf{p}}_i = \mathbf{F}_i$, conservation of probability density $\frac{d}{dt} F_N(t, \mathbf{q}(t), \mathbf{p}(t)) = 0$ yields $\partial_t F_N + \{F_N, H_N\} = 0$, i.e., $\partial_t F_N = -\Lambda_N F_N$. The closed-universe Liouville equation (Section III.A, Eq. (10), line 216) instead writes $\partial_t F_N = \Lambda_N F_N$ without the minus sign, and Section V (lines 532 and 538) correspondingly substitutes $\mathcal{A}_n f_n \to \Lambda_n f_n$ instead of $\mathcal{A}_n f_n \to -\Lambda_n f_n$ in $\partial_t f_n - \mathcal{A}_n f_n = \mathcal{Q}_n f$.
- **Lean counterexample & amended statement**: Formalized in `Papers/arxiv_2403_14517/LiouvillePhaseSpace.lean`:
  - `Papers.arxiv_2403_14517.liouville_trajectory_conservation` proves $\frac{d}{dt} F(t, \mathbf{x}(t)) = 0 \iff \partial_t F = -\Lambda_n F$.
  - `Papers.arxiv_2403_14517.liuovu_sign_counterexample` evaluates the traveling Gaussian density $F_1(t, \mathbf{q}, \mathbf{p}) = \exp(-\|\mathbf{q} - t\mathbf{p}\|^2 - \|\mathbf{p}\|^2)$ for a free unit-mass particle in $\mathbb{R}^3$ at $t = 0$, $\mathbf{q}_0 = (1, 0, 0)$, $\mathbf{p}_0 = (1, 0, 0)$, establishing $\partial_t F_1(0, \mathbf{x}_0) = 2e^{-2} = -(\Lambda_1 F_1)(0, \mathbf{x}_0) \neq (\Lambda_1 F_1)(0, \mathbf{x}_0)$.

### 2. Missing Inverse Mass Factor $1/M$ in Surface Boundary Flux (Section III.A, Eq. (19))

- **Source location (`arXiv:2403.14517v1`)**: `dynamics_open_systems.tex`, Section III.A, Eq. (19) (line 286).
- **Note**: In the spatial divergence term of the open-subsystem Liouville equation (Section III.A, Eq. (16), line 270; Section V, Eq. (42), line 495), particles cross the boundary $\partial S$ with velocity $\mathbf{v}_i = \mathbf{p}_i / M$, giving spatial flux $\nabla_{\mathbf{q}_i} \cdot ((\mathbf{p}_i / M) f_n)$. Applying the divergence theorem over $S$ produces the outward surface flux $\frac{1}{M} (\mathbf{p}_i \cdot \mathbf{n})$. The boundary-flux definition (Section III.A, Eq. (19), line 286) writes $(\mathbf{p}_i \cdot \mathbf{n})$ without the $1/M$ factor (which holds only in units where $M = 1$).
- **Lean counterexample & amended statement**: Formalized in `Papers/arxiv_2403_14517/OpenSubsystemLiouville.lean`:
  - `Papers.arxiv_2403_14517.gaussGreen_velocity_flux_eq` proves the Gauss--Green identity with the $1/M$ velocity factor on any `MeasureTheory.GaussGreenBundle d`.
  - `Papers.arxiv_2403_14517.boundaryCondition_mass_counterexample` evaluates the radial momentum field $\mathbf{p}(\mathbf{q}) = \mathbf{q}$ for particle mass $M = 2$ on the unit ball $B(0, 1) \subset \mathbb{R}^3$ (`MeasureTheory.ballGaussGreenBundle3 0 1`), showing that the volume divergence integral equals $\frac{1}{2} \int_{\partial B(0,1)} \langle \mathbf{p}, \mathbf{n} \rangle\,d\sigma$ and differs from $1 \cdot \int_{\partial B(0,1)} \langle \mathbf{p}, \mathbf{n} \rangle\,d\sigma$.

### 3. Dummy Integration Variable Typo in Grand Canonical Flux Balance (Section III.B, Eq. (21))

- **Source location (`arXiv:2403.14517v1`)**: `dynamics_open_systems.tex`, Section III.B, Eq. (21) (line 316).
- **Note**: In the Grand Canonical flux-balance condition (Section III.B, Eq. (21), line 316), the integral over the $m$-particle reservoir-exchange state $\mathbf{Y}^m$ is written with differential $d\mathbf{X}^m$ instead of $d\mathbf{Y}^m$ (compare the Bergmann–Lebowitz equation, Section III.B, Eq. (20) on line 306, which correctly integrates over $d\mathbf{Y}^m$).
- **Formalized statement**: Formalized in `Papers/arxiv_2403_14517/BergmannLebowitz.lean` via `Papers.arxiv_2403_14517.SatisfiesBLFluxBalance` and `Papers.arxiv_2403_14517.grandCanonical_stationary_bergmannLebowitz`, integrating over $\mathbf{Y}^m$ (`∂(Measure.pi fun _ : Fin m ↦ volume)`).

## Source & Attribution

- **Title**: *Dynamics of systems with varying number of particles: from Liouville equations to general master equations for open systems*
- **Author(s)**: Mauricio J. del Razo, Luigi Delle Site
- **Copyright**: Copyright © 2024 Mauricio J. del Razo, Luigi Delle Site (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14517 (`arXiv:2403.14517v1`); DOI: https://doi.org/10.21468/SciPostPhys.18.1.001; SciPost Phys. 18, 001 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, identities, conservation laws, stationary equilibrium theorems, model unification theorems, and counterexamples in Formalization Notes from Sections II–VI of `arXiv:2403.14517v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `MeasureTheory.Measure.pi`, `MeasureTheory.GaussGreenBundle`). Formal divergence-to-boundary and Fubini exchange steps are stated explicitly with standard differentiability and integrability hypotheses rather than formalizing weak-solution PDE existence theory.

## Section-to-Module Mapping

| Paper Section | Source References (`dynamics_open_systems.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section II (`General master equation`) | Section II, Eq. (2) (uncoupled FPE), Eq. (3) (grand normalization), Eqs. (4)–(5) (general master equation), Eq. (6) (probability conservation) | `Papers.arxiv_2403_14517.GeneralMasterEquation` | `GrandDensity`, `IsPermSymmetric`, `IsGrandNormalized`, `SatisfiesGeneralMasterEq`, `satisfiesGeneralMasterEq_punit_iff_ctmc`, `IsColumnProbConserving`, `totalProb_deriv_eq_zero` |
| Section III.A (`Closed universe Liouville`) | Section III.A, Eqs. (7)–(8), (10)–(13) (Hamiltonian, Poisson bracket, Liouville equation) | `Papers.arxiv_2403_14517.LiouvillePhaseSpace` | `PhasePoint`, `PhaseN`, `poissonBracket`, `hamiltonian`, `liouvilleOp`, `poissonBracket_hamiltonian_eq_liouvilleOp`, `liouville_trajectory_conservation`, `liuovu_sign_counterexample` |
| Section III.A (`Open subsystem & boundary flux`) | Section III.A, Eqs. (14)–(19) (open-subsystem marginals, normalization hierarchy, mean-field force, boundary flux) | `Papers.arxiv_2403_14517.OpenSubsystemLiouville` | `openMarginal`, `normalization_hierarchy_eq_one`, `meanFieldForce`, `meanFieldTerm`, `boundaryFluxTerm`, `gaussGreen_velocity_flux_eq`, `boundaryCondition_mass_counterexample` |
| Section III.B (`Bergmann–Lebowitz model`) | Section III.B, Eq. (20) (Bergmann–Lebowitz equation), Eq. (21) (Grand Canonical flux balance) | `Papers.arxiv_2403_14517.BergmannLebowitz` | `BLKernel`, `blGainOp`, `blLossOp`, `blCouplingOp`, `isColumnProbConserving_blCouplingOp`, `grandCanonicalDensity`, `grandCanonical_stationary_bergmannLebowitz` |
| Section IV.A (`Chemical diffusion master equation`) | Section IV.A & Section IV.A.1, Eqs. (23)–(24) & (27)–(33) (diffusion operator, general CDME, A+A→A), Eq. (36) (A+B→C) | `Papers.arxiv_2403_14517.ReactionDiffusionCDME` | `fpDiffusionOp`, `fpDiffusionOp_zeroDrift_isotropic`, `cdmeGeneralRHS`, `totalLossAA`, `totalGainAA`, `gainAA_integral_eq_lossAA_integral`, `gainABC`, `lossABC`, `gainABC_integral_eq_lossABC_integral` |
| Section IV.B & Section V (`Langevin-CDME & unification`) | Section IV.B, Eqs. (38)–(40) (Klein–Kramers generator & Langevin-CDME); Section V, Eqs. (42)–(53) (divergence form & general master equation recovery) | `Papers.arxiv_2403_14517.LangevinAndUnification` | `kleinKramersOp`, `kleinKramersOp_eq_divForm`, `kleinKramersOp_zeroNoise_eq_neg_liouvilleOp`, `maxwellBoltzmannDensity`, `kleinKramersOp_maxwellBoltzmann_eq_zero`, `openSubsystem_recovers_generalMasterEq`, `bergmannLebowitz_recovers_generalMasterEq`, `cdmeAA_recovers_generalMasterEq`, `langevinCDME_recovers_generalMasterEq`, `nonVacuous_3d_openSystem_witness` |
| Section VI (`Physical decomposition & Koopman duality`) | Section VI, Eq. (54) (Liouville–thermostat–exchange split & Perron–Frobenius / Koopman duality) | `Papers.arxiv_2403_14517.GeneralMasterEquation` | `SatisfiesPhysicalMasterEq`, `satisfiesPhysicalMasterEq_iff_general`, `grandPairing`, `IsFormalAdjoint`, `koopman_perronFrobenius_generator_duality` |
