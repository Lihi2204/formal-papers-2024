# Formalization of `arXiv:2401.16835`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical and numerical discrete balance laws, finite element discretizations, and manufactured exact solutions for the non-conservative nonlinear Schrödinger equation (NCNLS) with time-dependent coefficients, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor typographical sign, factor, and step-size discrepancies observed in the compiled source `main.tex` (`arXiv:2401.16835v1`) during formalization, together with the amended statements and compiling counterexamples in `Papers/arxiv_2401_16835/`.

### 1. Focusing Potential-Energy Sign in Continuous and Discrete Energy Balance Laws

- **Source location**: `main.tex`, Lemma 2.1 (`lines 213, 235`), Remark 2.2 (`line 256`), Lemma 3.2 (`lines 377, 390`), and Lemma 4.1 (`lines 466, 477, 494`).
- **Source statement**: For the non-conservative NLS $\mathrm{i} u_t + p(t)\Delta u + q(t)|u|^2 u + \mathrm{i} r(t) u = 0$, the energy balance laws are written with $+\frac{1}{4} q(t)\frac{d}{dt}\mathcal{E}_p(t)$ on the left-hand side and $+r(t)(p(t)\mathcal{E}_\kappa(t) - q(t)\mathcal{E}_p(t))$ on the right-hand side (and $+\frac{1}{4} q_{n+1/2}\bar{\partial}(\mathcal{E}_{p,h}^n)$ / $+\frac{1}{4} q_{n+1/2}\bar{\partial}\|U_h^n\|_{L^4}^4$ with $+r_{n+1/2}(\dots)$ in the discrete counterparts).
- **Note**: Integrating $p(t)\int_\Omega \Delta u\,\bar{u}_t\,dx = -p(t)\int_\Omega \nabla u \cdot \nabla \bar{u}_t\,dx$ by parts introduces a minus sign on the kinetic term relative to $+q(t)\int_\Omega |u|^2 u\,\bar{u}_t\,dx$, giving $-\frac{1}{2}p(t)\frac{d}{dt}\mathcal{E}_\kappa(t) + \frac{1}{4}q(t)\frac{d}{dt}\mathcal{E}_p(t) + r(t)\bigl(-p(t)\mathcal{E}_\kappa(t) + q(t)\mathcal{E}_p(t)\bigr) = 0$. Consequently, the kinetic and potential energy terms appear with opposite signs and the right-hand side carries $-r(t)$:
  $$\frac{1}{2} p(t)\frac{d}{dt}\mathcal{E}_\kappa(t) - \frac{1}{4} q(t)\frac{d}{dt}\mathcal{E}_p(t) = -r(t)\bigl(p(t)\mathcal{E}_\kappa(t) - q(t)\mathcal{E}_p(t)\bigr),$$
  recovering the standard focusing cubic NLS Hamiltonian $\frac{1}{2} p_0 \|\nabla u\|^2 - \frac{1}{4} q_0 \|u\|_{L^4}^4$ when $r \equiv 0$.
- **Formalization & Counterexample**: Amended in `continuous_energy_balance` (`ContinuousBalance.lean`), `fdRelaxation_local_energy_balance` (`RelaxationScheme.lean`), and `dfp_local_energy_balance` (`DFPScheme.lean`). Theorem `errata_continuous_energy_sign_counterexample` (`ErrataCounterexamples.lean`) exhibits an explicit $2\pi$-periodic solution of $\mathrm{i} u_t + u_{xx} + 2|u|^2 u = 0$ at $t = 0$ for which $\frac{1}{2}\mathcal{E}_\kappa'(0) - \frac{1}{4}\cdot 2\,\mathcal{E}_p'(0) = 0$ while $\frac{1}{2}\mathcal{E}_\kappa'(0) + \frac{1}{4}\cdot 2\,\mathcal{E}_p'(0) = 20\pi \ne 0$.

### 2. Equal Time-Step Condition in the Relaxation Scheme Discrete Energy Balance

- **Source location**: `main.tex`, Lemma 3.2 (`lines 373–380` and `line 408`).
- **Source statement**: Lemma 3.2 states the discrete energy balance for general variable time steps $k_n$ without a step-difference remainder term.
- **Note**: At `line 408`, substituting the variable-step auxiliary relation $\frac{k_{n-1}}{k_n + k_{n-1}}\Phi_h^{n+1/2} + \frac{k_n}{k_n + k_{n-1}}\Phi_h^{n-1/2} = \mathcal{P}_h(|U_h^n|^2)$ into $\frac{q_{n+1/2}}{2k_n}\int_\Omega |U_h^n|^2(\Phi_h^{n-1/2} - \Phi_h^{n+1/2})\,dx$ produces the exact identity
  $$\frac{1}{2} p_{n+1/2}\bar{\partial}(\mathcal{E}_{\kappa,h}^n) - \frac{1}{4} q_{n+1/2}\bar{\partial}(\mathcal{E}_{p,h}^n) = -r_{n+1/2}\left(p_{n+1/2}\|\nabla_h U_h^{n+1/2}\|^2 - q_{n+1/2}\int_\Omega \Phi_h^{n+1/2}|U_h^{n+1/2}|^2\,dx\right) + \frac{q_{n+1/2}(k_n - k_{n-1})}{4k_n(k_n + k_{n-1})}\|\Phi_h^{n+1/2} - \Phi_h^{n-1/2}\|_{L^2}^2,$$
  which reduces to the paper's formula when $k_{n-1} = k_n$.
- **Formalization**: Both the general variable-step identity (`fdRelaxation_local_energy_balance_varStep`) and the equal-step specialization (`fdRelaxation_local_energy_balance`) are proved in `RelaxationScheme.lean`.

### 3. Imaginary Factor in the Modified DFP Damping Term

- **Source location**: `main.tex`, equation `(4.1)` (`line 454`), compared with `lines 460` and `472`.
- **Source statement**: Equation `(4.1)` writes $+\mathrm{i} r_{n+1/2} U_h^{n+1/2} = 0$ for the linear damping/forcing term.
- **Note**: Both the mass balance identity (`line 460`) and the proof of Lemma 4.1 (`line 472`, $+r_{n+1/2}\int_\Omega U_h^{n+1/2}\bar{\partial}\overline{U_h^n}\,dx = 0$) use the real coefficient $+r_{n+1/2} U_h^{n+1/2}$ without the factor $\mathrm{i}$ (matching the continuous PDE `(3.1)` at `line 272` and the relaxation scheme `(3.4)` at `line 313`).
- **Formalization & Counterexample**: `IsDFPStep` (`DFPScheme.lean`) uses $+r_{n+1/2} U_h^{n+1/2}$. Theorem `errata_dfp_imaginary_damping_counterexample` (`ErrataCounterexamples.lean`) constructs a nontrivial finite element step with $p_{1/2} = q_{1/2} = 0$, $r_{1/2} = 1$, $k_0 = 1$, and $U_h^1 = \frac{3 - 4\mathrm{i}}{5} U_h^0$ satisfying the literal equation with $+\mathrm{i} r_{1/2} U_h^{1/2}$ while conserving norm $\|U_h^1\|^2 = \|U_h^0\|^2$, violating the discrete mass balance law.

### 4. Right-Hand Side Factor in the Relaxation Runge–Kutta Stage Equation

- **Source location**: `main.tex`, equation `(5.1)` (`line 514`), compared with `(3.5)` (`line 322`).
- **Source statement**: Multiplying `(3.5)` by $k/2$ and substituting $U_h^{n+1} = 2 U_h^{n+1/2} - U_h^n$ is written with right-hand side $= k U_h^n$.
- **Note**: Because $\bar{\partial} U_h^n = \frac{2}{k}(U_h^{n+1/2} - U_h^n)$, multiplying by $\frac{k}{2}$ yields $U_h^{n+1/2} - U_h^n$, so the right-hand side is $U_h^n$ rather than $k U_h^n$.
- **Formalization & Counterexample**: `IsRelaxationRKStageStep` (`RelaxationScheme.lean`) uses right-hand side $U_h^n$, and `fdRelaxation_constStep_iff_rkStage` proves equivalence with `(3.5)`. Theorem `errata_rk_stage_rhs_factor_counterexample` (`ErrataCounterexamples.lean`) exhibits a nontrivial finite element step with $p = q = r = 0$ and $k = 2$ where the literal right-hand side $k U_h^n$ yields $\|U_h^1\|^2 = 9\|U_h^0\|^2 \ne \|U_h^0\|^2$.

### 5. Exponent Sign in the Manufactured NCNLS Soliton Formula

- **Source location**: `main.tex`, equation `(5.2)` (`line 555`), compared with `lines 249` and `545`.
- **Source statement**: Equation `(5.2)` writes $\exp\bigl(\int_0^t r(s)\,ds\bigr)$ in the amplitude factor of the manufactured soliton.
- **Note**: In the gauge transformation on `line 545`, $u(x,t) := w(x,t)\exp\bigl(-\int_0^t r(s)\,ds\bigr)$ carries a negative sign in the exponent so that $q(t) = \theta_0\exp\bigl(2\int_0^t r(s)\,ds\bigr)$ cancels $|u|^2$ and the mass decays as $\mathcal{M}(t) = \mathcal{M}(0)\exp\bigl(-2\int_0^t r(s)\,ds\bigr)$ (`line 249`).
- **Formalization & Counterexample**: `ncnlsSoliton1D` (`ManufacturedSolutions.lean`) uses $-\int_0^t r(s)\,ds$ and `ncnlsSoliton1D_solves_ncnls` proves it solves the NCNLS identically. Theorem `errata_soliton_plus_sign_counterexample` (`ErrataCounterexamples.lean`) shows that for $r(t) \equiv 1$ and $\omega = 0$, the literal positive exponent produces a nonzero PDE residual $-2 \ne 0$ at $(x,t) = (0,0)$.

### 6. Homogeneous Dirichlet Boundary Conditions and Unified Simplicial / Cube Partitions

- **Source location**: `main.tex`, Section 1 Notation (`lines 177–185`) and Section 3 (`line 279`).
- **Source statement**: The finite element partition $\mathcal{T}_h$ consists of elements $K$ that are either simplices ($\mathbb{P}^\ell$) or $d$-dimensional cubes ($\mathbb{Q}^\ell$) ($d = 1, 2, 3$), with periodic or homogeneous Dirichlet boundary conditions.
- **Note**: `ConformingPartition` (`ConformingPartition.lean`) and `ConformingCubeMesh` (`ConformingCubeMesh.lean`) support both conforming, shape-regular, quasi-uniform simplicial meshes (`FiniteElement.IsConformingMesh`, total-degree $\mathbb{P}^\ell$ Lagrange elements) and conforming, quasi-uniform $d$-dimensional cube meshes (`IsConformingCubeMesh`, coordinate-degree $\mathbb{Q}^\ell$ Lagrange elements) for arbitrary spatial dimension $d \ge 1$. `RealDirichletFESpace`, `ComplexDirichletFESpace`, `RelaxationScheme`, and `DFPScheme` operate uniformly over any `T : ConformingPartition Ω` with homogeneous Dirichlet boundary conditions (`main.tex`, `line 279`).

## Source & Attribution

- **Title**: *Efficient numerical approximations for a non-conservative Nonlinear Schrödinger equation appearing in wind-forced ocean waves*
- **Author(s)**: Agissilaos Athanassoulis, Theodoros Katsaounis, Irene Kyza
- **Copyright**: Copyright © 2024 Agissilaos Athanassoulis, Theodoros Katsaounis, Irene Kyza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.16835v1 (`arXiv:2401.16835v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, formulations, and proofs in `main.tex` (`arXiv:2401.16835v1`, Sections 1–4 and the analytical constructions in Sections 5.1 and 5.3; the empirical floating-point convergence tables and runtime benchmarks in Sections 5.2, 5.4, and 6 are outside scope). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2401_16835`.

Several minor typographical sign, factor, and step-size discrepancies in displayed formulas of `main.tex` are resolved in the main theorem statements so that every result holds unconditionally, with explicit counterexamples for the literal source formulas documented in `## Formalization Notes` and proved in [`ErrataCounterexamples.lean`](Papers/arxiv_2401_16835/ErrataCounterexamples.lean).

## Module Inventory & Source Correspondence

| Lean Module | Source (`main.tex`) | Formalized Contents |
|:--- |:--- |:--- |
| [`ConformingCubeMesh.lean`](Papers/arxiv_2401_16835/ConformingCubeMesh.lean) | Section 1 (`lines 177–185`) | Conforming, quasi-uniform $d$-dimensional cube meshes (`CubeCell`, `IsConformingCubeMesh`), facet-pairing divergence identity, coordinate-degree $\mathbb{Q}^\ell$ finite element spaces (`ConformingCubeScalarFE`), and $W^{1,2}_0(\Omega)$ Sobolev embedding. |
| [`ConformingPartition.lean`](Papers/arxiv_2401_16835/ConformingPartition.lean) | Section 1 (`lines 177–185`) | Unified conforming partition `ConformingPartition Ω` covering both simplicial ($\mathbb{P}^\ell$) and cube ($\mathbb{Q}^\ell$) meshes, `ConformingScalarSpace`, and 2D cube Dirichlet non-vacuity (`exists_nontrivial_cube_dirichlet_2d`). |
| [`FiniteElementSpaces.lean`](Papers/arxiv_2401_16835/FiniteElementSpaces.lean) | Section 1 (`lines 173–193`) | Conforming real and complex Dirichlet finite element spaces `RealDirichletFESpace` and `ComplexDirichletFESpace`, embedding into $H^1_0(\Omega)$, $L^2$-projection `l2Projection` ($\mathcal{P}_h$), discrete negative Laplacian `negDiscreteLaplacian` ($-\Delta_h$), uniqueness, reality preservation, and 1D simplicial ($\mathbb{P}^2$) and 2D cube ($\mathbb{Q}^2$) non-vacuity (`exists_nonempty_realDirichletFESpace_1d`, `exists_nonempty_cube_realDirichletFESpace_2d`). |
| [`ContinuousBalance.lean`](Papers/arxiv_2401_16835/ContinuousBalance.lean) | Section 2 (`lines 197–260`), Section 3 (`lines 268–279`) | Continuous mass $\mathcal{M}(t)$ and energies $\mathcal{E}_\kappa(t), \mathcal{E}_p(t)$; equivalence between the NCNLS PDE and the augmented relaxation system (`isNCNLSPDEAt_iff_exists_augmented`); continuous mass and energy balance laws (`continuous_mass_balance`, `continuous_energy_balance`, Lemma 2.1); exponential mass evolution (`continuous_mass_exponential_solution`, Remark 2.1); constant-coefficient and conservative specializations (`continuous_mass_const_coeff`, `continuous_energy_const_coeff`, `continuous_mass_energy_conservative`, Remark 2.2); 1D Green's first identity (`green_first_identity_Ioo_of_boundary_zero`). |
| [`RelaxationScheme.lean`](Papers/arxiv_2401_16835/RelaxationScheme.lean) | Section 3 (`lines 282–440`), Section 5.1 (`lines 507–528`) | Non-uniform `TimeGrid`, time-discrete and fully-discrete relaxation schemes (`IsTimeDiscreteRelaxationStep`, `IsFullyDiscreteRelaxationStep`), constant-step specialization (`fdRelaxation_constStep_iff`), reality preservation of $\Phi_h^{n+1/2}$ (`phi_isRealValued_of_fdRelaxation`), local discrete mass balance (`fdRelaxation_local_mass_balance`, Lemma 3.1) and conservation (`fdRelaxation_mass_conserved`, Remark 3.1), variable-step and equal-step local discrete energy balance (`fdRelaxation_local_energy_balance_varStep`, `fdRelaxation_local_energy_balance`, Lemma 3.2) and conservation (`fdRelaxation_energy_conserved`), Runge–Kutta stage equivalence (`fdRelaxation_constStep_iff_rkStage`), two-stage initialization (`ImprovedRelaxationInit`), and non-vacuity (`exists_nontrivial_fdRelaxation_step`). |
| [`DFPScheme.lean`](Papers/arxiv_2401_16835/DFPScheme.lean) | Section 4 (`lines 445–498`) | Modified Delfour–Fortin–Payre (DFP) fully implicit scheme (`IsDFPStep`, `IsDFPSolution`), local discrete mass balance (`dfp_local_mass_balance`, `dfp_mass_backward_diff`) and conservation (`dfp_mass_conserved`), local discrete energy balance (`dfp_local_energy_balance`, Lemma 4.1), conservative limit (`dfp_energy_conserved`, Remark 4.1), and non-vacuity (`exists_nontrivial_dfp_step`). |
| [`ManufacturedSolutions.lean`](Papers/arxiv_2401_16835/ManufacturedSolutions.lean) | Section 5.3 (`lines 538–557`) | Exponential gauge transformation from constant-coefficient cubic NLS to NCNLS in 1D and $d$D (`ncnlsGaugeTransform_solves_1d`, `ncnlsGaugeTransform_solves_nd`), exact 1D bright soliton solution of classical cubic NLS (`classicalNLSSoliton1D_solves_nls`), and exact 1D bright soliton solution of the NCNLS (`ncnlsSoliton1D_solves_ncnls`, `ncnlsSoliton1D_norm_sq_scaling`). |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2401_16835/ErrataCounterexamples.lean) | `main.tex` (`lines 213, 256, 454, 514, 555`) | Explicit counterexamples for the typographical sign and factor discrepancies documented in `## Formalization Notes`. |
