# Formalization of `arXiv:2411.04661v1`

## Formalization Notes

The notes below record typographical and normalization discrepancies identified in the compiled LaTeX source (`Split-KSDFT.tex`) of Yang Kuang and Guanghui Hu, *A novel splitting strategy to accelerate solving generalized eigenvalue problem from Kohn--Sham density functional theory* (`arXiv:2411.04661v1`).

### 1. Normalization Prefactor of the Hydrogen $2s$ Radial Orbital (`Section 3.1`, `subsec:split`)

- **Source statement**: In Section 3.1 (`subsec:split`, line 289 of `Split-KSDFT.tex`), the first three normalized reduced radial eigenfunctions of the hydrogen atom $(-\frac{1}{2}\nabla^2 - \frac{1}{r})\psi_i = \varepsilon_i \psi_i$ are displayed as
  $$\psi_{1s}(r) = 2re^{-r}, \qquad \psi_{2s}(r) = \frac{r}{2}e^{-r/2}\left(1 - \frac{1}{2}r\right), \qquad \psi_{2p}(r) = \frac{r^2}{2\sqrt{6}}e^{-r/2}.$$
- **Note**: While $\psi_{1s}$ and $\psi_{2p}$ satisfy $\int_0^\infty \psi_{1s}(r)^2\,\mathrm{d}r = 1$ and $\int_0^\infty \psi_{2p}(r)^2\,\mathrm{d}r = 1$, direct integration of the displayed $\psi_{2s}$ expression yields
  $$\int_0^\infty \left(\frac{r}{2}e^{-r/2}\left(1 - \frac{1}{2}r\right)\right)^2 \mathrm{d}r = \frac{1}{4}\int_0^\infty \left(r^2 - r^3 + \frac{r^4}{4}\right)e^{-r}\,\mathrm{d}r = \frac{1}{4}(2! - 3! + 6) = \frac{1}{2} \neq 1.$$
  The unit-$L^2(0,\infty)$-normalized $2s$ reduced radial wavefunction carries prefactor $1/\sqrt{2}$ rather than $1/2$:
  $$\psi_{2s,\mathrm{norm}}(r) = \frac{r}{\sqrt{2}}e^{-r/2}\left(1 - \frac{1}{2}r\right) = \sqrt{2}\,\psi_{2s}(r).$$
- **Formalization & Counterexample**:
  - `Papers.arxiv_2411_04661.radialHydrogen2sPaper` formalizes the literal displayed formula, and `Papers.arxiv_2411_04661.integral_radialHydrogen2sPaper_sq` / `integral_radialHydrogen2sPaper_sq_ne_one` prove $\int_0^\infty \psi_{2s,\mathrm{paper}}(r)^2\,\mathrm{d}r = 1/2 \neq 1$.
  - `Papers.arxiv_2411_04661.radialHydrogen2sNorm` formalizes the unit-normalized orbital, and `Papers.arxiv_2411_04661.integral_radialHydrogen2sNorm_sq` proves $\int_0^\infty \psi_{2s,\mathrm{norm}}(r)^2\,\mathrm{d}r = 1$.

### 2. Right-Hand Side Symbol in the Discrete Generalized Eigenvalue Equation (`Section 2.2`, `eq:evp-vh`)

- **Source statement**: Equation `eq:evp-vh` (line 211 of `Split-KSDFT.tex`) displays the discretized Kohn--Sham generalized eigenvalue problem as
  $$A X = \varepsilon M Y.$$
- **Note**: The right-hand side writes $Y$ instead of the eigenvector matrix $X$ (the actual eigenvalue problem is $A X = M X \Lambda$, or $A x = \varepsilon M x$ per eigenpair, as written consistently in Section 3.3 `eq:mul-ksevp1`–`eq:mul-ksevp2`: $A_1 X_1 = \varepsilon M_1 X_1$ and $A_2 X_2 = \varepsilon M_2 X_2$).
- **Formalization**: `Papers.arxiv_2411_04661.forall_ksEnergyForm_eq_iff_mulVec_eq` formalizes the discrete generalized eigenvalue relation $A x = \varepsilon M x$ on the same vector $x$.

### 3. Iterate Superscript in the Two-Stage SCF Stopping Residual (`Section 3.4`)

- **Source statement**: In Section 3.4 (line 739 of `Split-KSDFT.tex`), the stopping criterion for the two-stage self-consistent field iteration is written as
  $$\Delta\rho = \left\|\tilde{\rho}_1^{(i+1)} - \rho_1^{(1)}\right\|_2 + \left\|\rho_2^{(i+1)} - \tilde{\rho}_2^{(i+1)}\right\|_2,$$
  and in `eq:mix-ks-1` (line 717) the third right-hand term is written $\rho_h^{\mathrm{new}}$ rather than $\rho_H^{\mathrm{new}}$.
- **Note**: In the first norm of $\Delta\rho$, $\rho_1^{(1)}$ (the initial iterate at $i = 1$) appears in place of $\rho_1^{(i)}$ (the previous iterate at step $i$); at a general self-consistent fixed point $\rho_1^{(i+1)} = \rho_1^{(i)}$ for $i > 1$, $\|\tilde{\rho}_1^{(i+1)} - \rho_1^{(1)}\|_2$ need not vanish.
- **Formalization**: `Papers.arxiv_2411_04661.splitScfResidual` formalizes $\Delta\rho^{(i)} = \|\tilde{\rho}_1^{(i+1)} - \rho_1^{(i)}\|_{L^2(\Omega)} + \|\rho_2^{(i+1)} - \tilde{\rho}_2^{(i+1)}\|_{L^2(\Omega)}$, and `splitScfResidual_eq_zero_of_fixed_point` proves $\Delta\rho^{(i)} = 0$ at any self-consistent fixed point.

## Source & Attribution

- **Title**: *A novel splitting strategy to accelerate solving generalized eigenvalue problem from Kohn--Sham density functional theory*
- **Author(s)**: Yang Kuang, Guanghui Hu
- **Copyright**: Copyright © 2024 Yang Kuang, Guanghui Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.04661 (`arXiv:2411.04661v1`); arXiv `math.NA` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical, variational, finite-element, hierarchical-mesh, spectral, and self-consistent field (SCF) mathematical structures and theorems in `arXiv:2411.04661v1`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Continuous Kohn--Sham Model & Multipole Boundary Condition (`Papers/arxiv_2411_04661/Defs.lean`)**:
   - Occupied orbital count $N_{\mathrm{occ}} = \lfloor (N_{\mathrm{ele}}+1)/2 \rfloor$ (`eq:ks`).
   - External nuclear Coulomb potential $V_{\mathrm{ext}}(\mathbf{r}) = -\sum_{I} Z_I / \|\mathbf{R}_I - \mathbf{r}\|$, smoothness away from nuclei, local integrability, and agreement with the single-electron specialization of the multi-particle Coulomb potential.
   - Occupation-weighted electron density $\rho(\mathbf{r}) = \sum_{l=1}^p f_l \psi_l(\mathbf{r})^2$ (`eq:Hamiltonian`), additive core--valence decomposition, and total occupation integral.
   - Hartree electrostatic potential $V_{\mathrm{Har}}([\rho]; \mathbf{r}) = \int_{\mathbb{R}^3} \rho(\mathbf{r}')/\|\mathbf{r} - \mathbf{r}'\|\,\mathrm{d}\mathbf{r}'$ (`eq:har`) and exact convolution representation via the 3D Newtonian fundamental solution.
   - Weak Kohn--Sham bilinear forms on $H^1(\Omega)$ and $H^1_0(\Omega)$ with principal diffusion coefficient $\frac{1}{2}I_3$ (`eq:matA`, `eq:matS`).
   - Second-order multipole boundary approximation for the Hartree Poisson equation (`eq:poisson`, Section 2.1) and proof that choosing the expansion center at the charge center $\mathbf{r}'' = (\int_\Omega \rho)^{-1}\int_\Omega \mathbf{r}\rho(\mathbf{r})\,\mathrm{d}\mathbf{r}$ annihilates the dipole moment ($p_i = 0$).

2. **Hydrogen Radial Benchmark & Core--Valence Splitting (`Papers/arxiv_2411_04661/HydrogenBenchmark.lean`)**:
   - Exact verification of the radial hydrogen eigenvalue differential equation $-\frac{1}{2}u''(r) + (\frac{\ell(\ell+1)}{2r^2} - \frac{1}{r})u(r) = \varepsilon u(r)$ for $\psi_{1s}$ ($\ell = 0, \varepsilon_{1s} = -1/2$), $\psi_{2s}$ ($\ell = 0, \varepsilon_{2s} = -1/8$), and $\psi_{2p}$ ($\ell = 1, \varepsilon_{2p} = -1/8$) (`subsec:split`).
   - Closed-form $L^2(0,\infty)$ normalization and orthogonality integrals, including verification of the $1/2$ versus $1/\sqrt{2}$ prefactor discrepancy in $\psi_{2s}$ (see `## Formalization Notes`).
   - Near-origin derivative ordering $|\psi_{2p}'(0)| < |\psi_{2s,\mathrm{norm}}'(0)| < |\psi_{1s}'(0)|$ and core--valence orbital splitting for $\mathrm{LiH}$, $\mathrm{BeH}_2$, $\mathrm{H}_2\mathrm{O}$, and $\mathrm{C}_6\mathrm{H}_6$ (`tab:split-mole`).

3. **Galerkin Finite Element Discretization & *A Posteriori* Error Indicators (`Papers/arxiv_2411_04661/GalerkinIndicators.lean`)**:
   - Symmetry, quadratic form identities, and positive (semi)definiteness of the Galerkin stiffness matrix $S$, mass matrix $M$, and Hamiltonian matrix $A$ (`eq:matA`, `eq:matM`, `eq:matS`).
   - Equivalence of the discrete variational problems to the generalized eigenvalue system $A X = \varepsilon M X$ (`eq:evp-vh`) and Poisson system $S \Phi = \mathbf{b}$ (`eq:ls-har`), and $M$-orthogonality of generalized eigenvectors with distinct eigenvalues.
   - Residual-based *a posteriori* error indicators $\eta_{K,\mathrm{KS}}$, $\eta_{K,\mathrm{Har}}$, and $\eta_{K,\mathrm{KS+Har}}$ (`eq:indi-ks`, `eq:indi-poisson`, `eq:indi-kshar`), nonnegativity, vanishing characterization, and exact Pythagorean core--valence splitting $\eta_{K,\mathrm{KS}}^2 = \eta_{K,\mathrm{KS},1}^2 + \eta_{K,\mathrm{KS},2}^2$ (`eq:indi-ks-1`, `eq:indi-ks-2`).

4. **Hierarchical Geometry Tree, Splitting Factor & $C^0$-Conforming Closure Bases (`Papers/arxiv_2411_04661/HierarchicalMesh.lean`)**:
   - Octree node algebra and pairwise mutually exclusive trichotomy between `equal`, `belonging-to`, and `no-overlap` relationships (Section 3.2, `fig:octree`).
   - Adaptive leaf-cut meshes (`fig:tet`), conforming local refinement steps, exact octree volume conservation $\sum_{u \in \mathcal{T}} 8^{-|u|} = 1$, and lossless sub-element quadrature decomposition (`eq:har-cal`).
   - Common refinement (merged mesh) and sharp bounds $1/n_{\mathrm{grp}} \le \mathrm{sf} \le 1$ on the splitting factor (`eq:split-factor`), together with necessary and sufficient equality conditions ($\mathrm{sf} = 1/n_{\mathrm{grp}}$ iff all meshes coincide; $\mathrm{sf} = 1$ iff meshes have no overlapping leaves).
   - Explicit piecewise-affine Lagrange nodal basis functions on twin-tetrahedron (5-DOF) and four-tetrahedron (7-DOF) closure elements (`fig:twin-tet`), proving global $C^0$-continuity, Kronecker-delta interpolation, partition of unity, and sub-tetrahedron support localization.

5. **Soft-Locking LOBPCG, HOMO--LUMO Splitting & Two-Stage SCF Mixing (`Papers/arxiv_2411_04661/SoftLockingSCF.lean`)**:
   - Symmetry and positive definiteness of the block preconditioner $T_l^{(i)} = \frac{1}{2}L - \lambda_l^{(i)} B$ ($\lambda_l^{(i)} < 0$) and $I$ ($\lambda_l^{(i)} \ge 0$) (`eq:precon`).
   - Soft-locking trial subspace inclusion, Rayleigh--Ritz variational upper bounds, and monotone non-increase of Ritz values (`eq:rrevp`).
   - Unified-space Rayleigh--Ritz post-processing (`split method(+)`) yielding strictly $M_{\mathrm{merged}}$-orthonormalized orbitals on the merged finite element space.
   - HOMO--LUMO band gap $E_{\mathrm{gap}} = \varepsilon_{\mathrm{LUMO}} - \varepsilon_{\mathrm{HOMO}} \ge 0$ (`eq:band-gap`) and three-group core/valence/LUMO orbital splitting (`tab:be-homo-lumo`).
   - Two-stage three-mesh SCF density mixing (`eq:mix`, `eq:rho-new-ks-1`--`eq:mix-ks-2`), proving pointwise nonnegativity preservation, total electron charge conservation, and fixed-point characterization of the stopping residual $\Delta\rho$.

## Scope Boundary

Empirical benchmark timings, wall-clock runtimes, memory measurements, and software implementation details for C++/AFEABIC and NWChem (`Tables 1, 3, 4, 5` and `Figures 1, 6–12`) are experimental measurements rather than mathematical theorems and are excluded from the formalization; all mathematical identities, inequalities, and algorithmic invariants stated in the paper are formalized above.

## Module Map

- `Papers/arxiv_2411_04661.lean` — Root import module re-exporting all formalization leaves.
- `Papers/arxiv_2411_04661/Defs.lean` — Core Kohn--Sham potentials, electron density, Sobolev weak forms, multipole boundary expansion, charge center, and hydrogen radial functions.
- `Papers/arxiv_2411_04661/HydrogenBenchmark.lean` — Radial hydrogen ODE verification, exact $L^2(0,\infty)$ norms and orthogonality, and core--valence molecular splitting profiles.
- `Papers/arxiv_2411_04661/GalerkinIndicators.lean` — Galerkin matrix properties, discrete variational equivalences, generalized eigenvector orthogonality, and split *a posteriori* error indicators.
- `Papers/arxiv_2411_04661/HierarchicalMesh.lean` — Octree node trichotomy, leaf-cut volume conservation, lossless sub-element decomposition, sharp splitting factor bounds, and twin/four-tetrahedron $C^0$ closure bases.
- `Papers/arxiv_2411_04661/SoftLockingSCF.lean` — LOBPCG preconditioner, soft-locking Rayleigh--Ritz bounds, unified-space orthonormalization, HOMO--LUMO gap, and two-stage three-mesh SCF density mixing.
- `## Formalization Notes` — Statement discrepancies noted between `arXiv:2411.04661v1` and the formalized mathematics.
