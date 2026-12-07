# A Method of Fundamental Solutions for Large-Scale 3D Elastance and Mobility Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Anna Broms, Alex H. Barnett, and Anna-Karin Tornberg**, *"A Method of Fundamental Solutions for Large-Scale 3D Elastance and Mobility Problems"* (`arXiv:2409.04215`, staged source revision dated `2025-08-21`).

## Formalization Notes

The notes below record three statement and sign/index discrepancies encountered while formalizing the compiled LaTeX source `mfs_mobility.tex` of Anna Broms, Alex H. Barnett, and Anna-Karin Tornberg, *"A Method of Fundamental Solutions for Large-Scale 3D Elastance and Mobility Problems"* (`arXiv:2409.04215`, staged source dated `2025-08-21`), together with the corresponding Lean 4 counterexamples and amended theorems proved under standard Lean axioms.

---

### 1. Outward-Normal Sign Convention in Stokes Traction Force and Torque Integrals

- **Compiled location**: Section 1.2, eq. (9) (`mfs_mobility.tex`, lines 393–397) relative to Section 1.1, line 347, Section 1.2, line 413, and Section 2.2, eq. (24) (lines 582–584).
- **Source formulas**: Section 1.1 (line 347) defines $\mathbf{n}$ on $\partial\Omega^{(k)}$ as the unit normal pointing outward from the body $\Omega^{(k)}$ into the exterior domain $\mathbb{R}^3 \setminus \overline{\Omega}$ (with a minus sign in eq. (4), $q^{(k)} = -\int_{\partial\Omega^{(k)}} u_n\,\mathrm{d}S$). Section 1.2, eqs. (8)–(9) write $\boldsymbol{\sigma} = -p\mathbf{I} + \mu(\nabla\mathbf{u} + \nabla\mathbf{u}^T)$, $\mathbf{T} = \boldsymbol{\sigma}\cdot\mathbf{n}$, and
  $$\mathbf{f}^{(k)} = \int_{\partial\Omega^{(k)}} \mathbf{T}(\mathbf{y})\,\mathrm{d}S_{\mathbf{y}}, \qquad \mathbf{t}^{(k)} = \int_{\partial\Omega^{(k)}} (\mathbf{y} - \mathbf{c}^{(k)}) \times \mathbf{T}(\mathbf{y})\,\mathrm{d}S_{\mathbf{y}},$$
  while Section 2.2, eq. (24) (line 583) extracts the net force and torque of the interior Stokeslet sum $\mathbf{u}(\mathbf{x}) = \sum_{i=1}^N \mathbf{G}(\mathbf{x}, \mathbf{y}_i^{(1)})\boldsymbol{\lambda}_i^{(1)}$ as $\mathbf{f}^{(1)} = +\sum_{i=1}^N \boldsymbol{\lambda}_i^{(1)}$ and $\mathbf{t}^{(1)} = +\sum_{i=1}^N (\mathbf{y}_i^{(1)} - \mathbf{c}^{(1)}) \times \boldsymbol{\lambda}_i^{(1)}$ (consistent with positive definiteness of the resistance matrix $\mathbf{R}$ in $\mathbf{F} = \mathbf{R}\mathbf{U}$, line 413).
- **Mathematical note**: Because a point Stokeslet of strength $\mathbf{F}$ at $\mathbf{y}_0 \in \Omega^{(k)}$ satisfies $-\nabla \cdot \boldsymbol{\sigma} = \mathbf{F}\delta_{\mathbf{y}_0}$, the divergence theorem with $\mathbf{n}$ pointing outward from $\Omega^{(k)}$ into the fluid gives $\int_{\partial\Omega^{(k)}} (\boldsymbol{\sigma}\cdot\mathbf{n})\,\mathrm{d}S = -\mathbf{F}$ (the drag force exerted *by the fluid on the particle*), whereas $+\mathbf{F} = -\int_{\partial\Omega^{(k)}} (\boldsymbol{\sigma}\cdot\mathbf{n})\,\mathrm{d}S$ is the force exerted *by the particle on the fluid*.
- **Lean counterexample and repair (`FundamentalSolutions.lean`)**:
  - Counterexample: `Papers.arxiv_2409_04215.sphereOutwardTractionForce_stokeslet_ne` proves on the unit ball $B(0, 1) \subset \mathbb{R}^3$ ($R = 1$, $\mu = 1$) with interior Stokeslet strength $\mathbf{F} = \mathbf{e}_1 \neq 0$ at the origin that `sphereOutwardTractionForce` evaluates to $-\mathbf{F} \neq \mathbf{F}$.
  - Amended statements: `Papers.arxiv_2409_04215.sphereFluidForce` and `Papers.arxiv_2409_04215.sphereFluidTorque` include the minus sign matching eq. (4) and eq. (24), and `sphereFluidForce_stokesMfs` and `sphereFluidTorque_stokesMfs` prove exact agreement with $\sum_j \boldsymbol{\lambda}_j^{(k)}$ and $\sum_j (\mathbf{y}_j^{(k)} - \mathbf{c}^{(k)}) \times \boldsymbol{\lambda}_j^{(k)}$ on well-separated spheres.

---

### 2. Subscript Swap and Missing Right-Factor Transpose in Rotated Rigid-Body Kinematics

- **Compiled location**: Section 2.3, Remark 4, eq. (32) (`mfs_mobility.tex`, lines 801–803).
- **Source formulas**: For a base particle discretized by source points $\mathbf{Y}^{(0)} \in \mathbb{R}^{3N}$ and collocation points $\mathbf{X}^{(0)} \in \mathbb{R}^{3M}$, lines 801–803 write $\mathbf{X}^{(k)} = \boldsymbol{\mathcal{R}}_N^{(k)}\mathbf{X}^{(0)}$ and $\mathbf{Y}^{(k)} = \boldsymbol{\mathcal{R}}_M^{(k)}\mathbf{Y}^{(0)}$ and state in eq. (32):
  $$\mathbf{K}_N^{(k)} = \mathbf{R}_N^{(k)} \mathbf{K}_N^{(0)} \mathbf{R}_2^{(k)} \quad\text{and}\quad \mathbf{K}_M^{(k)} = \mathbf{R}_N^{(k)} \mathbf{K}_M^{(0)} \mathbf{R}_2^{(k)},$$
  where $\boldsymbol{\mathcal{R}}_N^{(k)} \in \mathbb{R}^{3N \times 3N}$, $\boldsymbol{\mathcal{R}}_M^{(k)} \in \mathbb{R}^{3M \times 3M}$, and $\boldsymbol{\mathcal{R}}_2^{(k)} = \mathrm{diag}(\boldsymbol{\mathcal{R}}^{(k)}, \boldsymbol{\mathcal{R}}^{(k)}) \in \mathbb{R}^{6 \times 6}$ carry the rotation matrix $\boldsymbol{\mathcal{R}}^{(k)} \in \mathrm{SO}(3)$ on their diagonal $3 \times 3$ blocks.
- **Mathematical note**: In addition to swapping the node-count subscripts $M$ and $N$ on the left block-rotation factors ($\mathbf{K}_M^{(0)} \in \mathbb{R}^{3M \times 6}$ requires left multiplication by $\boldsymbol{\mathcal{R}}_M^{(k)} \in \mathbb{R}^{3M \times 3M}$), the right $6 \times 6$ factor requires a transpose: each node block of $\mathbf{K}^{(k)}$ is $[\mathbf{I}_3 \;\; (\boldsymbol{\mathcal{R}}^{(k)}\mathbf{d})_\times] = \boldsymbol{\mathcal{R}}^{(k)} [\mathbf{I}_3 \;\; (\mathbf{d})_\times] {\boldsymbol{\mathcal{R}}_2^{(k)}}^T$ for $\boldsymbol{\mathcal{R}}^{(k)} \in \mathrm{SO}(3)$, whereas right-multiplying without transpose yields $(\boldsymbol{\mathcal{R}}^{(k)})^2$ in the translational blocks.
- **Lean counterexample and repair (`RigidBodyProjectors.lean`, `MobilityFormulation.lean`)**:
  - Counterexample: `Papers.arxiv_2409_04215.not_literal_rigidBodyMatrix_rot` proves on three non-collinear interior proxy points inside $B(0, 1)$ ($M = N = 3$) and the $90^\circ$ proper rotation `rotX90` $\in \mathrm{SO}(3)$ that `rigidBodyMatrix` of the rotated points is strictly unequal to `blockRotMatrix 3 rotX90 * rigidBodyMatrix (demoProxyXY (1 / 2)) 0 * rigidRotMatrix rotX90`.
  - Amended statements: `Papers.arxiv_2409_04215.rigidBodyMatrix_rotated` proves $\mathbf{K}_m^{(k)} = \boldsymbol{\mathcal{R}}_m^{(k)} \mathbf{K}_m^{(0)} {\boldsymbol{\mathcal{R}}_2^{(k)}}^T$ for general $m$, yielding `mobilityProj_rotated`, `mobilityRect_rotated`, and the base-SVD pseudoinverse reuse identity `relTruncSvdPinv_recompletedStokesBlock_rotated` (matching eq. (33)).

---

### 3. Off-Diagonal Projector Superscript in Multi-Body Mobility Collocation (Proposition 2)

- **Compiled location**: Section 3.2, eq. (48) (`mfs_mobility.tex`, line 1047) and Proposition 2, eq. (50) (`mfs_mobility.tex`, lines 1065–1083).
- **Source formulas**: Both eq. (48) and Proposition 2 write the off-diagonal ($k' \neq k$) interaction terms in row $k$ of the global mobility linear system as
  $$\left[\mathbf{S}^{(kk)}(\mathbf{I} - \mathbf{L}^{(k)}) + \mathbf{L}_r^{(k)}\right]\boldsymbol{\lambda}^{(k)} + \sum_{k \neq k'} \mathbf{S}^{(kk')}\bigl(\mathbf{I} - \mathbf{L}^{(k)}\bigr)\boldsymbol{\lambda}^{(k')} = -\mathbf{u}_0^{(k)},$$
  using the target-body projector $\mathbf{L}^{(k)}$ on the off-diagonal source vector $\boldsymbol{\lambda}^{(k')}$, whereas the flow representation in eq. (46) (line 1031) applies $(\mathbf{I} - \mathbf{L}^{(k')})\boldsymbol{\lambda}^{(k')}$ on body $k'$ and the preconditioned system in Section 3.3, eq. (55) (lines 1130–1133) writes $\mathbf{S}^{(kk')}(\mathbf{I} - \mathbf{L}^{(k')}){\mathbf{S}_L^{(k')}}^+$ on off-diagonal blocks.
- **Mathematical note**: When all particles share the same rigid-body projector $\mathbf{L}^{(k)} = \mathbf{L}^{(k')}$ (such as spheres with translated proxy grids or identically oriented congruent bodies; Section 3.3, line 1123), the two systems are identical. When particles have distinct orientations (such as rotated ellipsoids or rotated proxy grids) so $\mathbf{L}^{(k)} \neq \mathbf{L}^{(k')}$, subtracting the literal row equation from $\{\mathbf{u}(\mathbf{x}_i^{(k)})\}_{i=1}^M$ leaves residual terms $\sum_{k' \neq k} \mathbf{S}^{(kk')}(\mathbf{L}^{(k)} - \mathbf{L}^{(k')})\boldsymbol{\lambda}^{(k')}$, so the collocation velocity on body $k$ need not equal $-\mathbf{L}_r^{(k)}\boldsymbol{\lambda}^{(k)}$.
- **Lean counterexample and repair (`MobilityFormulation.lean`)**:
  - Coincidence for equal projectors: `Papers.arxiv_2409_04215.literalMobilitySystemMatrix_eq_of_eq_proj` proves `literalMobilitySystemMatrix = mobilitySystemMatrix` whenever `∀ k k', mobilityProj (Y k) (c k) = mobilityProj (Y k') (c k')`.
  - Counterexample for distinct orientations: `Papers.arxiv_2409_04215.not_literal_mobility_formulation` constructs two disjoint unit spheres in $\mathbb{R}^3$ ($\mu = 1$, $P = 2$, $M = N = 4$ non-collinear interior proxy points and boundary collocation points per sphere, related by a $90^\circ$ rotation) and an exact solution $\boldsymbol{\lambda}$ of `literalMobilitySystemMatrix` for which the recompleted velocity field strictly violates rigid-body collocation on sphere $0$.
  - Amended statements: `Papers.arxiv_2409_04215.mobility_formulation` and `Papers.arxiv_2409_04215.mobility_twoSphere_repaired_witness` replace the off-diagonal factor by $\mathbf{I} - \mathbf{L}^{(k')}$ (`mobilitySystemMatrix`) and prove all PDE, far-field decay, rigid-body collocation, and net force-torque conclusions for arbitrary multi-orientation configurations.

## Source & Attribution

- **Title**: *A Method of Fundamental Solutions for Large-Scale 3D Elastance and Mobility Problems*
- **Author(s)**: Anna Broms, Alex H. Barnett, Anna-Karin Tornberg
- **Copyright**: Copyright © 2024–2025 Anna Broms, Alex H. Barnett, Anna-Karin Tornberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04215 (`arXiv:2409.04215v2`); arXiv math.NA (2024, revised 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2409_04215`, exported via `Papers/arxiv_2409_04215.lean`, and depend only on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no conditional conjecture or preprint hypotheses.

- **Formalized mathematical scope**:
  - **Sections 1.1–1.2**: Continuous three-dimensional multi-body exterior Laplace Dirichlet, capacitance, and elastance problems; exterior Stokes Dirichlet, resistance, and mobility problems; Cauchy stress traction and spherical net-charge, hydrodynamic-force, and hydrodynamic-torque surface integrals; background-flow and active-slip superposition (Remark 3).
  - **Sections 2.1–2.3**: Three-dimensional Laplace Newtonian kernel and Stokeslet / pressure fundamental solutions; multi-body Method of Fundamental Solutions (MFS) proxy representations, PDE satisfaction, far-field decay, and off-center spherical Gauss and Stokeslet traction laws; rigid-body kinematics matrices $\mathbf{K}_M, \mathbf{K}_N$ and exact equivalence of geometric non-collinearity with full column rank and Gram-matrix positive definiteness; strict relative-threshold truncated SVD pseudoinverses, tall-matrix singularity when $N < M$, right-preconditioned square Dirichlet systems, three-step `matvec` equivalence (Algorithm 1), and translation, dilation, and $\mathrm{SO}(3)$ rotation symmetries for congruent particles (Remark 4).
  - **Sections 3.1–3.3**: Recompleted constraint-free MFS elastance formulation (Proposition 1), scalar ones-matrix nullspace removal, and capacitance–elastance collocation equivalence; rank-$6$ rigid-body mobility projectors $\mathbf{L}^{(k)}$, minimum-Euclidean-norm force-torque completions $\boldsymbol{\lambda}_0^{(k)}$, rectangular rigid-body couplings $\mathbf{L}_r^{(k)}$, recompleted MFS Stokes mobility formulation (Proposition 2), resistance–mobility equivalence, single-body saddle-point and Schur-complement mobility matrix (Remark 7), unified one-body right preconditioning, four-stage `matvec` equivalence, and concrete multi-body spherical witnesses.
  - **Section 4 & Appendix A.1 (analytical formulas and geometry)**: Cumulative 3D spherical-harmonic dimension $(p + 1)^2$ and vector harmonic count $(p + 1)(2p + 1) = 325$ at $p = 12$; pairwise Kelvin spherical-inversion image sequence and exact convergence to $R_{\mathrm{acc}}(\delta) = 1 + \delta/2 - \sqrt{\delta + \delta^2/4}$; two-regime geometric MFS convergence rate factor (Remark 8); relative $\ell^\infty$ two-way and BIE-reference velocity errors and pointwise/grid-maximum Euclidean surface residuals; Stein–Barnett Cartesian ellipsoid parameterization, bounding-sphere disjointness, and Type S / Type T multi-ellipsoid geometry.
- **Empirical / computational boundaries**: Floating-point GMRES iteration counts, FMM runtime measurements, QBX/multiblob numerical comparisons, and empirical convergence plots/tables in Section 4 (Examples 1–4, Remark 9) and Appendix A are computational experiments rather than mathematical theorems and are not formalized as runtime claims.

## Module Overview

- `Papers/arxiv_2409_04215.lean` — Top-level umbrella re-exporting all seven formalization modules.
- `Papers/arxiv_2409_04215/FundamentalSolutions.lean` — Multi-body exterior Laplace and Stokes BVPs, fundamental solutions, MFS potentials/flows, and off-center spherical Gauss, force, and torque surface-integral theorems.
- `Papers/arxiv_2409_04215/RigidBodyKinematics.lean` — Multi-body stacked block algebra, scalar elastance projectors and minimum-norm charge completions, 3D cross-product matrices, rigid-body kinematics matrices, and non-collinearity / Gram positive-definiteness characterizations.
- `Papers/arxiv_2409_04215/RigidBodyProjectors.lean` — Rank-$6$ mobility projectors, minimum-norm force-torque completions, rectangular rigid-body coupling matrices, and $\mathrm{SO}(3)$ rotation transformation laws.
- `Papers/arxiv_2409_04215/OneBodyPreconditioning.lean` — Strict relative-threshold truncated SVD pseudoinverses, spatial rescaling and $\mathrm{SO}(3)$ SVD reuse, tall-matrix rank deficiency ($N < M$), and right-preconditioned Dirichlet and recompleted `matvec` / solvability equivalences.
- `Papers/arxiv_2409_04215/ElastanceFormulation.lean` — Multi-body Laplace MFS capacitance matrix, recompleted elastance formulation (Proposition 1), capacitance–elastance equivalence, one-body preconditioning, and a two-sphere witness.
- `Papers/arxiv_2409_04215/MobilityFormulation.lean` — Multi-body Stokes MFS resistance and recompleted mobility formulation (Proposition 2), saddle-point Schur complement, preconditioned mobility, and multi-orientation projector analysis.
- `Papers/arxiv_2409_04215/GeometryAndErrorMetrics.lean` — Spherical-harmonic counts, Kelvin reflection accumulation radius $R_{\mathrm{acc}}(\delta)$, two-regime rate factors, two-way / BIE / surface-residual error metrics, and Stein–Barnett Type S and Type T ellipsoid clusters.
