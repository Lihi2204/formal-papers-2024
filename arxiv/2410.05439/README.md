# Barycentric Interpolation Formulas for the Sphere and the Disk (`arXiv:2410.05439`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

In `paper.tex` (`arXiv:2410.05439v1`, Michael Chiwere and Grady B. Wright, *Barycentric interpolation formulas for the sphere and the disk*), three typographical index typos appear in the piecewise block definitions of the doubled-up Double Fourier Sphere (DFS) extensions in Section 2:

1. **Spherical DFS extension (Eq. (2), `paper.tex`, line 424)**:
   For $(\phi, \theta) \in [0, \pi] \times [-\pi, 0]$, the fourth case is printed as $h(\phi + \phi, -\theta)$. Under the stated glide-reflection relation $\tilde{f}(\phi, \theta) = f(\phi - \pi, -\theta)$ and $h(\phi, \theta) = f(\phi + \pi, \theta)$ (as well as the matrix block form in Eq. (5)), the argument is $h(\phi, -\theta) = f(\phi + \pi, -\theta)$. For the continuous spherical function $F(x, y, z) = x$, its pullback $f(\phi, \theta) = \cos\phi\sin\theta$ satisfies $h(\phi, \theta) = -\cos\phi\sin\theta$; at $(\phi, \theta) = (\pi/2, -\pi/2) \in [0, \pi] \times [-\pi, 0]$, the literal printed expression gives $h(\pi, \pi/2) = 1$, whereas the glide reflection gives $f(-\pi/2, \pi/2) = 0$ (verified in `Papers.arxiv_2410_05439.DoubleFourierSphere.erratum_ftilde_sph_fourth_branch`). The formalization uses `dfsBlockH Real.pi f φ (-θ)` in `Papers.arxiv_2410_05439.DoubleFourierSphere.dfsSphereExtend` (`Papers/arxiv_2410_05439/Geometry.lean`).

2. **Disk DFS extension (Eq. (4), `paper.tex`, lines 461 and 463)**:
   - On $[\pi, 2\pi] \times [0, 1]$ (line 461), the second case is printed as $h(\phi - \theta, \rho)$ instead of $h(\phi - \pi, \rho) = f(\phi, \rho)$. For the continuous disk function $F(x, y) = x$ with pullback $f(\phi, \rho) = \rho\cos\phi$, at $(\phi, \rho) = (3\pi/2, 1) \in [\pi, 2\pi] \times [0, 1]$ the printed expression $h(3\pi/2 - 1, 1) = \cos(5\pi/2 - 1) = \sin 1 \ne 0$ disagrees with $f(3\pi/2, 1) = 0$ (verified in `Papers.arxiv_2410_05439.DoubleFourierSphere.erratum_ftilde_disk_second_branch`).
   - On $[0, \pi] \times [-1, 0]$ (line 463), the fourth case is printed as $h(\phi + \pi, -\rho)$ instead of $h(\phi, -\rho) = f(\phi + \pi, -\rho)$. For $f(\phi, \rho) = \rho\cos\phi$, at $(\phi, \rho) = (0, -1) \in [0, \pi] \times [-1, 0]$ the printed expression $h(\pi, 1) = \cos(2\pi) = 1$ disagrees with the glide reflection $f(-\pi, 1) = -1$ (verified in `Papers.arxiv_2410_05439.DoubleFourierSphere.erratum_ftilde_disk_fourth_branch`).

   The formalization uses `dfsBlockH Real.pi f (φ - Real.pi) ρ` and `dfsBlockH Real.pi f φ (-ρ)` in `Papers.arxiv_2410_05439.DoubleFourierSphere.dfsDiskExtend` (`Papers/arxiv_2410_05439/Geometry.lean`).

## Source & Attribution

- **Title**: *Barycentric interpolation formulas for the sphere and the disk*
- **Author(s)**: Michael Chiwere, Grady B. Wright
- **Copyright**: Copyright © 2024–2025 Michael Chiwere, Grady B. Wright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.05439 (`arXiv:2410.05439v1`, submitted 2024-10-07); subsequently published in *BIT Numerical Mathematics* (2025), DOI: https://doi.org/10.1007/s10543-025-01055-y
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2410.05439v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization establishes the theoretical results and algorithmic constructions of *Barycentric interpolation formulas for the sphere and the disk* (`arXiv:2410.05439v1`, `paper.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 — Double Fourier Sphere (DFS) Method & BMC Symmetry**:
  Spherical and polar coordinate parameterizations of $S^2 \subset \mathbb{R}^3$ and $D^2 \subset \mathbb{R}^2$, doubled-up DFS extensions (`dfsSphereExtend`, `dfsDiskExtend`, Eqs. (2) and (4)), block-mirror-centrosymmetric symmetry classes (`IsBMC`, `IsBMCI`, `IsBMCII`, Definition 1 and Eq. (5)), parity decompositions (Eq. (6), Lemma 1, and Lemma 2), and topological quotient descent to continuous maps `C(Sphere2, E)` and `C(UnitDisk2, E)`.
- **Section 3 — Barycentric Interpolation Formulas for the Sphere**:
  Tensor-product spherical grids (EQ, SEQ, GL), 1D even and odd periodic trigonometric barycentric evaluators and their equispaced weight simplifications (Eqs. (11) and (14)), bivariate spherical barycentric interpolants, proof of BMC and BMC-I symmetry (Theorem 1), exact grid-node interpolation, and smooth descent of the Section 3.5 spherical test function.
- **Section 4 — Barycentric Interpolation Formulas for the Disk**:
  Tensor-product disk grids (CH1, CH2, GL with origin included or omitted), exact Chebyshev weight simplifications for even and odd half-grid polynomial barycentric formulas (Table 2), bivariate disk barycentric interpolants, proof of BMC and BMC-II symmetry (Theorem 2), exact grid-node interpolation, and exactness verification on the disk test function (Eq. (38)).
- **Section 5 — Semi-Lagrangian Advection (SLA) on the Sphere**:
  Characteristic invariance of the spherical tracer transport equation, the barycentric SLA time-stepping scheme (Algorithm 1) with constant-field preservation, stationary node exactness, and BMC symmetry invariance, and analytical properties of the Nair–Lauritzen deformational flow velocity field and cosine/Gaussian bell initial conditions.

Empirical convergence plots and wall-clock/error benchmark tables (`Figures 3, 5, 7` and `Table 3`) report numerical experiments rather than mathematical theorems and are outside the theorem scope.

## Module Map

- `Papers/arxiv_2410_05439.lean`: root umbrella module exporting all paper submodules.
- `Papers/arxiv_2410_05439/Geometry.lean`: $S^2$ and $D^2$ coordinate parameterizations, DFS extensions (`dfsSphereExtend`, `dfsDiskExtend`), and compact quotient maps.
- `Papers/arxiv_2410_05439/DFS.lean`: `IsBMC`, `IsBMCI`, `IsBMCII`, Lemma 1 and Lemma 2, quotient descent to `C(Sphere2, E)` and `C(UnitDisk2, E)`, and non-vacuity/sharpness witnesses.
- `Papers/arxiv_2410_05439/SphereGrids.lean`: EQ, SEQ, and GL spherical grids, 1D trigonometric cosine/sine barycentric formulas, and equispaced weight equivalences (Eqs. (11) and (14)).
- `Papers/arxiv_2410_05439/SphereBarycentric.lean`: bivariate spherical barycentric interpolant, Theorem 1, grid interpolation, and the Section 3.5 spherical test function.
- `Papers/arxiv_2410_05439/DiskGrids.lean`: CH1, CH2, and GL disk grids and exact Chebyshev half-grid weight factorizations (Table 2).
- `Papers/arxiv_2410_05439/DiskBarycentric.lean`: bivariate disk barycentric interpolant, Theorem 2, grid interpolation, and the disk test function (Eq. (38)).
- `Papers/arxiv_2410_05439/SemiLagrangianAdvection.lean`: tracer transport along characteristics, Algorithm 1, and the Nair–Lauritzen deformational flow and bell initial conditions.
