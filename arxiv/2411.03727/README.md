# Asymptotic Center--Manifold for the Navier--Stokes (`arXiv:2411.03727v1`)

## Source & Attribution

- **Title**: *Asymptotic Center--Manifold for the Navier--Stokes*
- **Author(s)**: Prabal S. Negi
- **Copyright**: Copyright © 2024 Prabal S. Negi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03727 (`arXiv:2411.03727v1`); arXiv physics.flu-dyn (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2411_03727` and verify strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem`s, open conjectures, or custom `axiom`s.

- **Analytical and algebraic derivations formalized in full**:
  - Concrete Fréchet-derivative differential operators (`spatialGrad`, `spatialDiv`, `spatialLaplacian`, `spatialAdvection`), the stationary Navier--Stokes residual, and the parameter-extended deviation decomposition at $\mathrm{Re}^{-1} = \mathrm{Re}_c^{-1}(1 - \eta)$.
  - Standard and extended block inner products, ceiling-bracket zero-padding operators, mass projections $\mathsf{B}, \widehat{\mathsf{B}}$, linearized block operators $\mathcal{L}, \widehat{\mathcal{L}}$, and exact adjoints $\mathcal{L}^\dagger, \widehat{\mathcal{L}}^\dagger$.
  - Spectral extension of direct and adjoint eigenmodes, the zero-eigenvalue parameter mode $(\mathbb{v}_0, \zeta_0)$, vanishing of $\eta$ on all nonzero-eigenvalue (and generalized) eigenmodes, and complete $(n+1) \times (n+1)$ extended biorthogonality.
  - Biorthogonal oblique and range spectral projectors ($\mathsf{P}^{\obliquesymbol{}}, \mathsf{Q}$), ceiling-bracket simplifications ($\dot{x}_0 = 0$, independence of projections from $\zeta_k^\dagger$), and exact splitting of the extended system into critical amplitude ODEs and the stable-subspace PDE.
  - Non-singularity of the restricted resolvent along the imaginary axis when restricted poles satisfy $\mathrm{Re}(\lambda) < 0$, multivariate polynomial extraction of the second-order graph balance system (`Eq. (25)`), exact homogeneous degree-2/3/4 decomposition of the center-manifold amplitude equations (`Eqs. (29)–(31)`), and the `3 + 6 + 10 = 19` monomial count for `m = 3`.
  - Cycle-averaging derivation (`intervalIntegral` over $[0, 2\pi/\omega_c]$) from the cubic Hopf center-manifold amplitude ODE to the Landau modulus and slow phase-drift equations and the Stuart--Landau normal form, normalization invariance of $l_i / l_r$, Reynolds-number slope rescaling, and a concrete non-degenerate 4-velocity / 1-pressure Navier--Stokes Galerkin instantiation satisfying all module hypotheses jointly.
- **Numerical simulation outputs outside mathematical proof scope**: Nek5000 finite spectral-element discretizations, Krylov--Schur eigenvalue tables, and plots for the cylinder wake (`Re_c = 46.30`) and open cavity (`Re_c = 4131.33`) in Sections 4–5 and Appendix B describe numerical PDE experiments rather than proved mathematical theorems; the analytical reductions and Stuart--Landau formulas applied to those cases are proved in full generality.

## Module Map

- [Papers/arxiv_2411_03727.lean](Papers/arxiv_2411_03727/) — Public umbrella re-exporting all submodules.
- [Defs.lean](Papers/arxiv_2411_03727/Defs.lean) — Spatial PDE operators, block inner products, ceiling brackets, $(\mathcal{L}, \mathsf{B})$, $(\widehat{\mathcal{L}}, \widehat{\mathsf{B}})$, adjoints, and $\mathcal{N}$.
- [SpectralExtension.lean](Papers/arxiv_2411_03727/SpectralExtension.lean) — Parameter mode, nonzero-eigenvalue $\eta = 0$ theorem, adjoint mode lifting, and $(n+1)\times(n+1)$ extended biorthogonality.
- [ProjectorsAndReformulation.lean](Papers/arxiv_2411_03727/ProjectorsAndReformulation.lean) — Spectral projectors $\mathsf{P}^{\obliquesymbol{}}, \mathsf{Q}$, ceiling-bracket reductions, and extended ODE/PDE reformulation equivalence.
- [AsymptoticExpansion.lean](Papers/arxiv_2411_03727/AsymptoticExpansion.lean) — Imaginary-axis non-singularity, `MvPolynomial` second-order graph balance, amplitude equations $\widehat{\mathcal{F}}_k^{(2)}, \widehat{\mathcal{F}}_k^{(3)}$, and `m = 3` monomial count.
- [StuartLandau.lean](Papers/arxiv_2411_03727/StuartLandau.lean) — `intervalIntegral` cycle averaging to the Stuart--Landau equation, $l_i/l_r$ invariance, and Reynolds-number slope rescaling.
- [HopfGalerkinExample.lean](Papers/arxiv_2411_03727/HopfGalerkinExample.lean) — Concrete non-degenerate 4-velocity / 1-pressure Navier--Stokes Galerkin instantiation verifying all hypotheses jointly.
