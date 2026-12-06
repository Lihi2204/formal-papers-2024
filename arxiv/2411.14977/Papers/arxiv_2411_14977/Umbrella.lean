module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Melander, Wojciech Laskowski,
   Spencer J. Sherwin, and Allan P. Engsig-Karup, "A p-Multigrid Accelerated Nodal Spectral
   Element Method for Free-Surface Incompressible Navier-Stokes Model of Nonlinear Water
   Waves", arXiv:2411.14977 (2024-11-22), https://arxiv.org/abs/2411.14977v1. Original paper
   copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and derivations translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original authors is implied. See README.md.
-/

import Papers.arxiv_2411_14977.GoverningEquations
import Papers.arxiv_2411_14977.SigmaTransform
import Papers.arxiv_2411_14977.AleEquivalence
import Papers.arxiv_2411_14977.TemporalAndWeakForm
import Papers.arxiv_2411_14977.SpectralElement2D
import Papers.arxiv_2411_14977.SpectralFiltering
import Papers.arxiv_2411_14977.PMultigrid
import Papers.arxiv_2411_14977.WaveBenchmarks

/-!
# A $p$-Multigrid Accelerated Nodal Spectral Element Method for Free-Surface
Incompressible Navier-Stokes Model of Nonlinear Water Waves

Formalization of Anders Melander, Wojciech Laskowski, Spencer J. Sherwin, and Allan P.
Engsig-Karup, *A $p$-Multigrid Accelerated Nodal Spectral Element Method for Free-Surface
Incompressible Navier-Stokes Model of Nonlinear Water Waves* (`arXiv:2411.14977v1`, 2024-11-22).

## Scope

All declarations in this library live inside `namespace Papers.arxiv_2411_14977` and are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `GoverningEquations`: 2D free-surface incompressible Navier-Stokes equations (`Eqs. 1–5`),
  kinematic/impermeability/free-surface boundary conditions, hydrostatic-dynamic pressure splitting,
  and intended-domain witnesses.
- `SigmaTransform`: vertical $\sigma$-coordinate diffeomorphism, inverse, Jacobians, metric
  derivatives (`Eqs. 6–16`), pullback laws for gradient/divergence/convective/Laplacian operators,
  and two-stage $\sigma$-Laplacian (`Eq. 32`).
- `AleEquivalence`: dynamic-pressure $\sigma$-momentum equivalence (`Eqs. 11b–c, 13b`), Arbitrary
  Lagrangian–Eulerian (`ALE`) forward/inverse/$\sigma$ formulations and equivalence (`Eqs. 17–25`),
  and compiled-source counterexamples for Formalization notes 1–3 (`Eqs. 11c, 13b, 32`).
- `TemporalAndWeakForm`: $s$-stage low-storage explicit Runge–Kutta (`LSERK`) recurrence (`Eq. 27`),
  Carpenter–Kennedy `RK54` consistency, mixed-stage dynamic-pressure Poisson BVP equivalence
  (`Eqs. 28–35`), weak kinematic free-surface and single/mixed-stage Laplacian identities
  (`Eqs. 36–44`), global matrix assembly (`Eq. 51`), and normal transformations (`Eqs. 65–69`).
- `SpectralElement2D`: orthonormal Legendre polynomials and Bonnet recurrence (`Eqs. 52–54`),
  symmetric Gauss–Lobatto–Legendre quadrature, modal/nodal Vandermonde matrices (`Eqs. 55–57`),
  Lagrange basis derivatives (`Eqs. 58`), and reference/element mass, advection, and stiffness
  matrices (`Eqs. 59–61`).
- `SpectralFiltering`: 1D and 2D exponential cutoff spectral filters (`Eqs. 62–64`) and
  compiled-source discrepancy witnesses for Subsections 4.3–4.4.
- `PMultigrid`: polynomial coarsening and 2D semi-coarsening hierarchies (`Eq. 70`), modal-nodal
  prolongation and transpose restriction operators (`Eqs. 71–76`), two-grid Galerkin V-cycle
  energy contraction, additive Schwarz smoothing (`Eqs. 77–79`), and preconditioned
  defect-correction (`PDC`, `Eq. 80`) / `GMRES` convergence and residual optimality.
- `WaveBenchmarks`: Battjes wave-steepness limit (`Eq. 82`), exact linear Airy progressive-wave
  solutions, submerged-bar benchmark parameters, $O(n)$ V-cycle work complexity bounds across
  mesh/order refinements, and $C^1$/$C^4$ relaxation-zone weight functions (`Appendix A`).

Numerical experiments in Section 6 that rely on external streamfunction solvers or empirical
MATLAB timing tables are outside formal proof scope; see `README.md` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_14977

end Papers.arxiv_2411_14977

end
