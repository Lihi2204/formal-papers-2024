module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models",
   arXiv:2409.08793, https://arxiv.org/abs/2409.08793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08793.FOM
public import Papers.arxiv_2409_08793.GPOD
public import Papers.arxiv_2409_08793.LPOD
public import Papers.arxiv_2409_08793.LOPODKernel
public import Papers.arxiv_2409_08793.LOPODMatrix
public import Papers.arxiv_2409_08793.ROM
public import Papers.arxiv_2409_08793.SparsityAndError
public import Papers.arxiv_2409_08793.AdvectionDiffusion2D
public import Papers.arxiv_2409_08793.AdvectionDiffusion2DROM
public import Papers.arxiv_2409_08793.Witnesses

/-!
# Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models

Lean 4 formalization of the mathematical theory in Toby van Gastelen, Wouter Edeling, and
Benjamin Sanderse, *Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models*
(`arXiv:2409.08793`, staged revision `2025-11-06`, `math.NA`, 2025; Creative Commons Attribution
4.0 International, CC BY 4.0), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Scope and Mathematical Coverage

This formalization covers all analytical definitions, matrix identities, variational optimality
characterizations, energy conservation and dissipation proofs, sparsity bounds, error
decompositions, and partition-of-unity constructions across Sections 2–5 and Appendix A:

* **`Papers.arxiv_2409_08793.FOM` (Section 2 — Full-Order Model)**:
  Continuous 1D periodic linear advection `∂_t u + c ∂_x u = 0`, skew-symmetry of `∂_x` via
  periodic integration by parts, continuous kinetic energy conservation `dE/dt = 0`, periodic
  second-order central-difference matrix `D = -Dᵀ`, and semi-discrete FOM kinetic energy
  conservation `dE_h/dt = 0`.
* **`Papers.arxiv_2409_08793.GPOD` (Section 3.1 — Space-Global POD)**:
  Piecewise-constant finite-difference box basis `fdBoxBasis`, `L²` orthogonality, snapshot matrix
  `gpodSnapshotMatrix`, truncated-SVD / Eckart–Young Frobenius optimality
  `gpod_eckart_young_optimality` and attainment `exists_gpodBasis_eq_truncatedSVD`, connection to
  `ReducedOrder.podProject`, and `L²` orthogonality of reconstructed G-POD modes.
* **`Papers.arxiv_2409_08793.LPOD` (Section 3.2 — Non-Overlapping Space-Local POD)**:
  Vector/matrix reshaping equivalence `reshapeEquiv`, local box basis `lpodBoxBasis`, stacked local
  snapshot matrix `lpodSnapshotMatrix` (`X_ℓ`), Frobenius-norm invariance, shared-basis
  Eckart–Young optimality `lpod_eckart_young_optimality`, Kronecker block-diagonal lift
  `Γ = I_I ⊗ Γhat`, global orthonormality `Γᵀ Γ = 1`, and `L²` orthogonality of local modes.
* **`Papers.arxiv_2409_08793.LOPODKernel` (Section 3.3 — 1D Overlapping LO-POD Kernel)**:
  `C¹` sine-squared kernel `unitSinKernel`, equivalence with the source formula, periodic
  shifted partition of unity `∑_i k_i(x) = 1`, continuous post-processing `lopodPostProcessCoeff`,
  and exact recovery of cellwise midpoint integration on finite-difference box expansions.
* **`Papers.arxiv_2409_08793.LOPODMatrix` (Section 3.3 — LO-POD Lift & Gram Matrix)**:
  Overlapping lift matrix `lopodLiftMatrix`, block-Kronecker Gram decomposition
  `Γᵀ Γ = I_I ⊗ (Γhatᵀ Γhat) + S_+ ⊗ (Γhat_Rᵀ Γhat_L) + S_+ᵀ ⊗ (Γhat_Lᵀ Γhat_R)`,
  non-orthonormality even when `Γhatᵀ Γhat = 1`, and equivalence between `(Γᵀ Γ) a_ℓ = Γᵀ u`
  and Euclidean least-squares minimization `Matrix.IsLeastSquaresSol`.
* **`Papers.arxiv_2409_08793.ROM` (Section 4 — Energy-Conserving Galerkin ROM)**:
  Gram matrix `S = Φᵀ Φ`, positive definiteness under injective column action, oblique/orthogonal
  basis projector `P = Φ S⁻¹ Φᵀ` (`P² = P`, `Pᵀ = P`, `P Φ = Φ`), equivalence between Galerkin
  residual orthogonality `S⁻¹ Φᵀ r(Φ a) = 0` and `da^ROM/dt = -c S⁻¹ A a^ROM` (`A = Φᵀ D Φ`),
  exact semi-discrete ROM energy conservation `dE_r^ROM/dt = 0` for both orthogonal (G-POD, L-POD)
  and non-orthogonal (LO-POD) bases, and discrete-time Crank–Nicolson energy conservation.
* **`Papers.arxiv_2409_08793.SparsityAndError` (Sections 4.2 & 5.1–5.4)**:
  Exact nonzero-entry bounds (`≤ 3 q² I` for 1D L-POD, `≤ 5 q² I` for 1D LO-POD, and
  `≤ 5 q² I_x I_y` for 2D L-POD), solution/ROM/projection error decomposition and Pythagorean
  orthogonality, trajectory equivalence between the Galerkin ROM and the projected-operator FOM
  `du/dt = -c (P D P) u`, skew-symmetry of `P D P`, and Euclidean operator-norm/eigenvalue bounds.
* **`Papers.arxiv_2409_08793.AdvectionDiffusion2D` (Section 5.5 & Appendix A)**:
  Continuous and semi-discrete 2D periodic advection-diffusion energy dissipation (`dE/dt ≤ 0`
  for divergence-free velocity and `ν ≥ 0`, with exact conservation at `ν = 0`), closed-form
  matrix-exponential global IVP existence and uniqueness (`advectionDiffusionFOMExpSol`,
  `existsUnique_isAdvectionDiffusionFOMSol`), divergence-free 2D test velocity
  `(cos(x - y), cos(x - y))`, smooth normalized bump function `normalizedBump` via
  `expNegInvGlue`, and 2D tensor-product periodic partition of unity `∑_i k_i(x, y) = 1`.
* **`Papers.arxiv_2409_08793.AdvectionDiffusion2DROM` (Sections 4 & 5.5)**:
  Semi-discrete 2D advection-diffusion Galerkin ROM reduction
  `romAdvectionDiffusionEvolutionMatrix`, closed-form matrix-exponential global IVP existence and
  uniqueness (`advectionDiffusionROMExpSol`, `existsUnique_isAdvectionDiffusionROMSol`), 2D ROM
  energy dissipation and zero-viscosity conservation, and projected 2D operator trajectory
  equivalence.
* **`Papers.arxiv_2409_08793.Witnesses`**:
  Concrete non-vacuity witnesses instantiating overlapping LO-POD (`N = 6, r = 3`), orthonormal
  L-POD/G-POD (`N = 4, r = 2`), matrix-exponential trajectories, Crank–Nicolson steps, and
  partition-of-unity recovery.

Numerical benchmark timings, empirical Runge–Kutta trajectory plots, and the unreduced 2D
Kolmogorov-flow snapshot experiments in Sections 5.1–5.6 and Appendices B–C are empirical
simulation studies rather than mathematical theorems and are outside formalization scope.
-/

@[expose] public section

namespace Papers.arxiv_2409_08793

end Papers.arxiv_2409_08793
