# Using the Transport of Intensity and the Transport of Phase Equation for Phase Retrieval (`arXiv:2406.14143`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory in Clemens Kirisits, Kemal Raik, Otmar Scherzer, Christina Strohmenger, and Jikai Yan, *"Using the Transport of Intensity and the Transport of Phase Equation for Phase Retrieval"* (`arXiv:2406.14143`, 2024).

## Source & Attribution

- **Title**: *Using the Transport of Intensity and the Transport of Phase Equation for Phase Retrieval*
- **Author(s)**: Clemens Kirisits, Kemal Raik, Otmar Scherzer, Christina Strohmenger, Jikai Yan
- **Copyright**: Copyright © 2024 Clemens Kirisits, Kemal Raik, Otmar Scherzer, Christina Strohmenger, Jikai Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14143 (`arXiv:2406.14143v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Every definition, lemma, and theorem is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Covered Analytical Content**:
  - **Section 1 (Introduction)**: Computational domain $\Omega = [0,1]^3$, slices $\Omega_z$, boundary $\Gamma = \bigcup_{z \in [0,1]} \Gamma_z$, and the Case 1 (slice-by-slice TIE with $\Gamma_z$ boundary data) vs. Case 2 (single-slice TIE on $\Omega_0$ coupled with 3D TPE propagation) reconstruction regimes.
  - **Section 2 (Mathematical Modelling)**:
    - Section 2.1: Reduction of the 3D scalar wave equation to the Helmholtz equation under time-harmonic waves, paraxial ansatz $u_0(\mathbf{x}, z) = A(\mathbf{x}, z)e^{-ikz}$, exact reduced equation $\Delta_{\mathbf{x}} A + A_{zz} - 2ikA_z = 0$, and paraxial approximation error $-A_{zz}$.
    - Section 2.2: Polar representation $A = \sqrt{I} e^{i\phi}$ ($I > 0$), equivalence of the paraxial Helmholtz equation with the coupled Transport of Intensity Equation (TIE) and Transport of Phase Equation (TPE), auxiliary intensity quantity $\hat{I} = \Delta_{\mathbf{x}}(\sqrt{I})/\sqrt{I}$, and Teague's auxiliary Poisson equation $\Delta_{\mathbf{x}}\psi = k I_z$.
    - Section 2.3: Decomposition of $A_{zz}$ into phase-aligned real and imaginary modeling errors $M_{\mathrm{TPE}}$ and $M_{\mathrm{TIE}}$, and vanishing criteria when $I_z = 0$ and $I_{zz} = 0$.
  - **Section 3 (Solving the TIE)**: 2D elliptic Dirichlet boundary-value problem on $\Omega_z$, constant-intensity reduction to $\Delta_{\mathbf{x}}\phi = 0$, exact plane-wave and $z = 0$ Gaussian-beam solutions, collapse to $\phi \equiv 0$ under homogeneous Dirichlet data $\phi|_{\Gamma_0} = 0$, and boundary-mismatch demonstrations.
  - **Section 4 (Solving the TPE)**:
    - Section 4.1: Method of characteristics for the first-order Hamilton–Jacobi PDE $F(p,q,r,s,x,y,z) = 2kr - (p^2+q^2) + \hat{I}(x,y,z) = 0$, noncharacteristic condition $\partial_r F = 2k \neq 0$, explicit third-order partial derivatives $-\hat{I}_x, -\hat{I}_y, -\hat{I}_z$, constancy of $F$ along characteristics, derivation of the 7-component characteristic ODEs from $C^2$ TPE solutions, local existence via Picard–Lindelöf, explicit straight-line solutions for transversely constant intensity, and the closed-form characteristic ODE system for Gaussian beams.
    - Section 4.2.1: Regularized viscosity approximation BVP for TPE with $\epsilon \Delta_{\mathbf{x}}\phi^\epsilon$, the Cole–Hopf transformation $\phi^\epsilon = \epsilon \log \psi^\epsilon$ linearizing the PDE into $2k \psi^\epsilon_z - \epsilon \Delta_{\mathbf{x}}\psi^\epsilon + \frac{\hat{I}}{\epsilon} \psi^\epsilon = 0$, non-degenerate 3D analytical satisfaction, and Example 4.1 (Gaussian beam viscosity BVP and lateral boundary mismatch).
- **Out of Scope**: Finite-difference / FFT discretization algorithms, numerical error tables, and experimental plots in Sections 3.1, 3.2, 4.1.2, 4.2.2, and 5 are numerical implementation experiments rather than symbolic mathematical theorems.

## Module Architecture

| Module | Source Sections & Labels | Main Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2406_14143/Basic.lean`](Papers/arxiv_2406_14143/Basic.lean) | Sec. 1–2 | Transverse/longitudinal differential operators (`partialXY`, `divXY`, `derivZ`, `derivZZ`, `Δ`, `∇`), domains (`unitCube`, `omegaSlice`, `gammaSlice`, `lateralBoundary`), PDE predicates (`SolvesWaveEqAt`, `SolvesHelmholtzAt`, `SolvesParaxialHelmholtzAt`, `SolvesTIEAt`, `SolvesTeaguePoissonAt`, `SolvesTPEAt`), `intensityHat` |
| [`Papers/arxiv_2406_14143/Derivation.lean`](Papers/arxiv_2406_14143/Derivation.lean) | Sec. 2.1–2.3 | `solvesWaveEqAt_timeHarmonic`, `solvesHelmholtzAt_paraxialAnsatz_iff`, `paraxial_approximation_error_eq`, `norm_paraxial_error_le`, `intensityHat_eq_laplacian_sub_sq_grad`, `solvesParaxialHelmholtzAt_polar_iff`, `teague_poisson_iff_solvesTIEAt`, `modelingErrorTPE`, `modelingErrorTIE`, `derivZZ_polar_eq` |
| [`Papers/arxiv_2406_14143/PlaneWave.lean`](Papers/arxiv_2406_14143/PlaneWave.lean) | Sec. 2.2, 3.1 | `planeWaveField`, `planeWavePhase`, `planeWaveField_solvesParaxialHelmholtz`, `solvesTIEAt_iff_harmonic_of_const_intensity`, `planeWavePhase_solvesTIE`, `planeWavePhase_solvesTPE`, boundary mismatch lemmas on $\Gamma_0$ |
| [`Papers/arxiv_2406_14143/GaussianBeam.lean`](Papers/arxiv_2406_14143/GaussianBeam.lean) | Sec. 2.2, 3.2, 4.1 | `gaussianBeamQ`, `gaussianBeamWaist`, `gaussianBeamRadius`, `gaussianBeamField`, `gaussianBeamIntensity`, `gaussianBeamPhase`, `gaussianBeamField_solvesParaxialHelmholtz`, `intensityHat_gaussianBeam`, `gaussianBeam_solvesTPE`, `gaussianBeam_solvesTIE` |
| [`Papers/arxiv_2406_14143/ViscosityColeHopf.lean`](Papers/arxiv_2406_14143/ViscosityColeHopf.lean) | Sec. 4.2.1 | `SolvesViscousTPEAt`, `SolvesViscousTPEBVP`, `SolvesColeHopfLinearAt`, `SolvesColeHopfLinearBVP`, `coleHopfPhase`, `solvesViscousTPEAt_coleHopf_iff`, `solvesViscousTPEBVP_coleHopf_iff`, `exists_viscousTPEBVP_and_coleHopfLinearBVP` |
| [`Papers/arxiv_2406_14143/CharacteristicTPE.lean`](Papers/arxiv_2406_14143/CharacteristicTPE.lean) | Sec. 4.1 | `tpeHamiltonian`, `tpeHamiltonian_eq_zero_iff_solvesTPEAt`, `deriv_r_tpeHamiltonian`, `IsTPECharacteristic`, `neg_partialXY_zero_intensityHat_eq`, `neg_partialXY_one_intensityHat_eq`, `neg_derivZ_intensityHat_eq`, `tpeHamiltonian_const_along_characteristic`, `characteristic_of_solvesTPE`, `exists_local_characteristic_solution` |
| [`Papers/arxiv_2406_14143/CharacteristicExamples.lean`](Papers/arxiv_2406_14143/CharacteristicExamples.lean) | Sec. 4.1 | `uniformIntensityCharX`/`Y`/`Z`/`S`, `uniformIntensityChar_solves`, `affineUniformPhase`, `affineUniformPhase_solvesTPE`, `gaussianBeamCharRHS_p`/`q`/`r`, `gaussianBeam_characteristic_rhs_eq`, `gaussianBeam_satisfies_characteristic` |
| [`Papers/arxiv_2406_14143/BoundaryAndExamples.lean`](Papers/arxiv_2406_14143/BoundaryAndExamples.lean) | Sec. 1, 3.1, 3.2, 4.2.1 | `SolvesTIEDirichletBVP`, `planeWavePhase_solvesTIEDirichletBVP`, `zero_solvesTIEDirichletBVP_const_intensity`, `gaussianBeamPhase_solvesTIEDirichletBVP`, `zero_solvesTIEDirichletBVP_gaussianBeam_at_zero`, `viscousGaussianBeamExampleBVP`, `viscousGaussianBeamExample_iff_viscousTPEBVP`, `case1_planeWave_slice_reconstruction`, `case2_hybrid_tie_tpe_reconstruction` |
| [`Papers/arxiv_2406_14143.lean`](Papers/arxiv_2406_14143/) | Top-level export | Re-exports all eight modules above |
