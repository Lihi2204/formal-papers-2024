# Numerical Solution of FDE-IVPs by Using Fractional HBVMs: The `fhbvm` Code

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Numerical solution of FDE-IVPs by using Fractional HBVMs: the fhbvm code*
- **Author(s)**: Luigi Brugnano, Gianmarco Gurioli, Felice Iavernaro
- **Copyright**: (c) 2024 Luigi Brugnano, Gianmarco Gurioli, Felice Iavernaro
- **Source**: https://arxiv.org/abs/2403.04916 (`arXiv:2403.04916v1`, 2024-03-07; staged source `fhbvm_code1.tex`); DOI: https://doi.org/10.1007/s11075-024-01884-y; *Numerical Algorithms* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, integral decompositions, Gauss–Jacobi
quadrature formulas, convergence and spectral amplification theorems, implementation identities,
and analytical benchmark solutions of `arXiv:2403.04916v1` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero assumed conjectures, and
zero external `megatheorem`s:

- **Formalized in full**:
  - Equivalence between Caputo fractional differential initial value problems of order
    $\alpha \in (0, 1)$ on $(0, T]$ and Riemann–Liouville Volterra integral equations on real
    Banach spaces, together with piecewise Volterra decompositions on general variable-step,
    geometrically graded, and uniform time meshes (Sections 1 and 2).
  - Orthonormality and $L^2(\omega)$ uniqueness of the shifted Jacobi polynomial basis
    $P_j(x) = \sqrt{\frac{2j+\alpha}{\alpha}}\,\overline{P}_j^{(\alpha-1, 0)}(2x - 1)$ on $[0, 1]$
    with weight $\omega(x) = \alpha(1 - x)^{\alpha - 1}$, endpoint identities
    $I^\alpha P_j(1) = J_j^\alpha(1) = \delta_{j 0} / \Gamma(\alpha + 1)$ (Remark 2), order-$2k$
    shifted Gauss–Jacobi quadrature, exact rescaled quadrature formulas for $I^\alpha P_j(c_i)$ and
    $J_j^\alpha(x)$ ($x \ge 1$, Section 3.2), and general nonsingularity of the FHBVM coefficient
    matrix $X_s^\alpha = \mathcal{P}_s^\top \Omega \mathcal{I}_s^\alpha$ for all $\alpha > 0$ and
    $s \le k$.
  - Quasi-polynomial local Caputo and Volterra approximations (Section 2.1), the fully discrete
    $\mathrm{FHBVM}(k, s)$ Butcher tableau (Definition 1), the bijective correspondence between
    $sm$-dimensional discrete Fourier solutions and $km$-dimensional Runge–Kutta stage solutions
    (Remark 3), the $\alpha = 1$ reduction to classical $\mathrm{HBVM}(k, s)$, Banach fixed-point
    contraction and global convergence under
    $h_n^\alpha L \|\mathcal{P}_s^\top \Omega\| \|\mathcal{I}_s^\alpha\| < 1$ (Theorem 2), and the
    $\lambda^{-1/\alpha}$ linear stepsize restriction.
  - Adaptive mesh-selection bounds $2 \le N < 4^{\ell - 1} M$ (Remark 4), existence, uniqueness,
    and global monotone convergence over $(1, +\infty)$ of the grading-ratio fixed-point iteration
    $r_{i+1} = \psi(r_i) = [1 + (r - 1)\beta]^{1/N}$ (Theorem 1), the $\ell = 2$ uniform fallback
    (Remark 5), and exact doubled-mesh node and total-time alignment on uniform and graded meshes
    ($\hat r = \sqrt{r}$, $\hat h_1 = h_1 (\sqrt{r} - 1)/(r - 1)$, Section 3.3).
  - Simplified Newton eigenspace decoupling, the blended linear system and splitting, equivalence
    of $L$-convergence and $A$-convergence on the open left half-plane $\mathbb{C}^-$, the exact
    eigenvalue formula $\frac{q(\lambda - \xi)^2}{\lambda(1 - q\xi)^2}$ for $I_s - \theta(q) M(q)$
    and the spectral maximum amplification formula
    $\rho^* = \max_{\lambda \in \sigma(X_s^\alpha)} \frac{|\lambda - \xi|^2}{2\xi |\lambda|}$
    (Theorem 4), the characterization of $L$-convergence via $\rho^* \le 1$ (Theorem 3), optimal
    parameter selection $\xi$, direct specializations to $X_s^\alpha$ for $\alpha > 0, s \le k$,
    the Kronecker-free $m \times s$ matrix blended update (Eq. (61), Remark 6), and concrete
    unconditional $L$-convergence proofs on $\mathrm{FHBVM}(k, 1)$ ($\alpha > 0$),
    $\mathrm{FHBVM}(k, 2)$ ($\alpha = 1$), and fractional $\mathrm{FHBVM}(2, 2)$ ($\alpha = 1/2$).
  - The work-precision accuracy metric `mescd`, Mittag-Leffler Caputo and Volterra eigenfunction
    identities, exact closed-form Caputo and Volterra IVP verifications for Benchmark Examples 1, 2,
    and 3, and $C^\infty$ smoothness, Jacobian formula, unique equilibrium, and closed-ball
    Lipschitz bounds for the Example 4 fractional Brusselator model (Section 4).
- **Outside formal scope**:
  - Empirical Matlab `fhbvm` and `flmm2` wall-clock timings, IEEE floating-point work-precision
    diagrams, and numerical error/phase-portrait plots reported in Section 4 (Figures 2–6) are
    experimental software benchmarks rather than mathematical theorems.

## Section-to-Module Mapping

| Paper Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1)–(4)) & Section 2 (Eqs. (5)–(13)) | `Papers/arxiv_2403_04916/PiecewiseVolterra.lean` | `IsCaputoIVPSolution`, `IsVolterraIVPSolution`, `isCaputoIVPSolution_iff_isVolterraIVPSolution`, `TimeMesh`, `volterra_piecewise_decomp`, `gradedMesh`, `volterra_graded_decomp`, `uniformMesh`, `volterra_uniform_decomp` |
| Sections 2.1, 2.2 & 3.2 (Eqs. (15)–(16), (23)–(25), (47)–(49), (52)) | `Papers/arxiv_2403_04916/JacobiQuadrature.lean` | `fhbvmWeight`, `fhbvmJacobiPoly`, `integral_fhbvmWeight_mul_fhbvmJacobiPoly`, `localFracIntegral_one`, `historyFracIntegral_one`, `fhbvmNode`, `fhbvmQuadWeight`, `localFracIntegral_fhbvmNode_eq_sum`, `historyFracIntegral_eq_sum_sub_sum`, `fhbvmXMatrix`, `isUnit_fhbvmXMatrix` |
| Section 2.1 (Eqs. (14)–(27)) | `Papers/arxiv_2403_04916/QuasiPolynomial.lean` | `vecFourierJacobiCoeff`, `caputoDeriv_localQuasiPoly`, `quasiPolyGradedHistory`, `quasiPolyUniformHistory`, `volterra_graded_quasiPoly_eq`, `volterra_uniform_quasiPoly_eq`, `quasiPolyGraded_step_update`, `quasiPolyUniform_step_update` |
| Sections 2.2 & 3.4 Part 1 (Eqs. (28)–(35), Definition 1, Eq. (50), Theorem 2) | `Papers/arxiv_2403_04916/DiscreteMethod.lean` | `fhbvmButcherTableau`, `fhbvmFourierSolutionEquivStageSolution`, `isFHBVMStageSolution_alpha_one_iff`, `fhbvmStepUpdate_alpha_one_eq_stageOut`, `contractingWith_fhbvmFixedPointMapNonauto`, `tendsto_fhbvmFixedPointIterNonauto`, `tendsto_fhbvmFixedPointIter`, `linearTest_matrix_spectralRadius_lt_one_iff` |
| Sections 3.1 & 3.3 (Eqs. (36)–(46), Theorem 1, Remarks 4–5) | `Papers/arxiv_2403_04916/AdaptiveMesh.lean` | `mixedRelErrorNorm`, `initialGradedStep`, `initialRatioGuess`, `gradedStepCount_bounds`, `meshRatioPsi`, `existsUnique_fixedPoint_meshRatioPsi`, `tendsto_meshRatioIter_meshRatioFixedPoint`, `adaptiveGradedMesh_exists_and_converges`, `uniformFallback_totalTime`, `uniformMesh_node_double`, `gradedMesh_node_double`, `gradedMesh_totalTime_double` |
| Section 3.4 Part 2 (Eqs. (51)–(60), Theorems 3–4) | `Papers/arxiv_2403_04916/BlendedIteration.lean` | `fhbvmNonlinearResidual`, `simplifiedNewtonMatrix`, `blendedMatrix`, `blendedIterMatrix_eq_smul`, `isLConvergentBlended_iff_isAConvergentBlended`, `spectrum_blendedIterMatrix`, `isGreatest_blendedRho_imagAxis`, `maxAmplificationFactor_eq_sup_spectrum`, `isLConvergentBlended_iff_maxAmplificationFactor_le_one`, `isLConvergentBlended_fhbvmXMatrix_iff_maxAmplificationFactor_le_one`, `optimalBlendedXi` |
| Section 3.4 Part 3 (Eq. (61), Remark 6) | `Papers/arxiv_2403_04916/BlendedImplementation.lean` | `blendedPrecondTheta`, `blendedNonlinearKroneckerStep`, `blendedNonlinearMatrixStep`, `vecLinearEquiv_blendedNonlinearMatrixStep`, `blendedSolverSwitchHolds`, `tendsto_fhbvmFixedPointIter_of_blendedSolverSwitchHolds`, `tendsto_fhbvmFixedPointIter_linear_of_blendedSolverSwitchHolds`, `isLConvergentBlended_fhbvmXMatrix_one`, `routhHurwitz_blended_finTwo`, `isLConvergentBlended_fhbvmXMatrix_alpha_one_two`, `isLConvergentBlended_fhbvmXMatrix_half_two_two` |
| Section 4 (Eqs. (62)–(65)) | `Papers/arxiv_2403_04916/NumericalExamples.lean` | `mescd`, `caputoDeriv_mittagLefflerOne_mul_rpow`, `isCaputoIVPSolution_example1`, `isVolterraIVPSolution_example1`, `isAutoCaputoIVPSolution_example2`, `isAutoVolterraIVPSolution_example2`, `isCaputoIVPSolution_example3`, `isVolterraIVPSolution_example3`, `brusselatorRHS`, `lipschitzOnWith_brusselatorRHS_closedBall` |
| Umbrella export | `Papers/arxiv_2403_04916.lean` | Re-exports all eight paper modules |
