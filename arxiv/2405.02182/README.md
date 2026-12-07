# Hybridizable Discontinuous Galerkin Methods for Solving the Two-Fluid Plasma Model (`arXiv:2405.02182`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations, stability theorems, HDG algebraic reductions,
and analytical PDE/dispersion models in Andrew Ho and Uri Shumlak,
*"Hybridizable discontinuous Galerkin methods for solving the two-fluid plasma model"*.

## Source & Attribution

- **Title**: *Hybridizable discontinuous Galerkin methods for solving the two-fluid plasma model*
- **Author(s)**: Andrew Ho, Uri Shumlak
- **Copyright**: Copyright © 2024 Andrew Ho, Uri Shumlak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.02182 (`arXiv:2405.02182v1`, 2024-05-03); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all mathematical derivations and claims in Sections 2–5 of
  `siam_tf_hdg_paper.tex`:
  1. The two-fluid plasma model equations, constitutive identities, ideal 16-component state map and
     its exact Fréchet derivative (`16 × 16` and `9 × 9` source Jacobians).
  2. Exact characteristic-polynomial factorization of the `16 × 16` source Jacobian via block
     triangularity and `SO(3)` magnetic-field alignment, discriminant factorization and positivity,
     and the Routh–Hurwitz pure-imaginary source eigenvalue theorem.
  3. Semi-discrete 1D Rusanov DG operator weak-form derivation, constant-mode consistency at
     $kh = 0$, and degree-0 eigencurve stability.
  4. HDG broken and skeleton spaces, exact `3 × 3` block Newton Schur complement equivalence and
     determinant factorization, element-block condensation sparsity, and Algorithm 1 equivalence.
  5. Right-handed face-frame `SO(3)` rotation (`n, b, n × b`), rotated diffusion flux decoupling,
     viscous stress tensor rotation invariance and normal DOF elimination (`42 → 34`).
  6. Section 4 analytical solutions (3D advection, diffusion, first-order and second-order wave
     equation equivalence) and Section 5 L/R circularly polarized dispersion comparison.
- **Outside mathematical theorem scope**: Empirical numerical convergence plots (Figs. 1, 3–8), RK4
  timestep ratio benchmarks, MPI scaling, and SymPy symbolic code-generation remarks are
  computational/validation artifacts containing no mathematical theorems to prove.
- **Source discrepancies**: Eleven typographical or local formula discrepancies in the source
  preprint are repaired sharply and paired with verified counterexamples in
  [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Key Results |
| :--- | :--- | :--- |
| [`Papers.arxiv_2405_02182`](Papers/arxiv_2405_02182/) | Full paper umbrella | Re-exports all seven modules |
| [`ModelDefs.lean`](Papers/arxiv_2405_02182/ModelDefs.lean) | §2 (`lines 85–177, 220–241, 271–276`), §5 (`780–784, 847–850`) | `TwoFluidParameters`, `IdealPlasmaFields`, `viscousStressTensor`, `dotProduct_fluidVelocity_lorentz`, `hasFDerivAt_idealSourceVec`, `sourceJacobian9`, `sourceJacobian16` |
| [`SourceCharpoly.lean`](Papers/arxiv_2405_02182/SourceCharpoly.lean) | §2 (`lines 259–300`) | `sourceJacobian16_charpoly`, `exists_specialOrthogonalGroup_mulVec_eq`, `sourceJacobian9_charpoly_aligned`, `sourceJacobian16_charpoly_factor` |
| [`SourceSpectrum.lean`](Papers/arxiv_2405_02182/SourceSpectrum.lean) | §2 (`lines 220–241, 301–358`) | `sourceCubic_discr_eq`, `gamma_poly_nonneg`, `sourceCubic_discr_nonneg`, `sourceCubic_roots_real_nonpos`, `sourceJacobian16_eigenvalues_pureImag`, `stabilityBenchmarkState_eigenvalues_pureImag` |
| [`SemiDiscreteDG.lean`](Papers/arxiv_2405_02182/SemiDiscreteDG.lean) | §2 (`lines 153–218, 249–258`) | `posDef_dgMassMatrix`, `semiDiscreteD_eq_weakForm`, `semiDiscreteD_constMode_zero_kh`, `semiDiscreteD_scalarOrderZero_re_le`, `erratum_line190_advection_index` |
| [`HDGSchur.lean`](Papers/arxiv_2405_02182/HDGSchur.lean) | §3 (`lines 373–563, 407`) | `hdgBrokenSpace`, `hdgSkeletonSpace`, `hdgNewtonMatrix_mulVec_iff_schur`, `det_hdgNewtonMatrix`, `hdgGamma_sparse`, `hdgSchurMatrix_faceBlock_sparse`, `alg1Matrix_eq_hdgSchurMatrix`, `alg1Rhs_repaired_eq_hdgSchurRhs` |
| [`FaceFluxRotation.lean`](Papers/arxiv_2405_02182/FaceFluxRotation.lean) | §3.2 (`lines 572–635`), Fig. `coord_system.pdf` | `faceRotationMatrix_mem_specialOrthogonalGroup`, `toFaceCoords_diffusionNormalStabFluxVec`, `diffusionNormalStabFlux_indep_tangential`, `toFaceCoords_viscousStressTensor_mulVec_normal`, `twoFluid_scalar_field_counts` |
| [`LinearPDESolutions.lean`](Papers/arxiv_2405_02182/LinearPDESolutions.lean) | §4 (`lines 645–717`), §5 (`lines 853–860`) | `advectionExact_solves_pde`, `diffusionExact_solves_pde`, `waveFirstOrder_implies_secondOrder`, `waveExact_solves_secondOrder`, `circularDispersionRel_iff_cubic`, `circularCutoff_iff_immobileIonCubic` |

## Refuted & Repaired Source Claims

All eleven documented source discrepancies are local typographical or formulation slips (Case 1)
repaired alongside the full downstream proofs; see [Formalization Notes](#formalization-notes) for exact line
references, repaired definitions, and counterexample declarations.

## Formalization Notes

Formalization notes and statement discrepancies identified against
`siam_tf_hdg_paper.tex` (`arXiv:2405.02182`, 2024-05-03). Each
item below is accompanied by a verified counterexample theorem under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and a sharp repaired formulation in the formalization.

1. **Advection matrix column index in semi-discrete DG operator (`siam_tf_hdg_paper.tex:190`)**:
   The displayed semi-discrete entry $\mat{D}_{a + b N, c + d N}$ writes the advection term as
   $J_{A,b,d} A_{a,b}$, contracting the trial index `c` into the species index `b` rather than
   $J_{A,b,d} A_{a,c}$ (`c` being the trial polynomial index). For polynomial bases with $M \ge 2$
   (verified on the affine basis $\phi = [1, \xi]$ on $[-1, 1]$ with $h = 2$), the literal formula
   disagrees with the mass-inverted weak form.
   - Counterexample: `Papers.arxiv_2405_02182.erratum_line190_advection_index`
   - Repaired definition and weak-form equivalence: `Papers.arxiv_2405_02182.semiDiscreteD`,
     `Papers.arxiv_2405_02182.semiDiscreteD_eq_weakForm`

2. **Omitted imaginary unit on longitudinal source-Jacobian eigenvalues (`siam_tf_hdg_paper.tex:264`)**:
   The displayed eigenvalue vector prints $\pm (\omega_p \tau) \sqrt{\omega_{p,i}^2 + \omega_{p,e}^2}$
   without the imaginary unit $j$ (or $i$). Because $\omega_p \tau > 0$ and
   $\omega_{p,i}^2 + \omega_{p,e}^2 > 0$ for physical states with positive densities, every
   eigenvalue of $\mat{J}_S$ has zero real part, so the positive real scalar value is not a root of
   the characteristic polynomial, whereas $\pm i (\omega_p \tau) \sqrt{\omega_{p,i}^2 + \omega_{p,e}^2}$
   are roots.
   - Counterexample: `Papers.arxiv_2405_02182.erratum_line264_missing_imag_unit`
   - Repaired root characterization:
     `Papers.arxiv_2405_02182.sourceJacobian16_charpoly_isRoot_longitudinal`

3. **Omitted square on constant term of transverse source cubic (`siam_tf_hdg_paper.tex:296-298`)**:
   The constant coefficient of the cubic in $z = (\lambda_S \delta_p / L)^2$ is printed as
   $(\omega_{p,e}^2 \omega_{c,i} + \mathrm{sign}(Z_i Z_e) \omega_{p,i}^2 \omega_{c,e}) (c_0 / V_A)^4$
   without the outer exponent $2$. Without the square, when $Z_i Z_e < 0$ and
   $\omega_{p,i}^2 \omega_{c,e} > \omega_{p,e}^2 \omega_{c,i}$, the constant term becomes strictly
   negative, yielding a strictly positive real root $r > 0$ (and hence non-imaginary $\lambda_S$).
   Restoring the square gives the exact characteristic polynomial of the $6 \times 6$ transverse block.
   - Counterexample: `Papers.arxiv_2405_02182.erratum_line297_literalSourceCubic_positive_root`
   - Repaired cubic and factorization: `Papers.arxiv_2405_02182.sourceCubic`,
     `Papers.arxiv_2405_02182.sourceJacobian9_charpoly_aligned`

4. **Omitted cross term in discriminant factorization (`siam_tf_hdg_paper.tex:334`)**:
   The discriminant identity in line 334 drops the term
   $+ 2 \omega_{c,i} \omega_{c,e} (\omega_{c,i} + \omega_{c,e})^2$ inside the factor multiplying
   $\Gamma_a \Gamma_b \omega_{c,i} \omega_{c,e}$. On valid opposite-charge plasma parameters, the
   literal expression disagrees with the cubic discriminant $\Delta$. Restoring this term yields an
   exact polynomial identity matching `Cubic.discr`.
   - Counterexample: `Papers.arxiv_2405_02182.erratum_line334_literal_discriminant_mismatch`
   - Repaired factorization: `Papers.arxiv_2405_02182.sourceCubic_discr_eq`

5. **Omitted square on $(\Gamma_b - 1)$ in discriminant sufficiency condition (`siam_tf_hdg_paper.tex:342`)**:
   Line 342 prints the sufficient inequality for $\Delta \ge 0$ as
   $\Gamma_a \Gamma_b (19 + 12(\Gamma_a + \Gamma_b)) + (\Gamma_a - 1)^2 + (\Gamma_b - 1) \ge 1$
   without the exponent $2$ on $(\Gamma_b - 1)$. At $(\Gamma_a, \Gamma_b) = (1, 1/100)$ (realized by
   physical opposite-charge parameters with $\Delta > 0$), the literal left-hand side evaluates below
   `1`. With the square restored, the inequality holds unconditionally for all
   $\Gamma_a, \Gamma_b \ge 0$, with equality solely at $(1, 0)$ and $(0, 1)$, matching the quadratic
   formula in line 346.
   - Counterexample: `Papers.arxiv_2405_02182.erratum_line342_literal_gamma_cond_false`
   - Repaired inequality and equality characterization: `Papers.arxiv_2405_02182.gamma_poly_nonneg`,
     `Papers.arxiv_2405_02182.gamma_poly_eq_one_iff`

6. **Sign of roots for Hurwitz quadratic case (`siam_tf_hdg_paper.tex:354`)**:
   In the $a_0 = 0$ branch ($z^2 + a_2 z + a_1 = 0$ with $a_1, a_2 > 0$), line 354 writes that all
   roots have a `"strictly non-negative real component"`, whereas Hurwitz stability for
   $a_1 > 0, a_2 > 0$ forces strictly negative real parts $\Re(z) < 0$.
   - Counterexample and sharp statement: `Papers.arxiv_2405_02182.erratum_line354_hurwitz_sign`

7. **Omitted charge density factor $\rho_c$ in $\theta$ divergence-cleaning source (`siam_tf_hdg_paper.tex:407`)**:
   In the method-of-lines source vector $\vec{S}$ at line 407, the last component is printed as
   $\frac{1}{c_h^2} \partial_t \theta + c_p \theta + \frac{c_0^2 L}{V_A^2 \delta_p}$, omitting the
   factor $\rho_c$ present in the governing Maxwell–GLM equation at line 121. Under quasi-neutrality
   ($\rho_c = 0$) with physical parameters, the governing $\theta$ source term vanishes while the
   literal line 407 source remains strictly positive.
   - Counterexample: `Papers.arxiv_2405_02182.erratum_line407_theta_source`
   - Exact comparison: `Papers.arxiv_2405_02182.thetaSourceLine121_eq_zero_of_chargeNeutral`

8. **Algorithm 1 missing right-hand-side update $-C_j \vec{\xi}_i$ (`siam_tf_hdg_paper.tex:539`)**:
   When assembling the Schur complement right-hand side $\vec{b} = \begin{bmatrix} -\vec{g} + C A^{-1} f \\ -\vec{h} + G A^{-1} f \end{bmatrix}$
   with $\vec{\xi}_i = -A_i^{-1} f_i$, Algorithm 1 subtracts $G \vec{\xi}_i$ (line 533) but omits
   subtracting $C_j \vec{\xi}_i$ from the skeleton rows of $\vec{b}$. Consequently, on a
   non-degenerate coupled element/face system, literal Algorithm 1 fails to match the true Schur RHS
   and produces an increment failing the $3 \times 3$ Newton system.
   - Counterexample: `Papers.arxiv_2405_02182.erratum_alg1_missing_C_xi`
   - Repaired assembly and equivalence: `Papers.arxiv_2405_02182.alg1RhsRepaired`,
     `Papers.arxiv_2405_02182.alg1Rhs_repaired_eq_hdgSchurRhs`

9. **Algorithm 1 missing $(\lambda, u)$ Schur coupling update $-C_j \Omega_i$ (`siam_tf_hdg_paper.tex:519-540`)**:
   When external scalar-coupling variables $\vec{u}$ enter the interior residual ($\mat{E} \neq 0$,
   so $\Omega_i = A_i^{-1} E_i \neq 0$), the $(\lambda, u)$ block of the Schur matrix is
   $F - C A^{-1} E$. Algorithm 1 adds $F$ in line 527 but omits subtracting $C_j \Omega_i$ from $S$.
   (When $E = 0$, the matrix blocks coincide; when $E \neq 0$, the literal Algorithm 1 matrix
   disagrees with the Schur complement.)
   - Counterexample: `Papers.arxiv_2405_02182.erratum_alg1_missing_C_omega`
   - Repaired matrix assembly and equivalence: `Papers.arxiv_2405_02182.alg1Matrix`,
     `Papers.arxiv_2405_02182.alg1Matrix_eq_hdgSchurMatrix`

10. **Isotropic vs. normal-only stabilization in rotated diffusion numerical flux (`siam_tf_hdg_paper.tex:628-629`)**:
    Rotating the literal isotropic stabilization flux $-\lambda_\phi \hat{n}^- + \tau (q_{\vec{\gamma}}^- - \lambda_{\vec{\gamma}})$
    of line 604 into the face frame `(n, b, t)` retains tangential penalty components
    $\tau (q_{\gamma_b}^- - \lambda_{\gamma_b})$ and $\tau (q_{\gamma_t}^- - \lambda_{\gamma_t})$, which
    are nonzero whenever $\tau > 0$ and the tangential jump is nonzero. Projecting stabilization onto
    the face normal ($\tau (n \cdot (q_{\vec{\gamma}}^- - \lambda_{\vec{\gamma}})) n$) eliminates both
    tangential entries identically and ensures independence of tangential $\lambda_\gamma$ DOFs.
    - Counterexamples: `Papers.arxiv_2405_02182.erratum_line628_tangential_flux_nonzero`,
      `Papers.arxiv_2405_02182.erratum_line629_tangent_flux_nonzero`
    - Repaired normal-stabilized flux: `Papers.arxiv_2405_02182.diffusionNormalStabFluxVec`,
      `Papers.arxiv_2405_02182.toFaceCoords_diffusionNormalStabFluxVec`

11. **Duplicate $\sin(2\pi x)$ in 3D linear diffusion analytical solution (`siam_tf_hdg_paper.tex:675`)**:
    The displayed exact solution $q_a(x, y, z, t) = \exp(-3 (2\pi)^2 k t) \sin(2\pi x) \sin(2\pi x) \sin(2\pi z)$
    prints $\sin(2\pi x)$ twice instead of $\sin(2\pi x) \sin(2\pi y) \sin(2\pi z)$. For $k \neq 0$,
    the literal formula fails the diffusion PDE $\partial_t q - k \Delta q = 0$ (e.g., at $(0, 0, 1/4)$
    at $t = 0$, giving residual $-8\pi^2 k \neq 0$). Replacing the middle factor with $\sin(2\pi y)$
    solves both the second-order PDE and its first-order HDG system.
    - Counterexample: `Papers.arxiv_2405_02182.erratum_line675_diffusionLiteral_fails_pde`
    - Repaired analytical solution: `Papers.arxiv_2405_02182.diffusionExact`,
      `Papers.arxiv_2405_02182.diffusionExact_solves_pde`
