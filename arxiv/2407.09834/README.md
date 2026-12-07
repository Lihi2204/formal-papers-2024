# Formalization of *Analysis of time-harmonic electromagnetic problems with elliptic material coefficients*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and results of Patrick Ciarlet Jr. and Axel Modave (`arXiv:2407.09834`). All formalized declarations are proved in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`) via the umbrella module `Papers.arxiv_2407_09834`.

## Source & Attribution

- **Title**: *Analysis of time-harmonic electromagnetic problems with elliptic material coefficients*
- **Author(s)**: Patrick Ciarlet, Axel Modave
- **Copyright**: Copyright © 2024 Patrick Ciarlet, Axel Modave (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.09834 (`arXiv:2407.09834v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Boundaries

- **Formalized in Lean with standard axioms**:
  - **Section 2** (`2_model.tex`): first-order time-harmonic Maxwell system, algebraic and weak elimination of the magnetic field $\mathbf{h}$ into the $\mathbf{e}$-formulation, tangential plane projector $I_3 - \mathbf{n} \otimes \mathbf{n}$, and equivalence between the impedance and Robin boundary conditions.
  - **Section 3** (`3_fields.tex`): $L^\infty$ tensor norms via the $\ell^2$ matrix operator norm, elliptic tensor fields, ellipticity directions, $\Theta$-sets, simultaneous ellipticity, pointwise invertibility, one-dimensional scalar reduction, scalar ellipticity and $\Theta$-set phase characterizations (including real, imaginary, and first-quadrant sectors), normal and Hermitian eigenvalue characterizations, inversion, complex scaling, eigenvalue half-plane/sector localization, and $L^2$ coercivity and boundedness.
  - **Section 4** (`4_problems.tex`): Geometric Hypothesis I (`IsDomainGeomI`) and the $C^2$ branch of Geometric Hypothesis II (`IsDomainGeomC2`), complex Hilbert spaces $\mathbf{H}(\mathrm{curl}, \Omega)$, $\mathbf{H}_0(\mathrm{curl}, \Omega)$, and $\mathbf{H}^+(\mathrm{curl}, \Omega)$, measurable tangent frames with pointwise and $L^2$ Parseval identities, Dirichlet/Neumann/Robin sesquilinear forms and right-hand functionals, abstract Hadamard and Fredholm well-posedness, abstract Fredholm-alternative consequences, rotated Gårding-to-Fredholm and complex Lax–Milgram stability, coercivity and Hadamard well-posedness of all three formulations under simultaneous ellipticity, non-Hermitian/non-normal unit-ball witnesses, and lossless non-coercivity sharpness.
  - **Section 5** (`5_applications.tex`): isotropic lossy media (Dirichlet, Neumann, and Robin directional coercivity, sharp $\Theta$-set intersections, homogeneous coercivity constants), geometric media on spherical annuli (explicit unitary diagonalization, radial blow-up push-forward, singular cloak non-ellipticity, regularized cloak ellipticity, spherical PML counterexample and repaired ellipticity criteria), and gyrotropic media (unitary diagonalization, Hermitian positive-definiteness criterion, magnetized ferrite characterization, and multi-species collisional cold-plasma coercivity and Hadamard well-posedness).

- **External literature results not formalized**:
  - **Section 4.1 trace surjectivity and polyhedral Geometry II**: Buffa–Costabel–Sheen surjectivity of $\gamma^T$ and $\pi^T$ from $\mathbf{H}(\mathrm{curl},\Omega)$ onto $\mathbf{H}^{-1/2}_\parallel(\mathrm{div}_\Gamma, \Gamma)$ and $\mathbf{H}^{-1/2}_\perp(\mathrm{curl}_\Gamma, \Gamma)$, dual surface operators ($\nabla_\Gamma, \mathrm{curl}_\Gamma, \mathrm{div}_\Gamma$), and the non-pathological polyhedral branch of Hypothesis Geometry II (Buffa–Costabel–Schwab); `IsDomainGeomC2` models the $C^2$ branch via $C^2$-Hölder boundary charts.
  - **Sections 4.2–4.3 cited Maxwell regularity/well-posedness**: Chicaud et al. Theorem 5.1 (equivalence between Robin differential and variational formulations under Medium II regularity hypotheses), Chicaud et al. Theorems 5.3 and 4.2 (Fredholm well-posedness of the Dirichlet, Neumann, and Robin Maxwell problems on Lipschitz/$C^2$ domains), Vogelsang's strong unique continuation principle for real symmetric positive definite tensors, and Back et al.'s Landau-damped cold-plasma remark in Section 5.3. Instead, `MaxwellProblems.lean` formalizes the abstract Fredholm-alternative, rotated-Gårding, and Lax–Milgram machinery and proves unconditional coercivity and Hadamard well-posedness for all three formulations.

- **Source discrepancies**: Two statement discrepancies found in the compiled preprint (`Proposition 3.11(a)–(b)` and the Section 5.2 spherical PML global ellipticity claim) are refuted by compiling Lean counterexamples on canonical carriers and replaced by sharp repaired theorems; see [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Source Section | Content | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| §2 (`2_model.tex`) | First-order Maxwell system, $\mathbf{e}$-elimination, Robin BC | [`MaxwellSpaces.lean`](Papers/arxiv_2407_09834/MaxwellSpaces.lean) | `IsFirstOrderMaxwellPointwise`, `eFormulation_of_firstOrderMaxwell_pointwise`, `maxwell_firstOrder_to_weakEFormulation`, `tangentProjMatrix3_mulVec_eq_cross`, `robinBC_of_impedanceBC` |
| §§3.1, 3.3.2 (`3_fields.tex`) | General $L^\infty$ elliptic tensors, $\Theta$-sets, inversion, scaling, eigenvalues, $L^2$ bounds | [`TensorFields.lean`](Papers/arxiv_2407_09834/TensorFields.lean) | `MemTensorLInfOn`, `tensorLInfNormOn`, `IsEllipticityDirectionWithOn`, `IsEllipticTensorOn`, `thetaSetOn`, `IsSimultaneouslyEllipticOn`, `ae_isUnit_of_isEllipticityDirectionWithOn`, `isEllipticityDirectionWithOn_inv`, `thetaSetOn_inv`, `isEllipticityDirectionWithOn_smul`, `eigenvalue_bounds_of_isEllipticityDirectionWithOn`, `l2_coercivity_and_boundedness` |
| §§3.2, 3.3.1 (`3_fields.tex`) | Elliptic scalar fields, $\Theta$-set formulas, normal & Hermitian tensors, Prop. 3.11 repair | [`ScalarAndNormalFields.lean`](Papers/arxiv_2407_09834/ScalarAndNormalFields.lean) | `MemScalarLInfOn`, `scalarEssInfOn`, `IsEllipticScalarOn`, `thetaSetScalarOn`, `ellipticScalarOn_iff_essInf_and_angle`, `thetaSetScalarOn_case1`–`thetaSetScalarOn_case3`, `isEllipticityDirectionWithOn_iff_normal_eigenvalues`, `prop_3_11_counterexample`, `ellipticNormalTensorOn_iff_eigenvalue_lower_bound_and_angle`, `ellipticHermitianOn_iff`, `thetaSetOn_hermitian_pos`, `thetaSetOn_hermitian_neg` |
| §4.1 (`4_problems.tex`) | Geometric hypotheses, $\mathbf{H}(\mathrm{curl}, \Omega)$, $\mathbf{H}_0(\mathrm{curl}, \Omega)$, $\mathbf{H}^+(\mathrm{curl}, \Omega)$, tangent frames | [`MaxwellSpaces.lean`](Papers/arxiv_2407_09834/MaxwellSpaces.lean) | `IsDomainGeomI`, `isDomainGeomI_ball3`, `IsDomainGeomC2`, `isDomainGeomC2_ball3`, `HCurlSpace`, `H0CurlSpace`, `HPlusCurlSpace`, `h0CurlToHPlusCurl`, `canonicalTangentVec1`, `canonicalTangentVec2`, `tangentCoords`, `norm_boundaryTangentCoordsCLM_apply` |
| §§4.2–4.4 (`4_problems.tex`) | Variational forms, Hadamard/Fredholm well-posedness, coercivity, witnesses & sharpness | [`MaxwellProblems.lean`](Papers/arxiv_2407_09834/MaxwellProblems.lean) | `dirichletForm`, `neumannForm`, `robinForm`, `dirichletRHS`, `neumannRHS`, `robinRHS`, `IsHadamardWellPosed`, `IsFredholmWellPosed`, `isFredholmWellPosed_properties`, `hadamardWellPosed_of_isFredholmWellPosed_of_injective`, `isFredholmWellPosed_of_rotated_garding`, `IsSesqCoerciveDir`, `hadamardWellPosed_of_isSesqCoerciveDir`, `isSesqCoerciveDir_dirichletForm`, `isSesqCoerciveDir_neumannForm`, `isSesqCoerciveDir_robinForm`, `unitBall_lossy_nonNormal_wellPosed`, `not_isFormCoercive_dirichletForm_lossless_unitBall` |
| §5.1 (`5_applications.tex`) | Isotropic lossy media (Dirichlet/Neumann/Robin coercivity, $\Theta$-sets) | [`IsotropicLossy.lean`](Papers/arxiv_2407_09834/IsotropicLossy.lean) | `isoTensor`, `lossyPermittivity`, `isotropicLossy_dirichlet_neumann_coercive`, `isotropicLossy_thetaSet_inter_eq`, `isotropicLossy_robin_coercive`, `isotropicLossy_const_dirichlet_neumann_coercive`, `isotropicLossy_const_robin_coercive` |
| §5.2 (`5_applications.tex`) | Spherical radial-angular media, cloak, regularized cloak, spherical PML counterexample & repairs | [`GeometricMedia.lean`](Papers/arxiv_2407_09834/GeometricMedia.lean) | `annulus3`, `sphericalLambda`, `sphericalLambdaUnitary`, `sphericalLambda_unitary_diagonal`, `pushforward_one_radialBlowUp_eq_sphericalLambda`, `cloak_hermitian_posDef_and_not_elliptic`, `modifiedCloak_elliptic`, `pmlSigmaCounter`, `pml_counterexample_not_elliptic`, `pml_elliptic_of_monotone`, `pml_elliptic_of_moderate_absorption` |
| §5.3 (`5_applications.tex`) | Gyrotropic tensors, magnetized ferrite, collisional cold plasma | [`GyrotropicMedia.lean`](Papers/arxiv_2407_09834/GyrotropicMedia.lean) | `gyroTensor`, `gyroTensor_unitary_diagonal`, `gyroTensor_hermitian_pos_iff`, `ferriteTensor_hermitian_pos_iff`, `ferriteTensor_elliptic_iff`, `coldPlasmaEpsTensor`, `coldPlasmaEpsTensor_eigenvalues_im_pos`, `coldPlasma_dirichlet_neumann_coercive`, `coldPlasma_unitBall_witness` |

## Active Non-Vacuity & Sharpness Witnesses

- **General non-Hermitian, non-normal ellipticity**: `upperTriangular2x2` (`TensorFields.lean`) and `nonNormalImpedance` (`MaxwellProblems.lean`) establish that the general framework and simultaneous-ellipticity well-posedness strictly extend beyond normal and Hermitian media.
- **Concrete well-posed boundary value problems on the Euclidean ball**: `nontrivial_h0CurlSpace_unitBall`, `nontrivial_hplusCurlSpace_unitBall`, `unitBall_lossy_nonNormal_wellPosed`, and `exists_nonzero_dirichlet_solution_unitBall` (`MaxwellProblems.lean`), together with `coldPlasma_unitBall_witness` (`GyrotropicMedia.lean`), verify joint satisfiability of all domain, boundary-trace, and material assumptions on $B(0, 1) \subset \mathbb{R}^3$.
- **Sharpness of simultaneous ellipticity**: `not_isFormCoercive_dirichletForm_lossless_unitBall` (`MaxwellProblems.lean`) proves that for lossless media ($\varepsilon = \mu = I_3$, $\omega = 1$) on $B(0, 1)$, the Dirichlet sesquilinear form fails coercivity along every angle $\theta \in \mathbb{R}$.

## Formalization Notes

This document records two mathematical statement discrepancies identified in the compiled LaTeX source of Patrick Ciarlet Jr. and Axel Modave, *"Analysis of time-harmonic electromagnetic problems with elliptic material coefficients"* (`arXiv:2407.09834`, 2024-07-13, CC BY 4.0), together with compiling Lean counterexamples and repaired theorems.

---

### 1. Proposition 3.11(a)–(b): Operator-Norm vs. All-Eigenvalue Lower Bound

- **Source location**: `3_fields.tex`, lines 384–407 (`\label{prop:ellipticityTensNorm}`, Proposition 3.11(a)–(b), `arXiv:2407.09834`).
- **Compiled statement discrepancy**:
  For a normal $d$-by-$d$ tensor field $\boldsymbol{\xi} \in \boldsymbol{L}^\infty(D)$ with eigenvalues $\{\lambda_i(\mathbf{x})\}_{i=1\dots d}$ written as $\lambda_i(\mathbf{x}) = |\lambda_i(\mathbf{x})| e^{i\beta_i(\mathbf{x})}$, Proposition 3.11(a) asserts equivalence between ellipticity of $\boldsymbol{\xi}$ and the combination of $\inf_{\mathbf{x} \in D} |\boldsymbol{\xi}(\mathbf{x})| > 0$ with uniform angular containment of all $\theta_\xi + \beta_i(\mathbf{x})$ in a closed half-plane sector. Proposition 3.11(b) similarly deduces ellipticity from $\inf_{\mathbf{x} \in D} |\boldsymbol{\xi}(\mathbf{x})| > 0$ and $\beta_i(\mathbf{x}) \in [\beta_-, \beta_+]$ with $\beta_+ - \beta_- < \pi$.

  When $d \ge 2$, the matrix operator norm $|\boldsymbol{\xi}(\mathbf{x})| = \max_i |\lambda_i(\mathbf{x})|$ controls only the *largest* eigenvalue modulus at $\mathbf{x}$, whereas Definition 3.10 (`\label{def:ellipticityTensNorm}`, lines 371–376) requires $|\lambda_i(\mathbf{x})|\cos(\theta_\xi + \beta_i(\mathbf{x})) \ge \xi_- > 0$ uniformly across *every* index $i = 1, \dots, d$. Consequently, a normal tensor field can have $|\boldsymbol{\xi}(\mathbf{x})| = 1$ everywhere and zero eigenvalue phases $\beta_i(\mathbf{x}) = 0 \in [0, 0]$ while having zero eigenvalues and failing ellipticity.

- **Compiling Lean counterexample** (`Papers/arxiv_2407_09834/ScalarAndNormalFields.lean`):
  `counterexampleTensor3x3` sets $\boldsymbol{\xi}(\mathbf{x}) = \mathrm{diag}(1, 0, 0) \in \mathbb{C}^{3 \times 3}$ on the unit ball $D = B(0, 1) \subset \mathbb{R}^3$. Theorem `prop_3_11_counterexample` proves that:
  - $\boldsymbol{\xi} \in \boldsymbol{L}^\infty(D)$ (`MemTensorLInf D counterexampleTensor3x3`);
  - $\boldsymbol{\xi}(\mathbf{x})$ is Hermitian and normal everywhere;
  - $\|\boldsymbol{\xi}\|_{\boldsymbol{L}^\infty(D)} = 1$, $|\boldsymbol{\xi}(\mathbf{x})| = 1$ for every $\mathbf{x}$, and $\mathrm{ess\,inf}_{\mathbf{x} \in D} |\boldsymbol{\xi}(\mathbf{x})| = 1 > 0$;
  - $\boldsymbol{\xi}$ is unitarily diagonalizable with eigenvalues $(1, 0, 0)$ and phases $\beta_i(\mathbf{x}) = 0 \in [0, 0]$;
  - yet `¬ IsEllipticTensor D counterexampleTensor3x3` (because $\det \boldsymbol{\xi}(\mathbf{x}) = 0$ everywhere).

- **Repaired Lean theorems** (`Papers/arxiv_2407_09834/ScalarAndNormalFields.lean`):
  Replacing $\inf_{\mathbf{x} \in D} |\boldsymbol{\xi}(\mathbf{x})| > 0$ with a uniform positive essential lower bound across all eigenvalue moduli ($\exists \xi_{\inf} > 0$, a.e. in $D$, $\forall i,\, \xi_{\inf} \le |\lambda_i(\mathbf{x})|$) restores both parts:
  - `ellipticNormalTensorOn_iff_eigenvalue_lower_bound_and_angle` (repaired Proposition 3.11(a));
  - `isEllipticTensorOn_normal_of_phase_bounds` and `isEllipticityDirectionOn_normal_of_phase_bounds` (repaired Proposition 3.11(b));
  - `not_isEllipticityDirectionOn_outside_normal` and `not_isEllipticityDirection_outside_normal_of_continuousOn` (Proposition 3.11(c)).

---

### 2. Section 5.2: Spherical PML Global Ellipticity for Arbitrary Bounded Absorption

- **Source location**: `5_applications.tex`, lines 331–344 (`\label{sec:applications}`, Section 5.2, `arXiv:2407.09834`).
- **Compiled statement discrepancy**:
  On a spherical PML shell $D = \{\mathbf{x} \in \mathbb{R}^3 : R_1 < \|\mathbf{x}\| < R_2\}$ ($0 < R_1 < R_2$) with positive bounded absorbing function $\sigma(r)$ and $\kappa = \sqrt{\varepsilon_0 \mu_0}\,\omega > 0$, the radial-angular material tensor is
  $$\boldsymbol{\Lambda}(\mathbf{x}) = \frac{s_2(r)^2}{s_1(r)} (\hat{\mathbf{r}} \otimes \hat{\mathbf{r}}) + s_1(r) (\mathbf{I}_3 - \hat{\mathbf{r}} \otimes \hat{\mathbf{r}}), \quad s_1(r) = 1 + i\frac{\sigma(r)}{\kappa}, \quad s_2(r) = 1 + \frac{i}{\kappa r} \int_{R_1}^r \sigma(r')\,dr'.$$
  Writing $s_1 = |s_1| e^{i\varphi_1}$ and $s_2 = |s_2| e^{i\varphi_2}$ with $\varphi_1(r), \varphi_2(r) \in [0, \pi/2[$, the eigenvalues of $\boldsymbol{\Lambda}$ are $s_1$ (multiplicity $2$, phase $\varphi_1$) and $s_2^2 / s_1$ (phase $2\varphi_2 - \varphi_1$). Lines 342–343 observe that at each radius $r$ the pointwise phase difference satisfies $2|\varphi_2(r) - \varphi_1(r)| < \pi$, and conclude from Proposition 3.11 that boundedness of $\sigma$ suffices to place all eigenvalues in a single fixed open half-plane avoiding $0$, making $\boldsymbol{\Lambda}$ globally elliptic on $D$.

  While $2|\varphi_2(r) - \varphi_1(r)| < \pi$ places the eigenvalues at a *fixed* radius $r$ in an $r$-dependent open half-plane, the radial phase $2\varphi_2(r) - \varphi_1(r)$ ranges over $(-\pi/2, \pi)$ while $\varphi_1(r)$ ranges over $[0, \pi/2)$. Because $\varphi_1(r)$ responds to the *instantaneous* value $\sigma(r)$ whereas $\varphi_2(r)$ depends on the *cumulative average* $\frac{1}{r}\int_{R_1}^r \sigma(t)\,dt$, a bounded continuous positive function $\sigma$ that starts large near $R_1$ and drops sharply at larger radii drives the radial eigenvalue toward phase $-\pi/2$ near $R_1$ (while $s_1$ sits near phase $+\pi/2$) and past phase $\pi/2$ into the second quadrant further out. Together the eigenvalues across $D$ surround the origin, so no single ellipticity angle $\theta \in \mathbb{R}$ exists.

- **Compiling Lean counterexample** (`Papers/arxiv_2407_09834/GeometricMedia.lean`):
  On `D = annulus3 1 4` with $\kappa = 1$, `pmlSigmaCounter` defines the continuous, strictly positive, uniformly bounded absorbing profile
  $$\sigma(r) = \max\!\left(\tfrac{1}{100},\, \min\!\left(100,\, 100 - \tfrac{9999}{10}(r - \tfrac{6}{5})\right)\right) \in \left[\tfrac{1}{100}, 100\right].$$
  Theorem `pml_counterexample_not_elliptic` proves that `pmlSigmaCounter` is continuous and uniformly bounded in $[1/100, 100]$, $\boldsymbol{\Lambda} \in \boldsymbol{L}^\infty(D)$, the pointwise phase separation $2|\varphi_2(\|\mathbf{x}\|) - \varphi_1(\|\mathbf{x}\|)| < \pi$ holds for every $\mathbf{x} \in D$, and yet `¬ IsEllipticTensor D Λ`.

- **Repaired Lean theorems** (`Papers/arxiv_2407_09834/GeometricMedia.lean`):
  Global ellipticity on `D = annulus3 R₁ R₂` is restored under either natural physical/numerical hypothesis:
  - `pml_elliptic_of_monotone`: if $\sigma$ is continuous, bounded ($0 \le \sigma \le M$), and non-decreasing on $[R_1, R_2]$ (`MonotoneOn σ (Set.Icc R₁ R₂)`), then $\frac{1}{\kappa r}\int_{R_1}^r \sigma(t)\,dt \le \frac{\sigma(r)}{\kappa}$ everywhere, so $\mathrm{Re}(\lambda) \ge (1 + (M/\kappa)^2)^{-1} > 0$ for all eigenvalues and $0 \in \Theta_{\boldsymbol{\Lambda}}$.
  - `pml_elliptic_of_moderate_absorption`: for any continuous $0 \le \sigma \le M$ without monotonicity, if $M/\kappa < \sqrt{3}$, then $-\pi/6 \in \Theta_{\boldsymbol{\Lambda}}$ with explicit coercivity constant $(\sqrt{3} - M/\kappa) / (2(1 + (M/\kappa)^2)) > 0$.
