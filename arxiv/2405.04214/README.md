# On the Gelfand Problem and Viscosity Matrices for Two-Dimensional Hyperbolic Systems of Conservation Laws

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shaoshuai Chu, Igor Kliakhandler, and Alexander Kurganov, *On the Gelfand Problem and Viscosity Matrices for Two-Dimensional Hyperbolic Systems of Conservation Laws* (`arXiv:2405.04214v1`, 2024), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Shaoshuai Chu, Igor Kliakhandler, and Alexander Kurganov, *On the Gelfand Problem and Viscosity Matrices for Two-Dimensional Hyperbolic Systems of Conservation Laws* (`arXiv:2405.04214v1`, `Chu_Kliakhandler_Kurganov_Final.tex`).

### 1. Conjecture 5.1 (Section 5, lines 461–464)

- **Source statement**: Conjecture 5.1 states that if all four axis-paired 1-D linear stability operators
  $$\Omega_1(k) = -ikA - k^2 C, \quad \Omega_2(k) = -ikA - k^2 D, \quad \Omega_3(k) = -ikB - k^2 C, \quad \Omega_4(k) = -ikB - k^2 D$$
  have eigenvalues with negative real part for all $k \ne 0$, then the 2-D system $\bm u_t + A\bm u_x + B\bm u_y = C\bm u_{xx} + D\bm u_{yy}$ is modally stable (`Conjecture51`).
- **Note**: For $N = 3$, the authors' own Section 3 linearized shallow-water system with parameters $g = 10$, $h_0 = 1$, $\varepsilon = 1$, and $\Delta = 5$ satisfies strict 1-D modal stability for **all four** axis-paired operators $\Omega_1, \Omega_2, \Omega_3, \Omega_4$, yet admits unstable oblique modes along direction $\gamma = 1/2$ for small wavenumbers $k \ne 0$.
- **Lean counterexample & directional repair**:
  - Verbatim statement: `Papers.arxiv_2405_04214.Conjecture51` (`StabilityConjectures.lean`).
  - Compiling counterexample: `Papers.arxiv_2405_04214.not_conjecture51_three : ¬ Conjecture51 3` (`StabilityConjectures.lean`), combining `isStrictlyModallyStable1D_saintVenant_x`, `isStrictlyModallyStable1D_saintVenant_x_viscousD`, `isStrictlyModallyStable1D_saintVenant_y_viscousC`, `isStrictlyModallyStable1D_saintVenant_y`, and `not_isModallyStable2D_saintVenant_eps_one` (`ViscousSaintVenant.lean`).
  - Necessary and sufficient directional criterion: `Papers.arxiv_2405_04214.isStrictlyModallyStable2D_iff_dir` (`ConvectionDiffusion.lean`), requiring strict modal stability across all directional combinations $\Omega_{\mathrm{dir}}(k, \gamma) = -ik(\gamma A + \sqrt{1 - \gamma^2}\,B) - k^2(\gamma^2 C + (1 - \gamma^2)D)$ for $\gamma \in [-1, 1]$.

### 2. Sign of the First-Order Correction in Conjecture 5.3 (Section 5, lines 525–532)

- **Source statement**: Defining the first-order eigenvalue correction of $A + \delta C$ at $\delta = 0$ via `(5.2)` as
  $$\lambda_{\ell,1} = -\frac{1}{P'_N(\lambda_\ell)} \sum_{i=1}^N (-1)^i r_{i,1} \lambda_\ell^{N-i},$$
  Conjecture 5.3 (lines 525–529) states that $\Omega(k) = -ikA - k^2 C$ has eigenvalues with negative real part if and only if $\lambda_{\ell,1} < 0$ for all $\ell = 1, \dots, N$, citing the small-$k$ expansion $-i\lambda_\ell k + \lambda_{\ell,1} k^2$ (line 532).
- **Note**: Factoring $\Omega(k) = (-ik)(A + (-ik)C)$ and substituting $\delta = -ik$ into $\lambda_\ell(\delta) = \lambda_\ell + \lambda_{\ell,1}\delta + O(\delta^2)$ yields
  $$\omega_\ell(k) = (-ik)\big(\lambda_\ell + \lambda_{\ell,1}(-ik) + O(k^2)\big) = -i\lambda_\ell k - \lambda_{\ell,1} k^2 + o(k^2)$$
  because $(-i)^2 = -1$. Thus, for small $k \ne 0$, $\mathrm{Re}\,\omega_\ell(k) = -\lambda_{\ell,1} k^2 + o(k^2) < 0$ corresponds to $\lambda_{\ell,1} > 0$ rather than $\lambda_{\ell,1} < 0$. In particular, for any $N \ge 1$ with $A = \mathrm{diag}(0, 1, \dots, N-1)$ and $C = I_N$, $\Omega(k) = -ikA - k^2 I_N$ is strictly modally stable while $\lambda_{\ell,1} = 1 > 0$.
- **Lean counterexample & sign-corrected formulation**:
  - Long-wavelength expansion: `Papers.arxiv_2405_04214.exists_long_wavelength_dispersion_branch` (`EigenvaluePerturbation.lean`).
  - Verbatim statement & disproof for every $N \ge 1$: `Papers.arxiv_2405_04214.Conjecture53` and `Papers.arxiv_2405_04214.not_conjecture53_of_pos` (`StabilityConjectures.lean`).
  - Sign-corrected formulation and proved forward necessity ($\lambda_{\ell,1} \ge 0$): `Papers.arxiv_2405_04214.Conjecture53Corrected` and `Papers.arxiv_2405_04214.isStrictlyModallyStable1D_imp_nonneg_firstOrderEigenvalueShift` (`StabilityConjectures.lean`).

### 3. Minor Notational Typographical Variants

- **Section 3, Figure 1 caption (line 358)**: `$w$` is printed in place of the growth rate $\mathrm{Re}(\omega)$ (or complex frequency $\omega$) as a function of wavenumber $k$.
- **Section 4.2, unnumbered nonlinear viscous PDE (line 412)**: $\bm f(\bm U)_x$ is printed with uppercase $\bm U$ in place of the state vector $\bm u = (h, q, p)^\top$; formalized uniformly on $\bm u$ in `Papers.arxiv_2405_04214.IsSolutionViscousSaintVenant2D` (`SaintVenant2D.lean`).

## Source & Attribution

- **Title**: *On the Gelfand Problem and Viscosity Matrices for Two-Dimensional Hyperbolic Systems of Conservation Laws*
- **Author(s)**: Shaoshuai Chu, Igor Kliakhandler, Alexander Kurganov
- **Copyright**: Copyright © 2024 Shaoshuai Chu, Igor Kliakhandler, Alexander Kurganov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04214 (`arXiv:2405.04214v1`); arXiv `math.NA` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

All formal results are proved under standard Lean axioms inside `namespace Papers.arxiv_2405_04214`:

1. **1-D and 2-D Convection-Diffusion Systems & Plane-Wave Dispersion (`ConvectionDiffusion.lean`)**:
   - Classical solution predicates for $\bm u_t + A\bm u_x = C\bm u_{xx}$ (`IsSolutionConvectionDiffusion1D`) and $\bm u_t + A\bm u_x + B\bm u_y = C\bm u_{xx} + D\bm u_{yy}$ (`IsSolutionConvectionDiffusion2D`), strict hyperbolicity (`HasDistinctRealEigenvalues`), and positive-spectrum predicates (`HasPositiveRealEigenvalues`).
   - Exact equivalence between plane-wave ansätze and spectral eigenvalue problems for $\Omega(k) = -ikA - k^2 C$ (`isComplexSolutionConvectionDiffusion1D_planeWave1D_iff`) and $\Omega(k_x, k_y) = -ik_x A - ik_y B - k_x^2 C - k_y^2 D$ (`isComplexSolutionConvectionDiffusion2D_planeWave2D_iff`), smooth real exponential blow-up whenever $\mathrm{Re}\,\omega > 0$ (`exists_realSolution_exp_growth_of_mem_spectrum`, `exists_realSolution_sup_exp_growth_of_mem_spectrum`), and unconditional strict modal stability for diagonal matrices with positive viscosity (`isStrictlyModallyStable1D_diagonal`, `isStrictlyModallyStable2D_diagonal`).

2. **Two-Dimensional Saint-Venant Shallow-Water Systems (`SaintVenant2D.lean`)**:
   - Nonlinear 2-D Saint-Venant system `(2.1)` (`IsSolutionSaintVenant2D`), lake-at-rest equilibrium `(h₀, 0, 0)ᵀ`, perturbed system `(2.2)` (`isSolutionPerturbedSaintVenant2D_iff_isSolutionSaintVenant2D`), Fréchet Jacobian linearization `(2.3)`–`(2.4)` (`hasFDerivAt_saintVenantFluxF_lakeAtRest`, `hasFDerivAt_saintVenantFluxG_lakeAtRest`), and all-direction strict hyperbolicity (`hasDistinctRealEigenvalues_saintVenantDir`).
   - Nonlinear viscous Saint-Venant PDE (`IsSolutionViscousSaintVenant2D`), spatial periodicity (`IsPeriodic2D`), and radial initial conditions for the Section 4 linear and nonlinear numerical experiments (`linearSaintVenantInit`, `nonlinearSaintVenantInit`). (The numerical A-WENO / sixth-order finite-difference / SSP-RK3 discrete time-stepping trajectories in Section 4 are computational experiments rather than analytical theorems and are not simulated numerically.)

3. **Characteristic Polynomial Minors & First-Order Eigenvalue Perturbation (`EigenvaluePerturbation.lean`)**:
   - Principal minor expansion of $P_N(\lambda)$ (`charpoly_eq_sum_principalMinorSum`), first-order perturbed minor sums $r_{i,1}(A, C)$ (`firstOrderMinorSum`), simple-eigenvalue first-order perturbation formula $\lambda_{\ell,1}$ (`firstOrderEigenvalueShift`), explicit $N = 2$ and $N = 3$ formulas (`firstOrderEigenvalueShift_fin_two`, `firstOrderEigenvalueShift_fin_three`), local differentiable eigenvalue branches via the implicit function theorem (`exists_differentiable_eigenvalue_branch`), and small-wavenumber asymptotics $\omega_\ell(k) = -i\lambda_\ell k - \lambda_{\ell,1} k^2 + o(k^2)$ (`exists_long_wavelength_dispersion_branch`).

4. **Viscous Shallow-Water Regimes: Oblique Instability vs. Stability (`ViscousSaintVenant.lean`)**:
   - Specific viscosity matrices $C = \varepsilon I_3$ and $D$ from `(3.1)` (`viscousC`, `viscousD`), directional dispersion matrix $E$ (`dispersionMatrixE`), and exact cubic characteristic determinant (`det_dispersionMatrixE_eq`).
   - Strict modal stability of all four axis-paired 1-D operators $\Omega_1, \Omega_2, \Omega_3, \Omega_4$ whenever $g, h_0, \varepsilon > 0$ and $\Delta^2 < 4\varepsilon^2 g h_0$.
   - Exact zero-mode shift $\lambda_{0,1} = \varepsilon - \Delta \gamma (1 - \gamma^2)^{3/2}$ (`firstOrderEigenvalueShift_saintVenantDir_zero`), proving oblique instability and smooth exponential blow-up for $g = 10, h_0 = 1, \Delta = 5, \gamma = 1/2, \varepsilon = 1$ (`not_isModallyStable2D_saintVenant_eps_one`, `exists_exp_growth_saintVenant_eps_one`), and global 2-D strict modal stability across all nonzero wavevectors for $\varepsilon = 5$ (`isStrictlyModallyStable2D_saintVenant_eps_five`).

5. **Stability Conjectures & Counterexamples (`StabilityConjectures.lean`)**:
   - Formalization of Conjecture 5.1 (`Conjecture51`), positive cases for $N \le 1$ and diagonal systems, and formal disproof for $N = 3$ via the Section 3 shallow-water system (`not_conjecture51_three`).
   - Formalization of verbatim Conjecture 5.3 (`Conjecture53`), disproof for all $N \ge 1$ via $C = I_N$ (`not_conjecture53_of_pos`), sign-corrected Conjecture 5.3 (`Conjecture53Corrected`), and unconditional proof of the forward necessity $\lambda_{\ell,1} \ge 0$ (`isStrictlyModallyStable1D_imp_nonneg_firstOrderEigenvalueShift`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2405.04214.lean` | Umbrella import module re-exporting all formalization modules |
| `Papers/arxiv-2405.04214/ConvectionDiffusion.lean` | 1-D/2-D convection-diffusion PDEs, Fourier stability operators, plane-wave dispersion, blow-up, diagonal stability |
| `Papers/arxiv-2405.04214/SaintVenant2D.lean` | 2-D Saint-Venant conservation law, lake-at-rest linearization, strict hyperbolicity, viscous PDE, benchmark initial data |
| `Papers/arxiv-2405.04214/EigenvaluePerturbation.lean` | Principal minor sums, first-order eigenvalue shift $\lambda_{\ell,1}$, $2\times 2$ and $3\times 3$ formulas, IFT branches, small-$k$ asymptotics |
| `Papers/arxiv-2405.04214/ViscousSaintVenant.lean` | Viscosity matrices `(3.1)`, dispersion matrix $E$, cubic characteristic equation, axis stability, $\varepsilon = 1$ instability, $\varepsilon = 5$ stability |
| `Papers/arxiv-2405.04214/StabilityConjectures.lean` | Conjecture 5.1 and disproof, Conjecture 5.3 and sign-corrected formulation |
