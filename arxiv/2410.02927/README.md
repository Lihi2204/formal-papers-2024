# Boundary Treatment for High-Order IMEX Runge–Kutta Local Discontinuous Galerkin Schemes for Multidimensional Nonlinear Parabolic PDEs (`arXiv:2410.02927`)

Lean 4 formalization of the high-order Implicit–Explicit Runge–Kutta Local Discontinuous Galerkin (IMEX-RK LDG) boundary treatment framework of Víctor González-Tabernero, José Germán López-Salas, Manuel Jesús Castro-Díaz, and José Antonio García-Rodríguez.

## Formalization Notes

The notes below record minor formula and notation discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2410.02927`, *Boundary Treatment for High-Order IMEX Runge–Kutta Local Discontinuous Galerkin Schemes for Multidimensional Nonlinear Parabolic PDEs* by Víctor González-Tabernero, José Germán López-Salas, Manuel Jesús Castro-Díaz, and José Antonio García-Rodríguez), together with their formal resolutions and Lean 4 counterexamples inside `namespace Papers.arxiv_2410_02927`.

### 1. Rational Approximant of the SDIRK3 Parameter $\gamma$ (Section 2.2, line 267)

- **Source statement**: In Section 2.2 (line 267 of `main.tex`), $\gamma$ is defined as the middle root of $6x^3 - 18x^2 + 9x - 1 = 0$ (following Calvo, de Frutos, and Novo, *SIAM J. Numer. Anal.* 38 (2001), 1599–1623), and is also written as the rational fraction $\gamma = \frac{1767732205903}{4055673282236}$.
- **Note**: The rational fraction $q = 1767732205903 / 4055673282236$ is a continued-fraction convergent approximating the middle cubic root to within $10^{-25}$ and does not satisfy $6x^3 - 18x^2 + 9x - 1 = 0$ identically (in exact rational arithmetic, $6q^3 - 18q^2 + 9q - 1 > 0$ has positive residual $\approx +1.9 \times 10^{-25}$).
- **Formalization & counterexample**: We define `calvo3Tableau` using the exact middle root `dirk3Nu` of $6x^3 - 18x^2 + 9x - 1 = 0$ (`calvo3Tableau_isIMEXOrderThree` in [`IMEXScheme.lean`](Papers/arxiv_2410_02927/IMEXScheme.lean)), and prove `calvo3Nu_rational_ne_root` showing that $6q^3 - 18q^2 + 9q - 1 \ne 0$.

### 2. Coefficient Index and Intermediate Flux Signs in Stage 3 Derivation (Section 3.3, lines 488, 492–493)

- **Source statement**: In Section 3.3 (line 488 of `main.tex`), the intermediate expansion of $(u^{n,3} - u^n)/\tau$ writes
  $$\beta_1 u_t^{n,1} + \beta_2 u_t^{n,2} + \beta_3 u_t^{n,3} - (\alpha_2 + \beta_2 - 1)\xi^{n,1} - (\beta_2 - \alpha_2)\xi^{n,2} - \gamma \xi^{n,3},$$
  and lines 492–493 write $\xi^{n,1} = \frac{u^{n,1}-u^n}{\gamma\tau} - \xi^{n,0} - u_t^{n,1}$ and $\xi^{n,2} = \frac{u^{n,2}-u^n}{\gamma\tau} - \frac{\alpha_1}{\gamma}u_t^{n,1} - u_t^{n,2} - \bigl(\frac{1-\gamma}{2} - \alpha_1\bigr)\frac{u^{n,1}-u^n}{\gamma^2\tau} - \xi^{n,0}$.
- **Note**: In line 488, $(1 - \alpha_2) - \beta_1 = -(\alpha_2 + \beta_1 - 1)$, so the coefficient of $\xi^{n,1}$ should carry $\beta_1$ rather than $\beta_2$ (the subsequent regrouped equation (3.13) at line 497 uses the exact coefficient $\alpha_2 + \beta_1 - 1$). In lines 492–493, the right-hand sides for $\xi^{n,1}$ and $\xi^{n,2}$ carry opposite overall signs relative to Stage 1 and Stage 2.
- **Formalization & counterexamples**: `stage3_pde_elim_step` and `stage3_pde_elim` in [`BoundaryTreatment.lean`](Papers/arxiv_2410_02927/BoundaryTreatment.lean) prove the exact grouped Stage 3 identity (3.13), while `stage3_line488_erratum_witness` and `stage3_lines492_493_erratum_witness` exhibit counterexamples on `convHeat1DSol 0.1` ($C = 0.1, D = 2$) and `calvo3Tableau` separating the literal intermediate expressions from the exact values.

### 3. Time-Step Factor $\tau$ on Diagonal Implicit Terms in Algorithms 2 and 3 (Section 4, lines 544, 562, 564)

- **Source statement**: In Section 4, Step 5 of Algorithm 2 (line 544) and Steps 4 and 6 of Algorithm 3 (lines 562 and 564) write
  $$u_x^{n,i} \gets \hat{u}_x^n + \tau \sum_{j=0}^{i-1} \tilde{a}_{ij}\xi_x^{n,j} + \tau \sum_{j=0}^{i-1} a_{ij}\hat{\psi}_x^{n,j} + a_{ii}\psi_x^{n,i}$$
  (and analogously for $u_y^{n,i}$), omitting the factor $\tau$ multiplying $a_{ii}\psi_x^{n,i}$ (compare Algorithm 1, line 526, which writes $\tau \sum_{j=0}^{i} a_{ij}\psi_x^{n,j}$).
- **Note**: Without the factor $\tau$ on $a_{ii}\psi_x^{n,i}$, $u_x^{n,1}$ approaches $u_x(x, t^n) + \gamma\psi_x(x, t^n)$ rather than $u_x(x, t^n)$ as $\tau \to 0$ whenever $\gamma\psi_x(x, t^n) \ne 0$.
- **Formalization & counterexamples**: [`Algorithms.lean`](Papers/arxiv_2410_02927/Algorithms.lean) defines the repaired stage updates `alg2StageUx`, `alg3StageUx`, and `alg3StageUy` with the factor $\tau$ multiplying $a_{ii}\psi_x^{n,i}$ and $a_{ii}\psi_y^{n,i}$, proves $\mathcal{O}(\tau^k)$ stage accuracy in [`AlgorithmConvergence.lean`](Papers/arxiv_2410_02927/AlgorithmConvergence.lean), and proves in `alg2Unrepaired_stage1_not_tendsto` and `alg3Unrepaired_stage1_not_tendsto` that the literal unscaled updates fail to converge to $u_x(x, t^n)$ as $\tau \to 0$ on the paper's 1D and 2D convective heat test problems.

### 4. Stage 2 Option 1 Denominator for the 1D Diffusive Burgers Equation (Appendix B, line 1087)

- **Source statement**: In Appendix B (line 1087 of `main.tex`), the Stage 2 Option 1 rational update for the 1D diffusive Burgers equation writes the denominator as
  $$1 + \gamma\tau p(x, t^{n,2}) - \gamma^2\tau^2 \left( u_x^n / (\gamma\tau) + \left(\frac{1+\gamma}{2} - \alpha_1\right)\xi_x^n + \alpha_1 \xi_x^{n,1} + \frac{1+\gamma}{2} D u_{xxx}^n \right).$$
- **Note**: Substituting $u_x^{n,2} = u_x^n + \frac{1+\gamma}{2}\frac{u_x^{n,1} - u_x^n}{\gamma} = u_x^n + \tau \bigl((\frac{1+\gamma}{2} - \alpha_1)\xi_x^n + \alpha_1\xi_x^{n,1} + \frac{1+\gamma}{2} D u_{xxx}^n\bigr)$ into the Stage 2 equation $u^{n,2} = \mathrm{rhs} + \gamma\tau u^{n,2}(u_x^{n,2} - p(x, t^{n,2}))$ yields the exact denominator
  $$1 + \gamma\tau p(x, t^{n,2}) - \gamma\tau u_x^n - \gamma\tau^2 \left( \left(\frac{1+\gamma}{2} - \alpha_1\right)\xi_x^n + \alpha_1 \xi_x^{n,1} + \frac{1+\gamma}{2} D u_{xxx}^n \right),$$
  without the extra $\gamma$ factor on the $\tau^2$ bracket. With the extra $\gamma$ factor, the denominator differs from the exact denominator by $\Theta(\tau^2)$, shifting $u^{n,2}$ at order $\tau^2$ rather than $\mathcal{O}(\tau^3)$.
- **Formalization & counterexample**: [`TestProblem1DBurgers.lean`](Papers/arxiv_2410_02927/TestProblem1DBurgers.lean) formalizes the exact denominator `burgers1DStage2DenExact` and proves $\mathcal{O}(\tau^3)$ accuracy in `diffBurgers1DSol_appendixB_readout_isBigO`, while `burgers1DStage2Unrepaired_erratum_not_isBigO` proves that the literal line-1087 denominator fails to achieve $\mathcal{O}(\tau^3)$ accuracy on `diffBurgers1DSol`.

### 5. Coefficient `4` in the South-West Corner Mixed Third-Derivative Stencil (Appendix C.4, line 1282)

- **Source statement**: In Appendix C.4 (line 1282 of `main.tex`), the middle row of the south-west corner stencil for $\hat{u}_{xxy}(x, y)$ writes
  $$+ 4\frac{-(\hat{u}_x)_{i+1,j+2} + (\hat{u}_x)_{i+1,j+1} - 3(\hat{u}_x)_{i+1,j}}{4\,\Delta_i x\,\Delta_j y}.$$
- **Note**: The numerator omits the factor `4` multiplying $(\hat{u}_x)_{i+1,j+1}$ (compare the interior south-boundary stencil at line 1277 and the south-east corner stencil at line 1288, both of which use $+4(\hat{u}_x)_{\cdot, j+1}$). Without the factor `4`, the stencil does not annihilate constant functions and diverges as $\Theta(\tau^{-2})$ under $\Delta x = \Delta y = \lambda\tau$.
- **Formalization & counterexamples**: [`FiniteDifferenceStencils.lean`](Papers/arxiv_2410_02927/FiniteDifferenceStencils.lean) defines the repaired stencil `fdMixedSWCorner` (with $+4(\hat{u}_x)_{i+1,j+1}$), proves its tensor factorization into 1D three-point one-sided stencils (`fdMixedSWCorner_eq`) and $\mathcal{O}(h^2)$ truncation error (`fdMixedSWCorner_sub_mixedDeriv_isBigO`), and proves in `fdMixedSWCornerUnrepaired_const_one` and `convHeat2DSol_swCornerUnrepaired_erratum` ([`TestProblems2D.lean`](Papers/arxiv_2410_02927/TestProblems2D.lean)) that the literal line-1282 formula evaluates to $-3/(\Delta x\,\Delta y) \ne 0$ on constants and diverges as $\tau \to 0$.

### 6. Minor Notation Conventions

- **Stage time superscripts (Section 2.2, line 267)**: $t^{n,1}$ and $t^{n,2}$ are written $t + \gamma\tau$ and $t + \frac{1+\gamma}{2}\tau$ without the superscript $n$ on $t^n$.
- **Weight alias $\beta_3$ (Section 3.3, line 488)**: $\beta_3$ denotes the terminal implicit weight $\gamma$ of the 4-stage stiffly accurate SDIRK tableau.
- **Explicit-stage lower-triangular condition (Section 3.2, Theorem 3.5, line 456)**: The intermediate-stage derivative decomposition formula assumes $a_{10} = 0$ (or $\overline{\psi_x}(t^{n,0}, t^{n,1}) = \overline{\psi_x}(t^{n,0}, t^{n,0})$), which holds for SDIRK tableaus with zero first implicit column (such as `calvo3Tableau`) and automatically at $k = 2$ (Remark 3.6) for general DIRK/ESDIRK tableaus with $a_{10} \ne 0$ (such as `ARK4(3)6L[2]SA`); `thm35_stage_deriv_isBigO`, `remark36_stage_deriv_isBigO`, and `imex_stage_deriv_decomp` ([`BoundaryTreatment.lean`](Papers/arxiv_2410_02927/BoundaryTreatment.lean)) state this condition explicitly and `imex_stage_deriv_decomp_a10_sharpness` demonstrates its necessity for $k \ge 3$ when $a_{10} \ne 0$.

## Source & Attribution

- **Title**: *Boundary Treatment for High-Order IMEX Runge–Kutta Local Discontinuous Galerkin Schemes for Multidimensional Nonlinear Parabolic PDEs*
- **Author(s)**: Víctor González-Tabernero, José Germán López-Salas, Manuel Jesús Castro-Díaz, José Antonio García-Rodríguez
- **Copyright**: Copyright © 2024 Víctor González-Tabernero, José Germán López-Salas, Manuel Jesús Castro-Díaz, José Antonio García-Rodríguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.02927 (`arXiv:2410.02927`); DOI: https://doi.org/10.1137/23m1612184; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes the continuous multidimensional, 2D, and 1D nonlinear parabolic initial-boundary value problems and their equivalent first-order LDG systems (Sections 1 and 2.1), the 2D Cartesian rectangular LDG spatial semidiscretization with local Lax–Friedrichs and alternating fluxes and Gauss–Legendre quadrature collapse (Section 2.1), the general `(s + 1)`-stage non-autonomous IMEX-RK time-marching scheme and the 4-stage 3rd-order Calvo–de Frutos–Novo tableau (Section 2.2), the time-parameterized Taylor expansions, stage-by-stage PDE elimination, general intermediate-stage derivative decomposition (`Proposition 3.1`–`Theorem 3.5`), and boundary readout accuracy (Section 3), the automated arbitrary-order boundary treatment Algorithms 1–3 and their $\mathcal{O}(\tau^k)$ stage-derivative and $\mathcal{O}(\tau^{k+1})$ stage-output convergence theorems (Section 4), the fourth-order Lax–Wendroff mixed-derivative extension (Section 5.4), and all analytical PDE solutions, discrete stage formulas, finite-difference truncation error bounds, and asymptotic error estimates for the 1D and 2D test problems (Sections 5.1–5.3 and Appendices A–C). The empirical convergence tables and CPU timing benchmarks in Section 5 (Tables 1–4 and runtime figures) are numerical experiment outputs and are outside the deductive formalization.
- **Source formalization notes**: Six minor formula or notation discrepancies in `main.tex` (`arXiv:2410.02927`) are documented with compiling Lean counterexamples in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2410_02927` and are re-exported by [`Papers/arxiv-2410.02927.lean`](Papers/arxiv_2410_02927/):

- [`ParabolicPDE.lean`](Papers/arxiv_2410_02927/ParabolicPDE.lean): Multidimensional, 2D, and 1D nonlinear convection-diffusion-reaction IBVPs (`IsParabolicIBVP`, `IsParabolicIBVP2D`, `IsParabolicIBVP1D`), equivalent first-order gradient systems (`IsFirstOrderPDESystem`), and exact analytical test solutions (`convHeat1DSol`, `diffBurgers1DSol`, `convHeat2DSol`).
- [`FiniteDifferenceStencils.lean`](Papers/arxiv_2410_02927/FiniteDifferenceStencils.lean): 1D boundary/interior stencils (`fdForward1`, `fdBackward1`, `fdForward2`, `fdBackward2`, `fdCentered2`) and 2D one-sided and mixed third-derivative stencils (`fdOneSidedForwardY`, `fdOneSidedBackwardY`, `fdOneSidedForwardX`, `fdOneSidedBackwardX`, `fdMixedSouthInterior`, `fdMixedSWCorner`, `fdMixedSECorner`) with algebraic factorizations, polynomial exactness, and truncation error bounds.
- [`LDGSpace.lean`](Papers/arxiv_2410_02927/LDGSpace.lean): 2D Cartesian rectangular meshes (`RectMesh`), broken tensor-product polynomial spaces (`LDGSpace`), local Lax–Friedrichs and alternating numerical fluxes with boundary inversion and `1/Δ` penalties, variational forms, and integration-by-parts consistency.
- [`LDGQuadrature.lean`](Papers/arxiv_2410_02927/LDGQuadrature.lean): Gauss–Legendre nodal basis (`glNodalBasis`), exact quadrature collapse for the reaction form, $L^2$-orthogonality, and concrete `2 × 2` mesh non-vacuity witnesses.
- [`IMEXScheme.lean`](Papers/arxiv_2410_02927/IMEXScheme.lean): General `(s + 1)`-stage non-autonomous IMEX-RK time-marching scheme (`IsIMEXTimeStages`), the 4-stage 3rd-order Calvo–de Frutos–Novo tableau (`calvo3Tableau`), and the fully discrete variational IMEX-LDG step (`IsCalvo3LDGStep`).
- [`BoundaryTreatment.lean`](Papers/arxiv_2410_02927/BoundaryTreatment.lean): Time-parameterized Taylor approximations (`timeParamTaylor`, `Proposition 3.1`), Stages 1–3 PDE elimination and $\mathcal{O}(\tau^2)$ spatial-derivative approximations, general intermediate-stage derivative decomposition (`Theorem 3.5`, `imex_stage_deriv_decomp`), and $\mathcal{O}(\tau^4)$ boundary readout accuracy (`boundary_treatment_readout_isBigO`).
- [`Algorithms.lean`](Papers/arxiv_2410_02927/Algorithms.lean): Automated boundary treatment Algorithms 1, 2, and 3 (`alg1Stage*`, `alg2Stage*`, `alg3Stage*`), exact stage relations, algorithm equivalence theorems, and un-scaled diagonal formalization notes disproofs.
- [`AlgorithmConvergence.lean`](Papers/arxiv_2410_02927/AlgorithmConvergence.lean): Arbitrary-order $\mathcal{O}(\tau^k)$ stage-derivative and $\mathcal{O}(\tau^{k+1})$ stage-output convergence theorems for Algorithms 1–3, together with 1D and 2D PDE + finite-difference asymptotic bridges.
- [`FourthOrderExtension.lean`](Papers/arxiv_2410_02927/FourthOrderExtension.lean): Schwarz mixed-partial commutation, Lax–Wendroff time-to-space derivative conversion (`laxWendroff_unitDiff_uxx`, `laxWendroff_unitDiff_uxxx`), and fourth-order ($k = 3$) stage and readout accuracy.
- [`TestProblem1DHeat.lean`](Papers/arxiv_2410_02927/TestProblem1DHeat.lean): Section 5.1 and Appendix A 1D linear convective heat stage formulas, algorithm comparison (`linearHeat1D_alg1_alg2_eq`), and asymptotic accuracy.
- [`TestProblem1DBurgers.lean`](Papers/arxiv_2410_02927/TestProblem1DBurgers.lean): Section 5.2 and Appendix B 1D nonlinear diffusive Burgers stage formulas, Option 1/Option 2 comparison, asymptotic accuracy, and Stage 2 Option 1 denominator disproof.
- [`TestProblems2D.lean`](Papers/arxiv_2410_02927/TestProblems2D.lean): Section 5.3 and Appendix C 2D convective heat stage formulas, interior and corner finite-difference bridges, asymptotic accuracy, and south-west corner stencil disproof.
