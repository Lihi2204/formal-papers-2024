# Exact Solution to a Class of Problems for the Burgers' Equation on Bounded Intervals (`arXiv:2409.19240`)

Lean 4 formalization of Kwassi Anani and Mensah Folly-Gbetoula, *"Exact solution to a class of
problems for the Burgers' equation on bounded intervals"* (`arXiv:2409.19240`,
`DOI: 10.1016/j.padiff.2024.100977`), verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture axioms.

## Formalization Notes

Statement discrepancies identified while formalizing Kwassi Anani and Mensah Folly-Gbetoula,
*"Exact solution to a class of problems for the Burgers' equation on bounded intervals"*
(`Anani_Folly_elsarticle-template-num_R1.tex`, `arXiv:2409.19240`,
DOI `10.1016/j.padiff.2024.100977`), together with machine-checked counterexamples and sharp
repairs proved in `Papers/arxiv_2409_19240/Errata.lean` and the main modules under standard Lean
axioms.

All four items are local, repairable typographical or algebraic discrepancies: every standing and
downstream result of the paper holds and is formalized in full under the corrected expressions.

1. **Orientation of the $4 \times 4$ linear boundary system (`Anani_Folly_elsarticle-template-num_R1.tex:251–277` and `(eq22)`, `Anani_Folly_elsarticle-template-num_R1.tex:312–339`, `arXiv:2409.19240`)**:
   - *Manuscript statement*: Both matrix equations print
     $[U(l_1, p), U_x(l_1, p), U(l_2, p), U_x(l_2, p)]^{\mathsf{T}} = M \cdot [G_1(p), G_2(p), R(l_1, p), R(l_2, p)]^{\mathsf{T}}$
     (with $G_1 = G_2 = 0$ in `(eq22)`), using the coefficient matrix `boundaryMatrix` whose top
     two rows encode the Robin conditions $\alpha_i U(l_i, p) + \beta_i U_x(l_i, p) = G_i(p)$ and
     whose bottom two rows encode `(eq17)` evaluated at $l_1$ and $l_2$.
   - *Discrepancy*: The matrix-vector product acts on $[U(l_1, p), U_x(l_1, p), U(l_2, p), U_x(l_2, p)]^{\mathsf{T}}$
     rather than the right-hand side vector, so the printed equation should read
     $M \cdot [U(l_1, p), U_x(l_1, p), U(l_2, p), U_x(l_2, p)]^{\mathsf{T}} = [G_1(p), G_2(p), R(l_1, p), R(l_2, p)]^{\mathsf{T}}$.
   - *Lean 4 counterexample and amended statement*: `Papers.arxiv_2409_19240.erratum1_matrix_orientation_disproof`
     verifies all standing assumptions on the positive Example 1 solution (`a = 1`, `σ = 2`,
     `u₀ = 1`, `p = 1`) and refutes `vecU = M.mulVec vecRHS` (`row 0` of `M.mulVec vecRHS` vanishes
     while `U(0, 1) > 0`), whereas `M.mulVec vecU = vecRHS` holds generally via
     `Papers.arxiv_2409_19240.isLaplaceTwoPointBVP_implies_operationalSol` and
     `Papers.arxiv_2409_19240.operationalSol_isLaplaceTwoPointBVP`, and in both examples via
     `Papers.arxiv_2409_19240.boundaryMatrix_mulVec_woodLaplaceSol` and
     `Papers.arxiv_2409_19240.boundaryMatrix_mulVec_coleLaplaceSol`.

2. **Denominator index typo in `(eq24)` (`Anani_Folly_elsarticle-template-num_R1.tex:347`, `arXiv:2409.19240`)**:
   - *Manuscript statement*: Equation `(eq24)` writes $U_x(l_2, p) / U(l_1, p) = -\alpha_2 / (2 a^2)$.
   - *Discrepancy*: From `(eq26)` ($\alpha_2 U(l_2, p) + 2 a^2 U_x(l_2, p) = 0$), the denominator on
     the left-hand side is $U(l_2, p)$, not $U(l_1, p)$ (which does not generally equal $U(l_2, p)$
     when $\alpha_1 \neq \alpha_2$).
   - *Lean 4 counterexample and amended statement*: `Papers.arxiv_2409_19240.erratum2_eq24_ratio_disproof`
     constructs the explicit strictly positive Robin heat solution
     $u(x, t) = \exp(-(\pi / 4)^2 t) \cos(\pi x / 4)$ on $[0, 1] \times (0, \infty)$ with `a = 1`,
     `α₁ = 0`, `α₂ = π / 2`, `p = 1`, verifies `IsHomRobinHeatIBVP`, `u > 0`,
     `IsDirichletBurgersIBVP` for `coleHopfTransform 1 u`, and `IsHeatLaplaceTwoPointBVP`, and proves
     `deriv U 1 / U 0 ≠ -(π / 2) / 2`, while the corrected identity
     `deriv U l₂ / U l₂ = -α₂ / (2 * a^2)` is proved in `Papers.arxiv_2409_19240.laplace_robin_ratio_right`.

3. **Spurious factor `3` in Example 1 denominators (`Anani_Folly_elsarticle-template-num_R1.tex:421–439`, `arXiv:2409.19240`)**:
   - *Manuscript statement*: The displayed boundary vector at `L421–428`, the Laplace solution
     `U(x, p)` at `L432–434`, and `U_x(x, p)` at `L438–439` all include an extra factor `3` in their
     denominators (`3 (σ + 1) p (π^2 a^2 + p)` and `3 (σ + 1) (π^2 a^2 + p)`). (Notice that the
     spurious constant cancels in the Hopf–Cole ratio `(eq27)` at `L443–445`.)
   - *Discrepancy*: For the actual initial potential $\varphi(x) = u(0, 0)(\sigma + \cos(\pi x)) / (1 + \sigma)$,
     there is no factor `3` in `U(0, p)`, `U(1, p)`, `U(x, p)`, or `U_x(x, p)`.
   - *Lean 4 counterexample and amended statement*: `Papers.arxiv_2409_19240.erratum3_example1_factor_three_disproof`
     refutes the factor-`3` formulas `woodLaplaceSolLit` and `woodLaplaceSolDerivLit` for every
     `a ≠ 0`, `1 < σ`, `u₀ ≠ 0`, `0 < p` against both `realLaplaceTransform (woodHeatRescaledPotential a σ u₀ x) p`
     and `IsHeatLaplaceTwoPointBVP`; the sharp formulas `woodLaplaceSol` and `woodLaplaceSolDeriv`
     are verified in `Papers.arxiv_2409_19240.realLaplaceTransform_woodHeatRescaledPotential`,
     `Papers.arxiv_2409_19240.realLaplaceTransform_deriv_woodHeatRescaledPotential`,
     `Papers.arxiv_2409_19240.isHeatLaplaceTwoPointBVP_woodLaplaceSol`, and
     `Papers.arxiv_2409_19240.boundaryMatrix_mulVec_woodLaplaceSol`.

4. **Notation and split-kernel sign typos in Example 2 (`Anani_Folly_elsarticle-template-num_R1.tex:480–489`, `arXiv:2409.19240`)**:
   - *Manuscript statement*: Line `L485` writes $\eta(\xi, p) = -\xi \sqrt{p} / a$, lines
     `L488–489` write $I(l_1, l_2, \eta(\xi, p), \theta(\xi)) = \int_{l_1}^{l_2} \exp[\eta(\xi, p)\theta(\xi)]\,d\xi$,
     and line `L481` writes $R(x, p) = \frac{u(0,0)}{2 a \sqrt{p}}[\eta(x, p) I(0, x, \eta(\xi, p), \theta(\xi)) + \eta(-x, p) I(x, 1, \eta(-\xi, p), \theta(\xi))]$.
   - *Discrepancy*: Consistent with `(eq34)–(eq35)` (`L493–514`), $\eta(\xi, p) = \exp(-\xi \sqrt{p} / a)$
     and $I(l_1, l_2, \eta, \theta) = \int_{l_1}^{l_2} \eta(\xi) \exp(\theta(\xi))\,d\xi$; moreover,
     for $0 \le \xi \le x$ we have $|\xi - x| = x - \xi$ (contributing $\eta(x, p)\eta(-\xi, p)$),
     and for $x \le \xi \le 1$ we have $|\xi - x| = \xi - x$ (contributing $\eta(-x, p)\eta(\xi, p)$),
     so `L481` swaps the signs of $\xi$ inside the two `I` integrals (whereas `R_x` at `L513–514`
     uses the right signs).
   - *Lean 4 counterexample and amended statement*:
     `Papers.arxiv_2409_19240.erratum4_example2_literal_notation_disproof` refutes the literal
     `L480` expression (`coleEtaLit`, `coleIntegralOpLit`) at `a = 1`, `p = 1`, `u₀ = 1`, `x = 0`,
     and `Papers.arxiv_2409_19240.erratum4_example2_split_sign_disproof` refutes the swapped split
     at `a = 1`, `p = 1`, `u₀ = 1`, `x = 1` even under the corrected `coleEta` and `coleIntegralOp`.
     The sharp split formula and full `(eq34)–(eq35)` pipeline are verified in
     `Papers.arxiv_2409_19240.laplaceSourceKernel_coleInitPotential`,
     `Papers.arxiv_2409_19240.isHeatLaplaceTwoPointBVP_coleLaplaceSol`,
     `Papers.arxiv_2409_19240.realLaplaceTransform_coleHeatSeries`, and
     `Papers.arxiv_2409_19240.realLaplaceTransform_deriv_coleHeatSeries`.

## Source & Attribution

- **Title**: *Exact solution to a class of problems for the Burgers' equation on bounded intervals*
- **Author(s)**: Kwassi Anani, Mensah Folly-Gbetoula
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.19240 (`arXiv:2409.19240`); DOI: https://doi.org/10.1016/j.padiff.2024.100977; Elsevier Mathematics Journals
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, transformation, operational identity, uniqueness theorem,
and analytical example in Sections 2 and 3 of `Anani_Folly_elsarticle-template-num_R1.tex`
(`(eq01)–(eq35)`) is formalized on canonical shared carriers (`TauCeti.PDE`,
`LaplaceTransform.realLaplaceTransform`, `FourierSeries`, and Lerch uniqueness) under standard Lean
axioms.

Four typographical and algebraic discrepancies in the compiled source text are refuted on
genuine canonical-carrier instances satisfying all standing assumptions and repaired sharply in
`Papers.arxiv_2409_19240.Errata` and the main modules; see
`## Formalization Notes`. Section 1 introductory commentary, Section 3 numerical discretizations/plots
(`pdepe()`, `invlap.m`, `Fig1.pdf`, `Fig2.pdf`, execution-time benchmarks), and Section 4 future-work
remarks are numerical/expository prose rather than mathematical theorem statements.

## Module Structure

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2409_19240/Defs.lean) | `IsDirichletBurgersIBVP`, `hopfColeInitialPotential`, `IsReactionDiffusionIBVP`, `IsHomRobinHeatIBVP`, `IsLaplaceTwoPointBVP`, `IsHeatLaplaceTwoPointBVP`, `kernelHeatInit`, `kernelHeatSource`, `laplaceSourceKernel`, `laplaceSourceKernelDeriv`, `boundaryChi`, `boundaryMatrix`, `boundaryVec`, `boundaryRhs`, `operationalSol`, `operationalSolDeriv`, `hopfColeLaplaceRatio` (`(eq01)–(eq28)`) |
| [HopfColeAndBVP.lean](Papers/arxiv_2409_19240/HopfColeAndBVP.lean) | Hopf–Cole initial potential `(eq07)`, boundary equivalence `(eq08)–(eq09)`, IBVP reduction `isDirichletBurgersIBVP_coleHopfTransform`, Laplace differentiation, BVP reduction `(eq10)–(eq16)`, `det_boundaryMatrix`, global dissipative & large-`p` invertibility |
| [OperationalSolution.lean](Papers/arxiv_2409_19240/OperationalSolution.lean) | Cauchy–Schlömilch Laplace transform `(eq18)` / `(eq20)–(eq21)`, $C^1$/$C^2$ regularity & ODE of `laplaceSourceKernel`, forward/converse Green-identity theorems `(eq17)`/`(eq19)`/`(eq22)`/`(eq28)`, Robin ratios `(eq23)–(eq24)`, Lerch recovery `(eq27)` |
| [Example1Wood.lean](Papers/arxiv_2409_19240/Example1Wood.lean) | Wood's exact solution `(eq29)–(eq31)` (`TauCeti.PDE.woodBurgersSol`, `TauCeti.PDE.woodHeatPotential`), initial potential, `IsHomRobinHeatIBVP` & `IsDirichletBurgersIBVP`, corrected Laplace closed forms `woodLaplaceSol`/`woodLaplaceSolDeriv`, `boundaryMatrix_mulVec_woodLaplaceSol`, Lerch recovery |
| [Example2ColeSeries.lean](Papers/arxiv_2409_19240/Example2ColeSeries.lean) | Cole's initial potential `(eq07)` (`coleTheta`, `coleInitPotential`), Fourier cosine series `(eq33)` (`coleCosZero`, `coleCosCoeff`, `coleHeatNormalized`, `coleHeatSeries`, `coleBurgersSol`), $O(n^{-4})$ decay, `t = 0` Fourier cosine convergence |
| [Example2ColeIBVP.lean](Papers/arxiv_2409_19240/Example2ColeIBVP.lean) | Termwise spatial/temporal differentiation, `isHomRobinHeatIBVP_coleHeatSeries`, $2$-periodic parabolic minimum principle positivity `coleHeatNormalized_pos`, `isDirichletBurgersIBVP_coleBurgersSol`, uniform derivative bounds |
| [Example2ColeLaplace.lean](Papers/arxiv_2409_19240/Example2ColeLaplace.lean) | Corrected Laplace closed forms `(eq34)–(eq35)` (`coleEta`, `coleIntegralOp`, `coleK`, `coleLaplaceSourceDeriv`, `coleLaplaceSol`, `coleLaplaceSolDeriv`), split kernel representation, `isHeatLaplaceTwoPointBVP_coleLaplaceSol`, `boundaryMatrix_mulVec_coleLaplaceSol` |
| [Example2Cole.lean](Papers/arxiv_2409_19240/Example2Cole.lean) | Two-point BVP uniqueness `eqOn_of_isHeatLaplaceTwoPointBVP`, exact `realLaplaceTransform` agreement for `coleHeatSeries` and its spatial derivative, Lerch recovery & unconditional instantiation `hopfColeLaplaceRatio_coleHeatSeries_eq_coleBurgersSol` |
| [Errata.lean](Papers/arxiv_2409_19240/Errata.lean) | Genuine-carrier counterexamples (`erratum1_matrix_orientation_disproof`, `erratum2_eq24_ratio_disproof`, `erratum3_example1_factor_three_disproof`, `erratum4_example2_literal_notation_disproof`, `erratum4_example2_split_sign_disproof`) |
| [../arxiv-2409.19240.lean](Papers/arxiv_2409_19240/) | Root export umbrella importing all nine modules above |

## Main Results

- **Hopf–Cole & Laplace BVP reduction**: `Papers.arxiv_2409_19240.isDirichletBurgersIBVP_coleHopfTransform`,
  `Papers.arxiv_2409_19240.isLaplaceTwoPointBVP_realLaplaceTransform`,
  `Papers.arxiv_2409_19240.isHeatLaplaceTwoPointBVP_realLaplaceTransform`,
  `Papers.arxiv_2409_19240.boundaryMatrix_isUnit_of_dissipative`,
  `Papers.arxiv_2409_19240.exists_boundaryMatrix_isUnit`.
- **Operational solution & Green identity**: `Papers.arxiv_2409_19240.realLaplaceTransform_kernelHeatInit`,
  `Papers.arxiv_2409_19240.realLaplaceTransform_kernelHeatSource`,
  `Papers.arxiv_2409_19240.isLaplaceTwoPointBVP_implies_operationalSol`,
  `Papers.arxiv_2409_19240.operationalSol_isLaplaceTwoPointBVP`,
  `Papers.arxiv_2409_19240.laplace_robin_ratio_left`,
  `Papers.arxiv_2409_19240.laplace_robin_ratio_right`,
  `Papers.arxiv_2409_19240.hopfColeLaplaceRatio_eq_of_laplace_eq`.
- **Example 1 (Wood)**: `Papers.arxiv_2409_19240.isDirichletBurgersIBVP_woodBurgersSol`,
  `Papers.arxiv_2409_19240.isHomRobinHeatIBVP_woodHeatRescaledPotential`,
  `Papers.arxiv_2409_19240.realLaplaceTransform_woodHeatRescaledPotential`,
  `Papers.arxiv_2409_19240.isHeatLaplaceTwoPointBVP_woodLaplaceSol`,
  `Papers.arxiv_2409_19240.hopfColeLaplaceRatio_woodHeatRescaledPotential_eq_woodBurgersSol`.
- **Example 2 (Cole)**: `Papers.arxiv_2409_19240.coleCosCoeff_decay`,
  `Papers.arxiv_2409_19240.coleHeatSeries_at_zero`,
  `Papers.arxiv_2409_19240.coleHeatNormalized_pos`,
  `Papers.arxiv_2409_19240.isHomRobinHeatIBVP_coleHeatSeries`,
  `Papers.arxiv_2409_19240.isDirichletBurgersIBVP_coleBurgersSol`,
  `Papers.arxiv_2409_19240.isHeatLaplaceTwoPointBVP_coleLaplaceSol`,
  `Papers.arxiv_2409_19240.realLaplaceTransform_coleHeatSeries`,
  `Papers.arxiv_2409_19240.hopfColeLaplaceRatio_coleHeatSeries_eq_coleBurgersSol`.
