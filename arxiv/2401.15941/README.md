# Formalization of `arXiv:2401.15941v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, implicit–explicit (IMEX) Runge–Kutta time
discretizations, local discontinuous Galerkin (LDG) spatial operators, $\mathcal{Q}^0$ M-matrix
theory, discrete energy conservation, and positivity-preserving / TVB limiters from **Shaoqin
Zheng, Min Tang, Qiang Zhang, and Tao Xiong**, *High order conservative LDG-IMEX methods for the
degenerate nonlinear non-equilibrium radiation diffusion problems* (`arXiv:2401.15941v1`, submitted
2024-01-29).

## Formalization Notes

Source audited: Shaoqin Zheng, Min Tang, Qiang Zhang, and Tao Xiong, *High order conservative
LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation diffusion problems*,
`arXiv:2401.15941v1` (`main.tex`, submitted 2024-01-29).

1. **Predictor `B`-equation exchange factor `4` and weak-form sign reversal (`main.tex`, Sections
   2.2–2.3 and 3.2–3.4)**:
   - *Compiled locations*: Eq. (2.9b) (line 336), `\text{RHS}_B^{(i)}` (line 360), Eq. (2.11b)
     (line 375), Eq. (2.12b) (line 383), Eq. (3.1b) (line 464), Eq. (3.4b) (line 565),
     `\text{RHS}_B^{(i)}(\nu)` (line 594), and Eq. (3.7b) (lines 623, 627, 668).
   - *Description*: Multiplying the material temperature equation of Eq. (1.1) by $4 T^3$ with
     $\sigma(T) = z^3 / T^3$ yields $4 z^3 (E - B)$ on the right-hand side of Eq. (2.1b)
     (line 219) and Eq. (2.2b) (line 232), verified in
     `Papers.arxiv_2401_15941.absorptionCrossSection_mul_fourth_pow_sub`. In the multi-stage
     displays Eq. (2.9b), Eq. (2.11b), and Eq. (2.12b), the factor $4$ is omitted (`z^3(E - B)`
     rather than `4 z^3(E - B)`), which changes the coupling strictly whenever $z \neq 0$ and
     $E \neq B$ (`four_mul_cube_source_ne_cube_source`, `four_mul_cube_source_ne_cube_source_witness`,
     `predictorAtomicScale_discrepancy_witness`). In addition, the LDG weak formulations
     Eq. (3.1b) (line 464) and Eq. (3.4b) / `\text{RHS}_B^{(i)}(\nu)` (lines 565, 594) write
     $+\left(z^3(\tilde{B}_h - \tilde{E}_h), \nu\right)$ with reversed sign instead of
     $+\left(4 z^3(\tilde{E}_h - \tilde{B}_h), \nu\right)$ (or
     $+\left(z^3(\tilde{E}_h - \tilde{B}_h), \nu\right)$). Moving
     $+\left(z^3(\tilde{B}_h - \tilde{E}_h), \nu\right)$ to the left-hand side of Eq. (3.7b)
     produces a bottom-left block $M_3 = +a_{ii} Z_h$ (contradicting $M_3 = -a_{ii} Z_h$ on line
     668) with strictly positive off-diagonal entries whenever $a_{ii} > 0$ and $z > 0$, so the
     resulting block matrix is neither a Z-matrix nor an M-matrix
     (`Papers.arxiv_2401_15941.predictorSignTypo_not_isZMatrix_witness`).
   - *Formalization*: Both the exact scaled coupling $c_B = 4 z^3$ (`atomicMatrixQ0Scaled`) and the
     unscaled display $c_B = z^3$ (`atomicMatrixQ0`) with the sign $(\tilde{E}_h - \tilde{B}_h)$
     matching Eq. (3.7b) and $M_3 = -a_{ii} Z_h$ are formalized and proved to satisfy Theorem 1
     (`predictorMatrixQ0_isNonsingularMMatrix`,
     `predictorMatrixQ0OfTemp_fourth_root_isNonsingularMMatrix`).

2. **Four-argument vs. three-argument `minmod` formula and troubled-cell test (`main.tex`,
   Section 3.5, lines 745–758, 791–794, 800–803)**:
   - *Compiled locations*: Unnumbered displays in Section 3.5 on lines 745–746, 755–756, 758,
     791–792, 794, 800–801, and 803.
   - *Description*: Lines 745–746, 791–792, and 800–801 pass four arguments $(a, b, c, d)$ with
     $d = \frac{1}{4}(\bar{u}_{j+1} - \bar{u}_{j-1})$ to $\mathrm{TVB\ minmod}$, and the left-hand
     side of line 755 writes $\mathrm{minmod}(a, b, c, d)$, whereas the right-hand side of line 755
     checks only $a b > 0, a c > 0$ and evaluates $\mathrm{sign}(a)\min(\lvert a\rvert,
     \lvert b\rvert, \lvert c\rvert)$, omitting $d$
     (`Papers.arxiv_2401_15941.minmod3_ne_minmod4_witness`,
     `Papers.arxiv_2401_15941.exists_minmod3_ne_minmod4`). Furthermore, lines 758, 794, and 803
     state the troubled-cell test as $u_{j-1/2}^{+,(\mathrm{mod})} \neq u_{j-1/2}^+$ or
     $u_{j+1/2}^{-,(\mathrm{mod})} \neq u_{j+1/2}^-$, comparing the modified cell-average
     deviations against raw endpoint values rather than against the unmodified deviations
     $\bar{u}_j - u_{j-1/2}^+$ and $u_{j+1/2}^- - \bar{u}_j$; on the smooth quadratic
     $u(x) = 1 + x^2 - 1/12$ on $[-1/2, 1/2]$ with $\bar{u}_j = 1$, $M = 1$, $h = 1$, the TVB
     smoothness zone leaves both deviations $\mp 1/6$ unmodified while $-1/6 \neq 7/6 = u(-1/2)$
     (`Papers.arxiv_2401_15941.tvbLimiter1D_literal_troubled_witness`).
   - *Formalization*: Both `minmod4` / `tvbMinmod4` and `minmod3` / `tvbMinmod3` are formalized in
     `TVBLimiters.lean`, and `tvbLimiter1D` / `tvbLimiter2D` compare modified deviations against
     the unmodified deviations so smooth polynomials in the TVB zone and affine profiles with
     $\theta \ge 1$ (`tvbLimiter1D_affine_exact`) are preserved.

3. **Theorem 1 positivity guard and explicit parameter assumptions (`main.tex`, Section 3.4,
   lines 713–716)**:
   - *Description*: Theorem 1 (`main.tex`, line 715) informally writes $\tilde{U}^{(i)} \ge 0$,
     whereas $\sigma(\tilde{T}) = z^3 / \tilde{T}^3$ (Eq. (1.2), line 144) divides by zero at
     $\tilde{T} = \tilde{B}^{1/4} = 0$, and Section 1 Requirement III (line 186) restricts the
     physical model to positive temperature $T > 0$. Moreover, $A(\tilde{U}^{(i)})$ depends on
     $\tilde{U}^{(i)} = (\tilde{\boldsymbol{E}}_c, \tilde{\boldsymbol{B}}_c)$ only through
     $\tilde{T} = \tilde{B}^{1/4}$ and requires positive mesh volume and time step
     $\mathrm{vol}, \Delta t > 0$ as well as nonnegative parameters $a_{ii}, \alpha_0, \beta_0, z
     \ge 0$.
   - *Formalization*: `predictorMatrixQ0_isNonsingularMMatrix` covers all nonnegative cross-sections
     $\sigma \ge 0$ and couplings $c_B \ge 0$, while `predictorMatrixQ0OfTemp_isNonsingularMMatrix`
     and `predictorMatrixQ0OfTemp_fourth_root_isNonsingularMMatrix` impose the classical domain
     guard $0 < \tilde{T}$ ($0 < \tilde{B}$) together with $0 < \mathrm{vol}, \Delta t$ and
     $0 \le a_{ii}, \alpha_0, \beta_0, z$ (shown sharp by `predictorNegAii_not_isZMatrix_witness`,
     `predictorNegAlpha_not_isZMatrix_witness`, `predictorNegBeta_not_isZMatrix_witness`,
     `predictorNegZ_not_isZMatrix_witness`, and `predictorNegTemp_not_isZMatrix_witness`).

4. **General $\mathcal{Q}^{\mathbf{k}}$ ($k \in \{0, 1, 2\}$) variational formulation vs. $\mathcal{Q}^0$
   matrix theory (`main.tex`, Sections 3.2–3.6 and Theorem 1)**:
   - *Description*: Sections 3.2–3.3, Section 3.5, and Algorithm 1 formulate the fully-discrete
     LDG-IMEX schemes, conservation property, and limiter loop on general $\mathcal{Q}^{\mathbf{k}}$
     spaces ($k_1, k_2 \in \{0, 1, 2\}$), whereas the M-matrix theorem (Theorem 1, lines 714–716)
     is proved specifically for piecewise-constant $\mathcal{Q}^0$ elements.
   - *Formalization*: `LDGBilinearForms.lean`, `LDGMatrixAssembly.lean`, `PredictorCorrector.lean`,
     `DiscreteConservation.lean`, and `AlgorithmQk.lean` formalize both the general
     $\mathcal{Q}^{\mathbf{k}}$ ($k_1, k_2 \in \{0, 1, 2\}$) variational operators, mass/absorption
     matrix assembly, IMEX predictor-corrector schemes, discrete total-energy conservation,
     projected $\mathcal{Q}^1$ PP/TVB limiters (`applyPPLimiter2DQ1`, `applyTVBLimiter2DPeriodicQ1`),
     and full multi-stage Algorithm 1 (`IsAlgorithmPeriodic2DQkStep`, witnessed with active 2D TVB
     limiting in `witness_algorithmPeriodic2DQ1_active_limiter`), as well as the $\mathcal{Q}^0$
     matrix specialization and elimination bridges for Theorem 1 and `IsAlgorithmQ0Step`.

5. **Corrector Eq. (3.5a) auxiliary gradient subscript (`main.tex`, Section 3.3, line 577)**:
   - *Description*: In Eq. (3.5a) (line 577), the implicit corrector divergence term is written
     with $\tilde{\mathbf{p}}$ instead of $\mathbf{p}^{(i)}$ defined in Eq. (3.5d) (line 582),
     whereas the first-order scheme Eq. (3.2a) (line 492), stage history $\text{RHS}_E^{(i)}$
     (line 592), and matrix form Eq. (3.8a) (line 633) all use the corrector gradient
     $\mathbf{p}^{(i)}$ associated with $E_h^{(i)}$.
   - *Formalization*: `IsVariationalCorrectorStageQk` and `IsAlgorithmPeriodic2DQkStep` use the
     corrector gradient $\mathbf{p}^{(i)}$ matching Eq. (3.2a), Eq. (3.5d), and Eq. (3.8a).

## Source & Attribution

- **Title**: *High order conservative LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation diffusion problems*
- **Author(s)**: Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong
- **Copyright**: Copyright © 2024 Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15941 (`arXiv:2401.15941v1`, 2024-01-29); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every declaration in `Papers.arxiv_2401_15941` is proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional
conjecture hypotheses.

- **Formalized content (Sections 1–3 and Appendix A)**:
  - **Section 1 (`ContinuousModel.lean`)**: Continuous two-temperature (2T) non-equilibrium
    radiation diffusion PDE on `EuclideanSpace ℝ (Fin d)` with constitutive coefficients
    $\sigma(z, T) = z^3 / T^3$, $D_r = (3\sigma + \lvert\nabla E\rvert / E)^{-1}$, and
    $D_t = \kappa T^{5/2}$; exact cancellation of exchange source terms yielding total-energy
    conservation (`isTwoTempSolution_add_conservation`); reduction at thermal equilibrium $E = T^4$
    to the gray radiative diffusion equation (`isTwoTempSolution_equilibrium_gray`); chain-rule
    derivation of the non-conservative predictor PDE for $B = T^4$ with
    $\mathcal{H} = 4\kappa[\nabla\cdot(T^{11/2}\nabla T) - 3 T^{9/2}\lvert\nabla T\rvert^2]$
    (`four_mul_cube_mul_div_materialConduction_eq`,
    `isPredictorReformulation_of_isTwoTempSolution`); and equivalence of the conservative
    $Q = E + T$ corrector system (`isCorrectorReformulation_iff_isTwoTempSolution`).
  - **Section 2 & Appendix A (`IMEXTableaux.lean`, `IMEXSemiDiscrete.lean`)**: Globally stiffly
    accurate IMEX Runge–Kutta double Butcher tableaux on canonical `IMEXButcherTableau`, stage-output
    coincidence with the final stage (`imexStageOut_eq_last_of_isGloballyStifflyAccurate`), full
    verification of Appendix A Tableaux A.1 (`imexOrder1Tableau`, reusing `ars111Tableau`), A.2
    (`imexOrder2Tableau`, 3-stage 2nd-order with $\gamma = 1/2$), and A.3 (`imexOrder3Tableau`,
    reusing `ars443Tableau`), continuous first-order and multi-stage IMEX predictor-corrector steps
    with linear diffusion penalization, and continuous Picard fixed-point equivalences.
  - **Section 3.1–3.2 & Remark 2 (`LDGBasisFluxes.lean`, `LDGBilinearForms.lean`)**: Scalar and
    normal-vector interface jumps and averages, alternating left-right fluxes, central radiation
    diffusion flux, mean-value theorem localization and positivity for the nonlinear conduction
    fluxes $\hat{d}_h$ and $\hat{D}_{t,h}$ (`conductionFluxAux_eq_rpow_mem_Ioo`,
    `materialDiffusionFlux_eq_rpow_mem_Ioo`), exact $L^2$ orthogonality and squared norms of the 1D
    and 2D local polynomial bases up to degree 2 (`integral_cellBasis1D_mul`,
    `integral_cellBasis2D_mul`), general $\mathcal{Q}^{\mathbf{k}}$ ($k_1, k_2 \in \{0, 1, 2\}$)
    and $\mathcal{Q}^0$ discrete LDG bilinear operators
    $\mathcal{K}_h, \mathcal{L}_h, \mathcal{C}_h, \mathcal{F}_h, \mathcal{D}_h$ on periodic and
    homogeneous Neumann grids, conservative telescoping against $1$ vs. non-conservative predictor
    volume residual, and Remark 2 Marshak boundary flux consistency.
  - **Section 3.3–3.6 & Theorem 1 (`LDGMatrixAssembly.lean`, `LDGMatrixProperties.lean`,
    `PredictorMMatrix.lean`, `PredictorCorrector.lean`, `DiscreteConservation.lean`,
    `AlgorithmQk.lean`)**: Assembly of general $\mathcal{Q}^{\mathbf{k}}$ mass and quadrature-based
    absorption matrices (`massMatrixQk`, `absorptionMatrixQk`), elimination of $\mathcal{Q}^0$
    auxiliary LDG gradients (`ldgL*1D/2D_of_grad_eq_mulVec`) onto canonical
    `Matrix.periodicLaplacian` and `Matrix.neumannLaplacian1D` carriers, 1-point Gauss–Legendre
    quadrature exactness on `Quadrature.gaussLegendreUnitRule`, **Theorem 1**
    proving that the $2 \times 2$ block predictor matrix $A(\tilde{U}^{(i)})$ is a nonsingular
    M-matrix (`Matrix.IsNonsingularMMatrix`) and inverse-monotone (`Matrix.IsMonotone`) on
    $\mathcal{Q}^0$ elements under positive temperature $\tilde{T} > 0$ and nonnegative IMEX
    diagonal $a_{ii} \ge 0$ (`predictorMatrixQ0_isNonsingularMMatrix`,
    `predictorMatrixQ0OfTemp_isNonsingularMMatrix`), specializations to 1D/2D periodic and Neumann
    grids and Appendix A tableaux, corrector `Q` and `E` M-matrix monotonicity, Gauss elimination
    Schur complement (`blockSystem_iff_schurElimination`), general $\mathcal{Q}^{\mathbf{k}}$ and
    $\mathcal{Q}^0$ discrete first-order and multi-stage IMEX-LDG systems
    (`IsVariationalPredictorStageQk`, `IsVariationalCorrectorStageQk`), full limiter-equipped
    Algorithm 1 (`IsAlgorithmPeriodic2DQkStep`) with concrete TVB-limited 2D $\mathcal{Q}^1$
    trajectory (`witness_algorithmPeriodic2DQ1_active_limiter`) alongside `IsAlgorithmQ0Step`, and
    exact discrete total-energy conservation in both $\mathcal{Q}^{\mathbf{k}}$ variational form and
    $\mathcal{Q}^0$ matrix form (`variationalHighOrderCorrectorPeriodic2DQk_conservation`,
    `isAlgorithmPeriodic2DQkStep_total_energy_conserved`, `isAlgorithmQ0Step_total_energy_conserved`).
  - **Section 3.5 (`PositivityLimiters.lean`, `TVBLimiters.lean`, `DiscreteConservation.lean`)**:
    1D and 2D positivity-preserving limiters $P\Pi_h^1$ and $P\Pi_h$ (pointwise lower bound
    $\ge u_{\mathrm{cold}}$, corner extrema and at-most-two-adjacent-violated-corners geometry on
    $\mathcal{P}^1$, and exact cell-average conservation when $\bar{u} \ge u_{\mathrm{cold}}$),
    1D/2D generalized TVB minmod limiters built on `NumericalAnalysis.FiniteVolume.minmod`
    (contraction bounds, affine exactness for $\theta \ge 1$, exact cell-mean conservation on 1D
    and 2D $\mathcal{Q}^1$ elements, and a $\mathcal{Q}^2$ non-conservation witness illustrating
    Example 4.3), and their $L^2$ modal projections onto $\mathcal{Q}^1$ (`applyPPLimiter2DQ1`,
    `applyTVBLimiter2DPeriodicQ1`, `applyQ2Limiter_nonconservative_example`).
- **Floating-point numerical experiments and open iteration question (Section 4)**: Section 4 reports empirical floating-point convergence tables and shock/blast-wave
  plots rather than mathematical theorems, and Remark 4 notes that
  theoretical convergence of the nonlinear Picard iteration remains an open problem. In Theorem 1, `predictorMatrixQ0_isNonsingularMMatrix` holds for all $\sigma \ge 0$, while
  `predictorMatrixQ0OfTemp_isNonsingularMMatrix` imposes the paper's standing physical positivity
  requirement $\tilde{T} > 0$ (Section 1, Requirement III) so that $\sigma = z^3 / \tilde{T}^3$ is
  classically well-defined without division by zero. See `## Formalization Notes` for compiled-source
  formula discrepancies and their formal counterexamples.

## Module Overview

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2401_15941/ContinuousModel.lean` | Continuous 2T PDE, total-energy conservation, gray equilibrium limit, and `B = T⁴` / `Q = E + T` reformulations |
| `Papers/arxiv_2401_15941/IMEXTableaux.lean` | Globally stiffly accurate IMEX-RK tableaux and Appendix A Tableaux A.1–A.3 |
| `Papers/arxiv_2401_15941/IMEXSemiDiscrete.lean` | Continuous first-order and multi-stage IMEX predictor-corrector equations and Picard iterations |
| `Papers/arxiv_2401_15941/LDGBasisFluxes.lean` | Interface jumps/averages, alternating and mean-value numerical fluxes, and 1D/2D orthogonal cell bases |
| `Papers/arxiv_2401_15941/LDGBilinearForms.lean` | General $\mathcal{Q}^{\mathbf{k}}$ and $\mathcal{Q}^0$ LDG bilinear operators, conservative telescoping, and Marshak boundary fluxes |
| `Papers/arxiv_2401_15941/LDGMatrixAssembly.lean` | General $\mathcal{Q}^{\mathbf{k}}$ and $\mathcal{Q}^0$ matrix assembly, auxiliary gradient elimination, and 2D Gauss quadrature |
| `Papers/arxiv_2401_15941/LDGMatrixProperties.lean` | Z-matrix, symmetry, positive semidefiniteness, zero row/column sums, and diagonal dominance of `-S_h` |
| `Papers/arxiv_2401_15941/PositivityLimiters.lean` | 1D and 2D positivity-preserving limiters $P\Pi_h^1$ and $P\Pi_h$ |
| `Papers/arxiv_2401_15941/TVBLimiters.lean` | 1D and 2D generalized TVB minmod limiters and cell-mean conservation |
| `Papers/arxiv_2401_15941/PredictorMMatrix.lean` | Block predictor/corrector matrices, Main Theorem 1, and sharpness counterexamples |
| `Papers/arxiv_2401_15941/PredictorCorrector.lean` | Schur elimination, general $\mathcal{Q}^{\mathbf{k}}$ and $\mathcal{Q}^0$ IMEX-LDG systems, and Picard steps |
| `Papers/arxiv_2401_15941/DiscreteConservation.lean` | General $\mathcal{Q}^{\mathbf{k}}$ and $\mathcal{Q}^0$ discrete energy conservation, projected $\mathcal{Q}^1$ limiters, and $\mathcal{Q}^0$ witnesses |
| `Papers/arxiv_2401_15941/AlgorithmQk.lean` | Limiter-equipped multi-stage $\mathcal{Q}^{\mathbf{k}}$ Algorithm 1, total-energy conservation, and active TVB $\mathcal{Q}^1$ witness |
