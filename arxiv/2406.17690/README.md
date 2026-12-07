# Explicit Solutions for Coupled Reaction-Diffusion and Burgers-Type Equations with Variable Coefficients Through a Riccati System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of José M. Escorcia and Erwin Suazo, *On Explicit Solutions for Coupled Reaction-Diffusion and Burgers-Type Equations with Variable Coefficients Through a Riccati System* (`arXiv:2406.17690v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized theorems.

## Formalization Notes

The notes below record statement discrepancies and missing algebraic compatibility hypotheses identified while formalizing José M. Escorcia and Erwin Suazo, *On Explicit Solutions for Coupled Reaction-Diffusion and Burgers-Type Equations with Variable Coefficients Through a Riccati System*, `arXiv:2406.17690v1` (`Manuscript.tex`). All counterexamples and amended statements below are formalized inside `namespace Papers.arxiv_2406_17690` under standard Lean axioms.

### 1. Two-Component DLV Traveling-Wave Spatial Wavenumber (–)

- **Location**: `Manuscript.tex`, Section 2.2 (–, lines 168 and 172), Example 3.2.1 (lines 576 and 579), and Example 3.2.2 (lines 614 and 617).
- **Note**: The argument of `\tanh` is printed with `\frac{\sqrt{A}}{24}` instead of `\sqrt{\frac{A}{24}}`. Substituting the literal expression into `u_{\tau} = u_{\xi\xi} + u(a_1 - b_1 u - c_1 v)` produces a diffusion term proportional to `A / 576` rather than `A / 24` (note that `576 / 24 = 24`).
- **Counterexample and formalization**: `not_isTwoCompDLVSol_paper_wave_coeff` (in [ClassicalSystems.lean](Papers/arxiv_2406_17690/ClassicalSystems.lean)) disproves the printed coefficient `\sqrt{A}/24` at `a_1 = a_2 = 24, b_1 = b_2 = 1, c_1 = c_2 = 0, A = 24, B = 1`. Using `\sqrt{A/24}` (`twoCompDLVWaveU`, `twoCompDLVWaveV`), `isTwoCompDLVSol_twoCompDLVWave`, `isGenTwoCompDLVSolOn_ex321`, and `isGenTwoCompDLVSolOn_ex322` establish the exact solutions.

### 2. Two-Component DLV Case 2 Compatibility and Extinction Hypotheses (Section 2.2, lines 174–190)

- **Location**: `Manuscript.tex`, Section 2.2 (lines 174–181; asymptotic behavior  at lines 182–186).
- **Note**:
  1. For the second branch `\nu_0 = a_2 / c_2`, `A = a_1 - a_2 c_1 / c_2`, `B = b_1 + c_1 \nu_1` with `c_1 \neq c_2` and `\nu_1 = (b_1 - b_2)/(c_2 - c_1)`, satisfying the second PDE  requires `(a_2 - 2 c_2 \nu_0)\nu_1 - b_2 \nu_0 = A \nu_1`, equivalently the algebraic compatibility condition `a_1 c_2 (b_1 - b_2) + a_2 b_1 (c_2 - c_1) = 0`, which is not stated in the branch display on lines 176–180.
  2. The piecewise definition of `\nu_1` on line 180 leaves mixed cases (`c_1 \neq c_2, b_1 = b_2` and `c_1 = c_2, b_1 \neq b_2`) unaddressed.
  3. The extinction limit  (line 184) additionally relies on this PDE compatibility condition (so that `\nu_1 = -a_2 b_1 / (a_1 c_2)`) together with `a_1 \neq 0, b_1 \neq 0, c_2 \neq 0` and `a_2 > 0` for `\hat{A} > \max\{\hat{B}, \hat{C}\}` to imply `A > 0`.
- **Counterexample and formalization**: `not_isTwoCompDLVSol_case2_unconstrained` (in [ClassicalSystems.lean](Papers/arxiv_2406_17690/ClassicalSystems.lean)) shows that `(a_1, a_2, b_1, b_2, c_1, c_2) = (4, 2, 2, 1, 1, 2)` (`\nu_0 = 1, A = 3, \nu_1 = 1, B = 3`) satisfies all stated branch formulas on lines 176–180 while failing . The explicit compatibility condition is captured in `twoCompDLVCase2_compat` (and `twoCompDLVCase1_compat`), and the extinction limit is proved under the required hypotheses in `tendsto_twoCompDLVWave_case1_atTop` and `tendsto_twoCompDLVWave_extinction_of_ratio`.

### 3. Coupled Burgers Traveling-Wave Compatibility Constraints (–, `Fig7`, `Fig8`)

- **Location**: `Manuscript.tex`, Section 2.4 (–, lines 248–254), and caption parameter tuples of  (line 849) and  (line 866).
- **Note**: Equations – state a traveling-wave solution for unconstrained parameters `(b_1, b_2, c_1, c_2, B)` with `A = 4 c_1 c_2 - 1/(4 c_1) - 2`. Direct substitution into – gives four polynomial constraints in `(b_1, b_2, c_1, c_2, A, B)` required for the `\operatorname{sech}^2` and `\tanh \operatorname{sech}^2` coefficients to vanish. In particular, the parameter values listed in  (`b_1 = 2, b_2 = 1, c_1 = c_2 = 2, A = -111/8, B = -1`) and  (`b_1 = 2, b_2 = 1, c_1 = c_2 = 2, A = 111/8, B = 1`) do not satisfy these constraints (nor does `A = -111/8` match `4 c_1 c_2 - 1/(4 c_1) - 2 = 111/8` in `Fig7`).
- **Counterexample and formalization**: `not_isCoupledBurgersSol_unconstrained` (in [ClassicalSystems.lean](Papers/arxiv_2406_17690/ClassicalSystems.lean)), `not_isGenCoupledBurgersSolOn_ex341_fig7`, and `not_isGenCoupledBurgersSolOn_ex342_fig8` (in [GrayScottAndBurgersExamples.lean](Papers/arxiv_2406_17690/GrayScottAndBurgersExamples.lean)) disprove the unconstrained and `Fig7`/`Fig8` parameter tuples. The four polynomial compatibility conditions are proved sufficient in `isCoupledBurgersSol_coupledBurgersWave`, `isGenCoupledBurgersSolOn_ex341_wave`, and `isGenCoupledBurgersSolOn_ex342_wave`, and non-degenerate compatible parameter tuples with `A = 4 c_1 c_2 - 1/(4 c_1) - 2`, `A \neq 0`, `B > 1` are constructed in `exists_coupledBurgersWave_params`, `exists_isGenCoupledBurgersSolOn_ex341_wave`, and `exists_isGenCoupledBurgersSolOn_ex342_wave`.

### 4. Second Spatial Derivative Formula in Proof of Theorem 

- **Location**: `Manuscript.tex`, Section 3.1 (, line 298).
- **Note**: In the expansion of `\psi_{xx}`, the third term inside the bracket is printed as `u(2\alpha x + \delta)` instead of `2\alpha u`. Differentiating `\psi_x = \mu^{-1/2} e^S [u(2\alpha x + \delta) + \beta u_\xi]` with respect to `x` yields `2\alpha u` for that term, which is also what cancels against the Riccati equations –.
- **Verification**: `hasDerivAt_deriv_similarityTransform_x` (in [SimilarityTransformations.lean](Papers/arxiv_2406_17690/SimilarityTransformations.lean)) proves the exact second spatial derivative formula with `2 * α t * u(...)`, and `hasDerivWithinAt_similarityTransform_riccati` derives the transformation theorems from it.

### 5. Missing Gaussian Factor and Denominator Grouping in Example 3.1.2

- **Location**: `Manuscript.tex`, Section 3.1.2 (lines 400 and 403).
- **Note**:
  1. Equation (403) omits the Gaussian factor `\exp(\alpha(t) x^2) = \exp\!\left(\frac{e^{2\cos t}[4 + (8 - e^2)t]}{t(-16 + 2e^2) - e^2} x^2\right)` from `\varphi(x, t)`.
  2. In both Eq. (400) and Eq. (403), the exponent `-(b_i + 1)\gamma(t)` writes `t/t(16-2e^2)+e^2` without parentheses around the denominator `t(16 - 2e^2) + e^2` (whereas line 381 writes `\gamma(t) = \frac{t}{t(16-2e^2)+e^2}`).
- **Counterexample and formalization**: `not_isGenLinearRDSolOn_ex312_printed` (in [LinearAndDLVExamples.lean](Papers/arxiv_2406_17690/LinearAndDLVExamples.lean)) disproves the printed Eq. (403) expression `ex312PhiPrinted` for `b_1 = 25, b_2 = 1` at `(x, t) = (1, 0)`. Using the grouped `ex312Gamma` and restored Gaussian factor in `ex312Phi`, `isGenLinearRDSolOn_ex312` proves the system solves – on `ex312Domain`.

### 6. Factor and Placement of `2\sqrt{1 + \tanh t}` in Example 3.2.1 (–)

- **Location**: `Manuscript.tex`, Section 3.2.1 (–, lines 565–566).
- **Note**: The nonlinear coefficients print `\frac{b_i e^{-\kappa(0)}}{2\sqrt{1+\tanh t}}` and `\frac{c_i e^{-\kappa(0)}}{2\sqrt{1+\tanh t}}`. By Theorem  with `a = 1/2`, `\beta = \sqrt{2}`, `\mu(t) = 1 + \tanh t`, and `\alpha = \delta = 0`, the coefficients are `-b_i a \beta^2 \mu^{1/2} e^{-\kappa(0)} = -b_i e^{-\kappa(0)} \sqrt{1 + \tanh t}` (and similarly with `c_i`), placing `\sqrt{1 + \tanh t}` in the numerator without the factor `1/2`.
- **Counterexample and formalization**: `not_isGenTwoCompDLVSolOn_ex321_printed` (in [LinearAndDLVExamples.lean](Papers/arxiv_2406_17690/LinearAndDLVExamples.lean)) proves that the printed PDE with `2\sqrt{1 + \tanh t}` in the denominator fails for `(ex321Psi 24 1 0 0, ex321Phi 24 1 0 0 0 0)`. With the numerator coefficient `-b_i e^{-\kappa(0)} \sqrt{1 + \tanh t}` and `-c_i e^{-\kappa(0)} \sqrt{1 + \tanh t}` (and `\sqrt{A/24}`), `isGenTwoCompDLVSolOn_ex321` proves the solution on `Set.univ`.

### 7. Missing Prefactor `A / (4 B)` in Example 3.2.2

- **Location**: `Manuscript.tex`, Section 3.2.2 (line 614).
- **Note**: The displayed formula for `\psi(x, t)` omits the prefactor `\frac{A}{4B}` (present in , Eq. (576), and Eq. (617) for `\varphi`), alongside the `\sqrt{A}/24` misprint noted in item 1.
- **Counterexample and formalization**: `not_isGenTwoCompDLVSolOn_ex322_printed` (in [LinearAndDLVExamples.lean](Papers/arxiv_2406_17690/LinearAndDLVExamples.lean)) disproves the printed Eq. (614) formula `ex322PsiPrinted` at `A = 24, B = 1, a_1 = a_2 = 24, b_1 = b_2 = 1, c_1 = c_2 = 0`. Restoring `A / (4 B)` and `\sqrt{A / 24}` (`ex322Psi`, `ex322Phi`), `isGenTwoCompDLVSolOn_ex322` verifies the solution.

### 8. Sign of `\operatorname{sech} t` in Example 3.2.3

- **Location**: `Manuscript.tex`, Section 3.2.3 (lines 692, 695, and 698).
- **Note**: Because `\mu(t) = \mu(0) e^{2t - 2\operatorname{sech} t}` (line 688) and `\kappa(t) = \kappa(0)`, the factor `\mu^{-1/2}(t) e^{\kappa(t)}` equals `\mu^{-1/2}(0) e^{-t + \operatorname{sech} t + \kappa(0)}`, whereas lines 692, 695, and 698 print `e^{-t - \operatorname{sech} t + \kappa(0)}` with a negative sign on `\operatorname{sech} t`.
- **Counterexample and formalization**: `not_isGenThreeCompDLVSolOn_ex323_printed` (in [LinearAndDLVExamples.lean](Papers/arxiv_2406_17690/LinearAndDLVExamples.lean)) disproves the printed `- \operatorname{sech} t` formulas (`ex323PsiPrinted`, `ex323PhiPrinted`, `ex323ChiPrinted`) at `a_1 = 4, \theta = 0, \beta_0 = 1, \gamma_0 = \varepsilon_0 = \kappa_0 = 0, \mu_0 = 1`. With `+ \operatorname{sech} t` (`ex323Psi`, `ex323Phi`, `ex323Chi`), `isGenThreeCompDLVSolOn_ex323` proves the solution on `Set.univ`.

### 9. Nonzero Source Term `M_2 = M_1` in Example 3.3.2

- **Location**: `Manuscript.tex`, Section 3.3.2 (, line 786).
- **Note**: Equation  prints `+ b_1 \operatorname{sech}^9 t\, e^{-(x - \cosh t)^2}` (`M_2 = M_1`) inside the bracket for `\varphi_t`, corresponding to `b_2 = b_1` in Theorem . However, the displayed traveling-wave solution solves the classical Gray–Scott system – only with `b_2 = 0` (`M_2 = 0`), matching Example 3.3.1 and the caption of  (`b_1 = 1/8, b_2 = 0`).
- **Counterexample and formalization**: `not_isGenGrayScottSolOn_ex332_printed` (in [GrayScottAndBurgersExamples.lean](Papers/arxiv_2406_17690/GrayScottAndBurgersExamples.lean)) proves that `(ex332Psi (1/8), ex332Phi (1/8))` fails the printed `M_2 = M_1` equation at `(x, t) = (\cosh 1, 1)`. With `M_2 = 0`, `isGenGrayScottSolOn_ex332` proves the solution for all `b_1 \le 1/4`.

### 10. Missing Factor `B` in Example 3.4.2

- **Location**: `Manuscript.tex`, Section 3.4.2 (line 901).
- **Note**: The displayed expression for `\varphi(x, t)` omits the factor `B` present in  (line 252) and Example 3.4.1 (line 878).
- **Counterexample and formalization**: `not_isGenCoupledBurgersSolOn_ex342_printed` (in [GrayScottAndBurgersExamples.lean](Papers/arxiv_2406_17690/GrayScottAndBurgersExamples.lean)) proves that even for compatible parameters satisfying `1 < B` (from `exists_coupledBurgersWave_params`), omitting `B` fails –. Restoring `B` in `ex342Phi`, `isGenCoupledBurgersSolOn_ex342_wave` and `exists_isGenCoupledBurgersSolOn_ex342_wave` verify the solution.

### 11. Typographic Subscript in Appendix 5.1 Initial Limit (line 1012)

- **Location**: `Manuscript.tex`, Section 5.1 (line 1012).
- **Note**: The initial value is printed as `\delta_0(0) = g_0(0) / (2 a(0))`, with a spurious subscript `0` on `g_0` instead of `g(0)`.
- **Verification**: `tendsto_riccatiDelta0_nhdsWithin_zero` (in [RiccatiSystems.lean](Papers/arxiv_2406_17690/RiccatiSystems.lean)) proves `\lim_{t \to 0, t \neq 0} \delta_0(t) = g(0) / (2 a(0))` (and `tendsto_riccatiAppendix_nhdsWithin_zero` proves the limits of all seven Appendix 5.1 functions).

### 12. Domain Restriction Without Absolute Value in Appendix 5.2 (lines 1025 and 1029)

- **Location**: `Manuscript.tex`, Section 5.2 (lines 1025 and 1029).
- **Note**: The explicit formula `\kappa_2(t) = -\ln \lvert \int_0^t h(s)\,ds + e^{-\kappa_2(0)} \rvert` satisfies `\kappa_2'(t) = -h(t)e^{\kappa_2(t)}` on the positive region `\int_0^t h(s)\,ds + e^{-\kappa_2(0)} > 0`, where `\lvert \cdot \rvert` is redundant. Wherever `\int_0^t h(s)\,ds + e^{-\kappa_2(0)} < 0` and `h(t) \neq 0`, `\kappa_2'(t) = +h(t) e^{\kappa_2(t)} \neq -h(t) e^{\kappa_2(t)}`.
- **Counterexample and formalization**: `not_hasDerivAt_modifiedRiccatiKappa2_abs_neg` (in [RiccatiSystems.lean](Papers/arxiv_2406_17690/RiccatiSystems.lean)) disproves the absolute-value formula for `h \equiv -1, \kappa_2(0) = 0, t = 2`, while `isModifiedRiccatiSystemOn_appendix` establishes `IsModifiedRiccatiSystemOn` under the positivity hypothesis `\int_0^t h(s)\,ds + e^{-\kappa_2(0)} > 0`.

## Source & Attribution

- **Title**: *On Explicit Solutions for Coupled Reaction-Diffusion and Burgers-Type Equations with Variable Coefficients Through a Riccati System*
- **Author(s)**: José M. Escorcia, Erwin Suazo
- **Copyright**: Copyright © 2024 José M. Escorcia, Erwin Suazo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17690 (`arXiv:2406.17690v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All compiled definitions, theorems, propositions, traveling-wave formulas, similarity reductions, long-time asymptotics, Section 3.1–3.4 variable-coefficient examples, and Section 5 Appendix integration formulas from `Manuscript.tex` (`arXiv:2406.17690v1`, lines 1–1039) are formalized and proved under standard Lean axioms inside `namespace Papers.arxiv_2406_17690`:

- **Verified scope**: Every theorem and lemma is proved unconditionally (except where explicit algebraic or regularity hypotheses are required, as recorded in `## Formalization Notes`) using canonical carriers from `Mathlib`, `TauCeti.Analysis.SpecialFunctions.Hyperbolic`, `PaperLib.Analysis.ODE.Riccati`, and `PaperLib.Analysis.ODE.Wronskian`.
- **Printed discrepancies**: Several misprints and omitted algebraic compatibility conditions in the source manuscript fail the stated PDE or ODE systems when taken verbatim. Each discrepancy has a compiling counterexample and a verified amended statement documented in `## Formalization Notes`.
- **Non-theorem content**: The 3D surface/contour figures (`Fig1`–`Fig8`, numerical plots of the Section 3 examples), informal discussion of unanalyzed systems in Section 4 (e.g. the Brusselator and Noyes–Field models), and the referenced Mathematica notebook are outside the mathematical theorem scope, though the specific parameter tuples given in the captions of `Fig3`–`Fig8` are checked analytically.

## Module Map

| File | Mathematical Contents | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2406_17690.lean](Papers/arxiv_2406_17690/) | Top-level umbrella re-exporting all submodules | — |
| [RiccatiSystems.lean](Papers/arxiv_2406_17690/RiccatiSystems.lean) | Six-equation Riccati system, Cole–Hopf characteristic ODE equivalence, modified & reduced Riccati systems, Abel–Liouville Wronskian identity, Section 5.1–5.2 explicit formulas and `t → 0` limits | `IsRiccatiSystemOn`, `isRiccatiSolOn_alpha_iff_isCharEqSolOn`, `IsModifiedRiccatiSystemOn`, `IsReducedRiccatiSystemOn`, `wronskian_charEq_eq`, `isRiccatiSystemOn_appendix`, `tendsto_riccatiAppendix_nhdsWithin_zero`, `isModifiedRiccatiSystemOn_appendix` |
| [ClassicalSystems.lean](Papers/arxiv_2406_17690/ClassicalSystems.lean) | Section 2 constant-coefficient linear RD, two- and three-component DLV systems (with asymptotics and positivity), Gray–Scott, and coupled Burgers systems | `isLinearRDSol_linearRDSol`, `isTwoCompDLVSol_twoCompDLVWave`, `twoCompDLVCase1_compat`, `twoCompDLVCase2_compat`, `tendsto_twoCompDLVWave_extinction_of_ratio`, `tendsto_twoCompDLVWave_coexistence_of_ratio`, `isThreeCompDLVSol_threeCompDLVWave`, `threeCompDLVWave_pos`, `isGrayScottSol_grayScottWave`, `isCoupledBurgersSol_coupledBurgersWave`, `exists_coupledBurgersWave_params` |
| [SimilarityTransformations.lean](Papers/arxiv_2406_17690/SimilarityTransformations.lean) | Variable-coefficient quadratic operator `H`, Gaussian similarity transformations (Theorems 1–3, Proposition 1), exponential-type linear RD solutions (Theorem 2 / `Th1_1`), coupled Burgers scaling transformation (Theorem 4), and joint `ℝ × ℝ` differentiability of wave profiles | `varQuadOp`, `IsGenLinearRDSolOn`, `IsGenTwoCompDLVSolOn`, `IsGenThreeCompDLVSolOn`, `IsGenGrayScottSolOn`, `IsGenCoupledBurgersSolOn`, `similarityTransform`, `isGenLinearRDSolOn_similarityTransform`, `isGenLinearRDSolOn_expLinearRDSol`, `isGenTwoCompDLVSolOn_similarityTransform`, `isGenThreeCompDLVSolOn_similarityTransform`, `isGenGrayScottSolOn_similarityTransform`, `burgersSimilarityTransform`, `isGenCoupledBurgersSolOn_burgersSimilarityTransform` |
| [LinearAndDLVExamples.lean](Papers/arxiv_2406_17690/LinearAndDLVExamples.lean) | Examples 3.1.1–3.1.3 (linear RD) and 3.2.1–3.2.3 (two- and three-component DLV), long-time limits, and counterexamples to printed formulas | `isGenLinearRDSolOn_ex311`, `isGenLinearRDSolOn_ex312`, `not_isGenLinearRDSolOn_ex312_printed`, `isGenLinearRDSolOn_ex313`, `isGenTwoCompDLVSolOn_ex321`, `tendsto_ex321_case1_atTop`, `tendsto_ex321_case2_atTop`, `not_isGenTwoCompDLVSolOn_ex321_printed`, `isGenTwoCompDLVSolOn_ex322`, `not_isGenTwoCompDLVSolOn_ex322_printed`, `isGenThreeCompDLVSolOn_ex323`, `not_isGenThreeCompDLVSolOn_ex323_printed` |
| [GrayScottAndBurgersExamples.lean](Papers/arxiv_2406_17690/GrayScottAndBurgersExamples.lean) | Examples 3.3.1–3.3.2 (Gray–Scott) and 3.4.1–3.4.2 (coupled Burgers), non-degenerate parameter existence, and counterexamples to `Fig7`/`Fig8` tuples and printed formulas | `isGenGrayScottSolOn_ex331`, `isGenGrayScottSolOn_ex332`, `not_isGenGrayScottSolOn_ex332_printed`, `isGenCoupledBurgersSolOn_ex341_wave`, `exists_isGenCoupledBurgersSolOn_ex341_wave`, `not_isGenCoupledBurgersSolOn_ex341_fig7`, `isGenCoupledBurgersSolOn_ex342_wave`, `exists_isGenCoupledBurgersSolOn_ex342_wave`, `not_isGenCoupledBurgersSolOn_ex342_fig8`, `not_isGenCoupledBurgersSolOn_ex342_printed` |
