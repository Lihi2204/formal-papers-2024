# Formalization of *Symbolic Solution of Systems of Polynomial Differential Equations Via The Cauchy-Riemann Equations. Applications to Kinetic Differential Equations* (`arXiv:2402.09842v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below refer strictly to the compiled text and figures of `_main.tex` (`arXiv:2402.09842v1`, Kelvin Kiprono and János Tóth, 2024). Each entry is paired with a compiling Lean 4 counterexample on genuine carriers in `Papers/arxiv_2402_09842/Errata.lean` and an amended theorem in the corresponding thematic module.

### 1. Section 2 (`_main.tex` lines 249–280): Dimension of the Multivariate Block Matrix `J`

- **Note**: For two complex functions of two complex variables (`n = 2`, four real coordinates `(x₁, x₂, y₁, y₂)`), lines 250–269 write `J` using `4 × 4` identity blocks (an `8 × 8` matrix), and for `n` complex functions of `n` complex variables (`2n` real coordinates), lines 272–279 (Eq. (4)) write `J` using `I_{2n}` blocks (a `4n × 4n` matrix). Because the real Jacobian `f'` of `ℂⁿ → ℂⁿ` is `2n × 2n`, the matrix commutation `f' J = J f'` requires `I_n` blocks (`2n × 2n`, i.e. `4 × 4` when `n = 2`).
- **Counterexample**: `erratum_sec2_blockMatrix_dim_ne` and `erratum_sec2_n2_dim_ne` in `Errata.lean` verify `4n ≠ 2n` for every `n ≥ 1` (`8 ≠ 4` for `n = 2`).
- **Formalized statement**: `cauchyRiemannJ` and `commute_cauchyRiemannJ_iff` in `Basic.lean` establish `M * J = J * M ↔ A = D ∧ B = -C` for `2n × 2n` block matrices `M = [[A, B], [C, D]]` and `J = [[0, I_n], [-I_n, 0]]`.

### 2. Section 3.1 (`_main.tex` lines 331–334, Eqs. (11)–(12), and Fig. 1 `firstorderFHJneg.pdf`, lines 356–361): Expanded Linear Solution and Edge Label

- **Discrepancy (a)**: While Eqs. (6)–(7) (lines 309–310) are accurate, the expanded form Eqs. (11)–(12) (lines 332–333) writes `cos(bt)` and `sin(bt)` instead of `cos(ct)` and `sin(ct)`, and writes `+ sin(bt)(...)` instead of `- sin(ct)(...)` in `y(t)`.
- **Discrepancy (b)**: In Figure 1 (`firstorderFHJneg.pdf`), the reaction edge `Y → 0` is labeled `-c` rather than `-b` (in the kinetic linear Cauchy–Riemann system `c = 0` and `\dot y = A + b y` with `b < 0`).
- **Counterexamples**: `erratum_sec31_expanded_sol_counterexample` (`a = A = b = 0, c = 1, x₀ = 1, y₀ = 0, t = π/2`, where `b² + c² = 1 ≠ 0`) and `erratum_sec31_fig1_label_counterexample` (`a = A = 1, b = -1, c = 0` at `(x, y) = (0, 1)`) in `Errata.lean`.
- **Amended statements**: `linearRealSolX_expanded`, `linearRealSolY_expanded` in `LinearQuadratic.lean`, and `firstOrderNegNetwork` / `massActionDrift_firstOrderNegNetwork` in `Realizations.lean`.

### 3. Section 3.2 (`_main.tex` line 415, Eq. (19)): Extraneous `+ d y` Term

- **Note**: The displayed kinetic second-order system Eq. (19) appends an extraneous `+ d y` term to `\dot y` (`\dot y = A + b y - (e/2) x² + 2 d x y + (e/2) y² + d y`). That term does not appear in Eq. (17) (line 393) or in the canonical realizations of Figure 3 (`negfhj.pdf`, `zerofhj.pdf`, `posfhj.pdf`), and breaks the Cauchy–Riemann condition whenever `d ≠ 0`.
- **Counterexample**: `erratum_sec32_secondkinetic_extra_term` in `Errata.lean` (`a = A = 1, b = -1, d = -1, e = -2`).
- **Amended statements**: `hasNoNegativeCrossEffect_quadCR_iff` in `LinearQuadratic.lean` and `secondOrderNegNetwork` / `secondOrderZeroNetwork` / `secondOrderPosNetwork` in `Realizations.lean`.

### 4. Section 3.3 (`_main.tex` line 511, Eq. (29), and lines 515–518, Eqs. (30)–(31)): Cubic Complex Equation and Implicit Solution

- **Discrepancy (a)**: Eq. (29) (line 511) writes the cubic leading term of `\dot z` as `(h - i g / 3) z³`, swapping `g` and `h`. From Eqs. (27)–(28) (lines 501–502) and Theorem 1 (line 575), the cubic term is `(g - i h / 3) z³`.
- **Discrepancy (b)**: Eqs. (30)–(31) (lines 515–518) state the implicit solution of `\dot z = c₃ (z - z₁)(z - z₂)(z - z₃)` as `(z(t) - z₁)(z(t) - z₂)(z(t) - z₃) = (z(0) - z₁)(z(0) - z₂)(z(0) - z₃) exp((z₁ - z₂)(z₁ - z₃)(z₂ - z₃)(a - i b / 3) t)`. Besides replacing the leading cubic coefficient `c₃ = g - i h / 3` by `(a - i b / 3)`, partial-fraction integration of `dz / ((z - z₁)(z - z₂)(z - z₃)) = c₃ dt` weights the three logarithmic terms by `(z₂ - z₃)`, `(z₃ - z₁)`, and `(z₁ - z₂)` rather than `+1, +1, +1`.
- **Counterexamples**: `erratum_sec33_thirdcomplex_swapped_coeff` (`g = 1, h = 0` at `z = 1`) and `erratum_sec33_thirdcomplexsol_counterexample` (constructing the explicit global solution `sec33CounterexampleZ t = 1 + √(2 eᵗ / (2 eᵗ - 1))` of `\dot z = -(1/2) z (z - 1) (z - 2)` on `[0, ∞)`, verifying it satisfies `cubic_implicit_exp_of_int` with exponents `(-1, 2, -1)`, and proving that the unexponentiated product-exponential identity Eqs. (30)–(31) fails for **every** `μ ∈ ℂ`, ruling out both the literal printed exponent and the leading-coefficient exponent) in `Errata.lean`.
- **Amended statements**: `hasDerivAt_cubicComplex_iff`, `cubic_partial_fraction_identity`, `cubic_implicit_deriv_eq`, `cubic_implicit_exp_of_int`, and `cubic_implicit_cpow_exp` in `CubicSystems.lean`.

### 5. Section 3.4 Remark 1 (`_main.tex` lines 578–580): Independent Parameter Count

- **Note**: Remark 1 immediately following Theorem 1 states that `2R + 1` independent real parameters remain in a degree-`≤ R` two-variable Cauchy–Riemann polynomial pair. Accounting for both constant terms `a₀⁰, A₀⁰` together with `(aᵣ⁰, aᵣ¹)` for `r = 1, ..., R`, the exact count is `2R + 2` (matching `dim_ℝ ℂ^{R+1} = 2R + 2`). (Note: Theorem 1 itself at lines 556–577 is accurate; its proof display at lines 638–639 also has minor typographic slips in intermediate algebra.)
- **Counterexample**: `erratum_sec34_param_count_ne` in `Errata.lean` (`finrank = 2R + 2 ≠ 2R + 1` for every `R : ℕ`).
- **Formalized statement**: `cauchyRiemannPolySubmoduleEquiv` and `finrank_cauchyRiemannPolySubmodule` in `GeneralDegree.lean`.

### 6. Section 4 (`_main.tex` lines 735 and 798): Four-Variable Quadratic Parameter Count and Kinetic `\dot z₂` Coefficient

- **Discrepancy (a)**: Line 735 states that `2 * 11` independent real parameters remain in the four-variable quadratic Cauchy–Riemann system, omitting the independent constant terms `k₁₅` and `K₁₅` (which appear explicitly in lines 762, 770, 775, 777), giving `2 * 12 = 24` real parameters (6 complex coefficients per complex quadratic equation).
- **Discrepancy (b)**: In the kinetic specialization (line 798), the equation for `\dot z₂` prints `(J₁ - i J₇ / 2) z₂²`, whereas lines 782 and 791–793 have `J₁ = J₇ = 0` and quadratic `z₂²` terms with coefficients `J₂` and `J₁₀`, so the coefficient must be `(J₂ - i J₁₀ / 2)`.
- **Counterexamples**: `erratum_sec4_k15_independent_witness` (`j = 0, k₁₅ = 1` gives a nonzero CR pair) and `erratum_sec4_kinetic_z2_coeff_counterexample` (a full verified CR + kinetic 4-tuple with `j = k = 0, J₂ = -1, J₄ = 1, K₁₀ = -2`, at `z₂ = 1`) in `Errata.lean`.
- **Amended statements**: `satisfiesCauchyRiemann_quad4_iff`, `hasDerivAt_quad4Complex_iff`, and `hasDerivAt_quad4KineticComplex_iff` in `Multivariate.lean`.

### 7. Appendix Section 6.2 Proposition 1 (`_main.tex` lines 1052–1069 and macros lines 104–105): Discriminant Formulas for Complex Quadratic Roots

- **Note**: For `(a + i A) + (b - i c) z + (d - i e / 2) z² = 0` (Eq. (110)) with `d - i e / 2 ≠ 0`, the true discriminant is
  `Δ = (b - i c)² - 4 (d - i e / 2)(a + i A) = (b² - c² - 4 a d - 2 e A) + i (2 a e - 2 b c - 4 d A)`.
  In Proposition 1 (via macros `\dsqr` and `\deaF` at lines 104–105 and `q, r` in Eqs. (113)–(114)), the real part `\dsqr = b² - c² - 4 a d + 2 e A` has the opposite sign on `2 e A`, and `-2 (\deaF) = a e + 4 b c - 2 d A` (also written with an undefined capital `C` instead of `c`) differs in signs and factors of `2` from `2 a e - 2 b c - 4 d A`. In addition, even with the corrected `(ξ, η)`, the formula `r = η / √(2 (ξ + √(ξ² + η²)))` has a vanishing denominator when `η = 0` and `ξ ≤ 0` (where `q = 0, r = √(-ξ)` is needed).
- **Counterexamples**: `erratum_app62_quad_roots_counterexample_im` (`z² + i`), `erratum_app62_quad_roots_counterexample_sign` (`i - i z²`, isolating the `+ 2 e A` sign), and `erratum_app62_quad_roots_negReal_denom_zero` (`z² + 1`) in `Errata.lean`.
- **Amended statements**: `quadDisc_eq`, `quadRoot_ratio_eq`, `isRoot_quadComplexPoly_iff_generic`, `isRoot_quadComplexPoly_iff_generic_expanded`, `isRoot_quadComplexPoly_iff_negReal`, and `isRoot_quadComplexPoly_iff_negReal_expanded` in `LinearQuadratic.lean`.

### 8. Appendix Section 6.4 Example 2 (`_main.tex` lines 1130–1148, Eq. (119)): Initial Condition Mismatch

- **Note**: Lines 1134 and 1138 state the initial condition `x(0) = 1, y(0) = 2` (`z(0) = 1 + 2 i`) for `\dot z = (z - i)³`, whereas the displayed solution `z(t) = i + 2 / √(1 - 8 t)` (`x(t) = 2 / √(1 - 8 t), y(t) = 1` on `(-∞, 1/8)`, Eq. (120)) evaluates at `t = 0` to `x(0) = 2, y(0) = 1` (`z(0) = 2 + i`).
- **Counterexample**: `erratum_app64_thirdEx2_initial_condition_mismatch` in `Errata.lean`.
- **Amended statements**: `hasDerivAt_thirdEx2` and `hasDerivAt_thirdEx2_complex` (for the swapped initial condition `x(0) = 2, y(0) = 1`) and `thirdEx2_stated_ivp_implicit` (establishing `(z(t) - i)² (4 t + i) = -2` globally for the stated initial condition `z(0) = 1 + 2 i`) in `CubicSystems.lean`.

## Source & Attribution

- **Title**: *Symbolic Solution of Systems of Polynomial Differential Equations Via The Cauchy-Riemann Equations. Applications to Kinetic Differential Equations*
- **Author(s)**: Kelvin Kiprono, János Tóth
- **Copyright**: Copyright © 2024 Kelvin Kiprono, János Tóth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.09842 (`arXiv:2402.09842v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable compiled mathematical definitions, propositions, lemmas, theorems, examples, and Feinberg–Horn–Jackson chemical reaction network realizations of `arXiv:2402.09842v1` (pinned to the sole available version, `v1`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

- **External cited algorithm note (Section 5.2, Theorem 2)**: Theorem 2 summarizing Calogero and Payandeh (2021) in Section 5.2 cites external algorithmic steps (39a)–(44f) that are not stated in `arXiv:2402.09842v1`. Every algebraic and differential claim proved or demonstrated in Section 5.2 is formalized in full: the four Calogero–Payandeh coefficient constraints (Eqs. (96)–(99)), the proof that every quadratic Cauchy–Riemann–Erugin system satisfies them, and full verification of the explicit non-Cauchy–Riemann example (Eqs. (100)–(101)) and its closed-form solution (Eqs. (102)–(103)).
- **Empirical approximation plots (Section 5.1.2, Figs. 6–7)**: Numerical plots for `ε = 1` vs `ε = 0` are not theorems; the underlying mathematical stability statement (Peano–Grönwall uniform approximation on finite intervals `[0, T]` as `ε → 0`) is proved rigorously in `Applications.lean`.
- **Statement discrepancies**: Eight mathematical discrepancies found in the compiled `arXiv:2402.09842v1` text and Figure 1 are documented with compiling Lean counterexamples in `Errata.lean` and `## Formalization Notes`, and their amended statements are proved in the corresponding thematic modules.

## Architecture & Section-to-Module Mapping

All declarations are isolated inside `namespace Papers.arxiv_2402_09842` and re-exported by `Papers/arxiv_2402_09842.lean`.

| Module | Source section(s) in `_main.tex` | Mathematical contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_09842/Basic.lean` | Sec. 2, App. 6.1 (Lemma 1) | Formal polynomial Cauchy–Riemann predicates (`SatisfiesCauchyRiemann2`, `SatisfiesCauchyRiemann`), `2 × 2` and `2n × 2n` block-matrix commutation `M * J = J * M`, complex-derivative bridge, kinetic no-negative-cross-effect predicate (`HasNoNegativeCrossEffect`) bridged to `ODE.MassActionNetwork` and Kamke boundary positivity, complex-ratio helper (`complexRatio_eq`), and Appendix Section 6.1 complex square-root formulas (`complexSqrtForm1`, `complexSqrtForm2`). |
| `Papers/arxiv_2402_09842/GeneralDegree.lean` | Sec. 3.4 (Theorem 1, Remark 1) | General `R`th-degree two-variable Cauchy–Riemann polynomial ODE reduction (`thm_main_eval`, `thm_main_ode`) via the full chain of binomial recurrences (Eqs. (37)–(48)), plus the linear equivalence with `Fin (R + 1) → ℂ` establishing real parameter dimension `2R + 2`. |
| `Papers/arxiv_2402_09842/LinearQuadratic.lean` | Sec. 3.1, Sec. 3.2, App. 6.2 (Proposition 1) | Linear and quadratic two-variable Cauchy–Riemann characterizations, complex ODE reductions, explicit linear complex/real solutions with uniqueness and kinetic specialization, complex Riccati solutions (Eq. (106), both symmetric forms and Euler expansion Eqs. (107)–(109)), and repaired quadratic root formulas (Eqs. (111)–(112)) covering both generic and negative-real discriminant cases. |
| `Papers/arxiv_2402_09842/CubicSystems.lean` | Sec. 3.3, App. 6.4 (Proposition 3, Remark 2) | Third-degree two-variable Cauchy–Riemann characterization, repaired complex cubic ODE `(g - i h / 3) z³ + ...`, repaired partial-fraction differential and exponential first integrals, kinetic parameter characterization, triple-root ODE examples (Eq. (116), repaired Eq. (119), and exact global implicit relation for `z(0) = 1 + 2 i`), Proposition 3 proving `(z - a - i b)³` (`a² + b² ≠ 0`) always exhibits negative cross-effects, and distinct-root cubic factorization Remark 2. |
| `Papers/arxiv_2402_09842/Realizations.lean` | Sec. 3.1–3.3 (Figs. 1–4), Sec. 5.1.2 (Fig. 5, Eqs. (88)–(93)), App. 6.3 (Proposition 2) | Explicit `ODE.MassActionNetwork` realizations with verified distinct complexes, looplessness, rate positivity/nonnegativity, and exact mass-action drifts for first-order (`b < 0`, `b > 0`), second-order (`b < 0`, `b = 0`, `b > 0`), third-order (`b < 0, g < 0`, 14 complexes / 18 reactions), concrete second-order example (Eq. (88)), and the perturbed kinetic family (Eq. (93), realizable for all `ε ∈ ℝ`, Cauchy–Riemann iff `ε = 0`); Appendix Proposition 2 (strict positivity and complex roots of the denominator) and global solution Eqs. (91)–(92) with forward orthant invariance. |
| `Papers/arxiv_2402_09842/Multivariate.lean` | Sec. 4, App. 6.5 | General `2n`-variable to `n`-complex-variable ODE reduction; four-variable linear system and kinetic decoupling; four-variable quadratic 60-to-24 parameter reduction, complex equations, kinetic specialization, and repaired `\dot z₂` complex equation; homogeneous two-variable complex quadratic reduction (Eq. (80)) to a separable ODE for `U(ζ) = Z(ζ)/ζ`; and Appendix 6.5 homogeneous four-variable example. |
| `Papers/arxiv_2402_09842/Applications.lean` | Sec. 5.1.1, Sec. 5.1.2, Sec. 5.2 | Equal-diffusion reaction-diffusion PDE reduction on finite-dimensional real inner product spaces via Mathlib's `Laplacian.laplacian` (with a diffusing-wave witness); Peano–Grönwall trajectory approximation estimates via `dist_le_of_approx_trajectories_ODE_of_mem` specialized to Eq. (93); and Calogero–Payandeh algebraic constraints (Eqs. (96)–(99)), proof that quadratic Cauchy–Riemann systems satisfy them, and full verification of the explicit non-Cauchy–Riemann example (Eqs. (100)–(101)) and its closed-form solution. |
| `Papers/arxiv_2402_09842/Errata.lean` | Sections 2, 3.1–3.4, 4, App. 6.2, App. 6.4 | Compiling counterexamples on genuine carriers for each of the eight source discrepancies listed in `## Formalization Notes`. |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2402_09842
```
