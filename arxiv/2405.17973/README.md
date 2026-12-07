# Formalization of *Symmetries of linear and nonlinear partial differential equations* (`arXiv:2405.17973v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, propositions, corollary, hodograph transformations, nonlinear symmetry actions, and solution-generation results in Oleg Kaptsov, *Symmetries of linear and nonlinear partial differential equations* (`arXiv:2405.17973v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor statement discrepancies in the compiled preprint—the non-polynomial restriction in Definition 2 versus Proposition 3 and the Corollary, and a typographical `c_1`/`b_1` coefficient mismatch in the second-order hodograph display—are repaired in the main formalization with explicit counterexamples proved in [Formalization Notes](#formalization-notes) and [`ErrataExamples.lean`](Papers/arxiv_2405_17973/ErrataExamples.lean).

## Source & Attribution

- **Title**: *Symmetries of linear and nonlinear partial differential equations*
- **Author(s)**: Oleg Kaptsov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2405.17973 (`arXiv:2405.17973v1`); arXiv nlin.SI (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

Root entry point: [`../arxiv-2405.17973.lean`](Papers/arxiv_2405_17973/) (`Papers.arxiv_2405_17973`). All declarations in every module reside inside `namespace Papers.arxiv_2405_17973`.

| Module | Contents |
| :--- | :--- |
| [`MatrixDiffOp.lean`](Papers/arxiv_2405_17973/MatrixDiffOp.lean) | Partial derivative `Derivation`s `partialDeriv` over `SmoothMap Ω ℝ`, Schwarz commutativity, multi-index derivatives `multiIndexPartialDeriv` via `TauCeti.multiIndexDeriv`, finite-order `m × m` matrix differential operators `MatrixDiffOp` via `TauCeti.differentialOperators` (`Ring`, `Algebra ℝ`, `LieRing`, `LieAlgebra ℝ`), explicit operators `matrixCoordDiffOp` (Eq. (1)), and `IsLinearPdeSolution` (Eq. (2)). |
| [`Symmetries.lean`](Papers/arxiv_2405_17973/Symmetries.lean) | Finite-order jet extensions `jetExtension`, prolonged evolutionary operator `prolongedAction` (Eq. (3)), defining equations `AdmitsUniformCanonicalOperator` / `IsLSymmetry` (Eq. (4)), nonlinear defining condition `AdmitsNonlinearCanonicalOperator` (Remark), `IsLSymmetry.linearCombination` (Proposition 1), `Monoid (LSymmetry L)` (Proposition 2), `IsOperatorSymmetry` and `IsNonPolyOperatorSymmetry` (Definition 2, Eq. (7)), closure under linear combinations, products, and Lie brackets (Proposition 3, Remark), `operatorSymmetrySubalgebra` / `operatorSymmetryLieSubalgebra` (Corollary), and `IsOperatorSymmetry.isLSymmetry` (Proposition 4). |
| [`GasDynamics.lean`](Papers/arxiv_2405_17973/GasDynamics.lean) | Bernoulli sound-speed relation `BernoulliSoundSpeed` (`u² + v² + I(c²) = const`), nonlinear stationary gas dynamics predicate `IsGasDynamicsSolution` (Eq. (8)), linear hodograph operator `hodographOperator` (Eq. (9)), rotation/scaling/translation symmetries and the 4-parameter family `hodographFourParamSym` / `hodographFourParamLSymmetry` (Eqs. (10)–(11)), second-order composition `hodographSecondOrderLSymmetry`, and arbitrary-order composition hierarchy `hodographSymmetrySeries`. |
| [`Hodograph.lean`](Papers/arxiv_2405_17973/Hodograph.lean) | Velocity and hodograph Jacobians, two-sided smooth local charts `HodographPair Ω_xy Ω_uv`, chain rule (`HodographPair.chainRule_entries`), derivative formulas `x_u = v_y/J`, `x_v = -u_y/J`, `y_u = -v_x/J`, `y_v = u_x/J` (`HodographPair.hodograph_deriv_formulas`), equivalence `HodographPair.gasDynamics_iff_hodograph` between systems (8) and (9), and local Inverse Function Theorem chart construction via `TauCeti.ContDiffOn.exists_openPartialHomeomorph`. |
| [`PhysicalSymmetries.lean`](Papers/arxiv_2405_17973/PhysicalSymmetries.lean) | Physical-space transformation formulas `gasDynamicsTransformedX`, `gasDynamicsTransformedY` (Eqs. (12)–(13)), identification `hodographFourParamSym_eq_physical`, transformed solution invariance `transformed_isGasDynamicsSolution`, local IFT existence `exists_local_transformed_gasDynamicsSolution`, arbitrary-order solution generation `series_transformed_isGasDynamicsSolution`, and non-degenerate witnesses `quadSoundSpeed`, `quadHodographMap`, `exists_nondegenerate_gasDynamics_hodographPair`. |
| [`NonlinearGasSymmetries.lean`](Papers/arxiv_2405_17973/NonlinearGasSymmetries.lean) | Jet-space operator `gasDynamicsJetOp` for nonlinear system (8), canonical prolonged point symmetries `admitsNonlinearCanonicalOperator_gasDynamics{TransX,TransY,Scaling,Rotation}` for the four operators on line 188, and finite solution invariance `isGasDynamicsSolution_{translate,scale,rotate}`. |
| [`ErrataExamples.lean`](Papers/arxiv_2405_17973/ErrataExamples.lean) | Counterexamples under standard Lean axioms for the Definition 2 non-polynomial restriction (`isNonPolyOperatorSymmetry_not_{zero,one}`, `exists_nonPolyOperatorSymmetry_{add,mul,commutator}_polynomial`) and the line-223 `c_1`/`b_1` composition typo (`hodographSecondOrderAsymmetric_not_solution`). |

## Source Correspondence

Section 1 (Introduction) and Section 4 (Conclusion) of `main.tex` are narrative framing (with the remark in Section 4 on transforming scale-invariant solutions via Equations (12)–(13) captured by `transformed_isGasDynamicsSolution` and `exists_local_transformed_gasDynamicsSolution`). Every mathematical definition, equation, proposition, corollary, and symmetry family in Sections 2 and 3 is mapped below:

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2405_17973` |
| :--- | :--- |
| Eq. (1), `\label{LOp}` (`59–62`), Eq. (2), `\label{Lu=0}` (`64–67`) | `matrixCoordDiffOp`, `MatrixDiffOp`, `linearPdeResidual`, `IsLinearPdeSolution` |
| Total derivatives (`69–71`) | `totalDerivJet`, `multiIndexPartialDeriv` |
| Def. 1, `\label{Sym}` (`73–86`), `u ↦ η(u)` (`94–96`) | `prolongedAction`, `prolongedAction_eq_sum`, `AdmitsUniformCanonicalOperator`, `IsLSymmetry`, `IsLSymmetry.mapsTo_solutions` |
| Remark: nonlinear `X L(u) = M L(u)` (`90–93`) | `AdmitsNonlinearCanonicalOperator`, `prolongedAction_linearJetOp`, `admitsNonlinearCanonicalOperator_linearJetOp_iff` |
| Prop. 1, `\label{Sum}` (`99–112`) | `AdmitsUniformCanonicalOperator.linearCombination`, `IsLSymmetry.linearCombination` |
| Prop. 2: monoid of `$L$-symmetries` (`115–119`) | `LSymmetry`, `LSymmetry.instMonoid`, `UniformLSymmetry.instMonoid` |
| Def. 2, `\label{Sym2}` (`123–134`) | `IsOperatorSymmetry`, `IsNonPolyOperatorSymmetry`, `IsOperatorSymmetry.mapsTo_solutions` |
| Prop. 3, Remark, Corollary (`136–160`) | `IsOperatorSymmetry.{linearCombination,mul,commutator}`, `operatorSymmetry_lie_intertwine`, `operatorSymmetrySubalgebra`, `operatorSymmetryLieSubalgebra` (and discrepancy counterexamples in `ErrataExamples.lean`) |
| Prop. 4: operator symmetry induces `$L$-symmetry` (`161–169`) | `IsOperatorSymmetry.admitsUniformCanonicalOperator`, `IsOperatorSymmetry.isLSymmetry`, `IsOperatorSymmetry.toLSymmetry` |
| Eq. (8), `\label{GD}` & Bernoulli integral (`176–181`) | `BernoulliSoundSpeed`, `ofBernoulliInverse_eq_of_integral`, `IsGasDynamicsSolution`, `gasDynamicsJetOp` |
| Eq. (9), `\label{God}` (`183–187`) | `hodographOperator`, `hodographOperator_apply_zero`, `hodographOperator_apply_one` |
| Point symmetries of (8) and (9) (`188–190`) | `admitsUniformCanonicalOperator_hodograph*`, `admitsNonlinearCanonicalOperator_gasDynamics*`, `isGasDynamicsSolution_{translate,scale,rotate}` |
| Rotation `$L$-symmetry` & Eqs. (10)–(11), `\label{E2}` (`192–205`) | `hodographRotationSym`, `hodographFourParamSym`, `admitsUniformCanonicalOperator_hodographFourParamSym`, `hodographFourParamLSymmetry` |
| Hodograph derivative inversion & equivalence (`206–210`) | `HodographPair`, `HodographPair.hodograph_deriv_formulas`, `HodographPair.gasDynamics_iff_hodograph`, `exists_local_hodographPair_*` |
| Eqs. (12)–(13), `\label{E4}` (`211–216`) | `gasDynamicsTransformedX`, `gasDynamicsTransformedY`, `hodographFourParamSym_eq_physical`, `transformed_isGasDynamicsSolution`, `exists_local_transformed_gasDynamicsSolution` |
| Second-order & arbitrary-order symmetries (`218–229`) | `hodographSecondOrderLSymmetry`, `hodographSecondOrderLSymmetry_mapsTo_solutions`, `hodographSymmetrySeries`, `series_transformed_isGasDynamicsSolution` (and `hodographSecondOrderAsymmetric_not_solution` in `ErrataExamples.lean`) |

## Build & Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2405_17973'
lake exe axioms --module 'Papers.arxiv_2405_17973'
```

## Formalization Notes

All discrepancies below refer strictly to `main.tex` (`arXiv:2405.17973v1`). Each item has a compiling counterexample proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Papers/arxiv_2405_17973/ErrataExamples.lean`](Papers/arxiv_2405_17973/ErrataExamples.lean) and a consistent formulation verified downstream.

### 1. Definition 2 non-polynomial clause vs. Proposition 3 and Corollary (`main.tex:131, 137–140, 159`)

* **Compiled source text**:
  * Definition 2 (`main.tex:123–129`) defines $S$ to be an *operator symmetry* of $L u = 0$ if there exists a differential operator $\mathcal{D}$ with $L S = \mathcal{D} L$, and then adds on line 131: *"It is assumed that $S$ is not a polynomial in $L$."*
  * Proposition 3 (`main.tex:137–140`) states that for two operator symmetries $\mathcal{S}_1, \mathcal{S}_2$, $b_1 \mathcal{S}_1 + b_2 \mathcal{S}_2$, $\mathcal{S}_1 \mathcal{S}_2$, and $\mathcal{S}_1 \mathcal{S}_2 - \mathcal{S}_2 \mathcal{S}_1$ are also operator symmetries for any $b_1, b_2 \in \mathbb{R}$.
  * Corollary (`main.tex:159`) states that the set of operator symmetries forms an associative $\mathbb{R}$-algebra under multiplication and a Lie algebra under the commutator bracket.
* **Mathematical discrepancy**:
  While the algebraic intertwining condition $L S = \mathcal{D} L$ (`IsOperatorSymmetry`) is closed under $0$, $1$, linear combinations, products, and commutators, adding the strict exclusion $S \notin \mathbb{R}[L]$ (`IsNonPolyOperatorSymmetry`) violates every closure property needed for Proposition 3 and the Corollary:
  1. Neither $0$ nor $1$ satisfies `IsNonPolyOperatorSymmetry L`, because both are constant polynomials in $L$ (`Papers.arxiv_2405_17973.isNonPolyOperatorSymmetry_not_zero`, `Papers.arxiv_2405_17973.isNonPolyOperatorSymmetry_not_one`).
  2. There exist distinct `IsNonPolyOperatorSymmetry` operators $S_1 \neq S_2$ whose sum $S_1 + S_2$ is a polynomial in $L$: for $L = \partial_x$, $S_1 = \partial_y$, and $S_2 = \partial_x - \partial_y$, both $S_1$ and $S_2$ commute with $L$ and are not polynomials in $L$, yet $S_1 + S_2 = L$ (`Papers.arxiv_2405_17973.exists_nonPolyOperatorSymmetry_add_polynomial`).
  3. There exist distinct `IsNonPolyOperatorSymmetry` operators $S_1 \neq S_2$ whose product $S_1 S_2$ is a polynomial in $L$: for the $2 \times 2$ scalar system $L = \partial_x I_2$ on $\mathbb{R}$, $S_1 = \mathrm{swap}$, and $S_2 = \mathrm{swap} \cdot L$, both satisfy `IsNonPolyOperatorSymmetry L`, yet $S_1 S_2 = L$ (`Papers.arxiv_2405_17973.exists_nonPolyOperatorSymmetry_mul_polynomial`).
  4. There exist distinct `IsNonPolyOperatorSymmetry` operators $S_1 \neq S_2$ whose commutator $S_1 S_2 - S_2 S_1$ is a polynomial in $L$: for $L = \partial_x^2$, $S_1 = \partial_y$, and $S_2 = y \partial_x^2$, both satisfy `IsNonPolyOperatorSymmetry L`, yet $[S_1, S_2] = L$ (`Papers.arxiv_2405_17973.exists_nonPolyOperatorSymmetry_commutator_polynomial`).
* **Formalization repair**:
  Proposition 3, the Remark, the Corollary (`operatorSymmetrySubalgebra`, `operatorSymmetryLieSubalgebra`), and Proposition 4 in [`Symmetries.lean`](Papers/arxiv_2405_17973/Symmetries.lean) use `IsOperatorSymmetry L S` (`\exists \mathcal{D}, L S = \mathcal{D} L`), where the algebraic statements hold verbatim, while `IsNonPolyOperatorSymmetry L S` records the strict non-polynomial condition and its counterexamples are proved in [`ErrataExamples.lean`](Papers/arxiv_2405_17973/ErrataExamples.lean).

### 2. Leading coefficient `c_1` in the composed hodograph transformation (`main.tex:223`)

* **Compiled source text**:
  In the second-order composed transformation display (`main.tex:218–225`), the second step applies a transformation with parameters $(b_1, b_2, b_3, b_4)$ to $(\tilde{x}, \tilde{y})$:
  $$\hat{x} = b_1(-\tilde{y} + \tilde{v}\tilde{x}_u - \tilde{u}\tilde{x}_v) + b_2 \tilde{x} + b_3, \qquad \hat{y} = c_1(\tilde{x} + \tilde{v}\tilde{y}_u - \tilde{u}\tilde{y}_v) + b_2 \tilde{y} + b_4.$$
  Line 223 prints $c_1$ (the first-step rotation parameter) instead of $b_1$ (the second-step rotation parameter).
* **Mathematical discrepancy**:
  For $b_1 \neq c_1$, the asymmetric map printed literally on lines 221–224 (`hodographSecondOrderAsymmetric`) does not in general preserve solutions of the linear hodograph system (9). On the non-degenerate quadratic solution `(quadSoundSpeed, quadHodographMap)` ($(u^2 + v^2 - 4 c^2 = 0$, $(x, y) = (3u^2 + v^2, 2uv)$), setting $(b_1, b_2, b_3, b_4) = (2, 0, 0, 0)$ and $(c_1, c_2, c_3, c_4) = (1, 0, 0, 0)$ yields $(\hat{x}, \hat{y}) = (-6u^2 - 2v^2, -2uv)$, whose first equation residual $\hat{x}_v - \hat{y}_u = -4v - (-2v) = -2v$ equals $-2 \neq 0$ at $(u, v) = (1, 1)$ (`Papers.arxiv_2405_17973.hodographSecondOrderAsymmetric_not_solution`).
* **Formalization repair**:
  Using the consistent parameter $b_1$ in both $\hat{x}$ and $\hat{y}$ yields the composition `hodographSecondOrderLSymmetry` of two instances of Equations (10)–(11), which maps every solution of Equation (9) to a solution (`Papers.arxiv_2405_17973.hodographSecondOrderLSymmetry_mapsTo_solutions`) and extends to the arbitrary-order composition hierarchy `hodographSymmetrySeries`.
