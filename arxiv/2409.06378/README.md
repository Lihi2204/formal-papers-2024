# Note on the existence of classical solutions of derivative semilinear models for one dimensional wave equation

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yuki Haruyama, Takiko Sasaki, and Hiroyuki Takamura, *Note on the existence of classical solutions of derivative semilinear models for one dimensional wave equation* (`arXiv:2409.06378`).

## Scope

All definitions, propositions, theorems, and remarks from Sections 1–4 of `arXiv:2409.06378` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2409_06378`:

- **Section 2 (Integral representation, equivalence, and finite propagation speed)**:
  - Classical `C^2` solution predicate [`IsClassicalWaveSol`](Papers/arxiv_2409_06378/Operators.lean), d'Alembert free wave solution [`uZero`](Papers/arxiv_2409_06378/Operators.lean) and partial derivatives [`uZeroT`](Papers/arxiv_2409_06378/Operators.lean), [`uZeroX`](Papers/arxiv_2409_06378/Operators.lean), [`uZeroTX`](Papers/arxiv_2409_06378/Operators.lean), [`uZeroTT`](Papers/arxiv_2409_06378/Operators.lean), [`uZeroXX`](Papers/arxiv_2409_06378/Operators.lean), and Duhamel operators [`duhamelOp`](Papers/arxiv_2409_06378/Operators.lean), [`duhamelDerivOp`](Papers/arxiv_2409_06378/Operators.lean), [`duhamelConjDerivOp`](Papers/arxiv_2409_06378/Operators.lean).
  - Proposition 2.1: [`isClassicalWaveSol_of_integralSystem`](Papers/arxiv_2409_06378/System.lean) and [`isClassicalWaveSol_of_integralSystem_global`](Papers/arxiv_2409_06378/System.lean), proved via `C^1` Hestenes odd-reflection extension [`exists_contDiff_extend_strip`](Papers/arxiv_2409_06378/System.lean).
  - Finite speed of propagation: [`HasConeSupport`](Papers/arxiv_2409_06378/ConeSupport.lean) and [`eq_zero_of_isClassicalWaveSol_of_lt_abs`](Papers/arxiv_2409_06378/ConeSupport.lean) via backward light-cone energy estimates.
- **Section 3 (A priori bounds, Picard iteration, and lifespan lower bound)**:
  - Proposition 3.1: [`apriori_duhamelOp_deriv`](Papers/arxiv_2409_06378/APriori.lean) on the strip supremum norm [`stripSupNorm`](Papers/arxiv_2409_06378/APriori.lean), together with the Picard iteration [`picardV`](Papers/arxiv_2409_06378/APriori.lean), [`picardW`](Papers/arxiv_2409_06378/APriori.lean), differentiated system [`partialFst_picardV`](Papers/arxiv_2409_06378/APriori.lean), [`partialFst_picardW`](Papers/arxiv_2409_06378/APriori.lean), and cone support propagation [`coneSupport_picardVW`](Papers/arxiv_2409_06378/APriori.lean).
  - Theorem 2.1 and Remark 2.1: [`exists_isClassicalWaveSol_of_le`](Papers/arxiv_2409_06378/Existence.lean) and [`classicalLifespan_ge`](Papers/arxiv_2409_06378/Existence.lean), proving the lifespan lower bound $T(\varepsilon) \ge c \varepsilon^{-(p+q-1)}$ for $p, q > 1$ and $0 < \varepsilon \le \varepsilon_0$.
- **Section 4 (Blow-up example including product terms and travelling-wave dichotomy)**:
  - Theorem 4.1 and Remark 4.1: [`not_exists_isSpecialWaveSol_of_gt`](Papers/arxiv_2409_06378/BlowUp.lean) and [`specialLifespan_le`](Papers/arxiv_2409_06378/BlowUp.lean), proving finite-time blow-up $T(\varepsilon) \le C \varepsilon^{-(p-1)}$ for $u_{tt} - u_{xx} = |u_t \pm u_x|^{p-1}(u_t \pm u_x)$ ($p > 1$) whenever $\pm f'(x_0) + g(x_0) \ne 0$.
  - Remark 4.2: [`isSpecialWaveSol_travellingWave_of_null_data`](Papers/arxiv_2409_06378/BlowUp.lean), exhibiting the global travelling-wave solution $u(x, t) = \varepsilon f(x \mp t)$ when $\pm f'(x) + g(x) = 0$ on $\mathbb{R}$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2409_06378.lean` | Top-level umbrella exporting all submodules |
| `Papers/arxiv_2409_06378/Operators.lean` | Classical solution predicate, free wave `u^0`, Duhamel operators `L`, `L'`, `\overline{L'}`, and differentiation formulas |
| `Papers/arxiv_2409_06378/System.lean` | `C^1` regularity of `|v|^p |w|^q`, Hestenes strip extension, and Proposition 2.1 |
| `Papers/arxiv_2409_06378/ConeSupport.lean` | Light-cone support preservation and finite speed of propagation |
| `Papers/arxiv_2409_06378/APriori.lean` | Strip supremum norm, Proposition 3.1 a priori bounds, and Picard sequence |
| `Papers/arxiv_2409_06378/Existence.lean` | Uniform `X`-norm bounds, Picard convergence, Theorem 2.1, and Remark 2.1 |
| `Papers/arxiv_2409_06378/BlowUp.lean` | Theorem 4.1, Remark 4.1 lifespan upper bound, and Remark 4.2 travelling wave |

## Source & Attribution

- **Title**: *Note on the existence of classical solutions of derivative semilinear models for one dimensional wave equation*
- **Author(s)**: Yuki Haruyama, Takiko Sasaki, Hiroyuki Takamura
- **Copyright**: Copyright © 2025 Yuki Haruyama, Takiko Sasaki, Hiroyuki Takamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06378 (`arXiv:2409.06378v4`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
