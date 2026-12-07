# Weak-Strong Uniqueness Principle for Hamilton-Jacobi Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Victor Issa, *Weak-Strong Uniqueness Principle for Hamilton-Jacobi Equations* (`arXiv:2410.00628v1`).

## Formalization Notes

Source: Victor Issa, *Weak-Strong Uniqueness Principle for Hamilton-Jacobi Equations*, `arXiv:2410.00628v1` (submitted 2024-10-01; journal version DOI: `10.1090/proc/17426`), compiled LaTeX source `main.tex`.

### 1. Characteristic ODE Sign Discrepancy (Section 4, line 466)

#### Source Statement

In `main.tex`, line 462 defines the characteristic velocity field by

$$\mathsf{b} = -\nabla H(\nabla g),$$

and line 466 then writes the characteristic initial-value problem for $x \in \mathbb{R}^D$ as

$$\begin{cases} \dot{\varphi}(t) = -\mathsf{b}(t, \varphi(t)) \\ \varphi(0) = x. \end{cases}$$

#### Note

With $\mathsf{b} = -\nabla H(\nabla g)$ from line 462, the right-hand side $-\mathsf{b}(t, \varphi(t))$ evaluates to $+\nabla H(\nabla g(t, \varphi(t)))$, reversing the sign of the velocity field used throughout the remainder of the paper. Every subsequent computation in the manuscript uses $\dot{\varphi}(t) = \mathsf{b}(t, \varphi(t)) = -\nabla H(\nabla g(t, \varphi(t)))$:

- **Line 495** (proof of Proposition 4.1): $\frac{\mathrm{d}}{\mathrm{d}t}|X^t(x) - X^t(y)|^2 = 2\bigl(\mathsf{b}(t, X^t(x)) - \mathsf{b}(t, X^t(y))\bigr) \cdot \bigl(X^t(x) - X^t(y)\bigr)$.
- **Line 671** (proof of Proposition 4.4): $\frac{\mathrm{d}}{\mathrm{d}t}\nabla g(t, X^t(x)) = \partial_t \nabla g(t, X^t(x)) + \nabla^2 g(t, X^t(x))\dot{X}(t, x) = (\partial_t \nabla g - \nabla^2 g\,\nabla H(\nabla g))(t, X^t(x)) = 0$.
- **Lines 681–684** (proof of Proposition 4.4): $\dot{X}^t(x) = -\nabla H(\nabla g(t, X^t(x)))$ and $X(t, x) = x - t\nabla H(\nabla\psi(x))$.
- **Lines 735–737** (proof of Lemma 5.1): $\frac{\mathrm{d}}{\mathrm{d}s} u(s, X^s(x)) = \partial_t u(s, X^s(x)) + \dot{X}(s, x)\cdot \nabla u(s, X^s(x)) = (H(\nabla f) - H(\nabla g) - \nabla H(\nabla g)\cdot \nabla u)(s, X^s(x))$.

#### Formalized Counterexample and Resolution

- **Counterexample (`Papers.arxiv_2410_00628.erratum_line_466_sign_counterexample` in `Papers/arxiv-2410.00628/Characteristics.lean`)**: For $D = 1$, $T = 1$, $H(p) = \|p\|^2$, $\psi(x) = \langle e_0, x\rangle$, and the smooth viscosity solution $g(t, x) = \langle e_0, x\rangle + t$, the reversed-sign ODE $\dot{\varphi}(t) = -\mathsf{b}(t, \varphi(t))$ with $\varphi(0) = x$ is solved by $X_{\mathrm{bad}}(t, x) = x + 2t e_0$. At $(t, x) = (1/2, 0)$, $X_{\mathrm{bad}}(1/2, 0) = e_0 \neq -e_0 = 0 - \frac{1}{2}\nabla H(\nabla\psi(0))$, giving a counterexample to the straight-line formula of Proposition 4.4; moreover, for the smooth solution $f(t, x) = 2\langle e_0, x\rangle + 4t$ ($u = f - g$), $|u(1/2, X_{\mathrm{bad}}(1/2, 0))| = 5/2 > \frac{c}{2} = c \int_0^{1/2} \|\nabla u(s, X_{\mathrm{bad}}(s, 0))\|^2\,\mathrm{d}s$ for every $c < 5$ (including the Hessian bound $c = \frac{1}{2}\sup \|\nabla^2 H\|_{\mathrm{op}} = 1$), giving a counterexample to Lemma 5.1 along $X_{\mathrm{bad}}$.
- **Amended formalization**: `Papers.arxiv_2410_00628.charFlow` (`Papers/arxiv-2410.00628/Characteristics.lean`) integrates $\dot{\varphi}(t) = \mathsf{b}(t, \varphi(t)) = -\nabla H(\nabla g(t, \varphi(t)))$, under which `hasDerivAt_charFlow_curve`, `charFlow_eq_sub_smul_of_locally_lipschitz`, and `norm_sub_charFlow_le_integral` hold as stated.

## Source & Attribution

- **Title**: *Weak-Strong Uniqueness Principle for Hamilton-Jacobi Equations*
- **Author(s)**: Victor Issa
- **Copyright**: Copyright © 2024 Victor Issa (arXiv preprint 2024; journal version 2025; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.00628v1 (`arXiv:2410.00628v1`, submitted 2024-10-01); DOI: https://doi.org/10.1090/proc/17426; Proceedings of the American Mathematical Society (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalizable definitions, propositions, lemmas, theorems, remarks, and counterexamples from Sections 1–5 of `main.tex` are formalized on canonical finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin D)` (for arbitrary `D : ℕ`) and verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- A minor sign typo in the characteristic ODE on line 466 of `main.tex` (`\dot{\varphi}(t) = -\mathsf{b}(t, \varphi(t))` where `\mathsf{b} = -\nabla H(\nabla g)`) is documented with a formal counterexample and repaired in `Papers.arxiv_2410_00628.charFlow` (see `## Formalization Notes`).

## Module & Theorem Mapping

| Source (`main.tex`) | Lean Module | Main Declarations (`Papers.arxiv_2410_00628.*`) |
|:--- |:--- |:--- |
| Section 1, Cauchy problem (1.1) | `HamiltonJacobi.lean` | `IsHJCauchyViscositySol`, `isHJCauchyViscositySol_def`, `isHJCauchyViscositySol_iff` |
| Section 1, Theorem 1.1 (weak solution conditions) | `HamiltonJacobi.lean` | `IsSemiConcaveWeakSolOn`, `isSemiConcaveWeakSolOn_def`, `isSemiConcaveWeakSolOn_iff` |
| Section 1, Theorem 1.1 (main uniqueness & existence) | `MainResult.lean` | `weak_strong_uniqueness`, `weak_strong_uniqueness_exists_unique`, `exists_nontrivial_weak_strong_uniqueness_instance` |
| Section 1, semi-convex weak-strong uniqueness remark | `HamiltonJacobi.lean`, `MainResult.lean` | `IsSemiConvexWeakSolOn`, `weak_strong_uniqueness_semiconvex` |
| Section 1, Example 1.2 (non-uniqueness without semi-concavity) | `NullInitial.lean` | `example_nonuniqueness_without_semiconcave` |
| Section 2, Definition 2.1 (`c`-semi-convexity & `c`-semi-concavity) | `SemiConcaveGrad.lean` | `isSemiConvexOn_univ_iff_combo`, `isSemiConcaveOn_univ_iff_combo`, `isSemiConcaveOn_and_isSemiConvexOn_of_lipschitzWith_gradient` |
| Section 2, Proposition 2.2 | `SemiConcaveGrad.lean` | `grad_control`, `eLpNorm_top_gradient_sq_le`, `norm_gradient_sq_le_four_mul_eLpNorm_top`, `lipschitzWith_of_isSemiConcaveOn_or_isSemiConvexOn`, `exists_nonconstant_isSemiConcaveOn_and_isBounded` |
| Section 3 (null initial datum case) | `NullInitial.lean` | `isHJCauchyViscositySol_null_initial`, `unique_of_null_initial` |
| Section 4, characteristic curves & line-466 sign note | `Characteristics.lean` | `charField`, `charFlow`, `charFlowInv`, `hasDerivAt_charFlow_curve`, `charFlow_eq_integral`, `charFlowInv_charFlow`, `charFlow_charFlowInv`, `erratum_line_466_sign_counterexample` |
| Section 4, Proposition 4.1 | `Characteristics.lean` | `charFlow_bijective_and_bilipschitz` |
| Section 4, Proposition 4.2 (spatial Lebesgue-null preservation) | `Characteristics.lean` | `charFlow_image_ae_null`, `charFlowInv_image_ae_null` |
| Section 4, Proposition 4.3 | `Characteristics.lean` | `spaceTimeCharInv`, `spaceTimeChar`, `spaceTimeCharInv_image_ae_null`, `spaceTimeChar_image_ae_null` |
| Section 4, Proposition 4.4 | `Characteristics.lean` | `gradient_charFlow_eq_gradient_initial`, `charFlow_eq_sub_smul_of_locally_lipschitz` |
| Section 5, viscosity-to-weak-solution bridge | `HamiltonJacobi.lean` | `deriv_sub_hamiltonian_eq_zero_of_differentiableAt`, `isSemiConcaveWeakSolOn_of_isHJCauchyViscositySol`, `isSemiConvexWeakSolOn_of_isHJCauchyViscositySol` |
| Section 5, Lemma 5.1 | `MainResult.lean` | `norm_sub_charFlow_le_integral` |
