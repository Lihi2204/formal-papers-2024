# Hermite-Type Interpolation in Terms of Exponential Polynomials (`arXiv:2412.07925v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled text of `main.tex` (`arXiv:2412.07925v1`, 2024-12-10).

### 1. Two-Point Trigonometric Integral Remainder (Corollary 4.7)

- **Source location**: Section 4, Corollary 4.7 (lines 789–793 of `main.tex`, `arXiv:2412.07925v1`).
- **Note**: The displayed formula in Corollary 4.7 writes $(f'' - f)(t)$ inside both integral remainders:
  $$f(x) = \left(f(a_1) + \int_{a_1}^x (f'' - f)(t) \sin(a_1 - t)\,dt\right)\frac{\sin(x - a_2)}{\sin(a_1 - a_2)} + \left(f(a_2) + \int_{a_2}^x (f'' - f)(t) \sin(a_2 - t)\,dt\right)\frac{\sin(x - a_1)}{\sin(a_2 - a_1)}.$$
  However, the proof (line 795) applies Theorem 4.1 to $c = (1, 0, 1)$, whose differential operator is $D_c(f) = f'' + f$ (consistent with Example 3.7 on line 472).
- **Counterexample (`HermiteInterp.not_cor1T_literal` in `Papers/arxiv_2412_07925/Errata.lean`)**:
  Take $I = \mathbb{R}$, $a_1 = 0$, $a_2 = \pi/2$ ($\sin(a_1 - a_2) = -1 \ne 0$), $f(x) = 1 \in \mathscr{C}^2(\mathbb{R})$, and $x = \pi$. The left-hand side is $f(\pi) = 1$, while the literal right-hand side evaluates to
  $$\left(1 + \int_0^\pi (-1)\sin(-t)\,dt\right)(-1) + 0 = (1 + 2)(-1) = -3 \ne 1.$$
- **Amended statement (`HermiteInterp.cor_1T` in `MainTheorem.lean`, `HermiteInterp.cor1T_repaired` in `Errata.lean`)**:
  Replacing $(f'' - f)(t)$ by $(f'' + f)(t)$ in both integrands yields the valid identity for every nonempty open interval $I$, all $a_1, a_2, x \in I$ with $\sin(a_1 - a_2) \ne 0$, and all $f \in \mathscr{C}^2(I)$.

### 2. Three-Node Trigonometric Wronskian Sign (Example 3.10)

- **Source location**: Section 3, Example 3.10 (lines 601–612 of `main.tex`, `arXiv:2412.07925v1`).
- **Note**: On line 611, the factorization of $\sin(a_3 - a_2) + \sin(a_1 - a_3) + \sin(a_2 - a_1)$ is printed as
  $$4 \sin\Bigl(\frac{a_1 - a_3}{2}\Bigr)\sin\Bigl(\frac{a_2 - a_1}{2}\Bigr)\sin\Bigl(\frac{a_3 - a_2}{2}\Bigr)$$
  with a positive sign $+4$ instead of $-4$. Since $\frac{a_1 - a_3}{2} + \frac{a_2 - a_1}{2} + \frac{a_3 - a_2}{2} = 0$, the identity $\sin(2x) + \sin(2y) + \sin(2z) = -4\sin x \sin y \sin z$ gives a minus sign (whereas for $\sinh$ in Example 3.9, $\sinh(2x) + \sinh(2y) + \sinh(2z) = +4\sinh x \sinh y \sinh z$). Note that line 604 also prints $W_{a_1,a_2,a_3}^{1,1,1}(1, \cosh, \sinh)$ as the symbol on the left-hand side of the trigonometric matrix; the nonvanishing condition and the standard base formulas (27) are unaffected.
- **Counterexample (`HermiteInterp.not_exa5T_det_literal` in `Papers/arxiv_2412_07925/Errata.lean`)**:
  Take $I = \mathbb{R}$ and $a_1 = 0 < a_2 = \pi/3 < a_3 = \pi$. The matrix determinant equals $\sin(2\pi/3) + \sin(-\pi) + \sin(\pi/3) = \sqrt{3} > 0$, whereas the stated right-hand side equals $4 \sin(-\pi/2)\sin(\pi/6)\sin(\pi/3) = -\sqrt{3} < 0$.
- **Amended identity (`HermiteInterp.exa5T_det_eq` in `Errata.lean`, `HermiteInterp.exa_5T_wronskian` in `StandardBases.lean`)**:
  The determinant equals $-4 \sin\bigl(\frac{a_1 - a_3}{2}\bigr)\sin\bigl(\frac{a_2 - a_1}{2}\bigr)\sin\bigl(\frac{a_3 - a_2}{2}\bigr)$ for all $a_1, a_2, a_3 \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Hermite-type interpolation in terms of exponential polynomials*
- **Author(s)**: Ali Hasan Ali, Zsolt Páles
- **Copyright**: Copyright © 2024 Ali Hasan Ali, Zsolt Páles (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.07925 (`arXiv:2412.07925v1`, 2024-12-10); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This project provides a complete formalization of every formalizable definition, lemma, theorem, corollary, and example in the compiled text of `arXiv:2412.07925v1` (`main.tex`). All declarations are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

Reusable constant-coefficient linear differential operator foundations (companion matrix exponential flows, initial-value uniqueness on open convex intervals, smoothness bootstrap, characteristic solutions $\omega_c$, and exponential-monomial bases) live in `PaperLib.Analysis.ConstCoeffODE.Operator`, `PaperLib.Analysis.ConstCoeffODE.Companion`, and `PaperLib.Analysis.ConstCoeffODE.ExponentialBasis`, while the generalized Hermite interpolation framework, addition formulas, integral remainder theorems, examples, and formalization notes counterexamples live in `Papers.arxiv_2412_07925.HermiteInterp`.

Two sign discrepancies in the compiled preprint (Corollary 4.7 integrand sign and Example 3.10 determinant sign) are documented in `## Formalization Notes`, refuted with compiling counterexamples on canonical carriers satisfying all standing paper hypotheses, and proved in amended form.

## Section-to-Module Mapping

| Paper Section / Results | Lean Module | Key Declarations (`Papers.arxiv_2412_07925.HermiteInterp.*` unless noted) |
|:--- |:--- |:--- |
| Section 1: Classical Hermite basis $H_{\alpha,\beta}$, Peano kernel $G(x,t)$, Introduction Theorem | `HermiteInterpolation`, `MainTheorem` | `classicalHermitePoly`, `peanoHermiteKernel`, `thm_Intro` |
| Section 2: Constant-coefficient operators $D_c$, characteristic polynomial $P_c$, characteristic solution $\omega_c$, Lemma 2.1, Lemma 2.2, Theorem 2.3, Examples 2.4–2.6 | `PaperLib.Analysis.ConstCoeffODE.{Operator,Companion,ExponentialBasis}`, `Auxiliary` | `ODE.constCoeffDiffOp`, `ODE.characteristicSol`, `lem_P`, `lem_PP`, `thm_AF`, `exa_AFH`, `exa_AFT`, `exa_AFP` |
| Section 3: Interpolational systems $\mathcal{H}_{\ell,n}(I)$, Wronskian $W_{\mathbf{a}}^{\mathbf{n}}$, Lemma 3.1, Lemma 3.2, standard bases (Examples 3.3–3.10) | `HermiteInterpolation`, `Auxiliary`, `StandardBases` | `IsHermiteInterpSystem`, `hermiteWronskian`, `lem_1`, `lem_2`, `exa_3`, `exa_4`, `exa_4_plus`, `exa_1H`, `exa_1T`, `exa_2HT`, `exa_5H`, `exa_5T` |
| Section 4: Theorem 4.1, Corollaries 4.2–4.6, repaired Corollary 4.7, Corollaries 4.8–4.10, non-vacuity witness | `MainTheorem` | `thm_Main`, `cor_MainCl`, `cor_3`, `cor_4`, `cor_TF4`, `cor_1H`, `cor_1T`, `cor_2HT`, `cor_5H`, `cor_5T`, `thm_Main_nonvacuity_witness` |
| Statement discrepancies & counterexamples (Corollary 4.7, Example 3.10) | `Errata` | `not_cor1T_literal`, `cor1T_repaired`, `not_exa5T_det_literal`, `exa5T_det_eq` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2412_07925
```
