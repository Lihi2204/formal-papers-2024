# Formalization of *On Generalized Bihyperbolic Third-order Jacobsthal Polynomials* (`arXiv:2404.05738v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the statement discrepancies between the compiled LaTeX source of Gamaliel Cerda-Morales, *"On Generalized Bihyperbolic Third-order Jacobsthal Polynomials"* (`arXiv:2404.05738v1`, `main.tex`) and the amended theorems in this formalization, together with compiling Lean counterexamples on `Bihyperbolic ℝ`.

### 1. Generating Function Denominator Exponent

- **Source location**: `arXiv:2404.05738v1`, `main.tex`, Section 2, Ordinary Generating Function Theorem (pp. 6–7, lines 301–307) and proof equations on lines 320 and 327–330.
- **Note**: The theorem statement and final display print the denominator of $g_{\mathcal{BJ}}(t; x)$ as
  $$1 - (x - 1)t - (x - 1)t^3 - x t^3,$$
  with $t^3$ in the second-degree term instead of $t^2$. In the immediately preceding proof lines (lines 312–316), the intermediate expansions explicitly multiply $g_{\mathcal{BJ}}(t; x)$ by $(x - 1)t$, $(x - 1)t^2$, and $x t^3$, which yields the denominator
  $$1 - (x - 1)t - (x - 1)t^2 - x t^3.$$
- **Counterexample**: On the genuine carrier `Bihyperbolic ℝ` at $x = 2$ (satisfying $x^3 = 8 \ne 1$) and $(a, b, c) = (1, 2, 3)$:
  1. In `PowerSeries (Bihyperbolic ℝ)`, the $t^2$-coefficient of $(1 - (2 - 1)t - (2 - 1)t^3 - 2t^3)\,g_{\mathcal{BJ}}(t; 2)$ is $\mathcal{BJ}_2(2) - \mathcal{BJ}_1(2) = j_1 + 3j_2 + 4j_3$, whereas the $t^2$-coefficient of the numerator is $\mathcal{BJ}_2(2) - \mathcal{BJ}_1(2) - \mathcal{BJ}_0(2) = 2j_2 + 2j_3$ (proved in `Papers.arxiv_2404_05738.erratum_generating_function_paper_denom_ne` in [WitnessesAndErrata.lean](Papers/arxiv_2404_05738/WitnessesAndErrata.lean)).
  2. Evaluating at $t = 1/6 \in \mathbb{R}$ (inside the convergence disk $|t|(3 + |x|) = 5/6 < 1$), the convergent series $\sum_{n=0}^{\infty} t^n \mathcal{BJ}_n(2)$ equals $(43/54)^{-1} N(1/6; 2)$, whereas the printed denominator $1 - (x - 1)t - (x - 1)t^3 - x t^3$ evaluates to $59/72 \ne 43/54$ and produces a distinct value (proved in `Papers.arxiv_2404_05738.erratum_generating_function_analytic_counterexample`).
- **Amended formalization**: Proved in [GeneratingFunction.lean](Papers/arxiv_2404_05738/GeneratingFunction.lean) using the denominator $1 - (x - 1)t - (x - 1)t^2 - x t^3$ both as a formal power series identity (`genFunDenom_mul_genFunBihyperbolicJacobsthal` and `genFunBihyperbolicJacobsthal_eq_numer_mul_inv` over any commutative ring `R`) and as an analytic `tsum` identity (`genFunDenomEval_smul_analyticGenFun` and `analyticGenFun_eq_inv_smul_numer` over any complete normed field `𝕜`).

### 2. Summation Index in Partial-Sum Formulas

- **Source location**: `arXiv:2404.05738v1`, `main.tex`, Section 2, Lemma `\eqref{sum}` (p. 7, line 337), Theorem `\eqref{suma}` (p. 7, line 344), and inductive step on line 363.
- **Note**: The summands inside $\sum_{s=0}^{n}$ (and $\sum_{s=0}^{n+1}$ on line 363) are printed with the fixed upper-limit subscript $n$ ($\mathcal{J}_n^{(3)}(x)$ and $\mathcal{BJ}_n^{(a,b,c)}(x)$) rather than the running summation variable $s$ ($\mathcal{J}_s^{(3)}(x)$ and $\mathcal{BJ}_s^{(a,b,c)}(x)$). The induction equation $\sum_{s=0}^{n+1} = \sum_{s=0}^{n} + \mathcal{BJ}_{n+1}^{(a,b,c)}(x)$ on line 363 confirms that the running index $s$ is intended.
- **Counterexample**: At $x = 2 \in \mathbb{R}$, $n = 1$, and $(a, b, c) = (1, 2, 3)$, the literal constant-index sum $\sum_{s=0}^{1} \mathcal{BJ}_1^{(1,2,3)}(2) = 2\,\mathcal{BJ}_1^{(1,2,3)}(2)$ does not equal the right-hand side of `\eqref{suma}` (proved in `Papers.arxiv_2404_05738.erratum_summation_index_counterexample` in [WitnessesAndErrata.lean](Papers/arxiv_2404_05738/WitnessesAndErrata.lean)).
- **Amended formalization**: Proved for the running summation index $s$ in [SumsAndMatrices.lean](Papers/arxiv_2404_05738/SumsAndMatrices.lean) (`three_mul_sub_one_mul_sum_thirdOrderJacobsthal`, `sum_thirdOrderJacobsthal_eq`, `three_mul_sub_one_smul_sum_genBihyperbolicJacobsthal`, and `sum_genBihyperbolicJacobsthal_eq`).

### 3. Minor Formalization & Domain Notes

- **Routine nonzero and characteristic guards**: In Catalan's (`\eqref{c1}`, line 268), Cassini's (`\eqref{c2}`, line 281), and d'Ocagne's (line 294) identities, negative powers $x^{-p}$, $x^{-1}$, and $x^{m-n}$ require $x \ne 0$ when $p > 0$ or $m < n$; both the explicit $x \ne 0$ versions and division-free natural-power versions (`catalan_genBihyperbolicJacobsthal_natPow`, `cassini_genBihyperbolicJacobsthal_natPow`, `docagne_genBihyperbolicJacobsthal_natPow`, valid even at $x = 0$) are provided in [BinetAndIdentities.lean](Papers/arxiv_2404_05738/BinetAndIdentities.lean). Similarly, division by $3(x - 1)$ in `\eqref{sum}` and `\eqref{suma}` uses $(3 : K) \ne 0$ alongside $x \ne 1$ (implied by $x^3 \ne 1$), with cleared-denominator identities proved over arbitrary commutative rings.
- **Typographical slips inside source proofs**: Line 167 prints $j_1$ in place of $j_3$ on the $c$-shifted summand in the proof of Theorem 2.3 (the theorem statement on line 155 has the correct $j_3$); line 258 writes $m \ge n$ in the informal bullet summary for d'Ocagne's identity whereas the corollary statement on line 288 states $n \ge m$; and line 359 omits the factor $\frac{1}{3(x - 1)}$ in the intermediate base-case display for $n = 0$.

## Source & Attribution

- **Title**: *On Generalized Bihyperbolic Third-order Jacobsthal Polynomials*
- **Author(s)**: Gamaliel Cerda-Morales
- **Copyright**: Copyright © 2024 Gamaliel Cerda-Morales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.05738 (`arXiv:2404.05738v1`); DOI: https://doi.org/10.21136/MB.2024.0037-24; Mathematica Bohemica, first online, pp. 1-11, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of **Gamaliel Cerda-Morales**, *"On Generalized Bihyperbolic Third-order Jacobsthal Polynomials"* (`arXiv:2404.05738v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions and theorems are modeled on genuine algebraic carriers:
- **Bihyperbolic algebras** `Bihyperbolic R := SplitComplex (SplitComplex R)` over arbitrary commutative rings `R` (iterated split-complex quadratic extensions `QuadraticAlgebra (QuadraticAlgebra R 1 0) 1 0`), equipped with canonical generators $j_1, j_2, j_3$ ($j_1^2 = j_2^2 = j_3^2 = 1$, $j_1 j_2 = j_3$, $j_1 j_3 = j_2$, $j_2 j_3 = j_1$), coordinate projections, Klein-four involutions, degree-4 algebraic norm, null-coordinate splitting over `Invertible (2 : R)`, and ring/algebra base change (`PaperLib.Algebra.QuadraticAlgebra.Bihyperbolic`).
- **Third-order Jacobsthal numbers and polynomials** `Nat.thirdOrderJacobsthal` and `Polynomial.thirdOrderJacobsthalPoly R n ∈ R[X]`, with coefficient base change, specialization at $X = 2$, partial-sum formulas, and Binet representations (`PaperLib.NumberTheory.FibonacciPolynomial.ThirdOrderJacobsthal`).

Where the source paper restricts shift indices to $a, b, c \ge 1$ or assumes $x^3 \ne 1$ in polynomial identities that hold unconditionally, the Lean development proves both the general statements over arbitrary commutative rings / natural numbers $a, b, c \in \mathbb{N}$ and the exact field specializations. Two typographical discrepancies in `arXiv:2404.05738v1` (the $t^3$ vs. $t^2$ exponent in the generating function denominator and the summand subscript in the partial-sum identities) are amended in the main theorems and accompanied by compiling counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Item (`arXiv:2404.05738v1`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2404_05738.*`) |
|:--- |:--- |:--- |
| Top-level umbrella export | [Papers/arxiv_2404_05738.lean](Papers/arxiv_2404_05738/) | Re-exports all paper modules |
| Sec. 1: Bihyperbolic numbers $\mathcal{H}_2$ (`\eqref{e1}`) | [Bihyperbolic.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/QuadraticAlgebra/Bihyperbolic.lean) | `Bihyperbolic`, `Bihyperbolic.j₁..j₃`, `Bihyperbolic.mk₄` |
| Sec. 1: Third-order Jacobsthal numbers & polynomials (`\eqref{b1}`, `\eqref{pol}`, `\eqref{bin1}`) | [ThirdOrderJacobsthal.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/FibonacciPolynomial/ThirdOrderJacobsthal.lean) | `Nat.thirdOrderJacobsthal`, `Polynomial.thirdOrderJacobsthalPoly`, `eval_thirdOrderJacobsthalPoly_eq_binet` |
| Sec. 2: Definitions (`\eqref{e2}`, `\eqref{e3}`), Thm. 2.1 (`\eqref{rec}`), Lem. 2.2 (`\ref{lem1}`), Thm. 2.3 | [Basic.lean](Papers/arxiv_2404_05738/Basic.lean) | `genBihyperbolicJacobsthal`, `bihyperbolicJacobsthal`, `genBihyperbolicJacobsthal_recurrence`, `thirdOrderJacobsthal_add_two`, `genBihyperbolicJacobsthal_three_term_sum` |
| Sec. 2: Binet formulas (Thm. 2.4 `\ref{bb}`, Cor. 2.5), $\mathcal{Z}_n(x)$ (`\eqref{sam}`, `\eqref{sim}`), Vajda (Thm. 2.6 `\ref{pp}`), Catalan (`\eqref{c1}`), Cassini (`\eqref{c2}`), d'Ocagne | [BinetAndIdentities.lean](Papers/arxiv_2404_05738/BinetAndIdentities.lean) | `genBihyperbolicJacobsthal_binet`, `bihyperbolicJacobsthal_binet`, `genBihyperbolicJacobsthal_eq_sub_zAux`, `vajda_genBihyperbolicJacobsthal`, `catalan_genBihyperbolicJacobsthal`, `cassini_genBihyperbolicJacobsthal`, `docagne_genBihyperbolicJacobsthal`, `genBihyperbolicJacobsthal_binet_complex` |
| Sec. 2: Ordinary generating function (repaired) | [GeneratingFunction.lean](Papers/arxiv_2404_05738/GeneratingFunction.lean) | `genFunDenom_mul_genFunBihyperbolicJacobsthal`, `genFunBihyperbolicJacobsthal_eq_numer_mul_inv`, `analyticGenFun_eq_inv_smul_numer` |
| Sec. 2: Partial sums (Lem. `\eqref{sum}`, Thm. `\eqref{suma}`) & Matrix generators (`\eqref{mat}`) | [SumsAndMatrices.lean](Papers/arxiv_2404_05738/SumsAndMatrices.lean) | `sum_thirdOrderJacobsthal_eq`, `sum_genBihyperbolicJacobsthal_eq`, `mulVec_genBihyperbolicJacobsthal`, `genBihyperbolicJacobsthalMatrix_eq_mul_pow` |
| Intended-domain witnesses & `## Formalization Notes` counterexamples | [WitnessesAndErrata.lean](Papers/arxiv_2404_05738/WitnessesAndErrata.lean) | `intendedDomainWitness`, `erratum_generating_function_paper_denom_ne`, `erratum_generating_function_analytic_counterexample`, `erratum_summation_index_counterexample` |
