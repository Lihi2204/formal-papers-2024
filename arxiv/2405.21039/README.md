# Formalization of `arXiv:2405.21039v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All main results of Pablo José Vega Esparza, *Fibonacci sequence and Pythagorean triples in the composition of functions for integer solutions from certain operator* (`arXiv:2405.21039v1`), including Formula (1), the Fibonacci Pythagorean-triple theorem, the $(3, 4, 5)$ family formulas, and Vega's Theorem 3, hold as stated and are formalized directly. The following minor notational and edge-case notes were recorded during formalization of `main.tex` (`arXiv:2405.21039v1`):

1. **Primitive preservation for $k = \pm 1$ in the scaling theorem (`main.tex`, Section 3, lines 264–265, `arXiv:2405.21039v1`)**:
   The theorem states that for any $a, b, c \in \mathbb{Z}$ with $a^2 + b^2 = c^2$ and any $k \in \mathbb{Z}$, $(ka, kb, kc)$ forms a non-primitive Pythagorean triple. When $(a, b, c)$ is primitive (such as $(3, 4, 5)$) and $k \in \{1, -1\}$, the scaled triple $(ka, kb, kc)$ remains primitive; it is non-primitive precisely when $k \neq \pm 1$ or $(a, b, c)$ is already non-primitive. In [`Papers/arxiv_2405_21039/QuadraticPythagorean.lean`](Papers/arxiv_2405_21039/QuadraticPythagorean.lean), `isPrimitivePythagoreanTriple_scale_iff` characterizes primitivity of $(ka, kb, kc)$ for all $k \in \mathbb{Z}$, and `not_isPrimitivePythagoreanTriple_scale_of_ne_one_neg_one` establishes non-primitivity whenever $k \neq 1$ and $k \neq -1$.

2. **Sign convention in Formula 1.1 (`main.tex`, Section 3, lines 413–416 vs. Figures 1–2, `arXiv:2405.21039v1`)**:
   The display box for Formula 1.1 writes "$a : -\text{Leg of Pythagorean triple}$, $b = -2a\psi$, $c = a^3$". In Figures 1 and 2 ($f(x) = -3x^2 + 2\cdot 3 \cdot 5 x - 27$ and $g(x) = -4x^2 + 2\cdot 4 \cdot 5 x - 64$), the leading and constant terms are negated while the middle coefficient remains positive ($+2a_0\psi$ for positive leg $a_0 = -a$). In [`Papers/arxiv_2405_21039/QuadraticPythagorean.lean`](Papers/arxiv_2405_21039/QuadraticPythagorean.lean) and [`Papers/arxiv_2405_21039/ThreeFourFiveFamily.lean`](Papers/arxiv_2405_21039/ThreeFourFiveFamily.lean), `pythagoreanQuadSymPoly` formalizes $-(a : \mathbb{R})x^2 + 2a\psi x - a^3$, matching both the symmetry discussion and the exact functions plotted in Figures 1 and 2.

3. **Intermediate typographical slips in proof displays (`main.tex`, lines 346, 515, 624, 661, 679, 689, `arXiv:2405.21039v1`)**:
   - Line 346 prints $-(4+4n) \pm \sqrt{(5+5n)^2 - (4+4n)^2}$ instead of $-(5+5n) \pm \sqrt{(5+5n)^2 - (4+4n)^2}$ (immediately corrected to $-(5+5n) \pm (3+3n)$ at line 354).
   - Line 515 omits the leading minus sign on $-(\varphi_{i+1}^2 + \varphi_{i+2}^2)$ (immediately restored at lines 516–517 and in Theorem 3 at line 537).
   - Line 624 prints $(1 + \sqrt{5}/2)^4$ instead of $((1 + \sqrt{5})/2)^4$ in the Binet-formula induction step.
   - Line 661 omits the cube on $(\varphi_i \cdot \varphi_{i+3})^3$ in the antiderivative of $P_3$, and lines 679 and 689 contain minor sign and subscript typos in the expanded difference-of-cubes bracket. None of these intermediate display typos affect the conclusions or proofs formalized in [`Papers/arxiv_2405_21039/VegaTheorem.lean`](Papers/arxiv_2405_21039/VegaTheorem.lean).

## Source & Attribution

- **Title**: *Fibonacci sequence and Pythagorean triples in the composition of functions for integer solutions from certain operator*
- **Author(s)**: Pablo José Vega Esparza
- **Copyright**: Copyright © 2024 Pablo José Vega Esparza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.21039 (`arXiv:2405.21039v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This project provides a complete, unconditional Lean 4 formalization of all definitions, quadratic root formulas, Pythagorean-triple constructions, derivative and extremum computations, root-to-root definite integrals, Fibonacci divisibility lemmas, and **Vega's Theorem 3** from Pablo José Vega Esparza, *Fibonacci sequence and Pythagorean triples in the composition of functions for integer solutions from certain operator* (`arXiv:2405.21039v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` types (`PythagoreanTriple`, `Nat.fib`, `Real.goldenRatio`, `HasDerivAt`, and `intervalIntegral`).

## Module Structure

- [`Papers/arxiv_2405_21039.lean`](Papers/arxiv_2405_21039/): Root module re-exporting all submodules.
- [`Papers/arxiv_2405_21039/QuadraticPythagorean.lean`](Papers/arxiv_2405_21039/QuadraticPythagorean.lean): Quadratic equations $ax^2 + 2a\psi x + a^3 = 0$ associated with Pythagorean triples $(a, d, \psi)$, characterization of integer roots $-\psi \pm d$, reflection symmetry, critical point and value, exact root-to-root quadrature $-\frac{4}{3}ad^3$, primitive Pythagorean triples, and scaling properties.
- [`Papers/arxiv_2405_21039/FibonacciTriples.lean`](Papers/arxiv_2405_21039/FibonacciTriples.lean): Pythagorean triples $(\varphi_i \varphi_{i+3}, 2\varphi_{i+1}\varphi_{i+2}, \varphi_{i+1}^2 + \varphi_{i+2}^2)$ from four consecutive Fibonacci numbers, mutual coprimality, Binet's formula four-step identity, inductive proof that $3 \mid \varphi_{4n}$, and divisibility by $3$ of $\varphi_i \varphi_{i+1} \varphi_{i+2} \varphi_{i+3}$.
- [`Papers/arxiv_2405_21039/ThreeFourFiveFamily.lean`](Papers/arxiv_2405_21039/ThreeFourFiveFamily.lean): The scaled $(3, 4, 5)$ quadratic families $f_n$ and $g_n$ (and their reflected counterparts), roots, derivatives, unique critical point $x = -5(n+1)$, global extrema, root-to-root integrals $4^4(n+1)^4$ and $12^2(n+1)^4$, and the $n = 0$ numerical specializations.
- [`Papers/arxiv_2405_21039/VegaTheorem.lean`](Papers/arxiv_2405_21039/VegaTheorem.lean): General Fibonacci quadratic functions $f_i$ and $g_i$, roots $\theta_1, \theta_2$ and $\phi_1, \phi_2$, term-by-term integral decompositions $P_1 + P_2 + P_3$ and $T_1 + T_2 + T_3$, closed-form quadrature formulas, and **Vega's Theorem 3**.

## Source Correspondence

| Paper Item (`arXiv:2405.21039v1`) | Lean Declaration(s) |
|:--- |:--- |
| Formula (1) & Formula (2): integer roots of $ax^2 + 2a\psi x + a^3 = 0$ | `pythagoreanQuadInt_eval_neg_add`, `pythagoreanQuadInt_eval_neg_sub`, `pythagoreanQuadPoly_eq_zero_iff` |
| Section 2 Theorem & Formula (3): Fibonacci Pythagorean triple | `fibTriple_pythagoreanTriple`, `gcd_four_consecutive_fib`, `isPrimitivePythagoreanTriple_fibTriple` |
| Section 3 Definition 1 & Theorem: primitive triples and scaling | `IsPrimitivePythagoreanTriple`, `pythagoreanTriple_scale`, `isPrimitivePythagoreanTriple_scale_iff` |
| Section 3 $(3, 4, 5)$ family $f_n, g_n$: roots, extrema, integrals | `familyF_eq_zero_iff`, `familyG_eq_zero_iff`, `familyF_min_value`, `familyG_min_value`, `familyF_abs_integral`, `familyG_abs_integral` |
| Section 3 Formula 1.1 & Figures 1–2: reflected family and $n = 0$ values | `pythagoreanQuadSymPoly_integral_roots`, `familyFSym_integral`, `familyGSym_integral`, `figure_base_case_values` |
| Section 4 Step (1) & Step `*(1)`: Binet formula and $3 \mid \varphi_{4n}$ | `binet_fib_four_step`, `three_dvd_fib_four_mul`, `exists_three_dvd_consecutive_fib`, `three_dvd_prod_four_consecutive_fib` |
| Section 4 Vega's Theorem 3: $\int_{\theta_2}^{\theta_1} f_i(x)\,dx, \int_{\phi_2}^{\phi_1} g_i(x)\,dx \in \mathbb{Z}$ | `fibQuadF_integral_exact`, `fibQuadG_integral_exact`, `fibQuadF_integral_split`, `fibQuadG_integral_split`, `vegas_theorem_three` |
