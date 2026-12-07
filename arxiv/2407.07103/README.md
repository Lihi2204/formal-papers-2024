# The $p$-adic Valuation of the General Degree-$2$ and Degree-$3$ Polynomial in $2$ Variables

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shubham, *The $p$-adic valuation of the general degree-$2$ and degree-$3$ polynomial in $2$ variables* (`arXiv:2407.07103v2`).

## Formalization Notes

The notes below record mathematical statement discrepancies and typographical slips encountered in Shubham, *The $p$-adic valuation of the general degree-$2$ and degree-$3$ polynomial in $2$ variables* (`arXiv:2407.07103v2`), together with the corresponding repairs adopted in the Lean 4 formalization.

### 1. Terminating Child Label Index in Theorems 3.1 and 4.1 (`main.tex:138`, `main.tex:174-175`, `main.tex:210-211`)

- **Preprint statement**: Definition 2.2 (`main.tex:138`) assigns to a terminating vertex at level $l \ge 1$ the label $l - 1$, which equals the constant $p$-adic valuation $\nu_p(f(i, j))$ on the corresponding residue class modulo $p^l$. In contrast, Theorems 3.1 (`main.tex:174-175`) and 4.1 (`main.tex:210-211`) state that terminating children at level $k + 1$ are labelled with $k + 1$.
- **Concrete counterexample**: For $f(x, y) = p(x^3 + y^3 + 1)$ (`benchDegThreeAllTerminal` in `DegreeThree.lean`) and the non-terminating level-$1$ vertex $v = (0, 0)$ ($k = 1$), every child $(p i_1, p j_1)$ at level $l = k + 1 = 2$ satisfies $f(p i_1, p j_1) = p(p^3 i_1^3 + p^3 j_1^3 + 1)$, which is divisible by $p^1$ and not by $p^2$. Thus every level-$2$ child terminates with $p$-adic valuation $l - 1 = k = 1$, rather than $k + 1 = 2$.
- **Formalized statement**: Terminating children at level $k + 1$ are labelled `ValuationLabel.terminal k` (matching Definition 2.2 at $l = k + 1$).

### 2. Valuation Level Shift in Theorem 2.1 (`main.tex:92-93`)

- **Preprint statement**: Quoting Byrnes et al. (2019), Theorem 2.1 (`main.tex:92-93`) states that a non-terminating node $v$ at level $k$ in the $2$-adic valuation tree of $n^2 + 7$ splits into two vertices at level $k + 1$, one terminating with valuation $k$ and the other having valuation at least $k + 1$.
- **Concrete counterexample**: At level $k = 1$, the non-terminating node $C_{1, 1} = \{2i + 1 : i \in \mathbb{N}\}$ splits into two non-terminating children $C_{2, 1}$ and $C_{2, 3}$ (`theoremTwoOne_levelOne_one_not_terminal`, `theoremTwoOne_levelTwo_one_not_terminal`, `theoremTwoOne_levelTwo_three_not_terminal` in `RelatedWork.lean`). At level $k = 2$, the non-terminating node $C_{2, 1}$ splits at level $3$ into $C_{3, 1} = \{8i + 1 : i \in \mathbb{N}\}$, where $(8i + 1)^2 + 7 = 8(8i^2 + 2i + 1)$ has constant $2$-adic valuation $3 = k + 1$, and $C_{3, 5} = \{8i + 5 : i \in \mathbb{N}\}$, which is non-terminating with $2$-adic valuation at least $4 = k + 2$ (for example, $\nu_2(5^2 + 7) = \nu_2(32) = 5$ and $\nu_2(13^2 + 7) = \nu_2(176) = 4$).
- **Formalized statement**: `theoremTwoOne_splitting` (`RelatedWork.lean`) states that for every $k \ge 2$, a non-terminating class $C_{k, j}$ splits at level $k + 1$ into one terminal class with constant $2$-adic valuation $k + 1$ and one non-terminating class with $2$-adic valuation at least $k + 2$.

### 3. Swapped Cross-Term Indices in Equations (9) and (13) (LaTeX labels `equ 11` and `equ 15`; `main.tex:225-226`, `main.tex:243-244`)

- **Preprint statement**: For $f(x, y) = \sum_{l+m \le 3} a_{lm} x^l y^m$, compiled Equations (9) (labelled `\label{equ 11}`, `main.tex:225-226`) and (13) (labelled `\label{equ 15}`, `main.tex:243-244`) write $2 a_{12} i_0 j_0$ inside the coefficient of $i_k$ and $2 a_{21} i_0 j_0$ inside the coefficient of $j_k$.
- **Exact derivatives**: Expanding $\partial_x(a_{21} x^2 y + a_{12} x y^2) = 2 a_{21} x y + a_{12} y^2$ and $\partial_y(a_{21} x^2 y + a_{12} x y^2) = a_{21} x^2 + 2 a_{12} x y$ shows that the cross-term coefficients at $(i_0, j_0)$ are $2 a_{21} i_0 j_0$ in $\partial_x f(i_0, j_0)$ and $2 a_{12} i_0 j_0$ in $\partial_y f(i_0, j_0)$.
- **Formalized statement**: `evalBivar_pderiv_zero_of_totalDegree_le_three`, `evalBivar_pderiv_one_of_totalDegree_le_three`, `eq_nine_congruence_of_totalDegree_le_three`, and `eq_thirteen_congruence_mod_three` (`DegreeThree.lean`) use the exact partial derivatives.

### 4. Typographical and Case-Condition Notes (`main.tex:80`, `195`, `200`, `215`, `222`, `237`, `249`, `256`)

- **Example 2.1 (`main.tex:80`)**: The evaluation $\nu_2(2 + 5) = 0$ of $x^2 + 5$ at $x = 2$ is a typographical slip for $\nu_2(2^2 + 5) = \nu_2(9) = 0$ (`exampleTwoOne_levelOne_zero_val` at $i = 1$).
- **Section 3, Case 1 (`main.tex:195`)**: The condition "$v_p(a_{10})$ and $v_p(a_{01})$ are greater than one" stands for $p \mid a_{10}$ and $p \mid a_{01}$ (valuation $\ge 1$, including zero coefficients), so that $\alpha + a_{10} i_k + a_{01} j_k \equiv \alpha \pmod p$.
- **Section 3, Case 3 (`main.tex:200`) and Section 4, Cases 2–3 (`main.tex:237, 249, 256`)**: The proof prose asserts that whenever $(i_0, j_0) \ne (0, 0)$ and at least one coefficient is indivisible by $p$, there are $p$ children labelled `*`. When the linear combinations forming $\partial_x f(i_0, j_0)$ and $\partial_y f(i_0, j_0)$ both vanish modulo $p$ despite individual coefficients being nonzero modulo $p$ (for instance, $f(x, y) = x^2 + p y^2$ at $(i_0, j_0) = (0, 1)$ for $p > 2$, or $f(x, y) = x^3 + y^3 + p$ at $(i_0, j_0) = (1, 1)$ for $p = 3$), both partial derivatives vanish modulo $p$ and all $p^2$ children are either `*` or terminal, which still satisfies the child-label trichotomy.
- **Section 4 (`main.tex:215, 222`)**: The proof prose writes "degree-$2$ polynomial" and "$l + m \le 2$" by typographical carry-over from Section 3 where degree-$3$ ($l + m \le 3$) is meant.

## Source & Attribution

- **Title**: *The p-adic valuation of the general degree-2 and degree-3 polynomial in 2 variables*
- **Author(s)**: Shubham
- **Copyright**: Copyright © 2024 Shubham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07103 (`arXiv:2407.07103v2`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, intermediate congruences, and main theorems of `arXiv:2407.07103v2` are formalized and proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). The open Amdeberhan–Manna–Moll conjecture on the $2$-adic valuation tree of Stirling numbers of the second kind $S(n, k)$ (Conjecture 2.1 in Section 2) is stated as a standalone `Prop` definition (`Papers.arxiv_2407_07103.StirlingTwoAdicTreeConjecture`) rather than assumed as an axiom.

## Module Overview

- [`Papers/arxiv_2407_07103.lean`](Papers/arxiv_2407_07103/): Top-level module re-exporting all formalization components.
- [`Papers/arxiv_2407_07103/ValuationTree.lean`](Papers/arxiv_2407_07103/ValuationTree.lean): Univariate $2$-adic residue classes (`univTwoAdicClass`, `IsTerminalUnivTwoAdic`), bivariate $p$-adic valuation trees (`ValuationLabel`, `ValuationNode`, `nodeLabel`, `childNode`, `HasInfiniteBranch`, `HasClosedForm`), solution-count trichotomy for affine congruences modulo $p$ (`affineCongruence_trichotomy`), and first-order Taylor expansion modulo $p^{k+1}$ (`evalBivar_taylor_mod_pow_succ`).
- [`Papers/arxiv_2407_07103/RelatedWork.lean`](Papers/arxiv_2407_07103/RelatedWork.lean): Section 2 examples and background results, covering the $2$-adic valuation tree of $x^2 + 5$ (Example 2.1), the splitting theorem for non-terminating nodes of $n^2 + 7$ (Theorem 2.1, `theoremTwoOne_splitting`), closed-form $2$-adic valuations of Stirling numbers $S(n, k)$ for $1 \le k \le 4$, Conjecture 2.1 (`StirlingTwoAdicTreeConjecture`), and the $2$-adic valuation tree and closed form of $x^2 + y^2 + xy + x + y + 1$ (Example 2.2).
- [`Papers/arxiv_2407_07103/DegreeTwo.lean`](Papers/arxiv_2407_07103/DegreeTwo.lean): Section 3 monomial expansion, partial-derivative congruence (equation (4)), Cases 1–3, and the child-label trichotomy (`theorem_3_1`, `theorem_3_1_eq_two`) for general bivariate integer polynomials of degree at most $2$ at odd primes $p > 2$, together with concrete non-vacuity witnesses for all three outcomes.
- [`Papers/arxiv_2407_07103/DegreeThree.lean`](Papers/arxiv_2407_07103/DegreeThree.lean): Section 4 monomial expansion, partial-derivative congruences (compiled equations (9), (10), and (13), carrying LaTeX labels `equ 11`, `equ 12`, and `equ 15`), prime-case proofs ($p = 2$, $p = 3$, and $p > 3$), and the child-label trichotomy (`theorem_4_1`, `theorem_4_1_eq_three`) for general bivariate integer polynomials of degree at most $3$ at all primes $p$, together with concrete non-vacuity benchmarks at $p = 2, 3, 5$.
- `## Formalization Notes`: Statement discrepancies and typographical notes recorded during formalization of `arXiv:2407.07103v2`.
