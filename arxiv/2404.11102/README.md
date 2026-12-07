# Existence of Solutions to Systems of General Quadratic Functional Equations in $\mathbb{C}^n$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Molla Basir Ahamed and Sanju Mandal, *Existence of Solutions to Systems of General Quadratic
Functional Equations in $\mathbb{C}^n$* (`arXiv:2404.11102v2`, 2025-11-10; compiled LaTeX source
`Aha-Man-NTP2-07-11-2025.tex`).

## Scope

All results are formalized completely with zero `sorry`s and zero custom axioms, relying solely on
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every declaration in this
formalization lives inside `namespace Papers.arxiv_2404_11102` and is exported through
[`Papers/arxiv-2404.11102.lean`](Papers/arxiv_2404_11102/).

Where the compiled source omits non-degeneracy or dimensional hypotheses needed for the stated
conclusions to hold unconditionally, the main theorems include those hypotheses explicitly (and
recover the exact unextended paper conclusion in dimension $n = 2$ with non-vanishing shift
coordinates), while dedicated theorems construct compiling counterexamples showing each added
hypothesis is sharp; see `## Formalization Notes`.

## Module Overview

- [`EntireOrder.lean`](Papers/arxiv_2404_11102/EntireOrder.lean): Several-complex-variables Nevanlinna proximity and growth
  order (`scvOrder`), equivalence with maximum-modulus finite order, holomorphic logarithms and
  entire-root extraction (Saleeby's Theorem A), and non-existence of finite-order transcendental
  entire solutions to $f(z + c)^2 + f(z)^2 = e^{g(z)}$ (Subsection 1.4).
- [`QuadraticAlgebra.lean`](Papers/arxiv_2404_11102/QuadraticAlgebra.lean): Companion matrices, determinants $\Delta$
  (`companionDet`) and $D$ (`quadDiscr`), signed and principal square-root coefficients,
  orthogonal diagonalization of general two-variable quadratic polynomials (`quadPoly`), exact
  quadratic-inverse identities, and homogeneous specialization.
- [`FermatFactorization.lean`](Papers/arxiv_2404_11102/FermatFactorization.lean): Factorization of $f^2 + g^2 = h^2$ for
  finite-order entire functions on $\mathbb{C}^n$ into exponential-polynomial factors (Lemma 2.2).
- [`BorelPeriodic.lean`](Papers/arxiv_2404_11102/BorelPeriodic.lean): Multivariate Borel-type linear independence of
  distinct-frequency exponentials with polynomial coefficients (Lemma 2.1), $c$-periodic
  multivariate polynomials (`IsShiftPeriodicPoly`), and SCV order evaluations for exponential and
  trigonometric compositions.
- [`DifferenceSystems.lean`](Papers/arxiv_2404_11102/DifferenceSystems.lean): Necessary and sufficient conditions for
  finite-order transcendental entire solution pairs of general and homogeneous quadratic difference
  systems in $\mathbb{C}^n$ (`theorem_3_1`, `theorem_3_1Signed`, `theorem_3_1_dim2`,
  `corollary_3_1`, `corollary_3_1Signed`).
- [`DifferentialSystems.lean`](Papers/arxiv_2404_11102/DifferentialSystems.lean): Classification theorems for general
  quadratic partial differential-difference systems in $\mathbb{C}^n$ (`theorem_3_2`,
  `theorem_3_3`, `theorem_3_3Signed`, `theorem_3_3_dim2`, `theorem_3_3Signed_dim2`).
- [`DifferentialCorollaries.lean`](Papers/arxiv_2404_11102/DifferentialCorollaries.lean): Converse sufficiency and
  homogeneous specialization for partial differential-difference systems (`corollary_3_2`,
  `corollary_3_2Signed`, `corollary_3_2_dim2`, and `pde_difference_system_of_branch_{one,two}`).
- [`DifferenceExamples.lean`](Papers/arxiv_2404_11102/DifferenceExamples.lean): Non-existence audit for the asymmetric
  system printed in Example 3.1 (`example_3_1_no_solution`, `example_3_1_printed_pair_fails`),
  constructive order-$5$ symmetric companion (`example_3_1_order_five_companion`), and
  $\mathbb{C}^3$ counterexample to the Equation (3.1) univariate-sum periodic ansatz
  (`counterexample_eq_3_1_ansatz_dim3`).
- [`DifferentialExamples.lean`](Papers/arxiv_2404_11102/DifferentialExamples.lean): Positive verification of Example 3.2
  (`example_3_2_solution`) and repaired lower-branch construction
  (`example_3_2_minus_branch_repaired`, `example_3_2_minus_branch_printed_fails`).
- [`DifferentialCounterexamples.lean`](Papers/arxiv_2404_11102/DifferentialCounterexamples.lean): Hypothesis-sharpness
  counterexamples for Theorem 3.3 and Corollary 3.2
  (`counterexample_theorem_3_3_symEigenDiscr_zero`,
  `counterexample_theorem_3_3_periodic_tail_dim3`,
  `counterexample_theorem_3_3_periodic_tail_dim2_c1_zero`, `counterexample_corollary_3_2_ab_zero`).

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing the compiled source
`Aha-Man-NTP2-07-11-2025.tex` (`arXiv:2404.11102`, 2025-11-10),
together with the amended statements and compiling counterexamples in `Papers/arxiv-2404.11102/`.

### 1. Univariate-Sum Periodic Polynomial Representation in Dimension $n \ge 3$

- **Source location**: Subsection 3.1, Equation (3.1), Theorem 3.1, and Corollary 3.1 (lines
  521--560 and 811--839 of `Aha-Man-NTP2-07-11-2025.tex`).
- **Note**: Equation (3.1) expresses a $c$-periodic polynomial $\Psi(z)$ in $\mathbb{C}^n$ as a
  sum of ${}^n C_2 + \cdots + {}^n C_n = 2^n - n - 1$ univariate polynomials in linear forms
  orthogonal to $c$ ($4$ summands when $n = 3$). While any $c$-periodic polynomial in $\mathbb{C}^2$
  with $c_2 \neq 0$ reduces to an arbitrary univariate polynomial $R(c_2 z_1 - c_1 z_2)$
  (`exists_univariate_of_isShiftPeriodicPoly_dim2`), in dimension $n \ge 3$ a $c$-periodic
  polynomial — such as $\Psi(z) = (z_1 - z_2)^4 (z_2 - z_3)^4$ for $c = (1, 1, 1)$ in
  $\mathbb{C}^3$ — need not decompose into a sum of four univariate polynomials in linear forms
  (`not_exists_four_univariate_linear_of_c3_periodic`).
- **Formalization & witness**: `theorem_3_1`, `theorem_3_1Signed`, `corollary_3_1`, and
  `corollary_3_1Signed` in [`DifferenceSystems.lean`](Papers/arxiv_2404_11102/DifferenceSystems.lean) replace Equation
  (3.1) with the general $c$-periodic polynomial predicate `IsShiftPeriodicPoly c Ψ` (and also
  establish $a = b$ via `eq_and_shiftT1_eq_shiftT2_of_difference_system`), while
  `theorem_3_1_dim2` recovers the univariate factorization $R(c_2 z_1 - c_1 z_2)$ when $n = 2$ and
  $c_2 \neq 0$. The theorem `counterexample_eq_3_1_ansatz_dim3` in
  [`DifferenceExamples.lean`](Papers/arxiv_2404_11102/DifferenceExamples.lean) constructs an explicit finite-order
  transcendental entire solution in $\mathbb{C}^3$ (using $\Psi(z) = (z_1 - z_2)^4 (z_2 - z_3)^4$)
  that cannot be written in the four-term univariate-sum form of Equation (3.1).

### 2. Asymmetric System Printed in Example 3.1

- **Source location**: Subsection 3.1, Example 3.1 (lines 790--806 of
  `Aha-Man-NTP2-07-11-2025.tex`).
- **Note**: Example 3.1 displays a functional system with diagonal quadratic coefficients
  $a = 3$ and $b = 1$ (with $\alpha = -2$, $\beta = 2$, $\gamma = -2$, $C = -1$). By the necessary
  symmetry condition $a = b$ established in Subsection 3.1 (`eq_and_shiftT1_eq_shiftT2_of_difference_system`),
  no pair $(f_1, f_2)$ of finite-order transcendental entire solutions exists for $a \neq b$, and
  the printed candidate functions do not satisfy the displayed system.
- **Formalization & witness**: `example_3_1_no_solution` and `example_3_1_printed_pair_fails` in
  [`DifferenceExamples.lean`](Papers/arxiv_2404_11102/DifferenceExamples.lean) verify non-existence and direct failure of
  the printed pair, while `example_3_1_order_five_companion` constructs an explicit finite-order
  transcendental entire solution pair of exact order $5$ for the symmetric companion
  $(a, \alpha, b, \beta, \gamma, C) = (3, -2, 3, -2, -2, 3)$.

### 3. Non-Vanishing Symmetric Eigenvalue Discriminant in Theorem 3.3

- **Source location**: Subsection 3.3, Theorem 3.3 (lines 1020--1049 of
  `Aha-Man-NTP2-07-11-2025.tex`).
- **Note**: The orthogonal diagonalization amplitudes $D_{11}, D_{12}$ divide by
  $K_{12} = \sqrt{((b - a) \pm \sqrt{(a - b)^2 + 4\alpha^2})^2 + 4\alpha^2}$, which vanishes
  identically on both sign branches whenever $(a - b)^2 + 4\alpha^2 = 0$. When
  $(a - b)^2 + 4\alpha^2 = 0$, the totalized amplitudes vanish identically while non-trigonometric
  order-$1$ entire solutions can still exist.
- **Formalization & witness**: `theorem_3_3` in
  [`DifferentialSystems.lean`](Papers/arxiv_2404_11102/DifferentialSystems.lean) includes the hypothesis
  `symEigenDiscr a α b ≠ 0` ($(a - b)^2 + 4\alpha^2 \neq 0$). The theorem
  `counterexample_theorem_3_3_symEigenDiscr_zero` in
  [`DifferentialCounterexamples.lean`](Papers/arxiv_2404_11102/DifferentialCounterexamples.lean) constructs an explicit
  order-$1$ entire solution for $(a, \alpha, b, \beta, \gamma, C) = (3, i, 1, 0, 0, -1)$ and
  $c = (1, 1)$ where $K_{12} = D_{11} = D_{12} = 0$.

### 4. Non-Affine $c$-Periodic Polynomial Phase $\Psi(z_2, \ldots, z_n)$ in Theorem 3.3

- **Source location**: Subsection 3.3, Theorem 3.3 (lines 1111--1113 and 1177--1178 of
  `Aha-Man-NTP2-07-11-2025.tex`).
- **Note**: In the proof of Theorem 3.3, constancy of $\partial h_k / \partial z_1$ implies
  that the $c$-periodic polynomial $\Psi$ satisfies $\partial \Psi / \partial z_1 = 0$, which does
  not force $\Psi$ to be affine in $z_2, \ldots, z_n$ when $n \ge 3$ (or when $n = 2$ and
  $c_2 = 0$).
- **Formalization & witness**: `theorem_3_3` in
  [`DifferentialSystems.lean`](Papers/arxiv_2404_11102/DifferentialSystems.lean) retains the $z_1$-independent $c$-periodic
  polynomial phase $\Psi$ (`IsShiftPeriodicPoly c Ψ` and `MvPolynomial.pderiv 0 Ψ = 0`), while
  `theorem_3_3_dim2` recovers purely affine phases when $n = 2$ and $c_2 \neq 0$. The theorems
  `counterexample_theorem_3_3_periodic_tail_dim3` ($n = 3$, $c = (\sqrt{3}, -2, 1)$,
  $\Psi(z) = (z_2 + 2z_3)^2$) and `counterexample_theorem_3_3_periodic_tail_dim2_c1_zero` ($n = 2$,
  $c = (\frac{\pi}{2}\frac{\sqrt{3}}{\sqrt{2}}, 0)$, $\Psi(z) = z_2^2$) in
  [`DifferentialCounterexamples.lean`](Papers/arxiv_2404_11102/DifferentialCounterexamples.lean) exhibit order-$2$
  finite-order transcendental entire solution pairs with non-affine phases.

### 5. Non-Degeneracy Hypotheses $ab \neq 0$, $(a - b)^2 + 4\alpha^2 \neq 0$, Phase $\Psi$, and Unused $d_1$ in Theorem 3.3 and Corollary 3.2

- **Source location**: Subsection 3.3, Theorem 3.3 and Corollary 3.2 (lines 1020 and 1254 of
  `Aha-Man-NTP2-07-11-2025.tex`).
- **Note**: Corollary 3.2 specializes Theorem 3.3 to the homogeneous system
  ($\beta = \gamma = C = 0$) without stating $ab \neq 0$ or $(a - b)^2 + 4\alpha^2 \neq 0$. When
  $a = b = 0$ and $\alpha \neq 0$, the homogeneous compatibility ratios $R_{22}$ and $R_{23}$
  vanish identically on both branches, permitting a continuous family of frequencies rather than the
  discrete compatibility ratios of Corollary 3.2. In addition, the `.tex` statements of Theorem 3.3
  and Corollary 3.2 introduce a stray parameter $d_1 \in \mathbb{C} \setminus \{0\}$ that never
  appears in the displayed equations or conclusions.
- **Formalization & witness**: `corollary_3_2` and `corollary_3_2Signed` in
  [`DifferentialCorollaries.lean`](Papers/arxiv_2404_11102/DifferentialCorollaries.lean) include `a * b ≠ 0` and
  `symEigenDiscr a α b ≠ 0`, share the $z_1$-independent $c$-periodic polynomial phase adjustment
  (`IsShiftPeriodicPoly c Ψ` and `MvPolynomial.pderiv 0 Ψ = 0`) with `theorem_3_3`, and
  `corollary_3_2_dim2` recovers affine phases when $n = 2$ and $c_2 \neq 0$. Both Theorem 3.3 and
  Corollary 3.2 omit the unused stray parameter $d_1 \in \mathbb{C} \setminus \{0\}$. The theorem
  `counterexample_corollary_3_2_ab_zero` in
  [`DifferentialCounterexamples.lean`](Papers/arxiv_2404_11102/DifferentialCounterexamples.lean) exhibits
  $(a, \alpha, b) = (0, 1, 0)$ and $c = (1, 1)$ with a continuous parametric family ($\kappa \neq 0$)
  of order-$1$ entire solutions.

### 6. Sign-Branch Pairing in Example 3.2

- **Source location**: Subsection 3.3, Example 3.2 (lines 1280--1295 of
  `Aha-Man-NTP2-07-11-2025.tex`).
- **Note**: For $(a, \alpha, b, \beta, \gamma, C) = (2, 2, 3, -1, -1, -1)$ and
  $c = (\sqrt{3}, -2, 1)$, the upper-sign branch ($\varepsilon = +1$) yields a valid order-$1$
  solution pair (`example_3_2_solution`). On the lower-sign branch ($\varepsilon = -1$), the
  diagonalization coefficients undergo the involution $(D_{11}^{(-)}, D_{12}^{(-)}) = (D_{12}^{(+)}, -D_{11}^{(+)})$,
  so inserting the same frequency and shift tuple $(L, b_1, b_2)$ into the printed lower-branch
  formula does not satisfy the system (`example_3_2_minus_branch_printed_fails`).
- **Formalization & witness**: `example_3_2_minus_branch_repaired` in
  [`DifferentialExamples.lean`](Papers/arxiv_2404_11102/DifferentialExamples.lean) verifies that shifting the first phase
  by $b_1 \mapsto b_1 + \pi$ produces a valid order-$1$ solution pair on the lower branch.

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
"Existence of Solutions to Systems of General Quadratic Functional Equations in $\mathbb{C}^n$",
arXiv:2404.11102, https://arxiv.org/abs/2404.11102. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied.
