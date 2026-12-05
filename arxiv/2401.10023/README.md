# A First Approach to the Burchnall-Chaundy Theory for Quadratic Algebras Having PBW Bases

Lean 4 formalization of Arturo Niño, María Camila Ramírez, and Armando Reyes, *"A first approach to the Burchnall-Chaundy theory for quadratic algebras having PBW bases"* (`arXiv:2401.10023v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following adjustments and discrepancies between compiled statements in `main.tex` (`arXiv:2401.10023v1`) and the true algebraic identities in $Q(a, b, c)$ were identified and resolved during formalization. Compiling Lean 4 counterexamples on genuine `QuadraticSkewAlgebra` carriers are collected in [`Papers/arxiv-2401.10023/Errata.lean`](Papers/arxiv_2401_10023/Errata.lean).

### 1. Proposition 2.3 (Section 2.1.1, `main.tex:253–284`)

- **Compiled source statement**: Expands the product $f \cdot g$ of homogeneous elements $f = \sum_{i = 0}^m e_i x^{m - i} y^i$ and $g = \sum_{j = 0}^n l_j x^{n - j} y^j$ in $Q(a, -1, c)$ ($1 - a c$ invertible) using only the `(even, even)` and `(odd, odd)` index-parity blocks, and writes `+ x^{(m + n) - (2 i + 2 j + 2)} y^{2 i + 2 j + 2}` for the middle term of the odd-odd product in part (1).
- **Note**:
  1. By Proposition 2.1(2) (`y_pow_mul_x_pow_of_odd`), $y^{2 i + 1} x^{2 j + 1} = a x^{2 j + 2} y^{2 i} - x^{2 j + 1} y^{2 i + 1} + c x^{2 j} y^{2 i + 2}$, so the middle term carries a `-` sign rather than `+`. In $Q_{\mathbb{Z}}(0, -1, 0)$ ($1 - a c = 1$), $(x y)(x y) = -x^2 y^2$, giving $x^2 y^2$-coefficient $-1 \ne 1$ (`erratum_prop_2_3_odd_odd_sign`).
  2. Splitting both finite sums into even and odd indices produces four parity blocks: `(even, even)`, `(odd, odd)`, `(even, odd)`, and `(odd, even)`. Omitting the mixed-parity blocks drops the cross terms. In $Q_{\mathbb{Z}}(0, -1, 0)$, $(x + y)(x^2 + x y + y^2) = x^3 + 2 x^2 y + y^3$ has $x y^2$-coefficient $0 \ne 1$ (`erratum_prop_2_3_missing_mixed_parity`).
- **Amended formalization**: `mul_homogeneous_even_a_negOne_c` and `mul_homogeneous_odd_a_negOne_c` in [`Papers/arxiv-2401.10023/Products.lean`](Papers/arxiv_2401_10023/Products.lean).

### 2. Proposition 2.4 and Corollary 2.5 (Section 2.1.2, `main.tex:318–344`)

- **Compiled source statement**: Applies $y^i x^{n - j} = a^i x^{i + n - j}$ in $Q(a, 0, 0)$ across the entire range $0 \le j \le n$, including $j = n$.
- **Note**: The relation $y^i x^k = a^i x^{i + k}$ holds for $k \ge 1$, whereas at $j = n$ ($k = 0$) one has $y^i x^0 = y^i \ne a^i x^i$ for $i \ge 1$. In $Q_{\mathbb{Z}}(1, 0, 0)$, taking $f = y$ and $g = y$ yields $y \cdot y = y^2 \ne x y$ (`erratum_prop_2_4_cor_y_mul_y`).
- **Amended formalization**: `mul_homogeneous_a_zero_zero` and `y_pow_mul_homogeneous_a_zero_zero` in [`Papers/arxiv-2401.10023/Products.lean`](Papers/arxiv_2401_10023/Products.lean), which separate the $j = n$ boundary terms from $0 \le j < n$.

### 3. Example 3.2 (Section 3.1.1, `main.tex:447–457`)

- **Compiled source statement**: For $f = x^2 + y^2$ and $g = x y$ in $Q(a, -1, c)$ ($1 - a c$ invertible) with $m = n = 2$, writes $c f = c_1 x^3 + c_2 x^2 y + c_1 x y^2 + c_2 y^3$ and $d g = (d_1 + d_2 a) x^2 y - d_2 x y^2 + c d_2 y^3$, but prints $0$ in entry $(2, 3)$ (1-indexed: row 2, column 3) of $\mathrm{Syl}_{Q(a, -1, c)}(f, g)$.
- **Note**: Column 3 records the coordinates of $x g = x^2 y$ (corresponding to $d_1$ in $d g = (d_1 + d_2 a) x^2 y - d_2 x y^2 + c d_2 y^3$) in the ordered PBW basis $(x^3, x^2 y, x y^2, y^3)$ of $H_3$. Because $x^2 y$ is the second basis element of $H_3$, entry $(2, 3)$ is $1$ rather than $0$, giving $\mathrm{Res}_{Q(a, -1, c)}(f, g) = \det \mathrm{Syl}_{Q(a, -1, c)}(f, g) = -1 \ne 0$. Verified in $Q_{\mathbb{Z}}(0, -1, 0)$ in `erratum_sec_3_1_1_matrix_and_res`.
- **Amended formalization**: `sylvesterMatrix_x_sq_add_y_sq_x_mul_y` and `sylvesterResultant_x_sq_add_y_sq_x_mul_y` in [`Papers/arxiv-2401.10023/Sylvester.lean`](Papers/arxiv_2401_10023/Sylvester.lean).

### 4. Example 3.4(i) (Section 3.2, `main.tex:636–646`)

- **Compiled source statement**: For $f = x^2 + (1 - b) x y - y^2 = (x - y)(x + y)$ and $g = x^2 + (1 + b) x y + y^2 = (x + y)^2$ in $Q(0, b, 0)$, displays columns 2 and 4 of the $4 \times 4$ Sylvester matrix as $(0, b, (1 - b) b, -b)^\top$ and $(0, b, (1 + b) b, b)^\top$, obtaining $\mathrm{Res}_{Q(0, b, 0)}(f, g) = -4 b^3 + 4 b^2 = -4 b^2 (b - 1)$ ($= -16$ at $b = 2$).
- **Note**: In $Q(0, b, 0)$, $y(x^2 + (1 - b) x y - y^2) = b^2 x^2 y + (1 - b) b x y^2 - y^3$ and $y(x^2 + (1 + b) x y + y^2) = b^2 x^2 y + (1 + b) b x y^2 + y^3$, so columns 2 and 4 are $(0, b^2, (1 - b) b, -1)^\top$ and $(0, b^2, (1 + b) b, 1)^\top$. With the true matrix entries, $(b x + y) f + (-b x + y) g = 0$ and $\mathrm{Res}_{Q(0, b, 0)}(f, g) = 0$ identically (including at $b = 2$, where $0 \ne -16$; see `erratum_sec_3_2_example_one_res_zero`).
- **Amended formalization**: `sylvesterMatrix_sub_mul_add_add_sq_zero_b_zero` and `sylvesterResultant_sub_mul_add_add_sq_zero_b_zero` in [`Papers/arxiv-2401.10023/Sylvester.lean`](Papers/arxiv_2401_10023/Sylvester.lean).

### 5. Example 3.4(iii) (Section 3.2, `main.tex:666–687`)

- **Compiled source statement**: In $Q(a, -1, c)$ ($1 - a c$ invertible), writes $g(x, y) = (1 - a) x^2 + 2 x y + (1 - c) y^2 = (x - y)(x + y)$ alongside $f(x, y) = (1 + a) x^2 + (1 + c) y^2 = (x + y)^2$, evaluates $\mathrm{Res}_{Q(a, -1, c)}(f, g) = -4(a + a c + c + 1) \ne 0$ ($= -4$ at $a = c = 0$), and states that $x^2$ and $x y$ cannot have a common right factor.
- **Note**:
  1. Since $y x = a x^2 - x y + c y^2$, $(x - y)(x + y) = (1 - a) x^2 + 2 x y - (1 + c) y^2$ rather than $(1 - a) x^2 + 2 x y + (1 - c) y^2$ (at $a = c = 0$, this gives $x^2 + 2 x y - y^2 \ne x^2 + 2 x y + y^2$).
  2. For the true products $f = (x + y)^2$ and $g = (x - y)(x + y)$, $x + y$ is a homogeneous common right factor of degree $1$ and $\mathrm{Res}_{Q(a, -1, c)}(f, g) = 0$ identically ($0 \ne -4$ at $a = c = 0$).
  3. Whenever $1 - a c$ is a unit, $x^2 = (1 - a c)^{-1}(x - c y)(x - c y)$ and $x y = (1 - a c)^{-1}(a x - y)(x - c y)$, so $x^2$ and $x y$ share the degree-$1$ homogeneous common right factor $x - c y$ (at $a = c = 0$, simply $x^2 = x \cdot x$ and $x y = (-y) x$; see `erratum_sec_3_2_example_three` and `hasHomogCommonRightFactor_x_sq_x_mul_y_a_negOne_c`).
- **Amended formalization**: `sub_mul_add_a_negOne_c`, `sylvesterResultant_add_sq_sub_mul_add_a_negOne_c`, and `hasHomogCommonRightFactor_x_sq_x_mul_y_a_negOne_c` in [`Papers/arxiv-2401.10023/Sylvester.lean`](Papers/arxiv_2401_10023/Sylvester.lean).

### 6. Theorem 3.5 (Section 3.2, `main.tex:692–694`)

- **Compiled source statement**: States that for any two homogeneous polynomials $f, g \in Q(a, 0, 0)$ of the same total degree $n$, $\mathrm{Res}_{Q(a, 0, 0)}(f, g) = 0$.
- **Note**: At $n = 1$, $f = x$ and $g = y$ in $Q_{\mathbb{Z}}(0, 0, 0)$ have Sylvester matrix $I_2$ and $\mathrm{Res}_{Q_{\mathbb{Z}}(0, 0, 0)}(x, y) = 1 \ne 0$ (`erratum_sec_3_2_theorem_n_eq_one`). Vanishing requires $n \ge 2$.
- **Amended formalization**: `sylvesterResultant_eq_zero_a_zero_zero` in [`Papers/arxiv-2401.10023/Sylvester.lean`](Papers/arxiv_2401_10023/Sylvester.lean) under `2 ≤ n`.

### 7. Proposition 4.6 and Theorem 4.7 (Section 4, `main.tex:846–882`)

- **Compiled source statement**: Proposition 4.6 writes $\mathrm{Res}(f, g) = F_1(x) f + F_2(x) g$ with $F_1(x), F_2(x) \in R[x]$, and Theorem 4.7 constructs $F(s, t) = \mathrm{Res}(f - s, g - t)$ without specifying the coefficient ring over $R[x]$.
- **Note**:
  1. Expanding $|G|$ along its last column $(f, y f, \dots, y^{m - 1} f, g, y g, \dots, y^{n - 1} g)^\top$ yields left multipliers $\sum_{k = 0}^{m - 1} c_k(x) y^k \in Q(a, b, c)$ and $\sum_{j = 0}^{n - 1} d_j(x) y^j \in Q(a, b, c)$ rather than elements of $R[x]$.
  2. For $f = x, g = y$ in $Q_{\mathbb{Z}}(0, 1, 0) \cong \mathbb{Z}[x, y]$, $\mathrm{Res}(f - s, g - t) = x - s$, which involves $x$ nontrivially (`erratum_sec_4_bcResultant_non_scalar`; see also Section 5's closing remark in `main.tex:1052`).
- **Amended formalization**: `yResultant_eq_resLeftMult` in [`Papers/arxiv-2401.10023/DeterminantPoly.lean`](Papers/arxiv_2401_10023/DeterminantPoly.lean) and `burchnall_chaundy_resultant` / `burchnall_chaundy_exists_nonzero` over $R[x][s, t]$ in [`Papers/arxiv-2401.10023/BurchnallChaundy.lean`](Papers/arxiv_2401_10023/BurchnallChaundy.lean).

### 8. Remark Following Definition 4.8 (Section 4, `main.tex:886–893`)

- **Compiled source statement**: Definition 4.8 defines $\mathrm{sRes}_l(f, g) := |y^{m - l - 1} f, \dots, y f, f, y^{n - l - 1} g, \dots, y g, g|$ (with $\deg_y f = n$, $\deg_y g = m$), and the remark immediately following states that $\mathrm{sRes}_0(f, g)$ equals $\mathrm{Res}(f, g)$.
- **Note**: Definition 4.5 defines $\mathrm{Res}(f, g)$ using the ascending-order sequence $(f, y f, \dots, y^{m - 1} f, g, y g, \dots, y^{n - 1} g)$, whereas $\mathrm{sRes}_0(f, g)$ reverses both row blocks independently. Reversing blocks of lengths $m$ and $n$ introduces the permutation sign $(-1)^{m(m - 1)/2 + n(n - 1)/2}$, so $\mathrm{sRes}_0(f, g) = (-1)^{m(m - 1)/2 + n(n - 1)/2} \mathrm{Res}(f, g)$.
- **Amended formalization**: `blockRevPerm`, `sign_blockRevPerm`, and `subresultant_zero_eq` in [`Papers/arxiv-2401.10023/DeterminantPoly.lean`](Papers/arxiv_2401_10023/DeterminantPoly.lean) (and `bcSubresultant_zero_eq` in [`Papers/arxiv-2401.10023/BurchnallChaundy.lean`](Papers/arxiv_2401_10023/BurchnallChaundy.lean)).

### 9. Example 5.2 (Section 5, `main.tex:919–931`)

- **Compiled source statement**: For $f = y^2$ and $g = (x^2 + 1) y^2 + 1$ in $Q(a, 0, 0)$, states that $f g = g f$ and displays $\mathrm{Res}(f - s, g - t) = (s^2 + 2 s + t^2 - 2 s t - 2 t + s^2 x + s x - s t x + 1) y^3$ with a trailing factor of $y^3$ (and writes $x + 1$ instead of $x^2 + 1$ in row 3 of the matrix).
- **Note**: In $Q(a, 0, 0)$ over any nontrivial commutative ring (for instance $Q_{\mathbb{Z}}(0, 0, 0)$), $y^2 x^2 = a^2 x^4 \ne x^2 y^2$, so $f g = a^2 x^4 y^2 + y^4 + y^2 \ne (x^2 + 1) y^4 + y^2 = g f$ and $f, g$ do not commute; moreover, the $4 \times 4$ sequence matrix has $y$-degree columns $(y^3, y^2, y^1)$ in columns 1–3 and $(f - s, y(f - s), g - t, y(g - t))^\top$ in column 4, so the determinant polynomial has $y$-degree $0$: $\mathrm{Res}(f - s, g - t) = (1 - t + s)((x^2 + 1) s + 1 - t)$ (`erratum_sec_5_example_2_noncomm_and_deg`).
- **Amended formalization**: `bcResultant_y_sq_x_sq_add_one_y_sq_add_one` in [`Papers/arxiv-2401.10023/Examples.lean`](Papers/arxiv_2401_10023/Examples.lean).

### 10. Proposition 5.3 (Section 5, `main.tex:935–947`)

- **Compiled source statement**: For $f = p_0(x) + p_1(x) y$ and $g = q_0(x) + q_1(x) y$ in $Q(a, 0, 0)$, writes $\mathrm{Res}(f - s, g - t) = (p_1 t - q_1 s + p_0 q_1 - q_0 p_1) y$.
- **Note**: With the $2 \times 2$ matrix $\begin{pmatrix} p_1 & p_0 - s \\ q_1 & q_0 - t \end{pmatrix}$ in descending $y$-degree column order $(y^1, y^0)$, the determinant is $p_1(q_0 - t) - q_1(p_0 - s) = -(p_1 t - q_1 s + p_0 q_1 - q_0 p_1)$ with $y$-degree $0$ (no trailing $y$ factor). Verified at $f = 1 + y, g = y$ in $Q_{\mathbb{Z}}(0, 0, 0)$ in `erratum_sec_5_prop_5_3_sign_and_deg`.
- **Amended formalization**: `bcResultant_linear_a_zero_zero` and `bcResultant_linear_ne_zero_a_zero_zero` in [`Papers/arxiv-2401.10023/Examples.lean`](Papers/arxiv_2401_10023/Examples.lean).

### 11. Lemma 5.5 (Section 5, `main.tex:960–970`)

- **Compiled source statement**: States that for $f(x, y) = \sum_{i = 0}^n p_i(x) y^i$ of degree $m$ with respect to $y$ in $Q(a, 0, 0)$, if $x$ divides $p_n(x)$ then $y^m f(x, y)$ has $y$-degree strictly less than $m + n$.
- **Note**: The statement collides $m$ and $n$: the $y$-degree of $f$ is $n$ (matching the summation upper limit and leading coefficient $p_n(x)$), while $m$ is the exponent in $y^m f(x, y)$. Furthermore, the strict bound $\deg_y(y^m f) < m + n$ requires $1 \le m$, because at $m = 0$ one has $y^0 f = f$ of $y$-degree $n = 0 + n$.
- **Amended formalization**: `yDeg_y_pow_mul_lt_of_X_dvd` in [`Papers/arxiv-2401.10023/Examples.lean`](Papers/arxiv_2401_10023/Examples.lean), assuming `1 ≤ m` and `yDeg (hasPBWBasis_a_zero_zero R a) f = n`.

### 12. Theorem 5.6 (Section 5, `main.tex:972–974`)

- **Compiled source statement**: States that if $f(x, y) = \sum_{i = 0}^n p_i(x) y^i$ and $g(x, y) = \sum_{j = 0}^m q_j(x) y^j$ in $Q(a, 0, 0)$ satisfy $m > 1$ and $x$ divides both $p_n(x)$ and $q_m(x)$, then $\mathrm{Res}(f, g) = 0$.
- **Note**: The hypothesis $m > 1$ alone does not rule out $n = 1$: in $Q_{\mathbb{Z}}(0, 0, 0)$, $f = 1 + x y$ ($\deg_y f = 1$) and $g = x y^2 + y$ ($\deg_y g = 2$) both have leading $y$-coefficient $x$, yet $\mathrm{Res}(f, g) = -x \ne 0$ (`erratum_sec_5_theorem_n_eq_one`). Vanishing requires both $\deg_y f > 1$ and $\deg_y g > 1$.
- **Amended formalization**: `yResultant_eq_zero_of_X_dvd_leading_a_zero_zero` in [`Papers/arxiv-2401.10023/Examples.lean`](Papers/arxiv_2401_10023/Examples.lean) under `1 < yDeg hpbw f` and `1 < yDeg hpbw g`.

## Source & Attribution

- **Title**: *A first approach to the Burchnall-Chaundy theory for quadratic algebras having PBW bases*
- **Author(s)**: Arturo Niño, María Camila Ramírez, Armando Reyes
- **Copyright**: Copyright © 2024 Arturo Niño, María Camila Ramírez, Armando Reyes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10023 (`arXiv:2401.10023v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This formalization covers all definitions, algebraic constructions, structural theorems, and concrete examples in Sections 1–5 of `arXiv:2401.10023v1` over an arbitrary commutative base ring $R$ (specializing to nontrivial commutative rings or integral domains where linear independence or cancellation requires them), all under standard Lean axioms:

- **Quadratic skew algebras & PBW bases (Section 2)**: `QuadraticSkewAlgebra R a b c` is constructed as the quotient $R\langle x, y \rangle / \langle y x - a x^2 - b x y - c y^2 \rangle$ via `TauCeti.Algebra.RingQuot`, equipped with its universal property, companion matrix $M$, total-degree grading (`GradedAlgebra`), PBW basis predicate `HasPBWBasis`, PBW coordinate functionals $\gamma_{i, j}$, $R[x]$-normal form coefficients $\pi_j$, and $y$-degree `yDeg`.
- **PBW classification & non-PBW obstruction (Section 2)**: Explicit PBW bases are proved for $Q(0, b, 0)$ (identified with `TauCeti.QuantumPlane b`), $Q(a, 0, 0)$, $Q(0, 0, c)$, and $Q(a, -1, c)$ whenever $1 - a c \in R^\times$. Over $\mathbb{Z}$, $Q(1, -1, 1)$ is shown not to admit a PBW basis $\{x^m y^n\}$ because $y^2 x$ does not lie in the $R$-linear span of $\{x^m y^n\}$.
- **Homogeneous product formulas (Section 2.1)**: Complete PBW expansions are proved for products of homogeneous elements in $Q(a, -1, c)$ ($1 - a c \in R^\times$, separating all four index-parity blocks), $Q(a, 0, 0)$ (separating the $j = n$ boundary terms from $0 \le j < n$), and $Q(0, b, 0)$ (Propositions 2.1–2.4, Corollary 2.5, Proposition 2.6, and Corollary 2.7).
- **Sylvester matrices & resultants (Section 3)**: Sylvester linear maps, ordered PBW bases, Sylvester matrices, explicit resultants for $Q(a, 0, 0)$, $Q(0, b, 0)$, and $Q(a, -1, c)$, Examples 3.2–3.4, and identical vanishing of $\mathrm{Res}_{Q(a, 0, 0)}(f, g)$ for equal homogeneous degrees $n \ge 2$ in $Q(a, 0, 0)$ (Theorem 3.5).
- **Determinant polynomials, subresultants & Burchnall-Chaundy theory (Section 4)**: Matrix and sequence determinant polynomials $|M|$ and $|G|$ over $R[x]$ (Definitions 4.1 and 4.3), last-column cofactor expansions (Propositions 4.2 and 4.4), noncommutative $y$-resultants and subresultants $\mathrm{sRes}_l(f, g)$ (Definitions 4.5 and 4.8; Proposition 4.6), the central two-variable extension $Q_{R[s, t]}(a, b, c)$, vanishing of right evaluation $\mathrm{ev}_{(f, g)}(\mathrm{Res}(f - s, g - t)) = 0$ and $\mathrm{ev}_{(f, g)}(\mathrm{sRes}_l(f - s, g - t)) = 0$ for any commuting pair $(f, g)$, left-cancellation into $R[s, t]$, and unconditional existence of a nonzero bivariate annihilating polynomial in $R[x][s, t]$ for every commuting pair over any nontrivial commutative ring $R$ (Theorem 4.7).
- **Illustrative examples & degree-vanishing criteria (Section 5)**: Concrete Burchnall-Chaundy resultant and subresultant computations in $Q(a, 0, 0)$, $Q(0, b, 0)$, and $Q(a, -1, c)$ (Examples 5.1–5.2 and 5.7–5.8), exact resultant formula and linear annihilator for $y$-degree-$1$ elements in $Q(a, 0, 0)$ (Proposition 5.3), $y$-degree drop under $y^m$ (Lemma 5.5), and vanishing of $\mathrm{Res}(f, g)$ when $x$ divides the leading $y$-coefficients of $f, g \in Q(a, 0, 0)$ with $\deg_y f, \deg_y g > 1$ (Theorem 5.6).

## Module Map

| Source Section | Lean Module | Key Declarations |
|---|---|---|
| Section 2, Section 3.1 | [`Papers/arxiv-2401.10023/Basic.lean`](Papers/arxiv_2401_10023/Basic.lean) | `QuadraticSkewAlgebra`, `lift`, `companionMatrix`, `totalDegSubmodule`, `HasPBWBasis`, `gamma`, `xAlgHom`, `yCoeff`, `yDeg` |
| Section 2, Subsections 2.1.1–2.1.3 | [`Papers/arxiv-2401.10023/PBWBases.lean`](Papers/arxiv_2401_10023/PBWBases.lean) | `hasPBWBasis_zero_b_zero`, `quantumPlaneAlgEquiv`, `hasPBWBasis_a_zero_zero`, `hasPBWBasis_zero_zero_c`, `hasPBWBasis_a_negOne_c`, `not_hasPBWBasis_one_negOne_one` |
| Section 2.1 (Propositions 2.1–2.4, Corollary 2.5, Proposition 2.6, Corollary 2.7) | [`Papers/arxiv-2401.10023/Products.lean`](Papers/arxiv_2401_10023/Products.lean) | `y_pow_mul_x_pow_of_even`, `y_pow_mul_x_pow_of_odd`, `mul_homogeneous_even_a_negOne_c`, `mul_homogeneous_odd_a_negOne_c`, `mul_homogeneous_a_zero_zero`, `mul_homogeneous_zero_b_zero` |
| Section 3 (Definition 3.1, Examples 3.2–3.4, Theorem 3.5) | [`Papers/arxiv-2401.10023/Sylvester.lean`](Papers/arxiv_2401_10023/Sylvester.lean) | `sylvesterHom`, `sylvesterMatrix`, `sylvesterResultant`, `HasHomogCommonRightFactor`, `sylvesterResultant_eq_zero_a_zero_zero` |
| Section 4 (Definitions 4.1, 4.3, 4.5, 4.8; Propositions 4.2, 4.4, 4.6) | [`Papers/arxiv-2401.10023/DeterminantPoly.lean`](Papers/arxiv_2401_10023/DeterminantPoly.lean) | `detPoly`, `lastColDet`, `detPoly_eq_lastColDet`, `seqMatrix`, `seqDetPoly`, `yResultant`, `yResultant_eq_resLeftMult`, `subresultant`, `subresultant_zero_eq` |
| Sections 4–5 | [`Papers/arxiv-2401.10023/StExtension.lean`](Papers/arxiv_2401_10023/StExtension.lean) | `StPoly`, `stEmbed`, `hasPBWBasis_stPoly`, `evalBivar`, `evalSt`, `evalSt_mul_sub_varS`, `evalSt_mul_sub_varT` |
| Section 4 (Theorem 4.7), Section 5 | [`Papers/arxiv-2401.10023/BurchnallChaundy.lean`](Papers/arxiv_2401_10023/BurchnallChaundy.lean) | `bcResultant`, `burchnall_chaundy_resultant`, `bcSubresultant`, `burchnall_chaundy_subresultant`, `evalBivarXPoly`, `burchnall_chaundy_exists_nonzero_bounded`, `burchnall_chaundy_exists_nonzero` |
| Section 5 (Examples 5.1–5.2, Proposition 5.3, Lemma 5.5, Theorem 5.6, Examples 5.7–5.8) | [`Papers/arxiv-2401.10023/Examples.lean`](Papers/arxiv_2401_10023/Examples.lean) | `bcResultant_x_sq_y_sq_x_cube_add_x_y_sq`, `bcResultant_y_sq_x_sq_add_one_y_sq_add_one`, `bcResultant_linear_a_zero_zero`, `yDeg_y_pow_mul_lt_of_X_dvd`, `yResultant_eq_zero_of_X_dvd_leading_a_zero_zero`, `evalBivar_ex56_zero_b_zero`, `bcSubresultant_one_y_sq_x_sq_y_sq_add_x_sq_y`, `evalBivarXPoly_ex57_a_negOne_c` |
| Formalization Notes counterexamples | [`Papers/arxiv-2401.10023/Errata.lean`](Papers/arxiv_2401_10023/Errata.lean) | `erratum_prop_2_3_odd_odd_sign`, `erratum_prop_2_3_missing_mixed_parity`, `erratum_prop_2_4_cor_y_mul_y`, `erratum_sec_3_1_1_matrix_and_res`, `erratum_sec_3_2_example_one_res_zero`, `erratum_sec_3_2_example_three`, `erratum_sec_3_2_theorem_n_eq_one`, `erratum_sec_4_bcResultant_non_scalar`, `erratum_sec_5_example_2_noncomm_and_deg`, `erratum_sec_5_prop_5_3_sign_and_deg`, `erratum_sec_5_theorem_n_eq_one` |
