# Product of Rectangular Toeplitz (Hankel) Matrices (`arXiv:2403.10062v1`)

Lean 4 formalization of Said Bensliman, Ameur Yagoub, and Kamel Toumache, *"Product of rectangular Toeplitz (Hankel) matrices"* (`arXiv:2403.10062v1`), characterizing when the product of two rectangular complex asymmetric Toeplitz (or Hankel) matrices is again an asymmetric Toeplitz (or Hankel) matrix, and characterizing isometric rectangular asymmetric Toeplitz and Hankel matrices via displacement operators.

## Formalization Notes

The following statement-level discrepancy was identified in the compiled LaTeX source `main.tex` (`arXiv:2403.10062v1`, Said Bensliman, Ameur Yagoub, and Kamel Toumache, *"Product of rectangular Toeplitz (Hankel) matrices"*):

### 1. Omitted $\lambda \in \{0, \infty\}$ Boundary Cases in the Statement of Theorem 3.4

- **Source location**: `main.tex`, Theorem 3.4 (lines 531–558; see also the related $\lambda \in \widehat{\mathbb{C}}$ division formulas in Theorems 3.5 and 3.6, lines 607 and 647).
- **Note**: For nonzero $A \in \mathcal{T}(n, m)$ and $B \in \mathcal{T}(m, l)$ with $m < \min(n, l)$, Theorem 3.4 states that $AB \in \mathcal{T}(n, l)$ if and only if $A$ and $B$ have the periodic block representations (3.4) and (3.5), which involve $1/\lambda$ and $1/\lambda^{k'}$ and therefore require $\lambda \in \mathbb{C}^{\times}$. In the proof (lines 568–591), however, Lemma 2.5 yields the rank-one conditions $a = \lambda(\hat{\alpha}_{(m, n)} + a_0 e_m)$ and $\hat{b}_{(m, l)} + \overline{b}_0 \zeta_m = \overline{\lambda}\beta$ for $\lambda \in \widehat{\mathbb{C}} = \mathbb{C} \cup \{\infty\}$, which also admit the two boundary solutions:
  - $\lambda = 0$ (equation (3.6)): $a = 0$ and $\hat{b}_{(m, l)} + \overline{b}_0 \zeta_m = 0$;
  - $\lambda = \infty$ (equation (3.7)): $\hat{\alpha}_{(m, n)} + a_0 e_m = 0$ and $\beta = 0$.
- **Lean counterexample**: `Papers.arxiv_2403_10062.theorem_3_3_source_counterexample` (`Papers/arxiv_2403_10062/Product.lean`) takes $n = 2$, $m = 1$, $l = 2$ ($m < \min(n, l)$) and
  $$A = I_{2 \times 1} = \begin{bmatrix} 1 \\ 0 \end{bmatrix} \in \mathcal{T}(2, 1) \setminus \{0\}, \qquad B = \begin{bmatrix} 0 & 1 \end{bmatrix} \in \mathcal{T}(1, 2) \setminus \{0\}.$$
  Their product $AB = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ lies in $\mathcal{T}(2, 2)$ (realizing the $\lambda = 0$ branch), whereas no $c \in \mathbb{C}^{\times}$ satisfies the periodic block recurrences (3.4)–(3.5) since $A_{1, 0} = 0 \ne c = c A_{0, 0}$.
- **Amended formalization**: `Papers.arxiv_2403_10062.product_isAsymToeplitz_of_lt_min` (`Papers/arxiv_2403_10062/Product.lean`) formalizes the full $\widehat{\mathbb{C}}$ (`Option ℂ`) equivalence, and `Papers.arxiv_2403_10062.eq_periodic_block_forms_of_lt_min` proves equivalence with the periodic block representations (3.4)–(3.5) whenever $\lambda = \text{some } c$ with $c \ne 0$.

## Source & Attribution

- **Title**: *Product of rectangular Toeplitz (Hankel) matrices*
- **Author(s)**: Said Bensliman, Ameur Yagoub, Kamel Toumache
- **Copyright**: Copyright © 2024 Said Bensliman, Ameur Yagoub, Kamel Toumache (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.10062 (`arXiv:2403.10062v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in Sections 2–4 of `arXiv:2403.10062v1` over `Matrix (Fin n) (Fin m) ℂ` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In Section 3, Theorem 3.4 is formalized over the one-point compactification $\widehat{\mathbb{C}} = \mathbb{C} \cup \{\infty\}$ (`Option ℂ`) so that the $\lambda = 0$ and $\lambda = \infty$ boundary cases proved in the paper are included alongside the nonzero periodic block forms (see `## Formalization Notes`).

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_10062/Defs.lean` | Section 2, Section 4 setup | `stdBasis`, `rectEye`, `rectExchange`, `lowerShift`, `exchangeMat`, `displacement`, `rankOne`, `IsAsymToeplitz`, `IsAsymHankel`, `asymToeplitz0`, `asymToeplitz`, `asymHankel0`, `asymHankel`, `hatVec`, `sharpVec`, `vecNormSq`, `IsIsometricMatrix` |
| `Papers/arxiv_2403_10062/Displacement.lean` | Section 2 & Section 3 (Lemma 3.1) | `eq_sum_lowerShift_pow_displacement` (Lemma 2.1), `isAsymToeplitz_iff_displacement` (Lemma 2.2), Lemma 2.4 `(1)`–`(7)`, `rankOne_eq_rankOne_iff`, `rankOne_eq_rankOne_iff_extended` (Lemma 2.5), `displacement_mul` (Lemma 2.6), `displacement_rectEye_mul_asymToeplitz0_of_le`/`_of_lt`, `displacement_asymToeplitz0_mul_rectEye_of_le`/`_of_lt`, `displacement_rectEye_mul_rectEye_of_lt_min` (Lemma 3.1) |
| `Papers/arxiv_2403_10062/Product.lean` | Section 3 | `product_isAsymToeplitz_of_max_le` & `eq_explicit_forms_of_max_le` (Theorem 3.2), `example_3_2_isAsymToeplitz` (Example 3.3), `product_isAsymToeplitz_of_lt_min`, `eq_periodic_block_forms_of_lt_min`, & `theorem_3_3_source_counterexample` (Theorem 3.4, repaired), `product_isAsymToeplitz_of_le_lt` (Theorem 3.5), `product_isAsymToeplitz_of_lt_le` (Theorem 3.6), `hankel_mul_hankel_isAsymToeplitz_iff` (Corollary 3.7), `hankel_mul_toeplitz_isAsymHankel_iff` (Corollary 3.8) |
| `Papers/arxiv_2403_10062/Isometry.lean` | Section 4 | `displacement_conjTranspose_mul_sub_one_of_le`/`_of_lt` (Lemma 4.1), `isAsymToeplitz_isIsometricMatrix_iff_of_le` (Theorem 4.2), `isAsymToeplitz_isIsometricMatrix_iff_of_lt` (Theorem 4.3), `isIsometricMatrix_normSq_eq_one` (Remark 4.4), `example_4_5_isAsymToeplitz_and_isometric` (Example 4.5), `isIsometricMatrix_hankel_iff` (Corollary 4.6) |
| `Papers/arxiv_2403_10062.lean` | Sections 2–4 | Public barrel re-exporting `Defs`, `Displacement`, `Product`, and `Isometry` |
