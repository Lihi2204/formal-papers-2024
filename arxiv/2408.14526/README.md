# Tony C. Dorlas — *A Determinantal Identity* (`arXiv:2408.14526v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record three literal print typos verified in the compiled LaTeX source of Tony C. Dorlas, *A Determinantal Identity* (`main.tex`, `arXiv:2408.14526v1`, submitted `2024-08-26`). Each item gives the exact source location, the mathematical discrepancy relative to the surrounding proof, a compiling Lean counterexample on non-degenerate parameters, and the amended theorem in this formalization.

---

### 1. Row-2 last-column factor in the step-sum matrix (Eq. (6))

- **Source location**: `main.tex`, line 110 (`arXiv:2408.14526v1`).
- **Note**: In row 2 of the matrix on the left-hand side of Eq. (6), the last column prints `a_2^{x_n}(a_1 - 1)` instead of `a_2^{x_n}(a_2 - 1)` (cf. Eq. (5) in the preceding display and Eq. (7) in the extended sum, both of which print `a_2^{x_n}(a_2 - 1)`).
- **Lean counterexample**: `Papers.arxiv_2408_14526.erratum_firstsum_row1_col_last_counterexample` (`Papers/arxiv_2408_14526/MainTheorem.lean`) takes `n = 3`, `N = 3`, and `a = ![2, 3, 5] : Fin 3 → ℚ` (satisfying `a k ≠ 1` and `a i * a j ≠ 1` for `i ≠ j`) and proves that replacing entry `(1, 2)` of `stepSumMatrix a x` with `a 1 ^ x 1 * (a 0 - 1)` violates equality with the right-hand side.
- **Amended formalization**: `Papers.arxiv_2408_14526.pairProd_mul_sum_strictMono_det_stepSumMatrix` and `Papers.arxiv_2408_14526.sum_strictMono_det_stepSumMatrix_field` (`Papers/arxiv_2408_14526/MainTheorem.lean`), using `stepSumMatrix` with entry `a i ^ x (n - 2) * (a i - 1)` in row `i` and last column `n - 1`.

---

### 2. Partition index upper bound in the ordered-partition expansion (Eqs. (17), (19), and (20))

- **Source location**: `main.tex`, lines 224 and 229 (`arXiv:2408.14526v1`).
- **Note**: In Eqs. (17) and (19) (leading into Eq. (20)), the partition decomposition over $\Pi(I)$ prints `(I_m)_{m=0}^k \in \Pi(I)` and `\prod_{m=1}^k` with upper index `k = |I|` instead of `n - k = |I^c|`. As noted on lines 221–222 (`n_r ≤ n - k`, `\sum_{m=0}^{n-k} k_m = k`) and illustrated in Example 1 on line 266 (`A_{0,2,4}` for `k = 3, n = 7`, which assigns exponent `4 > k` to an index in `I`), the parts `I_m` and exponent products must range up to `n - k`.
- **Lean counterexample**: `Papers.arxiv_2408_14526.erratum_Kprod_upper_bound_counterexample` (`Papers/arxiv_2408_14526/MainTheorem.lean`) sets `n = 7`, `k = 3`, `p = 12`, `I = {0, 1, 2}`, and `a = ![2, 3, 5, 7, 11, 13, 17] : Fin 7 → ℤ`: using upper bound `k = 3` yields `0` on the right-hand side whereas the left-hand side `∑ K ∈ (I ×ˢ Iᶜ).powersetCard 12, ...` is nonzero, and `orderedPartitionPoly a I 3 ![0, 2, 4] = 0 ≠ orderedPartitionPoly a I 4 ![0, 2, 4]`.
- **Amended formalization**: `Papers.arxiv_2408_14526.sum_powersetCard_prod_eq_sum_orderedPartitionPoly` (`Papers/arxiv_2408_14526/TableauMatrix.lean`) uses `orderedPartitionPoly a I (n - k) u` (bound `n - k`).

---

### 3. Summation in place of product in the last row of Lemma 2.4 (Eq. (50))

- **Source location**: `main.tex`, line 644 (`arXiv:2408.14526v1`).
- **Note**: In row `n` of the matrix on the left-hand side of Lemma 2.4 (Eq. (50)), the final entry prints `(a_n - 1) \sum_{j=1}^{n-1} (a_j a_n - 1)` instead of the product `(a_n - 1) \prod_{j=1}^{n-1} (a_j a_n - 1)` used in rows `1, ..., n-1`, in the proof (line 652), and in the Section 1 application (line 150).
- **Lean counterexample**: `Papers.arxiv_2408_14526.erratum_L4_last_row_sum_counterexample` (`Papers/arxiv_2408_14526/MainTheorem.lean`) evaluates the literal matrix at `n = 3` and `a = ![2, 3, 5] : Fin 3 → ℤ`, proving that its determinant disagrees with `(∏ i : Fin 3, a i - 1) * subsetVandermonde a Finset.univ` (`-238 ≠ 174`).
- **Amended formalization**: `Papers.arxiv_2408_14526.det_vandermondeLastCol_sub_one_mul_prod` (`Papers/arxiv_2408_14526/Section2.lean`) uses `(a i - 1) * ∏ j ∈ Finset.univ.erase i, (a i * a j - 1)` uniformly across all rows `i : Fin n`.

## Source & Attribution

- **Title**: *A Determinantal Identity*
- **Author(s)**: Tony C. Dorlas
- **Copyright**: Copyright © 2024 Tony C. Dorlas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14526 (`arXiv:2408.14526v1`, submitted 2024-08-26); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the entire mathematical content of Tony C. Dorlas's *A Determinantal Identity* (`main.tex`, `arXiv:2408.14526v1`), covering Theorem 1, all intermediate Section 1 identities, the tableau/Kostka transition identities, the alternating zero-sum theorem, and all Section 2 determinantal lemmas and corollaries, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Generality & nondegeneracy assumptions**: The cleared-denominator polynomial identity `sum_det_powMatrix_mul_denom_eq` and the zero-sum identity `sum_nu_pairProd_subsetVandermonde_eq_zero` hold over any commutative ring `R` and for all `n, N : ℕ` (with `1 ≤ n` for the zero-sum identity). For divided-form statements (`sum_det_powMatrix_eq_field`, `sum_det_powMatrix_eq_complex`, and `sum_nonempty_nu_subsetGamma_eq`), the formalization explicitly records the standard nondegeneracy hypotheses `a k ≠ 1` and `a i * a j ≠ 1` for `i ≠ j` required so that denominators `a_k - 1` and `a_i a_j - 1` are nonzero.
- **Diagrams**: The two `picture` grid diagrams in Section 1 (`main.tex`, lines 246–254 and 297–308) illustrate Young-diagram transposition (`phiSeq`) and Pieri/dual-Cauchy row-addition on bead tableaux; their combinatorial content is formalized directly via `YoungDiagram` and `BoxSeq`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2408_14526.lean`](Papers/arxiv_2408_14526/) | Top-level umbrella module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2408_14526/Defs.lean) | Core definitions (`nu`, `nuSkip`, `pairProd`, `subsetVandermondePow`, `subsetVandermonde`, `subsetGamma`, `powMatrix`, `stepSumMatrix`, `vandermondeLastCol`, `vandermondeFirstCol`, `colPowFirstCol`, `esymmTotal`, `esymmExcept`, `boxSeqs`, `tildeSeq`, `phiSeq`, `psiSeq`, `orderedPartitionPoly`) and APIs |
| [`Section2.lean`](Papers/arxiv_2408_14526/Section2.lean) | Section 2 determinantal vanishing, signed Vandermonde, product-last-column, and first-column elementary-symmetric step lemmas and corollaries |
| [`TableauMatrix.lean`](Papers/arxiv_2408_14526/TableauMatrix.lean) | Ordered-partition decomposition, `BoxSeq` and Young diagram bijection, upper unitriangular Kostka transition matrix `kostkaMatrix`, and Section 1 transition formulas |
| [`ZeroSum.lean`](Papers/arxiv_2408_14526/ZeroSum.lean) | Product expansion over `I ×ˢ Iᶜ`, Laplace reduction, palindromic tableau cancellation, binomial counting, and the Section 1 zero-sum and `subsetGamma` complement identities |
| [`MainTheorem.lean`](Papers/arxiv_2408_14526/MainTheorem.lean) | Telescoping reduction, `n = 2` base case, field induction, polynomial transfer over `FractionRing (MvPolynomial (Fin n) ℤ)`, Theorem 1 (`sum_det_powMatrix_eq_complex`), non-vacuity witness, and compiling formalization notes counterexamples |

## Source-to-Lean Correspondence

| Compiled Source (`main.tex`) | Lean Declaration(s) (in `Papers.arxiv_2408_14526`) |
|:--- |:--- |
| Theorem 1, Eq. (1) | `sum_det_powMatrix_mul_denom_eq`, `sum_det_powMatrix_eq_field`, `sum_det_powMatrix_eq_complex` |
| First-index telescoping, Eq. (5) | `prod_sub_one_mul_sum_powMatrix_eq_sum_stepSumMatrix` |
| Base case `n = 2` (Section 1) | `pairProd_mul_sum_monotone_det_stepSumMatrix_two` |
| Step-sum identities, Eqs. (6)–(7) | `pairProd_mul_sum_strictMono_det_stepSumMatrix`, `pairProd_mul_sum_monotone_det_stepSumMatrix`, `sum_strictMono_det_stepSumMatrix_field` |
| Complement `subsetGamma` identity, Eq. (13) | `sum_nonempty_nu_subsetGamma_eq` |
| Zero-sum identity, Eq. (14) | `sum_nu_pairProd_subsetVandermonde_eq_zero` |
| Product expansion, Eq. (16) | `prod_prod_sub_one_eq_sum_powersetCard` |
| Ordered-partition decomposition, Eqs. (17)–(20) | `sum_powersetCard_prod_eq_sum_orderedPartitionPoly` |
| Lemma 1.1, Eqs. (26)–(28) | `prod_esymmOn_mul_subsetVandermonde`, `orderedPartitionPoly_mul_subsetVandermonde`, `sum_kostkaMatrix_mul_orderedPartitionPoly_mul_subsetVandermonde` |
| Reduced expression, Eq. (43) | `sum_nu_pairProd_subsetVandermonde_eq_reducedExpr` |
| Lemma 2.1, Eq. (47) | `det_vandermondeLastCol_esymmExcept_eq_zero_of_add_le` |
| Lemma 2.2, Eq. (48) | `det_vandermondeLastCol_esymmExcept_eq_zero_of_le_add` |
| Lemma 2.3, Eq. (49) | `det_vandermondeLastCol_esymmExcept_eq_neg_one_pow` |
| Lemma 2.4, Eq. (50) | `det_vandermondeLastCol_sub_one_mul_prod` |
| Lemma 2.5, Eq. (51) & Corollary 2.1, Eq. (52) | `det_vandermondeFirstCol_esymmExcept`, `esymmTotal_mul_subsetVandermonde` |
| Lemma 2.6, Eq. (53) & Corollary 2.2, Eq. (54) | `det_colPowFirstCol_esymmExcept`, `esymmTotal_mul_powMatrix`, `esymmTotal_mul_powMatrix_cons_zero` |

## Non-Vacuity Witnesses

The formalization includes concrete verified witnesses showing that all nondegeneracy and order conditions are jointly inhabited on nontrivial inputs:

- `sum_det_powMatrix_complex_three_four_witness`: verifies `a k ≠ 1`, `a i * a j ≠ 1` (`i ≠ j`), Theorem 1 equality, and nonvanishing of the determinant sum for `n = 3`, `N = 4`, and `a = ![2, 3, 5] : Fin 3 → ℂ`.
- `exists_boxSeq_three_four_six_witness`: exhibits `(1, 2, 3) < (0, 2, 4)` in `BoxSeq 3 4 6` with lower-triangular vanishing (`kostkaMatrix 3 4 6 v u = 0`) and diagonal entry `1` in `kostkaMatrix 3 4 6`.
- `card_filter_palindromic_boxSeqs_four_two`, `sum_nu_pairProd_subsetVandermonde_three_witness`, and `sum_nonempty_nu_subsetGamma_three_witness`: concrete evaluations for the palindromic count, zero-sum identity, and `subsetGamma` identity.
