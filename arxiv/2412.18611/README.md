# Graph Theoretic Proofs for Some Results on Banded Inverses of $M$-Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. Pratihar and K. C. Sivakumar, *Graph theoretic proofs for some results on banded inverses of $M$-matrices* (`arXiv:2412.18611v1`).

## Source & Attribution

- **Title**: *Graph theoretic proofs for some results on banded inverses of $M$-matrices*
- **Author(s)**: S. Pratihar, K. C. Sivakumar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2412.18611 (`arXiv:2412.18611v1`); arXiv math.GM (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, theorem, remark, and numerical example in `main.tex` (`arXiv:2412.18611v1`) is formalized unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- All declarations reside inside `namespace Papers.arxiv_2412_18611` and build directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix and digraph abstractions (`Matrix.IsZMatrix`, `Matrix.IsMMatrix`, `Matrix.IsNonsingularMMatrix`, `Matrix.IsPMatrix`, `Matrix.IsTridiagonal`, `Matrix.IsBlockReducible`, `Matrix.principalMinor`, and `Digraph`).

## Module Map

- [`Papers/arxiv-2412.18611.lean`](Papers/arxiv_2412_18611/): top-level module importing all four components.
- [`DigraphExpansion.lean`](Papers/arxiv_2412_18611/DigraphExpansion.lean): associated directed graph $\mathcal{D}(A)$ (Definition 2.1), simple directed path length, edge-weight product, and complement vertex set (Notation 1), and the Maybee–Olesky–van den Driessche–Wiener cofactor and inverse expansion (Theorem 2.2).
- [`MMatrixDigraph.lean`](Papers/arxiv_2412_18611/MMatrixDigraph.lean): ascending-index submatrices $A[\alpha \mid \beta]$, the five-way characterization of nonsingular $M$-matrices among $Z$-matrices (Theorem 1.1), the graph-theoretic characterization of off-diagonal positivity in $A^{-1}$ (Theorem 2.3), and Examples 2.4–2.5 and Remark 2.
- [`Tridiagonal.lean`](Papers/arxiv_2412_18611/Tridiagonal.lean): consecutive sub- and superdiagonal zero-product conditions (3), inverse preservation (Lemma 3.1), block reducibility (Remark 3), the graph-theoretic characterization of tridiagonal $M$-matrices with tridiagonal inverses (Theorems 3.2 and 3.3), and Examples 3.4–3.5.
- [`Pentadiagonal.lean`](Papers/arxiv_2412_18611/Pentadiagonal.lean): pentadiagonal matrices, first-, second-, and third-order entry and $2 \times 2$ submatrix determinant conditions (4)–(9), the graph-theoretic necessity theorem for $M$-matrices with pentadiagonal inverses (Theorem 4.1), and $5 \times 5$ non-vacuity witnesses.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2412_18611` |
|:--- |:--- |
| Section 1 submatrices $A[\alpha \mid \beta]$, $A[\alpha]$, $A(\alpha)$ | `submatrixAsc`, `principalMinor_eq_det_submatrixAsc`, `principalMinor_compl_eq_det_submatrixAsc` |
| Theorem 1.1 | `zMatrix_nonsingularMMatrix_tfae` |
| Section 1 diagonal & row-sum remarks | `nonsingularMMatrix_diag_pos`, `isNonsingularMMatrix_of_rowSum_pos` |
| Definition 2.1 | `matrixDigraph` |
| Notation 1 ($l(p)$, $A[p]$, $V(p)$, paths) | `pathLength`, `pathWeight`, `pathCompl`, `directedPathsFinset` |
| Theorem 2.2 | `adjugate_diag_eq_principalMinor_compl`, `inv_diag_eq_principalMinor_compl_div_det`, `adjugate_offDiag_eq_sum_directedPaths`, `inv_offDiag_eq_sum_directedPaths` |
| Theorem 2.3 | `inv_offDiag_pos_iff_exists_path`, `inv_offDiag_eq_zero_iff_not_exists_path` |
| Example 2.4 & Remark 2 | `ex24Matrix`, `not_isZMatrix_ex24Matrix`, `isPMatrix_ex24Matrix`, `ex24Matrix_inv`, `ex24Matrix_path_and_zero_inv`, `exists_isPMatrix_path_not_inv_pos` |
| Example 2.5 | `ex25Matrix`, `isNonsingularMMatrix_ex25Matrix`, `ex25Matrix_inv`, `ex25Matrix_no_cycle_and_diag_inv_pos` |
| Condition (3) | `SatisfiesTridiagCond`, `satisfiesTridiagCond_iff_mul_eq_zero` |
| Lemma 3.1 | `tridiagonal_inv_eq_zero_of_adj_eq_zero`, `SatisfiesTridiagCond.inv` |
| Remark 3 (reducibility) | `IsTridiagonal.isBlockReducible_of_satisfiesTridiagCond` |
| Theorem 3.2 | `nonsingularMMatrix_inv_isTridiagonal_iff` |
| Theorem 3.3 | `nonsingularMMatrix_tridiagonal_tfae` |
| Example 3.4 | `ex34Matrix`, `ex34InvMatrix`, `ex34Matrix_inv`, `isNonsingularMMatrix_ex34NumMatrix`, `ex34NumMatrix_inv_isTridiagonal` |
| Example 3.5 | `ex35Matrix`, `ex35InvMatrix`, `not_satisfiesTridiagCond_ex35Matrix`, `ex35Matrix_inv`, `not_isTridiagonal_ex35Matrix_inv`, `isNonsingularMMatrix_ex35NumMatrix`, `not_isTridiagonal_ex35NumMatrix_inv` |
| Conditions (4)–(9) | `IsPentadiagonal`, `SatisfiesFirstOrderPentadiag`, `SatisfiesSecondOrderPentadiag`, `SatisfiesThirdOrderPentadiag`, `SatisfiesPentadiagCond` |
| Theorem 4.1 | `nonsingularMMatrix_pentadiagonal_and_cond_of_inv_isPentadiagonal`, `not_inv_isPentadiagonal_of_not_satisfiesPentadiagCond` |
