# Inverse $Z$-matrices with the bi-diagonal south-west structure (`arXiv:2412.00003`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Samapti Pratihar and K. C. Sivakumar's preprint *Inverse $Z$-matrices with the bi-diagonal south-west structure*, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing main.tex (*Inverse $Z$-matrices with the bi-diagonal south-west structure*, Samapti Pratihar and K. C. Sivakumar, `arXiv:2412.00003`, `arXiv math.RA (2024)`). Routine standing hypotheses (such as explicit matrix-order requirements `1 ≤ n`, `2 ≤ n`, or `3 ≤ n`, and explicit invertibility where $A^{-1}$ appears) are formalized cleanly in theorem signatures and are not listed as discrepancies.

### 1. Omitted Nonsingularity Assumption in Theorem 1.5 (Chen's $F_0$-Matrix Characterization)

- **Source location**: `main.tex` (`arXiv:2412.00003`), Section 1.1, Theorem 1.5 (lines 148–153, citing Y. Chen, *Notes on $F_0$-matrices*, Linear Algebra Appl. 142 (1990), Theorem 2.4).
- **Note**: Under the definition in `main.tex` (lines 143–145), a matrix $A \in \mathbf{M}_n(\mathbb{R})$ with $n \ge 3$ is an $F_0$-matrix if $A = t I - B$ for some $B \ge 0$ with $\rho_{n-2}(B) \le t < \rho_{n-1}(B)$ (equivalently, $A$ is a $Z$-matrix whose principal submatrices of order at most $n - 2$ are $M$-matrices and at least one principal submatrix of order $n - 1$ is an $N_0$-matrix). Theorem 1.5 states for any $Z$-matrix $A$:
  > *$A$ is an $F_0$-matrix if and only if (1) $\det(A) < 0$; (2) all principal minors of $A^{-1}$ of order at least two are nonpositive; (3) at least one diagonal entry of $A^{-1}$ is positive.*

  As stated without a nonsingularity assumption on $A$, the forward implication does not hold: an $F_0$-matrix satisfies $\det(A) \le 0$ (`IsF0Matrix.det_nonpos`), and singular $F_0$-matrices exist with $\det(A) = 0$, violating condition `(1) det(A) < 0`. (In Chen (1990), Theorem 2.4 is stated for *nonsingular* $F_0$-matrices.)
- **Lean counterexample**: Formalized in [ZSurveyNAndF0.lean](Papers/arxiv_2412_00003/ZSurveyNAndF0.lean) as `Papers.arxiv_2412_00003.singularF0Counterexample`:
  $$A = \begin{pmatrix} 1 & -2 & 0 \\ -2 & 1 & 0 \\ 0 & 0 & 0 \end{pmatrix} \in \mathbf{M}_3(\mathbb{R}).$$
  Here $A$ is a $3 \times 3$ $Z$-matrix, every $1 \times 1$ principal submatrix ($[1], [1], [0]$) is an $M$-matrix, and the $2 \times 2$ leading principal submatrix $\begin{pmatrix} 1 & -2 \\ -2 & 1 \end{pmatrix}$ is an $N$-matrix (hence an $N_0$-matrix). Thus `IsF0Matrix singularF0Counterexample` holds (`singularF0Counterexample_isF0Matrix`), while `singularF0Counterexample.det = 0` (`singularF0Counterexample_det_eq_zero`), giving a counterexample to `(1) det(A) < 0`.
- **Amended Lean statements**: Formalized in [ZSurveyNAndF0.lean](Papers/arxiv_2412_00003/ZSurveyNAndF0.lean) with explicit `IsUnit A` (and the paper's `3 ≤ n` order bound):
  - `Papers.arxiv_2412_00003.isF0Matrix_and_isUnit_iff`: characterizes `IsF0Matrix A ∧ IsUnit A` via `A.det < 0`, $M$-matrix principal submatrices of order $\le n - 2$, and $(n - 1)$-order $M$-/$N_0$-submatrices.
  - `Papers.arxiv_2412_00003.isF0Matrix_and_isUnit_iff_inv_minors`: characterizes `IsF0Matrix A ∧ IsUnit A` via `(1) A.det < 0`, `(2)` nonpositive principal minors of $A^{-1}$ of order $\ge 2$, and `(3)` at least one positive diagonal entry of $A^{-1}$.

## Source & Attribution

- **Title**: *Inverse $Z$-matrices with the bi-diagonal south-west structure*
- **Author(s)**: Samapti Pratihar, K. C. Sivakumar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2412.00003 (`arXiv:2412.00003v1`); arXiv math.RA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Notes

All compiled definitions, theorems, lemmas, corollaries, examples, remarks, and the $4 \times 4$ looped-cycle digraph figure in main.tex (`arXiv:2412.00003`, lines 53–706) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two mathematical points are surfaced explicitly in the formalization:

1. **Statement discrepancy in Chen's $F_0$-matrix characterization (`main.tex`, lines 148–153)**: the stated equivalence omits the nonsingularity hypothesis (`IsUnit A`) on $A$. Under the paper's definition ($n \ge 3$, $\rho_{n-2}(B) \le t < \rho_{n-1}(B)$), singular $F_0$-matrices exist—witnessed by `singularF0Counterexample` in `Matrix (Fin 3) (Fin 3) ℝ`—for which $\det A = 0$ violates `(1) det(A) < 0`. The formalization provides both the explicit counterexample and the repaired equivalences `isF0Matrix_and_isUnit_iff` and `isF0Matrix_and_isUnit_iff_inv_minors` with explicit `IsUnit A` (see `## Formalization Notes`).
2. **Explicit matrix-order bounds**: standard positive-order hypotheses for $\mathbf{M}_n(\mathbb{R})$ are stated explicitly wherever mathematically needed:
   - `1 ≤ n` or `[Nonempty ι]` for irreducible $M$-matrices, type-$D$ determinant and inverse formulas, Nabben's $L_s$ classification, and the columns of the cyclic permutation matrix $Z$;
   - `2 ≤ n` for $N$- and $N_0$-matrices, `det_eq_of_isInverseCyclic` (which involves `d^{n-2}` and `(d-c)^{n-1}`), `mul_cyclicInvMatrix_eq_one`, Theorems 1.9, 1.10, 3.1(1), and 3.6 (when $n = 1$, the cyclic product coincides with the diagonal product so `d - c = 0`);
   - `3 ≤ n` for $F_0$-matrices and penultimate-parameter type-$D$ refinements.

## Module Map

| Module | Source Coverage (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2412_00003.lean](Papers/arxiv_2412_00003/) | Root module (`arXiv:2412.00003`) | Re-exports all eight modules under `namespace Papers.arxiv_2412_00003` |
| [ZSurvey.lean](Papers/arxiv_2412_00003/ZSurvey.lean) | Section 1.1 (lines 95–145): signs, digraph irreducibility, $L_s$, $M$-matrix criteria (Theorems 1.2–1.3) | `IsEntrywisePos`, `IsEntrywiseNeg`, `nonzeroDigraph`, `IsStronglyConnectedMatrix`, `isStronglyConnectedMatrix_inv_iff_of_isUnit`, `maxPrincipalPerronRoot`, `InLClass`, `IsInverseZMatrix`, `IsInverseMMatrix`, `IsNMatrix`, `IsN0Matrix`, `IsF0Matrix`, `tfae_isNonsingularMMatrix`, `isNonsingularMMatrix_and_isStronglyConnected_iff` |
| [ZSurveyNAndF0.lean](Papers/arxiv_2412_00003/ZSurveyNAndF0.lean) | Section 1.1 (lines 135–155): Fan/Johnson $N$-/$N_0$-theorems (Theorem 1.4), Chen $F_0$-theorem (Theorem 1.5, repaired) | `isNMatrix_iff_isZMatrix_neg_det_and_proper_isNonsingularMMatrix`, `isN0Matrix_iff_isZMatrix_neg_det_and_proper_isMMatrix`, `isNMatrix_iff_isUnit_and_inv_isEntrywiseNeg`, `isN0Matrix_iff_isUnit_and_inv_nonpos_and_isStronglyConnected`, `isF0Matrix_iff_proper_mmatrix_and_sub_n0`, `isF0Matrix_and_isUnit_iff`, `isF0Matrix_and_isUnit_iff_inv_minors`, `singularF0Counterexample` |
| [TypeD.lean](Papers/arxiv_2412_00003/TypeD.lean) | Section 1.1 (lines 156–204): type-$D$ matrices, tridiagonal inverses, Nabben's $L_s$ classification (Theorems 1.6–1.8) | `typeDMatrix`, `IsTypeDMatrix`, `typeDMatrix_succ_fromBlocks`, `det_typeDMatrix`, `typeDInvMatrix`, `inv_typeDMatrix_eq`, `inv_principalMinor_eq_compl`, `inLClass_iff_principalSubmatrix_isMMatrix`, `typeDMatrix_inv_inLClass`, `typeDMatrix_isInverseMMatrix`, `typeDMatrix_isInverseN0Matrix`, `typeDMatrix_inv_isF0Matrix_of_neg_pos`, `typeDMatrix_inv_isNMatrix_of_last_neg`, `typeDMatrix_inv_isN0Matrix_not_isNMatrix_of_last_zero`, `typeDMatrix_inv_isF0Matrix_of_penultimate_zero` |
| [InverseCyclic.lean](Papers/arxiv_2412_00003/InverseCyclic.lean) | Section 2 (lines 244–302, 540–542): inverse cyclic matrices, eqs. (2.1)–(2.2), (2.8)–(2.10), Example 2.2, Theorem 2.3 | `IsInverseCyclic`, `isInverseCyclic_iff_minor_sub`, `isInverseCyclic_iff_pairMinor`, `isInverseCyclic_iff_path_products`, `diagProd`, `cyclicProd`, `example22Matrix`, `det_eq_of_isInverseCyclic`, `IsInverseCyclic.isUnit_iff`, `IsInverseCyclic.submatrix_of_strictMono` |
| [DigraphBdsw.lean](Papers/arxiv_2412_00003/DigraphBdsw.lean) | Section 1.1 & Section 2 (lines 99–112, 304–350): full matrices, bdsw structure (Def 2.4, Remark 2.5, Fig. 1), unipathicity | `IsFullMatrix`, `matrixDigraph`, `loopedCycleDigraph`, `loopedCycleDigraph_four_arcSet`, `IsBdsw`, `IsBdsw.proper_principal_submatrix_structure`, `IsBdsw.principalMinor_eq_prod_diag`, `IsBdsw.isUnit_proper_principal_submatrix`, `IsUnipathicDigraph`, `IsUnipathicMatrix`, `IsBdsw.isUnipathicMatrix`, `IsBdsw.isStronglyConnected` |
| [DigraphInverse.lean](Papers/arxiv_2412_00003/DigraphInverse.lean) | Section 2 (lines 352–403): Maybee inverse formula (Theorem 2.6, Corollary 2.7), Lemma 2.8, Remark 2.9, Karlin minor formula (Lemma 2.10) | `pathWeight`, `pathEdgeLength`, `pathCompl`, `directedPathsFinset`, `inv_apply_self_eq_principalMinor_div_det`, `inv_apply_ne_eq_sum_directedPaths`, `IsUnipathicMatrix.inv_apply_ne_eq`, `IsBdsw.isFullMatrix_inv`, `remark29Matrix`, `det_submatrix_inv_eq`, `det_submatrix_eq_inv_compl` |
| [CyclicBdswEquiv.lean](Papers/arxiv_2412_00003/CyclicBdswEquiv.lean) | Section 2 (lines 405–542): explicit inverse eq. (2.4), Theorem 2.11, Example 2.12, Remark 2.13 | `cyclicInvMatrix`, `mul_cyclicInvMatrix_eq_one`, `inv_eq_cyclicInvMatrix`, `det_eq_zero_of_row_support_card_lt`, `isFullMatrix_and_isInverseCyclic_iff_isBdsw_inv`, `example212MatrixA`, `example212MatrixC`, `IsInverseCyclic.self_mul_inv_self_eq` |
| [InverseZBDSW.lean](Papers/arxiv_2412_00003/InverseZBDSW.lean) | Sections 1.2 & 3 (lines 209–235, 544–668): Theorems 1.9, 1.10, 3.1, 3.6; Examples 3.2–3.4; Remark 3.5 | `isInverseMMatrix_and_isBdsw_inv_iff`, `isInverseNMatrix_and_isBdsw_inv_iff_of_even`, `isInverseNMatrix_and_isBdsw_inv_iff_of_odd`, `isInverseMMatrix_and_nonzeroDigraph_inv_iff`, `example32Matrix`, `example33Matrix`, `example34Matrix`, `remark35Matrix4`, `remark35Matrix5`, `cyclePermMatrix`, `cyclePolyMatrix`, `isInverseMMatrix_cyclePolyMatrix_iff`, `isInverseNMatrix_cyclePolyMatrix_iff` |

## Building

```bash
lake build
lake exe runLinter --no-build
```
