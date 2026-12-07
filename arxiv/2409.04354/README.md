# On the Frobenius Norm of the Inverse of a Non-Negative Matrix (`arXiv:2409.04354`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (with standard axioms) of:

> Elsa Frankel and John Urschel, *"On the Frobenius norm of the inverse of a non-negative matrix"*, [arXiv:2409.04354](https://arxiv.org/abs/2409.04354) (`arXiv:2409.04354v1`).

## Formalization Notes

No formalization notes affect the theorem or lemma statements in Elsa Frankel and John Urschel, *"On the Frobenius norm of the inverse of a non-negative matrix"* ([arXiv:2409.04354](https://arxiv.org/abs/2409.04354), `arXiv:2409.04354v1`). All results (Proposition 1.1, Theorem 1.2, Lemma 2.1, Lemma 3.1, Lemma 3.2, and Lemma 3.3) hold as stated.

### Formalization and Typographical Notes

- **Standing invertibility assumption in Sections 2–3**: The prose preceding Lemma 2.1 restricts to an invertible nonnegative matrix $B$ before writing $B^{-1}$ in Lemmas 2.1, 3.1, and 3.2. In Lean, this standing hypothesis is included explicitly as `(hB_unit : IsUnit B)` so that `B⁻¹` denotes the true matrix inverse rather than Mathlib's totalized nonsingular-inverse value.
- **Minor typographical slips in Section 2 (Lemma 2.1 and proof)**:
  - The statement of Lemma 2.1 omits a transpose on $\mathbf{1}$ in $\mathbf{r}\mathbf{1}$ (clear from matrix dimensions and the final display of the proof; formalized as `Matrix.vecMulVec (drnovsekRowDev B) 1 + Matrix.vecMulVec 1 (drnovsekRowDev B)`).
  - Inside the proof of Lemma 2.1, $H(A)$ is printed once for $H(B)$, and $-\frac{n-2}{n(n-1)}\mathbf{1}\mathbf{r}^T$ is printed once for $+\frac{n-2}{n(n-1)}\mathbf{1}\mathbf{r}^T$; the lemma statement itself is unaffected.

## Source & Attribution

- **Title**: *On the Frobenius norm of the inverse of a non-negative matrix*
- **Author(s)**: Elsa Frankel, John Urschel
- **Source**: [https://arxiv.org/abs/2409.04354](https://arxiv.org/abs/2409.04354) (latest arXiv record: [`arXiv:2409.04354v1`](https://arxiv.org/abs/2409.04354v1), 2024-09-06)
- **Copyright**: Copyright © 2024 Elsa Frankel, John Urschel (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2409_04354.lean` and `Papers/arxiv_2409_04354/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

- **Foundations**: Every declaration in `Papers.arxiv_2409_04354` is proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Self-contained proof of Cheng's odd-dimension bound**: Cheng's odd-dimension theorem (Sections 1–2, cited from Cheng 1987 with Drnovšek's 2013 elementary argument) is proved directly under standard Lean axioms in `OddDimension.lean`.
- **Formalization notes**: No statement discrepancies were found; minor formalization and typographical notes are recorded in `## Formalization Notes`.

## Mathematical Definitions Used

- Frobenius norm (`‖·‖` under `open scoped Matrix.Norms.Frobenius`) and real Frobenius inner product (`⟪·, ·⟫_ℝ`)
- Real Hadamard matrices (`Matrix.IsHadamard` in `Mathlib.LinearAlgebra.Matrix.HadamardMatrix`)
- Entrywise max norm (`Matrix.maxNorm` in `PaperLib.NumericalAnalysis.FloatingPoint.MatrixError`)
- Euclidean $L^2$ norm (`EuclideanSpace ℝ (Fin n)` / `WithLp.toLp 2` in `Mathlib.Analysis.InnerProductSpace.PiL2`)
- Nearest-integer rounding (`round` in `Mathlib.Algebra.Order.Round`)

All declarations live in `namespace Papers.arxiv_2409_04354`.

## Module Overview & Paper Correspondence

| Module | Paper items (`arXiv:2409.04354v1`) | Main Lean declarations (`namespace Papers.arxiv_2409_04354`) |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2409_04354/Basic.lean) | Section 1: norm inequalities, Hadamard & $S$-matrix definitions, Proposition 1.1 | `maxNorm_le_frobenius_norm`, `frobenius_norm_le_card_mul_maxNorm`, `isHadamard_real_iff`, `IsSMatrix`, `IsSMatrix.{nonneg,isUnit,odd_card,maxNorm_eq_one,frobenius_norm_inv}`, `inv_maxNorm_le_frobenius_norm_inv`, `sum_sq_sub_sq_sum_le_max_binary` |
| [`OddDimension.lean`](Papers/arxiv_2409_04354/OddDimension.lean) | Sections 1–2: Cheng–Drnovšek odd-$n$ theorem | `cheng_odd_inv_maxNorm_le_frobenius_norm_inv`, `cheng_odd_equality_witness_fin3` |
| [`EvenStructure.lean`](Papers/arxiv_2409_04354/EvenStructure.lean) | Section 2: even-$n$ bound and Lemma 2.1 | `drnovsekQuad`, `drnovsekRowDev`, `drnovsekGap`, `drnovsekH`, `drnovsekQuad_le`, `cheng_even_inv_maxNorm_le_frobenius_norm_inv`, `drnovsek_even_properties`, `cheng_even_witness_fin4` |
| [`LargeStructure.lean`](Papers/arxiv_2409_04354/LargeStructure.lean) | Section 3: Lemma 3.1 & Lemma 3.2 | `exists_good_rows_of_even_ge_two_mul`, `exists_binary_submatrix_and_vec_of_even_ge_four_mul` |
| [`LargeImpossibility.lean`](Papers/arxiv_2409_04354/LargeImpossibility.lean) | Section 3: Lemma 3.3 | `not_exists_binary_submatrix_and_vec_of_even_ge` |
| [`MainTheorem.lean`](Papers/arxiv_2409_04354/MainTheorem.lean) | Section 1, Theorem 1.2 & Section 3 conclusion | `even_strict_inv_maxNorm_lt_frobenius_norm_inv`, `frobenius_norm_inv_nonneg_le_and_eq_iff`, `main_theorem_witness_fin1000`, `main_theorem_witness_fin1001` |

## Explicit Examples & Equality Cases

- **Combinatorial $S$-matrices**: `isSMatrix_one_fin1` ($1 \times 1$), `isSMatrix_complement_fin3` ($3 \times 3$ complement of $I_3$, achieving equality in `cheng_odd_equality_witness_fin3` at scale $2$), and `not_isSMatrix_one_fin2` ($2 \times 2$ identity).
- **Hadamard equality case**: `isHadamard_fin2_witness` ($2 \times 2$ Sylvester Hadamard matrix at scale $3$, achieving equality in Proposition 1.1).
- **Even intermediate bound**: `cheng_even_witness_fin4` ($4 \times 4$ identity strictly exceeding $\frac{2\sqrt{10}}{4}$).
- **Main theorem ($n \ge 1000$) examples**: `main_theorem_witness_fin1000` (even $n = 1000$) and `main_theorem_witness_fin1001` (odd $n = 1001$) on non-diagonal upper-triangular all-ones matrices $1_{i \le j}$.

## Building

```bash
lake build
```
