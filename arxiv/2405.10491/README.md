# arXiv:2405.10491 — *Formal self-duality and numerical self-duality for symmetric association schemes*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Formal self-duality and numerical self-duality for symmetric association schemes*
- **Author(s)**: Kazumasa Nomura and Paul Terwilliger
- **Source**: https://arxiv.org/abs/2405.10491
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Authors**: Kazumasa Nomura, Paul Terwilliger
- **Venue**: *Discrete Mathematics* (2025), DOI `10.1016/j.disc.2025.114394`
- **Source**: [arXiv:2405.10491v1](https://arxiv.org/abs/2405.10491) (`main.tex`)
- **Lean Umbrella**: `Papers.arxiv_2405_10491` ([`Papers/arxiv-2405.10491.lean`](Papers/arxiv_2405_10491/))

## Scope & Conventions

- **Global $d \ge 1$ convention**: Wherever results hold naturally for all finite pointed index sets $I$ or all $d \in \mathbb{N}$ (Sections 2–5, Theorem 6.2, Theorem 6.4), we state them in full generality and instantiate cleanly on $d \ge 1$ / $m \ge 1$ where needed (`hd : 1 ≤ d` in Section 7 where associate/idempotent index $1$ appears).

## Module Overview

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| `SelfDuality.lean` | Sections 2, 3, 4 | Relational bridge, symmetric valency/idempotent laws, Bannai--Ito formulas, eigenmatrix & Krein reindexing (Lemma 4.1, Lemma 4.2), positive/negative $d = 2$ witnesses |
| `ElementaryAbelianGroupScheme.lean` | Section 5 (pre-Example 5.7) | $\mathcal{X}^{(m)}$ on `Fin m → ZMod 2`, Kronecker product & power factorizations, Lemma 5.1, Theorem 5.2, Lemma 5.3, Lemma 5.4, Theorem 5.5, Corollary 5.6 |
| `TwoDimGroupSchemeExample.lean` | Abstract, Intro, Example 5.7 | Lex order `00 < 01 < 10 < 11`, $4 \times 4$ Kronecker tables, classification & counts (`6`, `4`, `2`), all 6 eigenmatrix tables, separation witness `exists_isNumericallySelfDual_not_isFormallySelfDual`, formalization note disproof/repair |
| `PolynomialSchemes.lean` | Sections 6, 7, 8 | Definition 6.1, Definition 6.3, tridiagonal parameters & orthogonal polynomials, Lemma 7.1, Lemma 7.2, Proposition 7.3, Theorem 6.2, Theorem 6.4, joint Hamming & $d=1$ witnesses |

## Layer 3 Extensions Added

* `PaperLib.Combinatorics.AssociationScheme.Krein` (+ `PaperLib/Combinatorics/AssociationScheme`): Hadamard product closure, Krein parameters $q_{ij}^\ell$, Krein nonnegativity via `PosSemidef.hadamard`, Bannai--Ito formulas, dual $Q$-formula for intersection numbers, `IsNumericallySelfDual`, pointed reindexing invariance, and the unconditional proof `IsFormallySelfDual.isNumericallySelfDual`.

## Formalization Notes

One typographical misprint in the source LaTeX was discovered and formally disproved:

### 1. Misprinted entry in the third symmetric row of Example 5.7

1. **Source location**: `main.tex:1184–1189` (Example 5.7, third symmetric solution $S_\sigma = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$, $\sigma(00, 01, 10, 11) = (00, 11, 01, 10)$).
2. **Counterexample explanation**: For the symmetric solution `elemAbelTwoPerm 2` ($\sigma(00, 01, 10, 11) = (00, 11, 01, 10)$), row $01$ (0-indexed row `1`) of the printed second eigenmatrix reads `1 & -1 & 1 & -1`, which disagrees with the true first and second eigenmatrices `[1, -1, -1, 1]` at column `10` (0-indexed column `2`, giving `1 ≠ -1`), violates formal self-duality $P = Q$ claimed in `main.tex:1259–1260`, and yields $(P Q_{\mathrm{printed}})_{1, 2} = -2 \neq 0$, violating $P Q = 4 I$. Notice the second column of $P$ and row $01$ are duplicates of row $10$ (`1 & -1 & 1 & -1`) in the source array, consistent with a copy-paste typo when formatting row `1186` from row `1187`.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2405_10491.AssociationScheme.elemAbelTwoRow3PrintedSecondEigenmatrix_ne` (`Papers/arxiv_2405_10491/TwoDimGroupSchemeExample.lean`) proves `elemAbelTwoRow3PrintedSecondEigenmatrix ≠ (secondEigenmatrix (elemAbelAdj 2) (elemAbelIdempotent 2 ∘ elemAbelTwoPerm 2)).reindex elemAbelTwoEquivFinFour elemAbelTwoEquivFinFour`.
   - `Papers.arxiv_2405_10491.AssociationScheme.elemAbelTwoRow3_mul_printed_ne` (`Papers/arxiv_2405_10491/TwoDimGroupSchemeExample.lean`) proves `elemAbelTwoPermFirstEigen 2 * elemAbelTwoRow3PrintedSecondEigenmatrix ≠ (4 : ℂ) • 1` (witnessed by entry `(1, 2) = -2 ≠ 0`).
4. **Formalized statement**:
   - `Papers.arxiv_2405_10491.AssociationScheme.elemAbelTwoPerm_eigenmatrix_table 2` and `Papers.arxiv_2405_10491.AssociationScheme.elemAbelTwoRow3_mul_corrected_eq` (`Papers/arxiv_2405_10491/TwoDimGroupSchemeExample.lean`) establish the exact corrected second eigenmatrix (`elemAbelTwoSecondInt 2`, row `01` equal to `finFourVec 1 (-1) (-1) 1`), confirming both $P = Q$ and $P Q = 4 I$.
