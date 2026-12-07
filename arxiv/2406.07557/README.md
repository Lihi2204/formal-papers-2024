# Degenerations of Noncommutative Heisenberg Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ivan Kaygorodov and Yury Volkov, *Degenerations of noncommutative Heisenberg algebras*, *Communications in Algebra* (2023), `arXiv:2406.07557v1`, proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Degenerations of noncommutative Heisenberg algebras*
- **Author(s)**: Ivan Kaygorodov, Yury Volkov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2406.07557 (`arXiv:2406.07557v1`); DOI: https://doi.org/10.1080/00927872.2023.2202752; *Communications in Algebra* (published 2023-04-26)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2406.07557v1` (`main.tex`, lines 119–1106).
- **Canonical shared carriers**: Built on `PaperLib.Algebra.AlgebraVariety.{Basic,Degeneration,DerivationBound,BorelOrbit,Multilinear}` (finite-dimensional algebra structure tensors `AlgStruct K n`, `MultilinearAlgStruct K m n`, Zariski topology and closures, rigidity `IsRigidIn`, upper semicontinuity of `TauCeti.derivationLieAlgebra`, lower-Borel orbit stability, $\xi$-twisted centers `twistedCenter`, matrix congruence degenerations `Matrix.CongruenceDegeneratesTo`, and Filippov cofactor duality `filippovMatrix` / `filippovFromMatrix`), together with `TauCeti.LinearAlgebra.Matrix.Rank` and `TauCeti.RingTheory.MvPolynomial.ZariskiClosure`.
- **Source discrepancies**: Five compiled-source discrepancies in `arXiv:2406.07557v1` are documented with compiling Lean counterexamples and repaired proofs in [Formalization Notes](#formalization-notes).

## Source-to-Module Mapping

| Source section / result (`main.tex`) | Module(s) | Key declarations |
| :--- | :--- | :--- |
| Canonical parameter sets $\mathbb{C}_{\lvert \cdot \rvert \le 1}, \mathbb{C}_{\ge 0}$ and pencil polynomial $\det(M - X M^T)$ (lines 263–391) | `Domains.lean` | `inClosedUnitHalfDisk`, `inRightHalfPlane`, `pencilQuadFactor`, `matrixPencilPoly`, `matrixPencilPoly_congr` |
| Sixteen $4 \times 4$ matrix representatives and $\theta_{\lambda,\mu}$ derivation dimension formulas (lines 263–483) | `Models.lean` | `matH00`–`matH15`, `Heisenberg5Model`, `Heisenberg5Model.IsCanonical`, `thetaParam`, `Heisenberg5Model.derivationDim` |
| Noncommutative Heisenberg definition, associative/Leibniz/Jacobi identities, matrix correspondence (lines 134–143, 250–262) | `HeisenbergAlgebra.lean`, `MatrixBridge.lean` | `IsNoncommHeisenberg`, `heisenbergStructOfMatrix`, `exists_isomorphic_heisenbergStructOfMatrix`, `isomorphic_heisenbergStructOfMatrix_iff`, `degeneratesTo_heisenbergStructOfMatrix_iff` |
| Derivation Lie algebra and $\xi$-twisted center dimension formulas (lines 234–237, 398–480, 944–969) | `Invariants.lean` | `matrixDerivMap`, `finrank_derivationLieAlgebra_heisenbergStructOfMatrix`, `finrank_twistedCenter_heisenbergStructOfMatrix` |
| Zariski-closed variety $\mathbb{L}(T)$ of noncommutative Heisenberg algebras (lines 149–256) | `Variety.lean` | `noncommHeisenbergVariety`, `isInvariant_noncommHeisenbergVariety`, `isZariskiClosed_noncommHeisenbergVariety` |
| Congruence classification of $4 \times 4$ complex matrices ($\le 3$, $1 \oplus 3$, $2 \oplus 2$, symplectic cosquare) (lines 263–391) | `Congruence4.lean`, `MatrixNormalForm.lean`, `BlockBridges4.lean`, `SymplecticForm4.lean`, `SymplecticNormalForm4.lean`, `MatrixNormalForm4.lean` | `exists_canon2_congruent`, `exists_canon3_congruent`, `exists_model_blockDiag1_3`, `exists_model_blockDiag2_2`, `exists_model_of_invariant_symp_plane`, `exists_model_of_skew_rank4_norm`, `exists_canonical_model_congruent` |
| **Theorem 3**: algebraic classification & derivation dimensions of nonzero $5$-dim noncommutative Heisenberg algebras (lines 392–483) | `ModelDerivDim.lean`, `Classification.lean` | `finrank_derivationLieAlgebra_model`, `isomorphic_model_iff`, `theorem1_classification` |
| Primary degeneration constructions (32 table rows, $\mathfrak{H}_{13}^{-1;-1} \to \mathfrak{H}_{03}^{-1}$, $\to 0$) and Row 27/29 basis checks (lines 619, 645–893) | `Degenerations.lean` | `congDeg_h02_h01`–`congDeg_h15_h10`, `congDeg_h13_neg_one_neg_one_h03_neg_one`, `degeneratesTo_zero_model`, `erratum_row27_printed_basis_diverges`, `erratum_row29_printed_basis_limit_ne` |
| Primary non-degenerations (**ND1**–**ND12**), $Z_\xi$ ranks, Borel subsets, and **ND4** printed basis check (lines 517–633, 896–988) | `BorelNonDegenerations.lean`, `MatrixRanks.lean`, `BlockNonDegenerations.lean`, `NonDegenerations.lean` | `pencilPairSet`, `nd3Set`, `h07BorelSet`, `pencilMat_rank_neg_one_model`, `pencilMat_rank_one_model`, `rank_toMatrix_model`, `not_congruenceDegeneratesTo_h09_one_h05`, `not_degeneratesTo_h12_h05`–`not_degeneratesTo_h14_h14_neg_one`, `erratum_nd4_printed_basis_fails` |
| **Theorem 4** & Figure 1 degeneration graph equivalence, plus $\mathfrak{H}_{13}^{\lambda;\mu}$ non-rigidity check (lines 486–990) | `PrimaryGraph.lean`, `GraphCompleteness.lean`, `DegenerationGraph.lean` | `PrimaryDegEdge`, `GraphReachable`, `degeneratesTo_of_graphReachable`, `graphReachable_of_degeneratesTo`, `theorem2_degeneration_graph`, `theorem2_variety_degeneration_iff`, `not_isRigidIn_h13` |
| Section 3: algebraic classification of $\mathfrak{ACom}^3_4$, explicit $3$-ary tables, and **Corollary 5** (lines 993–1105) | `TernaryAlgebras.lean`, `TernaryCorollary.lean` | `acom3_4StructOfModel`, `acom3_4_mult_table_h01`–`acom3_4_mult_table_h15`, `theorem_classification_acom3_4`, `corollary_acom3_4_degeneration_graph`, `corollary_acom3_4_variety_degeneration_iff`, `erratum_acom3_4_h07_printed_not_isomorphic` |

## Entrypoint

Import `Papers.arxiv_2406_07557` ([`Papers/arxiv_2406_07557.lean`](Papers/arxiv_2406_07557/)) to bring the entire formalization into scope.

## Formalization Notes

The items below document statement and proof discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2406.07557v1`). Each entry includes a compiling Lean 4 counterexample on the paper's genuine carriers together with the corresponding repaired statement or proof. Throughout, `0`-based `Fin 4` / `Fin 5` coordinates `(i, j)` and `(i, j, k)` correspond to `1`-based paper indices `(i + 1, j + 1)` and structure constants $c_{i+1,j+1}^{k+1}$ with basis elements $e_{i+1}$ and $E_{i+1}^t$.

### 1. Non-rigidity of Individual Algebras $\mathfrak{H}_{13}^{\lambda;\mu}$ (Figure 1, `main.tex`, line 519)

* **Source location (`arXiv:2406.07557v1`)**: `main.tex`, line 519 (`\node[rigid node] (h13)` in Figure 1), under the definition of rigidity on line 175.
* **Discrepancy**: On line 175, an algebra $\mathbf{A}$ represented by $\mu \in \mathbb{L}(T)$ is defined to be *rigid* in $\mathbb{L}(T)$ if its single $\mathrm{GL}_n(\mathbb{C})$-orbit $O(\mu)$ is Zariski-open in $\mathbb{L}(T)$. In Figure 1 (line 519), the node $\mathfrak{H}_{13}^{\lambda \neq -1; \mu \neq -1, \lambda}$ is shaded using the `rigid node` style. However, no individual algebra $\mathfrak{H}_{13}^{\lambda;\mu}$ has a Zariski-open orbit in the variety of five-dimensional complex noncommutative Heisenberg algebras: any Zariski-open neighborhood of $\mathfrak{H}_{13}^{\lambda;\mu}$ intersects the affine line $t \mapsto \mathfrak{H}_{13}^{\lambda+t;\mu}$ outside the finite set of $t$ yielding isomorphic algebras (rather, it is the Zariski closure of the whole two-parameter family $\mathfrak{H}_{13}^{\lambda;\mu}$ that forms an irreducible component of the variety).
* **Lean counterexample**: `Papers.arxiv_2406_07557.not_isRigidIn_h13` (`Papers/arxiv_2406_07557/DegenerationGraph.lean`) proves `¬ IsRigidIn (noncommHeisenbergVariety ℂ 5) (heisenbergStructOfMatrix (matH13 lam mu))` for all `lam mu : ℂ`.

### 2. Sign Error in the Parametrized Basis for $\mathfrak{H}_{13}^{\lambda\neq -1;\mu\neq -1,\lambda} \to \mathfrak{H}_{10}$ (Table Row 27, `main.tex`, lines 849–856)

* **Source location (`arXiv:2406.07557v1`)**: `main.tex`, lines 849–856 (primary degeneration table, Row 27).
* **Discrepancy**: In the printed formula for $E_3^t$ (line 853), the coefficient of $e_1$ is written with positive sign $+\frac{1}{(\lambda-\mu)t}$ instead of $-\frac{1}{(\lambda-\mu)t}$. With the printed basis, the product $E_3^t E_3^t$ (`0`-based matrix entry `(2, 2)`, corresponding to `1`-based `(3, 3)`) evaluates to $-\frac{1 + \mu}{(\lambda - \mu)(1 + \mu)(1 - \lambda\mu) t^2} \cdots$ — specifically $-\frac{2}{t^2} e_5$ at $\lambda = 1, \mu = 0$ — which diverges as $t \to 0$ rather than converging to $0$.
* **Lean counterexample & repair**:
  * `Papers.arxiv_2406_07557.P27_printed`, `det_P27_printed`, and `erratum_row27_printed_basis_diverges` (`Papers/arxiv_2406_07557/Degenerations.lean`) verify that at canonical parameters $\lambda = 1, \mu = 0$, the printed matrix family `P27_printed t` is invertible for all $t \neq 0$, produces `0`-based `(2, 2)` entry $-2/t^2$, and fails to converge to `matH10 2 2 = 0` as $t \to 0$.
  * `congDeg_h13_h10` and `congDeg_h13_h10_of_canonical` (`Papers/arxiv_2406_07557/Degenerations.lean`) repair the basis using $-\frac{1}{(\lambda-\mu)t} e_1$ (and use $1 - \lambda\mu \neq 0$ from `IsCanonical` via `one_sub_mul_ne_zero_of_inClosedUnitHalfDisk`), proving `Matrix.CongruenceDegeneratesTo (matH13 lam mu) matH10`.

### 3. Missing $e_3$-Correction in the Parametrized Basis for $\mathfrak{H}_{14}^{\lambda\neq -1} \to \mathfrak{H}_{10}$ (Table Row 29, `main.tex`, lines 865–871)

* **Source location (`arXiv:2406.07557v1`)**: `main.tex`, lines 865–871 (primary degeneration table, Row 29).
* **Discrepancy**: Line 870 prints $E_4^t = e_2$. Since $E_3^t = e_1 - \frac{1}{(1+\lambda)^3 t^2} e_2 - \frac{1}{(1+\lambda)t} e_4$ (line 868) and $e_1 e_2 = e_5$, $e_2 e_1 = \lambda e_5$, $e_2^2 = e_2 e_4 = 0$ in $\mathfrak{H}_{14}^\lambda$ (`main.tex`, lines 458–459), the product $E_3^t E_4^t = e_1 e_2 = e_5$ matches `matH10 2 3 = 1` (`1`-based `(3, 4)`), whereas the reversed product $E_4^t E_3^t = e_2 e_1 = \lambda e_5$ produces `0`-based entry `(3, 2)` (`1`-based `(4, 3)`) identically equal to $\lambda \neq 0$ for $\lambda \neq 0$ (specifically $1$ at the canonical witness $\lambda = 1$) instead of `matH10 3 2 = 0`. Replacing $E_4^t = e_2$ by $E_4^t = \frac{1}{1+\lambda} e_2 - \lambda t e_3$ preserves invertibility ($\det = -t$) and cancels the `(3, 2)` (`1`-based `(4, 3)`) limit contribution while maintaining $E_3^t E_4^t = e_5$ (`main.tex` limit `(2, 3)`).
* **Lean counterexample & repair**:
  * `Papers.arxiv_2406_07557.P29_printed`, `det_P29_printed`, `erratum_row29_printed_basis_limit_ne`, and `erratum_row29_printed_basis_not_tendsto` (`Papers/arxiv_2406.07557/Degenerations.lean`) verify that at canonical witness $\lambda = 1$, `P29_printed t` is invertible for $t \neq 0$ and converges as $t \to 0$ to `matH10 + E_{3,2} ≠ matH10` (with `0`-based `(3, 2)` entry equal to $1$).
  * `congDeg_h14_h10` (`Papers/arxiv_2406_07557/Degenerations.lean`) proves `Matrix.CongruenceDegeneratesTo (matH14 lam) matH10` for all $\lambda \neq -1$ using the corrected $E_4^t$.

### 4. Coefficient $i$ vs. $1$ in the Borel Basis Witness for $\mathfrak{H}_{11} \not\to \mathfrak{H}_{13}^{\lambda;-1}, \mathfrak{H}_{13}^{\lambda;\lambda\neq 1}$ (Non-degeneration Row 4, `main.tex`, line 942)

* **Source location (`arXiv:2406.07557v1`)**: `main.tex`, lines 935–942 (non-degeneration table, Row 4).
* **Discrepancy**: Line 942 prints the witnessing basis $e_4, e_1, e_1 + i e_3, e_2, e_5$ for $\mathfrak{H}_{11}$. In $\mathfrak{H}_{11}$ ($e_1^2 = e_5$, $e_3^2 = -e_5$, $e_1 e_3 = e_3 e_1 = 0$), the third basis element satisfies $(e_1 + i e_3)^2 = e_5 - i^2 e_5 = 2 e_5$, so $c_{3,3}^5 = 2 \neq 0$ (`0`-based structure constant `(2, 2, 4) = 2`), violating the defining equation $c_{3,3}^5 = 0$ of $\mathcal{R}$ in line 939. Changing $e_1 + i e_3$ to $e_1 + e_3$ gives $(e_1 + e_3)^2 = 0$, placing the structure constants in $\mathcal{R}$.
* **Lean counterexample & repair**:
  * `Papers.arxiv_2406_07557.erratum_nd4_printed_basis_fails` (`Papers/arxiv_2406_07557/BorelNonDegenerations.lean`) proves that the printed basis transformation `P_err` is invertible, satisfies `heisenbergStructOfMatrix (P_err * matH11 * P_errᵀ) (2, 2, 4) = 2` (`1`-based $c_{3,3}^5 = 2$, so its tensor lies outside `pencilPairSet 1 1`), and that the corrected transformation `P_fix` places `heisenbergStructOfMatrix (P_fix * matH11 * P_fixᵀ)` inside `pencilPairSet 1 1`.
  * `exists_gl_matH11_mem_pencilPairSet`, `not_congruenceDegeneratesTo_h11_h13_neg_one`, and `not_congruenceDegeneratesTo_h11_h13_diag` (`Papers/arxiv_2406_07557/BorelNonDegenerations.lean`) prove the full Row 4 non-degenerations.

### 5. Sign Error in the $\mathfrak{ACom}^3_4$ Multiplication Table for $\mathfrak{H}_{07}$ (`main.tex`, line 1021)

* **Source location (`arXiv:2406.07557v1`)**: `main.tex`, line 1021 ($\mathfrak{H}_{07}$ row of the $\mathfrak{ACom}^3_4$ classification table).
* **Discrepancy**: Line 1021 prints $[e_1, e_2, e_4] = -e_1 - e_2$ alongside $[e_1, e_3, e_4] = e_2 + e_3$ and $[e_2, e_3, e_4] = e_3$. Under the correspondence $A^\mu_{i,j} = (-1)^{i-1} c^j_{i_1,i_2,i_3}$ (`main.tex`, line 998) applied to the canonical matrix of $\mathfrak{H}_{07}$ (`main.tex`, lines 321–325), row $i = 3$ has $(-1)^{3-1} = +1$ and entries $(1, 1, 0, 0)$, so the true bracket is $[e_1, e_2, e_4] = e_1 + e_2$. With the printed negative sign, the corresponding Filippov matrix has symmetric part $M^T + M$ of rank $\le 2$ instead of $3$, so the printed $3$-ary algebra is not isomorphic to $\mathfrak{H}_{07}$.
* **Lean counterexample & repair**:
  * `Papers.arxiv_2406_07557.matH07Printed`, `acom3_4PrintedH07`, `acom3_4PrintedH07_mult_table`, and `erratum_acom3_4_h07_printed_not_isomorphic` (`Papers/arxiv_2406_07557/TernaryCorollary.lean`) verify that `acom3_4PrintedH07` reproduces line 1021 verbatim and prove `¬ MultilinearIsomorphic acom3_4PrintedH07 (acom3_4StructOfModel .h07)`.
  * `acom3_4_mult_table_h07` (`Papers/arxiv_2406_07557/TernaryAlgebras.lean`) verifies the corrected multiplication table $[e_1, e_2, e_4] = e_1 + e_2$ for `acom3_4StructOfModel .h07`.

### Additional Minor Typographical Notes (Theorem 4 Proof Table)

* **Row 20 (`main.tex`, line 792)**: Prints a spurious superscript $\lambda$ on $\mathfrak{H}_{07}$; the parametric basis degenerates to $\mathfrak{H}_{07}$ (`congDeg_h10_h07` in `Papers/arxiv_2406_07557/Degenerations.lean`).
* **Row 25 (`main.tex`, line 833)**: Prints a spurious superscript $\lambda$ on $\mathfrak{H}_{04}$ and omits $\lambda \neq -1$ from the row header (present in Figure 1, line 528; `congDeg_h13_neg_one_right_h04`).
* **Row 26 (`main.tex`, line 841)**: Omits $\lambda \neq -1$ from the row header (present in Figure 1, line 529; `congDeg_h13_diag_h05`).
