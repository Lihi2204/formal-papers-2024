# On some Properties of Generalized Tribonacci Spinors (`arXiv:2404.11620v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gamaliel Cerda-Morales, *On some Properties of Generalized Tribonacci Spinors* (`arXiv:2404.11620v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on four minor typographical sign and index discrepancies in the compiled LaTeX source of Gamaliel Cerda-Morales, *On some Properties of Generalized Tribonacci Spinors* (`arXiv:2404.11620v1`), together with their repaired formalizations and counterexample proofs.

### 1. Sign in the Transpose Forms of the Spinor Norm (`main.tex`, line 185)

- **Source location**: Section 2, Definition (Norm), `main.tex:185`:
  $$Nr(Q_{v,n}) = \overline{\mathrm{A}}_{v,n}^{t}\mathrm{A}_{v,n} = -\widehat{\mathrm{A}}_{v,n}^{t}\mathrm{C}^{t}\mathrm{A}_{v,n} = -i\widetilde{\mathrm{A}}_{v,n}^{t}\mathrm{C}^{t}\mathrm{A}_{v,n}.$$
- **Note**: Because $\mathrm{C} = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ is skew-symmetric ($\mathrm{C}^{t} = -\mathrm{C}$), transposing the identities $\mathrm{C}\widehat{\mathrm{A}}_{v,n} = \overline{\mathrm{A}}_{v,n}$ and $i\mathrm{C}\widetilde{\mathrm{A}}_{v,n} = \overline{\mathrm{A}}_{v,n}$ from Corollary `cor:1` yields $\overline{\mathrm{A}}_{v,n}^{t} = +\widehat{\mathrm{A}}_{v,n}^{t}\mathrm{C}^{t}$ and $\overline{\mathrm{A}}_{v,n}^{t} = +i\widetilde{\mathrm{A}}_{v,n}^{t}\mathrm{C}^{t}$. The printed minus signs negate $Nr(Q_{v,n})$.
- **Counterexample and formalization**: For the classic Tribonacci spinor at $n = 0$, $Nr(Q_0) = 0^2 + 1^2 + 1^2 + 2^2 = 6$, whereas the printed right-hand sides equal $-6$.
  - Disproofs: `Papers.arxiv_2404_11620.erratum_norm_mate_sign_counterexample` and `Papers.arxiv_2404_11620.erratum_norm_cartanConj_sign_counterexample` in `BinetAndConjugates.lean`.
  - Amended theorems: `Papers.arxiv_2404_11620.genTribonacciSpinorNorm_eq_mate_cartanC` and `Papers.arxiv_2404_11620.genTribonacciSpinorNorm_eq_cartanConj_cartanC` in `BinetAndConjugates.lean`.

### 2. Typographical Subscript in the Determinant Formula (`main.tex`, line 303)

- **Source location**: Section 2, Corollary (Determinant formula for Tribonacci spinors), `main.tex:303`:
  $$\breve{\mathrm{T}}_{n+1}\breve{\mathrm{L}}_{n+1}\mathrm{T}_{n+4}+\breve{\mathrm{T}}_{n+2}\breve{\mathrm{L}}_{n+2}\mathrm{T}_{n+2}+\breve{\mathrm{T}}_{n+3}\breve{\mathrm{L}}_{n}\mathrm{T}_{n+3}-\breve{\mathrm{T}}_{n+1}\breve{\mathrm{L}}_{n+2}\mathrm{T}_{n+3}-\breve{\mathrm{T}}_{n+2}\breve{\mathrm{L}}_{n}\mathrm{T}_{4}-\breve{\mathrm{T}}_{n+3}\breve{\mathrm{L}}_{n+1}\mathrm{T}_{n+2}=4\begin{bmatrix}-1+i\\1-i\end{bmatrix}.$$
- **Note**: In the fifth term $-\breve{\mathrm{T}}_{n+2}\breve{\mathrm{L}}_{n}\mathrm{T}_{4}$, the subscript is printed as the fixed constant $4$ rather than $n + 4$.
- **Counterexample and formalization**: At $n = 0$ both expressions coincide ($\mathrm{T}_{0+4} = \mathrm{T}_4$), while at $n = 1$ the printed formula replaces $\mathrm{T}_5$ by $\mathrm{T}_4$ and fails.
  - Disproof: `Papers.arxiv_2404_11620.erratum_tribonacciSpinor_det_index_counterexample` in `GeneratingAndMatrix.lean`.
  - Amended theorem: `Papers.arxiv_2404_11620.tribonacciSpinor_det_formula` in `GeneratingAndMatrix.lean`.

### 3. Omitted $-1$ in the Generalized Summation Constant (`main.tex`, line 311)

- **Source location**: Section 2, Theorem `teo:5`, `main.tex:311`:
  $$\delta \sum_{l=0}^{n}\mathrm{A}_{v,l}=\mathrm{A}_{v,n+2}+(1-r)\mathrm{A}_{v,n+1}+t\mathrm{A}_{v,n}+\begin{bmatrix}(r+s)V_{3}+(r-1)V_{4}-V_{5}+i((r+s)V_{0}+(r-1)V_{1}-V_{2})\\(r+s)V_{1}+(r-1)V_{2}-V_{3}+i((r+s)V_{2}+(r-1)V_{3}-V_{4})\end{bmatrix}.$$
- **Note**: Telescoping the recurrence $\mathrm{A}_{v,l+3} = r\mathrm{A}_{v,l+2} + s\mathrm{A}_{v,l+1} + t\mathrm{A}_{v,l}$ yields the constant term $(r + s - 1)\mathrm{A}_{v,0} + (r - 1)\mathrm{A}_{v,1} - \mathrm{A}_{v,2}$ (matching $\lambda = (r+s-1)V_0 + (r-1)V_1 - V_2$ in Section 1.2, `main.tex:124`). The printed vector omits $-1$ in $(r + s - 1)$ across all four coordinates, shifting the right-hand side by $+\mathrm{A}_{v,0}$.
- **Counterexample and formalization**: For classic Tribonacci parameters $(V_0, V_1, V_2; r, s, t) = (0, 1, 1; 1, 1, 1)$ at $n = 0$, the left-hand side is $2\mathrm{T}_0 = [4, 2+2i]^T$ whereas the printed right-hand side evaluates to $[6, 3+3i]^T$.
  - Disproof: `Papers.arxiv_2404_11620.erratum_genTribonacciSpinor_sum_counterexample` in `GeneratingAndMatrix.lean`.
  - Amended theorem: `Papers.arxiv_2404_11620.genTribonacciSpinor_sum` in `GeneratingAndMatrix.lean`.

### 4. Inherited Constant Term in the Classic Tribonacci Summation Formula (`main.tex`, line 320)

- **Source location**: Section 2, Corollary (Summation formula for Tribonacci spinors), `main.tex:320`:
  $$\sum_{l=0}^{n}\mathrm{T}_{l}=\frac{1}{2}\left\lbrace \mathrm{T}_{n+2}+\mathrm{T}_{n}+\begin{bmatrix}-3-i\\-2i\end{bmatrix}\right\rbrace.$$
- **Note**: Evaluating $(r + s - 1)\mathrm{T}_0 + (r - 1)\mathrm{T}_1 - \mathrm{T}_2 = \mathrm{T}_0 - \mathrm{T}_2$ at $r = s = t = 1$ gives $\begin{bmatrix} 2 \\ 1+i \end{bmatrix} - \begin{bmatrix} 7+i \\ 2+4i \end{bmatrix} = \begin{bmatrix} -5 - i \\ -1 - 3i \end{bmatrix}$. Inheriting $(r + s) = 2$ instead of $(r + s - 1) = 1$ from Theorem `teo:5` produces $\begin{bmatrix} -3 - i \\ -2i \end{bmatrix}$, which is off by $+\mathrm{T}_0$.
- **Counterexample and formalization**: At $n = 0$, $\mathrm{T}_0 = [2, 1+i]^T$ whereas the printed formula gives $\frac{1}{2}(\mathrm{T}_2 + \mathrm{T}_0 + [-3-i, -2i]^T) = [3, \frac{3}{2} + \frac{3}{2}i]^T$.
  - Disproof: `Papers.arxiv_2404_11620.erratum_tribonacciSpinor_sum_counterexample` in `GeneratingAndMatrix.lean`.
  - Amended theorem: `Papers.arxiv_2404_11620.tribonacciSpinor_sum` in `GeneratingAndMatrix.lean`.

## Source & Attribution

- **Title**: *On some Properties of Generalized Tribonacci Spinors*
- **Author(s)**: Gamaliel Cerda-Morales
- **Copyright**: Copyright © 2024 Gamaliel Cerda-Morales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.11620 (`arXiv:2404.11620v1`); DOI: https://doi.org/10.32513/asetmj/1932200825016; Advanced Studies: Euro-Tbilisi Mathematical Journal, Vol. 18(1) (2025), pp. 241-250
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, theorems, and corollaries in Sections 1 and 2 of `arXiv:2404.11620v1` inside `namespace Papers.arxiv_2404_11620`, built on `Quaternion ℝ`, `ℂ`, `Fin 2 → ℂ`, `Matrix (Fin 2) (Fin 2) ℂ`, and `PowerSeries ℂ`, under standard Lean axioms:

1. **Cartan spinors, quaternions, and Vivarelli's correspondence** (`SpinorQuaternion.lean`):
   - Cartan's parameterization of isotropic vectors in $\mathbb{C}^3$ by two-component spinors (`cartanIsotropic`, `cartanIsotropic_sum_sq`, `cartanIsotropic_neg`, `cartanIsotropic_sq_fst`, `cartanIsotropic_sq_snd`).
   - Spinor matrix $\mathrm{C}$, complex conjugate, Cartan spinor conjugate $\widetilde{\mu} = i\mathrm{C}\overline{\mu}$, and spinor mate $\widehat{\mu} = -\mathrm{C}\overline{\mu}$ (`cartanC`, `spinorConj`, `cartanSpinorConj`, `spinorMate`).
   - Vivarelli's $\mathbb{R}$-linear injective correspondence $\sigma : \mathbb{H} \to \mathbb{C}^2$ (`vivarelliMap`, `vivarelliMap_injective`, `ker_vivarelliMap`, `vivarelliMap_star`) and $2 \times 2$ complex matrix representation $\breve{P}$ (`vivarelliMat`, `vivarelliMap_mul`, `vivarelliMap_mul_mul`).
   - Generalized Tribonacci numbers $V_n(V_0, V_1, V_2; r, s, t)$, quaternions $Q_{v,n}$, and spinors $\mathrm{A}_{v,n}$, together with their classic Tribonacci specializations (`genTribonacci`, `genTribonacciQuat`, `genTribonacciSpinor`, `tribonacciSeq`, `tribonacciQuat`, `tribonacciSpinor`).
2. **Spinor conjugates, norm, and Binet formulas** (`BinetAndConjugates.lean`):
   - Quaternion-conjugate, complex-conjugate, Cartan-conjugate, and mate spinors (`genTribonacciQuatConjSpinor`, `genTribonacciComplexConjSpinor`, `genTribonacciCartanConjSpinor`, `genTribonacciMateSpinor`) and their linear relations (`cartanC_mulVec_genTribonacciMateSpinor`, `I_smul_genTribonacciCartanConjSpinor`, `I_smul_cartanC_mulVec_genTribonacciCartanConjSpinor`).
   - Spinor norm and equality with quaternion norm-square $Nr(Q_{v,n})$ (`genTribonacciSpinorNorm`, `genTribonacciSpinorNorm_eq_quat_normSq`), together with the repaired transpose identities (`genTribonacciSpinorNorm_eq_mate_cartanC`, `genTribonacciSpinorNorm_eq_cartanConj_cartanC`).
   - Binet formulas for generalized Tribonacci spinors (`genTribonacciSpinor_binet`) and classic Tribonacci spinors (`tribonacciSpinor_binet`), plus existence of three pairwise distinct complex roots of $x^3 - x^2 - x - 1$ (`exists_tribonacci_distinct_roots`).
3. **Generating functions, spinor matrices, determinant, and summation formulas** (`GeneratingAndMatrix.lean`):
   - Formal power series and convergent ordinary generating functions for generalized and classic Tribonacci spinors (`genTribonacciSpinorSeries_mul_charPoly_zero`, `genTribonacciSpinorSeries_mul_charPoly_one`, `genTribonacciGenFun_eq_sum_of_hasSum`, `tribonacciSpinorSeries_mul_charPoly_zero`, `tribonacciSpinorSeries_mul_charPoly_one`, `tribonacciGenFun_eq_mkSpinor`).
   - Spinor matrix expansions $\mathcal{Q}_v$ and $\mathcal{T}$ via Vivarelli's correspondence (`vivarelliMap_genTribonacciQuatMatDetTerm`, `vivarelliMap_tribonacciQuatMatDetTerm`, `tribonacciSpinorMatEntry_zero`, `tribonacciSpinorMatEntry_one`, `tribonacciSpinorMatEntry_two`).
   - Constant-determinant formula for classic Tribonacci spinors (`tribonacciSpinor_det_formula`) and finite summation formulas for generalized and classic Tribonacci spinors (`genTribonacciSpinor_sum`, `tribonacciSpinor_sum`).

Four minor typographical sign/index discrepancies in the compiled source text are documented with amended statements and explicit counterexamples in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2404_11620.lean`](Papers/arxiv_2404_11620/): Root module importing and re-exporting all three submodules.
- [`Papers/arxiv_2404_11620/SpinorQuaternion.lean`](Papers/arxiv_2404_11620/SpinorQuaternion.lean): Cartan spinors, Vivarelli correspondence, and generalized/classic Tribonacci sequence definitions.
- [`Papers/arxiv_2404_11620/BinetAndConjugates.lean`](Papers/arxiv_2404_11620/BinetAndConjugates.lean): Spinor conjugates, norm identities, Binet formulas, and root distinctness.
- [`Papers/arxiv_2404_11620/GeneratingAndMatrix.lean`](Papers/arxiv_2404_11620/GeneratingAndMatrix.lean): Generating functions, spinor matrices, determinant formula, and summation formulas.
- `## Formalization Notes`: Notes on four typographical sign and index discrepancies in `arXiv:2404.11620v1`.
