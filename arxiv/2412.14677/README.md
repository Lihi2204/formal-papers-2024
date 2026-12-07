# Clifford geometric algebra: Real and complex spinor data tables (`arXiv:2412.14677v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Clifford geometric algebra: Real and complex spinor data tables*
- **Author(s)**: A. Acus, A. Dargys
- **Copyright**: Copyright © 2024 A. Acus, A. Dargys (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.14677 (`arXiv:2412.14677v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalized definitions, constructions, structural theorems, and all 52 spinor data tables
(27 real and 25 complex, Tables III–XV) across Sections I–V (`AlgebraicSpinors.tex`,
`spinorTables.tex`, `complexSpinorTablesEven.tex`, and `complexSpinorTablesOdd.tex`, version
`arXiv:2412.14677v1`) are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), using canonical Clifford algebra carriers built on `TauCeti.realCliffordForm` and
`PaperLib.AlgebraicTopology.Sphere.RadonHurwitz`.

Every real Clifford algebra $Cl_{p,q}$ ($1 \le p + q \le 6$) and complexified Clifford algebra
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{p,q}$ ($2 \le p + q \le 6$) has all seven table rows
verified: (1) orthogonal idempotent cube and primitive idempotent(s); (2) two-sided corner basis and
division-ring / product isomorphism ($\mathbb{R}$, $\mathbb{C}$, $\mathbb{H}$, or their direct sums);
(3) minimal left-ideal basis and span; (4) matrix algebra isomorphism and explicit generator matrices;
(5) general spinor expansion; (6) column-matrix representation; and (7) positive-definite squared
Hermitian spinor norm identity.

Eleven source discrepancies discovered during formalization (column-vs-row transposes, a nonexistent
generator index, a table header algebra mismatch, spinor-norm normalization factors, omitted complex
conjugations, an invalid corner element, and the Section V.B prose coefficient count) are
documented in [Formalization Notes](#formalization-notes), each paired with a formally verified
counterexample and sharp repair.

## Module Map

All modules export definitions and theorems inside `namespace Papers.arxiv_2412_14677` and are
re-exported by [`Papers/arxiv_2412_14677.lean`](Papers/arxiv_2412_14677/):

| Module | Mathematical Content | Source Coverage |
| :--- | :--- | :--- |
| `Defs.lean` | Real/complex Clifford carriers, involution cubes, Radon–Hurwitz numbers, 12 blade orders, reciprocal-basis norms, matrix units | Sections I–V |
| `Idempotents.lean` | Commuting-involution idempotent cubes, primitive/minimal idempotents, matrix corners, quaternion units, monomial matrices | Section I, III |
| `Basic.lean` | Division-ring and ideal examples (Table I), canonical blade algebra, $2^{n-k}$ left-ideal dimension formula | Section I |
| `SpinorNorms.lean` | Positive-definite Hermitian spinor norms, Euclidean Hestenes identity, signature-blade norm formulas | Section IV.B |
| `SpinorRepEngine.lean` | Multi-index unrolling, column matrices, universal Clifford lifts, adjoint equivariance, matrix-trace norms | Sections III, IV.B |
| `TableRepBasis.lean` | Signature finsets, 1/2/3-factor traces, monomial generator lifts, column-span and block-diagonal lemmas | Tables III–XV |
| `BladeOrderings.lean` | All 12 GA blade orderings, $n \ge 4$ separation, Gröbner admissibility, $\mathbf{e}_{12}$ vs $\mathbf{e}_{134}$ example | Section II, II.A |
| `RadonHurwitzIdempotents.lean` | Radon–Hurwitz generating series, negative recursion, Table II, general $(p,q)$ primitive idempotents and corners | Section I, Table II |
| `Cl22Construction.lean` | Step-by-step construction of $Cl_{2,2}[\mathbb{R}(4)]$: 18 idempotent pairs, ideal, corner, generators, spinor norm | Section IV.A |
| `RealTablesDimOneTwo.lean` | Tables III–IV ($n = 1, 2$ real): $Cl_{1,0}, Cl_{0,1}, Cl_{2,0}, Cl_{1,1}, Cl_{0,2}$ + Row 6 & Row 2 errata | Tables III–IV |
| `RealTablesDimThree.lean` | Table V Part A ($n = 3$ real): $Cl_{3,0}, Cl_{2,1}$ + `Cl21` Row 6 erratum | Table V |
| `RealTablesDimThreeB.lean` | Table V Part B ($n = 3$ real): $Cl_{1,2}, Cl_{0,3}$ + `Cl03` header erratum | Table V |
| `RealTablesDimFour.lean` | Table VI ($n = 4$ real): $Cl_{4,0}, Cl_{3,1}, Cl_{2,2}, Cl_{1,3}, Cl_{0,4}$ | Table VI |
| `RealTablesDimFiveA.lean` | Table VII Part A ($n = 5$ real): $Cl_{5,0}, Cl_{4,1}, Cl_{3,2}$ | Table VII |
| `RealTablesDimFiveB.lean` | Table VII Part B ($n = 5$ real): $Cl_{2,3}, Cl_{1,4}$ + `Cl23`/`Cl14` Row 7 errata | Table VII |
| `RealTablesDimFiveC.lean` | Table VII Part C ($n = 5$ real): $Cl_{0,5}$ | Table VII |
| `RealTablesDimSixA.lean` | Table VIII Part A ($n = 6$ real): $Cl_{6,0}, Cl_{5,1}$ | Table VIII |
| `RealTablesDimSixB.lean` | Table VIII Part B ($n = 6$ real): $Cl_{4,2}, Cl_{3,3}$ | Table VIII |
| `RealTablesDimSixC.lean` | Tables VIII–IX ($n = 6$ real): $Cl_{2,4}, Cl_{1,5}$ | Tables VIII–IX |
| `RealTablesDimSixD.lean` | Table IX ($n = 6$ real): $Cl_{0,6}$ | Table IX |
| `ComplexTablesEvenTwo.lean` | Table X ($n = 2$ even complex): $Cl_{2,0}, Cl_{1,1}, Cl_{0,2}$ + Row 2 & Row 7 errata | Table X |
| `ComplexTablesEvenFourA.lean` | Table XI Part A ($n = 4$ even complex): $Cl_{4,0}, Cl_{3,1}, Cl_{2,2}$ | Table XI |
| `ComplexTablesEvenFourB.lean` | Table XI Part B ($n = 4$ even complex): $Cl_{1,3}, Cl_{0,4}$ | Table XI |
| `ComplexTablesEvenSixA.lean` | Table XII Part A ($n = 6$ even complex): $Cl_{6,0}, Cl_{5,1}$ | Table XII |
| `ComplexTablesEvenSixB.lean` | Table XII Part B ($n = 6$ even complex): $Cl_{4,2}, Cl_{3,3}$ | Table XII |
| `ComplexTablesEvenSixC.lean` | Table XII Part C ($n = 6$ even complex): $Cl_{2,4}, Cl_{1,5}$ | Table XII |
| `ComplexTablesEvenSixD.lean` | Table XIII ($n = 6$ even complex): $Cl_{0,6}$ | Table XIII |
| `ComplexTablesOddThree.lean` | Table XIV ($n = 3$ odd complex): $Cl_{3,0}, Cl_{2,1}, Cl_{1,2}, Cl_{0,3}$ + Section V.B erratum | Section V.B, Table XIV |
| `ComplexTablesOddFiveA.lean` | Table XV Part A ($n = 5$ odd complex): $Cl_{5,0}, Cl_{4,1}$ | Table XV |
| `ComplexTablesOddFiveB.lean` | Table XV Part B ($n = 5$ odd complex): $Cl_{3,2}, Cl_{2,3}$ | Table XV |
| `ComplexTablesOddFiveC.lean` | Table XV Part C ($n = 5$ odd complex): $Cl_{1,4}, Cl_{0,5}$ | Table XV |

## Formalization Notes

This document records mathematical discrepancies found in the compiled TeX source
(`AlgebraicSpinors.tex`, `spinorTables.tex`, `complexSpinorTablesEven.tex`, and
`complexSpinorTablesOdd.tex`, version `arXiv:2412.14677v1`) under the paper's own standing
assumptions, together with the verified formal counterexamples and sharp repairs in
`Papers.arxiv_2412_14677`.

1. **Row 6 column-vs-row transpose typo in $Cl_{2,0}[\mathbb{R}(2)]$ (`spinorTables.tex`,
   Table IV, line 158)**:
   The compiled table prints $\hat{\Psi} = s_1 E_{11} + s_2 E_{12}$ (row vector), whereas under
   the table's $M_2(\mathbb{R})$ representation of the Row 5 left-ideal spinor
   $\Psi = (s_1 + s_2 \mathbf{e}_2) P_1$, the matrix image is column-supported:
   $\hat{\Psi} = s_1 E_{11} + s_2 E_{21}$.
   - Counterexample & repair: `Papers.arxiv_2412_14677.cl20_row6_erratum_counterexample` and
     `Papers.arxiv_2412_14677.cl20AlgEquiv_spinor` in
     `Papers/arxiv_2412_14677/RealTablesDimOneTwo.lean` (at $s = (0, 1)$,
     `cl20AlgEquiv (cl20Spinor s) = E_{21} ≠ E_{12}`).

2. **Row 6 column-vs-row transpose typo in $Cl_{1,1}[\mathbb{R}(2)]$ (`spinorTables.tex`,
   Table IV, line 161)**:
   The compiled table prints $\hat{\Psi} = s_1 E_{11} + s_2 E_{12}$, whereas the $M_2(\mathbb{R})$
   matrix representation of $\Psi = (s_1 + s_2 \mathbf{e}_2) P_1$ is
   $\hat{\Psi} = s_1 E_{11} + s_2 E_{21}$.
   - Counterexample & repair: `Papers.arxiv_2412_14677.cl11_row6_erratum_counterexample` and
     `Papers.arxiv_2412_14677.cl11AlgEquiv_spinor` in
     `Papers/arxiv_2412_14677/RealTablesDimOneTwo.lean` (at $s = (0, 1)$,
     `cl11AlgEquiv (cl11Spinor s) = E_{21} ≠ E_{12}`).

3. **Row 2 nonexistent generator $\mathbf{e}_3$ in $Cl_{0,2}[\mathbb{H}]$ (`spinorTables.tex`,
   Table IV, line 108)**:
   The compiled Row 2 corner basis prints $\{1, \mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3\}$ in
   $Cl_{0,2}$, where the underlying quadratic space $\mathbb{R}^{0,2}$ has dimension $2$ and no
   generator $\mathbf{e}_3$ exists; the fourth corner basis element is the bivector
   $\mathbf{e}_{12}$, which maps to $q_3$ under the identification $Cl_{0,2} \simeq \mathbb{H}$.
   - Counterexample & repair: `Papers.arxiv_2412_14677.cl02_row2_erratum_counterexample`,
     `Papers.arxiv_2412_14677.span_cl02Basis_eq_ideal`, and
     `Papers.arxiv_2412_14677.cl02CornerRingEquiv` in
     `Papers/arxiv_2412_14677/RealTablesDimOneTwo.lean`.

4. **Row 6 column-vs-row transpose typo in $Cl_{2,1}[{}^2\mathbb{R}(2)]$ (`spinorTables.tex`,
   Table V, line 259)**:
   The compiled table prints $\hat{\Psi} = s_1 E_{11} + s_2 E_{12} + s_3 E_{33} + s_4 E_{34}$,
   whereas the block-diagonal $M_2(\mathbb{R}) \oplus M_2(\mathbb{R})$ representation of the
   Row 5 spinor $\Psi$ is column-supported in each $2 \times 2$ block:
   $\hat{\Psi} = s_1 E_{11} + s_2 E_{21} + s_3 E_{33} + s_4 E_{43}$.
   - Counterexample & repair: `Papers.arxiv_2412_14677.cl21_row6_erratum_counterexample` and
     `Papers.arxiv_2412_14677.cl21_blockDiag_spinor` in
     `Papers/arxiv_2412_14677/RealTablesDimThree.lean`.

5. **Table header algebra identification in $Cl_{0,3}$ (`spinorTables.tex`, Table V, line 275)**:
   The table header prints $Cl_{0,3}[\mathbb{H}(2)]$, whereas $\dim_{\mathbb{R}} Cl_{0,3} = 2^3 = 8
   \neq 16 = \dim_{\mathbb{R}} M_2(\mathbb{H})$ and the correct Wedderburn decomposition matching
   Rows 1–7 is $Cl_{0,3} \simeq \mathbb{H} \oplus \mathbb{H} = {}^2\mathbb{H}(1)$.
   - Counterexample & repair: `Papers.arxiv_2412_14677.cl03_not_mat2_quat` (`¬ Nonempty (RealCl 0 3
     ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ])`) and `Papers.arxiv_2412_14677.cl03AlgEquiv` in
     `Papers/arxiv_2412_14677/RealTablesDimThreeB.lean`.

6. **Row 7 spinor-norm normalization factor in $Cl_{2,3}[\mathbb{C}(4)]$ (`spinorTables.tex`,
   Table VII, line 847)**:
   The compiled Row 7 prints $\frac{1}{8}(s_1^2 + \cdots + s_8^2)$, whereas the primitive
   idempotent $P_1 = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{23})$ has $k = 2$ factors and
   scalar part $\langle P_1 \rangle_0 = 2^{-2} = \frac{1}{4}$, so the sharp Hermitian spinor norm
   squared is $\frac{1}{4}(s_1^2 + \cdots + s_8^2)$.
   - Counterexample & repair: `Papers.arxiv_2412_14677.cl23_row7_erratum_counterexample` and
     `Papers.arxiv_2412_14677.cl23Spinor_normSq` in
     `Papers/arxiv_2412_14677/RealTablesDimFiveB.lean` (at $s = \text{Pi.single } 0\, 1$,
     norm squared is $1/4 \neq 1/8$).

7. **Row 7 spinor-norm normalization factor in $Cl_{1,4}[{}^2\mathbb{H}(2)]$ (`spinorTables.tex`,
   Table VII, lines 904–905)**:
   The compiled Row 7 prints $\frac{1}{8}(s_1^2 + \cdots + s_{16}^2)$, whereas the primitive
   idempotent $P_1 = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{2345})$ has $k = 2$ factors
   and scalar part $\frac{1}{4}$, so the sharp Hermitian spinor norm squared is
   $\frac{1}{4}(s_1^2 + \cdots + s_{16}^2)$.
   - Counterexample & repair: `Papers.arxiv_2412_14677.cl14_row7_erratum_counterexample` and
     `Papers.arxiv_2412_14677.cl14Spinor_normSq` in
     `Papers/arxiv_2412_14677/RealTablesDimFiveB.lean`.

8. **Row 2 corner element in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,0}[\mathbb{C}(2)]$
   (`complexSpinorTablesEven.tex`, Table X, line 19)**:
   The compiled table prints $\{t 1 t\} = \frac{1}{2}(1 + \mathrm{i}\mathbf{e}_1)$ while Row 1
   defines $t = \frac{1}{2}(1 + \mathbf{e}_1)$. Since $t \cdot 1 \cdot t = t^2 = t =
   \frac{1}{2}(1 + \mathbf{e}_1)$, the printed element $\frac{1}{2}(1 + \mathrm{i}\mathbf{e}_1)$
   differs from $t \cdot 1 \cdot t$ and is not even idempotent.
   - Counterexample & repair: `Papers.arxiv_2412_14677.ccl20_row2_erratum_counterexample` and
     `Papers.arxiv_2412_14677.ccl20_corner_basis` in
     `Papers/arxiv_2412_14677/ComplexTablesEvenTwo.lean`.

9. **Row 7 omitted complex conjugation in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,0}[\mathbb{C}(2)]$
   (`complexSpinorTablesEven.tex`, Table X, line 87)**:
   The compiled Row 7 prints $\langle \widetilde{\Psi} \Psi \rangle_0 = \frac{1}{2}(|s_1|^2 +
   |s_2|^2)$, omitting the scalar complex conjugation $*$ on $\widetilde{\Psi}$. At $s =
   (\mathrm{i}, 0)$ ($\Psi = \mathrm{i} t$), $\langle \widetilde{\Psi} \Psi \rangle_0 = -1/2 \neq
   1/2$. The sharp formula is $\langle \widetilde{\Psi}^* \Psi \rangle_0 = \frac{1}{2}(|s_1|^2 +
   |s_2|^2)$.
   - Counterexample & repair: `Papers.arxiv_2412_14677.ccl20_row7_erratum_counterexample` and
     `Papers.arxiv_2412_14677.ccl20Spinor_normSq` in
     `Papers/arxiv_2412_14677/ComplexTablesEvenTwo.lean`.

10. **Row 7 omitted complex conjugation in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,1}[\mathbb{C}(2)]$
    (`complexSpinorTablesEven.tex`, Table X, line 93)**:
    The compiled Row 7 prints $\langle \mathbf{e}_1 \widetilde{\Psi} \mathbf{e}_1 \Psi \rangle_0
    = \frac{1}{2}(|s_1|^2 + |s_2|^2)$, omitting the scalar complex conjugation $*$ on
    $\widetilde{\Psi}$. At $s = (\mathrm{i}, 0)$, $\langle \mathbf{e}_1 \widetilde{\Psi}
    \mathbf{e}_1 \Psi \rangle_0 = -1/2 \neq 1/2$. The sharp formula is
    $\langle \mathbf{e}_1 \widetilde{\Psi}^* \mathbf{e}_1 \Psi \rangle_0 = \frac{1}{2}(|s_1|^2 +
    |s_2|^2)$.
    - Counterexample & repair: `Papers.arxiv_2412_14677.ccl11_row7_erratum_counterexample` and
      `Papers.arxiv_2412_14677.ccl11Spinor_normSq` in
      `Papers/arxiv_2412_14677/ComplexTablesEvenTwo.lean`.

11. **Section V.B prose claim on free coefficient count in $\mathbb{C}(m) \oplus \mathbb{C}(m)$
    odd complex spinors (`AlgebraicSpinors.tex`, lines 648–650)**:
    The prose claims that for odd complex Clifford algebras $\mathbb{C}(m) \oplus \mathbb{C}(m)$
    (written $\mathbb{C}(n) \oplus \mathbb{C}(n)$ in the paper), the spinors have $m$ independent
    complex coefficients instead of $2m$. In fact, every table in Tables XIV–XV gives a spinor in a
    minimal left ideal generated by a rank-$2$ complex idempotent $t$ (two conjugate primitive
    blocks), which has complex dimension $2m$ ($4$ for $m = 2$ in Table XIV and $8$ for $m = 4$ in
    Table XV) and $2m$ independent complex coefficients $s_1, \dots, s_{2m}$.
    - Counterexample & repair: `Papers.arxiv_2412_14677.odd_complex_spinor_coeff_erratum` in
      `Papers/arxiv_2412_14677/ComplexTablesOddThree.lean` (proving `Module.finrank ℂ (Ideal.span
      {ccl30T}) = 4 ≠ 2`, `LinearIndependent ℂ ccl30IdealBasis`, and bijectivity of
      `ccl30Spinor : (Fin 4 → ℂ) → Ideal.span {ccl30T}`).
