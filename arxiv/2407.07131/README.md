# Formalization of `arxiv-2407.07131`: *A Matrix Solution to Any Polygon Equation*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Zheyan Wan, *A matrix solution to any polygon
equation* (`arXiv:2407.07131`, `polygon.tex`), exported via
`Papers/arxiv-2407.07131.lean`.

## Formalization Notes

The notes below record the five formalization notes identified in
`polygon.tex` (*A matrix solution to any polygon equation* by
Zheyan Wan): exact source location, mathematical
explanation and counterexample, compiling Lean disproof satisfying all remaining hypotheses, and
sharp amended theorem.

---

### Note 1: Plücker Complement Sign in Lemma 3.3

1. **Source location**: `polygon.tex`, Section 3.2, Lemma 3.3 (lines 543–552).
2. **Mathematical issue & counterexample**:
   For odd $n$, $L \in \mathrm{Gr}(\frac{n-1}{2}, n)$, $L^\perp \in \mathrm{Gr}(\frac{n+1}{2}, n)$,
   and complementary index sets $\{l_1, \dots, l_{(n-1)/2}\} = \{1, \dots, n\} \setminus
   \{k_1, \dots, k_{(n+1)/2}\}$, Lemma 3.3 claims that up to a common nonzero factor,
   $$p_{k_1, \dots, k_{(n+1)/2}}(L^\perp)
     = (-1)^{\#(\{l_1, \dots, l_{(n-1)/2}\} \cap \{1, \dots, \frac{n+1}{2}\})}
       p_{l_1, \dots, l_{(n-1)/2}}(L).$$
   In the proof (line 551), after reducing to block form $(I, B)$ vs $(-B^{\mathsf{T}}, I)$, the
   author omits the shuffle permutation sign required to move the complementary columns into
   increasing order (and also swaps $\frac{n-1}{2}$ with $\frac{n+1}{2}$ in the block dimensions of
   $\mathcal{M}$). Already at $n = 5$ over $\mathbb{Q}$ (`CharZero ℚ`) on the open-torus
   Vandermonde Grassmannian $\zeta = (0, 1, 2, 3, 4)$ (which satisfies Assumption 3.2), both
   $2$-element subsets $\{1, 2\}$ and $\{1, 3\}$ (`0`-indexed `{0, 1}` and `{0, 2}`) intersect
   $\{1, 2, 3\}$ (`0`-indexed `{0, 1, 2}`) in $2$ elements, giving the same factor $(-1)^2 = +1$,
   whereas Laplace/Hodge duality gives opposite unshuffle signs ($1 + 2 = 3$ vs $1 + 3 = 4$).
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2407_07131.not_exists_plucker_dual_intersection_sign_odd` and
     `Papers.arxiv_2407_07131.not_exists_ne_zero_plucker_dual_intersection_sign_odd`
     (`Papers/arxiv_2407_07131/GrassmannianComparison.lean`), building on
     `Matrix.not_exists_plucker_vandermondeDual25_eq_inter_sign_mul_plucker_compl`
     (`PaperLib/LinearAlgebra/Grassmannian/PluckerDuality.lean`).
4. **Sharp amended theorem**:
   - `Papers.arxiv_2407_07131.exists_plucker_dual_unshuffle_sign_odd`,
     `Papers.arxiv_2407_07131.exists_plucker_dual_unshuffle_sign_odd_of_mul_transpose_eq_zero`, and
     `Papers.arxiv_2407_07131.exists_plucker_dual_neg_one_pow_sum_sub_odd`
     (`Papers/arxiv_2407_07131/GrassmannianComparison.lean`), proving over any field $F$ and for
     all odd $n$ that the exact relative sign is the unshuffle sign
     `Set.powersetCard.sign l = (-1) ^ ∑ r, ((ofFinEmbEquiv.symm l r : ℕ) - r)`.

---

### Note 2: Reversed Row/Column Indexing in the `DK21` Comparison (Section 3.2)

1. **Source location**: `polygon.tex`, Section 3.2, unnumbered displayed formula (lines 555–560).
2. **Mathematical issue & counterexample**:
   The unnumbered displayed formula in Section 3.2 writes the $(i, j)$-entry of the
   Dimakis–Korepanov (`DK21`, eq. (44)) odd-gon matrix as
   $$(-1)^i \frac{p_{a_{2j}, a_1, a_3, \dots, \hat{a}_{2i-1}, \dots, a_{n-2}, q}(L^\perp)}
                 {p_{a_1, a_3, \dots, a_{n-2}, q}(L^\perp)}$$
   and compares it entrywise with $(P_{a_2 \cdots a_{n-1}, a_1 \cdots a_{n-2}})_i^j$ from Section 3.1.
   However, `DK21` orders the input and output $(n - 3)$-simplices in **increasing order of their
   omitted vertex** ($\hat{a}_{2i-1}$ and $\hat{a}_{2j}$ for $i, j = 1, \dots, \frac{n-1}{2}$),
   whereas the Section 3.1 formula orders $(n - 3)$-simplices **lexicographically**, which reverses
   omitted-vertex order ($\hat{a}_{n - 2i}$ and $\hat{a}_{n + 1 - 2j}$, i.e. `Fin.rev` on both rows
   and columns). For $n = 5$, $q = 4$ (`0`-indexed), and $\zeta = (0, 1, 2, 3, 4) \in \mathbb{Q}^5$,
   the $(0, 0)$-entry of the Section 3.2 formula is $\frac{3}{2}$, while the $(0, 0)$-entry of the
   Section 3.1 formula is $\frac{1}{2}$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2407_07131.dk21Matrix_ne_oddPachnerMatrixSquare_five_rat` and
     `Papers.arxiv_2407_07131.dk21Matrix_ne_oddPachnerMatrixSquare_matrix_five_rat`
     (`Papers/arxiv_2407_07131/GrassmannianComparison.lean`).
4. **Sharp amended theorem**:
   - `Papers.arxiv_2407_07131.dk21Matrix_rev_eq_pachnerMatrix`,
     `Papers.arxiv_2407_07131.dk21Matrix_rev_eq_pachnerMatrix_of_mul_transpose_eq_zero`, and
     `Papers.arxiv_2407_07131.dk21Matrix_submatrix_rev_eq_oddPachnerMatrixSquare`
     (`Papers/arxiv_2407_07131/GrassmannianComparison.lean`), proving that conjugating both rows
     and columns of `dk21Matrix` by `Fin.rev` yields `oddPachnerMatrixSquare` identically for all
     odd $n \ge 3$ over any field $F$.

---

### Note 3: Ambient vs Base-Field Linear Independence in Proposition 4.6 and Step 3 Right-Cancellation

1. **Source location**: `polygon.tex`, Section 4, Step 3
   (lines 575–577) and Proposition 4.6 (lines 834–879).
2. **Mathematical issue & counterexample**:
   Proposition 4.6 states that the $N = \frac{\lfloor(n-1)/2\rfloor(\lfloor(n-1)/2\rfloor + 1)}{2}$
   vectors $f^{(n)}_{1 \cdots \hat{i} \cdots \hat{j} \cdots n} \in F^n$ associated to the initial
   triangulation of the $n$-gon are linearly independent, and Step 3 (lines 576, 879) uses this to
   right-cancel $(M_{\mathrm{LHS}} - M_{\mathrm{RHS}}) F_{\mathrm{init}} = 0$.
   - Over **any** ambient field $E$ containing pairwise distinct $\zeta_1, \dots, \zeta_n \in E$
     (whether $E = \mathbb{Q}$ with concrete coordinates or $E = F_0(\zeta_1, \dots, \zeta_n)$ with
     formal variables, where the entries of $M_{\mathrm{LHS}} - M_{\mathrm{RHS}}$ live!), every
     vector $f^{(n)}_s \in E^n$ lies in $L^\perp$ (Proposition 4.2), which has $E$-dimension
     $n - \lfloor n / 2 \rfloor$. Whenever $n \ge 7$,
     $$N = \frac{\lfloor(n-1)/2\rfloor(\lfloor(n-1)/2\rfloor + 1)}{2} > n - \lfloor n / 2 \rfloor$$
     (e.g. $N = 6 > 4 = \dim_E L^\perp$ for $n = 7$, and $N = 10 > 9 = \dim_E E^9$ for $n = 9$), so
     the initial vectors are **always $E$-linearly dependent** for $n \ge 7$ and cannot right-cancel
     matrices with rational-function entries in $E$.
   - In lines 845–876, the author's proof treats the scalars $\lambda_{n+1-2k, n+2-2l}$ as
     $\zeta$-independent constants and extracts rational-function pole coefficients, which actually
     proves **$F_0$-linear independence over the constant base field $F_0$** inside
     $F_0(\zeta_1, \dots, \zeta_n)^n$ (`[CharZero F₀]`), rather than $F_0(\zeta_1, \dots, \zeta_n)$-linear
     independence.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2407_07131.not_linearIndependent_initialTriangulation_simplexVector` (for all $n \ge 7$,
     any `[Field F]`, and any injective $\zeta : \mathrm{Fin}\,n \to F$),
     `Papers.arxiv_2407_07131.not_linearIndependent_initialTriangulation_simplexVector_genericZeta` (over
     $\mathrm{Frac}(F_0[X_0, \dots, X_{n-1}])$ for all $n \ge 7$),
     `Papers.arxiv_2407_07131.not_linearIndependent_initialTriangulation_simplexVector_seven_rat` ($n = 7$
     over $\mathbb{Q}$), and
     `Papers.arxiv_2407_07131.not_linearIndependent_initialTriangulation_simplexVector_genericZeta_seven`
     ($n = 7$ over $\mathrm{Frac}(\mathbb{Q}[X_0, \dots, X_6])$)
     (`Papers/arxiv_2407_07131/Vectors.lean`).
4. **Sharp amended theorems**:
   - **Ambient $F$-linear independence iff $n \in \{5, 6\}$**:
     `Papers.arxiv_2407_07131.linearIndependent_initialTriangulation_simplexVector_of_le_six` and
     `Papers.arxiv_2407_07131.linearIndependent_initialTriangulation_simplexVector_iff`
     (`Papers/arxiv_2407_07131/Vectors.lean`).
   - **Constant base-field $F_0$-linear independence for all $n \ge 5$ at formal variables**:
     `Papers.arxiv_2407_07131.linearIndependent_baseField_initialTriangulation_simplexVector_genericZeta`
     and `Papers.arxiv_2407_07131.finrank_baseField_span_initialTriangulation_simplexVector_genericZeta`
     (`Papers/arxiv_2407_07131/Vectors.lean`).
   - **Step 3 unconditional right-cancellation & Theorem 3.1 for all $n \ge 5$**:
     Replacing `simplexVector` in Step 3 by the symmetric bivariate Vandermonde invariant
     `Papers.arxiv_2407_07131.simplexSymBivar` of degree $< \lfloor(n-1)/2\rfloor$ in each omitted vertex
     gives an $F$-linearly independent, Pachner-intertwined square basis on
     `initialTriangulation n` (`Papers.arxiv_2407_07131.isUnit_det_initialTriangulation_simplexSymBivar`,
     `Papers.arxiv_2407_07131.linearIndependent_initialTriangulation_simplexSymBivar`), proving Theorem 3.1
     (`Papers.arxiv_2407_07131.polygon_equation_main`, characteristic-free over any `[Field F]`)
     unconditionally for all $n \ge 5$ (`Papers/arxiv_2407_07131/PolygonTheorem.lean`).

---

### Note 4: Transposed Printed LHS $3 \times 3$ Matrices in the Pentagon Example (Section 5.2)

1. **Source location**: `polygon.tex`, Section 5.2, line 959
   (left-hand side of the displayed $3 \times 3$ pentagon equation, lines 958–964).
2. **Mathematical issue & counterexample**:
   In line 959, the two printed left-hand $3 \times 3$ matrices
   $$\begin{pmatrix}
       \frac{\zeta_3-\zeta_2}{\zeta_5-\zeta_2} & \frac{\zeta_1-\zeta_2}{\zeta_5-\zeta_2} & 0 \\
       \frac{\zeta_3-\zeta_5}{\zeta_2-\zeta_5} & \frac{\zeta_1-\zeta_5}{\zeta_2-\zeta_5} & 0 \\
       0 & 0 & 1
     \end{pmatrix}
     \begin{pmatrix}
       1 & 0 & 0 \\
       0 & \frac{\zeta_4-\zeta_3}{\zeta_5-\zeta_3} & \frac{\zeta_1-\zeta_3}{\zeta_5-\zeta_3} \\
       0 & \frac{\zeta_4-\zeta_5}{\zeta_3-\zeta_5} & \frac{\zeta_1-\zeta_5}{\zeta_3-\zeta_5}
     \end{pmatrix}$$
   transpose/corrupt the active $2 \times 2$ blocks relative to the Section 5.1 formula for
   $P_{24,13}$ (line 910): their rows do not sum to $1$ (e.g. at
   $\zeta = (1, 2, 3, 4, 5) \in \mathbb{Q}^5$, row $1$ of the first matrix sums to $0 \ne 1$) and
   their product does not equal the right-hand product printed on lines 961–963. (Lines 929 and 936
   also contain minor prose slips writing "Pachner 2-3 move" and "tetrahedron" for a Pachner 2-2
   move on triangles.)
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2407_07131.pentagon_row_sum_printedLhs1_ne_one_rat` and
     `Papers.arxiv_2407_07131.pentagon_printedLhs_mul_ne_rhs_rat`
     (`Papers/arxiv_2407_07131/Examples.lean`).
4. **Sharp amended theorem**:
   - `Papers.arxiv_2407_07131.pentagon_lhs_mul_eq_rhs`,
     `Papers.arxiv_2407_07131.extendedMoveSeqMatrix_lhsMoves_five`, and
     `Papers.arxiv_2407_07131.extendedMoveSeqMatrix_rhsMoves_five`
     (`Papers/arxiv_2407_07131/Examples.lean`), proving that the true extended $3 \times 3$
     matrices `pentagonLhs1` and `pentagonLhs2` generated by the Section 5.1 formula for $P_{24,13}$
     satisfy `pentagonLhs1 ζ * pentagonLhs2 ζ = pentagonRhs1 ζ * pentagonRhs2 ζ * pentagonRhs3 ζ`
     over any field $F$ for all injective $\zeta : \mathrm{Fin}\,5 \to F$.

---

### Note 5: Sign Slip in the $3 \times 3$ Vandermonde Determinant Formula (Section 7, line 1133)

1. **Source location**: `polygon.tex`, Section 7.1, line 1133.
2. **Mathematical issue & counterexample**:
   Line 1133 writes
   $$V(i, j, k) = \begin{vmatrix} 1 & 1 & 1 \\ \zeta_i & \zeta_j & \zeta_k \\
     \zeta_i^2 & \zeta_j^2 & \zeta_k^2 \end{vmatrix}
     = (\zeta_i - \zeta_j)(\zeta_i - \zeta_k)(\zeta_j - \zeta_k).$$
   The determinant on the left actually equals
   $(\zeta_j - \zeta_i)(\zeta_k - \zeta_i)(\zeta_k - \zeta_j) = -(\zeta_i - \zeta_j)(\zeta_i - \zeta_k)(\zeta_j - \zeta_k)$
   (for $\zeta = (0, 1, 2) \in \mathbb{Q}^3$, the determinant is $+2$ whereas the right-hand product
   is $-2$). Because every entry of $P_{246,135}$ in lines 1127–1131 is a homogeneous ratio
   $V(a, b, c) / V(2, 4, 6)$, the global $-1$ factor cancels in every entry, leaving lines
   1127–1131 unaffected.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2407_07131.vandermondeDet_three_ne_falling_prod_rat`
     (`Papers/arxiv_2407_07131/Examples.lean`).
4. **Sharp amended theorem**:
   - `Papers.arxiv_2407_07131.vandermondeDet_three_eq`,
     `Papers.arxiv_2407_07131.vandermondeDet_three_eq_neg_falling_prod`, and
     `Papers.arxiv_2407_07131.pachner33Matrix_eq_fallingVandermonde_ratio`
     (`Papers/arxiv_2407_07131/Examples.lean`).

## Source & Attribution

- **Title**: *A matrix solution to any polygon equation*
- **Author(s)**: Zheyan Wan
- **Copyright**: Copyright © 2024 Zheyan Wan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07131 (`arXiv:2407.07131v1`); DOI: https://doi.org/10.4310/ATMP.251120034604; Advances in Theoretical and Mathematical Physics, Vol. 29, Issue 7 (2025), pp. 1827-1855
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

1. **Layer 3 Reusable Foundation — `PaperLib/LinearAlgebra/Grassmannian/PluckerDuality.lean`**
   (`PaperLib/LinearAlgebra/Grassmannian`):
   - Characteristic-free dot-product orthogonal complement Grassmannian duality
     $\mathrm{Gr}_K(p, K^\iota) \simeq \mathrm{Gr}_K(q, K^\iota)$ (`Grassmannian.dotOrthogonalEquiv`,
     `Grassmannian.dotOrthogonalSubEquiv`), signed complementary Plücker minor duality with exact
     unshuffle sign `Set.powersetCard.sign` (`TauCeti.exists_plucker_eq_mul_sign_compl_plucker_compl`),
     dual Plücker algebra isomorphism (`Module.Grassmannian.pluckerDualAlgEquiv`), open-torus
     duality (`Grassmannian.inOpenTorus_dotOrthogonal_iff`), and $\mathrm{Gr}(2, 5)$ rational
     sign-sharpness counterexamples.
2. **`Papers/arxiv_2407_07131/Combinatorics.lean`** (Section 2):
   - Canonical $0$-indexed $(n - 3)$-simplices `Simplex n := Set.powersetCard (Fin n) (n - 2)` and
     omitted vertex pairs `OmittedPair n := Set.powersetCard (Fin n) 2`, simplicial precomplexes
     `triangulationComplex` and combinatorial-sphere bistellar flips
     (`PachnerMove.isCombinatorialSphere_triangulationComplex_apply_iff`), lexicographical simplex
     enumeration `triangulationEnum`, `initialTriangulation` (Section 2 initial pairs),
     `finalTriangulation`, bundled elementary moves `PachnerMove`, and explicit move paths
     `lhsMoves` (odd- and even-$n$ polygon equations, Section 2) and `rhsMoves` with confluence
     `applyMoves_lhsMoves_eq_rhsMoves`.
3. **`Papers/arxiv_2407_07131/Vectors.lean`** (Section 4.1 & Proposition 4.6):
   - Vandermonde matrix `vandermondeMatrix` and open-torus Grassmannian
     `vandermondeGrassmannian`, tuple functions `tupleG` / `tupleF` and order-free simplex vectors
     `simplexG` / `simplexVector`, Lemma 4.1 (`sum_simplexG_mul_pow_eq_zero`, vanishing power sums
     for $g^{(n)}$), Proposition 4.2 (`sum_simplexVector_mul_pow_eq_zero` and
     `simplexVector_mem_dotOrthogonal_vandermondeSubspace`, orthogonality of $f^{(n)}$ to $L$),
     Propositions 4.3 & 4.4 (`linearIndependent_simplexVector_simplexOmitting` and
     `finrank_span_simplexVector_simplexOmitting` over arbitrary `[Field F] [CharZero F]`), formal
     variables `genericZeta`, and complete disproofs and adjusted formulations for Proposition 4.6.
4. **`Papers/arxiv_2407_07131/PachnerMatrices.lean`** (Section 3.1):
   - Vandermonde determinants `vandermondeDet`, elementary Pachner matrices `pachnerMatrix`
     unifying the odd-$n$ (`pachnerMatrix_apply_odd`) and even-$n$ (`pachnerMatrix_apply_even`)
     Section 3.1 formulas, Lagrange product identity `pachnerMatrix_eq_lagrangeProd`, polynomial
     reproduction `sum_pachnerMatrix_mul_pow`, row-sum-one identity `row_sum_pachnerMatrix`,
     odd-$n$ square invertibility `isUnit_det_oddPachnerMatrixSquare`, triangulation-extended matrices
     `extendedPachnerMatrix`, and left-acting sequential products `extendedMoveSeqMatrix`.
5. **`Papers/arxiv_2407_07131/PolygonTheorem.lean`** (Theorem 3.1 & Section 4):
   - Proposition 4.5 (`pachnerMatrix_smul_inSimplex_simplexVector`,
     `pachnerMatrix_mul_simplexVector_odd`, `pachnerMatrix_mul_simplexVector_even`), sequential
     simplex-vector intertwining, symmetric bivariate Vandermonde basis `simplexSymBivar` &
     unconditional right-cancellation `isUnit_det_initialTriangulation_simplexSymBivar`, main
     $n$-gon matrix theorem `polygon_equation_main` (characteristic-free over any `[Field F]`, with
     formal-variable specialization `polygon_equation_genericZeta`, and odd/even matrix-shape
     specializations `polygon_equation_odd` / `polygon_equation_even`), and concrete intended-domain
     non-vacuity witnesses for $n = 5, 6, 7, 8$ over $\mathbb{Q}$ and
     $\mathrm{Frac}(\mathbb{Q}[X_0, \dots, X_{n-1}])$.
6. **`Papers/arxiv_2407_07131/GrassmannianComparison.lean`** (Section 3.2):
   - Odd-dimension complementary Grassmannians, multivector wedge Plücker expansions in
     $\bigwedge^{(n+1)/2} F^n$ and $\bigwedge F^n$, Assumption 3.2, disproof and unshuffle-sign
     repair of Lemma 3.3, and the `DK21` odd-gon matrix `dk21Matrix` with `Fin.rev`
     index-reversal specialization to `pachnerMatrix`.
7. **`Papers/arxiv_2407_07131/Examples.lean`** (Sections 5, 6, 7):
   - Explicit pentagon ($n = 5$, Pachner $2$-$2$), hexagon ($n = 6$, Pachner $2$-$3$), and heptagon
     ($n = 7$, Pachner $3$-$3$, including `(heptagonSixMatrix ζ).rank = 3` and the $4 \times 4$
     repeated-row Vandermonde identity) solutions bridged to the general framework, together with
     formalization notes disproofs and adjusted formulations for Section 5.2 (line 959) and Section 7 (line 1133).
