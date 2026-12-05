# Binary Bi-Braces and Applications to Cryptography (`arXiv:2404.09315v1`)

Lean 4 formalization of Roberto Civino and Valerio Fedele, *"Binary bi-braces and applications to
cryptography"* (`arXiv:2404.09315v1`), in `namespace Papers.arxiv_2404_09315` (umbrella module
`Papers/arxiv-2404.09315.lean`).

## Formalization Notes

The notes below record statement and proof discrepancies encountered while formalizing Roberto
Civino and Valerio Fedele, *"Binary bi-braces and applications to cryptography"*,
`arXiv:2404.09315v1` (`AutBiMinimalU.tex`), together with the
corresponding Lean 4 counterexamples and amended formulations in `namespace Papers.arxiv_2404_09315`.

---

### 1. Scalar Compatibility for Two-Sided $F$-Braces (Section 3.1, line 235; Section 4, Theorem 4.6, lines 538–542)

- **Source location**: `AutBiMinimalU.tex`, Section 3.1, line 235 (following Theorem 3.5), and
  Section 4, Theorem 4.6 (lines 538–542, dual skew-brace distributivity equation in the proof).
- **Source statement**: Line 235 notes that for a two-sided $F$-brace $(B, +, \circ)$ satisfying
  Eq. (7) inside Definition 3.3 ($\delta(a \circ b) = (a \circ (\delta b)) + (\delta - 1)a$), that
  condition is equivalent to full scalar compatibility
  $\delta(x \cdot y) = x \cdot (\delta y) = (\delta x) \cdot y$ of the associated radical
  $F$-algebra $(B, +, \cdot)$ where $x \cdot y = x \circ y - x - y$; lines 538–542 similarly deduce
  an $F$-algebra structure on $(R, +, \cdot)$ from a two-sided bi-skew $F$-brace.
- **Mathematical note**: Eq. (7) (inside Definition 3.3) is equivalent to *right* scalar
  compatibility $x \cdot (\delta y) = \delta(x \cdot y)$ (`smul_circ_right_iff_mul_smul`), whereas
  *left* scalar compatibility $(\delta x) \cdot y = \delta(x \cdot y)$ is equivalent to the
  symmetric right scalar brace law $\delta(x \circ y) = ((\delta x) \circ y) + (\delta - 1)y$
  (`smul_circ_left_iff_smul_mul`). Over any prime field $\mathbb{F}_p$ (in particular over
  $\mathbb{F}_2$), additive endomorphisms commute with scalar multiplication automatically, whereas
  over non-prime fields such as $\mathbb{F}_4$, Frobenius-semilinear multiplication yields a
  two-sided brace satisfying Eq. (7) on the right for which $(\delta x) \cdot y \neq
  \delta(x \cdot y)$.
- **Counterexample and amended formulation**:
  - Counterexample on $\mathbb{F}_4$: `exists_twoSidedBrace_smul_right_not_smul_left`
    (`Papers/arxiv-2404.09315/BraceEquivalences.lean`).
  - Amended statements: `TwoSidedFieldBraceOn`, `twoSidedFieldBraceEquivRadicalAlgebra`, and
    `BraceRing` (`BraceEquivalences.lean`), `IsTwoSidedFieldBrace`, `NilpotentCircleBrace`, and
    the $F$-algebra instances on `BraceRing` (`NilpotentClassTwo.lean`), and
    `nilpotentClassAtMostTwoAlgEquivTwoSidedBiSkewFieldBrace` (`BinaryEquivalences.lean`), with
    automatic specialization over $\mathbb{F}_2$ via `instIsTwoSidedFieldBraceZMod2`.

---

### 2. Translation Convention and Two-Sidedness in the Catino–Rizzo Summary (Section 3.1, lines 239–256)

- **Source location**: `AutBiMinimalU.tex`, Section 3.1, Theorem 3.6 (lines 239–247) and Remark 1
  (lines 249–256).
- **Source statement**: Theorem 3.6 associates to a (left) $F$-brace $(R, +, \circ)$ the subgroup
  of right circle translations $T_\circ(R) = \{\tau_y : x \mapsto x \circ y\}$ inside
  $\mathrm{AGL}(R)$, and Remark 1 states that on an $F$-vector space $R$, a regular subgroup
  $T_\circ < \mathrm{AGL}(R)$, an $F$-brace $(R, +, \circ)$, and an associative radical
  $F$-algebra $(R, +, \cdot)$ each uniquely determine the other two.
- **Mathematical note**: In a left $F$-brace $(R, +, \circ)$ whose circle group is non-abelian and
  not two-sided, left circle translations $x \mapsto a \circ x$ are affine transformations in
  $\mathrm{AGL}(R)$, whereas right circle translations $x \mapsto x \circ y$ lie in
  $\mathrm{AGL}(R)$ if and only if $(R, +, \circ)$ is a *right* $F$-brace; similarly, associative
  radical $F$-algebras correspond via $x \circ y = x + y + x \cdot y$ to *two-sided* $F$-braces
  rather than all left $F$-braces or all regular subgroups of $\mathrm{AGL}(R)$.
- **Counterexample and amended formulation**:
  - Counterexample on $\mathbb{F}_2^3$: `nonTwoSidedLeftF2Brace`,
    `nonTwoSidedLeftF2Brace_not_rightBrace`, `nonTwoSidedLeftF2Brace_rightTrans_not_mem_agl`, and
    `nonTwoSidedLeftF2Brace_not_from_radicalRing` (`Papers/arxiv-2404.09315/BraceEquivalences.lean`).
  - Amended statements: `fieldBraceEquivRegularAGL` and `fieldBrace_iso_iff_gl_conj` (using left
    translations for left $F$-braces), `rightFieldBraceEquivRegularAGL` (using right translations
    for right $F$-braces), and `twoSidedFieldBraceEquivRadicalAlgebra` (linking associative radical
    $F$-algebras with two-sided $F$-braces).

---

### 3. Non-Two-Sided Normalized Regular Subgroups of $\mathrm{AGL}(R)$ over General Fields (Section 3.3, Remark 3, lines 350–354)

- **Source location**: `AutBiMinimalU.tex`, Section 3.3, Remark 3 (lines 350–354).
- **Source statement**: Tailoring Theorem 3.7 to a finite-dimensional vector
  space $(R, +)$ over a field $F$, Remark 3 states that regular subgroups $T_\circ(R)$ of
  $\mathrm{AGL}(R)$ normalized by $T_+(R)$ are equivalent to *two-sided* bi-skew braces
  $(R, +, \circ)$ over $F$.
- **Mathematical note**: Over $\mathbb{F}_2$ for *elementary abelian* regular subgroups (`EARS`),
  commutativity of $\circ$ automatically forces two-sidedness, so the equivalence `EARS ≃ BBB`
  (`binaryBiBraceEquivDualNormEARS`) holds as stated. For general (non-abelian) regular subgroups
  of $\mathrm{AGL}(R)$ normalized by $T_+(R)$ over a field $F$ (already for $F = \mathbb{F}_3$),
  however, the corresponding bi-skew left $F$-brace need not satisfy right brace distributivity.
- **Counterexample and amended formulation**:
  - Counterexample on $\mathbb{F}_3^3$: `f3BiSkewNotTwoSided` and `f3BiSkewNotTwoSided_not_right`
    (`Papers/arxiv-2404.09315/BinaryEquivalences.lean`).
  - Amended statements: `biSkewFieldBraceEquivNormRegularAGL` (for general normalized regular
    subgroups of $\mathrm{AGL}_F(R)$ and bi-skew left $F$-braces) alongside
    `commNilpotentClassAtMostTwoAlgEquivNormAbelianRegularAGL` and `binaryBiBraceEquivDualNormEARS`.

---

### 4. Two-Sided Nondegeneracy vs. Horizontal Concatenation Rank (Section 4.1, Remark 4, lines 593–601)

- **Source location**: `AutBiMinimalU.tex`, Section 4.1, Remark 4 (lines 593–601).
- **Source statement**: A sequence $B_1, \dots, B_d$ of $m \times m$ matrices over a field $F$
  defines a nondegenerate bilinear map $\varphi : F^m \times F^m \to F^d$ (in the two-sided sense
  of Definition 4.2 at lines 456–467: $\forall x_2,\ \varphi(x_1, x_2) = 0 = \varphi(x_2, x_1)
  \implies x_1 = 0$) if and only if $\mathrm{rank}[B_1 \dots B_d] = m$.
- **Mathematical note**: Full row rank $\mathrm{rank}[B_1 \dots B_d] = m$ characterizes *left*
  nondegeneracy ($\forall x_2,\ \varphi(x_1, x_2) = 0 \implies x_1 = 0$). Two-sided nondegeneracy
  is equivalent in general to $\mathrm{rank}[B_1 \dots B_d\ B_1^t \dots B_d^t] = m$: for asymmetric
  matrices such as $B_1 = E_{12}$ on $F^2$ ($m = 2, d = 1$), $\varphi$ has trivial two-sided
  radical even though $\mathrm{rank}[B_1] = 1 < 2$. Whenever every $B_k$ is symmetric or
  skew-symmetric (including all binary alternating algebras in Section 5), left and right radicals
  coincide and $\mathrm{rank}[B_1 \dots B_d] = m$ holds.
- **Counterexample and amended formulation**:
  - Counterexample on $\mathbb{F}_2^2$: `nonSymmNondegB`, `isNondegenerateBilinMap_nonSymmNondegB`,
    and `rank_horizConcat_nonSymmNondegB` (`Papers/arxiv-2404.09315/NilpotentClassTwo.lean`).
  - Amended statements: `isNondegenerateBilinMap_matrixSeqBilin_iff_rank_bothConcat` (general
    equivalence) and `isNondegenerateBilinMap_matrixSeqBilin_iff_rank_horizConcat` (symmetric /
    skew-symmetric specialization).

---

### 5. Reflexivity and Nonzero Unit Scaling in the Uni-Dimensional $R^2$ Automorphism Theorem over General Fields (Section 4.1, Theorem 4.15, lines 764–777)

- **Source location**: `AutBiMinimalU.tex`, Section 4.1, Theorem 4.15 (lines 764–773, and lines
  775–777).
- **Source statement**: For an algebra $(R, +, \cdot_\varphi)$ of nilpotency class two over an
  arbitrary field $F$ on $R = F^m \oplus F^d$ with uni-dimensional $R^2 = \langle(0, b)\rangle$ and
  defining matrices $B_1, \dots, B_d \in \langle B \rangle$, $\mathrm{rank}(B) = m$, and
  $\begin{bmatrix} A & C \\ 0 & D \end{bmatrix} \in \mathrm{GL}(F^m \oplus F^d)$ is an automorphism
  of $R$ if and only if $A B A^t = B$ and $b D = b$.
- **Mathematical note**: First, as in Item 4, $\mathrm{rank}(B) = m$ requires left and right
  orthogonality to agree (e.g., $B$ symmetric or skew-symmetric). Second, over any field $F$ with
  $|F| > 2$, self-congruence of the one-dimensional subspace $\langle B \rangle$ permits a shared
  unit scalar $c \in F^\times$ such that $A B A^t = c B$ and $b D = c b$ (since
  $\varphi(x_1 A, x_2 A) = c\,\varphi(x_1, x_2) = \varphi(x_1, x_2) D$). Over $F = \mathbb{F}_2$,
  $F^\times = \{1\}$, so $c = 1$ is forced and Corollary 5.2 holds verbatim.
- **Counterexample and amended formulation**:
  - Counterexample on $\mathbb{F}_3^2 \oplus \mathbb{F}_3^1$ (with skew-symmetric full-rank
    $B_0 = J_2$ and $c = 2 \in \mathbb{F}_3^\times$): `unidimCharThreeB`, `unidimCharThreeA`,
    `unidimCharThreeD`, `unidimCharThree_isMulHom`, and `unidimCharThree_ne_congruence`
    (`Papers/arxiv-2404.09315/MatrixCongruence.lean`).
  - Amended statements: `rank_eq_of_unidim_refl`, `isMulHom_blockUpper_unidim_iff`, and
    `isMulHom_blockUpper_unidim_iso_iff` over arbitrary fields $F$, together with the exact $c = 1$
    specializations over $\mathbb{F}_2$ (`isMulHom_blockUpper_unidim_zmod2_iff` and
    `isMulHom_blockUpper_unidim_iso_zmod2_iff`).

---

### 6. Isomorphism Transporter Matrix in the Rank-6 Example on $\mathbb{F}_2^6 \oplus \mathbb{F}_2^2$ (Section 5.2, Example 5.4, lines 857–863)

- **Source location**: `AutBiMinimalU.tex`, Section 5.2, Example 5.4 (lines 857–863).
- **Source statement**: Lines 862–863 state that the set of isomorphisms between the binary
  alternating algebra defined by $(B, B)$ ($R_1^2 = \langle(0, (1, 1))\rangle$) and the binary
  alternating algebra defined by $(0, B)$ ($R_2^2 = \langle(0, (0, 1))\rangle$) is determined by
  $\mathrm{Sp}(B)$ and the two-element set
  $\left\{\begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix},
  \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}\right\}$.
- **Mathematical note**: Under the paper's right row-vector convention $b_1 D = b_2$ from Remark 5
  (line 850), $(1, 1)\begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix} = (1, 0) \neq
  (0, 1)$ (and $(0, 1)\begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix} = (0, 1) \neq (1, 1)$), so
  $\begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ stabilizes $(0, 1)$ rather than transporting
  $(1, 1)$ to $(0, 1)$. The two matrices in $\mathrm{GL}_2(\mathbb{F}_2)$ satisfying
  $(1, 1) D = (0, 1)$ are $\begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$ and
  $\begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix}$.
- **Counterexample and amended formulation**:
  - Disproof for $\begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ in both directions:
    `gl2ShearUpper_not_ex54_iso` (`Papers/arxiv-2404.09315/UniDimAltAlg.lean`).
  - Repaired transporter set: `ex54_iso_transporter_eq` (`UniDimAltAlg.lean`).

---

### 7. Block-Count Subscript in the `BAA` Restatement of the Defining-Matrix Theorem (Section 5.3, Theorem 5.5, lines 890–898)

- **Source location**: `AutBiMinimalU.tex`, Section 5.3, Theorem 5.5 (items `(i)`–`(iii)`, lines
  890–898).
- **Source statement**: For $m \times d$ matrices $\Theta_1, \dots, \Theta_m$ over $\mathbb{F}_2$,
  condition `(iii)` writes "$\Theta_1, \dots, \Theta_d$ are linearly independent",
  whereas Theorem 3.11 (line 394) writes "$\Theta_1, \dots, \Theta_m$ are linearly
  independent" and the proof at line 903 equates `(iii)` to $\mathrm{rank}[B_1 \dots B_d] = m$.
- **Mathematical note**: There are $m$ block matrices $\Theta_1, \dots, \Theta_m$; when $d < m$,
  linear independence of the first $d$ blocks $\Theta_1, \dots, \Theta_d$ does not imply linear
  independence of $\Theta_1, \dots, \Theta_m$ or $\ker(\lambda) = 0 \oplus \mathbb{F}_2^d$.
- **Counterexample and amended formulation**:
  - Counterexample on $\mathbb{F}_2^4 \oplus \mathbb{F}_2^1$ ($m = 4, d = 1$,
    $B_0 = \mathrm{diag}(J_2, 0_2)$): `thetaPrefixCounterexample`,
    `thetaPrefixCounterexample_prefix_linearIndependent`,
    `thetaPrefixCounterexample_not_linearIndependent`, and `thetaPrefixCounterexample_no_socle_brace`
    (`Papers/arxiv-2404.09315/DefiningMatrix.lean`).
  - Amended statements: `isDefiningMatrix_iff_altBinSubmodule_and_nondegenerate` and
    `isDefiningMatrix_iff_altBinSubmodule_and_rank_eq` (`DefiningMatrix.lean`).

---

### 8. Direct-Sum Automorphism Characterizations (Section 5.4, Theorems 5.7 and 5.8, lines 967–1044)

Three distinct subtleties arise in Section 5.4 (Theorems 5.7 and 5.8):

1. **Decomposable algebras with $\dim_{\mathbb{F}_2}(R^2) \ge 2$ (lines 967–985 and Theorem 5.7,
   lines 1007–1018)**:
   - **Source statement**: From the cross-brick orthogonality identity
     $\forall i \neq l,\ x_i g_{i,j} \cdot_\varphi y_l g_{l,j} = 0$ (line 964), the
     annihilator-membership condition (line 968) infers that for each $i \neq l$ either every
     $z g_{i,j}$ or every $z g_{l,j}$ lies in $\mathrm{Ann}(R)$, and the zero-block condition
     (line 975) infers $A_{i,j} = 0$ or $A_{l,j} = 0$, yielding a single nonzero block
     $A_{j\pi, j}$ per column in Theorem 5.7.
   - **Mathematical note**: When $\dim_{\mathbb{F}_2}(R^2) \ge 2$ and $\varphi$ splits as an
     orthogonal sum of two symplectic planes ($R = \mathbb{F}_2^4 \oplus \mathbb{F}_2^2$ with
     $B_0 = \mathrm{diag}(J_2, 0_2)$, $B_1 = \mathrm{diag}(0_2, J_2)$, $R^2 = \mathrm{Ann}(R)$), an
     automorphism of $R \oplus R$ can fix the first hyperbolic plane within each brick while
     swapping the second hyperbolic plane between bricks $0$ and $1$, leaving all four blocks
     $A_{i,j}$ nonzero of rank $2$.
   - **Counterexample and amended formulation**: `decomposableDirectSumCounterexample`
     (`Papers/arxiv-2404.09315/DirectSumAutomorphisms.lean`); exact general characterization
     `isMulHom_directSumRowEquiv_iff` (`DirectSumFoundations.lean`), sufficiency of block-monomial
     automorphisms `isMulHom_directSum_of_blockMonomial` and `isMulHom_directSum_of_blockAut`,
     uni-dimensional characterization `directSumAut_homogeneous_unidim_iff`, and repaired
     endomorphism-dichotomy characterization `directSumAut_blockMonomial_iff_of_endoDichotomy`.

2. **Individual block invertibility when $R^2 \subsetneq \mathrm{Ann}(R)$ (Theorem 5.7 item (1),
   line 1015, and Theorem 5.8 proof, line 1043)**:
   - **Source statement**: Theorem 5.7 item (1) states $g_{j\pi, j} \in \mathrm{Aut}(R, +,
     \cdot_\varphi)$ (and line 1043 in the proof of Theorem 5.8 states that $g_{j\pi, j}$ is
     invertible).
   - **Mathematical note**: Even when $\dim_{\mathbb{F}_2}(R^2) = 1$ (so $A_{j\pi, j} \in
     \mathrm{Sp}(\varphi)$ is invertible and $A_{i\pi, j} = 0$ for $i \neq j$), if
     $R^2 \subsetneq \mathrm{Ann}(R)$ ($d \ge 2$), off-diagonal blocks $D_{i\pi, j}$ only annihilate
     $R^2$ rather than all of $\mathrm{Ann}(R)$. Swapping a complementary annihilator coordinate
     between two bricks yields an automorphism of $R \oplus R$ in which every individual
     $(m + d) \times (m + d)$ block $g_{i,j}$ is singular, while global invertibility of
     $D = [D_{i,j}]$ and $b D_{j\pi, j} = b$ still hold. Conversely, whenever
     $R^2 = \mathrm{Ann}(R)$ (in particular whenever $d = 1$), $D_{i\pi, j} = 0$ for $i \neq j$ and
     every active block $g_{j\pi, j}$ is invertible.
   - **Counterexample and amended formulation**: `annihilatorSwapDirectSumCounterexample`
     (`DirectSumAutomorphisms.lean`); uni-dimensional characterizations `directSumAut_unidim_iff`
     and `directSumAut_homogeneous_unidim_iff` (requiring global invertibility of $D$ without
     forcing individual $D_{j\pi, j}$ to be invertible), together with maximal-socle block
     invertibility `isUnit_dsBlock_of_square_eq_annihilator` and
     `squareSubmodule_eq_annihilator_of_fin_one`.

3. **Row-index subscript in Theorem 5.8 (lines 1030–1033)**:
   - **Source statement**: Quantifying over all $1 \le i, j \le h$, Theorem 5.8
     writes $A_{j\pi, j} B_j A_{j\pi, j}^t = B_i$ and
     $b_i D_{j\pi, j} = b_j$ in item (1), and $b D_{i\pi, j} = 0$ in item (2).
   - **Mathematical note**: Because $g_{j\pi, j}$ maps brick $R_{j\pi}$ to brick $R_j$, item (1)
     concerns row index $j\pi$ rather than an arbitrary $i$ (so $B_i, b_i$ should read
     $B_{j\pi}, b_{j\pi}$, and $b$ in item (2) should read $b_{i\pi}$). When $b_0 \neq b_1$, no
     permutation $\pi$ satisfies $\forall i, j,\ b_i D_{j\pi, j} = b_j$ even for the identity
     automorphism $G = I$.
   - **Counterexample and amended formulation**: `thm58RowTypo_hypotheses` and
     `thm58RowTypo_not_forall_i_j`, repaired in `directSumAut_unidim_iff`
     (`DirectSumAutomorphisms.lean`).

## Source & Attribution

- **Title**: *Binary bi-braces and applications to cryptography*
- **Author(s)**: Roberto Civino, Valerio Fedele
- **Copyright**: Copyright © 2024 Roberto Civino, Valerio Fedele (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09315 (`arXiv:2404.09315v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes Sections 2–6 of `arXiv:2404.09315v1`, including:
  - **Section 2**: Substitution-permutation networks (`spnRound`, `spnEncrypt`), brick-parallel
    confusion layers (`parallelPerm`), classical XOR differential propagation across diffusion and
    key-addition layers (`diffProb_linear`, `keyAdd_diff_eq`), dual normalization, and alternative
    $\circ$-differential propagation across diffusion and key-addition layers
    (`BinaryBiBraceStr.key_add_diff_circ`, `circDiffProb_aut`,
    `keyAddCircDiffProb_eq_half_of_unidim`).
  - **Section 3**: Skew braces (`SkewLeftBrace`), left braces (`LeftBrace`), bi-skew braces
    (`IsBiSkewBrace`), right and two-sided braces (`IsRightBrace`, `IsTwoSidedBrace`), $F$-braces
    (`IsFieldBrace`, `IsTwoSidedFieldBrace`), radical rings (`IsRadicalRing`), nilpotent rings and
    algebras of class two (`IsNilpotentClassAtMostTwo`, `IsNilpotentClassTwo`), the known
    equivalences of Caranti–Dalla Volta–Sala, Rump, Catino–Rizzo, Caranti, Childs, and
    Stefanello–Trappeniers, the binary cryptographic families `BinaryBiBraceStr`,
    `BinaryAltAlgStr`, and `DualNormEARS` with their elementwise bijections, $\mathrm{GL}(R)$
    conjugacy transport, automorphism-group coincidences (`autBinaryBiBrace_eq_autBinaryAltAlg`,
    `autBinaryBiBrace_eq_glSubgroup_inf_autCirc`), and the $\lambda$-homomorphism and
    defining-matrix characterization (`IsDefiningMatrix`).
  - **Section 4**: Structure of nilpotent $F$-algebras of class two via two-sided nondegenerate
    vector-valued bilinear maps (`assocBilinMap`, `BilinProdAlg`, `bilinProdAlgEquivOfIsCompl`),
    equivalence with two-sided bi-skew $F$-braces (`NilpotentCircleBrace`, `BraceRing`), coordinate
    defining matrix sequences (`MatrixSeqAlg`), $\dim_F R^2 = \dim_F \langle B_1, \dots, B_d
    \rangle$ (`finrank_squareSubmodule_matrixSeqAlg`), equivalence of algebra isomorphism, bilinear
    equivalence, and matrix-space congruence (`matrixSeqAlg_iso_tfae`), block upper-triangular
    automorphisms (`exists_blockUpper_of_nonUnitalAlgEquiv`), the uni-dimensional $R^2$ case, and
    concrete $\mathbb{F}_2^3$ and $\mathbb{F}_2^8$ examples.
  - **Section 5 & Section 6**: Characterization of defining matrices of binary alternating algebras
    as symmetric zero-diagonal matrices in $\Lambda_m$ (`altBinSubmodule`), congruence and even-rank
    classification over $\mathbb{F}_2$ (`even_rank_of_mem_altBinSubmodule`,
    `isCongruent_iff_rank_eq`), symplectic groups (`sympGroup`), the semidirect-product
    automorphism group $(\mathrm{Sp}(\varphi) \times \mathrm{Fix}(b)) \ltimes
    \mathbb{F}_2^{m \times d}$ (`spFixSemidirectMulEquiv`, `spFixSemidirectAlgAutMulEquiv`) and
    single isomorphism class (`nonempty_algEquiv_of_unidim_alt`,
    `nonempty_algEquiv_of_unidim_alt_abstract`) when $\dim_{\mathbb{F}_2}(R^2) = 1$, the binary
    alternating algebra version of the defining-matrix theorem and its $4 \times 16$ example,
    homogeneous and heterogeneous direct-sum automorphism characterizations
    (`directSumAut_unidim_iff`, `directSumAut_homogeneous_unidim_iff`,
    `directSumAut_blockMonomial_iff_of_endoDichotomy`), and the algebraic non-propagation theorem
    for full-support and block-MDS diffusion layers (`not_directSumAut_of_all_blocks_nonzero`,
    `not_directSumAut_of_all_dsBlock_isUnit`). Qualitative remarks in Section 6 summarizing
    external empirical S-box experiments are prose commentary rather than mathematical theorems.
- **Statement discrepancies**: Eight statement or proof discrepancies in `arXiv:2404.09315v1`
  (covering two-sided scalar compatibility over non-prime fields, left vs. right translation
  conventions in Catino–Rizzo, non-two-sided bi-skew braces over $\mathbb{F}_3$, two-sided vs.
  left matrix-concatenation rank, unit scaling in uni-dimensional $R^2$ automorphisms over fields
  with $|F| > 2$, a shear matrix entry in Example 5.4, a subscript $d$ vs. $m$ in Theorem 5.5, and
  decomposable / non-maximal-socle / row-index refinements in Section 5.4) are documented with
  compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2404.09315/Foundations.lean` | SPN block ciphers, classical differential probabilities, skew/two-sided/$F$-braces, radical and class-two nilpotent rings, `BinaryBiBraceStr`, `BinaryAltAlgStr`, `DualNormEARS`, and the Heisenberg witness on $\mathbb{F}_2^3$. |
| `Papers/arxiv-2404.09315/BraceEquivalences.lean` | Rump's radical-ring correspondence, Catino–Rizzo and Caranti–Dalla Volta–Sala $\mathrm{AGL}(R)$ equivalences, Caranti's holomorph theorem, and Childs / Stefanello–Trappeniers bi-skew nilpotency criteria. |
| `Papers/arxiv-2404.09315/DefiningMatrix.lean` | $\lambda$-map block representations, defining-matrix characterization $\Theta = [\Theta_1 \dots \Theta_m]$, equivalence with alternating matrix families $B_1, \dots, B_d \in \Lambda_m$, and the $4 \times 16$ example on $\mathbb{F}_2^4 \oplus \mathbb{F}_2^4$. |
| `Papers/arxiv-2404.09315/BinaryEquivalences.lean` | Elementwise bijections `BinaryBiBraceStr ≃ BinaryAltAlgStr ≃ DualNormEARS`, $\mathrm{GL}(R)$ conjugacy transport, automorphism-group equalities, arbitrary-field generalizations, and $\ker(\lambda) = \mathrm{Soc}(R) = \mathrm{Ann}(R)$. |
| `Papers/arxiv-2404.09315/SkewSymmMatrices.lean` | Subspace $\Lambda_m$ of alternating binary matrices, congruence action, even-rank theorem, congruence classification by rank, symplectic groups $\mathrm{Sp}(B)$, transporter sets, and standard anti-diagonal matrices. |
| `Papers/arxiv-2404.09315/NilpotentClassTwo.lean` | Two-sided nondegenerate bilinear maps associated to class-two nilpotent $F$-algebras, direct-sum decomposition $V \oplus \mathrm{Ann}(R)$, two-sided bi-skew $F$-brace correspondence, defining matrix sequences, and $\dim_F R^2$. |
| `Papers/arxiv-2404.09315/MatrixCongruence.lean` | Bilinear equivalence, matrix-space congruence, algebra isomorphism classification, block upper-triangular automorphisms, uni-dimensional $R^2$ specialization over $F$ and $\mathbb{F}_2$, and concrete $\mathbb{F}_2^8$ / $\mathbb{F}_3^3$ examples. |
| `Papers/arxiv-2404.09315/UniDimAltAlg.lean` | Defining matrices in $\Lambda_m$, alternative $\circ$-differential propagation probabilities, semidirect-product automorphism group $(\mathrm{Sp}(\varphi) \times \mathrm{Fix}(b)) \ltimes \mathbb{F}_2^{m \times d}$, single isomorphism class for $\dim_{\mathbb{F}_2}(R^2) = 1$, and $\mathbb{F}_2^6 \oplus \mathbb{F}_2^2$ examples. |
| `Papers/arxiv-2404.09315/DirectSumFoundations.lean` | Parallel direct-sum binary alternating algebras and binary bi-braces, coordinatewise socle/annihilator/square decompositions, shuffle conjugation $\beta$, and general block-matrix endomorphism criteria. |
| `Papers/arxiv-2404.09315/DirectSumAutomorphisms.lean` | Block-monomial sufficiency, uni-dimensional heterogeneous and homogeneous direct-sum automorphism characterizations, maximal-socle block invertibility, rank-dichotomy characterization, counterexamples, and MDS diffusion countermeasures. |
