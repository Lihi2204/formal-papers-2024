# Scalar Products and Left LCD Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Nabil Bennenni and André Leroy,
> *Scalar products and Left LCD codes*,
> arXiv math.RA (2024),
> `arXiv:2411.09829v1` (staged LaTeX source in `main.tex`).

## Formalization Notes

The notes below record statement discrepancies and minor typographical misprints identified while
formalizing Nabil Bennenni and André Leroy, *Scalar products and Left LCD codes* (`arXiv:2411.09829v1`,
`main.tex`). All Lean declarations referenced below live inside
`namespace Papers.arxiv_2411_09829`.

1. **Example 2.5 (`main.tex` line 378, `(2, 2)` entry of the final $2 \times 2$ product)**:
   - *Source text*: In the penultimate step (line 370), the $(1, 1)$ entry before applying the
     cyclic shift $\varphi\bigl(\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}\bigr) =
     \begin{smallmatrix} b & c \\ d & a \end{smallmatrix}$ is computed as $dd' + ab'$, whereas the
     final displayed matrix (line 378) prints $dd' + cb'$ in position $(2, 2)$.
   - *Resolution*: `Matrix.cyclicEntryShift2AddEquiv_transportedMul` proves the exact $(2, 2)$ entry
     `d * d' + a * b'`.

2. **Corollary 2.11 (`main.tex` line 533, inverse vs. forward maps for $C = {}^{⊥*} C$)**:
   - *Source text*: The second sentence states that if $C = {}^{⊥*} C$, then
     $\varphi_{1,n}(C) = \varphi_{n,1}(C^t)^\perp$.
   - *Resolution*: By Proposition 2.10(2),
     $\varphi_{1,n}^{-1}({}^{⊥*} C) = \varphi_{n,1}^{-1}(C^t)^\perp$, so $C = {}^{⊥*} C$ is
     equivalent to $\varphi_{1,n}^{-1}(C) = \varphi_{n,1}^{-1}(C^t)^\perp$
     (`Matrix.selfDual_genLeftStarOrth_iff`), whereas the un-inverted identity
     $\varphi_{1,n}(C) = \varphi_{n,1}(C^t)^\perp$ characterizes $C = {}^{⊥\circ} C$
     (`Matrix.selfDual_genLeftCircOrth_iff`). `Matrix.corollary_2_11_leftStar_counterexample`
     constructs a $1$-dimensional linear code over $\mathbb{F}_4$ (`GaloisField 2 2`) of length $2$
     satisfying $C = {}^{⊥*} C$ while $\varphi_{1,2}(C) \neq \varphi_{2,1}(C^t)^\perp$.

3. **Examples 2.12 (`main.tex` lines 542–545, middle term and $\circ$ vs. $*$ pairing)**:
   - *Source text*: With $\varphi_{1,3}(a_1, a_2, a_3) = (\lambda a_3, a_1, a_2)$ and
     $\varphi_{3,1}(b_1, b_2, b_3)^t = (b_2, b_1, b_3)^t$, the scalar product is written
     $\lambda a_3 b_2 + a_1 b_2 + a_2 b_3$ (line 543), and for $C = \langle (1, 0, 1), (\alpha, 1, 0) \rangle$
     over $\mathbb{F}_4$ with $\lambda = \alpha$, $(C)^{*,\perp}$ is stated to be
     $\{(x, \alpha^2 x, \alpha x) \mid x \in \mathbb{F}_4\}$ (line 544).
   - *Resolution*: Evaluating $(\lambda a_3, a_1, a_2) \cdot (b_2, b_1, b_3)^t$ yields
     $\lambda a_3 b_2 + a_1 b_1 + a_2 b_3$ (`Matrix.genCircDot_example212`), which corresponds to
     the un-inverted $\circ$-pairing `Matrix.genCircDot` whose right orthogonal is indeed
     $\{(x, \alpha^2 x, \alpha x) \mid x \in \mathbb{F}_4\}$ (`Matrix.genRightCircOrth_example212`).
     Under the inverted $*$-pairing `Matrix.genStarDot`, the right orthogonal is
     $\{(x, \alpha x, \alpha x) \mid x \in \mathbb{F}_4\}$ (`Matrix.genRightStarOrth_example212`).

4. **Proposition 2.13(2), (3), (3'), and (4) (`main.tex` lines 589, 597–604, and 675)**:
   - *Source text*: Line 589 writes $a * b^t = \sum_r a_r \theta^{r-1}(b_r)$ and
     $a \circ b^t = \sum_r a_r \theta^{1-r}(b_r)$; Proposition 2.13(2) states $x * y^t = x \cdot \varphi(y)$;
     Proposition 2.13(3)–(3') write $C \subseteq ({}^{⊥*} C^t)^{*⊥}$ and
     $C \subseteq ({}^{⊥\circ} C^t)^{\circ⊥}$; and Proposition 2.13(4) states
     ${}^{⊥*} C = \varphi(C^t)^\perp$ and $C^\perp = \varphi(C^{*⊥})$ (cf. $\varphi^{-1}(C^\perp) = C^{*⊥}$
     on line 675).
   - *Resolution*: Under Section 2's definitions $A \circ B = \varphi^{-1}(\varphi(A)\varphi(B))$ and
     $A * B = \varphi(\varphi^{-1}(A)\varphi^{-1}(B))$ with $\varphi_{1,n} = \mathrm{id}$ and
     $\varphi_{n,1}(b_1, \dots, b_n)^t = (b_1, \theta(b_2), \dots, \theta^{n-1}(b_n))^t$, the
     $\circ$-pairing equals $x \circ y^t = \sum_{r=1}^n x_r \theta^{r-1}(y_r) = x \cdot \varphi(y)$
     (`Matrix.autCircDot_eq_sum`, `Matrix.autCircDot_eq_dotProduct`), whereas the $*$-pairing uses
     $\theta^{1-r}$: $x * y^t = \sum_{r=1}^n x_r \theta^{1-r}(y_r) = x \cdot \varphi^{-1}(y)$
     (`Matrix.autStarDot_eq_sum`, `Matrix.autStarDot_eq_dotProduct`), and Proposition 2.13(4)
     becomes ${}^{⊥*} C = (\varphi^{-1}(C^t))^\perp$ and $C^\perp = \varphi^{-1}(C^{*⊥})$, i.e.
     $C^{*⊥} = \varphi(C^\perp)$ (`Matrix.leftStarOrth_eq_leftDotOrth_symm_image`,
     `Matrix.rightDotOrth_eq_symm_image_rightStarOrth`,
     `Matrix.rightStarOrth_coe_eq_image_euclideanDual`). When $\theta$ is involutive (such as
     Frobenius on $\mathbb{F}_4$ or $\mathbb{F}_9$), $\theta^{-1} = \theta$ so the un-inverted
     identities hold (`Matrix.autStarDot_eq_dotProduct_of_involutive`,
     `Matrix.leftStarOrth_eq_leftDotOrth_image_of_involutive`,
     `Matrix.rightDotOrth_eq_image_rightStarOrth_of_involutive`). Over $\mathbb{F}_8$
     (`GaloisField 2 3`) with Frobenius $\theta(z) = z^2$ (of order $3$),
     `Matrix.prop_2_13_two_counterexample` and `Matrix.prop_2_13_four_counterexample` show that the
     un-inverted statements in (2) and (4) do not hold. In (3)–(3'), the double orthogonals act on
     row subsets $C \subseteq R^n$ (`Matrix.subset_rightStarOrth_leftStarOrth`,
     `Matrix.subset_rightCircOrth_leftCircOrth`).

5. **Lemma 3.2 (`main.tex` lines 641–644, transpose of $y * G$)**:
   - *Source text*: For a commutative ring $R$, $y \in R^k$, and $G \in M_{k,n}(R)$, the lemma states
     $(y * G)^t = \varphi(G)^t * \varphi^{-1}(y^t)$.
   - *Resolution*: Because $y \in M_{1,k}(R)$ has a single row, $y * G = y \cdot \varphi^{-1}(G)$,
     so over a commutative ring $R$ its transpose is $(y * G)^t = (\varphi^{-1}(G))^t \cdot y^t$
     (`Matrix.transpose_vecStarMul`, `Matrix.rowAutAddEquiv_transpose_vecStarMul`), whereas
     $\varphi(G)^t * \varphi^{-1}(y^t)$ twists row $i$ by $\theta^{i-r}$ rather than $\theta^0$.
     `Matrix.lemma_3_2_counterexample` gives a $1 \times 2$ counterexample over $\mathbb{F}_4$ with
     Frobenius $\theta$.

6. **Theorem 3.3 (`main.tex` lines 654–657, invertibility of $G * \varphi(G)^t$)**:
   - *Source text*: For a commutative field $R$ and $G \in M_{k,n}(R)$, the theorem states that
     $C = R^k * G$ is left $*$-LCD if and only if $G * \varphi(G)^t \in M_n(R)$ is invertible.
   - *Resolution*: First, for $G \in M_{k,n}(R)$ and $\varphi(G)^t \in M_{n,k}(R)$, the product
     $G * \varphi(G)^t$ has size $k \times k$ (not $n \times n$). Second, because $x \mapsto \varphi^{-1}(x)$
     is $\theta$-semilinear rather than $R$-linear, $C = F^k * G$ is left $\theta$-$*$-LCD if and
     only if $(\varphi^{-1}(G)).\mathrm{generatedBy}$ is disjoint from the Euclidean dual of
     $\mathrm{span}_F(\varphi^{-1}(C))$ (`Matrix.isLeftStarLCD_starRowSpan_iff`), which reduces to
     invertibility of $G G^t \in M_k(F)$ when $\theta = \mathrm{id}$ and $\mathrm{rank}(G) = k$
     (`Matrix.isLeftStarLCD_starRowSpan_refl_iff`). Over $\mathbb{F}_4$ with Frobenius $\theta$,
     neither implication in `IsLeftStarLCD θ (starRowSpan θ G) ↔ IsUnit (G * φ(G)ᵀ)` holds in
     general: `Matrix.theorem_3_3_forward_counterexample` constructs a full-row-rank $1 \times 2$
     generator matrix whose $*$-code is left $*$-LCD while $G * \varphi(G)^t = 0$, and
     `Matrix.theorem_3_3_converse_counterexample` constructs a full-row-rank $2 \times 3$ generator
     matrix whose $*$-Gram matrix $G * \varphi(G)^t$ is invertible in $M_2(\mathbb{F}_4)$ while
     $F^2 * G$ is not left $*$-LCD.

7. **Section 3.1, Tables 1 and 2 (`main.tex` lines 676–755, printed table entries and parameters)**:
   - *Table 1, Row 1 (`line 682–683`)*: The printed $4 \times 7$ generator matrix over $\mathrm{GF}(8)$
     generates a $4$-dimensional left $*$-LCD code, while $u = (0, 1, 0, w)$ produces a codeword of
     Hamming weight $3$ (`Matrix.hammingMinDist_starRowSpan_octonary744_le_three`, versus $[7, 4, 4]_8$
     printed).
   - *Table 1, Row 3 (`line 687–688`)*: The printed $3 \times 7$ matrix over $\mathrm{GF}(4)$ has $0$
     instead of $1$ in position $(3, 3)$, so its product with the Row 2 generator matrix transpose is
     nonzero (`Matrix.printedQuaternary734Row3Matrix_mul_transpose_ne_zero`). Restoring $(3, 3)$ to $1$
     gives `Matrix.quaternary734DualGenMatrix`, which is a parity-check matrix and Euclidean dual
     generator for the Row 2 code (`Matrix.isParityCheckMatrix_quaternary734DualGenMatrix`,
     `Matrix.generatedBy_quaternary734DualGenMatrix_eq_euclideanDual`).
   - *Table 1, Row 4 (`line 691–694`)*: The printed $3 \times 10$ generator matrix over $\mathrm{GF}(8)$
     generates a $3$-dimensional left $*$-LCD code, while $u = (1, 0, 1)$ produces a codeword of
     Hamming weight $6$ (`Matrix.hammingMinDist_starRowSpan_octonary1038_le_six`, versus $[10, 3, 8]_8$
     printed).
   - *Table 1, Row 7 (`line 703–705`)*: The printed matrix over $\mathrm{GF}(4)$ has $5$ rows and $11$
     columns (`Matrix.quaternary1153AltGenMatrix`), generating a $5$-dimensional left $*$-LCD code
     (`Matrix.finrank_starRowSpan_quaternary1153Alt`, versus $[11, 6, 4]_4$ printed).
   - *Table 2, Row 1 (`line 717–723`)*: The printed $5 \times 19$ generator matrix over $\mathrm{GF}(9)$
     (with $w^2 + w + 2 = 0$) generates a $5$-dimensional left $*$-LCD code
     (`Matrix.isLeftStarLCD_starRowSpan_nonary19512`), while $u = (0, 0, 0, 1, 2)$ produces a
     codeword of Hamming weight $11$ (`Matrix.hammingMinDist_starRowSpan_nonary19512_le_eleven`,
     versus $[19, 5, 12]_9$ printed).
   - *Table 2, Row 2 (`line 726–731`)*: The printed $3 \times 19$ generator matrix over $\mathrm{GF}(9)$
     (with $w^2 + w + 2 = 0$) generates a $3$-dimensional left $*$-LCD code
     (`Matrix.isLeftStarLCD_starRowSpan_nonary19313`), while $u = (0, w, 2)$ produces a codeword
     of Hamming weight $11$ (`Matrix.hammingMinDist_starRowSpan_nonary19313_le_eleven`, versus
     $[19, 3, 13]_9$ printed), and the third row $u = (0, 0, 1)$ has Hamming weight $12$
     (`Matrix.hammingMinDist_starRowSpan_nonary19313_le_twelve`).
   - *Table 2, Row 3 (`line 734–741`)*: Entry $(4, 11)$ is printed as $w^w$ and is parameterized by
     `c310 : F` in `Matrix.nonary195GenMatrix`; setting `c310 = 0` yields a $5$-dimensional left
     $*$-LCD code (`Matrix.isLeftStarLCD_starRowSpan_nonary195_zero`).
   - *Table 2, Row 4 (`line 744–751`)*: The printed $6 \times 17$ generator matrix over $\mathrm{GF}(16)$
     generates a $6$-dimensional left $*$-LCD code for the primitive polynomial $w^4 + w + 1 = 0$
     (`Matrix.isLeftStarLCD_starRowSpan_sedecimal17610`; under the alternative primitive polynomial
     $w^4 + w^3 + 1 = 0$, the code is not left $*$-LCD), while for $w^4 + w + 1 = 0$,
     $u = (0, 0, 0, 1, 0, w^6)$ produces a codeword of Hamming weight $9$
     (`Matrix.hammingMinDist_starRowSpan_sedecimal17610_le_nine`, versus $[17, 6, 10]_{16}$
     printed).

## Source & Attribution

- **Title**: *Scalar products and Left LCD codes*
- **Author(s)**: Nabil Bennenni, André Leroy
- **Copyright**: Copyright © 2024 Nabil Bennenni, André Leroy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09829 (`arXiv:2411.09829v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, propositions, lemmas, corollaries, remarks, examples, and generator-matrix tables in
the compiled preprint (`main.tex`, `arXiv:2411.09829v1`, Sections 1–3)
are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and no additional axioms or imported megatheorems. All declarations live inside
`namespace Papers.arxiv_2411_09829`.

Where the preprint contains minor formula or parameter discrepancies (for example, inverse vs.
forward automorphism twists when $\theta$ has order $\ge 3$, the transpose identity for $y * G$, the
invertibility criterion for $G * \varphi(G)^t$, or printed table entries), the formalization proves
the exact mathematical statements alongside compiling counterexamples and amended forms; see
`## Formalization Notes`.

## Module Overview

Entry point: `Papers.arxiv_2411_09829` (`Papers/arxiv-2411.09829.lean`).

| Module | Paper Section | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2411.09829/MatrixProducts.lean` | Section 2 (lines 179–471) | Transported ring structure along additive equivalences (Lemma 2.1), coprime multipliers on $\mathbb{Z}/n\mathbb{Z}$ (Example 2.2), row-automorphism matrix products $\circ$ and $*$ (Theorem 2.3, Proposition 2.6, Corollary 2.7, Lemma 2.8), and $2 \times 2$ transpose / cyclic-shift examples (Examples 2.4–2.5). |
| `Papers/arxiv-2411.09829/GeneralOrthogonality.lean` | Section 2 (lines 475–499, 626) | Row/column matrix identifications, classical left/right dot orthogonals over non-commutative rings, general twisted scalar products `genCircDot` and `genStarDot`, four orthogonals, linearity criteria and classical/Hermitian specializations (Remarks 2.9), and non-symmetry / non-linearity sharpness witnesses over $\mathbb{Z}/2\mathbb{Z}$ and $\mathbb{F}_4$. |
| `Papers/arxiv-2411.09829/OrthogonalTransport.lean` | Section 2 (lines 500–552, 626) | Classical-orthogonal transport identities (Proposition 2.10), additive-subgroup lifts, Galois-connection double-orthogonal inclusions, self-duality characterizations (Corollary 2.11) with an $\mathbb{F}_4$ counterexample to the un-inverted left $*$-self-duality formula, and the ternary example over $\mathbb{F}_4$ (Examples 2.12). |
| `Papers/arxiv-2411.09829/ScalarProducts.lean` | Section 2 (lines 587–626) & Section 3 (lines 627–640, 669) | Automorphism-twisted scalar products `autCircDot` and `autStarDot`, four orthogonals (`^{⊥*} C`, `C^{*⊥}`, `^{⊥∘} C`, `C^{∘⊥}`), Proposition 2.13 with involutive specializations and $\mathbb{F}_8$ counterexamples, twisted LCD predicates (Definition 3.1), and twisted row spans $R^k * G$ and $R^k \circ G$. |
| `Papers/arxiv-2411.09829/LeftLCDCriteria.lean` | Section 3 (lines 641–675) | Transpose formula for $y * G$ (Lemma 3.2) with an $\mathbb{F}_4$ counterexample, exact left `*-LCD` characterization for $F^k * G$ (Theorem 3.3) recovering Massey's criterion $G G^t \in \mathrm{GL}_k(F)$ at $\theta = \mathrm{id}$, two-way $\mathbb{F}_4$ counterexamples for $G * \varphi(G)^t$, analogues for the remaining orthogonals and right linear codes (Remarks 3.4), and Euclidean dual image identities. |
| `Papers/arxiv-2411.09829/QuaternaryCodes.lean` | Section 3.1 (Table 1 rows 2–3) | Quaternary $[7, 4, 3]_4$ left `*-LCD` code over $\mathbb{F}_4$ (`GaloisField 2 2`) with Frobenius $\theta$: untwisted systematic basis, parity-check matrix, exact dimension $4$ and minimum Hamming distance $3$, invertibility of $G * \varphi(G)^t$ in $M_4(\mathbb{F}_4)$ vs. non-invertibility in $(M_4(\mathbb{F}_4), *)$, failure of right `*-LCD` and Euclidean LCD, and repaired $[7, 3, 4]_4$ dual generator matrix. |
| `Papers/arxiv-2411.09829/OctonaryCodes.lean` | Section 3.1 (Table 1 rows 1, 4–5) | Generator matrices over $\mathrm{GF}(8)$ from Table 1, row linear independence, exact code dimensions, left `*-LCD` verification, exact minimum Hamming distance $4$ for $[7, 3, 4]_8$, and minimum-distance upper bounds for rows 1 and 4. |
| `Papers/arxiv-2411.09829/CodeTables.lean` | Section 3.1 (Table 1 rows 6–7 & Table 2) | Remaining generator matrices from Table 1 ($\mathrm{GF}(4)$) and Table 2 ($\mathrm{GF}(9)$ and $\mathrm{GF}(16)$), row linear independence, exact code dimensions, left `*-LCD` verification over $\mathrm{GF}(4)$, and minimum-distance bounds. |
| `Papers/arxiv-2411.09829/TableTwoCodes.lean` | Section 3.1 (Table 2 rows 1–3) | Left `*-LCD` verification and minimum Hamming distance upper bounds for the three generator matrices in Table 2 over $\mathrm{GF}(9)$. |
| `Papers/arxiv-2411.09829/TableTwoSedecimal.lean` | Section 3.1 (Table 2 row 4) | Left `*-LCD` verification and minimum Hamming distance upper bound ($9 < 10$) for the $[17, 6, 10]_{16}$ generator matrix in Table 2 over $\mathrm{GF}(16)$. |

## Source Correspondence

All declarations below live inside `namespace Papers.arxiv_2411_09829`.

| Compiled Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2, Lemma 2.1 (lines 182–190) | `AddEquiv.transportedMul`, `AddEquiv.instRingMulTransport`, `AddEquiv.mulTransportRingEquiv` |
| Section 2, Example 2.2 (lines 219–228) | `ZMod.coprimeMulAddEquiv`, `ZMod.val_one_mulTransport_coprimeMulAddEquiv`, `ZMod.coprimeMulAddEquiv_eight_three_transportedMul`, `ZMod.coprimeMulAddEquiv_eight_three_image_two_mul` |
| Section 2, Theorem 2.3 (lines 234–240) | `Matrix.autStarMul_apply`, `Matrix.rowAutAddEquiv_transportedMul_apply` |
| Section 2, Examples 2.4–2.5 (lines 251–382) | `Matrix.transposeAddEquiv_transportedMul_fin2`, `Matrix.cyclicEntryShift2AddEquiv`, `Matrix.cyclicEntryShift2AddEquiv_transportedMul` |
| Section 2, Proposition 2.6 & Corollary 2.7 (lines 398–419) | `Matrix.rowAutStarRingEquiv`, `Matrix.autStarMul_rowAutAddEquiv_eq_one_iff`, `Matrix.rowAutAddEquiv_autStarMul_eq_one_iff`, `Matrix.isUnit_mulTransport_rowAutAddEquiv_iff`, `Matrix.mulTransportRowAutUnit` |
| Section 2, Lemma 2.8 (lines 446–459) | `Matrix.autCircMul_apply`, `Matrix.autStarMul_apply`, `Matrix.rowAutStarRingEquiv`, `Matrix.smul_autCircMul`, `Matrix.smul_autStarMul`, `Matrix.exists_autStarMul_smul_ne`, `Matrix.exists_autCircMul_smul_ne` |
| Section 2, Remarks 2.9 (lines 491–499) | `Matrix.genCircDot_smul_left`, `Matrix.genStarDot_smul_left`, `Matrix.genLeftStarOrthSubmodule`, `Matrix.genLeftCircOrthSubmodule`, `Matrix.genCircDot_mul_right`, `Matrix.genStarDot_mul_right`, `Matrix.genStarDot_refl`, `Matrix.genCircDot_refl`, `Matrix.genStarDot_refl_starAddEquiv`, `Matrix.genCircDot_refl_starAddEquiv` |
| Section 2, Proposition 2.10 (lines 500–508) | `Matrix.genRightStarOrth_eq_image_rightDotOrth`, `Matrix.symm_image_genLeftStarOrth_eq_leftDotOrth`, `Matrix.genLeftCircOrth_eq_symm_image_leftDotOrth`, `Matrix.genRightCircOrth_eq_symm_image_rightDotOrth`, `Matrix.rowVecAddEquiv_image_genRightStarOrth`, `Matrix.rowMatLiftAddEquiv_symm_image_genLeftStarOrth`, `Matrix.rowVecAddEquiv_image_genLeftCircOrth`, `Matrix.rowVecAddEquiv_image_genRightCircOrth` |
| Section 2, Corollary 2.11 (lines 530–534) | `Matrix.selfDual_genRightStarOrth_iff`, `Matrix.selfDual_genRightStarOrth_matrix_iff`, `Matrix.selfDual_genLeftStarOrth_iff`, `Matrix.selfDual_genLeftCircOrth_iff`, `Matrix.corollary_2_11_leftStar_counterexample` |
| Section 2, Examples 2.12 (lines 538–551) | `Matrix.example212PhiRow`, `Matrix.example212PhiCol`, `Matrix.example212Code`, `Matrix.genCircDot_example212`, `Matrix.genStarDot_example212`, `Matrix.genRightCircOrth_example212`, `Matrix.genRightStarOrth_example212`, `Matrix.example_2_12_galoisField_four` |
| Section 2, Proposition 2.13 (lines 592–606) & line 626 | `Matrix.leftStarOrthSubmodule`, `Matrix.rightStarOrthAddSubgroup`, `Matrix.autStarDot_eq_dotProduct`, `Matrix.autCircDot_eq_dotProduct`, `Matrix.autStarDot_eq_dotProduct_of_involutive`, `Matrix.prop_2_13_two_counterexample`, `Matrix.subset_leftStarOrth_rightStarOrth`, `Matrix.subset_rightStarOrth_leftStarOrth`, `Matrix.subset_leftCircOrth_rightCircOrth`, `Matrix.subset_rightCircOrth_leftCircOrth`, `Matrix.leftStarOrth_eq_leftDotOrth_symm_image`, `Matrix.rightDotOrth_eq_symm_image_rightStarOrth`, `Matrix.leftCircOrth_eq_leftDotOrth_image`, `Matrix.rightDotOrth_eq_image_rightCircOrth`, `Matrix.prop_2_13_four_counterexample` |
| Section 3, Definition 3.1 (lines 634–637) & line 639 | `Submodule.IsLeftStarLCD`, `Submodule.IsRightStarLCD`, `Submodule.IsLeftCircLCD`, `Submodule.IsRightCircLCD`, `Matrix.starRowSpan`, `Matrix.circRowSpan`, `Matrix.starRowSpan_eq_generatedBy`, `Matrix.circRowSpan_eq_generatedBy` |
| Section 3, Lemma 3.2 (lines 641–644) | `Matrix.transpose_vecStarMul`, `Matrix.rowAutAddEquiv_transpose_vecStarMul`, `Matrix.lemma_3_2_counterexample` |
| Section 3, Theorem 3.3 (lines 654–657) | `Matrix.isLeftStarLCD_starRowSpan_iff`, `Matrix.isLeftStarLCD_starRowSpan_refl_iff`, `Matrix.theorem_3_3_forward_counterexample`, `Matrix.theorem_3_3_converse_counterexample` |
| Section 3, Remarks 3.4 & line 675 (lines 667–675) | `Matrix.isLeftCircLCD_circRowSpan_iff`, `Matrix.isRightStarLCD_starRowSpan_iff`, `Matrix.isRightCircLCD_circRowSpan_iff`, `Matrix.colSpan`, `Matrix.isRightDotLCD_colSpan_iff_isUnit`, `Matrix.rightStarOrth_coe_eq_image_euclideanDual`, `Matrix.rightCircOrth_coe_eq_symm_image_euclideanDual` |
| Section 3.1, Table 1 & Table 2 (lines 676–755) | `Matrix.quaternary743GenMatrix`, `Matrix.quaternary734DualGenMatrix`, `Matrix.quaternary743_galoisField_benchmark`, `Matrix.octonary744GenMatrix`, `Matrix.octonary1038GenMatrix`, `Matrix.octonary734GenMatrix`, `Matrix.quaternary1164GenMatrix`, `Matrix.quaternary1153AltGenMatrix`, `Matrix.nonary19512GenMatrix`, `Matrix.nonary19313GenMatrix`, `Matrix.nonary195GenMatrix`, `Matrix.sedecimal17610GenMatrix`, `Matrix.isLeftStarLCD_starRowSpan_nonary19512`, `Matrix.hammingMinDist_starRowSpan_nonary19512_le_eleven`, `Matrix.isLeftStarLCD_starRowSpan_nonary19313`, `Matrix.hammingMinDist_starRowSpan_nonary19313_le_eleven`, `Matrix.hammingMinDist_starRowSpan_nonary19313_le_twelve`, `Matrix.isLeftStarLCD_starRowSpan_nonary195_zero`, `Matrix.isLeftStarLCD_starRowSpan_sedecimal17610`, `Matrix.hammingMinDist_starRowSpan_sedecimal17610_le_nine` |
