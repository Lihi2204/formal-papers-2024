# Formalization of *Déterminant d'une matrice carrée* (`arXiv:2406.03998v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of
Elisabeth Remm, *"Déterminant d'une matrice carrée"* (`arXiv:2406.03998v1`, 2024).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex`
(up to `\end{document}`) of Elisabeth Remm, *"Déterminant d'une matrice carrée"*
(`arXiv:2406.03998v1`, 2024). Every discrepancy below is accompanied by a compiling formal
counterexample on genuine matrix or matrix-group carriers in
`Papers/arxiv_2406_03998/ErrataCounterexamples.lean` and the amended statement in
`OrderFour.lean` / `GeneralCase.lean`.

### 1. Non-injectivity of $\varphi_p \colon \mathrm{GL}_n(\mathbb{K}) \to \mathrm{GL}_{\binom{n}{p}}(\mathbb{K})$

- **Source location**: Section 2, Corollary at `main.tex` lines 473–475 (and discussion at lines
  472–477), and Section 3.3, prose at `main.tex` lines 676–677.
- **Compiled statement**: Claims that $\varphi_2 \colon \mathrm{GL}_4(\mathbb{K}) \to
  \mathrm{GL}_6(\mathbb{K})$ (and $\varphi_p \colon \mathrm{GL}_n(\mathbb{K}) \to
  \mathrm{GL}_{\binom{n}{p}}(\mathbb{K})$) is an injective group homomorphism. (Line 472 computes
  the Jacobian at $I_4$ of rank $16$, which shows $\varphi_2$ is an immersion with discrete kernel
  rather than globally injective.)
- **Discrepancy & repair**: Over any commutative ring $R$ with $1 \le p$ and $p + 1 \le n$,
  $\ker(\varphi_p) = \{c I_n \mid c \in R^\times,\; c^p = 1\}$ (`mem_ker_phiTwoFourHom_iff` in
  `OrderFour.lean`, `mem_ker_phiCompoundHom_iff` in `GeneralCase.lean`). Whenever $R$ contains a
  nontrivial $p$-th root of unity (for instance, $-1 \neq 1$ when $p = 2$ and $\mathrm{char}(\mathbb{K})
  \neq 2$), $\varphi_p$ has nontrivial kernel; in particular, $\varphi_2$ descends injectively to
  $\mathrm{PGL}_4(\mathbb{K}) = \mathrm{GL}_4(\mathbb{K}) / \{\pm I_4\}$.
- **Counterexample**: `Papers.arxiv_2406_03998.erratum_phiTwoFour_not_injective` in
  `ErrataCounterexamples.lean` (and `not_injective_phiTwoFourHom` in `OrderFour.lean`) proves
  $-I_4 \neq I_4$ yet $\varphi_2(-I_4) = I_6$ in $\mathrm{GL}_4(\mathbb{Q})$.

### 2. Exponent in Double Iteration of $\varphi_{n-1}$

- **Source location**: Section 3.1, Proposition, item 2 at `main.tex` line 628.
- **Compiled statement**: States $\varphi_{n-1} \circ \varphi_{n-1}(a) = (\det(a))^{n-1} a$.
- **Discrepancy & repair**: Six lines earlier in the derivation (`main.tex` line 610), as well as
  in the $n = 4$ case (`main.tex` line 547), the exponent is correctly obtained as $n - 2$:
  \[
    m_{n-1}(m_{n-1}(a)) = (\det a)^{n-2} a \qquad (n \ge 2).
  \]
  Formalized with the exact exponent $n - 2$ in `mCodimOne_mCodimOne` and
  `phiCodimOneHom_phiCodimOneHom` (`GeneralCase.lean`).
- **Counterexample**: `Papers.arxiv_2406_03998.erratum_phiCodimOne_double_exponent` in
  `ErrataCounterexamples.lean` takes $n = 4$ and $g = 2 I_4 \in \mathrm{GL}_4(\mathbb{Q})$, where
  $\varphi_3(\varphi_3(2 I_4)) = 16^2 (2 I_4) = 512 I_4 \neq 8192 I_4 = 16^3 (2 I_4)$.

### 3. Sign Parity in the Top-$p$-Row Laplace Expansion

- **Source location**: Section 3.3, Proposition at `main.tex` lines 671–673.
- **Compiled statement**: States
  \[
    \det(a) = \sum (-1)^{j_1 + j_2 + \cdots + j_p + p - 1} M_{1 \cdots p}^{j_1 \cdots j_p}
    M_{\overline{1 \cdots p}}^{\overline{j_1 \cdots j_p}}
  \]
  in 1-based indexing ($1 \le j_1 < \cdots < j_p \le n$).
- **Discrepancy & repair**: The row-index contribution for rows $\{1, \dots, p\}$ is
  $1 + 2 + \cdots + p = \frac{p(p+1)}{2}$, which is congruent to $p - 1 \pmod 2$ only when
  $p \equiv 2, 3 \pmod 4$, and differs in parity when $p \equiv 0, 1 \pmod 4$ (in $0$-based
  indexing $\{0, \dots, p-1\}$, the sum of row indices is $\frac{p(p-1)}{2}$). Formalized with the
  exact sign $(-1)^{\sum_{s \in S} s + p(p-1)/2}$ in `det_eq_sum_minor_top_rows` (`GeneralCase.lean`).
- **Counterexample**: `Papers.arxiv_2406_03998.erratum_laplace_top_rows_sign` in
  `ErrataCounterexamples.lean` evaluates the 1-based formula at $n = 4, p = 4, a = I_4 \in
  \mathrm{M}_4(\mathbb{Q})$, obtaining $(-1)^{(1+2+3+4) + 4 - 1} = (-1)^{13} = -1 \neq 1 = \det(I_4)$.

### 4. Determinant Exponent of the Order-$p$ Compound Matrix

- **Source location**: Section 3.3, prose at `main.tex` line 676.
- **Compiled statement**: States that $m_p(a)$ has determinant equal to $(\det(a))^p$.
- **Discrepancy & repair**: By the Sylvester–Franke theorem, for $1 \le p \le n$,
  $\det(m_p(a)) = (\det a)^{\binom{n-1}{p-1}}$ (which coincides with $p$ only in special cases such
  as $(n, p) = (4, 3)$, whereas for $(n, p) = (4, 2)$ Section 2 already established
  $\det(m_2(a)) = (\det a)^3$). Formalized in `det_mCompound` (`GeneralCase.lean`).
- **Counterexample**: `Papers.arxiv_2406_03998.erratum_det_compound_exponent` in
  `ErrataCounterexamples.lean` takes $n = 4, p = 2, a = 2 I_4 \in \mathrm{M}_4(\mathbb{Q})$, where
  $\det(m_2(2 I_4)) = 16^3 = 4096 \neq 256 = 16^2 = (\det(2 I_4))^2$.

### 5. Additional Notation and Domain Notes

- **Quadratic closure in the diagonal image criterion (`main.tex` lines 464–472)**: For
  $b = \mathrm{Diag}[\mu_1, \dots, \mu_6]$ with $\prod \mu_i \neq 0$, the condition
  $\mu_1 \mu_6 = \mu_2 \mu_5 = \mu_3 \mu_4$ is necessary over every field (`diagonal_pair_prod_eq_of_mTwoFour_eq_diagonal`), and sufficient provided $\mu_1 \mu_2 / \mu_4$ is a square in $\mathbb{K}$ (`exists_phiTwoFourHom_eq_diagonal_iff`). Over $\mathbb{R}$, $b = \mathrm{Diag}(1, -1, 1, 1, -1, 1)$ satisfies $\mu_1 \mu_6 = \mu_2 \mu_5 = \mu_3 \mu_4 = 1$ yet has no preimage in $\mathrm{GL}_4(\mathbb{R})$ (`erratum_real_diagonal_mCompoundTwo_not_surjective`, `not_exists_phiTwoFourHom_eq_diagonal_real`).
- **Kernel spanning for $m_{n-1}(a)$ (`main.tex` line 592)**: When $\mathrm{rank}(a) = n - 1$, the
  classical adjugate bridge $a \cdot \widetilde{m_{n-1}}(a) = (\det a) I_n$ with
  $\widetilde{m_{n-1}}(a) = \Delta_n J_n m_{n-1}(a)^{\mathsf{T}} J_n \Delta_n$ shows that the columns
  of $\widetilde{m_{n-1}}(a)$ span $\ker(a)$, while the columns of $m_{n-1}(a)$ span
  $\ker(a^{\mathsf{T}} \Delta_n J_n)$ (`span_cols_mCodimOne_eq_ker` in `GeneralCase.lean`;
  counterexample for unadjusted columns of $m_1(a)$ in `erratum_mCodimOne_cols_not_in_ker`).
- **Minor typographical slips in matrix displays**:
  - `main.tex` lines 307, 309, 314: In the $6 \times 6$ display of $\widetilde{m_2(a)}$, entries
    $(3, 5)$ and $(5, 5)$ (1-based) are printed as $+M_{13}^{23}$ and $-M_{13}^{13}$ instead of
    $-M_{13}^{23}$ and $+M_{13}^{13}$, and line 314 omits the transpose on $m_2(a)$ in
    $I_{6,2} \cdot J \cdot {}^t m_2(a) \cdot J \cdot I_{6,2}$.
  - `main.tex` line 492: Entry $(1, 2)$ of $m_3(a)$ is printed as $M_{124}^{124}$ instead of
    $M_{123}^{124}$.
  - `main.tex` lines 640 and 643: In the matrix summary for $m_2(a)$ on $n \times n$ matrices, the
    identity matrix size is written $I_n$ instead of $I_{\binom{n}{2}}$ and the intermediate square
    identity $(\det m_2(a))^2 = (\det a)^{2(n-1)}$ is printed with exponent $n$.

## Source & Attribution

- **Title**: *Déterminant d'une matrice carrée*
- **Author(s)**: Elisabeth Remm
- **Copyright**: Copyright © 2024 Elisabeth Remm (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03998 (`arXiv:2406.03998v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every statement in the paper is proved unconditionally from `Mathlib`, `TauCeti`, and
  `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
  `sorry`s and zero extra axioms.
- General reusable infrastructure on lexicographic subset enumeration, order-reversing subset
  complementation, antidiagonal reversal matrices, paired Laplace expansions, compound adjugates,
  and induced matrix-group homomorphisms is formalized in
  `PaperLib/LinearAlgebra/Determinant/LexicographicCompound.lean` and
  `PaperLib/LinearAlgebra/Determinant/CompoundAdjugate.lean`.
- Five over-stated claims and minor display typos in `arXiv:2406.03998v1` are amended in the main
  theorems and accompanied by compiling counterexamples in
  `Papers/arxiv_2406_03998/ErrataCounterexamples.lean`; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2406_03998.lean`: Top-level umbrella module exporting all paper formalizations in
  `namespace Papers.arxiv_2406_03998`.
- `Papers/arxiv_2406_03998/CofactorPreliminaries.lean`: Introduction and Section 1 (*"Quelques
  rappels et matrice des cofacteurs"*), covering row and column cofactor Laplace expansions, the
  classical adjugate identity and matrix inverse formula, singular cofactor rank and right-kernel
  spanning, and the rank-`2` `4 × 4` example `remmExampleMatrix`.
- `Papers/arxiv_2406_03998/OrderFour.lean`: Section 2 (*"Déterminant d'une matrice d'ordre 4"*),
  covering Laplace expansion by `2 × 2` minors, the `6 × 6` order-`2` compound matrix `mTwoFour` and
  compound adjugate `mTwoFourTilde`, the rank-`2` kernel-annihilating minor matrix
  `rankTwoKernelMatrix`, `det(mTwoFour a) = a.det ^ 3`, diagonal image characterization, group
  homomorphisms on `GL`, `SL`, and `SO` with exact kernel `{±I₄}`, and the `4 × 4` order-`3`
  compound double-iteration law `mThreeFour (mThreeFour a) = a.det ^ 2 • a`.
- `Papers/arxiv_2406_03998/GeneralCase.lean`: Section 3 (*"Cas général"*), covering general order-`p`
  compound matrices `mCompound` and compound adjugates `mCompoundTilde`, codimension-one compound
  identities and double iteration `mCodimOne hn (mCodimOne hn a) = a.det ^ (n - 2) • a`, top-two-row
  and top-`p`-row Laplace expansions, Sylvester–Franke determinants, and induced homomorphisms on
  `GL(n, R)`, `SL(n, R)`, and `SO(n, R)` with exact kernel characterization.
- `Papers/arxiv_2406_03998/ErrataCounterexamples.lean`: Compiling formal counterexamples on
  genuine matrix and matrix-group carriers for every statement discrepancy in
  `## Formalization Notes`.
- `## Formalization Notes`: Detailed mathematical record of statement discrepancies and
  amended theorems.
