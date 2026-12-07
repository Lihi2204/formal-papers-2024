# Formalization of *Polynomials that preserve nonnegative monomial matrices* (`arXiv:2401.01471v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled LaTeX source `monomialmatrices.tex` (`arXiv:2401.01471v1`).

### 1. Block Vector Notation in Corollary 4.2 (Equation (7), lines 253–260)

- **Source statement**: For a nonnegative monomial matrix $A = D_x P \ge 0$ ($A \in \mathsf{GP}_n$, so $D_x$ is invertible and hence $x > 0$) with Frobenius normal form $Q^\top A Q = \bigoplus_{i=1}^k D_{y_i} C_{n_i} = \bigoplus_{i=1}^k K_{y_i}$ (where $y = Q^\top x$, Equation (5)), Equation (7) writes
  $$p(A) = Q \left(\bigoplus_{i=1}^k \sum_{r=0}^{n_i - 1} \frac{p_{(r,n_i)}(\alpha_{x_i}^{1/n_i})}{\alpha_{x_i}^{r/n_i}} K_{x_i}^r\right) Q^\top.$$
- **Note**:
  - The block vectors in Equation (5) are the contiguous blocks $y_i \in \mathbb{R}^{n_i}$ of the permuted vector $y = Q^\top x$, rather than the unpermuted blocks $x_i$ of $x$.
  - On the intended domain $A \in \mathsf{GP}_n$ with $A \ge 0$, every diagonal entry satisfies $x_j > 0$ (hence $\alpha_{y_i} > 0$), so the fractional-power quotients in Equation (7) are well-defined. When generalizing to possibly singular matrices $A = D_x P$ with $x \ge 0$, some block product $\alpha_{y_i}$ may vanish, in which case the continuous limit as $\alpha_{y_i} \to 0^+$ of the $r$-th coefficient is the polynomial coefficient $a_r$.
- **Resolution & Counterexample**:
  - `aeval_monomialMatrix_of_frobenius_normal_form_of_pos` states the exact fractional-power formula on the permuted blocks $y_i$ for $x > 0$ (all nonnegative monomial matrices $A \in \mathsf{GP}_n$), and `aeval_monomialMatrix_of_frobenius_normal_form` generalizes it to the division-free polynomial-coefficient formula on $y_i$ for all $x \in \mathbb{R}^n$.
  - `cor_monpoly_unpermuted_counterexample` constructs an explicit $3 \times 3$ positive monomial matrix $A = \mathrm{diag}(1, 2, 1) P_{(0\;1)}$ and $p(t) = t$ where substituting the unpermuted partition slices $x_i$ into $Q (\bigoplus_{i=1}^2 K_{x_i}) Q^\top$ gives `(0, 1)`-entry `2` instead of `p(A) 0 1 = 1`.

### 2. Leading Term Coefficient in Example 4.3 (line 287)

- **Source statement**: For $A = K_{(3, 5, 2, 1)}$ ($\alpha_x = 30$) and $p(t) = t^{20} + 4t^{15} + 2t^8 + 3t^2 + t + 5$, line 287 states
  $$p(A) = (30^5 + 2 \cdot 30^2 + 5) I_4 + A + 3 A^2 + 30^3 A^3.$$
- **Note**: For $r = 3$, $p_{(3,4)}(t) = 4t^{15}$, so
  $$\frac{p_{(3,4)}(30^{1/4})}{30^{3/4}} = \frac{4 \cdot 30^{15/4}}{30^{3/4}} = 4 \cdot 30^3,$$
  omitting the factor $4$ in the printed $30^3 A^3$ term.
- **Resolution & Counterexample**:
  - `example_4_3_exact` proves the exact identity with $(4 \cdot 30^3) A^3$.
  - `example_4_3_printed_disproof` proves that $p(A)$ differs from the printed right-hand side at entry `(0, 3)` (`3240000 ≠ 810000`).

## Source & Attribution

- **Title**: *Polynomials that preserve nonnegative monomial matrices*
- **Author(s)**: Benjamin J. Clark, Pietro Paparella
- **Copyright**: Copyright © 2024 Benjamin J. Clark, Pietro Paparella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.01471 (`arXiv:2401.01471v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems, corollaries, remarks, observations, and numerical examples in `monomialmatrices.tex` (`arXiv:2401.01471v1`, active lines 1–302; the `%`-commented draft section on entire functions at lines 303–408 is excluded), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Background Pólya–Szegő theorem (`PaperLib.Algebra.Polynomial.PolyaSzego`)**: sum-of-two-squares representation on $\mathbb{R}$ (`Polynomial.isNonnegRealPoly_iff_isSumTwoSq`) and the Pólya–Szegő representation $p(t) = (f_1(t)^2 + f_2(t)^2) + t (g_1(t)^2 + g_2(t)^2)$ on $[0, \infty)$ (`Polynomial.isNonnegOnNonneg_iff_isPolyaSzego`).
- **Sections 1–2 (`Papers.arxiv_2401_01471.Defs`)**:
  - Matrix-preserving polynomial classes $\mathscr{P}_n$ (`nonnegMatrixPreservingPolys`) and $\mathscr{P}_n^{\mathrm{mon}}$ (`nonnegMonomialPreservingPolys`), Pólya–Szegő characterization of $\mathscr{P}_1$ (`mem_nonnegMatrixPreservingPolys_one_iff_exists_sq`), and inclusion monotonicity $\mathscr{P}_{k+1} \subseteq \mathscr{P}_k$ (`nonnegMatrixPreservingPolys_anti_succ`).
  - Monomial matrices $\mathsf{GP}_n$ (`IsMonomialMatrix`, with bridge to `TauCeti.monomialGroup`), nonnegative monomial matrices (`IsNonnegMonomialMatrix`), diagonal determinant $\alpha_x = \det D_x$ (`diagonalProd`), cyclic permutation matrices $C_n$ (`cyclicPermMatrix`), and fundamental monomial matrices $K_x = D_x C_n$ (`fundamentalMonomial`).
  - Residue index sets $\mathcal{I}_{(m,n,r)}$ (`residueIndexSet`), $r \bmod n$-parts $p_{(r,n)}$ (`residueModPart`), low-degree vanishing (`residueModPart_of_natDegree_lt`), and residue decomposition $p = \sum_{r=0}^{n-1} p_{(r,n)}$ (`sum_residueModPart_eq_self`).
- **Section 3 (`Papers.arxiv_2401_01471.Preliminaries`)**:
  - Permutation-diagonal commutation $P_\sigma D_x = D_{\sigma(x)} P_\sigma$ (`permMatrix_mul_diagonal`, `diagonal_permAct_eq`).
  - Variable-size block direct sums $\bigoplus_{i=1}^k B_i$ (`blockDirectSum`) and Frobenius normal form for permutation and monomial matrices (`exists_permMatrix_frobenius_normal_form`, `exists_monomialMatrix_frobenius_normal_form`, `IsMonomialMatrix.exists_frobenius_normal_form`).
  - Arbitrary powers $K_x^j = \alpha_x^q (\prod_{u=0}^{r-1} D_{\pi^u(x)}) C_n^r = \alpha_x^q K_x^r$ (`fundamentalMonomial_pow`, `fundamentalMonomial_pow_of_lt`, `fundamentalMonomial_pow_eq_diagonalProd_pow_smul`).
- **Section 4 & Section 1 Equation (1) (`Papers.arxiv_2401_01471.MainResults`)**:
  - Closed-form polynomial evaluation $p(K_x)$ for both general vectors $x \in R^n$ (`aeval_fundamentalMonomial_eq_sum_quot`) and entrywise positive vectors $x > 0$ (`aeval_fundamentalMonomial_of_pos`, Theorem 4.1).
  - Block-diagonal evaluation $p(A)$ for nonnegative monomial matrices $A = D_x P \ge 0$ (`aeval_monomialMatrix_of_frobenius_normal_form`, `aeval_monomialMatrix_of_frobenius_normal_form_of_pos`, Corollary 4.2) and numerical evaluation for $K_{(3,5,2,1)}$ (`example_4_3_exact`, Example 4.3); see `## Formalization Notes` for two minor index/coefficient discrepancies noted during formalization.
  - Necessary and sufficient characterization $p \in \mathscr{P}_n^{\mathrm{mon}} \iff \forall k \in \{1, \ldots, n\},\, \forall r,\, p_{(r,k)} \in \mathscr{P}_1$ (`mem_nonnegMonomialPreservingPolys_iff_all_parts`, `mem_nonnegMonomialPreservingPolys_iff_range_n`, Theorem 4.4), together with the necessary condition for $\mathscr{P}_n$ (`residueModPart_mem_of_mem_nonnegMatrixPreservingPolys`).
