# New Families of Non-Reed–Solomon MDS Codes (`arXiv:2411.14779`)

Lean 4 formalization of Lingfei Jin, Liming Ma, Chaoping Xing, and Haiyan Zhou, *New Families of
Non-Reed–Solomon MDS Codes* (`arXiv:2411.14779`, IEEE Transactions on Information Theory, DOI:
`10.1109/tit.2025.3647222`), proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
(`main.tex`, `arXiv:2411.14779v1`, Lingfei Jin, Liming Ma, Chaoping
Xing, and Haiyan Zhou, *New Families of Non-Reed–Solomon MDS Codes*) during formalization in
Lean 4, together with formal counterexamples and adjusted formulations proved under standard Lean axioms.

### 1. Proposition 3.1, Part 2, and Inherited Adjustment in Theorem 4.3 / Main Theorem 1.1

* **Source claim**: Let $3 \le k \le n/2$. If $T \subseteq \mathbb{F}_q$ has $|T| = n$ and
  $T_k \cap S = \varnothing$, and if $I$ is a non-arithmetic progression, then $C(T, I)$ is not
  equivalent to a Reed–Solomon code (Proposition 3.1, Part 2). Theorem 4.3 (and Main Theorem 1.1)
  applies Proposition 3.1 directly to obtain an $[n, k]$ non-RS MDS code whenever
  $\binom{q}{n} > \frac{q^k - 1}{q - 1}\binom{m_I}{k}\binom{q - k}{n - k}$.
* **Note**: In the proof of Proposition 3.1, $|I + I| \ge 2k$ (from Lemma 2.1) is
  used to infer $\dim C^{\star 2}(T, I) \ge 2k$. Over $\mathbb{F}_q$, polynomial evaluation
  reduces exponents modulo $q - 1$, and even over large fields, linear relations among the
  monomials $\{x^i : i \in I + I\}$ on $T$ can lower $\dim C^{\star 2}(T, I)$ below $2k$ when
  $\max(I + I) \ge n$.
* **Formal counterexample**: Over $\mathbb{F}_7$ (`ZMod 7`) with $q = 7$, $n = 6$, $k = 3$,
  $I = \{0, 1, 8\}$ (which is not an arithmetic progression), and $T = \{0, 1, 2, 3, 4, 5\}$, every
  $\alpha \in \mathbb{F}_7$ satisfies $\alpha^8 = \alpha^2$, so $S = \varnothing$ and
  $C(T, I) = \mathsf{RS}_3(T)$ is a Reed–Solomon code. This is formalized in
  `Papers.arxiv_2411_14779.counterexample_finsetMonomialEvalCode_zmod_seven` and
  `Papers.arxiv_2411_14779.not_forall_prop_3_1_part2`
  (`Papers/arxiv_2411_14779/Framework.lean`).
* **Formalization**: Requiring $2i < n$ for all $i \in I$ (equivalently $\max(I + I) < n$, or
  $2 m_I < n$) prevents exponent wrap-around modulo $q - 1$ and ensures linear independence of
  $\{x^i : i \in I + I\}$ on $T$, restoring $\dim C^{\star 2}(T, I) \ge 2k$ and non-Reed–Solomon
  equivalence (`Papers.arxiv_2411_14779.not_isEquivalentReedSolomon_finsetMonomialEvalCode_of_two_mul_max'_lt`
  in `Papers/arxiv_2411_14779/Framework.lean`). Theorem 4.3 / Main Theorem 1.1 inherits this
  hypothesis $2 m_I < n$ (`Papers.arxiv_2411_14779.theorem_3_4`,
  `Papers.arxiv_2411_14779.main_theorem_1`, and
  `Papers.arxiv_2411_14779.exists_finLinearCode_main_theorem_1` in
  `Papers/arxiv_2411_14779/Existence.lean`), which excludes $m_I \ge n / 2$ (and in particular
  $n = 2k$ when $m_I \ge k$).

### 2. Schur-Square Boundary at $n = 2k$ for Punctured Intervals (Proposition 5.1, Proposition 5.4, Corollary 5.5, Theorem 5.12, Theorem 5.15, Proposition 6.1, Theorem 6.3, Theorem 6.4)

* **Source claim**: For $I = \{0, 1, \dots, k\} \setminus \{k - r\}$ ($1 \le r \le k - 1$) and
  $n \ge 2k$, avoiding $e_r(A) = 0$ on all $k$-subsets $A \subseteq T$ is asserted to yield a
  non-Reed–Solomon MDS code $C(T, I)$ for all $n \ge 2k$, including at the endpoint $n = 2k$.
* **Note**: At $n = 2k$ with $r = 1$ (or $r = k - 1$), the sumset
  $I + I = \{0, 1, \dots, 2k\} \setminus \{2k - 2r\}$ has cardinality $2k = n$. The $2k$ monomials
  $\{x^i : i \in I + I\}$ are linearly independent on $T$ if and only if the degree-$(2k - 2r)$
  coefficient of $\prod_{\alpha \in T}(x - \alpha)$ is nonzero: at $r = 1$ this requires
  $\sum_{\alpha \in T} \alpha \ne 0$, and at $r = k - 1$ this requires $e_{2k - 1}(T) \ne 0$. When
  that elementary symmetric polynomial vanishes at $n = 2k$, $\dim C^{\star 2}(T, I) = 2k - 1$.
* **Formal counterexample**: For Proposition 5.1 at $r = 1$, over $\mathbb{F}_{11}$ (`ZMod 11`)
  with $n = 6$, $k = 3$, and $T = \{1, 2, 4, 7, 9, 10\}$, every $3$-subset of $T$ has nonzero sum
  (so $C(T, \{0, 1, 3\})$ is a $[6, 3, 4]_{11}$ MDS code), whereas $\sum_{\alpha \in T} \alpha = 0$
  gives $\dim C^{\star 2}(T, \{0, 1, 3\}) = 5 < 6$. This is formalized in
  `Papers.arxiv_2411_14779.counterexample_prop_4_3_zmod_eleven`
  (`Papers/arxiv_2411_14779/ExplicitSingleGap.lean`).
* **Formalization**: The exact characterization of $\dim C^{\star 2}(T, I) \ge 2k$ for
  $I = \{0, \dots, k\} \setminus \{k - r\}$ is
  $$2k < n \;\lor\; (2 \le r \le k - 2) \;\lor\; \Bigl(r = 1 \land \sum_{\alpha \in T}\alpha \ne 0\Bigr) \;\lor\; \bigl(r = k - 1 \land e_{2k - 1}(T) \ne 0\bigr),$$
  proved in `Papers.arxiv_2411_14779.two_mul_le_finrank_finsetMonomialEvalCode_puncturedInterval_sq_iff`
  (`Papers/arxiv_2411_14779/Framework.lean`). In particular, when $2k < n$ (or $2 \le r \le k - 2$),
  the condition holds automatically. Downstream results in Sections 5 and 6 inherit the
  corresponding boundary guards:
  * **Proposition 5.1** (`Papers.arxiv_2411_14779.proposition_4_3`) and **Theorem 5.15**
    (`Papers.arxiv_2411_14779.theorem_4_15`) require $2k < n \lor \sum_{\alpha \in T}\alpha \ne 0$.
  * **Proposition 5.4** (`Papers.arxiv_2411_14779.proposition_4_5`) and **Corollary 5.5**
    (`Papers.arxiv_2411_14779.corollary_4_6`) guard the non-RS MDS conclusion with
    $2k < n \lor \sum_{\alpha \in T}\alpha \ne 0$ (and `2 * k < n` in the existential wrapper
    `Papers.arxiv_2411_14779.exists_extension_nonRS_MDS_of_no_weight_k`).
  * **Theorem 5.12** (`Papers.arxiv_2411_14779.theorem_4_12`) requires $2k < n \lor p \ne 2$,
    since every $\alpha \in T$ has constant coordinate $1$ in the power basis, making
    $\sum_{\alpha \in T} \alpha$ have constant coordinate $2k \pmod p$ at $n = 2k$ (nonzero
    whenever $p \ne 2$ and $p \nmid k$).
  * **Proposition 6.1** (`Papers.arxiv_2411_14779.proposition_6_1`), **Theorem 6.3**
    (`Papers.arxiv_2411_14779.theorem_6_3`), and **Theorem 6.4**
    (`Papers.arxiv_2411_14779.theorem_6_4`) carry the general $r$-gap boundary condition above
    (with $r = 1 \land p \ne 2$ in `theorem_6_3`).

### 3. Theorem 6.4 at $r = 1$

* **Source claim**: Assumes $1 \le r \le k - 1$ and $3 \le k \le \sqrt[r]{r! \cdot p}$, and in the
  proof bounds
  $$1 \le \sum_{1 \le j_1 < \dots < j_r \le k} a_{i_{j_1}, 0} \cdots a_{i_{j_r}, 0} < \binom{k}{r} \frac{r! \cdot p}{k^r} \le p.$$
* **Note**: For $2 \le r \le k - 1$, $\binom{k}{r} r! = k(k - 1)\cdots(k - r + 1) < k^r$, so
  the strict inequality $< p$ holds unconditionally. At $r = 1$, however,
  $\binom{k}{1}\frac{1! \cdot p}{k^1} = p$ is an equality; in the boundary case $k = p$ and
  $B = \lfloor p / p \rfloor = 1$ (for instance $p = 3$, $k = 3$, $r = 1$), choosing $k = p$ elements
  with $a_{i, 0} = 1$ yields $\sum_{j=1}^p a_{i_j, 0} = p \equiv 0 \pmod p$.
* **Formalization**: Adding the side condition $2 \le r \lor k < p$ (which holds automatically for
  all $r \ge 2$ in Main Theorem 1.4 and matches Theorem 5.15's $k \le p - 1$ when $r = 1$) guarantees
  strict inequality $< p$ in all cases (`Papers.arxiv_2411_14779.theorem_6_4` in
  `Papers/arxiv_2411_14779/ExplicitGeneralGap.lean`).

## Source & Attribution

- **Title**: *New Families of Non-Reed–Solomon MDS Codes*
- **Author(s)**: Lingfei Jin, Liming Ma, Chaoping Xing, Haiyan Zhou
- **Copyright**: Copyright © 2026 Lingfei Jin, Liming Ma, Chaoping Xing, Haiyan Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14779 (`arXiv:2411.14779v1`); DOI: https://doi.org/10.1109/tit.2025.3647222; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

The paper constructs new families of $q$-ary $[n, k]$ Maximum Distance Separable (MDS) linear
codes that are not equivalent (under monomial or permutation equivalence) to Generalized
Reed–Solomon (GRS) codes, using evaluation codes $C(T, I) = \{(f(\alpha))_{\alpha \in T} : f \in V_I\}$
indexed by a non-arithmetic-progression exponent set $I \subseteq \mathbb{N}$ of size $k$ and an
evaluation subset $T \subseteq \mathbb{F}_q$ of size $n$.

All definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in the
compiled LaTeX source (`main.tex`) are formalized in Lean 4 under
standard Lean axioms:

* **General framework (`Framework.lean`)**: Sumset doubling bounds for non-arithmetic progressions
  (`Lemma 2.1`), Schur-square dimension obstruction for GRS-equivalent MDS codes (`Lemma 2.2`),
  subset-indexed monomial evaluation codes $C(T, I)$, zero-subset obstruction families $S$, the MDS
  criterion of `Proposition 3.1`, a formal `[6, 3]_7` counterexample to the unedited Part 2
  non-RS claim (`I = {0, 1, 8}` over `ZMod 7`), and its sharp $2i < n$ repair.
* **Probabilistic existence (`Existence.lean`)**: Orbit counting of monic polynomials in $V_I$
  (`Lemma 4.1`), subset avoidance (`Lemma 4.2`), existence of $[n, k]$ non-RS MDS codes for
  general non-AP sets $I$ (`Theorem 4.3` / `Main Theorem 1.1`, `Remark 4.4`) and for the single-gap
  set $I = \{0, 1, \dots, k - 2, k\}$ at $n = O(q^{1/k})$ (`Theorem 4.5` and `Remark 4.6`).
* **Explicit single-gap constructions (`ExplicitSingleGap.lean`)**: Nonzero $k$-subset sum
  criterion (`Proposition 5.1` and the `[6, 3]_{11}` boundary check), prime-field consecutive
  intervals (`Corollary 5.2`), parity-check matrix lifting from $[n, n - r, d \ge 3]_q$ codes
  with $A_k = 0$ (`Proposition 5.4`, `Corollary 5.5`, `Examples 5.6–5.9`, `Corollary 5.10`),
  affine hyperplanes in $\mathbb{F}_{p^m}$ (`Theorem 5.12`), Roth–Lempel equivalence $T(k, q) = R(k, q)$
  when $p \nmid k$ (`Lemma 5.13`), characteristic-2 constructions (`Theorem 5.14`), multi-layer
  affine constructions in odd characteristic (`Theorem 5.15`), and `Main Theorem 1.3`.
* **Explicit general-gap constructions & Main Theorem 1.4 (`ExplicitGeneralGap.lean`, `MainTheorem3.lean`)**:
  Elementary symmetric polynomial criterion $e_r(A) \ne 0$ for $I = \{0, \dots, k\} \setminus \{k - r\}$
  (`Proposition 6.1`), prime-field intervals (`Corollary 6.2`), low-degree extension-field
  constructions (`Theorem 6.3` with a `[6, 3]_{243}` boundary counterexample when $p \mid \binom{k}{r}$,
  and `Theorem 6.4`), the unified `Main Theorem 1.4`, the twisted Reed–Solomon generalization
  (`Remark 6.5`), and concrete computable witnesses over `ZMod 11`, `ZMod 13`, `ZMod 17`, `ZMod 163`, and
  `GF(16)`.

See `## Formalization Notes` for detailed notes on three boundary conditions in the
compiled source and their formal counterexamples.

## File Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2411_14779.lean` | Top-level umbrella exporting all modules of the formalization. |
| `Papers/arxiv_2411_14779/Framework.lean` | Sections 2–3: sumsets, Schur squares, $C(T, I)$, `Proposition 3.1` disproof and repair, punctured-interval Vieta / GRS equivalence tools. |
| `Papers/arxiv_2411_14779/Existence.lean` | Section 4 & `Main Theorem 1.1`: `Lemma 4.1`, `Lemma 4.2`, `Theorem 4.3` / `Main Theorem 1.1`, `Remark 4.4`, `Theorem 4.5`. |
| `Papers/arxiv_2411_14779/ExplicitSingleGap.lean` | Section 5 & `Main Theorem 1.3`: `Proposition 5.1`–`Theorem 5.15` and `Main Theorem 1.3`. |
| `Papers/arxiv_2411_14779/ExplicitGeneralGap.lean` | Section 6: `Proposition 6.1`, `Corollary 6.2`, `Theorem 6.3` (with `GF(243)` counterexample), `Theorem 6.4`. |
| `Papers/arxiv_2411_14779/MainTheorem3.lean` | `Main Theorem 1.4`, twisted-RS generalization (`Remark 6.5`), and concrete intended-domain witnesses. |
| `PaperLib/Combinatorics/Additive/OrderedSumset.lean` | Reusable `Finset` doubling sumset lower bounds and arithmetic-progression characterization (`Lemma 2.1`). |
| `PaperLib/InformationTheory/Coding/SchurProduct.lean` | Reusable coordinatewise Schur product of linear codes, GRS Schur-square dimension, and monomial evaluation codes $C(T, I)$. |
