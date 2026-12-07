# Stable Rank and Intrinsic Dimension of Real and Complex Matrices (`arXiv:2407.21594v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Ilse C. F. Ipsen and Arvind K. Saibaba, *Stable Rank
and Intrinsic Dimension of Real and Complex Matrices*, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) across both real and complex matrices
(`[RCLike 𝕜]`), using Mathlib's `Matrix`, `Matrix.Norms.Frobenius`, `Matrix.Norms.L2Operator`, and
finite-matrix Schatten norms. All declarations live inside `namespace Papers.arxiv_2407_21594`.

## Formalization Notes

See [Formalization Notes](#formalization-notes) for six formalization notes and statement discrepancies between the
compiled `arXiv:2407.21594v2` source and the exact mathematical statements, together with compiling Lean counterexamples
and amended theorems.

Source: Ilse C. F. Ipsen and Arvind K. Saibaba, *Stable Rank and Intrinsic Dimension of Real and
Complex Matrices*, `arXiv:2407.21594v2` (published in *SIAM Journal on Matrix Analysis and
Applications*, 2025, DOI `10.1137/24m1681537`; compiled `paper.tex`
and `sec1.tex`–`sec5.tex`, excluding `\begin{comment}...\end{comment}` blocks and `%`-comments).
All Lean declarations referenced below live in `namespace Papers.arxiv_2407_21594`.

---

### 1. Section 1 Geometric-Decay Formula (`sec1.tex:101–107`)

- **Compiled source claim**: For $A \in \mathbb{C}^{n \times n}$ with singular values
  $\sigma_j(A) = 1 / 2^{j-1}$ ($1 \le j \le n$), the paper states
  $\mathrm{sr}(A) = \frac{4}{3}\left(1 - \frac{1}{n}\right) \le \frac{4}{3}$.
- **Note**: With $\sigma_j(A) = 2^{-(j-1)}$ ($1 \le j \le n$), one has
  $\|A\|_2 = 1$ and
  $$\|A\|_F^2 = \sum_{j=0}^{n-1} 4^{-j} = \frac{1 - 4^{-n}}{1 - 1/4}
  = \frac{4}{3}\left(1 - \frac{1}{4^n}\right).$$
  The exponent of $4$ in the denominator was omitted, leaving $n$ in place of $4^n$.
- **Lean counterexample**: `stableRank_geometricDecay_ne_paper_formula` in
  `Papers/arxiv-2407.21594/BasicProperties.lean` constructs the $2 \times 2$ complex diagonal matrix
  $A = \mathrm{diag}(1, 1/2)$ with singular values $1, 1/2$ and rank $2$, showing
  $\mathrm{sr}(A) = 5/4 \neq 2/3 = \frac{4}{3}(1 - 1/2)$ (note also that the printed formula gives
  a value strictly less than $1$ for $n = 2$, violating $1 \le \mathrm{sr}(A)$).
- **Formalized statement**: `stableRank_geometricDecay_eq` in
  `Papers/arxiv-2407.21594/BasicProperties.lean` proves for every $n \ge 1$ and every matrix
  $A \in \mathbb{K}^{n \times n}$ ($\mathbb{K} = \mathbb{R}, \mathbb{C}$) with singular values
  $2^{-(j-1)}$ ($1 \le j \le n$) that $\mathrm{rank}(A) = n$ and
  $\mathrm{sr}(A) = \frac{4}{3}(1 - 4^{-n}) \le \frac{4}{3}$.

---

### 2. Section 4.1 Congruence Factor Notation in Example 4.4 (`sec4.tex:119–122`)

- **Compiled source text**: In Example 4.4, given the spectral decomposition
  $A = V\,\mathrm{diag}(\sigma_1, \dots, \sigma_r, 0, \dots, 0)\,V^*$, line 119 displays
  $B = V\,\mathrm{diag}(\sqrt{1/\sigma_1}, \sqrt{\alpha/\sigma_2}, \dots, \sqrt{\alpha/\sigma_r},
  1, \dots, 1)$, while line 121 writes
  $B^* A B = V\,\mathrm{diag}(1, \alpha, \dots, \alpha, 0, \dots, 0)\,V^*$.
- **Note**: With $B = V D$ (missing the trailing factor $V^*$), one instead obtains
  $B^* A B = \mathrm{diag}(1, \alpha, \dots, \alpha, 0, \dots, 0)$ without the outer $V$ and $V^*$.
  Setting $B' = V D V^*$ matches line 121 verbatim, and in either case the factor is invertible with
  $\mathrm{intdim}(B^* A B) = 1 + (r - 1)\alpha$.
- **Lean counterexample**: `exists_congruence_missing_conjTranspose_ne` in
  `Papers/arxiv-2407.21594/RankEqualities.lean` takes the orthogonal swap matrix
  $V = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ and positive-definite
  $A = V\,\mathrm{diag}(4, 1)\,V^*$ with $\alpha = 1/2$ and
  $D = \mathrm{diag}(1/2, \sqrt{1/2})$, proving that $B = V D$ is invertible yet
  $B^* A B = \mathrm{diag}(1, 1/2) \neq V\,\mathrm{diag}(1, 1/2)\,V^*$.
- **Amended formalization**: Setting $B' = V D V^*$ yields
  $B'^* A B' = V\,\mathrm{diag}(1, \alpha)\,V^*$ directly
  (`exists_congruence_missing_conjTranspose_ne`), and
  `exists_isUnit_conj_intrinsicDimension_eq_one_add` in
  `Papers/arxiv-2407.21594/RankEqualities.lean` proves for every positive semidefinite $A$ of
  rank $\ge 2$ and every $\alpha \in (0, 1)$ that $B' = V D V^*$ is invertible with
  $\mathrm{intdim}(B'^* A B') = 1 + (r - 1)\alpha$.

---

### 3. Section 4.2 Remark on Cholesky Factors (`sec4.tex:206–217`)

- **Compiled source claim**: For a Hermitian positive semi-definite matrix $A \in \mathbb{C}^{n\times n}$
  with pivoted Cholesky factorization $P^* A P = L L^*$, where $P \in \mathbb{R}^{n\times n}$ is a
  permutation matrix and $L \in \mathbb{C}^{n\times n}$, the remark concludes from Theorem
  4.1 and Remark 4.2 that $\mathrm{intdim}(A) \le \mathrm{intdim}(L)$.
- **Note**: A Cholesky factor $L$ is lower triangular and generally not Hermitian
  positive semi-definite, so Theorem 4.1 ($\mathrm{sr}(L) \le \mathrm{intdim}(L)$) does
  not apply to $L$ (and $\mathrm{intdim}$ is only defined for Hermitian positive semi-definite
  matrices in Section 2.2). Even if one extends the formula $\mathrm{re}\,\mathrm{tr}(L)/\|L\|_2$
  to non-Hermitian matrices, it can be strictly smaller than $1 \le \mathrm{intdim}(A)$, even for
  an unpivoted lower-triangular Cholesky factor with strictly positive diagonal entries of a
  positive-definite real matrix.
- **Lean counterexample**: `exists_cholesky_factor_intrinsicDimension_lt` in
  `Papers/arxiv-2407.21594/CrossProduct.lean` takes
  $$L = \begin{bmatrix} 1 & 0 \\ 1 & 1/4 \end{bmatrix}, \qquad
  A = L L^T = \begin{bmatrix} 1 & 1 \\ 1 & 17/16 \end{bmatrix}, \qquad P = I_2,$$
  proving $A$ is positive definite, $L$ is lower triangular with strictly positive diagonal,
  $P^T A P = L L^T$, and $\mathrm{re}\,\mathrm{tr}(L)/\|L\|_2 < 1 \le \mathrm{intdim}(A)$
  (since $\mathrm{tr}(L) = 5/4 < \sqrt{2} \le \|L\|_2$).
- **Amended theorems**: `Papers/arxiv-2407.21594/CrossProduct.lean` proves:
  1. `intrinsicDimension_eq_stableRank_of_unitary_conj_eq_mul_conjTranspose` and
     `intrinsicDimension_le_pStableRank_one_of_unitary_conj_eq_mul_conjTranspose`:
     $\mathrm{intdim}(A) = \mathrm{sr}(L) \le \mathrm{sr}_1(L)$ universally for any unitary (or
     permutation) $P$ and any factor $L$ with $P^* A P = L L^*$.
  2. `intrinsicDimension_le_of_unitary_conj_eq_mul_conjTranspose` and
     `intrinsicDimension_le_intrinsicDimension_sqrt`:
     $\mathrm{intdim}(A) \le \mathrm{intdim}(L)$ holds whenever $L$ is Hermitian positive
     semi-definite, in particular for $L = A^{1/2}$ (the Hermitian positive semi-definite square
     root mentioned in the same remark).

---

### 4. Section 5.1 Lemma 5.2, Eq. (5.2) (`sec5.tex:53–56`)

- **Compiled source claim**: If $1 \le p \le q \le \infty$, then
  $\|A\|_{(1)} \le \|A\|_{(p)} \le \|A\|_{(q)} \le \|A\|_{(\infty)}$ (Schatten $p$-norms).
- **Note**: Because the Schatten $p$-norm is the $\ell^p$-norm of the singular
  values, it is antitone (nonincreasing) in $p$, not monotone increasing:
  $\|A\|_2 = \|A\|_{(\infty)} \le \|A\|_{(q)} \le \|A\|_{(p)} \le \|A\|_{(1)}$.
  (Notice that the later monotonicity remark in Section 5.2, `sec5.tex:171–177`, relies on the
  correct antitone direction when stating $1 \le \mathrm{sr}_p(A) \le \mathrm{sr}_q(A) \le r$
  for $1 \le q \le p \le \infty$.)
- **Lean counterexample**: `schattenNorm_mono_counterexample` in
  `Papers/arxiv-2407.21594/SchattenAux.lean` evaluates on $A = I_2 \in \mathbb{C}^{2 \times 2}$,
  proving $\|I_2\|_2 = 1 < \sqrt{2} = \|I_2\|_{(2)} < 2 = \|I_2\|_{(1)}$.
- **Amended theorems**: `schattenNorm_antitone_chain` and `tauCeti_schatten_antitone` in
  `Papers/arxiv-2407.21594/SchattenAux.lean` prove the exact antitone chain for
  $1 \le p \le q \le \infty$.

---

### 5. Section 5.1 Lemma 5.2, Eq. (5.5) (`sec5.tex:65–69`)

- **Compiled source claim**: If $Q_1 \in \mathbb{C}^{s \times m}$ with $Q_1^T Q_1 = I_m$ and
  $Q_2 \in \mathbb{C}^{\ell \times n}$ with $Q_2^T Q_2 = I_n$, then
  $\|Q_1 A Q_2^T\|_{(p)} = \|A\|_{(p)}$.
- **Note**: Over $\mathbb{C}$, preserving singular values and Schatten $p$-norms
  requires the conjugate transpose conditions $Q_1^* Q_1 = I_m$ and $Q_2^* Q_2 = I_n$ on
  $Q_1 A Q_2^*$ rather than the real transpose $Q_1^T Q_1 = I_m$, $Q_2^T Q_2 = I_n$, $Q_1 A Q_2^T$.
- **Lean counterexample**: `schattenNorm_transpose_isometry_counterexample` in
  `Papers/arxiv-2407.21594/SchattenAux.lean` takes
  $$Q_1 = \begin{bmatrix} \sqrt{2} \\ i \end{bmatrix} \in \mathbb{C}^{2 \times 1}, \qquad
  Q_2 = [1] \in \mathbb{C}^{1 \times 1}, \qquad A = [1] \in \mathbb{C}^{1 \times 1},$$
  where $Q_1^T Q_1 = (\sqrt{2})^2 + i^2 = 1 = I_1$ and $Q_2^T Q_2 = I_1$, yet $Q_1^* Q_1 = [3]$, so
  $\|Q_1 A Q_2^T\|_{(p)} = \sqrt{3} \neq 1 = \|A\|_{(p)}$ for every $p > 0$ (and
  $\|Q_1 A Q_2^T\|_2 = \sqrt{3} \neq 1 = \|A\|_2$).
- **Formalized statement**: `schattenNorm_isometry_mul_mul_conjTranspose` in
  `Papers/arxiv-2407.21594/SchattenAux.lean` proves $\|Q_1 A Q_2^*\|_{(p)} = \|A\|_{(p)}$ for all
  $p > 0$ under $Q_1^* Q_1 = I_m$ and $Q_2^* Q_2 = I_n$ over any `RCLike` scalar field ($\mathbb{R}$
  or $\mathbb{C}$).

---

### 6. Section 5.3 Rank-One Perturbation Example Diagonal Display (`sec5.tex:280–293`)

- **Compiled source display (`sec5.tex:285`)**: Given
  $A = \begin{bmatrix} 0 & 0 \\ 0 & 1 \end{bmatrix}$ and
  $B = \begin{bmatrix} \beta & 0 \\ 0 & 0 \end{bmatrix}$ ($\beta > 1$), line 285 displays
  $A + B = \begin{bmatrix} 1 & 0 \\ 0 & \beta \end{bmatrix}$.
- **Note**: The actual sum is $A + B = \begin{bmatrix} \beta & 0 \\ 0 & 1 \end{bmatrix}$, with the
  diagonal entries $\beta$ and $1$ in the opposite order. Because both diagonal matrices share the
  singular values $\{\beta, 1\}$, the displayed $p$-stable rank formula
  $\mathrm{sr}_p(A + B) = \frac{1^p + \beta^p}{\beta^p} = 1 + \frac{1}{\beta^p} \to 1$
  ($\beta \to \infty$) holds identically for the true sum $A + B$.
- **Formalized statement**: `pStableRank_add_rank_one_example` and
  `tendsto_pStableRank_add_rank_one_example` in `Papers/arxiv-2407.21594/PStableRank.lean` prove
  $A + B = \mathrm{diag}(\beta, 1)$, $A + B \neq \mathrm{diag}(1, \beta)$ for $\beta > 1$,
  $\mathrm{sr}_p(A + B) = 1 + 1/\beta^p$, and $\mathrm{sr}_p(A + B) \to 1$ as $\beta \to \infty$
  for every $p > 0$.

## Source & Attribution

- **Title**: *Stable Rank and Intrinsic Dimension of Real and Complex Matrices*
- **Author(s)**: Ilse C. F. Ipsen, Arvind K. Saibaba
- **Copyright**: Copyright © 2025 Ilse C. F. Ipsen, Arvind K. Saibaba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.21594 (`arXiv:2407.21594v2`); DOI:
  https://doi.org/10.1137/24m1681537; *SIAM Journal on Matrix Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  are an AI-generated mathematical formalization adapted from the source preprint (with
  formalization notes and repairs documented in `## Formalization Notes`). No endorsement by or affiliation with
  the original authors or copyright holders is implied.

## Scope

The formalization covers all definitions, theorems, corollaries, examples, and mathematical remarks
in the compiled `arXiv:2407.21594v2` paper (`paper.tex`, `sec1.tex`–`sec5.tex`), strictly
excluding `\begin{comment}...\end{comment}` blocks (`sec1.tex` lines 9–47; `sec3.tex` lines 127–189
and 331–415; `sec5.tex` lines 521–571) and `%`-comments. Every theorem is proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s or
additional axioms.

## Section-to-Module Mapping

All declarations below are in `namespace Papers.arxiv_2407_21594`.

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1.3 Auxiliary results & §5.1 Schatten `p`-norms | [`SchattenAux.lean`](Papers/arxiv_2407_21594/SchattenAux.lean) | `l2_opNorm_le_add_right_of_posSemidef`, `schattenNorm_mul_le_l2_opNorm_mul`, `schattenNorm_mul_le_mul_l2_opNorm`, `norm_trace_le_schattenNorm_one`, `schattenNorm_le_rank_rpow_mul_l2_opNorm`, `schattenNorm_antitone_chain`, `tauCeti_schatten_antitone`, `schattenNorm_mul_le_mul`, `schattenNorm_mul_mul_le`, `schattenNorm_isometry_mul_mul_conjTranspose`, `schattenNorm_mono_counterexample`, `schattenNorm_transpose_isometry_counterexample` |
| §2.1–2.2 & §5.2 Core definitions | [`Defs.lean`](Papers/arxiv_2407_21594/Defs.lean) | `stableRank`, `intrinsicDimension`, `pStableRank`, `pStableRankENN`, `pStableRankENN_top_eq_one` |
| §1 Geometric-decay example & §2 Basic properties | [`BasicProperties.lean`](Papers/arxiv_2407_21594/BasicProperties.lean) | `stableRank_geometricDecay_eq`, `stableRank_geometricDecay_ne_paper_formula`, `one_le_stableRank`, `stableRank_le_rank`, `frobenius_norm_eq_sqrt_stableRank_mul_l2_opNorm`, `frobenius_norm_le_sqrt_stableRank_mul_l2_opNorm`, `frobenius_norm_mul_le_sqrt_min_stableRank`, `min_stableRank_le_min_rank`, `frobenius_norm_mul_le_sqrt_min_rank`, `stableRank_fromBlocks_zero_le`, `min_le_stableRank_fromBlocks_zero`, `one_le_intrinsicDimension_of_posSemidef`, `intrinsicDimension_le_rank_of_posSemidef`, `intrinsicDimension_fromBlocks_le`, `intrinsicDimension_conjTranspose_mul_self`, `intrinsicDimension_eq_stableRank_sqrt` |
| §3.1–3.2 Deletion, sums & rank-1 updates | [`RankInequalities.lean`](Papers/arxiv_2407_21594/RankInequalities.lean) | `stableRank_deleteTrailingCol_example`, `stableRank_deleteTrailingRow_example`, `intrinsicDimension_deleteTrailingPrincipal_example`, `stableRank_add_counterexample`, `intrinsicDimension_add_le`, `one_le_intrinsicDimension_add_of_posSemidef_rank_one`, `intrinsicDimension_add_sub_le_one`, `intrinsicDimension_add_bounds_of_rank_one`, `intrinsicDimension_add_bounds_of_eq_one`, `intrinsicDimension_zero_add_eq_one`, `intrinsicDimension_add_rank_one_counterexample`, `tendsto_intrinsicDimension_add_rank_one_counterexample` |
| §3.3 Rank of a product | [`RankProduct.lean`](Papers/arxiv_2407_21594/RankProduct.lean) | `stableRank_mul_counterexample`, `intrinsicDimension_mul_counterexample`, `stableRank_mul_le_min_of_unitary_left`, `stableRank_mul_le_min_of_unitary_right`, `intrinsicDimension_smul_one_mul_le_min`, `intrinsicDimension_mul_smul_one_le_min` |
| §4.1 Nonsingular multiplication & congruence | [`RankEqualities.lean`](Papers/arxiv_2407_21594/RankEqualities.lean) | `exists_isUnit_mul_stableRank_eq_rank`, `exists_isUnit_mul_stableRank_eq_one_add`, `stableRank_unitary_mul_unitary`, `exists_isUnit_conj_intrinsicDimension_eq_rank`, `exists_isUnit_conj_intrinsicDimension_eq_one_add`, `intrinsicDimension_unitary_conj`, `exists_congruence_missing_conjTranspose_ne` |
| §4.2 Cross products & Cholesky/square-root factors | [`CrossProduct.lean`](Papers/arxiv_2407_21594/CrossProduct.lean) | `stableRank_conjTranspose_mul_self_le`, `stableRank_mul_conjTranspose_self_le`, `intrinsicDimension_conjTranspose_mul_self_le`, `crossProduct_strict_lt_example`, `intrinsicDimension_eq_stableRank_of_unitary_conj_eq_mul_conjTranspose`, `intrinsicDimension_le_pStableRank_one_of_unitary_conj_eq_mul_conjTranspose`, `intrinsicDimension_le_of_unitary_conj_eq_mul_conjTranspose`, `intrinsicDimension_le_intrinsicDimension_sqrt`, `exists_cholesky_factor_intrinsicDimension_lt` |
| §5.2–5.3 `p`-stable rank properties & sum inequalities | [`PStableRank.lean`](Papers/arxiv_2407_21594/PStableRank.lean) | `schattenNorm_eq_pStableRank_rpow_mul_l2_opNorm`, `schattenNorm_le_pStableRank_rpow_mul_l2_opNorm`, `schattenNorm_mul_le_pStableRank_rpow_mul_l2_opNorm`, `pStableRank_two`, `pStableRank_one_of_posSemidef`, `pStableRank_conjTranspose_mul_self`, `pStableRank_eq_pStableRank_two_mul_sqrt`, `pStableRankENN_anti_left`, `tendsto_pStableRank_nhdsWithin_zero`, `pStableRank_add_rpow_le`, `sqrt_stableRank_add_le`, `one_le_pStableRank_add_rpow_of_posSemidef_rank_one`, `pStableRank_add_rpow_sub_le_one`, `pStableRank_add_rpow_bounds_of_rank_one`, `pStableRank_zero_add_rpow_eq_one`, `pStableRank_add_rank_one_example`, `tendsto_pStableRank_add_rank_one_example`, `sqrt_stableRank_add_sub_le_one`, `sqrt_stableRank_add_le_add_one` |
| §5.4–5.5 Product inequalities & conditioning bounds | [`PStableRankBounds.lean`](Papers/arxiv_2407_21594/PStableRankBounds.lean) | `pStableRank_mul_bounds`, `pStableRank_mul_bounds_eq_of_unitary`, `stableRank_mul_bounds`, `intrinsicDimension_mul_bounds`, `pStableRank_conjTranspose_mul_self_le`, `pStableRank_add_rpow_bounds`, `pStableRank_add_rpow_bounds_of_posSemidef`, `sqrt_stableRank_add_bounds`, `intrinsicDimension_add_hermitian_bounds`, `intrinsicDimension_add_bounds_of_posSemidef` |
| Umbrella export | [`../arxiv-2407.21594.lean`](Papers/arxiv_2407_21594/) | Re-exports all paper modules |
