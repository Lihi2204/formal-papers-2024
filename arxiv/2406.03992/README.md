# Generalized Wedderburn Rank Reduction (`arXiv:2406.03992v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Oskar Kędzierski**, *Generalized Wedderburn Rank Reduction* (`arXiv:2406.03992v1`, submitted 2024-06-06).

## Overview & Scope

This formalization covers all compiled mathematical definitions, lemmas, theorems, corollaries, mathematical remarks, and concrete counterexamples in Sections 1–8 of `arXiv:2406.03992v1`. Every declaration resides in `namespace Papers.arxiv_2406_03992` and is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- Algebraic results are formalized over arbitrary star-ordered fields (`[Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]`, specializing directly to `ℝ` and `ℂ`), using canonical `Matrix`, `Matrix.rank`, `Matrix.pinv`, `Matrix.IsMoorePenroseInverse`, and `Matrix.UnitarySVD` carriers.
- Five minor source discrepancies in Sections 5–6 are documented in [Formalization Notes](#formalization-notes), together with formal counterexamples and sharp repaired theorems proved in `GeneralizedWedderburn.lean`.
- Section 9 (`matlab.tex`, "Examples") consists solely of illustrative MATLAB scripts reproducing numerical checks of Theorem 5.1 and Corollary 7.2 and contains no mathematical theorem statements.

## Module Map

| Module | Paper Sections | Key Formalized Results |
| --- | --- | --- |
| [`GrevilleAndClassic.lean`](Papers/arxiv_2406_03992/GrevilleAndClassic.lean) | Sections 1–3 (`introduction.tex`, `notation.tex`, `prelim.tex`) | Moore–Penrose orthogonal projections; Lemma 3.1 (`cancel_in_rowsp_and_colsp`); Lemma 3.2 (`ker_mulVecLin_mul_eq_of_rank_eq_of_rank_eq`); Greville's condition (`pinv_mul_eq_iff_greville`) & Corollary 3.3 (`pinv_mul_eq_iff_ker_eq_of_rank_eq`); Lemma 1.1 classical Wedderburn reduction (`rank_classicWedderburnVec`, `rank_classicWedderburnBlock`). |
| [`ProjectionFormula.lean`](Papers/arxiv_2406_03992/ProjectionFormula.lean) | Section 4 (`proj.tex`) | Oblique projection `obliqueProj`; Lemmas 4.1–4.2 (`obliqueProj_of_isCompl`, `rank_obliqueProj`, `range_obliqueProj`, `ker_obliqueProj`); Examples 4.3–4.4; Lemmas 4.5–4.6 (`isIdempotentElem_pinv_iff_of_isIdempotentElem`, `pinv_mul_of_isOrthProjection`); Corollaries 4.7–4.8 (`pinv_mul_orthProj_eq_prescribed_proj`, `one_sub_obliqueProj`); Lemmas 4.9, 4.11–4.12 & Corollary 4.10 (`obliqueProj_of_pinv_mul_eq`, `pinv_mul_eq_tfae`). |
| [`GeneralizedWedderburn.lean`](Papers/arxiv_2406_03992/GeneralizedWedderburn.lean) | Sections 5–6 (`generalized_wedd.tex`, `wedd_decomp.tex`) | Generalized Wedderburn reduction `genWedderburn`; Theorem 5.1 (`rank_genWedderburn`, `ker_genWedderburn`); Corollary 5.3; Lemma 5.4; Corollary 5.5; Lemma 5.6; Corollary 5.7; Lemma 5.8 (Ameli–Shadden); Lemma 5.9; Lemma 6.1 Wedderburn decomposition & pseudoinverse formula (`eq_mul_pinv_mul_of_rank_eq`, `pinv_eq_pinv_mul_mul_pinv_of_rank_eq`); Corollaries 6.2–6.3 & Lemma 6.4 meta-factorization; five source-discrepancy counterexamples and sharp repairs. |
| [`BestRankReduction.lean`](Papers/arxiv_2406_03992/BestRankReduction.lean) | Section 7 (`best_rank.tex`) | SVD submatrices & rank-1 expansion (`svd_eq_sum_rankOneTerm`); Lemma 7.1 (`svd_wedderburn_term`, `genWedderburn_svd`); Corollary 7.2 (`genWedderburn_eq_svd_of_range_eq`); Remark 7.3 full-rank cancellation (`mul_pinv_conjTranspose_mul_eq_of_full_row_rank`, `pinv_conjTranspose_mul_mul_eq_of_full_row_rank`); Examples 7.4–7.5 concrete counterexamples. |
| [`InheritedAndLattice.lean`](Papers/arxiv_2406_03992/InheritedAndLattice.lean) | Section 8 (`misc.tex`) | Lemma 8.1 (`obliqueProj_eq_tfae`) & Remark 8.2 (`obliqueProj_mul_unitary`); Remark 8.3 (i)–(v) PSD, skew-Hermitian, normal, real-diagonalizable, and nilpotent inheritance/counterexamples; Lemma 8.4 & Theorem 8.5 (`join_eq_obliqueProj_pinv`, `meet_eq_obliqueProj_pinv`, `orthProj_meet_and_join`); Lemma 8.6 & rank-complementary converse (`mul_eq_zero_of_obliqueProj_add_eq_one`, `obliqueProj_add_eq_one_of_mul_eq_zero_of_rank_add`). |

## Source & Attribution

- **Title**: *Generalized Wedderburn Rank Reduction*
- **Author(s)**: Oskar Kędzierski
- **Copyright**: Copyright © 2024 Oskar Kędzierski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03992 (`arXiv:2406.03992v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records genuine mathematical discrepancies observed in the compiled source of Oskar Kędzierski, *Generalized Wedderburn Rank Reduction* (`arXiv:2406.03992v1`), each accompanied by a formal counterexample and a sharp repaired theorem in `Papers/arxiv_2406_03992/GeneralizedWedderburn.lean`.

### 1. Corollary 5.5 (`generalized_wedd.tex:45-47`)

- **Compiled statement**: "Therefore, reduction of an orthogonal projection is an orthogonal projection."
- **Discrepancy**: The conclusion fails for general $X \neq Y$. For $A = I_2$, $X = [1, 0]^\top$, and $Y = [1, 1]^\top$, $A$ is an orthogonal projection, whereas $B = A - (AX)(Y^*AX)^+(Y^*A) = \begin{pmatrix} 0 & -1 \\ 0 & 1 \end{pmatrix}$ is idempotent but not Hermitian.
- **Counterexample**: `Papers.arxiv_2406_03992.counterexample_orthProjection_genWedderburn_not_hermitian`.
- **Repair**: Taking $Y = X$ (or, more generally, assuming $(AX)(Y^*AX)^+(Y^*A)$ is Hermitian) preserves orthogonal projections (`isOrthProjection_genWedderburn_of_eq`, `isOrthProjection_genWedderburn_iff`).

### 2. Lemma 5.6 (`generalized_wedd.tex:57`)

- **Compiled statement**: For $A \in \mathbb{K}^{m \times n}$, $P = (AX)(Y^*AX)^+Y^* \in \mathbb{K}^{m \times m}$, and $Q = X(Y^*AX)^+(Y^*A) \in \mathbb{K}^{n \times n}$ with $k = \operatorname{rank}(Y^*AX)$, the paper states $\dim \mathcal{N}(P) = \dim \mathcal{N}(Q) = m - k$.
- **Discrepancy**: Because $Q \in \mathbb{K}^{n \times n}$, its nullity is $n - k$, which differs from $m - k$ whenever $m \neq n$. For $A = [1, 0] \in \mathbb{K}^{1 \times 2}$, $X = [1, 0]^\top$, $Y = [1]$, one has $k = 1$, $\dim \mathcal{N}(P) = 0 = m - k$, and $\dim \mathcal{N}(Q) = 1 \neq 0 = m - k$.
- **Counterexample**: `Papers.arxiv_2406_03992.counterexample_finrank_ker_wedderburnRightProj_ne`.
- **Repair**: $\dim \mathcal{N}(P) = m - k$ (`finrank_ker_wedderburnLeftProj`) and $\dim \mathcal{N}(Q) = n - k$ (`finrank_ker_wedderburnRightProj`).

### 3. Lemma 5.8 (Ameli–Shadden, `generalized_wedd.tex:77-79`)

- **Compiled statement**: "Then $B A^+ B = A^+$, that is $B$ is a $\{2\}$-inverse of $A^+$."
- **Discrepancy**: The displayed equation prints $A^+$ on the right-hand side instead of $B$ (the proof in `generalized_wedd.tex:81-83` correctly derives $B A^+ B = B$, which is the definition of a $\{2\}$-inverse of $A^+$). For $A = X = Y = [1] \in \mathbb{K}^{1 \times 1}$, $B = 0$, so $B A^+ B = 0 \neq [1] = A^+$.
- **Counterexample**: `Papers.arxiv_2406_03992.counterexample_genWedderburn_mul_pinv_mul_ne_pinv`.
- **Repair**: $B A^+ B = B$, i.e., `Matrix.IsOuterInverse A.pinv B` (`genWedderburn_mul_pinv_mul_self`, `isOuterInverse_pinv_genWedderburn`).

### 4. Corollary 6.2 (`wedd_decomp.tex:33-37`)

- **Compiled statement**: Under $\operatorname{rank}(Y^*AX) = \operatorname{rank}(A)$ with $P = (AX)(Y^*AX)^+Y^*$ and $Q = X(Y^*AX)^+(Y^*A)$, the corollary states $\mathcal{N}(P) = \mathcal{N}(Y^*) = \mathcal{C}(Y)$ and $\mathcal{C}(Q) = \mathcal{C}(X)$.
- **Discrepancy**: First, $\mathcal{N}(Y^*) = \mathcal{C}(Y)^\perp \neq \mathcal{C}(Y)$ in general. Second, under only $\operatorname{rank}(Y^*AX) = \operatorname{rank}(A)$, both $\mathcal{N}(P) = \mathcal{N}(Y^*)$ and $\mathcal{C}(Q) = \mathcal{C}(X)$ fail when $\operatorname{rank}(Y) > \operatorname{rank}(A)$ or $\operatorname{rank}(X) > \operatorname{rank}(A)$. For $A = \operatorname{diag}(1, 0)$ and $X = Y = I_2$, $\operatorname{rank}(Y^*AX) = 1 = \operatorname{rank}(A)$, while $\mathcal{N}(P) = \operatorname{span}\{e_2\} \neq \{0\} = \mathcal{N}(Y^*)$, $\mathcal{N}(Y^*) \neq \mathcal{C}(Y)$, and $\mathcal{C}(Q) = \operatorname{span}\{e_1\} \neq \mathbb{K}^2 = \mathcal{C}(X)$.
- **Counterexample**: `Papers.arxiv_2406_03992.counterexample_wedd_decomp_cor_ker_and_range`.
- **Repair**: Unconditionally under $\operatorname{rank}(Y^*AX) = \operatorname{rank}(A)$, one has $PAQ = PA = AQ = A$, $P^2 = P$, $Q^2 = Q$, $\mathcal{C}(P) = \mathcal{C}(A)$, $\mathcal{N}(Q) = \mathcal{N}(A)$ (`wedd_decomp_projs`), $\mathcal{N}(P) = \mathcal{N}(X^*A^*YY^*)$ (`ker_wedderburnLeftProj`), and $\mathcal{C}(Q) = \mathcal{C}(XX^*A^*Y)$ (`range_wedderburnRightProj`). Adding $\operatorname{rank}(Y) = \operatorname{rank}(A)$ yields $\mathcal{N}(P) = \mathcal{N}(Y^*)$ (`ker_wedderburnLeftProj_eq_ker_conjTranspose_of_rank_eq`), and adding $\operatorname{rank}(X) = \operatorname{rank}(A)$ yields $\mathcal{C}(Q) = \mathcal{C}(X)$ (`range_wedderburnRightProj_eq_range_of_rank_eq`).

### 5. Lemma 6.4 (`wedd_decomp.tex:53-57`)

- **Compiled statement**: "If $A = PAQ$ where $P \in \mathbb{K}^{m \times m}, Q \in \mathbb{K}^{n \times n}$ are matrices of projections then there exist matrices $X, Y$ such that $P = (AX)(Y^*AX)^+Y^*$, $Q = X(Y^*AX)^+(Y^*A)$, and $\operatorname{rank} Y^*AX = \operatorname{rank} A$."
- **Discrepancy**: The statement omits the rank hypothesis $\operatorname{rank}(P) = \operatorname{rank}(Q) = \operatorname{rank}(A)$ (which the proof assumes at `wedd_decomp.tex:63`). For $A = \operatorname{diag}(1, 0)$ and $P = Q = I_2$, $P$ and $Q$ are projections with $PAQ = A$, yet any matrix of the form $(AX)(Y^*AX)^+Y^*$ has rank at most $\operatorname{rank}(A) = 1 < 2 = \operatorname{rank}(P)$, so no such $X, Y$ exist.
- **Counterexample**: `Papers.arxiv_2406_03992.counterexample_metaFactorization_converse_without_rank`.
- **Repair**: Adding $\operatorname{rank}(P) = \operatorname{rank}(A)$ and $\operatorname{rank}(Q) = \operatorname{rank}(A)$ makes the representation valid with $X = Q$ and $Y = P^*$ (`exists_wedderburn_of_metaFactorization`).
