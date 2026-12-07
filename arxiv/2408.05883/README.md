# Formalization of *Low-Rank Approximation, Adaptation, and Other Tales* (`arXiv:2408.05883v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of **Jun Lu**, *"Low-Rank Approximation, Adaptation,
and Other Tales"* (`arXiv:2408.05883v1`, 11 August 2024). Every mathematical definition, lemma,
theorem, remark, and algorithmic update equation in Sections 1–7 of the preprint is formalized
inside `namespace Papers.arxiv_2408_05883` on shared `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`Matrix`, Frobenius and Euclidean norms, `Matrix.kroneckerVec`, `Matrix.kronecker`,
`Matrix.hadamard`, `Matrix.khatriRao`, `Matrix.blockKhatriRao`, `Matrix.piKhatriRao`,
`Matrix.pinv`, `Module.kruskalRank`, `Finset.softmax`, and
`NeuralNetwork.scaledDotProductAttention`) and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero megatheorems and zero unproved conjecture hypotheses.

## Source & Attribution

- **Title**: *Low-Rank Approximation, Adaptation, and Other Tales*
- **Author(s)**: Jun Lu
- **Copyright**: Copyright © 2024 Jun Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05883 (`arXiv:2408.05883v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2408_05883.lean`](Papers/arxiv_2408_05883/): Top-level umbrella module
  re-exporting all eight paper modules.
- [`AlternatingLeastSquares.lean`](Papers/arxiv_2408_05883/AlternatingLeastSquares.lean) (**Sections 1 & 2**):
  Matrix completion rank equivalence (`alsCompletionObj_rank_le_equivalence`,
  `alsCompletion_rank_le_equivalence`), per-example and Frobenius reconstruction objectives
  (`alsLoss`), marginal convexity and general lack of joint convexity (`convexOn_alsLoss_right`,
  `convexOn_alsLoss_left`, `not_convexOn_alsLoss_joint_of_nonempty`), vectorized ordinary
  least-squares lift (`alsTildeW`, `vec_alsUpdateZ`), positive definiteness of factor Hessians
  (`posDef_alsHessianZ`, `posDef_alsHessianZ_of_lt`, `posDef_alsHessianW`), full-rank preservation
  under unregularized ALS updates (Lemmas 1 and 2, Algorithm 1: `rank_alsUpdateZ_eq`,
  `rank_alsUpdateW_eq`, `alsStep`), objective convergence (`tendsto_alsLoss_iterate_alsStep`),
  and a strict saddle-point counterexample to Remark 1 (`exists_alsStep_fixedPoint_not_localMin`).
- [`RegularizedALS.lean`](Papers/arxiv_2408_05883/RegularizedALS.lean) (**Sections 2.1 & 2.2**):
  Unconditional positive definiteness, unique optimality, monotone descent, and objective
  convergence of $\ell_2$-regularized ALS (`alsRegLoss`, `alsRegStep`,
  `tendsto_alsRegLoss_iterate_alsRegStep`, Algorithm 2) and Hadamard-masked rank-one matrix
  completion updates (`alsMaskedColUpdateZ`, `alsMaskedRowUpdateW`, `alsMaskedRegStep`,
  `tendsto_alsMaskedRegLoss_iterate_alsMaskedRegStep`, Algorithm 3).
- [`SpecialMatrixProducts.lean`](Papers/arxiv_2408_05883/SpecialMatrixProducts.lean) (**Section 3**):
  Vector (`vecKronecker` via `Matrix.kroneckerVec`) and matrix (`⊗ₖ`) Kronecker products,
  column-wise (`Matrix.khatriRao`) and partition-wise (`partitionKhatriRao` via
  `Matrix.blockKhatriRao`) Khatri–Rao products, preservation of orthogonality, semi-orthogonality,
  triangularity (under lexicographic, product, and `finProdFinEquiv` orders), diagonality,
  positive (semi)definiteness, invertibility, and eigenpairs under Kronecker products (Lemmas 3
  and 4, Remark 3), Moore–Penrose pseudoinverse multiplicativity (`pinv_kronecker`), rank
  submultiplicativity of Hadamard products (Theorem 1: `rank_hadamard_le`), rank and trace
  multiplicativity of Kronecker products (Theorem 2: `rank_kronecker_eq`,
  `isSymm_and_trace_kronecker_of_isSymm`), matrix Kruskal rank (`matrixKruskalRank`, Definition 4
  and Lemma 5), and rank and Kruskal-rank lower bounds for Khatri–Rao products under nonvanishing
  columns (Theorems 3 and 4: `max_rank_le_rank_khatriRao`,
  `min_add_sub_one_le_matrixKruskalRank_khatriRao`).
- [`HadamardDecomposition.lean`](Papers/arxiv_2408_05883/HadamardDecomposition.lean) (**Section 4**):
  Achievability of rank $n^2$ from two rank-$n$ Hadamard factors
  (`rank_hadamard_kronecker_ones_eq`), exact two-factor variable count ($4n^3 < n^4 \iff n > 4$:
  `hadamard_two_factor_var_count_eq`, `hadamard_factor_vars_lt_entries_iff`), non-factorizability
  of general rank-$\le k^2$ matrices (`exists_rank_le_sq_not_hadamard_decomp`), three-term trace
  derivation of the auxiliary Hadamard objective (`hadamardAuxLoss_eq_trace`, `hadamardAuxLoss_add`),
  exact second-order perturbation expansions for all four factor gradients
  (`hadamardDecompLoss_add_C₁`, `_D₁`, `_C₂`, `_D₂`), and Algorithm 4 alternating gradient descent
  with strict descent (`exists_hadamardGDStep_strict_descent`).
- [`HadamardMaskedDecomposition.lean`](Papers/arxiv_2408_05883/HadamardMaskedDecomposition.lean) (**Subsections 4.1 & 4.2**):
  Rank-one column and row gradients (`hadamardColGradD₁`, `_D₂`, `hadamardRowGradC₁`, `_C₂`),
  observed-entry submatrix gradients and indicator-vector equivalences (`hadamardMaskedColGradD₁`,
  `hadamardMaskedColGradD₁_eq_indicator`), and Algorithm 5 strict descent
  (`exists_hadamardMaskedGDStep_strict_descent`).
- [`KroneckerDecomposition.lean`](Papers/arxiv_2408_05883/KroneckerDecomposition.lean) (**Section 5**):
  Uniform-block and stride-sliced Kronecker least-squares updates, uniqueness, monotone alternating
  descent, and objective convergence (Lemma 6, Algorithm 6: `norm_kroneckerOptB_sub_le`,
  `norm_kroneckerOptC_sub_le`, `kroneckerALSStep`,
  `tendsto_kroneckerDecompLoss_iterate_kroneckerALSStep`), and missing-entry Kronecker
  least-squares updates (`norm_kroneckerMaskedOptB_sub_le`, `norm_kroneckerMaskedOptC_sub_le`,
  `kroneckerMaskedOptB_apply_of_zero_or_one`, `kroneckerMaskedOptC_apply_of_zero_or_one`).
- [`KhatriRaoDecomposition.lean`](Papers/arxiv_2408_05883/KhatriRaoDecomposition.lean) (**Section 6**):
  Two-factor Khatri–Rao least-squares updates, uniqueness, and convergence (Lemma 7:
  `norm_khatriRaoOptB_sub_le`, `norm_khatriRaoOptC_sub_le`, `khatriRaoALSStep`), three-factor
  cascaded Khatri–Rao least-squares updates (Lemma 8: `norm_threeFactorKhatriRaoOptB_sub_le`,
  `norm_threeFactorKhatriRaoOptC_sub_le`, `norm_threeFactorKhatriRaoOptW_sub_le`,
  `threeFactorKhatriRaoALSStep`), and multi-factor (`Matrix.piKhatriRao`) least-squares updates
  (`norm_piKhatriRaoOptFactor_sub_le`).
- [`LowRankAdaptation.lean`](Papers/arxiv_2408_05883/LowRankAdaptation.lean) (**Section 7**):
  Forward passes with frozen weights, bias vectors, and merging ratios together with
  zero-inference-latency weight-merging equivalences and rank bounds for LoRA, LoHA (including
  strict-subset expressivity witnesses `exists_rank_le_sq_not_lohaDeltaW` and
  `exists_rank_le_four_not_lohaDeltaW`), LoKr, factored LoKr, and four-factor, multi-factor
  (`Matrix.piKhatriRao`), partition-wise, shifted-window Hadamard-combined, and partition-cascaded
  LoKH (`loraMergedW_mulVec_add_eq_loraForward`, `loha_param_and_rank_comparison`,
  `rank_lokrFactoredDeltaW_le`, `min_four_mul_sub_three_le_rank_lokhDeltaW4`,
  `min_sum_sub_le_rank_piKhatriRao`, `lokh4_param_and_rank_regime`,
  `partitionCascadedLokhDeltaW`, `card_rows_partitionCascadedLokhDeltaW_uniform`,
  `card_cols_partitionCascadedLokhDeltaW`), scaled dot-product attention (`scaledDotProductAttention`,
  bridged to `NeuralNetwork.scaledDotProductAttention`), low-rank layer compression
  (`lowRankApproxForward`), and a $16 \times 16$ Vandermonde witness in the
  $\overline{r} = 2, n = 16$ ($\overline{r}^4 = n$) regime (`exists_lokh4_vandermonde_square_witness`).

## Formalization Notes

All line numbers below refer to the compiled source `low_adaptation_approx.tex` of
`arXiv:2408.05883v1`. Each refinement below is accompanied by a compiling, standard-Lean-axioms
counterexample and sharp repaired statement in `namespace Papers.arxiv_2408_05883`.

1. **Section 2, Remark 1 (`low_adaptation_approx.tex:229–233`, `arXiv:2408.05883v1`) — Objective
   convergence vs. strict saddle points in unregularized ALS.** Remark 1 states that while
   $\|\mathbf{W}\mathbf{Z} - \mathbf{A}\|_F^2$ is not jointly convex in $(\mathbf{W}, \mathbf{Z})$,
   convergence to a local minimum is assured. Under the full-rank initialization conditions of
   Algorithm 1, the monotone nonincreasing objective sequence $L(\mathbf{W}_t, \mathbf{Z}_t)$
   converges (`Papers.arxiv_2408_05883.tendsto_alsLoss_iterate_alsStep`), whereas
   `Papers.arxiv_2408_05883.exists_alsStep_fixedPoint_not_localMin` constructs a full-rank
   $3 \times 3$ matrix $\mathbf{A} = \mathrm{diag}(10, 1, 1)$ and full-rank initial factors
   $(\mathbf{W}_0, \mathbf{Z}_0)$ ($k = 2 < 3 = m = n$) that form a fixed point of `alsStep A`
   yet admit arbitrarily small perturbations $(\mathbf{W}, \mathbf{Z})$ with strictly smaller loss
   (a strict saddle point rather than a local minimum).
2. **Section 3.3, Theorem 3 (`low_adaptation_approx.tex:949–961`, `arXiv:2408.05883v1`) —
   Nonzero-column requirement for the Khatri–Rao rank lower bound.** Theorem 3 states
   $\mathrm{rank}(\mathbf{A} \odot \mathbf{B}) \ge \max\{\mathrm{rank}(\mathbf{A}),
   \mathrm{rank}(\mathbf{B})\}$ without excluding zero columns, and its proof (line 956) applies a
   nonsingular left factor $\mathbf{S}$ to produce an all-nonzero row of $\mathbf{S}\mathbf{C}$. If
   a column of $\mathbf{B}$ is zero, that column vanishes identically in $\mathbf{S}\mathbf{B}$ and
   $\mathbf{A} \odot \mathbf{B}$: `Papers.arxiv_2408_05883.exists_rank_khatriRao_lt_max_rank`
   exhibits $\mathbf{A} = \mathbf{I}_2$ ($\mathrm{rank} = 2$) and
   $\mathbf{B} = \mathrm{diag}(1, 0)$ ($\mathrm{rank} = 1$) with
   $\mathrm{rank}(\mathbf{A} \odot \mathbf{B}) = 1 < 2$. Under the condition that $\mathbf{A}$ and
   $\mathbf{B}$ have no zero columns, `Papers.arxiv_2408_05883.max_rank_le_rank_khatriRao`
   (together with `rank_le_rank_khatriRao_left`, `rank_le_rank_khatriRao_right`, and
   `exists_isUnit_mul_row_ne_zero_of_col_ne_zero`) establishes the sharp bound over any field.
3. **Section 3.3, Theorem 4 (`low_adaptation_approx.tex:983–1001`, `arXiv:2408.05883v1`) —
   Nonzero-column requirement for Ten Berge's Kruskal-rank bound.** Theorem 4 states
   $\mathrm{rank}_k(\mathbf{A} \odot \mathbf{B}) \ge \min\{\mathrm{rank}_k(\mathbf{A}) +
   \mathrm{rank}_k(\mathbf{B}) - 1, K\}$ without Ten Berge's (2000) standing assumption that neither
   factor contains a zero column (equivalently, $\mathrm{rank}_k(\mathbf{A}) \ge 1$ and
   $\mathrm{rank}_k(\mathbf{B}) \ge 1$). `Papers.arxiv_2408_05883.exists_matrixKruskalRank_khatriRao_lt_min`
   shows on $\mathbf{A} = \mathbf{I}_2$ ($\mathrm{rank}_k = 2$) and
   $\mathbf{B} = \mathrm{diag}(1, 0)$ ($\mathrm{rank}_k = 0$) that
   $\mathrm{rank}_k(\mathbf{A} \odot \mathbf{B}) = 0 < 1 = \min\{2 + 0 - 1, 2\}$. Under
   nonvanishing columns, `Papers.arxiv_2408_05883.min_add_sub_one_le_matrixKruskalRank_khatriRao`
   and `min_add_sub_one_le_matrixKruskalRank_khatriRao_of_one_le` prove Ten Berge's bound over any
   field.
4. **Section 4 (`low_adaptation_approx.tex:1013–1015`, `arXiv:2408.05883v1`) — Variable count and
   single-nonzero-entry factorizability in Hadamard decomposition.** Line 1013 counts
   $(n^2 n + n n^2) = 2n^3$ variables for a single factor pair and compares against $n^4$ to obtain
   $n > 2$, whereas two rank-$n$ factor pairs carry $4n^3$ scalar variables, giving
   $4n^3 < n^4 \iff n > 4$ (`Papers.arxiv_2408_05883.hadamard_two_factor_var_count_eq`,
   `hadamard_factor_vars_lt_entries_iff`, `hadamard_two_factor_vars_not_lt_at_three_four`). Line
   1015 also states that a matrix having a row or column with a single nonzero entry cannot be
   factored as a Hadamard product of lower-rank matrices, whereas
   `Papers.arxiv_2408_05883.exists_hadamard_decomp_with_single_nonzero_per_row_and_col` shows
   that for every $d \ge 2$, $\mathbf{I}_{d^2} = (\mathbf{I}_d \otimes \mathbf{1}_d) \circledast
   (\mathbf{1}_d \otimes \mathbf{I}_d)$ admits exact rank-$d$ Hadamard factors.
5. **Section 4 (`low_adaptation_approx.tex:1038, 1090, 1092`, `arXiv:2408.05883v1`) —
   Transposition on $\mathbf{D}_1$ and $\mathbf{D}_2$ in Hadamard factor gradients.** Display line
   1038 and Algorithm 4 (lines 1090, 1092) omit the transpose on the right-hand factors
   $\mathbf{D}_1$ and $\mathbf{D}_2$ in $\nabla L(\mathbf{C}_1)$ and $\nabla L(\mathbf{C}_2)$,
   whereas the derivation in the proof (lines 1055, 1062, 1066) yields $\mathbf{D}_1^\top$ and
   $\mathbf{D}_2^\top$. `Papers.arxiv_2408_05883.exists_hadamardGradC₁_untransposed_ne` exhibits
   nonsingular $2 \times 2$ factors with non-symmetric $\mathbf{D}_1$ where the untransposed
   formula disagrees with $\nabla L(\mathbf{C}_1)$; `hadamardGradC₁` and `hadamardGradC₂` use the
   transposed factors, certified by `hadamardDecompLoss_add_C₁` and `hadamardDecompLoss_add_C₂`.
6. **Section 5.2 (`low_adaptation_approx.tex:1300–1308`, `arXiv:2408.05883v1`) — Trace inner
   product vs. squared Frobenius norm in masked Kronecker updates.** Lines 1301 and 1306 display
   the missing-entry block updates as
   $\|\mathbf{A}_{ij} \circledast \mathbf{C} \circledast \mathbf{M}_{ij}\|_F^2 /
   \|\mathbf{C} \circledast \mathbf{C} \circledast \mathbf{M}_{ij}\|_F^2$ (and analogously for
   $c_{ij}$), which squares entries rather than summing them.
   `Papers.arxiv_2408_05883.exists_kroneckerMasked_paperFormula_not_optimal` exhibits a partial
   $\{0, 1\}$ mask and nonzero $2 \times 2$ factors achieving zero masked loss under the true block
   projection `kroneckerMaskedOptB` / `kroneckerMaskedOptC`
   ($\mathrm{tr}(\mathbf{A}_{ij}^\top (\mathbf{C} \circledast \mathbf{M}_{ij})) /
   \|\mathbf{C} \circledast \mathbf{M}_{ij}\|_F^2$, proved in
   `kroneckerMaskedOptB_apply_of_zero_or_one` and `kroneckerMaskedOptC_apply_of_zero_or_one`) while
   both printed squared-Frobenius ratio formulas yield strictly positive masked loss.
7. **Section 6, Lemma 8 (`low_adaptation_approx.tex:1363–1387`, `arXiv:2408.05883v1`) — Fixed-factor
   column and slice indexing in cascaded Khatri–Rao updates.** In the $\mathbf{C}$-update equation of
   Lemma 8 (line 1367), $\widetilde{\mathbf{b}}_j$ is written as the
   $j$-th column of $\mathbf{B} \odot \mathbf{C}$ rather than the fixed factor
   $\mathbf{B} \odot \mathbf{W}$; and in the $\mathbf{W}$-update (lines 1383–1385), the slice index
   set $I_s$ uses column symbol $j$ and stride $n$ instead of row index $i$ and block stride $n m_2$
   matching the column expansion in the proof (lines 1391–1397).
   `Papers.arxiv_2408_05883.exists_threeFactorKhatriRao_paperC_not_optimal` and
   `Papers.arxiv_2408_05883.exists_threeFactorKhatriRao_paperIs_wrong` witness both discrepancies
   against the repaired optimal updates `threeFactorKhatriRaoOptC`, `threeFactorKhatriRaoOptW`, and
   `piKhatriRaoOptFactor`.
8. **Section 7 (`low_adaptation_approx.tex:1491, 1514`, `arXiv:2408.05883v1`) — Exact rank
   equality and Figure 4 caption width sum in LoKH.** Line 1491 states that when factor rank equals
   $k$-rank $\overline{r}$, four-factor LoKH identifies models with rank strictly greater than
   $4\overline{r} - 3$ by Theorem 4, whereas Theorem 4 gives $\ge 4\overline{r} - 3$ and equality
   is attained by Vandermonde factors (`Papers.arxiv_2408_05883.lokh4_vandermonde_rank_eq`,
   `exists_lokh4_vandermonde_square_witness`, giving rank $= 5 = 4\overline{r} - 3$ at
   $\overline{r} = 2, n = 16$). In Figure 4's caption (line 1514), the column width of horizontally
   concatenating $k$ blocks of widths $n_1, \dots, n_k$ is printed as $n = n_1 n_2 \ldots n_k$
   rather than $n = n_1 + n_2 + \dots + n_k$
   (`Papers.arxiv_2408_05883.card_cols_partitionCascadedLokhDeltaW`,
   `exists_partitionCascadedLokh_card_cols_ne_prod`).
