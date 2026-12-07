# Formalization of `arXiv:2402.07325`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maria Emelianenko and Guy B. Oldaker IV, *Adaptive Voronoi-based Column Selection Methods for Interpretable Dimensionality Reduction* (`arXiv:2402.07325`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source (`main.tex`) of Maria Emelianenko and Guy B. Oldaker IV, *Adaptive Voronoi-based Column Selection Methods for Interpretable Dimensionality Reduction* (`arXiv:2402.07325`, submitted 2024-02-11), together with their formal Lean 4 counterexamples and amended statements.

### 1. Section 5, Lemma 5.1 (`main.tex` lines 506–515)

- **Compiled statement**: For $A \in \mathbb{R}^{m \times n}$ with $\mathrm{rank}(A) = \rho$ and target rank $0 < r < \rho$, applying $\mathsf{PartitionedDEIM}$ to the output of any of the four partitioning algorithms ($\mathsf{CVOD}$, $\mathsf{VQPCA}$, $\mathsf{adaptCVOD}$, $\mathsf{adaptVQPCA}$) returns a matrix $C \in \mathbb{R}^{m \times r}$ of full column rank.
- **Note**: At step $s + 1$ of $\mathsf{PartitionedDEIM}$, $d_{s+1} = \mathrm{rank}(U_{s+1})$ columns are selected from cluster $V_{s+1}$ using the top $d_{s+1}$ right singular vectors of the projected block $B = (I - Q Q^T) V_{s+1} = (I - C_{\le s} C_{\le s}^\dagger) V_{s+1}$. Even when $\mathrm{rank}(A) = \rho > r$ and $(V_i, U_i)$ is an exact fixed point of $\mathsf{VQPCA}$ or $\mathsf{adaptVQPCA}$, the column space of $V_{s+1}$ can overlap $\mathrm{range}(C_{\le s})$ enough that $\mathrm{rank}(B) < d_{s+1}$, in which case $B$ has zero singular values among its top $d_{s+1}$ modes and the selected columns of $V_{s+1}$ cannot all be linearly independent of $C_{\le s}$. (Note also that the output specification of $\mathsf{PartitionedDEIM}$ on line 473 already anticipates $C \in \mathbb{R}^{m \times \tilde{r}}$ with $\tilde{r} \le r$.)
- **Formal counterexample**: `Papers.arxiv_2402_07325.lemma1_counterexample_vqpca` in `Papers/arxiv_2402_07325/Lemma1Counterexample.lean` constructs an explicit $5 \times 13$ matrix `lemma1CexMatrix` of full row rank $\rho = 5 > r = 4$ and a 2-cluster partition `lemma1CexPart` that is an exact fixed point of both `vqpcaStep` and `adaptVqpcaStep` (with $d = (2, 2)$), yet fixed-width `partitionedDeim` produces a $5 \times 4$ matrix $C$ with $\mathrm{rank}(C) \le 3 < 4$, and rank-clamped `adaptivePartitionedDeim` selects strictly fewer than $4$ columns.
- **Formal repair**:
  - `Papers.arxiv_2402_07325.partitionedDeim_fullColRank_of_projectedRank` (`PartitionedDeim.lean`): under the step-wise rank condition $d_{\pi(t)} \le \mathrm{rank}((I - C_{<t} C_{<t}^\dagger) V_{\pi(t)})$, `partitionedDeim` produces a matrix of full column rank $\sum_i d_i$.
  - `Papers.arxiv_2402_07325.adaptivePartitionedDeim_fullColRank` (`PartitionedDeim.lean`): clamping each step's selection count to $\min(d_{\pi(t)}, \mathrm{rank}((I - C_{<t} C_{<t}^\dagger) V_{\pi(t)}))$ unconditionally yields a full-column-rank matrix of width $\tilde{r} \le \sum_i d_i$.

### 2. Section 7, Lemma 7.1 (`main.tex` lines 574–592)

- **Compiled statement**: Under the notation of Lemma 7.1,
  $$\|(I - C C^\dagger) A\|_F \le \sqrt{2 \tilde{k} \gamma_C}\, \|A - A_r\|_F,$$
  where $\gamma_C = \max_i \|(I - C_i C_i^\dagger) V_i\|_F^2$ and $A_r$ is the rank-$r$ truncated SVD of $A$.
- **Note**: In the proof (`main.tex` lines 583–589), the unconditional bound $\|(I - C C^\dagger) A\|_F^2 \le \tilde{k} \gamma_C$ is multiplied by $(1 + \mathcal{E}_r^2)$ (where $\mathcal{E}_r = \|A - A_r\|_F$) and divided by $\mathcal{E}_r^2$ to obtain $(1 + \mathcal{E}_r^2)/\mathcal{E}_r^2 \le 2$, which holds if and only if $1 \le \|A - A_r\|_F$. When $0 < \|A - A_r\|_F < 1$, the literal inequality fails because $\gamma_C$ is unnormalized and already scales quadratically with $A$.
- **Formal counterexample**: `Papers.arxiv_2402_07325.lemma2_counterexample_small_residual` in `Papers/arxiv_2402_07325/ErrorBounds.lean` shows that for $A = \mathrm{diag}(10, 1/10)$ ($\mathrm{rank}(A) = 2$, $r = 1$, $k = 1$) and $C$ selecting the first column, $0 < \|A - A_1\|_F = 1/10 < 1$ and $\gamma_C = 1/100$, so $\|(I - C C^\dagger) A\|_F = 1/10 > \sqrt{2 / 100} \cdot (1/10) = \sqrt{2 \tilde{k} \gamma_C}\, \|A - A_1\|_F$.
- **Formal repair**:
  - `Papers.arxiv_2402_07325.lemma2_frobenius_residual_le_uncond` (`ErrorBounds.lean`): proves the unconditional scale-free bound $\|(I - C C^\dagger) A\|_F \le \sqrt{\tilde{k} \gamma_C}$ (and `lemma2_frobenius_residual_sq_le_one_add` for the intermediate $(1 + \|A - A_r\|_F^2)$ bound).
  - `Papers.arxiv_2402_07325.lemma2_frobenius_residual_le` (`ErrorBounds.lean`): proves $\|(I - C C^\dagger) A\|_F \le \sqrt{2 \tilde{k} \gamma_C}\, \|A - A_r\|_F$ under the explicit scaling hypothesis $1 \le \|A - A_r\|_F$.

### 3. Section 7, CUR Decomposition Theorem (unnumbered theorem, `main.tex` lines 596–612)

- **Compiled statement**: For $C$ and $R$ obtained from partitioned $\mathsf{DEIM}$ on $A$ and $A^T$ with final partition sizes $k_1, k_2 \le k$,
  $$\|A - C U R\|_F \le \left(\sqrt{2 k_1 \gamma_C} + \sqrt{2 k_2 \gamma_R}\right) \|A - A_r\|_F,$$
  with middle matrix $U = C^\dagger A R^\dagger$ (used in line 607) and row residual $\gamma_R = \max_j \|W_j (I - R_j^\dagger R_j)\|_F^2$ (written $\max_i$ in line 600).
- **Note**: Because the proof (`main.tex` lines 606–610) applies Lemma 7.1 separately to $A$ and $A^T$, the $\sqrt{2 k_1 \gamma_C} + \sqrt{2 k_2 \gamma_R}$ prefactor times $\|A - A_r\|_F$ likewise relies on $1 \le \|A - A_r\|_F$.
- **Formal repair**:
  - `Papers.arxiv_2402_07325.cur_frobenius_residual_le_uncond` (`ErrorBounds.lean`): proves the unconditional bound $\|A - C (C^\dagger A R^\dagger) R\|_F \le \sqrt{k_1 \gamma_C} + \sqrt{k_2 \gamma_R}$.
  - `Papers.arxiv_2402_07325.cur_frobenius_residual_le` (`ErrorBounds.lean`): proves $\|A - C (C^\dagger A R^\dagger) R\|_F \le (\sqrt{2 k_1 \gamma_C} + \sqrt{2 k_2 \gamma_R}) \|A - A_r\|_F$ under $1 \le \|A - A_r\|_F$, together with instantiations `partitionedDeim_cur_error_le` and `adaptivePartitionedDeim_cur_error_le`.

## Source & Attribution

- **Title**: *Adaptive Voronoi-based Column Selection Methods for Interpretable Dimensionality Reduction*
- **Author(s)**: Maria Emelianenko, Guy B. Oldaker IV
- **Copyright**: Copyright © 2024 Maria Emelianenko, Guy B. Oldaker IV (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.07325 (`arXiv:2402.07325v1`, submitted 2024-02-11; arXiv math.NA)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, lemmas, and theorems in Sections 2–5 and Section 7 of `arXiv:2402.07325` are formalized in Lean 4 inside `namespace Papers.arxiv_2402_07325` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**:
  - Section 2: Column-Subset Selection Problem (CSSP) Frobenius and spectral residuals, column-shift notation `B - x`, submatrix selection, and block-diagonal cluster operators.
  - Section 3: Centroidal Voronoi Orthogonal Decomposition (Algorithm `CVOD`), Vector Quantization PCA (`VQPCA`), global optimality and uniqueness of sample-mean residual shifts `βᵢ = (I - Θᵢ) x̄ᵢ`, exact Voronoi assignment with smallest-index tie-breaking (Subroutine `FindVoronoiSets`), fixed-rank left-singular-vector centroid updates (Subroutine `UpdateCentroidsFixed`), Eckart–Young optimality, monotone energy descent, and finite-iteration stopping for every tolerance `ε > 0`.
  - Section 4: Adaptive centroid updates (Subroutine `UpdateCentroidsAdapt`), global Eckart–Young optimality of the block-diagonal projector over all matrices of rank at most `r`, cluster rank accounting, and monotone energy descent and finite stopping for `adaptCVOD` and `adaptVQPCA`.
  - Section 5: Cluster rank sorting, thin-QR range projector equivalence `C C⁺ = Q Qᵀ`, incremental `PartitionedDEIM` (Algorithm `PartitionedDEIM`), rank-clamped adaptive `PartitionedDEIM`, repaired full-column-rank guarantees (Lemma 5.1), and a constructive counterexample to the unguarded statement of Lemma 5.1.
  - Section 7: Worst-case Frobenius error bounds for partitioned column selection (Lemma 7.1) and CUR matrix approximation `A ≈ C (C⁺ A R⁺) R` (unnumbered CUR Decomposition Theorem), together with a small-residual boundary counterexample (`0 < ‖A - A_r‖_F < 1`).
- **Out of formal theorem scope**: Empirical benchmark experiments in Section 6 (synthetic sparse matrices `SNN1E3` and MNIST datasets) and informal asymptotic operation-count expressions in Section 7.
- **Formalization conventions**: Where the pseudocode in `UpdateCentroidsAdapt` and `PartitionedDEIM` leaves equal singular values or equal cluster ranks unordered, the formalization uses deterministic lexicographic tie-breaking (`clusterSingularOrderEquiv` and `sortOrderByRank`). See `## Formalization Notes` for statement discrepancies identified and repaired in Sections 5 and 7.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2402_07325.Partitioning` | Sections 2 & 3 (Algorithm `CVOD`, Subroutines `FindVoronoiSets` & `UpdateCentroidsFixed`) | `csspFrobResidual`, `csspL2Residual`, `IsOrthProj`, `cvodEnergy`, `vqpcaEnergy`, `vqpcaEnergy_optimalShift_le`, `findVoronoiSets`, `topLeftSingularCols`, `topLeftSingularCols_optimal_orthProj`, `cvodEnergy_cvodStep_le`, `vqpcaEnergy_vqpcaStep_le`, `exists_cvod_delta_le`, `exists_vqpca_delta_le` |
| `Papers.arxiv_2402_07325.AdaptivePartitioning` | Section 4 (Subroutine `UpdateCentroidsAdapt`) | `clusterSingularOrderEquiv`, `adaptClusterRanks`, `sum_adaptClusterRanks`, `adaptCentroids`, `adaptCentroids_global_optimal`, `cvodEnergy_adaptCvodStep_le`, `vqpcaEnergy_adaptVqpcaStep_le`, `exists_adaptCvod_delta_le`, `exists_adaptVqpca_delta_le` |
| `Papers.arxiv_2402_07325.PartitionedDeim` | Section 5 (Algorithm `PartitionedDEIM`, repaired Lemma 5.1) | `sortOrderByRank`, `topRightSingularCols`, `fullColRank_submatrixCols_deim_topRightSingularCols`, `mul_pinv_eq_qr_proj_of_rank_eq`, `partitionedDeim`, `partitionedDeim_fullColRank_of_projectedRank`, `adaptivePartitionedDeim`, `adaptivePartitionedDeim_fullColRank` |
| `Papers.arxiv_2402_07325.Lemma1Counterexample` | Section 5 (counterexample to literal Lemma 5.1) | `lemma1CexMatrix`, `lemma1Cex_vqpcaStep_fix`, `lemma1Cex_adaptVqpcaStep_fix`, `lemma1_counterexample_vqpca` |
| `Papers.arxiv_2402_07325.ErrorBounds` | Section 7 (Lemma 7.1, CUR Decomposition Theorem) | `frobenius_norm_sub_proj_sq_le_of_range_le`, `lemma2_frobenius_residual_le_uncond`, `lemma2_frobenius_residual_le`, `partitionedDeim_lemma2_error_le`, `lemma2_counterexample_small_residual`, `cur_frobenius_residual_le_uncond`, `cur_frobenius_residual_le`, `partitionedDeim_cur_error_le` |
