# On the Optimality of CVOD-based Column Selection (`arXiv:2403.00121`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maria Emelianenko and Guy B. Oldaker IV, *On the Optimality of CVOD-based
Column Selection* (`arXiv:2403.00121v2`), carried out inside `namespace Papers.arxiv_2403_00121`.

## Formalization Notes

The notes below record the statement discrepancies and formalization scope choices identified in
the compiled LaTeX source (`main.tex`, `arXiv:2403.00121v2`) during formalization in Lean 4,
together with explicit counterexamples and the amended statements proved in
`Papers.arxiv_2403_00121`.

---

### 1. Missing $\sqrt{2}$ Factor in Subspace Distance Identity (Theorem 2)

- **Source location**: `main.tex`, lines 444–449
  (Theorem 2).
- **Source statement**: For $n \times n$ orthogonal matrices $W = [W_1 \mid W_2]$ and
  $Z = [Z_1 \mid Z_2]$ with $W_1, Z_1 \in \mathbb{R}^{n \times k}$, the source states
  $$\|W_1 W_1^T - Z_1 Z_1^T\|_F = \|W_1^T Z_2\|_F = \|Z_1^T W_2\|_F.$$
- **Note**: In the proof (`main.tex` lines 454–458),
  $$W^T(W_1 W_1^T - Z_1 Z_1^T)Z = \begin{bmatrix} 0 & W_1^T Z_2 \\ -W_2^T Z_1 & 0 \end{bmatrix}$$
  has squared Frobenius norm $\|W_1^T Z_2\|_F^2 + \|W_2^T Z_1\|_F^2 = 2 \|W_1^T Z_2\|_F^2$
  rather than $\|W_1^T Z_2\|_F^2$. Taking square roots yields $\sqrt{2}\|W_1^T Z_2\|_F$.
- **Counterexample**: `Papers.arxiv_2403_00121.golub_paper_counterexample`
  (`Papers/arxiv_2403_00121/Preliminaries.lean`), taking $n = 2$, $k = 1$, $W = I_2$, and
  $Z = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$, where
  $\|W_1 W_1^T - Z_1 Z_1^T\|_F = \sqrt{2} \neq 1 = \|W_1^T Z_2\|_F$.
- **Formalized statement**: `Papers.arxiv_2403_00121.golub_subspace_distance` and
  `Papers.arxiv_2403_00121.golub_subspace_distance_of_compl`:
  $$\|W_1 W_1^T - Z_1 Z_1^T\|_F = \sqrt{2}\,\|W_1^T Z_2\|_F \quad\text{and}\quad
    \|W_1^T Z_2\|_F = \|Z_1^T W_2\|_F.$$

---

### 2. Missing $\sqrt{2}$ Factor in Projector Perturbation Bound (Lemma 2)

- **Source location**: `main.tex`, lines 489–492
  (Lemma 2).
- **Source statement**: For $A \in \mathbb{R}^{m \times n}$ of rank $\rho$, $r < \rho$, top-$r$ left
  singular basis $U_r$, and full-column-rank $C \in \mathbb{R}^{m \times r}$ formed from columns of
  $A$, the source states
  $$\|U_r U_r^T - C C^\dagger\|_F \le \|A - A_r\|_F \|C^\dagger\|_2.$$
- **Note**: The proof (`main.tex` line 497) applies Theorem 2 to identify
  $\|U_r U_r^T - Q Q^T\|_F$ with $\|\bar{U}_r^T Q\|_F$, omitting the $\sqrt{2}$ factor from
  Theorem 2.
- **Counterexample**: `Papers.arxiv_2403_00121.bound_paper_counterexample`
  (`Papers/arxiv_2403_00121/Preliminaries.lean`), taking $A = \mathrm{diag}(2, 1)$, $r = 1$,
  $U_1 = e_0$, and $C = e_1$ (the second column of $A$), where
  $\|U_1 U_1^T - C C^\dagger\|_F = \sqrt{2} > 1 = \|A - A_1\|_F \|C^\dagger\|_2$.
- **Formalized statement**: `Papers.arxiv_2403_00121.proj_sub_pinv_frobenius_norm_le`:
  $$\|U_r U_r^T - C C^\dagger\|_F \le \sqrt{2}\,\|A - A_r\|_F \|C^\dagger\|_2.$$
  Moreover, in the proof of Theorem 3 (`main.tex` line 547), directly decomposing
  $$(I_m - Q_i Q_i^T) V_i = (I_m - Q_i Q_i^T)\hat{U}_i(\hat{U}_i^T V_i) +
    (I_m - Q_i Q_i^T)(I_m - \hat{U}_i \hat{U}_i^T) V_i$$
  avoids the $\sqrt{2}$ loss altogether (`frobenius_norm_one_sub_mul_pinv_le_of_isTopLeftSingularBasis`),
  preserving the exact constant $1 + \|C_i^\dagger\|_2 \|V_i\|_2$ in `csspError`.

---

### 3. Projected Block Rank Sufficiency in `PartitionedCSSP` (Lemma 3, Theorem 3, and Theorem 5)

- **Source location**: `main.tex`, lines 509–511
  (Lemma 3), lines 531–536 (Theorem 3), and lines 607–610 (Theorem 5).
- **Source statement**: For any CSSP algorithm $\mathcal{M}_{\mathsf{CSSP}}$ returning linearly
  independent columns, column partition $\{V_i\}_{i=1}^k$, target rank $0 < r < \rho$, and
  multi-index $d = (d_1, \dots, d_k)$, Lemma 3 concludes without additional rank assumptions on
  the projected blocks $\tilde{V}_s = (I_m - C_{<s} C_{<s}^\dagger) V_{\sigma(s)}$ that the output
  $C$ has full column rank; Theorems 3 and 5 depend on Lemma 3.
- **Note**: In the inductive step (`main.tex` lines 514–516), $\mathcal{M}_{\mathsf{CSSP}}$
  can return $d_{\sigma(s)}$ linearly independent columns from $\tilde{V}_s$ only when
  $\mathrm{rank}(\tilde{V}_s) \ge d_{\sigma(s)}$. If $\mathrm{rank}(\tilde{V}_s) < d_{\sigma(s)}$
  (which can occur even when $\sum_i d_i < \rho$ and $d_i$ are chosen via
  `UpdateCentroidsAdapt`), no $d_{\sigma(s)}$-column subset of $\tilde{V}_s$ has rank
  $d_{\sigma(s)}$.
- **Counterexample**: `Papers.arxiv_2403_00121.independent_paper_counterexample`
  (`Papers/arxiv_2403_00121/Preliminaries.lean`), constructing an explicit $5 \times 9$ matrix $A$
  of rank $5$ partitioned into $k = 4$ clusters (three $2$-column blocks and one $3$-column block)
  with $d = (1, 1, 1, 1)$ ($\forall i,\, d_i > 0$, $\sum_i d_i = 4 < 5$, recovered by
  `adaptClusterDims` from the top $4$ block singular values $50, 25\sqrt{2}, 25\sqrt{2}, 5$
  with each $U_i$ a top-$1$ left singular basis of $V_i$), where the first three blocks span
  $\mathbb{R}^2 \times \{0\}^3$ and the fourth block spans $\{0\}^2 \times \mathbb{R}^3$, forcing
  $\mathrm{rank}(C) \le 3 < 4$ for every `IsValidCSSPSelector` routine.
- **Formalized statement**: `Papers.arxiv_2403_00121.partitionedCSSP_rank_eq` (Lemma 3) adds
  the explicit projected block rank-sufficiency hypothesis
  `hrank_cond : ∀ s, d (σ s) ≤ rank(Ṽ_s)`. Because Theorem 3 (`csspError`, `csspError_cvod`,
  `csspError_adaptCvod`, `csspError_adaptCvodIter`, `csspError_cvod_tol`, `csspError_adaptCvod_tol`)
  and Theorem 5 (`cvodCsspError`, `cvodCsspError_cvod`, `cvodCsspError_adaptCvod`,
  `cvodCsspError_adaptCvodIter`, `cvodCsspError_cvod_tol`, `cvodCsspError_adaptCvod_tol`) rely on
  `partitionedCSSP_rank_eq`, they inherit this `hrank_cond` hypothesis.

---

### 4. Missing Square Root on $\mathcal{G}^*$ in CSSP Error Bound (Theorem 3)

- **Source location**: `main.tex`, lines 531–536
  (Theorem 3).
- **Source statement**: The theorem statement writes
  $$\|(I_m - C C^\dagger) A\|_F \sim \mathcal{O}(\mathcal{G}^*)$$
  without a square root on the CVOD energy $\mathcal{G}^*$.
- **Note**: The proof (`main.tex` lines 540–556) bounds the squared error
  $$\|(I_m - C C^\dagger) A\|_F^2 \le \zeta^2 \sum_{i=1}^k \|(I_m - U_i U_i^T) V_i\|_F^2 = \zeta^2 \mathcal{G}^*,$$
  so taking square roots yields $\|(I_m - C C^\dagger) A\|_F \le \zeta \sqrt{\mathcal{G}^*}$ (which
  is also the bound used in Theorem 5 on `main.tex` line 609). As $A \to 0$,
  $\|(I_m - C C^\dagger) A\|_F$ scales linearly in $\|A\|$ whereas $\mathcal{G}^*$ scales
  quadratically.
- **Counterexample**: `Papers.arxiv_2403_00121.csspError_paper_counterexample`
  (`Papers/arxiv_2403_00121/ErrorBounds.lean`), taking $A = \mathrm{diag}(1/5, 1/10)$, $k = 1$,
  $d_0 = 1$, and $U_0 = [1, 0]^T$, where $\mathcal{G}^* = 1/100$, $\zeta \in \{2, 3\}$, and
  $$\zeta \mathcal{G}^* \le \frac{3}{100} < \frac{1}{10} \le \|(I_2 - C C^\dagger) A\|_F.$$
- **Formalized statement**: `Papers.arxiv_2403_00121.csspError`:
  $$\|(I_m - C C^\dagger) A\|_F \le \zeta \sqrt{\mathcal{G}^*}.$$

---

### 5. Iterative and Tolerance-Terminated `CVOD` / `adaptCVOD` Scope (Theorems 3, 4, and 5)

- **Scope note**: Both `CVOD` and `adaptCVOD` are formalized as arbitrary-iteration loops
  (`cvodIter`, `adaptCvodIter`, `adaptCvodResult`, with monotone energy descent
  `cvodIterEnergy_antitone` and `adaptCvodIterEnergy_antitone`) and as $\varepsilon$-tolerance
  while-loop terminated algorithms (`cvod` / `cvodStopIter` / `cvod_tol_spec` and `adaptCvod` /
  `adaptCvodStopIter` / `adaptCvod_tol_spec`), alongside the single-step `adaptCvodStep`
  specialization (`*_adaptCvod`). Because `CVOD` and `adaptCVOD` (`main.tex` lines 172–173, 248)
  update centroids before reassigning Voronoi sets in each iteration, the `_cvod`, `_adaptCvod`,
  `_adaptCvodIter`, and `*_tol` error-bound specializations apply `updateCentroidsFixed` to the
  terminal partition so each centroid is a top-$d_i$ left singular basis of its final block.

## Source & Attribution

- **Title**: *On the Optimality of CVOD-based Column Selection*
- **Author(s)**: Maria Emelianenko, Guy B. Oldaker IV
- **Copyright**: Copyright © 2024 Maria Emelianenko, Guy B. Oldaker IV (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00121v2 (`arXiv:2403.00121v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All definitions, algorithms, lemmas, main theorems, counterexamples, and non-degenerate joint
intended-domain witnesses are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero `sorry`s:

- **Canonical carriers**: Matrices are modeled directly on `Matrix (Fin m) (Fin n) ℝ`, inner-product
  spaces on `EuclideanSpace ℝ (Fin m)`, orthogonal matrices on `Matrix.orthogonalGroup (Fin n) ℝ`,
  Moore–Penrose pseudoinverses on `Matrix.pinv`, truncated SVDs on `Matrix.truncatedSVD`,
  orthonormal bases on `Matrix.IsOrthonormalCols`, and top-$r$ left singular bases on
  `Matrix.IsTopLeftSingularBasis`.
- **CSSP selectors (`IsValidCSSPSelector`, `greedyCSSP`)**: Arbitrary column-subset selection
  algorithms returning $d$ linearly independent columns whenever $d \le \mathrm{rank}(B)$ are
  modeled via `IsValidCSSPSelector`, alongside a concrete constructive witness `greedyCSSP`
  (`greedyCSSP_isValid`).
- **Compiled-source discrepancies**: Four statement discrepancies in the compiled preprint
  (`main.tex`, `arXiv:2403.00121v2`) are documented in
  `## Formalization Notes`, each accompanied by a formal Lean counterexample and the
  amended theorem:
  1. Missing $\sqrt{2}$ in Theorem 2 (`golub_paper_counterexample`,
     `golub_subspace_distance`).
  2. Missing $\sqrt{2}$ in Lemma 2 (`bound_paper_counterexample`,
     `proj_sub_pinv_frobenius_norm_le`).
  3. Missing projected block rank condition $d_{\sigma(s)} \le \mathrm{rank}(\tilde{V}_s)$ in
     Lemma 3 (`independent_paper_counterexample`, `partitionedCSSP_rank_eq`), inherited by
     Theorem 3 (`csspError`) and Theorem 5 (`cvodCsspError`).
  4. Missing square root on $\mathcal{G}^*$ in Theorem 3
     (`csspError_paper_counterexample`, `csspError`).
- **Joint intended-domain witness**: `intended_domain_joint_witness` constructs an explicit
  non-degenerate rank-$4$ matrix $A = \mathrm{diag}(4, 3, 2, 1)$ ($m = n = 4$, $r = k = 2$)
  jointly inhabiting every hypothesis of `partitionedCSSP_rank_eq`, `csspError`, `energyError`, and
  `cvodCsspError`.

## Module Structure

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 & Frobenius / SVD helpers | `Papers.arxiv_2403_00121.FrobeniusSVD` | `frobenius_norm_sq_pythagoras_of_isOrthonormalCols`, `frobenius_norm_one_sub_mul_pinv_submatrix_le`, `pinv_eq_inv_mul_transpose_of_thin_qr`, `frobenius_norm_one_sub_isTopLeftSingularBasis_sq`, `frobenius_norm_mul_isTopLeftSingularBasis_sq`, `sq_singularValue_last_le_frobenius_norm_sub_truncatedSVD_sq`, `block_orthonormal_proj_energy_le_top_sv` |
| Section 3.1 (`CVOD`, `FindVoronoiSets`, `UpdateCentroidsFixed`) | `Papers.arxiv_2403_00121.Algorithms` | `blockMatrix`, `cvodEnergy`, `findVoronoiSets`, `cvodEnergy_findVoronoiSets_le`, `updateCentroidsFixed`, `cvodEnergy_updateCentroidsFixed_le`, `cvodStep`, `cvodIter`, `cvodEnergy_cvodIter_antitone`, `cvodIterEnergy`, `cvodIterEnergy_antitone`, `cvodStopIter`, `cvod`, `cvod_tol_spec` |
| Section 3.2 (`adaptCVOD`, `UpdateCentroidsAdapt`) | `Papers.arxiv_2403_00121.Algorithms` | `blockDiagPartition`, `frobenius_norm_blockDiagPartition_sq`, `adaptCvodGlobalEnergy_eq_cvodEnergy`, `rank_le_totalBlockSVSlots`, `adaptClusterDims_spec`, `updateCentroidsAdapt`, `adaptCvodStep`, `adaptCvodIter`, `adaptCvodResult`, `cvodEnergy_updateCentroidsAdapt_le`, `cvodEnergy_adaptCvodStep_le`, `adaptCvodIterEnergy_antitone`, `adaptCvodStopIter`, `adaptCvod`, `adaptCvod_tol_spec` |
| Section 3.3 (`PartitionedCSSP`) | `Papers.arxiv_2403_00121.Algorithms` | `IsValidCSSPSelector`, `greedyCSSP_isValid`, `sortClusterPerm`, `monotone_rank_sortClusterPerm`, `partitionedCSSP`, `partitionedCSSPIdx_eq_localIdx`, `partitionedCSSPLocalMatrix_eq_submatrix` |
| Section 4 (Lemma 1, Theorem 1 / CUR) | `Papers.arxiv_2403_00121.Preliminaries` | `lemma2_of_submatrices`, `lemma2`, `cur_error_bound_of_submatrices`, `cur_error_bound` |
| Section 4.1 (Theorem 2, Lemma 2, Lemma 3) | `Papers.arxiv_2403_00121.Preliminaries` | `golub_subspace_distance`, `golub_paper_counterexample`, `proj_sub_pinv_frobenius_norm_le`, `bound_paper_counterexample`, `partitionedCSSP_rank_eq`, `independent_paper_counterexample` |
| Section 4.2 (Theorem 3, Theorem 4, Theorem 5) | `Papers.arxiv_2403_00121.ErrorBounds` | `csspError`, `csspError_cvod`, `csspError_adaptCvod`, `csspError_adaptCvodIter`, `csspError_paper_counterexample`, `energyError`, `energyError_cvod`, `energyError_adaptCvod`, `energyError_adaptCvodIter`, `cvodCsspError`, `cvodCsspError_cvod`, `cvodCsspError_adaptCvod`, `cvodCsspError_adaptCvodIter`, `intended_domain_joint_witness` |
| Section 3.1–3.2 & 4.2 ($\varepsilon$-tolerance bounds) | `Papers.arxiv_2403_00121.AlgorithmBounds` | `csspError_cvod_tol`, `csspError_adaptCvod_tol`, `energyError_cvod_tol`, `energyError_adaptCvod_tol`, `cvodCsspError_cvod_tol`, `cvodCsspError_adaptCvod_tol` |
