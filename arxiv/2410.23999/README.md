# Formalization of `arXiv:2410.23999`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of Doulaye Dembélé's preprint *"A Power Method for
Computing Singular Value Decomposition"* (`arXiv:2410.23999`, 2025).

## Formalization Notes

All items below refer strictly to the source text in
`psvd3.tex` (`arXiv:2410.23999v4`, dated `2025-12-07`). Every
counterexample satisfies all standing assumptions of the paper (`X` real of size `m × n` with
`n ≤ m`, positive algorithm settings `q ≥ 1` and `η > 0`) and is formally proved in
[Errata.lean](Papers/arxiv_2410_23999/Errata.lean) under standard Lean axioms.

### 1. EVD-to-SVD Factor Recovery (`psvd3.tex:272`, `eq-svd-eigen`)

- **Compiled statement**: Equation `(5)` (`eq-svd-eigen`) writes
  $\mathbf{W} = \mathbf{V}$, $\mathbf{D} = \boldsymbol{\Lambda}^{1/2}$, and
  $\mathbf{U} = \mathbf{XW}\boldsymbol{\Lambda}^{-1/2}$ from the eigendecomposition
  $\mathbf{X}^{\mathsf{T}}\mathbf{X} = \mathbf{V}\boldsymbol{\Lambda}\mathbf{V}^{\mathsf{T}}$
  for an arbitrary real $m \times n$ matrix $\mathbf{X}$ ($m \ge n$).
- **Note**:
  1. When $\mathbf{X}$ is rank-deficient ($\lambda_j = 0$ for some $j$),
     $\boldsymbol{\Lambda}^{-1/2}$ is undefined on the zero eigenvalues, and setting zero columns
     to $0$ produces a matrix whose columns are not unit vectors (so $\mathbf{U}^{\mathsf{T}}\mathbf{U} \neq \mathbf{I}_n$).
  2. When $m > n$, $\mathbf{XW}\boldsymbol{\Lambda}^{-1/2}$ has shape $m \times n$ rather than
     the square $m \times m$ orthogonal factor $\mathbf{U} \in O(m)$ of the full SVD.
- **Lean counterexamples (`Errata.lean`)**:
  - `erratum_evdToSvd_singular_counterexample`: on $\mathbf{X} = \mathrm{diag}(1, 0) \in \mathbb{R}^{2 \times 2}$,
    no diagonal scaling $\mathbf{XW}\,\mathrm{diag}(c)$ can have orthonormal columns.
  - `erratum_evdToSvd_rectangular_shape_counterexample`: on full-rank $3 \times 2$
    $\mathbf{X}$ ($m > n$), $\mathbf{XW}\boldsymbol{\Lambda}^{-1/2}$ is $3 \times 2$ with rank $2 < 3$
    and $\mathbf{UU}^{\mathsf{T}} \neq \mathbf{I}_3$.
- **Formalization**:
  - `repair_evdToSvd_of_pos` and `repair_evdToSvd_orderedThinSVD_of_pos`: for strictly positive
    $\Lambda_j > 0$, $\mathbf{U}_1 = \mathbf{XW}\boldsymbol{\Lambda}^{-1/2} \in \mathbb{R}^{m \times n}$
    has orthonormal columns and yields a valid thin SVD.
  - `repair_evdToSvd_general`: for arbitrary (possibly singular) $\mathbf{X}$ ($n \le m$),
    $\lambda_j = 0 \iff \mathbf{Xw}_j = 0$, the vectors $\lambda_j^{-1/2}\mathbf{Xw}_j$ ($\lambda_j > 0$)
    are orthonormal, and they extend to a square orthogonal matrix $\mathbf{U} \in O(m)$ satisfying
    the full SVD $\mathbf{X} = \mathbf{U}\boldsymbol{\Sigma}\mathbf{W}^{\mathsf{T}}$.

### 2. Randomized Projection Step $\mathbf{QZ} = \mathbf{X}$ (`psvd3.tex:368`)

- **Compiled statement**: Line `368` states that setting $\mathbf{Z} \triangleq \mathbf{Q}^{\mathsf{T}}\mathbf{X}$
  for a column-orthonormal $m \times r$ matrix $\mathbf{Q}$ ($\mathbf{Q}^{\mathsf{T}}\mathbf{Q} = \mathbf{I}_r$)
  gives $\mathbf{QZ} = \mathbf{QQ}^{\mathsf{T}}\mathbf{X}$ "or $\mathbf{QZ} = \mathbf{X}$,
  thank to the column orthogonality of $\mathbf{Q}$."
- **Note**: Column orthogonality ($\mathbf{Q}^{\mathsf{T}}\mathbf{Q} = \mathbf{I}_r$)
  does not imply $\mathbf{QQ}^{\mathsf{T}} = \mathbf{I}_m$ whenever $r < m$; hence $\mathbf{QZ} = \mathbf{QQ}^{\mathsf{T}}\mathbf{X}$
  is the orthogonal projection of $\mathbf{X}$ onto $\mathrm{range}(\mathbf{Q})$, which in general
  differs from $\mathbf{X}$.
- **Lean counterexamples (`Errata.lean`)**:
  - `erratum_qz_ne_x_counterexample`: for $\mathbf{X} = \mathbf{I}_2$ and $\mathbf{Q} = e_0 \in \mathbb{R}^{2 \times 1}$,
    $\mathbf{Q}^{\mathsf{T}}\mathbf{Q} = \mathbf{I}_1$ holds, yet $(\mathbf{QZ})_{1,1} = 0 \neq 1 = \mathbf{X}_{1,1}$.
  - `erratum_isOrthonormalCols_mul_transpose_ne_one_of_lt`: whenever $r < m$, $\mathbf{QQ}^{\mathsf{T}} \neq \mathbf{I}_m$
    for every $\mathbf{Q} \in \mathbb{R}^{m \times r}$ by rank counting.
- **Formalization**: `repair_qz_eq_proj_and_iff_range_le` proves $\mathbf{QZ} = (\mathbf{QQ}^{\mathsf{T}})\mathbf{X}$,
  orthogonality $\mathbf{Q}^{\mathsf{T}}(\mathbf{X} - \mathbf{QZ}) = 0$, the Pythagorean identity
  $\|\mathbf{X}\|_{\mathsf{F}}^2 = \|\mathbf{QZ}\|_{\mathsf{F}}^2 + \|\mathbf{X} - \mathbf{QZ}\|_{\mathsf{F}}^2$,
  and $\mathbf{QZ} = \mathbf{X} \iff \mathrm{range}(\mathbf{X}) \subseteq \mathrm{range}(\mathbf{Q})$.

### 3. Truncated Trace Error and $(\mathbf{XW})(\mathbf{XW})^{\mathsf{T}}$ (`psvd3.tex:534–540`)

- **Compiled statement**: Lines `534–540` write, for an arbitrary $n \times r$ ($r < n$)
  column-orthonormal matrix $\mathbf{W}$,
  $\mathrm{tr}[\mathbf{XX}^{\mathsf{T}} - \mathbf{XWW}^{\mathsf{T}}\mathbf{X}^{\mathsf{T}}] = \mathrm{tr}[\mathbf{XX}^{\mathsf{T}}] - \mathrm{tr}[\mathbf{XW}(\mathbf{XW})^{\mathsf{T}}] = \sum_{j=r+1}^n d_{jj}$,
  describing $(\mathbf{XW})(\mathbf{XW})^{\mathsf{T}}$ as a diagonal matrix whose entries are the
  first $r$ singular values.
- **Note**:
  1. Each singular value $d_{jj}$ in the trace tail sum should be squared ($d_{jj}^2$).
  2. The equality fails for arbitrary column-orthonormal $\mathbf{W}$ and holds as a lower bound
     $\ge \sum_{j=r+1}^n d_{jj}^2$, with equality at the top-$r$ right singular subspace.
  3. The matrix that is diagonal at optimal right singular vectors is $(\mathbf{XW})^{\mathsf{T}}(\mathbf{XW}) \in \mathbb{R}^{r \times r}$
     with diagonal entries $d_{jj}^2$, whereas $(\mathbf{XW})(\mathbf{XW})^{\mathsf{T}} \in \mathbb{R}^{m \times m}$
     is generally non-diagonal.
- **Lean counterexamples (`Errata.lean`)**:
  - `erratum_trace_missing_sq_and_non_diag_counterexample`: for a $2 \times 2$ integer matrix
    with singular values $(10, 5)$ and optimal leading right singular vector $\mathbf{W} = e_0$,
    the trace residual is $25 = 5^2 \neq 5$, $(\mathbf{XW})(\mathbf{XW})^{\mathsf{T}}$ has
    off-diagonal entry $48 \neq 0$, and $((\mathbf{XW})^{\mathsf{T}}(\mathbf{XW}))_{0,0} = 100 \neq 10$.
  - `erratum_trace_non_optimal_subspace_counterexample`: for $\mathbf{X} = \mathrm{diag}(2, 1)$ and
    column-orthonormal $\mathbf{W} = e_1$, the trace residual is $4 > 1 = d_1^2$.
- **Formalization**: `repair_trace_sub_proj_ge_sum_sq` and
  `repair_trace_sub_proj_eq_sum_sq_of_topRightSingularCols` prove the identity
  $\mathrm{tr}[\mathbf{XX}^{\mathsf{T}} - \mathbf{XWW}^{\mathsf{T}}\mathbf{X}^{\mathsf{T}}] = \|\mathbf{X} - \mathbf{XWW}^{\mathsf{T}}\|_{\mathsf{F}}^2$,
  the universal Mirsky–Eckart–Young lower bound $\ge \sum_{j \ge r} \sigma_j(\mathbf{X})^2$, and
  exact attainment on the top-$r$ right singular vectors with
  $(\mathbf{XW})^{\mathsf{T}}(\mathbf{XW}) = \mathrm{diag}(d_0^2, \dots, d_{r-1}^2)$.

### 4. Frobenius Gradient, Non-Convexity, and Saddle Stagnation (`psvd3.tex:549–553, 640`)

- **Compiled statement**: Lines `549–553` write $\partial \mathsf{J}(\mathbf{W}) / \partial \mathbf{W} = -\mathbf{X}^{\mathsf{T}}\mathbf{XW}$
  for $\mathsf{J}(\mathbf{W}) = \frac{1}{2}\|\mathbf{X} - \mathbf{XWW}^{\mathsf{T}}\|_{\mathsf{F}}^2$
  (lines `478–479`, `514–515`) by differentiating the constrained expression
  $\frac{1}{2}\mathrm{tr}[\mathbf{XX}^{\mathsf{T}} - \mathbf{XWW}^{\mathsf{T}}\mathbf{X}^{\mathsf{T}}]$
  as if $\mathbf{W}^{\mathsf{T}}\mathbf{W} = \mathbf{I}_r$ held identically. Line `640` further
  states that Algorithm 1 converges because of "the convex property of the objective function."
- **Note**:
  1. Differentiating the unconstrained quartic objective $\mathsf{J}(\mathbf{W})$ gives
     $\nabla \mathsf{J}(\mathbf{W}) = -2\mathbf{X}^{\mathsf{T}}\mathbf{XW} + \mathbf{X}^{\mathsf{T}}\mathbf{XW}(\mathbf{W}^{\mathsf{T}}\mathbf{W}) + \mathbf{W}(\mathbf{W}^{\mathsf{T}}\mathbf{X}^{\mathsf{T}}\mathbf{XW})$,
     which on $\mathbf{W}^{\mathsf{T}}\mathbf{W} = \mathbf{I}_r$ equals
     $-(\mathbf{I}_n - \mathbf{WW}^{\mathsf{T}})\mathbf{X}^{\mathsf{T}}\mathbf{XW}$, rather than
     $-\mathbf{X}^{\mathsf{T}}\mathbf{XW}$ (though both pair identically with Stiefel tangents
     $\mathbf{W}^{\mathsf{T}}\mathbf{H} + \mathbf{H}^{\mathsf{T}}\mathbf{W} = 0$).
  2. Neither $\mathsf{J}(\mathbf{W})$ nor the Stiefel constraint set $\{\mathbf{W} : \mathbf{W}^{\mathsf{T}}\mathbf{W} = \mathbf{I}_r\}$
     is convex, and Algorithm 1 need not converge to a global minimizer from every orthonormal
     initialization (non-leading invariant eigenspaces are exact fixed points).
- **Lean counterexamples (`Errata.lean`)**:
  - `erratum_gradient_formula_counterexample`: at the global minimizer $\mathbf{W}_0 = e_0$ of
    $\mathbf{X} = \mathrm{diag}(2, 1)$, the directional derivative of $\mathsf{J}$ along $\mathbf{H} = e_0$
    is $0$, whereas $\langle -\mathbf{X}^{\mathsf{T}}\mathbf{XW}_0, \mathbf{H}\rangle = -4 \neq 0$.
  - `erratum_frobObj_nonconvex_counterexample`: for $\mathbf{X} = \mathbf{I}_2$ and $\mathbf{W}_1 = e_0$,
    $\mathbf{W}_2 = -e_0$, we have $\mathsf{J}(\mathbf{W}_1) = \mathsf{J}(\mathbf{W}_2) = 1/2$, while
    $\mathsf{J}(\frac{1}{2}\mathbf{W}_1 + \frac{1}{2}\mathbf{W}_2) = \mathsf{J}(0) = 1 > 1/2$,
    disproving convexity of both `frobObj` and `{W | W.IsOrthonormalCols}`.
  - `erratum_algorithm1_stagnation_counterexample`: for $\mathbf{X} = \mathrm{diag}(2, 1)$ and the
    trailing eigenvector $\mathbf{W}_0 = e_1$, orthogonal subspace iteration
    (`Matrix.subspaceIter G W₀ t`) remains fixed at $\mathbf{W}_0$ for all $\eta > 0$, $q \ge 1$,
    and $t \in \mathbb{N}$ with $\mathsf{J}(\mathbf{W}^{(t)}) = 2 > 1/2 = \mathsf{J}(e_0)$.
- **Formalization**: `repair_hasDerivAt_frobObj` establishes the exact quartic directional derivative;
  `frobObjGrad_eq_of_isOrthonormalCols` and `hasDerivAt_frobObj_eq_zero_of_eigcols` show the Stiefel
  reduction and stationarity of every orthonormal eigenframe; and
  `repair_subspaceIter_monotone_trace_and_q1_descent` proves monotone Rayleigh trace ascent for
  all $q \in \mathbb{N}$, $\eta > 0$, plus monotone descent of $\mathsf{J}(\mathbf{W}^{(t)})$ at $q = 1$.

### 5. PCA Eigenvector Scaling and Attribute Projection (`psvd3.tex:1044–1046, 1055`)

- **Compiled statement**: Lines `1044–1046` deduce $\mathbf{u} = \mathbf{Xv}$ from
  $\mathbf{XX}^{\mathsf{T}}(\mathbf{Xv}) = \lambda(\mathbf{Xv})$ and
  $\mathbf{v} = \mathbf{X}^{\mathsf{T}}\mathbf{u}$ from $\mathbf{X}^{\mathsf{T}}\mathbf{Xu} = \lambda\mathbf{u}$,
  while line `1055` writes the $m$-dimensional attribute representation as
  $\mathbf{X}^{\mathsf{T}}\mathbf{XV}_r\boldsymbol{\Lambda}_r^{-1/2}$.
- **Note**:
  1. When $\lambda \neq 1$, $\mathbf{u} = \mathbf{Xv}$ does not have unit norm ($\|\mathbf{Xv}\|_2^2 = \lambda$),
     so $\mathbf{X}^{\mathsf{T}}\mathbf{u} = \lambda\mathbf{v} \neq \mathbf{v}$ unless rescaled by $\lambda^{-1/2}$.
  2. $\mathbf{X}^{\mathsf{T}}\mathbf{XV}_r\boldsymbol{\Lambda}_r^{-1/2}$ is an $n \times r$ matrix in
     the $n$-dimensional attribute space (equal to $\mathbf{V}_r\boldsymbol{\Lambda}_r^{1/2}$),
     whereas the $m$-dimensional matrix with orthonormal columns matching relation `(5)` (`eq-svd-eigen`)
     is $\mathbf{U}_r = \mathbf{XV}_r\boldsymbol{\Lambda}_r^{-1/2} \in \mathbb{R}^{m \times r}$.
- **Lean counterexample (`Errata.lean`)**: `erratum_pca_unnormalized_and_attr_space_counterexample`
  exhibits a $3 \times 2$ matrix $\mathbf{X}$ ($m > n$) with $\lambda_0 = 4$ and $v = e_0$, showing
  $\|\mathbf{Xv}\|_2^2 = 4 \neq 1$, $\mathbf{X}^{\mathsf{T}}(\mathbf{Xv}) = 4v \neq v$, and
  $\mathbf{X}^{\mathsf{T}}\mathbf{XV}_r\boldsymbol{\Lambda}_r^{-1/2} = \mathbf{V}_r\boldsymbol{\Lambda}_r^{1/2} \in \mathbb{R}^{2 \times 1}$
  lacking orthonormal columns.
- **Formalization**: `repair_pca_vector_pair` and `repair_pca_matrix_subspace` prove the exact
  $\lambda^{-1/2}$ normalization $\mathbf{u} = \lambda^{-1/2}\mathbf{Xv}$ and verify
  $\mathbf{U}_r = \mathbf{XV}_r\boldsymbol{\Lambda}_r^{-1/2} \in \mathbb{R}^{m \times r}$ has
  orthonormal columns and satisfies $(\mathbf{XX}^{\mathsf{T}})\mathbf{U}_r = \mathbf{U}_r\boldsymbol{\Lambda}_r$,
  $\mathbf{XV}_r = \mathbf{U}_r\boldsymbol{\Lambda}_r^{1/2}$, and
  $\mathbf{X}^{\mathsf{T}}\mathbf{U}_r = \mathbf{V}_r\boldsymbol{\Lambda}_r^{1/2} = \mathbf{X}^{\mathsf{T}}\mathbf{XV}_r\boldsymbol{\Lambda}_r^{-1/2}$.

## Source & Attribution

- **Title**: *A Power Method for Computing Singular Value Decomposition*
- **Author(s)**: Doulaye Dembele
- **Copyright**: Copyright © 2025 Doulaye Dembele (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.23999v4 (`arXiv:2410.23999v4`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Absent Source Assets

- **Source**: Formalized from `psvd3.tex` (`arXiv:2410.23999v4`, dated `2025-12-07`).
- **Scope**: Every mathematical definition, algebraic identity, spectral and analytic bound,
  convergence theorem, academic matrix example (`X_a`, `X_b`, `X_c`), PCA construction,
  neural-network autoencoder property, and discrepancy repair from Sections 1–4 and the Annexes
  (Algorithms 1–3) is proved under standard Lean axioms.
- **External datasets, tables, and figures**: External datasets referenced in Section 3 and
  Section 4 (Fisher Iris `150 × 4`, GSE103354 Trachea `18584 × 301`, MNIST `60000 × 784`), R/C
  runtime and solver benchmark tables (Tables 2–4), Table 1's floating-point decimal approximations
  for `X_a` and `X_b` (whose irrational cubic roots are not numerically bracketed, whereas `X_c`'s
  exact algebraic singular values `(√1248, 20, √384, 0, 0)` and integer brackets are proved,
  together with ranks, `det(X_a)`, `ker(X_b)`, positive/zero singular-value counts, and Parseval
  traces of `X_a` and `X_b`), and `.eps` figure files (`eigen-trachea.eps`, `psvd-pca.eps`,
  `dd-csum-d.eps`, `dd-csum-r.eps`, `psvd-t1.eps`..`psvd-t5.eps`) are not included;
  all mathematical metrics (`reconstrRate`, `singularValueMSE`) and entry-scaling rules are
  formalized.
- **Discrepancies & repairs**: Five mathematical statement discrepancies in `psvd3.tex` are
  documented with explicit compiling Lean counterexamples and adjusted formulations in
  `## Formalization Notes` and `Papers/arxiv-2410.23999/Errata.lean`.

## Section-to-Module Mapping

| Source Section (`psvd3.tex`) | Module | Summary of Contents |
|:--- |:--- |:--- |
| Umbrella entrypoint | `Papers/arxiv-2410.23999.lean` | Public re-export of all four formalization modules |
| §1.1–§1.6 (lines 77–398) | `Papers/arxiv-2410.23999/SVDFoundations.lean` | Full/thin SVD, EVD of `Xᵀ * X`, Perron–Frobenius bridges, SVD–EVD correspondence, Householder bidiagonalization & QR, Rayleigh–Ritz, Krylov matrix, normal equations, probabilistic SVD power amplification |
| §2.1–§2.3 & Annexes (lines 399–674, 1252–1307) | `Papers/arxiv-2410.23999/PowerMethod.lean` | Jordan deflation, spectral power decay, Frobenius trace & Eckart–Young optimality, objective `J(W)`, Lagrangian `L(W, Υ)`, exact directional derivatives & Stiefel gradient, shifted Gram `1 + η (Xᵀ * X)^q`, Algorithms 1–3 (`psvdIterate`, `Matrix.powerIter`, `Matrix.mgsQRQ`/`Matrix.mgsQRR`), monotone trace ascent, convergence & stopping invariance |
| §3.1–§3.2 & §4.1–§4.2 (lines 675–1237) | `Papers/arxiv-2410.23999/ExamplesAndApplications.lean` | Matrices `exampleXa`, `exampleXb`, `exampleXc` (ranks, traces, exact spectrum of `X_c`), `[0, 1]` entry scaling, `reconstrRate`, `singularValueMSE`, PCA mean/variance/centering/standardization/covariance/correlation, two-layer neural network autoencoders |
| Discrepancies & repairs | `Papers/arxiv-2410.23999/Errata.lean` | Compiling real-matrix counterexamples and sharp theorems for all five `psvd3.tex` statement discrepancies |
| Reusable subspace theory | `PaperLib/NumericalAnalysis/LinearAlgebra/SubspaceIteration.lean` | Constructive MGS thin QR, normalized single-vector power iteration convergence rate, and orthogonal subspace iteration Rayleigh trace ascent |

## Key Formalized Results

1. **SVD Foundations (`SVDFoundations.lean`)**:
   - `exists_fullSVD_matrix`, `exists_thinSVD_of_le`, `isFullSVD_neg`, `isOrderedThinSVD_neg`,
     `svd_eq_sum_vecMulVec`, `compactSVD_card_pos_eq_rank`, `rank_eq_iff_forall_pos_of_compactSVD`,
     `svdReconstRate`.
   - `exists_evd_transpose_mul_self`, `perronFrobenius_nonneg`, `perronFrobenius_pos`,
     `svd_to_evd_correspondence`, `evd_to_orderedThinSVD`.
   - `exists_orthogonal_upperBidiagonal`, `exists_real_qr`, `exists_real_thin_qr`,
     `rayleighQuotient_mem_Icc`, `exists_unit_rayleighQuotient_eq_iInf`,
     `exists_unit_rayleighQuotient_eq_iSup`, `range_toEuclideanLin_krylovMatrix`,
     `isLeastSquaresSol_tfae_real`, `pow_self_mul_transpose_mul_of_compactSVD`.
2. **Power Method and Optimization (`PowerMethod.lean`)**:
   - `jordanDeflate_mulVec_zero`, `jordanDeflate_mulVec_of_ne`, `orthogonal_conj_diagonal_pow`,
     `pow_div_head_le_div_head`, `frobenius_norm_sub_svdTruncSum_sq`,
     `eckartYoung_frobenius_truncatedSVD`.
   - `psvdObjective`, `psvdLagrangian`, `hasDerivAt_psvdObjective_add_smul`,
     `psvdObjectiveGrad_of_isOrthonormalCols`, `frobenius_inner_psvdObjectiveGrad_of_stiefelTangent`.
   - `shiftedGram_posDef`, `mgs_thin_qr_correct`, `psvdIterate_isOrthonormalCols`,
     `trace_psvdIterate_mono`, `psvdIterate_one_of_transpose_mul_self_invariant`,
     `psvdIterate_eq_self_of_diagonal`, `isCompactSVD_from_right_eigen_cols`,
     `tendsto_powerIter_shiftedGram_leading_zero`, `psvdIterate_step_residual_le`,
     `psvdIterate_invariant_of_step_diff_norm_sq_eq_zero`.
3. **Academic Examples, PCA, and Autoencoders (`ExamplesAndApplications.lean`)**:
   - `exampleXa_rank` (`3`), `exampleXb_rank` (`3`), `exampleXc_rank` (`3`), exact `exampleXc`
     singular values `(√1248, 20, √384, 0, 0)`, `maxEntry_inv_smul_mem_Icc`,
     `singularValues_inv_smul`, `reconstrRate`, `singularValueMSE`.
   - `sampleMean`, `sampleVariance`, `centeredMatrix`, `standardizedMatrix`, `sampleCovariance`,
     `sampleCorrelation`, `sampleCovariance_mulVec_svd`, `dualLeftEigenvector_unit`,
     `pcaAttributeMatrix`, `isCompactSVD_pca`.
   - `twoLayerAutoencoder`, `batchRealize_twoLayerAutoencoder_id`,
     `sum_sq_singularValues_le_autoencoder_error`, `exists_autoencoder_weight_eq_truncatedSVD`,
     `exists_sigmoid_autoencoder_full_rank`, `exists_relu_autoencoder_full_rank`.
4. **Build and Verification**:
   - Build the full paper formalization cleanly with:
     `lake build`
