# Formalization of `arXiv:2409.19402`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Katherine Keegan and Elizabeth Newman**,
*Projected Tensor-Tensor Products for Efficient Computation of Optimal Multiway Data Representations*
(`arXiv:2409.19402v1`, 2024; subsequently published in *Linear Algebra and its Applications*, 2026,
DOI `10.1016/j.laa.2025.09.018`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Projected Tensor-Tensor Products for Efficient Computation of Optimal Multiway Data Representations*
- **Author(s)**: Katherine Keegan, Elizabeth Newman
- **Copyright**: Copyright © 2024 Katherine Keegan, Elizabeth Newman (preprint `arXiv:2409.19402v1`, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19402 (`arXiv:2409.19402v1`, submitted 2024-09-28); published version DOI: https://doi.org/10.1016/j.laa.2025.09.018 (*Linear Algebra and its Applications*, 2026; published online 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: Formalized in Lean 4 as an adapted work translating and formalizing the mathematical definitions, statements, examples, and proofs of the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2409_19402` and are re-exported by
`Papers/arxiv_2409_19402.lean` across ten modules:

1. **`Papers/arxiv_2409_19402/Defs.lean`** (Section 2.1): Order-`3` tensor carrier
   `Tensor3 n₁ n₂ n₃ R`, frontal and lateral slices, tube fibers and vectorization,
   `tensorFrobNorm`, and mode-`1`/`2`/`3` unfoldings (`mode1Unfold`, `mode2Unfold`, `mode3Unfold`),
   foldings, linear equivalences, Frobenius-norm preservation, and mode products (`mode1Prod`,
   `mode2Prod`, `mode3Prod`).
2. **`Papers/arxiv_2409_19402/ProjectedProducts.lean`** (Sections 2.2 and 3.0–3.1): Facewise matrix
   product (`facewiseProd`), invertible/unitary `⋆_M`-product (`starMProd`), Stiefel set
   `stiefelSet n₃ p R` via `Matrix.IsUnitaryCols`, subblock extractors (`takeColsMat`,
   `firstRowsMat`, `lastRowsMat`), Pythagorean mode-`3` splitting
   (`tensorFrobNorm_sq_eq_proj_add_orth`), and projected `⋆_{Q^H}'`-product (`projProd`), identity
   (`projIdentity`), conjugate transpose (`projConjTranspose`), unitarity (`IsProjUnitary`), and
   facewise diagonality (`IsFacewiseDiag`).
3. **`Papers/arxiv_2409_19402/AlgebraicProperties.lean`** (Sections 3.1–3.3): Nullspace
   perturbations, `2 × 2 × 2` complex witnesses of non-injectivity and non-involution of
   `projConjTranspose`, complex-valued projected products of real tensors vs. real-preserving
   `4 × 4` DFT `⋆_M`-products (`dft4Mat`), spatial and transform-domain `⋆_M` equivalences,
   complementary slice annihilation, tube commutativity, tensor associativity, reverse conjugate
   transposition, and two-sided projected inverses (`IsProjInverse`, `isProjInverse_projProd`).
4. **`Papers/arxiv_2409_19402/GeneralizedProducts.lean`** (Section 3.4 and Appendix A):
   Moore–Penrose generalized projected product `projGenProd` built on `Matrix.pinv`, pseudoinverse
   and conjugate-linear scalar scaling (`pinv_smul_conjTranspose_of_mem_stiefelSet`,
   `projGenProd_smul_eq`, `projGenProd_real_smul_eq`), preservation of algebraic laws, and the
   `4 × 4` Haar wavelet worked example (`haar4Mat`, `haar4VecA`, `haar4VecB`).
5. **`Papers/arxiv_2409_19402/ProjectedSVD.lean`** (Section 4.0): Rectangular matrix SVD interface
   `IsMatrixSVD` built on `LinearMap.singularValues` with existence `exists_isMatrixSVD`, truncated
   projected SVD `projTruncatedSVD`, literal `IsProjSVD`, slicewise-ordered `IsOrderedProjSVD`, and
   constructive existence `exists_orderedProjSVD`.
6. **`Papers/arxiv_2409_19402/EckartYoung.lean`** (Section 4.0): `⋆_{Q^H}'`-rank (`projRank`),
   `⋆_M`-rank (`mRank`), singular-tube rank (`svdTubeRank`), rank inequality (Theorem 4.1),
   two-way characterization of rank-`k` projected factorizations (`exists_projProd_conjTranspose_iff`),
   `⋆_{Q^H}'`-Eckart–Young optimality and squared error formulas (Theorem 4.2 and Corollary 4.1),
   optimal mode-`3` projection error (Theorem 4.3), and the `2 × 2` Haar counterexample
   (Example 4.1).
7. **`Papers/arxiv_2409_19402/Multirank.lean`** (Section 4.1): Block-diagonal transform embedding
   `frontalBlockDiag`, global singular-value sorting bijection `projSingularValueEquiv` and
   `projSortedSingularValues`, energy cutoff `projEnergyCutoff`, slicewise rank allocation
   `projGlobalSliceRanks`, `⋆_{Q^H}'`-multirank (`projMultirank`), `⋆_{Q^H}'`-implicit rank
   (`projImplicitRank`), and `projMultiTruncatedSVD`.
8. **`Papers/arxiv_2409_19402/SVDII.lean`** (Section 4.1): `⋆_{Q^H}'`-SVDII exact squared error,
   fixed-multirank optimality (`projMultiTruncatedSVD_le_of_projMultirank_le`) and global
   implicit-rank optimality (`projMultiTruncatedSVD_globalSliceRanks_le_of_projImplicitRank_le`,
   Theorem 4.4), and energy-matched dominance over `⋆_{Q^H}'`-SVD (Theorem 4.5).
9. **`Papers/arxiv_2409_19402/HOSVD.lean`** (Section 4.2): Truncated HOSVD core `hosvdCore`,
   approximant `truncatedHOSVD`, `Matrix.TuckerDecomp` bridge (`hosvdTuckerDecomp`,
   `eval_hosvdTuckerDecomp`), dominance of `⋆_{Q^H}'`-SVD (`projTruncatedSVD_le_truncatedHOSVD`,
   Theorem 4.6) and energy-matched `⋆_{Q^H}'`-SVDII over truncated HOSVD, and mode-SVD
   singular-value tail bounds (`tensorFrobNorm_sub_truncatedHOSVD_sq_le`).
10. **`Papers/arxiv_2409_19402/SliceEnergy.lean`** (Sections 4.0, 4.2, and 5.0–5.2): Mode-`3` SVD
    transform-slice formula and Frobenius energy identity
    (`matrixFrobNorm_frontalSlice_mode3Prod_mode3SVD`), vertical slice unfolding `verticalUnfold`
    and full-dimension `⋆_{Q^H}'`-SVD dominance over the matrix SVD
    (`projTruncatedSVD_self_le_verticalUnfold_svd`), storage-cost dominance
    (`projSVDIIStorageCost_le_projSVDStorageCost`), and the complex `2 × 2 × 3` joint benchmark
    `hosvdBenchmarkTensor` (`exists_complex_benchmark_projSVD_lt_truncatedHOSVD`).

## Coverage & Key Results

| Source Location | Paper Item | Lean Declaration(s) |
| --- | --- | --- |
| §2 | Order-`3` slices, tubes, and Frobenius norm | `Tensor3`, `frontalSlice`, `lateralSlice`, `tubeFiber`, `tensorFrobNorm`, `tensorFrobNorm_sq_eq_sum_frontalSlice` |
| §2, Def. 2.1 | Mode-`3` unfolding and folding (plus modes `1`, `2`) | `mode3ColEquiv`, `mode3Unfold`, `mode3Fold`, `mode3Unfold_col_eq_tubeVec`, `mode3UnfoldLinearEquiv`, `mode1Unfold`, `mode2Unfold` |
| §2, Def. 2.2 | Mode-`3` product (plus modes `1`, `2`) | `mode3Prod`, `mode1Prod`, `mode2Prod`, `mode3Prod_mode3Prod`, `mode1Prod_mode2Prod_comm`, `mode1Prod_mode3Prod_comm`, `mode2Prod_mode3Prod_comm` |
| §2, Def. 2.3 | Facewise product $\mathcal{A} \smalltriangleup \mathcal{B}$ | `facewiseProd`, `frontalSlice_facewiseProd`, `facewiseProd_assoc` |
| §2, Def. 2.4 & Eq. (2.4) | $\star_{\mathbf{M}}$-product and tube-wise formula | `starMProd`, `mode3Prod_starMProd_generalLinearGroup`, `tubeFiber_starMProd` |
| §3, Def. 3.1 | Stiefel matrices and projected $\star_{\mathbf{Q}^H}'$-product | `stiefelSet`, `projProd`, `mode3Prod_projProd_conjTranspose`, `exists_mem_stiefelSet_and_mode3Prod_conjTranspose_mode3Prod_ne_self` |
| §3, Defs. 3.2–3.5 | $\star_{\mathbf{Q}^H}'$-identity, conjugate transpose, unitarity, f-diagonal | `projIdentity`, `projConjTranspose`, `IsProjUnitary`, `isProjUnitary_iff_frontalSlice`, `IsFacewiseDiag` |
| §3.1, Eq. (3.1) | Nullspace perturbations, non-involution, and `4 × 4` DFT contrast | `projProd_projIdentity_add_orth_right`, `projProd_projIdentity_add_orth_left`, `projConjTranspose_projConjTranspose_eq_self_iff`, `exists_projConjTranspose_eq_and_invol_ne`, `dft4Mat`, `starMProd_dft4Mat_im_eq_zero`, `exists_real_tensors_dft4Mat_projProd_nonreal` |
| §3.2, Eqs. (3.2)–(3.7) | Equivalent $\star_{\mathbf{M}}$ / $\star_{\mathbf{Q}^H}'$ / $\star_{\mathbf{Q}_\perp^H}'$ presentations and slice annihilation | `starMProd_conjTranspose_eq_projProd`, `projProd_firstRowsMat_eq_starMProd`, `projProd_lastRowsMat_eq_starMProd`, `eq_mode3Prod_proj_add_orth`, `starMProd_eq_projProd_add_orth`, `starMProd_eq_projProd_add_projProd_perp`, `mode3Prod_starMProd_firstRowsMat`, `mode3Prod_starMProd_lastRowsMat`, `mode3Prod_projProd_first_lastRowsMat_eq_zero`, `mode3Prod_projProd_perp_firstRowsMat_eq_zero` |
| §3.3, Thm. 3.1 | Commutativity of projected product for tubes | `projProd_tube_comm` |
| §3.3, Thm. 3.2 | Associativity and distributivity of projected product | `projProd_tube_assoc`, `projProd_assoc`, `projProd_add_left`, `projProd_add_right` |
| §3.3, Thm. 3.3 | Reverse-order conjugate transposition and projected inverses | `projConjTranspose_projProd`, `IsProjInverse`, `isProjInverse_projProd` |
| §3.4 | Generalized $\star_{\mathbf{W}^H}'$-product via Moore–Penrose pseudoinverse | `projGenProd`, `pinv_smul_conjTranspose_of_mem_stiefelSet`, `projGenProd_eq_projProd_of_mem_stiefelSet`, `projGenProd_smul_eq`, `projGenProd_real_smul_eq`, `projGenProd_tube_comm`, `projGenProd_smul_stiefel_assoc`, `projConjTranspose_projGenProd_smul` |
| §4, Def. 4.1 & Alg. 4.1 | $\star_{\mathbf{Q}^H}'$-SVD, existence, and rank-`k` truncation | `IsProjSVD`, `IsOrderedProjSVD`, `isOrderedProjSVD_iff_slicewise_isMatrixSVD`, `exists_orderedProjSVD`, `projTruncatedSVD` |
| §4, Def. 4.2 & Thm. 4.1 | $\star_{\mathbf{Q}^H}'$-rank, singular-tube rank, and $\star_{\mathbf{Q}^H}'\text{-rank} \le \star_{\mathbf{M}}\text{-rank}$ | `projRank`, `mRank`, `svdTubeRank`, `svdTubeRank_eq_projRank`, `projRank_firstRowsMat_le_mRank`, `svdTubeRank_le_of_isOrderedProjSVD` |
| §4, Thm. 4.2 | $\star_{\mathbf{Q}^H}'$-Eckart–Young optimality and squared error formula | `exists_projProd_conjTranspose_iff`, `projTruncatedSVD_is_min`, `projTruncatedSVD_le_of_projRank_le`, `tensorFrobNorm_sub_projTruncatedSVD_sq` |
| §4, Cor. 4.1 & Fig. 4.1 | $\star_{\mathbf{Q}^H}'$-SVD error for $\mathbf{U}_3(:,1:p)$ and transform-slice singular-value energy | `tensorFrobNorm_sub_projTruncatedSVD_sq_mode3SVD`, `frontalSlice_mode3Prod_mode3SVD_of_lt`, `frontalSlice_mode3Prod_mode3SVD_of_le`, `matrixFrobNorm_frontalSlice_mode3Prod_mode3SVD` |
| §4, Thm. 4.3 | Optimal mode-`3` projection error of $\mathbf{U}_3(:,1:p)$ | `mode3SVD_maximizes_proj_norm`, `mode3SVD_minimizes_projection_error` |
| §4, Ex. 4.1 | $2 \times 2$ Haar counterexample to global $\star_{\mathbf{Q}^H}'$-SVD optimality of $\mathbf{U}_3(:,1:p)$ | `haar2Mat`, `exists_haar2_projSVD_error_lt_mode3SVD_error` |
| §4.1, Eqs. (4.10)–(4.11) & Alg. 4.2 | Block-diagonal transform SVD, global singular-value sorting, and energy cutoff | `frontalBlockDiag`, `frontalBlockDiag_mode3Prod_eq_of_isProjSVD`, `projSingularValueEquiv`, `projSortedSingularValues`, `projEnergyCutoff`, `projEnergyCutoff_spec`, `projEnergyCutoff_ratio_spec`, `projGlobalSliceRanks`, `exists_tensorFrobNorm_mode3Prod_conjTranspose_ne` |
| §4.1, Defs. 4.3–4.4 | $\star_{\mathbf{Q}^H}'$-multirank and $\star_{\mathbf{Q}^H}'$-implicit rank ($\rho \le r p$) | `projMultirank`, `projImplicitRank`, `projImplicitRank_le_projRank_mul`, `projImplicitRank_eq_card_pos_projSortedSingularValues`, `projMultiTruncatedSVD` |
| §4.1, Thm. 4.4 | Optimality and squared Frobenius error of $\star_{\mathbf{Q}^H}'$-SVDII | `tensorFrobNorm_sub_projMultiTruncatedSVD_sq`, `projMultiTruncatedSVD_le_of_projMultirank_le`, `projMultiTruncatedSVD_globalSliceRanks_le_of_projImplicitRank_le` |
| §4.1, Thm. 4.5 | Energy-matched $\star_{\mathbf{Q}^H}'$-SVDII dominance over $\star_{\mathbf{Q}^H}'$-SVD and storage bound | `projMultiTruncatedSVD_energy_le_projTruncatedSVD`, `projMultiTruncatedSVD_pos_energy_le_projTruncatedSVD`, `projSVDIIStorageCost_le_projSVDStorageCost` |
| §4.2, Thm. 4.6 | $\star_{\mathbf{Q}^H}'$-SVD / $\star_{\mathbf{Q}^H}'$-SVDII dominance over truncated HOSVD and mode-SVD tail bounds | `hosvdCore`, `truncatedHOSVD`, `hosvdTuckerDecomp`, `eval_hosvdTuckerDecomp`, `projTruncatedSVD_le_truncatedHOSVD`, `projMultiTruncatedSVD_energy_le_truncatedHOSVD`, `projMultiTruncatedSVD_pos_energy_le_truncatedHOSVD`, `tensorFrobNorm_sub_truncatedHOSVD_sq_le`, `exists_complex_benchmark_projSVD_lt_truncatedHOSVD` |
| §5.0–5.2 | Vertical slice unfolding, $p = n_3$ dominance over matrix SVD, storage costs, and slice energy | `verticalUnfold`, `verticalFold`, `projTruncatedSVD_self_le_of_verticalUnfold_rank_le`, `projTruncatedSVD_self_le_verticalUnfold_svd`, `projSVDStorageCost`, `projSVDIIStorageCost`, `hosvdStorageCost`, `matrixSVDStorageCost`, `matrixFrobNorm_frontalSlice_mode3Prod_mode3SVD` |
| App. A | Worked $4 \times 4$ Haar wavelet projected-product example | `haar4Mat`, `haar4VecA`, `haar4VecB`, `haar4Mat_transpose_mem_stiefelSet`, `haar4_proj_first_tubes`, `haar4_proj_last_tubes`, `haar4_projProd_first_eq`, `haar4_projProd_last_eq`, `haar4_starMProd_eq`, `haar4_proj_first_tubes_nullspace` |

## Formalization Notes

### Conventions & Scope

- **Zero-based `Fin` indexing**: All tensor dimensions and slice/column ranges use `0`-indexed `Fin n`, so the paper's `1`-indexed column-major bijection $J(i,j) = i + (j-1)n_1$ becomes `val_mode3ColEquiv : ((mode3ColEquiv n₁ n₂ (i, j)) : ℕ) = i.1 + j.1 * n₁`, and subblock ranges `1:p` and `p+1:n₃` become `firstRowsMat` (`Fin p`) and `lastRowsMat` (`Fin (n₃ - p)`), guarded explicitly by `hp : p ≤ n₃`.
- **Scalar generality**: Algebraic operations are formalized over general semirings/rings (`[Semiring R]`, `[Ring R]`, `[CommRing R]`), while inner-product, Frobenius-norm, Moore–Penrose, and SVD results are formalized uniformly over `[RCLike 𝕜]`, covering both `ℝ` and `ℂ` (including minor TeX ring typos such as $\mathcal{R}^{m \times m \times n_3}$ in Section 3, Def. 3.2, $\mathbb{R}^{m \times n_2 \times n_3}$ in Section 3.3, Thm. 3.3, and $\mathcal{G} \in \mathbb{R}^{k_1 \times k_2 \times k_3}$ in Section 4.2).
- **Mode-`3` right-singular reshape over `ℂ` (Section 4, Corollary 4.1)**: Because $\mathbf{A}_{(3)} = \mathbf{U}_3 \mathbf{\Sigma}_3 \mathbf{V}_3^H$ carries a conjugate transpose on $\mathbf{V}_3$, the $i$-th row of $\mathbf{U}_3^H \mathbf{A}_{(3)}$ reshapes the conjugated column `star (V₃ _ ⟨i.1, hi⟩)` when `i.1 < n₁ * n₂` (`frontalSlice_mode3Prod_mode3SVD_of_lt`) and vanishes identically when `n₁ * n₂ ≤ i.1` (`frontalSlice_mode3Prod_mode3SVD_of_le`); in both regimes its Frobenius norm equals $\sigma_i(\mathbf{A}_{(3)})$ (`matrixFrobNorm_frontalSlice_mode3Prod_mode3SVD`).
- **Zero-denominator guards on relative energy ratios**: When $\mathcal{A} \times_3 \mathbf{Q}^H = \mathbf{0}$, the denominator $\|\widehat{\mathbf{s}}\|_2^2 = \|\mathcal{A} \times_3 \mathbf{Q}^H\|_F^2$ vanishes. `projEnergyCutoff` formulates the energy threshold multiplicatively without division, while ratio theorems (`projEnergyCutoff_ratio_spec`, `projMultiTruncatedSVD_energy_le_projTruncatedSVD`, `projMultiTruncatedSVD_energy_le_truncatedHOSVD`) carry the explicit guard `mode3Prod A Qᴴ ≠ 0` (discharged automatically in `projMultiTruncatedSVD_pos_energy_le_projTruncatedSVD` and `projMultiTruncatedSVD_pos_energy_le_truncatedHOSVD` whenever `1 ≤ k ≤ projRank Q A`).
- **Empirical boundary (Section 5)**: All mathematical claims in Section 5 — the transform-slice singular-value energy decay identity (`matrixFrobNorm_frontalSlice_mode3Prod_mode3SVD`), the vertical slice-stacking matricization and full-dimension dominance of the $\star_{\mathbf{Q}^H}'$-SVD over the matrix SVD (`projTruncatedSVD_self_le_verticalUnfold_svd`), and the factor storage-cost bounds (`projSVDIIStorageCost_le_projSVDStorageCost`) — are proved in `SliceEnergy.lean`. Empirical benchmark plots on the MATLAB `traffic`, `shuttle`, and Indian Pines datasets are experimental evaluations rather than mathematical theorems.

### Source Statement Discrepancies, Counterexamples & Sharp Repairs

Six statement-level discrepancies in `arXiv:2409.19402v1` are paired on the shared `Tensor3` / `stiefelSet` carriers with compiled Lean 4 counterexamples and sharp repaired theorems:

1. **Complementary slice annihilation row range (Section 3.2, Eq. (3.7b))**:
   The second equation prints $(\mathcal{A} \star_{\mathbf{Q}_\perp^H}' \mathcal{B}) \times_3 \mathbf{M}_{1:n_3,:} = \mathbf{0}$ (applying the full $n_3 \times n_3$ unitary matrix $\mathbf{M}$) instead of $(\mathcal{A} \star_{\mathbf{Q}_\perp^H}' \mathcal{B}) \times_3 \mathbf{M}_{1:p,:} = \mathbf{0}$.
   - **Counterexamples**: `Papers.arxiv_2409_19402.not_mode3Prod_projProd_perp_full_eq_zero` ($2 \times 2 \times 2$ over `ℂ`, $p = 1$) and `Papers.arxiv_2409_19402.haar4_projProd_last_mode3Prod_ne_zero` (on the Appendix A $4 \times 4$ Haar example).
   - **Sharp repair**: `Papers.arxiv_2409_19402.mode3Prod_projProd_perp_firstRowsMat_eq_zero` on the leading $p$ rows `firstRowsMat M hp`.
2. **Complex conjugation in scalar-scaled generalized projected products (Section 3.4)**:
   For $\mathbf{W} = c \mathbf{Q}$ with $\mathbf{Q} \in \operatorname{St}_{n_3,p}(\mathbb{C})$ and $c \in \mathbb{C} \setminus \{0\}$, $\mathbf{W}^H = \overline{c} \mathbf{Q}^H$ and $(\mathbf{W}^H)^\dagger = \overline{c}^{-1} \mathbf{Q}$, so $\mathcal{A} \star_{\mathbf{W}^H}' \mathcal{B} = \overline{c}(\mathcal{A} \star_{\mathbf{Q}^H}' \mathcal{B})$ rather than $c(\mathcal{A} \star_{\mathbf{Q}^H}' \mathcal{B})$ whenever $c \notin \mathbb{R}$.
   - **Counterexample**: `Papers.arxiv_2409_19402.not_projGenProd_smul_eq_smul` ($Q \in \operatorname{St}_{2,1}(\mathbb{C})$, $c = i$).
   - **Sharp repair**: `Papers.arxiv_2409_19402.projGenProd_smul_eq` (with real-scalar specialization `Papers.arxiv_2409_19402.projGenProd_real_smul_eq`).
3. **Slicewise singular-value ordering in $\star_{\mathbf{Q}^H}'$-SVD (Section 4, Definition 4.1 & Theorem 4.2)**:
   Literal Definition 4.1 (`IsProjSVD`) orders only global tube norms $\|\mathcal{S}_{j,j,:}\|_F$ rather than requiring nonnegative nonincreasing singular values on each transform slice $(\mathcal{S} \times_3 \mathbf{Q}^H)_{:,:,i}$ (as produced by Algorithm 4.1). Without slicewise ordering, a rank-$1$ tensor can admit an `IsProjSVD` factorization with $2$ nonzero diagonal tubes whose rank-$1$ truncation fails Eckart–Young optimality.
   - **Counterexample**: `Papers.arxiv_2409_19402.exists_isProjSVD_not_eckartYoung_and_rank_ne` ($2 \times 2 \times 2$ over `ℂ`).
   - **Sharp repair**: `Papers.arxiv_2409_19402.IsOrderedProjSVD`, `Papers.arxiv_2409_19402.exists_orderedProjSVD`, `Papers.arxiv_2409_19402.svdTubeRank_eq_projRank`, and `Papers.arxiv_2409_19402.projTruncatedSVD_is_min`.
4. **Diagonal singular-tube index bound in $\star_{\mathbf{Q}^H}'$-rank (Section 4, Definition 4.2, Eq. (4.3))**:
   Equation (4.3) indexes diagonal tubes over $i = 1, \dots, n_3$ instead of $i = 1, \dots, \min(n_1, n_2)$, undercounting $\star_{\mathbf{Q}^H}'\text{-rank}(\mathcal{A})$ whenever $n_3 < \min(n_1, n_2)$.
   - **Counterexample**: `Papers.arxiv_2409_19402.svdTubeRank_literal_n3_ne_projRank` ($3 \times 3 \times 2$ over `ℂ`, where $n_3 = 2 < \min(3,3) = 3$).
   - **Sharp repair**: `Papers.arxiv_2409_19402.svdTubeRank` (indexed over `Fin (min n₁ n₂)`) and `Papers.arxiv_2409_19402.svdTubeRank_eq_projRank`.
5. **Column-space support constraint in $\star_{\mathbf{Q}^H}'$-SVDII optimality (Section 4.1, Theorem 4.4)**:
   Literal $\mathcal{B}_k''$ omits the mode-`3` subspace condition $\mathcal{X} \times_3 (\mathbf{I}_{n_3} - \mathbf{Q}\mathbf{Q}^H) = \mathbf{0}$ when $p < n_3$ (and writes $\mathbb{C}^{n_1 \times n_1 \times n_3}$ for $\mathbb{C}^{n_1 \times n_2 \times n_3}$); without restricting competitors to $\operatorname{col}(\mathbf{Q})$, $\mathcal{B} = \mathcal{A}$ itself can satisfy $\star_{\mathbf{Q}^H}'\text{-implicit-rank}(\mathcal{B}) \le \kappa$ with zero error while $\mathcal{A}_{\boldsymbol{\kappa}}$ incurs positive projection error.
   - **Counterexample**: `Papers.arxiv_2409_19402.exists_implicitRank_le_lt_projMultiTruncatedSVD_error` ($2 \times 2 \times 2$ over `ℂ`, $p = 1$).
   - **Sharp repair**: Explicit `mode3Prod B (1 - Q * Qᴴ) = 0` hypothesis in `Papers.arxiv_2409_19402.projMultiTruncatedSVD_le_of_projMultirank_le` and `Papers.arxiv_2409_19402.projMultiTruncatedSVD_globalSliceRanks_le_of_projImplicitRank_le`.
6. **Fixed-multirank vs. global implicit-rank budget in $\star_{\mathbf{Q}^H}'$-SVDII (Section 4.1, Theorem 4.4)**:
   Even when $p = n_3 = 2$ and $\mathbf{Q} = \mathbf{I}_2$, an arbitrary multirank tuple $\boldsymbol{\kappa}$ with $\sum_{i=1}^p \kappa_i = \kappa \le \rho$ minimizes $\|\mathcal{A} - \mathcal{B}\|_F$ over fixed-multirank competitors ($\operatorname{rank}(\widehat{\mathcal{B}}_{:,:,i}) \le \kappa_i$), whereas minimizing over the global implicit-rank budget ($\sum_{i=1}^p \operatorname{rank}(\widehat{\mathcal{B}}_{:,:,i}) \le K$) requires the globally sorted slice-rank allocation of Algorithm 4.2.
   - **Counterexample**: `Papers.arxiv_2409_19402.exists_sum_multirank_eq_not_min_implicitRank` ($2 \times 2 \times 2$ over `ℂ`, $p = n_3 = 2$).
   - **Sharp repairs**: Fixed-multirank optimality `Papers.arxiv_2409_19402.projMultiTruncatedSVD_le_of_projMultirank_le` and global implicit-rank optimality `Papers.arxiv_2409_19402.projMultiTruncatedSVD_globalSliceRanks_le_of_projImplicitRank_le`.
