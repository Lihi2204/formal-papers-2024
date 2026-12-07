# Entrywise Low-Rank Approximation of Function-Generated Matrices and Tensors (`arXiv:2407.03250`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *When big data actually are low-rank, or entrywise approximation of certain function-generated matrices*
- **Author(s)**: Stanislav Budzinskiy
- **Copyright**: Copyright © 2025 Stanislav Budzinskiy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03250 (`arXiv:2407.03250v4`); DOI: https://doi.org/10.1137/24M1687133; SIAM Mathematics Journals (Rank #146)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, assumptions, examples, lemmas, theorems, corollaries, mathematical remarks, and appendices in Sections 1–6 and Appendices A–C of `arXiv:2407.03250`. Every declaration is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems. In particular, the cited external compression pillars—Srebro–Shraibman bilinear Gaussian compression (Lemma 5), Rahimi–Recht uniform cosine empirical approximation via Bochner's theorem, and Budzinskiy (2025) CP-to-TT entrywise tensor compression (Corollary 1.8)—are proved in full in the reusable `PaperLib` modules imported below.

Section 7 (*Numerical experiments*) and Figure 1 (*schematic plot* of three-stage $\varepsilon$-rank growth) report computational heuristics (alternating projections and TT-SVD) and empirical measurements rather than formal mathematical claims and are outside the formalized theorem scope.

Where standard mathematical prose omits implicit domain conventions, the Lean statements record them explicitly:
1. Strict `<` in the Stirling bounds of Examples 1.1 and 1.2 holds whenever $f$ is not identically zero on $\mathbb{B}_1^2$ or $\mathbb{B}_m^2$ (with non-strict $\le$ proved unconditionally).
2. In Eq. (1.1), the intermediate strict inequality holds for $\rho_\ast \ge 2$ (with $\le$ unconditionally and strict end-to-end inequality $\binom{m + \rho_\ast - 1}{m} < e^{m + \rho_\ast - 1}$ for all $m, \rho_\ast \ge 1$).
3. Positive-definite kernels in Section 5 require Gram matrices on sets of *distinct* sample points (`Function.Injective x`) to avoid zero rows; density perturbation shows equivalence to positive semidefiniteness for arbitrary finite point multisets.
4. Generalized Cauchy–Schwarz for higher-order inner products in Section 6 requires $d \ge 2$ tensor modes (matching the paper's setting $d \ge 2$ matrices and $d \ge 3$ tensors).
5. Appendix C rank comparisons take $n \ge 1$ (matching the paper's positive-integer index convention $[n] = \{1, \dots, n\}$).

## Module Map

### Paper Modules (`Papers/arxiv-2407.03250`)
- [`Papers/arxiv_2407_03250.lean`](Papers/arxiv_2407_03250/): Umbrella export module.
- [`Defs.lean`](Papers/arxiv_2407_03250/Defs.lean): Core definitions (`funcGenMatrix`, `entrywiseApply`, `epsRank`, `IsSmoothOnInterval`, `IsAnalyticGrowthOnInterval`, `matMin`, `matMax`, `rowMatrix`) reusing canonical `Matrix.weightedNorm` and `Matrix.srebroShraibmanRank`, together with foundational analytical and matrix lemmas.
- [`MultivariateTaylor.lean`](Papers/arxiv_2407_03250/MultivariateTaylor.lean): Multi-index partial derivatives (`multiPartialDeriv`), multivariate Taylor polynomials and Lagrange remainder (`taylor_lagrange_remainder_multi`), Examples 1.1–1.2, Eq. (1.1), Lemma 2.2 (`lemma_ut`), Theorem 2.1 (`theorem_ut`), and Theorem 2.3 (`theorem_ut_tighter`) with Appendix A and B proofs.
- [`InnerProduct.lean`](Papers/arxiv_2407_03250/InnerProduct.lean): Iterated Hadamard/Khatri–Rao compression (`lemma_compression_hadamard`), $C^q$ and $C^\infty$ univariate approximation of $h(A B^\top)$ (`remark_1d_function_dotp`, `lemma_1d_function_dotp`, `corollary_1d_function_dotp`), weighted and rectangular SVD inner-product theorems (`theorem_1d_function_dotp_gen`, `exists_svd_rowMatrix_factorization`, `remark_1d_function_dotp_gen_rect`), and the unit-sphere Gaussian kernel bound (`remark_gaussian`).
- [`EuclideanDistance.lean`](Papers/arxiv_2407_03250/EuclideanDistance.lean): Diagonal scaling and Hadamard rank/norm bounds, unit-ball Gaussian kernel approximation (`gaussianBall_factorization_approx`), balanced rank-one absorption (`lemma_prod_plus_factorization`), global squared-distance and general quadratic-form approximations (`theorem_1d_function_dist_gen`, `remark_1d_function_dist_gen`), and localized sample-aware bounds (`theorem_1d_local_function_dist`, `corollary_1d_function_dist_gen_shifted`).
- [`Kernels.lean`](Papers/arxiv_2407_03250/Kernels.lean): `IsPosDefKernel` and perturbation bridge (`isShiftInvariantPosSemidefKernel_of_posDef_injective`), random Fourier features (`theorem_rff`, `theorem_rff_of_posDef`), rectangular kernel compression (`theorem_kernel_function`), and symmetric PSD kernel compression (`remark_psd_kernel_compression`).
- [`Tensors.lean`](Papers/arxiv_2407_03250/Tensors.lean): Higher-order inner products (`higherOrderInnerProd`), generalized Cauchy–Schwarz (`higherOrderInnerProd_abs_le_prod_norm`), CP-to-TT compression (`theorem_compression_tensor`), Hadamard tensor compression (`lemma_compression_hadamard_tensor`), and $d$-mode TT approximation (`lemma_1d_function_dotp_tensor`, `corollary_1d_function_dotp_tensor`, `theorem_1d_function_tensor`).
- [`RankComparisons.lean`](Papers/arxiv_2407_03250/RankComparisons.lean): Combinatorial-to-exponential bridge (`choose_epsRank_lt_exp_mul_max`), Appendix C.1 & C.2 rank comparisons (`rank_ut_gt_analytical_*`, `one_add_exp_two_mul_lt_exp_sq`, `rank_ut_tighter_gt_analytical_*`), Section 2 Gaussian-kernel remark (`one_le_const_of_example_multi_dimensions`, `four_lt_gaussian_comparison_threshold`, `rank_ut_gt_analytical_gaussian_*`), and non-degenerate joint non-vacuity witnesses (`witness_*`).

### Supporting Reusable `PaperLib` Modules
- `PaperLib/Probability/Concentration/GaussianBilinearCompression.lean`: Gaussian orthogonal projection invariance, bilinear MGF tail bound, and Srebro–Shraibman bilinear compression (`Matrix.srebroShraibmanRank`, `Matrix.exists_rank_le_linfNorm_mul_transpose_sub_le`).
- `PaperLib/Probability/Concentration/GaussianQuadraticProjection.lean`: Quadratic diagonal-projection tail bound for random Gaussian projections.
- `PaperLib/Analysis/Fourier/RandomFourierFeaturesExt.lean`: Shift-invariant PSD kernels via Bochner's theorem and Rahimi–Recht uniform empirical cosine approximation (`MeasureTheory.exists_cos_empirical_approx_of_shiftInvariant_posSemidef`).
- `PaperLib/NumericalAnalysis/LinearAlgebra/TensorTrain/CPCompression.lean`: CP-to-TT entrywise compression (`TensorTrain.exists_admitsTTRankLe_norm_cpTensor_sub_le`).

## Source-to-Lean Correspondence

| Paper Reference | Formalized Declaration(s) |
|:--- |:--- |
| Section 1, Eq. (`eq:epsrank`) | `epsRank`, `epsRank_le_rank`, `exists_rank_eq_epsRank` |
| Section 1, Example 1.1 (`example:1d`) | `example_1d_taylor_bound`, `example_1d_stirling_bound`, `example_1d_stirling_lt_of_ne_zero`, `example_1d_matrix_bound`, `example_1d_eps_rank_bound` |
| Section 1, Example 1.2 (`example:multi_dimensions`) & Eq. (1.1) | `example_multi_dimensions_taylor_bound`, `example_multi_dimensions_stirling_bound`, `example_multi_dimensions_eps_rank_bound`, `analytical_rank_bound_ineq`, `example_multi_dimensions_analytical_bound` |
| Section 1.1, Theorem 1.3 (`theorem:compression`) | `Matrix.exists_rank_le_linfNorm_mul_transpose_sub_le`, `Matrix.srebroShraibmanRank` |
| Section 2, Theorem 2.1 (`theorem:ut`) & Lemma 2.2 (`lemma:ut`) | `theorem_ut`, `lemma_ut`, `utConstU`, `utConstV` |
| Section 2, Theorem 2.3 (`theorem:ut_tighter`) & Appendix B | `theorem_ut_tighter` |
| Section 2, Remark 2.4 (`general_functions.tex:82–84`) | `one_le_const_of_example_multi_dimensions`, `four_lt_gaussian_comparison_threshold`, `rank_ut_gt_analytical_gaussian_params`, `rank_ut_gt_analytical_gaussian_M_four` |
| Section 3, Lemma 3.1 (`lemma:compression_hadamard`) | `lemma_compression_hadamard`, `lemma_compression_hadamard_pow` |
| Section 3, Assumptions 3.2 & 3.5, Remark 3.6 | `IsSmoothOnInterval`, `IsAnalyticGrowthOnInterval` |
| Section 3, Lemma 3.3, Remark 3.4, Corollary 3.7 | `lemma_1d_function_dotp`, `lemma_1d_function_dotp_of_bound`, `remark_1d_function_dotp`, `remark_1d_function_dotp_of_bound`, `corollary_1d_function_dotp`, `corollary_1d_function_dotp_of_bounds` |
| Section 3, Theorem 3.8 (`theorem:1d_function_dotp_gen`) & Remarks 3.9–3.10 | `theorem_1d_function_dotp_gen`, `exists_svd_rowMatrix_factorization`, `remark_1d_function_dotp_gen_rect`, `remark_gaussian` |
| Section 4, Gaussian Ball, Lemma 4.1 (`lemma:prod_plus_factorization`), Remark 4.3 | `gaussianBall_factorization_approx`, `lemma_prod_plus_factorization`, `remark_1d_function_dist_gen` |
| Section 4, Theorems 4.2 & 4.4, Corollary 4.5 | `theorem_1d_function_dist_gen`, `theorem_1d_local_function_dist`, `corollary_1d_function_dist_gen_shifted` |
| Section 5, Theorems 5.1 & 5.2 (`theorem:rff`, `theorem:kernel_function`), Remark 5.3 | `IsPosDefKernel`, `theorem_rff`, `theorem_rff_of_posDef`, `theorem_kernel_function`, `remark_psd_kernel_compression` |
| Section 6, Theorems 6.1 & 6.5, Lemmas 6.2 & 6.3, Corollary 6.4 | `higherOrderInnerProd`, `theorem_compression_tensor`, `lemma_compression_hadamard_tensor`, `lemma_1d_function_dotp_tensor`, `corollary_1d_function_dotp_tensor`, `theorem_1d_function_tensor` |
| Appendix A (`appendix:multindex`) | `multiPartialDeriv`, `taylorPolyMulti`, `taylor_lagrange_remainder_multi`, `card_multiIndexLtFinset`, `sum_inv_factorial_multiIndexEqFinset` |
| Appendix C.1 & C.2 (`appendix:worse_bound`) | `choose_epsRank_lt_exp_mul_max`, `rank_ut_gt_analytical_alg`, `rank_ut_gt_analytical_utConsts`, `one_add_exp_two_mul_lt_exp_sq`, `rank_ut_tighter_gt_analytical_alg`, `rank_ut_tighter_gt_analytical_bound` |
