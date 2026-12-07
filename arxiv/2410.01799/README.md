# Efficient 1-Bit Tensor Approximations (`arXiv:2410.01799`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory, algorithms, and structural
theorems in *Efficient $1$-bit tensor approximations* by Alex W. Neal Riasanovsky and
Sarah El Kazdadi (`arXiv:2410.01799v1`).

## Source & Attribution

- **Title**: *Efficient $1$-bit tensor approximations*
- **Author(s)**: Alex W. Neal Riasanovsky, Sarah El Kazdadi
- **Copyright**: Copyright © 2024 Alex W. Neal Riasanovsky, Sarah El Kazdadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.01799 (`arXiv:2410.01799v1`, October 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem in this package is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2410_01799`, using canonical
`Mathlib` and `PaperLib` carriers (`Matrix`, `Matrix.Norms.Frobenius`, `EuclideanSpace`, `PiLp`,
`ContinuousLinearMap.opNorm`, `Submodule.starProjection`, `Matrix.cutNorm`, and
`Matrix.linfToL1Norm`).

The formalization covers all mathematical definitions, optimization programs, algorithms,
identities, convergence properties, and architectural claims across Sections 2, 3, 5, and 6.3
(together with the exact compression-rate and parameter-count formulas in Sections 4 and 6.3).
Empirical benchmarks and experimental plots (Section 1.1–1.3, random matrix and Mistral-7B-v0.1
experiments in Section 4, and image compression plots in Section 5) are outside formal-proof
scope.

## Module Structure

- `Papers/arxiv_2410_01799/Defs.lean` — Sign bitsets `σ(n)`, `ℓ¹` and Frobenius norms,
  rectangle indicators `1_{S × T}`, unsigned and signed cut norms (`‖·‖_□`, `‖·‖_■`),
  `FriezeKannanDecomp`, `SignedCutDecomp`, arbitrary-order tensor carriers `Tensor n`,
  rank-1 sign tensor frame `σ(n)`, mode-`i` contraction `a ×_i s`, and
  `TensorSignedCutDecomp`.
- `Papers/arxiv_2410_01799/CutNorms.lean` — Section 2 and Section 3.1 results:
  - `unsignedCutNorm_eq_sup_abs_frobeniusInner` (`‖A‖_□ = max_{S, T} |⟨1_{S × T}, A⟩_F|`)
  - `fk_one_optimal_scalar`, `fk_one_not_solved_by_cutNorm`, `fk_two_requires_scalar_update`
    (the two structural drawbacks of Frieze–Kannan decompositions in Section 2.1: optimal scalar
    `d = ⟨1_{S × T}, A⟩_F / (|S| |T|)`, a `2 × 2` matrix where `FK₁(A)` is not solved by
    any cut-norm maximizer, and a certified global `FK₁(A)` minimizer whose non-orthogonality
    forces scalar updates in `FK₂(A)`)
  - `signedCutNorm_eq_sSup_box`, `signedCutNorm_eq_inftyToOneOpNorm`
    (`‖A‖_■ = max_{x, y ∈ [-1, 1]} ⟨x, A y⟩ = ‖A‖_{∞ → 1}`)
  - `signedCutNorm_eq_leftSgnCut`, `signedCutNorm_eq_rightSgnCut`
    (`SgnCut(A) = LeftSgnCut(A) = RightSgnCut(A)`)
  - `sc_one_solved_by_signedCutNorm` (`SC₁(A)` solved directly by `‖A‖_■`)
  - Norm axioms, Parseval identity (`sum_sq_dotProduct_mulVec_sign`), sharp bounds
    `‖A‖_F ≤ ‖A‖_■ ≤ √(m n) ‖A‖_F`, and `‖A‖_□ ≤ ‖A‖_■ ≤ 4 ‖A‖_□`.
- `Papers/arxiv_2410_01799/MatrixAlgorithms.lean` — Sections 3 and 4 results:
  - Algorithm 4 (`greedySignedCut`): monotonicity (`greedyCutVal_iter_monotone`), termination
    within `< 2^m` iterations (`greedyCutStopTime_lt`), right-optimality
    (`greedySignedCut_right_optimal`), pre-termination bi-coordinatewise optimality
    (`greedySignedCut_prev_bimaximal`), nonzero-entry output bi-optimality
    (`greedySignedCut_output_bimaximal_of_nonzero`), cached sparse updates
    (`cached_mulVec_update`, `cached_transpose_mulVec_update`, `signVecToReal_sub_mem`).
  - Algorithm 5 (`greedyResidual`, `greedyDecomp`): 1-D orthogonal projection
    (`greedyStep_orthogonal`), Pythagorean residual identity `‖R_{k+1}‖_F² = ‖R_k‖_F² - c_{k+1}²/(mn)`
    (`greedyStep_frobeniusNorm_sq`), telescoping formula (`greedyDecomp_frobeniusNorm_sq`),
    exponential decay (`greedyDecomp_exp_decay`, `approxCut_greedyDecomp_exp_decay`), and
    delayed-flush equivalence (`delayedFlush_residual_eq`).
  - Algorithm 6 (`matrixDesignOp`, `matrixGram`, `matrixRhs`, `leastSquaresDecomp`,
    `leastSquaresResidual`): orthogonal residual and normal equation characterizations
    (`leastSquares_iff_orthogonal`, `leastSquares_iff_normal_eq`), existence
    (`exists_leastSquares_minimizer`), monotonicity (`leastSquares_residual_monotone`,
    `leastSquaresDecomp_residual_monotone`), full iterative optimality, exponential convergence
    (`leastSquaresDecomp_exp_decay`, `approxCut_leastSquaresDecomp_exp_decay`), and
    comparisons with Algorithm 5 (`leastSquares_single_var_eq_greedy`, `leastSquares_le_greedy`,
    `leastSquares_eq_greedy_of_pairwise_orthogonal`,
    `leastSquaresDecomp_eq_greedyDecomp_of_pairwise_orthogonal`).
  - Section 3.4 SIMD block isometry (`simdBlockIsometry`, `simdBlock_dotProduct`,
    `simd8_dotProduct`) and Section 4/6.3 arithmetic formulas (`compressionRate`,
    `mistral_two_fold_scalar_count`).
- `Papers/arxiv_2410_01799/TensorGeneralization.lean` — Section 5 results:
  - RGB-signs vs. RGB-scalars embedding and optimality comparison
    (`RgbScalarsDecomp`, `rgbSignsToRgbScalars_approxTensor`, `rgbScalars_optimal_le_rgbSigns`).
  - Tight-frame Parseval identity (`rankOneSignTensor_tightFrame`) and spanning theorem
    (`span_rankOneSignTensor_eq_top`) for the `2^{∑ n_i}`-element frame `σ(n)`.
  - Tensor signed cut norm properties, sharp bounds `‖a‖₂ ≤ ‖a‖_■ ≤ √(∏ n_i) ‖a‖₂`, order-2
    bridge to matrices (`matrixTensorEquiv`, `tensorSignedCutNorm_fin2_eq_matrix`), and
    `TensorSgnCut(a) = AxialCut_i(a)` (`tensorSignedCutNorm_eq_axialCut`).
  - Algorithm 12 (`axialGreedyCut`): monotonicity, termination within `< 2^{∑ n_i}` sweeps,
    unconditional last-mode / pre-termination first-and-last-mode optimality
    (`axialGreedyCut_last_mode_optimal`, `axialGreedyCut_prev_mode0_and_last_optimal`),
    termination-to-multi-axial optimality under nonzero contractions
    (`axialGreedyCut_output_multi_axial_optimal_of_nonzero`), and order-2 specialization to
    Algorithm 4 (`axialGreedySweep_fin2_eq_greedyCutStep`).
  - Algorithm 13 (`tensorGreedyDecomp`): orthogonality, Pythagorean decay
    `‖r_{k+1}‖₂² = ‖r_k‖₂² - c_{k+1}² / ∏ n_i`, telescoping error, and exponential convergence.
  - Algorithm 14 step theory (`tensorGram`, `tensorRhs`): orthogonal projection and
    normal-equation characterizations, existence, monotonicity, and single-variable /
    pairwise-orthogonal equivalence with Algorithm 13.
- `Papers/arxiv_2410_01799/TensorLeastSquares.lean` — Full iterative Algorithm 14
  (`tensorLeastSquaresDecomp`, `tensorLeastSquaresResidual`): global least-squares optimality,
  normal equations, residual monotonicity, per-step comparison and exponential decay
  (`tensorLeastSquaresDecomp_exp_decay`, `approxCut_tensorLeastSquaresDecomp_exp_decay`), and
  pairwise-orthogonal equivalence with Algorithm 13
  (`tensorLeastSquaresDecomp_eq_greedyDecomp_of_pairwise_orthogonal`).
- `Papers/arxiv_2410_01799/UniversalApprox.lean` — Section 6.3 results and witnesses:
  - Explicit `m`-element `{-1, 1}`-basis of `ℝ^m` (`signBasisBitset`,
    `sum_signBasisCoeff_smul_signBasisBitset`) and exact width-`m n` matrix factorization
    (`exists_exact_signedCutDecomp_matrix`).
  - Exact depth-1 neural network transformation (`depthOneNN_eq_signedCutNN`): every
    `A₂ σ(b₁ + A₁ x)` equals `L₂ C₂ σ(b₁' + L₁ C₁ R₁ x)` with `{-1, 1}`-valued
    `L₁, R₁, L₂`, diagonal `C₁, C₂`, and exact parameter counts (`signedCutNN_signVarCount`,
    `signedCutNN_realVarCount`).
  - Non-degenerate concrete witnesses (`witness_matrix_cutNorms_and_decomp`,
    `witness_tensor_order3_nondegenerate`, `witness_depthOneNN_relu_exact`).

## Formalization Notes

- **Algorithms 4 and 12 zero-entry tie-breaking (Sections 3.1 and 5.1, `arXiv:2410.01799v1`):**
  Algorithm 4 terminates as soon as `c_j ≤ c_{j-1}` and returns `(c_j, s_j, t_j)`. The
  pre-termination iterate `(s_{j-1}, t_{j-1})` is always bi-coordinatewise maximal
  (`Papers.arxiv_2410_01799.greedySignedCut_prev_bimaximal`), and whenever `Aᵀ s_j` has no
  zero entries, `(s_j, t_j)` is also bi-coordinatewise maximal
  (`Papers.arxiv_2410_01799.greedySignedCut_output_bimaximal_of_nonzero`). When `sgn` breaks
  ties at zero entries (`sgn(0) = 1`), the returned pair `(s_j, t_j)` can fail left-optimality
  (`⟨s_j, A t_j⟩ < ‖A t_j‖₁`), as witnessed by
  `Papers.arxiv_2410_01799.greedySignedCut_zero_tiebreak_not_left_optimal`. Analogously,
  Algorithm 12 (`axialGreedyCut`) unconditionally guarantees last-mode optimality at output
  (`Papers.arxiv_2410_01799.axialGreedyCut_last_mode_optimal`), first- and last-mode optimality
  at the pre-termination iterate (`Papers.arxiv_2410_01799.axialGreedyCut_prev_mode0_and_last_optimal`),
  and full multi-axial fixed-point optimality at output whenever the mode contractions of the
  stopping iterate have no zero entries
  (`Papers.arxiv_2410_01799.axialGreedyCut_output_multi_axial_optimal_of_nonzero`).
- **Tensor order positivity (Section 5.1, `arXiv:2410.01799v1`):**
  For any tensor order `k ≥ 1`, `‖a‖_■ = max_{s ∈ σ(n)} ⟨s, a⟩` is a genuine norm satisfying
  `‖a‖₂ ≤ ‖a‖_■ ≤ √(∏ n_i) ‖a‖₂`. At degenerate order `k = 0`, the empty product frame
  `σ(()) = {1}` is not centrally symmetric and gives `‖-1‖_■ = -1 < 0`
  (`Papers.arxiv_2410_01799.tensorSignedCutNorm_order_zero_neg`).
- **Pseudocode notation alignments (Sections 3.1, 3.2, 3.3, 5.1, 5.2, and 5.3, `arXiv:2410.01799v1`):**
  Algorithms 5 (Section 3.2) and 13 (Section 5.2) subtract `(c_{k+1} / (m n)) s_{k+1} t_{k+1}ᵀ`
  (and `(c_{k+1} / ∏_i n_i) s_{k+1}`) from the remainder while appending the raw cut value
  `c_{k+1}` in the pseudocode listing; `Papers.arxiv_2410_01799.greedyDecomp` and
  `Papers.arxiv_2410_01799.tensorGreedyDecomp` store the scaled coefficients so the
  decomposition identities `A - R_w = S_w C_w T_wᵀ` and `a - r_w = S_w · c_w` hold identically.
  Minor typesetting slips in the pseudocode displays—cached `Aᵀ s_{j-1}` vs. `Aᵀ s_j` in
  Section 3.1 (`Papers.arxiv_2410_01799.cached_transpose_mulVec_update`), Algorithm 6 residual
  `S_k diag(c_k) T_kᵀ` vs. `A - S_k diag(c_k) T_kᵀ` and normal equation `X_kᵀ X_{k+1}` / `ℝ^k`
  vs. `X_{k+1}ᵀ X_{k+1}` / `ℝ^{k+1}` in Section 3.3
  (`Papers.arxiv_2410_01799.leastSquares_iff_normal_eq`), mode contraction codomain `ℝ^{n_j}`
  vs. `ℝ^{n_i}` in Section 5.1 (`Papers.arxiv_2410_01799.modeContract`), and Algorithm 14 `a_k`
  vs. `a` in Section 5.3 (`Papers.arxiv_2410_01799.tensorLeastSquares_iff_normal_eq`)—are
  formalized with their mathematically consistent expressions.
