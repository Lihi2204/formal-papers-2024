# Masked Matrix Multiplication for Emergent Sparsity (`arXiv:2402.14118`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Masked Matrix Multiplication for Emergent Sparsity*
- **Author(s)**: Brian Wheatman, Meghana Madhyastha, Randal Burns
- **Copyright**: Copyright © 2024 Brian Wheatman, Meghana Madhyastha, Randal Burns (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14118 (`arXiv:2402.14118v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the mathematical and algorithmic content of *Masked Matrix Multiplication for Emergent Sparsity* (`arXiv:2402.14118v1`, `main.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

The source preprint introduces Masked Matrix Multiplication (MMM), an algorithm for computing $M(X) \times N(Y) = A \times B = C$ when runtime sparsity arises in both operands ($A$ entry-sparse and $B$ block-vector sparse). This formalization proves exact algebraic correctness, exact operation counts (via `Cslib.Algorithms.Lean.TimeM`), asymptotic preprocessing amortization, straight-line branchless vector-register compilation semantics (`fig:row_code`), blocked sparse row preprocessing of $A$ (`fig:block_csr`), expected FMA counts under independent Bernoulli random bit/block sparsity (`Cslib.Probability.PMF.pi`), and the two-sided sparsity structure of Deja Vu MLP layers (Eq. (1), using `TauCeti.Real.erf` for GeLU). Empirical hardware benchmarks (wall-clock runtimes, Valgrind/counter measurements, and MKL speedups on Intel CPUs in Figures 1, 2, 11–14 and Tables 1–4) are experimental measurements rather than mathematical theorems and are outside the formalization scope.

## Module Structure

All declarations live in `namespace Papers.arxiv_2402_14118` across the following modules:

- **`Papers/arxiv_2402_14118/Defs.lean`** — Runtime masking (`maskMatrix`), entry and vector-slice sparsity counters (`nnzRow`, `nnzCol`, `nnz`, `vecSlice`, `vecNonZero`, `nnzVecRow`, `nnzVec`), pattern extraction into `Cslib.BitString` (`rowPattern`, `patternIndex`, `patternWeight`, `patternTableCard`), cost-instrumented folding (`foldlTimeM`), and the exact MMM vector-FMA count formula (`mmmFmaCount`).
- **`Papers/arxiv_2402_14118/Background.lean`** — Simple dense triple-loop multiplication (`matrixMultiplySimpleM`, `fig:mat-simple`), cache-oblivious 4-quadrant / 8-call recursive multiplication (`recursiveMM`, `fig:mat-recursive`), `A`-masked row-skipping multiplication (`maskAMulM`, `fig:mask_A`), and vectorized dense / `A`-masked baselines (`denseVecMulM`, `maskAVecMulM`, `fig:vector_base`).
- **`Papers/arxiv_2402_14118/MMMCorrectness.lean`** — Compile-time pattern kernels and lookup table (`patternKernel`, `codeTable`), single-pass `B` preprocessing (`preprocessB`, `fig:fps`), end-to-end MMM correctness and exact FMA/call counts (`mmmM_ret`, `mmmM_time`, `mmmCallCountM_time`, `fig:MMM`), pattern-size invariance (`mmmM_time_independent_of_patternSize`), hybrid recursive-MMM correctness (`recursiveMM_mmm_ret`), straight-line branchless vector-register semantics (`VecInstr`, `compilePatternCode`, `execVecCode_compilePatternCode`, `fig:row_code`), blocked sparse row preprocessing and BSR-MMM (`BlockedSparseRow`, `preprocessBSR`, `bsr_full_row_iff`, `mmmBSRM_ret`, `mmmBSRM_time`, `fig:block_csr`), and formalization-note theorems on `fig:fps` (`literalFpsPattern_out_of_bounds`, `invertedPolarity_fails_correctness`).
- **`Papers/arxiv_2402_14118/ComplexityAndML.lean`** — Work-reduction hierarchy and strict-reduction characterization (`mmmFmaCount_le_maskA`, `maskA_le_denseVec`, `mmmFmaCount_le_B_bound`, `mmmM_time_le_maskAVecMulM_time`, `mmmFmaCount_lt_maskA_iff`, `mmmFmaCount_eq_zero_iff`, `mmmFmaCount_le_uniform`), `O(n^2)` vs. `Θ(n^3)` asymptotic preprocessing amortization (`preprocessWork_isBigO_sq`, `denseWork_isTheta_cube`, `preprocess_over_dense_tendsto_zero`, `preprocess_over_dense_lt`), base-vector coarsening tradeoff (`mmmFmaCount_fine_le_coarse`, `coarse_indirectCalls_eq`, `coarsening_strict_increase_witness`), independent Bernoulli expected FMA law (`maskFmaCount_eq_mmmFmaCount`, `expected_mmmFmaCount_eq`, `expected_mmmFmaCount_eighty_percent`), Deja Vu sparse MLP theorems (`mlpSparse_first_colSparse`, `mlpSparse_second_rowSparse`, `mlpSparse_apply_eq_sum_active`, `mlpSparse_eq_mmm`, `mlpSparse_gelu_mmmFmaCount_le`, `mlpSparse_relu_mmmFmaCount_le`), and non-degenerate joint witnesses (`nonvacuity_mmm_strict_reduction`, `nonvacuity_mlp_sparse_gelu`).

## Correspondence with Source Paper (`main.tex`)

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2402_14118`) |
| :--- | :--- |
| Masked product $M(X) \times N(Y) = C$ (`main.tex:304,458`) | `maskMatrix`, `mmmM_masked_ret` |
| Simple dense triple loop (`fig:mat-simple`, `main.tex:397-411,442`) | `matrixMultiplySimpleM`, `matrixMultiplySimpleM_ret`, `matrixMultiplySimpleM_time_square` |
| Recursive 4-quadrant MM (`fig:mat-recursive`, `main.tex:414-442`) | `recursiveMM`, `recursiveMM_ret`, `recursiveMM_simple_ret`, `recursiveMM_simple_time`, `recursiveMM_mmm_ret` |
| `A`-masked row skipping (`fig:mask_A`, `main.tex:462-485`) | `maskAMulM`, `maskAMulM_ret`, `maskAMulM_time` |
| Vectorized row loop (`fig:vector_base`, `main.tex:502-513`) | `vecRowLoopM`, `denseVecMulM_ret`, `denseVecMulM_time`, `maskAVecMulM_ret`, `maskAVecMulM_time` |
| Pattern extraction & $2^p$ code table (`fig:preprocess_B`, `main.tex:515-561`) | `rowPattern`, `patternIndex`, `patternTableCard`, `patternTableCard_eight`, `codeTable` |
| Branchless AVX pattern code (`fig:row_code`, `main.tex:557-612`) | `VecInstr`, `compilePatternCode`, `compilePatternCode_length`, `compilePatternCode_example_01010000`, `execVecCode_compilePatternCode`, `execVecCode_rowPattern_correct` |
| Single-pass `B` preprocessing (`fig:fps`, `main.tex:617-655`) | `preprocessB`, `preprocessB_ret_apply`, `preprocessB_time`, `preprocessB_time_square` |
| MMM execution & work counts (`fig:MMM`, `main.tex:659-680`) | `mmmM`, `mmmM_ret`, `mmmM_time`, `mmmCallCountM_time`, `mmmM_time_independent_of_patternSize` |
| Blocked sparse row optimization (`fig:block_csr`, `main.tex:686-699`) | `BlockedSparseRow`, `preprocessBSR`, `preprocessBSR_isBSROf`, `bsr_sum_count_eq_nnz`, `bsr_full_row_iff`, `preprocessBSR_full_row_offsets`, `mmmBSRM_ret`, `mmmBSRM_time` |
| Base-vector coarsening tradeoff (`main.tex:691`) | `coarseMatrix`, `mmmFmaCount_fine_le_coarse`, `coarse_indirectCalls_eq`, `coarsening_strict_increase_witness` |
| Work hierarchy & amortization (`main.tex:621,827`) | `mmmFmaCount_le_maskA`, `mmmFmaCount_lt_maskA_iff`, `preprocessWork_isBigO_sq`, `denseWork_isTheta_cube`, `preprocess_over_dense_tendsto_zero`, `preprocess_over_dense_lt` |
| Random bit/block sparsity work (`main.tex:458,749`) | `bernoulliMaskDist`, `maskFmaCount_eq_mmmFmaCount`, `expected_mmmFmaCount_eq`, `expected_mmmFmaCount_eighty_percent` |
| Deja Vu sparse MLP (Eq. (1), `main.tex:935-946`) | `colMask`, `relu`, `gelu`, `mlpSparse`, `mlpSparse_first_colSparse`, `mlpSparse_second_rowSparse`, `mlpSparse_apply_eq_sum_active`, `mlpSparse_eq_mmm`, `mlpSparse_gelu_mmmFmaCount_le`, `mlpSparse_relu_mmmFmaCount_le` |

## Formalization Notes

Three minor discrepancies in the compiled pseudocode listings of `arXiv:2402.14118v1` (`main.tex`) were clarified relative to the prose specification:

1. **Initial bit-shift in `fig:fps` (`main.tex:643`)**: The preprocessing pseudocode initializes `pattern_index = 1 << pattern_size` and right-shifts once per loop iteration across `pattern_size` vectors, placing bits at positions `pattern_size, ..., 1` rather than `pattern_size - 1, ..., 0`. Theorem `Papers.arxiv_2402_14118.literalFpsPattern_out_of_bounds` proves under standard Lean axioms that for every `p > 0` and any region whose first vector triggers the condition, the resulting index is at least `2 ^ p`, exceeding the bounds of the `2 ^ p`-entry `function_pointer_table` (`main.tex:561,651`). Our formalized `patternIndex` maps `BitString p` bijectively to `Fin (2 ^ p)` via `Cslib.BitString.equivFin`.
2. **Zero/non-zero bit polarity in `fig:fps` (`main.tex:647` vs. `main.tex:518,545,558`)**: The prose and caption of `fig:preprocess_B` specify that `0` denotes an all-zero vector and `1` denotes a vector containing at least one non-zero entry, and that `fig:row_code` executes instructions for the `1` bits; in contrast, line 647 of `fig:fps` writes `if submatrix(...) == 0: pattern |= pattern_index`. Theorem `Papers.arxiv_2402_14118.invertedPolarity_fails_correctness` proves under standard Lean axioms that pairing inverted-bit patterns with the prose code table skips non-zero vectors and fails to compute `A * B`. Our formalized `rowPattern` follows the prose convention (`true` iff the vector has a non-zero entry).
3. **Outer loop variable name in `fig:MMM` (`main.tex:666`)**: Line 666 writes `for j in range(A.rows):` while lines 669 and 674 index `A[i, k]` and `C[i, j]` with inner loop `for j in range(0, B.cols, step_size):` (`main.tex:673`). Our formalized `mmmWithFpsM` uses distinct outer row index `i : Fin m` and inner region index `reg : Fin r`, matching the body of `fig:MMM`.
