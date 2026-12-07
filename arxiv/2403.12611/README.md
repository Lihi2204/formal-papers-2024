# Formalization of Plonka & Riebe (`arXiv:2403.12611v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of Gerlind Plonka and Yannick Riebe, *"MOCCA: A Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration"* (`arXiv:2403.12611v2`, submitted 2024-03-19). Every compiled mathematical definition, algorithm, lemma, proposition, theorem, corollary, and remark in Sections 2–4 of `Parallel-MRItrig_new.tex` is formalized strictly inside `namespace Papers.arxiv_2403_12611` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 5 reports empirical MRI reconstruction experiments and figures rather than mathematical theorems. Minor statement discrepancies in Sections 3.3.2, 3.4, and 4.3 are repaired and paired with formal counterexamples in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *MOCCA: A Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration*
- **Author(s)**: Gerlind Plonka, Yannick Riebe
- **Copyright**: Copyright © 2024 Gerlind Plonka, Yannick Riebe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.12611 (`arXiv:2403.12611`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

- **Canonical Upstream Imports**: Reuses `Mathlib` linear algebra, matrix spectral theory (`Matrix.IsHermitian.eigenvectorBasis`), Kronecker products, polynomial resultants (`Polynomial.resultant`), Vandermonde matrices, complex Lebesgue measure, and real-analytic zero-set results (`PaperLib.Analysis.Analytic.ZeroSet`).

## Module Map

| Module | Mathematical Content |
| :--- | :--- |
| [`Papers/arxiv-2403.12611.lean`](Papers/arxiv_2403_12611/) | Root export umbrella re-exporting all 15 paper modules |
| [`CenteredGrid.lean`](Papers/arxiv_2403_12611/CenteredGrid.lean) | Centered grids $\Lambda_M$, `Grid1D`, `Grid2D`, periodic arithmetic, ACS inclusions, `ZMod` equivalences |
| [`CenteredDFT.lean`](Papers/arxiv_2403_12611/CenteredDFT.lean) | Primitive root $\omega_N$, 1D/2D centered DFT/IDFT, Kronecker structure, unitarity, Plancherel, circular convolution |
| [`DiscreteModel.lean`](Papers/arxiv_2403_12611/DiscreteModel.lean) | Trigonometric coil sensitivity model $\mathbf{W}\mathbf{c}^{(j)}$, forward $k$-space data, generalized window/scalar ambiguities, SOS condition |
| [`MoccaAndSense.lean`](Papers/arxiv_2403_12611/MoccaAndSense.lean) | Subsampling $\mathcal{P}$, block data matrices, MOCCA matrices $\mathbf{A}_N, \mathbf{A}_M, \mathbf{A}_{M,0}$, Theorem 3.1, SENSE normal/regularized operators |
| [`VariationalSense.lean`](Papers/arxiv_2403_12611/VariationalSense.lean) | Rayleigh-quotient nullspaces, variational SENSE equivalence, transform $\ell^1$ penalty, full-sampling diagonal reduction (Remark 3.3 items 1, 4–6) |
| [`MoccaReconstruction.lean`](Papers/arxiv_2403_12611/MoccaReconstruction.lean) | Algorithm 3.2 pipeline, Remark 3.3(7), Theorem 4.1 uniqueness, Section 3.4 nonlinear local smoothing & erratum, non-vacuity witness |
| [`JacobiRichardson.lean`](Papers/arxiv_2403_12611/JacobiRichardson.lean) | Algorithm 3.4 weighted Jacobi–Richardson iteration, Remark 3.5 alternating projections, spectral bounds |
| [`JacobiRichardsonConvergence.lean`](Papers/arxiv_2403_12611/JacobiRichardsonConvergence.lean) | Theorem 4.4 global WJR convergence for $0 \le \beta < N^2$, blind-coil reduction, minimal $\ell^2$-norm limit for $\beta = 0$ |
| [`NullspaceCharacterization.lean`](Papers/arxiv_2403_12611/NullspaceCharacterization.lean) | Support Fourier–Vandermonde matrix $\mathbf{V}_{\mathbf{m}}$, Lemma 4.1 cross-polynomial equation, Remark 4.3 ACS & single-zero-coset full-rank criteria |
| [`NullspaceResultant.lean`](Papers/arxiv_2403_12611/NullspaceResultant.lean) | Univariate slice polynomials and deterministic Sylvester resultant criterion for $\dim\ker \mathbf{A}_N = 1$ |
| [`NullspaceUniqueness.lean`](Papers/arxiv_2403_12611/NullspaceUniqueness.lean) | Theorem 4.2 almost-sure nullspace uniqueness via real-analytic resultants, Remark 4.3 a.s. specializations, deterministic witness |
| [`FastDirectSubgrids.lean`](Papers/arxiv_2403_12611/FastDirectSubgrids.lean) | Structured subgrids $\Lambda_{\mathcal{P}_1}$ and $2\Lambda_{N/2}$, Kronecker projection factorizations, 1D partial-DFT aliasing identities |
| [`FastDirectColFour.lean`](Papers/arxiv_2403_12611/FastDirectColFour.lean) | Algorithm 3.6 $4 \times 4$ block solver on $\Lambda_{\mathcal{P}_1}$ and ACS-union counterexample |
| [`FastDirectTwoGrid.lean`](Papers/arxiv_2403_12611/FastDirectTwoGrid.lean) | Remark 3.7(1) $4 \times 4$ block solver on $2\Lambda_{N/2}$ and ACS-union counterexample |
| [`SenseInvertibility.lean`](Papers/arxiv_2403_12611/SenseInvertibility.lean) | Theorem 4.5 sparse convolution rank characterization, Corollary 4.1 coset rank condition, joint non-vacuity witness |

## Source Correspondence

| Source Item (`Parallel-MRItrig_new.tex`) | Primary Lean Declaration(s) in `Papers.arxiv_2403_12611` |
| :--- | :--- |
| Sec 2, 2.1–2.5: Discrete model, trigonometric coils, ambiguities, SOS | `coilSensitivity_eq_idft_zeroExtendCoeff`, `kSpaceData_generalized`, `kSpaceData_smul_inv_smul`, `kSpaceData_sosImage_sosGamma` |
| Theorem 3.1: MOCCA nullspace equations | `moccaMatrix_full_mulVec_self_eq_zero`, `moccaMatrix_mulVec_self_eq_zero`, `moccaMatrix_samplingProj_mulVec_self_eq_zero` |
| Algorithm 3.2 & Remark 3.3 | `moccaStepSensitivities`, `moccaStepNormSens`, `moccaStepSolveImage`, `moccaNormalizeImage`, `cyclicMoccaMatrix_mulVec_self_eq_zero`, `ker_conjTranspose_mul_self`, `senseNormalMatrix_univ_solve`, `senseRegMatrix_mulVec_eq_iff_isMin_senseLeastSquaresObj` |
| Algorithm 3.4 & Remark 3.5 | `wjrIter`, `wjrStepData_zero_compl`, `wjrStepData_zero_samplingProj`, `wjrIter_succ_eq_iterMatrix` |
| Algorithm 3.6 & Remark 3.7(1) | `alg4SolveColFour_solves_riesig`, `exists_colFour_union_acs_not_blockDiagonal`, `alg4TwoGridSolve_solves_riesig`, `exists_twoGrid_union_acs_not_blockDiagonal` |
| Section 3.4: Nonlinear local smoothing | `peronaMalikDiffusivity`, `smoothingTau_pos`, `nonlinearLocalSmoothing_const`, `smoothing_printed_denom_zero_and_out_of_bounds` |
| Theorem 4.1: MOCCA uniqueness & witness | `mocca_unique_reconstruction`, `exists_mocca_reconstruction_witness` |
| Lemma 4.1: Laurent cross-polynomial relation | `laurentEval2D_mul_sum_eq_of_moccaMatrix_ker`, `moccaMatrix_mulVec_eq_zero_of_laurentEval2D_mul_sum_eq` |
| Remark 4.3: Support matrix full-rank criteria | `rank_supportFourierMatrix_of_acsSubgrid`, `rank_supportFourierMatrix_of_single_zero_coset`, `ae_finrank_ker_moccaMatrix_eq_one_of_acsSubgrid`, `ae_finrank_ker_moccaMatrix_eq_one_of_single_zero_coset` |
| Theorem 4.2: Almost-sure nullspace uniqueness | `finrank_ker_moccaMatrix_eq_one_of_resultant_ne_zero`, `ae_finrank_ker_moccaMatrix_eq_one`, `ae_imp_finrank_ker_moccaMatrix_eq_one`, `exists_finrank_ker_moccaMatrix_eq_one_witness` |
| Theorem 4.4: WJR convergence & minimal norm | `tendsto_wjrIter_of_beta_mem_Ico`, `tendsto_wjrIter_samplingProj_of_beta_mem_Ico`, `tendsto_wjrIter_zero_minimal_l2_norm`, `tendsto_wjrIter_zero_samplingProj_minimal_l2_norm` |
| Theorem 4.5 & Corollary 4.1 | `isUnit_senseNormalMatrix_iff_rank_senseSparseMatrix`, `card_and_support_of_isUnit_senseNormalMatrix`, `isUnit_senseNormalMatrix_of_rank_senseTwoGridCosetMatrix`, `isUnit_senseNormalMatrix_of_acs_union_twoGrid`, `exists_senseInvertibility_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2403_12611'
lake exe axioms --module 'Papers.arxiv_2403_12611'
```

## Formalization Notes

This note records minor statement and indexing discrepancies in Gerlind Plonka and Yannick Riebe, *"MOCCA: A Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration"* (`arXiv:2403.12611v2`, submitted 2024-03-19, `Parallel-MRItrig_new.tex`), together with their repairs and verified counterexamples proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Block Decoupling and Block Count for Every-Fourth-Column Subsampling

- **Source location**: Sections 3.3.2 and 4.3 (`Parallel-MRItrig_new.tex:663-665`, `678-690`, `954-993`, `arXiv:2403.12611v2`).
- **Discrepancy**:
  1. Line 664 writes $\Lambda_{\mathcal P} = \{-\frac{N}{2}, \ldots, \frac{N}{2}-1\} \times \{-\frac{N}{2}, -\frac{N}{2}+4, \ldots, \frac{N}{2}-4\} \cup \Lambda_{L+M-1}$ and states that the normal system (13) falls apart into decoupled $4 \times 4$ systems; Section 4.3 (lines 954–976) introduces the same $\Lambda_{\mathcal P}$ containing $\Lambda_{L+M-1}$ while factoring $\mathrm{diag}(\mathrm{vec}(\mathcal P_1)) = \mathbf{P}_1 \otimes \mathbf{I}_N$ using only the pure periodic subgrid $\Lambda_{\mathcal P_1}$. Including the ACS square $\Lambda_{L+M-1}$ generally introduces nonzero entries coupling distinct $4 \times 4$ blocks.
  2. Line 664 prints the number of $4 \times 4$ blocks as $\frac{N}{4}$ instead of $\frac{N^2}{4}$ (the correct count $\frac{N^2}{4}$ appears later at lines 722 and 983 and matches the doubly-nested loop over $k \in \Lambda_N$ and $\ell \in \Lambda_{N/4}$ in Algorithm 3.6, lines 678–688).
- **Lean counterexample & repair**:
  - `Papers.arxiv_2403_12611.exists_colFour_union_acs_not_blockDiagonal` constructs an explicit $N = 8$, $M = 3$, $L = 3$, $N_c = 2$, $\beta = 1$ instance ($M \ge L$, $2L < N$) with distinct normalized trigonometric sensitivities (`coilSumSq sTil n = 1`), genuinely invertible $4 \times 4$ blocks (`IsUnit (alg4BlockMatrix 8 1 sTil k l₀)`), and `kSpaceData`-generated measurements (nonzero on both $\Lambda_{\mathcal P_1}$ and $\Lambda_{\mathcal P} \setminus \Lambda_{\mathcal P_1}$) where $p = (0,0)$ and $q = (0,1)$ lie in distinct $4$-blocks (`senseNormalMatrix (colFourSubgrid 8) sTil p q = 0`), yet `senseNormalMatrix (colFourSubgrid 8 ∪ acsSubgrid 8 5) sTil p q ≠ 0` and `alg4SolveColFour` (which is nonzero and solves `colFourSubgrid 8`) fails to solve the regularized union system.
  - Exact $4 \times 4$ decoupling (`Papers.arxiv_2403_12611.senseNormalMatrix_colFour_apply`) and unique solvability (`Papers.arxiv_2403_12611.alg4SolveColFour_solves_riesig`) hold across all $N^2 / 4$ blocks (`Papers.arxiv_2403_12611.colFourBlockEquiv`) for the pure periodic subgrid `colFourSubgrid N`.

### 2. Subset Direction and ACS Coupling in Remark 3.7 Item 1

- **Source location**: Section 3.3.2, Remark 3.7 item 1 (`Parallel-MRItrig_new.tex:697`, `arXiv:2403.12611v2`).
- **Discrepancy**: Line 697 prints $\Lambda_{\mathcal P} \subset \{-\frac{N}{2}, -\frac{N}{2}+2, \ldots, \frac{N}{2}-2\}^2 \cup \Lambda_{M+L-1}$ with reversed inclusion symbol (`\subset` rather than `\supset`, which is stated with the right direction in Corollary 4.1 at line 1048). Under literal `\subset`, subsets that contain the ACS region $\Lambda_{M+L-1}$ (such as $\Lambda_{M+L-1}$ itself) can fail unregularized invertibility even with full-rank coset blocks, and when $\Lambda_{\mathcal P} = 2\Lambda_{N/2} \cup \Lambda_{M+L-1}$ includes the ACS region outside $2\Lambda_{N/2}$, off-block couplings appear just as in Item 1.
- **Lean counterexample & repair**:
  - `Papers.arxiv_2403_12611.exists_twoGrid_union_acs_not_blockDiagonal` verifies on $N = 8, M = 3, L = 3, N_c = 4$ with normalized trigonometric coils (`coilSumSq sTil n = 1`) whose $4 \times 4$ coset blocks are invertible at both $\beta = 0$ and $\beta = 1$, and with `kSpaceData`-generated data, that $\Lambda_5 \subset 2\Lambda_4 \cup \Lambda_5 \subsetneq \Lambda_8$ satisfies the ACS requirement yet `senseNormalMatrix Λ_5 sTil` is not invertible and `alg4TwoGridSolve` fails at $\beta = 1$, while on $2\Lambda_4 \cup \Lambda_5$ the off-block entry between $(0,0)$ and $(0,1)$ is strictly nonzero whereas `senseNormalMatrix (twoGridSubgrid 8) sTil p q = 0` and `alg4TwoGridSolve` (which is nonzero and solves `twoGridSubgrid 8`) fails to solve the $\beta = 1$ union system.
  - Exact $4 \times 4$ block decoupling and unique solvability are formalized on pure `twoGridSubgrid N` (`Papers.arxiv_2403_12611.alg4TwoGridSolve_solves_riesig`), and invertibility under the intended superset condition $\Lambda_{M+L-1} \cup 2\Lambda_{N/2} \subseteq \Lambda_{\mathcal P}$ is proved in Corollary 4.1 (`Papers.arxiv_2403_12611.isUnit_senseNormalMatrix_of_acs_union_twoGrid`).

### 3. Denominator Norm and Boundary Index Filter in Nonlinear Local Smoothing

- **Source location**: Section 3.4 (`Parallel-MRItrig_new.tex:730-735`, `arXiv:2403.12611v2`).
- **Discrepancy**: The displayed formulas for $m_{\mathbf n}^s$ and $\tau_{\mathbf n}$ write $\|\mathbf n - \mathbf r\|^2$ in the denominator instead of the offset distance $\|\mathbf r\|^2 = \|\mathbf n - (\mathbf n - \mathbf r)\|^2$ between pixel $\mathbf n$ and neighbor $\mathbf n - \mathbf r$, and write the summation index as $\mathbf r \in (\Lambda_1 \setminus \{\mathbf 0\}) \cap \Lambda_N$ (where $\Lambda_1$ stands for $\{-1, 0, 1\}^2 = \Lambda_3$) instead of filtering by $\mathbf n - \mathbf r \in \Lambda_N$ as needed at image boundaries. Under the literal expressions, $\|\mathbf n - \mathbf r\|^2$ vanishes when $\mathbf n = \mathbf r$ (for instance at $\mathbf n = \mathbf r = (1, 0)$ whenever $N \ge 4$), and $\mathbf n - \mathbf r$ exits $\Lambda_N$ at boundary pixels.
- **Lean counterexample & repair**:
  - `Papers.arxiv_2403_12611.smoothing_printed_denom_zero_and_out_of_bounds` verifies both literal obstructions for every $N \ge 4$ together with positivity $0 < \tau_{\mathbf n}$ (`Papers.arxiv_2403_12611.smoothingTau_pos`) for every $N \ge 2$ under the repaired operator (`Papers.arxiv_2403_12611.smoothingNeighbors`, `Papers.arxiv_2403_12611.nonlinearLocalSmoothing`), which sums over nonzero offsets $\mathbf r \in \Lambda_3 \setminus \{\mathbf 0\}$ satisfying $\mathbf n - \mathbf r \in \Lambda_N$ with denominator $\|\mathbf r\|^2$.
