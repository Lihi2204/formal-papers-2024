# Leave-One-Out Analysis for Nonconvex Robust Matrix Completion with General Thresholding Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tianming Wang and Ke Wei, *"Leave-One-Out Analysis for Nonconvex Robust Matrix Completion with General Thresholding Functions"* (`arXiv:2407.19446v2`).

## Source & Attribution

- **Title**: *Leave-One-Out Analysis for Nonconvex Robust Matrix Completion with General Thresholding Functions*
- **Author(s)**: Tianming Wang, Ke Wei
- **Copyright**: Copyright © 2025 Tianming Wang, Ke Wei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19446 (`arXiv:2407.19446v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, assumptions, lemmas, theorems, and remarks in `main.tex` (`arXiv:2407.19446v2`) are formalized and proved with no `sorry`s. All paper-specific declarations live inside `namespace Papers.arxiv_2407_19446` and are exported through `Papers/arxiv_2407_19446.lean`.

Section 2.2 (`Numerical Experiments`, Figures 1–2) reports empirical phase-transition plots, and Section 6 (`Conclusion`) is prose summary; neither contains formal mathematical claims.

## Main Paper Results

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2407_19446` / `PaperLib`) |
| --- | --- |
| Assumption 1 (`main.tex:111–121`) | `RMCProblem.IsIncoherent`, `RMCProblem.IsIncoherent.maxAbsNorm_Lstar_le`, `RMCProblem.IsIncoherent.maxRowColEuclideanNorm_Lstar_le` |
| Assumption 2 (`main.tex:123–126`) | `ProbabilityTheory.bernoulliHomMeasure (Fin n × Fin n) p₀` |
| Assumption 3 & Remark 1 (`main.tex:128–130`) | `IsOutlierSparse`, `measureReal_isOutlierSparse_compl_le` |
| Properties `(P.1)`–`(P.3)` & Algorithm 1 (`main.tex:170–174, 204–214`) | `IsGeneralThreshold`, `rmcSeq`, `rmcSeqS`, `rmcSeq_eq_rmcLooL_zero` |
| Theorem 1 (`\label{thm:noiseless}`, `main.tex:187–202`) | `rmc_general_threshold_convergence`, `rmc_general_threshold_convergence_of_goodEvent` |
| Remark 3 (`main.tex:218–219`) | `rmc_noiseless_convergence` |
| Lemma 1 (`\label{lem:L_infinity}`, `main.tex:318–325, 1319–1356`) | `linf_perturbation_bound` |
| Lemma 2 (`\label{lem:thresh}`, `main.tex:329–343, 1358–1371`) | `outlier_threshold_support_and_bound` |
| Theorem 2 (`\label{thm:induction}`, `main.tex:351–361`) | `rmc_loo_induction`, `rmc_loo_induction_of_goodEvent` |
| Section 4 Base Case (`main.tex:389–660`) | `rmc_induction_base_case` |
| Section 5 Induction Step (`main.tex:661–1107`) | `rmc_induction_step` |
| Lemma 3 (`\label{lem:S_op}`, `main.tex:1128–1140`) | `sparse_spectralNorm_le` |
| Lemma 4 (`\label{lem:init}`, `main.tex:1142–1148`) | `measureReal_clause1_compl_le` (via `Matrix.rectangular_matrix_bernstein_probReal_norm_le` in `PaperLib.Probability.Concentration.MatrixBernstein.Rectangular`) |
| Lemma 5 (`\label{lem:uniform}`, `main.tex:1150–1156`) | `measureReal_clause2_compl_le`, `RMCGoodEvent.lowRank_centeredObsOp_le` (via `Matrix.l2_opNorm_hadamard_le_sqrt_rank_mul_max_abs` in `PaperLib.Analysis.Matrix.FactorizationNormRank`) |
| Lemma 6 (`\label{lem:op}`, `main.tex:1159–1163`) | `Matrix.jordanWielandt_procrustes_spectralNorm_le` (`PaperLib.Analysis.Matrix.JordanWielandtProcrustes`) |
| Lemma 7 (`\label{lem:perturb_gt}`, `main.tex:1165–1172`) | `Matrix.jordanWielandt_diagonal_commutator_le` (`PaperLib.Analysis.Matrix.JordanWielandtProcrustes`) |
| Lemma 8 (`\label{lem:perturb_F}`, `main.tex:1180–1185`) | `Matrix.symmetric_procrustes_frobenius_le` (`PaperLib.Analysis.Matrix.JordanWielandtProcrustes`) |
| Lemma 9 (`\label{lem:perturb_S}`, `main.tex:1187–1216`) | `Matrix.symmetric_eigen_procrustes_commutator_frobenius_le`, `Matrix.symmetric_eigen_procrustes_commutator_spectralNorm_le` (`PaperLib.Analysis.Matrix.JordanWielandtProcrustes`) |
| Lemma 10 (`\label{lem:bernstein}`, `main.tex:1222–1232`) | `probReal_bernoulliSlice_sum_le`, `probReal_vec_bernstein_slice_le`, `probReal_mat_bernstein_slice_le` (via `Matrix.rectangular_matrix_bernstein_probReal_norm_le`) |
| Lemma 11 (`\label{lem:bound1}`, `main.tex:1234–1263`) | `row_centeredObs_outer_le`, `frobenius_centeredObs_outer_le` |
| Lemma 12 (`\label{lem:bound2}`, `main.tex:1267–1272`) | `inner_centeredObs_outer_le` |
| Lemma 13 (`\label{lem:P_Omega_AB}`, `main.tex:1276–1295`) | `frobenius_mask_outer_sq_le` |
| Lemma 14 (`\label{lem:general_threh}`, `main.tex:1297–1314`) | `generalThreshold_softThreshold`, `generalThreshold_scad` |
| Non-vacuity witness | `exists_rmc_nonvacuous_witness` |

## Module Structure

### New `PaperLib` Modules

- `PaperLib.Analysis.Matrix.FactorizationNormRank`: rank-based upper bound $\gamma_2(A) \le \sqrt{k}\,M$ via symmetric John's ellipsoid and Hadamard operator-norm corollary $\|A \odot B\| \le \sqrt{k}\,M\,\|B\|$.
- `PaperLib.Analysis.Matrix.JordanWielandtProcrustes`: Davis–Kahan eigenspace perturbation, orthogonal Procrustes polar alignment, eigenvalue commutator bounds, canonical top-$r$ SVD, and Jordan–Wielandt block-dilation perturbation theory.

### Paper Modules (`Papers/arxiv_2407_19446/`)

- `Papers/arxiv_2407_19446.lean`: top-level umbrella module re-exporting the full formalization.
- `Norms.lean`: entrywise $\ell_\infty$, Frobenius, row-$\ell_2$, and block-dilation matrix norm inequalities.
- `Observations.lean`: sampling mask projection $\mathcal{P}_\Omega$, centered operator $\mathcal{H}_\Omega$, and row/column leave-one-out operators $\mathcal{P}_\Omega^{(-i)}$ and $\mathcal{H}_\Omega^{(-i)}$.
- `Basic.lean`: general thresholding predicates `(P.1)`–`(P.3)`, soft-thresholding and SCAD verifications, `RMCProblem` (Assumptions 1 and 3), and Algorithm 1 / leave-one-out iterates.
- `Helpers.lean`: deterministic Appendix A.1 lemmas.
- `Perturbation.lean`: SVD orthogonal Procrustes polar factor and the entrywise $\ell_\infty$ perturbation bound.
- `Thresholding.lean`: outlier support and error bounds and spectral/row-$\ell_2$/Frobenius outlier perturbation estimates.
- `LOODecomposition.lean`: leave-one-out SVD factorizations, Procrustes residuals, the structural difference decomposition `\eqref{eq:decomposition}`, `RMCGoodEvent`, and `RMCInductionHyp`.
- `LOOBounds.lean`: deterministic consequences of `RMCGoodEvent` shared by Sections 4 and 5.
- `StepBounds.lean`: shared Step-1 $\ell_\infty$ and Step-2 row-$\ell_2$ perturbation bounds.
- `ProximityBounds.lean`: Frobenius proximity and eigenvalue commutator bounds for leave-one-out sequences.
- `BaseCase.lean`: Section 4 initialization and base case (`t = 1`).
- `StepThreeBounds.lean`: Section 5 Step-1 and Step-3 decomposition bounds (`B_1`, `B_3`, `B_4`).
- `InductionStep.lean`: Section 5 inductive step (`t → t + 1`).
- `Concentration.lean`: homogeneous Bernoulli product space (`Assumption 2`), Fubini leave-one-out decoupling, matrix/vector Bernstein bounds, and Remark 1 outlier sparsity concentration.
- `Main.lean`: Theorems 1–2, Remark 3 (noiseless SVP), and joint non-vacuity witness.

## Formalization Notes

None.
