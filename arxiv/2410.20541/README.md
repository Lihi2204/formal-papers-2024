# Data-driven Analysis of T-Product-based Dynamical Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Data-driven Analysis of T-Product-based Dynamical Systems** (`arXiv:2410.20541v1`) by Xin Mao, Anqi Dong, Ziqin He, Yidan Mei, and Can Chen.

## Formalization Notes

The notes below record four minor mathematical omissions in `manuscript.tex` (`arXiv:2410.20541v1`), together with the sharp amended statements formalized in Lean 4 and constructive counterexamples verified in [`Papers/arxiv_2410_20541/Witnesses.lean`](Papers/arxiv_2410_20541/Witnesses.lean).

### 1. Omitted Data-Consistency Hypothesis in Propositions 1–3 and Corollaries 1–6

- **Compiled location**: Section 3.1 (`\label{prop:si}`, lines 221–255), Section 3.2 (`\label{prop:stability}`, lines 274–322), and Section 3.3 (`\label{prop:info_control}`, lines 361–390).
- **Issue**: All propositions and corollaries in Section 3 state equivalences of the form *"the data $(\mathscr{X}_0, \mathscr{X}_1)$ (or $(\mathscr{U}_0, \mathscr{X}_0, \mathscr{X}_1)$) are informative for [property] if and only if [rank/spectral condition]"* without explicitly stating the standing hypothesis that the observed data are consistent with at least one system ($\exists \mathscr{A},\ \mathscr{X}_1 = \mathscr{A} \star \mathscr{X}_0$, or $\exists (\mathscr{A}, \mathscr{B}),\ \mathscr{X}_1 = \mathscr{A} \star \mathscr{X}_0 + \mathscr{B} \star \mathscr{U}_0$). When the data are inconsistent, the set of consistent systems is empty, so universal quantification over consistent systems (`IsInformativeForStability`, `IsInformativeForControllability`, `IsInformativeForStabilizability`) holds vacuously even when the rank conditions fail.
- **Repair & Counterexample**: In the Lean formalization (`proposition_1_systemIdentification`, `proposition_2_stability`, `proposition_3_controllability`, `proposition_stabilizability`, and Corollaries 1–6), `IsDataConsistentAutonomous X₀ X₁` or `IsDataConsistentControlled U₀ X₀ X₁` is included explicitly as a hypothesis. Theorem `erratum_missing_data_consistency_counterexample` in [`Witnesses.lean`](Papers/arxiv_2410_20541/Witnesses.lean) exhibits $\mathscr{X}_0 = 0, \mathscr{X}_1 = \mathscr{I}_1 \in \mathbb{R}^{1 \times 1 \times 1}$, which satisfies `IsInformativeForStability X₀ X₁` vacuously while $(\texttt{bcirc}(\mathscr{X}_0)).\mathrm{rank} = 0 \neq 1$.

### 2. Dimension Condition $n \le lh$ and All-Entry Nonvanishing in Corollaries 1, 3, 5, and 6

- **Compiled location**: Section 3.1 (`\label{coro:sisvd}`, lines 237–239), Section 3.2 (`\label{coro:stability1}`, lines 294–298), and Section 3.3 (`\label{coro:con1}`, lines 377–380).
- **Issue**: The statements assert that the full-row-rank condition $(\texttt{bcirc}(\mathscr{X}_0)).\mathrm{rank} = nr$ (or $(\texttt{bcirc}(\mathscr{X}_1 - \lambda \mathscr{X}_0)).\mathrm{rank} = nr$) is equivalent to *"the singular tuples ... in the Fourier domain contain non-zero entries."* Literally, a tuple $(s_1, \dots, s_r)$ *contains* a non-zero entry as soon as at least one $s_k \neq 0$, whereas full row rank $nr$ requires both $n \le lh$ and that **all** $nr$ singular values across the first $n$ singular tuples of all $r$ Fourier slices are nonzero.
- **Repair & Counterexample**: Corollaries 1, 3, 5, and 6 (`corollary_1_systemIdentification_svd`, `corollary_3_stability_svd`, `corollary_5_controllability_svd`, `corollary_6_stabilizability_svd`) require `n ≤ lh` and `∀ j : Fin n, ∀ k : Fin r, ... ≠ 0`. Theorem `erratum_partial_nonzero_singular_tuple_counterexample` in [`Witnesses.lean`](Papers/arxiv_2410_20541/Witnesses.lean) exhibits $\mathscr{X}_0 = \mathrm{diag}(1, 0) \in \mathbb{R}^{2 \times 2 \times 1}$, $\mathscr{X}_1 = 0$, whose Fourier singular tuple has `fourierSingularValue X₀ 0 0 = 1 ≠ 0` yet is not informative for system identification.

### 3. Strict Open-Unit-Disk Inequality $|\mu| < 1$ in Proposition 2 and Corollary 3

- **Compiled location**: Section 3.2, line 264 vs. Proposition 2 (`\label{prop:stability}`, line 278) and Corollary 3 (`\label{coro:stability1}`, line 298).
- **Issue**: Line 264 defines stability of $\mathscr{A}$ as its eigenvalues lying within the unit circle ($|\mu| < 1$, discrete-time Schur stability), matching van Waarde et al. [van2020data]. However, Proposition 2(ii) (line 278) and Corollary 3(ii) (line 298) inadvertently state *"its eigenvalues are less than or equal to one"* ($|\mu| \le 1$, marginal stability).
- **Repair & Counterexample**: `IsStableTPDS` (`Matrix.IsSchurStable (bcirc A)`), `proposition_2_stability`, `corollary_3_stability_svd`, `corollary_3_stability_tEigenDecomp`, and `corollary_4_stability_fourierSlices` use the strict open-unit-disk condition `‖μ‖ < 1`. Theorem `erratum_marginal_stability_counterexample` in [`Witnesses.lean`](Papers/arxiv_2410_20541/Witnesses.lean) exhibits $\mathscr{X}_0 = \mathscr{X}_1 = \mathscr{I}_1 \in \mathbb{R}^{1 \times 1 \times 1}$, where $\mathscr{X}_1 \star \mathscr{X}_0^\dagger = \mathscr{I}_1$ has eigenvalue $1$ satisfying $|1| \le 1$ (`IsMarginalStableTPDS`) but is not Schur stable.

### 4. Omitted Input Data $\mathscr{U}_0$ and Spectral Locus $|\lambda| \ge 1$ in Corollary 6

- **Compiled location**: Section 3.3, Corollary 6 (`\label{coro:con2}`, lines 383–390).
- **Issue**: Line 384 writes *"The data $(\mathscr{X}_0, \mathscr{X}_1)$ are informative for stabilizability if and only if the sum of the ranks of the block diagonal matrices of $\mathcal{F}\{\texttt{bcirc}(\mathscr{X}_1 - \lambda \mathscr{X}_0)\}$ is equal to $nr$ for any $\lambda \in \mathbb{C}$,"* omitting the input data tensor $\mathscr{U}_0$ from the data triple $(\mathscr{U}_0, \mathscr{X}_0, \mathscr{X}_1)$ (which appears in `IsDataConsistentControlled U₀ X₀ X₁` and `IsInformativeForStabilizability U₀ X₀ X₁`) and omitting the restriction $|\lambda| \ge 1$ (which is noted separately in prose on line 389). Without $|\lambda| \ge 1$, the condition collapses to controllability rather than stabilizability.
- **Repair & Counterexample**: `corollary_6_stabilizability_fourierSlices` and `corollary_6_stabilizability_svd` state the equivalence for `(U₀, X₀, X₁)` under `IsDataConsistentControlled U₀ X₀ X₁` and quantify over `∀ lam : ℂ, 1 ≤ ‖lam‖ → ...`. Theorem `erratum_coro_con2_missing_unit_circle_bound_counterexample` in [`Witnesses.lean`](Papers/arxiv_2410_20541/Witnesses.lean) exhibits $\mathscr{U}_0 = 0, \mathscr{X}_0 = \mathscr{I}_1, \mathscr{X}_1 = \tfrac{1}{2}\mathscr{I}_1 \in \mathbb{R}^{1 \times 1 \times 1}$, which is informative for stabilizability (`IsInformativeForStabilizability U₀ X₀ X₁`) yet has Fourier slice rank $0 \neq 1$ at $\lambda = \tfrac{1}{2}$.

## Source & Attribution

- **Title**: *Data-driven Analysis of T-Product-based Dynamical Systems*
- **Author(s)**: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei, Can Chen
- **Copyright**: Copyright © 2024 Xin Mao, Anqi Dong, Ziqin He, Yidan Mei, Can Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20541 (`arXiv:2410.20541v1`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper develops data informativity criteria (in the sense of Willems' fundamental lemma and van Waarde et al.) for discrete-time third-order T-product-based dynamical systems (TPDSs):
- **Autonomous TPDSs**: $\mathscr{X}(t+1) = \mathscr{A} \star \mathscr{X}(t)$ with $\mathscr{A} \in \mathbb{R}^{n \times n \times r}$ and $\mathscr{X}(t) \in \mathbb{R}^{n \times h \times r}$,
- **Controlled TPDSs**: $\mathscr{X}(t+1) = \mathscr{A} \star \mathscr{X}(t) + \mathscr{B} \star \mathscr{U}(t)$ with $\mathscr{B} \in \mathbb{R}^{n \times m \times r}$ and $\mathscr{U}(t) \in \mathbb{R}^{m \times h \times r}$.

Rather than flattening third-order data into large $nr \times nr$ block-circulant matrices (`bcirc`), the paper characterizes data informativity for **system identification**, **Schur stability**, **controllability**, and **stabilizability** in terms of the $r$ decoupled $n \times lh$ frontal slices in the mode-3 discrete Fourier domain and their T-SVD singular tuples and T-eigenvalue eigentuples.

## Module Map

All declarations live in `namespace Papers.arxiv_2410_20541` and are re-exported by `Papers/arxiv_2410_20541.lean`:

- [`Papers/arxiv_2410_20541/Defs.lean`](Papers/arxiv_2410_20541/Defs.lean): Block-circulant and unfolding operators (`bcirc`, `unfold`, `fold`, `foldBcirc`, `concatMode2`), T-inverses (`IsLeftTInverse`, `IsRightTInverse`, `IsTInverse`), T-eigenvalue decomposition (`TEigenDecomp`), Fourier slices and singular tuples (`fourierComplexSlice`, `fourierSlice`, `fourierComplexSingularValue`, `fourierSingularValue`), TPDS trajectories and system properties (`IsAutonomousTPDSTrajectory`, `IsControlledTPDSTrajectory`, `IsStableTPDS`, `IsMarginalStableTPDS`, `IsControllableTPDS`, `IsStabilizableTPDS`), and data consistency / data informativity predicates (`IsDataConsistentAutonomous`, `IsDataConsistentControlled`, `IsInformativeForSystemIdentification`, `IsInformativeForStability`, `IsInformativeForControllability`, `IsInformativeForStabilizability`).
- [`Papers/arxiv_2410_20541/BlockCirculantAlgebra.lean`](Papers/arxiv_2410_20541/BlockCirculantAlgebra.lean): Fundamental T-product and `bcirc` identities (`tProd_eq_fold_bcirc_mul_unfold`, `unfold_tProd`, `bcirc_tProd`, `tProd_assoc`, `tProd_tEye`, `tEye_tProd`, `bcirc_tEye`, `bcirc_tTranspose`, `bcirc_injective`), T-inverse equivalences, and right T-inverse existence/non-existence from `(bcirc X₀).rank` (`exists_isRightTInverse_of_rank_bcirc_eq`, `not_exists_isRightTInverse_of_rank_bcirc_lt`).
- [`Papers/arxiv_2410_20541/FourierSpectrum.lean`](Papers/arxiv_2410_20541/FourierSpectrum.lean): Discrete Fourier block-diagonalization (`inv_blockCirculantDFT_mul_bcirc_mul_blockCirculantDFT`), slice rank additivity (`rank_bcirc_complex_eq_sum_rank_fourierComplexSlice`, `rank_bcirc_eq_sum_rank_fourierSlice`), Fourier singular-value rank equivalence (`rank_bcirc_complex_eq_mul_iff_forall_fourierComplexSingularValue_ne_zero`, `rank_bcirc_eq_mul_iff_forall_fourierSingularValue_ne_zero`, `rank_bcirc_eq_mul_iff_realTSVD`), spectral decomposition across Fourier slices (`charpoly_bcirc_map_ofReal`, `mem_spectrum_bcirc_iff_exists_fourierSlice`, `isStableTPDS_iff_forall_fourier_eigenvalue_norm_lt_one`, `mem_spectrum_bcirc_iff_exists_tEigenDecomp`), and Fourier-domain Hermitian-symmetric tensor synthesis (`exists_real_tensor_fourierSlice_pair`).
- [`Papers/arxiv_2410_20541/SystemIdAndStability.lean`](Papers/arxiv_2410_20541/SystemIdAndStability.lean): Formalization of Section 3.1 (System Identification) and Section 3.2 (Stability): `proposition_1_systemIdentification`, `isInformativeForSystemIdentification_iff_exists_isRightTInverse`, `corollary_1_systemIdentification_svd`, `corollary_1_systemIdentification_realTSVD`, `corollary_2_systemIdentification_fourierRank`, `proposition_2_stability`, `corollary_3_stability_svd`, `corollary_3_stability_tEigenDecomp`, and `corollary_4_stability_fourierSlices`.
- [`Papers/arxiv_2410_20541/ControllabilityBridge.lean`](Papers/arxiv_2410_20541/ControllabilityBridge.lean): Equivalence between Kalman controllability of `(bcirc A, bcirc B)` and finite-time tensor trajectory steering (`isControllableTPDS_iff_forall_exists_trajectory`), Fourier linearity (`fourierSlice_add_tProd`), transpose block-DFT conjugation (`transpose_blockCirculantDFT_mul_transpose_bcirc`), and equivalence between third-order state-feedback stabilizability `∃ K, IsStableTPDS (A + B ⋆ K)` and `Matrix.IsStabilizable (bcirc A) (bcirc B)` (`isStabilizableTPDS_iff_isStabilizable_bcirc`).
- [`Papers/arxiv_2410_20541/ControllabilityStabilizability.lean`](Papers/arxiv_2410_20541/ControllabilityStabilizability.lean): Formalization of Section 3.3 (Controllability & Stabilizability): `proposition_3_controllability`, `corollary_5_controllability_fourierSlices`, `corollary_5_controllability_svd`, `proposition_stabilizability`, `corollary_6_stabilizability_fourierSlices`, and `corollary_6_stabilizability_svd`.
- [`Papers/arxiv_2410_20541/Witnesses.lean`](Papers/arxiv_2410_20541/Witnesses.lean): Non-degenerate `r = 2` joint non-vacuity witnesses (`autonomous_r2_joint_nonvacuity`, `controlled_r2_joint_nonvacuity`) and constructive genuine-carrier counterexamples for every item in `## Formalization Notes`.

## Source Correspondence

| Source Reference (`manuscript.tex`, `arXiv:2410.20541v1`) | Lean Declaration(s) |
| --- | --- |
| Section 2, Definition 1 (T-product, `bcirc`, `unfold`, `fold`) | `bcirc`, `unfold`, `fold`, `tProd_eq_fold_bcirc_mul_unfold` |
| Section 2, T-identity, T-transpose, T-inverse, T-orthogonal | `tEye`, `tTranspose`, `IsLeftTInverse`, `IsRightTInverse`, `IsTInverse`, `isOrthogonalTensor_iff_bcirc` |
| Section 2, Definition 2 (T-eigenvalue decomposition) | `TEigenDecomp`, `mem_spectrum_bcirc_iff_exists_tEigenDecomp` |
| Section 2, Definition 3 (T-SVD & Fourier singular tuples) | `RealTSVD`, `fourierSingularValue`, `rank_bcirc_eq_mul_iff_realTSVD` |
| Section 3, Eq. `\eqref{eq:tpds}` & mode-2 data concatenation | `IsAutonomousTPDSTrajectory`, `concatMode2`, `unfold_tProd`, `bcirc_tProd` |
| Section 3.1, Definition 4 (System identification) | `IsDataConsistentAutonomous`, `IsInformativeForSystemIdentification` |
| Section 3.1, Proposition 1 | `proposition_1_systemIdentification`, `isInformativeForSystemIdentification_iff_exists_isRightTInverse` |
| Section 3.1, Corollary 1 | `corollary_1_systemIdentification_svd`, `corollary_1_systemIdentification_realTSVD` |
| Section 3.1, Corollary 2 | `corollary_2_systemIdentification_fourierRank` |
| Section 3.2, Definition 5 (Stability) | `IsStableTPDS`, `IsInformativeForStability` |
| Section 3.2, Proposition 2 | `proposition_2_stability` |
| Section 3.2, Corollary 3 | `corollary_3_stability_svd`, `corollary_3_stability_tEigenDecomp` |
| Section 3.2, Corollary 4 | `corollary_4_stability_fourierSlices` |
| Section 3.3, Eq. `\eqref{eq:tpdsc}` (Controllability & stabilizability) | `IsControlledTPDSTrajectory`, `IsControllableTPDS`, `isControllableTPDS_iff_forall_exists_trajectory`, `IsStabilizableTPDS`, `isStabilizableTPDS_iff_isStabilizable_bcirc` |
| Section 3.3, Definitions 6–7 | `IsDataConsistentControlled`, `IsInformativeForControllability`, `IsInformativeForStabilizability` |
| Section 3.3, Proposition 3 | `proposition_3_controllability` |
| Section 3.3, Corollary 5 | `corollary_5_controllability_fourierSlices`, `corollary_5_controllability_svd` |
| Section 3.3, Stabilizability rank characterization & Corollary 6 | `proposition_stabilizability`, `corollary_6_stabilizability_fourierSlices`, `corollary_6_stabilizability_svd` |

Section 4 (`Numerical Examples`, lines 393–451 of `manuscript.tex`, together with runtime figures `test1.png`–`test3.png`) presents MATLAB CPU timing benchmarks comparing the runtime scaling of the Fourier-slice criteria in Corollaries 2, 4, and 6 against direct block-circulant matrix computations; those empirical runtime benchmarks contain no additional mathematical theorems beyond Sections 2–3.
