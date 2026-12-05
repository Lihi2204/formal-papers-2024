# Partial Reciprocity-Based Precoding Matrix Prediction in FDD Massive MIMO with Mobility (`arXiv:2410.04475v1`)

Lean 4 formalization of the mathematical definitions, algorithms, theorems, error bounds, complexity
analyses, and appendices of Ziao Qin and Haifan Yin, *Partial reciprocity-based precoding matrix
prediction in FDD massive MIMO with mobility* (`arXiv:2410.04475v1`), compiled from
`bare_jrnl.tex` (paired with `bare_jrnl.bbl`, `defs.tex`, and
`flowchart_eng_short.pdf`).

## Source & Attribution

- **Title**: *Partial reciprocity-based precoding matrix prediction in FDD massive MIMO with mobility*
- **Author(s)**: Ziao Qin, Haifan Yin
- **Copyright**: Copyright © 2024 Ziao Qin, Haifan Yin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04475 (`arXiv:2410.04475v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modeling Notes

- **Unconditional multipath exponential-weight convergence (`Theorem 1`)**: In the source text
  (`bare_jrnl.tex:496, 541-547, 773`), the complex exponential model for channel weights cites the
  preprint `arXiv:2308.12619` (`\cite{qin2023eigenvector}`). Rather than assuming an external
  preprint hypothesis, `WidebandPrediction.lean` formalizes both the general convergent filter
  statement (`tendsto_truncatedDftChannel_eigenvector_exponentialWeight_zero`) and unconditional
  proofs for the paper's 3GPP multipath channel model (`multipathChannel`) with distinct
  angle-delay pairs and simple positive limiting Gram eigenvalue
  (`tendsto_channelGramMatrix_multipathChannel`,
  `tendsto_channelGramMatrix_multipathChannel_timeDependent`,
  `tendsto_multipath_eigenvector_exponentialWeight`, and
  `tendsto_truncated_multipath_eigenvector_exponentialWeight`).
- **Constructive Prony–Hankel–Vandermonde weight recovery and end-to-end EGVP-PRCGM prediction**:
  `PronyInterpolation.lean` establishes Moore–Penrose Hankel recovery of the Prony polynomial and
  Doppler roots (`prony_hankel_recovery_of_periodic_samples`), Vandermonde inverse recovery of
  complex channel weights (`prony_vandermonde_amplitude_recovery`,
  `prony_full_recovery_interpolates`), and `N_svd ≥ 2 * L` sample-subframe uniqueness
  (`scaledExponentialWeight_unique_of_periodic_samples`,
  `reconstructed_eigenvector_unique_of_sampleSubframes`), while `GramPrediction.lean` wires
  wideband-to-Gram eigenspace equivalence, normalization, phase alignment, Moore–Penrose weight
  calibration, and Prony interpolation into `egvpPrcgm_interpolated_eigenvector_unique`.
- **Figures and simulations**: The algorithmic architecture diagram (`flowchart_eng_short.pdf`) is
  captured by the end-to-end EGVP-PRWCM and EGVP-PRCGM prediction theorems
  (`egvpPrcgm_interpolated_eigenvector_unique`), and the Section IV-B Table I configurations are
  verified in `tableOne_strict_complexity_hierarchy`,
  `tableOne_strict_complexity_hierarchy_eight_one`, and
  `tableOne_multiUe_strict_complexity_hierarchy`. Empirical Monte Carlo simulation curves
  (`Figure1_speed.pdf`, `Figure2_cycle.pdf`, `Figure3_noise.pdf`) lie outside deductive theorem
  scope.

## Formalization Notes

Four minor mathematical and typographical discrepancies in the compiled preprint
`bare_jrnl.tex` (`arXiv:2410.04475v1`) are resolved with
constructive counterexamples (and universal/zero-eigenvalue disproofs of the unguarded literal
claims) in `Papers/arxiv_2410_04475/Counterexamples.lean` alongside sharp Case-1 repaired theorems
across `WidebandPrediction.lean`, `GramPrediction.lean`, and `ComplexityAnalysis.lean` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All downstream results remain
formalized in full:

1. **Multi-antenna correlated error bound in Theorem 1 (`bare_jrnl.tex:546, 795, 813-815`, `arXiv:2410.04475v1`)**:
   Theorem 1 and Appendix A state the
   normalized mean square prediction error bound
   `𝔼{‖u_r^d(t) - \tilde{u}_r^d(t)‖_2^2 / ‖u_r^d(t)‖_2^2}_{N_L} ≤ 1 - η`, treating
   `‖∑_{j=1}^{N_r} λ_{r,j}^d(t) \hat{h}_j^d(t)‖_2^2` as a diagonal sum (with minor index typos
   `∑_{r=1}^{N_r}` and `\tilde{h}_r^d + \hat{h}_r^d` at `bare_jrnl.tex:769, 776, 795, 814`).
   The literal `1 - η` bound holds for `N_r = 1` or pairwise orthogonal antenna channels
   (`Papers.arxiv_2410_04475.normalizedSqError_le_one_sub_eta_fin_one`,
   `Papers.arxiv_2410_04475.empiricalMean_normalizedSqError_le_one_sub_eta_fin_one`,
   `Papers.arxiv_2410_04475.normalizedSqError_le_one_sub_eta_of_orthogonal`). For general
   correlated receive antennas (`N_r ≥ 2`), cross-antenna inner products can cause the normalized
   squared error to exceed `1 - η`, as witnessed by
   `Papers.arxiv_2410_04475.theorem1_correlated_counterexample` (`N_r = 2`, `twoDimDftBasis 2 2`,
   `η = 4 / 5`, `χ = 2`, `tr S = 10`, error `1 > 1 / 5`) and universally refuted in
   `Papers.arxiv_2410_04475.not_forall_normalizedSqError_le_one_sub_eta`. Using Cauchy–Schwarz and
   `‖u‖^2 = χ ‖λ‖^2`, the general sharp bound is `(Re(tr S) / χ) * (1 - η)`, formalized in
   `Papers.arxiv_2410_04475.normalizedSqError_le_trace_div_eigenvalue_mul_one_sub_eta` and
   `Papers.arxiv_2410_04475.empiricalMean_normalizedSqError_le_mul_one_sub_eta` (attained with
   equality `(10 / 2) * (1 - 4 / 5) = 1` in `theorem1_correlated_counterexample`).

2. **Simple nonzero eigenvalue hypothesis in Theorem 2 (`bare_jrnl.tex:604-606, 833`, `arXiv:2410.04475v1`)**:
   Theorem 2 and Appendix B state unconditionally that `\tilde{u}_{r,g}^d(t)`
   and `\tilde{u}_r^d(t)` satisfy `\tilde{u}_{r,g}^d(t) = δ_r(t) \tilde{u}_r^d(t)`. For `χ = 0` or
   repeated nonzero eigenvalues (`dim eigenspace > 1`), independent EVDs can select non-collinear
   eigenvectors in the same eigenspace, witnessed by
   `Papers.arxiv_2410_04475.theorem2_repeated_eigenvalue_counterexample` (`χ = 1`, multiplicity
   `2`) and `Papers.arxiv_2410_04475.theorem2_zero_eigenvalue_counterexample` (`χ = 0`). The
   sharp statement `Papers.arxiv_2410_04475.existsUnique_gramEigenvectorSample_eq_smul` (and
   `existsUnique_gramEigenvectorSample_eq_smul_of_finrank_gram`) adds the explicit assumptions
   `χ ≠ 0` and `Module.finrank ℂ (eigenspace ... χ) = 1`, with `‖δ‖ = √χ` for unit eigenvectors in
   `Papers.arxiv_2410_04475.norm_gramScalarFactor_of_unit_eigenvectors`.

3. **Matrix multiplication order in calibrated weight Eq. (17) (`bare_jrnl.tex:631-635`, `arXiv:2410.04475v1`)**:
   Eq.  writes `\overline{Λ}^d(t) = \overline{U}_g^d(t) \tilde{H}^d(t)^†`
   (with a subscript typo `2,h` for `2,g`). Because `\overline{U}_g^d(t)` is `(N_f N_t) × N_r` and
   `\tilde{H}^d(t)^†` is `N_r × (N_f N_t)`, the printed factor order does not have shape
   `N_r × N_r` and fails to invert `U = H Λ` even for square invertible `2 × 2` matrices
   (`Papers.arxiv_2410_04475.calibration_factor_order_counterexample`). The left-multiplying
   Moore–Penrose order `\tilde{H}^d(t)^† \overline{U}_g^d(t)` is formalized via
   `calibratedChannelWeight` and `calibratedWeightMatrix`
   (`Papers.arxiv_2410_04475.channelMatrix_mul_calibratedWeightMatrix_eq`,
   `Papers.arxiv_2410_04475.calibratedChannelWeight_eq_canonicalChannelWeight`,
   `Papers.arxiv_2410_04475.calibratedChannelWeight_unitPhaseAlign_normalizedGramSample`),
   requiring no full-column-rank assumption.

4. **Strict positivity boundary at `(T_svd, N_svd) = (2, 2)` (`bare_jrnl.tex:653`, `arXiv:2410.04475v1`)**:
   Section IV-A states that `(N_f^3 N_t^3)(N_svd T_svd - N_svd - 2)` is always strictly positive
   for `T_svd, N_svd ≥ 2`, whereas at `(T_svd, N_svd) = (2, 2)` the factor vanishes
   (`Papers.arxiv_2410_04475.complexity_boundary_two_two_counterexample` and
   `Papers.arxiv_2410_04475.fullTimeSvdComplexity_eq_egvpPrwcmComplexity_two_two`). Nonnegativity
   holds for all `T_svd, N_svd ≥ 2` (`egvpPrwcmComplexity_le_fullTimeSvdComplexity`), and for
   `N_f, N_t > 0` strict positivity holds iff `3 ≤ T_svd ∨ 3 ≤ N_svd`
   (`egvpPrwcmComplexity_lt_fullTimeSvdComplexity_iff`).

## Module Map

All declarations reside strictly in `namespace Papers.arxiv_2410_04475`:

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| [Papers/arxiv_2410_04475.lean](Papers/arxiv_2410_04475/) | Umbrella | Re-exports all eight paper modules |
| [ChannelEstimation.lean](Papers/arxiv_2410_04475/ChannelEstimation.lean) | Section II | 1D/2D/3D steering vectors, asymptotic orthogonality, 2D Kronecker DFT basis, JADD support selection & existence, FDD partial reciprocity |
| [PrecodingCarriers.lean](Papers/arxiv_2410_04475/PrecodingCarriers.lean) | Section III | `channelMatrix`, `widebandMatrix`, `channelGramMatrix`, matrix EVD equivalences, canonical weights, complex exponential weights, subframe predicates, phase alignment |
| [WidebandPrediction.lean](Papers/arxiv_2410_04475/WidebandPrediction.lean) | Section III-A, App. A | EGVP-PRWCM asymptotic convergence (`Theorem 1`), JADD-truncated multipath convergence, orthogonal/single-antenna `1 - η` and general `(tr S / χ)(1 - η)` error bounds |
| [PronyInterpolation.lean](Papers/arxiv_2410_04475/PronyInterpolation.lean) | Section III-A | Vandermonde uniqueness, constructive two-step Prony–Hankel polynomial and Vandermonde amplitude recovery (`N_svd ≥ 2 * L`), interpolated subframe uniqueness |
| [GramPrediction.lean](Papers/arxiv_2410_04475/GramPrediction.lean) | Section III-B, App. B | EGVP-PRCGM support-intersection Gram matrix, eigenspace isomorphism (`Theorem 2`), unit-phase alignment, Moore–Penrose weight calibration, end-to-end interpolated eigenvector uniqueness, EZF spectral efficiency phase invariance |
| [ComplexityAnalysis.lean](Papers/arxiv_2410_04475/ComplexityAnalysis.lean) | Section IV-A, Table I | Complexity order bounds, `(2, 2)` boundary vs. strict dominance, compression-ratio bounds, 5G regime margin, multi-UE scaling, Table I hierarchies |
| [Counterexamples.lean](Papers/arxiv_2410_04475/Counterexamples.lean) | Discrepancies | Constructive `twoDimDftBasis 2 2` counterexamples and universal/zero-eigenvalue disproofs for all four formalization notes |
| [NonVacuityWitnesses.lean](Papers/arxiv_2410_04475/NonVacuityWitnesses.lean) | Non-Vacuity | Joint intended-domain witnesses (`intended_domain_joint_witness`, `intended_domain_egvpPrcgm_witness`), partial reciprocity, interpolated subframe, Prony recovery, and EZF spectral efficiency witnesses |

## Shared Upstream Foundations

- `PaperLib.LinearAlgebra.Matrix.Spark`: normalized DFT matrix and unitarity (`Matrix.dftMatrix`,
  `Matrix.dftMatrix_conjTranspose_mul_self`).
- `PaperLib.NumericalAnalysis.Prony.Basic`: Prony moments, Prony polynomials, Hankel matrices,
  and Moore–Penrose Hankel recovery (`NumericalAnalysis.neg_pinv_hankelMatrix_mulVec_pronyMoment`,
  `NumericalAnalysis.vandermonde_transpose_mulVec_weights`).
- `TauCeti.Analysis.Matrix.EuclideanLin`: `Matrix.toEuclideanLin`, `Matrix.toEuclideanCLM`, and
  `Matrix.UnitaryGroup.toLinearIsometryEquiv`.
- `TauCeti.Analysis.InnerProductSpace.MoorePenrose`: `LinearMap.moorePenroseInverse` and
  Moore–Penrose identities used for rank-free weight calibration.
- `TauCeti.LinearAlgebra.Eigenspace.Comp`: `Module.End.eigenspaceCompEquiv` for the
  wideband-to-Gram eigenspace equivalence.
- `Mathlib`: Kronecker products (`⊗ₖ`), Gram matrices (`Matrix.gram`), Hermitian spectral theory,
  Vandermonde matrices, and Bochner integration.
