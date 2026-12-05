# Estimating QSVT Angles for Matrix Inversion with Large Condition Numbers (`arXiv:2408.15453`)

Lean 4 formalization of the mathematical definitions, QSVT/QSP theory, Chebyshev quadrature,
metaparameter angle-estimation algorithm guarantees, matrix-inversion error bounds, and analytical
test-case derivations from I. Novikau and I. Joseph, *"Estimating QSVT angles for matrix inversion
with large condition numbers"* (`arXiv:2408.15453`), proved under standard Lean axioms with zero
`sorry` and no megatheorem axioms.

## Source & Attribution

- **Title**: *Estimating QSVT angles for matrix inversion with large condition numbers*
- **Author(s)**: I. Novikau, I. Joseph
- **Copyright**: Copyright © 2024 I. Novikau, I. Joseph (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.15453 (`arXiv:2408.15453`); DOI: https://doi.org/10.1016/j.jcp.2025.113767
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source paper is an applied computational-physics paper without formal `\begin{theorem}`
environments; its content consists of mathematical derivations across Sections 2–4 (Eqs. (1)–(38)
and Table 1) paired with numerical experiments and plots (Figs. 2–6).

- **Formalized under standard Lean axioms**: All mathematical definitions, SVD and condition-number
  identities, regularized inverse analysis (`ℱ(s)`), discrete Chebyshev quadrature orthogonality
  and parity, `SU(2)` QSP polynomial structure and phase-angle bijections, the full `N × N`
  odd-degree QSVT circuit equivalence theorem, convexity/symmetry/complexity guarantees of the
  Stage I/II angle-estimation algorithm, operator-norm and output-state matrix-inversion error
  bounds, exact spectral analyses of the test matrices `A_ℱ` and `A_sin`, the 1D stationary EM
  wave Helmholtz reduction and closed-form uniform-medium plane-wave solution, non-degenerate
  joint-hypothesis witnesses, and the formalization-note counterexamples below.
- **Not formalized (empirical numerical observations)**: The paper's numerical simulation plots
  (Figs. 2–6), trained numerical metaparameter values at `κ_ref = 650`, wall-clock timing
  benchmarks, and the empirically observed `ε_appr ≈ 10⁻⁵` approximation accuracy for
  `κ_0 ≤ 10⁶` (Sec. 4.1–4.3) are experimental measurements rather than mathematical theorems in the
  source paper and are not asserted as theorems here.

## Upstream Libraries Reused

All paper-specific declarations live inside `namespace Papers.arxiv_2408_15453` and reuse
canonical upstream carriers and theorems from:

- `PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic`: `Matrix.OrderedSVD.singVal`,
  `Matrix.OrderedSVD.spectralOpNorm`, `Matrix.OrderedSVD.exists_svd_factorization`,
  `Matrix.OrderedSVD.rectDiag`, `Matrix.OrderedSVD.singVal_rectDiag`,
  `Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm`,
  `Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul`.
- `TauCeti.Analysis.Normed.Ring.StableSequence`: `TauCeti.conditionNumber`,
  `TauCeti.conditionNumber_def` (bridged via `matrixConditionNumber_eq_tauCeti`).
- `CslibFrontier.Foundations.Quantum.Pauli`: `Cslib.Quantum.pauliZ`, `Cslib.Quantum.pauliZ_apply`
  (used directly to define the `Z`-rotation `zRot` and verify `zRot_eq_exp`).
- `Mathlib`: `Polynomial.Chebyshev.T`, `Polynomial.Chebyshev.U`, `Matrix.unitaryGroup`,
  `Matrix.specialUnitaryGroup`, `Matrix.instL2OpNormedRing`, `Matrix.l2_opNorm_diagonal`,
  `Matrix.exp_diagonal`, `Real.strictMonoOn_sin`, `Real.exp_one_lt_d9`, `Real.exp_one_gt_d9`,
  `ConvexOn`, and `HasDerivAt`.

## Module Overview and Source Mapping

| Module | Source Coverage (`main.tex`) | Key Public Declarations (`Papers.arxiv_2408_15453.*`) |
| :--- | :--- | :--- |
| `Defs.lean` | Sec. 2–4, Eqs. (1)–(38), Table 1 | `qsvtTransform`, `minSingVal`, `matrixConditionNumber`, `invDomain`, `regInv`, `normalizedTarget`, `zRot`, `qspSignal`, `qspUnitary`, `qspPoly`, `phiToAlpha`, `alphaToPhi`, `phiToTheta`, `thetaToPhi`, `thetaToAlpha`, `IsSymmetricAngles`, `chebyshevRoot`, `qspLoss`, `IsBlockEncoding`, `qsvtOddCircuit`, `chebyshevSeries`, `chebyshevFourierCoeff`, `estNumAngles`, `maxAbsAngle`, `amplSeries`, `amplLoss`, `normalizeAngles`, `numPosAngles`, `numNegAngles`, `envGrid`, `envApprox`, `envLoss`, `QSVTMetaParams`, `reconstructNormEnvelope`, `estimateTheta`, `estimatePhi`, `estimateAlpha`, `stageIIOpCount`, `testMatrixF`, `sinGrid`, `testMatrixSin`, `dielectricPermittivity`, `IsStationaryEMWave` |
| `RegInv.lean` | Sec. 2.1, Eqs. (7)–(8), L251–263 | `regInv_neg`, `tendsto_regInv_zero`, `continuous_regInv`, `abs_regInv_le`, `regInv_rel_err_eq`, `regInv_rel_err_le`, `regInv_abs_err_le`, `normalizedTarget_err_le`, `strictAntiOn_regInv`, `regInv_endpoint_rel_err_gt_ten_pow_neg_12`, `regInvParam_rel_err_lt_ten_pow_neg_12_of_six` |
| `Chebyshev.lean` | Sec. 2.2, Eqs. (12)–(13), L292–307 | `chebyshevFourierCoeff_T_eval`, `chebyshevFourierCoeff_T_boundary_doubling`, `chebyshevFourierCoeff_exact`, `chebyshevFourierCoeff_im_eq_zero`, `chebyshevFourierCoeff_even_eq_zero_of_odd`, `chebyshevFourierCoeff_even_regInv_eq_zero`, `chebyshevSeries_odd_of_even_zero` |
| `QSP.lean` | Sec. 2.1–2.2, Eqs. (1)–(2), (5)–(6), (9), (15)–(19) | `qsvtTransform_inv_swapped_eq_inv`, `qsvtTransform_inv_eq_conjTranspose_inv`, `qsvtTransform_inv_eq_inv_iff_isHermitian`, `qsvtTransform_inv_ne_inv_counterexample`, `minSingVal_eq_spectralOpNorm_div_cond`, `inv_le_minSingVal_iff`, `singVal_mem_invDomain`, `matrixConditionNumber_eq_tauCeti`, `zRot_eq_exp`, `qspUnitary_mem_specialUnitaryGroup`, `abs_qspPoly_le_one`, `qspUnitary_poly_structure`, `qspPoly_exists_real_poly`, `qspPoly_odd_of_odd_deg`, `qspUnitary_isSymm_of_symmetric`, `qspPoly_ansatz_eq_zero`, `alphaToPhi_phiToAlpha`, `phiToAlpha_alphaToPhi` |
| `QSVTCircuit.lean` | Sec. 2.1, Eqs. (3)–(4), Fig. 1 | `svdBlockEncoding`, `svdBlockEncoding_isBlockEncoding`, `qsvtOddCircuit_eq_qsvtTransform` |
| `Algorithm.lean` | Sec. 3, Eqs. (20)–(30), Table 1 | `estNumAngles_even`, `estNumAngles_bounds`, `estNumAngles_self`, `estNumAngles_mono`, `estNumAngles_le_linear`, `numPosAngles_add_numNegAngles`, `numPosAngles_eq_numNegAngles_iff`, `abs_normalizeAngles_le_one`, `convexOn_amplLoss`, `convexOn_envLoss`, `envApprox_eq_chebyshevT`, `envApprox_even`, `estimateAlpha_symmetric`, `estimateAlpha_qsp_valid`, `stageIIOpCount_linear_bound`, `qsvt_matrix_inversion_error_bound`, `qsvt_oddCircuit_inversion_error_bound`, `qsvt_output_state_error_bound`, `qsvt_hermitian_inversion_error_bound` |
| `TestCases.lean` | Sec. 4.1–4.2, Eqs. (31)–(38) | `diagonal_spectral_extrema`, `testMatrixF_spectralOpNorm_le`, `testMatrixF_spectral_extrema`, `testMatrixF_conditionNumber_eq_of_pos`, `testMatrixF_cond_and_norm_strict_lt`, `testMatrixF_inv_mulVec_uniform`, `sinGrid_abs_bounds`, `testMatrixSin_spectral_extrema`, `testMatrixSin_spectralOpNorm_pi_div_two`, `testMatrixSin_spectralOpNorm_lt_one`, `testMatrixSin_conditionNumber_strictMono`, `testMatrixSin_conditionNumber_ge_exp`, `emWave_implies_helmholtz_left`, `emWave_implies_helmholtz_right`, `emWave_uniform_planeWave_solution`, `emWave_kappa_threshold`, `nonvacuity_qsvt_matrix_inversion`, `nonvacuity_stationary_em_wave` |

## Formalization Notes

During formalization of `arXiv:2408.15453` (`main.tex`), four
minor analytical discrepancies were identified between literal statements in the preprint and the
exact mathematical expressions; each is paired with a compiling theorem under standard Lean axioms
and its sharp formulation:

1. **Regularized-inverse endpoint accuracy (`main.tex:251-258`, Eqs. (7)–(8), `arXiv:2408.15453`)**:
   The text states that `ℱ(s) = (1 - exp(-(5 s κ_qsvt)²)) / s` approximates `s⁻¹` with error
   `ε ≤ 10⁻¹²` on `[-1, -κ_qsvt⁻¹] ∪ [κ_qsvt⁻¹, 1]`. Evaluating Eq. (7) at the boundary point
   `|s| = κ_qsvt⁻¹` gives an exact relative error of `exp(-25) ≈ 1.3888 × 10⁻¹¹`, which strictly
   exceeds `10⁻¹¹` (and thus `10⁻¹²`), and even after multiplying by `η_qsvt = 0.125`, the
   normalized endpoint error is `0.125 · exp(-25) > 1.25 × 10⁻¹² > 10⁻¹²`.
   - Witness: `Papers.arxiv_2408_15453.regInv_endpoint_rel_err_gt_ten_pow_neg_12` (together with
     `exp_neg_25_gt_ten_pow_neg_11` and `exp_neg_25_lt_fourteen_ten_pow_neg_12`).
   - Sharp results: `regInv_rel_err_le` (`≤ exp(-25) < 1.4 × 10⁻¹¹`), `normalizedTarget_err_le`,
     and `regInvParam_rel_err_lt_ten_pow_neg_12_of_six` (replacing the Gaussian width parameter `5`
     by `c ≥ 6` yields relative error `≤ exp(-36) < 10⁻¹²`).

2. **Singular-vector order for non-Hermitian matrix inversion (`main.tex:189-196, 242-244`,
   Eqs. (1)–(2), (5), `arXiv:2408.15453`)**:
   Equation (1) writes `A = U_l S U_rᴴ` and Eq. (2) writes `P(A) = U_l f(S) U_rᴴ`, followed by
   Eq. (5) taking `f(s) = s⁻¹` to invert `A`. Because `A⁻¹ = U_r S⁻¹ U_lᴴ`, the unswapped
   transform `U_l S⁻¹ U_rᴴ` equals `(Aᴴ)⁻¹`, which coincides with `A⁻¹` if and only if `A` is
   Hermitian (`qsvtTransform_inv_eq_inv_iff_isHermitian`). Inverting a general non-Hermitian
   invertible matrix requires applying the odd QSVT circuit to `U_Aᴴ` (swapping `U_l` and `U_r`),
   matching standard QSVT matrix-inversion convention.
   - Witness: `Papers.arxiv_2408_15453.qsvtTransform_inv_ne_inv_counterexample` (using the
     invertible `2 × 2` contraction `A = [[0, 1/2], [1, 0]]` with `‖A‖ = 1`).
   - Sharp results: `qsvtTransform_inv_swapped_eq_inv`, `qsvt_oddCircuit_inversion_error_bound`
     (general invertible matrices via `Aᴴ`), and `qsvt_hermitian_inversion_error_bound`
     (Hermitian matrices via unswapped Eq. (2)).

3. **Spectral norm and condition number of `A_ℱ` (`main.tex:525-530`, Eqs. (31)–(32),
   `arXiv:2408.15453`)**:
   The text states that `A_ℱ = (η_A / κ_qsvt) diag(ℱ(x_k))` has "maximum singular value equal to
   `η_A`" and "condition number `ρ_A` equal to `κ_qsvt` if `η_A = 1`". First, scaling a nonzero
   matrix by any `η_A > 0` leaves its condition number unchanged
   (`testMatrixF_conditionNumber_eq_of_pos`). Second, because `ℱ(s)` is strictly decreasing on
   `[κ_qsvt⁻¹, 1]` (`strictAntiOn_regInv`), on any grid hitting `|x_k| = κ_qsvt⁻¹` and `|x_k| = 1`
   the exact extrema are `‖A_ℱ‖ = η_A (1 - exp(-25)) < η_A` and
   `ρ(A_ℱ) = κ_qsvt · (1 - exp(-25)) / (1 - exp(-25 κ_qsvt²)) < κ_qsvt` (for `κ_qsvt > 1`),
   agreeing with `η_A` and `κ_qsvt` up to `O(exp(-25))`.
   - Witness: `Papers.arxiv_2408_15453.testMatrixF_cond_and_norm_strict_lt` (concrete grid
     `x = ![1/2, 1]` at `κ = 2`, `η_A = 1` and `η_A = 1/2`).
   - Sharp results: `testMatrixF_spectral_extrema` and `testMatrixF_spectralOpNorm_le`.

4. **Chebyshev quadrature boundary mode at `k = N_q` (`main.tex:296-307`, Eq. (13),
   `arXiv:2408.15453`)**:
   Equation (13) defines the trapezoidal discrete cosine quadrature with `N_q + 1` nodes for a
   series of degree `N_c` and states `N_q ≥ N_c`. For `0 ≤ k, m < N_q`, the quadrature recovers
   `T_m` orthogonally (`chebyshevFourierCoeff_T_eval`) and therefore recovers every Chebyshev series
   with `N_c < N_q` exactly (`chebyshevFourierCoeff_exact`). At the Nyquist boundary `k = m = N_q`,
   the unweighted formula (13) returns `2` rather than `1` (requiring either `N_c < N_q` or an
   additional factor of `1/2` on the `k = N_q` mode).
   - Witness: `Papers.arxiv_2408_15453.chebyshevFourierCoeff_T_boundary_doubling`.
