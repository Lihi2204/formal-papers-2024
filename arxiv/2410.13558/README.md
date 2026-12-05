# An Explicit Formula for Zonal Polynomials (`arXiv:2410.13558`)

## Source & Attribution

- **Title**: *An explicit formula for zonal polynomials*
- **Author(s)**: Haoming Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2410.13558 (`arXiv:2410.13558v1`, `inventiones.tex`); arXiv math.RT (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all numbered theorems, equations, constructions, applications, and
tabular computations of Haoming Wang, *An explicit formula for zonal polynomials*
(`arXiv:2410.13558v1`), in `namespace Papers.arxiv_2410_13558` under **standard Lean axioms**.
Figure 1 (`Orthogonal_matrix.jpg`, `inventiones.tex:257-262`) illustrates Theorem 3.1 and
Eq. (3.1) by depicting a unit sphere in `ℝ³`, a diagonal plane through the origin, and five
vectors under elementary Givens rotations and coordinate reflections.

Nine statement, indexing, and typographical discrepancies in `arXiv:2410.13558v1` are documented
with compiling counterexamples and repaired formulations under [`## Formalization Notes`](#formalization-notes).

## Module Map

| Module | Paper Coverage | Main Declarations |
|---|---|---|
| [`VandermondeLimit.lean`](Papers/arxiv_2410_13558/VandermondeLimit.lean) | Sec. 2 (Thm. 2.1, displays at lines 232–236) | `vandermondeDiff`, `divDiff`, `tendsto_det_div_vandermondeDiff`, `alternantDet`, `weylDim`, `tendsto_alternantDet_div_vandermondeDiff_at`, `erratum_line232_alternant_limit_at_two` |
| [`OrthogonalPolar.lean`](Papers/arxiv_2410_13558/OrthogonalPolar.lean) | Sec. 3 (Thm. 3.1, Eq. (3.1)) | `rot2`, `givensRot`, `coordRefl`, `givensBlock`, `orthogonalParamProd`, `exists_orthogonal_givens_decomp`, `erratum_thm3_1_literal_index_counterexample` |
| [`SymmetricPolar.lean`](Papers/arxiv_2410_13558/SymmetricPolar.lean) | Sec. 3 (Eq. (3.2) & displays at lines 277–287) | `exists_symm_orth_conj_diag`, `exists_symm_specialOrth_conj_diag`, `symmPullbackDeriv`, `symmPullbackDeriv_of_orth_diff`, `trace_symm_deriv_sq_eq`, `trace_commutator_diag_sq_eq`, `symmEigenJacobianFactor` |
| [`TumuraHaarCoordinates.lean`](Papers/arxiv_2410_13558/TumuraHaarCoordinates.lean) | Sec. 3 (spherical & Jacobian weights) | `tumuraJacobianWeight`, `tumuraHaarIntegralWeight`, `sphJacobian`, `sphVec`, `sphUnitVec`, `map_sphUnitVec_eq_toSphere` |
| [`TumuraHaarIntegral.lean`](Papers/arxiv_2410_13558/TumuraHaarIntegral.lean) | Sec. 3 (Thm. 3.2), Sec. 5 (Eq. (5.1)) | `blockFrontOrth`, `householder_mem_orthogonalGroup`, `tumura_orth_integral_formula`, `tumura_orth_SO_integral_formula`, `characteristicManifoldVol`, `characteristicManifoldVol_eq_orthogonalGroupVolume_div_two_pow`, `tumura_orth_prob_integral_formula` |
| [`SphericalHarmonics.lean`](Papers/arxiv_2410_13558/SphericalHarmonics.lean) | Sec. 4.1–4.4 (Eqs. (4.1)–(4.13)) | `symmMatVecDim`, `symmMatPolyDim`, `symmMatToVec`, `sum_symmMatToVec_orthogonal_conj_sq`, `normalizeSystem`, `reproducingKernel`, `integral_reproducingKernel_self`, `replaceLastCol`, `isUnit_det_replaceLastCol`, `lastRow_eq_single_vecMul_replaceLastCol_inv`, `aeval_symmetric_isHermitian_eigenvalues_conj` |
| [`RadialLaplaceBeltramiCore.lean`](Papers/arxiv_2410_13558/RadialLaplaceBeltramiCore.lean) | Sec. 4.5 (operator, eigenvalues, transfer) | `laplaceBeltramiRadial`, `laplaceBeltramiEigenvalue`, `laplaceBeltramiRadialEigenvalue`, `padParts`, `transferExp`, `strictlyDominates_transfer`, `bottomPartition`, `erratum_eq4_16_eigenvalue_shift_counterexample` |
| [`RadialLaplaceBeltrami.lean`](Papers/arxiv_2410_13558/RadialLaplaceBeltrami.lean) | Sec. 4.5 (displays at lines 534–540) | `laplaceBeltramiUpperPoly`, `laplaceBeltramiRadial_msymm_eq_add_sum_upperPoly`, `laplaceBeltramiRadial_msymm_eq_add_sum_strictlyDominates` |
| [`GivensTrace.lean`](Papers/arxiv_2410_13558/GivensTrace.lean) | Sec. 5 (trace display, lines 558–565) | `trace_diagonal_mul_mul_diagonal_mul_transpose`, `orthogonalParamProd_first_col_sq`, `trace_diag_mul_givens_first_col`, `orthogonalParamProd_two_cols_entries`, `erratum_eq5_2_angle_subscript_counterexample` |
| [`OrthogonalMoments.lean`](Papers/arxiv_2410_13558/OrthogonalMoments.lean) | Sec. 5 (Eqs. (5.2)–(5.5)) | `zonalCommonDenom`, `zonalCommonDenom_mul_doubleFactorial`, `orthHaarExpectation`, `orthHaarExpectation_entry_sq`, `orthHaarExpectation_entry_mul_of_ne`, `orthHaarExpectation_prod_entry_zero_sq`, `orthHaarExpectation_entry_zero_zero_pow_two_mul`, `orthHaarExpectation_prod_entry_zero_pow_two_mul` |
| [`TraceMomentExpansion.lean`](Papers/arxiv_2410_13558/TraceMomentExpansion.lean) | Sec. 5 (Eqs. (5.2)–(5.5)) | `pairExp`, `orthTraceMomentPoly`, `aeval_orthTraceMomentPoly`, `orthMomentPartitionCoeff`, `orthMomentPartitionCoeff_symm`, `orthHaarExpectation_trace_pow_eq_sum_msymm`, `orthMomentPartitionCoeff_top`, `zonalCommonDenom_mul_orthMomentPartitionCoeff_indiscrete`, `orthMomentPartitionCoeff_top_bottom`, `orthMomentPartitionCoeff_bottom_top` |
| [`ZonalPartitionInvariants.lean`](Papers/arxiv_2410_13558/ZonalPartitionInvariants.lean) | Sec. 4.5, Sec. 5 (partition invariants) | `partQuadSum`, `partWeightedSum`, `laplaceBeltramiRadialEigenvalue_sub_eq`, `card_parts_le_of_dominates`, `msymm_eq_zero_of_lt_card_parts`, `partQuadSum_sub_add_partWeightedSum_sub_pos`, `laplaceBeltramiUpperCoeff`, `domDist` |
| [`ZonalCoefficients.lean`](Papers/arxiv_2410_13558/ZonalCoefficients.lean) | Sec. 5 (James recursion) | `monicZonalCoeff`, `monicZonalCoeff_pos_of_dominates`, `jamesZonalCoeff`, `jamesZonalCoeff_bottom`, `jamesZonalCoeff_of_strictlyDominates`, `jamesZonalCoeff_unique` |
| [`ZonalRecursion.lean`](Papers/arxiv_2410_13558/ZonalRecursion.lean) | Sec. 4.5, Sec. 5 (Eq. (5.3), Thm. 5.1) | `zonalPoly`, `laplaceBeltramiRadial_zonalPoly`, `doublePartition`, `hookLengthProd`, `chi2kOne`, `chi2kOne_eq_symmetricCharacterTable_one` |
| [`ZonalExplicitFormula.lean`](Papers/arxiv_2410_13558/ZonalExplicitFormula.lean) | Sec. 1 (Eqs. (1.1)–(1.3), Ex. 2), Sec. 5 (Thm. 5.1, Eq. (5.5)) | `topZonalExplicitCoeff`, `jamesZonalCoeff_indiscrete_eq`, `jamesZonalCoeff_indiscrete_eq_mul_orthMomentPartitionCoeff`, `zonalAtOne`, `zonalAtOne_indiscrete`, `deflatedMomentCoeff`, `orthHaarExpectation_trace_pow_eq_top_zonal_add_deflated`, `orthHaarExpectation_trace_mul_odd_pow_eq_zero`, `orthHaarExpectation_trace_mul_sq_eq_zonal`, `trace_pow_zero_eq_sum_zonalPoly`, `trace_pow_one_eq_sum_zonalPoly`, `trace_pow_two_eq_sum_zonalPoly`, `orthHaarExpectation_zonalPoly_one_conj`, `symmKronDim`, `symmKronVectorNormSq`, `erratum_eq5_5_missing_cn_counterexample`, `erratum_thm5_1_lower_partition_counterexample` |
| [`WishartLatentRoots.lean`](Papers/arxiv_2410_13558/WishartLatentRoots.lean) | Sec. 6.1, Appendix A (Table 1) | `wishartNormConst`, `nonsingularWishartPDFReal_orth_diag`, `wishart_exponent_trace_split`, `orthHaarExpectation_exp_half_trace_quad_eq_tsum_msymm`, `wishart_zonal_series_prefactor`, `partDeg1`–`partDeg6`, `zonalTablePoly1`–`zonalTablePoly6`, `chi2kOne_eq_table1`–`chi2kOne_eq_table6`, `trace_pow_one_eq_sum_zonalTable`–`trace_pow_six_eq_sum_zonalTable`, `zonalPoly_eq_zonalTablePoly1`, `zonalPoly_eq_zonalTablePoly2`, `erratum_line631_Q_transpose_counterexample`, `erratum_line644_characteristic_manifold_vol`, `erratum_line644_denominator_zonal_I`, `erratum_table1_line719_2_2_1`, `erratum_table1_line720_2_1_1_1`, `erratum_table1_line722_1_5` |

## Formalization Notes

The following mathematical statement, indexing, and typographical discrepancies were observed in
`inventiones.tex` (`arXiv:2410.13558v1`), each accompanied by a
compiling counterexample and repaired formulation under `namespace Papers.arxiv_2410_13558`:

1. **Coalescence limit scaling factor (`inventiones.tex:232-236`, Section 2, unnumbered displays)**:
   Setting `N(f₁, …, fₙ) = lim_{x₁, …, xₙ → x} M_{f₁, …, fₙ}(x₁, …, xₙ) / D(x₁, …, xₙ)` omits
   the homogeneous factor `x^{∑ fᵢ}` when `x ≠ 1`. At `n = 2`, `f = (1, 0)`, and `x = 2`, the
   limit equals `4 = 2^1 · N(1, 0)` rather than `N(1, 0) = 2`.
   - Verified limit and counterexample: `tendsto_alternantDet_div_vandermondeDiff_at` and
     `erratum_line232_alternant_limit_at_two` (`Papers/arxiv_2410_13558/VandermondeLimit.lean`).

2. **Outer vs. inner rotation index in Givens decomposition (`inventiones.tex:252`, Section 3, Eq. (3.1) in Theorem 3.1)**:
   The factorization `∏_{i=1}^n U_i^{0,1} ∏_{j=i}^{n-1} V_i(θ_{ij})` writes `V_i(θ_{ij})` (the
   outer index `i`) instead of `V_j(θ_{ij})` in the `(j, j+1)` plane (with descending inner order
   `V_{n-2}(θ_{i,n-2}) ⋯ V_i(θ_{i,i})` in 0-indexed coordinates). At `n = 3`, the literal product
   has `(2, 0)`-entry identically `0` for all parameters and therefore cannot represent the cyclic
   permutation matrix `P ∈ SO(3) ⊆ O(3)` with `P 2 0 = 1`.
   - Verified decomposition and counterexample: `exists_orthogonal_givens_decomp` and
     `erratum_thm3_1_literal_index_counterexample` (`Papers/arxiv_2410_13558/OrthogonalPolar.lean`).

3. **Eigenvalue shift in the radial Laplace–Beltrami formula (`inventiones.tex:535-540`, Subsection 4.5, unnumbered displays)**:
   The radial operator `Δ` (line 535) includes `-(n - 3) yᵢ ∂/∂yᵢ`, whose exact eigenvalue on
   `m_κ(y)` is `∑_{i=0}^{n-1} κᵢ (κᵢ - i + 1)` (`laplaceBeltramiRadialEigenvalue`), whereas
   the eigenvalue display (line 539) states `∑_{i=1}^n κᵢ (κᵢ + n - i - 1)`
   (`laplaceBeltramiEigenvalue`), differing by `(n - 3) ∑ κᵢ`. At `n = 2`, `y = (1, 2)`, and
   `u(y) = y₀ + y₁` (`κ = (1)`), `Δ u(y) = 2 u(y)` whereas line 539 gives `1 · u(y)`. Since
   `∑ κᵢ = f` is constant across all partitions of `f`, eigenvalue differences `λ_f - λ_g` in
   Section 5 are unaffected.
   - Verified shift identity and counterexample: `laplaceBeltramiRadialEigenvalue_eq` and
     `erratum_eq4_16_eigenvalue_shift_counterexample`
     (`Papers/arxiv_2410_13558/RadialLaplaceBeltramiCore.lean`).

4. **Givens angle subscripts in the trace expansion (`inventiones.tex:559-563`, Section 5, unnumbered display)**:
   The displayed trigonometric expansion shifts 1-indexed angle subscripts (`θ_{22}, θ_{33}` in the
   `l₁` terms and `θ_{12}, θ_{22}, θ_{23}` in the `l₂` terms) relative to the Givens
   parameterization of Eq. (3.1). At `n = 3` with `ε = (false, false, false)` and
   `θ 0 0 = θ 0 1 = π/2`, `θ 1 1 = 0`, the actual `β₂ l₁` trace coefficient `(Q 1 0)²` equals `0`
   whereas `sin² θ_{11} cos² θ_{22}` equals `1`.
   - Verified expansion and counterexample: `trace_diag_mul_givens_first_col`,
     `orthogonalParamProd_two_cols_entries`, and `erratum_eq5_2_angle_subscript_counterexample`
     (`Papers/arxiv_2410_13558/GivensTrace.lean`).

5. **Missing `c_n` denominator in the Eq. (5.5) deflation formula (`inventiones.tex:595`, Section 5, display following Eq. (5.5))**:
   The deflated remainder coefficient is printed as `a'_{g;h} = (2f - 1)!! a_{g;h} - b_{f;g} b_{f;h}`,
   omitting division of `b_{f;g} b_{f;h}` by `c_n = n(n + 2)⋯(n + 2f - 2)`. At `n = 2, f = 2`,
   `β = l = (1, 1)`, the exact expectation is `4` and `a_{(1,1);(1,1)} = 3/2`, whereas substituting
   the un-divided expression into Eq. (5.5) gives `17/6 ≠ 4`.
   - Verified identity and counterexample: `orthHaarExpectation_trace_pow_eq_top_zonal_add_deflated`
     and `erratum_eq5_5_missing_cn_counterexample`
     (`Papers/arxiv_2410_13558/ZonalExplicitFormula.lean`).

6. **Direct `b = c_n a` proportionality holds only for the top partition `(f)` (`inventiones.tex:597`, Section 5, Theorem 5.1)**:
   Theorem 5.1 summarizes `b` and `a` as proportional by `c_n`; this holds across all `g ⊢ f` when
   the first partition index is the top partition `(f)` (`b_{(f);g} = c_n a_{(f);g}`), whereas
   lower partitions require Eq. (5.5) deflation. At `n = 2, f = 2`, `c_2 a_{(1,1);(1,1)} = 12 ≠ 2 = b_{(1,1);(1,1)}`.
   - Verified identity and counterexample: `jamesZonalCoeff_indiscrete_eq_mul_orthMomentPartitionCoeff`
     and `erratum_thm5_1_lower_partition_counterexample`
     (`Papers/arxiv_2410_13558/ZonalExplicitFormula.lean`).

7. **Transpose sign in Wishart orthogonal substitution (`inventiones.tex:631`, Section 6.1)**:
   With `Σ = Vᵀ D_λ V` (`Σ⁻¹ = Vᵀ D_{λ⁻¹} V`) and `X = U D_l Uᵀ`, substituting into
   `tr(Σ⁻¹ U D_l Uᵀ)` yields `tr(D_{λ⁻¹} (V U) D_l (V U)ᵀ)`, so `Q = V U` rather than `Q = Vᵀ U`.
   For a `3 × 3` cyclic rotation `V ∈ SO(3)`, `U = 1`, `λ = (1, 2, 4)`, `l = (1, 0, 0)`, and
   `λ₀ = 1`, using `Q_wrong = Vᵀ U` yields `-1/4` instead of `-1/8`.
   - Verified splitting and counterexample: `wishart_exponent_trace_split` and
     `erratum_line631_Q_transpose_counterexample` (`Papers/arxiv_2410_13558/WishartLatentRoots.lean`).

8. **Characteristic volume exponent and `Z_f(I_m)` denominator (`inventiones.tex:644`, Section 6.1)**:
   In the termwise integrated Wishart series, combining the exponential Taylor factor `1 / (f! 2^f)`
   (line 640) with the Eq. (1.2) conversion factor `2^f f! / (2f)!` gives the exact zonal-series
   prefactor `1 / (2f)!` (`wishart_zonal_series_prefactor`; line 644 prints `(2 f!)` for `(2f)!`).
   However, the leading volume factor writes `π^{m(m+1)/2} / ∏_{i=1}^m Γ((m + 1 - i)/2)` in place
   of `V(ℭ_II) = π^{m(m+1)/4} / ∏_{i=1}^m Γ((m + 1 - i)/2)` (at `m = 1`, `π / Γ(1/2) = √π ≠ 1`),
   and the summand places `Z_f(l)` in the denominator of `(N(2f₁, …, 2f_m) / Z_f(l)) Z_f(β) Z_f(l)`
   in place of `Z_f(I_m)` (cf. Eqs. (1.1), (1.3)).
   - Verified series expansion, prefactor identity, and counterexamples:
     `orthHaarExpectation_exp_half_trace_quad_eq_tsum_msymm`, `wishart_zonal_series_prefactor`,
     `erratum_line644_characteristic_manifold_vol`, and `erratum_line644_denominator_zonal_I`
     (`Papers/arxiv_2410_13558/WishartLatentRoots.lean`).

9. **Degree-5 Table 1 typographical truncations (`inventiones.tex:719-722`, Appendix A, Table 1)**:
   For `f = 5`, the printed entries for `(2^2 1)`, `(2 1^3)`, and `(1^5)` contain typographical
   truncations (`+5 s₁ s₂² - ...` missing `s₁⁵`, `-40 s₁² s₁² s₃² + ...`, a repeated row on
   line 721, and `... + 20 s₁² - 2`). The standard degree-`5` zonal polynomials satisfy the exact
   trace-power identity `((2⁵ · 5!) / 10!) ∑_{κ ⊢ 5} χ_{2κ}(1) Z_κ(A) = s₁⁵`.
   - Verified table identity and counterexamples: `trace_pow_five_eq_sum_zonalTable`,
     `erratum_table1_line719_2_2_1`, `erratum_table1_line720_2_1_1_1`, and
     `erratum_table1_line722_1_5` (`Papers/arxiv_2410_13558/WishartLatentRoots.lean`).
