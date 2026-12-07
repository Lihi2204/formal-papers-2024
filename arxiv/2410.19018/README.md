# Formalization of `arXiv:2410.19018v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source (`Paper_GUDRDT_23Oct2024.tex`) of Guillermo Federico Umbricht, Diana Rubio, and Domingo Alberto Tarzia, *Bilayer one-dimensional Convection-Diffusion-Reaction-Source problem. Analytical and numerical solution* (`arXiv:2410.19018v1`), together with their Lean 4 counterexample theorems and amended formulations in `namespace Papers.arxiv_2410_19018`.

### 1. Index Typo in `Bi_1^*` in Eq. (32) (Section 4, line 614)

- **Source location**: `Paper_GUDRDT_23Oct2024.tex`, Section 4, Eq. (32) (line 614), contrasting with Section 3, Eq. (9) (line 365).
- **Note**: In Eq. (9), the shifted left Biot parameter is correctly defined from the dimensionless Robin boundary condition at `y = 0` (the third equation of Eq. (7), line 342, reduced from Eq. (3), lines 282–290) as
  $$Bi_1^* = \frac{Pe_1}{\bar{\alpha}} + \frac{Bi_1}{\bar{\kappa}}.$$
  When the dimensionless parameters are restated in Eq. (32), the first numerator is printed as `Pe_2` instead of `Pe_1` (`Bi_1^* = Pe_2 / \bar{\alpha} + Bi_1 / \bar{\kappa}`). Whenever `Pe_1 \neq Pe_2`, this expression disagrees with `Bi_1^*`.
- **Formalization**:
  - Definition (`Model.lean`): `PhysicalParams.bi1Star` uses the true definition `p.pe1 / p.alphaBar + p.bi1 / p.kappaBar`.
  - Discrepancy theorem (`Model.lean`): `PhysicalParams.erratum_aux12_bi1Star_discrepancy` proves `p.pe2 / p.alphaBar + p.bi1 / p.kappaBar ≠ p.bi1Star` for every `p : PhysicalParams` with `p.pe1 ≠ p.pe2`.

### 2. Unweighted Layerwise Source Projections in Eq. (24) (Section 3, lines 526–530)

- **Source location**: `Paper_GUDRDT_23Oct2024.tex`, Section 3, Eq. (24) (lines 526–530), in the separation-of-variables derivation for Eqs. (12)–(22).
- **Note**: Since the coupled interface relations in Eq. (12) require a single global modal amplitude `\bar{A}_n(\tau) = \bar{B}_n(\tau)` across both layers, expanding the source terms `\hat{s}_1(y, \tau)` and `\hat{s}_2(y, \tau)` in Eq. (24) with independent single-layer unweighted projections:
  $$S_{1,n}(\tau) = \frac{\int_0^{\bar{l}} \hat{s}_1(y, \tau) f_{1,n}(y)\,dy}{\int_0^{\bar{l}} f_{1,n}(y)^2\,dy}, \qquad S_{2,n}(\tau) = \frac{\int_{\bar{l}}^1 \hat{s}_2(y, \tau) f_{2,n}(y)\,dy}{\int_{\bar{l}}^1 f_{2,n}(y)^2\,dy}$$
  breaks interface compatibility. Because the eigenfunctions `(f_{1,n}, f_{2,n})` are orthogonal only with respect to the weighted bilayer inner product (Eq. (43)), expanding a bilayer source in `(f_{1,n}, f_{2,n})` requires projecting `(\hat{s}_1, \hat{s}_2)` jointly against `(f_{1,n}, f_{2,n})` under that bilayer weight. Using the unweighted layerwise formulas in Eq. (24) generally gives `S_{1,n}(\tau) \neq S_{2,n}(\tau)`, which forces `\bar{A}_n(\tau) \neq \bar{B}_n(\tau)` and causes the truncated modal series to violate the interface conditions at `y = \bar{l}` in Eq. (12) (lines 398–399).
- **Formalization**:
  - Counterexample (`Orthogonality.lean`): `erratum_layerwise_source_projection_discrepancy` constructs an explicit `PhysicalParams` instance, smooth non-trivial eigenpairs `(f_{1,1}, f_{2,1})` and `(f_{1,2}, f_{2,2})` with `f_{2,2}(\bar{l}) \neq 0`, compatible spatial frequencies `(\omega_1, \omega_2)` satisfying Eq. (18), and smooth pure-mode sources `(\hat{s}_1, \hat{s}_2) = (f_{1,1}, f_{2,1})` such that `S_{1,2}(\tau) \neq S_{2,2}(\tau)` and the resulting mode-2 amplitudes violate the interface continuity condition at `y = \bar{l}` (`\bar{B}_2(1) f_{2,2}(\bar{l}) \neq \bar{A}_2(1) (\phi f_{1,2}(\bar{l}) + \mu f_{1,2}'(\bar{l}))`).
  - Repair (`Orthogonality.lean`): `PhysicalParams.jointSourceCoeff` defines the weighted bilayer projection
    $$S_n(\tau) = \frac{\langle (\hat{s}_1(\cdot, \tau), \hat{s}_2(\cdot, \tau)), (f_{1,n}, f_{2,n}) \rangle_w}{\|(f_{1,n}, f_{2,n})\|_w^2},$$
    and `modalCoeffA_eq_modalCoeffB_of_jointSource` and `jointSourceCoeff_preserves_interface` prove that `\bar{A}_n(\tau) = \bar{B}_n(\tau)` and that every mode satisfies both interface conditions identically.

### 3. CFL / Positivity Stability Condition in Eq. (57) (Section 7, lines 982–986)

- **Source location**: `Paper_GUDRDT_23Oct2024.tex`, Section 7, Eq. (57) (lines 982–986).
- **Note**: For the explicit FTCS finite difference discretization Eq. (55), Eq. (57) states the stability condition as
  $$\left(\frac{\beta_m \Delta t}{2 \Delta x}\right)^2 < \frac{2 \alpha_m \Delta t}{(\Delta x)^2} < 1, \qquad m = 1, 2.$$
  The left-hand side contains an extraneous factor of `1/4` compared to the standard Lax–Richtmyer / Morton–Mayers advection-diffusion stability condition `(\beta_m \Delta t / \Delta x)^2 \le 2 \alpha_m \Delta t / (\Delta x)^2` (equivalently `|\beta_m| \Delta x \le 2 \alpha_m` for stencil nonnegativity), and the right-hand inequality omits the reaction term `-\nu_m \Delta t`. Consequently, Eq. (57) permits step sizes where the interior stencil weights `\zeta_{m,1}` or `\zeta_{m,3}` are strictly negative and the scheme violates the discrete maximum principle.
- **Formalization**:
  - Counterexample (`FiniteDifference.lean`): `erratum_cond_est_cfl_counterexample` exhibits concrete `PhysicalParams` and `GridParams` (`L = 10`, `l = 5`, `\alpha_1 = 1`, `\beta_1 = 3`, `\Delta x = 1`, `\Delta t = 1/4`, `n_l = 6`, `n_L = 11`, satisfying grid alignment, interior-node bounds, left-to-right flow `\beta_m \ge 0`, and non-singular elimination denominators) satisfying both inequalities of Eq. (57) strictly in both layers (`9/64 < 1/2 < 1` and `1/64 < 1/2 < 1`), yet yielding `\zeta_{1,1} = -1/8 < 0` and violating `(\beta_1 \Delta t / \Delta x)^2 \le 2 \alpha_1 \Delta t / (\Delta x)^2` (`9/16 > 1/2`).
  - Repair (`FiniteDifference.lean`): `zeta1_nonneg_of_cfl`, `zeta2_nonneg_of_cfl`, `fd_interior_max_principle`, and `fd_interior2_max_principle` establish nonnegativity of all interior stencil weights and the discrete interior maximum principle under the true conditions `|\beta_m| \Delta t / (2 \Delta x) \le \alpha_m \Delta t / (\Delta x)^2` and `2 \alpha_m \Delta t / (\Delta x)^2 - \nu_m \Delta t \le 1`.

### 4. Maximum Value of `s_1(x, t)` in Example 1 (Section 8, line 1043)

- **Source location**: `Paper_GUDRDT_23Oct2024.tex`, Section 8, Example 1 (Eq. (58), lines 1013–1029) and accompanying prose (line 1043).
- **Note**: With `L = 1`, `l = 0.4`, and `t_\infty = 72000` (with the denominator `T^2` in Eq. (58) denoting `t_\infty^2`), Eq. (58) (lines 1021–1028) defines the layer-1 heat source as
  $$s_1(x, t) = \frac{25}{l t_\infty^2} x (x - l) t (t - t_\infty).$$
  The prose on line 1043 states that the maximum heating rate in the first layer is `0.5 °C/s` and in the second layer is `"approximately 0.90 °C/s"`. Evaluating at the midpoint `(x, t) = (l/2, t_\infty/2) = (0.2, 36000)` gives
  $$s_1(0.2, 36000) = \frac{25}{0.4 \cdot 72000^2} \cdot (-0.04) \cdot (-36000^2) = \frac{25 \cdot 0.04}{0.4 \cdot 4} = \frac{5}{8} = 0.625\,^{\circ}\mathrm{C}/\mathrm{s},$$
  while `s_2(0.7, 36000) = 15/16 = 0.9375 °C/s`.
- **Formalization**:
  - Sharp bounds and evaluations (`FiniteDifference.lean`): `example1Source1_bounds` proves `0 \le s_1(x, t) \le 5/8` on `[0, 0.4] \times [0, 72000]`, `example1Source1_peak` proves `s_1(0.2, 36000) = 5/8`, `example1Source2_bounds` and `example1Source2_peak` verify `0 \le s_2(x, t) \le 15/16` with peak `15/16` at `(0.7, 36000)`, and `erratum_example1_max_source1` proves `s_1(0.2, 36000) \neq 1/2`.

## Source & Attribution

- **Title**: *Bilayer one-dimensional Convection-Diffusion-Reaction-Source problem. Analytical and numerical solution*
- **Author(s)**: Guillermo Federico Umbricht, Diana Rubio, Domingo Alberto Tarzia
- **Copyright**: Copyright © 2024 Guillermo Federico Umbricht, Diana Rubio, Domingo Alberto Tarzia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.19018 (`arXiv:2410.19018v1`); DOI: https://doi.org/10.1016/j.ijthermalsci.2024.109471; International Journal of Thermal Sciences 208 (2025), 109471
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the analytical and numerical-scheme results of Umbricht, Rubio, and Tarzia (`arXiv:2410.19018v1`, compiled source `Paper_GUDRDT_23Oct2024.tex`) inside `namespace Papers.arxiv_2410_19018`, proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The analytical Fourier/eigenfunction series expansions in Eqs. (14), (17), (22), (23), and (44) are formalized both rigorously as convergent infinite series (`∑' i, ...` under Weierstrass M-test spatial `C²` and temporal `C¹` convergence hypotheses, together with an unconditional proof that every bilayer problem with `1 + \bar{R} Pe_1 / \bar{\alpha} > 0` (e.g., `\beta_1 \ge 0`) admits strictly increasing unbounded eigenvalues and everywhere-nonzero convergent infinite-series solutions) and as finite modal-sum specializations (`Finset ι`). Four source discrepancies are documented with counterexamples and repairs in [Formalization Notes](#formalization-notes):

1. **Physical Formulation & Coordinate Reductions (`Model.lean`)**:
   - Dimensional bilayer 1D convection-diffusion-reaction-source (CDRS) PDEs, Robin boundary conditions, imperfect thermal contact interface jump/flux laws, and initial conditions (Eqs. (1)–(5)), packaged in `PhysicalParams` and `PhysicalParams.IsDimensionalSolution` with `IsLayerSmooth` (`C²` in space on `(a, b)`, `C¹` in time on `(0, ∞)`, and one-sided differentiability `DifferentiableOn` / `derivWithin` on `[a, b]`).
   - Exact bidirectional equivalence (`dimensional_iff_dimensionless`) with the dimensionless formulation `IsDimensionlessSolution` (Eqs. (6)–(9)).
   - Exact bidirectional equivalence (`dimensionless_iff_advRemoved`) with the advection-removed system `IsAdvRemovedSolution` via the exponential moving-frame transformation (Eqs. (10)–(13)).
   - Positivity of the Sturm–Liouville interface weight determinant (`weight_det_eq`, `weight_det_pos`, `weight_det_pos_of_vel1_nonneg`) and non-vacuity (`physicalParams_nonempty`).

2. **Bilayer Orthogonality, Modal ODEs, Source Projections & Consistency (`Orthogonality.lean`)**:
   - Weighted bilayer Sturm–Liouville orthogonality (`sturmLiouville_bilayer_orthogonality_mul`, `sturmLiouville_bilayer_orthogonality`) and strict positivity of the weighted bilayer norm (`bilayerNormSq_pos`, `bilayerNormSq_pos_of_vel1_nonneg`) (Eqs. (34)–(43)).
   - Modal ODE variation-of-constants integration (`modalCoeffA_hasDerivAt`, `modalCoeffB_hasDerivAt`) and Fourier projection of the initial data (`initialCoeffK_modal_sum`) (Eqs. (22)–(27)).
   - Repaired weighted bilayer source projection (`jointSourceCoeff`, `modalCoeffA_eq_modalCoeffB_of_jointSource`, `jointSourceCoeff_preserves_interface`) alongside a formal counterexample (`erratum_layerwise_source_projection_discrepancy`) to the unweighted layerwise formulas in Eq. (24).
   - Section 6 reduction to the zero-source, zero-contact-resistance problem of Jain et al. (`consistency_zero_resistance_params`, `consistency_zero_source_modal_collapse`, `consistency_zero_resistance_interface`) (Eqs. (44)–(50)).

3. **Spectral Eigenfunctions & Transcendental Eigenvalue Equation (`Spectral.lean`)**:
   - Spatial frequencies (`omega1`, `omega2`), layer-2 modal amplitudes (`modalA`, `modalB`), removable-singularity-free eigenfunction extension (`regModalA`, `regSpatialMode2`), and verification of all interior ODEs, Robin boundary conditions, and interface transmission laws (`regSpatialModes_interior_and_interface`) (Eqs. (15)–(16), (18)–(20)).
   - Equivalence between Sturm–Liouville eigenpairs and the transcendental eigenvalue equation `\tan(\omega_2(\lambda)) = r(\lambda)` (`sturmLiouville_iff_tan_eq`) and its cleared-denominator characteristic function (`charFn`, `charFn_eq_right_bc_residual`) (Eqs. (21), (28), (33)).

4. **Finite Modal-Sum Classical PDE Solutions (`ModalSolution.lean`)**:
   - Full classical PDE satisfaction (advection-removed, dimensionless, and dimensional) for arbitrary finite homogeneous modal sums (`homogeneous_modal_sum_isAdvRemovedSolution`, `homogeneous_modal_sum_isDimensionlessSolution`, `homogeneous_modal_sum_isDimensionalSolution`, `spectral_homogeneous_isDimensionalSolution`) and non-homogeneous modal sums (`nonhomogeneous_modal_sum_isAdvRemovedSolution`, `nonhomogeneous_modal_sum_isDimensionlessSolution`, `nonhomogeneous_modal_sum_isDimensionalSolution`, `spectral_nonhomogeneous_isDimensionalSolution`) (Eqs. (14), (17), (22)).
   - Joint weighted source projection recovery (`jointSourceCoeff_modal_sum`), full spectral PDE satisfaction via joint projection or tangent roots (`spectral_joint_projection_isAdvRemovedSolution`, `spectral_tan_isAdvRemovedSolution`), strict norm positivity (`spectral_bilayerNormSq_pos`), and Section 6 zero-resistance homogeneous dimensional solution (`consistency_zero_resistance_homogeneous_solution`) (Eqs. (44), (50)).

5. **Convergent Infinite-Series Calculus & General Series PDE Solutions (`SeriesCalculus.lean`, `SeriesSolution.lean`)**:
   - Uniform spatial `C²` (`HasSummableSpatialModes`) and temporal `C¹` (`HasSummableTimeModes`) Weierstrass M-test convergence predicates, term-by-term `tsum` PDE differentiation (`isAdvRemovedSolution_series`), dominated-convergence linearity of `bilayerInner` (`bilayerInner_tsum_left`), trigonometric M-test criteria (`hasSummableSpatialModes_spatialMode1`, `hasSummableSpatialModes_regSpatialMode2`, `hasSummableSpatialModes_spatialMode2`), exponential damping (`hasSummableTimeModes_exp_decay`), and Duhamel amplitude bounds (`modalCoeffA_abs_le_of_bound`, `modalCoeffB_abs_le_of_bound`).
   - Convergent infinite-series PDE satisfaction for homogeneous (`homogeneous_series_isAdvRemovedSolution`, `homogeneous_series_isDimensionlessSolution`, `homogeneous_series_isDimensionalSolution`), zero-resistance (`consistency_zero_resistance_homogeneous_series_solution`), and non-homogeneous expansions (`nonhomogeneous_series_isAdvRemovedSolution`, `nonhomogeneous_series_isAdvRemovedSolution_of_bounds`, `nonhomogeneous_series_isDimensionlessSolution`, `nonhomogeneous_series_isDimensionalSolution`), plus `tsum` Fourier projection recovery (`initialCoeffK_tsum_series`, `jointSourceCoeff_tsum_series`, `nonhomogeneous_joint_projection_series_isAdvRemovedSolution`) (Eqs. (14), (17), (22), (23), (27), (44)).

6. **Characteristic Derivative Analysis, Eigenvalue Existence & Spectral Infinite Series (`SpectralDerivative.lean`, `EigenvalueExistence.lean`, `SpectralSeries.lean`)**:
   - Normalized characteristic splitting (`specP`, `specQ`, `specPDeriv`, `charFn_eq_specP_specQ`), continuity on the shared positive-frequency domain (`charFn_continuousOn`), explicit differentiability (`hasDerivAt_specP`), and high-frequency sign determination at roots (`specPDeriv_sign_of_root`) (Section 4).
   - Intermediate-value theorem proof (`exists_infinite_real_eigenvalues`) establishing infinitely many unbounded real eigenvalues `\lambda` whenever `1 + \bar{R} Pe_1 / \bar{\alpha} > 0`, instantiated on Section 4 Case 1 (`feAlCase1Params`, `feAlCase1_exists_infinite_eigenvalues`, `Fe–Al`, Section 4, Table 1) and Case 2 (`cuPbCase2Params`, `cuPbCase2_exists_infinite_eigenvalues`, `Cu–Pb`, Section 4, Table 2).
   - Convergent infinite-series spectral PDE solutions (`spectral_homogeneous_series_isAdvRemovedSolution`, `spectral_homogeneous_series_isDimensionlessSolution`, `spectral_homogeneous_series_isDimensionalSolution`, `spectral_nonhomogeneous_series_isAdvRemovedSolution`, `spectral_nonhomogeneous_series_isDimensionalSolution`, `spectral_joint_projection_series_isAdvRemovedSolution`, `spectral_tan_series_isAdvRemovedSolution`), recursive construction of unbounded strictly increasing eigenvalue sequences (`exists_strictMono_eigenvalue_seq`), unconditional everywhere-positive homogeneous and non-homogeneous infinite-series non-vacuity witnesses (`exists_nontrivial_homogeneous_spectral_series_solution`, `exists_nontrivial_nonhomogeneous_spectral_series_solution`), and Case 1–2 infinite-series witnesses (`feAlCase1_nontrivial_homogeneous_series_solution`, `cuPbCase2_nontrivial_homogeneous_series_solution`).

7. **Explicit Finite Difference Scheme, Stability & Numerical Example (`FiniteDifference.lean`)**:
   - Uniform space-time grid (`GridParams`, `gridParams_nonempty`), algebraic equivalence of the Robin boundary and interface eliminations (`fd_left_bc_iff`, `fd_right_bc_iff`, `fd_interface_elim_iff`), and explicit recursive solver (`fdSolve1`, `fdSolve2`, `fdSolve_satisfies_discret`, `fdSolve_satisfies_discret_bcs`) (Eqs. (51)–(55)).
   - Stencil weight sum identity (`zeta_sum_eq`), positivity under the true advection-diffusion CFL bounds (`zeta1_nonneg_of_cfl`, `zeta2_nonneg_of_cfl`), discrete interior maximum principles (`fd_interior_max_principle`, `fd_interior2_max_principle`), and a concrete counterexample (`erratum_cond_est_cfl_counterexample`) to Eq. (57).
   - Section 8 thermophysical material table (`MaterialProps`, `matPb`–`matAg`), parameterized Example 1 setup (`bilayerOfMaterials`, `agCuExampleParams`, taking arbitrary `(h_1, h_2)` since numeric values are unspecified in Section 8), and sharp global bounds and peak values for the parabolic external sources (`example1Source1_bounds`, `example1Source2_bounds`, `example1Source1_peak`, `example1Source2_peak`, `erratum_example1_max_source1`).

## Non-Theorem Numerical Plots & Convergence Remark

Quantitative temperature-profile curves generated by running the MATLAB finite-difference simulations in Section 8 (Figures 3–7, plus the finite-window plot in Figure 2 of Section 4) are numerical simulation outputs rather than standalone mathematical theorem statements, and Section 7's prose asymptotic convergence-order remark (`Paper_GUDRDT_23Oct2024.tex`, line 989, following Eq. (57)) is not formalized as an asymptotic convergence bound; the exact finite-difference recurrence, stability analysis, material properties (Section 8, Table 1), piecewise composite field (Eq. (59)), heat source functions (Eq. (58)), and infinite-eigenvalue existence results underlying those plots are formalized in `Model.lean`, `EigenvalueExistence.lean`, and `FiniteDifference.lean`.

## Module Map

- `Papers/arxiv_2410_19018.lean`: public umbrella module re-exporting the ten submodules below.
- `Papers/arxiv_2410_19018/Model.lean`: physical model, `IsLayerSmooth` (`C² × C¹` + closed-interval `DifferentiableOn`), nondimensionalization, advection removal, interface weight positivity, and Eq. (32) discrepancy check.
- `Papers/arxiv_2410_19018/Orthogonality.lean`: weighted bilayer Sturm–Liouville orthogonality, modal ODEs, initial/source projections, Eq. (24) discrepancy check, and Section 6 zero-resistance reduction.
- `Papers/arxiv_2410_19018/Spectral.lean`: spatial eigenfunctions, regularised interface transmission, and the transcendental eigenvalue equation.
- `Papers/arxiv_2410_19018/ModalSolution.lean`: finite modal-sum homogeneous and non-homogeneous classical PDE solutions, spectral instantiations, and zero-resistance solution reduction.
- `Papers/arxiv_2410_19018/SeriesCalculus.lean`: Weierstrass M-test predicates, term-by-term `tsum` PDE verification, dominated-convergence `bilayerInner` linearity, and Duhamel M-test bounds.
- `Papers/arxiv_2410_19018/SeriesSolution.lean`: convergent infinite-series homogeneous, non-homogeneous, zero-resistance, and joint-projection PDE solutions.
- `Papers/arxiv_2410_19018/SpectralDerivative.lean`: characteristic function splitting, continuity, differentiability, and root-derivative sign bounds.
- `Papers/arxiv_2410_19018/EigenvalueExistence.lean`: existence of infinitely many real eigenvalues and Cases 1–2 (`Fe–Al`, `Cu–Pb`).
- `Papers/arxiv_2410_19018/SpectralSeries.lean`: convergent infinite-series spectral PDE solutions, recursive eigenvalue sequences, and everywhere-nonzero infinite-series non-vacuity witnesses.
- `Papers/arxiv_2410_19018/FiniteDifference.lean`: explicit finite difference scheme, algebraic elimination, CFL maximum principle, Eq. (57) counterexample, parameterized Section 8 Example 1 setup, and Eq. (58) source bounds.
- [Formalization Notes](#formalization-notes): mathematical discrepancies found in the compiled preprint together with counterexample theorems and amended formulations.
