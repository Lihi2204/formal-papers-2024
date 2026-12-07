# Formalization of `arXiv:2411.06055v1` — Linear Spherical Sliced Optimal Transport

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Linear Spherical Sliced Optimal Transport: A Fast Metric for
Comparing Spherical Data* (`arXiv:2411.06055v1`), proved entirely under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero
conjecture hypotheses.

## Source & Attribution

- **Title**: *Linear Spherical Sliced Optimal Transport: A Fast Metric for Comparing Spherical Data*
- **Author(s)**: Xinran Liu, Yikun Bai, Rocío Díaz Martín, Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, Soheil Kolouri
- **Copyright**: Copyright © 2024 Xinran Liu, Yikun Bai, Rocío Díaz Martín, Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, Soheil Kolouri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06055 (`arXiv:2411.06055v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

Built directly over `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`,
`(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere`,
`TauCeti.Probability.uniformSphereMeasure`, `UnitAddCircle` (`AddCircle (1 : ℝ)`),
`TauCeti.circleSphereHomeomorph`, `TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2`,
`Matrix.stiefelMatrixSet`, `Convex.funkTransform`, `MeasureTheory.Measure.compProd`, and
`ProbabilityTheory.Kernel.condKernel`.

## Module Map

### Supporting Library Modules

- [HemisphericalTransform.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/Tomography/HemisphericalTransform.lean)
  (`PaperLib.Geometry.Convex.Tomography.HemisphericalTransform`): Reusable `(n - 2)`-hemispherical
  and coarea-weighted hemispherical Radon transforms on `𝕊^{n-1}`, two-plane coarea disintegration
  (`Convex.integral_toSphere_planeProj_mul_eq`), and Groemer spherical harmonic / injectivity theory
  (`Convex.eq_of_hemisphericalTransform_eq`, `Convex.eq_of_weightedHemisphericalTransform_eq`).
- Reuses `PaperLib.Analysis.Matrix.StiefelTangent` for Stiefel tangent/normal projections and
  polar retraction error bounds.

### Paper Modules (`namespace Papers.arxiv_2411_06055`)

- [Defs.lean](Papers/arxiv_2411_06055/Defs.lean): Circle homeomorphism
  `unitCircleHomeomorph`, `[0, 1)` coordinate `angleParam`, circular distance `circleDist`,
  quasi-periodic `circularCdf`, `circularQuantile`, `circularMean`, COT coupling/shift costs
  (`cotCouplingCost`, `cotShiftCost`, `cotDist`), LCOT embedding/distance (`lcotEmbedding`,
  `lcot2`), Stiefel uniform measure `stiefelUniformMeasure`, two-plane projection `sliceCoordProj`,
  great-circle projection `greatCircleProj1`, and `lssot2` / `ssw`.
- [CircularMetric.lean](Papers/arxiv_2411_06055/CircularMetric.lean):
  Metric axioms for `lcot2` (`CircularLCOTSpace`), uniform sphere pushforward to `𝕊¹`, slice `L²`
  embedding formula, full `O(2)`-invariance in `d = 2` (`lssot2_dim_two_eq_lcot2`), and
  counterexample to the prose claim in Remark 3.2.
- [CircularCot.lean](Papers/arxiv_2411_06055/CircularCot.lean):
  Equivalence of Kantorovich coupling and optimal shift (`cotCouplingCost_eq_cotShiftCost`, `eq:cot2`),
  `CircularCOTSpace` metricity (`cotDist` for `1 ≤ p`), and `cotDist_two_uniformSphereMeasure_eq_lcot2`.
- [RadonGeneral.lean](Papers/arxiv_2411_06055/RadonGeneral.lean):
  General-dimension Groemer parameterization (`transParam2_forward`, `transParam2_converse`),
  `radonTransformUnweighted`, coarea-weighted `radonTransformWeighted`, joint continuity, and
  injectivity on continuous functions.
- [RadonS2Coords.lean](Papers/arxiv_2411_06055/RadonS2Coords.lean):
  3D frame normal `normalVec`, spherical parameterization (`sphParam`, `azi`, `zen`), `SO(3)` Euler
  bijection `eulerRotEquivSO3`, `proj2S2`, and semicircle characterizations (`semicircle3`,
  `semicircle3Open`).
- [RadonS2.lean](Papers/arxiv_2411_06055/RadonS2.lean): Euler,
  matrix, and Hielscher semicircle transforms on `𝕊²`, equivalence with `radonTransformUnweighted`,
  sharp `4π` Hielscher relation, meridian Funk transform identity, and Appendix A.3 disproofs.
- [RadonMeasures.lean](Papers/arxiv_2411_06055/RadonMeasures.lean):
  Polar-set nullity (`stiefelUniformMeasure_slicePerp_eq_zero`), continuous `radonBackproj`,
  measure Radon transform `radonMeasure`, disintegration via `sliceKernel`
  (`condKernel_radonMeasure_ae_eq_slicePushforward`), Equation `(56)`, sharp coarea adjoint and
  slice density laws, unweighted disproofs, and injectivity on continuous nonnegative densities
  (`eq_of_ae_slicePushforward_withDensity_eq`, `eq_of_radonMeasure_withDensity_eq`).
- [MainTheorem.lean](Papers/arxiv_2411_06055/MainTheorem.lean):
  Measurability and `L^p` membership of slice COT/LCOT, `LSSOTPseudoSpace` / `SSWPseudoSpace` on
  all Borel probability measures (`Proposition D.1`), Appendix D counterexample
  (`exists_lssot2_ne_sqrt_integral_lcot2`), continuous-density metric spaces `LSSOTMetricSpace` /
  `SSWMetricSpace` (`Theorem 3.3`, `Theorem D.2`, `Theorem D.3`), and `𝕊²` non-vacuity
  (`nonvacuity_lssot_ssw_fin_three`).
- [GradientFlow.lean](Papers/arxiv_2411_06055/GradientFlow.lean):
  Stiefel Riemannian gradient, Euler step, and polar retraction (`App I.1`), `k = 1` sphere RGD
  and exponential map (`App I.2`), Algorithm 1 empirical estimator (`algLssotEstimate`), modulo-1
  quadratic loss and gradients, spherical-coordinate derivatives on `𝕊²`, and Appendix I /
  Algorithm 1 counterexamples.

## Paper Correspondence & Scope Notes

- **Sections 2.1–2.2 (`COT_p`, `LCOT_2`)**: Formalized in `Defs.lean`, `CircularMetric.lean`, and
  `CircularCot.lean` (`cotCouplingCost_eq_cotShiftCost`, `CircularCOTSpace`, `CircularLCOTSpace`,
  `cotDist_two_uniformSphereMeasure_eq_lcot2`).
- **Section 3.1 & Appendix D (`Definition 3.1`, `Remark 3.2`, `Theorem 3.3`, `Proposition D.1`,
  `Theorem D.2`, `Theorem D.3`)**: Formalized in `Defs.lean`, `CircularMetric.lean`,
  `RadonMeasures.lean`, and `MainTheorem.lean` (`LSSOTPseudoSpace`, `SSWPseudoSpace`,
  `LSSOTMetricSpace`, `SSWMetricSpace`, `lssot2_dim_two_eq_lcot2`, `nonvacuity_lssot_ssw_fin_three`).
  - *Pseudo-metricity on all of `𝒫(𝕊^{d-1})` vs. metricity on continuous densities*: While the
    paper's abstract (`arXiv_LSSOT.tex:131`) and informal prose (`L158`, `L254`, `L1380`) refer
    broadly to a metric on spherical probability measures, the formal theorem statements in
    `arXiv_LSSOT.tex` explicitly prove **pseudo-metricity** on all Borel probability measures
    `𝒫(𝕊^{d-1})` (`Proposition D.1` at `L1333–1335` and the first clause of `Theorem 3.3` at
    `L299–301`, formalized unconditionally on `ProbabilityMeasure (SFin d)` as `LSSOTPseudoSpace`
    and `SSWPseudoSpace`) and explicitly restrict **metricity / identity of indiscernibles**
    (`Theorem 3.3` at `L299–301`, `Theorem D.2` at `L1364–1366`, `Theorem D.3` at `L1382–1384`)
    to absolutely continuous probability measures with **continuous density functions**
    (`HasContinuousSphereDensity` and `ContinuousSphereProbDensity d` in `MainTheorem.lean`,
    yielding `lssot2_eq_zero_iff_of_hasContinuousDensity`, `ssw_eq_zero_iff_of_hasContinuousDensity`,
    `LSSOTMetricSpace`, and `SSWMetricSpace`). This matches `Corollary B.7` (`L1210–1212`) and
    `Remark B.8` (`L1236–1241`), which derive injectivity of the spherical Radon transform `ℛ` from
    Groemer (`1998`, Theorem 1) only on `C(𝕊^{d-1})` and explicitly note that the paper does not
    extend injectivity to general `L¹(𝕊^{d-1})` densities or general empirical/Dirac/singular
    measures in Appendix C (`eq_of_ae_slicePushforward_withDensity_eq`,
    `eq_of_radonMeasure_withDensity_eq` in `RadonMeasures.lean`). In dimension `d = 2`,
    `lssot2_dim_two_eq_lcot2` and `lcot2_eq_zero_iff` / `CircularLCOTSpace` already yield full
    metricity on all Borel probability measures on `𝕊¹`.
  - *Polar totalization*: `sliceCoordProj U x` (`Defs.lean`) totalizes `P^U(x) = U^T x / ‖U^T x‖` on
    the polar subspace `U^⊥` (`slicePerp U`) to `defaultCirclePoint = (1, 0) ∈ 𝕊¹`; `{U | s ∈ U^⊥}`
    is null under `stiefelUniformMeasure` (`stiefelUniformMeasure_slicePerp_eq_zero`) and
    `{s | s ∈ U^⊥}` is null under `volume.toSphere` (`toSphere_slicePerp_eq_zero`).
- **Section 3.2 (`alg:lssot`), Appendix A, Appendix B, Appendix C, Appendix I**: Formalized in
  `RadonS2Coords.lean`, `RadonS2.lean`, `RadonGeneral.lean`, `RadonMeasures.lean`, and
  `GradientFlow.lean`, including the coarea-corrected measure Radon transform, disintegration,
  injectivity on continuous nonnegative spherical densities, and explicit gradient calculations.
- **Empirical sections (`Sections 3.3, 4`, and empirical appendices including `Appendices E, F`)**: Runtime plots, vMF
  clustering embeddings, cortical surface registration benchmarks, and ModelNet/SHREC point-cloud
  visualizations are empirical evaluations and figure visualizations rather than formal mathematical
  claims; the mathematical Figure 1 (`LSSOT_projection.pdf`) projection and polar multiplicity
  behavior are formalized in `Defs.lean`, `RadonS2Coords.lean`, and `RadonMeasures.lean`.

## Formalization Notes

Six local discrepancies in `arXiv_LSSOT.tex` (`arXiv:2411.06055v1`)
are resolved by compiling counterexamples and proved sharp repairs inside
`namespace Papers.arxiv_2411_06055` under standard Lean axioms, leaving all headline metric
theorems intact:

1. **Remark 3.2 (`arXiv_LSSOT.tex:292–297`, `arXiv:2411.06055v1`)**: The remark states that when
   `d = 2`, `P^U = I_2` for every `U ∈ V_2(ℝ^2)` and `\widehat{ν}^S(x, U) = \widehat{ν}^S(x, V)` for
   all `U, V ∈ V_2(ℝ^2)`. Because `V_2(ℝ^2) = O(2)`, the coordinate map `P^U(x) = U^T x / ‖U^T x‖`
   acts by `U^T ∈ O(2)` and depends nontrivially on `U`, as shown for `U = -I_2`, `V = I_2`, and
   `ν = δ_{(1, 0)}` in `Papers.arxiv_2411_06055.sliceCoordProj_and_lssotEmbedding_stiefelTwoNegId_ne`
   (`CircularMetric.lean`). The ambient great-circle projection does satisfy
   `greatCircleProj1 U x = x.1` (`greatCircleProj1_dim_two`), and full `O(2)`-invariance of `lcot2`
   (`lcot2_slicePushforward_dim_two`) still yields the exact headline identity
   `lssot2_dim_two_eq_lcot2`.
2. **Algorithm 1 (`arXiv_LSSOT.tex:332, 334`, `arXiv:2411.06055v1`)**: The pseudocode passes
   `\tilde{μ}_l^{proj}` in both slots of `LCOT_{\bar{μ}, 2}`, which evaluates to `0` even when
   `μ ≠ ν` (`Papers.arxiv_2411_06055.algLssot_literal_duplicate_zero`, `GradientFlow.lean`). The
   repaired estimator `algLssotEstimate` passes `\tilde{μ}_l^{proj}` and `\tilde{ν}_l^{proj}`
   (`algLssotEstimate_eq_sqrt_mcLssotLoss_of_lt_zero`).
3. **Appendix A.3 (`arXiv_LSSOT.tex:907–1006`, `arXiv:2411.06055v1`)**:
   - *Normalized semicircle weight (`arXiv_LSSOT.tex:907` vs. `964`)*: Line 907 integrates with
     weight `\sin(\mathrm{zen}(s))` along `\mathcal{SC}_{n_U}^\gamma`, whereas line 964 uses
     `\sin(\xi)` for `s = Q\Phi(0, \xi)`. For `f(s) = s_2^2` and `Q = \Psi(0, \pi/2, 0)`, these
     yield `1 / (6π)` and `1 / (3π)` respectively
     (`Papers.arxiv_2411_06055.semicircleTransformNorm_ne_semicircleTransformNormMat`,
     `RadonS2.lean`); both definitions are formalized separately (`semicircleTransformNorm`,
     `semicircleTransformNormMat`), while the unnormalized transforms agree identically
     (`semicircleTransformUnnorm_eq_mat`).
   - *Meridian antipodal sum vs. equatorial Funk transform (`arXiv_LSSOT.tex:937–945`)*: Line 943
     identifies `\mathcal{R}f(U, z) + \mathcal{R}f(U, -z)` with the equatorial Funk transform
     `\widetilde{\mathcal{R}}(n_U)` orthogonal to `n_U`. The union of opposite semicircles is the
     meridian great circle orthogonal to `planePerpVec U z`, giving `0` vs. `π` for `f(s) = s_2^2`,
     `U = [e_0, e_1]`, `z = e_0`
     (`Papers.arxiv_2411_06055.funkTransform_normalVec_ne_radonTransformUnweighted_add_neg`,
     `RadonS2.lean`). The sharp identity in all dimensions `d ≥ 2` is proved in
     `radonTransformUnweighted_add_neg_eq_funkTransform_planePerpVec`.
   - *Hielscher normalization factor (`arXiv_LSSOT.tex:974–983`)*: Line 977 writes
     `\mathcal{UW}f(Q) = \widetilde{\mathcal{UW}}f(S Q^T)` without the `(4π)⁻¹` factor separating
     lines 965 and 971 (`1/4 ≠ π` for `f ≡ 1`, `Q = I_3`, proved in
     `Papers.arxiv_2411_06055.exists_semicircleTransformUnnormMat_ne_hielscher`, `RadonS2.lean`).
     The exact relation `4π · 𝒰𝒲 f (Q) = 𝒰𝒲_H f (S Q^T)` is proved in
     `four_pi_mul_semicircleTransformUnnormMat_eq_hielscher` and
     `semicircleTransformUnnormMat_eq_inv_four_pi_mul_hielscher`.
4. **Equation (11) and Appendix C (`arXiv_LSSOT.tex:304, 1251, 1284–1287`, `arXiv:2411.06055v1`)**:
   Lines 918/1179 define `\mathcal{R}f(U, z)` without a Jacobian weight, while line 1251 (`eq:R*(g)`)
   and lines 304, 1284–1287 state adjointness with back-projection `\mathcal{R}^*` and the slice
   density law for `P^U_# μ_f`. Under the spherical coarea formula for `s ↦ U^T s / ‖U^T s‖`, pushing
   forward `volume.toSphere` introduces the weight `‖U^T s‖ = ⟨s, planeCircleVec U z⟩`. Without this
   factor, the constant probability density `f ≡ (4π)⁻¹` on `𝕊²` refutes both the unweighted adjoint
   identity (`Papers.arxiv_2411_06055.radonTransformUnweighted_adjoint_counterexample`,
   `RadonMeasures.lean`) and the unweighted slice-density claim
   (`Papers.arxiv_2411_06055.radonTransformUnweighted_not_density_of_slicePushforward`,
   `RadonMeasures.lean`). Using the coarea-weighted transform `radonTransformWeighted`
   (`Convex.weightedHemisphericalTransform`) restores the exact adjoint
   (`integral_radonTransformWeighted_mul_eq_integral_radonBackproj`), slice density law
   (`slicePushforward_withDensity_eq`), disintegration (`condKernel_radonMeasure_ae_eq_slicePushforward`,
   `lssot2_sq_eq_integral_condKernel`), and injectivity on continuous nonnegative densities
   (`eq_of_ae_slicePushforward_withDensity_eq`, `eq_of_radonMeasure_withDensity_eq`). Minor notation
   slips in the surrounding prose (`(d - 3)`-hemisphere for `(d - 2)`-hemisphere at L1200,
   `C(ℝ^{d-1})` for `C(𝕊^{d-1})` at L1240, `\psi(t, \theta)` for `\psi(U, z)` at L1278) are also
   normalized cleanly.
5. **Appendix D (`arXiv_LSSOT.tex:1334, 1356, 1358`, `arXiv:2411.06055v1`)**: Lines 1356 and 1358
   omit the square exponent on `LCOT_2(P^U_# ν_i, P^U_# ν_j)` inside the integral in the Minkowski
   derivation (and line 1334 writes `\mathcal{P}(𝕊^1)` for `\mathcal{P}(𝕊^{d-1})`). For `d = 2` and
   Dirac masses at `(1, 0)` and `(0, 1)`, `LSSOT_2 = 1/4 ≠ 1/2 = √(∫ LCOT_2 dσ)`
   (`Papers.arxiv_2411_06055.exists_lssot2_ne_sqrt_integral_lcot2`, `MainTheorem.lean`);
   `lssot2_triangle` proves the triangle inequality cleanly in `L^2(V_2(ℝ^d), σ)`.
6. **Appendix I (`arXiv_LSSOT.tex:1586–1660`, `arXiv:2411.06055v1`)**: Several display formulas
   contain literal algebraic misstatements, each refuted in `GradientFlow.lean` alongside the sharp
   formula:
   - `eq:tangent_V` (`L1586`) writes `ZX + XZ = 0` instead of `Z^T X + X^T Z = 0`
     (`Papers.arxiv_2411_06055.stiefelTangent_literal_ZX_add_XZ_counterexample`; sharp
     characterization: `Matrix.mem_stiefelTangentSubspace_iff`; `eq:gradient_descent_St` at `L1607`
     similarly uses `\nabla_E F(X)^T` in `stiefelEulerStep` / `stiefelPolarStep`).
   - Tangent projection prose (`L1619`) describes `g - x(g^T x)` as projecting `x` rather than `g`
     onto `x^⊥` (`Papers.arxiv_2411_06055.sphereTangentProj_literal_prose_counterexample`; sharp
     projection: `starProjection_orthogonal_span_singleton`, `inner_sphereTangentProj_self`).
   - `eq:C(X)_2` (`L1646`) writes `h(θ_t^T x_i - θ_t^T y_j)` with `h(r) = \min(r, 1 - r)` instead of
     `h(|r|)^2`, yielding `-1 < 0` on antipodal points (`Papers.arxiv_2411_06055.literal_L1646_negative`;
     sharp loss: `circleModTransportLoss`, alongside normalized quantile displays for `L1633, 1639`).
   - `eq:Gradient_C(X)` (`L1651–1653`) gives `-2r` instead of `2(r - \mathrm{sgn}(r))` on the
     wrap-around branch (`-3/2 ≠ -1/2` at `r = 3/4`, proved in
     `Papers.arxiv_2411_06055.literal_L1653_deriv_ne`; sharp gradients:
     `hasFDerivAt_circleModTransportLoss`, `hasGradientAt_circleModTransportLoss_update`).
   - `eq:GD_LSSOT` (`L1660`) writes `X - (X - X(\nabla_E C(X)^T X))`, omitting the step size `η` and
     Euclidean gradient term and collapsing to `0` when `\nabla_E C(X)^T X = 0`
     (`Papers.arxiv_2411_06055.literal_L1660_gd_step_ne`; sharp step: `stiefelEulerStep` /
     `sphereRiemannianGDStep`).
