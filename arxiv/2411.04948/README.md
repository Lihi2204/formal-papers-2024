# On the Nonlinear Eshelby Inclusion Problem and its Isomorphic Growth Limit (`arXiv:2411.04948v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **J. E. Bonavia, S. Chockalingam, and T. Cohen**, *"On the Nonlinear Eshelby Inclusion Problem and its Isomorphic Growth Limit"* (`arXiv:2411.04948v1`).

## Source & Attribution

- **Title**: *On the Nonlinear Eshelby Inclusion Problem and its Isomorphic Growth Limit*
- **Author(s)**: J. E. Bonavia, S. Chockalingam, T. Cohen
- **Copyright**: Copyright © 2024 J. E. Bonavia, S. Chockalingam, T. Cohen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.04948 (`arXiv:2411.04948v1`); arXiv cond-mat.soft (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axiom profile**: All declarations inside `namespace Papers.arxiv_2411_04948` are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero unproved gaps and zero external axioms.
- **Mathematical scope**: Covers all analytical definitions, derivations, theorems, propositions, and proofs across Sections 1–5 and Appendices A–B of `arXiv:2411.04948v1`. Empirical finite-element simulations and plotted curves (Sections 3–4 and Appendix C) are numerical visualizations rather than analytical theorems and are not formalized as plotted data tables; the closed-form analytical expressions, energy comparisons, lower bounds, root classifications, and asymptotic power laws underlying those curves are proved.
- **Formalization notes & repairs**: Three localized discrepancies identified in the compiled LaTeX source are explicitly demonstrated via counterexample theorems on genuine carriers and accompanied by their exact repaired formulas and downstream proofs in [Formalization Notes](#formalization-notes).

## Module Map

Root umbrella module: [`Papers/arxiv_2411_04948.lean`](Papers/arxiv_2411_04948/).

| Module | Source Coverage | Main Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2411_04948/Defs.lean) | Sections 2–4 core definitions (Eqs. (1), (5)–(7), (10), (13)–(17), (27)–(28), (30), (34), (39), (42)–(47)) | `ellipsoidQuad`, `inclusionRegion`, `matrixRegion`, `ellipsoidalDeform`, `leftCauchyGreen`, `neoHookeanEnergy`, `neoHookeanCauchyStress`, `gammaCapital`, `isoPsiTotal`, `isoSpheroidPoly` |
| [`Kinematics.lean`](Papers/arxiv_2411_04948/Kinematics.lean) | Sections 2 and 3.1–3.5 (Eqs. (1)–(28), (34)) | `volume_inclusionRegion`, `det_F_eq_det_Fstar_of_isVolumePreserving`, `uniform_inclusion_alpha`, `elastic_deformGrad_inclusion_uniform`, `uniform_pressure_of_equilibrium_inclusion`, `matrix_alpha_ode`, `erratum1_counterexample`, `det_deformationMatrix_ellipsoidalDeform`, `generalizedAspect_*` |
| [`SurfaceCalculus.lean`](Papers/arxiv_2411_04948/SurfaceCalculus.lean) | Section 3.5 (Eqs. (35)–(37)) & Appendices A–B (Eqs. (A.3), (A.7), (B.3), (B.7); `μHE[2]`) | `unitSphereParam`, `ellipsoidSurfParam`, `ellipsoidOutwardNormal`, `normDet_fderiv_ellipsoidSurfParam`, `surfaceIntegral_ellipsoid_of_continuousOn`, `ellipsoid_normal_dot_dxdJStar_eq_inclusionVolume`, `pressure_eq_genqEq_of_powerBalance` |
| [`SpheroidSolution.lean`](Papers/arxiv_2411_04948/SpheroidSolution.lean) | Section 3.6 (Eqs. (38a)–(38d)) & Appendix A (Eqs. (A.1a)–(A.5)) | `spheroidPhi`, `spheroidAlpha`, `hasDerivAt_log_spheroidAlpha`, `volumeIntegral_spheroidMatrix_eq`, `firstInvariant_spheroidInclusion`, `firstInvariant_spheroidMatrix`, `spheroidTotalFreeEnergy_eq_PsiSpheroid` |
| [`SpheroidPressure.lean`](Papers/arxiv_2411_04948/SpheroidPressure.lean) | Section 3.6 (Eqs. (38c), (38f)) & Appendix A (Eqs. (A.6)–(A.11)) | `spheroidDeformedAspect`, `spheroidSurfParam`, `hasDerivAt_spheroidSurfParam_JStar`, `spheroidOutwardNormal_parallel_cross`, `spheroidBn_surface_integral_eq`, `spheroidPressure_eq` |
| [`IsomorphicLimit.lean`](Papers/arxiv_2411_04948/IsomorphicLimit.lean) | Sections 4.1–4.2 (Eqs. (40)–(42)) & Appendix B (Eqs. (B.1a)–(B.5)) | `isoMatrixAlpha`, `tendsto_matrixAlphaODE_ratio_iso`, `tensorInvariant1_isoMatrixFe_eq`, `erratum2_printedI1MatIso_ne`, `erratum2_printedI1MatIso_anisotropic_integral_eq_zero`, `isoMatrixEnergy_closed_form`, `tendsto_normalized_isoTotalEnergy` |
| [`IsomorphicPressure.lean`](Papers/arxiv_2411_04948/IsomorphicPressure.lean) | Section 4.2 (Eqs. (42)–(43)) & Appendix B (Eqs. (B.6)–(B.12)) | `isoBn_surface_integral_eq_zero`, `isoNormalFlux_eq_inclusionVolume`, `isoFinitePressure_eq_of_powerBalance`, `tendsto_isoPressure_eq`, `isoPressure_ge_five_halves`, `erratum3_sphere_unique_minimizer`, `hasFDerivAt_isoPsiTotal_one_one_iff`, `exists_nonSpherical_minimizer` |
| [`SpheroidIsomorphic.lean`](Papers/arxiv_2411_04948/SpheroidIsomorphic.lean) | Sections 4.3 and 5 (Eqs. (44)–(47)) | `isoSpheroidAspectRatio`, `isoSpheroidPsiTotal_strictMin`, `strictMonoOn_isoSpheroidAspectRatio`, `isoSpheroidAspectRatio_oblate_mem_Ioo`, `isoSpheroidAspectRatio_prolate_mem_Ioo`, `tendsto_isoSpheroidAspectRatio_atTop`, `tendsto_isoSpheroidPressureRatio_nhdsGT_zero` |

## Canonical Shared Carriers

All results are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers rather than paper-local proxies:

- Ambient 3D Euclidean space: `EuclideanSpace ℝ (Fin 3)` (`Mathlib.Analysis.InnerProductSpace.PiL2`).
- Kinematics & strain tensors: `Matrix.deformationMatrix`, `Matrix.infinitesimalStrain`, and `Matrix.rightCauchyGreen` (`PaperLib.Analysis.Matrix.ContinuumStrain`).
- Constitutive tensors & invariants: `Elasticity.deviatoric` (`PaperLib.Analysis.Elasticity.WalpoleProjector`), `Elasticity.tensorInvariant1` and `Elasticity.tensorInvariant2` (`PaperLib.Analysis.Elasticity.TensorInvariants`), `Elasticity.IsVolumePreserving` and `Elasticity.neoHookeanEnergy` (`PaperLib.Analysis.Elasticity.IncompressibleKinematics`).
- Surface & volume measures: `EuclideanSpace.volume_closedBall_fin_three` (`Mathlib`) and `TauCeti.integral_image_eq_integral_normDet_fderiv_smul` with 2-dimensional Hausdorff measure `μHE[2]` (`TauCeti.MeasureTheory.Function.AreaFormula.Integral`).

## Formalization Notes

This note documents three mathematical discrepancies verified in the compiled LaTeX source of J. E. Bonavia, S. Chockalingam, and T. Cohen, *"On the Nonlinear Eshelby Inclusion Problem and its Isomorphic Growth Limit"* (`arXiv:2411.04948v1`). Each entry records the compiled source location, a formally verified counterexample on genuine Euclidean carriers, and the exact repaired statement used throughout [`Papers/arxiv_2411_04948/`](README.md).

All disproofs and repaired theorems hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Missing `A₁² Λ²` Normalization in Ellipsoidal Foliation Derivatives (Section 3.2, Eqs. (16)–(18) and (26))

- **Compiled source**: Section 3.2, Eqs. (16), (17), (18), and (26).
- **Discrepancy**: From the implicit foliation equation (Section 3, Eq. (5)), `(X₁ / (A₁ Λ))² + (X₂ / (A₁ Λ Φ₂(Λ)))² + (X₃ / (A₁ Λ Φ₃(Λ)))² = 1`, implicit differentiation yields
  $$\frac{\partial \Lambda}{\partial X_k} = \frac{X_k / \Phi_k(\Lambda)^2}{A_1^2 \Lambda \Gamma}, \qquad \Gamma = 1 + \gamma_2 \frac{X_2^2}{A_1^2 \Lambda^2 \Phi_2(\Lambda)^2} + \gamma_3 \frac{X_3^2}{A_1^2 \Lambda^2 \Phi_3(\Lambda)^2}.$$
  The compiled source omits the factor `A₁² Λ²` in the denominator of `X_j² / Φ_j²` inside both Eq. (17) (`Γ`) and Eq. (18) (`J = det F`), and prints `A²` instead of `A₁²` in Eqs. (16) and (26). (Subsequent Eqs. (19a)–(19c) specialize to the principal axes where `X_j² / (A₁² Λ² Φ_j²) = 1`, so those specialized equations are unaffected.)
- **Formal counterexample**: `Papers.arxiv_2411_04948.erratum1_counterexample` in [`Kinematics.lean`](Papers/arxiv_2411_04948/Kinematics.lean) constructs an explicit foliation at `A₁ = 2`, `X = WithLp.toLp 2 ![0, 2, 0]` (1-based Cartesian coordinates `(X₁, X₂, X₃) = (0, 2, 0)`, i.e., 0-based `Fin 3` entry `X 1 = 2`), `Λ(X) = 1`, `Φ₂(l) = Φ₃(l) = φ₂(l) = l`, `φ₃ = 1`, `α = 1`, proves the implicit ellipsoid equation holds on the entire open ball `Metric.ball X 1`, and shows:
  - `Γtrue = 2` whereas the unnormalized printed formula `gammaCapitalUnnorm` equals `5` (`Γtrue ≠ Γunnorm`);
  - along the second Cartesian basis direction `e₂ = EuclideanSpace.basisFun (Fin 3) ℝ 1` (with `X 1 = X₂ = 2`), `fderiv ℝ Λ X (EuclideanSpace.basisFun (Fin 3) ℝ 1)` matches `(X 1 / Φ₂(Λ X)²) / (A₁² Λ X Γtrue) = (X₂ / Φ₂(Λ X)²) / (A₁² Λ X Γtrue) = 1 / 4`, disagreeing with the unnormalized expression using `Γunnorm` (`1 / 10`);
  - `det F = 1 / 2` whereas the printed unnormalized `Junnorm` equals `4 / 5`.
- **Repaired theorems**: `Papers.arxiv_2411_04948.fderiv_ellipsoidParam_basisFun`, `Papers.arxiv_2411_04948.deformationMatrix_ellipsoidalDeform`, and `Papers.arxiv_2411_04948.det_deformationMatrix_ellipsoidalDeform` in [`Kinematics.lean`](Papers/arxiv_2411_04948/Kinematics.lean).

---

### 2. Linear vs. Quadratic Spatial Terms in Matrix First Invariant `I₁` (Appendix B, Eq. (B.4b))

- **Compiled source**: Appendix B, Eq. (B.4b).
- **Discrepancy**: The compiled formula for `I₁ = tr(B)` inside the matrix in the isomorphic growth limit prints linear spatial products and mismatched aspect/length powers:
  $$\left[\frac{(\varphi_{\propto 2}^2 - 1)^2}{\varphi_{\propto 2}^3} X_1 X_2 + \frac{(\varphi_{\propto 3}^2 - 1)^2}{\varphi_{\propto 3}^3} X_1 X_3 + \left(\frac{\varphi_{\propto 2}}{\varphi_{\propto 3}} - \frac{\varphi_{\propto 3}}{\varphi_{\propto 2}}\right)^2 \frac{X_2 X_3}{\varphi_{\propto 2}\varphi_{\propto 3}}\right]\frac{(\lambda - \bar{\lambda})^2}{A_1^2 \Lambda^2} + \left(2\bar{\lambda}^2 + \frac{1}{\bar{\lambda}^4}\right).$$
  The exact identity obtained by expanding `tr(F^e (F^e)^T)` has quadratic spatial products, fourth/second powers of the aspect ratios, and `A₁⁴ Λ⁴` in the denominator:
  $$I_1 = \left[\frac{(\varphi_{\propto 2}^2 - 1)^2}{\varphi_{\propto 2}^4} X_1^2 X_2^2 + \frac{(\varphi_{\propto 3}^2 - 1)^2}{\varphi_{\propto 3}^4} X_1^2 X_3^2 + \left(\frac{\varphi_{\propto 2}}{\varphi_{\propto 3}} - \frac{\varphi_{\propto 3}}{\varphi_{\propto 2}}\right)^2 \frac{X_2^2 X_3^2}{\varphi_{\propto 2}^2 \varphi_{\propto 3}^2}\right]\frac{(\lambda - \bar{\lambda})^2}{A_1^4 \Lambda^4} + \left(2\bar{\lambda}^2 + \frac{1}{\bar{\lambda}^4}\right).$$
- **Formal counterexample**: `Papers.arxiv_2411_04948.erratum2_printedI1MatIso_ne` in [`IsomorphicLimit.lean`](Papers/arxiv_2411_04948/IsomorphicLimit.lean) evaluates both expressions at `A₁ = 1`, `φ_∝2 = 2`, `φ_∝3 = 1`, `Δ = 1`, and `X = ![1, -1, 0] ∈ matrixRegion 1 2 1`, proving `printedI1MatIso < Elasticity.tensorInvariant1 (leftCauchyGreen (Matrix.deformationMatrix (isoMatrixDeform 1 1 2 1) X))`.
- **Downstream impact and repair**: As proved in `Papers.arxiv_2411_04948.erratum2_printedI1MatIso_anisotropic_integral_eq_zero`, the printed linear cross-terms integrate to `0` over spherical angles `(u, v) ∈ (0, 2π) × (0, π)`. Integrating the exact quadratic expression (`Papers.arxiv_2411_04948.tensorInvariant1_isoMatrixFe_eq`) with Jacobian weight `sin v` over `(u, v) ∈ (0, 2π) × (0, π)` (`sphere_trig_integrals`, Appendix B, Eq. (B.5)) yields `(4π / 15) * ((φ_∝2² - 1)² / φ_∝2² + (φ_∝3² - 1)² / φ_∝3² + (φ_∝2 / φ_∝3 - φ_∝3 / φ_∝2)²)`, corresponding to the spherical average `1 / 15` over solid angle `4π` and, after radial integration and `V*`-normalization, to the anisotropic coefficient `1 / 5` in `isoPsiTotal` (Section 4.2, Eq. (42)).

---

### 3. Non-Spherical Minimizer Criterion and Dangling Appendix Reference (Section 4.2)

- **Compiled source**: Section 4.2 (paragraph immediately following Eq. (42)).
- **Discrepancy**: The compiled prose states: *"In Appendix C it is further shown that as long as $\Phi_{02} \neq 0$ or $\Phi_{03} \neq 0$ there exists a non-spherical shape which minimizes the total free energy of the system."* Two issues occur in this sentence:
  1. **Hypothesis mismatch**: Every valid initial ellipsoid already satisfies `Φ₀₂ > 0` and `Φ₀₃ > 0`, so `Φ₀₂ ≠ 0 ∨ Φ₀₃ ≠ 0` holds for an initially spherical inclusion `(Φ₀₂, Φ₀₃) = (1, 1)`. For `(Φ₀₂, Φ₀₃) = (1, 1)`, however, no non-spherical shape minimizes the total free energy: the spherical state `(φ_∝2, φ_∝3) = (1, 1)` is the strict global minimizer. The intended criterion is non-sphericity of the initial inclusion: `Φ₀₂ ≠ 1 ∨ Φ₀₃ ≠ 1`.
  2. **Dangling reference**: Appendix C (*Additional Figures*) contains only figures (no mathematical proof of the existence theorem).
- **Formal counterexample**: `Papers.arxiv_2411_04948.erratum3_sphere_unique_minimizer` in [`IsomorphicPressure.lean`](Papers/arxiv_2411_04948/IsomorphicPressure.lean) proves that for `(Φ₀₂, Φ₀₃) = (1, 1)` and all `φ₂, φ₃ > 0`, `5 ≤ isoPsiTotal 1 1 φ₂ φ₃` with `isoPsiTotal 1 1 φ₂ φ₃ = 5 ↔ φ₂ = 1 ∧ φ₃ = 1`.
- **Repaired theorems**: In [`IsomorphicPressure.lean`](Papers/arxiv_2411_04948/IsomorphicPressure.lean), `Papers.arxiv_2411_04948.hasFDerivAt_isoPsiTotal_one_one_iff` proves that `(1, 1)` is a stationary point of `isoPsiTotal Φ₀₂ Φ₀₃` iff `Φ₀₂ = 1 ∧ Φ₀₃ = 1`, and `Papers.arxiv_2411_04948.exists_nonSpherical_minimizer` gives a self-contained compactness and first-derivative proof that whenever `0 < Φ₀₂`, `0 < Φ₀₃`, and `Φ₀₂ ≠ 1 ∨ Φ₀₃ ≠ 1`, a global minimizer `(φ₂*, φ₃*) ≠ (1, 1)` exists with strictly lower free energy than `(1, 1)` and strictly supercritical isomorphic pressure `5 / 2 < isoPressureRatio φ₂* φ₃*`.
