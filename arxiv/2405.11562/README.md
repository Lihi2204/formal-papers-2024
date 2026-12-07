# `arxiv-2405.11562`: On the restriction of various Laplace operators on submanifolds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in Jukka Tuomela, *"On the restriction of various Laplace operators on submanifolds"* (`arXiv:2405.11562v1`, `laplace.tex`), together with Lean 4 counterexamples on genuine carriers and sharp repaired/generalized statements inside `namespace Papers.arxiv_2405_11562`.

### 1. Curved-Ambient Gauss Equation (Section 2.1 Eq. (6), Lemma 5.2, Eq. (19), Eq. (12), Theorem 5.5, Theorem 5.6)

- **Source statement (`arXiv:2405.11562v1`)**: Eq. (6) writes `κ = t₁₁ t₂₂ - t₁₂²` for the Gaussian curvature `κ` defined via `dω^z_{12} = κ Ξ` without restricting to flat ambient `3`-manifolds, and subsequent steps in Lemma 5.2, Eq. (19), Eq. (12), Theorem 5.5, and Theorem 5.6 substitute `κ g` into `-S² = (t₁₁ t₂₂ - t₁₂²) g - 2 H S`. (Separately, the intermediate display in the proof of Lemma 5.2 prints `+ (t₁₁ + t₂₂)(...)` before restoring the correct `- 2 H S v`.)
- **Counterexample**: [`Papers.arxiv_2405_11562.sphere_prod_real_adaptedFrame_and_extrinsic_ne_gaussianCurvature`](Papers/arxiv_2405_11562/NormalAndCodazzi.lean) proves that near any point of `S² ↪ S² × ℝ`, the adapted frame with `b³ = (0, 1)` satisfies `t₁₁ = t₁₂ = t₂₂ = 0` and `extrinsicGaussianCurvature = 0`, whereas `gaussianCurvature = 1` (`Ω₁₂(b¹, b²) = 1`).
- **Formalization**: [`gaussianCurvature_eq_curvatureForm_add_extrinsic`](Papers/arxiv_2405_11562/SecondFundamentalForm.lean) proves `κ = Ω₁₂(b¹, b²) + (t₁₁ t₂₂ - t₁₂²)`, specializing to `κ = t₁₁ t₂₂ - t₁₂²` when `M₀` is flat ([`gaussianCurvature_eq_extrinsic_of_flat`](Papers/arxiv_2405_11562/SecondFundamentalForm.lean)). General curved-ambient decompositions using `extrinsicGaussianCurvature` and flat/zero-curvature specializations (`*_of_curvatureForm_zero`) are formalized in [`TangentialBochner.lean`](Papers/arxiv_2405_11562/TangentialBochner.lean), [`BochnerDecomposition.lean`](Papers/arxiv_2405_11562/BochnerDecomposition.lean), and [`BochnerDecomposition/DivFree.lean`](Papers/arxiv_2405_11562/BochnerDecomposition/DivFree.lean).

### 2. Steady Navier–Stokes Special Solutions, Item (ii) (Section 2.2, Eq. (8))

- **Source statement (`arXiv:2405.11562v1`)**: Section 2.2, item (ii) states without compactness or closedness hypotheses that any divergence-free harmonic vector field (`Δ_H u = 0`, `div(u) = 0`) solves the steady Navier–Stokes equations (Eq. (8)) with `β = -1` and `p = -½ g(u, u)`.
- **Counterexample**: [`Papers.arxiv_2405_11562.not_isSteadyNavierStokesSol_neg_one_euclideanRotField`](Papers/arxiv_2405_11562/DiffusionOperators/NavierStokesWitnesses.lean) proves that `euclideanRotField` (`u(x₀, x₁) = (-x₁, x₀)`) on `ℝ²` is smooth, divergence-free, and Hodge-harmonic (`Δ_H u = 0`), yet fails `-A_{-1} u + ∇_u u + grad(-½ ‖u‖²) = 0`.
- **Formalization**: Section 2.2 holds whenever `d(u^♭) = 0` ([`isSteadyNavierStokesSol_neg_one_of_mextDeriv_eq_zero`](Papers/arxiv_2405_11562/DiffusionOperators/NavierStokes.lean)), and unconditionally when `u` is compactly supported on a boundaryless σ-compact oriented Riemannian manifold ([`IsHarmonicField.isSteadyNavierStokesSol_neg_one_of_hasCompactSupport`](Papers/arxiv_2405_11562/DiffusionOperators/NavierStokes.lean)) or when `M` is compact and boundaryless ([`IsHarmonicField.isSteadyNavierStokesSol_neg_one_of_compactSpace`](Papers/arxiv_2405_11562/DiffusionOperators/NavierStokes.lean)).

### 3. Coefficient of `u^j_3` in `c_j - d_j` on the Biaxial Ellipsoid (Section 3)

- **Source statement (`arXiv:2405.11562v1`)**: Section 3 prints the coefficient of `u^j_3 = ∂_{y₃}(u^j ∘ ψ)` inside `c_j - d_j` along the biaxial ellipsoid as `(sin²(2 y₂) (a² - 1)²) / (4 λ² a²)`.
- **Counterexample**: [`Papers.arxiv_2405_11562.ellipsoid_c_sub_d_sphere_counterexample`](Papers/arxiv_2405_11562/EllipsoidFrames/BochnerAndExamples.lean) instantiates the unit sphere `a = 1` at `z = (0, π / 2)` with `u(x) = (‖x‖² - 1)(-x₁, x₀, 0)` (so `u|_M = 0`), where the printed factor `(sin²(2 z₂) (a² - 1)²) / (4 λ² a²) · u⁰_3` evaluates to `0`, while `u⁰_3 = 2` and `c₀ - d₀ = 4 ≠ 0`.
- **Formalization**: [`ellipsoid_c_sub_d_eq`](Papers/arxiv_2405_11562/EllipsoidFrames/BochnerAndExamples.lean) and [`ellipsoid_neg_two_meanCurvature_mul_lam_div_a`](Papers/arxiv_2405_11562/EllipsoidFrames/BochnerAndExamples.lean) show that the true `u^j_3` coefficient in `c_j - d_j` is `-2 H (λ / a) = 1 / a² + 1 / λ²`, whereas [`ellipsoid_d_u3_coeff_eq`](Papers/arxiv_2405_11562/EllipsoidFrames/BochnerAndExamples.lean) shows that `(sin²(2 z₂) (a² - 1)²) / (4 λ² a²)` is the `u^j_3` coefficient inside `d_j` itself.

### 4. Missing `y₃` Factor in the Ellipsoid Ambient Divergence-Free PDE (Section 4)

- **Source statement (`arXiv:2405.11562v1`)**: Section 4 writes the right-hand side of the ambient `div(u) = 0` PDE in spherical coordinates `(y₁, y₂, y₃)` for `u¹ = a y₁ / λ`, `u² = -y₂ / sin y₂` as `((a² - 1) cos(y₂) y₂) / λ³`, omitting `y₃` in the denominator.
- **Counterexample**: [`Papers.arxiv_2405_11562.ellipsoid_divFree_ambient_pde_counterexample`](Papers/arxiv_2405_11562/EllipsoidFrames/DivAndCurlExamples.lean) constructs for `a = 2` and `y = (0, π / 4, 2)` (`y₃ = 2 ≠ 1`) a smooth ambient vector field `u` satisfying `u¹ ∘ ψ = a y₁ / λ` and `u² ∘ ψ = -y₂ / sin y₂` near `y` with `div(u)(ψ y) = 0`, where the PDE left-hand side equals `((a² - 1) cos(y₂) y₂) / (2 λ³) ≠ ((a² - 1) cos(y₂) y₂) / λ³`.
- **Formalization**: [`ellipsoid_divFree_ambient_pde`](Papers/arxiv_2405_11562/EllipsoidFrames/DivAndCurlExamples.lean) proves the exact ambient PDE with right-hand side `((a² - 1) cos(y₂) y₂) / (y₃ λ³)`, and [`ellipsoid_divFree_ambient_pde_on_surface`](Papers/arxiv_2405_11562/EllipsoidFrames/DivAndCurlExamples.lean) recovers the printed expression along the ellipsoid surface `y₃ = 1`.

### 5. Surface Vorticity Vanishing in Lemma 4.3 (Section 4, Eq. (15))

- **Source statement (`arXiv:2405.11562v1`)**: Lemma 4.3 (Eq. (15)) states without compactness or closedness hypotheses that if an ambient vector field `u` is harmonic and divergence-free on `M₀`, then the tangential restriction `v` satisfies `rot(v) = 0`.
- **Counterexample**: [`Papers.arxiv_2405_11562.noncompact_R3_harmonic_divFree_rot2D_ne_zero`](Papers/arxiv_2405_11562/SurfaceVorticity.lean) proves that on `M = ℝ² ↪ ℝ³`, the `f`-related fields `v(z) = (-z₁, z₀)` and `u(y) = (-y₁, y₀, 0)` satisfy `div(u) = 0` and `Δ_H u = 0` everywhere on `ℝ³`, yet `rot(v)(z) = 2 ≠ 0` everywhere on `ℝ²`.
- **Formalization**: `rot(v) = 0` holds when `d(u^♭) = 0` ([`rot2D_eq_zero_of_mextDeriv_flatForm_eq_zero`](Papers/arxiv_2405_11562/SurfaceVorticity/Basic.lean)), when `u` has compact support on a boundaryless σ-compact oriented manifold `M₀` ([`rot2D_eq_zero_of_isHarmonicField_hasCompactSupport`](Papers/arxiv_2405_11562/SurfaceVorticity/Basic.lean)), or when `M₀` is compact and boundaryless ([`rot2D_eq_zero_of_isHarmonicField_compactSpace`](Papers/arxiv_2405_11562/SurfaceVorticity/Basic.lean)).

### 6. Missing `±γ₃` Terms in Tangential Curl Equations and Theorem 4.5 Proof (Section 4, Eq. (16))

- **Source statement (`arXiv:2405.11562v1`)**: The proof of Theorem 4.5 (Eq. (16)) writes `g₀(curl(u), b¹) = t₁₂ u¹ + t₂₂ u² - b³(u²)` and `g₀(curl(u), b²) = -t₁₁ u¹ - t₁₂ u² + b³(u¹)`, omitting the `ω₁₂(b³) = γ₃` contributions from `θ¹ ∧ d(u^♭)` and `θ² ∧ d(u^♭)`.
- **Counterexample**: [`Papers.arxiv_2405_11562.twistedPlane_curl3D_counterexample`](Papers/arxiv_2405_11562/SurfaceVorticity.lean) constructs an adapted orthonormal frame `twistedPlaneFrame` on `{y₂ = 0} ⊂ ℝ³` with `t₁₁ = t₁₂ = t₂₂ = 0` and `γ₃ = 1` at `0`, showing that `u = b¹` satisfies the unadjusted normal-derivative equations at `0` while `curl(u)(0) ≠ rot(v)(0) b³(0)`.
- **Formalization**: [`AdaptedOrthonormalFrameOn.inner_curl3D_b0_eq`](Papers/arxiv_2405_11562/SurfaceVorticity/TangentialCurl.lean), [`AdaptedOrthonormalFrameOn.inner_curl3D_b1_eq`](Papers/arxiv_2405_11562/SurfaceVorticity/TangentialCurl.lean), [`AdaptedOrthonormalFrameOn.curl3D_eq_rot2D_smul_b2_iff`](Papers/arxiv_2405_11562/SurfaceVorticity/TangentialCurl.lean), and [`AdaptedOrthonormalFrameOn.curl3D_and_divergence_eq_iff`](Papers/arxiv_2405_11562/SurfaceVorticity/TangentialCurl.lean) prove the exact formulas with `t₁₂ + γ₃` and `t₁₂ - γ₃` (together with `*_of_gamma_two_eq_zero` specializations when `γ₃ = 0`), and [`Extensions.lean`](Papers/arxiv_2405_11562/Extensions.lean) proves the full Theorem 4.5 extension claims using this repaired system.

### 7. Definiteness of `P = κ g - 2 H S` (Section 5)

- **Source statement (`arXiv:2405.11562v1`)**: Following the definition of `P` in Section 5 (after Lemma 5.2), the paper remarks: `"Note that P is negative definite."`
- **Counterexamples**:
  - **Curved ambient**: [`Papers.arxiv_2405_11562.sphere_prod_real_neg_thirdFundForm_pos`](Papers/arxiv_2405_11562/TangentialBochner/Operators.lean) shows that on `S² ↪ S² × ℝ` (`t₁₁ = t₁₂ = t₂₂ = 0`, `H = 0`, `κ = 1`), `P(u, u) = ‖u‖² > 0` for all `u ≠ 0` (strictly positive definite).
  - **Flat ambient**: [`Papers.arxiv_2405_11562.flatPlane_neg_thirdFundForm_eq_zero`](Papers/arxiv_2405_11562/TangentialBochner/Operators.lean) shows that on the flat plane `ℝ² ↪ ℝ³` (`Ω₁₂(b¹, b²) = 0`, `t₁₁ = t₁₂ = t₂₂ = 0`), `P(u, u) = 0` identically.
- **Formalization**: [`AdaptedOrthonormalFrameOn.thirdFundForm_eq_inner_shapeOp_sub_curvatureForm`](Papers/arxiv_2405_11562/TangentialBochner/Operators.lean) proves `P(u, v) = -⟪S u, S v⟫ + Ω₁₂(b¹, b²) ⟪u, v⟫`. When `Ω₁₂(b¹, b²) = 0` (in particular when `M₀` is flat), `P(u, u) = -‖S u‖² ≤ 0` is negative semidefinite ([`AdaptedOrthonormalFrameOn.neg_thirdFundForm_self_nonpos`](Papers/arxiv_2405_11562/TangentialBochner/Operators.lean)), and is strictly negative definite when `extrinsicGaussianCurvature ≠ 0` ([`AdaptedOrthonormalFrameOn.neg_thirdFundForm_self_neg`](Papers/arxiv_2405_11562/TangentialBochner/Operators.lean)).

## Source & Attribution

- **Title**: *On the restriction of various Laplace operators on submanifolds*
- **Author(s)**: Jukka Tuomela
- **Copyright**: Copyright © 2024 Jukka Tuomela (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11562v1 (`arXiv:2405.11562v1`); arXiv math.AP (2024-05-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository entry formalizes all mathematical definitions, moving-frame computations, lemmas, propositions, theorems, corollaries, and explicit Euclidean/ellipsoid/sphere examples in Sections 2–5 of `laplace.tex` (`arXiv:2405.11562v1`). All declarations live inside `namespace Papers.arxiv_2405_11562` and are proved exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on shared Riemannian geometry, differential form, covariant derivative, Hodge star, divergence, and ellipsoid carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.Geometry.Riemannian.{IsometricEmbedding,CodimOneGauss,EllipsoidGeometry}`).

Several statements and intermediate displays in `arXiv:2405.11562v1` omit ambient flatness, closedness/compactness, `γ₃`, `y₃`, or definiteness side conditions, or contain algebraic sign/coefficient swaps. For every such point, the formalization proves an explicit genuine-carrier counterexample under the printed hypotheses alongside the sharp repaired and general theorems; see `## Formalization Notes`.

## Module Map

| Module (`Papers.arxiv_2405_11562.*`) | Paper Coverage (`laplace.tex`) |
|---|---|
| `AdaptedFrame`, `FrameExistence` | §2.1: adapted orthonormal frames `{b¹, b², b³}` / `{b_z¹, b_z²}`, coframes `θʲ`, volume forms `Ξ₀`, `Ξ`, and local existence |
| `StructureEquations` | §2.1: connection forms `ω_{ij}`, `ω^z_{ij}`, curvature forms `Ω_{ij}`, `Ω^z_{ij}`, Cartan 1st/2nd structure equations (Eq. (1), Eq. (2), Eq. (7)), `dω^z_{12} = κ Ξ` |
| `SecondFundamentalForm` | §2.1, §5: `secondFundForm`, `shapeOp`, Gauss & Weingarten equations (Eq. (3), Eq. (4)), `t_{ij}`, `α_j`, `γ_j` (Eq. (5)), `H`, `S_adj`, `[b_z¹, b_z²]`, curved/flat Gauss equation (Eq. (6)) |
| `NormalAndCodazzi` | §2.1, §4: `X₃`, `q`, `ρ`, `\overline{∇}_{b³} u` (Eq. (17)), Codazzi equations (Eq. (18)), `S² ↪ S² × ℝ` Gauss-equation counterexample |
| `DiffusionOperators.*` (`Operators`, `Identities`, `EnergyEstimate`, `NavierStokes`, `NavierStokesWitnesses`) | §2.2: `♭`, `♯`, `div = -δ♭`, `Δ_B`, `Ri`, `Δ_H`, `L`, `A_β`, Weitzenböck (`Δ_H = Δ_B - Ri`), `L²` energy estimate (`|β| ≤ 1`), Navier–Stokes (Eq. (8)) items (i)–(iii), `ℝ²`/`S²` witnesses & sharpness |
| `VorticityAndDivergence` | §3–§4: `f^* ♭ π(X) = f^* ♭ X`, frame divergence, compatibility condition (Eq. (13)), Corollary 4.6 |
| `SurfaceVorticity.{Basic,TangentialCurl}`, `SurfaceVorticity` | §4: `rot`, `curl`, Lemma 4.3 (Eq. (15) + closed/compact repairs), Corollary 4.4, Beltrami flows, `±γ₃`-adjusted curl PDE, `ℝ³` counterexamples |
| `Extensions.{LinearODE,Flowbox}`, `Extensions` | §4: parametric linear ODE solver, transverse flowboxes, Theorem 4.1, Corollary 4.2 (Eq. (14)), Theorem 4.5 (Eq. (16)), tangential-operator remarks |
| `TangentialBochner.{Operators}`, `TangentialBochner` | §3, §5: `K`, `w`, `T₀`, `Q`, `σ`, `P = -thirdFundForm` (definiteness & counterexamples), Lemma 5.1, Lemma 5.2, Eq. (19), Eq. (12) |
| `NormalBochner` | §5: `X₃_tan`, `T₁`, `T₂`, `E₀`, `E₁`, `E₂`, Eq. (20), Lemma 5.3, Lemma 5.4 |
| `BochnerDecomposition`, `BochnerDecomposition.DivFree` | §5: `T`, `N`, `E`, orientation invariance of `B_n b³`, Theorem 5.5 (Eq. (21)), Theorem 5.6 (Eq. (22)) |
| `EllipsoidFrames.{Setup,BochnerAndExamples,DivAndCurlExamples}`, `EllipsoidFrames` | §3–§5: biaxial ellipsoid coordinates & frame (Eq. (10), Eq. (11)), invariants, `c_j` principal symbol, `c_j - d_j` formalization note & `a=1` counterexample/comparison, `div = 0` & decoupled `curl` PDEs, `y₃ = 2` counterexample |
| `EllipsoidFrameDependence.{TildeFrame,TildeCoeffs,Comparison}`, `EllipsoidFrameDependence` | §5: second ellipsoid frame `\tilde{b}^j`, comparison `E(b) ≠ E(\tilde{b})`, joint non-vacuity witness on `Ellipsoid` (`a = 2`) |
