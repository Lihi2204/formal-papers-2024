# Formalization of `arXiv:2404.09323v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Incremental data compression for PDE-constrained optimization with a data assimilation application* by Xuejian Li, John R. Singler, and Xiaoming He.

## Formalization Notes

Discrepancies and modeling clarifications observed in the compiled source preprint *Incremental data compression for PDE-constrained optimization with a data assimilation application* (`arXiv:2404.09323v3`, `sn-article.tex`). For each of the six printed-inequality discrepancies below, the formalization provides a compiling Lean counterexample on genuine mathematical carriers together with a proved amended theorem; Note 7 records the standard Temam skew-symmetrization used in the finite-element Navier–Stokes trilinear form.

### 1. Unsquared projection norms in Section 2.1 (eqs. (1), (3), and (4))

- **Source location**: Section 2.1 ("POD and Hilbert-Schmidt operators"), equations (1), (3), and (4) (`arXiv:2404.09323v3`).
- **Note**: Equations (1) and (3) print unsquared `ℓ¹` projection sums `∑ ‖u_j - P_r u_j‖` and unsquared operator error `‖U - K‖_{HS}` where the Hilbert–Schmidt Parseval/POD optimality theory requires squared norms `∑ ‖u_j - P_r u_j‖^2` and `‖U - K‖_{HS}^2`. In eq. (4), the projection-error sum `∑ ‖u_j - P_r u_j‖^2` and singular-value tail sum `∑_{j ≥ r+1} σ_j^2` are squared, while the middle Hilbert–Schmidt operator error `‖U - U_r‖_{HS}` lacks its square.
- **Counterexample**: [`Papers.arxiv_2404_09323.counterexample_unsquared_pod_H1_H2`](Papers/arxiv_2404_09323/WeightedSVD.lean) constructs four snapshots in `EuclideanSpace ℝ (Fin 2)` whose optimal rank-`1` POD subspace `X₁ = span {(1, 0)}` satisfies `∑ ‖u_j - P_{X₁} u_j‖ = 3 > 2 = ∑ ‖u_j - P_K u_j‖` against `K = span {(0, 1)}`, while `‖U - P_{X₁} U‖_{HS} = √3` differs from `∑ ‖u_j - P_{X₁} u_j‖ = 3`, `∑ ‖u_j - P_{X₁} u_j‖^2 = 3`, and `∑_{j ≥ 1} σ_j^2 = (√3)^2 = 3` (with `σ₀ = 2`, `σ₁ = √3`, `σ₂ = σ₃ = 0`).
- **Amended theorems**: Squared-norm POD optimality and Hilbert–Schmidt identities in [`HilbertSchmidtSVD.lean`](Papers/arxiv_2404_09323/HilbertSchmidtSVD.lean) (`sq_hilbertSchmidtNorm_sub_truncatedSVDCLM`, `exists_pod_optimal_subspace`, `exists_pod_optimal_modes`, and `sq_hilbertSchmidtNorm_eq_sum_sq_singularValues`).

### 2. Korn's first inequality stated on `H¹(Ω)` instead of `H¹₀(Ω)` (Section 4.2.2, eq. (37))

- **Source location**: Section 4.2.2, inequality (37) (`arXiv:2404.09323v3`).
- **Note**: Inequality (37) states `a(v, v) ≥ ν C_K ‖∇v‖_{L²(Ω)}^2` for all `v ∈ H¹(Ω)` without restricting to the zero-trace space `H¹₀(Ω)` (or `V_h ⊂ H¹₀(Ω)`). On `H¹(Ω)`, infinitesimal rigid rotations have vanishing symmetric strain (`a(v, v) = 0`) while `‖∇v‖_{L²(Ω)} > 0`.
- **Counterexample**: [`Papers.arxiv_2404_09323.NavierStokesPDE.nsViscousForm_h1_korn_counterexample`](Papers/arxiv_2404_09323/NavierStokesForms.lean) constructs a nonzero skew-symmetric velocity field `u : SobolevH1Vec Ω` on any Euclidean ball `B(0, R) ⊆ ℝ^d` (`2 ≤ d`, `0 < R`) satisfying `ν ‖ε(u)‖_{L²}^2 = 0` and `‖∇u‖_{L²} > 0`, giving a counterexample to any `C_K > 0` inequality over `H¹(Ω)`.
- **Formalized statement**: [`Papers.arxiv_2404_09323.NavierStokesPDE.nsViscousForm_korn_lower_bound`](Papers/arxiv_2404_09323/NavierStokesForms.lean) proves `ν (1/2) ‖∇v‖_{L²}^2 ≤ nsViscousForm Ω ν v v` on `SobolevH10Vec Ω` (`H¹₀(Ω; ℝ^d)`).

### 3. Reversed first-order convexity inequality (Section 4.3, Lemma 9 / eq. (52))

- **Source location**: Section 4.3, Lemma 9, equation (52) (`arXiv:2404.09323v3`).
- **Note**: The lemma reverses the direction of the tangent-hyperplane inequality, printing `J(y) ≤ J(x) + ⟪∇J(x), y - x⟫` in place of `J(x) + ⟪∇J(x), y - x⟫ ≤ J(y)`.
- **Counterexample**: [`Papers.arxiv_2404_09323.InexactGradient.counterexample_lemma_cov_reversed`](Papers/arxiv_2404_09323/InexactGradientSmooth.lean) exhibits `J(x) = x^2` on `ℝ` at `x = 0`, `y = 1`, where `J(1) = 1 > 0 = J(0) + ⟪∇J(0), 1 - 0⟫`.
- **Formalized statement**: [`Papers.arxiv_2404_09323.InexactGradient.convex_first_order_ge`](Papers/arxiv_2404_09323/InexactGradientSmooth.lean) proves `J x + ⟪g x, y - x⟫_ℝ ≤ J y`.

### 4. Argument mismatch in the Polyak–Łojasiewicz inequality (Section 4.3, Definition 5 / eq. (70))

- **Source location**: Section 4.3, Definition 5, equation (70) (`arXiv:2404.09323v3`).
- **Note**: Display (70) writes `J(y) - inf J(x) ≤ (1/(2μ)) ‖∇J(x)‖^2` with `J(y)` on the left-hand side instead of `J(x)`, which fails at any critical point `x = x^*` whenever `J` is non-constant.
- **Counterexample**: [`Papers.arxiv_2404_09323.InexactGradient.counterexample_literal_PL_forces_const`](Papers/arxiv_2404_09323/InexactGradientSmooth.lean) shows that `J(x) = x^2` satisfies `TauCeti.IsPolyakLojasiewicz 2 0 J g`, whereas `J(1) - sInf (range J) ≤ (1/(2μ)) ‖g 0‖^2` fails for every `μ > 0`.
- **Formalized statement**: [`Papers.arxiv_2404_09323.InexactGradient.tauCeti_isPolyakLojasiewicz_sInf_iff`](Papers/arxiv_2404_09323/InexactGradientSmooth.lean) and [`tauCeti_isPolyakLojasiewicz_of_isMinOn_iff`](Papers/arxiv_2404_09323/InexactGradientSmooth.lean) connect to the standard `TauCeti.IsPolyakLojasiewicz` definition using `J(x)` on the left-hand side.

### 5. Constant-function edge case `μ > L` in Theorem 12 at `κ = 1/L` (Section 4.3 & Appendix B, eq. (72))

- **Source location**: Section 4.3 and Appendix B, Theorem 12, equation (72) (`arXiv:2404.09323v3`).
- **Note**: Theorem 12 does not assume `μ ≤ L` (or non-constancy of `J`, which implies `μ ≤ L`). On a constant objective `J ≡ c`, every `μ > 0` satisfies the Polyak–Łojasiewicz condition and every `L > 0` satisfies `L`-smoothness; choosing `μ > L` makes `1 - μ/L < 0`, so at even `k` the factor `1 - (1 - μ/L)^k` becomes negative and renders the upper bound in eq. (72) negative while `J(x_k) - J(x^*) = 0`.
- **Counterexample**: [`Papers.arxiv_2404_09323.InexactGradient.counterexample_thm_pl_const_mu_gt_L`](Papers/arxiv_2404_09323/InexactGradient.lean) takes `J ≡ 0`, `L = 1`, `μ = 3`, `κ = 1/L = 1`, `ξ_i = 1`, `ε = 1`, and `k = 2`, satisfying `g(x_i) + ξ_i ≠ 0` and `x_{i+1} ≠ x_i` at all steps while violating eq. (72).
- **Amended theorems**: [`Papers.arxiv_2404_09323.InexactGradient.mu_le_L_of_isPolyakLojasiewicz_of_isLDescent_of_not_const`](Papers/arxiv_2404_09323/InexactGradient.lean) derives `μ ≤ L` whenever `J` is non-constant; [`inexactGrad_pl_rate_inv_L`](Papers/arxiv_2404_09323/InexactGradient.lean) and [`inexactGrad_pl_rate_inv_L_of_nonconst`](Papers/arxiv_2404_09323/InexactGradient.lean) prove the sharp bound under `μ ≤ L` and under non-constancy, respectively.

### 6. Omitted iterate non-termination hypothesis in Theorem 13 (Section 4.3 & Appendix C, eq. (74))

- **Source location**: Section 4.3 and Appendix C, Theorem 13, equation (74) (`arXiv:2404.09323v3`).
- **Note**: Although the Appendix C proof branches on the stopping threshold `‖x_i - x^*‖ < δ`, the statement of Theorem 13 omits the non-termination disjunction `∃ i ≤ k, ‖x_i - x^*‖ < δ` (and Appendix C displays `8 κ^2 L / η` in place of `κ^2 / (2 L η)` on the `‖ξ^{(i)}‖_X^2` term). When iterates enter or start within radius `δ` of `x^*`, the `O(θ^k)` contraction bound can fail even when `g(x_i) + ξ_i ≠ 0` at every step.
- **Counterexample**: [`Papers.arxiv_2404_09323.InexactGradient.counterexample_thm_sc_without_nontermination`](Papers/arxiv_2404_09323/InexactGradient.lean) constructs `J(x) = x^2 / 4` (`μ = 1/2`, `L = 1`, `κ = 1/2`, `x₀ = x^* = 0`, `ξ_i = -1`, `ε = 1`, `k = 10`) where `g(x_i) + ξ_i ≠ 0` and `x_{i+1} ≠ x_i` for every `i`, yet `‖x_{10} - x^*‖^2` exceeds the eq. (74) bound.
- **Formalized statement**: [`Papers.arxiv_2404_09323.InexactGradient.inexactGrad_stronglyConvex_rate`](Papers/arxiv_2404_09323/InexactGradient.lean) proves the contraction inequality with the explicit termination disjunction `(∃ i ≤ k, ‖inexactGradIter g κ ξ x₀ i - xStar‖ < δ) ∨ ...`.

### 7. Temam skew-symmetrization of the Navier–Stokes convective trilinear form (Section 4.2.2, eqs. (35)–(44))

- **Source location**: Section 4.2.2, definition of `b(u, w, v)` (between eqs. (35) and (36)) and the skew-symmetry step `b(·, e_h^j, e_h^j) = 0` leading to eq. (44) (`arXiv:2404.09323v3`).
- **Note**: Section 4.2.2 displays the un-skew-symmetrized convective trilinear form `b(u, w, v) = ∫_Ω ((u · ∇) w) · v dx`, while the proof of Theorem 8 invokes `b(·, e_h^j, e_h^j) = 0` for discretely divergence-free finite-element functions `e_h^j ∈ V_h^{div}`. Because general discretely divergence-free velocity fields in `V_h^{div}` need not be pointwise divergence-free, the cancellation `b(u, v, v) = 0` requires the standard Temam skew-symmetric convective form `b^*(u, w, v) = (1/2) (((u · ∇) w, v) - ((u · ∇) v, w))` (which agrees with `b(u, w, v)` on weakly divergence-free velocity fields, `TauCeti.PDE.temamTrilinearForm_eq_convective_of_mem_solenoidal`).
- **Formalized statement**: [`NavierStokesForms.lean`](Papers/arxiv_2404_09323/NavierStokesForms.lean), [`NavierStokesSchemes.lean`](Papers/arxiv_2404_09323/NavierStokesSchemes.lean), and [`GradientErrorNavierStokes.lean`](Papers/arxiv_2404_09323/GradientErrorNavierStokes.lean) formalize the Navier–Stokes schemes and Theorem 8 using `TauCeti.PDE.temamTrilinearForm`, where skew-symmetry (`temamTrilinearForm_self_eq_zero`) holds unconditionally on `H¹₀(Ω)` and hence on every `V_h^{div}`.

## Source & Attribution

- **Title**: *Incremental data compression for PDE-constrained optimization with a data assimilation application*
- **Author(s)**: Xuejian Li, John R. Singler, Xiaoming He
- **Copyright**: Copyright © 2024 Xuejian Li, John R. Singler, Xiaoming He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09323v3 (`arXiv:2404.09323v3`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Mathematical scope**: Every mathematical definition, variational formulation, finite-element matrix/Hilbert–Schmidt identification, gradient error estimate, and optimization convergence theorem in the compiled source text (`Sections 2–4` and `Appendices A–C` of `sn-article.tex`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with empirical numerical test plots and tables in Section 5 and uncompiled `\iffalse ... \fi` blocks outside compiled theoretical scope:
  - Section 2.1: Hilbert–Schmidt operators (Definition 1, Lemmas 1–2), compact vs. Hilbert–Schmidt counterexample, POD operators, optimal rank-`r` subspaces, weighted Euclidean spaces `ℝ^m_M`, Gram isometry, and core `M`-weighted SVD (Definition 2).
  - Section 2.2: Incremental POD online QR decomposition, exact and `p`-truncated updates, Cauchy singular-value interlacing, and `SV`-truncation preservation.
  - Sections 3 & 4.2.1 & Appendix A: General and `L²(Ω)` data assimilation cost functionals, discrete linear backward-Euler forward/adjoint trajectories, Poincaré/Gårding coercivity, discrete Grönwall adjoint stability, and Theorem 7 with a 2D unit-disc Helmholtz witness.
  - Section 4.1: Incremental POD step-wise `e_p + e_sv` compression error bounds (Lemmas 3–5, Theorem 6), chain error accumulation, energy capture ratio formulas, and a non-identity weighted `Fin 2 × Fin 3` witness.
  - Section 4.2.2: Navier–Stokes variational viscous and Temam trilinear forms, Korn coercivity on `H¹₀(Ω)` (with an `H¹(Ω)` rigid-rotation counterexample), Layton–Temam `(4, 4/3)` Young absorption bounds, mixed and discretely divergence-free Navier–Stokes forward/adjoint schemes, inf-sup uniqueness, `H¹(Ω)` Gram matrix snapshot bridge, spacetime Grönwall adjoint stability, Theorem 8, and a 2D unit-disc non-vacuity witness.
  - Section 4.3 & Appendices B–C: Inexact gradient iteration, `L`-descent (Definition 4), convexity self-bounding inequalities (Lemmas 9–10), Polyak–Łojasiewicz (Definition 5) bridges to `TauCeti.IsPolyakLojasiewicz`, strong convexity (Definition 6), strict descent, convex `O(1/k)` convergence (Theorem 11), Polyak–Łojasiewicz linear rates (Theorem 12), and strongly convex iterate contraction (Theorem 13), together with joint non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`.
- **Formalization notes**: Six printed inequalities/hypotheses in `arXiv:2404.09323v3` require sharpening or domain restriction as written (each paired with a compiling Lean counterexample on genuine carriers and a proved amended theorem), and the Navier–Stokes convective term uses the standard Temam skew-symmetric form on `V_h^{div}`; all seven items are documented in `## Formalization Notes`.

## Module Inventory & Paper Correspondence

All 12 modules live under [`Papers/arxiv_2404_09323/`](Papers/arxiv_2404_09323/) inside `namespace Papers.arxiv_2404_09323`.

| Paper Section(s) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1 (HS & POD) | [`HilbertSchmidtSVD.lean`](Papers/arxiv_2404_09323/HilbertSchmidtSVD.lean) | `ContinuousLinearMap.IsHilbertSchmidt`, `isCompactOperator_of_isHilbertSchmidt`, `exists_isCompactOperator_not_isHilbertSchmidt`, `podOperator`, `truncatedSVDCLM`, `exists_pod_optimal_subspace`, `exists_pod_optimal_modes` |
| Sec. 2.1 (Weighted SVD) | [`WeightedSVD.lean`](Papers/arxiv_2404_09323/WeightedSVD.lean) | `WeightedEuclidean`, `weightedMatrixOp`, `gramMatrix`, `gramIsometry`, `IsCoreWeightedSVD`, `exists_isCoreWeightedSVD`, `exists_isCoreWeightedSVD_finTwo_witness`, `counterexample_unsquared_pod_H1_H2` |
| Sec. 2.2 (iPOD Updates) | [`IncrementalPODQR.lean`](Papers/arxiv_2404_09323/IncrementalPODQR.lean) | `appendCol`, `ipodResidual`, `ipodQRMatrix`, `ipod_qr_decomposition`, `isCoreWeightedSVD_blockPTruncate`, `isCoreWeightedSVD_exactUpdate`, `ipodAuxMatrix_singularValues_interlace`, `isCoreWeightedSVD_svTruncate` |
| Sec. 2.2, Sec. 4.1 (Thm. 6) | [`IncrementalPOD.lean`](Papers/arxiv_2404_09323/IncrementalPOD.lean) | `isCoreWeightedSVD_svTruncateUpdate`, `IPODStep`, `hilbertSchmidtNorm_sub_ipodChain_split_le`, `ipodEnergyRatio_eq`, `ipodEnergyRatio_svTruncate_eq_filter`, `exists_ipodChain_finTwo_witness` |
| Sec. 3, Sec. 4.2.1 (Linear) | [`LinearPDESchemes.lean`](Papers/arxiv_2404_09323/LinearPDESchemes.lean) | `DomainL2`, `poincare_w1p0_ball`, `l2MassMatrix`, `posDef_l2MassMatrix`, `discreteAssimilationCost`, `IsLinearForwardTrajectory`, `IsLinearAdjointTrajectory`, `discreteLinearGrad`, `scaledSnapshotMatrix`, `sq_hilbertSchmidtNorm_scaledSnapshotMatrix_sub` |
| Sec. 4.2.1, App. A (Thm. 7) | [`GradientErrorLinear.lean`](Papers/arxiv_2404_09323/GradientErrorLinear.lean) | `linear_adjoint_error_weak_eq`, `linear_adjoint_error_spacetime_bound`, `linear_pde_gradient_error_bound`, `existsUnique_linearForwardTrajectory`, `existsUnique_linearAdjointTrajectory`, `helmholtzBilin`, `unitDisc2D_linear_pde_gradient_error_witness` |
| Sec. 4.2.2 (NS Forms) | [`NavierStokesForms.lean`](Papers/arxiv_2404_09323/NavierStokesForms.lean) | `divFreeFESubspace`, `nsViscousForm`, `nsViscousForm_korn_lower_bound`, `nsViscousForm_h1_korn_counterexample`, `nsTrilinearConst₁`, `nsTrilinearConst₂`, `ns_trilinear_young_self_bound` |
| Sec. 4.2.2 (NS Schemes) | [`NavierStokesSchemes.lean`](Papers/arxiv_2404_09323/NavierStokesSchemes.lean) | `VelocityL2`, `IsNSForwardMixedTrajectory`, `IsNSForwardDivFreeTrajectory`, `IsNSAdjointMixedTrajectory`, `IsNSAdjointDivFreeTrajectory`, `eq_of_isNSAdjointMixedTrajectory_infSup`, `discreteNSGrad`, `h1GramMatrix`, `posDef_h1GramMatrix`, `sq_hilbertSchmidtNorm_h1ScaledSnapshotMatrix_sub` |
| Sec. 4.2.2 (Thm. 8) | [`GradientErrorNavierStokes.lean`](Papers/arxiv_2404_09323/GradientErrorNavierStokes.lean) | `nsMaxTimeStep`, `nsGrowthConst`, `nsGradErrorConst`, `ns_adjoint_error_identity`, `ns_adjoint_step_energy_ineq`, `ns_adjoint_error_spacetime_bound`, `ns_pde_gradient_error_bound_explicit`, `ns_pde_gradient_error_bound` |
| Sec. 4.2.2 (NS Witness) | [`NavierStokesWitness.lean`](Papers/arxiv_2404_09323/NavierStokesWitness.lean) | `nsUnitDisc2D`, `ns_2d_gradient_error_witness` |
| Sec. 4.3 (Lem. 9, Def. 5, Thm. 11) | [`InexactGradientSmooth.lean`](Papers/arxiv_2404_09323/InexactGradientSmooth.lean) | `inexactGradIter`, `IsLDescent`, `IsStronglyConvex`, `tauCeti_isPolyakLojasiewicz_sInf_iff`, `convex_first_order_ge`, `inexactGrad_strict_descent`, `inexactGrad_convex_rate`, `counterexample_lemma_cov_reversed`, `counterexample_literal_PL_forces_const` |
| Sec. 4.3, App. B–C (Thms. 12–13) | [`InexactGradient.lean`](Papers/arxiv_2404_09323/InexactGradient.lean) | `mu_le_L_of_isPolyakLojasiewicz_of_isLDescent_of_not_const`, `inexactGrad_pl_rate_inv_L`, `inexactGrad_pl_rate_small_step`, `inexactGrad_stronglyConvex_rate`, `counterexample_thm_pl_const_mu_gt_L`, `counterexample_thm_sc_without_nontermination`, `anisotropic_quadratic_inexactGrad_witness` |
